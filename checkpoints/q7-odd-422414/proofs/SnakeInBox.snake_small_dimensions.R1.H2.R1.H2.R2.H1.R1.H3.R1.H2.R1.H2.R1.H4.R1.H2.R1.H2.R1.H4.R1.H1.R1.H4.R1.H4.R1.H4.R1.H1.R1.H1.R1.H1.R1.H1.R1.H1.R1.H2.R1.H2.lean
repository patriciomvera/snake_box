import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3473779) (lf 141838208024582) (lf 141838208024582)) (lf 129204361715851) (lf 14832738445) (lf 68727060930637)) (node (node (lf 95667109314694) (lf 133051376877596) (lf 95667109314694) (lf 95667109314694)) (lf 132503030800529) (lf 7852499029) (lf 136905641320629)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (lf 1116998272919437480) (lf 12765570287955624935450) (lf 3293443)) (node (lf 123708011454617) (lf 14228750536) (lf 1859683) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 6510223433) (lf 1135039063399170220)) (node (node (lf 5570224147) (lf 123156980039726) (lf 5570224147) (lf 5570224147)) (lf 102816619602099) (lf 12617996333166656798742) (lf 16712114409)) (node (node (lf 50031738707987) (lf 136355683172466) (lf 50031738707987) (lf 50031738707987)) (lf 12550824091) (lf 68725718491165) (lf 3522845)) (node (lf 30239724199943) (lf 5973286983) (lf 128108608643239) (lf 3359063))) (node (node (node (lf 2885804043) (lf 119856431841296) (lf 2885804043) (lf 2885804043)) (lf 96768768655502) (lf 132506252353681) (lf 132506990739632)) (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 1548469) (lf 66526426882121) (lf 68727329366109)) (node (lf 33537319477275) (lf 106115557187765) (lf 139103053652125) (lf 3359023)) (node (lf 1035927981531660455) (lf 15638012041) (lf 13282160193960348811304) (lf 3473761))) (node (node (node (lf 95118293049483) (lf 126454038577176) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446929) (lf 118211795902611) (lf 16309313747)) (node (node (lf 10256777027746147745798) (lf 123159664394326) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12282405017) (lf 119311441666201) (lf 1056863)) (node (lf 35736342732817) (lf 1581121) (lf 53332555735073) (lf 3522871)) (node (lf 1400875) (lf 128657491845258) (lf 59930564976683) (lf 3441003)))) (node (node (node (node (lf 9799024774) (lf 3342709) (lf 9799024774) (lf 9799024774)) (lf 1417261) (lf 5436399631) (lf 13429788193594314162220)) (node (node (lf 114908697059469) (lf 1490998) (lf 114908697059469) (lf 114908697059469)) (lf 8855301943827363070096) (lf 14832836821) (lf 139104664330421)) (node (node (lf 119307280507017) (lf 128658296356966) (lf 119307280507017) (lf 119307280507017)) (lf 1116998272785121432) (lf 990912328639266970) (lf 3449251)) (node (lf 1008911880453030032) (lf 6912925767) (lf 133606435250403) (lf 3424585))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349415) (lf 6510223377) (lf 62129722499121)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 119311441649815) (lf 2072819)) (node (lf 120407060603027) (lf 35738222026805) (lf 123709890977949) (lf 3195173)) (node (lf 10847144907794660253702) (lf 7047094345) (lf 1044962122311188646) (lf 3490135))) (node (node (node (lf 5033517067) (lf 131951059927056) (lf 5033517067) (lf 5033517067)) (lf 26941189365777) (lf 1728595) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 136351925076026) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 66526426865689) (lf 14020102025498824900700)) (node (lf 121506572181645) (lf 103916399665309) (lf 9298167940976811278492) (lf 3506479)) (node (lf 7046766631) (lf 7181279307) (lf 132506789404841) (lf 3309923))) (node (node (node (lf 112711552966797) (lf 136349643374616) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849709) (lf 133605092909203) (lf 2007157)) (node (node (lf 118207768879239) (lf 133055269191766) (lf 118207768879239) (lf 118207768879239)) (lf 16711688375) (lf 136903762026649) (lf 8658067553)) (node (lf 53328528744465) (lf 11806492703664571285536) (lf 106390194929471084095537184) (lf 3473723)) (node (lf 32438747488267) (lf 7315497035) (lf 1630362445917274154) (lf 3178861)))) (node (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 1504246260973486094) (lf 139104127639757)) (node (node (lf 6493974569610265067656) (lf 1785946) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878454323) (lf 14832803989) (lf 2039929)) (node (node (lf 14563942553) (lf 138553901154406) (lf 14563942553) (lf 14563942553)) (lf 33539064422427) (lf 68725987057755) (lf 3383707)) (node (lf 1417385) (lf 12027736550504451858438) (lf 1892455) (lf 3408207))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899384334) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 118761685926038) (lf 1990891)) (node (lf 120409073868947) (lf 33539064504349) (lf 121510733389981) (lf 3162407)) (node (lf 127005338443943) (lf 14564270279) (lf 1908841) (lf 3440987))) (node (node (node (lf 10403045515) (lf 85772107743256) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 63228026216531) (lf 64329148424243)) (node (node (lf 954862087519248530) (lf 123158187999296) (lf 954862087519248530) (lf 954862087519248530)) (lf 170427993604118) (lf 66526426767385) (lf 16980549869)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 794719) (lf 3309875)) (node (lf 1384615) (lf 7181262859) (lf 136905372803241) (lf 3424615))) (node (node (node (lf 3154255887) (lf 102265050841116) (lf 3154255887) (lf 3154255887)) (lf 106114751783057) (lf 1089990970819895442) (lf 68727329415221)) (node (node (lf 819738705199775878) (lf 126458467762266) (lf 819738705199775878) (lf 819738705199775878)) (lf 12953493657) (lf 136903761928345) (lf 8658034753)) (node (lf 88521223381137) (lf 106115557105825) (lf 123709890961569) (lf 3375425)) (node (lf 10994520702001000833034) (lf 7315628109) (lf 15772442795) (lf 3285391)))) (node (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 1712209) (lf 139104127393965)) (node (node (lf 7674638256168252850312) (lf 1966192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 48934106587159) (lf 1693423836756607064)) (node (node (lf 32437539397651) (lf 138554169589866) (lf 32437539397651) (lf 32437539397651)) (lf 1414163272302936090) (lf 68725987057749) (lf 3375385)) (node (lf 1368103) (lf 117661167575174) (lf 1612345848116297766) (lf 3539279))) (node (node (node (lf 900812294115631238) (lf 1179664) (lf 900812294115631238) (lf 900812294115631238)) (lf 792729753094504590) (lf 132505178579089) (lf 132507057856689)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (lf 11363716799950764785684) (lf 66526426882133) (lf 1925307)) (node (lf 981886983818403986) (lf 68723570860061) (lf 139103322218701) (lf 3522857)) (node (lf 127005875364007) (lf 15638077641) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 13624369291) (lf 105563317338136) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 12470512451469814947858) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 133053792796736) (lf 47832447000599) (lf 47832447000599)) (lf 12282290327) (lf 123709622509769) (lf 16980484285)) (node (lf 1318945) (lf 139100905971869) (lf 1843297) (lf 3408183)) (node (lf 15637815465) (lf 129206375243915) (lf 1117020816129196200) (lf 3309929))) (node (node (node (lf 96216999387271) (lf 123155772080156) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 6241820755) (lf 13724936101522781667380)) (node (node (lf 48929945346069) (lf 136354072559706) (lf 48929945346069) (lf 48929945346069)) (lf 16711688361) (lf 52233044189267) (lf 3162371)) (node (lf 123705863938193) (lf 178126521466952) (lf 123709823844512) (lf 3506497)) (node (lf 129204361732267) (lf 14832771277) (lf 62129722712141) (lf 3482023))))) (node (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (lf 1053944579064430763) (lf 15906480269) (lf 68727060930605)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 14564368595) (lf 139104933028053)) (node (node (lf 10268893333) (lf 133055940280416) (lf 10268893333) (lf 10268893333)) (lf 1116998272919437464) (lf 12765570287405265141786) (lf 3326211)) (node (lf 123708011454609) (lf 1630279) (lf 63229100089443) (lf 3293509))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 7583965257) (lf 1974385)) (node (node (lf 3422773267) (lf 136351119769646) (lf 3422773267) (lf 3422773267)) (lf 100617462112403) (lf 12617996332616565440534) (lf 16712114393)) (node (node (lf 50031738707979) (lf 138554706460786) (lf 50031738707979) (lf 50031738707979)) (lf 12550758555) (lf 123709890978005) (lf 3244321)) (node (lf 56628540203047) (lf 7047028807) (lf 128108608413863) (lf 3408215))) (node (node (node (lf 5033287691) (lf 123154966773776) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 1080987069898653896) (lf 1085497268139327664)) (node (node (lf 86321931657363) (lf 128655343566906) (lf 86321931657363) (lf 86321931657363)) (lf 1482901) (lf 66526426882073) (lf 68727329366077)) (node (lf 51131384569883) (lf 106115557187757) (lf 9298167940976811344076) (lf 3408175)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 13282196226605859799080) (lf 3490145))) (node (node (node (lf 112710479093899) (lf 128653061865496) (lf 112710479093899) (lf 112710479093899)) (lf 91882494582086001678942224) (lf 133604958691475) (lf 16309313715)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 16711606453) (lf 136903762043033) (lf 25636634718)) (node (lf 53328528777233) (lf 35738221944865) (lf 53332287299617) (lf 3359035)) (node (lf 32438747504683) (lf 1679437) (lf 58830516477995) (lf 3457387)))) (node (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 6375956551) (lf 139104396091627)) (node (node (lf 97317584773263) (lf 1523770) (lf 97317584773263) (lf 97317584773263)) (lf 1466419) (lf 16443449557) (lf 1117027414004367540)) (node (node (lf 10268876937) (lf 131956831289446) (lf 10268876937) (lf 10268876937)) (lf 1531963) (lf 1810525) (lf 3482023)) (node (lf 368681) (lf 5839052807) (lf 15705358563) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (lf 26941189349391) (lf 7583965201) (lf 62129454063665)) (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (lf 837769598330101906) (lf 118211661586583) (lf 2072811)) (node (lf 102814874558603) (lf 35738222026797) (lf 139103053766869) (lf 3227941)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 1044962122311188646) (lf 3539287))) (node (node (node (lf 9597722763) (lf 133050571571216) (lf 9597722763) (lf 9597722763)) (lf 62125695688749) (lf 63227757764691) (lf 1990771)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 66526963769417) (lf 14020102025498824900668)) (node (lf 121508719730837) (lf 103916399599773) (lf 9298154428528259072156) (lf 3522863)) (node (lf 7046832169) (lf 58829979623499) (lf 136904835915977) (lf 3342691))) (node (node (node (lf 918820095555379338) (lf 138548666662936) (lf 918820095555379338) (lf 918820095555379338)) (lf 106114751783081) (lf 133605361344659) (lf 68727597867123)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 12282306713) (lf 136904298930377) (lf 8658067521)) (node (lf 53330676293657) (lf 1441222253865205792) (lf 106390194929471084095471648) (lf 3506491)) (node (lf 58827831894059) (lf 6241787981) (lf 1630361895557480490) (lf 3244397)))) (node (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 1504253957957566478) (lf 139104396091597)) (node (node (lf 7674566190327676371080) (lf 1835104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225475784723) (lf 9003002018649834406036) (lf 66528306077785)) (node (node (lf 14563877001) (lf 131957099724906) (lf 14563877001) (lf 14563877001)) (lf 32439015923739) (lf 53332555816989) (lf 3162391)) (node (lf 1482921) (lf 127008023060679) (lf 57731273482279) (lf 3440975))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 1360112928808026126) (lf 62128917192721) (lf 13577380161132188794928)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 118761685827734) (lf 1990875)) (node (lf 120409073868939) (lf 68723570860085) (lf 139103053766813) (lf 3211559)) (node (lf 100616656707719) (lf 15638012103) (lf 66528037642343) (lf 3473755))) (node (node (node (lf 11476787339) (lf 1245208) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 63227757748243) (lf 63228563054643)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 123709622509781) (lf 16980549853)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 6376087639) (lf 3326259)) (node (lf 15637749927) (lf 58829979607051) (lf 132506789159081) (lf 3457383))) (node (node (node (lf 3154239499) (lf 105563585773596) (lf 3154239499) (lf 3154239499)) (lf 132504104607919) (lf 1089990970954113170) (lf 68727597867093)) (node (node (lf 963853893275631750) (lf 128657491050586) (lf 963853893275631750) (lf 963853893275631750)) (lf 16711688373) (lf 9150562459341049888920) (lf 8657969249)) (node (lf 106113677893785) (lf 12953460897) (lf 123709890896033) (lf 3408193)) (node (lf 10994736874783114616842) (lf 14027432139) (lf 1062978719843958954) (lf 3375473)))) (node (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 6510223437) (lf 1135039063399415980)) (node (node (lf 7674638256168252833928) (lf 1982578) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878437907) (lf 47834326425623) (lf 1693419988130267224)) (node (node (lf 50029725442067) (lf 133057014022256) (lf 50029725442067) (lf 50029725442067)) (lf 1414162721943142426) (lf 68725987057741) (lf 3490073)) (node (lf 30239724216359) (lf 126457260597382) (lf 1612345848116068390) (lf 3162451))) (node (node (node (lf 900812294652502150) (lf 102264245534736) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688294) (lf 132506252353737) (lf 132507057660081)) (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482931) (lf 53332287348809) (lf 1794235)) (node (lf 981886983818403978) (lf 68723839311925) (lf 123709890863261) (lf 3244331)) (node (lf 127005338427527) (lf 14027399305) (lf 66527500754985) (lf 3375457))) (node (node (node (lf 13624500363) (lf 117657945423896) (lf 13624500363) (lf 13624500363)) (lf 62125695672337) (lf 12470512453668838203410) (lf 1666395090623021106)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 136904298930391) (lf 139104664527069)) (node (lf 18143888220177) (lf 139100905906333) (lf 53332555800657) (lf 3424567)) (node (lf 1384585) (lf 129207314768011) (lf 1117024664621220008) (lf 3342697))) (node (node (node (lf 79174434898054) (lf 126454307012636) (lf 79174434898054) (lf 79174434898054)) (lf 132503030833297) (lf 7852433491) (lf 13724936103172250435636)) (node (node (lf 48930482233367) (lf 138553095848026) (lf 48930482233367) (lf 48930482233367)) (lf 16711688345) (lf 51133398278171) (lf 3187075)) (node (lf 123708011454621) (lf 1679561) (lf 123709823778976) (lf 3522881)) (node (lf 102815948431499) (lf 15906513101) (lf 62129722712109) (lf 3359091))))) (node (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 1053937981860438154) (lf 8707854109071898132620) (lf 13429734148749316948012)) (node (node (lf 44532435656719) (lf 138548935098396) (lf 44532435656719) (lf 44532435656719)) (lf 8855301943827497320616) (lf 14832804051) (lf 139104933028021)) (node (node (lf 119307280507029) (lf 136354475212896) (lf 119307280507029) (lf 119307280507029)) (lf 1116992775226982552) (lf 14832853203) (lf 3350935)) (node (lf 864779649611399312) (lf 5839069255) (lf 194620672491619) (lf 3342661))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 5436416017) (lf 70926084186217)) (node (node (lf 5570256915) (lf 102266795671606) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 119311441748167) (lf 16712016089)) (node (node (lf 10404368996933625331722) (lf 138555109113976) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 846779546229620890) (lf 123709890977997) (lf 3326241)) (node (lf 56628003266567) (lf 4899528713) (lf 127558852821190) (lf 3424599))) (node (node (node (lf 2885902347) (lf 126453501706256) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 1008921229187940496) (lf 132506990543024)) (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 2007221) (lf 66526963769429) (lf 68727329235005)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 8265136760400524181660) (lf 3440943)) (node (lf 1035927981128999046) (lf 1663051) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 131951596797976) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 133605361377491) (lf 16309182643)) (node (node (lf 118207768879251) (lf 128657222615126) (lf 118207768879251) (lf 118207768879251)) (lf 12953510057) (lf 136904298930389) (lf 8658067577)) (node (lf 53330676293661) (lf 1441222253865304112) (lf 106390194929471084095537232) (lf 3391803)) (node (lf 58827026571307) (lf 5436448843) (lf 1630362445917470794) (lf 3506539)))) (node (node (node (node (lf 1543626759) (lf 3375481) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 5033746447) (lf 132507057873101)) (node (node (lf 114909770817679) (lf 1572928) (lf 114909770817679) (lf 114909770817679)) (lf 32439284441139) (lf 14564368533) (lf 1135041812513849524)) (node (node (lf 119307280490633) (lf 133056342933606) (lf 119307280490633) (lf 119307280490633)) (lf 33539064487979) (lf 53332555817045) (lf 3514795)) (node (lf 434217) (lf 6912794631) (lf 16242229475) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899417126) (lf 62128917192781) (lf 13577380161132188991568)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 1089971177462849682) (lf 118761685926086) (lf 2072795)) (node (lf 120407060603019) (lf 35738222026781) (lf 121510733455517) (lf 3309861)) (node (lf 100617059377319) (lf 99135754527527676485877768) (lf 127558852591782) (lf 3359067))) (node (node (node (lf 10403029131) (lf 136349106503696) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 63228026200147) (lf 64329148555347)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (lf 170427993702438) (lf 53332287234073) (lf 14020102025498824769596)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 6510338139) (lf 3211569)) (node (lf 10920940892388331929608) (lf 7181393995) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 918828891648401546) (lf 1277980) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524493969) (lf 1089990970954121427) (lf 66528306159701)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 16711606441) (lf 123709622395033) (lf 8658034801)) (node (lf 53330676293649) (lf 12953559217) (lf 106390194929471083827036192) (lf 3522875)) (node (lf 58827026554891) (lf 7315529805) (lf 15906726115) (lf 3309933)))) (node (node (node (node (lf 4764917767) (lf 3473785) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 1504253957957533710) (lf 139104396091565)) (node (node (lf 7674638247921714299016) (lf 1884262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284424723) (lf 1761367) (lf 13872528070710125199448)) (node (node (lf 7969714099905612644488) (lf 133056611369066) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272303001642) (lf 51133398294557) (lf 3211543)) (node (lf 1482925) (lf 118210990497927) (lf 57731273252903) (lf 3457359))) (node (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510375) (lf 132506252353741) (lf 13577380161131920359472)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 118211594469526) (lf 1990843)) (node (lf 837755303000948874) (lf 33539064438813) (lf 139103322218709) (lf 3309863)) (node (lf 127005875314855) (lf 13490512009) (lf 62129454243913) (lf 3490139))) (node (node (node (lf 13624270987) (lf 100065759117336) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 63228026183699) (lf 1666395641519816786)) (node (node (lf 47830433718291) (lf 128655746220096) (lf 47830433718291) (lf 47830433718291)) (lf 12282388647) (lf 136903762043093) (lf 16980549821)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 778331) (lf 3391797)) (node (lf 1450153) (lf 12175328519691929477130) (lf 136904835670185) (lf 3506535))) (node (node (node (lf 3154239495) (lf 117658213859356) (lf 3154239495) (lf 3154239495)) (lf 132503030849681) (lf 1744981) (lf 68727597867061)) (node (node (lf 963870385950048390) (lf 131956025983066) (lf 963870385950048390) (lf 963870385950048390)) (lf 16711590041) (lf 9150593986187708924056) (lf 8657969217)) (node (lf 123705863938201) (lf 106115489988768) (lf 123709622460577) (lf 3440961)) (node (lf 102816082665643) (lf 14832738507) (lf 1941613) (lf 3441009)))) (node (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 7583965261) (lf 1080994218401956012)) (node (node (lf 1204243) (lf 2031736) (lf 1204243) (lf 1204243)) (lf 11289668611578937106450) (lf 12617996333166656897094) (lf 1693423836756508760)) (node (node (lf 32437539397643) (lf 136355548954736) (lf 32437539397643) (lf 32437539397643)) (lf 12685107379) (lf 68725987057693) (lf 3277083)) (node (lf 56628003282983) (lf 1646665) (lf 1612345298024710182) (lf 3293523))) (node (node (node (lf 1138699) (lf 105562780467216) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 123709085524113) (lf 132506789224625)) (node (node (lf 15944596496403) (lf 119859250413626) (lf 15944596496403) (lf 15944596496403)) (lf 12685058227) (lf 66526963769431) (lf 1135040162709586106)) (node (lf 981886983751221386) (lf 68723839311917) (lf 139103322218653) (lf 3309867)) (node (lf 127005875298439) (lf 15638143177) (lf 66528037642313) (lf 3408225))) (node (node (node (lf 7453250302387237781643) (lf 119856968712216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416572945) (lf 120410953392339) (lf 16443662547)) (node (node (lf 47832446984199) (lf 138551351017536) (lf 47832446984199) (lf 47832446984199)) (lf 100617260679318) (lf 123709622509721) (lf 139104127525053)) (node (lf 35736342732825) (lf 9298023808194401697964) (lf 53332555800609) (lf 3473719)) (node (lf 1908905) (lf 119860459298954) (lf 1925227) (lf 3359083))) (node (node (node (lf 95667176464522) (lf 128653330300956) (lf 95667176464522) (lf 95667176464522)) (lf 106114751733905) (lf 6241853525) (lf 139104933028083)) (node (node (lf 10330573015638421454868) (lf 126458870415456) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 16711491737) (lf 12765570287955625001034) (lf 3195139)) (node (lf 106113677861009) (lf 1745097) (lf 123709555343520) (lf 3547567)) (node (lf 102816082649227) (lf 14027432077) (lf 68726792478797) (lf 3391859))))) (node (node (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (lf 1053944578930204810) (lf 5436432455) (lf 13429788191944845393964)) (node (node (lf 44533509529617) (lf 1425454) (lf 44533509529617) (lf 44533509529617)) (lf 8855234388183685070992) (lf 16443416787) (lf 136905641074869)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (lf 1116998272919339160) (lf 14698569883) (lf 3416479)) (node (lf 1008894837687255184) (lf 6912811079) (lf 194621209362531) (lf 3162439))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 7584096337) (lf 62129722695729)) (node (node (lf 5570453523) (lf 105565330604086) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 119311441748119) (lf 136905574121688)) (node (lf 102814874558611) (lf 1548349) (lf 139103322218715) (lf 3178789)) (node (lf 56628540137479) (lf 5973352521) (lf 127558852821158) (lf 3473751))) (node (node (node (lf 5033385995) (lf 128652524994576) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 1080978823225868432) (lf 132506722107568)) (node (node (lf 117108525670547) (lf 133053390143546) (lf 117108525670547) (lf 117108525670547)) (lf 12685058197) (lf 53332287332377) (lf 68726792364093)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 9298167940976811344028) (lf 3457327)) (node (lf 3288670247) (lf 6107537483) (lf 132506789404873) (lf 3539297))) (node (node (node (lf 112710479126669) (lf 133051108442136) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526737) (lf 120410953375891) (lf 1099011914909499570)) (node (node (lf 100615582834823) (lf 131955757547606) (lf 100615582834823) (lf 100615582834823)) (lf 12953510041) (lf 123709622493337) (lf 8658067569)) (node (lf 35736342700049) (lf 1441222253865304096) (lf 106389051217826615441096736) (lf 3440955)) (node (lf 58827831877675) (lf 6241755211) (lf 1630362445917470762) (lf 3539307)))) (node (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 1504253957957566534) (lf 132507057873069)) (node (node (lf 114910844690577) (lf 1753174) (lf 114910844690577) (lf 114910844690577)) (lf 63225610018867) (lf 16443482325) (lf 1135043461982617780)) (node (node (lf 14563877013) (lf 136354877866086) (lf 14563877013) (lf 14563877013)) (lf 33539064487963) (lf 53332555817037) (lf 3547567)) (node (lf 160532187676712) (lf 56630687883271) (lf 16242262243) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417102) (lf 62127843418129) (lf 13577380161132188991536)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 1089973376486105234) (lf 972895731106496662) (lf 2072763)) (node (lf 120409073885339) (lf 68723839311931) (lf 139103053766861) (lf 3326245)) (node (lf 96218610196615) (lf 14027399367) (lf 127008761233574) (lf 3391835))) (node (node (node (lf 11476770955) (lf 138548129792016) (lf 11476770955) (lf 11476770955)) (lf 26941189333009) (lf 63227623530515) (lf 64329148555315)) (node (node (lf 954862087250813074) (lf 119859653066816) (lf 954862087250813074) (lf 954862087250813074)) (lf 170427993702422) (lf 66526963769369) (lf 14020102025498287898684)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 6510338135) (lf 3162419)) (node (lf 11879653543) (lf 6107521035) (lf 136905372803273) (lf 3408231))) (node (node (node (lf 1171471) (lf 100066027552796) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 981902380739747986) (lf 66528306159669)) (node (node (lf 118209782145159) (lf 123159932829786) (lf 118209782145159) (lf 118209782145159)) (lf 16711606425) (lf 136904298930329) (lf 8658034785)) (node (lf 10625756950164750401552) (lf 12953559201) (lf 123709890961617) (lf 3350935)) (node (lf 58827831861259) (lf 5436448781) (lf 15906726059) (lf 3342701)))) (node (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 1504253957554880526) (lf 132507057627309)) (node (node (lf 7674638256168252850316) (lf 1917034) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878470707) (lf 48934106587207) (lf 1693423836756607080)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 1414163272303001626) (lf 68725718605853) (lf 3277079)) (node (lf 12081004712) (lf 127008023044231) (lf 1612345848116297798) (lf 3490127))) (node (node (node (lf 110512261177481) (lf 85771570872336) (lf 110512261177481) (lf 110512261177481)) (lf 97318524477583) (lf 123709085556881) (lf 132507057856721)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 1777753) (lf 1925339)) (node (lf 981870491076804746) (lf 68723570860077) (lf 123709890928797) (lf 3326247)) (node (lf 100617059360903) (lf 14564335817) (lf 62129454243881) (lf 3539291))) (node (node (node (lf 11476885643) (lf 102264782405656) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 12470404365078758055954) (lf 1666395641519816754)) (node (node (lf 47830433718279) (lf 131954281152576) (lf 47830433718279) (lf 47830433718279)) (lf 12282388631) (lf 119311441764505) (lf 16980484317)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 778327) (lf 3359031)) (node (lf 11879653513) (lf 120410282221707) (lf 1080992019110232232) (lf 3211625))) (node (node (node (lf 96216999387275) (lf 119857237147676) (lf 96216999387275) (lf 96216999387275)) (lf 106114751766673) (lf 5973385299) (lf 13724918087124272185396)) (node (node (lf 1253401) (lf 133055537627226) (lf 1253401) (lf 1253401)) (lf 12953395353) (lf 1794139) (lf 8657838145)) (node (lf 106113677893777) (lf 696393) (lf 123709823844560) (lf 3473729)) (node (lf 96218878664843) (lf 15906480331) (lf 68727060930667) (lf 3457393)))) (node (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 5436448785) (lf 1135037413930401964)) (node (node (lf 1812127763) (lf 2064508) (lf 1812127763) (lf 1812127763)) (lf 11289920813158069854226) (lf 12617996333166656897046) (lf 136905641238745)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 12685107371) (lf 68725718556701) (lf 3391773)) (node (lf 56628540153895) (lf 5436416071) (lf 128108608643271) (lf 3342675))) (node (node (node (lf 1812062219) (lf 117657408552976) (lf 1812062219) (lf 1812062219)) (lf 96768768688270) (lf 132505178546321) (lf 132506990739664)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 12148170901) (lf 53332287348761) (lf 2072701)) (node (lf 1286173) (lf 68723839311901) (lf 139103053717661) (lf 3326251)) (node (lf 819750800968704134) (lf 14564270217) (lf 66528037642281) (lf 3440993))) (node (node (node (lf 86321394720907) (lf 123155503644696) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446953) (lf 133605092925651) (lf 134706483716307)) (node (node (lf 10256632912558071889926) (lf 119861129461846) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12953510069) (lf 136903762043081) (lf 1139544861982818492)) (node (lf 53328528777241) (lf 9298010295745849426076) (lf 70925010313297) (lf 3506487)) (node (lf 15637749897) (lf 128656552321162) (lf 59930565173323) (lf 3391851))) (node (node (node (lf 95667176464518) (lf 131951865233436) (lf 95667176464518) (lf 95667176464518)) (lf 132504104607913) (lf 7852466261) (lf 136905641320661)) (node (node (lf 10330573015638421454856) (lf 128657893703776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 864791196094234776) (lf 12765570287955625000986) (lf 3260675)) (node (lf 123705863905425) (lf 1745101) (lf 1013430876934635680) (lf 3178821)) (node (lf 129205167055019) (lf 15906611405) (lf 68726792478765) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x103a493c4650959 0xe02494c4270aa2 0x20a43e6492b876e 0x24be4098744925b) (w 0x16cc48249318fa2 0x133c430493391fa 0x1dc249bc5b3126b 0x133c43249399052)) (q (w 0x1dea49dc91d1202 0x24d447e477b8e1e 0x204c4084935921e 0x1a5c49fc775127b) (w 0x204c3fa494186d6 0x16242d249439022 0x251e2708380928b 0x1efa4a4c8290e81))) (q (q (w 0x15b43dfc8111026 0x16cc34a48118d32 0x1c4441386e29297 0x253e4148826929b) (w 0x15b44a8c6e30f76 0x165c496880c92a7 0x1d8a4aac5b31296 0x10cc42247639052)) (q (w 0x10cc41c49579216 0x1c2c3e949599132 0x20324aec59d12b7 0x257e371894f929e) (w 0x1d024b0c80d0d2d 0x74c2ed47419272 0x259641487f292c7 0x259e3718635104e)))) (q (q (q (w 0x181c3c0880b0fd5 0x68c116460786f2 0x25ae4a487f292d3 0x20ca4b6c8310dc5) (w 0x222a4b7c6e30e1e 0x15b24b8c88703fe 0x12ca4b9c43302d2 0x7ac117497581d2)) (q (w 0x25e6443888b12ef 0x1c9c3a7c8190e9d 0x17624bdc18f053e 0xd924bec3b30b46) (w 0xb14347497f865e 0x19d419986ca8d1f 0xfec32049818dca 0x16fc31749838c8e))) (q (q (w 0xedc259498584a2 0x25943e64987875e 0x1a744a1862e8f9b 0x262637285f70b66) (w 0xaaa4c5c3af0735 0x182c31f42ab8576 0x263e0dc85a6931b 0x264646e83451195)) (q (w 0x26441ab834d1171 0x264e388881c9323 0x26564468357113d 0x1de43e1c7c50f85) (w 0x26663fc8794932f 0x22324cdc43b0af9 0x1e5a4cec8930dee 0x1d263a487978f8a))))) (q (q (q (q (w 0x1c243ad499f882a 0x207c41087729343 0x4a409680089347 0x269e41487ac934b) (w 0x1c343b549a98f76 0x26ae41087648ed7 0x22fa3b5c76b0f69 0x241a4d6c8b90dee)) (q (w 0x1bdc46749af8dd6 0x269c40e49b191de 0x26d638287849367 0x1b8a4dbc72f06f2) (w 0x25bc3b0482d905a 0x14e429a838092df 0x26ee10e83749373 0x1d1a4a3c4d7128d))) (q (q (w 0x1c09c49bd8e16 0x155c44741398276 0x1d5e41487568277 0x1d7a4dfc93f0d31) (w 0x204c3d2470d8e1a 0x1e8641487a09383 0x1fe441749c3901a 0x8c43a3c6e30e8e)) (q (w 0x1d2e387874a938b 0xdd24e3c9c10f25 0x272e1aa89c984ca 0xe024e6c1b905b9) (w 0x1e843dd452f8a5e 0x273e410881e8f43 0x65a4e8c26b032d 0x1dfc1bc49d384ca)))) (q (q (q (w 0x275e17b819693ab 0x1c1439749d985e2 0x9ac4e94705831e 0x274e4cb83688e5f) (w 0x1d624edc4670961 0x277616983171356 0x26e24efc8290f1d 0x20843d749e18876)) (q (w 0x13fc3d1c7a313c7 0x279e372889e93cb 0x27a644f89e11131 0x27ae37586e511b5) (w 0x27b644686f11139 0x1a9a4f7c6f111d5 0x1b9448249f18cfa 0x1bbc44e49f38dd2))) (q (q (w 0x1bcc48249f59126 0x114444849f78dda 0x1bbc46d49f99136 0x1bc448249fb91a2) (w 0x22d24fdc9fb0dee 0x1d6a4fec8ad0dde 0x9e41ba475b925e 0x3424ffc355125f)) (q (w 0x52e16384910296 0x1c243d284a1111d 0x4e402e47a58e8a 0x1e4a500c3f50a4a) (w 0x6e41214a039026 0x243422888f0940b 0xcbc1968884940f 0xda449c88269413)))))) (q (q (q (q (q (w 0x1ad44fc48278dc6 0x16cc2cd49398d76 0x282e2c1889693f3 0x160c47f4a0d9136) (w 0x2846298814e941f 0x284e47e86ef121d 0x191a50ac1fd047d 0x11842584a179316)) (q (w 0x176250dc4d71433 0x287632286410772 0x2472418c7c51061 0x27de4fb89010dde) (w 0x287e1db83bd0c8d 0x23ba510c70b0fed 0x288e43c89070a2e 0x1f72310c3fb0c41))) (q (q (w 0x1a723eec80d1052 0xc624a1c62d1286 0xc0a512c33903d6 0xc12181c3070326) (w 0xdaa183c191032a 0x204c3ff4a2784a6 0x13c02980909453 0x20a641487fa9457)) (q (w 0x1904516c3fb0c3d 0x28c60ee8a2f8c8e 0x702519c45d095d 0x268c1b341c183a2) (w 0x28de4108758946b 0xf0a3fdc9930ff5 0xb041af499383ba 0x17dc2d989429473)))) (q (q (q (w 0x206437c49438dc2 0x63c00087271477 0x28fe0f281ed147b 0x1a62520c66d0d31) (w 0x19ac44e4a43899e 0x1ff641087fc948b 0x8ca523c5511125 0x291444f4a4983d6)) (q (w 0x8bc3a08368948b 0x1b84129832f1497 0x1bec37c8000949b 0x1bee33586588df3) (w 0x1d0a527c213040d 0x7ac4514a519042 0xe0c25748a39192 0x295614b831a94a7))) (q (q (w 0x1672387c70f0ed9 0x1d8c40e476d8346 0x296628e86c894af 0x1a7252dc70b0eb9) (w 0x25943c747bf8f7e 0x1fdc38587768f1f 0x14ae295852e8e17 0x12ba297c48b0d15)) (q (w 0xf0a4b2c94701ca 0x1fe43f14a5d8b62 0x85410c823e94bf 0x1f4e52d87d294c3) (w 0x17a252dc297062d 0x20843ef4a6383d6 0x1872533c75914cb 0x160c2f5463b8c76))))) (q (q (q (q (w 0x1ffc40987e094d3 0xc523ffc6550bca 0x171c31f4a6b8e1e 0x25ae4b5822e94db) (w 0x1f7a2d4c1990b51 0x17ac1178a5194a2 0x29c62fa863e94df 0x1e6a539c2450c8d)) (q (w 0x29d63bf879b9032 0x1e2a53bc37908ae 0xefc04d478b9032 0x29ee2fb86ce94f3) (w 0x1f442f5840b0b39 0x1d1438387090fbe 0x160c0f582330e86 0x1c262fb86328e0f))) (q (q (w 0xe023efc8130fa1 0xce44394a7d8a4a 0x8c01384b494ff 0x2a0e24483809503) (w 0x18fc32281d90bb1 0x2a1e2458380950b 0x2a2626984d90701 0x1eba545c4eb0701)) (q (w 0xa2c16e47af946e 0x2a360c88308946f 0x1a32547c4850701 0x29f2548c6a7058a) (w 0x130c34c4a938a46 0x234c2c188d4952b 0x166c3e982d0952f 0x1a9c0ee85d68fa7)))) (q (q (q (w 0x2a6e52f85e89533 0x8ba54ec5930c5d 0x26ea54fc769137a 0x70a310c6210442) (w 0x26ee16e81c383a2 0x1b3a550c2c106e9 0x1dfa388c711103a 0x1dfe1bc80011476)) (q (w 0x30405e802d0052 0x28ee0ad80fd01fe 0x2a8e14682951479 0x2a9603083530299) (w 0x2a9e25884850af1 0x15e2554c43b0701 0x13cc555c57d07f2 0x63a556c37b06fe))) (q (q (w 0xedc2bc49b7936e 0x1d8c3f94aaf8af6 0x237c08f88749563 0x17562ea86a69567) (w 0x237201bc0370701 0x15a255ac6e90dee 0xdfc2a449d393a6 0x10cc2b645478a8e)) (q (w 0x2ade4a389748a93 0x15ea55cc1dd0d4d 0x1a6255dc183086e 0x19ac4a7c6e3129e) (w 0x2afe4a88568957b 0x13f4560c9e31055 0x1ba42888ac38dc6 0x1ebc1674ac58a9a))))))) (q (q (q (q (q (q (w 0x1ebe228829709fe 0xf1e1e383cf0efd 0xd9a1e7c4db0961 0x111a4dfc6f1137e) (w 0xdf42bb857902f2 0xffc30f4ac786fe 0x17ac189865a9593 0x13f438887ac9597)) (q (w 0x1eb613f86408e23 0xea566c5f70bc9 0x191a567c01b076a 0x20bc3714ad18b8a) (w 0xe02569c7f9105f 0x191a56ac4ed09ce 0x2b661228ad78b62 0x2a2a56dc36b0d3a))) (q (q (w 0x10d45544a8b89ca 0x18fc10e8ac89553 0x1fe43d94add8c8e 0xf342f584fd0fc6) (w 0x190430b83808fc7 0x6401d47f9943e 0x140200cc09b012e 0x26a42b44adf8a22)) (q (w 0x109c3194ae189fe 0x2b96213856a95c7 0x1ea2573c96f059d 0x2ba6167870d8e1a) (w 0x105c3cacad30f29 0x2bb6213862c95d7 0x169a577c05f00b9 0x15b2578c1b50b92)))) (q (q (q (w 0x142c55f4af38842 0x20ae41586e295eb 0x2be640f8af79042 0x20c43d44afb8d96) (w 0x147455f48318dc6 0x2bfe2888abe95fb 0xde2580caf90d91 0x207436547858f0a)) (q (w 0x268e4d186ce9607 0x165a582c6370d4d 0x1ea23e6c62d0f9a 0x5fc2be47a98f8a) (w 0xc6c3878832960f 0xe6c2564b098dc6 0x1d863be87609617 0x12c2586c0d915cd))) (q (q (w 0x2afa587c4ad004a 0xce418b4b1182d6 0x2c560ac857a9627 0x12b2585cb0f1615) (w 0x2b4c3fb4b17896e 0x2a62569c62d0fef 0x136c2bb4b1989b6 0x2c764af894a9637)) (q (w 0x15da58fc3890939 0x15da590c3ff07f6 0x257c34e4b23960a 0x2c962d9859692bf) (w 0x2c9e2e681d10b4d 0x15920dac1b50b4d 0x1e041bc4b29884e 0x20843de8b288f03))))) (q (q (q (q (w 0x9c1cc481f903e 0x2cae2d28b298b4e 0x258e2d289630b5d 0xc643b2caf70ec9) (w 0x2cb62e286a695ef 0x15aa597c9510ac9 0x136c5854b318f76 0x2cd601780929667)) (q (w 0xde259bc1590af9 0x26d439b47838f06 0x83c30349b586f2 0x2cee4a8856a9673) (w 0x1ed21bcca7506f1 0x134c58547b58f8a 0x1d963b2831694eb 0x13fa3e8ca030fa1))) (q (q (w 0x15f2501c6e31582 0x103a560c57b0912 0x171431f4b3d8712 0x252e376894a967f) (w 0x290a50dc0e51435 0x153456f4a438dde 0x25ce379897295bf 0x25524c2c6ed1309)) (q (w 0x1bcc2a449558dda 0x2b1e29b8ac68a93 0x274a500c53b1401 0x153457f49d38dee) (w 0x2b862a68ae095ff 0x2380c7010001 0x1bf400047038e06 0x637f80008dfb)))) (q (q (q (w 0x63a37fc727031d 0x1cac0c747278e52 0x63e396818e8e53 0xae20e6c7390399) (w 0x1e241d642b98eaa 0x1b8e41986e2875b 0xae238fc8210e3d 0x204c1d642b99042)) (q (w 0x1c6e3e2871a875b 0x732390c77d0e41 0x20643c341cd8efa 0x1c4e40c87128e57) (w 0x1bf2396c8190e61 0x206c39346fd9036 0x1cc640588068e4f 0x1e02394c80b0e51))) (q (q (w 0x1fc400047399016 0x1d563dc879c8003 0x1e0a380c7b90e01 0x1dbc392477d8f72) (w 0x1cde3b787368e4b 0x1d4a39fc76f0e7d 0x1dbc38147538ede 0x1dbe0e9897c8e07)) (q (w 0x25fa31dc3fb0c75 0x100450047818dd6 0x1e0e3748afe8803 0x1df23c3c5530f5d) (w 0x2cf23c4c4c10972 0x278c3c8479d879a 0x6442ec86468f5f 0x1ee6542861f043a)))))) (q (q (q (q (q (w 0x25823e2c11f1625 0xf3428147f1929a 0x202e1968366900f 0x2b0a409c9e31055) (w 0xffc3224819879a 0x26da410c3731037 0x26ea419c5b90b76 0x1dc24bec0050166)) (q (w 0x1fdc319497f929a 0x1a644e1849e9403 0x2b0e4e384169387 0x140a57fc6131509) (w 0x87430f4b138f46 0x20ba59ec63f0c8e 0xcf43824b4194be 0x1b3c4d985009687))) (q (q (w 0x26ce19c8517023e 0x1dfa5a2c67f1659 0xdd25a3c38b070a 0x1c2c1b44b4986a6) (w 0x268c1b44b4b865e 0x2d36059846e9347 0x104a5a7c7030f95 0x5e42bd4b518f2a)) (q (w 0x2d5629d843716a7 0x1a725abc97f06d5 0x65a49fc36b127e 0x6642d64b5984f2) (w 0x2d761c185b116b7 0x2b725afc42b0c65 0xf344d94b618b8a 0x17d412289a296c7)))) (q (q (q (w 0x268e2e2863f0c8e 0x127a500c5f71401 0xe5c25a4b658892 0x2da62728b4496cf) (w 0x9145b5c32706e9 0x2dbe3d784fc96db 0x1b325b8c383081d 0x1dec1b34b7395f2)) (q (w 0x270e06c89c296eb 0x1c462fb83cd0e21 0x165c27e87b50fa9 0x65a5bbc3cd0712) (w 0x2dee1798b7985f2 0x19125bec97f06cd 0x9143678b7f8bea 0x2e0e4cc84169703))) (q (q (w 0x1b343e2865109fd 0x2e1e06c849e970b 0xf1a5c4c01f0011 0x19521c2c38b070a) (w 0x1df43ec438b8cd2 0x18143be87ec8fb3 0x1702108c2110c0b 0x16123f6c7270fae)) (q (w 0x297c3d34b4f969e 0xe242c1849d0bca 0x15da5c5c451079a 0x1f745664b8d888e) (w 0x1f7633585831296 0x17ca4a5c45d1615 0xd3c0cb4b8f8bea 0x180c30089b6869f))))) (q (q (q (q (w 0x2e46406869c8c07 0xdd25c9c32f137d 0x18b25cac2790686 0x1c3c3e24b978bee) (w 0x2e6e2e28b2a9733 0x2e125cec4490961 0x25f25c2c517023e 0x28a43d8497d8172)) (q (w 0x2e861228374973f 0x18fa5d1c0210969 0xde422c4ba58b62 0xe46008839086f3) (w 0x16c45d3c1990b4d 0x2cbe2138b2e9753 0x2eae29f85410701 0x140a5d6c7050fdd))) (q (q (w 0x5ac1b34baf9596 0x2ece2fb86c89763 0x2ed61c184490959 0x2cc2384bb789fa) (w 0x16925dcc4b3095a 0x2ef61c98bbb8b8e 0xdd25dfc44909fd 0xe4c2d24bc18506)) (q (w 0xecc1d7863e9787 0x19141dc8640978b 0x11643aa87c8978f 0xe4420744598b0e) (w 0x101c2cb43918826 0x1d561cb8974880f 0x12ca4bac2830c8d 0xf9c2074bc981d6)))) (q (q (q (w 0x343814bcb87d6 0x1e7c20a840f0086 0x127425080a108b6 0x116e0bb8374801b) (w 0x195c32a80a708ad 0x1e7e3e4858488af 0xf525e6c0e90969 0xf5620a840f0086)) (q (w 0x2ce25e7c0ef16cd 0x16cc316863507e2 0x2f461c184b29673 0xf9e1f883e70bc9) (w 0x15a25e9c7050fb5 0x2eca4cbc367132e 0xecc2d34bb38cd6 0x2e942cb4bd58b5e))) (q (q (w 0x2f5e1cb84b2974b 0xdaa5ecc3950701 0x2aa42bd4bdb8ee2 0x2f7e12f878097bb) (w 0x19225f0c32f104d 0x97c1b24be38bea 0x1b3433a86730c06 0x18043164be58d9e)) (q (w 0x2f74269857897cf 0xdf41d78bb897d3 0xdf41c98bb897d7 0xdec2e38b3c97db) (w 0xa2c224865897df 0x2fce28e856a97e3 0x2fd6298852d0701 0x10642b58b750f8d)))))))) (q (q (q (q (q (q (q (w 0x1cec0f947c79346 0x109c59d47298e52 0x169401381be9347 0xaec1574b758b4e) (w 0x173c1c04bf785ba 0x137c26a838097f3 0x2f0e2e58bc297f7 0x2caa5fec0ef17ad)) (q (w 0xe025ffc5a50762 0x2a42278c4f109d2 0x17145968c01891e 0x12241fc892a9807) (w 0xdf42e78a909257 0x301e306863e980b 0xd9a604c1d5032d 0xcbc1b44c0b865e))) (q (q (w 0xdf41dc8a90981b 0x20b45148654981f 0x1692609c5831823 0xa9c16e4c158b62) (w 0x17440ea8640982f 0x2d2c31a4c198c16 0x175c0c9868c9697 0xd641ad81969837)) (q (w 0x307e2288b1e983b 0x307a603caa9180d 0x28a441648319062 0x308e20c86449843) (w 0x192251aca350d99 0xcbc3e34c2584f6 0x2e5e2138b96984f 0x3022614c0650121)))) (q (q (q (w 0x16245e14c098c1e 0x2e1619c8b849787 0x98e13187270e99 0x1d361be86831531) (w 0x195432d82b50cf5 0x5c4032814c9857 0x2e1e25f8b86985b 0x30be338828f0cad)) (q (w 0x1b32062c0c50175 0xd440cb4c318cd6 0x97c3824c3386aa 0x67c2cc4c3584b2) (w 0x34c5b24c378b76 0x11a407684b096cb 0x30ee1fb863e9873 0x1b3a61ec1d50c8d))) (q (q (w 0x8841ba4c3f97c6 0x30ee61d8b3c9883 0x1282621c5c90f59 0xea42cb4c458706) (w 0x31262418470988f 0x312e2d283bd12c5 0xdaa626c1cf037d 0x1dc42b6869d0c56)) (q (w 0x20b44a687c3127a 0x114424f4c4f92da 0x314e228849c98a3 0xc624dfc66b137d) (w 0x1d4c3c24c558ed6 0x2dea3a9c2b5053a 0x26a42b34c578c2a 0x15ec27589b898b3))))) (q (q (q (q (w 0x2dbc3ce4c5b8afa 0x1b6c3534b6f879a 0x317e3cb87e498bb 0x18fa630c76105a1) (w 0x1e1a631c38107fe 0xa5c4ee4c6581b2 0x31a62e285a498cf 0x18fa635c6b31521)) (q (w 0x109c31a4c6d8d3e 0x207c3674c6f9442 0x19cc301481f8bee 0x47c27f4c718cea) (w 0x8c059800898e7 0xcfc28e89d298eb 0x31de19c86ce93a7 0x180a63cc3cd0a01))) (q (q (w 0x18ca63dc5bd0b7e 0x1c2c38446018c02 0x31f62678abe8e17 0x265a63fc0a312f5) (w 0xcec1b34997899e 0x91c12686fe9903 0x14ec29b83809907 0x321e1948366990b)) (q (w 0x3226123824d031d 0x313600f82371899 0x30c2645c0790481 0x9d411f4c8d865e) (w 0x3246134823e991f 0x2796629845113c9 0x90a53ec48914f9 0x2a2a527c241149e)))) (q (q (q (w 0x902603c4e5180e 0x5641ba4c9384ea 0x325e0d885a6992b 0x2d3264cc5f51845) (w 0xf342f54b4d8906 0xe245618c1e9937 0x11445898c1e9587 0x140c3d1849c9627)) (q (w 0x327e13b8b48993b 0x24fa650c353069d 0x55a49fc2550b66 0x62054c1530152) (w 0x77e04d81df0782 0x8ea1e0c1d30389 0xd040cb4ca38362 0x47c5124ca58686))) (q (q (w 0x32a60cc8242994f 0x21b2655c16310d9 0x295c53d4cad8672 0x2e92657c339144a) (w 0x1f7c2cc4ba592b6 0x30043534cb18fc2 0x32ce14b86569803 0x306e5488c1b1531)) (q (w 0x31d62568c750965 0x32d60c882691439 0x32c265bc74b045d 0x7ac4b54cb18332) (w 0x3124259496b8e12 0x32ee05880089973 0xe6a65ec5ff0d95 0x32fe25a84b10762)))))) (q (q (q (q (q (w 0x1c2c6064cc188ce 0xf7c284470b84c2 0x16bc0e981be9987 0x7ac47f4cc58b4a) (w 0x29442f44cc7917e 0x33261c9838094a3 0x2fda665c4490cb5 0x32e425a4ccd8386)) (q (w 0x6940ce8a3c999f 0x334e2c1865499a3 0x196266ac2970cb1 0x1d2c1164cd78ffa) (w 0x336e14b82cc99b3 0x12ca3a0c7410459 0xc5266ec3bd0766 0xdbc17f4cdf8452))) (q (q (w 0xb3a670cab90582 0x7c5fb4ce39342 0x12dc5e84ce5999a 0x7c01085ae99cf) (w 0x33ae335869699d3 0x169a526c1eb1499 0x106456b4ced8b8a 0xa34199831495af)) (q (w 0x28de0cc8a368667 0x512677c5f70d95 0x195a05ec11b017a 0x173c31f411b8b06) (w 0x33ce038883899e3 0x33d652384db0275 0x18d267bc3890829 0x1d1c1194cf98856)))) (q (q (q (w 0x27160d189c499f7 0x2e1a67ec42b1085 0x109c2094cff95d2 0x2bb63798aec9a03) (w 0xcbc535ca6b0dc5 0x7c4380873c9a07 0x8ec10a82068e7b 0x341e3d784129a0b)) (q (w 0x2e22684c05100f5 0x2e2611f823b00a2 0x342e19286b50559 0x20e2686c3891129) (w 0xc7c11d4d0f8856 0x344e5ea83989a23 0x345646983891199 0x345e0ea81d10475))) (q (q (w 0x11ba68cc3830b5d 0xc408a446f890a 0x90c0fc8a4e9a37 0x347e25e8b1e9a3b) (w 0x2212690c6151969 0x2872691c5110a26 0xdfc2224d258c1e 0x220c26788509a4f)) (q (w 0x23e4267885c9a53 0x34b666e85d89a57 0x21c2697caa90c8d 0x161a698c8bf0a26) (w 0x103a699c7050f96 0xdf42234d35879a 0xff40ab4d378a96 0x32fa69cc53b0af6))))) (q (q (q (q (w 0x2e0c3d94d3b88d2 0xb725c1c4fd0706 0x10a42b64d3d836e 0x21dc28e88fa9a7f) (w 0x20cc4884d239a46 0x24526a0c66b0cde 0x19ac4254d438cd6 0x1ad46674d45909e)) (q (w 0x15e4555854a999f 0xc940588d0a9a8f 0x352e19182429a93 0x35361bd837d0a95) (w 0x2aba511cd231445 0x17dc44b4d239a9a 0x354625b85789a9f 0x354e11d81ff145d))) (q (q (w 0x35562588b0f01e1 0x355e67481bb0481 0x240cb81af1915 0x220d7c1f503fa) (w 0x8fc6acc07900ee 0x163c2d341af835e 0xe026adc6b90d6a 0x9026aec437087a)) (q (w 0x65a011c01d0046 0x35861378d5f84d2 0x358e2f986b10b19 0x81a693c37d1a4d) (w 0x64468b824100a6 0x18ba6b2c1d503a2 0xa040cb4d678b66 0xd408a4d6984f6)))) (q (q (q (w 0x12744e3840e9ad7 0x35be25a813a9adb 0x2fbe1be8aa917dd 0x2d426b8c5c50c81) (w 0x2c425a8c555079a 0x2c462ac8a470dee 0x175436d81d50c91 0x1afc4dc89e909d6)) (q (w 0x30f22eac5d10c46 0x35d64958d738ba2 0x254a6bbcaa90aed 0x308432b4d798832) (w 0x222444a8297141a 0x163c0e882ed0b4e 0x226c33485d11832 0x19f6357888b0cfa))) (q (q (w 0x19f437b82f91119 0x19f655c8559148e 0x17546bb86831571 0x1a9a2eac67d1126) (w 0x2c8c36f467d8d0a 0x332c2494b239372 0x28341c08a29052e 0x1aa4309882d1136)) (q (w 0xde260cc6ab0dbe 0xfbc06083a7097e 0x5142b58569052e 0xc5c63980bd028e) (w 0x1d8c4d3871f0f86 0xd9c3b887730ef2 0x2244436832d023e 0x3064285852b1756))))))) (q (q (q (q (q (q (w 0x291c44986f702d6 0x223442988891646 0xb0c17982f505c6 0x1a1459688950582) (w 0x17540cb867d0b9e 0x1a9405ec6af1116 0x2a2c58888928183 0x223428584b70c26)) (q (w 0x18fc17a885305e6 0x35d40cb41479256 0x51e06080bd028e 0x223437b816b12a5) (w 0x214c523889305f2 0x190430984f11516 0x30f420c84b703aa 0x30606080bd032e))) (q (q (w 0xfbe34282c10dbd 0x114406c829719fd 0xb8c44d88911112 0x291c44586a90d5a) (w 0x2a2c44788531126 0xfbc3098bfb09e2 0x1abc05e81470182 0x20ac4f18c78817b)) (q (w 0x51e1e688908183 0x351a295c43f0701 0xe6a2eac579091e 0x19f62388bb9000a) (w 0x1a1637385f715a5 0x1a940ee83bd0bb5 0x6ac0c6829e8e3f 0x28c38087350ea2)))) (q (q (q (w 0x8bc18a8319001e 0x1dc44a48763045a 0xc620c6c1eb06ca 0x25243b1822f007e) (w 0x7ac1b2818d0ee2 0xa7e0f585e6831b 0x169a39ac5111121 0x1d2411847518b9a)) (q (w 0x1de626189c28ec7 0x4f24e1c8090cf1 0xac4db405980b2 0x1bbc492402b805a) (w 0x2342016c9f3120e 0x1b7a4d7cab5135e 0x2d5a4f9cbab06b6 0x20ba569c16b0dee))) (q (q (w 0x215a4aec58312ba 0x215260cc8c90986 0x31d2610c8b50986 0x88450e4c3d804e) (w 0x12f4261885e9997 0x21a425f890499ff 0x133c42d4d7599fe 0x133c4294d7b91c2)) (q (w 0x35fe1c4859a9afb 0xee42eb863d047d 0xdf41bf84469b03 0x11c41be839a9b07) (w 0x35d46bd88ea9b0b 0x361e1e689189aeb 0x226c4c7f30c59 0x1fec3654d8b81da))))) (q (q (q (q (w 0x14941eb85088ff7 0x12b41d98b0a9b1b 0x3646029823a9b1f 0x1b7a6c9c4190aed) (w 0x36561bf85350c3a 0x140a6cbc39b0965 0x12f44474bb5976a 0x21b42198bf29b33)) (q (w 0x5640be81731072 0x366e075888e97e7 0x266a6c8cd910481 0x2d626cec37b15aa) (w 0x11046794d9f84fe 0x368e17981969b43 0x28ba6d2c6b11135 0xed401c4da78ba2))) (q (q (w 0x20e40b688929b53 0x9dc13e81969b57 0x36be544857c9b5b 0x18ea53ec4d914f9) (w 0x129c5a6463b843a 0x36c66d5888c969b 0x303267fccff1af5 0x1b9c3844c0d8dd6)) (q (w 0x30c63728c308e13 0x314253dc6e714f5 0x3bc69e4c518aa6 0x1e762aa879c9a7b) (w 0x307a5f5c3b717d5 0x1b946404c1f8aaa 0x2b963798ae49903 0x2e5a5d8c6f71761)))) (q (q (q (w 0x15544184b978de6 0x32be3738cae9063 0x274a385c6f50e15 0x64469249d382ca) (w 0x35ee0c88da69a4b 0x2af258ec6ed1639 0x15543f14abd8dca 0x2cbe3798b2e8fc7)) (q (w 0x2d2a51ac6eb1469 0x15545894b4b8dce 0x265e37789969627 0x180264ec5531939) (w 0x155c6b646018dce 0x35063368d409adb 0x2dda5f9c6f317e5 0x1bb45c84b778aae))) (q (q (w 0x369e37287f09723 0x1fa56dc6f115b5 0x2e1a03ec07d0006 0x154c629407f8a9e) (w 0x2e1e2a88d008a9f 0x2b92629c6bb199d 0x1bb45d94ae58aa2 0x31ae3568c6a9767)) (q (w 0x2062597c551165d 0x5ac4cb48198aaa 0x27962a989e4932f 0x2dba561c5571585) (w 0x1bac5f04b6f8aae 0x333e3758d0297c3 0x24fa5c5c5571715 0x1b9c4b5493f8dea)))))) (q (q (q (q (q (w 0x2ce63768b3892d7 0x1f1a613c6f7184d 0x745d147c78dee 0x34060db8bf69747) (w 0x4d600180050269 0x2ca2681c33f1469 0x16624a2c9450b12 0x168c1e04b298b06)) (q (w 0x10a44274db3804e 0x36de21488369b6b 0x36446dcc217040d 0x7403d4dbb8476) (w 0x36fe16f81969b7b 0xdec30f4dc185ca 0x1bc0cc82409b87 0x371e1f983dc9b8b))) (q (q (w 0x28ba561c3cd1585 0xe244884dc98b62 0x3736046807a9b97 0x373e0dc81ad1439) (w 0x37466c8807b0481 0x21ca6e1cdc30bb1 0x15c5c44dd382be 0x375e2f8858e9bab)) (q (w 0x37662d38bd50bb5 0x376e44981831071 0x24926eec4270856 0x21026efc9110b66) (w 0x12145c64de18a26 0x30c25c6c37d06fe 0x16cc4904de38672 0x16cc48b4de5921a)))) (q (q (q (w 0xb7c3974de79212 0x16ba6f5c8d31bd3 0x31c43674d139a26 0x10643ce4ded8d9a) (w 0x37c624384b09bdf 0x36f25b8c3cd16e1 0x8ea6dec2411b22 0x366c4294df383f2)) (q (w 0x37d629d8a889b37 0x1a326fbc2a1032d 0x19ac48d4df9890e 0x145c47c4dfb923e) (w 0x2dec44e4dfd9106 0x380633588b49bff 0x1a5a610cc211151 0x11945874e038b66))) (q (q (w 0x1bf438a80de9c0b 0x381e61a87848e2b 0x7405780510011 0x382e28b886c9c13) (w 0xec45414e0d9122 0x362a1d8c4b1096a 0x185c3224a839a7a 0x383e07588529b17)) (q (w 0x20e2708c7fd0cad 0x343c31a4e1384ae 0x2dde2288b769a1f 0x30c26e1cdc3145d) (w 0x105270ac6e515f2 0x9ac6514e178832 0x361c4800c9c33 0x226c70dc6b1112d))))) (q (q (q (q (w 0x31ec26086949c3b 0xb3a301c6e50c06 0x1fec32b4e1f852e 0x388603889768ff7) (w 0x25da5bbc58316ed 0x2dd2528c1eb14a2 0x2b0c45d4e238b8a 0x230c46388c1117a)) (q (w 0x38962c188f09587 0xe02713c3cd11dd 0x26e42bc4e298872 0x19042e786a51c57) (w 0x2c8a716c36d06de 0x38be35085cf0d4a 0x1a9c36f856f0c7d 0x19041b985789c63))) (q (q (w 0x38bc71886a30da6 0x1b6c6bb4e2d9c5a 0x184c54586a70d06 0xdbc2bf46db9c5a) (w 0x173c31b8b231372 0x184c54586db0d42 0x299c16646db9c5a 0xa5c2c181a3053e)) (q (w 0xfa423d87d894cf 0x195c1d181cb0b86 0x16642ce85eb0cb6 0x160c0f58a67045a) (w 0x1d7452f895b137a 0xa5c16687590ffa 0x23422247d98346 0x2c8e00281c50482)))) (q (q (q (w 0x38b600481c51b21 0x38b45878c6511c5 0x21ec2a2811f090a 0x27cc47888af0a16) (w 0x21e2717c90d10c2 0x1d7c08f87a900fe 0x3642288e1f0f0e 0x6640f0823a8f0f)) (q (w 0x12fc3e185669c63 0x1e1c70f88ef0ebe 0x38ce523888f01b2 0x47c25f8c5909fd) (w 0x21bc45488ad08a2 0x31665238e331156 0x47c27f8b9f0cb5 0x216c22882970b06))) (q (q (w 0x217442a886310a2 0x2c3c44d8a4718b2 0x38b44f98381090a 0x142c20c8bc71c5e) (w 0x159a42dc64507f2 0x36425f8c510f42 0x1e865478b0e8acf 0x22f42b388bb1c5a)) (q (w 0x231c45f8857114a 0xdd40ac8b2310b6 0x1ab4443850b07f2 0x106435786df0d56) (w 0x191435085c50d4a 0xbec1748641178e 0x9e436d8a4705f2 0x315c5bd83550d52))))))))) (q (q (q (q (q (q (q (q (w 0x2a3e350864090b7 0x2c8e0f580710465 0x291c3c38567117d 0x22ec3ec88e28acf) (w 0x1f6442b478791ca 0x23c262cc86310c2 0x159c47988bd0fb2 0x2dba2b3c78718b2)) (q (w 0x22ac45788a908a2 0x2c2c44d85671162 0x188c0bb8545090a 0x5641fc84190a16) (w 0x159e0d187d28a8b 0x1e1e45281eb1161 0x11123e9c0d30961 0x1a942a288a987f2))) (q (q (w 0x2f1c32283750b8a 0x1abc35586ad0c82 0x1b6c17d82e90d22 0x2dec1aa86a904f2) (w 0x1b7a2a2c85b18ae 0x9e41aa8545151e 0x65a2a2cc5716f6 0x1b7c13c86db858a)) (q (w 0x243a42dc7ad0c82 0x2dd4547c8b50fb2 0x232448b819705be 0x2dbe2c786231242) (w 0x299c14f89fd1681 0x31f24fec583148e 0x22fc42b8b418dde 0x284c55f4c57948e)))) (q (q (q (w 0x284e52388fd126a 0x291c4818b4110cd 0x23fc5a0886298b3 0x315c5098c5913fa) (w 0xbc40cb4a13948e 0x163c5ba8a131683 0x284e6df888716de 0x220443e89fd10f5)) (q (w 0x22aa62bcd310a26 0x23dc45e88f114ce 0x299c47e4c5991e6 0x315c47f8903115a) (w 0xb7c5ba8c591a62 0x315e443858f032e 0x21e40ad8b4110bd 0x57c41a4c599086))) (q (q (w 0x27f44384c7d82c6 0x31f4440887d10f6 0x65c17882df16ea 0x163c62b8a1318b2) (w 0x1340364c59910e 0x65a036c15702a2 0x15ec62c806d0586 0xdcc14182730c76)) (q (w 0x254a62cc5f503aa 0x27f447e4c7d8dde 0x27f645f88ff1206 0x215c4338a6710a9) (w 0x24d42678d3190c6 0xb7c5ba89fd18fa 0x2dbc62b8173032e 0x221c0ac858f1426))))) (q (q (q (q (w 0x1f6445a4a13948e 0x133c49088c9122e 0x245a62bc9351a62 0x31f449088c9151e) (w 0x7442d389fd18ae 0x221c50982f705ca 0x291c0ac858f0c46 0x291c0ac895293fb)) (q (w 0x336a509c89d0dde 0x215c433885512de 0x16924b7c6ef099e 0xc61e4a8f96e2) (w 0x266454781c516e3 0x245c45a8cdb0eba 0x25bc49088f91192 0x163c50984b71aea))) (q (q (w 0x103a4b7c199148e 0x291c2d283831c4e 0x7c103823e9427 0x284c0e24a8f8006) (w 0x336c3ae8999151e 0x22fc47f8903115a 0x65c0cc82f112de 0x27f46e08d651b76)) (q (w 0x21b24b7c5f50b1e 0x155469a49fd823e 0x22aa61ec8911427 0x315e47b88bd19b6) (w 0x222a698c555100d 0x278c62b8d3113fa 0x30f43cc87910ec2 0xb0c2498449112e)))) (q (q (q (w 0x7441c183050702 0x163c2d385a50332 0x70454781c4987b 0x299c44a41c183a2) (w 0x222c44b88891136 0x30f40e08dbb110e 0x370421d84190bea 0x25bc0c0817b0aea)) (q (w 0x316432383750832 0x216c30a86130da2 0x1ab435786ab0a8a 0x1b6432041c18d52) (w 0x1bbc2b246d186da 0x9e46e046d9899e 0x1b440e086d70c82 0x25be4d0879290b7))) (q (q (w 0x2184533c1a319b5 0x1b6442b886710aa 0x1b8c4b687610f86 0x291c4438b6f0dde) (w 0x1d6c66d48558ab2 0x23f40f581a3045a 0x240c45688bf11fe 0xbc442a89e11142)) (q (w 0x106442d8b75032e 0x18fc122827304f2 0x142c36b87ad0c82 0x1abc2a286d10382) (w 0x70635486ab0b1e 0x104a368ca9f0631 0x25da3adc22f0e92 0x336437147ad99e6)))))) (q (q (q (q (q (w 0xebc1db892690ab 0x2286373882e90b7 0x7ca54fc48b0d1d 0x7ce18a8317008a) (w 0x5440a680670a85 0x30f62288cd496df 0x104c1c483cd1211 0x68c4844c57882a)) (q (w 0x316611889771162 0x335648c878111a9 0x17562bc86d30ba9 0xa1266cc5f7053d) (w 0xa1604b809303ae 0x12c2716c27106e9 0x9dc1ba4e2f8162 0x2a360ca8a8c9c67))) (q (q (w 0x38d6373842b1401 0x25a62acc550a01 0x54a111c223043a 0x1d841664e378a16) (w 0x38ee28c877c9c73 0x2d0a71ec55d0d99 0x31bc4174b438676 0x2f9e2168be698df)) (q (w 0x20ca71fcc351011 0x9b40cb4e418a36 0x14643c24e4384ce 0x132c57945198a36) (w 0x38ee28d8e3a95e7 0x34ca722c7c90b0d 0x1e12723c66b0cea 0xebc5954e498b7a)))) (q (q (q (w 0x3c0d54e4b8b4a 0x39120d5c22d045e 0x4c0d44e459c76 0x393e09380089c9b) (w 0x6aa728c05f0299 0x29da729c6ff0e5a 0x181a27cc4f908f2 0x80411f460787e2)) (q (w 0x16bc674839894ef 0x1dc50a4e5597aa 0x395e52f85e6942b 0x254a72cc5110ad5) (w 0x6c43a84e5b884e 0x35c410b8a2e8ea3 0x17dc72b88a09cbb 0x398622086449cbf))) (q (q (w 0x15f42bc85371ab9 0x33e2731cb5515aa 0x17842804e6584c2 0x2da455445e18d9e) (w 0x39a61a981969ccf 0xbc41ba835313ad 0xbc43974e6b82e6 0x66411c4e6b9cd6)) (q (w 0x1b9c2198e589cdb 0x39be6ae857c9cb3 0x381a738c21b0299 0x7c1e0442d885a) (w 0x39d66ba894e9ce7 0x19ea73bc51318e5 0x1cb437f467b88f6 0x39e62e78d2e8e5b))))) (q (q (q (q (w 0x39ee5ee84e50af1 0x55a73aca471ce9 0x139c6ae448d891a 0x1d9273ec5790af6) (w 0xcd437f4e7f852e 0x1b7c355863a9d03 0x1bb4701463b8af6 0x3a162898b3a9d07)) (q (w 0x16642ce83a30b85 0x287c1ff83809d0f 0x77c3244e898c8a 0x3a2e265856483bf) (w 0x266a535c1eb14d5 0x14ec5454e8d9516 0x196a747c57b0afa 0x8b233dc6570cf6))) (q (q (w 0x11045a94e9183c6 0x3a262448e8896a7 0x394a749c3cd18a9 0x38ec6444e9583d6) (w 0x3344126822c9913 0x185c5fc4e9792f6 0x14aa5fcc6450c8e 0x3a665fc852b8872)) (q (w 0x7ca74dc1eb0629 0x160c72f41f38522 0x35e66bc8ada9d3b 0x8ea74fc5830cb5) (w 0x1b7a750cd91040e 0x22751c50b064e 0x1aa42c74ea581c6 0x6d60ee81b49d4f)))) (q (q (q (w 0x19e2536c43f14d9 0x11fe34b869d08fe 0x18225d6cbad0c11 0x10fc3234ea987d2) (w 0x202433d4eab8b8e 0x259e2d989669d5b 0x3abe38287db1d0d 0x298a758c5d30701)) (q (w 0x2a2c2bc4a63879a 0x3ad621e89b89d67 0x3a3a73ec17f1cf9 0x1b4275bc5371552) (w 0x357474746d183d6 0x3aee71981969d73 0x3af60cb8c331c65 0x2206440866b1109))) (q (q (w 0x94c75fc071045d 0x3b0e22886fa9d83 0x65a762c78311f1 0x16b2763c3490696) (w 0x2dfc48e4ec98706 0x3b2e120888696ff 0x55212ec25d06d5 0xe243b64ecd809e)) (q (w 0x88410c8d709d9f 0x25343b88a269da3 0x3b5637389009da7 0x8fa5b9c51116e5) (w 0x6647644ed784ce 0x3b6606c88529d93 0x3b6e13681ad0481 0x212a76ec1cf16e9))))))) (q (q (q (q (q (q (w 0x1c4525484b80e2 0x9545714a4b84a6 0x3b7e038883c95c7 0x2232770c5111031) (w 0x14444204ee384aa 0x1cd444f4ee5909e 0x3b9e37c87e88e6b 0x3ba647086f71199)) (q (w 0x33da70bc3831c2d 0x2bda775c1a30ec6 0xfb41084eed83d6 0x1402108c6c90d9a) (w 0x20ac59d89e307ca 0x1940a94eef8a1e 0xc00281369de3 0x3bd620c809a9de7))) (q (q (w 0x4f277bcb430a31 0x53a77cc003000a 0xd6c7784efb80ce 0x101405480589de3) (w 0x14b4065814e80b3 0x3241ac81509dfb 0x228e45189169dff 0x3c06378825516ad)) (q (w 0x54a781cc7b0c69 0x5b441b405980b2 0xe24592483782ca 0x3a960738ea49e0b) (w 0x3a2a783c1a31129 0x68c6bf4e8b8842 0x1bdc25e869c9aff 0x3c2e17a81969e13)))) (q (q (q (w 0x125e69a84971031 0x34d614b84510cb5 0x28ba786cc7f15ed 0x23ca787c6410442) (w 0x53a788c9190a22 0x336a789c35d043e 0x225a66fc29719be 0x48c3804f1594c6)) (q (w 0x30545764f178242 0x66468c4c158706 0x3c66225877e9a33 0x128424e80a10e29) (w 0x3c6e28988728e2b 0x140a78ec2210c81 0x84c0cb4f1f87a6 0x3c8e67b88949e43))) (q (q (w 0x2422792c1a31651 0x9143d64f27983e 0x227452286968f5b 0x244c2a289169e53) (w 0x12f44a74f2b9232 0x244c70189169e5b 0x380c4644f2f9212 0x223a798c8c1118a)) (q (w 0x384c44c4f239e46 0x3cce3a582311c27 0x23e279ac17d06e9 0x245c4928883194e) (w 0x2bf46db4f379192 0x247a79cc9531b6a 0x244a79dc6f30dd2 0x25aa79ec8c503d6))))) (q (q (q (q (w 0x3cfe4218cfd00e2 0x227a655ccab1071 0x25ac44c4f418e12 0x2bda7a1c88b113e) (w 0x207453d4f4593fa 0x3d262c1829e9e8f 0x214a7a5c3431c65 0xd640cb4f4d82d6)) (q (w 0x9dc13e8dbe86b3 0x57c4364f4f86ea 0x133c4644f5190a6 0x213426788349ea7) (w 0x3d562b4856b0852 0x36de2148de11b6d 0x378643584cf1249 0x215a4a8c9511ea9))) (q (q (w 0x14744414f539ea6 0x15a42888db49eaf 0x14446f04f598ada 0x3d5c4924f5b9eaa) (w 0x3d667ad8f589eaf 0x20e47adc16910a5 0x3d7e03888409ebb 0x57e432815f10fd)) (q (w 0x5340a98491019d 0x65c1a9845a9ec3 0x5dc5e0445b90fa 0x122e24584b09ec7) (w 0x3d647728d2b1a7d 0xfd402e4d3f9eaa 0xd4c1b98e709dcb 0x3d561fc85429ce3)))) (q (q (q (w 0x2264fc177193d 0x3d960768f5981de 0x246a7b3c3c50a11 0x24627b4c91f157a) (w 0x24727b5c8cb03d6 0x243c48b88a31d3a 0x333274ec9251242 0x3db64be8bf7004e)) (q (w 0x7027b4cf691239 0x16c44af4f6f8c72 0x3dce2d9895e9ee3 0x37c62978df10d15) (w 0x1e0c7bac6b31121 0x2af444d4f77913e 0xba444e8f771ef3 0xb946504f77913e))) (q (q (w 0x16f47224f7b9782 0x109c3428b2f1cbe 0x1644358889703d6 0x22747bd8899113e) (w 0x3622722c64b05d2 0x2c74597894d0d82 0x22526c4c4270b66 0xba444e8d891c8a)) (q (w 0x227c4458f7b1132 0x20e4174889d1ef2 0x3ddc0ac8f511eb6 0x225a6c4c89f01ee) (w 0xba444e4e458d6e 0x28ba6c4cd89099e 0x64413f8e5f8b92 0x384c67989789eef)))))) (q (q (q (q (q (w 0x27f418b4f79844e 0x3df63548d889ef7 0x3d447ad8c9f1071 0x3dfe21388989eb7) (w 0x63c30a85bf1131 0x142c1f5877d0dbe 0x1f0c2b68abf0752 0xd547ad820912da)) (q (w 0x253c0cb86690cde 0xb7c1728a4112be 0x3df444d894d101a 0x22742678d8901ee) (w 0x1ad444d43a985d2 0xba444e8abd1b13 0x227426783a9113e 0xea61d486af05d2))) (q (q (w 0x8c27adc7a918a1 0x3c0c3194f7d99e6 0x95c3fb8cf89e07 0x244c6fd811a9f03) (w 0x17dc6a14f839236 0x33be3358cee9a87 0x242c488890d1212 0x3e1e4fe8e929f0b)) (q (w 0x214a776c3391dd9 0xea61d48f8985ce 0x2c02534c1eb14d1 0x19ac58e4f8b8bee) (w 0x3e3e3318ce89f1b 0x3c7613c8f1d06e9 0x24404b83bb0075 0x24be1a9892e9f23)))) (q (q (q (w 0x33da7c9c0711099 0x1bd47324cf78aae 0x39de2a68e769ccb 0x2bca5f3c6e717cd) (w 0x1ba452c4af38aa2 0x359e3768d6694b3 0x3a2a72cc54d1cb1 0x120c5c64e8b8dde)) (q (w 0x39e61be8e78971b 0x2042731c1711cc5 0x154c62b48118dde 0x2dce3748b728aa7) (w 0x125a575c55515d5 0x1b9478144978aae 0x2f9637a8be498af 0x3a2a579c6ef15e5))) (q (q (w 0x155463c45518aa2 0x303e1db8c0e98f3 0x2d5a571c6f515c5 0x1b9c5004b578de2) (w 0x3a2e13d8e989403 0x322a6c54d16e5 0x3e0c485400d8aae 0x8465c4557923a)) (q (w 0x85c0cb4b739746 0x3a6630a86449973 0x23fa781c2e51a59 0x3cfc47f4f838bee) (w 0x10642d886489e7f 0x25dc67b8597048a 0x33da7cac0710712 0x20ca3c7c6350f1e))))) (q (q (q (q (w 0x17f42ff844b0522 0x160c14f8c110cae 0x28a44178a5f0cd6 0xea44494f97905a) (w 0x3e6e522894e9f33 0x226a7cec6b91115 0x214a7cdc89d1f36 0x3e864478f9f8986)) (q (w 0x22427cdc89d1f36 0x6047cd4fa3970a 0x329c4484fa59f32 0x225c35a86b31116) (w 0x1b8c38786b1113e 0x130c4354fa790da 0x5ec7d38fa49f53 0x1ab44484fa59f32))) (q (q (w 0x25b43d48c511f4f 0x3e547094fab9136 0xa7c2fa8ebf1072 0x1e5c4478839141a) (w 0x256c371874b12da 0x225c0f5882f14be 0xe9412781cc9d7f 0x1e140c785b10332)) (q (w 0x16942d787010e06 0xf2c28a83350662 0x2bdc1c1889507a6 0x7ac75f850318e6) (w 0x222c22889fd0a9e 0x35c35686af1122 0x1ea43da8fab01aa 0x163c44b896d0dc6)))) (q (q (q (w 0x20e40bd886d1f4a 0x60442984c30306 0x223c44e83a91126 0x1aa47d286ab1136) (w 0x142c6c940d59f4a 0x35617480d481af 0x7362fb87f71acd 0xe961728b951b7d)) (q (w 0xc921e5cf2711e5 0x13ca1e9c1170516 0x1fde2be85159582 0x315a6c9c11f1109) (w 0x145275fc8a11442 0x2af46ef4515943e 0x12342bc4f9592be 0x382c70a448d8a6e))) (q (q (w 0x3e6a7d2c8911136 0xb940cb4f9b85ce 0x39f27d6c3531f57 0x327c1a74faf8a16) (w 0x3ec656a857c869f 0x39f429185251aba 0xdd413c8dbe9f67 0x15e42738bdc9f6b)) (q (w 0xa0c28a857c89cf 0xba47cd45158882 0x21846f7885c9f6f 0x12dc261857d10c6) (w 0x2b0c4bb83ca90bb 0x33cc11788a310ba 0x16cc74a43cb844e 0x23fc33789bd0b7e)))))))) (q (q (q (q (q (q (q (w 0x1aac73a882f12be 0x22fc0cb8d750412 0x217648289031202 0x18ee2bc852f0c75) (w 0x26f441689c10795 0x149c447882f1332 0x37640cc8f7c8797 0x20bc4de858f0796)) (q (w 0x18ec0cb86ab04ee 0xea4173824510ba 0xb941ba86af0592 0xf2e7db80d505be) (w 0x231c48a884b12ed 0x9dc41789bd0796 0x91435781970d56 0x3edc16f82e506ea))) (q (q (w 0x3edc1728c3301aa 0x212e4ff81968797 0x2b0e16f885d85ca 0x3edc16f885d0795) (w 0x3cfa1e5c2e901aa 0x65c45f82770d62 0x217612289071202 0x17a40d583e51369)) (q (w 0x6ae2fb81eb0e12 0x16fc2de842f136d 0x1a7450086750ce6 0x306441d88c3152a) (w 0x215c46488cb118a 0x26d64a6880d1176 0x16cc2de86730355 0x257c4a78ddf0b7e)))) (q (q (q (w 0x20ac532894d0fe6 0x28026f7c82f137a 0x130c2be886b0832 0x336274acdef096e) (w 0x249448785f7153a 0x1fcc0f588551d2a 0x2a764158a65129a 0x242474ac4c31ee5)) (q (w 0x2a7654e891710c6 0x238c47285f71acd 0x1fcc54e88ed11d6 0x26046994a9d929a) (w 0x34ce2fb8cd9130a 0x257c2d88c450b59 0x311641689c10986 0x1fcc6998071109d))) (q (q (w 0x20ac532894d103a 0x20bc4de89770b22 0x26f44bb8f931e7f 0x10bc3be4f7d905e) (w 0x16fc2de818f18ae 0x2a544af86750ce6 0x239442388630986 0x2a747be89171232)) (q (w 0x253440687f30592 0x21247108912885f 0x20bc4de89b5085e 0x26d62158cf6885f) (w 0x82413b86b1085d 0x2174122864b1b7e 0xdd416f82e70d6a 0xea41e582e501aa))))) (q (q (q (q (w 0x25ae215896a90bb 0xb7262bcd3311fd 0x21725b2c66716ca 0x217606a82e51f6a) (w 0x388647f8a6b117d 0x3df64628a6b1225 0x37b27dac36d10b9 0x37b61ce8aaf0a16)) (q (w 0xf2c7dbc6b51115 0x33fc79f8dee9f73 0xb24217890511fe 0x23fc67f8988885f) (w 0x262654e88fd120a 0x6254ecc571209 0x3afc2df84191bda 0x130c33a867312be))) (q (q (w 0x34cc4728863152a 0x253440e880d0fe6 0x164454e882b14ca 0x253440e87f31312) (w 0x10bc44e882b14ca 0x82432583a90592 0xb946df889f043e 0xb9c1e586b51f72)) (q (w 0x35442e83271f6a 0x3a54699442f9132 0x1fcc41f8835108e 0x20ac532894d103a) (w 0xc644c08c7e907f 0x26262fb8a6b03d6 0x1df454ec52118ed 0x257c0c785bd18f6)))) (q (q (q (w 0x2a5426186750ce6 0x2624472845b10c6 0x253440e880d107e 0x31fa22dc82b1356) (w 0x2a545358319056a 0x23b448c8f6b10d6 0x944125889d08b6 0xc9c32582c904ae)) (q (w 0x203417382e51542 0x1ad441589ab129a 0x116e1e5885d01aa 0x28c4af81cb12f5) (w 0xc6410484c30cea 0x3df40cb8865152a 0x247448f88e71e7a 0x20344d5842f08b6))) (q (q (w 0xb247dc894d1056 0xb9455083270c96 0x3547da86b505ce 0x32ba217c3cb10ba) (w 0x24cc4af445b823e 0x29e400c483f99fe 0x14843be40198afa 0x1ac42174989831e)) (q (w 0x6645b2442f8796 0x7ac145866910aa 0x23fc67f8e211cea 0x20b44e0890511c2) (w 0x332c30f8a1c91c3 0xb941e586b1155a 0xdb4173842f01aa 0x19d4786436d90ba)))))) (q (q (q (q (q (w 0x7ac104895f0396 0x33fc71088e11cea 0x241448388ff032e 0xea4164858b06da) (w 0x1ad442e83270c96 0x3ee41e586b105ca 0x21e21b6c2e705be 0x65c477892f194e)) (q (w 0x2aca470c90711fe 0x25dc57b8f5f092e 0x20bc4cc89bd03d6 0x23942618862892f) (w 0x130c127883494f3 0x2bdc0518ab312f6 0x29ac0f58497056a 0x12dc2bc850b14f2))) (q (q (w 0x3cdc2d8895f0d2e 0x65c104892f1e3a 0x2fbc28a87f70832 0x26ac1b686b311c2) (w 0xb244a6882b101a 0x1ad4193864b0752 0x10bc35880d505ca 0xb9c16f8fb90796)) (q (w 0x47c47840d590ba 0x1aa406a436d90f6 0xa9c00440d58796 0x10be0dc8dd88797) (w 0x125e45d84bd117d 0x14564af8f951bc9 0x217647184c310c1 0x3e12470c66b1135)))) (q (q (q (w 0x23b2471c9110672 0x10bc4434aad9f52 0x2d966e18a1c9567 0x6dc16a8d090649) (w 0x65c0fa823b047e 0x9cc0c182e505be 0x130c19c885098af 0xce445d4c7b9832)) (q (w 0x3eaa43acc7b10ea 0x22ee55083750686 0xdd263dccab1125 0x31fe6f48aa11f5a) (w 0x65a28ac5151ed1 0x221c1398ca79542 0x17dc44c4caf85ca 0x5dc43d4cff8d96))) (q (q (w 0x255e4a98afd12ae 0x5642d9883f1bbe 0x2afa684cd7512be 0x19d433982091c82) (w 0x247c48581971202 0x5644af894f1a12 0x5dc4264d099aea 0x247455f85491eae)) (q (w 0x25343dd8d09120a 0x29ea684c1591aea 0x21d406bc68501ae 0x16cc53c8aad096e) (w 0x226444e8aad9ee6 0x5ec4a6881d112a 0xb7c17382e51a12 0x34267cd86b50d62))))) (q (q (q (q (w 0x232c45f8afd10e1 0x1e0c35988f49b87 0x23f26f6c91f1202 0x255e0ac891112ae) (w 0x388648384bd11d9 0x223c44e8c4510a5 0x10bc33182dd01a6 0x34240dc82e705ca)) (q (w 0x31167cd80d5110e 0x38ec0cb8209031d 0x19d42df85bd157e 0xb9473a869d107e) (w 0x35d44a6880d05be 0x390672d89049a13 0x2442684cd751a12 0x35d468489251ee6))) (q (q (w 0x34266ba8f9b1bda 0x65a41fc83f1209 0x3dcc6f58ded9692 0x35d41b082df05ca) (w 0x3d3c172834e9bd7 0x21a44b9884d069f 0x221c41f8f511bd6 0x35d44a687bb01aa)) (q (w 0x329a41fcd09188a 0x212413882e5193e 0x2194480816902be 0x3544438d09107e) (w 0x8244c4415f988a 0x21ec638819718ee 0x16f433a86731182 0x1a7434c8f730b7e)))) (q (q (q (w 0x207440682df05ca 0x20fe7cd86b5129a 0x25ce63b86b31bf9 0x232448b88830bee) (w 0x20fc556885c9313 0x253440e86b11312 0x20fe0af8f9b0d6a 0x20fc4928aad1221)) (q (w 0x1ad44a6881d0d62 0x221c63f815f1f36 0x2a720afcc4501aa 0x19cc10488330bfa) (w 0x2a540cb869d0cea 0x203443f82df05ca 0x242c48f894d103a 0x1ad43588913118a))) (q (q (w 0x247443284c31f36 0x27220afc15f11ce 0x31fc0af483f86a6 0x57e62280d5110e) (w 0x6e41ba8d911a09 0xb9c0af485d9bd2 0x221c3588c4510ba 0x57e7cd80d50d6a)) (q (w 0x3c8a4c4cccb16c9 0x257c2d886470832 0x1b3a4e4c82f1332 0x227c4e488751c1a) (w 0x9cc4a6881d113a 0x17d410b823f00de 0xb7c1728197143a 0x74c750487584e6))))))) (q (q (q (q (q (q (w 0x27265178b6503a7 0x191c20c89531125 0x35d40ac895f0b62 0x2a747628904953b) (w 0x5640bd8d75113e 0x9cc4e48875125e 0x35435a88870d66 0x21d67cd815f0d62)) (q (w 0x9040118f8f05b9 0x2a7603d82730372 0x81c10a8375011a 0x8ec6c882410c8a) (w 0x221c13981b91b76 0x1ac406a88750d6a 0x3561738f9b02be 0x225444f81cd112d))) (q (q (w 0x57e122889d1132 0x14dc2948beb0701 0x736555857d0af2 0x24044838cef11fd) (w 0x24cc3f848759206 0x24043f8c9070cd6 0x16cc44a4aad9206 0x18bc6a18696988b)) (q (w 0x253440687f3188a 0x377c67c884e98ff 0x31fe4a687f318fe 0x95c4228d451c05) (w 0x2534406889918fe 0x2ab61d48aad0306 0x60c42682571c69 0x2414492891d122e)))) (q (q (q (w 0x57c45d83a9155a 0x1fc4482415f910e 0x57a3f8c9031202 0x1fea0afc6b50d72) (w 0x2e2245dc66b0b06 0xb542588325016e 0x354397823b05b2 0x7d41a18515096e)) (q (w 0x57c16f82e5032e 0x255a0afc6b5113a 0x238c43d4957926a 0x31fc44c48e39182) (w 0xb9416f819704ee 0x37a474e4aad848a 0x26da556c15f155a 0x7320cec5f9033a))) (q (q (w 0xce444041cd82f6 0x1fc42be817b01ae 0x231c31684cf0832 0x19ac6a18867122a) (w 0x145425b881d0fe6 0x1fc64a6880d0d2e 0x1a5c3f88a451245 0x253440682e70b66)) (q (w 0x73447147f182be 0x12dc4a6881d126a 0x17f42908b009103 0xa440e6883310fe) (w 0x231449d86970992 0x37ec48988650aae 0x22043f8891b123e 0x1ff425b81970412))))) (q (q (q (q (w 0x25344158515101a 0xb9c16f815f01aa 0x19c44db41cd85ca 0x31dc36583e70902) (w 0x19c422b47f18672 0x38ec4ea818f0f36 0x10cc2638b3b07ce 0x5ec48285491cb2)) (q (w 0x327c1ba884d02b2 0x16d43f8888306a6 0x8242c185f70b6e 0x297c4a6881d0f76) (w 0x115e41587fd1142 0x179422b84070d09 0x17dc2c1895b14be 0x232448b81971142))) (q (q (w 0x249448e890f10d2 0xb9455681cd1242 0x35424a82df05ce 0x1acc47841cd82be) (w 0x241a203cc770a2e 0x12dc20c857d1f06 0x16cc7b98d670c6a 0x6aa22bc94d0fe6)) (q (w 0x34cc26884c90316 0x230448488611bde 0x207453284571222 0x2534415874b0fe6) (w 0x1cbc44383a90dc6 0x734325815f0592 0xdcc12282e705be 0x6ae0af888a8317)))) (q (q (q (w 0x20d222bcd2910f1 0x5dc44984cf0866 0x288c63b84568867 0x5ec65644338866) (w 0x1a142fb843301ae 0x39a451140d7896e 0xdd42be832714f6 0x12dc20c86b301ae)) (q (w 0x25347b98685103a 0xb9c16f81cd0356 0x225c2d9818b05ca 0x5ec4ab40d7913e) (w 0x2074203887b1bda 0x230448485f7129a 0x7340af80d71222 0x62c17282e705be))) (q (q (w 0x25cc44140d79132 0x396435988f88317 0x24940ac817b120a 0xb940cb8c9f109a) (w 0x164c42a41ab85be 0x18bc44388a319b2 0x6ac1ba824504ca 0xb7c172819706a6)) (q (w 0x297c3dd881d0316 0x2324450894d1442 0x249448e89170bee 0x57c0e680d7121e) (w 0x2384622869681af 0x57e44c894d101a 0x227a0c5c50b1c29 0x227406b86b102be)))))) (q (q (q (q (q (w 0x384c71a883881af 0x3e640c1815f912e 0x226444f88870d72 0x736172842e8357) (w 0x35c35c858f0356 0xce457c88748357 0x101e4838879117e 0x60c0afc15f113d)) (q (w 0x21b2203c3a9080e 0x20744f1889b1f46 0x1b8c4a6882b0e1e 0x10ce35b889f1116) (w 0x101e0d58887080e 0x163a12bc25712d5 0xb94203842f0866 0x6ae44c80d70356))) (q (q (w 0x384c41c842b1e85 0x116a203ccf3112e 0x225c43688910a2e 0x60c20344339116) (w 0x221c1d486b11126 0x115e44c81ab0d6a 0x36443318f6505b9 0x6e41728373085e)) (q (w 0x35c06a81ab08ae 0x115e7d2889e8357 0x57e443815f1131 0x3d2c0cb445b8d72) (w 0xb9416f81ab08b6 0x291419c8afa8a93 0x225c44d886d0bee 0x1cbe44c889f1116)))) (q (q (q (w 0x10dc6ae8a89154d 0x1cbe2a4872e8f37 0x222c436833908ad 0x21d635b8861913e) (w 0x22622a4c5490e5e 0x1ac4359889f0866 0x10ce2a486b5110e 0x8ec18f82151471)) (q (w 0x10cc0dc8de906ea 0x65a0d5c0d70356 0xb7c172845b193e 0x5ec44944338356) (w 0x221c1d481ab08b7 0x1cbe1e68a508a93 0x12345558bed0701 0xdd455e821b096e))) (q (q (w 0x3284449889b032e 0x57c35b82df0752 0x6ac2a4888705ca 0x57e44f80d501ae) (w 0xb940af8c9f1b7d 0x101c44c415f8356 0xd3c3588887080f 0x6ac219854902be)) (q (w 0x17c46f4823a82bf 0x6e4172842f0b1e 0x3d920d5c15f01ae 0xb7442e83731b22) (w 0x6ac2c486630d6a 0x57c0dc82e5085e 0x35e44e80d701aa 0x221a0afc4b71739))))) (q (q (q (q (w 0x4cc22b41ab9f32 0x7ec66883250566 0xe0c004895d007a 0x12c42568b0f01da) (w 0x253c0cb84b70412 0x112416f82e506de 0x195c32a828b014e 0x225c44d8a45141a)) (q (w 0x221c41587fd112a 0xb72159c0d50d72 0x5ec0d5434f96e2 0xace06b83a50566) (w 0x10ce08b84491ecd 0x7ac5128c110bd6 0x2994371870f0b06 0x218419c818b1056))) (q (q (w 0x222c44a886d112e 0x5ec44d88870cd6 0x5ec43a889f0356 0xacc44383a91126) (w 0xce40c58be888af 0x222c436889b113e 0x221c7cc80d70317 0xace06a84570566)) (q (w 0xacc06b892f1b81 0x191a159c89d08ae 0x1a5c2d885a51c2e 0x226c44f866b06e6) (w 0x25344b6880d0f2e 0x163c449818319e6 0x35c15983a90d72 0x13441d64457910e)))) (q (q (q (w 0x10642d883830052 0x19042d787010efa 0x17d40cc818f0c8a 0xa4408e851f0a42) (w 0x914124824f0146 0x289470a86cb0466 0xce40f5897714d6 0x21b442988971072)) (q (w 0x253440e882d1116 0x19ac371870f0e96 0xeb622e8d2e8053 0x60c67981810051) (w 0x21d444f858f1136 0x147e28b8de28053 0x35c15980290355 0xea422d8457110e))) (q (q (w 0x62a014c89d110e 0x35401481ab074a 0x24bc6df418b81ae 0xa4172818b0567) (w 0x2fbc1c0402981ae 0x62e35b85230a4a 0x3d12014c0291139 0x225c448833903d6)) (q (w 0x1acc445886d113e 0xa435a88870d62 0x221c1d4845b0053 0x2f043d68374874b) (w 0xacc0144457864e 0xa606b83a505ca 0xce44fe85171d25 0x227c44b889103d6)))))))))) (q (q (q (q (q (w 0x2cea159c88b10da 0x227c5228b011932 0x31e21d2c8931136 0x288c1d2445b8f6a) (w 0x35c01486bb04e6 0x4ac19243a582b2 0x8fc0db82d500f6 0xe9465c81770476)) (q (w 0xb9462b82df143a 0x35c014827306de 0xe945ca8cae874b 0xe96014822701ae) (w 0x191a290c9870889 0x8fc0c38f03011a 0x36ec10b82e705b2 0x9cc1728a1d1392))) (q (q (w 0x198e3078dbe8a93 0x9cc1728a1d0a92 0x35c06a8029074a 0x3c0c1d68cbe8a93) (w 0x1af46dd81b705b2 0xeb613982e5143a 0x15241d68d251b7d 0x35c014827305ca)) (q (w 0x191a2a4c3a501aa 0x36ec16c8f030a42 0x9cc4e48cb50c2e 0x15240bd81770cc6) (w 0x3541d282e5143a 0xe9606b802904e6 0x28741d28c41195d 0xa4139822705ca)))) (q (q (q (w 0x122c33343a581ae 0x191c4c3838108be 0x36ec16c82d51a5a 0x27241728cb50c2e) (w 0xe9435886b50b16 0x35c014827301aa 0xe96674807a81ab 0xdd40468a9d1bae)) (q (w 0x65c65c82150c8a 0x9046c882e505be 0x9cc06a81b90476 0x1abc014c0d70052) (w 0x35e4bc889681ab 0x65c13b848b99e6 0xb7c17286e30e96 0x148606a8887048a))) (q (q (w 0xa7c2cc866f0339 0x160c34b84c909a2 0x23fc10489331ee6 0x240c47e890510be) (w 0x299445f81971202 0x20b43ef893d1056 0x13267bc8896833b 0x1b8c3a5819d0306)) (q (w 0xea416f82e705ca 0x3eaa0cec0d5110e 0x6741ba82df06aa 0xa435580290a42) (w 0x20e20cec0290d52 0x1346429886d02b6 0x2252290c5831e09 0x198e44e85499ee6))))) (q (q (q (q (w 0xb9c44e8fa11132 0x239c25e890085cf 0x125c4644701923a 0x1df64e58dc0892f) (w 0x1eb672d8f7311f9 0x5643d681591c81 0x290433788328f5b 0x36fc104895f129e)) (q (w 0x2afc4a9880d07d6 0x242c48d8901129a 0x56417287ad123a 0x6743be80290d52) (w 0x6644fc47ad8052 0x133c7c4485d8706 0x16723d6c8930f5a 0x11241c1865b146e))) (q (q (w 0x2272430c4b10966 0x26a463c47ad8f5a 0x21d608f851315ca 0x2242440c6190dbd) (w 0x35444548e193fa 0xf345da8b2491c7 0x225c4488a0d13fa 0x20b43da87df0d5a)) (q (w 0x1eb40bd88e312da 0xb9c3558663096e 0x1aa444a889d0052 0xa40ce877d0052) (w 0xb7c425419d9132 0xcc405f82b885cf 0xfa45d6866f0522 0x93c0f5829f0bd6)))) (q (q (q (w 0x214c41c8a0d0492 0x35c436889b112e 0x221c31186bf19e6 0x1aac0c1818102f6) (w 0x222c44a889d14ca 0x1aa4371882b0e96 0x6ac06a819d0052 0xae60ce80291586)) (q (w 0x67415c8d211b81 0x1d1c7bc419d8052 0x1aac15cc897110e 0x3540d580290306) (w 0xd5c31d837481ab 0xd54719463b8a7a 0xb940cb82b90cc7 0x1aac06a86af05be))) (q (q (w 0x163c0e640d58052 0x67435580d50d52 0x2eb453140d58052 0x93c124829114ca) (w 0x32dc584882b083e 0x224408f8b510dc6 0x7ac436889b1072 0x225c44586230d7e)) (w 0x6ac0bd818319e6 0x221c35586a90d5a 0xb9c01480d50d5e 0x6ae06a802905ca))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,6937411062853300212682059015684176),(12,557135888315051691075982991500),(17,96768768532615),(20,9298276011972355948638),(21,25390246351217788077613065),(22,138555109933185),(27,954875282531164297),(44,39216688545572550453213186462837874828),(54,544755279439118145865691332752),(62,11678122127),(63,12618009843415447429145),(84,8117414157133615882380),(94,139104932995244),(96,4722848419712995123226),(98,64383048328715367900954771),(106,9150666030585660571742),(107,11142887365099632590862),(141,13651113095330943262770),(154,102265051635847),(156,119859250954395),(157,1753183),(163,14630608971),(165,121508719665298),(175,118207567044691),(197,9298244507668504617179),(198,21269960392203468670707772822600941615),(199,222104838832168),(206,9150620994589386866782),(213,9150454355905012039774),(215,6899893028269067485329),(218,127008761110697),(224,139104396050625),(225,126455515504774),(233,70730757467960454830981289),(239,596758433233548811791408177292),(249,6369414462570566893675908771987500),(264,63140926257732844179407098236942032968),(273,8744693534779314937998),(299,37783101309035418944151566),(302,11806492703663296086033),(305,33851841631294956146851856),(322,4868293345967603203088656224075916),(335,13355929156955920621615),(341,102266796662930),(345,76170960693835117894549551),(385,136352328237208),(387,136351657074840),(409,11585118260682304167978),(423,7969961814379671502983),(428,1139514621117661341),(438,8486484144393913065499),(444,34457559077345613054541842),(450,3357699280767241740306),(453,1666466560019808338),(456,827042477460491792596444201032),(466,1040455768401371274),(468,7121267441558950232111),(470,2810231495336879599422901300065623759734104239),(472,995413729243398294),(480,1049465169229701254),(483,3357685765020355543046),(485,842273747645841542),(487,1121520016703504534),(489,846779545691775003),(490,827043686533885362014318592070),(499,1630361895557636173),(503,1139547610761887925),(512,68010231737543660301041803),(515,9298240005715526811695),(534,279803768429039432424491483185),(535,74962256293718160435437736),(537,990912320115400731),(555,747788628630165314667079491631),(556,34458149440711615975153682),(557,1932103070188789786),(567,995415378779332754),(575,931043344366755122988932988980),(581,91282533294896196627071023),(582,8301994203254759858316),(587,9150593984536695742522),(612,11142914413086481973295),(616,85772108693537),(627,1085491220019675289),(632,136903761952921),(636,28715419697600355663151122),(650,5111781311528574055189794104524888),(652,1837537373954220104),(655,114852565094406981922807837),(656,108203325485551235583762519),(661,132505379938449),(663,1117027414004408500),(674,139104932995265),(675,1135030266232520860),(676,8486078801186734719064),(678,563013731606028348),(679,12618090910408166268998),(680,1585333595798208585),(681,100953940049925980071526414),(683,7505115550093248009750285254524978),(691,3837386676579804241942),(724,1044962122311188519),(746,9039918025895102906524),(752,517286689427102108695301729244003095109658),(768,13577366650331427610672),(769,62476251402708055010567876863376916520),(770,33853944816845430664527916),(771,37480722275694266527842348),(784,9298240007366338158752),(797,626472622208456073814322970781),(817,1139516820207960209),(829,921139219441970303187357696050),(830,599232500292505206097327055048),(834,4612194984016132948048),(839,138555110105300),(872,32340979549718945017839630),(876,106389936675054052161749017),(877,16443080872),(881,28992077918),(892,213856219643910),(893,13651153631026661179442),(894,216055242899462),(895,213308745809960),(896,9150666047630171045977),(897,224851335921670),(898,224853617901608),(899,284758551601769308144737239054),(900,13577366650333239574576),(901,309519165923712737481087778833),(902,2810167),(903,3547451),(904,2596457948433337590067969590444092),(905,3186967),(906,6936816843775835016753970621267974),(909,3514649),(911,16108036313),(912,3547421),(914,3350817),(915,216057524879400),(916,32038452888361113923944458),(917,3187015),(918,162181455118376),(919,32644945142686766466457614),(920,3252597),(922,138553095626845),(923,3350823),(924,218258695880776),(926,17531121683048928624328710),(927,3350827),(928,1445681871819456550),(931,20335034462),(932,2744623),(933,3547439),(934,9335174029561080512725),(935,3186995),(936,1121523315976298665),(937,289703359439220281805547921426),(938,1040450275608043655),(939,3383607),(941,28412708573288342992797710),(944,3547447),(945,1508732266602610702),(946,4722789854223926706202),(949,2842939),(950,13208332681418425950255),(951,136355079839911),(956,316949224343168704206558650393),(957,3547457),(959,3099395317538511470598),(960,1441220604597854256),(961,563003285842886688),(962,224306009833544),(963,8633913996085943459883),(964,1824024375511933004),(965,3187019),(967,316946806048848149575692058638),(970,22482518110),(971,3514703),(973,8302003221998886633617),(974,12322906983029065572432),(975,222108463186019),(976,8154433776310325674119),(977,2842967),(978,11179690730671198224406),(980,3514711),(983,2842959),(986,3514715),(988,623996742093032377856596476104),(991,1589841045326987352),(993,3514721),(994,11585118278274758623261),(995,41377110001486067257503549450413899808),(998,316946806196426614562297086022),(1000,2941263),(1001,118761685925911),(1004,297140370178357800864439525423),(1006,309521584070648513799190675530),(1007,3449191),(1009,3948044635120968810538),(1014,33853797224871843798024232),(1016,34714700495735221733825297156590293775344506044445),(1019,74961702814824861019668632),(1020,8892375597952793968813),(1021,316950433269082905973854011442),(1022,3416435),(1023,35063092006408789468790858),(1027,12765628835850292445210),(1029,11806492703664504045597),(1032,36574286124868479958515744),(1033,23287824478),(1036,576519582350270546),(1037,1085489020191482032),(1039,2596457948433337603579868051341372),(1040,8892326053408620945569),(1043,4722789856972772868128),(1044,3383667),(1045,27918336094),(1046,28186771550),(1047,28455207006),(1048,4722884453457749278807),(1049,36573880323514957748928556),(1051,702640713217089569),(1055,869290946961080477),(1066,4722789847626051567654),(1069,1094495120404390089),(1070,13208765064919227703399),(1072,7505377983709173572520184189345890),(1082,34156102444244243623182365),(1088,9335151500566149431469),(1104,233104854622302),(1105,9150639005139001606187),(1108,1008927826593251472),(1117,2596457950851484440261049218203698),(1136,119857236893723),(1171,1094495120471548102),(1172,1504264404458881094),(1173,14832836817),(1174,3383655),(1175,1085473624679514269),(1176,2941231),(1177,9150621011627119288416),(1178,9150621011629736509529),(1179,69518842983037269615321177),(1180,12550070355),(1181,9150666047626010296409),(1182,3449209),(1183,36574175471422335386771488),(1184,38690090862208707044180000),(1185,309521583996834513707028119632),(1186,8966176093294126874824),(1187,119311441690777),(1188,3383599),(1189,8486488680986473832648),(1190,27717009502),(1191,576527280542302296),(1192,614064203979932779571881672736),(1193,4722803383716452892704),(1194,36574286196931022469922886),(1196,131951059804241),(1197,3481959),(1198,38689869460746878073749542),(1199,576527279736995928),(1200,1855553423341944936),(1201,9150666051479267770566),(1202,7933045819780329840787),(1203,38690090848697360352673840),(1204,11142297321521979711530),(1206,28723642462),(1207,2744631),(1208,129204092354606),(1210,1085495067505336465),(1211,11142315338119512449038),(1213,34456378341592113233592338),(1214,1035943925054292115),(1215,21542994014),(1216,14020088512500382261301),(1217,132506722082992),(1218,13577348635934796931113),(1219,118211527385238),(1220,623996742093032377855321178280),(1221,126457864577158),(1222,1139543212648366288),(1223,1044962122311065775),(1224,851266649557827642),(1225,7969930299079226892424),(1226,103914385932352),(1227,36573585135081779058147353),(1228,3481935),(1229,1085491219751575712),(1230,15033958529),(1231,1364642369509048334),(1232,3449143),(1233,4722875442960161013792),(1234,120407060603014),(1235,3383643),(1237,3416379),(1238,1008911882130563130),(1239,138553499058305),(1240,1008926176184377434),(1241,316950432973840415854866948125),(1242,12322934004626560786446),(1243,3099395317540793450536),(1244,139103322218696),(1245,8486326530506415587462),(1246,3481903),(1247,37783396492985339442855968),(1248,3449175),(1249,15053101674829869383732),(1250,38689426680315922522431502),(1251,2810191),(1252,5111781311226121239389141825085612),(1253,1139516820342284448),(1254,1040432131183337622),(1255,3416445),(1256,869293696008708268),(1257,37782510954694209209499677),(1258,213310893555784),(1259,106114953085081),(1260,12953419929),(1261,986407080079573139),(1262,18136064257745605194104854),(1263,3383631),(1264,1139543211977187537),(1265,3416411),(1266,34760011924706101771681818),(1267,16912490617),(1268,1013431426219999344),(1269,136352327803005),(1270,16644571265),(1271,1117010363989803073),(1272,1139547611231748312),(1273,9335151509361906786461),(1274,16644833409),(1275,136355549806721),(1276,13208413754460270542886),(1277,136354475802753),(1278,85768014356507),(1279,1139543209829310624),(1280,4612194984015461744688),(1281,4722789871818260496410),(1282,1040432130981970062),(1283,8929260079443331440723),(1284,1134992872366907451),(1285,128650578813027),(1286,133056611278947),(1287,8634085096041432768608),(1288,66196252509633430609363084),(1289,1504261105521393734),(1290,842269899086766219),(1291,8892375605098747134086),(1292,972895731307430035),(1293,118211795427475),(1294,9150670557827942449320),(1295,132505715417264),(1296,3481969),(1297,1135030266030686301),(1298,94905289007684416478355482),(1299,11806492703663698739217),(1300,3449203),(1301,6494024117452704669832),(1302,1135037413930442924),(1303,9298244509318241452204),(1304,9298244509314483323049),(1305,8080646800016091431062),(1306,4612208486566060326944),(1308,1135011022429847708),(1309,693273021171880193123770572810),(1310,1918659564040838266886),(1311,32340684347767820887670790),(1313,1693419988130209817),(1314,138555109056627),(1315,1835103),(1316,11142315338119445266446),(1317,38688024574639534816624657),(1318,2535566148339252432687478650052622),(1319,8633913992245169733770),(1321,972895731106103367),(1322,11585073224686030372890),(1323,3121467),(1324,14020088509751603503133),(1325,11585073225236054728730),(1326,7969930299079226622057),(1327,3481963),(1328,103915594293390),(1329,13355929156955450859567),(1330,3416427),(1331,11437499296285878313007),(1332,109412029908202683451793455),(1333,38689574254271261716135983),(1334,1085497268072161425),(1335,32342381569822541354450958),(1336,132506722107501),(1337,132506722107441),(1338,8486515702034347999432),(1339,1058442681200525451),(1340,8634040080387332194393),(1341,14020088508102268911676),(1342,1013431426891849943),(1343,7084252354570109820987),(1344,118211594215559),(1345,7932924208295196156042),(1346,9150670557827942711496),(1347,134704738697416),(1348,123709622509772),(1349,136904298930380),(1350,136352328163480),(1351,70729023428980979902242951),(1352,9298280542513307254996),(1353,123709890977992),(1354,13872528070710125060121),(1355,8634112159971199967296),(1356,9187577558973267247304),(1357,1914089222441615402),(1359,138555110105305),(1360,106115020226720),(1361,17833685210871661313736710),(1362,58337054090517623562469515),(1364,132506252378321),(1365,123709555318944),(1367,123709823721632),(1368,3023163),(1369,74962256293718160435380270),(1370,138551351058529),(1371,968386083359498375),(1372,136905573990569),(1373,1013430876196315281),(1374,563016481593081944),(1375,4722803383716721393696),(1376,123709354016928),(1377,1139543209829392544),(1378,563003285842837578),(1379,1080987620124303517),(1380,1135037413930541228),(1381,7505387856700126030729720984199195),(1382,13356005721448725102666),(1383,109412682498185),(1384,1121528813870252208),(1385,436900845263912985),(1386,123709622419609),(1387,132502963167313),(1388,132505110650929),(1389,931027632500442595834974445600),(1390,9298244509318241820880),(1391,12765709902292852490266),(1392,316941969902793790644325449754),(1393,13577312604388260847663),(1394,1585329197751697440),(1395,576512433041326102),(1396,188569935560726),(1397,576510785049116686),(1398,1657386792527921249),(1399,61057026490673648194666635),(1400,1085494518957400233),(1401,1585333595798052896),(1402,8154037394664548139040),(1403,4722789854223926640666),(1406,38690238350587407785787421),(1407,76473708761179823231574216),(1408,4722929496601989464156),(1409,15200693646216236204092),(1410,9187577559523492823249),(1411,1013428677374058641),(1412,4722789853673566847002),(1413,1035946675981140168),(1414,4722789869067065245721),(1415,118761685926023),(1416,436899747295928345),(1417,34760417753075723381850138),(1418,123709823778849),(1419,118211594469465),(1420,75264635363109005894017224),(1421,1121520017039089872),(1422,4464634545523806421080),(1423,12618036868861905264722),(1424,130307229155533),(1425,11142315338119445266449),(1426,13208413754460270772294),(1427,136904701657257),(1428,13208386729564038815782),(1429,1044962122311319752),(1430,1121530463808970968),(1431,62128917282904),(1432,124524082223690521716064288),(1433,9187514500331140169928),(1434,62870046267194771252543623),(1435,123709555343393),(1436,61147003124512628533347499552801423432),(1437,4722803383716721328160),(1438,9298244509318241714380),(1439,1121528814205984976),(1440,106114416181401),(1441,1842040971433844776),(1442,9187573055923462799573),(1443,3210111812980367835146),(1444,869291496716894365),(1445,309519165813032273038830600224),(1446,119861331779735),(1447,3911169165215450349574),(1448,576519582283071502),(1449,1085491220019650705),(1450,123708816728209),(1451,544987236320804896),(1452,1085473625149415592),(1453,127558852591655),(1454,127000640020519),(1455,13577380161132188532753),(1456,76171514199766513923891408),(1457,316950432973898964300431056925),(1458,623996742093032377854448730280),(1459,1040449725516660871),(1460,9187573055923462873301),(1461,106114684551229),(1462,106113609998385),(1463,41875225666782005104206695762565955729),(1465,73148055835457595490033799),(1466,8560329705972183711912),(1467,34760565385583354886971479),(1468,136902151143596),(1469,16711688364),(1470,576512433712496672),(1471,9150521906047507890285),(1472,940907275311942854472238596145),(1473,60147527928094857838018574),(1474,63145348290971402350547985950191345693),(1475,1504264404458881038),(1476,792729753094414482),(1477,34760602292582301121052759),(1478,1080987619922960528),(1479,1058470170803388525),(1480,1855549574514278488),(1481,37783396497488939070218272),(1482,1085473625619144864),(1483,13577366650333239771233),(1484,15975443367817631907869),(1485,9187564043226314358984),(1487,3039579),(1488,106115489857585),(1489,118211594018951),(1490,128457260727661745998151750),(1491,127558852821031),(1492,127008760471591),(1493,139103053611165),(1494,37480832969660159670714408),(1495,503678057627796674783938580335646133010491),(1496,1441205211435073561),(1497,114852565094406983399596124),(1499,856719797112265680849350508615),(1500,8929206035155875692742),(1501,1085494518957547718),(1502,1085494518957662409),(1503,12766097210211606159386),(1504,1085473625686147217),(1505,9187573052624927908041),(1506,132506990485703),(1507,132506990485680),(1508,972895730301067417),(1509,1504253958830006342),(1510,968389381894381703),(1511,1040449725516931207),(1512,118761685434439),(1513,198465338834984),(1514,127008761258150),(1515,1040450275608019079),(1516,968390481809039495),(1517,1855553419583291424),(1518,1085491220020101280),(1519,11806479219254303875113),(1520,4612109392530448449568),(1521,1085495067505197165),(1522,7708107968796173888456230609363004),(1523,13577366650333038387277),(1524,1085491220020125856),(1525,1089990971021205705),(1526,8929264583050610270409),(1527,9298244509318174744777),(1528,1666447872617250931),(1529,871568124268244830591187165278),(1530,121510733349021),(1531,8929061901822569136274),(1532,9187564032779745624237),(1533,136903762043084),(1534,1040450275608289415),(1535,1044962122311344342),(1536,9298280542513307295960),(1537,76171514204273961841959128),(1538,9298280542513911234761),(1539,9187564045425740357849),(1540,1085497818096238769),(1541,11806492736650255753248),(1542,11806479192865622065184),(1543,1135044011537080521),(1544,4722888963654916227154),(1545,38689906390266022139248722),(1546,111229698818183583327068231),(1547,842273746773524627),(1548,9150422813659485626426),(1549,623997044361407791259610415304),(1550,139100905865373),(1551,12618090917005437370455),(1552,9150548930945954291766),(1553,132506990280785),(1554,8892393620597372199057),(1555,41377110001486067257503549450413891616),(1556,53199119357155448965939336),(1557,921139219441970303187357958226),(1558,56825896802486888877424785),(1559,13651153627726985224245),(1560,14020088512500852293692),(1561,139101174472872),(1562,1842034374364004401),(1563,13208413748962376736809),(1564,1094493471136735379),(1565,9298244509318241714379),(1566,111829918476942290041921591),(1567,7707912406611942490279523723739196),(1569,1085497268072095913),(1571,13208332681419164295238),(1572,1089990971155439762),(1573,9150666051479267909830),(1574,100067437764751),(1575,316949224232501754411876884512),(1576,12618090910408166268950),(1577,968382784086392978),(1578,232760536037143348928926007322),(1580,747786514375139103323181146126),(1581,1139547610023592096),(1582,9335174027911947329752),(1583,2974031),(1584,238047958712342),(1585,8892375600151817486536),(1586,284754017687187866719820660761),(1587,34758831188952051053969430),(1588,1121528813870399686),(1589,1121523865262686420),(1590,9187582063123053093072),(1591,4722875446808653054000),(1592,37783396502006285545832488),(1593,104575551798932480008347677),(1594,972895730300936330),(1595,114852675792881974466011165),(1596,1558304301117038618),(1597,123155772473377),(1598,4464548966684519170080),(1600,11806479223652350337056),(1601,1747432393037717551),(1602,123709890822301),(1603,11806492703664504217632),(1604,309514329703889416103032922159),(1605,792729752825897095),(1606,940873120095347694267317887035),(1607,1085463728873414798),(1608,1085463729074946190),(1609,1085463728604979342),(1610,106115489988641),(1611,1044962122311000233),(1612,132502963200081),(1613,1630361895557619754),(1614,27506309415048039130251290),(1615,106114483200145),(1616,106115557032093),(1617,1040428282691272873),(1618,106115557187752),(1620,96218677100583),(1621,85771571437601),(1622,85770296074299),(1624,1634898480936575074),(1625,13651113095330338922551),(1626,9150670557827942441133),(1627,1950085030084952078),(1628,130304208887976),(1629,98416425255046),(1630,114852675792886373519163437),(1631,1035946125889290374),(1632,8486488680432355401862),(1633,70730278001252019729547402),(1634,8523413684433464967302),(1635,8634085135073625366571),(1636,1040449725651321031),(1637,74962293182682366792278184),(1638,599232499111764944048062873734),(1639,4612109392530448465962),(1640,31131758528153741401669642),(1641,13651113095330943262802),(1642,96723363782131356625494064),(1643,1878064824006098994),(1645,1396179110363324454),(1646,128107534688406),(1647,777520040665260331767813251119),(1648,75264635255000071962632344),(1649,231450889043990),(1650,599232499111764944048062873743),(1651,118207567044679),(1652,127008760782983),(1653,13872528072909484089448),(1654,1121528813870399654),(1656,1121528814205796553),(1657,9664061455),(1658,16711884895),(1659,1504258906229702670),(1661,4722789847075960176654),(1662,1008885488952279121),(1663,114856807877074631747526716),(1664,73146875099735434166681735),(1665,4612208486566060097565),(1667,1562800753113382926),(1669,56826413423925238221193362),(1670,15435751495),(1671,13577452226972899672112),(1672,851283145722814630),(1673,1040455773099180166),(1674,1035945574924869696),(1675,11745444009),(1676,127008760193063),(1677,65289410570967669760229511),(1678,6862977020473640075402),(1679,103367622153040726390923346),(1680,9335169526511208620205),(1681,9298172442926029996188),(1683,123159598211216),(1685,9150566928848098377817),(1686,9150634525731381903510),(1687,1085495068646342832),(1688,1558304301049856026),(1689,4237642543515028428393852329292736487647207468),(1690,111829881506892948957519927),(1691,623994323503451316510686150800),(1692,8301958174457740894356),(1693,8966153565944704819334),(1694,968374537145409671),(1695,58491143595840570179890746128945889312),(1696,623991297499098549949783703596),(1697,73148645725928042867335277),(1699,76170628652458287555674268),(1700,56826413423925238221193367),(1701,842269348727054478),(1702,1135028616763613340),(1703,128651249983597),(1704,123709823385689),(1705,623994626140594960057253593254),(1706,7969961829223346929810),(1707,1040455770549117063),(1708,96217066512527),(1709,127558852501670),(1710,123709286916241),(1711,1085466478122492072),(1712,132503232192687),(1713,1062978720112394410),(1714,128655344132265),(1715,13577348635934797389872),(1716,132503232192657),(1717,65289410570967669760229521),(1718,3247018815225808371782),(1719,115462009700447),(1720,1121528814205984944),(1721,136905372598441),(1723,1085491220020134100),(1724,62480206769690003587344522273075240992),(1725,9298280541963685331113),(1726,83571004678233),(1727,13208337187767973240879),(1728,70428415436174596618125454),(1729,131955691233424),(1730,73148498570859702062825606),(1731,1135035757280059467),(1732,1532018),(1733,1085481873164337325),(1734,8302021236950171861131),(1735,1049465171511795922),(1736,96768768655499),(1737,9297861642867312123931),(1738,626471413208890032881357258924),(1739,8486475169636828758150),(1740,117655865139289),(1741,100615448084504),(1742,1085491218744606873),(1743,132504104632497),(1744,1085491219280551951),(1745,136902151078056),(1746,1925234),(1747,563016481660272734),(1748,896308694488260742),(1749,123154966519841),(1750,106114953126033),(1751,1013428127618662560),(1752,123158188392481),(1753,128106460790951),(1754,1134986279256858705),(1755,8043483056850581823569),(1756,1067481767030907018),(1757,8744810635517526139046),(1758,792729752825946256),(1760,12953510060),(1761,5111721873478627369941551391653920),(1762,96768767614991),(1763,119860794843274),(1764,9298244509314483322985),(1765,1135033558256771143),(1766,941340842404167814),(1767,74962293209700666021634215),(1768,792729752825888902),(1769,7084252339176946802713),(1770,792729752087707787),(1771,16242204843),(1772,9150666051479267508390),(1773,106113677393936),(1774,106113677533265),(1776,9298275989428407902297),(1778,9150675058121249792105),(1779,9150639029324163661929),(1784,9150688575523980214422),(1785,1058442681200779430),(1786,1013431426757615773),(1787,842273747646120104),(1788,1135041812513841332),(1789,9298249016208954138736),(1791,12953419896),(1792,9150404784419448447030),(1793,13872528070710125273191),(1794,1094495120471548039),(1795,34155253799430815851380785),(1796,10403111055),(1797,85770296336475),(1799,118209782145048),(1800,1878064824006230066),(1801,131951059410991),(1802,4612231017210527318076),(1804,1040437628540108969),(1805,1990762),(1806,933994),(1807,1396179110363324438),(1808,9298167937122211668057),(1809,75264524642109965081100456),(1810,8486484121854260568154),(1811,1008926170479853643),(1812,1085484072456224913),(1813,1139534415280013472),(1814,869298093920878737),(1815,972895731106341011),(1816,96768767647783),(1818,4612194984015461482513),(1819,6936696433977169379421),(1820,238047958810662),(1821,1824026575072108616),(1822,940873120095325166373375016993),(1823,1679904787778666545),(1825,98967926202513),(1826,1794154),(1827,37783396502000237560561704),(1828,15053088161831360036940),(1829,1044962122311319761),(1830,10847144907794660253719),(1831,842259452384067718),(1832,56825417187140972093513867),(1833,6125540256393235927987932551790632),(1834,1040455773099180175),(1835,1914089222441812010),(1836,106390084321065885076029457),(1837,4722875442960160981024),(1838,623997044324487282614945054891),(1839,76171219020334484220641449),(1840,1085497267669303441),(1841,123705595469969),(1842,1657386792259166225),(1843,9187573055923462873297),(1845,106114617417881),(1846,792729753094307879),(1847,1013428677642551441),(1848,7121240444704224657556),(1849,1049465169229701263),(1851,12765583798204147130397),(1852,1121528813467541680),(1853,1121528813467697312),(1854,123709823328401),(1855,38689869402176441069002778),(1856,14314948153214964662301),(1857,1693419988130340967),(1858,38689205319406831364472861),(1859,891425031574052344718489354278),(1860,1085489020795486384),(1861,1121528812594897041),(1862,9187564039926302974112),(1863,1121520016233332893),(1864,11142099159290017587238),(1867,3367567710852568978379504140460612707462299658),(1868,1139543210835968173),(1869,11585037196439035723823),(1871,13651108587333000773682),(1872,8633913992795529773222),(1873,1139544861981777981),(1874,100615582834826),(1875,16980459747),(1876,13429788193594314154028),(1877,1085494517279621265),(1878,1010270902270517682980094640178),(1879,7261399777570449922909246547361830),(1880,1085495617529675945),(1881,1121520017038999712),(1882,1139534415615631505),(1883,9187564039927443488925),(1884,9187491975182486315153),(1885,7121289988149154676881),(1886,9334921794992437723281),(1888,1360122824748253201),(1889,111830250545370408986271794),(1891,103916399558813),(1892,127558851551271),(1893,96768164479022),(1894,66497856824778177679360139),(1895,13208332681419566800943),(1896,1121528813870096557),(1897,4722789856971900321809),(1898,1080987064529297504),(1899,788225053955334286),(1900,83568722632727),(1901,824254950418817166),(1902,70126220951324129169359015),(1903,864770297587687439),(1904,4722929491653448917074),(1905,105560699969583),(1906,66800715464475091397607563),(1907,200662080110598),(1908,1008923977161121878),(1909,255044061059643067450268180494),(1910,316950432936946910113449615386),(1911,38689205319406831163146266),(1912,76472675437228434505547921),(1913,119857237680263),(1914,6493974569610130817105),(1915,37782510950181813489213480),(1916,119859250946183),(1917,66498483964537087903039633),(1918,66196547657538609962229900),(1919,76472675473257231524511897),(1920,4464621024277013323808),(1923,126447528566823),(1924,13872496536165609562177),(1925,136900741759129),(1927,9298244509318241558704),(1928,9298212975316300472413),(1929,41875144472763757057525538908229812372),(1930,13356496611058255355951),(1931,1824007880823758854),(1932,284752506234715910802440798214),(1933,7084252339178893434944),(1934,1085495066498539680),(1935,104576031423285595711160331),(1936,98967926169768),(1938,108203104088588605979025455),(1939,846821717517667809981486530647),(1940,13873086586883712901224),(1941,8633945489401927565418),(1942,4722911482202741784663),(1943,931005871798913197878790750314),(1944,931005871798895159291025457210),(1945,15975961310911032246286),(1946,869298093987930257),(1948,623968933220035436400249339936),(1949,138554572284001),(1950,8855491099955487432747),(1952,13577938607485915627568),(1953,623994322211679260863409545230),(1955,15200680128819680215100),(1956,109412029912708484048576559),(1957,869297544030847121),(1958,83569393803297),(1960,85772108308513),(1961,9150422813660022513722),(1962,9298167940976811344081),(1964,968374535333232778),(1965,15827824379233628250134),(1966,83572548182049),(1968,465519862336850895076083253388),(1969,1085473625686122641),(1971,990912328638873675),(1973,9298212957725321977899),(1974,599232500034174211926862971030),(1975,1139543212782264497),(1976,1049409090042445912),(1977,4722911480553876996184),(1978,1990746),(1979,9298244509318174482601),(1981,11585257889863274291250),(1983,16106922065),(1984,4722875446808451342353),(1987,386269634491115604153870016554),(1989,38690238436166247341867100),(1990,37783396492999085888618584),(1992,435805674616520401644369838214),(1993,1116971880478531599),(1995,174245343505410953197289634620480342679599),(1998,1925178),(1999,83571004612695),(2003,2072666),(2007,123705326968925),(2008,1013424279059169433),(2009,1013430323420274833),(2011,1990714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fc74c80211b99 0x65c2d78d910482 0x6ac13981b905be 0x35435482e50b1e) (w 0xa6014819d0d56 0x364206ac58310c1 0x1dc53b419d835a 0x7362d98cea8357)) (q (w 0x378449d880d10ce 0x14544a684cf126a 0x93e07689da8493 0x223215cc42719ed) (w 0x5a441e42e79e9a 0x22e40b58856883f 0x21941978bb08efb 0x396c46b891f118a))) (q (q (w 0x26ea3d6c94d0ee2 0x922425c2a701da 0x1eb2124c6b50ab2 0x1eb6124802905ce) (w 0x15745f08c811869 0x20745f38be50f0a 0xcbc4a68a210ee2 0x24ec49b88591142)) (q (w 0x13142658f531bc2 0xa412487ad099e 0x70c60b42498ab2 0x3e3444f41c381c6) (w 0x1eb644c88951136 0x3ac2588bf11375 0x237446c88cd0cd6 0x2362471c4bd096e)))) (q (q (q (w 0x73646988dd039a 0x2f9c4868e071acd 0x1314349866b1a86 0x37946d348e78996) (w 0x30d428c8bb2922b 0x239c48a836b1e5e 0x1fcc3b884cb1902 0x24564a6881d101a)) (q (w 0x246406ac0eb01a9 0x245448889231c42 0xa42ac86b9039a 0x1ff44a6880d096e) (w 0x245641687df1056 0x3cba473c67511cd 0x20343f988e71f16 0x15740e6889f129a))) (q (q (w 0x245435c894d101a 0x112460948e78052 0x1ae407584b11226 0x242c6fd891b0e02) (w 0x15643d684b711ce 0x231a380c6b50492 0x19ac473c367065e 0x1b3428d89b6922b)) (q (w 0x2f845ef832f04b2 0x131464089151e62 0x207440687710996 0x2e45fb4937929a) (w 0x19ac71e493b85ba 0x23044868937065e 0x1f7c0e689f91222 0x2534416880d103a))))) (q (q (q (q (w 0x24ec0cc84b30706 0x223c07584b70962 0x1eb41248029097a 0x153447a41cd8e02) (w 0xcbc4ae89130d6e 0x242c4628dfb1236 0x6640e688d7123e 0x12c425983831276)) (q (w 0x12dc25e888f01d6 0x1c0412480290f5a 0x22542d98c6e839b 0x246e2a488988f5b) (w 0x23744678ee111a9 0x1e1461a836a926f 0x255e64085b317ce 0x2424197851114f5))) (q (q (w 0x225a4b5c8c111e2 0x16cc4ab85630d0a 0x1dc43f9881d12d6 0x255e26584c5129a) (w 0x25b43cb84271425 0x24dc4ab891911f6 0x12cc1c184490d62 0x223c07584b108ca)) (q (w 0x73448d84b7097a 0x24de01482490e02 0x1a4c36785df0b2d 0x20b42a6881d0fbe) (w 0x1ac44898ac5129a 0x231447a832f0a22 0x24dc46b891f1216 0x12cc22484650706)))) (q (q (q (w 0x12f444780eb0962 0x1c040e6891b096e 0xda20e6c0290492 0x2eac77842498e82) (w 0x223412a87ac8e03 0x107c42c4741910e 0x1d060148740883f 0x2eac778835902a1)) (q (w 0x30c1acc033006a 0x12f4258888e8f5b 0x2dc72d891b896e 0x1d0444c4937815e) (w 0xadc71f847e8e83 0x192c34b836706d6 0x16cc4fc819917ee 0x383c2598383112a))) (q (q (w 0x12dc25e84cf111e 0x20343b880071cb6 0x1afc41687df129a 0x7343578029111a) (w 0xe6c4c38096856f 0x12cc42e893a88ff 0x223c0768c391236 0x2472d84b7097a)) (q (w 0x53242ec82d0fbe 0x30b4422495782e2 0x65c43d8261064e 0xb8473b836b06ce) (w 0x6b447887710f6a 0x2b4233894d12da 0x30e448d893b0892 0x12f449a888f01d6)))))) (q (q (q (q (q (w 0x244608e5b096e 0xa4357885d11a6 0xadc3a081cd0ab2 0x217678d88ce815b) (w 0xadc05689370011 0x22340b2886c815b 0xafc0ac8e51056f 0x3dca157c2af057a)) (q (w 0x65a49ac88f097a 0x12cc380c4e10e02 0x6640d6859b0706 0xadc2ac8db102b2) (w 0x11fa49bc2e701d6 0x158c2598635048a 0x24d40758f73096e 0xb9c2d9894d0fe6))) (q (q (w 0x36c415b805f00ee 0x2444a855902b2 0x246c61c893a88ff 0xb847b98937096e) (w 0x16cc41687df126a 0x225401482e701c6 0x734014847f0d5e 0x233a0e6c0ad0e82)) (q (w 0x166a23fc8d5100e 0x18d41c182451cda 0x3dcc25b85630966 0x1fcc3ef893501d6) (w 0xb9c2d9894d105a 0x158e0288057112a 0x152249ace4f056d 0x2405780b71236)))) (q (q (q (w 0x1d0401481cd0ac6 0xcac41940ad815a 0x1dc45d88c8712be 0x2b444c41cd929a) (w 0x2efc65f40ad913a 0x2afc0af84fe8a93 0xc220afc96d0f6a 0x2ec0d682c3021e)) (q (w 0xaa42348c3905ba 0x1ebc509430981da 0x1d0625b87d28ac7 0x1f4e33386a9153d) (w 0x223c44d84bd1061 0x1ad449bc8951122 0xdf42418d9692d7 0x383c430448388e2))) (q (q (w 0x28a425b84cf10c3 0x28344168abf0fbe 0x25ce44a86b91136 0x25ac4b986af0e69) (w 0x1dc647496b8d6a 0x235406a885892e7 0x12ca4bcc8d311b2 0x238c42c49879b0a)) (q (w 0x114474f48e3899e 0x14441088b3a9353 0x236455e88dc8423 0xdac106836693b7) (w 0x1dc428789231a82 0x2afc3c1895f129e 0x23524edc9db129a 0x28de46988d912ba))))) (q (q (q (q (w 0x25fc1b58245142d 0x372c2a7497f946e 0x222a50bc7a91246 0x7364468853039a) (w 0x133c70789871235 0x120c65f4987896e 0x226a520ce0f0907 0x25b43d48a51983e)) (q (w 0x29de44784bd112a 0x143407581cd1129 0x7362418abf0a1e 0x1c4c38a77000e) (w 0x261e014896b14ee 0x29de48c8f111919 0x227a54ec783113d 0x2a9e3c18a9f8d52))) (q (q (w 0x225a556c88f097a 0x2bfc1c04af99032 0x2bfe25e8a9c95f7 0x383c48d844915f1) (w 0x2a7444f8511099e 0x261c3548aff111e 0x6724c3c9870d62 0xe7c3a9419d84de)) (q (w 0x11442a7865b1822 0x20b4514896d0f52 0x3b44be8cbe8ea7 0x143c3a9888f15ff) (w 0xb242b4856d0a1a 0x160c04e894d0f76 0x125a3a9c8c11186 0x1d4c25b84cf10c2)))) (q (q (q (w 0x20b451487df0ab2 0x230446185830012 0x29444474753918e 0x3c7a430c96d0f52) (w 0xe7c4ea86f90246 0x274628854f002a 0x244868a071212 0x1ed43d4888f10c2)) (q (w 0x15b44c3875312da 0x1eec2b4850f0a1a 0x222a7c96b129a 0x153e4c3854f15fe) (w 0x383c2598f6d1235 0x12f42678753911e 0x153e4b5854f096e 0x1f4c61c4861955a))) (q (q (w 0x218400482a912fa 0x153e2a7858b130e 0x12f44b68783142d 0x133c25b86ab0ea6) (w 0x153c4b586ab153a 0x234a2a7c54f0d62 0x226c20c883115b6 0x25344a98771101a)) (q (w 0xa444784bd015a 0x1f4e01489da8ea7 0x2b6a430cd410d39 0x254c3b8880d0832) (w 0xa445c890d929a 0x2b2c23f4a17815a 0x160c65f8449079a 0x1ed4076802911aa))))))) (q (q (q (q (q (q (w 0x29944168a2912da 0x29cc1b5447f9056 0x32fc49d81ad1a5a 0x11fc46c4a5181da) (w 0x1dc420c8a5111a6 0x285c355894d12a6 0x2b401480090fa6 0x25ac4c3854f0ea6)) (q (w 0x9a4307864288ff 0x257417088c3032e 0x23044638f531316 0xcbc48847d38706) (w 0x28dc53b836712ba 0x84250bc81d0ee2 0x20ca108c94d103a 0xd9c106830f1dde))) (q (q (w 0xa4410888dd06d6 0x13142cd86930cb2 0x1f7c4a687710996 0x2442106c82d1452) (w 0x177410688d31816 0xa44a68771142e 0x12dc25983830c46 0x273c61f420d81da)) (q (w 0xd9c0cb877304d2 0x262c288832f05c2 0x83446c892310ce 0x12cc26780ad0052) (w 0x25fa106c0ed096e 0x1dbc3e9820d0d56 0x24ec1c18199035a 0x12dc48d84b30892)))) (q (q (q (w 0x1d4c00480ed08fe 0x153c4c3896b0052 0x846553820d815a 0x842184c3090011) (w 0x834184888f097a 0x83601489870a9e 0x12f4014890d119d 0x8ea108c0ad111e)) (q (w 0x3222184c26f035a 0x2f846408e150996 0x25343b8832f157a 0x11fe0758482861f) (w 0x203423f8d2b1af1 0x233c056894d0ee2 0x834448454f8052 0x1d4e1978b7c841b))) (q (q (w 0x22f446786a911f6 0x234c60988d48edf 0x23a455e88ec8ee7 0x3546f047d3893e) (w 0x35648889231232 0x179a474c6bb0419 0x7ac20c85b114e2 0x23544a986950b06)) (q (w 0x28a453286b711c6 0x19ac416882b101a 0x22e446c88dd129a 0x227a471c88711a6) (w 0x2afc5d8894f0d8a 0x219a486c94d0ee2 0x215c435896b861e 0x3222486c0eb121a))))) (q (q (q (q (w 0x23044888c0d1902 0x231c66988c292ff 0x2454366832f1182 0x160c18788c2930f) (w 0x1d4c463430f8caa 0x262c187897e9317 0x1dc42658915130e 0x20b4514894d103a)) (q (w 0x34c48687d2861f 0x1424224897d199a 0x142c4b687a9110e 0x3dc461d47d3957e) (w 0x238c4a984190fa6 0x23a410686b7015a 0x25ac6f047d38052 0x93c66680eb1ea6))) (q (q (w 0x12dc25e84cf111e 0xa444388e30fa6 0x1f4e474820d015a 0x11242d88c3b0a11) (w 0x142c20c8c110d2a 0x2afc4a98583101a 0x234c35b88d5129a 0x1dca471c8dd0cd6)) (q (w 0x3ac48d84490d6e 0x12f4267888f10b2 0x236446e866b11c6 0x1dc455e88e68ee7) (w 0x8344748773129a 0x2182471c029015a 0x36d413a89c90412 0x160c28484491822)))) (q (q (q (w 0x253440689111232 0x1a52473c3eb0a16 0x17ac2d8820b10c2 0x239c1e28c3b0bca) (w 0x2034532841907d6 0x20ac55f89530b06 0x24444918919129a 0x23a43e986b711c6)) (q (w 0x222a430c0ad041a 0x16c11f824517c2 0x3ac7a948e380aa 0x1b34224832f1236) (w 0x245425e888f130e 0xf540758bd08d9b 0x177c36548e790c6 0x160c4608391065e))) (q (q (w 0x2754395878b11ce 0x1e5c4a6881d1822 0x17d450e45df92da 0xcbc5f086cb048a) (w 0x142422485df118e 0x1b34285855b0a36 0x13dc48a88e30d6e 0x67426584c5099e)) (q (w 0x28a44a6881d0ee2 0x12dc1278009105a 0x1dcc43084bd111e 0x2b410688e90fa6) (w 0x28a406a45df8052 0x1adc41685df0fbe 0x218425b84bd111e 0x1ab410640d5841a)))))) (q (q (q (q (q (w 0x35610686b301aa 0xde2e980370785 0x133c4478d9b0961 0x23ea106c4b7097a) (w 0xf0e4ed88f7157a 0x83444780b71481 0xa41e184bd099e 0x25cc79c420d81aa)) (q (w 0x133c520888e8787 0x4cc00445d3897a 0x147443941318262 0x2bf443e413391ba) (w 0x282457b81eb1ed6 0x15646e18abf0266 0x177c1e188868bbf 0xf0e08b8057025a))) (q (q (w 0x1dc40998a0906cd 0x15644a68dc3157e 0x4c41e180090252 0x235477688728267) (w 0x2bda1e1c8b911ba 0xc3c4658f6b1412 0x9141b5430f8786 0xc3c44389791712)) (q (w 0x1f7c514891b0892 0x25344168d9b0ee2 0x223c26784b7022e 0x4b40148057097a) (w 0x12dc25e888f049e 0x12f4447824f0012 0x8340988133096e 0x4c606a80ad0052)))) (q (q (q (w 0x4c609886b70419 0x201c79341338d5e 0x844106c89b08a2 0x1ea406a8117111e) (w 0x732108c96d0f6a 0x8442a781330052 0x2bc65f41338ba6 0x1ea410641cd816e)) (q (w 0x45c448896d0f6a 0x4cc05780b71236 0x2dc65f888f01aa 0x1aac06a8133015e) (w 0x4c609886ad0262 0x2a9c3b741338d6a 0x4c4014888f097a 0x2a9c44841338266))) (q (q (w 0x144454f420d8262 0x35408b8e0f02be 0x133c09888910266 0x35609886b3041a) (w 0x2c2a098c0b7197d 0x5ac41a41338912 0x31e444b415f82da 0x2254418889a841b)) (q (w 0x291460842119122 0x2914197854c861f 0x226c446889f1116 0x11fc17343c39122) (w 0xb84175870088ff 0x30c0758359022a 0x24dc23f884b0786 0xa41738db1056e))))) (q (q (q (q (w 0xd6606a81590ab2 0x153e15b812b1269 0x24dc075813108fd 0x354014835905ce) (w 0xd6635488dc8263 0x11fe2ff883312bd 0x18140d282471d21 0x11fc1c485510e2a)) (q (w 0x1b3c33a867307da 0x227c2b2832f0a9a 0x253440e87bb0e6a 0x1b8c3a5882d1382) (w 0x1aa444884bd007a 0xb24447888d1116 0x225417380f70c46 0x14442a4447f8052))) (q (q (w 0x3a5a1acc3590a93 0xcbc0f58a6b0bfe 0x1b3c09086751c36 0x227c19785490a9a) (w 0x253440e864b0e6a 0x20ac4f186e30e96 0x222c3548891007a 0x11fc075888d0a93)) (q (w 0xb9c05682c90012 0x154601480d5112a 0x11242348d1f111d 0xaa407180c30176) (w 0x1ad441689c10aa2 0x221c17382b7112a 0x154609880d50052 0x3ac0148359119d)))) (q (q (q (w 0x2423f80eb0a92 0xb9c08b80ad0592 0x153c44a882b13c6 0x26ea1acc02901aa) (w 0x221c1ac80b5015e 0x26ea098c1310aa2 0x193434c435981d6 0x127438a81a50b3a)) (q (w 0x69601e84bd0712 0x1f7c0d28359111d 0x2534416880d1382 0x2435d82af1136) (w 0x3dc2ac8db10592 0x4c4443889505ce 0xb9a0d2c02901aa 0x3e5c72241c38386))) (q (q (w 0x2034522889f0d2a 0x12f44458887129a 0xabc660888e855f 0x38c0e1889b0d5a) (w 0x4c444a82e7034a 0x4c4359802901aa 0xa409882b7134a 0x160c64d413181aa)) (q (w 0x225c5068c9a834b 0x1aa451741c39122 0x17644158a650386 0x28ac0f081f7006a) (w 0x5640ce89730356 0x36c413a889505ce 0xc3a0cec5590052 0x2ec224889b141a)))))))) (q (q (q (q (q (q (q (w 0x225435c82a70d5e 0xb9c00480c301c6 0x11245d741ab856e 0x225c5068cbf079a) (w 0x278c53289370d56 0x20b441583c31452 0x2244173800901c6 0x6740d5888b1136)) (q (w 0x2b406a8131112a 0x176432141ab8052 0x53c2a1837b07f2 0x2dbc1ae80650442) (w 0xb7423181ad05c2 0x1aa435a82a90176 0x2407180c30356 0x36c415b8275033a))) (q (q (w 0x5642ac802905ce 0x676056813101aa 0x20dc43981631079 0x6ae6ea800882c7) (w 0x20ca0e1c211111d 0x19cc2b28adf07ca 0x257c3dd89e30cea 0x14444a6882b129e)) (q (w 0x224444f81970412 0x1aa416e81ad05c2 0x2dc48d8cbf0386 0x9d40d580b5015e) (w 0x45c1738db1112a 0x3542ac8029033a 0x38a20cec0ad0262 0x28ac77e8097006a)))) (q (q (q (w 0x9d44b9805f00ee 0x70e5228f2c8357 0x1ab40e18cbf111d 0x6ac004889b01c6) (w 0x15646d882b702b2 0x674056813105ce 0x223a0e1c02901aa 0x70c2248467163e)) (q (w 0x6ac004882d1382 0x36c415b889502b2 0x2b409882e70ab2 0x70e01480d5033a) (w 0x70c25b824f1b31 0x36c415b81ab0012 0x2b40ac82e70ab2 0xa406a8131033a))) (q (q (w 0x11ac15480ba8387 0x2407180c30386 0x4c40ac80ad0356 0xadc2ac8db105ce) (w 0x269401480d5033a 0xa406a819d056e 0x4c62298f1881ab 0x1adc5fb801d149d)) (q (w 0x1400186b30d76 0x291c26d8bfc833b 0x35dc3568c1a8357 0x11741ca83810a4a) (w 0x6ac2588e050966 0x291c09d80ef09b6 0x70e2aa88908357 0xa6c18d41ab8356))))) (q (q (q (q (w 0xcd419889ab19a2 0x25dc36883d10e86 0x1c1c0f5858314de 0x12cc22e8bd88423) (w 0xabe5238a89161e 0x101a187c93f1131 0xc3c0ac857b0f36 0x101a187ca47096e)) (q (w 0x291c187888d1576 0x15dc6ae8406861f 0x22740778a47061e 0x221c44a837f0356) (w 0x1ab415785251a02 0x4ec0778005148e 0x20ca187c6bb0d66 0x3dac445867303c6))) (q (q (w 0x24f411686990d3a 0xdac3b887751292 0x65c1588373111a 0x260c54282450c2e) (w 0x2fdc0cc81b31a5a 0x225444e80050dc2 0x12dc21a83e306f6 0x1acc3568bdd02b2)) (q (w 0x14941bf8d770356 0x4ec52380ef055e 0x26fa0d5c30f110e 0x226c44f886d067e) (w 0x6ae35d81aa8367 0x6760d581b70339 0xe5c232858f0b5d 0x4ec0ce81bd179e)))) (q (q (q (w 0x2dca0cec1c30d6e 0x1acc0e141ab800a 0xc3e0768cc0855f 0x1a541c18449162d) (w 0x20a449e8b2519a6 0x1b8440e8823125a 0xcd65d985b30b06 0x306a1acc44919a5)) (q (w 0x19ac19a43c39296 0xd661ac84ac866b 0x12dc4aa840b0fb9 0xd62205c66b0b06) (w 0x1f343f983831052 0x102c2bb84190c5a 0x19ac19a85f70a16 0x227c44e85b30b06))) (q (q (w 0x225444c88971136 0xabc52386e10276 0xf0a1acc6ad0d6e 0x14146c743c38d5a) (w 0x303c54885770817 0x4ec67a83c306fa 0xabc52386ad06b2 0x303c22342af8386)) (q (w 0x8d411b805c86b3 0x129c6668bf71392 0x222a11bc3d71b1a 0x2d94122886d0422) (w 0xabc0c182e519e6 0x226c44b8895148e 0xeb444381c30d66 0x45c09681b3111a)))))) (q (q (q (q (q (w 0x12dc44e82af046e 0x67418780091512 0x70c3598a4702b2 0x185c20186bb0276) (w 0x2a2457d8a850c1a 0x15dc2bd84d309b2 0x70c52382af1636 0x363c56e42118276)) (q (w 0x149454486b70a0a 0xabc0e182110a4e 0x252a108c13b148e 0x4ec0e18aa91512) (w 0xabc10884350876 0x101c5594211948e 0x1acc2c786bb05ca 0x8de1088a470306))) (q (q (w 0x226c4df832f1115 0x8dc44686b30d76 0x12dc44e86ad113e 0x291c2bb857b02b2) (w 0x141425642378d6e 0xeb61c08393055f 0x8dc29285231512 0x8de09d8211148e)) (q (w 0xe4c2e589271801 0x149c29285230702 0x291c11b84db1636 0x8de0e1813b0422) (w 0x784322840300b9 0x1d2c1188233048a 0x16942d88695102e 0x22743708d8d094a)))) (q (q (q (w 0x2a241eb84b71636 0x844523813b0aee 0x222a1e1c1c3046e 0x1d0c4e786cb195a) (w 0x17d432382450462 0x1346b784050b46 0x1f467983c30a0e 0x2fdc0cc81b9110e)) (q (w 0x19ac370800707ae 0x1adc2c7889b113e 0x22740d9888d0306 0x2a243568159096e) (w 0x70c35d8b1b0aee 0x8dc108813b17d2 0xdcc32343c3948e 0xdcc6c5819688c7))) (q (q (w 0x118c2d182dd0546 0xf0c00484671ade 0x56444e81b3111a 0x2a2435684b717d2) (w 0x4ec58d819d0aee 0x291c35b858f15e2 0x6ce11b82110386 0x33cc0f5874b0465)) (q (w 0xa8e34a8887102e 0x16bc2d881990372 0x60c0d984a90b4a 0x222c5c9888d02f6) (w 0x1aec35b88970b1e 0x12dc5f481590dc2 0x15dc356889f0cd6 0x22740e182370422))))) (q (q (q (q (w 0x226c09d8a471636 0x62a0d9c1c30d66 0x8dc0e181b30a4e 0x12c20c5c211148e) (w 0x10ec1c0845d05b2 0x4ec21a8a890386 0x3d9a0d9c18b148e 0x277c5128411022e)) (q (w 0x3ca440b880d0e1e 0x36444438da110da 0x6cc2d385b10c7a 0x1064370818505d2) (w 0x15e412780090882 0xe0c25880eb0a46 0x10ec1c0845d095a 0x4ec0ce84351512))) (q (q (w 0x222c356889f1136 0x1adc2c788970d76 0x62c52381c30422 0x221c6d08a4c8367) (w 0x142402a805b140a 0x4b44458897111a 0x6cc35d86b702f6 0x93c004845d0422)) (q (w 0x4ec544857902b2 0x10d421d83810a46 0x110441c81c3033a 0x227c359818b148e) (w 0x364202dc1c30d5a 0x221c44681b906e6 0x84441c84070e16 0x227c02d88990832)))) (q (q (q (w 0x1adc44b86bb1116 0x15d4127800902b2 0x70c09d8a470316 0x7ac12441b3833a) (w 0x6640dc888704aa 0x16c44c82110dc2 0x1adc44b86bb1116 0x9545a542378386)) (q (w 0x169c6c885b1110e 0x23c446832f046e 0x226420c82110306 0x56435d888b00b6) (w 0x62c2ba824f0012 0x6740e1813b148e 0x1adc2c7889f0366 0x1c7c4c7419d8386))) (q (q (w 0x134c6ae8407110e 0x1adc2c7819d0af2 0x62c1088a470d76 0x1ab40e1813b00b6) (w 0x16e0e186b30386 0x15bc29285230759 0x291c09d81c300b6 0x21ba02dc18b0422)) (q (w 0x45c3878a55144a 0x129434a8d8d102e 0x2dd466281eb0b62 0x12dc02d86e1110e) (w 0x4ec54480030cd6 0xce4437418b948e 0x273c37d86cb052e 0x203440784491052))))))) (q (q (q (q (q (q (w 0x16c46d986951ade 0x19143238d910bea 0x1c078818b04e6 0x12dc02d86e10006) (w 0x19ac09d8a4709ba 0x45c52a886e8317 0xfdc36585090672 0x25dc12286450bea)) (q (w 0x203c3a5870f139e 0x7ac2d88695102e 0x1b844438b7519e6 0x22340c1817b00b6) (w 0x15dc25b81591726 0x4ec58d889d0cd6 0x19120ceca470af6 0x674139823f1b72))) (q (q (w 0x2403d8a8908ce 0x22340bd818b0306 0x12dc2bd81591726 0x4ec58d889d0cd6) (w 0x222c44b8a470aee 0x6640dd82a28317 0xe5c2d285af0b62 0x62a0cec13b0dc2)) (q (w 0x22340c1819d1eee 0x19ac2bd81591726 0x22742bb84b7113e 0x225c09d8a471636) (w 0x16c444418b9116 0x62c19c8cfe833b 0x273c08d889510da 0x5ec406880f1052)))) (q (q (q (w 0x19ac5c9888d0d32 0x15ec44e84b702b2 0x291c3708b1b0aee 0xa5c44b889f0276) (w 0x330a0c5c88b033a 0x3c20d9c007015e 0x12c40d98211820e 0x15d46bb845d161e)) (q (w 0x291c21a813b00b6 0x8de09d8a4717d2 0x2bc0d983f30a11 0x4ec02d84b11aaa) (w 0xb345d4862c8493 0x201440087611442 0x892127c6e10df6 0x2dec1b9800903ee))) (q (q (w 0x33841fe8b2117ae 0x1964334835901a6 0x1fcc3fa882919c6 0x227463585b10c5a) (w 0x9242248467049e 0x6042038d83110e 0x4ec02d86e10306 0x17dc20c819d052e)) (q (w 0x225c44582371132 0x163c0c58575113e 0x226c35686bb0d6e 0x1174124405b948e) (w 0x1c2c41c8d5d1cfa 0x5642ba805b111a 0x225c44f813b148e 0x62c11b88990832))))) (q (q (q (q (w 0x1adc35d888b0b1e 0x13e202dc89b0d5a 0x2ecc31680a10b7a 0x1d844e78a211c3e) (w 0x1a6440b880f102a 0x22741f1866b049e 0x15e425b84db1512 0x125452386e100b6)) (q (w 0x10640ce82970276 0x62c11b88990bee 0x226c35d888b0b1e 0x1ab444f86b7112e) (w 0x16d43f8886c80b7 0x1c2431681cb04b6 0x20a45108a5f103a 0x924224865b1002))) (q (q (w 0x5ec0c181811072 0x222c0ce82970dc2 0x225c2c185f70832 0x2c620fbca470aea) (w 0x20e444e8669087a 0xcbc38588bb0ff6 0x1b840ac81f7111a 0x67414b813b148e)) (q (w 0x22642fb84191116 0x7de44b88950b06 0x12dc26d89431139 0x16c44a81f70af2) (w 0x62c20c82371132 0x1adc44f88970b1e 0x4ec52386ad0d76 0x16c42d4405b9136)))) (q (q (q (w 0x1acc02d81c28317 0x7de76c888e80b7 0x1a5a02dc05b0385 0x1d8449e82d10316) (w 0x2ecc06988251046 0x2fbc1c988990966 0x16c2858a470dc2 0x227c3358897033a)) (q (w 0x149c6c78b3c8317 0x291c02d85251512 0x1a5c2d88b3c833b 0x11246698829101a) (w 0x1b8419a8899033a 0x227c33585250a16 0x225402d8a470a4e 0xe04293818b112e))) (q (q (w 0x16c2928a890a46 0x172c205418b948e 0x226c0c5889d1522 0x2a2429183810b1e) (w 0x16c52385270a4a 0xaba0c5c6b30d6e 0x14941c083af0ade 0x62c523805b0a46)) (q (w 0x1c2a02dc1c30276 0x1c412b413b8856 0x6761ca84ae8317 0x29ea0e1c26116bd) (w 0x2fc0154237867e 0x199a015c0fd01fe 0x2fe33f845f0556 0x35ea07ec5c517fd)))))) (q (q (q (q (q (w 0x17142d380ff839e 0x13742bc42499c46 0x2d1422f8b32849f 0x1a1c17f425789b6) (w 0x1b7a151cb2d164e 0x123c33342af960a 0xebc2564335890a 0xdd41838a38875b)) (q (w 0x215c0ae88708787 0xfde02d894c87e7 0x101e37686e5123d 0x102e48c8c7911f5) (w 0xebc353865d0959 0x364c47d44118772 0x1b9408f80c088cb 0x233c43988d511ba))) (q (q (w 0x11ae02d88db1172 0x31d223fc6e50f29 0x2c8454244a79b66 0x1214330854b0b5e) (w 0x12a63548d4d095a 0x1ad4159c2b3110d 0x12be02d86a90d62 0x2c845428bd70011)) (q (w 0x12c423484850a96 0x1912234c6a91a9a 0x293c03d808b1b76 0x12a42348025095e) (w 0x1aa456e84a70d6a 0x2232045c5730d62 0x222c44f805b17c2 0x2c84322824506e6)))) (q (q (q (w 0x1ad404582570a96 0x15cc0ac86a91a9a 0x11a602d8b7c8117 0x129e010801d0965) (w 0x22642fb86e716c5 0x16c448889710da 0x227c257c6b10953 0x148e44586a909f3)) (q (w 0x11a2045c6b50116 0x15263548a090dd6 0x9cc101455182b2 0x2c8420086450426) (w 0x6046aa84850a96 0x204a109c0070ae6 0x2494232840b0de2 0x142c109846b0aa2))) (q (q (w 0x16c35a86b10d52 0x9cc6d98d908427 0x60c078807d0966 0x1f600380030302) (w 0x1f42358549113d 0x56435a850b0426 0x15cc35886a915ba 0xe6c10884b280fb)) (q (w 0x84635886a916c2 0x222a109c6e51025 0x1aa46a6821100fa 0x1c00186b50ae6) (w 0x1f635a85230116 0x12c40048665069d 0x31e2045cc391eb2 0x225c44e89fd0426))))) (q (q (q (q (w 0x84602d86b11122 0x3a2c17480eb0309 0x17441cd81970966 0xc12b8b6105c6) (w 0x15cc35886a915ba 0x84c108889e8427 0x1f404586a91a9a 0x1b9c48e407d8a16)) (q (w 0x1f427c408b8dca 0x1f635a888b0d52 0x225c44e847f1425 0x84602d86b11122) (w 0x121425683830832 0x351c6a682570afa 0x188c4f486a900fa 0xcd2109c07d0afa))) (q (q (w 0x1a9c2cf80bf0162 0x121425884ad0d6a 0x11942b1840a8163 0x84c257891911f6) (w 0x15f420c86b10a16 0x351c24284ad0706 0x31e203ec6a900fa 0x1f444540bf8f5e)) (q (w 0x1d4c446407d8d6a 0x2b7464285cf13d6 0x1aa40ac857302f6 0x84e02d807d0d62) (w 0x14dc1098aa90af9 0x84e354889f00fa 0x226441c813b1119 0x5640bd8179112e)))) (q (q (q (w 0x4ee109807d0d62 0x11241a7caf91121 0xebc20884ad0116 0x4ec2be8c850d62) (w 0x227c109807d0a16 0x1f635a888b0d52 0x265a09dc16710a5 0x349c7aa4213865e)) (q (w 0x20745c087808803 0x284a205c32f0ee2 0xf344ef89a7176e 0x16c3a9441180b6) (w 0x26bc0ac846b911a 0x25b223fc07d0d52 0x13e63e184af80b6 0x148e02d89511125))) (q (q (w 0x363c24288210a85 0x1aa456e807d16c2 0xb429145498d62 0x11fc0b985490a47) (w 0x10042a3850b02b2 0x11aa23fc6a900fa 0x214a235cdb1135e 0x224c446889d0426)) (q (w 0x1f4235421380b6 0xbcc291446b8d52 0x224a291cd9f05e2 0xbc46cf45499eba) (w 0x2b2432285230a92 0x142c23f846b125e 0x1aa403e84010a8e 0x1006354889f0d62))))))))) (q (q (q (q (q (q (q (q (w 0x2c2c1c180b10421 0x150c242848f095a 0x2c620c83f9087e 0x16c446894d0815) (w 0x142c108c6a9135e 0x1aa4058840b80fa 0x84a058c40100fa 0x12c458580eb165a)) (q (w 0x10fc2a18485091e 0x142c058840b07f2 0x2c6200807d0d52 0x28bc109c1dd032d) (w 0xa0c64f81771542 0x227a205c6b10d52 0x151c200840b0162 0x2cc2058c6a900fa))) (q (q (w 0x10447a344018822 0x3dfc02d84008817 0x11ae4d188f48803 0xcbc44c84270815) (w 0x224c4488897111a 0x1f405886b10a16 0x1002205c6a9113e 0x1ba4285846b0a16)) (q (w 0x1ac4449889700b6 0x11ae5b68a7a8803 0x17dc3f9881d0c66 0x2264213841108ff) (w 0x11fa208c6e902b2 0x104447a8427129a 0x225c02d86e902b2 0x1ac428584011126)))) (q (q (q (w 0x1f4058840b113e 0x1f635a888b0d52 0x2232058c05b17c1 0xda2200c245181a) (w 0x2374492832d0de2 0x1edc3bd8401110a 0x225c12289fd18f2 0x13647448c851122)) (q (w 0x224c285856f09b6 0x100635486b100fa 0x136444f8c850951 0x1f435886a90817) (w 0x3e1a200c4011126 0x7ac504889100b6 0x9d4443888d112e 0x13647448c8509a2))) (q (q (w 0x224c285856f09ba 0x102e20588928823 0x1ac435484010822 0xce462a440180fa) (w 0x10461e6805b023e 0x17a463c831114f5 0x253452f87b5103a 0x17dc37388a112da)) (q (w 0x9cc159431180b6 0x15bc26c8e89190a 0x1f435a86b10d52 0x102c449805b0802) (w 0xace03e86b10d52 0x2bd2188c3cd0621 0x15641084401896e 0x150c1fc850b113e))))) (q (q (q (q (w 0xacc03e84890ab2 0x16c55f42118d52 0xcbc40f88988817 0x227c44b888d00b6) (w 0x1aa42858ab50422 0xacc03e84b70d62 0xbc435284f48423 0x1ac456e8e891b3e)) (q (w 0x15642a183f906f6 0x1f424486a90566 0x16c20044a98422 0x11ae23587088803) (w 0x1f043de8a21139e 0x56444c84270aca 0x2cbc48944f580b6 0x12dc285840109ea))) (q (q (w 0x8442548f3b113e 0x1f435886a90566 0x210a03ec6b51116 0x57e0af885f02ce) (w 0x59e02d81a319f5 0x19142e8860f032d 0xfe440d42118c8e 0x16c06088fe8567)) (q (w 0x100602d87108183 0x2262254c43d0af9 0x129c59a44f59a9e 0x151e20389248a47) (w 0x298a2a8c05b1675 0xf3456645558bee 0x167621e8b068ac7 0x16a647c86f1119d)))) (q (q (q (w 0x224a2e9c395156d 0x9d475545df856e 0x30c07281148c0b 0x198612a83648cbb) (w 0x199637986f711ad 0x57e0af841f11a1 0x226220fc1eb0fc5 0x23fa366c89d0dda)) (q (w 0x221c0f588a30dde 0x60c25446d18616 0x56471685488953 0x1c0602d88268dc3) (w 0x21b2383c33f1105 0x1c2e446885302ba 0x151a388c48514e9 0x38bc6aa408b8116))) (q (q (w 0x1c560c88e5e8a8f 0x322a3a3c05b0e8d 0x112452947538376 0x12cc2248b828edf) (w 0x15f23b9c05b0962 0x6ec2d7477589ba 0x5cc182478b872e 0x1ef60fe80088f2b)) (q (w 0x22ca099c4850265 0x241a3e0c90b0346 0x20b23e6cf3b1daa 0x16c5ab47d380b6) (w 0x21b40b088388fbb 0x1fd602d8a028fe3 0x13f23fdc147112d 0x200602d83cd1a0e)))))) (q (q (q (q (q (w 0x1f458581330cf9 0x147c52b87c48267 0x32146fa8bec8a3f 0x201654182dc8f8b) (w 0x15b224ec05b0939 0x16c2b4456d80b6 0x140602d85008ad3 0x13f227fc05b09fd)) (q (w 0x16c2b544fd80b6 0x159602d85648ad7 0x128a250c05b0941 0x16c24f44a380b6) (w 0x140e02d8502893f 0x1052209c05b0825 0x16c207441580b6 0x105e02d8416881f))) (q (q (w 0x1e92403c05b133d 0x16c55e47a580b6 0x204e02d8ae6901f 0x253a40ac05b1619) (w 0x16c371481b80b6 0x207e02d882a8dc7 0xf52410c05b105d 0x16c1c843d580b6)) (q (w 0x1de602d87788723 0x2e12411c05b1611 0x16c4d9482780b6 0x20ae02d8bca9053) (w 0x1f1a416c05b184d 0x16c4a947c780b6 0x20d602d8cce905f 0x31ca41bc05b13a5)))) (q (q (q (w 0x16c342483d80b6 0x212e02d895c8d0b 0x2042430c05b1821 0x16c569481180b6) (w 0x231e02d8b1c9177 0x1d6a471c05b17e5 0x16c580475b80b6 0x23a602d8e1491cf)) (q (w 0x1b623b2c05b0ec9 0x16c71a46d980b6 0x245602d8c7c921b 0x1782450c05b1141) (w 0x16c53545e180b6 0x248e02d8a009237 0x2152493c05b1d09 0x16c4e2485580b6))) (q (q (w 0x24d602d8eea925b 0x3c0249bc05b15ed 0x16c73f493f80b6 0xea602d83a89287) (w 0x3dca28ac05b0a29 0x16c7c5494980b6 0x253e02d8f80929b 0x257a4a8c05b1a7d)) (q (w 0x16c014495380b6 0x35602d80d48053 0x2b24aac05b1da5 0x16c72d40ad80b6) (w 0x257e02d8c4e92bb 0x4ca02dc05b12cd 0x8fc44349679526 0x25b63d484a092d7))))) (q (q (q (q (w 0x127a0fbc1f71111 0x884322497395d2 0x2f742ba846292f3 0x9cc44344638d4a) (w 0xbcc78e819692fb 0x227c375888c92ff 0x118e3548463130f 0x35da4c5c27917f1)) (q (w 0x159c444446388c6 0x15da2b3c8951a1a 0x2fa4cbc46309ca 0x21b450989fd0a2e) (w 0x225c68688911116 0x1ad405fc88f113e 0x15e40bd86b10d66 0x10641be825716d2))) (q (q (w 0x118c27289970d52 0x95e44d86a9130e 0x1bc6d081991d95 0x26644ad8cf70b36) (w 0x1922231c3890832 0x166e0c881d51592 0x128c0d18c610f55 0x1eae44a8d0d1112)) (q (w 0x221a4cbc17b125d 0x71403d823d0ace 0x7dc1558005000e 0x152c1748335111e) (w 0x9e432282b31972 0x2d842c586b5032a 0x8f63588add0b62 0x1aa42ea8b2d017d)))) (q (q (q (w 0x2fe44d86b50d62 0x12142c585470ccd 0x8f42a58b610cfe 0xbe40bd85730306) (w 0xacc17482fb0d62 0x226c354898704f2 0x106405f423d84ae 0x8f42be892f00fa)) (q (w 0x226c12b86a9130e 0x261c17982f9032e 0x226c359889b0d52 0x1ac43528adc817f) (w 0x2fc2b7889b0d52 0x3644b940bf84ae 0x128c3298ece847b 0x1f7c169888f1a1a))) (q (q (w 0x1e643c987611382 0x128a12bc1a30826 0xaae23183890f4e 0x24d219ac01f0389) (w 0x2a4c759446380e2 0x151e21d843506e6 0x316444a83890f49 0x223c44581f719e6)) (q (w 0x15da2a5c4b709b6 0x1aec2a58c051526 0x9142a282fb0d6e 0x2fc32585470506) (w 0x22245068ece8a8f 0x225467b87930fbe 0x1064679894b111e 0x15e46bb85770306))))))) (q (q (q (q (q (q (w 0x22222a5c64b1526 0x12843d3895b1afe 0x16c40fb88950712 0x139426d888f1a5e) (w 0x151c73c854b096e 0x163c2a282fb0492 0x221c05f864b0d6e 0x7146e8454785d2)) (q (w 0x223c15588948a97 0x1a9c2d8845d03ee 0xf7c2848449090e 0xba42a58003026a) (w 0x15dc0bd818306fe 0x1aec54985791aee 0x39e417d82f90d6e 0x190209ac54704e6))) (q (q (w 0xaae1398dbb0d4a 0x7145478aa91315 0x4d427282e90556 0x9cc17c86b70d76) (w 0x6cc6aa41358a8e 0x34bc545845d0962 0x6e44c18b2b1526 0x39e409a85c50b4e)) (q (w 0xbec2c7854704e6 0x4d605f864b0d6e 0x1ec59580071aa9 0x8ec11f858f0376) (w 0x65c65c84870c1e 0x2a2c1798b2d05f6 0x191c1fd8d2f0882 0x39e42e282f91ae2)))) (q (q (q (w 0x15140fa86bc8367 0x7c11f8b7b0557 0x15146bd81b3038a 0x8ec1558da287bf) (w 0xaae2a28d7b07be 0xf7e11d8e73047d 0x2dec30781f90c82 0x2fc32581b30556)) (q (w 0x95c44441b3826a 0x3c424181f7112a 0xc00382fb19e6 0x110421a83c507ba) (w 0x19146b88d630832 0x4d405f864b0c1e 0x342a12bc1b3110e 0x8940358007009a))) (q (q (w 0x10d435e81950686 0x4d42a286450882 0x2fc3258257132e 0xf342a988e480d7) (w 0x23c467b88de844b 0x223c49c87aa87bb 0x2a442438b3303ee 0x18dc2ba86bd160a)) (q (w 0x4d42a280bf0c96 0x35fc455454785f6 0x1eaa2a9c8f111be 0x7dc447889108a2) (w 0x2c6c3888bb88acf 0x2fc325839b0ace 0x159e17d8887026a 0x147798d0b0d79))))) (q (q (q (q (w 0x151c32386a50ace 0x388c035822106ea 0x6444cb82570b1e 0x151405f864b032a) (w 0x6cc4438e79026a 0x95e70584fe80d7 0x1c3c52d82e91111 0x145c19c883d0f6e)) (q (w 0x227c445845113fa 0x151e2a2889110da 0x151a2b3cb990f6d 0x151e09a80bf02f6) (w 0x4cc6bb458b911e 0x19fe4cc84148bab 0x227c44589fd04ad 0x221c679867f0f66))) (q (q (w 0x121458d84190366 0xdcc6fc8b2d0baa 0xe0c22482e905e6 0x136c25984b1180a) (w 0x15140c1817b0b16 0x95e05f864b026a 0x222419c81a318cd 0x27f444a889f10da)) (q (w 0x18f40d988871116 0x2c6c1748b2d0d4e 0x11cc2388485090e 0x15140bd8b4d0166) (w 0x34c05f864b026a 0x17c4035425784ae 0xb142c7819706e6 0xe6c1748b2d1c46)))) (q (q (q (w 0x2c3c25682f9180a 0x223c05f864b0a8a 0x136c44744738a8e 0x11ce2a3822708e6) (w 0x221c13982e90365 0x4d4448825708e6 0x163c155824884af 0xaae2a286b906e6)) (q (w 0x2002239c1351121 0x21b444f88970a2e 0x6cc35c888719e6 0x112458d83730832) (w 0xaac2398b330266 0x95c09a818302f6 0x151405f864b180a 0x8ca09ac2e909b6))) (q (q (w 0x225468681a3100e 0x33cc611888f1112 0x95e0f08cb91ae2 0xdcc12b806b032d) (w 0x60c44382f905e6 0x6ca035c13505d2 0x1ae174806b04e6 0x4d644f86e71131)) (q (w 0x740d541b38d5e 0x2cb41628df8803b 0x95e02f814e8357 0x1f12155c52717d5) (w 0x13343c244738a52 0xb1417f44c7898e 0xf340f5875a8a8f 0x1ae407f8d5a8b17)))))) (q (q (q (q (q (w 0x3b2420a40ff8b8a 0x7e42c745d58462 0x99c3a9823b1a26 0x19fe744857c8be3) (w 0x15aa35ec0ed1431 0x175a388c41b0a1e 0x1c079479399ba 0x2943bf40f38006)) (q (w 0x1a0c59647a588f2 0x2cfc10e8ad08f57 0x1f163078d708f67 0x1592403c77b06d5) (w 0x13e637784bd09f2 0x159608a892b0135 0x1b3c472c3f71039 0x1dec40e8be49297))) (q (q (w 0x1bac19786e307ee 0x265e0038dd49317 0x19c0a7810d0135 0xefe1df803a933f) (w 0x104a4d1c1eb1045 0x2e7c28147af8f5e 0xf3427e49af8cb6 0x33dc4e38c1e9367)) (q (w 0x26fe0dc85ae9377 0x1fd24e2c66b1529 0x114428149c988a2 0x276e05e889c93a7) (w 0x18224efc26f110d 0x192c60049eb9dce 0x240437a88d09403 0x1abc4c346658cca)))) (q (q (q (w 0x232437888b89407 0x23643788920942f 0x23f437b88d29243 0x185410a86de9433) (w 0x23fc37b88d4944b 0x240c37b88d8946f 0x245c37888d49207 0x290612188869473)) (q (w 0x3272523c6a9130d 0x2232526c451023e 0x2332528c8990dea 0x2e943d349ef93de) (w 0xe245c58c1f0bea 0x109442147a78b06 0x140c23c855f0e72 0xac433d831318f2))) (q (q (w 0x9d41348731032e 0x7ac30488870fd6 0x1ff45098c9b03ce 0x1f3c3cb87b514ca) (w 0x261c35f85970faa 0x199431189fb0d22 0x26ba189c583079a 0x27aa212c4550536)) (q (w 0x31e22afc1ef03ce 0x1ed4398c3191d46 0x326c3f387e50e1e 0xf3435f84250abe) (w 0x28a424086548f9f 0x326c22687e10fc6 0x48437c855f13aa 0xe1c1c687cf0246))))) (q (q (q (q (w 0x188c4c386bf0626 0x1ffa189c5830cca 0x28a427d8c2b0902 0x1cc22afc5e50fc2) (w 0x109232ac12303de 0x157c27e44258242 0x20243c2844d0a06 0xe1c32a84250e06)) (q (w 0x1ed42cc8597002e 0x1f843f2870f0fbe 0x174418985e50fce 0x191431f85b10d3e) (w 0x3ba45fd83e30c26 0x261c35f85830f4e 0x27ec3488665096e 0x1aa44814017879a))) (q (q (w 0x1ab44c389b1002e 0x1aac4c38a19146e 0x1abc4d64017930e 0x5e4c380170627) (w 0x184c5fd8ea717fd 0x5c2e28b3f131a 0x5e33289fb130e 0x1c476f86f71085)) (q (w 0x28dc2c589b0884b 0x26b44c386ab0d5a 0x5c12284191406 0x240c4dd89b08abf) (w 0x35c435486ad1432 0x106433289fb130e 0x299453183128cab 0x26c41e684130f22)))) (q (q (q (w 0x261c3558a370832 0x135477486550bea 0x12dc2af89fb0a56 0x261c35680170cca) (w 0x195635689868627 0x1cc636f869f1305 0x7ac2098c5f0bd5 0x1aac51b8583079a)) (q (w 0x26c43578987135a 0x240c6b88a190caa 0xc4c22286a907f6 0x19944fd89870abe) (w 0xc4e00b83b70832 0xe0c1c48c691431 0x1aa448184511ada 0x13547748419096e))) (q (q (w 0x1ab44d883cd13f6 0x5c3558a370a56 0x163a2afc665130e 0x157e355855f148e) (w 0xc4e4c38313084a 0x163a212c55f130d 0xfbc6af455f8d56 0x27ec4c38d710ea2)) (q (w 0xfbc0cb47518cca 0x261c134826f0f4f 0x16623e7c66513f6 0x1bc0cc84130fa2) (w 0x289453087d18476 0x1f463e8823e8fab 0x81c64d8cb11b21 0xf343ea87d103c2)))))))) (q (q (q (q (q (q (w 0x28dc35685831362 0x16c434f86ab1406 0x28643e787310c82 0xfec481855f0ea2) (w 0x221c21284450d52 0x106449583b70626 0x261c4fd8665002e 0x16646e28412802f)) (q (w 0x1f843f287df0f2e 0x28e2189c5831936 0xc4a212c0171516 0x7843e84313879a) (w 0xc4e1e685830626 0x234c3788a8b121d 0x2a2c2d4455f802e 0x1aa4212889b0626))) (q (q (w 0x10644c386ab0d5a 0x8f2189c017086a 0x22d4434823d852e 0x8f442c45998de2) (w 0x16bc6e78599114e 0x223c2288d6d0706 0x285c1e68a8915aa 0x226c2af85c50b52)) (q (w 0x1aa4189858f084a 0x16c435786ab0d5a 0x106425b89870c82 0x157a11ec017086a) (w 0xf345ff8d6d0712 0x16a444d858f08a2 0x109435686a9111e 0x12dc4c386ab1512)))) (q (q (q (w 0x1e9c00b84350832 0x8f431e826904de 0x8f600b856f130e 0xc4e00b84351515) (w 0x1666325858f17fd 0x18dc2cc86a91241 0x261c30583131512 0x166600b8435047a)) (q (w 0x291c44d8b8b13dd 0x1ab42d485990abe 0x182c21283131512 0x12dc4c3823d0bea) (w 0x104a11ec017086a 0x21347c982530ec6 0x1d2411943138de2 0x7ac1898edf0826))) (q (q (w 0x1abc2d78a170332 0x35b41c183890abe 0x16a41e689ef08a2 0x1aac212858f0d5a) (w 0x12dc4c384d309ca 0x221c22084350832 0x8f600b889b047a 0x5c2b7857517b9)) (q (w 0x8f64c386a9047a 0x5e00b8a8b13d9 0x18fa189c29712e5 0x27b400b86130d4a) (w 0x5e528823d130e 0x8f629e81790af1 0x1a9a212c6d30d4d 0x19f4236455f8d06))))) (q (q (q (q (w 0x166636b864488db 0x276c4dc861519e1 0x1a4452889870ae6 0x28946c045a993da) (w 0x64434187ab0abe 0x10d434889db0702 0x15dc6d088870876 0x1bc00b89870b52)) (q (w 0x225a2afca5113da 0x27a42bc45a98d56 0x261c35f855f0afa 0x26745288623002e) (w 0x182e62e86488abf 0x18544f986831d15 0x160c228841e8ccb 0x1abc44a888f1116))) (q (q (w 0x61444381070ee6 0x142c29e827b04d2 0x266c6bb860b0f66 0x5c1be85cf0876) (w 0x27b44ce80bf0abe 0x107e1e68a51130e 0x221c44a8a691115 0x1a9c0c282ef07be)) (q (w 0xd6c7688219042a 0x1abc4f680bf0daa 0x29442208579130e 0x1064209879114ca) (w 0xf3400b899d0aee 0x1a0c6bb455f8abe 0x27b400b855f0dbe 0x261c5288615133a)))) (q (q (q (w 0x26744c3841f1372 0x261c05e89870b52 0x19544488a5113da 0x107e1fb8bda802f) (w 0x21e22afc4510945 0x5c46888bf1016 0x195628988908c17 0x19f632b8a290fa5)) (q (w 0x3b5a36aca211041 0x95420f473183f2 0x89611284128e93 0x20823a8ccd7103d) (w 0xc9c47447639332 0x1e9e4728a7a8ee7 0x1f3e03c802f0131 0x139a3e8ca9b1041))) (q (q (w 0x15a23eacd9d190a 0x5c25747e18a22 0x1f962e486468fc7 0x1f9e03384390135) (w 0x3423ffc0c3029d 0x21d444b40d18922 0x222c44988991122 0x151c353449190da)) (q (w 0x21a652f88208a8f 0x17dc37383f71605 0x2396213892290eb 0xcd611f83350475) (w 0x1d22481c0b90559 0x13b42ce47498dea 0x39f4490c9b90b3b 0x163c0e88b7492e7)))))) (q (q (w 0x140a4c1c6b91ab6 0x2432329cc9b0ca6 0x392c323498784c2 0x14d42e38d2e931b) (w 0x72c3f6499d9372 0x1f560ba87d48fdb 0x20324b0c3f712c1 0x16c44b049ad87ee)) (w 0x1c141c38784935f 0x70f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,6937411062853300212682059015684176),(11,1572993),(12,557135888315051691075982991500),(14,1089990971020664967),(17,96768768532615),(20,136352395354240),(21,46524764912514074712604728224410419217),(22,138555109933185),(27,4888595568657767060404891605606545),(44,39216688545572550453213186462837874828),(45,4722911480553876881456),(53,9187564039925564448897),(54,544755279439118145865691332752),(62,133605495619799),(63,12618009843415447429145),(69,138555110064257),(84,8117414157133615882380),(86,74962256289190918019350625),(88,562985691509030944),(94,139104932995244),(95,1121528813466951794),(96,70730425165314363635752986),(98,64383048328715367900954771),(104,995394484165582994),(106,74961887142613322904313953),(107,11142887365099632590862),(121,117657945956491),(126,9187564043226314383574),(127,9298280541963484094633),(141,13651113095330943262770),(152,34759827421229969580310534),(153,8486497689285307326664),(154,16913399937),(156,119859250954395),(157,83567246057489),(163,14630608971),(165,121508719665298),(175,1008911879848984609),(177,864776900026572833),(179,4722830383870988599310),(197,4612194984013112664081),(198,21269960392203468670707772822600941615),(199,222104838832168),(206,7969961829224621981831),(210,13355960682153648021546),(213,76171514204273961841918163),(215,6899893028269067485329),(217,16107659393),(218,127008761110697),(224,139104396050625),(225,13577380161132188672017),(230,1035946122198278278),(233,70730757467960454830981289),(239,596758433233548811791408177292),(249,6369414462570566893675908771987500),(251,117659959230487),(262,1558374120105402394),(264,9187564045424129376432),(265,15637840044),(273,8744693534779314937998),(274,100953940049993600305070094),(283,114852565058373786924490781),(286,1139534415279661201),(292,623997044324487282064853745838),(295,1013430876867133593),(299,66496823744058005491163275),(302,11806492703663296086033),(305,33851841631294956146851856),(322,4868293345967603203088656224075916),(335,13355929156955920621615),(337,5050916748232006472816148891484312),(341,76473487328188397346496713),(343,626472924513770026206316077244),(345,132505983885488),(347,105563586043937),(348,12322934004627232448526),(371,105563317608481),(385,136352328237208),(387,136351657074840),(388,1085468127255675049),(391,8486488680434569994374),(392,4612194984015327617083),(393,34759864332735813171732502),(409,11585118260682304167978),(410,8486322025807343861928),(423,1053962168162811986),(428,76171514204273410609610896),(438,8486484144393913065499),(444,34457559077345613054541842),(450,3357699280767241740306),(451,31132939250393692286320680),(453,1666466560019808338),(456,100957333674372041076719688),(466,1040455768401371274),(468,869295341987176495),(470,972895731106586825),(472,995413729243398294),(479,977373488317800582),(480,1049465169229701254),(481,5111781296717240300404234865836184),(483,3357685765020355543046),(485,842273747645841542),(487,1121520016703504534),(489,846779545691775003),(490,100957481266341228285886534),(494,100953792421997815033102350),(495,8597218666330316988586),(499,1630361895557636173),(503,1139547610761887925),(505,6862891440529069260833),(507,3383424),(512,316950433158366403938015133756),(515,138554572284025),(517,576514084792107040),(519,183623811153990),(520,37782879880570133010530333),(521,183623811153934),(522,183623811121166),(523,183623408467982),(527,70373106647072),(530,1139547610493460696),(534,279803768429039432424491483185),(535,74962256293718160435437736),(537,990912320115400731),(555,747788628630165314667079491631),(556,34458149440711615975153682),(557,1932103070188789786),(561,31133049948863736691679249),(562,9298140883638609731611),(564,70373106745376),(565,7708226831593123118503808989888592),(566,73148498570862451714842824),(567,995415378779332754),(569,8929264586899236511901),(575,8356830649921408085532498234933328),(577,73148498570861897797746822),(581,91282533294896196627071023),(582,8301994203254759858316),(584,72544183262030422334472224),(587,9150593984536695742522),(590,1540279456911474758),(591,1540279456911474710),(592,1540279456911376406),(593,1540278906820018198),(595,118761685377159),(596,1013428676904624273),(599,3506304),(611,1837521980254421017),(612,11142914413086481973295),(616,85772108693537),(627,1085491220019675289),(632,136903761952921),(634,131957099831405),(636,544988887400505424),(638,1558296054712647754),(639,1558296054712647706),(640,1558296054712582170),(641,1558295504352788506),(650,623996742129952887596410413144),(652,1837537373954220104),(655,37783396492986988307562525),(656,108203325485551235583762519),(657,534855084408654759800486330503),(661,132505379938449),(663,1117027414004408500),(674,139104932995265),(675,75264192533143952200892568),(676,123155504037921),(677,69519950035413760782499974),(678,563013731606028348),(679,7084391982655930638369),(680,576514084792041504),(681,886434589406704404525478527023),(682,109412398870107955571154991),(683,7505115550093248009750285254524978),(687,12618090910408099020822),(689,13356005721448725102683),(690,4482848325663525781442146834940040),(691,12802603387139589029917),(692,12987084341976316444704),(693,12987084341976316379168),(694,12987084341976047943712),(709,32342123342433154566053902),(716,1139543211708645552),(717,76171219020335036996649129),(718,123708548259985),(724,2072682),(745,968386083560824967),(746,827035228702344553834146553870),(751,123158188490785),(752,63145347830456800377835441619514777626),(760,73148535446313658018480273),(768,13577366650331427610672),(769,62476251402708055010567876863376916520),(770,1085494517279613073),(771,37480722275694266527842348),(773,96722330575308749361905696),(784,9298240007366338158752),(797,626472622208456073814322970781),(809,7343088965789655503639749220188186),(810,119853277749277),(814,65289927079803932852248712),(816,11806492730053185994799),(817,1139516820207960209),(818,76473745654651475627057297),(829,921139219441970303187357696050),(830,576524531696156722),(831,8892344074954157195424),(834,563012083009781840),(839,138555110105300),(862,972895731307700371),(870,16644964481),(872,74962034901235487602073643),(874,3022976),(876,12987052816778924785689),(877,16443080872),(880,8265010643115799937057),(881,3539072),(892,213856219643910),(893,13651153631026661179442),(894,216055242899462),(895,213308745809960),(896,576496490458251296),(897,224851335921670),(898,224853617901608),(899,9150287690829337731133),(900,13577366650333239574576),(901,105563586494497),(902,2810167),(903,3547451),(904,12987084341976249245728),(905,3186967),(906,9298244509318174343337),(909,3514649),(911,16108036313),(912,3547421),(914,3350817),(915,216057524879400),(916,32038452888361113923944458),(917,3187015),(918,162181455118376),(919,32644945142686766466457614),(920,1058442131310518414),(922,138553095626845),(923,3350823),(924,218258695880776),(926,17531121683048928624328710),(927,3350827),(928,118211593576471),(931,2482304),(932,62126769430560),(933,3547439),(934,9335174029561080512725),(935,3186995),(936,576524531696025650),(937,1040428282691068039),(938,1040450275608043655),(939,3383607),(941,2951812344557387202574),(944,3547447),(945,2744448),(946,576493741612089370),(949,2842939),(950,13208332681418425950255),(951,972895727079022663),(953,851249057170874460),(954,1013428127618302105),(956,38690090862199362336251929),(957,3547457),(958,7084387477404552478753),(959,3099395317538511470598),(960,1441220604597854256),(961,563003285842886688),(962,224306009833544),(963,8633913996085943459883),(964,1824024375511933004),(965,1040455773166362759),(967,316946806048848149575692058638),(969,8855486620552029077654),(970,74960522079073560222245021),(971,3514703),(973,8302003221998886633617),(974,12322906983029065572432),(975,222108463186019),(976,8154433776310325674119),(977,2842967),(978,28110587807869520008265734),(979,4722929494952654897212),(980,3514711),(981,9335174030110903435477),(982,626446022704158281875865084041),(983,190770636734478),(985,1121528813870252205),(986,3514715),(988,623996742093032377856596476104),(990,842269349062525062),(991,1589841045326987352),(992,8855473083357954695207),(993,3514721),(994,9187564045425672847533),(995,5050916748228279694518374927663136),(998,138554573062273),(999,62870636662092568835793031),(1000,576520133112578090),(1001,3440768),(1002,132506251927705),(1004,297140370178357800864439525423),(1006,66524815949856),(1007,3449191),(1008,106390195055573522862243872),(1009,3506368),(1010,1085494517749383337),(1011,72845344589573134576918664),(1014,33853797224871843798065196),(1016,85771571175457),(1018,576511335945879578),(1019,74961702814824861019668632),(1020,8892375597952793968813),(1021,15705260107),(1022,3416435),(1023,66496823744058005826723980),(1024,3948017612972844777486),(1026,7932924208295196278922),(1027,1950129011758071840),(1029,11806492703664504045597),(1031,68727597850712),(1032,4464634536726706651168),(1033,70372435574806),(1034,576508584750628889),(1036,576519582350270546),(1037,70376865300568),(1039,3408000),(1040,3473536),(1041,576493191252230170),(1043,7708172398800220013494626989596701),(1044,38690238400125353480118301),(1045,183624683593798),(1046,5050916748228279694518374927654944),(1047,576514084523606048),(1048,4722884453457749278807),(1049,36573880323514957748928556),(1050,562985691509047338),(1051,4612122915974116933661),(1054,12765561280206010277917),(1055,869290946961080477),(1061,4722884455657577693222),(1066,576487143736950822),(1069,1094495120404390089),(1070,8043645193034236928064),(1072,576524531696156754),(1076,2973824),(1082,563013732679901244),(1088,9335151500566149431469),(1104,28455182449),(1105,9150639005139001606187),(1108,1008927826593251472),(1117,53330676416537),(1123,544999334170386520),(1136,119857236893723),(1137,106392593294463480296775777),(1138,563012083009724464),(1139,576529479565672540),(1140,563016481593065532),(1153,1089987120515678387),(1158,563012083009323025),(1162,544988887132012576),(1165,4722848401019082522671),(1168,1139534415615172753),(1169,563012083009585200),(1171,4722803382066648186909),(1172,1504264404458881094),(1173,14832836817),(1174,4722830383871055749134),(1175,1085473624679514269),(1176,2941231),(1177,9150621011627119288416),(1178,31133049948863736691679246),(1179,576493741612023834),(1180,12550070355),(1181,8929174493463661822102),(1182,3449209),(1183,544997681681260576),(1184,38690090862208707044180000),(1185,4722884429816101527578),(1186,8966176093294126874824),(1187,119311441690777),(1188,576527280341049432),(1189,576529479028670524),(1190,4722929496602325114972),(1191,576522881690099729),(1192,7140032177226632102037444595818528),(1193,70376865202264),(1194,576496489585704977),(1195,56825306493165181198278796),(1196,131951059804241),(1197,3481959),(1198,576522881220673568),(1199,38690090848694061415014432),(1200,70376865300584),(1201,9150666051479267770566),(1202,7933045819780329840787),(1203,8486515705333084250312),(1204,11142297321521979711530),(1205,96768432914478),(1206,1932092624492609558),(1207,2744631),(1208,129204092354606),(1209,139103321661585),(1210,1085495067505336465),(1211,11142315338119512449038),(1212,1085481872090595501),(1213,34456378341592113233592338),(1214,132504104607790),(1215,9187564043773855203488),(1216,14020088512500382261301),(1217,8929269093795116794030),(1218,13577348635934796931113),(1219,563012083009462289),(1220,623996742093032377855321178280),(1221,37783396483980339681173563),(1222,8892375605650315198640),(1223,1044962122311065775),(1224,851266649557827642),(1225,7969930299079226892424),(1226,103914385932352),(1227,96768768565387),(1228,3481935),(1229,1085491219751575712),(1230,9335137995815923720368),(1231,36558171682014199202284711022618157201),(1232,3449143),(1233,4722848400468722704410),(1234,120407060603014),(1235,3383643),(1236,111829881547431942942285874),(1237,3416379),(1238,3088512),(1239,128101695561844),(1241,1558304301117038674),(1242,12322934004626560786446),(1243,3099395317540793450536),(1244,139103322218696),(1246,3481903),(1247,1040455772025577647),(1248,3449175),(1249,15053101674829869383732),(1250,113643749973274493660618777),(1251,2810191),(1252,4722884447410435317786),(1253,1139516820342284448),(1254,1040432131183337622),(1255,3416445),(1256,869293696008708268),(1257,12765664862997775466522),(1258,213310893555784),(1259,106114953085081),(1260,12953419929),(1261,139104395559032),(1262,18136064257745605194104854),(1263,132503030800430),(1264,1139543211977187537),(1265,3416411),(1266,34760011924706101771681818),(1267,16912490617),(1272,1139547611231748312),(1273,9335151509361906786461),(1274,16644833409),(1275,136355549806721),(1276,13208413754460270542886),(1278,85768014356507),(1279,1139543209829310624),(1280,9298280537015010918515),(1282,1040432130981970062),(1283,8929260079443331440723),(1284,1134992872366907451),(1285,128650578813027),(1286,133056611278947),(1287,8634085096041432768608),(1288,66196252509633430609363084),(1289,1504261105521393734),(1290,842269899086766219),(1293,118211795427475),(1294,9150670557827942449320),(1295,132505715417264),(1296,3481969),(1297,1135030266030686301),(1299,11806492703663698739217),(1300,3449203),(1301,6494024117452704669832),(1302,1135037413930442924),(1303,9298244509318241452204),(1304,9298244509314483323049),(1305,8080646800016091431062),(1306,4612208486566060326944),(1309,693273021171880193123770572810),(1310,1918659564040838266886),(1311,32340684347767820887670790),(1312,93469629595694),(1313,1693419988130209817),(1314,138555109056627),(1316,11142315338119445266446),(1317,38688024574639534816624657),(1318,284753715345052506867613786141),(1319,8633913992245169733770),(1324,14020088509751603503133),(1325,11585073225236054728730),(1326,7969930299079226622057),(1327,3481963),(1329,13355929156955450859567),(1330,3416427),(1331,11437499296285878313007),(1334,1085497268072161425),(1340,8634040080387332194393),(1341,14020088508102268911676),(1342,1013431426891849943),(1343,7084252354570109820987),(1344,118211594215559),(1345,7932924208295196156042),(1346,9150670557827942711496),(1347,134704738697416),(1348,123709622509772),(1349,136904298930380),(1350,136352328163480),(1351,70729023428980979902242951),(1352,9298280542513307254996),(1353,123709890977992),(1355,8634112159971199967296),(1356,9187577558973267247304),(1360,106115020226720),(1361,17833685210871661313736710),(1362,58337054090517623562469515),(1364,132506252378321),(1365,123709555318944),(1367,123709823721632),(1368,3023163),(1372,136905573990569),(1373,1013430876196315281),(1376,123709354016928),(1377,1139543209829392544),(1378,563003285842837578),(1379,1080987620124303517),(1380,1135037413930541228),(1382,13356005721448725102666),(1383,109412682498185),(1384,1121528813870252208),(1387,132502963167313),(1388,132505110650929),(1389,931027632500442595834974445600),(1390,9298244509318241820880),(1391,12765709902292852490266),(1392,316941969902793790644325449754),(1393,13577312604388260847663),(1394,1585329197751697440),(1397,576510785049116686),(1398,1657386792527921249),(1399,61057026490673648194666635),(1400,1085494518957400233),(1401,1585333595798052896),(1405,76473708761179823500034248),(1413,1035946675981140168),(1415,118761685926023),(1416,436899747295928345),(1417,34760417753075723381850138),(1418,123709823778849),(1420,75264635363109005894017224),(1421,1121520017039089872),(1425,11142315338119445266449),(1426,13208413754460270772294),(1428,13208386729564038815782),(1430,1121530463808970968),(1431,62128917282904),(1433,9187514500331140169928),(1435,123709555343393),(1436,61147003124512628533347499552801423432),(1438,9298244509318241714380),(1440,106114416181401),(1441,1842040971433844776),(1442,9187573055923462799573),(1443,3210111812980367835146),(1444,869291496716894365),(1447,3911169165215450349574),(1448,576519582283071502),(1449,1085491220019650705),(1450,123708816728209),(1452,1085473625149415592),(1453,127558852591655),(1454,127000640020519),(1456,76171514199766513923891408),(1458,623996742093032377854448730280),(1459,1040449725516660871),(1461,106114684551229),(1463,41875225666782005104206695762565955729),(1466,8560329705972183711912),(1467,34760565385583354886971479),(1468,136902151143596),(1469,16711688364),(1471,9150521906047507890285),(1475,1504264404458881038),(1476,792729753094414482),(1478,1080987619922960528),(1479,1058470170803388525),(1480,1855549574514278488),(1482,1085473625619144864),(1483,13577366650333239771233),(1485,9187564043226314358984),(1487,3039579),(1488,106115489857585),(1489,118211594018951),(1491,127558852821031),(1493,139103053611165),(1494,37480832969660159670714408),(1497,114852565094406983399596124),(1500,8929206035155875692742),(1501,1085494518957547718),(1502,1085494518957662409),(1504,1085473625686147217),(1505,9187573052624927908041),(1506,132506990485703),(1507,132506990485680),(1508,972895730301067417),(1510,968389381894381703),(1513,198465338834984),(1514,127008761258150),(1518,1085491220020101280),(1519,11806479219254303875113),(1521,1085495067505197165),(1524,1085491220020125856),(1525,1089990971021205705),(1526,8929264583050610270409),(1527,9298244509318174744777),(1530,121510733349021),(1531,8929061901822569136274),(1533,136903762043084),(1536,9298280542513307295960),(1537,76171514204273961841959128),(1538,9298280542513911234761),(1539,9187564045425740357849),(1540,1085497818096238769),(1541,11806492736650255753248),(1543,1135044011537080521),(1546,111229698818183583327068231),(1547,842273746773524627),(1548,9150422813659485626426),(1550,139100905865373),(1552,9150548930945954291766),(1554,8892393620597372199057),(1556,53199119357155448965939336),(1559,13651153627726985224245),(1560,14020088512500852293692),(1561,139101174472872),(1562,1842034374364004401),(1563,13208413748962376736809),(1566,111829918476942290041921591),(1569,1085497268072095913),(1571,13208332681419164295238),(1572,1089990971155439762),(1573,9150666051479267909830),(1574,100067437764751),(1576,12618090910408166268950),(1577,968382784086392978),(1581,1139547610023592096),(1583,2974031),(1585,8892375600151817486536),(1586,284754017687187866719820660761),(1588,1121528813870399686),(1590,9187582063123053093072),(1592,37783396502006285545832488),(1594,972895730300936330),(1595,114852675792881974466011165),(1596,1558304301117038618),(1597,123155772473377),(1600,11806479223652350337056),(1601,1747432393037717551),(1602,123709890822301),(1603,11806492703664504217632),(1604,309514329703889416103032922159),(1608,1085463729074946190),(1609,1085463728604979342),(1610,106115489988641),(1611,1044962122311000233),(1612,132502963200081),(1613,1630361895557619754),(1615,106114483200145),(1616,106115557032093),(1617,1040428282691272873),(1618,106115557187752),(1620,96218677100583),(1621,85771571437601),(1625,13651113095330338922551),(1626,9150670557827942441133),(1627,1950085030084952078),(1628,130304208887976),(1629,98416425255046),(1630,114852675792886373519163437),(1631,1035946125889290374),(1634,8523413684433464967302),(1635,8634085135073625366571),(1636,1040449725651321031),(1637,74962293182682366792278184),(1642,96723363782131356625494064),(1645,1396179110363324454),(1647,777520040665260331767813251119),(1650,599232499111764944048062873743),(1651,118207567044679),(1652,127008760782983),(1654,1121528813870399654),(1656,1121528814205796553),(1657,9664061455),(1662,1008885488952279121),(1664,73146875099735434166681735),(1665,4612208486566060097565),(1669,56826413423925238221193362),(1670,15435751495),(1671,13577452226972899672112),(1672,851283145722814630),(1673,1040455773099180166),(1674,1035945574924869696),(1675,11745444009),(1676,127008760193063),(1677,65289410570967669760229511),(1678,6862977020473640075402),(1680,9335169526511208620205),(1681,9298172442926029996188),(1683,123159598211216),(1687,1085495068646342832),(1688,1558304301049856026),(1689,4237642543515028428393852329292736487647207468),(1690,111829881506892948957519927),(1691,623994323503451316510686150800),(1692,8301958174457740894356),(1693,8966153565944704819334),(1694,968374537145409671),(1699,76170628652458287555674268),(1700,56826413423925238221193367),(1701,842269348727054478),(1704,123709823385689),(1705,623994626140594960057253593254),(1706,7969961829223346929810),(1707,1040455770549117063),(1708,96217066512527),(1709,127558852501670),(1710,123709286916241),(1711,1085466478122492072),(1712,132503232192687),(1714,128655344132265),(1716,132503232192657),(1717,65289410570967669760229521),(1720,1121528814205984944),(1721,136905372598441),(1723,1085491220020134100),(1725,9298280541963685331113),(1726,83571004678233),(1727,13208337187767973240879),(1729,131955691233424),(1731,1135035757280059467),(1732,1532018),(1735,1049465171511795922),(1736,96768768655499),(1738,626471413208890032881357258924),(1740,117655865139289),(1742,1085491218744606873),(1743,132504104632497),(1744,1085491219280551951),(1745,136902151078056),(1746,1925234),(1748,896308694488260742),(1749,123154966519841),(1750,106114953126033),(1751,1013428127618662560),(1752,123158188392481),(1755,8043483056850581823569),(1757,8744810635517526139046),(1758,792729752825946256),(1760,12953510060),(1763,119860794843274),(1764,9298244509314483322985),(1765,1135033558256771143),(1766,941340842404167814),(1767,74962293209700666021634215),(1769,7084252339176946802713),(1771,16242204843),(1772,9150666051479267508390),(1773,106113677393936),(1774,106113677533265),(1779,9150639029324163661929),(1784,9150688575523980214422),(1785,1058442681200779430),(1786,1013431426757615773),(1787,842273747646120104),(1788,1135041812513841332),(1791,12953419896),(1792,9150404784419448447030),(1793,13872528070710125273191),(1796,10403111055),(1799,118209782145048),(1800,1878064824006230066),(1801,131951059410991),(1804,1040437628540108969),(1805,1990762),(1806,933994),(1807,1396179110363324438),(1808,9298167937122211668057),(1809,75264524642109965081100456),(1810,8486484121854260568154),(1811,1008926170479853643),(1813,1139534415280013472),(1814,869298093920878737),(1816,96768767647783),(1819,6936696433977169379421),(1820,238047958810662),(1821,1824026575072108616),(1825,98967926202513),(1827,37783396502000237560561704),(1828,15053088161831360036940),(1829,1044962122311319761),(1830,10847144907794660253719),(1833,6125540256393235927987932551790632),(1834,1040455773099180175),(1835,1914089222441812010),(1836,106390084321065885076029457),(1838,623997044324487282614945054891),(1840,1085497267669303441),(1841,123705595469969),(1842,1657386792259166225),(1843,9187573055923462873297),(1845,106114617417881),(1847,1013428677642551441),(1848,7121240444704224657556),(1853,1121528813467697312),(1854,123709823328401),(1856,14314948153214964662301),(1857,1693419988130340967),(1859,891425031574052344718489354278),(1860,1085489020795486384),(1861,1121528812594897041),(1862,9187564039926302974112),(1863,1121520016233332893),(1868,1139543210835968173),(1869,11585037196439035723823),(1872,8633913992795529773222),(1874,100615582834826),(1875,16980459747),(1876,13429788193594314154028),(1877,1085494517279621265),(1878,1010270902270517682980094640178),(1879,7261399777570449922909246547361830),(1880,1085495617529675945),(1881,1121520017038999712),(1882,1139534415615631505),(1883,9187564039927443488925),(1884,9187491975182486315153),(1885,7121289988149154676881),(1886,9334921794992437723281),(1888,1360122824748253201),(1889,111830250545370408986271794),(1891,103916399558813),(1893,96768164479022),(1894,66497856824778177679360139),(1895,13208332681419566800943),(1896,1121528813870096557),(1900,83568722632727),(1901,824254950418817166),(1902,70126220951324129169359015),(1905,105560699969583),(1906,66800715464475091397607563),(1912,76472675437228434505547921),(1914,6493974569610130817105),(1915,37782510950181813489213480),(1916,119859250946183),(1917,66498483964537087903039633),(1918,66196547657538609962229900),(1919,76472675473257231524511897),(1923,126447528566823),(1924,13872496536165609562177),(1925,136900741759129),(1927,9298244509318241558704),(1929,41875144472763757057525538908229812372),(1930,13356496611058255355951),(1931,1824007880823758854),(1934,1085495066498539680),(1936,98967926169768),(1938,108203104088588605979025455),(1941,8633945489401927565418),(1944,931005871798895159291025457210),(1945,15975961310911032246286),(1946,869298093987930257),(1950,8855491099955487432747),(1952,13577938607485915627568),(1953,623994322211679260863409545230),(1956,109412029912708484048576559),(1957,869297544030847121),(1958,83569393803297),(1960,85772108308513),(1965,15827824379233628250134),(1968,465519862336850895076083253388),(1969,1085473625686122641),(1973,9298212957725321977899),(1975,1139543212782264497),(1978,1990746),(1979,9298244509318174482601),(1981,11585257889863274291250),(1983,16106922065),(1992,435805674616520401644369838214),(1993,1116971880478531599),(1998,1925178),(1999,83571004612695),(2003,2072666),(2007,123705326968925),(2008,1013424279059169433),(2009,1013430323420274833),(2011,1990714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25021c8c72b0721 0x191431f82450b62 0x25065ca8b7a8e57 0x15423e8c3cd0fa1) (w 0x6040fb49b18a22 0x279e4f3889c9377 0x225c44d84511a61 0x2a4c2bc49e99122)) (q (w 0x1e763b1879c93d7 0x27b63b8880d15b5 0x1076211841d0f09 0x1542211c1d51e41) (w 0x12ba4f7c6e90a3a 0x252a4b6c38912da 0x19ac47349fb865e 0x280e21d8a9291cf))) (q (q (w 0x259a4c1c6b51305 0x286658d8a1789b6 0x2812512c245083d 0x1dc1444a3799d2) (w 0x207a144cd910486 0x145c43e4a39802e 0x21a42f54a479232 0x5c20f888c90d3)) (q (w 0x88436e8ac894a3 0x294e33586568dbb 0x20d252ac95b1d9d 0x185450e4a5783c2) (w 0xa5c4114a618322 0x8b612a822c9047 0x328a534c6e7095d 0x120433b4a6b84de)))) (q (q (q (w 0x207419789fb0d96 0x5c46b5467787ee 0x29c6563844294df 0x532539c0551b8d) (w 0x24ac7444a75824e 0xc246af823a94ef 0x160c33e4a958542 0x226437988928cfb)) (q (w 0x2a7668788989537 0x23f254fc2e71125 0x2e5c44f4a0f941e 0x1c22553c8971132) (w 0x5e4759470984aa 0x18ba556cc8516aa 0x2ace44c889f09ea 0x18d255ac3890abd))) (q (q (w 0x46c47946d58daa 0x46e32c845111ee 0x224a32cc6b909e9 0x4ac12b48f78e6a) (w 0x2ade0ac85df1b62 0x2af64ac8cfd1201 0x2afe0ac80911b61 0x22545068e111471)) (q (w 0x19ac4b04acb9136 0x224c4fa83a895a7 0x22fa1d4c8870a8a 0x1b4645186d10dde) (w 0x3ae2451c6e9113d 0x99c4434ad582f2 0x2d1427482fe84cf 0x13a60c881951d16))))) (q (q (q (q (w 0x105256dce670f65 0x33a468e4ae78856 0x2ba60dc8d130006 0x12fc57ac0d90941) (w 0x65c0d68ea095ef 0x2be60168028835b 0x13fa06bc74b01ad 0x114406b89fd0f6e)) (q (w 0x233a06bc88b111e 0x234c46688d91352 0x19f446c48cd91aa 0x19f600b88d511a6) (w 0x35da46cceb11a5d 0x15a250fc381143e 0x17443234afd897a 0x2c063f8888c95ff))) (q (q (w 0xc3a035c06b002d 0x1bac605430f800a 0x2c165bd80169607 0x5a3f0c6e90fc1) (w 0x1bbc06a4ac39586 0x104628b841081ab 0x27122e9c37b0ba5 0x1abc07f49c58dca)) (q (w 0x1006373840081ff 0x25322cdc1dd0b35 0x1bb402d494d8dce 0xde1be803680b7) (w 0x267a37ac6f506cd 0xdf4538499f82e2 0x1bde37b895e94e3 0x11fa31dc17b0c75)))) (q (q (q (w 0x101c28a447f8dce 0x1456378872a880f 0xda2015c15b0055 0x22a0adc361002e) (w 0x1a4406a4369960a 0x1bc6652801681ab 0x239a376c6ed1291 0x1bac4fd472b8dca)) (q (w 0x239e379895c8dd7 0x29c201bc43f006d 0x1a44203494986fe 0x2b442748a2c880f) (w 0x91c3f644e99ae2 0x197e32f84ac8fdb 0x15e24aec3371979 0xea44fb495f82f6))) (q (q (w 0x37321d4caf90052 0x2ba41208d910f16 0x6b474c8d210372 0x163c1d4827305be) (w 0x1abc4fb86ab1586 0xb7e0148af90d52 0x1ab41d4c9e70051 0x32dc40b869a93f7)) (q (w 0x221c334807103d6 0x9141b882730dbe 0x376c1c086130c8a 0x225c2d8889d0ab2) (w 0x12dc357888b0d56 0x279c0e083bd0aea 0x2c8c443437185be 0x1d2c2d781990372)))))) (q (q (q (q (q (w 0x29343db88950706 0x134c44789e91626 0x15646ed84b706e2 0xf34354889b0b1e) (w 0x222c08f86ab112e 0x27ec44889e70d5e 0xdc616f817b10da 0x278c53286530635)) (q (w 0x104c3cc87910e1e 0x194e1e6807103d6 0x28746c883a50481 0x194c44382e51b9e) (w 0x15dc20c86370c7a 0x225c445811f06e2 0x1abc0e0858f1136 0x22440c186a90d56))) (q (q (w 0x21b42ac8ddb13f6 0xb7c01489e702f6 0x226c5dc80d685cb 0x1aa435586af178a) (w 0x9cc44380710dae 0x27ec448817b048a 0x15c428585591bb6 0xa44f385351372)) (q (w 0x287206bc2df05ca 0x14e429a86d711b2 0xa44f380d7133a 0xa206bc2df05ca) (w 0x23ea06bc0d70d9a 0x213216fc8f90dca 0xf72172c84f0dca 0x34344fc4225844a)))) (q (q (q (w 0x223c44e8899112a 0x87c11081de86e3 0x9e44bc837483bf 0x232437288ca874b) (w 0x194e3d7850087bb 0x35e06b89ff0751 0x47c23286e51105 0x35c6e043a985be)) (q (w 0x2244761889c81af 0x13f408b8e368f5f 0x35c36648178a06 0x1abc44f40298052) (w 0x220e35787cc81af 0x21fe44286e710fd 0x372c4da89c70941 0x213c476891100e2))) (q (q (w 0x1d8c11248858dce 0xa61748028844b 0x1d443fe811b140d 0xba63be88be8237) (w 0x55a3bec7bf0fc1 0x4e609e8139009a 0x20fa3dfcf1302a1 0x73c38a47e182e6)) (q (w 0x76465141bf837e 0x7e419a41cf992e 0x1c56028813c83f3 0x1ea46cc05507c1) (w 0x15424bcc005000e 0x361c47d499d91ee 0x228e4518892936b 0x271e0ac81530bbd))))) (q (q (q (q (w 0x240448289330d2d 0x380c44e493393ee 0x27f449b49f7912a 0x26b64d689f693f7) (w 0x104a516c3af0889 0x20e2526c5e518be 0x2234130c89904c2 0x2b0e4a3865c94e3)) (q (w 0x2ea4cec99d1125 0xcfc46540bb81ca 0x552504ca0910e2 0x542025c04b0e2a) (w 0xe2424e41398272 0x2be6178854895d3 0x25c04a8171159d 0x2a1426c8576960b))) (q (q (w 0xb4c38684a2960f 0x12244958c628e1b 0x23440b088429613 0x23120b1c16310f2) (w 0x9bc57f4843884e 0x2c36686849c95ff 0x1462100c2010511 0xa262b4856d0842)) (q (w 0x15a6436832d1ef5 0x2c4e1a3834d0e15 0x22444478451069d 0x30d47248952962f) (w 0x29ec1b2851b0aba 0x19d433989cf0ee2 0x225c43a8a3907ee 0x2c7644c888d002e)))) (q (q (q (w 0x354c58e89710475 0xbf40e881dd113a 0x227c1858191044e 0xc9c58ec2f71126) (w 0x248a58fce430d5e 0xd8c32288991efe 0xbdc446889f163a 0x2b2404488971126)) (q (w 0x240618151029a 0x64403c80770a9e 0x56417b85df1126 0x74412040898d72) (w 0x1abc58f80891c86 0xbf444e40899c86 0x2c7628588e90a9f 0x1ad444f889b1cfa))) (q (q (w 0x227c731886d067e 0x1abc04482f7111a 0x227425b880e8113 0x2b566ae8ad50afa) (w 0x2b5429b80c702a1 0x1c2c09386b51136 0x2a7a063c1591c5a 0x145c7ba4b1f86ea)) (q (w 0x29144e7889b14f6 0x227c44b8875103e 0x345a590c89913ce 0x7746a98b2112e2) (w 0x21b40cb82f903a2 0xd041a2834304e2 0x25c6193830b044e 0x25b20e8c1d11d8d))))))) (q (q (q (q (q (q (w 0x2c8644781f70986 0xd2472181d11a21 0x74658989710e16 0x25c6747843d1559) (w 0x11042bc84b7080d 0x25c45608537113a 0x226c44f8a9f15aa 0x56435a86af1c5a)) (q (w 0x31c06b440783a2 0x1d4c50a8009163e 0x31e0e88159080e 0x17c19282bf0299) (w 0x252215fc12b03fa 0x2b5440d8ac1096e 0x226c44f8a45113a 0x2a7c35a86af12e2))) (q (q (w 0x31c13a8271002e 0x38b438540c782b2 0x31e0ac81d1018e 0x9c417b8ca506e9) (w 0x142c474889c83a3 0x145c3d344079136 0x39842fa894a8a6f 0xcfc28b87a71132)) (q (w 0x35c35c8891112e 0x1aec0e8888d002e 0x31c0e885df10da 0x64c04440d782b2) (w 0x3ecc4484089818e 0x226400b88970a6e 0x744446889f067e 0x35c13a86af0d72)))) (q (q (q (w 0x31c0e8886d0bbe 0x30c53a40d782b2 0x65c0d780650a6f 0xd3a0d7cec71c86) (w 0x2dbc50d888f1272 0x1aec73188f7024e 0x24ac0a847a78192 0x8c11f81150646)) (q (w 0x2403c802f0f9e 0x1ae40e880170f4e 0x2272011c2bf0192 0x9d427a872b05ea) (w 0x226c47b81af0046 0x1ae435a86bb1cc6 0x3b1c0ac80c7113e 0x30a2011c08901ae))) (q (q (w 0x8a044c079005e 0x2c8442940238d5e 0x3574220894881af 0x6be5aa8daf1512) (w 0x14f411e8aaf150d 0xafe63686de83a3 0x1e9e31f86d715b9 0x28e249cc0bf13cd)) (q (w 0x142c44c8237139e 0x321443689b9113e 0xbb40cb4949911a 0x386c4a482e315b6) (w 0x2c24601494b8052 0x1c2c2344a758b8a 0x2ab6177870a950f 0x5c1fb87710dea))))) (q (q (q (q (w 0x21b4014888d067e 0x32144a58a751132 0x23a24a5c9b9113e 0xa4560c88d067e) (w 0x227444f886d15ab 0x91473087f095bb 0x1b3c1b283670bea 0x28e41fb89cf0ee2)) (q (w 0x21b4446833f002e 0x226c70d8949113e 0x26e4642894b15ba 0x17824a4c0290a16) (w 0x207c4fd881d13c6 0xce44a5c9fd07ee 0x142c49c86b51116 0x26e444f8a931122))) (q (q (w 0x386c3258c8510da 0x207463b8fb69273 0x226427a86e707ee 0x227c28586b11272) (w 0x27ee642886d1372 0x22441a7864d0ac5 0x207c53288970dce 0x2a4c2858897129a)) (q (w 0x226437389fb1136 0x296a326c9b9113e 0xce44fe883d0ed6 0x147e14b851e8ed7) (w 0x207c4f188271f39 0x22441fb881d1136 0x1b9c371870f1526 0x2b764dc889f1132)))) (q (q (q (w 0x1934642886d13f6 0x27ec53a84068c9b 0x101e4dc889f0c9a 0x203434b85b11305) (w 0x22741ba827307ee 0x1de622887789613 0x15cc35c89af0f4d 0xc9c19f888d1612)) (q (w 0x291428f888b080e 0x193453a889d13ce 0x252444489fb1136 0x26e444f8a931122) (w 0x24b2203cc8510da 0x914139888719e6 0x101c2b889668c9b 0x22743b983749293))) (q (q (w 0x1dcc141864c8ee7 0x101c44a850b1292 0x214c3bc888f113e 0x22744dc89e7148a) (w 0x2a4c44888891136 0x22343858d028c9b 0x26b444c477390da 0x321428587730c9a)) (q (w 0x29144f38407113e 0x2582326c89b1372 0x367c1ba47738b66 0x275a4a4c18105e2) (w 0x6045ca89490682 0x19343b988991582 0x142c444851f1116 0x21b444f8a931122)))))) (q (q (q (q (q (w 0x22742038895190a 0x226c4dc8a4513ce 0x227c285889d15aa 0x226c642886d1372) (w 0x136c418888e8a3f 0x22545498891096e 0x193628f889b080e 0x5c28f82ef150d)) (q (w 0x21b4014888d067e 0x1dce4dc889f190a 0x29ec4a4c6b9112d 0x226437383f7103a) (w 0x321456e886c92c3 0x27241e989a8935b 0x19a40f08b19111e 0x13d4506894d0bce))) (q (q (w 0x258419389ad112e 0x29943fe88271116 0x207c3da881d0e1e 0x1b9c53483f70dc6) (w 0x2a4c448850b1132 0x321443689b9113e 0x147c20388951136 0x142c4b38b1687a7)) (q (w 0x1934203889b1526 0x27f44a1464d8d72 0x2244326888b0672 0x21b44dc889f1526) (w 0x1dcc444889b190a 0x1dac4a0888a8c9b 0x1ac50b888f08a2 0x2a4c448850b0c9a)))) (q (q (q (w 0x321443689b9113e 0x222428f889b080e 0xd3a1e9c3d30ee6 0x223c228876b1f3a) (w 0x2a4c448850b142e 0x222428f84071136 0x21b41e980170ee6 0xf4e4dc889f190a)) (q (w 0x27ec1e944079272 0x1dae2d9878e8c9b 0x2dec36680d71139 0x14f44b9870b0052) (w 0x14e429a8d5d1b5e 0x272c4b9870a8ee7 0x1dce29e88950ee6 0x2c043c7c9cb13b1))) (q (q (w 0x1dce29e877309a2 0x24e65808b4109a1 0x14e403e8beb1b5d 0x22724a6c9b90a4e) (w 0x225444c86cd0ed6 0x10ac44c476b99e6 0x2e843b549619072 0xbec4a6888f12c2)) (q (w 0x221c17b893906aa 0x1dcc29e84d11602 0x1dce3cc84148ed7 0x15e40ac824514a1) (w 0x225c2c588908f33 0x221c679888b1273 0x1abc122879904ca 0x23c20c86ab0d5a))))) (q (q (q (q (w 0x2352047c5770af2 0x26e4047479986d6 0x2ddc44a494d8b96 0x23c285894d0b62) (w 0x23c2938891112e 0x2586354889a929b 0x2ee4447494d929a 0x14d44dc83b3129a)) (q (w 0x1aac04785270d52 0x20f43d184a2929b 0x253421247a388a2 0xf34209408f811e) (w 0x25361618114884b 0x26a24d6c1eb126d 0x224444b89e9173e 0x328c44349af9136))) (q (q (w 0x27ee02a840493af 0x224444d8d0d0abd 0x208452f85e48abf 0x5c46788d5079a) (w 0x237c29088f0941b 0x227246fc8f911e6 0x6046ce4a879f3e 0x2b56359807c9583)) (q (w 0x2b7608f832d126d 0x20ba584c0051a75 0x3012589c40b1b6e 0x1cc0b34b178c96) (w 0xfb42f24b1f83d2 0xfec56843e587ca 0x135c25843ed9ae2 0x3ddc5ac4b2188be)))) (q (q (q (w 0xfdc3b887809647 0x2c465888dd2964f 0x214442f816510b1 0x2c440b5885c90a3) (w 0x23440ae887890bb 0x2302428c85110ba 0x20ba42ec8c30b06 0x7ac4b44879897a)) (q (w 0x2cae3cb84169623 0x2a4a598c2e1032d 0xe343bf4b358b3a 0x11542268c9b008a) (w 0x31e420b83e5073e 0xf3421288190b06 0x1ed44108a5f1332 0x302459e439f895e))) (q (q (w 0x2aa41bd8cf11a5e 0x173c353868106fa 0x13e2340c4eb180a 0xb1c0a94b3b8a22) (w 0x33e003805f019e 0x5a62148169105d 0x27da163c7af113d 0x46c40f47af948a)) (q (w 0x22444d488968237 0x7746fb4b3f912a 0x16c44a4b4b85ba 0x16e44c889d04aa) (w 0x127a5a6c835123d 0x146804b578f52 0x1bbc3748f2a96bf 0x9a411d4b63802e)))))))) (q (q (q (q (q (q (q (w 0x15f25b4c1b703ea 0x137458081590f36 0x3ac3cdc5df0e16 0x27aa5b6c0290e16) (w 0x1e444349eb8b3a 0x169c0ee8dd896df 0x206c23e86c896e3 0xd945a187850ce6)) (q (w 0x16f41fb881d0ee2 0x18be1fb87f30c5e 0x19ce1b286270d95 0x21f2189c4510625) (w 0x1a1444c49b39366 0x1c42124b73913e 0x197c5de4b778856 0x2f0c59e8381075e))) (q (q (w 0x2d1459689f10702 0x197e2e283ed17f6 0x2c2a4f8c4db0af9 0x3e425143ad875a) (w 0x1ec439089c1028a 0x11444f284ff0f6e 0x351c24786a681f3 0x3b441ef41458af2)) (q (w 0x28b42d244a3842a 0xcd404686b50b1e 0x6440fa8b951922 0x19043238a2f07f6) (w 0x144685408d8052 0x324400f807b12f2 0x6540fa83430476 0x7745a047218052)))) (q (q (q (w 0x1c8635f8721011a 0x214c3bec4cf0ef9 0x2342d88893113a 0x1afc01681590e42) (w 0xcd40fa8b7a8e43 0xa43908d7b0b8a 0x84a390c6bf011a 0x219a109caa1172a)) (q (w 0x224c44e877d15a6 0x16c45bd802d0d6a 0x84c390817d02b2 0xf7a3bec6bf011a) (w 0x1df40fa83070b8a 0x84c390817d0052 0x26c2046c6bf011a 0x202433b47218dd2))) (q (q (w 0x5e40d74677986a 0x12340328d94835f 0x15ec5aa8d5d03a2 0x8ec44341d18a7a) (w 0x15e455d8a8a891b 0x1ec61a28f628efb 0x1ede6ce8a9309cd 0x39ec2928e8d1525)) (q (w 0x143421087848a4b 0x1c44263840b105e 0x107a210c4af0f86 0x19fc2bd4867849a) (w 0xe2425e84a08cff 0x236139808c9363 0x2bd2516c235145d 0x6440e94ad38986))))) (q (q (q (q (w 0x2bd615d89cc83a7 0x11a259ec165124d 0x171472e4b459686 0x2e060dc8c1696fb) (w 0x2e0e0db81b901a9 0x2b42539ca730be5 0x3ec25c2c5c51c96 0xa44464b8b8302)) (q (w 0x2e5e36186569727 0x81c00480e31519 0x113c32d40e38052 0x1fac37c87390526) (w 0x189c3048bad0fd2 0x10c008820f0396 0x2ca411988550746 0x20844ad86e30e96))) (q (q (w 0x21a41f4881f0ffa 0x160462542338b06 0xfa6359889a8527 0x21d2227c33911d1) (w 0xc1c51746098cd6 0x284a313c02904e6 0x216c54946b38ec6 0x14f42bc47e980fa)) (q (w 0x216e2388d548fd7 0x111a546c5830ac5 0xaae1fc83590556 0x23a44a184fb0ea1) (w 0xc525ccc66b052e 0x1c3c5ceccdb1c62 0x14025cfc2970ec2 0x27525d0c40f0ac2)))) (q (q (q (w 0x217a287c50d0a1e 0x954588485f9e9a 0x2e962fa86ea93ab 0x245644e89151125) (w 0x2ea643280d91165 0x331a377c6ef0ad9 0x1b442a28f3d0de6 0x1bcc5b146d1910e)) (q (w 0x2d8e17d80168de7 0x285c4ee80d9111d 0x21f4691811f0672 0x24240d18e7b1d6e) (w 0x2d8c479824910c6 0x192c14b85250b1e 0x151405f806b1e56 0xa445882270d22))) (q (q (w 0x244c37988ff002e 0x22fc3748f6a8de7 0x7ac11380170da2 0x7ac44546d1912e) (w 0x114440046e9912e 0x1ba635786e89003 0x22c35a851f17d1 0x147e37484db09b2)) (q (w 0xbc427983bd0f4d 0x13ce2b78489002e 0x2e54279859b032d 0x13ce2b780170116) (w 0x247a2cdcd9f002d 0x22dc44780d9110a 0x260a458c0170052 0x5c35289dd8052)))))) (q (q (q (q (q (w 0x1ba428f84f3044e 0xb443ab8718942f 0x2ea43e0887f1476 0xa445988651092) (w 0xf8c29d859b002e 0x223c25b889703da 0x1ba428f84f309de 0x12241c080171b5a)) (q (w 0x1ba428f84f309d6 0x21ac7a588b083db 0x7b431186e7032e 0xbe427784b7142e) (w 0x1ba428f84f3002e 0x1b74324836883db 0x1a940f683750686 0x147c279856f002e))) (q (q (w 0x5c27982f30dd2 0x243a0f6c51f0dd2 0x122645a8f93126a 0x1b9445b84631221) (w 0x18f417289830912 0xbcc1b484190882 0x65455082450af6 0x118e11380170052)) (q (w 0x65c244c27f1461 0x13ce00b808b172a 0x65a2b7ca550eb9 0x21aa2cdc017172a) (w 0x1b9c44288b701b2 0x226400b8029111e 0x1b744ee80168dbb 0xbe42cd81971e96)))) (q (q (q (w 0x89c27984ef0d4a 0x223c0f68463096e 0x7b637480170a3e 0x226a244c489002d) (w 0x1ad403882df1002 0x142c17284191406 0x1bc42318bc10afa 0x118e00b8b95032e)) (q (w 0x5c5ca8da3002d 0x1ba444b848908c6 0x118e0f68017172a 0x12264b387e914e9) (w 0x2a8431e89830759 0x5c5ca8029032e 0x147c7bb89668a3f 0x15e44cd8aa9090a))) (q (q (w 0x5c231888f0afa 0x118e0f686e9044e 0x5c1ac8f4b06d1 0xd662be83f90116) (w 0xa445b86e71165 0xd642bc451f802e 0x1ba40f684630d6a 0x3642b782d083db)) (q (w 0xbec42b43598346 0x23041ee801706b2 0x266c244435983d6 0x223c26d8be90afa) (w 0x163c124885d06b2 0x1b9c46280bf0c96 0x7b43c38f6b07ba 0x89c00b80290dd2))))) (q (q (q (q (w 0x5a0f6c89703d6 0x1abc01643599282 0x7b4368888306b2 0x7ac0d9888a83db) (w 0x1abc4f341b3912e 0x7b40d9806b1116 0x27d40f6c89703d6 0x15140f688a286b3)) (q (w 0x6ce00b81b306b2 0x7b64b489311e49 0xd6600b854513e9 0x118e29c86130dbd) (w 0x15be45b86e51169 0x21aa2cdc06b13cd 0x13bc00c46d18dce 0x15ba00cce6f1aba))) (q (q (w 0x336a2b7c0170052 0xa5c18a87671342 0x332c0cb46dd8346 0x60417b82fb1542) (w 0x1ba62c888a3002e 0xa418283071461 0x10444554307802e 0x22dc650852510de)) (q (w 0x2fc17c86f30dba 0x188c0d98029060e 0x5c1b783271146 0x1ba444583078582) (w 0x1b7417c8ca48dbb 0x243a36ec9e7002e 0x1bc47bb89110dca 0xd0c1a08b79002e)))) (q (q (q (w 0x2a8400b4341802e 0x17440cb46e980d6 0x17d420c83530c92 0x1044531842510f6) (w 0x266452f86e900e2 0xa5c47883150ed2 0x230445789090a4a 0x163c1248911108a)) (q (w 0xa403580bf0c96 0xd0419381b3002e 0x279c11388a30dba 0xbdc1838910817f) (w 0xd4c4c881971eee 0x2fc0c18aa106c2 0xd7a1a0c0171146 0x65a279c19109e6))) (q (q (w 0xe9600b84f3074a 0xbec17c81df032d 0x60c5508341074a 0x228c05f8441002e) (w 0x5c0c18aa083bf 0x65c1108e608683 0xe9645180bf0682 0x5c0c182f909e5)) (q (w 0xe9445180bf0682 0x243c18388c8817f 0x77c37282f905ee 0x2fc1a283a51eee) (w 0x166c1ba40bf802e 0x2fe05f88a3002e 0x368a0efccdb1115 0x5c05f827904fe))))))) (q (q (q (q (q (q (w 0x9fe2c78b74817f 0x27fa05fc0bf13cd 0xa40ca81910f2a 0xd6405f43078a8a) (w 0xd6635480be8683 0xa41ba81810609 0x5c2a283a5802e 0x2222279c0bf0682)) (q (w 0x223c0fb88910626 0x222c54480170052 0xbc431b8577096e 0x1abc35681c10dae) (w 0x226c1a0801709e6 0x3dbc05f861306b2 0x222a1acc0bf002e 0x166e05f84f38d5e))) (q (q (w 0x174600b81831781 0x704344863d0749 0x15144dc8aa90dbe 0xd6405f843b002e) (w 0x27f4106443b8682 0x1d0c4f186899122 0x142c0d98cf3045e 0x17441a080bf0a7a)) (q (w 0xd0432282450d5a 0xd6405f843b0b36 0x24f434d889c8b37 0x12dc679822f0e8a) (w 0x166c36f85770cd2 0x70432285b1048a 0x6cc1ac85d10876 0x2fc1a080170a8a)))) (q (q (q (w 0xd0600b80bf1866 0xd0405f81dd0381 0x2a8c18a40bf802e 0xd0637388f483bb) (w 0xa45d480d90da1 0x1f621acc51f002e 0x1d0c53285e70c4a 0x1a444b4858303da)) (q (w 0x10ee76e85a683db 0x23a2cdc0bf1535 0x10ec2e682870d4a 0x2252047c0170052) (w 0x6cc047888b03da 0x1aa42c7889b048a 0x166c11386af017e 0x9dc13e8da2811f))) (q (q (w 0x18c2047c017011e 0x17d420c831b1562 0x224436f8577023e 0x2fc0d988990c9a) (w 0x89c5ba85b1052e 0x5c014864b0b1e 0x1a94350886d1c26 0xa45ba86ad0b96)) (q (w 0x5c17c80bf044e 0x7b2143c64b0b1e 0x2fc0d988951c26 0xdd40bd8183050e) (w 0x226c4458017011e 0x225c2cd86af0d52 0x316c75a877c811f 0x23c44441ed8306))))) (q (q (q (q (w 0x1fea047c0170052 0x384c679875b0d5a 0x2fc0d98c5b0832 0x5c1b7808e8367) (w 0x5a047c59b0366 0x1b342cd808f03da 0x23e05f8135017e 0x2fe46286e71195)) (q (w 0x3641c484510e19 0x16c425b81448367 0x1ea475b85530942 0x1d743af8e7b12b6) (w 0x68c1c481b305a6 0x1ac444d86ab0d6e 0xa444780d9011e 0x159c27f4145802e))) (q (q (w 0x3214285887b06da 0x23c450386811cf6 0x1adc14b81451222 0x23c358889b0d56) (w 0x3ec07c4145911e 0x47c3d1833913ca 0xe242858eb710de 0x22dc45588af1cf6)) (q (w 0x226c35586b7028a 0xa4447808f0d62 0x23c35c888b002e 0x301c6018e7a81f3) (w 0x23c35886ab0b8a 0x15e207cc0f9028b 0x3e426d899b0266 0x3e604786b7028a)))) (q (q (q (w 0x87c2cf8a731f21 0x12141ba84ad042a 0xaac1c087a104ee 0x188460783690bae) (w 0x2aac2be82f91802 0x51600b84db0af2 0xc5c232811f0681 0x1d641ba89ab064e)) (q (w 0x3214167827710fe 0x15f4607844706d2 0xa5c00b85791556 0x23ea0d9c89b0a3e) (w 0xc4c28f42878682 0xd6414381b3096e 0x3e405f8145111e 0x1adc35586b11136))) (q (q (w 0x2fe429808f0d72 0x4d407cc6ab011d 0x3e44f380bf00d6 0x5c1418e60817f) (w 0xa0c220867e828b 0x18dc31c867e8367 0x23c355808a850f 0xc4e0c084e68117)) (q (w 0xc6e04580bf002e 0x5c0c08b951681 0x2fc17880168683 0x22c00b8c43032e) (w 0x12b469a888e86b3 0x1d9c2c0859f1452 0xc9c10a8a5b0be6 0x194c44d83c5074a)))))) (q (q (q (q (q (w 0x1ac424283a900e2 0x29dc20c8aa9190a 0x9e43228641178e 0xc6c2858359032a) (w 0x15bc0c087b705be 0xf74047814505ca 0x22c00b8c430682 0x2dd207cc0f9017e)) (q (w 0xa414382f70bda 0x3e400b8181044e 0x3e604780bf0116 0x5c17b8b41002d) (w 0x6046ce85d91e3a 0x2fc04582f701f2 0x5c05f82fb002e 0x5c2a288a30117))) (q (q (w 0x2fc35587cc817f 0xb205fc08f0116 0x22c05f808f0d56 0xe943558d64805b) (w 0x1abc4fa802d110e 0x223c0fb8f5a8117 0x22440ef8a890ebe 0x18dc2bb84b71112)) (q (w 0x66436684630382 0x1aac3548dbb1136 0x22c16286ad0dbe 0xdd40c080290d5e) (w 0x27d400b802d110e 0xdd42b985988117 0x1b344fa808b002e 0x22c13986cc8117)))) (q (q (q (w 0x22e00b802d110e 0x12dc26d8c51111d 0x22c2a28a9a811f 0x216c44740bf802e) (w 0x22542a589af000a 0x5c01688870052 0x77c4b78a1281f3 0x169c2d281990706)) (q (w 0x1b4c2bb841901f2 0xbec17c86830d42 0x225c0c182650116 0x222444d82970b1e) (w 0x1abc44588e10052 0x1ab4448817b0d52 0x5c01688871396 0x18642234145817e))) (q (q (w 0x172c1e986df0aee 0x272c35481830a8a 0x2fc00b802d110e 0x51604581450d4e) (w 0xbe40a2874d01f1 0x99404582fb0a8a 0x222444d82970306 0x222c35688e10052)) (q (w 0x272c0bd86a90d5e 0x2fc00b802d110e 0x1a8c2b8888081f3 0x5c4e580f91516) (w 0x2fc045802d110e 0x5c5bd808a817f 0x221a045c6ab017e 0xd441aa802d13a2))))) (q (q (q (q (w 0x22a05fc0170116 0xbe407cc0171866 0x74c0e04145802e 0x22c1a3802d110e) (w 0x5c05f80f90d56 0x17aa045c1450d9a 0x3c3a05fc1ef07a2 0x279a07cc3750426)) (q (w 0x9cc09a41458116 0x22c00b802d110e 0x4d604581348383 0xbe45bd8ed10669) (w 0x51400b802906ea 0xb444381350382 0x1ae03588a28383 0x51404581350382))) (q (q (w 0xdd410a8b7a8383 0x5c13981c1028a 0x4d4035802d110e 0x25b400bc1450116) (w 0x245c5a888f8805b 0x1b04430406b802e 0x208452f85e51032 0x1aca045c017079a)) (q (w 0x1cec1c68739188e 0xf3443481f10e7a 0x4d600b87d30fbe 0x142c4828419160d) (w 0x10463c8adf00d6 0x11344758135008a 0x17fc045845508a2 0x179448e85f50bfa)))) (q (q (q (w 0x21a43da8a5f151a 0x23e41e684af1042 0x1abc35d8583124a 0x1ad444d86b9122e) (w 0x5c113830b121e 0x10642158b7e828b 0x245c47c806b0fa2 0x2c2444d406b802e)) (q (w 0x235430488d68383 0x98452841ef91ba 0x13bc4f541f1911a 0x2c040ac8fb28427) (w 0x8dc70d42618e16 0x227c7d783f7103a 0x21b4446889912e6 0x5c2ef8b010e16))) (q (q (w 0xa1e3268e7c846f 0xb7e00b85bd12a5 0x30d4172c01706c9 0x3674143431b8f0a) (w 0x1c2c58081590683 0x216211bc5df046e 0x31c2a4435190be 0x230c47288c4818f)) (q (w 0x1dc44343599196 0x227c3c0888a86cb 0x1d8c20a4369911a 0xe9600b866086df) (w 0x54a1d4c0170da9 0x5c257406180c2 0xf762a5888687a3 0x221a09dc13b1071))))))))) (q (q (q (q (q (q (q (q (w 0x5c1b7443b937e 0x118e6f3891286df 0x5c228866b10c1 0xe161c2841288cb) (w 0x2bba250c2691be5 0x9dc67944af80ee 0x139e356889e84ef 0x9fa27fcd7d1139)) (q (w 0x199c44d427f8d56 0x152e2c4889a8a3f 0x1a322b3c64b0d15 0x192c2c7456f8c96) (w 0xdae00b836a8ae3 0x11c2156c64b0559 0x5c2b644718c96 0x162600b86988adb))) (q (q (w 0x1a522c7c0170d39 0x5c34b4599802e 0x117e22f889a8b37 0x18b22e5c0170c65) (w 0x5c36445cd802e 0x175e00b86ce8ba3 0x15aa2f6c0170d95 0xaa444d456b802e)) (q (w 0xd9e00b83668553 0x16322fec0170c69 0x192c297458d8c96 0x18863258a908a5f) (w 0x204a205c0170815 0x5c40a4625802e 0x18c600b8ae08c5b 0xfda319c64b1771)))) (q (q (q (w 0x5c40d43f7802e 0x18de00b86e28c6b 0x207a329c0170fa5 0x5c4104661802e) (w 0x1a0600b88188ccf 0x20a2345c017104d 0x192c5f6468d802e 0x1a5e3258c0e8d2b)) (q (w 0x20c234cc64b17d5 0x5c643469b802e 0x1a863258bf68d3b 0x3392354c017105d) (w 0x5c5a846b18c96 0x1b0600b884a8d6b 0x632364c01710c1 0x251444d418d802e))) (q (q (w 0x154600b85508d97 0x1d92366c64b1bad 0x5c57546cf802e 0x178600b85e08da3) (w 0x1c02369c0171235 0x5c49346d5802e 0x1b7600b88548daf 0x289a234c01708d1)) (q (w 0x5c49646e3802e 0x1b9e00b89368dcb 0x292a12ec01704b9 0x5c79846e9802e) (w 0x1bce00b89428de3 0x253a380c64b1be1 0x5c4a8470d802e 0x155e32585568e33))))) (q (q (q (q (w 0x31da39dc01712a5 0x5c4aa4743802e 0x2b600b80ac8e8b 0x24ea00ec64b0039) (w 0x192c24147578c96 0x18ee325863a8907 0x59a03ec07d1135 0x5c3fa4167802e)) (q (w 0xd3e00b834e8eb3 0x1c420d5c64b0355 0x5c4e44711802e 0x107e00b841e8eb7) (w 0x11b23aec017100d 0x192c2f8446d8c96 0x1d7e3258df88be3 0x208a3a3c0170e8d))) (q (q (w 0x5c4054763802e 0x1d9e00b88688ecb 0x27a23b4c0170fa1 0x5c3ce47878c96) (w 0x1e7600b8afc8f2b 0x2332274c4e91135 0x192c33e47a18c96 0x1e8e56d889a8cfb)) (q (w 0x2aca3dbc0171539 0x192c62447c1802e 0x1f463258aca8f9b 0x25723a8c0170ea1) (w 0x5c11247d3802e 0x1f6600b8b12844b 0x2b723facad51135 0x5c06b4801802e)))) (q (q (q (w 0x70e00b81c281af 0x268a403c0171295 0x5c4fb480b802e 0xa2600b82889027) (w 0xf4a3bcc0170ef1 0x5c4ce43d38c96 0x157e325855e902b 0x2c7a3ccc0170f31)) (q (w 0x5c5124819802e 0x207e00b88669037 0x26b2410c64b14e9 0x5c0604823802e) (w 0xe7e00b839e8183 0x46a413c017164d 0x108208dc64b002e 0x192c5af4421802e))) (q (q (w 0x1ebe00b87ae9053 0x226a339c0170ce5 0x2c8444d482f9cce 0x18be00b862e9063) (w 0x226a422c64b1205 0x5c0b4465f8cbe 0x19de00b867682d3 0x2d12424c0171679)) (q (w 0x192c239484b802e 0x215600b887888e7 0x1aca119c0170465 0x1fa444d46b3802e) (w 0xaae32582aa8fd3 0x226a00bc0171731 0x192c13f4237846e 0x192e59a8e7c84ff)))))) (q (q (q (q (q (w 0x291a42cc1711421 0x2e34238485b879a 0x234c0d288ce90bf 0x3e613980f890c3) (w 0x2072432c1911461 0x116c1e8486787ee 0x37242cd445b8a2e 0x21ae335859a90d3)) (q (w 0x21be25884610c41 0x145c19c85e10631 0x10642b54319823e 0x21e614b86248bc3) (w 0x395a43dc0571d99 0x179a43fc6670b06 0x199c52f87691c4a 0x28ba440c1e10bea))) (q (q (w 0xa41398d910782 0x193c2f643c18006 0xf044698835065e 0x179c2c1885d1222) (w 0xfdc333881d14be 0x1ab410382030c36 0x7842fa88810d76 0x2c2a327c2170bde)) (q (w 0x17bc44b488188da 0x10ba327c64f1107 0x90465c863905c6 0x15c40dc898f036a) (w 0x17bc10b820300a6 0x33b411a8b7c910b 0x226e1fb880c846b 0x28b42d348a38b36)))) (q (q (q (w 0x228e33588a29157 0x22dc14b8e390c6d 0x166c45a48b19196 0x1d8449e8cdb1c02) (w 0x2322459c6370ca6 0x66445888b31146 0x22ac2d886391b22 0x15c430d8885046a)) (q (w 0x17bc10b82030c9e 0x228e3b488bc910b 0x199c52f87fb0bd1 0x1ab444181e10bea) (w 0x33ca442c5ef110a 0x13742bb48b1960a 0x1cac38385d69167 0xfdc40e889f111a))) (q (q (w 0x22cc18147079446 0x1ac42643038e0e 0x389c2bb84b70e76 0x2c1445881590e32) (w 0xc0c0a981550192 0xf443e186bb0d5e 0x221c3338a5f0bd2 0x12dc39d889c80d7)) (q (w 0x25438c8e270aee 0xdd41788159159e 0x1f0c52f85e900d6 0x18e465c83d10cce) (w 0x169c68985b10b92 0x17d412481bf198a 0x220c327857103c2 0x14c02780570006))))) (q (q (q (q (w 0x2b240fe831f0d76 0x1abc30d861f07f6 0x1ae10b85ef110a 0x356c0dfc1990db9) (w 0x221c04a82450c72 0x14c02781e1030a 0xefc5ee802903fa 0x2bc456483fb0aee)) (q (w 0x186c327857100d6 0x1abc30f837f0006 0xb842f78217110a 0x15c40358af11972) (w 0x2214357861b0c9e 0x1c1a029c2170bde 0xa435d86af0bea 0x2bc465c82e300a6))) (q (q (w 0x85c357861b00d6 0x17bc2b8864f110a 0x14c161815480a7 0x186c0358af11972) (w 0x2214357831f1592 0x15c410b8057009e 0x26d2027c64f0bde 0x1aec357859b0cd6)) (q (w 0x14c3b488f880a7 0x199c49e8a5f0bd2 0x220c0f085f50ca6 0x22ac2d882350d76) (w 0x186c3278571040a 0x17bc02782070d5e 0x228c461404f842e 0x2354208887280a7)))) (q (q (q (w 0x2563b48a4680d7 0x20943bd823706cd 0x1ac50480950bae 0x2b24161887b00a6) (w 0x25846b28cb90582 0xfa410b82070406 0x7842f7804f1b12 0x20f44d9406b8bea)) (q (w 0x1d0c3b4887c840b 0x112410289a7103a 0x2546c885a10a3e 0xf0413982f10c4e) (w 0x7842fa805300d6 0xdfc34783e90c36 0xb0c43d82bb0c3e 0xb0410389611592))) (q (q (w 0x85c1018d651972 0x1ae0278d890bde 0x17d403587691231 0x13c2f7896103c2) (w 0xce447086e680d7 0x1ac47d88bd10ee 0x32e416082c310f6 0x2b2410181e11aca)) (q (w 0x258410b85ef040e 0x1ae0278d8907d2 0x14e029876919a9 0x14c04ac3f70ee1) (w 0x1ac5be8b7b048a 0xfa44b082170c36 0x7842f7804f1b12 0x91402942058bea))))))) (q (q (q (q (q (q (w 0x71431b8dbb0ef6 0x7842fa82050782 0x32e417182070006 0xfec6c4820315fe) (w 0x258430d806b0c3e 0x17bc02783e9042e 0xcbc12282e480a7 0xf040e288cf1b76)) (q (w 0x297c2f38581046a 0x22f431b86670ef6 0xb8c02988f311f6 0xfec0358aff1972) (w 0x80c30f861b0006 0x36241f48961040e 0x17bc0f085f5009e 0x1b04460404f842e))) (q (q (w 0x282c14f40539186 0x54a035c895112e 0x2ca2054c0a9027a 0x7640e941c58b66) (w 0x126c25a888e83a7 0x76606984490706 0xdac34e8c351d59 0x8163d483d08407)) (q (w 0x230c4608f251149 0xc0e14b8b3e842f 0xc0a18fc69b1181 0x25843298a290d5a) (w 0x22ba181c6ab111e 0xc7c18189610d36 0x1abc44784b71f4e 0x1ab459f430392c2)))) (q (q (q (w 0x1aac16e828b063f 0x114424f896101a6 0x1ea4514830312c2 0x223c25b83d10ca6) (w 0x15c438f85a71f4e 0x10b2181c6ab12c2 0x182a1dfc50d0862 0xf0631b877b10a2)) (q (w 0x22b2208c61913e5 0x3594176888713aa 0x1aac47f86af117e 0x55c0ac8202885b) (w 0xfbc4568403052e 0x65c17182c10586 0xf045d58411085a 0x22fc4808a0f0702))) (q (q (w 0x1ab44b086af0d7e 0x1dec3298a290d22 0xd8435586370e96 0x23147a489128407) (w 0x17d46dd88870e92 0x914193850b0dbe 0x107c234840b14be 0x12dc4b082030cce)) (q (w 0x1a8c35584d509be 0x136c1b08a9f0d5e 0xefa101c30309c6 0x11a4354840b0652) (w 0x230448588fd083e 0x3e9c1b08a9f0406 0xc0c26d84e3096e 0x327c43642038d5e))))) (q (q (q (q (w 0x102c289819712b2 0xbe417988930d52 0x80c25b888d1f4e 0x2dea101c30309b6) (w 0x56454f85490cc6 0xc0c26d84e30406 0x229c14b867c8407 0x80c38f85a68607)) (q (w 0x80e35589610ae2 0x113a1dfc2971015 0x13bc0fb43c18a3a 0x104634e8c3487df) (w 0x1872086c10d0125 0x25417244038806 0x126e1608196885b 0x8641ae450d83aa))) (q (q (w 0x147e16083008a27 0x158c1c1858112c5 0xcbc23445638d66 0x1726294807c8b43) (w 0x30922f4c95b0ccd 0x654180443f887e 0x27fc2f7c1910592 0xa5c3a8460b82b2)) (q (w 0xedc3d386de8c33 0x18544f9835b077a 0x1cea1dec1950a5e 0x2f14319461d8b62) (w 0x39ec4f08c5a8c4f 0x15142ef464f82b2 0x173c21f468f8c16 0x1a3c6d886150cca)))) (q (q (q (w 0x182c327860b0a8a 0x2aa415f8d76887f 0x185429e86df0d06 0x2c4447e45cf86b6) (w 0x1aa43a588bf11fe 0x9a4443827f0c6e 0xafc3fc8419048a 0x64416484b70d3e)) (q (w 0x1abc36f8683087e 0x220213fc61512c2 0x1e5446042bf8d32 0x46c14b88c3117a) (w 0x46e20c82bf111e 0x6446b882691c45 0x154c61e82168c17 0x9a42d8888f110e))) (q (q (w 0x18fc3ef8a291102 0x46c3298cf10c8a 0x1a0c2b8827f0c16 0x1abc36f86ab0cd2) (w 0xd6c30a89610592 0x2eaa10bc5cf0d5a 0x154e10b861519e2 0x106428585511125)) (q (w 0x85c2e7843f0aa6 0x85c35583bc842f 0x2eac5e28bba877b 0x154e30a86ab0ae2) (w 0x1aca2e7c0d310f1 0x230c28a863f8832 0x22f2327c5cf1172 0x12c4069864f10f2)))))) (q (q (q (q (q (w 0x22fc24b88108c9f 0x215c28a87d50832 0x11443bc86191172 0x19a418386af087e) (w 0xd6c2a986df042e 0x1ab444884950c2a 0x12b41c1864e892f 0x10fc3568497111e)) (q (w 0xef418386ab0d5e 0x6542b384870cd2 0xd6c2a986df042e 0x11443a843bd8c2a) (w 0x85c1de889c892f 0x2324588890e877b 0x22e458888d28aa7 0x1d2c3cc85530fba))) (q (q (w 0x221c12286370ef6 0xc1c1de8d2114c2 0x85c21f86af0d56 0xacc36f421792c2) (w 0x2f1c0ca85670702 0x114431843078c2a 0x238444984bd1122 0x224c32a886c877b)) (q (w 0x223c44e888b077a 0x1b7c2428306877b 0x41c1de87010962 0x258418281810222) (w 0xd5413c89ff0d5e 0x6440ca82c90a8a 0x85c21f86ad0c2a 0x1bca183c5ef0223)))) (q (q (q (w 0x2354461811f065a 0x85c35688f310fa 0x1aac4b086af0222 0x1b7c334811a86ab) (w 0xdfc21a82b304fe 0xc1c30586af0d5a 0xb2435589610ae2 0x21da08dc6150c8a)) (q (w 0x21842c1832d1936 0x1c3c52f836d062a 0xa5c31b86670ec6 0x1ab40c8833503c2) (w 0xc1c3058111042e 0xb2435589610ae2 0x3c9213fc61506aa 0xefc329836d0fbe))) (q (q (w 0x19042d8827f110e 0xc1c30582170d5a 0x185435589610ae2 0x1b7213fc3550592) (w 0xefc0f5836d0346 0x9fc1228269110e 0xc1c30582170d5a 0x185435589610ae2)) (q (w 0xaba13fc3550592 0x22fc34185351516 0x106408d88490702 0x11a45e38645064e) (w 0x22e443888bd1036 0x1854357830704fe 0x44410b843f0d5a 0x46e1268eae8223))))) (q (q (q (q (w 0x85e0c881f50669 0xb3213fc7c30ad5 0x36c2157c2cf1c9a 0x19404d42b395f2) (w 0x11241d842cf84f6 0x2cfc2c1888f0cb6 0x6640698bd5112a 0x1d8451482cd0c4a)) (q (w 0x18dc3298381052e 0x1aac2b8888b112e 0xa444486af12c2 0xc1e2a085330a7e) (w 0x25da1aac4bd0dd9 0xc1c54f4085810a 0xef6385836d8a7a 0x1abc445811f18c9))) (q (q (w 0x21b421e8daf111e 0xf4c429889109a2 0x142c0ac85270a72 0xef4014888906da) (w 0xef67a88892823f 0x16aa08fc36d023e 0x77c35581990ae2 0xebc35786370ec2)) (q (w 0x26e45c5876b0772 0x14e408f815913fe 0x2c04014888918f6 0x2c044ec811e86db) (w 0x248408f436d86da 0xbc42ef443586da 0xbdc75e811f086a 0x47c0ac84350bbe)))) (q (q (q (w 0x1204364436d86da 0x9d41f6443f8896 0x14ce14b8b9c8897 0x2cb213fc27f1005) (w 0x9be13782690db6 0x2c5a0f7c1ef11b5 0x237207ecb9b01fa 0x1d4229aca0914fe)) (q (w 0x1144379875b0d8a 0x219c53d453f852e 0x154e2fb887e8a83 0x20a22ccc4b70b31) (w 0x7dc04745ef81de 0x18561a28374811f 0x249212bc17104ad 0x282445c46199c42))) (q (q (w 0x1b0c18a45358a6a 0x19063a4888c8c63 0x33cc1b7464f9132 0x1956238807c86df) (w 0x3c40b98aa513b1 0x54a332c0290006 0x1992031c0631dca 0xa400180f10206)) (q (w 0x1a0e1a989d88ccb 0x1f431282971115 0x5cc06981030272 0x1994096812b0d06) (w 0xa400180f501e2 0x1952078c0291112 0x2d9207ac37f0a62 0x287430b8a1d0c1a)))))))) (q (q (q (q (q (q (q (w 0x185e064814c8207 0xdfc1bd8c8517b9 0x1be41988e808ccb 0xa5c08e81190da6) (w 0x4660cd81a1077e 0x65a08ec0d905a1 0x1822198caa11aca 0xd1c07c468f96d6)) (q (w 0x105207cc27306ea 0x16b444a4347870a 0x6641c185950b62 0x214c08e8ad30e76) (w 0xf443d486370ec2 0x2234538815a870b 0x223c543838482b7 0x3dfc39043858d22))) (q (q (w 0x1aec44f8891011a 0x31c44986b90d5e 0x16564f7889e818f 0x31e44582fb018d) (w 0x1fc234ec0231b55 0xbcc591469f8046 0x20fc19846a39ae2 0x362435c85708d8b)) (q (w 0x1c0629586448db7 0x1c1e2cb876f0cb5 0x2a7c38581af0275 0x31623080c48e33) (w 0x1c7e2a184850761 0x22320fcc19103f1 0x29c43db47518276 0x1dbe75088868ed7)))) (q (q (q (w 0x1be20aec15d0ec9 0x1c1237cc07500e6 0x1dfa210c421103e 0x13f4281803f1056) (w 0x130425c83c70da2 0x12f437743c788a2 0x1d9642a889c8ddf 0x1aca2b6c4bf0ad9)) (q (w 0x143e2ad850f0742 0x13740ba81db0cb9 0x76e3ed85c082eb 0x244c2adc74712ed) (w 0x1fa42bc4779910e 0xdec1dd8dae8eff 0x5d632e81750072 0x14e66d785390af5))) (q (q (w 0x15f23ccc0e50961 0x3c23bfc4dd0efe 0x195423740f1800e 0x195601489ba88df) (w 0x3a823d3ceb71cf5 0x1c02547f9951e 0xf0e01483c28097 0x225c70989591e81)) (q (w 0x165443648039132 0x339c4fc45959126 0x17a4594480b8dda 0xf443288b568bd3) (w 0x36606c86350c4a 0x1e02328ca7106d1 0x2274543873b15b2 0x223a408c3f70ee2))))) (q (q (q (q (w 0x1e4649455f8abe 0xc540228316903f 0x390c0648956862f 0x10645f185d6904b) (w 0x20f649789d89053 0xd6e032835b02ad 0x25c3e7805f0011 0x356415b82e702b2)) (q (w 0x65a15bc5591b62 0xb9e59682fd0d0e 0x1e5c3d4880f0019 0x3625e8b3b07a2) (w 0x15646d8852b056d 0x15762ae875a856f 0x1a1e1c48b2b07a1 0x2cb22c9c5930cad))) (q (q (w 0xb143e7c3ed17f6 0x21460cc82cc9093 0x1caa3f2c2810fc9 0x39ac65548618a22) (w 0x219e0ac837504e2 0x21ce074802f1299 0x65a15bc275056d 0x2afc0a780330192)) (q (w 0x17c03b8159132e 0x224243dc5df1b62 0x1ab435585f51e2a 0x19a435786df1116) (w 0x221c333863514be 0x227c4ca811f0dc2 0x3d442ac8361101e 0x227427f8961023f)))) (q (q (q (w 0x1b645e08f7e9107 0xfdc3dd83e911ee 0x15642a481591106 0x220e44e84ff023e) (w 0x13fc59783e90e69 0x20a436c48859132 0x20742d883e911ee 0xfdc39d88850f76)) (q (w 0xd5c4ca8ca104fa 0x13fc08f8883064e 0xd842a48f51113a 0x327c5bd411f8ab2) (w 0x47c2a48f5104fb 0x321208fc8530ab2 0x15f42e485290d32 0x1a5c24482aa86af))) (q (q (w 0x12b42d1823a8913 0x259c24784850d4e 0x136c00c877d0952 0xf0c0c88215043e) (w 0x38b4160827106be 0x660ac8023035e 0x10dc21e8a891c55 0x660ac80190a72)) (q (w 0x11cc29e889b0f5d 0xb0c69c806d0b92 0x9cc5bd81971132 0x1b641f837504d6) (w 0x3ee40780fb10f1 0x225444885631c39 0x106444c86ed07d2 0x15e42bd8be9096e)))))) (q (q (q (q (q (w 0x3ec52f85c9155e 0x222c17c889d0cce 0x1b41a289951942 0xd840ac801909a2) (w 0x224c42980291112 0x47c4494019823e 0x193455d40fb835e 0x193208fc4d91512)) (q (w 0x47e08f85790952 0x3ee0ac80fb077a 0x14ec29486991b5d 0x13440ac85c9190a) (w 0x225210fc0fb0a92 0x8c41c1826b96b6 0x22647098ae70dda 0x16c43cb874b1072))) (q (q (w 0x33cc39d83d10c6e 0x2fa425b84db113a 0x3ec2a4821f0af2 0x660ac8019110e) (w 0x3ee64286990b91 0x87e26e83570af1 0x10d42be8aab1a6d 0x6410f84dd0af2)) (q (w 0x1aec445427182b2 0x21b444e889f089e 0x142c2be82710912 0x87c26e8579086a) (w 0x193210fc1590032 0x5642bc821f1b3a 0x643bf801909ba 0x87e0ac811f02b2)))) (q (q (q (w 0x62078c0f10011 0xd6c0cb427185ee 0x3cd400c43578186 0x36b21adc2711942) (w 0xd6e00c835b05e2 0x9c61388b410031 0xd7e40787411c3d 0x640ac82f71d75)) (q (w 0x225c403889086c3 0x14744458da507d2 0x227c44583c110da 0x65c44e86631e96) (w 0x640ac82f705f6 0x87c4498361064e 0x64178835b10da 0xd86178801886b7))) (q (q (w 0x31ec00c80e501e1 0x31ea078c21f06b6 0x86c30a43c38d06 0x259221ac9d91df2) (w 0x65c0348ac31b52 0x10d400480b705ee 0x5640a88157009a 0x87c1ad8c7b0032)) (q (w 0xd6c63d868306c2 0x31ea026c019043e 0xf0c00c4435934a 0xe0221bc21f06b6) (w 0x454018801b1466 0x3a44ec8069128e 0x10dc0a88157086a 0x31ec00c8159009a))))) (q (q (q (q (w 0x346a00dc21f06b6 0x2762018c4e101d2 0x10d41e183751ce2 0x640ac8bf50062) (w 0x6c10f835b18f6 0x13841da84b2809b 0x1a417b803880d3 0xe6078835b0032)) (q (w 0x87c1ad83c31929 0x87c44940698032 0xf0c59788988787 0xbdc25b806916b2) (w 0x5640788039022a 0x6c28583610032 0x1f432c872a8073 0x3be417d889d0a16))) (q (q (w 0x13410d8279029a 0x2eac44f89d906a6 0x31ec00d81590062 0x6401c821f06b6) (w 0x5644ec835306ea 0x87c1ad8c7b0032 0x5645a482708037 0xd6c63d83611b3e)) (q (w 0x3a40784039843e 0x2af41b7404d8032 0x43c02684b30706 0x65c3f088870072) (w 0xd8400c801b05ee 0x6610f835b18f6 0x6e47f855b117d 0x2374427816d120d)))) (q (q (q (w 0x438b80e08073 0x2641fe8090809b 0x2660d7875080d3 0x2a7c2ef85d317e9) (w 0x29f42be40f18032 0x2c54078c15901e2 0x24c2838ba2843f 0x5642ef894700ce)) (q (w 0x87c6d88a9f005e 0x1ab428942718032 0x21640a980c90d76 0x251c033809b04e2) (w 0xbc2ef80f102b2 0x6410f8a9f1b62 0x65c1ca899281e3 0x9c603380650702))) (q (q (w 0x32c13884a70125 0xbc0788873022a 0x2a7c2ef8db101d2 0x3c600c8159043e) (w 0x36c210fc1590a45 0x640ac821f0afa 0x9e62be8a9e843f 0x87e00c8159043e)) (q (w 0x9e600c815904f1 0x15fc64281490061 0x45406582708063 0xc46d8802f10e6) (w 0x56410f827901d2 0x15f42ef40318032 0xc600c81590062 0x324170851f02ad))))))) (q (q (q (q (w 0x138c1678281032e 0x19c0ac802f0136 0x13746d885df128e 0x13ca0a4c0190062) (w 0x1d2c10e861b12ee 0x225c1f08637080a 0x7407a81491b4a 0x3c400280031746)) (q (w 0x221c04d824500de 0x564017809300f2 0x36c42ef894700ce 0xc601884dd0032) (w 0x1e63858099153d 0x15e2018c0190062 0x36c458084dd190a 0xeec00c81590ea2))) (q (q (w 0x6bc38540f18062 0x3c40178a9f0293 0x1ebc44c40f18032 0x6404c870a843f) (w 0x904211824284e3 0x3214237819c84f3 0x1406585790a52 0x9c426e80e9022a)) (q (w 0x15e20cec0f102b2 0x253408a819d01a2 0x56413880e909ba 0x2a2068c0f1000a) (w 0x271c28384711b12 0xff458780050006 0x21cc0ea81970432 0x129c2e9838100d2)))) (q (q (w 0x3c407481150196 0x36c401885df153e 0x3d406881590032 0x142e98b0f0702) (w 0x56407481150196 0x3442ef8a9f01e2 0x86428640f58032 0x3c40ac802100d2)) (q (w 0x36c454f80f5128e 0x2a7a010c01901a2 0x45600c80d1179a 0x22740cec4b70dd9) (w 0x135c295889909c6 0x3446d88a9f01ea 0x138c0190062 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,37783396438947093193326672),(11,37783396492986988374745143),(12,14429986849),(13,70730425426523139070091278),(14,981902925864427635),(16,968383333976301601),(17,102816082436129),(20,1581239),(21,5679292591859628260814357327429649),(22,56630755123222),(24,118211459735585),(27,72845750544066088493457553),(28,9298167925028925964321),(37,544759510679549845812714528907),(38,3172948079714691530758),(39,1941675),(41,70730646787462470421659686),(44,39216688545572550453213186462837874828),(45,9150666050919712956463),(48,66497856833787026402918539),(49,507612241893141447603477659787),(52,7563957791725995540616),(53,109416420787241579843117103),(54,557138004562515395422585069712),(60,118210386133025),(62,121510666362994),(63,12618009843415447429145),(66,747748125482682656079890096145),(68,435807790716356108556700885127),(69,4612203991214985011282),(70,596757829361011390874142089307),(71,6937200646598519608488126743208027),(74,321),(76,8302003212652836487201),(84,544759510679549847462585925770),(86,9150666050926625734753),(88,562985691509030944),(93,64987511238522682488291475),(94,139104932995244),(95,1630361895557357579),(96,8634085085595334041626),(98,64987621918987124745617555),(99,1121519465471008826),(103,4462655047742850250367179798225035),(104,123709487636513),(106,1035928528602734689),(107,963870386016952423),(108,4464630028179209642009),(113,614088988509009120326826672262),(120,118206695006241),(121,117657945956491),(122,118761685311521),(124,8892384591956231446688),(125,8302030248548144652445),(126,76171514199764864320847987),(127,1121528813870080169),(129,76171477306276165736333480),(134,537328847096122236276697055372),(136,139104395567159),(138,968389381894234145),(140,34760565182894980355907613),(141,487304290122605574295806762269036482232358),(142,1396163716931960857),(143,1013428126611669137),(152,34759827421229969580310534),(153,8486497689285307326664),(154,145657968840508864789447987494046799118346),(156,544759510679549847462585991314),(157,83572547919905),(162,1117019163975868536),(163,14630608971),(164,8302003212652500885537),(165,121508719665298),(173,11806997176647462387744),(174,1441187618846122009),(175,1008911879848984609),(177,1008911880117420065),(179,463901001343385614),(180,53332219731985),(186,4564077015904263599206057160867974),(197,4612194984013112664081),(198,2312459644814704246859858115428399),(199,222104838832168),(206,119305132712039),(210,13355960682153648021546),(213,76171514199764863649734771),(214,70729023460508926341406892),(215,123709487816849),(217,1085491218207735953),(218,127008761110697),(223,91812442529834),(224,1035946121862733938),(225,1657386792527601681),(226,108203325485551235583762470),(230,1035946122198278278),(231,1040455770481967273),(232,626470204061668936626499461265),(233,1053970418393014441),(236,5570617367),(237,15053047625036465766440),(238,6368825186185023938097789209231366),(239,1396218146784206886),(246,1139547610023469201),(247,623996742056138868812214173756),(248,131954281414688),(249,6369414462570566893675908771987500),(251,117659959230487),(252,8671005642625155195053),(256,594282250333222840224126910603),(257,1139547611030298790),(258,343),(262,1558374120105402394),(264,9187564045424129376432),(265,9187491979030776979601),(267,8486344547104082747565),(271,13873086586891230036083),(273,8744693534779314937998),(274,8634112174271494750222),(278,11142342363015744405542),(281,2515303550009019421672902249234470),(282,623997044324487282064853688491),(283,105563586183201),(286,1139534415279661201),(292,623997044324487282064853745838),(295,1013430876867133593),(299,66496713050082214595928203),(302,1441187617638187025),(304,1013430325567782945),(305,33851841631294956146851856),(307,97318390079534),(309,127556637212711),(311,9187564043225642967215),(312,118206560526369),(315,869292046471782415),(316,98967791911054),(318,136902150955153),(319,1670888794243072032),(322,4868293345967603203088656224075916),(323,123708481151121),(324,15054128499941815549984),(329,9150666051478663774307),(335,13355929156955920621615),(337,5050916748232006472816148891484312),(340,100617327632498),(341,616566683415326501548720259187),(342,819754100241612915),(343,93702598165046504173453352),(345,123157450194977),(347,596751179088330802360975368225),(348,12322934004627232448526),(351,69521278381153046150914163),(355,111834936590378910347878450),(359,72845455256526777952116872),(367,66528037503049),(370,175926223011888),(371,75264524642104469603319961),(372,8265006138415116664865),(385,579425458704555253046377447483),(387,139103053553821),(388,1085468127255675049),(391,1035948325248360595),(392,4612194984015327617083),(393,1085491220019945625),(395,1414163272303001611),(396,940939013525403961419945697309),(397,792315780396442806751290949684),(399,111834973420823260053561394),(408,70729281728434558066852000),(409,11585118260682304167978),(410,8486322025807343861928),(416,1085491215993086097),(419,100948663637102303664816142),(423,128657490935890),(424,1008911879848075288),(426,544997684231807063),(427,5131994377749018893908951772061841),(428,76171182126821592487378992),(431,767587811867935584195201949751),(434,79724190720046),(435,175926223011872),(436,1441290432110084144),(437,175926222913568),(438,1139532212229529633),(440,13208985781440458965030),(444,34457559077345613054541842),(450,117657945710647),(451,31132939250393692286320680),(453,1666466560019808338),(456,117580358841978371581755464),(463,4243233078744349106190),(466,1441214007528095791),(468,62129386946608),(470,1035946675981140177),(472,995413729243398294),(478,123155772538913),(479,4243233054552609906714),(480,4612231017210728374301),(483,57495885442121480643095490468843241478),(485,842273747645841542),(487,1121520016703504534),(488,428),(489,123709890822259),(490,100957481266341228285886534),(494,69519950035409910881108014),(495,8597218666330316988586),(498,1630361895557537869),(499,1630361895557636173),(500,1794162),(502,1121528813870227632),(503,9187491977934889467927),(505,6862891440529069260833),(507,413),(512,37783101309053563839332412),(513,1080994218401693837),(515,132506252452040),(517,53332488683552),(519,183623811153990),(520,123624471480745503207333920),(521,183623811153934),(522,183623811121166),(523,183623408467982),(526,224307956056145),(527,4362469408),(528,240187873082070948748495945753),(530,1504261105521393678),(534,4362567728),(535,74962256293718160435437736),(537,990912320115400731),(541,1040455772025577518),(543,517967839459205205),(549,9187564043224904753297),(555,747788628630165314667079491631),(556,34458149440711615975153682),(557,563008783400542234),(559,118211795902578),(561,9150666053128802877545),(562,4612231017210795745367),(564,4362567712),(565,7708226831593123118503808989888592),(566,69521278381151396816289907),(567,995415378645115026),(568,981901281160478835),(575,1020120928945470868044624134224),(577,69521278376613707965841523),(581,91282533294896196627071023),(582,96768433111086),(584,72544183262030422334472224),(587,522480784801194034),(589,12684984488),(590,1540279456911474758),(591,1540279456911474710),(592,1085496714558021798),(593,616566985941785177053134708909),(596,1013428676904624273),(599,61057211016662830317445259),(611,1837521980254421017),(612,11142914413086481973295),(616,85772108693537),(627,1794172),(628,41875732783973988881666786822137716850),(632,136903761952921),(634,131957099831405),(636,544988887400505424),(638,1558296054712647754),(639,136349643186265),(640,1558296054712582170),(641,1558295504352788506),(647,14315155339691296514137),(649,9298023808194401697969),(650,72846488431799449416114208),(652,1837537373954220104),(656,108203325485551235583762519),(658,1121528813467689120),(661,132505379938449),(663,1117027412326383731),(665,777520042916281053504187359287),(666,1135012671697158205),(667,56826413324833400894414988),(668,1139534415212970144),(671,37783175023969513712836634),(672,563012083009683516),(674,139104932995265),(675,75264192533143952200892568),(676,123155504037921),(677,129208120270962),(678,563013731606028348),(679,11342651512),(680,53332488618016),(681,4612203994514123972650),(682,109412398870107955571154991),(683,7505115550093174195750185911320626),(686,34760196392147388622708762),(687,12618608894192758186006),(690,4482848325663525781442146834940040),(691,1117027411990839411),(692,11585257889863609835570),(693,1585320401323032608),(694,12986944724889504055321),(695,1135041810500321395),(696,15705333875),(708,206716307144792),(709,32342123342433154566053902),(710,15436898419),(711,206716307046488),(713,111829918476949987696984103),(714,1135030261869314080),(716,1693472765024043112),(717,206716307144808),(718,123708548259985),(720,68723839295520),(724,2072682),(741,1657386792527724592),(742,1657386792527921232),(743,83020845899831),(744,1711436585663037532),(746,827035228702344553834146553870),(747,1711436585126035516),(751,123158188490785),(752,1585381974309830688),(756,517972787999858726),(758,1711436585663037500),(759,7932937721842857205875),(760,69823362077433436214272115),(766,1657386792259289136),(768,13577366650331427610672),(769,62476251402708055010567876863376916520),(770,1085494517279613073),(771,37480722275694266527842348),(772,4612231017211802509372),(773,75264524664630714949877933),(779,56826191963904516446953612),(780,9298276029016866521177),(782,15637356632),(784,9298280537014675341427),(786,3691397142),(787,596758433602663867491290783859),(790,47832447205401),(791,309521583996839002461234921512),(792,94905289052747901348233258),(793,8043753311868605218931),(794,8121122904),(795,432),(797,76473708689101886349090931),(799,114906146496582),(800,105560699953184),(805,123709756219537),(806,15101305032),(807,131954280620064),(808,11807051246234492158096),(809,420),(810,1013427576855863319),(814,65289927079803932852248712),(815,9187564043225575850098),(816,416),(818,1085491219013042333),(819,424),(825,940931148534666677370927718460),(827,2535598340524442603861469882122289),(829,921139219441970303187357696050),(830,70730646814484620961644594),(831,1085491219214500000),(832,58830046847058),(834,563012083009781840),(835,56630687907854),(836,12766200861177051578427),(837,940939013525403965817992208413),(838,4612172457219889520669),(839,477898053803740949863398776939),(842,8523377665534265466995),(843,1135044009322422387),(844,981902930294153331),(845,517970588104065111),(846,1008909132612771873),(847,842269348055228449),(848,6863013045421294633075),(849,76171514199767613636927681),(852,53332220182560),(856,569508639874179046496250486899),(857,58829979648070),(858,58829979648014),(862,972895731307700371),(864,517972787932479526),(866,70729281728434558066753693),(868,63779392733266),(869,8671014676764995158130),(870,15235113075),(871,32989308665882),(872,50032745693198),(873,481918149437308975),(874,35738154827808),(875,436899197002973213),(877,1859771),(878,26391433527334),(880,8265010643115799937057),(881,1441187618040840209),(882,463901001410535438),(883,32989308600346),(884,2398346971401226027025),(885,563009333223759931),(886,66528037625944),(887,12987052816778589241376),(888,113648177709826069249294394),(889,517946946456313882),(890,1441214007528095776),(891,4464621025927824416800),(892,213858165866511),(893,13651153631026661179442),(894,216055242899462),(895,213308745809960),(896,1085497266796888209),(897,224851335921670),(898,224853617901608),(899,61484056442545548688442607980019204146),(900,111225787599529898595065903),(901,105563586494497),(902,62129386676241),(903,3547451),(904,1585320401255899168),(905,3186967),(906,981886983751221391),(908,968379483202002977),(909,3514649),(911,76170591772482038731997334),(912,563003285842821152),(914,3350817),(915,216057524879400),(916,32038452888361113923944458),(917,563016481593196636),(918,162181455118376),(919,32644945142686766466457614),(920,1058442131310518414),(922,138553095626845),(923,3350823),(924,218258695880776),(925,8121024600),(926,17531121683048928624328710),(927,3350827),(929,14020088505352482938909),(930,35737282281489),(931,303),(932,62126769430560),(933,3547439),(934,9335174029561080512725),(935,3186995),(936,105563317993505),(937,1040428282691068039),(938,1040450275608043655),(939,7785363769252576936051),(940,50583642456090),(941,517964540790104090),(942,238048629882912),(943,1135041810433212531),(944,3547447),(945,517946396431958042),(946,1116946039740956704),(947,58830449360938),(948,59380809293866),(949,1657456617153757288),(950,13208332681418425950255),(951,8633913992795328397358),(953,237499880882190),(954,1013428127618302105),(956,72544183036792158325964814),(957,3547457),(958,9187491979582747443345),(960,1441220604597854256),(961,563003285842886688),(962,224306009833544),(963,12766200861174300074010),(964,1824024375511933004),(965,1040455773166362759),(967,1139516820342177945),(969,8855486620552029077654),(970,481941791085092944),(971,3514703),(972,972895731106128019),(973,968379483471134753),(974,12987052816778924843040),(975,222108463186019),(976,7505070978810781986962331767668786),(977,9187564043226246914162),(978,28110587807869520008265734),(979,1121528813467205789),(980,3514711),(981,9335174030110903435477),(982,626446022704158281875865084041),(984,1085473625619013777),(985,1121528813870252205),(986,3514715),(987,1657456613932204080),(988,623996742093032377856596476104),(990,842269349062525062),(991,5111711971772808855189187672096916),(992,13577938677313427013680),(993,3514721),(994,9187564045425672847533),(995,5050916748228279694518374927663136),(998,981904029939548275),(999,9187577559523090161840),(1000,8634112159971267207218),(1001,14020088509751536082989),(1002,132506251927705),(1004,8043483056850581782560),(1006,66524815949856),(1007,3449191),(1009,3506368),(1010,1085494517749325969),(1011,72845344589573134576918664),(1012,1013431426623348850),(1013,1139534415279685789),(1014,277330306866150151540777033775),(1016,85771571175457),(1018,14832820338),(1019,74961702814824861019668632),(1020,8633913992795529773191),(1021,15705260107),(1022,3416435),(1023,66496823744058005826723980),(1024,409863304178384925),(1025,111230473644551596780822575),(1026,7932924208295196278922),(1029,108206793631067478386597926),(1031,68727597850712),(1032,614091104940710548289591189563),(1033,1693489814769139825),(1034,1135030266030063648),(1035,856711332602670283501880361034),(1036,463903200903553035),(1037,11878801440),(1039,1085463728604979335),(1040,76171514199764863985188979),(1041,481918149437284378),(1042,465518956195888506315555872908),(1043,68723839295536),(1045,183624683593798),(1046,5050916748228279694518374927654944),(1047,9187564043226247209074),(1048,968391028141899890),(1049,36573880323514957748928556),(1050,562985691509047338),(1051,4612122915974116933661),(1054,1085473623807074457),(1055,869290946961080477),(1057,1080966171660525626),(1058,950359589014364275),(1060,9187564043225575891120),(1061,1842040971433672736),(1064,170435509936178),(1066,544988887064903712),(1069,9298212941230567546955),(1070,8634112156672665083962),(1071,72543851193611646823170163),(1072,4612231017211466883163),(1074,1135039612953428137),(1075,7121289985399368458273),(1076,931007080761626270971523440756),(1077,1693422187489157224),(1079,623997043992364815143595565171),(1082,563013732679901244),(1084,63225878470678),(1085,4543804502870193125925789109411873),(1087,517973337956999210),(1088,69521278381153046150840435),(1104,28455182449),(1108,1008927826593251472),(1117,53330676416537),(1123,544999334170386520),(1132,128657491845263),(1135,7261716727097430492021553269448794),(1136,119857236893723),(1137,106392593294463480296775777),(1138,563012083009724464),(1139,62128917250080),(1140,563016481593065532),(1147,138553499271261),(1158,563012083009323025),(1162,1117015858796429344),(1169,563012083009585200),(1172,1504264404458881094),(1173,14832836817),(1177,113648177709826071799431264),(1180,70730203588192353089085454),(1183,544997681681260576),(1187,119311441690777),(1188,1532010),(1190,7969808679346279465096),(1197,3481959),(1199,1013430876934512797),(1200,2072690),(1203,8486515705333084250312),(1204,11142297321521979711530),(1205,96768432914478),(1208,1121520013012082833),(1209,139103321661585),(1210,1085495067505336465),(1211,11142315338119512449038),(1212,9866182799),(1213,34456378341592113233592338),(1214,132504104607790),(1215,9187564043773855203488),(1216,14020088512500382261301),(1218,13577348635934796931113),(1219,563012083009462289),(1220,623996742093032377855321178280),(1221,37783396483980339681173563),(1222,8892375605650315198640),(1223,1044962122311065775),(1228,3481935),(1231,4462667441652123926058495919726737),(1232,3449143),(1234,120407060603014),(1236,111829881547431942942285874),(1237,3416379),(1240,12618117938603604238358),(1243,3099395317540793450536),(1246,3481903),(1248,3449175),(1249,15053101674829869383732),(1250,13872514559911175839769),(1251,67707963330606158870315041),(1253,1139516820342284448),(1254,1040432131183337622),(1255,3416445),(1257,12765664862997775466522),(1259,1040428282355720238),(1260,12953419929),(1261,139104395559032),(1263,132503030800430),(1265,3416411),(1270,124528251687765581851271200),(1271,563003285104230429),(1272,1121520016703488160),(1277,71334740861516985543000203),(1278,85768014356507),(1280,9298280537015010918515),(1282,1040432130981970062),(1285,128650578813027),(1286,8634058116775201751104),(1289,1504261105521393734),(1290,842269899086766219),(1292,9187514500331140153544),(1293,118211795427475),(1295,8892344074404670046384),(1296,3481969),(1297,1135030266030686301),(1300,3449203),(1301,6494024117452704669832),(1303,9298244509318241452204),(1306,4612208486566060326944),(1307,8523413676186657964167),(1308,3408064),(1310,1918659564040838266886),(1311,32340684347767820887670790),(1312,93469629595694),(1313,1693419988130209817),(1314,138555109056627),(1316,11142315338119445266446),(1318,3984978658962830868494),(1319,8633913992245169733770),(1320,12885295136),(1321,13651153631026661310514),(1323,770184260119650354),(1324,14020088509751603503133),(1326,7969930299079226622057),(1327,3481963),(1328,9335169526511208628397),(1329,13355929156955450859567),(1330,3416427),(1331,11437499296285878313007),(1332,28723617905),(1333,1085494515534741673),(1334,1085497268072161425),(1335,65289410557456870878118033),(1336,131954281414705),(1340,8634040080387332194393),(1341,14020088508102268911676),(1344,118211594215559),(1345,7932924208295196156042),(1346,9150670557827942711496),(1347,136349643120727),(1348,123709622509772),(1349,136904298930380),(1350,109412398879118454434881627),(1353,123709890977992),(1354,72844680538322124993282214),(1355,8634112159971199967296),(1356,9187577558973267247304),(1359,123158188458017),(1361,17833685210871661313736710),(1363,13577938677313427013729),(1364,132506252378321),(1365,123709555318944),(1366,1121501872613720097),(1367,123709823721632),(1370,12618090917005437362198),(1371,67707963330605608711839777),(1372,136905573990569),(1375,67706930240855147390500897),(1376,1085491218744877209),(1377,64987289796530653948436616),(1378,563003285842837578),(1379,1080987620124303517),(1382,13356005721448725102666),(1384,1121528813870252208),(1385,12618117929805699014681),(1387,132502963167313),(1393,13577312604388260847663),(1394,1585329197751697440),(1396,1540287703315832914),(1398,1657386792527921249),(1400,1085494518957400233),(1401,1585333595798052896),(1402,1040432131384664214),(1403,12618009843414642122777),(1405,76473708761179823500034248),(1408,105563586428961),(1409,1441220604597854240),(1411,614091105974079552172769075408),(1413,1035946675981140168),(1414,1540357522304196690),(1416,91277847448039477437923375),(1419,9298280541962477576307),(1420,75264635363109005894017224),(1421,1121520017039089872),(1422,8154222073037676503100),(1426,13208413754460270772294),(1430,1121530463808970968),(1431,62128917282904),(1432,100616858042521),(1433,9187514500331140169928),(1435,123709555343393),(1436,61147003124512628533347499552801423432),(1437,4612231007314721300560),(1439,111834272426527463511351346),(1441,1842040971433844776),(1443,3210111812980367835146),(1445,8597025012095827361942),(1446,76171181577315914944495658),(1447,3911169165215450349574),(1449,1085491220019650705),(1450,123708816728209),(1454,127000640020519),(1456,76171514199766513923891408),(1459,1040449725516660871),(1460,8892172917275381571719),(1462,118209782186017),(1463,79724190687278),(1464,1117024664487215270),(1465,1135039054674198608),(1466,8560329705972183711912),(1467,12322934006825852723217),(1469,16711688364),(1470,76171514199766513923522731),(1472,8523238035801190350995),(1473,824254950284402785),(1474,9187564043226314358960),(1475,1504264404458881038),(1476,792729753094414482),(1479,1058470170803388525),(1480,1855549574514278488),(1481,1499200),(1483,111830250518345513156714546),(1485,9187564043226314358984),(1487,130872714015390714659561527),(1488,856755456070499190318653775898),(1490,1067421837338091579),(1491,127558852821031),(1493,139103053611165),(1497,114852565094406983399596124),(1508,972895730301067417),(1513,198465338834984),(1514,127008761258150),(1519,11806479219254303875113),(1524,1085491220020125856),(1527,9298244509318174744777),(1530,121510733349021),(1533,136903762043084),(1539,9187564045425740357849),(1546,111229698818183583327068231),(1548,9150422813659485626426),(1550,139100905865373),(1552,9150548930945954291766),(1556,53199119357155448965939336),(1559,13651153627726985224245),(1560,14020088512500852293692),(1562,1842034374364004401),(1563,13208413748962376736809),(1566,111829918476942290041921591),(1573,9150666051479267909830),(1574,100067437764751),(1577,968382784086392978),(1588,1121528813870399686),(1592,37783396502006285545832488),(1594,972895730300936330),(1596,1558304301117038618),(1597,123155772473377),(1600,11806479223652350337056),(1601,1747432393037717551),(1604,309514329703889416103032922159),(1612,132502963200081),(1613,1630361895557619754),(1616,106115557032093),(1618,106115557187752),(1620,96218677100583),(1625,13651113095330338922551),(1626,9150670557827942441133),(1629,98416425255046),(1631,1035946125889290374),(1636,1040449725651321031),(1645,1396179110363324454),(1647,777520040665260331767813251119),(1652,127008760782983),(1654,1121528813870399654),(1657,9664061455),(1669,56826413423925238221193362),(1670,15435751495),(1673,1040455773099180166),(1674,1035945574924869696),(1676,127008760193063),(1681,9298172442926029996188),(1683,123159598211216),(1687,1085495068646342832),(1689,4237642543515028428393852329292736487647207468),(1690,111829881506892948957519927),(1694,968374537145409671),(1700,56826413423925238221193367),(1701,842269348727054478),(1704,123709823385689),(1707,1040455770549117063),(1708,96217066512527),(1709,127558852501670),(1710,123709286916241),(1712,132503232192687),(1716,132503232192657),(1720,1121528814205984944),(1721,136905372598441),(1725,9298280541963685331113),(1727,13208337187767973240879),(1729,131955691233424),(1732,1532018),(1735,1049465171511795922),(1736,96768768655499),(1740,117655865139289),(1743,132504104632497),(1744,1085491219280551951),(1745,136902151078056),(1746,1925234),(1752,123158188392481),(1758,792729752825946256),(1765,1135033558256771143),(1767,74962293209700666021634215),(1772,9150666051479267508390),(1773,106113677393936),(1774,106113677533265),(1786,1013431426757615773),(1787,842273747646120104),(1791,12953419896),(1796,10403111055),(1799,118209782145048),(1801,131951059410991),(1804,1040437628540108969),(1806,933994),(1807,1396179110363324438),(1809,75264524642109965081100456),(1821,1824026575072108616),(1825,98967926202513),(1827,37783396502000237560561704),(1829,1044962122311319761),(1833,6125540256393235927987932551790632),(1834,1040455773099180175),(1836,106390084321065885076029457),(1842,1657386792259166225),(1845,106114617417881),(1853,1121528813467697312),(1857,1693419988130340967),(1859,891425031574052344718489354278),(1863,1121520016233332893),(1869,11585037196439035723823),(1872,8633913992795529773222),(1874,100615582834826),(1875,16980459747),(1876,13429788193594314154028),(1877,1085494517279621265),(1879,7261399777570449922909246547361830),(1888,1360122824748253201),(1891,103916399558813),(1893,96768164479022),(1895,13208332681419566800943),(1896,1121528813870096557),(1900,83568722632727),(1901,824254950418817166),(1905,105560699969583),(1912,76472675437228434505547921),(1914,6493974569610130817105),(1915,37782510950181813489213480),(1917,66498483964537087903039633),(1918,66196547657538609962229900),(1919,76472675473257231524511897),(1923,126447528566823),(1924,13872496536165609562177),(1925,136900741759129),(1927,9298244509318241558704),(1930,13356496611058255355951),(1931,1824007880823758854),(1938,108203104088588605979025455),(1945,15975961310911032246286),(1946,869298093987930257),(1953,623994322211679260863409545230),(1957,869297544030847121),(1968,465519862336850895076083253388),(1979,9298244509318174482601),(1983,16106922065),(2003,2072666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbde4b086ad0f99 0x16ac2c081471499 0x644037801f0bb6 0x17dc289835d00d2) (w 0x36940a788970192 0x10640ac8471027a 0x138c1db85df01e2 0x135c295889907fa)) (q (w 0x2254001889f1b62 0xc449582f704e2 0x251c0108115000a 0x640688a9f01ea) (w 0x19ac14986c8803f 0x9c444a801f07d2 0x45422482f7113e 0x138c44e80050042))) (q (q (w 0x2a7c07a84d70a56 0x34400c80311b62 0x2d9a010cd89003f 0x1bb401088950f9a) (w 0x3a4002801f0d76 0x2264271889d096e 0x2a7c07a84d70a56 0x6401880d11b62)) (q (w 0xf443da8816803f 0x11c46d28897079a 0x22541cb84b50892 0x1435d88910dda) (w 0x138c44e84b701d2 0x36c426b852b1132 0x251c1fe8159003e 0x2a7c07a85df0062)))) (q (q (q (w 0x227a010c01901a2 0x14bc36f8069901e 0x32401080a907d2 0xff41fd801f02ae) (w 0x24ac2718947113a 0x2a7c2ef80f5096e 0x564001803101a2 0xc9c304401f8032)) (q (w 0x1adc096889702a6 0x36c42ef815900be 0x119c09485088043 0x42c77a86848063) (w 0x227427186210b62 0x88438088990042 0x54c064851306ba 0x4b444b82571dfa))) (q (q (w 0xc4004805f0d6e 0x2a7c00f815907d2 0x1afc00c8db10bbe 0x171c1c985ac8063) (w 0x91462686e5112a 0x24c04d888700de 0x17c0ac852b056e 0xd42ef801f0012)) (q (w 0xb2400c8db1153e 0x17f41c18a5c81a3 0x26c0378245082a 0x9ac11840e98126) (w 0x3c631b874b0dca 0x1bc4468a5700b9 0x177c02f8ee301e2 0x209202ec0191b62))))) (q (q (q (q (w 0x7845158315064e 0xebc02e8887095e 0x226421380e90772 0x1fcc3cb870f01a2) (w 0x224c1fb83d10c6e 0x17c4458159052e 0xd42ef801f0012 0x17600c8db1153e)) (q (w 0x222407585050761 0x14c44a3852d00ba 0xc43fa8a9f17ea 0x177c00f8009025a) (w 0x251c537405d8032 0x17407280c317ea 0x177c54f80310a62 0xc627380191b62))) (q (q (w 0x95c0a980c90a25 0x248c44c405d80be 0x24420c852b048a 0x225c1c080350126) (w 0xf6c02a83d71dfa 0x177c54f815900be 0x2b0a068c0191b62 0x3a62988bf5006a)) (q (w 0x3a40a882bd0f7d 0x2406184670176 0x2a7c00f815901a2 0x1afc00c8db10bbe) (w 0x177c01884e7134a 0x93a018c01f0032 0x264018852902b2 0x98204cc0310032)))) (q (q (q (w 0xc601880990032 0x24c04b81d70075 0x2a2407d85788077 0x2ee19780168133) (w 0x1bca068c0190291 0x222444580e991c2 0x6bc11b853516da 0xc400c80d112e6)) (q (w 0x227c4c5889c81a3 0x14f403e82ab073a 0x2aac2bc84470a16 0x137401881591116) (w 0x1d4458087d51132 0x64446801901a2 0x278c47b84fc81a3 0x3c650983cd0f22))) (q (q (w 0xfe41fe87ff08e1 0x95c00440f586fe 0xe0438f86bd0196 0x177c00f815901ea) (w 0x6454f80eb1b62 0x227447b88e881f7 0x11c41bf84430356 0x225c6d280fb016e)) (q (w 0x106435f832f01e2 0xe0c01888911116 0x3441d7801f0736 0x1eb2078c4a50892) (w 0x205a07dc65d016e 0xf343c889e3183a 0x17c35588971426 0x3c444f80fb0012)))))) (q (q (q (q (q (w 0x56422484a505d6 0x22446d885df0832 0x2a7c00f83830062 0x2242078c01901a2) (w 0x3ee1c180310c7e 0x3694085c6ab00d1 0x138c44e80fb112e 0x3ac07884b1096e)) (q (w 0x3c600c80d1153e 0x1acc44b80171b49 0x2a7c20c84e3113a 0x5e00c889f0706) (w 0x224444580bb1b49 0x2ee44f88890062 0x222406988791b49 0x11c207dc88b01e2))) (q (q (w 0xdfc07ac0f5016e 0x12c46d281ab0886 0x56405d889d01f6 0x7c1cd85df153e) (w 0x227c1978017075e 0xc444880f11112 0x5e06880191116 0x106400b86b3112d)) (q (w 0x5e1c180311122 0x10641c186b30b51 0x5e00b80311122 0x369444b88f70801) (w 0x226444f84491122 0x3d44b0889f065e 0x14ac2ef8159096a 0x2a7c4a384d71b62)))) (q (q (q (w 0x91455f40bb8032 0x53c1938715085a 0x42407281050272 0x177c01881590176) (w 0xff449580171116 0x640688a9f128e 0x3c622f84ac8177 0x3c607885cf0965)) (q (w 0x2a7c5e488890a56 0x221a07ac0191b62 0xe9412280fb8472 0xc9c38a8057085a) (w 0xfdc3b88139029e 0xcac0d08aa2820b 0xea417288870392 0x45601e82451c86))) (q (q (w 0x24403784251c39 0x4140648101022a 0x222c54f81591132 0x36c42ef805f1122) (w 0xf443cb83f70ee2 0x34c16881990c4a 0x106431b87611112 0x2407a8a9f1792)) (q (w 0x18cc259888b003e 0x34405d84ad08de 0x3c401880170032 0x2ec5e488891116) (w 0x640688a9f002e 0x24407284b28123 0x34454f80170176 0x5e00c888d0032))))) (q (q (q (q (w 0x2232048c6ab113d 0x33c0a740bb8032 0x1e600c8078819f 0x1e400b81590ee9) (w 0x17b419788d081a3 0x189a078c66b10c2 0x226207aca8506fa 0x203400b80f51d06)) (q (w 0x207407885f50cd6 0x224444e889507ee 0x64068888b0062 0x231c5428898820b) (w 0x17d408284b709c2 0x5c44f866b01e2 0x2274448888b00f2 0x34444a83f7103a))) (q (q (w 0x32a2082c0310032 0x226420281c511b2 0x251c57d8bab00ce 0x2208ac4d709c2) (w 0x90c259807701ca 0x71459281990706 0x221c08a80f51132 0x17940f081eb0bea)) (q (w 0x225c2c183cd034a 0x36c42ef801f0d56 0x28e4532889d1122 0x6444a86530fbe) (w 0xc4068888b020a 0x702068c079002e 0x1bb444c40f581ca 0x22741ec84050c1a)))) (q (q (q (w 0x267c122842c820b 0x140c4468327022e 0x41444b83cd102e 0x1ed40ac84b7128e) (w 0x36c402f889507a2 0x3bc402e41058032 0x25340ea8715032e 0xe6c1da809b0126)) (q (w 0x32fc22481050966 0x224403e801702b2 0x3d4004805f0062 0x34411b801f00f2) (w 0x221a082c0191b62 0x914721806f0dca 0x324080809b0126 0x23dc3ac411580be))) (q (q (w 0x2c2a094c8910892 0xd460e81290212 0x45c38a80930066 0x222408a814f02ae) (w 0x2402f810501d6 0x7c0ac8db1112a 0x1f400c8237002e 0x1e406880f50062)) (q (w 0x41426e857e820b 0x56403c80d100fa 0x222203cc0170062 0x120c06980eb10f2) (w 0xdec01a8ac301a3 0x177c00f807d0266 0x27c454f84e31b62 0x342082c01902b2))))))) (q (q (q (q (q (q (w 0x29bc23640d1803e 0x3940618a1b197e 0x36c42ef801f01a2 0x34600c8a9f09c6) (w 0x12c41c080b71df5 0x42607280c31436 0x5644f880d11115 0x346018801700f2)) (q (w 0x95c2898715012d 0x2222094c05f0272 0x4560ac80eb022a 0x26c049871500b9) (w 0x12cc1cd83b5025b 0x2402f8129022a 0x3444b082f501ea 0x177c018801f020a))) (q (q (w 0x138c44a888b1b62 0x56400b89f1153e 0x4b203cc0790032 0x167c43740d180be) (w 0xc0434088970be6 0x85404b8081139a 0x53416081970a26 0xcc22480b70172)) (q (w 0x56432e84b10966 0x1c03c8017003e 0xc444880c301ca 0xcbc44640b98032) (w 0x138c44e80f591d2 0xffc1fa807d0172 0xe04445889f00ce 0x286c01880191756)))) (q (q (q (w 0x138453740b98a16 0x179423c8458820b 0x1ed453285010a06 0x10142fa83d11472) (w 0x369444b83e1079a 0x45c04e80070b22 0x184c14241159122 0x27340788081113e)) (q (w 0x1bcc51c8889139e 0x7c0ac85f50442 0x224a040c019064e 0xf443cb87b51742) (w 0x4540408405078a 0x224444e84b50706 0x45c05b80b51116 0x53c0ab84dd09c6))) (q (q (w 0xe0405c80670212 0x640ac8495020a 0x39400380170062 0x20606180791436) (w 0x2046d884dd02e9 0x1e6c00f801902b2 0x2cda040c01901ca 0x97c39440b9802e)) (q (w 0x20d4105867104aa 0x1bac2a685410752 0x16c41778889052e 0x3dfc197850b1402) (w 0x23a444e88211132 0x2244445832f1126 0x7c0408009007a 0x1a545d5889f0a16))))) (q (q (q (q (w 0x177c03c803100fa 0x6444680190172 0x12c4065847081e3 0x21e419380d302ae) (w 0x132082c1590de6 0xb3470f81210026 0x12544448297020a 0x17c01e888b01ee)) (q (w 0x177c00f80810012 0x18dc3b080f11b62 0x6405c80311122 0xb0460e8128807b) (w 0x12c423880cb0272 0xc40ac80eb05d6 0x246d885df002e 0x6400f80810172))) (q (q (w 0x221a01ec03d01e2 0x86424d404d84ea 0x1c5404980970066 0x5c0ac814f0272) (w 0x204004805f0062 0x2e46d885df003e 0x162a082c0f10032 0x225c3bc801b084e)) (q (w 0x30744438da50502 0x3441228e4300de 0x564080809b0126 0xc4448888b002e) (w 0x7c040800900be 0x32401e80f11b62 0x6405c85df020a 0xcc0ea809a8037)))) (q (q (q (w 0x8844fd8096807b 0xf460e81970a26 0x6c25983930702 0x17c03c801702b2) (w 0x36c400f80810012 0x41406580c901e2 0x6e00c80b90bbe 0x65c1c0821d00b1)) (q (w 0x24c04b8033006a 0x32c00d89c70e2a 0x17c07881050192 0x2e42ef8db10012) (w 0xc400f801902b2 0x43200dc081002e 0x5644e381570e2a 0x1f201acdb10bbe))) (q (q (w 0x142c5d5889f01ea 0x222c2708017006a 0x17c271889d0062 0x177c00f80810012) (w 0x6400d84dd1b62 0x2eac618889e806b 0x3c5202cc5df0a16 0x267c02e85f50c22)) (q (w 0x29944e78059080a 0x17c44581591472 0x1cba02ccdb10bbe 0x267c44b85f5048a) (w 0x16403e8da5080a 0x15403b8715110e 0x2244445801700de 0x135c27083810062)))))) (q (q (q (q (q (w 0x2402f84e3113a 0x36c42ef801f0102 0xc9c00c801b09ba 0x44c0494035806a) (w 0x36c4004805f006a 0x20400d84dd0bbe 0x5c00f801902b2 0xd602880ce8037)) (q (w 0xf8420282210c35 0xd4054880f1b4a 0x37d403386650076 0x227425b84d309b2) (w 0x14e405c8a89113e 0x2a7c385875113e2 0x56401880170036 0x362400bc01f0032))) (q (q (w 0x3241a4814c8037 0x1bc1e686d08063 0x314c44b80630706 0x3ac35c88910a86) (w 0x32c68586bb0d5e 0x4ac0fd8153029a 0x1941a585370012 0x5c00f8159032a)) (q (w 0x646d885df153e 0xc41758d0a806b 0x1f9a01dc159002e 0x18244a440558502) (w 0x227402a889900b3 0x6c0ac84e3128e 0x2a7c01a81970066 0xd3444f83271b62)))) (q (q (q (w 0x17600c85df002e 0x6c02c8ab91139 0x2a7c01980551132 0x177c6d88035032e) (w 0x15bc00b801902b2 0x15600d889f06fe 0x16654f8b1d156d 0x32c1c083af0079)) (q (w 0x17402a889f00b2 0x65c01d8327069a 0x36c400d8007006a 0x2a7c2ef812b0062) (w 0xf600c8159002e 0x224434a85111265 0x1a44335802111d2 0x153c00c88990036))) (q (q (w 0xf401b83f7101a 0x164065814b0702 0xd3444f805d00aa 0x6c6d8803b064e) (w 0x4ac0188197000e 0x5c00c8a9f0bbe 0x28aa003c03502b2 0x65c019800703aa)) (q (w 0x5c0ac812b0062 0x646d885df153e 0x7542b24007806a 0xc40a781970066) (w 0x2409380e50186 0x5c00f8159000e 0x646d885df153e 0xa940624007806a))))) (q (q (q (q (w 0x29bc0198381032e 0x2b0c09380e50186 0x17c0338009128e 0x177c6d88035000e) (w 0x7c00c8159153e 0x19cc2cd4007802e 0x7e35d80988037 0x1fa4580859d07a5)) (q (w 0x1c6426e857d0af2 0x1c0ac80190176 0x13742be8aab003e 0x5c00c81590e32) (w 0x1cea003c0bb000e 0x2344434017897a 0x1aa456b873a8033 0x860f18606803f))) (q (q (w 0x3e00780110d81 0x4602280470ecd 0x233c47d883711dd 0x9a4443403190ee) (w 0xd60fa88868067 0x320a01bcb69110d 0x1a6c448403b8df2 0x2b4201ec88f112a)) (q (w 0x2b3202ac419048a 0x9940fc4059881a 0x6d4217405d8052 0x1de122801e80c7) (w 0x223444e86f71131 0x206134821680f3 0x107a046c4310d51 0x114404540939906)))) (q (q (q (w 0x282c448889f112e 0x288c2a8408b911e 0x23dc19785408133 0x1e5204dc88d113e) (w 0x24744878917084e 0xaa44e640a991f2 0x19dc41340b981c6 0x30e39682ae8177)) (q (w 0x9e2062c5a1113d 0x1a82067c1b915ea 0x17c459840d192f2 0x22071c1b905d6) (w 0x1d4c11d8da50172 0x2e613a81b91b22 0x17c07982c10c2d 0x28140678e4300ae))) (q (q (w 0x15e0dc8241149e 0x17e0dc80d1019d 0x33e20d851b0ad5 0x30a031c063110d) (w 0x346195832904be 0x195c21f82910c05 0x28a41fb880d0cd6 0x12ac3ab40e58ca6)) (q (w 0xfc460a882a81d7 0x346068836681e3 0x2bcc3c284c50511 0x2e444340f3819e) (w 0x221c2f780d48173 0x40625b89ec81eb 0x32fc3ab81991015 0x131459c41058bde)))))))) (q (q (q (q (q (q (q (w 0x109c4738ae515e6 0x1f7449f80d08213 0x1dc448588af052e 0x34632989a107ee) (w 0x4360f385ff0bcd 0xc342f38ea90ecd 0x1c143f788090cf6 0x194c51483290656)) (q (w 0x72c0e385e88227 0x160c234841f0226 0x1104025807a8227 0x17640278647047e) (w 0x287c1be80cd0d5a 0x12e30981930a7a 0x173203dc17903a1 0x1662066c3e50bf2))) (q (q (w 0x3bc06a41158b62 0x4a61f585cc81df 0x1c44784c105bd 0x6e33a801a825b) (w 0x4ce0ac819d0fd5 0x65c13a82e31c45 0x4f63d98ad10fca 0x14ac72584d50f55)) (q (w 0x9e209ec5c5027a 0x1aac0dc85711caa 0x1c84465414785c6 0x3b6c0cb4149917a) (w 0x1d7c258414b8e62 0x53e1f687cf17f6 0x2c2a075c0eb0b5d 0x2c5a0a8c45d09aa)))) (q (q (q (w 0x363c353417589be 0x1aac2b8813c833b 0x6ae2d08918827b 0xe2a0dac8351221) (w 0x7065858a990892 0x9d430286cb09d1 0x12a454941d18b8a 0x33220eac1830af2)) (q (w 0x75e25884b308ba 0x1b120f1c17b17d1 0x25dc44b41e782f6 0x1df42758a9283eb) (w 0x2abc22341f983aa 0x110441d41fb8af6 0x132c04642178cfe 0x1c1aa888e811b))) (q (q (w 0x230455a88bc8433 0x2d3c69a4205840a 0x1a8c27a421d81ba 0x214a11cc89f0bea) (w 0xf04521886d1cd6 0x8ee44f889d148a 0x2e5a11fc2450d89 0x90644a806b0b06)) (q (w 0x68c119c2330ed9 0x1f7c44a806b0b06 0x7ac3308a650ca6 0x34d478b879e80d7) (w 0x227a127c53f0487 0x224441c88991cb2 0x223c20c856c84af 0x21b441e885284c3))))) (q (q (q (q (w 0x227452283c11486 0x99644f83f7101a 0x205202ec05d16f5 0x9a64498f7f0d56) (w 0x9a2135c8430291 0x9f443642698d6e 0x1c3c40e88390d16 0xfdc13284290f6a)) (q (w 0x227c40a83d10c6e 0x224c355888b1122 0x1d92138c6b704d2 0x23dc2a842759efe) (w 0xd7c44742819efe 0x19ac37d84970892 0x28a431b8761052e 0x17144bf42858ca6))) (q (q (w 0x119c3cc428985f2 0xa4e17d88528523 0x17ec38242a5897e 0x11f457687850cde) (w 0x23461b83e70cae 0x282c4738ae50b66 0x225444c889d052e 0x1fcc1e887c31116)) (q (w 0x194c51487df07ee 0x225c154c66114ca 0x3c09842ab84e2 0x67444782b90976) (w 0x195c32d86690892 0x282c25b80bf07ce 0x226414b88e715ca 0x1f0c3cb888b112a)))) (q (q (q (w 0x29943298a2907a2 0x225c15582b78cc2 0x8cc14f42ab84e2 0xaa615b82a88467) (w 0x8ea155c2ab1125 0x1844ec42b98d5a 0xc9c0a1811710da 0xae44438e9b077e)) (q (w 0x18dc38782910012 0x142c14b83f7101a 0xe4428740618eaa 0xf443cb88910ff6) (w 0x12dc27f80610287 0x22744738ae5011a 0xf443e188991efe 0x3762030c4950b22))) (q (q (w 0x222a046c5a703a6 0x9c444b82ab00c2 0x18413a888e80c3 0x165411f88e480c3) (w 0x74e44b86ad113e 0x2dec35682771e85 0x3a6c1938375048a 0x1c3c44b81d3110e)) (q (w 0x3dfc44582970c6e 0xe8450941d39132 0x2b940e988910286 0x225c44c8f7f11ce) (w 0x16441e887c30f2e 0x74c15288e683a7 0xaac13880611132 0x9cc19840619126)))))) (q (q (q (q (q (w 0x1ac11fc88703a7 0x224c13286bf0222 0x2dea13bc8971116 0x9cc1ba8f0f0946) (w 0x3a6a148c5450052 0xa5c14888870482 0x9dc2a2888b113e 0x19843878a2914ca)) (q (w 0x9de44b86370ca6 0x74c44384571d35 0x18dc088874b0e1e 0x222c4498265052e) (w 0x9c413b8289112e 0x904035406180c2 0x194c51482970da6 0x36920e9c66114ca))) (q (q (w 0x1f4c0c7424180c2 0x16fc3498e3b1302 0x239c5798ae50bee 0x226444e889f154e) (w 0x1fcc1e887c31116 0x35a132c3f7103a 0xa444e889513b2 0x1e7444e42718a8a)) (q (w 0x48441c837904fa 0x8341d3842908ee 0x1c843c18689069e 0x33c1f488910e6a) (w 0x227c1e887b50f86 0x90444989611116 0xccc4db406180c2 0x11f41d582510496)))) (q (q (q (w 0x2dcc472870f0a36 0x7ac31b88e70aa2 0x2222067c89f1132 0x1d0a030c02900c2) (w 0x92e2fb82418a3a 0x1840b986ad0921 0x1ab40a1425184d2 0x94442984bf099a)) (q (w 0x226447382a90b22 0x225c4498f7f0aa2 0x1cdc157414384d2 0xadc42984c70b22) (w 0x2394471851b0396 0x227c5538265019e 0x1fcc13488970286 0xfdc2a887c30ec2))) (q (q (w 0xa5c47383d10c6e 0x222c44988991efe 0x50e6d280cf80c2 0x95a128c0cf12c1) (w 0x92c436817707d2 0x20744458899113e 0x9441e883f70f86 0x50c44b80cf00c2)) (q (w 0x326412040cf9126 0xa0c0bb886d0b2a 0x50e1fb881d113e 0x92e44e84ff101d) (w 0x10641b982f30421 0x227c12586b7102a 0x84603080cf0d56 0x5cc125c4290b29))))) (q (q (q (q (w 0x1aac0a188390422 0x369403080cf1116 0x8462c788c88287 0x9cc750819919b5) (w 0x1d84445806b110e 0x94608886bf0c6e 0xcd40f0863110fd 0x195c139823b1af6)) (q (w 0x74c5058297110e 0x18dc38788950052 0x194c51483f7101a 0x1b5c7d341d3913e) (w 0x5cc41c886d0852 0x25d211dc06102fa 0x1cec20c88390b62 0x214c27f891502d2))) (q (q (w 0x4442a289db0476 0x92c41c423b819e 0x20520b9c17d02e6 0xfa4344424b87d2) (w 0x20e40bb886d0a3a 0x227c0e9824b0852 0x222c1e887b50476 0x50c44b80cf00c2)) (q (w 0xa4432833482ef 0x7840f5888704e6 0x92e27f801e83a7 0x20e20bec28302fa) (w 0x22740be84ff02d2 0x2144676416990a6 0x9820bec571052e 0xbcc6cf8ad10cbe)))) (q (q (q (w 0x1d84429816902fa 0xf4431b81730f86 0x5dc11d80611116 0x166a030c0cf0286) (w 0xa5c3358cdb0b26 0x1860308892819f 0x2e442fd83a1136d 0x223c29c84190b9a)) (q (w 0x195c59f866d0cde 0x1ab40cf8b25019a 0x222c0e28a0b052e 0xfdc3f988970b66) (w 0x29943298a290fbe 0x221a066c8950cc2 0x20e438681438f1e 0x1fa46a8416992e6))) (q (q (w 0x5a406b85390dda 0xa444a85b3019a 0x387c0698706819b 0x18dc3b08a0b052e) (w 0x5a63298a290fbe 0x12dc543888f12c2 0x1aac06681810dda 0x226444a889d0b66)) (q (w 0x130c06c40cd9116 0x5de066806082e7 0x8ee7098cf30dc9 0x12b44b080b310bd) (w 0x223c1c184db0966 0x224421587951426 0x225c0f688390d5a 0xf443cb8899112a))))))) (q (q (q (q (q (q (w 0x1840bb80b38d56 0xfdc406821e82ef 0x32ca12bc1771b4a 0x222c44a8a0b148a) (w 0x47c27680d684c3 0x15ec2be88390c9a 0x2dcc20c8ddd0856 0x225444e88970b66)) (q (w 0x95c132c0291132 0x369212bc17700c2 0x174443426981d2 0x1a2c43689710476) (w 0x1adc448889f112a 0x29a43da888b1b4a 0x207431b870f113e 0x9a202ec89907ee))) (q (q (w 0x1adc134c86d0672 0x227c02e827382f6 0x7dc015405d9116 0xf8c25b84db0902) (w 0x7ec2bc887510da 0xbe428583271942 0x91412d846b06ea 0xa441c890d0856)) (q (w 0x1a22015c8531132 0x25c43be81f90a16 0x227c44b82fb0056 0x2b34219865a8057) (w 0x28a450582970de6 0x225c3308a650ca6 0x1d0c448850b07d2 0x5ec43683190672)))) (q (q (q (w 0x227c44b84f50056 0x1c6c4458899112a 0x18dc38783d10f6a 0x1741fb881d0fe6) (w 0xae030817704ae 0x1aac4b08251112d 0x33c6d2405d8056 0x194c3b0880d1452)) (q (w 0x227c44e863707ee 0x5de02e888b112a 0x1f5406b807d03c5 0xfa4448831910da) (w 0x1c3c40e8a2904c2 0x18dc1fb86530f6a 0x227c44e889707a2 0x1f6014888b112a))) (q (q (w 0x174015806102ee 0x1494691864c80bb 0x9cc0bbc7a71cf6 0x7ee2a2888b113e) (w 0x225c14b81d30629 0x21b419c86370e1e 0x22441f4889f1116 0x1c3c40e886d0632)) (q (w 0x18dc1fb817b0f6a 0x227c44b817707a2 0x74e0fd85451116 0xae030802b00ba) (w 0x227c35b82851121 0x369444e888b0d56 0x221c709848a80bb 0x91434783e883f7))))) (q (q (q (q (w 0x3641f44251921a 0x7544478853096e 0x94441c811f0c96 0x227444c86ad113e) (w 0x312c31941d5912e 0x1acc1c189610ae2 0x14e408f84191b06 0x18ea128c891112e)) (q (w 0x18b4470885305e2 0xf443da82970f0e 0x754128888f12c2 0x328403642519116) (w 0x38641c284d31aba 0x784735895f0af6 0x1da4443886d0a16 0x13d42aa83190622))) (q (q (w 0x7544488251113e 0x225c44e88991116 0x18dc38783d10f6a 0x198453283f7103a) (w 0x336c0cc808c80db 0x222c0fd83e90ae2 0x60c31b87610e96 0x312c256408d80da)) (q (w 0xe141c184490ae2 0x3774207850312c2 0x238418c889f0ff6 0x5ec436808d1122) (w 0x1c3c40e806d0302 0x18dc1fb87970f6a 0x227402e889707a2 0xac030888b1132)))) (q (q (q (w 0x6060ff8886811b 0x221a0dbc1b7110d 0x7f444341bb8376 0x6e60dc888683ab) (w 0x221a0d8c1b1110d 0x89c5ba41fb84da 0x7fe65a888683fb 0x221a128c2270d61)) (q (w 0x358444342579a96 0x9b65c4888684b7 0x221a13bcd3d110d 0x373c44342859b22) (w 0xa464c788868513 0x221a152c7f9110d 0x20fc44342a99506 0xabe18488868557))) (q (q (w 0x92215cc9cb110d 0x1b844434227844e 0xaf63c588868493 0x221a17bc605110d) (w 0xf7c4434301900a 0xc362f888868613 0x221a188ca37110d 0x29ac4434315866a)) (q (w 0x6b60d688868663 0x221a19aca95110d 0x8c443434b942a 0xd366ac88868047) (w 0x221a100c201110d 0x390c44340898112 0x73e0e7888686b7 0x221a1aecd57110d)))))) (q (q (q (q (q (w 0x514443435f9702 0xd865cf8886828b 0x221a1b7c4a1110d 0x1ef444343739706) (w 0xdee299888686f3 0x221a137c26f110d 0x112c44340818102 0x8d611a888686ff)) (q (w 0x221a07cc0f9110d 0x31c443438b9cd6 0xe4634e8886818f 0x221a1c9c69f110d) (w 0x219c443427984f2 0xe5e40f8886872b 0x221a1d2caf5110d 0x12c44343a790f6))) (q (q (w 0x17e02f88868097 0x221a0a5c14b110d 0x4144434147828e 0x79e0f38886820b) (w 0x221a1d7cdbd110d 0x74444340e381c6 0xec62f7888683a3 0x223a02bc057110d)) (q (w 0xd5444c43b5800e 0xed4449889d112a 0x30f21dbc06106ab 0xae45bd43b9948a) (w 0x299c1c542b982b2 0xed4228807f10a6 0x1aac44f82691b4a 0x225444586b71122)))) (q (q (q (w 0x194c4e086370ec2 0x9c203fc0611126 0xedc00382718222 0x8840ff43bb80c2) (w 0x224c0ac823f072a 0xcdc28c85d683ff 0x16ec51e8703041e 0x35fc40c83330b72)) (q (w 0x3740ff81eb1622 0x2c3406b89b10142 0x1c01483bb113e 0xfdc40e8897112a) (w 0x270431b870f0e96 0x222c03f86530fbe 0xed4449889d097a 0xa4a03fc3b700c2))) (q (q (w 0x270403f8d0d15ee 0x1841da88930ca6 0x227c0a18ed880ff 0x35e25e880f0c4a) (w 0x50e14b83b502b2 0x2dec1de83530491 0x50c0ffc89d05f6 0x3694030888b1126)) (q (w 0xa5c06b889c8287 0xed40ac89610572 0x35e030888b1126 0xe1418c838b10d9) (w 0x12f440783e91122 0x18dc38783f7103a 0x227c0ff866113c6 0xed4003888b01ae))))) (q (q (q (q (w 0x50c449889700c2 0x484514821c81af 0x1d6432986250246 0x1aac44888f708a2) (w 0x164403083b50d6e 0x369444582970bba 0x1ab4034412180fe 0x86c2014069913a)) (q (w 0x54c36f83751b3e 0x125c18386691dfe 0x21b403488910772 0x45c42983270282) (w 0xa5c1df80d90da6 0x194c514889702b2 0xed4449889d097a 0x222c09083e900d3))) (q (q (w 0x29ea06cc06101ae 0x25d20a0cd33066e 0x21c04241438c3a 0x50444c81431072) (w 0x227c47b8b3b0832 0x1a406c889112c2 0x1fc2c8889d097a 0x1fcc44b88931116)) (q (w 0x18dc3a583f7103a 0x48406b866114ca 0x200a034c061076a 0x1604436822704fa) (w 0x227c11c829f0482 0x225c44980290d5a 0xfdc40e87f31116 0x48406b866114ca)))) (q (q (q (w 0x3b62042c07f00d2 0xed414b862505f6 0x1a4030888b12c2 0x18411c876880c3) (w 0x7ac03480851122 0x1fc4458121112e 0xa5c529406181ae 0x1a62c88e1d0b0a)) (q (w 0x4343e98a450b0d 0x1a42fb8981031e 0x20745148e3b0f92 0x194c52f85bd0b7e) (w 0x2cbc450801707ee 0x12f444f88990b22 0x152a00bc3b5113a 0x2222034c5811a6a))) (q (q (w 0x472030c02900c2 0x30641088ad316ba 0x23a03fc8c910ae 0x1a5c1e9857909b6) (w 0x1adc44882691d1e 0x1ea4445802905f6 0x1aac6d2889f07a2 0x227c139805d00c2)) (q (w 0x21644580610d56 0x1c13880cd00c1 0x1f4132402b8056 0xae0158061010a) (w 0x184046815900d9 0x3462036c02b010a 0x326c52484170b02 0x22443fd8cf303d6))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c35681b3047e 0x299431b874b07a2 0x44401580610cc2 0x21444b888b00da) (w 0x6644be876e80fb 0x23844b08cdb077e 0x225c03e817b0d5a 0x21431b87611116)) (q (w 0x1f6036811100c2 0x2b4c08e8b5d0e75 0xf443d4888f14f2 0x21e43186370ec2) (w 0x1b45f7864d0625 0xac042807d00c2 0x12dc40783e8811b 0x25f41b0408f8af2))) (q (q (w 0xfa43b08cdb0232 0x23c0bd886d0672 0x18dc44b889d113e 0x1840368bef1526) (w 0x222c015808500fa 0xe140f1886c811f 0x227c20388910632 0xfdc40e8897113a)) (q (w 0x18dc38783d10f6a 0x2fbc445808d011e 0xac030808500da 0x1d1c264402b80fa) (w 0x2384281406d810a 0xb4c12281d903ce 0x16bc2d881990f6e 0x1ed43b083830b4a)))) (q (q (q (w 0xf4431b87f30d66 0xfdc14b8fa70ff6 0x1b44b086ad0ae2 0x225c44c88390856) (w 0x2cc03080851116 0x1b6015806103da 0x18942bc84db03ed 0xfdc14b847f0a16)) (q (w 0x7e441c842b07d2 0xaac6d1407d8052 0x25c441c818b05f2 0x22443fd868d10da) (w 0x226444b82fb00fa 0xdea03ec89f09ea 0x24343b0870f048a 0x226444f818b0c6e))) (q (q (w 0x22443fd868c811b 0x21b419c808d07d2 0x13d403e817b1bb6 0x15644458897113e) (w 0xac030806d010a 0x1f63d18da280db 0x18dc3b0817d1115 0x74c2a28f7700fa)) (q (w 0xac030808500da 0x11a2015c0291112 0x222c44f832f0432 0x190a030c02b111a) (w 0x3420c8561174a 0x2ba42d8863508f6 0xed41228f09097a 0x11a4216880d0f52))))) (q (q (q (q (w 0x18444c83f707a2 0x2234355889f065e 0x222c449889d112a 0xc9c36a400d8056) (w 0x12dc11e886c80c3 0x11a437681f1065a 0x312036c88d1132 0xac446888b0d56)) (q (w 0x15e41b6823680fb 0xc6a042c1590fd6 0x204c00d8c710252 0x1dc4406825f1316) (w 0x12e42608a21139e 0x228451c83f7085a 0xcbc44a85b30dda 0x1f5409d408d911a))) (q (q (w 0x33c33f82370882 0x1ff44068761048a 0x28e41fb8637085a 0x2264047c32f02b2) (w 0x2254355889f011a 0x3403e83b5111a 0x1bc2006c02b1116 0x2272059c8cb0cd6)) (q (w 0x2d54385400d801a 0x2142778a8b0ea2 0x33e015888c819b 0xf145c740d7818a) (w 0x20d456286eb03c2 0x1144446889311ee 0xa5c44f83b51122 0xac44586b701b3)))) (q (q (q (w 0x46603e858d0d56 0x194208ec17912e1 0xfdc3b8802b12e2 0x48644f832f01d2) (w 0x464355888b0d6e 0x1f40ac80cf001a 0xa0444941299b4a 0x2c5c0a883808283)) (q (w 0x4646d2414397f6 0x494000871c8233 0x1b3c18b80db01ba 0x49631b870f0c4a) (w 0x3a20a8cecf1181 0x1adc355888b0a6a 0x1f40ac87a70056 0x3694094800d0232))) (q (q (w 0x224c25e8078801b 0x1e444940e9913a 0xca40e380c280f3 0x11a420f8cdb0656) (w 0x30e14b86370ec2 0x1bf4393832b062d 0x19bc0ef81a90e66 0x1d8406e80db0b7e)) (q (w 0x189439d86351356 0xa5c0158a390c6e 0x1bec042889e8233 0x4643fe84b70932) (w 0x22341da8a390c4a 0x21644582970056 0x1fda085c4bd0215 0x56409d844105ee)))))) (q (q (q (q (q (w 0x337c3c04119800e 0xcbc3bd87610e1e 0x3740d082d28253 0x18dc094889e82a7) (w 0x22e403488ce82f7 0x22fa0bec00d0056 0x1a4448418b84d6 0x2232034c3b501b2)) (q (w 0x1644015818b0186 0x1a206cc6ab001a 0x3401586531452 0x364034c88b0d56) (w 0x1d2448f41a98d6e 0x237412788ce838f 0x1d84514815302f6 0xa5c1da86370ca6))) (q (q (w 0x223409481c683a7 0x18dc355802b0316 0x1adc0d480690317 0x12dc1378ad080d3) (w 0x232c0a487830832 0xb9c3104149917a 0x144441641a98b8a 0xdfc27881a8838f)) (q (w 0xac03e8db1153e 0x17400680690d56 0x76617e8f0a8353 0x35cc0cb82f50a8d) (w 0x1c843c18419096e 0x77e2e288d1119e 0x10846b98f0b10ad 0x154419d833d0832)))) (q (q (q (w 0x22fc45e85110f8e 0xac04881df0b42 0x1adc02e800d0592 0xba20efc1a900d2) (w 0x74a0f1c02b03b2 0x77c0f185910bba 0x3401586b70352 0x9fa0d4c6ab00ba)) (q (w 0x2374467817d0a22 0xf520bec02b11a2 0x74e3c687850742 0x36635b818b01b1) (w 0x138c447841f02f9 0x349c35b862105fe 0x1064305824504f6 0x17143d9860f0f8a))) (q (q (w 0x174164802b01b2 0x6440ca86ab001a 0x43c31040d98352 0x57c0b18d2702ae) (w 0x1a5c13d821b1042 0x17143d987c51da2 0x6a406c815900d2 0x1aac006805d0056)) (q (w 0x8c45ae841480d3 0x33c0ac812081b3 0x174034888b0d6e 0x39ea087c6ab00fa) (w 0x43c2e28c071402 0x1aac034807d02b2 0x366d2800d00ba 0x223c25b85b302d1))))) (q (q (q (q (w 0x222c07480791132 0x34015889d112a 0x224c15b889680bb 0x49202ec05d001a) (w 0x34d44468069865e 0xa5c3298a290b06 0x34d444884e7076a 0x222c2ef8583027e)) (q (w 0x1741da8897112a 0x343298a290056 0x245c084890880bb 0x1fcc3dd88ff1226) (w 0x344487407987ee 0x3462c1889480fb 0x3a644f832f02b5 0x222a084c0c51119))) (q (q (w 0x1b7a06bc6ad01ae 0x104c285862900c2 0x4d4008804118f2 0x195c23d84550cd2) (w 0xf443da87970cb6 0x17d40d286531452 0xf342f285f90bf6 0x672030c66114ca)) (q (w 0x19bc1c3410f89b6 0x43c46d8b25186e 0x17ec2fc844908f6 0x28343d0865b0cd2) (w 0x235c46a8a970606 0xa5c3ef82c911a6 0x2272090c6531452 0x223a036c02b00da)))) (q (q (q (w 0x194c5148297167e 0xb24036807c82af 0x1b4087815680db 0x196c32b84490cd2) (w 0x28a414b889701a2 0x35c44581210ca6 0x1b6015800d00ba 0x235203dc32700f5)) (q (w 0x237446b88cf151a 0x43c522407d91a6 0x196c32b84490cd2 0x194c51480d102ae) (w 0x1f40d5829700ba 0xac3308a6501ae 0x1b6445800d00da 0xe244d482cb00a5))) (q (q (w 0x230446188bd040a 0x2cfc1da4053801a 0xa5c00686531452 0x194c51486ad00a6) (w 0x2322068c06d076a 0x25c41f940b38166 0x14c0e1883b0426 0x231446585f70166)) (q (w 0x1fcc01588c31172 0x194c51483f7101a 0xed40ac805d001a 0x28f2029c0d100da) (w 0x165c22981c9034e 0x2fc32d86710d82 0x2a5c1818d15021a 0xb2446988dd11aa))))))) (q (q (q (q (q (q (w 0xa5c3308a650fbe 0x98202ec6531452 0x1e92059c6531452 0x29ec1e481a70b6a) (w 0x2b3436085970de6 0x227c68680bf065e 0xfdc40e85830cb6 0xed43308a650fbe)) (q (w 0x22643298a29052e 0xed402e8897112a 0x1b40688053000e 0x6d2029c02b001a) (w 0x1b614b81eb14ce 0x222a068c5910185 0x14c2c880cf0186 0x2264042889c81af))) (q (q (w 0x24a40788b46810b 0x274c24088930246 0x18941e6868101b6 0x22647d38451187a) (w 0xed40298571112e 0x1ed43cb83f70fe6 0x35c445829707a2 0x3c600686531452)) (q (w 0xac07880cd0109 0x3c606b80530b22 0x12406d85e30439 0x1ed43b1887913a6) (w 0x28a41da8d3507a2 0x13dc04d40498ca6 0x177c09f83b5024a 0x226414b889f065e)))) (q (q (q (w 0x340158897019e 0x26e06b888b01e2 0x35c02985910109 0x35743a840858136) (w 0x15e42bd84ef09ca 0x227c1978a7b0a16 0x33c04288971132 0x3c4015888b0136)) (q (w 0xfdc40e80d702b2 0xac3274085801a 0x35e3a480ce8137 0x28f2078c09b0109) (w 0xca419580db0336 0xfe01f8879045a 0x7d40f583bf0da6 0xa5c0a9874b112e))) (q (q (w 0xed400686370ec2 0x90c02440db84aa 0xed43298a2911e6 0x1b4c01f89768093) (w 0x1ab402481eb077e 0xa5c0a9874b04aa 0xed400686370ec2 0x1644067888b1132)) (q (w 0xfe078808500a6 0x33c12a8359117d 0x23140068085007e 0xfcc277857c8093) (w 0x18ba029c1591d1e 0x23245d9898507d6 0x17dc20c804900a6 0x231446582550e12))))) (q (q (q (q (w 0xfdc40e87f31186 0x34067803f01e2 0x7ac5a64049810a 0xfc078889701b6) (w 0xa5c042800d019e 0x1264b0803f8092 0x1fea029c4811065 0x1bc5c3808587d2)) (q (w 0x3c6581889e81b7 0xac02481091115 0x224a087c3550213 0x124445810f002e) (w 0xa3409240178212 0x158428889230cee 0xcbc0b285f70a82 0x225c44f8899076a))) (q (q (w 0x12400b86911126 0x33c006803f1116 0x68416840178212 0x211c0b0887c821f) (w 0x1e2416f87848243 0x63c2408e4707ce 0x164412c8875186a 0x2f7c197801b14f6)) (q (w 0x225c44f808d06d2 0x222c44e888d1132 0xac51c89cf14ca 0xed41fb880d0ee2) (w 0x189200dc00d0212 0x142c146857907de 0xcbc2fb85d70176 0x2264446889f112e)))) (q (q (q (w 0x28e44e7801b0d22 0x222c01f82c90056 0x4240038159002e 0x43a00bc00d0092) (w 0x12f4070401b81ba 0x91437f801f0e26 0x4c23487dd0656 0x189431b8761059a)) (q (w 0xed201fc017052e 0x196c050803f063e 0x22543378583033e 0x189444b88930fa2) (w 0x1d8416686531452 0xac44e800d0c6e 0x1264458297019e 0x3446d8804d0edd))) (q (q (w 0x18dc3b082cd0332 0xa5c015800d002e 0x22ec2678076811b 0x444046804902d6) (w 0x224c4458017019e 0x9143b74049913a 0x3416687dd0332 0x245c089890e80ef)) (q (w 0x44435f862300ee 0x299431b8761019e 0x3444582970cc2 0x222c06780d1002e) (w 0x1c3c3ea856880ef 0x1ab44488637070a 0x33c44e8077000e 0x1244458297002e)))))) (q (q (q (q (q (w 0x133c01f404992c2 0xefc70f809f003e 0xca431b8761113a 0x934122888b08d2) (w 0x3400b8897083e 0x7e4b080cf0092 0x15c40358ba719b5 0x225c31b87610d7e)) (q (w 0xed478485b112c2 0x22740678893003e 0x1241fb880d1116 0x14f45a9401f801a) (w 0x2004760883910da 0x1d2c00f86ad1122 0x222c44b81eb0c6e 0x1240678017001a))) (q (q (w 0xfe42e8150803f 0x25a2024cbd30b85 0x107a035c1e5048e 0x2f202ac6a900aa) (w 0x7e00f80170222 0x2a5c0f581a30465 0x29943ef88d511a6 0x2ca03bc6530cc2)) (q (w 0x1912046c00d003e 0x21fc2fa86c70bc2 0x9146bd831503c2 0x1eec3b88367083e) (w 0x2fc51e409f87ee 0x387c0d3819f0142 0x235446e810d19b6 0x196c006801f0056)))) (q (q (q (w 0x234c54b88dd0ce2 0x299431b87610cfa 0x194c51482970cc2 0xac006801f1116) (w 0x2c0c08980c28167 0x198453283f70ee2 0x188c44580b30356 0x1a44006801f002e)) (q (w 0xcec08d40b3811a 0xfdc3b88367083e 0x68c03586530fbe 0x22e442e88c11196) (w 0x5c311802b1186 0x3400f86370e96 0x1b4c361829e80d7 0x235433e8a9700ee))) (q (q (w 0x1de14b866114ca 0x1dc03681291231 0x1a44059806b00db 0xac31b8761011a) (w 0x172035c00d003e 0x177c4d4813f00d2 0x1c015889f112a 0x28a40358897076a)) (q (w 0xa5c006801f0ca6 0x7c130405d9116 0x17400b8177001a 0x56400f86531452) (w 0x1f7c01f405d8166 0xed402e800d0ca6 0x1d8402e806d00d6 0x3400f802b0c6e))))) (q (q (q (q (w 0x33c00f80c4807f 0xea034c88b00bb 0x19c30f406b852a 0x19140378223012e) (w 0x1e541e684190d0e 0x225402683e91122 0xed40ac82371b62 0xfc00b802b112e)) (q (w 0x19e034800d003e 0x20d4199806b02cd 0x1c3c44f8895104e 0x222c03381eb0c6e) (w 0x3400f8897019e 0x227c047889480cf 0x5c00f802b113a 0x19c034888b019e))) (q (q (w 0xfc01582370f4e 0x5c033806902b2 0x1104026867e807f 0x98c1048a2e80cf) (w 0x16c40e585890cea 0x188c0b68f09097a 0x9141da83f7101a 0x1b63ea8b0080d7)) (q (w 0x1ac44980670232 0xfc44e889f06d2 0x5c1fb87710056 0x1a40ac800d003e) (w 0x1f54043406b819e 0x1b7203bc0070242 0x21e0cd873b0396 0x270a046cb4303b5)))) (q (q (q (w 0x91c3f6870506ee 0x23e369842d051a 0x20242e083770cf1 0xcac19487050fb6) (w 0x3c242c48087011e 0xfdc40689070c32 0x6c0ee408783d6 0x1c143e585870022)) (q (w 0xccc123824d1046 0x5ec0438827065e 0x1644311888b03d6 0x18dc3878761007e) (w 0xed4003801f002e 0x3444b80cf00d6 0x85a008c89d00d2 0x21c42168161048a))) (q (q (w 0xac03f87d50a6a 0x1d841fb880d007e 0x5c1e887a90c6e 0x1a41da8159003e) (w 0x227a00dc0cf0022 0xec1a3407f803e 0x1b4c42083330146 0x11d41f481eb1046)) (q (w 0x10642208aa900ee 0x1e0412282530cfe 0x6c0bd807f065e 0x18dc38783f70ee2) (w 0xed40ac83d10f2e 0x44067806b00d2 0x5c006801f007e 0x19fc220884c8037)))))))) (q (q (q (q (w 0x2494413824504a6 0x33c008801b1192 0x7c034815900d6 0x7446d84011802e) (w 0xfb40eb8e4a8037 0x12dc12280d315a2 0x33c02a841f05a2 0x66431b87610b8a)) (q (w 0x5c006857119da 0x22fc0a48011007e 0xfc0088017003e 0xfc06785910186) (w 0xec00380fc8077 0xfc00f800d0ae2 0x3bda01dc0170022 0x17d42e884bb04ba))) (q (q (w 0x35c4334888f1076 0x914596865f09d2 0x154234841f096e 0xfc00b82c90056) (w 0x20743b880cf0022 0x7c465800d07ee 0x17401d8055917e 0x174003801a80bb)) (q (w 0x7c164802b0076 0x6e0088017007e 0x6c113857100a9 0xb2401f801f002e) (w 0x213a01dc00d0022 0x107c371824509d2 0x1dc411385711606 0x33c015803b07ee)))) (q (q (q (w 0xfc00f80170036 0xee00680110592 0xbd441d8d6909d1 0xac45f82e902da) (w 0x6c1138571019e 0xb2401f801f002e 0x15601d800d0022 0x5ac13d81d906a1)) (q (w 0x91441389070072 0x15414f85f51ae2 0xec44b866114ca 0xac00d82270b02) (w 0x3400f80170592 0x6e0678011007e 0x21241518107029d 0x17145c28d2f09b6))) (w 0x2d84410882e8073 0x2fbc03481591cf6 0x7c00680110036 0x6c017007e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,1523767),(7,517972787932028935),(12,596757829361011390870786367534),(14,981902925864427635),(16,2515288693821337037996725352390699),(17,102814068359201),(20,1581239),(21,1581242),(22,56630755123222),(24,623989487689375270816709279792),(25,132503030833198),(26,102815948431406),(27,8892172917275247042606),(28,343046002966307487768438860995178033062003),(30,1035947775424880728),(36,36271907132028932963270696),(37,23112760260771104948036462441759075056385216528430),(38,132503030603822),(39,1941675),(41,299616854461565931801964609580),(43,38884604643221791435288119481166053422),(44,109412398870107956041015311),(45,9150666050919712956463),(47,69822329095781459637985326),(48,2821200816280423372432259080280155750341656608),(49,9150666051479267631150),(51,1085491215993020462),(54,8892344059007547342881),(60,614090803668837671664438034464),(61,76473413581746694285041725),(62,7342856270845887814179474625159232),(64,8892366574258851520558),(66,15704408139),(68,435807185773817442327222870062),(69,9298212975323548377191),(70,309518863618569940569451634728),(72,1925244),(73,1747432393037701152),(74,321),(76,76170591758937147069562912),(77,131953877966880),(79,188591534561771719232351450542416954697020694879125536),(84,614090803668837668365634642007),(86,9150666050926625734753),(88,562985691509030944),(92,614091105789413929957291081774),(94,139104932995244),(96,8634085085595334041626),(98,138542827659296),(99,1121519465470050350),(102,1139547610023460897),(103,1523776),(106,1035928528602734689),(107,102262165069856),(108,827035228664883612133678768142),(109,12323478962173517897825),(113,69823362113451236707426350),(114,20771641890461717578116471400564219944),(116,792357796324581023251685662752),(117,571996610391704227035112325235),(119,8486470648441726771297),(120,1441290423586218016),(121,15054128499943426236448),(122,569517404697092233451671396398),(124,8892384591956231323694),(125,792727004046802990),(126,76171514199764864320847987),(127,1121528813870080169),(128,124528251728345809468006432),(129,76171477306276165736333480),(130,487322569096841329804512540496378662281262),(133,1058412440603861079),(137,60150082125198666234387639801687269408),(138,1693481567559557236),(142,136904298438801),(143,1013428126611669137),(150,66528037380129),(152,34759827421229969580310534),(153,76472859832590134133186593),(154,145657968840508864789447987494046799118346),(156,544759510679549847462585991314),(157,83572547919905),(158,9335174030110902853747),(160,1135039062526869536),(161,623997044324469261068536479859),(162,1117019163975417902),(163,76473745609623176605491246),(165,8670793972341076508718),(167,5111783787106089062127956420378739),(174,1441187618846122009),(179,463901001343385614),(185,544998782669348889),(186,9298280541962410467443),(187,1135044011470102688),(192,129205167022126),(198,2312459644814704246859858115428399),(199,222104838832168),(210,13355960682153648021546),(214,70729023460508926341382190),(215,123709487816849),(216,127004935774254),(217,1085491218207735953),(219,100616522227758),(220,127005875298350),(221,127004801294382),(223,91812442529834),(224,7505108120034717828284770050531426),(226,108203325485551235583762470),(227,5050916748228279694517825171841056),(230,1035946122198278278),(231,1040455770146414638),(233,1010260021273923242380566855756),(234,102815813951534),(247,623996742056138868812214173756),(248,131954281414688),(249,6369414462570566893675908771987500),(251,117659959230487),(252,9187491979032991629457),(253,97318121644078),(254,8560329705972183662639),(256,594282250333209327226087104558),(257,1139547611030298790),(262,1558374120105402394),(268,544997684231807009),(271,13873086586891230036083),(274,8634112174271494750222),(275,623997044324487282064853745711),(282,623997044324487282064853655598),(284,9298280538115193446509),(285,1080943082318782511),(293,74962292939467642257547296),(296,569508639874070957905968783407),(299,842264400186425390),(301,132503232192558),(306,76171477301774766810341569),(307,97318390079534),(310,792727003308638254),(311,9187564043225642967086),(314,1117024655493488672),(315,968374537145081902),(316,98967187734574),(318,136902150955153),(320,9298240000220115771424),(322,96768164454446),(323,123708481151121),(324,74962293209700666021568558),(328,1044962122311065646),(338,8633913992795328143406),(340,7932924208293585436718),(342,819754100241612915),(343,1085468126920122414),(345,123157450194977),(350,1040455773166034990),(351,69521278381153046150914163),(355,111834936590378910347878450),(359,72845455256526777952116872),(370,175926223011888),(384,7932924208294592069678),(388,8597218666330316947502),(390,69823362068422387259301934),(391,1035948325248360595),(392,8523413676186322133038),(393,1085491220019945625),(408,1085494515199189038),(410,72844680538322124657705006),(416,1085491215993086097),(421,842269897073451054),(422,80274080784430),(423,128657490935890),(427,5131994377749018893908951772061841),(429,98967925956654),(430,1040455770548789294),(431,8523238035799512604718),(434,79724190720046),(435,175926223011872),(436,1441290432110084144),(437,175926222913568),(439,1085496714423746606),(440,13208985781440458965030),(441,824250549150687278),(444,842267148361449518),(456,1008909125230641185),(457,842258896587702305),(459,1085458779393286190),(463,4243233078744349106190),(466,1040432131384459310),(467,4543804502870193112404543926550561),(468,62129386946608),(470,1035946675981140177),(471,792724804016930862),(472,7932937721840172687406),(474,704545),(483,57495885442121480643095490468843241478),(485,842273747645841542),(487,1121520016703504534),(488,428),(489,123709890822259),(494,69519950035409910881108014),(499,1630361895557636173),(500,1794162),(507,413),(517,53332488683552),(520,123624471480745503207333920),(526,224307956056145),(527,4362469408),(534,4362567728),(541,1040455772025577518),(543,517967839459205205),(557,563008783400542234),(561,9150666053128802877545),(562,4612231017210795745367),(564,4362567712),(568,981901281160478835),(577,69521278376613707965841523),(582,96768433111086),(590,1540279456911474758),(591,1540279456911474710),(612,11142914413086481973295),(616,85772108693537),(634,131957099831405),(636,544988887400505424),(639,136349643186265),(641,1558295504352788506),(650,72846488431799449416114208),(656,108203325485551235583762519),(661,132505379938449),(666,1135012671697158205),(672,563012083009683516),(676,123155504037921),(680,53332488618016),(681,4612203994514123972650),(683,7505115550093174195750185911320626),(686,34760196392147388622708762),(687,12618608894192758186006),(691,1117027411990839411),(693,1585320401323032608),(696,15705333875),(708,206716307144792),(717,206716307144808),(718,123708548259985),(720,68723839295520),(741,1657386792527724592),(746,827035228702344553834146553870),(751,123158188490785),(756,517972787999858726),(768,13577366650331427610672),(784,9298280537014675341427),(793,8043753311868605218931),(794,8121122904),(795,432),(800,105560699953184),(809,420),(810,1013427576855863319),(816,416),(819,424),(832,58830046847058),(835,56630687907854),(836,12766200861177051578427),(837,940939013525403965817992208413),(843,1135044009322422387),(844,981902930294153331),(848,6863013045421294633075),(852,53332220182560),(858,58829979648014),(864,517972787932479526),(868,63779392733266),(870,15235113075),(872,50032745693198),(873,481918149437308975),(874,35738154827808),(877,1859771),(878,26391433527334),(882,463901001410535438),(883,32989308600346),(884,2398346971401226027025),(886,66528037625944),(887,12987052816778589241376),(890,1441214007528095776),(898,224853617901608),(899,61484056442545548688442607980019204146),(901,105563586494497),(902,62129386676241),(903,3547451),(904,1585320401255899168),(912,563003285842821152),(914,3350817),(915,216057524879400),(917,563016481593196636),(922,138553095626845),(924,218258695880776),(925,8121024600),(926,17531121683048928624328710),(927,3350827),(930,35737282281489),(932,62126769430560),(933,3547439),(934,9335174029561080512725),(935,3186995),(936,105563317993505),(939,7785363769252576936051),(941,517964540790104090),(942,238048629882912),(944,3547447),(947,58830449360938),(948,59380809293866),(949,1657456617153757288),(950,13208332681418425950255),(951,8633913992795328397358),(953,237499880882190),(957,3547457),(958,9187491979582747443345),(960,1441220604597854256),(962,224306009833544),(963,12766200861174300074010),(969,8855486620552029077654),(971,3514703),(979,1121528813467205789),(980,3514711),(984,1085473625619013777),(985,1121528813870252205),(986,3514715),(987,1657456613932204080),(988,623996742093032377856596476104),(992,13577938677313427013680),(993,3514721),(998,981904029939548275),(1000,8634112159971267207218),(1002,132506251927705),(1004,8043483056850581782560),(1006,66524815949856),(1007,3449191),(1009,3506368),(1014,277330306866150151540777033775),(1016,85771571175457),(1021,15705260107),(1022,3416435),(1031,68727597850712),(1032,614091104940710548289591189563),(1034,1135030266030063648),(1037,11878801440),(1040,76171514199764863985188979),(1041,481918149437284378),(1048,968391028141899890),(1058,950359589014364275),(1061,1842040971433672736),(1066,544988887064903712),(1069,9298212941230567546955),(1071,72543851193611646823170163),(1076,931007080761626270971523440756),(1077,1693422187489157224),(1087,517973337956999210),(1088,69521278381153046150840435),(1104,28455182449),(1108,1008927826593251472),(1135,7261716727097430492021553269448794),(1139,62128917250080),(1147,138553499271261),(1158,563012083009323025),(1162,1117015858796429344),(1180,70730203588192353089085454),(1197,3481959),(1200,2072690),(1203,8486515705333084250312),(1205,96768432914478),(1208,1121520013012082833),(1209,139103321661585),(1212,9866182799),(1213,34456378341592113233592338),(1214,132504104607790),(1219,563012083009462289),(1220,623996742093032377855321178280),(1222,8892375605650315198640),(1228,3481935),(1232,3449143),(1237,3416379),(1246,3481903),(1250,13872514559911175839769),(1257,12765664862997775466522),(1259,1040428282355720238),(1263,132503030800430),(1265,3416411),(1271,563003285104230429),(1278,85768014356507),(1280,9298280537015010918515),(1285,128650578813027),(1292,9187514500331140153544),(1295,8892344074404670046384),(1296,3481969),(1297,1135030266030686301),(1300,3449203),(1303,9298244509318241452204),(1306,4612208486566060326944),(1308,3408064),(1310,1918659564040838266886),(1311,32340684347767820887670790),(1312,93469629595694),(1314,138555109056627),(1320,12885295136),(1324,14020088509751603503133),(1327,3481963),(1328,9335169526511208628397),(1329,13355929156955450859567),(1330,3416427),(1334,1085497268072161425),(1336,131954281414705),(1344,118211594215559),(1347,136349643120727),(1359,123158188458017),(1364,132506252378321),(1366,1121501872613720097),(1372,136905573990569),(1376,1085491218744877209),(1379,1080987620124303517),(1382,13356005721448725102666),(1384,1121528813870252208),(1393,13577312604388260847663),(1396,1540287703315832914),(1400,1085494518957400233),(1401,1585333595798052896),(1408,105563586428961),(1409,1441220604597854240),(1411,614091105974079552172769075408),(1419,9298280541962477576307),(1420,75264635363109005894017224),(1421,1121520017039089872),(1433,9187514500331140169928),(1445,8597025012095827361942),(1449,1085491220019650705),(1463,79724190687278),(1464,1117024664487215270),(1467,12322934006825852723217),(1469,16711688364),(1470,76171514199766513923522731),(1475,1504264404458881038),(1481,1499200),(1485,9187564043226314358984),(1493,139103053611165),(1514,127008761258150),(1527,9298244509318174744777),(1550,139100905865373),(1552,9150548930945954291766),(1556,53199119357155448965939336),(1559,13651153627726985224245),(1560,14020088512500852293692),(1563,13208413748962376736809),(1577,968382784086392978),(1588,1121528813870399686),(1594,972895730300936330),(1597,123155772473377),(1600,11806479223652350337056),(1604,309514329703889416103032922159),(1612,132502963200081),(1618,106115557187752),(1629,98416425255046),(1652,127008760782983),(1657,9664061455),(1670,15435751495),(1673,1040455773099180166),(1681,9298172442926029996188),(1700,56826413423925238221193367),(1709,127558852501670),(1716,132503232192657),(1732,1532018),(1735,1049465171511795922),(1740,117655865139289),(1744,1085491219280551951),(1746,1925234),(1752,123158188392481),(1765,1135033558256771143),(1772,9150666051479267508390),(1773,106113677393936),(1787,842273747646120104),(1791,12953419896),(1796,10403111055),(1799,118209782145048),(1801,131951059410991),(1806,933994),(1821,1824026575072108616),(1833,6125540256393235927987932551790632),(1842,1657386792259166225),(1853,1121528813467697312),(1859,891425031574052344718489354278),(1863,1121520016233332893),(1874,100615582834826),(1875,16980459747),(1877,1085494517279621265),(1879,7261399777570449922909246547361830),(1891,103916399558813),(1893,96768164479022),(1896,1121528813870096557),(1923,126447528566823),(1938,108203104088588605979025455),(1945,15975961310911032246286),(1946,869298093987930257),(1957,869297544030847121),(1968,465519862336850895076083253388),(1979,9298244509318174482601),(1983,16106922065),(2003,2072666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x39ec26d826f0071 0x2fbc2b8882101fa 0x29c409987c08023 0x5e44c85b31602) (w 0x227a00dc57100c5 0x34444401f9022 0x1c1439f81f28073 0x146c12f825903a6)) (q (w 0x1c844cc89ab08fa 0x28e435485510162 0x227c19784271142 0xac44588991126) (w 0xee06786ab0bba 0x17c1d2830d032d 0xec6d2403f8372 0x3d4447403b8136))) (q (q (w 0x15644e827500c6 0x7041ce84110f09 0x226444a8a0b07ce 0x12dc1fb8771112e) (w 0x32ec154405d88fa 0x3ac14280698962 0x12dc122805d0372 0x154420f8a650ffa)) (q (w 0x109c0158a3911ce 0xec42b880551132 0xe406788931116 0xbbc429405d8076) (w 0x17444788e7097e 0x15c444980551132 0x1a201dc0390076 0x1560dc83b101d6)))) (q (q (q (w 0x33c44c87490075 0x1764b080c48077 0x1a6015888b111a 0x1d743b9403b8076) (w 0x66418786a080d7 0x225c29085e9111e 0x225444e85b30d6e 0xe4333895b1132)) (q (w 0x25cc14d82c680ef 0x4c1c48a87078e 0x157c4478371007a 0xec03b8891020a) (w 0x266451c87fd13c6 0xf443d4866712b6 0x16cc73288390072 0x22541fb87f3113a))) (q (q (w 0xac44688991116 0x13dc7d3821e8027 0x21b203bc3f7101a 0x157c707815d035e) (w 0x20e400980d300ee 0x1dc43f987a91cca 0x22641fb83d10b66 0x225444e888b111a)) (q (w 0x4e01c802b0076 0x10f458d852701e1 0x136c44b85830382 0x194c51486370ef6) (w 0x15dc7d3869680ef 0x194c51484db0382 0x1fc29380e880ff 0x222c03b88970b06))))) (q (q (q (q (w 0xac31b877b019e 0x4c01d86b709ee 0x1b0444b4077912a 0x18841c181990d56) (w 0x120c259875708c2 0x136c17683cf0f26 0xec00980390762 0x1a2c448407f80ee)) (q (w 0x21e445886d113e 0x2b1c42f8d8f0c41 0xec26d8087035e 0x14f4344888a810f) (w 0x11c41d68b1b0a16 0x3b404386ab0e9a 0x207438787b500fe 0xe41fb863707a2))) (q (q (w 0x1dc01d801309b6 0x1ab429a4077912a 0x1fe08e802b08d2 0x1fc043c02b03e1) (w 0x1fe01d8013019e 0x21b43c3868b0121 0xec448811d13fa 0x207431b870f111e)) (q (w 0x1dc1e887b507ee 0x222c043807f0026 0x227454386ec8027 0x1fe2ce828680ef) (w 0x4c034408780ee 0xcbc04840138136 0xfdc00d87710dea 0x222444c888d1116)))) (q (q (q (w 0x1a4009802b001a 0x1541b28278811f 0x80c2b882e3028e 0x47429a86ab12c2) (w 0x4c01d81b90056 0x17c40d83ae8077 0x4c01c8b930372 0x232c4c388c28027)) (q (w 0xcbc44f40559076 0x4c4b08da500aa 0xfdc3b886f50076 0x226404780391726) (w 0x3ea009c89901ae 0xdcc044814b040e 0x14001834d06b6 0x564006888905c2))) (q (q (w 0x36c47bf80ad00b6 0x22244498a9f0bbe 0x22744468013001a 0x21c1da403b8056) (w 0xee01d8013112a 0xfdc01d87f30ed5 0xac44e88950b66 0x3a94175803e8077)) (q (w 0xfe0068889000e 0xfc1d381fb0401 0x222400381b9061a 0x4c0158a9f001a) (w 0x394010403f9b4a 0x6642c086dd087e 0x12741c185ad0b4a 0x175403980750262)))))) (q (q (q (q (q (w 0xea41f885b10b7e 0x142c01f825515c6 0x1fcc4de89990f52 0x199c1e8812d09f2) (w 0x222c2ee8da507ee 0x12f47bf802b111a 0x8600983b51126 0x56402b801b01b5)) (q (w 0x199c4cc800d1112 0x10b201fc013000e 0x17ec2df8e530652 0x95457181eb0752) (w 0x199c51089bd007e 0x177c7bf8021112e 0x4c44e800d1126 0x1644015888d1116))) (q (q (w 0x1b3424640218076 0x3444481b9048a 0x1aac3c0889e807f 0x344448063007e) (w 0x222c1fb8771111a 0xfe015803b1b4a 0xfc12a86ab06d1 0xac44683f70ee2)) (q (w 0x160404285e4807f 0x258444f8b7109ea 0x3444481b90036 0x6e3338a5f112e) (w 0x1c2c172807b06d1 0x4c1fb8771111a 0x25cc1b440558056 0x1dc400d825500aa)))) (q (q (q (w 0x2234010803f07ee 0xa4200dc03b0056 0x16c444f84c91d4e 0x199c1d4890d137a) (w 0x20e4215803f112e 0x222401d801b14e2 0x6e44c802b001a 0x222401582ef153d)) (q (w 0x6c00680130043 0x8600680208077 0xac01d89711559 0x4c444801b02b2) (w 0xbbc3a8403b801a 0x222400d802b007f 0x4e01d800d0026 0x30a200dc373072d))) (q (q (w 0x35a4175819704a2 0x39c17080050026 0xee0068889005e 0x32041978c891861) (w 0xec00d40558162 0x224c006888901aa 0xee44e80130faa 0x14ac42a8831111d)) (q (w 0x65a02bc0130832 0xec02b82cf05d6 0x35401780e705c2 0x227400987d51126) (w 0x532017c00d1112 0xd3403280b50156 0xb840cb82150602 0x12340718ecb050a))))) (q (q (q (q (w 0xbac44e8373009a 0xee009800d1112 0x1b7c06480cb0acd 0xd5a02bcc1d0272) (w 0x29b45d5805705c2 0x225c4488a630bea 0xbac44586ab0d5a 0x224c01d800d1112)) (q (w 0x15444f80130faa 0x1dc440e8a6515e6 0x1f8c1fb8a390f86 0x2234445889d0076) (w 0xac01787d51126 0x312017c0690026 0x222c0098b530a7a 0x14a01dc02b111a))) (q (q (w 0x1cec12383290836 0x11a448a840b0c6a 0x6c449889d083e 0x224c27f805381aa) (w 0x227400988950076 0xbc445800d1112 0x224a01dc02b111a 0x3aac5d58b530496)) (q (w 0x11a4122832f113e 0xec02ac89d083e 0x22344458013005e 0x14c44a402f8056) (w 0x34444889d0026 0x224c27f888d1116 0xbc0b8802b02f2 0x4c017817100aa)))) (q (q (q (w 0xbe015888d1116 0x354144804b1125 0x1aac152876f035a 0x914193889f14c2) (w 0x1dc420f84691606 0x222444e801307ee 0xac446888b001a 0x22343a288388077)) (q (w 0xee017803b0056 0x227c1d7805f12c1 0x222c1b58b03048a 0x22240dc802b111a) (w 0xec0178095001a 0xbc41c888d0e8a 0x6c06a402f8056 0xee0bf83408037))) (q (q (w 0x11a200dc01b1126 0xac446888b065a 0x36c2017c02f10da 0x4c00d804b80da) (w 0x340158889113a 0x19c3a8401b805e 0x564009802b153e 0x4c07180b880a7)) (q (w 0x4c029801b0096 0x1c006802b1112 0x11c373401b805e 0x1cc117868706c6) (w 0x37c38b800103d2 0x1ea43a58ae90142 0xac3f18637005a 0x12f400583b5001a))))))) (q (q (q (q (q (q (w 0x222444e889301aa 0xed4446888b001a 0xac44a801b005e 0xec3f8400181ee) (w 0x4c000800b8faa 0x6017802b111a 0x2d4c220853d003d 0x7e54f87510e16)) (q (w 0x223444580130002 0x6015802f076a 0x16c42b882451319 0x223439d810b05ca) (w 0x12f41fb87710026 0x344a016c02b113a 0x225c2b881eb037e 0xb41da403b800e))) (q (q (w 0x169a016c893000e 0x16c42b8803b037a 0xb41b1873b0216 0x34444888d1116) (w 0x22741da8893097a 0x9344bd402d8056 0x63415a80a3048e 0x1b7201dc6d31046)) (q (w 0xca41b18e530392 0x18d439d803b0656 0x38740f586370e96 0x3444984bd005a) (w 0xed4446888b113a 0x4c005802b0b22 0x6c017802b111a 0xbc1da801f0002)))) (q (q (q (w 0x4c015888b111a 0x1aac08988968003 0x1a4431185a1113e 0x222c51c8a6500ba) (w 0x4c44a802b111a 0xdbc0cb400b8002 0xb8c0dc82ed0ae2 0x4c2e280390522)) (q (w 0x1aac35689388037 0x20e4679841904a6 0x4c05e813d0f66 0x314015888d1116) (w 0x222c000800b0036 0x123200dc02b111a 0x6e412d896116fa 0x224200fc2e31b4a))) (q (q (w 0x110444983e9038e 0x1ba441c8d6915a2 0x7ac4b0889f065e 0x6c70e82e3003e) (w 0x2c444888b111a 0x4009800d0056 0x3600080210017 0xac00680cd02ed)) (q (w 0x2c0ac80010026 0x24646e586c08003 0xc2c000400b9222 0x4e3578000801b) (w 0x245c48c846310d5 0x227a00dc3f7101a 0x1aec000401f8aa6 0xae15080008043))))) (q (q (q (q (w 0x2016c3490001 0x604000402f8d72 0xee19080008073 0x2023c12f0001) (w 0xc8c000404b8256 0x1561a2800080a7 0x202bc1270001 0x3414e405b864a)) (q (w 0x17e6c4800080bb 0x201ac0350001 0xd0c000406583aa 0x1ce153800080d3) (w 0x1cf203ac31d0001 0x95c000407b801a 0x21e6298000810b 0x2044cd490001))) (q (q (w 0x37dc000408f9ab6 0x25665280008123 0x204bc6db0001 0x3d2c000409b9d8e) (w 0x28e07f80008143 0x2055c3350001 0x8c00040b18696 0x2ce3d880008047)) (q (w 0x200cc0190001 0xdc00040b59696 0x2e61af8000806f 0x4d205dc1450001) (w 0xde400040bd801a 0x2060408000817f 0x31a061c0f90001 0xe4400040c5801a)))) (q (q (q (w 0x3261c98000818f 0x182000c3cb0001 0x2dbc0f8400d801a 0x31d43e68a8080c3) (w 0x1400e8ecb004e 0x71416688ae800b 0x840098280803b 0x32e3ee888c804f)) (q (w 0x2a444c82191129 0x8401383b5005e 0x31444640a99126 0x2a401380c5818e) (w 0xc2451740279126 0x212c44640a98102 0x282c00c80f3186e 0x225444e8891113e))) (q (q (w 0xfdc3dd80271112 0x84009866712b6 0x66449805f005e 0x225c44f809f1119) (w 0x4c5bd805f112a 0x9c00c88930102 0x8c6d84019805e 0x640ac80c30103)) (q (w 0x1c1a00cc027005e 0x3bc13b84b70516 0x237c47385830b66 0x199c4ad88f911e2) (w 0x2b444c86531452 0x223c1458276804f 0x282c4468521001a 0x1e40138895113a)))))) (q (q (q (q (q (w 0x199c4ad80290d7e 0x361408899015a 0x225c44a85211139 0x256c44c800d076a) (w 0x277c048400d8cce 0xdc0018277000a 0xc6cc803c8007 0x15c004400381aa)) (q (w 0xc05d40278096 0xbc00c8021001a 0x65a001c05f1126 0x36176803505c6) (w 0x294022844d0179 0x179410686810416 0x1fec39a81a50e22 0x225444b88911416))) (q (q (w 0xf443da83f70f76 0x4c017866714be 0xc06288930042 0xd9c0f7400380be) (w 0x225400f88968033 0x784009801f9132 0xaec1564037805e 0x1603280048097)) (q (w 0x225444b81a51121 0x7843338a5f00f3 0x99204fc021005e 0xc01780a58026) (w 0x123412287dc815b 0xa2c2ab801d0332 0x6c00c832700b6 0x28a4056801300fa)))) (q (q (q (w 0x1dc43b0895b14be 0xfdc31b86670ca6 0x27c05d8021005e 0x4c4be80a88033) (w 0x2a412280ca8037 0x2ec00c801b0026 0x227200cc02f013e 0x13d43b4401b8196)) (q (w 0x7644b889f1122 0x12c200cc01900bd 0x4c10f409f90be 0x1ad2054c3f7101a) (w 0x4c0458b070832 0x17d410580bd0082 0x142c1f8844d08aa 0x83450585030bca))) (q (q (w 0x225c44887fb00f2 0x1ed452f80a9112a 0x8401783d10cce 0x17c00c81170006) (w 0xc06180a48033 0x106017801902b2 0x564033806d0ea1 0x6402080a900cf)) (q (w 0x8c00b40198006 0x17a00bc895113a 0x22c44a40198032 0xafc2438b188083) (w 0x1b626d8699075a 0xdf450083b30c65 0x136c0368a191636 0xc036c0130082))))) (q (q (q (q (w 0x22e010802f0032 0x18f4184800507b9 0x110424386a71572 0x2c5c50c8b331102) (w 0xbc020400589b6 0x840458013000a 0x1602f80030032 0x663ad885b13a5)) (q (w 0x16c193846903dd 0xdc02f408b8052 0x6dc16d8482814b 0x1cc20f8245091a) (w 0x297c03e80070116 0x22e014805f0cce 0x242005c00b11d9 0x2054c1fb04ce))) (q (q (w 0x2a4058848d036e 0x4c04580408003 0xbc01080a500be 0x84036408b800a) (w 0xc045805f00db 0x8403c408b805e 0x199c52f81e100f3 0x2622052c02f00be)) (q (w 0x2a619386d5048a 0x287c285872b0015 0x89420c87b906fa 0x25ac24185f500de) (w 0x6dc16d82890206 0x1cc055825b0332 0x2234054805b0056 0x2ec15780130042)))) (q (q (q (w 0xa4033802f014a 0x14001808b00be 0x1be00680048017 0x39ec220809b0309) (w 0x5d417789671432 0xbb402f802909b6 0x16c00280030026 0x104045800b00de)) (q (w 0x84009805f005e 0x29416a80aa814b 0x14045800b00de 0x212029c0530017) (w 0x9b2037c2dd1c12 0x734029800b1036 0x6dc02080858016 0x8403e800b00de))) (q (q (w 0xbc3338a5f0026 0xc00b80050052 0x141fb87f30052 0x29143e84017805e) (w 0xa400b828b00fb 0x17c009802f000a 0x1194042888e802f 0x224444e889f1416)) (q (w 0x840db8895111a 0x17c009800b00de 0xbc014801700ce 0x9b2042c003000a) (w 0x214015807304b6 0x2c0028053002e 0xc017806d002f 0xb64043402b80be)))))))) (q (q (q (q (q (q (q (w 0x5d4599839b016e 0x17c03781b70082 0xac01d80210026 0xc017800b002e) (w 0x8400e4003800a 0x4c01781e1000b 0x78400980048017 0x11a404d80c8800b)) (q (w 0xc9c0e7809503de 0x16c04b801300be 0x5e001802f0016 0x2222015c1fb12f1) (w 0xc6ec8199059a 0x1d842b880170516 0x290201dc02f0c6e 0x6c44eb82ad0056))) (q (q (w 0x5c001803b0326 0x224a005c05f0016 0x106422080b30132 0x22a41fe8154802f) (w 0x3082015c187088a 0x1ea43b0849f05a2 0x195444783d10c6e 0x15d42498c750892)) (q (w 0x168c0158aa90ae6 0x5c4bc8ecb0332 0x13c322835d017e 0x171c16282c30042) (w 0x65c04a8a2f05e2 0x4c7bb80c312fa 0x19401a800b0006 0x21a200bc0390ae2)))) (q (q (q (w 0xd41fb881b101a 0x227c009866b0072 0x5c0058013111a 0x19c0404017913a) (w 0x5c015c1590186 0x28d200bc00b0072 0x227c522886d0a2e 0x25404d888d1122)) (q (w 0x4c02d8021064e 0x5c001800b0662 0xc1479a89788077 0x12c04a82bb12d6) (w 0xc005833112fa 0x6642464041802e 0x1f743b08245059a 0x2234444889d0c6e))) (q (q (w 0x5c01d80410516 0x17c005802f0056 0xaf4013886c8017 0x1e1c44f888f08b6) (w 0x1ed400988971122 0xbc2b8802107a2 0x2e00581170006 0x36c200bc0231601)) (q (w 0x2c02f402380ce 0x2c04b80628017 0xc04689402b8006 0x10ec04880b5004a) (w 0x1942b88af10b4e 0xac0dc8039006a 0x1452012c0030016 0x169c522863d0c72))))) (q (q (q (q (w 0x22740268023012e 0x2e4c0148025091a 0x2c01580130372 0x12005c05f0006) (w 0x4c0a040058072 0xd9c44640238042 0x73c193819700d2 0x18dc3bd80030ae2)) (q (w 0x22442283ce804b 0x2c011802500b6 0x2232011c02f000a 0x16c193806908d2) (w 0xbc2b881cf032e 0x1ea012c0050006 0x37400e8787008a 0xa2c15682d3013a))) (q (q (w 0x6640cb8209004a 0x1ed43b0888f1a26 0x22241e886370046 0x4c0178571039e) (w 0x7601080050006 0xb4011c2bb00b5 0x741608022804b 0x145c106401d800a)) (q (w 0x8e44f889110da 0xbc01383d10f6a 0x7401081170026 0x290404b8ce8803b) (w 0xa2c166402b8376 0x664444809b00b6 0x1342016c6370ec2 0x564050803585f6)))) (q (q (q (w 0x344c0cb802d002e 0x1c0178571039e 0x2c002802b003a 0x6444840178006) (w 0xbc1e887b5004e 0x4c00b81170042 0x14015801d076a 0x9406440178006)) (q (w 0x7400b82f3111a 0x2c00180050056 0x9c17a870a8033 0x7400b82f30032) (w 0xc00580050056 0x2bc136400580be 0x1a5c5cd814f0112 0x65c3d98ed10066))) (q (q (w 0x17c2b882350146 0x5e001802f0026 0xacc51187d90181 0x45c01380110062) (w 0x13425b82bb00b6 0x28bc5bd824504de 0x6ec00b81950582 0x15c4010808f046a)) (q (w 0x1402f85c5005e 0x16001800b0026 0x3d841cc809f0311 0x2d400080750436) (w 0xbbc01480b905ba 0x1a945ea843b0622 0xbc2b882910042 0xb8c006805f091a)))))) (q (q (q (q (q (w 0x14001800b0372 0xb5c04d805a8003 0x2c00682ed0002 0x28843e04001800a) (w 0x4385836b0eee 0xbc2b882910b62 0x2e4c014801300be 0x34246824505de)) (q (w 0x1400181b90016 0x2603080088003 0x2454f811d0275 0xbbc5c9802900ae) (w 0xb8c13c800100a2 0xc00281b90016 0x2e401081368013 0x402880091c12))) (q (q (w 0x6e400582e304f2 0x65a000c003000a 0x3424680010066 0x140dc82ed05c6) (w 0xb32000c0030016 0x222432989a11e0e 0x2242001c05b0516 0x21b444b85410a2e)) (q (w 0x226402a889f064e 0x4c01780210006 0x1d244468001006e 0x1b02001c8990002) (w 0x225444b81a31a1a 0xed40008005805e 0xe00180099112 0x166c2c483ab0119)))) (q (q (q (w 0x2e3b8880d06ce 0x28f2006c28f0599 0x1d9c00785ff0086 0x28fa007c16710fe) (w 0x3414c800f071a 0x68c61b876d0cae 0x227444b889f1416 0x199c4ad8895148a)) (q (w 0x43298a291342 0x4c0178889001b 0x72c0f28048801f 0x2052008c6e502ce) (w 0x192421c8da10286 0x102444785e50bea 0x33cc6868d69081a 0x16c41d18c2f0022))) (q (q (w 0x227c5058f250eda 0x297c5148895112e 0xbc333865312b6 0x1a4400986230002) (w 0x3e4448003001e 0x3c1da80051111 0xbcc52840058002 0x3e017800d000a)) (q (w 0x223412682471d5d 0x1a4400782f31416 0x188c00282b1001a 0xbc333895b0006) (w 0x4c00088950346 0x2a001c0091112 0x376c08f40058cd6 0x28fa004c0831126))))) (q (q (q (q (w 0x30dc32b800b8532 0x30bc0b380110cd6 0x1b041d186531452 0x199c4ad8f250346) (w 0xe3c00582d2801b 0x68c360888f03ee 0x2471d856a8017 0x3ccc31582fb0016)) (q (w 0xf443e186370dca 0x227436083a31342 0x7940c781a3038a 0x227c5058c2f003e) (w 0x22642db86531452 0x199c4ad88971e4a 0x2e0008895005e 0x2405989ef10d9))) (q (q (w 0x188c0068cf30812 0x40d186c1071a 0x226402c800a801f 0x297c686888f001e) (w 0x1b0444f8a0b0cce 0x22540d1802f112e 0x54168400b8002 0x1b0432989a1001a)) (q (w 0x8ac20f400d8346 0x188c006840d0bd6 0x199c44f8a0b14be 0x22540d188970d82) (w 0x1034372400d911a 0x3444c8255159a 0x68c360800b111a 0x225444b8a0b113e)))) (q (q (q (w 0x4017866714be 0x1bba005c8890026 0x2714429400d9efe 0x12008c07f001f) (w 0xfdc446801b049a 0x2b041e94005913a 0x4444940158626 0x2e1c0048838802f)) (q (w 0x444887fb16ee 0x384c4864019912e 0x6200dc8991072 0x22641e887970042) (w 0xd3c285877c8033 0x22440a084510306 0x444b889f0036 0x4c00c888f0042))) (q (q (w 0x223c0068016803b 0x6c00e889d0032 0x1f0c44c8749111a 0x41fb880d07a2) (w 0x4c44f802f112e 0x7f42d8859a801b 0x14522889d1eee 0x16440068623044e)) (q (w 0xfdc40685710016 0x4c44f802f0002 0x15640108140801b 0x2840088dfe802f) (w 0x224c0048ddb111e 0x22643a4888d002e 0x4c44f83f7101a 0x4006807119e6))))))) (q (q (q (q (q (w 0x296464c89ee8013 0x6ca00bc3f7103a 0x21b400b88931bb6 0x1452282830166) (w 0x1c40048623044e 0x15c444f800d19e6 0x2c2c88001005e 0xa432040058026)) (q (w 0x260008899000a 0x1f0c57987ed0b35 0x32041fb880d07a2 0x2e33586370ef6) (w 0x91413d8cf300d5 0xb643d9814f0832 0x3f41c182e3032e 0xbb404b8c690b4e))) (q (q (w 0x4014888d0b8a 0x3600280090026 0x1692005c00b083d 0x10641c18577022a) (w 0x15da00bc6b50da2 0x1fec00b8da10202 0x15c444b83d31122 0x224c0178bef0042)) (q (w 0x29141fb880d0016 0x4c44f800d113a 0x223400486230b22 0x2e00080050052) (w 0x8444884fb073d 0x47447b400d912e 0x844488023073e 0x1ed444b86c9001a)))) (q (q (q (w 0x107c129883907a2 0x2c44a8a0b0026 0xa44468001005e 0x1b0c234400d800a) (w 0x1f5c743822910fe 0x1f7c34886710e4e 0x107c12682470ca6 0x341158078802f)) (q (w 0x4c44f841f002e 0x225c505866114ca 0x22340048623005e 0x225400080050052) (w 0x4c44f40098016 0x1743a78092801b 0x320403e86c9014e 0x1dec00686bf0cd6))) (q (q (w 0x227401786371416 0x223400588950012 0x1401482c90002 0x31ec0508196800b) (w 0x7e401a400982b2 0x47401f400b82b2 0x13d400640178052 0xfdc3f98ae3005e)) (q (w 0x2264449888d0002 0x7601788968033 0x11c448855d0079 0x7e1da8007022e) (w 0x8e09e809701f9 0x12f4006c80f0019 0xed40038023113a 0x640028db11126))))) (q (q (q (q (w 0x12f4010803c8033 0x7c00182ef113a 0x2a7c2ef8893000e 0xe00283b50032) (w 0x66385807f1601 0x33cc3db841901b1 0x56400c811d1d1e 0x1e5c44682550006)) (q (w 0x1fcc31b874b07a2 0x14000889907ee 0x227c19f82e4803f 0x1c2c580886d12e6) (w 0x1dec44682550006 0x8e00280010c6e 0x1802007c00f1139 0x1c943918739083a))) (q (q (w 0x9425c880e804b 0x3992012c3f70fe6 0x5bc038842b01b2 0x227c00780f7004a) (w 0x4b4011813f0026 0xc2ac801f113a 0xf443cb888d04aa 0x20343f986370e96)) (q (w 0xed4000889907ee 0x8ec444400f800a 0x400c811d002e 0x227c012816e802f) (w 0x1c340118973027e 0x16cc09680f70f6e 0x156400b889d00ee 0x1fcc44682550006)))) (q (q (q (w 0xed4000889907ee 0x3e0078895000a 0x1f5444e8a870019 0xc00780190f4e) (w 0xe00283b502b2 0x2617982f90011 0x2413e82fb0a91 0x12f4407889c8013)) (q (w 0xed44498009113a 0x1df2004c013113e 0x2c2688d2307a6 0xc004801305f6) (w 0x157a005c00502b2 0x10642e5802f0472 0x9f474780211c26 0xfdc3d487f30016))) (q (q (w 0xbec44c81f707a2 0x4c014815902ee 0x40028009000e 0x6c00e40078006) (w 0xed41fb880d0022 0x140048013113e 0x1c44e80030002 0xc00a80088003)) (q (w 0x214a000c001000a 0x1c44e800102e6 0xed400180291112 0x5f000a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h92 h95 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3839,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1065,(R u98 Z1949 98),Z2767⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3958,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1227,(R u34 Z2134 34),Z2995⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,(R u92 Z1442 92),(R Z2300 u61 61),Z3325⟩,⟨Z822,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u39 Z2016 39),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4025,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1262,(R Z2195 u59 59),(R u92 Z3112 92)⟩,⟨⟨Z637,Z4165,Z637,Z637⟩,(R u125 Z1492 125),Z2349,Z3458⟩,⟨Z934,(R u34 Z1801 34),Z2624,Z3716⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3908,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1180 u95 95) u119 119),Z2057,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z472,Z4059,Z472,Z472⟩,(R u92 (R u82 Z1325 82) 92),Z2231,Z3194⟩,⟨Z674,Z1527,Z2375,Z3536⟩,⟨(R Z965 u81 81),(R u98 Z1841 98),(R Z2670 u50 50),Z3761⟩⟩,⟨⟨⟨Z281,Z3934,Z281,Z281⟩,Z1202,Z2094,(R u125 Z2955 125)⟩,⟨⟨(R Z534 u15 15),Z4115,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u92 Z1423 92),Z2258,(R u63 Z3235 63)⟩,⟨Z791,Z1606,Z2450,Z3579⟩,⟨Z1023,(R (R Z1904 u97 97) u103 103),Z2710,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3849,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1076,(R u39 Z1965 39),(R Z2779 u50 50)⟩,⟨⟨Z383,(R (R Z3964 u15 15) u79 79),Z383,Z383⟩,Z1234,(R u98 Z2154 98),Z3010⟩,⟨⟨Z600,Z4153,Z600,Z600⟩,(R u92 Z1446 92),(R Z2324 u111 111),Z3333⟩,⟨(R Z828 u79 79),(R u39 Z1763 39),Z2525,Z3654⟩⟩,⟨⟨⟨Z146,Z3881,Z146,Z146⟩,Z1130,(R u39 Z2020 39),Z2875⟩,⟨⟨(R u65 Z437 65),Z4039,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,Z2205,(R u127 (R u125 Z3151 125) 127)⟩,⟨Z651,Z1501,Z2359,Z3489⟩,⟨(R Z940 u17 17),(R u34 Z1811 34),(R Z2643 u119 119),Z3722⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3914,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1185,Z2064,(R Z2911 u128 128)⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,Z1341,Z2239,(R Z3198 u61 61)⟩,⟨Z715,Z1532,Z2379,Z3542⟩,⟨(R u18 Z974 18),(R u39 Z1855 39),Z2680,Z3773⟩⟩,⟨⟨⟨Z293,Z3938,Z293,Z293⟩,Z1212,Z2106,Z2965⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,(R u92 Z1427 92),Z2265,(R u63 Z3267 63)⟩,⟨Z795,(R Z1630 u31 31),Z2458,Z3594⟩,⟨Z1037,(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R (R u39 Z1981 39) u55 55),Z2787⟩,⟨⟨Z400,(R (R Z3971 u15 15) u79 79),Z400,Z400⟩,Z1242,(R u98 Z2161 98),Z3071⟩,⟨⟨(R u92 Z610 92),Z4157,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1455,Z2332,Z3341⟩,⟨(R u82 Z906 82),(R Z1770 u33 33),Z2594,Z3682⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,(R (R Z1154 u31 31) u55 55),Z2028,(R Z2882 u55 55)⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R (R Z2219 u111 111) u123 123),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z663,Z1506,Z2364,Z3498⟩,⟨Z950,(R u98 Z1827 98),Z2647,Z3737⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3918,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,Z2076,Z2922⟩,⟨⟨(R Z510 u66 66),Z4070,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2243,(R u125 Z3208 125)⟩,⟨Z720,Z1539,(R u63 (R u39 Z2390 39) 63),Z3560⟩,⟨(R u92 (R u82 Z998 82) 92),(R u39 Z1868 39),Z2691,Z3787⟩⟩,⟨⟨⟨(R u39 Z310 39),Z3945,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1216,(R Z2115 u97 97),Z2972⟩,⟨⟨(R Z559 u79 79),Z4127,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u92 Z1432 92),Z2269,(R u63 Z3271 63)⟩,⟨Z814,Z1646,Z2474,Z3614⟩,⟨(R Z1044 u17 17),(R u34 Z1922 34),(R u125 Z2744 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),Z2011,Z2799⟩,⟨⟨Z404,(R (R Z3977 u15 15) u79 79),Z404,Z404⟩,Z1251,Z2174,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z624,Z4161,Z624,Z624⟩,(R (R Z1471 u31 31) u61 61),Z2341,Z3432⟩,⟨Z917,(R (R Z1794 u97 97) u103 103),(R (R Z2616 u55 55) u59 59),Z3688⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3897 u15 15) u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1176 u95 95),Z2053,Z2898⟩,⟨⟨(R u65 Z452 65),Z4050,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1311 u28 28),Z2226,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z667 u79 79),Z1510,Z2369,Z3515⟩,⟨Z961,(R u98 Z1837 98),Z2655,Z3756⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3925,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,(R Z2088 u33 33),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z4076,Z522,Z522⟩,(R u92 Z1375 92),Z2254,(R u125 Z3212 125)⟩,⟨Z777,Z1545,Z2435,Z3574⟩,⟨(R u82 Z1009 82),Z1888,(R Z2697 u114 114),Z3799⟩⟩,⟨⟨⟨Z332,Z3952,Z332,Z332⟩,Z1223,(R u34 Z2122 34),(R Z2990 u50 50)⟩,⟨⟨Z569,Z4131,Z569,Z569⟩,(R u92 Z1438 92),Z2277,Z3317⟩,⟨Z818,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2484 u111 111) u128 128),Z3618⟩,⟨Z1053,(R u98 Z1942 98),Z2756,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1071 u81 81),(R u98 Z1950 98),Z2768⟩,⟨⟨Z353,Z3959,Z353,Z353⟩,Z1228,(R u98 Z2145 98),Z3003⟩,⟨⟨(R u92 Z594 92),Z4138,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1443 92),(R Z2302 u61 61),Z3327⟩,⟨Z823,Z1746,Z2499,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u39 Z2017 39),Z2859⟩,⟨⟨(R u1 Z423 1),Z4032,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1264,(R Z2196 u59 59),(R u92 Z3113 92)⟩,⟨⟨Z638,Z4166,Z638,Z638⟩,(R u125 Z1493 125),Z2356,Z3471⟩,⟨Z935,(R u34 Z1802 34),Z2630,Z3718⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3909,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2058 u103 103),(R Z2908 u119 119)⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,(R u92 (R u82 Z1328 82) 92),Z2233,Z3195⟩,⟨Z681,Z1528,Z2376,Z3538⟩,⟨(R Z966 u81 81),Z1850,(R Z2673 u50 50),Z3762⟩⟩,⟨⟨⟨Z282,Z3935,Z282,Z282⟩,Z1205,Z2100,(R u125 Z2956 125)⟩,⟨⟨Z541,Z4118,Z541,Z541⟩,(R u92 Z1424 92),Z2259,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z792,Z1620,Z2453,Z3589⟩,⟨Z1025,Z1905,Z2719,Z3806⟩⟩⟩,⟨⟨⟨⟨Z88,Z3854,Z88,Z88⟩,(R u18 Z1083 18),(R u39 Z1969 39),Z2781⟩,⟨⟨Z387,(R (R Z3965 u15 15) u79 79),Z387,Z387⟩,Z1235,(R u98 Z2157 98),(R Z3015 u114 114)⟩,⟨⟨(R u92 Z605 92),Z4154,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1447,Z2329,Z3335⟩,⟨(R u18 Z890 18),(R u39 Z1764 39),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3661⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,Z1132,(R u39 Z2021 39),Z2878⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1282 u81 81),Z2211,(R u127 (R u125 Z3152 125) 127)⟩,⟨Z652,Z1502,Z2361,Z3491⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),(R Z2644 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3915,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1186,Z2067,Z2912⟩,⟨⟨Z498,Z4064,Z498,Z498⟩,Z1355,Z2240,(R Z3199 u61 61)⟩,⟨Z716,Z1534,Z2380,Z3543⟩,⟨(R u18 Z983 18),Z1860,Z2681,Z3774⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3939,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1213,Z2109,Z2966⟩,⟨⟨Z548,Z4122,Z548,Z548⟩,(R u92 Z1428 92),Z2266,(R u63 Z3268 63)⟩,⟨Z796,(R (R Z1631 u28 28) u31 31),Z2459,Z3595⟩,⟨Z1038,(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),(R (R u39 Z1982 39) u55 55),Z2793⟩,⟨⟨Z401,(R (R Z3972 u15 15) u79 79),Z401,Z401⟩,Z1245,Z2166,Z3085⟩,⟨⟨(R u92 Z611 92),Z4158,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1464,Z2333,Z3422⟩,⟨(R u82 Z907 82),Z1780,Z2598,Z3683⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,(R (R Z1155 u31 31) u55 55),Z2031,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z664,Z1507,Z2365,Z3500⟩,⟨Z951,(R u98 Z1828 98),Z2652,Z3738⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3919 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,Z2080,Z2932⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R (R Z1367 u31 31) u59 59),Z2250,(R u125 Z3209 125)⟩,⟨Z721,Z1540,(R u63 Z2394 63),Z3561⟩,⟨(R u82 Z1000 82),Z1872,Z2692,Z3789⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3946,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1217,(R Z2116 u97 97),Z2977⟩,⟨⟨(R Z560 u79 79),Z4128,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u92 Z1433 92),Z2273,(R u63 Z3272 63)⟩,⟨Z815,(R u92 Z1649 92),Z2476,Z3615⟩,⟨(R Z1046 u17 17),(R u98 Z1932 98),(R Z2749 u119 119),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),(R u39 Z2013 39),(R Z2801 u114 114)⟩,⟨⟨Z405,(R (R Z3978 u15 15) u79 79),Z405,Z405⟩,Z1254,Z2185,(R (R Z3095 u28 28) u59 59)⟩,⟨⟨Z625,Z4162,Z625,Z625⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3437⟩,⟨Z922,(R (R Z1795 u97 97) u103 103),(R (R Z2619 u55 55) u59 59),Z3697⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3902,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2054,Z2901⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,(R u92 (R u82 Z1316 82) 92),Z2228,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z668 u79 79),Z1513,Z2370,Z3521⟩,⟨Z962,(R u98 Z1838 98),Z2656,Z3758⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3929,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1198,(R Z2089 u33 33),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,Z1381,Z2255,Z3220⟩,⟨Z788,Z1546,Z2446,Z3575⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1898,(R Z2699 u114 114),Z3800⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),Z3955,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1224,(R u34 Z2125 34),(R Z2991 u50 50)⟩,⟨⟨Z572,Z4132,Z572,Z572⟩,(R u92 Z1439 92),Z2283,Z3318⟩,⟨Z819,(R u98 Z1735 98),(R (R Z2485 u111 111) u128 128),Z3619⟩,⟨Z1057,(R u98 Z1943 98),Z2757,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u81 81),Z1955,(R Z2776 u50 50)⟩,⟨⟨Z362,Z3960,Z362,Z362⟩,Z1230,(R u98 Z2148 98),Z3004⟩,⟨⟨Z595,Z4139,Z595,Z595⟩,(R u92 Z1444 92),(R u125 Z2308 125),Z3328⟩,⟨(R Z824 u79 79),(R u39 Z1751 39),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u39 Z2018 39),Z2870⟩,⟨⟨(R u1 Z424 1),Z4034,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,Z2198,(R u92 Z3117 92)⟩,⟨⟨(R Z640 u15 15),Z4167,(R Z640 u15 15),(R Z640 u15 15)⟩,(R Z1494 u95 95),Z2357,Z3475⟩,⟨Z936,(R u34 Z1803 34),(R (R Z2641 u119 119) u123 123),Z3719⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3912,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R Z2059 u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z489,Z4061,Z489,Z489⟩,(R u92 (R u82 Z1329 82) 92),Z2235,Z3196⟩,⟨Z694,Z1529,Z2377,Z3539⟩,⟨(R Z967 u81 81),Z1852,Z2678,Z3763⟩⟩,⟨⟨⟨Z287,Z3936,Z287,Z287⟩,Z1210,Z2102,(R u125 Z2957 125)⟩,⟨⟨Z542,Z4119,Z542,Z542⟩,(R u92 Z1425 92),Z2261,(R u63 Z3265 63)⟩,⟨Z793,(R (R Z1628 u28 28) u31 31),Z2456,Z3591⟩,⟨Z1027,(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3858,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u39 Z1971 39),Z2782⟩,⟨⟨Z388,(R (R Z3966 u15 15) u79 79),Z388,Z388⟩,Z1236,(R u98 Z2158 98),(R Z3016 u114 114)⟩,⟨⟨Z606,Z4155,Z606,Z606⟩,Z1452,Z2330,Z3337⟩,⟨(R u18 Z891 18),(R u39 Z1765 39),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3670⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,(R (R Z1151 u31 31) u55 55),Z2025,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4041,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1285 u81 81),(R (R Z2217 u111 111) u123 123),(R u127 (R u125 Z3153 125) 127)⟩,⟨Z653,Z1503,Z2362,Z3495⟩,⟨Z948,Z1824,(R (R Z2645 u119 119) u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3916,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,Z2070,Z2920⟩,⟨⟨Z504,Z4068,Z504,Z504⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2241,(R Z3200 u61 61)⟩,⟨Z718,Z1536,(R u63 Z2385 63),Z3546⟩,⟨(R Z995 u28 28),(R u39 Z1866 39),Z2682,Z3784⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z3940 u15 15) u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1214,(R Z2111 u97 97),Z2968⟩,⟨⟨Z554,Z4123,Z554,Z554⟩,(R u92 Z1429 92),Z2267,(R u63 Z3269 63)⟩,⟨Z797,(R u92 Z1643 92),Z2460,Z3596⟩,⟨Z1039,(R u34 Z1917 34),(R u125 Z2731 125),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3862,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),(R (R u39 Z1983 39) u55 55),Z2794⟩,⟨⟨Z402,(R (R Z3975 u15 15) u79 79),Z402,Z402⟩,Z1247,Z2170,(R Z3092 u59 59)⟩,⟨⟨Z613,Z4159,Z613,Z613⟩,(R (R Z1469 u31 31) u61 61),Z2336,Z3424⟩,⟨(R u82 Z910 82),Z1781,Z2604,Z3684⟩⟩,⟨⟨⟨Z185,Z3895,Z185,Z185⟩,Z1156,Z2051,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z665 u79 79),Z1508,Z2367,Z3505⟩,⟨Z952,(R u98 Z1829 98),Z2653,Z3739⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3923,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,Z2083,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,(R u92 Z1369 92),Z2252,(R u125 Z3210 125)⟩,⟨Z722,Z1541,(R u63 (R u39 Z2396 39) 63),Z3564⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z1877 u33 33),Z2693,Z3791⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3950,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1218,Z2117,Z2978⟩,⟨⟨(R Z564 u79 79),Z4129,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u92 Z1436 92),Z2275,(R u63 Z3273 63)⟩,⟨Z816,(R (R Z1656 u95 95) u128 128),Z2479,Z3616⟩,⟨Z1051,(R u98 Z1936 98),Z2753,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),(R u39 Z2014 39),(R Z2802 u114 114)⟩,⟨⟨Z406,(R (R Z3979 u15 15) u79 79),Z406,Z406⟩,(R Z1256 u17 17),(R Z2191 u59 59),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z626,Z4163,Z626,Z626⟩,(R u125 Z1480 125),Z2345,Z3446⟩,⟨Z924,Z1799,(R (R Z2620 u55 55) u59 59),Z3704⟩⟩,⟨⟨⟨Z194,Z3903,Z194,Z194⟩,(R Z1178 u119 119),Z2055,Z2904⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R u82 Z1319 82),Z2229,(R u125 Z3175 125)⟩,⟨(R Z670 u79 79),Z1515,Z2371,Z3524⟩,⟨Z963,(R u98 Z1839 98),Z2664,Z3759⟩⟩,⟨⟨⟨Z244,Z3930,Z244,Z244⟩,Z1199,Z2091,(R u125 Z2944 125)⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,(R (R Z1393 u95 95) u123 123),Z2256,Z3223⟩,⟨Z789,Z1548,Z2448,Z3577⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z1900 u97 97) u103 103),Z2700,Z3801⟩⟩,⟨⟨⟨(R (R Z350 u79 79) u103 103),Z3956,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1225,(R u34 Z2128 34),Z2992⟩,⟨⟨(R Z588 u28 28),Z4135,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u92 Z1440 92),(R Z2297 u61 61),Z3319⟩,⟨Z820,(R u98 Z1736 98),(R (R Z2486 u111 111) u128 128),Z3620⟩,⟨Z1063,(R u98 Z1944 98),Z2761,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1074 u81 81),(R u39 Z1959 39),(R Z2778 u50 50)⟩,⟨⟨Z373,(R (R Z3963 u15 15) u79 79),Z373,Z373⟩,Z1231,(R u98 Z2151 98),Z3007⟩,⟨⟨(R u92 Z597 92),Z4140,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1445 92),(R u125 Z2321 125),Z3331⟩,⟨(R Z825 u79 79),(R u39 Z1752 39),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u39 Z2019 39),Z2872⟩,⟨⟨(R u1 Z426 1),Z4035,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,Z2200,(R (R Z3118 u123 123) u128 128)⟩,⟨Z650,Z1500,Z2358,Z3488⟩,⟨Z937,(R u34 Z1810 34),(R (R Z2642 u119 119) u123 123),Z3721⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3913,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,(R Z2060 u103 103),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z492,Z4062,Z492,Z492⟩,(R u82 Z1331 82),Z2236,Z3197⟩,⟨Z695,Z1530,Z2378,Z3540⟩,⟨(R u18 Z971 18),(R u39 Z1854 39),Z2679,Z3764⟩⟩,⟨⟨⟨Z288,Z3937,Z288,Z288⟩,Z1211,Z2103,(R Z2962 u123 123)⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,(R u92 Z1426 92),Z2262,(R u63 Z3266 63)⟩,⟨Z794,(R (R Z1629 u28 28) u31 31),Z2457,Z3593⟩,⟨Z1032,(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),(R (R u39 Z1979 39) u55 55),Z2783⟩,⟨⟨Z399,(R (R Z3970 u15 15) u79 79),Z399,Z399⟩,Z1239,(R u98 Z2160 98),(R Z3017 u114 114)⟩,⟨⟨(R u92 Z607 92),Z4156,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1453,Z2331,Z3339⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1766,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3680⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,(R (R Z1153 u31 31) u55 55),Z2027,(R Z2881 u55 55)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1286 u81 81),(R Z2218 u111 111),(R u127 (R u125 Z3154 125) 127)⟩,⟨Z654,Z1504,Z2363,Z3496⟩,⟨Z949,(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3917,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1188,Z2074,Z2921⟩,⟨⟨(R Z509 u66 66),Z4069,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2242,(R Z3201 u61 61)⟩,⟨Z719,Z1538,(R u63 Z2388 63),Z3553⟩,⟨(R u82 Z997 82),(R u39 Z1867 39),Z2690,Z3786⟩⟩,⟨⟨⟨Z300,Z3944,Z300,Z300⟩,Z1215,(R Z2112 u97 97),Z2969⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,(R u92 Z1430 92),Z2268,(R u63 Z3270 63)⟩,⟨(R Z799 u15 15),(R u92 Z1644 92),Z2472,Z3613⟩,⟨Z1043,(R u34 Z1918 34),(R u125 Z2735 125),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R (R u39 Z1984 39) u55 55),Z2795⟩,⟨⟨Z403,(R (R Z3976 u15 15) u79 79),Z403,Z403⟩,Z1248,Z2172,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R (R Z1470 u31 31) u61 61),Z2339,Z3427⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1792,(R (R Z2615 u55 55) u59 59),Z3686⟩⟩,⟨⟨⟨Z186,Z3896,Z186,Z186⟩,Z1161,Z2052,Z2897⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),Z2223,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R Z666 u79 79),Z1509,Z2368,Z3506⟩,⟨Z960,(R u98 Z1836 98),Z2654,Z3741⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3924,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,(R Z2086 u33 33),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z521,Z4075,Z521,Z521⟩,(R u92 Z1370 92),Z2253,(R u125 Z3211 125)⟩,⟨Z723,Z1542,(R u63 (R u39 Z2399 39) 63),Z3572⟩,⟨(R u82 Z1008 82),Z1887,(R Z2696 u114 114),Z3794⟩⟩,⟨⟨⟨Z329,Z3951,Z329,Z329⟩,Z1222,(R u34 Z2119 34),(R Z2989 u50 50)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u92 Z1437 92),Z2276,(R u63 Z3274 63)⟩,⟨Z817,(R u34 Z1720 34),(R (R Z2482 u111 111) u128 128),Z3617⟩,⟨Z1052,(R u98 Z1937 98),Z2755,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),(R u39 Z2015 39),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z417 1),(R (R Z3980 u15 15) u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1259 u17 17),(R Z2193 u59 59),Z3111⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u125 Z1482 125),Z2348,Z3452⟩,⟨Z926,(R u34 Z1800 34),Z2623,Z3706⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3907,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,(R u82 Z1322 82),Z2230,Z3177⟩,⟨Z671,Z1516,Z2374,Z3525⟩,⟨(R Z964 u81 81),(R u98 Z1840 98),Z2665,Z3760⟩⟩,⟨⟨⟨Z275,Z3931,Z275,Z275⟩,Z1200,Z2093,Z2946⟩,⟨⟨(R Z533 u15 15),Z4114,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u92 Z1421 92),Z2257,(R Z3229 u128 128)⟩,⟨Z790,Z1551,Z2449,Z3578⟩,⟨(R u82 Z1012 82),(R (R Z1901 u97 97) u103 103),Z2706,Z3803⟩⟩,⟨⟨⟨(R (R Z351 u79 79) u103 103),Z3957,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1226,(R u34 Z2131 34),Z2994⟩,⟨⟨(R Z590 u28 28),Z4136,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u92 Z1441 92),(R Z2299 u61 61),Z3323⟩,⟨Z821,(R u98 Z1739 98),(R Z2487 u128 128),Z3632⟩,⟨Z1064,(R u98 Z1948 98),Z2762,Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
