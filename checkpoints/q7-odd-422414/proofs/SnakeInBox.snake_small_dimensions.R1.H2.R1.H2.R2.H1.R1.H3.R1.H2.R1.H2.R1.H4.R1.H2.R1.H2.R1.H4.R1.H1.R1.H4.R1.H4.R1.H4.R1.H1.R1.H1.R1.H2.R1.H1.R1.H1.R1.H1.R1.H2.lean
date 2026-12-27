import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2564807 : Store4 := (node (node (node (node (node (lf 155655) (lf 12685090997) (lf 3162371) (lf 155655)) (node (lf 1812127763) (lf 118210990497927) (lf 3514795) (lf 1812127763)) (node (lf 10551816850933027127310) (lf 14564368595) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 129204361715851) (lf 15705358563) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 3825655861) (lf 3408159) (lf 84122371432583)) (node (lf 47832447000599) (lf 1663051) (lf 3506545) (lf 47832447000599)) (node (lf 88521357631641) (lf 118761685926086) (lf 88521357631641) (lf 88521357631641)) (node (lf 34637770711055) (lf 1925227) (lf 34637770711055) (lf 34637770711055))) (node (node (lf 112710479126669) (lf 103916399648939) (lf 3277107) (lf 112710479126669)) (node (lf 972878685320454292) (lf 14027432139) (lf 3441023) (lf 972878685320454292)) (node (lf 127005338443943) (lf 51133398212635) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524526737) (lf 15906726061) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 96217938911371) (lf 4228309039) (lf 3457359) (lf 96217938911371)) (node (lf 33537319477275) (lf 63227757764691) (lf 1884262) (lf 33537319477275)) (node (lf 12416589993) (lf 121510733455517) (lf 12416589993) (lf 12416589993)) (node (lf 133603213615283) (lf 7852679253) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 1204363) (lf 31339772796951) (lf 3260675) (lf 1204363)) (node (lf 12013707411) (lf 1646665) (lf 3408231) (lf 12013707411)) (node (lf 10738720910) (lf 14832836821) (lf 10738720910) (lf 10738720910)) (node (lf 1053944578930204810) (lf 1612345848116297798) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 1138699) (lf 101717107875993) (lf 3195173) (lf 1138699)) (node (lf 30238650327047) (lf 6107521035) (lf 3424627) (lf 30238650327047)) (node (lf 88521156264080) (lf 5973401685) (lf 88521156264080) (lf 88521156264080)) (node (lf 11142112669538808283150) (lf 1630361895557480490) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 2080514063) (lf 12550815914) (lf 3522871) (lf 2080514063)) (node (lf 17044376608787) (lf 15906513101) (lf 1179664) (lf 17044376608787)) (node (lf 127005875364007) (lf 1558295504352788506) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466419) (lf 1990771) (lf 1466419) (lf 1466419))) (node (node (lf 783713206245908618) (lf 178126521466952) (lf 3473751) (lf 783713206245908618)) (node (lf 103914654638229) (lf 120410953392339) (lf 126458467762266) (lf 103914654638229)) (node (lf 15637749897) (lf 14832803997) (lf 15637749897) (lf 15637749897)) (node (lf 133602945163411) (lf 134706416484532) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 4764852231) (lf 11437260579116744491030) (lf 3350935) (lf 4764852231)) (node (lf 117108257235091) (lf 14564270279) (lf 3539303) (lf 117108257235091)) (node (lf 18144022470681) (lf 48934106488855) (lf 18144022470681) (lf 18144022470681)) (node (lf 7315267629) (lf 127558852821190) (lf 7315267629) (lf 7315267629))) (node (node (lf 5033385995) (lf 101716906541208) (lf 3162407) (lf 5033385995)) (node (lf 1253401) (lf 129206375243915) (lf 3449251) (lf 1253401)) (node (lf 1482925) (lf 729173) (lf 1482925) (lf 1482925)) (node (lf 96768768688270) (lf 129758144512170) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 25840603750407) (lf 103916399599773) (lf 3547567) (lf 25840603750407)) (node (lf 50031738724379) (lf 8707854109071898132620) (lf 117658213859356) (lf 50031738724379)) (node (lf 1035923583082487942) (lf 1810525) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 63225878470707) (lf 134706483716275) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 114908697043081) (lf 14228750536) (lf 3391835) (lf 114908697043081)) (node (lf 990895282853224588) (lf 120410953375891) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 10994736881380184383498) (lf 23623073880) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089973376486105234) (lf 206715166064696) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 11208351879) (lf 12349530290) (lf 3383707) (lf 11208351879)) (node (lf 954862087519248530) (lf 15638077641) (lf 3285391) (lf 954862087519248530)) (node (lf 2214846489) (lf 1540278906820018198) (lf 2214846489) (lf 2214846489)) (node (lf 12685025453) (lf 127008761233574) (lf 12685025453) (lf 12685025453))) (node (node (lf 13624270987) (lf 11584834534455804051498) (lf 3457327) (lf 13624270987)) (node (lf 119309428007061) (lf 1679437) (lf 3416479) (lf 119309428007061)) (node (lf 10847144907794660253702) (lf 119311441666201) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3288719405) (lf 7315742797) (lf 3288719405) (lf 3288719405))) (node (node (lf 96216999387275) (lf 12684992669) (lf 3342661) (lf 96216999387275)) (node (lf 50029859659787) (lf 22414934030) (lf 1490998) (lf 50029859659787)) (node (lf 11879653543) (lf 6241820701) (lf 11879653543) (lf 11879653543)) (node (lf 102816619602099) (lf 134156727894194) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674638256168252850316) (lf 6912925767) (lf 3375457) (lf 7674638256168252850316)) (node (lf 18144022454287) (lf 1089988771796639890) (lf 18144022454287) (lf 18144022454287)) (node (lf 102815948431499) (lf 1859683) (lf 102815948431499) (lf 102815948431499)) (node (lf 12416622771) (lf 1810621) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 141838208024582) (lf 12416622741) (lf 3187075) (lf 141838208024582)) (node (lf 3422740499) (lf 127008023044231) (lf 3162467) (lf 3422740499)) (node (lf 10551816850933027094542) (lf 14832804051) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 129205167022219) (lf 16242229475) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 92919001391241) (lf 3825655849) (lf 3490079) (lf 92919001391241)) (node (lf 30238650327059) (lf 6107537483) (lf 3539313) (lf 30238650327059)) (node (lf 88521357631633) (lf 14497276102) (lf 88521357631633) (lf 88521357631633)) (node (lf 11142112670088899674150) (lf 59930565173323) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 918828891648401546) (lf 103366643826858) (lf 3309875) (lf 918828891648401546)) (node (lf 972878684850651272) (lf 14832738507) (lf 3473791) (lf 972878684850651272)) (node (lf 127005875314855) (lf 1558296054712647754) (lf 127005875314855) (lf 127005875314855)) (node (lf 97318524493969) (lf 24696946792) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 96217938911367) (lf 4228309023) (lf 3490127) (lf 96217938911367)) (node (lf 51129505521691) (lf 63228026216531) (lf 1917034) (lf 51129505521691)) (node (lf 11879653513) (lf 14832853197) (lf 11879653513) (lf 11879653513)) (node (lf 133602810945683) (lf 7852679221) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 9799024774) (lf 11437260579666835947558) (lf 3285391) (lf 9799024774)) (node (lf 14161436819) (lf 5973286983) (lf 3424615) (lf 14161436819)) (node (lf 10738720910) (lf 16443449557) (lf 10738720910) (lf 10738720910)) (node (lf 1417261) (lf 1612345848116297766) (lf 1417261) (lf 1417261))) (node (node (lf 1812062219) (lf 101717040857256) (lf 3260709) (lf 1812062219)) (node (lf 47832447049751) (lf 7181262859) (lf 3252619) (lf 47832447049751)) (node (lf 160532187676712) (lf 729175) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524477583) (lf 130307900137643) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 3154255887) (lf 1548349) (lf 3391803) (lf 3154255887)) (node (lf 17044376608779) (lf 14027432077) (lf 1245208) (lf 17044376608779)) (node (lf 127005338427527) (lf 14765744338) (lf 127005338427527) (lf 127005338427527)) (node (lf 32439284441139) (lf 1666395641519685682) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 783713206245908614) (lf 1679561) (lf 3490135) (lf 783713206245908614)) (node (lf 846764701413179532) (lf 133605092925651) (lf 128657491050586) (lf 846764701413179532)) (node (lf 1400875) (lf 14832738461) (lf 1400875) (lf 1400875)) (node (lf 133603213598867) (lf 206715971502168) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 101717107957927) (lf 3482023) (lf 2617434119)) (node (lf 99516339658901) (lf 15638012103) (lf 3391851) (lf 99516339658901)) (node (lf 18144022470673) (lf 1540279456911474758) (lf 18144022470673) (lf 18144022470673)) (node (lf 11879686315) (lf 127558852821158) (lf 11879686315) (lf 11879686315))) (node (node (lf 11476770955) (lf 1531963) (lf 3211559) (lf 11476770955)) (node (lf 101715631349909) (lf 129207314768011) (lf 3506553) (lf 101715631349909)) (node (lf 12081004712) (lf 729161) (lf 12081004712) (lf 12081004712)) (node (lf 96768768655502) (lf 129758144315562) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 2080497671) (lf 12685107373) (lf 3178821) (lf 2080497671)) (node (lf 32437673615379) (lf 5033746447) (lf 126454307012636) (lf 32437673615379)) (node (lf 1035927981128999046) (lf 6241869909) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11289668611578937106450) (lf 134706483585203) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 3490139) (lf 6493974569610265067656)) (node (lf 990895282651824268) (lf 133605092909203) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 102816082665643) (lf 193520221224992) (lf 102816082665643) (lf 102816082665643)) (node (lf 3825639475) (lf 2007229) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 13355835527) (lf 12349530278) (lf 3277079) (lf 13355835527)) (node (lf 954862087519273109) (lf 15638143177) (lf 3375473) (lf 954862087519273109)) (node (lf 2214846481) (lf 119311441748167) (lf 2214846481) (lf 2214846481)) (node (lf 15906250925) (lf 1908841) (lf 15906250925) (lf 15906250925))) (node (node (lf 13624500363) (lf 11584834534455804051482) (lf 3506479) (lf 13624500363)) (node (lf 119309428072601) (lf 6241755211) (lf 3359103) (lf 119309428072601)) (node (lf 10847144912192706764806) (lf 119311240331416) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 3288719401) (lf 7315742765) (lf 3288719401) (lf 3288719401))) (node (node (lf 87420906365063) (lf 4228341815) (lf 3162439) (lf 87420906365063)) (node (lf 50031738740763) (lf 183623408467982) (lf 1523770) (lf 50031738740763)) (node (lf 12416524455) (lf 6241755165) (lf 12416524455) (lf 12416524455)) (node (lf 100617462112403) (lf 134156727763122) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 7674638256168252850312) (lf 5839052807) (lf 3408225) (lf 7674638256168252850312)) (node (lf 18144022421519) (lf 1089990970819895442) (lf 18144022421519) (lf 18144022421519)) (node (lf 129205167038635) (lf 63229100089443) (lf 129205167038635) (lf 129205167038635)) (node (lf 12685058227) (lf 15906611389) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1138823) (lf 12685058197) (lf 3195139) (lf 1138823)) (node (lf 5570224147) (lf 117661167575174) (lf 3342691) (lf 5570224147)) (node (lf 10551816850382935736334) (lf 16443416787) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 837765199746654346) (lf 16242262243) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 110511187435657) (lf 3825655833) (lf 3522847) (lf 110511187435657)) (node (lf 47830836371475) (lf 7181279307) (lf 3359091) (lf 47830836371475)) (node (lf 88521357598865) (lf 14430126278) (lf 88521357598865) (lf 88521357598865)) (node (lf 11142112670088899674126) (lf 1630362445917470762) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 1171471) (lf 12617998514) (lf 3359031) (lf 1171471)) (node (lf 972878685320454280) (lf 15906480331) (lf 3506559) (lf 972878685320454280)) (node (lf 127004935774343) (lf 1558296054712647706) (lf 127004935774343) (lf 127004935774343)) (node (lf 97318457409704) (lf 24696946736) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 711647915559436422) (lf 4228243487) (lf 3359063) (lf 711647915559436422)) (node (lf 51131384569883) (lf 50033618214931) (lf 1982578) (lf 51131384569883)) (node (lf 15637815465) (lf 121510733389981) (lf 15637815465) (lf 15637815465)) (node (lf 102816619585683) (lf 16443662549) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 1105927) (lf 11437260579666835947542) (lf 3293443) (lf 1105927)) (node (lf 115460667506835) (lf 7047159881) (lf 3457383) (lf 115460667506835)) (node (lf 1302670) (lf 14564368533) (lf 1302670) (lf 1302670)) (node (lf 3288703019) (lf 1612345848116068390) (lf 3288703019) (lf 3288703019))) (node (node (lf 5033287691) (lf 101717040857240) (lf 3309861) (lf 5033287691)) (node (lf 47832446984199) (lf 129207314784459) (lf 3375481) (lf 47832446984199)) (node (lf 1417385) (lf 5973401625) (lf 1417385) (lf 1417385)) (node (lf 96218744414351) (lf 129207851638955) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 25840603750411) (lf 103916399665309) (lf 3522875) (lf 25840603750411)) (node (lf 32437673631771) (lf 15906611405) (lf 117657945423896) (lf 32437673631771)) (node (lf 127005875298439) (lf 14765744330) (lf 127005875298439) (lf 127005875298439)) (node (lf 63225878454323) (lf 1666395090623021106) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 1187857) (lf 1745097) (lf 3539287) (lf 1187857)) (node (lf 990879889489035404) (lf 118211795902611) (lf 128658296356966) (lf 990879889489035404)) (node (lf 58827831894059) (lf 995415378645057692) (lf 58827831894059) (lf 58827831894059)) (node (lf 837769598330101906) (lf 206715971502136) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 9597689991) (lf 101167352135846) (lf 3514795) (lf 9597689991)) (node (lf 117108525703317) (lf 13490512009) (lf 3457387) (lf 117108525703317)) (node (lf 2214846493) (lf 1540279456911474710) (lf 2214846493) (lf 2214846493)) (node (lf 12684992683) (lf 1044962122311188646) (lf 12684992683) (lf 12684992683))) (node (node (lf 13624254603) (lf 34638576115755) (lf 3309867) (lf 13624254603)) (node (lf 119307817394325) (lf 119860459298954) (lf 3187075) (lf 119307817394325)) (node (lf 1368103) (lf 729113) (lf 1368103) (lf 1368103)) (node (lf 96218677297294) (lf 129207784521898) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 3154370575) (lf 12685107357) (lf 3227973) (lf 3154370575)) (node (lf 50029859659795) (lf 22414966854) (lf 1294366) (lf 50029859659795)) (node (lf 3288670247) (lf 6241869901) (lf 3288670247) (lf 3288670247)) (node (lf 11289920813158069854226) (lf 133605898215603) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 7674566190327676371080) (lf 5839069255) (lf 3244381) (lf 7674566190327676371080)) (node (lf 1302559) (lf 133605361344659) (lf 1302559) (lf 1302559)) (node (lf 96218878664843) (lf 23623073824) (lf 96218878664843) (lf 96218878664843)) (node (lf 4094074931) (lf 1941725) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 13356032135) (lf 12282380454) (lf 3244315) (lf 13356032135)) (node (lf 47830433718291) (lf 15638012041) (lf 3441009) (lf 47830433718291)) (node (lf 2214830097) (lf 118761685926086) (lf 2214830097) (lf 2214830097)) (node (lf 15906349229) (lf 860263) (lf 15906349229) (lf 15906349229))) (node (node (lf 86321394720907) (lf 11584834534455803985946) (lf 3522863) (lf 86321394720907)) (node (lf 828750302635262088) (lf 7315497035) (lf 3383707) (lf 828750302635262088)) (node (lf 100617059377319) (lf 1794139) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288719377) (lf 1639370194860736556) (lf 3288719377) (lf 3288719377))) (node (node (lf 96216999387271) (lf 4228341807) (lf 3359055) (lf 96216999387271)) (node (lf 85231410240267290920763402) (lf 14027423944) (lf 1753174) (lf 85231410240267290920763402)) (node (lf 11342766217) (lf 12839352759550854397980) (lf 11342766217) (lf 11342766217)) (node (lf 133602945179827) (lf 133605831098546) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674638256168252833928) (lf 12027736550504451858438) (lf 3440993) (lf 7674638256168252833928)) (node (lf 17044242358287) (lf 6241820755) (lf 17044242358287) (lf 17044242358287)) (node (lf 102816082649227) (lf 194621209395299) (lf 102816082649227) (lf 102816082649227)) (node (lf 12148170901) (lf 134156258083004) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 3227907) (lf 1204359)) (node (lf 5570256915) (lf 126457260597382) (lf 3359079) (lf 5570256915)) (node (lf 1310879) (lf 14295916693) (lf 1310879) (lf 1310879)) (node (lf 1053937981860438154) (lf 1892455) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 900812294115631238) (lf 101717107974297) (lf 3178789) (lf 900812294115631238)) (node (lf 47832446984211) (lf 7181393995) (lf 3391859) (lf 47832446984211)) (node (lf 88521223381137) (lf 1777753) (lf 88521223381137) (lf 88521223381137)) (node (lf 11142112670088899641358) (lf 1630362445917274154) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 1140973575) (lf 12617998506) (lf 3473719) (lf 1140973575)) (node (lf 7969822190145161560200) (lf 14832771277) (lf 3539327) (lf 7969822190145161560200)) (node (lf 100617059360903) (lf 1558296054712582170) (lf 100617059360903) (lf 100617059360903)) (node (lf 97318323159184) (lf 24696913968) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 783705509597364358) (lf 630857) (lf 3424599) (lf 783705509597364358)) (node (lf 51131384602653) (lf 63227757748243) (lf 119861129461846) (lf 51131384602653)) (node (lf 15637881001) (lf 14832853149) (lf 15637881001) (lf 15637881001)) (node (lf 133603213631667) (lf 16443662517) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 1543626759) (lf 11437260579666835849238) (lf 3326211) (lf 1543626759)) (node (lf 86321931657363) (lf 14027399367) (lf 3506535) (lf 86321931657363)) (node (lf 1318945) (lf 1761367) (lf 1318945) (lf 1318945)) (node (lf 4094042157) (lf 128108608643271) (lf 4094042157) (lf 4094042157))) (node (node (lf 2885902347) (lf 101717040758936) (lf 3326245) (lf 2885902347)) (node (lf 84023517546404981246148614) (lf 120410282221707) (lf 3424633) (lf 84023517546404981246148614)) (node (lf 1482921) (lf 5973401625) (lf 1482921) (lf 1482921)) (node (lf 96768768688294) (lf 129758144512202) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 2080497675) (lf 12685107381) (lf 3350935) (lf 2080497675)) (node (lf 50029859676187) (lf 14832738445) (lf 1277980) (lf 50029859676187)) (node (lf 819750800968704134) (lf 14698561738) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 32439284424723) (lf 134706483716307) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 114910844559503) (lf 1745101) (lf 3359067) (lf 114910844559503)) (node (lf 990895282853224596) (lf 133605361377491) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 10994520702001000833034) (lf 6241853473) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1089971177462849682) (lf 206715971371064) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 13355786375) (lf 101167352135846) (lf 3547567) (lf 13355786375)) (node (lf 954862087250813074) (lf 14564335817) (lf 3244397) (lf 954862087250813074)) (node (lf 18144022437905) (lf 1540279456911376406) (lf 18144022437905) (lf 18144022437905)) (node (lf 15906218155) (lf 127558852591782) (lf 15906218155) (lf 15906218155))) (node (node (lf 11476787339) (lf 32439015923739) (lf 3326251) (lf 11476787339)) (node (lf 119307280490633) (lf 128656552321162) (lf 3219847) (lf 119307280490633)) (node (lf 56628540203047) (lf 119311441764505) (lf 56628540203047) (lf 56628540203047)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033))) (node (node (lf 87420906365067) (lf 12685058205) (lf 3293509) (lf 87420906365067)) (node (lf 32437673615371) (lf 22414966798) (lf 1425454) (lf 32437673615371)) (node (lf 3825606697) (lf 6241869853) (lf 3825606697) (lf 3825606697)) (node (lf 11289920815357093109778) (lf 134156727894226) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 7674638247921714299016) (lf 6912811079) (lf 3318163) (lf 7674638247921714299016)) (node (lf 18144022454295) (lf 981902380739747986) (lf 18144022454295) (lf 18144022454295)) (node (lf 129204361732267) (lf 23623041056) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852236853) (lf 1941693) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 891803995215036551) (lf 1515577) (lf 3359007) (lf 891803995215036551)) (node (lf 47830836387863) (lf 8560262142083443769480) (lf 3482023) (lf 47830836387863)) (node (lf 2214797329) (lf 14497276114) (lf 2214797329) (lf 2214797329)) (node (lf 1433647) (lf 15638003880) (lf 1433647) (lf 1433647))) (node (node (lf 95118293082253) (lf 11584834533905444192282) (lf 3162419) (lf 95118293082253)) (node (lf 972865490711117960) (lf 7315628109) (lf 3408255) (lf 972865490711117960)) (node (lf 96218610196615) (lf 51133398278171) (lf 96218610196615) (lf 96218610196615)) (node (lf 3288670225) (lf 15906726093) (lf 3288670225) (lf 3288670225))) (node (node (lf 96217938927759) (lf 4228341791) (lf 3440975) (lf 96217938927759)) (node (lf 1286173) (lf 1728595) (lf 1785946) (lf 1286173)) (node (lf 15637749927) (lf 14832853205) (lf 15637749927) (lf 15637749927)) (node (lf 102816485367955) (lf 2007157) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 1204243) (lf 127008023060679) (lf 3490145) (lf 1204243)) (node (lf 10551816850933027127318) (lf 6241853525) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 129205167055019) (lf 133606435250403) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443154611) (lf 3129406) (lf 16443154611) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13be26481bd09ad 0x121a278c29704e1 0x12f420f4487897a 0x13ce25884ae883f) (w 0x127625784b10939 0xdfc1c844f5878e 0x13e619c827089ef 0x12be25784b108f9)) (q (w 0xe741f544fb86ee 0x107e20f847889fb 0x106620c84bb07fd 0x11e227fc4bd0959) (w 0x12f425d4501897a 0x14161ff84790a07 0x104c246450786ee 0xffc28184ac8a13))) (q (q (w 0x111627f84448a07 0x13c227fc15f073d 0x12f424d450b8582 0x1092287c4bb0a1b) (w 0x12ac24b4511882e 0xef613483bd08aa 0x13f224bc17f0369 0x13141ff44f589ea)) (q (w 0xffc20b84c68a27 0x7ac1224425884a 0x145e12e84d68a2b 0x136428cc26309a9) (w 0xcac18f84dc8a37 0xc8c26e451d864e 0x1486193851f8656 0x692291c0db0201)))) (q (q (q (w 0x484268452582da 0xcd427384cd06ae 0x43c1bb83750656 0x13460a58396899b) (w 0x10fa293c1eb0015 0x4ac0ea8427096a 0xa3c14b832283ab 0x14a60a48392887f)) (q (w 0x912295c25509b5 0x184005452d84aa 0x14c6240847e8a5f 0x118a230c49f08c1) (w 0x10ee21d84638902 0x11e4237c4bd08dd 0x130626083fe8a67 0x119a27cc33709f1))) (q (q (w 0x12f423244678962 0xf1c20b84a288cb 0x14d612f84d48947 0xffc21c849f0985) (w 0x10f229bc1a70873 0x119c22f4539882e 0x14ee0a4821c88bf 0x108a29ec36304e1)) (q (w 0x102c2204415882a 0x9a20ebc42b03ae 0x1044217440b88a6 0x5cc12344118256) (w 0x10ae03081088847 0xc7a217c17d0015 0x5fc0d7444185e2 0x1506030810c8a7f))))) (q (q (q (q (w 0xeca2a1c26109ad 0xdfc1d8454582fe 0x152625e845c8a8f 0x153616c854b88f2) (w 0x11a22a7c4b908e1 0x5241cb44698a12 0x154e0a481b48aa3 0x155626a826509ad)) (q (w 0x2622abc39d0719 0xbb418f455983fa 0x1204262455b866e 0x15762128102898b) (w 0xfc22afc1e50431 0x4bc116449d893a 0xb7c1a7422d845e 0x12a625884a8845f))) (q (q (w 0xce019803700e5 0x41a252c4bd0949 0x59c14f44bd8242 0x158e25683f08ac3) (w 0x15960fc82010489 0x109c2b3c4b50801 0xfba2b4c12b0006 0x12e425343ef87c2)) (q (w 0x15ae0b681a8894f 0x100620184010005 0x1132201c1930311 0x104c2234417882e) (w 0xdc01c83b48827 0x1136286845c888f 0x14f222ec49d078d 0xe6c14f435f86be)))) (q (q (q (w 0x125624f8494853f 0x12760ca81990361 0x123224fc1590361 0x5b41d344138826) (w 0x124e25c8492891b 0x26a286c4170471 0x14f60468203061a 0xc7c2b6c291050d)) (q (w 0x12c4245456f864a 0x12c618482708917 0xd2a2b8c34f09bd 0x86c26c45738586) (w 0x8c22bac21f044a 0x91426d4577825a 0x13841bd84e28af3 0x15f6177834a8af7))) (q (q (w 0x10f22bfc1810369 0x56c0a8443d8946 0x160610e84a38432 0x9a4001856708a5) (w 0x72c0e7856888a7 0x42602b81088397 0x9220e7c1e70439 0xa44142456783ce)) (q (w 0x128624084a08b07 0xd8e1b182ad0699 0x4aa2c2c4f90645 0xb3c03b41d783ae) (w 0x15cc1a74077858e 0x15ce0ed8218859f 0xdca210c4b90841 0x153c25f43738a0a)))))) (q (q (q (q (q (w 0x16261ff83430b0f 0x162e15182a908a5 0x16360ff83d307d1 0x8de1d482370799) (w 0x163e06d825f01fd 0xd1a210c42108e1 0x4ca238c2a7019e 0xdda0bac00b02ea)) (q (w 0x12420fc101083e 0x97c06680fe8b23 0xcd427d83f08b27 0x127c0da44fb873a) (w 0x16561df83ae893f 0x11aa23fc4a108fd 0xc5c250c3ff098a 0x163e212858e898b))) (q (q (w 0x9a225fc4bf07fd 0x14041b8445988b2 0x120423544bb8976 0x2ac13184c488d7) (w 0x8fc20b84c68a03 0x1144224423f87fe 0xffc10684c70893 0x842228c0a1044a)) (q (w 0x7410d45978892 0x13f628184fc8b33 0xdd2281c32706e1 0x143c1ff45338a66) (w 0x166e1ce83888a1f 0xe4a2cec1610435 0x1154134459f8286 0x5160a2800a88ab)))) (q (q (q (w 0x13fe1c884ff0731 0x112e22584b9097d 0x8403a423d847a 0x168606d83468973) (w 0xef2134c45704d1 0x12bc1f544578322 0x12be25d83fe87d7 0x12ee16b854b06e9)) (q (w 0x11ca2a6c54d06ed 0x130c1ff44738902 0xebc01d82b48903 0x112c11d44c38762) (w 0xffc2c383448477 0x161e13c82d48897 0x15622d1c27305b1 0x1842bf45598112))) (q (q (w 0x1696083851a8aff 0xa206c40d0005 0x1014001440f881e 0x101e2038002880b) (w 0x4aa001c4090005 0x10a40954409884e 0x4ae216812a884f 0x120a1ffc4c707fd)) (q (w 0x12d422d4429896a 0x10c625a8430885b 0x109a202c4b70809 0x12ac2034427896e) (w 0x11562558454880f 0x1032001c4990005 0x11dc134440d88ee 0x10de227843684d3))))) (q (q (q (q (w 0x1632207c44f081d 0x46c2c8444f860a 0x11de153858688b7 0x1622241c2a70691) (w 0x6540c34499854e 0x24255c249048a 0x9ec13a8452896b 0x61e01b8186896f)) (q (w 0xd2a07fc42501fd 0x9d42c544c785be 0xa841a6458984f6 0x164616f831e8b1b) (w 0x9f22d3c01b0649 0xdac138427d8022 0xb7c18e45a986d2 0x9f416a45ab84e6))) (q (q (w 0xa0c191427d85ae 0x16be1bf83ae8b5b 0xbae1f282eb07ad 0xb521f2c27f072d) (w 0xb1415b45b18576 0x16d6159834c8b67 0xd720e9c20903a5 0x2a1aec45508ea)) (q (w 0xafc22b445585e2 0x11d61ce83c3078e 0xc722dbc2730645 0x7fc1f4431d84fe) (w 0x15662ac80c28b73 0x16ee1cc82930725 0xdfc2d782c30985 0x91c0fd81ee8b7b)))) (q (q (q (w 0x7841ec45bf8492 0x60c12343e787ce 0x12d604584b48307 0x4ca2e0c27f0645) (w 0xd8413845c384a6 0x14141ba436186ca 0xe4400e814e8a0b 0x7e40f8414f8726)) (q (w 0x168a2e2c21d0436 0x43419185c7808a 0xc2416384f08b93 0xab6156859489e3) (w 0x8722cac39b0721 0x8c06245cb83ca 0x173e17a83dc8b9b 0x9122e8c2c704e1))) (q (q (w 0x65c0c245d383ce 0x175e23f83c48bab 0xff22ecc3610699 0x244046444f889e) (w 0x176e136836c8123 0xd1a2eec39b072d 0xc7a2efc51308e6 0x7ac12445e185e6)) (q (w 0x179617a834a8bc7 0x13fa2f3c30105f5 0xdda1c8c3910536 0x11fc1e343eb87d6) (w 0xb8c18a447f86ee 0x17ae17183128bd3 0x9122f6c39d078d 0x175c1bb45ef8a4e))))))) (q (q (q (q (q (q (w 0x13d61ce84f48baf 0x17c614d8165073d 0x13fa2f9c0d10689 0x5f412344ff86fe) (w 0x17de139854c8beb 0x17e618f8325064e 0xd1a2fdc17f0491 0x36420645fd854e)) (q (w 0x7ec12445ff81aa 0xc041eb4601848e 0x954123430b8616 0x181602e81b28c07) (w 0xc2a303c17f048d 0x100c0da430b86fe 0x5041c944038366 0x182e15383a88c13))) (q (q (w 0xad2306c4650ac5 0x183e1da83b1058a 0xe9a2a5c54b05ad 0x6c1914611854a) (w 0x18560a081ae8c27 0xd2a30bc0cf0201 0x10f40d346198612 0xb3c30c8270834f)) (q (w 0xc9418f8291087b 0x186e2f383228c33 0xd3c1a683030ba1 0xf5c0ff81ec8ba3) (w 0x5f42df41ed87ba 0x18760a4821a83ff 0x17561da85d5075d 0xf2a30fc27f04e1)))) (q (q (q (w 0x14e40d14621894e 0x82e0e8820a8c47 0xa4e14d82930645 0xc9418f801b0ad9) (w 0x189601c800a8adb 0xe62313c3270b6d 0x10f2314c0190036 0x9fe192831f04fe)) (q (w 0xd3221ec3670699 0x18ae1a782f90606 0x18b620284330275 0xb161d882c50769) (w 0x1362317c27905b1 0x1542ae45438a86 0x152e2a583768c63 0x1322319c0ab0629))) (q (q (w 0x1f408dc4d50236 0x14341ff4635821e 0x18de02a84d48a1b 0xb641c681a10831) (w 0x68613c8549090e 0xd1e1ab8533068d 0x14ce0b7840d0869 0x91c31cc1730265)) (q (w 0x155428d82270452 0x91a31dc53509b6 0x18fe31c863d84a6 0x922320c1470439) (w 0x6640d786438426 0x136c31c81330c76 0x155428d82270452 0x18c005463b8a6a))))) (q (q (q (q (w 0x191e0d784d68c8b 0x19121a3c2a7068d 0x192e086864980c2 0xd1a326c0630219) (w 0x43c09084cf01a2 0x7e41008578868f 0x12ea327c25b0af3 0x145c26d4651854e)) (q (w 0x19562dd82848ca7 0x18ea32bc6490a85 0x12f42674659821a 0x19761bf83988cb7) (w 0x197e270827909b9 0x1362330c37f0725 0x136c099825b044e 0x90a331c17f02ee))) (q (q (w 0xbc426f46658402 0x1474195835709ba 0x4842a58375099e 0x152423c8107021e) (w 0xecc2a5c2a105ae 0x8a409986630782 0x19643248045044e 0x56c0d746598c76)) (q (w 0x199e099866382c2 0x5fc123820104a6 0x196426c825b09b6 0x4cc0bd863c8cb3) (w 0x974113822909b6 0x196632c84d70a86 0xe7423c81a109b9 0x148427083770646)))) (q (q (q (w 0x6c314810f0176 0x5e408681070016 0x4cc31d84d70c7a 0xe140f282270452) (w 0x6d20d0c65903ce 0x84c0d086390c92 0x8a4113863b03ca 0x8a40998253048a)) (q (w 0x121c1c541a1844e 0x9a40df812a8a43 0xe941d482bd078e 0xf3409282350992) (w 0xcc41f182df020e 0xfc41f6851d0666 0x124c253849b095a 0xdec1c58489090e))) (q (q (w 0x9cc28f41bf873a 0x121c298838d06ee 0x43c05d84ad0966 0xf641ef810707da) (w 0xe041ce81bf09ca 0x87409a814909c2 0x18ec32c84e3043e 0x89c11481330316)) (q (w 0x15c20c5c25d09ae 0x41c02283470a96 0x192c004808b0806 0x1964271818b0426) (w 0x136c12e84d70c76 0x114328418b8342 0x62c32784d88343 0x6cc0b08638837f)))))) (q (q (q (q (q (w 0x18fc0994235836a 0x6fc134c23502b6 0x48426783570342 0x1964271863b021e) (w 0x136412d84db0a86 0x6860c585a50316 0x6fe11a815b0455 0x137a15ec30305ed)) (q (w 0x19240df41a18342 0x23217bc1f903d6 0x19242d282f50166 0xbdc1228201037e) (w 0x136c31d81a10a86 0x6fe0c584d904b6 0x9cc13c839509c1 0xddc23c854905b2))) (q (q (w 0x23417884dd0656 0x6bc08780b30482 0x5840b3815b0b4a 0x9a409980450c92) (w 0x6842a1820104a6 0x136412d84db0c76 0x19640df83850316 0xd3c16782b68167)) (q (w 0x7e40f7808b04d3 0x2cc123824502fa 0x96c26d81a1037e 0x19640c5854309b2) (w 0x62e033810c8167 0x686124817b0969 0xec20dfc3570ca1 0x127412342cf8782)))) (q (q (q (w 0x7e433242f782e6 0xe5603181b2868f 0xe962b6814900cd 0x2cc1e0c3350995) (w 0x43c08680450a9a 0xf661918273020e 0xf8e086805f0991 0x87404585f70649)) (q (w 0xfb6193810f0292 0x121e26584fb09c1 0x41c08780b3043e 0x434083804507da) (w 0x434030800b07b2 0x7e410e43d98ca6 0x2cc3298231028e 0x56c1ca865287db))) (q (q (w 0xe561ec83ed02c2 0x136c1ecc25b09b1 0x122615382d487db 0xfb224ec2f30add) (w 0x14f418f4395872a 0x12ce178826887db 0x5fc0be864d0016 0x172c059822c896b)) (q (w 0x193408681ad0016 0x172a28fc39502fa 0x1b41168007074a 0xe54086854107c6) (w 0x922036c0b30c96 0x147c325806d0116 0x190c1ca406d872a 0x4a2116c06d0a86))))) (q (q (q (q (w 0xf8e11980b30a56 0x147e02b805b0015 0x172c083810d07c6 0xf8e0368543072a) (w 0x8b61ca822d048e 0x14f601b801b0015 0xe922a5c325021a 0x172c1f6810d0246)) (q (w 0x1c004810703ca 0x159409943a58a96 0x150c0f281a107db 0x8b41d285cb02b6) (w 0x2cc1ca806d0a86 0x152e05982308343 0x9ac021836701e5 0x152c09681290676))) (q (q (w 0xf8c17d81f9012e 0x6418081cf043a 0x147c29e800b0646 0xe94083810d006e) (w 0xe540368543045a 0x6fa021c1a10166 0x5fc307406d823a 0x3ce1ee84e4812f)) (q (w 0x175a0d0c3db09c9 0x6ca08fc335023e 0x18120dfc6290296 0xdc0c4413f827e) (w 0x4b4331822d8366 0x2fa1cac16102b6 0x117c16a43a5804a 0x20c0e943138626)))) (q (q (q (w 0xa6c1cf41d383e6 0xa4427b41f382ce 0xe7c0a7429b8536 0x177a096c12d02ee) (w 0x302068c25d01a2 0x9e41c640c18166 0x97601b81ae829f 0x14ba1edc2870645)) (q (w 0x306060810b0112 0x13721f1c0890c95 0x9ac14a85850656 0x4941f180c3004e) (w 0x86409e81470182 0x2cc19384d90436 0x8cc12d83c10ca6 0x6ca013c25f09aa))) (q (q (w 0x57c0d940c184ba 0x504099415f82ca 0x97607a863484b7 0x1aa1f1c0bb0251) (w 0x146a034c069000a 0x97c291406b8cae 0x7fe00481fe84bf 0x43227bc1470b89)) (q (w 0xd2a291c54d008a 0x65c0c4452f86a2 0x41a0cbc1af0182 0x43429a453d821e) (w 0x2c045856e8a97 0x8622b6c0430432 0x7a410e457183f6 0x177e0d985d78c92)))))))) (q (q (q (q (q (q (q (w 0x5d60ee81e902e9 0x137c16c845f0bd5 0x5de0bb813288bf 0xeb4139834f08bd) (w 0x59c1ca83930aa2 0x7e404584dd0462 0x87427280b30086 0xf6401385df0436)) (q (w 0x14d42a58649008a 0xe561198653035e 0x15b426e82790a45 0x43c1ec802709c2) (w 0xe521d6c535020e 0x18c03083ad0292 0x8cc29a86530a96 0x16ec1cf439587b2))) (q (q (w 0x183418b43ad8726 0x61222fc279073a 0x148e1d883af0076 0x152e10d81470015) (w 0xe540db802708b9 0x117632a8398804f 0xf6410d81ab0219 0x14d629a8517072a)) (q (w 0x15b61c283d5069d 0xe7410e814909c1 0x584118802703f2 0xf6429a821f0166) (w 0x862013c517072a 0x76409943958086 0x32c064840e87b3 0x91c12883d88193)))) (q (q (q (w 0x1740da40cb8492 0xc9414884b0881f 0x6410d44b1863e 0x14d612785c28a2f) (w 0x85a2efc447092d 0xb7c29742178292 0x86c0a183d88bd7 0x74410645f78432)) (q (w 0xd1e1a38666841b 0xb6a306c24f0489 0x9c105460f88c6 0x69421d82d68417) (w 0x188e31183fe8877 0x8ea30cc2ef0c31 0x5ec167423b804e 0x104e209838a859f))) (q (q (w 0xc7a31ac1610389 0x4c42bb463b8116 0x18fe15983b48aef 0xeb2321c33306ed) (w 0x1042327c39302be 0x922208c2230442 0x59c30e465382fa 0x19562948149075a)) (q (w 0xa1232bc03d01d5 0x19662dd83990c52 0x73a332c3570a09 0x2a420046678032) (w 0x108621084708cd3 0x1992204c4310811 0x28c3344431804e 0x19a61be838a88e3))))) (q (q (q (q (w 0x1432335c33306e1 0x1032286c02702da 0x8e2336c051009a 0xdec1e6423982da) (w 0x167e0b3859e8cdf 0xea625f84930751 0x9c20c467186f6 0x173e0f485ce8ce7)) (q (w 0x86a246c2a70919 0x6cc26b4675827a 0x103e0bf840e8cef 0xf1a33cc2250995) (w 0x4dc29b467b8a1e 0x148629084788a6f 0xeae01d83ab0b65 0x1322159c2b30765))) (q (q (w 0x108430b45b38096 0xd6c1ac84588843 0x53e09a814e86b3 0x3c21adc179048d) (w 0xf643064459807e 0x10407646178266 0x116612c84588cfb 0x1732214c4290cd1)) (q (w 0x10e40d445cd8452 0x89c0ee82188873 0x19fe0f282448cd3 0x21c203841d01b9) (w 0x101e13c859a81bb 0x107613985950785 0x114a2cac52b099d 0x45426742e185c2)))) (q (q (q (w 0x1a0e1ab84ce8d03 0xb8c2f480f70689 0x1a1e0c981328d0b 0xb722acc5590431) (w 0x1e403982c1004a 0x1a2e13685588d13 0x4ca08cc1190995 0x9bc19d425784ae)) (q (w 0x158e20c85628677 0xd44257468d873a 0xe740de83c68d1f 0x1a4e1ce867a8d23) (w 0xa1a0dec1bd08fd 0xbbc2d3468b8d16 0x67e0cf84ee8d2b 0x15c2277c0270a49))) (q (q (w 0x98429b45258402 0x8fe013823e8a6f 0xf5a11ec0270479 0x9c10643d786fe) (w 0x8e60138238841b 0x1992132c2650c61 0xe43154571822a 0x186a332c00b0c63)) (q (w 0x6f230dc5a70036 0x4f429f4697873a 0x7942a0854a8a7f 0x9c22a5c3950086) (w 0x409d431d863a 0x621381d50866 0x6ba0eac37b080d 0x87c27d422d845a)))))) (q (q (q (q (q (w 0x9cc09a8556880f 0x155e139859a884f 0x132208cc11909a9 0x1a5e26b84e10d2e) (w 0x4620a8c15d02a1 0x73a34cc10f020e 0x41a251c1e70946 0x7942c0469b8246)) (q (w 0x87404585c48b03 0x15c2c0800a8d3b 0x14f434b8555021a 0x54434546978aaa) (w 0x10c083821b0242 0xcd426e84cb0646 0x155434b83270656 0x4f42ba84fa8243))) (q (q (w 0x91c129861682a3 0x5460be815109f7 0x2c0f284070431 0x54634c84cb02a2) (w 0x101e124860d0c71 0x13ea0a8c15109c1 0x15d610d817d027a 0x79410a813d080d)) (q (w 0x85605985750016 0x17d42bac67f0015 0x8540a8467f84aa 0x85602f812882a3) (w 0x9c26d81510241 0x132c19a85068243 0x1372345c69902a3 0xc9c19585490b92)))) (q (q (q (w 0x132434881bd0936 0x13841ce8107024a 0x13242878690837b 0x195a2e4c4d70a1f) (w 0xc1c2678255024e 0x15c626f82fb0ae2 0x5e627d81790c2d 0x8c2e681270ab1)) (q (w 0x15c417481790452 0xc7c00584a30b92 0xc9c19584dd0b02 0x135c0de84d50a0e) (w 0x1a3c07841bd89c2 0x9140f2800b007a 0x46c08a84cf04aa 0x128e087810709aa))) (q (q (w 0x160400585cd02f1 0x41c251811b064e 0x48434581bd021e 0x128e1db83fc837b) (w 0x15c26b850f09c1 0xcd41bb4057821a 0x143e2d4845889f7 0x18dc2acc46305b1)) (q (w 0x137419182730a26 0x15c28383270656 0x11d202bc12109ae 0x140c191457186a6) (w 0x197c13b82a70ae2 0x18dc16c82d704e6 0x118c34884c90212 0x106428984790936))))) (q (q (q (q (w 0x43c26b84e109be 0x1a240db86928a07 0xd9c01e834d0072 0x46c26a8115099e) (w 0x43c270853d0232 0x15e09080570a06 0x434033812502a1 0xcac1bb4151820e)) (q (w 0x13ec001841b015e 0x105412f8051009a 0x163c20c851308f2 0xcac22084dc8007) (w 0xc26f8507064e 0x135c103815109aa 0xe005807f09b6 0x16a422c825701dd))) (q (q (w 0x3aa026c023004a 0x8a4099803f04b2 0x23c02680bd044e 0x46c26a8115099e) (w 0xc08781070232 0x15c0de81210016 0x23c09380bc8007 0xf0c1d1847480a3)) (q (w 0xcc41ce8349068a 0x1a0426a40578666 0x2be2a0800280ff 0x129c26f84c70799) (w 0x141425f835106ae 0x4f42ef84e306f6 0x1384267813309ca 0x9240f383830392)))) (q (q (q (w 0x954127825302fa 0x155a08ac17d048e 0x137416f832300ae 0x141c193832b0a3a) (w 0x106424d84db01b6 0x1304245851308e6 0xc8c21385c480af 0xc9c19584dd0c32)) (q (w 0x122c02b84df0a0e 0x2427084d50982 0x60431f4057822a 0x4840578056822b) (w 0x10fc03c40578006 0x4f42e54079850e 0x2be00581e5080e 0x147419184270d39))) (q (q (w 0xc9c19584dd0bc2 0x1304245800b0a0e 0xc09080af09c2 0x794124405780ae) (w 0x137a0a8c17f015f 0x19fc03f41bd8d06 0x195c03f424f8a7a 0x7ec0fe810f0212)) (q (w 0xd9c1a5410983e2 0x122c0a7821a83e3 0x1a3410f839d0982 0x1a320a7c4dd0656) (w 0x4d410f838d0c4e 0xe7408485c50432 0x4ca084c4c10916 0x9cc19183390a1e))))))) (q (q (q (q (q (q (w 0x43c09a813d071a 0x7ee08c807f0236 0xc8c1e381b700f1 0x86c10f868d064e) (w 0x53c084866903f6 0x1064260849b0916 0x16408c824f073a 0x10ac08d807f007a)) (q (w 0x1e600584e1021e 0x142084c2550ae9 0xcac346821f009a 0x86a026c08f09ba) (w 0x43c083857303f6 0x14742f0869c829f 0x89c34681fb064e 0x122c026814f043e))) (q (q (w 0x1fc08d839d0982 0x138408781070232 0x24083807f0212 0x43c001812100f2) (w 0x120c26f400380ae 0xc9c18f404d89c6 0x9b418083da80af 0x18aa03cc56f05f6)) (q (w 0x91c2ba803b0012 0x2cc0ad82308077 0x9cc2c241098aca 0xa4414a80c28243) (w 0x53e184831e8187 0x13220fdc37b0c15 0x43208ec4cf023a 0xb820fec247006e)))) (q (q (q (w 0x1c30d424f85ce 0xa560da84d68523 0xb860f482f307b9 0xd2a180c307017d) (w 0x17ec26b430985e2 0xf6e25a8248871b 0x2fc06282030131 0x101e33c84d88133)) (q (w 0x101c26583350ac5 0x132c08884d48837 0x4dc21c4111899e 0x10ae30984b8884f) (w 0x138a21cc2810b09 0x9c1a884df0932 0x2fa21fc31f05be 0xfd42de4483811e))) (q (q (w 0xb34175836c8973 0x176a263c5bd06fe 0x184c00144fb84d6 0x115c1e34503821a) (w 0x12bc1ce83310786 0x11cc2f984d30cd6 0x106428984790936 0xdb415c84df004e)) (q (w 0x12e418f82df0606 0xae621f83a106a2 0xe742cd81210835 0xfd4261837909c2) (w 0x9c28184c10916 0x10fc15c84b906d6 0x64415183bc8243 0xcc41e183c70b42))))) (q (q (q (q (w 0x12bc1ce849b08e6 0x9c26a84190a26 0xe841a8812109c2 0xae42d484b90512) (w 0x1a3a090c4df087e 0x136c0908327004e 0xa262fa85ee8243 0x17f4015804701b9)) (q (w 0x152423782d70686 0xae153837508f2 0x1342023c14b0c09 0x16ac16d40dd8506) (w 0x53a151c2a70932 0xb0c2a2414f8606 0x53c1b642b9859a 0xb6e14d85c0859b))) (q (q (w 0xa8e24084610545 0xc0e267842109c5 0xd4424c82df0961 0xb7c02b84ae8687) (w 0xd4426f84e30932 0x1454035810c80af 0x48402b851b07f2 0x67c02581a680af)) (q (w 0x184c03b404b8992 0xc9c1918287002e 0x14c40d18371036e 0xe2c248848f0a72) (w 0x136409b839d0096 0x135c0b5837909c2 0xb0c15c83b3075e 0xd441fa814f06da)))) (q (q (q (w 0x13ec02b84c70242 0x150c15c82cc802f 0x5e0908057002e 0xb7c1b983270639) (w 0x137c16d84e30932 0x15e1a184e28097 0x17d41fa82b50a89 0x148203bc25506d6)) (q (w 0x130c1ba839d06f2 0x1dc26b813707ea 0xd4402584e100ae 0x137c090836906d6) (w 0x12e00b85a909b2 0x18dc151818309c5 0xa2424184d70016 0x46419c8439004a))) (q (q (w 0x12c08781070236 0xdac1a884df0b52 0x12e00b812104aa 0x150c28d864d0511) (w 0x48400b82550096 0x41c10a810c802f 0x79c1fc82448097 0xb6200bc0170242)) (q (w 0x5b421d40578b6e 0x14fc1c24077854e 0x15dc1ec81610b3e 0x4860a4861d043a) (w 0xdd20a7c05505b1 0xb0416e418386aa 0x85606681008347 0x114a151c1610ce9)))))) (q (q (q (q (q (w 0x12ba043c2fd010e 0x15408242b58656 0x3b427880c68573 0xb3621281048587) (w 0xbf605f84f100f9 0xff218ec2c90765 0x5fc24f43438b72 0x8fe0b6823e86d3)) (q (w 0xcb426580b30a2d 0x794005865f0a9a 0x15e21b5c045061e 0x19d42aa436d804e) (w 0x5e428d43798a36 0xde601384db06f2 0x136c0a3855f0015 0xde428d8555004e))) (q (q (w 0xdb41bcc51b0436 0x4f401384db0c72 0x874124851b0aaa 0xdb628d802709b6) (w 0x27c10f832f08bd 0xde405984d50996 0x79c2aa812109c2 0x9c26d851b06da)) (q (w 0xfc204fc3790166 0xef61bc821f073a 0xdb40ec82130469 0x136c2aa851b06f2) (w 0x19bc2714235804e 0x584256853f094a 0xc9c16f8231077a 0x137411a86130b4e)))) (q (q (q (w 0x139409084e1013e 0x79c0ec81e50016 0x9c26d836d0392 0xde4059851b0aaa) (w 0x136c0908002813f 0x1554002851b004e 0x159c1bc80b3013e 0x27c28d855502fa)) (q (w 0x4ca04fc02709b6 0x127c09941218332 0x4ca0ecc17d05ee 0x174c0a18525032a) (w 0xe5a11ac1cf0ace 0x172c318800b0036 0x1594099814302ce 0x43411a830f0bee))) (q (q (w 0xdb601384db013e 0x2ce28b80b30aed 0x65412481e50cc9 0x8d41b680b30076) (w 0x9c26d810d061e 0xdac124403b813e 0x43401d8107021e 0x27c01384db000a)) (q (w 0x2cc120821c8167 0x9c26d810d0032 0xdac12240b3813e 0x43c08680050166) (w 0x27c01384db020e 0xee01d80030076 0x43c022832b0a99 0x434187865f020e))))) (q (q (q (q (w 0xa8425d40b3813e 0xd2c11ac34f06a2 0x1142fd808b0483 0x150c0358107021e) (w 0x9c26d810d0076 0x11721b5c4df013e 0xbd41248385035a 0x2cc1b582690116)) (q (w 0x150c035806300c2 0x136c26f810d0076 0xee187809f004e 0x152423c84cd020d) (w 0xcf4187809f05ae 0x41c04f40b38076 0x12f404e84ca86d7 0xd5c1a984cf0b16))) (q (q (w 0xf2a04ec09f0076 0xfbc1f0844303a6 0xaa4013858b081a 0x20404e834483a7) (w 0x119427985e903a6 0x11e423e827504f6 0xdac08784cd0a9a 0xcf4187809f0656)) (q (w 0x153c059803b05c6 0x133404f4081894e 0x41c01d833d061e 0x20604f808108f6) (w 0x27a04ec1490731 0x20402280b3821a 0x9c1ab85948103 0x2cc2f1806a83a7)))) (q (q (q (w 0x9c26d854302fe 0x73c08482188553 0x42601384db03ce 0x74c32842a98552) (w 0x136c022806b0a2a 0x27c086810f004e 0x139415484e30076 0x139408485a50102)) (q (w 0x56c099403b8102 0x8640ca82010103 0x79c0e785670ba6 0x18603081d88213) (w 0x1ac0ecc08b0bf1 0x41c08780b3008a 0x5e40a1800280d7 0x43428b851f0316))) (q (q (w 0x10c2a5855f0436 0x136c04f803b09ba 0xec26e806b004e 0x74c1224043813e) (w 0x138c08780f50056 0x10c1ca85430bf6 0x41c09184c901be 0x9c26d803b09ba)) (q (w 0x1b4264402b813e 0x17ec271804500be 0xf6c26f802b099e 0x137402183950a86) (w 0x9c26d809f0076 0x112a015c09f021a 0x89c10c403b85c6 0xebc16084c28087))))))))) (q (q (q (q (q (q (q (q (w 0x1b631084be80d7 0xd2408282d30631 0x2ce15382d6813f 0x37e09781310389) (w 0xe5a091c0550201 0x22c0f7418b8b46 0x71623185128117 0x3220e9c021003d)) (q (w 0x32608081030152 0x11da081c59b09c1 0x9e42624227838a 0xb8e01385068553) (w 0xffa18cc02b097d 0x49c1d243458b2e 0xd0c18283fc86af 0xc1612a83670696))) (q (q (w 0x119c1b985eb0629 0xb0418e43158982 0xd0e0158512863b 0xec20d1c2990345) (w 0x109412f429982fe 0x56e0ad83ec84bf 0xb3607a85190599 0x8b21b5c0a1062d)) (q (w 0x1fa09ec133027a 0xf415b422d83e2 0x44c26442b78082 0x852089c4cf09aa) (w 0x9ac21c4215804e 0xdce013858e86db 0x322013c02700ed 0xac181407784c6)))) (q (q (q (w 0x98613084268193 0xe42131c58d05ad 0x2a181c5ad0506 0x18ba1bcc0370c26) (w 0x6f40644395838a 0x95414440c989be 0x18240b286148513 0xbcc0f583dc874b)) (q (w 0xec60ac859c875f 0x196003800900c9 0xef608780f100fd 0x48e28984150245) (w 0x120a1e5c04109f1 0x29c2b443db89f2 0x6d2053c223015a 0x23c07540ad8296))) (q (q (w 0xfb62f684e087c3 0x80e0628203017d 0x13821f7c16d0479 0x754274441b8d1a) (w 0x1272210c4eb09ce 0xcac2834425800e 0x138c1538670884f 0xac13084d7012e)) (q (w 0x183a21cc33d09c2 0x16fa21dc51304e6 0x11e41ba443f8012 0x19c34d8419037a) (w 0x41c087810d0056 0xf24148843f00cf 0x92221fc10d067a 0x10fc324810f03b2))))) (q (q (q (q (w 0x7660868045020e 0xa9c21c843b0731 0x6b40bf84e3070a 0x5ac02283c90056) (w 0x76401b8067006e 0xcf41e484d90522 0x5ec0ad41d9821a 0x172c0d6806682b7)) (q (w 0x76414880370016 0x19e086833d0792 0xe41a683f903f9 0x50c0bc41fd821a) (w 0x2bc00581fd00f2 0x2be08681090032 0x94c1ec82290251 0x147c12382330a56))) (q (q (w 0x2bc2e5821d0436 0x1892057c107021a 0x6741f183b30c26 0xf640bd82470196) (w 0x4a41db83048197 0x8a4265819f023e 0x87408481070196 0x132432484d70436)) (q (w 0x32e08685cb0a3e 0x91c01c83f70765 0x137c14880670016 0x139408685cb0196) (w 0x6742fb40cb8212 0x2c01c80790766 0x92412381e50426 0x42427284df00ce)))) (q (q (q (w 0x7f408680cb0032 0x7940ad824880f3 0x6403c800b0abe 0x15da03cc10d0196) (w 0x2c1bc85170176 0x12d4255818703ca 0x2bc01b806709be 0x42408384e500f2)) (q (w 0x14f425d4067821a 0x1e61508351008a 0x5ac333826109b1 0x135c02283b50baa) (w 0x6c1cc84e10c92 0xd3c17a800b0032 0x2ee0158394815f 0x138203cc079015d))) (q (q (w 0x6400d83990176 0x1e41a582f50016 0x137203cc4dd008a 0x1e2057c02b072a) (w 0x144a03cc37f088e 0x1e432f80bb8ab2 0x1e630c802b008a 0x1384022819f0a6d)) (q (w 0x18c26b80190cba 0x106a065c01b00b6 0x32c26c821b043e 0x19740158323064e) (w 0x11405780190036 0x6400d865d09c2 0x32e21a8170815f 0x63406c85ff01b6)))))) (q (q (q (q (q (w 0x47e1308537059a 0x136406d81cf09b5 0xffc288811f020a 0x1141ca411f8056) (w 0x138426e81438056 0x6400d865d02b7 0x25c1ea85fa82e3 0x132422d80db09b6)) (q (w 0x1354002802b00ba 0xc9c2d384df015e 0x5e600d81710646 0x137c0678255099d) (w 0x4641e583bc830f 0x7962038486833b 0x2bc03480410b0a 0x6c32e817102f2))) (q (q (w 0x49c0f241fd8032 0x61c0ce81fd01e2 0x137c26a80cf099e 0x5e405780690646) (w 0x19743338171002e 0x107a067c0190036 0xc9c05784d5008a 0xac00d81710646)) (q (w 0x6dc12e40cf819e 0xf3c1ce806b034e 0xac12a83bf07fa 0x46427c804109c2) (w 0x136409b80cf00fe 0x138400a80450cce 0x19742d3832309aa 0x1a426b80190036)))) (q (q (q (w 0x5c400b8179015e 0xb6413b858a802b 0x153c23183530692 0x144c08f844b0106) (w 0x674125823b097e 0x36c270802b00fe 0x136c06d841f09aa 0x1140348017002a)) (q (w 0x2bc26a800d0742 0xb7c191832709be 0x6c32e81710b4e 0xac0bc84d70032) (w 0x5434a815a802b 0x1a600c801b0cba 0xd12035c02b0941 0x11740e480ab026a))) (q (q (w 0xbd42e783dd09b2 0x13841bf84470016 0x1a4015830f0286 0x1372034c07909aa) (w 0x9c2034c0690c32 0x106203cc30b0536 0x2be23c80838056 0x59c1ec40cf86ee)) (q (w 0x13da08fc21b043a 0x52c3274127800e 0x5a41cf41438c52 0x191424b415b853a) (w 0x62a0a8c1510afe 0xf1a0b8c0450356 0x2141a44179889a 0x144c23980d501fe))))) (q (q (q (q (w 0x9e41958316830f 0x676112820e8317 0x27a0d5c32f06d5 0xb6204fc2e5014a) (w 0x14ea052c5070622 0x52400141e583f2 0x5641cb4147828e 0x6641a341fd82ca)) (q (w 0x5240d782170486 0xf640cc84228427 0x5fc0a481af02c2 0x84e0bf82130c3a) (w 0x158a0b8c39b02e1 0x9cc05d42178056 0x6cc2a880450487 0x7e411883b102ce))) (q (q (w 0x14ec0a4802b0436 0x5c41e340b18162 0x19cc240849b08c2 0x76c3438553036e) (w 0xa8c29d84db0056 0x5242e284d70426 0x5da0b8c4d70426 0x18740d781f90452)) (q (w 0x52405884cb02e2 0x5d2058c4d70a76 0x18740d781bf02ce 0x66c2a341718292) (w 0x5c40b286870266 0x524330837f03ba 0x7cc19041718a76 0x5c40584177871e)))) (q (q (q (w 0xc9c31d40b189ae 0x524015845d0ac6 0xe1431485290736 0x135c30e821f0162) (w 0xe1401b86290016 0x242e241718162 0x2c40a481710806 0x5cc08f400989ae)) (q (w 0xe1429481490012 0x135c29d84d70162 0x47e0bc82d88013 0x154c0d78045036e) (w 0x2741cd82730012 0x135c0a483850a52 0x77429d40098162 0xd4415a409d8266))) (q (q (w 0x5dc0ca84dd07fa 0x65c09e83d107aa 0x6c333853b0aa2 0x6bc060800b037e) (w 0x2c426b81490056 0xe6c33d413d8012 0x90c2a841718056 0x135c01581b702e2)) (q (w 0x4c4333818882e3 0x6bc060813d0016 0x175c03280b102e2 0x187426b81490012) (w 0xac05d413d89ae 0x5942a880bb84e6 0x6cc2a98193038e 0x4f626b8149027a))))))) (q (q (q (q (q (q (w 0x5c602281cf0805 0x2429d83b102e9 0x135c0a481b30aa6 0x240588171000a) (w 0x135c0a4813d008a 0x7040e1809c8163 0x276058800909ae 0x11c00581e90a75)) (q (w 0x24058809d0182 0x1432023c4d70292 0x8da04ec23f01c2 0xac27e40b18542) (w 0x3862be84e48183 0xc7a09ec1c50911 0x12402b417185f6 0xd4c1aa840a8093))) (q (q (w 0x5d61aa837080af 0x5de30085c3048d 0x18041b482f70265 0x178c272417982fe) (w 0x64e21284e48313 0x56c1cf8167018d 0x27e06a809e818f 0x53c0adc58905ad)) (q (w 0xbbc272405580aa 0x65e0ee84e4832b 0x13920cdc1e109c9 0xdfc27241bf83c6) (w 0x71e1e483e88383 0xe120edc52709c9 0xf5427241dd8792 0x78e1e784e483c3)))) (q (q (q (w 0xbea0f4c3c903dd 0xf2417c41ef8792 0x7e617984e483e7 0x1392109c3d309c9) (w 0x7ac27241e783ce 0x87e28a84e483d7 0x1392114c3c90705 0xbac27241cf839e)) (q (w 0x8de2d784e48463 0x1392121c4ff09c9 0xf240ff42538bca 0x7b60f684e483ff) (w 0x139212ec61909c9 0xf5c272427787ce 0xa6e17084e48523 0x139214ec5cf09c9))) (q (q (w 0x174c2724017802e 0xb862b384e48547 0x1392175c66109c9 0xf242df41098212) (w 0xbce1e485e685df 0x1392144c28909c9 0xb6c27242f5875e 0x1e603c84e485b7)) (q (w 0x1392034c06909c9 0xf240934015802a 0x22e1e4808a824f 0x5c2004c3c90011) (w 0x193400541718792 0xbee0ca826885f3 0x76426f82350611 0x4340228107021e))))) (q (q (q (q (w 0x81c124808b05f2 0x2d4094408b8c02 0x4a604680e9063e 0x22e045817f09c5) (w 0x7ac10f81f90251 0x43402f81070116 0x81404d408b85f2 0x23405a830d01d2)) (q (w 0x76426f408d863e 0x23604682448137 0x81c178809b03f1 0x26e103809a816b) (w 0x9a404d81eb0119 0x41c04583a1016a 0x19c26c408b85f2 0x9fa033c5410116))) (q (q (w 0x7dc036408b85e2 0xffc20b81cd0472 0x26e0e8823e811b 0xcea029c0530209) (w 0x17c0d940b584d6 0x12202fc1410386 0xcac34640498a92 0x2b603180ac81d3)) (q (w 0x52432a815103b9 0x5fc056800a8253 0x7740a1800a82a3 0xd1c061415182a2) (w 0x14d40fe804b050a 0x181c0d786030112 0x11740ee817f0bf6 0x4a40ff8151000e)))) (q (q (q (w 0x6b4086404b89ae 0x135c025814102ee 0xb601680a68097 0x3b2053c1270005) (w 0xd6087807f006a 0xd9400bc1ef002d 0x2840ce40c384de 0x49e0ca84dc8143)) (q (w 0x4ca094c15b05b1 0x5fc13b82cf074a 0x7e400541518382 0x13c06c810082b7) (w 0xac2bd83a881b3 0x6f406841778742 0x346153833d099e 0x6561c485ab0799))) (q (q (w 0x54a02dc05b0219 0x2420a9c49706d2 0x45c26a409185da 0x170208bc4cb0992) (w 0x56a0cec27100f2 0x90a0adc31f0b5a 0x148a0d6c28305b6 0x4b20d7c12d04b6)) (q (w 0x43c1f5412d84d6 0x4cc0b48167017a 0x6bc175839b025a 0xa440df808907be) (w 0x7e417a829b01e6 0x56c00580b5064e 0xb141df82370562 0x704118819d04d6)))))) (q (q (q (q (q (w 0x7841924089835a 0x2d62d682830722 0xffa079c02b0389 0xa2c09e412d8056) (w 0xf920adc02b00ae 0x3cc0a741678526 0x144c231812881e7 0xac01d414f8056)) (q (w 0xac09b80a08077 0x67601581a482d3 0x4020d2c02b0351 0xac08241018056) (w 0x6a6015820e820b 0x15720d6c02b0421 0xac22841af8056 0x71601584ae837f))) (q (q (w 0x12020e6c02b0981 0xac07f41d98056 0x786015850481ff 0x1a320f7c02b0c45) (w 0xac22541f78056 0x69e01581a683ff 0xaa2102c02b0569 0xac113420f8056)) (q (w 0x87e01583148423 0x97a036c02b00d9 0xac33d42278056 0x61e01581868463) (w 0x4f2091c02b0245 0xac052413d8056 0x27e015809e814b 0x3a211ac02b084d)))) (q (q (q (w 0xac15c40e98056 0x14e01580528473 0x23212dc02b0ad5 0xac050408d8056) (w 0xae01580d88143 0xaf206cc54f0631 0x19c0254017802e 0x9ae31382d884bf)) (q (w 0x7b213fc1610265 0xdbc01d41ed8382 0xee07d80f90bd2 0x3e613c860f0685) (w 0x16d41fa81810565 0x7960f2861c84f3 0x36e26f80db09b5 0xa2c02bc40100ad))) (q (q (w 0xd0416a82d70022 0x102a008c02b01aa 0xac23880cf0662 0x80a015c343082a) (w 0x25413842038042 0x264180831e850b 0x5405984e28133 0xc9200ac04509be)) (q (w 0xb2c039429185e6 0x584090429380f6 0x1582078c07d01e2 0xfc13881330502) (w 0x43c21541218082 0x14f408c853d0236 0x2fc04a81208503 0x46c0108203018a))))) (q (q (q (q (w 0x14f408782810d32 0x44c01080988243 0x1c08781210222 0x14dc27040998a7a) (w 0x17426b81b7008a 0x86a088c53d0236 0xe5c08884d901e2 0x37c00d80190be2)) (q (w 0x1f400385a70186 0x43c010807500ba 0x46c03f84f90082 0x14f408c853d0132) (w 0x17629e811a8033 0x14f402e80210231 0x6d40b0868680bb 0x87411540998366))) (q (q (w 0x6641fe81c70426 0xa4c04c81610c6a 0x9c4061801d0592 0xdb418f86130646) (w 0x80c06280bf012a 0x17400c8007021e 0x14f408c811b00fe 0x43c05c80ec803b)) (q (w 0x13e416584f100fe 0x14f408c801d0032 0x118c05984de8173 0x1141d984e30686) (w 0x43c09f8293030a 0x7a059c11b000a 0x4cc059806f02b2 0xb2412a82590ba2)))) (q (q (q (w 0x43c05e80930236 0x138200fc11900fe 0x71c0f183910182 0x24c00f83fd07be) (w 0x43c18d80b9017a 0x13c4193807f00ba 0x13e4164850b052e 0x46400e8019066e)) (q (w 0xf7c27a401f8a7a 0x13c4164832707fa 0x1742d38293036e 0xa0c270810f09f2) (w 0x46400e801f064a 0x6600c853d0236 0x70c26b86370a6d 0x2f426c80930266))) (q (q (w 0x1fc08c810f0b32 0x1be27081b70236 0x964037820104fd 0xc9414982830032) (w 0x174087801f0b4e 0x7427c811b00fe 0xa7a00cc53d0232 0x6dc16c83c704e6)) (q (w 0x7603a807d008a 0x118c00e828f0645 0x43c33983430936 0x64005803d09b6) (w 0x46c08c802500fe 0x4641b0836509f2 0xd5a00ec07f069a 0x74047836109f2)))))))) (q (q (q (q (q (q (q (w 0x1fc08c834d06ca 0xbc4116401d8236 0x1760b080c4803f 0x9c4099802500e6) (w 0x24c04a845909f2 0xf401a8039055e 0x43c00f800b06ce 0x46c03f81190032)) (q (w 0x95a00ec53d003a 0x4f4271401f84b2 0x9c416380ec804b 0x43c241835700e2) (w 0xb2c0764035811e 0x23c01a84f909e2 0x46c03f8119021e 0x7414840358a7a))) (q (q (w 0x1fc01e83bc80df 0x36402640718236 0x14c0e540738486 0x55c1048415031a) (w 0xd0c11d823d0462 0xc1ce81f709b2 0xb7c192405389c2 0x1c4125805300e6)) (q (w 0x7406d84db00de 0xd4005802909aa 0x13c419c83270032 0x92014c53d0232) (w 0x60418e4025846e 0x4f407984e309ae 0x46427c802904e6 0x2c26a801d09be)))) (q (q (q (w 0xa600c853d006a 0xb24012801d02e1 0xa3c14382710582 0xd400e84df04e6) (w 0xa419180290032 0x9b413782dc804b 0x19f41384025804a 0xd5a014c08f0ab6)) (q (w 0x16a401440358672 0x46c047810f006a 0xa629e807f0a7a 0x135406d859103fd) (w 0x14f400e84df06a2 0x8c02e807c806b 0xf4012810f003e 0x46c00c80290016))) (q (q (w 0xd41de853d00fe 0x1fc08d800b007a 0xd6014853d0032 0x1fc08780b701d5) (w 0x11405d832480a7 0xef400b805300ea 0x7419b8025021e 0x64014800b007a)) (q (w 0x14f401a811b00fe 0x14e2d4807e802f 0xedc1df848d09c5 0xc64249805305a2) (w 0x46c03f803d09b6 0x9401c805909ae 0xce4138801d09be 0x64014800b066e))))) (q (q (q (q (w 0x7629e80350236 0x7403a8023003d 0x46c005803d002e 0x64087802900fe) (w 0x14f408c80250a7a 0x7612a83bc802f 0x7e049824d01d5 0x9441f0835b0015)) (q (w 0x5c00c810f007e 0x9608d807f0232 0x5a014c247002d 0xa6014807f04aa) (w 0x7bc09b85c109c1 0x43c14b85cd09b2 0x7201ac11b0232 0x25401a8271058e))) (q (q (w 0x1d40db81610586 0x5f401b803309ae 0x4cc011802902d6 0x46400b810f003e) (w 0x76012811b00fe 0x8c028816105f9 0x23c00f80ed0266 0x64087801d0016)) (q (w 0x46c03f8119002e 0x77c048401d804a 0xd5c01182710266 0x2c27c83db011e) (w 0x9400e803d0082 0x43c08c807f0236 0x5e29e80170032 0x118c00b826b019d)))) (q (q (q (w 0x60c01540198686 0x76041847906e6 0x135a00fc02b01fd 0xbdc26b402382e6) (w 0xa60a184d6804b 0x135a019c17909ad 0x35c166403582a2 0x4e42198405009e)) (q (w 0x74410681ad0446 0x187201bc12d0892 0x6c426b403d8132 0x1060558264807f) (w 0x1140a481e50079 0x135c1a184150202 0xccc067403d8246 0xf426c801d00a3))) (q (q (w 0x7626d80db09be 0x137401d83530251 0xa14063403b802e 0x1e40e082eb0b76) (w 0x13c25b831680a7 0xdc41a9814f01f6 0x20c23c832b02ea 0xd0c2358473013e)) (q (w 0x5c26e812d0a22 0x137200ec01d09be 0x115418f4059846a 0xd4426e85b50b5a) (w 0x33c0f08235064e 0xab4029405d803a 0x98a029c1c1029a 0xd0c23180f50c6e)))))) (q (q (q (q (q (w 0x9ec173803680df 0x136405585010c66 0xd0c235806f0012 0x136c00e838706ce) (w 0x5c26e832b00fe 0x18ca01bc05d01ea 0x13640f682df00d6 0x16d4129800b00a6)) (q (w 0x1fc087801d06ce 0x137419580f50232 0xde01b805d002e 0x4e0aa80130c59) (w 0x14e15f841d0b61 0x34c277801304b5 0xf431b826501ae 0xe1c07a82070012))) (q (q (w 0x11c2009c12d0a72 0x102c10a8593009e 0xcc4029803d86ba 0x4c26c80cf06ea) (w 0x77400e833d0c86 0x126c23c84e309b6 0xd0c23184150106 0xb7c1164013806e)) (q (w 0xd0c23580f50c66 0x1022029c01709ba 0x9ec127813b011a 0x6e415282ab04ea) (w 0xb5c12d80f30376 0x1364004863709de 0x5c26e832b00a6 0x4b423185390026)))) (q (q (q (w 0x3d426d84e30686 0x2601b801d070e 0x2411a81270481 0x11c07a8637003a) (w 0x34c13d862c8027 0x14e11c831701ae 0x8fc0c781f50001 0x55402980f707de)) (q (w 0x11ac29c819d034a 0xcac1a1812d082a 0x18dc009801709ba 0x81c004838701ea) (w 0x138c26d804702da 0x97402c4001806e 0xb7c29781c48027 0x5c26e832b0c66))) (q (q (w 0x241a1846b0026 0x600084d9003a 0x11d2004c2df0161 0x4e24d83310666) (w 0xdd4321833108e9 0xee41e1401d819e 0x1761a680da80a7 0x126c23c801d09c1)) (q (w 0x1ae1d080010106 0xd9c0f8800900b9 0x136c06d80cd099e 0xc6424981cd0952) (w 0x135c05384d88013 0x3d431b86430056 0x138c029808308f2 0x13841ce80830936))))) (q (q (q (q (w 0xcc401e84d88057 0xdd432184d7014e 0x136c07a8637019e 0x126c02984790056) (w 0x3fc270839d0106 0x15ec27180090202 0x40358343082a 0x4600883748013)) (q (w 0x382015c1970085 0x15a01ec37506a2 0x7840278643010a 0xdcc113800f009a) (w 0x11cc041847909be 0x1ac26d80db0686 0xf6057803c801f 0x20c067801303c1))) (q (q (w 0x10e19582e28027 0x24021803d09b9 0x11d2004c00f09b6 0x3ec317400f84ce) (w 0x13841a1820f08c6 0x13600b84dd0656 0x6ba004c0090002 0x14e1a18463014a)) (q (w 0xc7c19182e90c3d 0x176195821e80af 0x1ae09a85dd042d 0x1ea02bc4f900ad) (w 0x176401081650346 0x117432c8393075a 0xaec04340218b76 0x71413a827b0c66)))) (q (q (q (w 0xc41a1846b0a02 0x35416b80550652 0x2ac1a182cd08c6 0x3e00781e080ab) (w 0xbc0c6840d0195 0x2a407e82610a6e 0x126c007402f8146 0xc416b400f8106)) (q (w 0x128a018c04f0202 0xd0403683a707be 0xc642498351067e 0x56c216827c809f) (w 0xcc4007840a80db 0x5a2007c051019e 0x135a037c46d0892 0x52c26b407182fe))) (q (q (w 0x1d626884d680e7 0x135a031c06309ad 0x50426b407982fa 0x1f60e184d680f7) (w 0x135a042c61509ad 0x25c26b40878cc6 0x24632084d6811b 0x135a049c49709ad)) (q (w 0x103c26b409582be 0x2662a084d6812f 0x135a051c11509ad 0x18426b40a581ba) (w 0x2a614c84d680c3 0x135a057c65309ad 0x4fc26b40b18c9a 0x2de1d284d68167))))))) (q (q (q (q (q (q (w 0x135a05cc28909ad 0x10bc26b40bb828e 0x2fe32584d6817b 0x135a060c64f09ad) (w 0x2b426b405f80be 0x19e03384d6815b 0x135a061c25f09ad 0x9e426b40c782a6)) (q (w 0x29e05384d68197 0x8ea066c01709b9 0x1aa069c0e701c6 0x334009406b84e6) (w 0x2426a40d781d2 0x62c016862e81b3 0x33411081910b0e 0x126c231846b0786))) (q (q (w 0xe74009823101ae 0x136c27086730686 0x122c21440138742 0x3e1ce81cd001e) (w 0x1352016c193017d 0x19da05fc013006e 0x1cc03180a50be2 0x22c065800b0b5a)) (q (w 0x133c25e84ca80c7 0x137c0678431066a 0x136c05f806300e7 0x196a031c0590026) (w 0x6fc10284cb01a6 0x2fc26d81d1019a 0x62031c063014b 0x74a05fc69b0b66)))) (q (q (q (w 0x2c02285b30506 0x22c1af85b50032 0x10c426f408b82ce 0xcd406740cb899e) (w 0x82c09a808b0996 0x2fc065812d0892 0xd8c02b408b8026 0x2fc065808b080e)) (q (w 0x1354103823509ba 0x136c009803700c6 0x2640054057814a 0x15c044805880c7) (w 0xdc26a853d0026 0x8bc1e640138026 0xde0e684a903a2 0x15ec0f085eb0799))) (q (q (w 0x13b202bc1cd0952 0x20c24d8479003a 0x136c0e88056803b 0x136c06c80730026) (w 0x18a02bc0d90a7a 0x137419383030882 0x11e411a807306ee 0x77400084d50106)) (q (w 0x18e00984db00ae 0xa841d1803709bd 0xa2c1e182d5027a 0x118c041849b051a) (w 0x14f426a40378686 0x15c03180010117 0xd741dc86108003 0xdc17f804f01ca))))) (q (q (q (q (w 0x20c23c837706ea 0x26c0b683190926 0x4c271850d0496 0xde00084db03a2) (w 0x3bc183808f03e5 0x81202bc36703e2 0x132c02b84df009e 0x92c26781d1037e)) (q (w 0x5b404d850d013a 0x426d84e303a2 0x33400b810f0026 0x240454001806e) (w 0x136c12e80728027 0x22c06c80590002 0x1ac0d540018012 0x4b422482250142))) (q (q (w 0x1322004c34308d6 0x1384348800300b6 0x13e00084d8806f 0x426c8047014d) (w 0x42c09284ca80b7 0x33c02285b3066a 0x16406c805b0032 0x11c01680d880b7)) (q (w 0x602d800109b2 0x136c000804309b9 0x20c24d80368003 0xb600080d9009e) (w 0x1a6c0cf85b3004d 0x138c12e84df01a2 0x406c84db0112 0x4c02c805b005a)))) (q (q (q (w 0xc22009c2330003 0x1374005824707f6 0x2a4063804501f2 0x8a41da82a10146) (w 0xbba013c00100e2 0x40388027000e 0x3c270402789c2 0x1a403f8295026a)) (q (w 0x403883a10c06 0xc9c024400f804e 0x47c23f849b0cbe 0x132402281b7078e) (w 0x25c04986470236 0x13841ce80030176 0x4038800f09aa 0xb4c03b8358801f))) (q (q (w 0x133c081864306ea 0x136426a857b02ee 0x4b4288808308f2 0x10f2013c1d90a12) (w 0x740bb80270542 0x7c41d5844e805b 0x95421e852d06ce 0x3c01640378002)) (q (w 0xdc03f402d82d6 0x10dc0b7402d805a 0xfb41e183590322 0xc4028839d06ea) (w 0x13542708027099e 0x1444041849b08f2 0x1fc0ec8461025a 0x180c03f801d0026)))))) (q (q (q (q (q (w 0x9e000800f005a 0x2016c1df0001 0x5ec00040378336 0x12603880008087) (w 0x2027c1db0001 0x914000405b848e 0x1a612a800080c7 0x2035c2490001)) (q (w 0x8c000407183ce 0x1ce03c80008047 0x203bc1eb0001 0x73c000407984a2) (w 0x23e0c480008117 0x2049c0130a65 0x94000408d811a 0x25e3068000804b))) (q (q (w 0x204cc2770001 0xb84000409b8546 0x2861c68000813b 0x2030c0610001) (w 0x14b400040a3815e 0x29e1678000814b 0x75a054c1090001 0x18f400040af8026)) (q (w 0x2fe30080008177 0x205cc0b90001 0x19c00040bd817a 0x30e061800080cf) (w 0x2025c04b0001 0xcc0004035806a 0x4e009802e8003 0x126c1dd818d0789)))) (q (q (q (w 0x172017c0930106 0x137426c84d50156 0x17603e80b28067 0x9e013803d0065) (w 0x9e013804d09a9 0xa019c0910015 0x15ec1e6403d8122 0x734254826905be)) (q (w 0xc002803d0392 0xa740518032800b 0x9c1c0800500e2 0x29403f4005801e) (w 0x9e0de8374801f 0xce041847900d2 0x33c0088183003d 0x144426c84df09aa))) (q (q (w 0x118c0418479025a 0x4600280510686 0x138c270821109bd 0x1240028011019a) (w 0x1a403f80328023 0x46008805b000a 0x8a404684470001 0x44024809d000a)) (q (w 0xc9c0e481948003 0x33c1bd839d0122 0x76428484e90842 0x7e00181cd0952) (w 0x7ec0188187005d 0x118c0968511054e 0x340ec84950686 0xcac03640038006))))) (w 0xc06782a706ea 0xd0c231847900a2 0x7426a801f0106 0x7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,129208052596782),(1,579425459663790471568645537824),(2,126458535329838),(4,1040379898273128473),(7,11946672161),(8,126456052301870),(9,32040334496790677406572567),(10,1504322131906846834),(11,1761313),(12,1761294),(16,4685796233537877437866074065543313),(17,11611234350),(18,11610996782),(19,193528677498912),(20,127008760717358),(21,100617461899378),(22,12148170899),(26,129208119345198),(27,12148170866),(29,846851936420307951315625173010),(31,96768432914478),(32,391843407305375775),(33,15772000427),(35,15503646766),(36,15771983918),(37,8523359626942741372974),(39,98415552807026),(41,47830903545870),(42,3357699264822443761678),(43,66196584677129196416475251),(44,1753120),(45,1540266),(46,92918464438318),(47,1040424433326628910),(48,98966717947950),(49,1540274),(50,86871284777103),(51,14429708334),(52,1548445),(53,1458346),(55,12654930353158818750489),(56,12282388594),(57,11476754478),(58,1044962120431624238),(59,12013690994),(60,12684992669),(61,127004935774254),(62,97318121644078),(63,10604478497),(64,101716906573991),(65,413),(66,1040428282355720238),(67,101716235460654),(68,129208120172658),(69,12282282098),(71,11409711218),(74,128104447197230),(75,1482930),(76,15168086130),(77,12617965682),(78,12282314866),(79,104584702257691367991140371),(80,15772041262),(82,1458333),(83,15772434605),(84,1499250),(86,1040424983082360878),(87,4206091864026900660242),(88,10671415342),(90,1040449723436163186),(91,1040455770146414638),(92,86320656302126),(93,1417386),(94,94018043166766),(95,1482922),(96,1040455769877757998),(97,1040426082593824814),(100,8634058096978891628558),(102,704545),(103,720928),(121,4698005535),(128,1288047087694594062),(130,1288046537603203086),(139,86871620321313),(140,10604445729),(141,10604380193),(142,10470162465),(148,12322834916638464294926),(149,222104838832168),(162,1040424433863508106),(208,134154512908402),(211,468400752680026126),(212,1396146674501730326),(213,1540278906014588953),(214,1396146124410372118),(215,17594266599438),(224,129208120270962),(234,1612351895698726999),(236,424),(238,15705333875),(244,819754100241612915),(252,118211661160562),(254,127006882013353),(280,852016),(282,712736),(297,120960977100914),(302,14698602610),(330,93469629595694),(347,1053953923772194957),(381,1053962723757473906),(393,396364601467945030),(417,428),(478,990895282718867489),(480,1245273),(520,224853953536044),(521,1400676665629884454),(522,3514655),(542,14698496157),(546,3088695),(561,3514703),(564,2941271),(565,3514711),(569,3514715),(601,1053962723757547658),(606,10671595673),(644,3481959),(648,3547423),(670,1302561),(694,1053967122072944819),(705,119311374540934),(730,129207382007947),(739,22415990927),(787,14429134919),(793,12617969311018801094687),(795,10603585551),(803,96768433111086),(815,15436791879),(822,1823983689688825871),(834,7018560508610361091499881717309471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2564807,get4 s2564807 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2564807 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x33427181d509c1 0x140ec85090006 0x4405480010022 0x403380588003) (w 0x2f2000c0010a7a 0x4ca001c0490966 0x9401f829502b2 0xdc04b4005817e)) (q (w 0x58c0ae8646801b 0x7620981ac8023 0x8c05e805d0265 0x132c32f81aa803f) (w 0x401480bc804b 0xbe050802983ba 0xc06080450191 0x294099807b00b2))) (q (q (w 0x1cc0118001012e 0x1354017800703ba 0x252001c00f0142 0x2f41418075002a) (w 0x16423182fb03f2 0x68405080730686 0x25c099806307e6 0x3c00080230006)) (q (w 0x124014400380d6 0x3042e38398800f 0x1c016813300f6 0x118c0ee80230002) (w 0x1e00180490686 0x7c05a811b00b1 0x1c027803700ee 0x1e001800100e6)))) (q (q (q (w 0x4ca007c07d00c9 0x5600380bb017e 0x2140f4800f0529 0x400a812f00f6) (w 0x2ea007c0070006 0x32426a4015800e 0xe42b680450172 0x2140fe801b0016)) (q (w 0x2dc01a8005011e 0xc01b80150266 0x560038001001e 0x45c00d85830189) (w 0x21c008807d03fa 0x1fc03c8133010a 0x1400a810f002e 0x1c007803700b6))) (q (q (w 0x402380010006 0x8c06180b88007 0x8d2002c0030002 0x17c0588005023a) (w 0x137400080230266 0x12a002c00300ce 0xc00280670176 0x18400540078002)) (q (w 0x140568007011e 0x32002c0030002 0x400281310186 0x4c08040018006) (w 0x1a402b4003835e 0xd0c20a8002800b 0x33c31380f28007 0x18dc02984dc800f))))) (q (q (q (q (w 0x1e26a8001000e 0x43c03f80050231 0x1a12002c007002e 0x33401d81290652) (w 0x105431b84df013e 0xd0c239846b08c6 0x1c00280cd0002 0x2e29e800589aa)) (q (w 0x9c06784bd0781 0x4340228018801b 0x2c002823509ba 0x92005c0a9000b) (w 0x3e26584e100de 0x33a008c0050111 0x4e2658335002e 0x13741968009001d))) (q (q (w 0x136426580010026 0x1412e40098016 0x138431b8002801f 0x10426e400389b2) (w 0x4626c80010022 0x441d080030001 0x512001c00b09aa 0xd9c2da802104a6)) (q (w 0x46c00b810f0012 0x140e0800300fe 0x2c02a84de8017 0x29c04c86370266) (w 0x33400280010382 0x197c189400b8006 0xd2c21e82df0542 0x334195801706ce)))) (q (q (q (w 0x6a2008c00300fe 0x412009c3f1088a 0x1244057851101aa 0x12141be838b003a) (w 0x5611082230822 0x1400a81b9034d 0x409b839d0026 0x18ca00ac0ab0656)) (q (w 0xdf4172838b08d2 0x104409584850cda 0x4c1108223000a 0x4e0558001026e) (w 0x5400981b90461 0x137c000832b073a 0xe8400584e10022 0x135426c8003019a))) (q (q (w 0x33431b80548007 0x86401580808017 0x1c404e80430116 0xe0018009000a) (w 0xd9c21e82b70779 0x1fc08d800300d2 0x2c26f4003800e 0x1c26c80010006)) (q (w 0x1a404d400189aa 0x14003807f0002 0xe00780588003 0x20c23c800d0001) (w 0x41c00040038006 0x3021e 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h32 h39 h55 h59 h61 h75 h77 h95 h96 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2564807 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1325 82),Z3317,(R u1 Z9 1)⟩,⟨(R u1 Z417 1),Z1781,Z3763,(R u1 Z417 1)⟩,⟨(R Z748 u47 47),(R u98 Z2145 98),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1065,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1065,Z1065⟩⟩,⟨⟨Z172,(R u60 Z1398 60),Z3462,Z172⟩,⟨Z522,Z1852,Z3831,Z522⟩,⟨Z804,(R (R Z2220 u75 75) u123 123),Z804,Z804⟩,⟨Z1146,Z2700,Z1146,Z1146⟩⟩,⟨⟨Z288,Z1478,Z3559,Z288⟩,⟨(R Z614 u75 75),(R u98 Z1932 98),Z3883,(R Z614 u75 75)⟩,⟨Z950,Z2285,Z950,Z950⟩,⟨Z1211,(R u126 Z2788 126),Z1211,Z1211⟩⟩,⟨⟨Z340,(R u63 Z1571 63),Z3684,Z340⟩,⟨Z674,Z2067,(R (R Z4073 u32 32) u96 96),Z674⟩,⟨(R u82 Z1007 82),Z2362,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1268,(R u60 Z2968 60),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1344,Z3323,(R u65 Z28 65)⟩,⟨(R u65 Z440 65),Z1799,Z3786,(R u65 Z440 65)⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u98 Z2154 98),(R (R (R Z774 u77 77) u95 95) u111 111),(R (R (R Z774 u77 77) u95 95) u111 111)⟩,⟨(R Z1074 u81 81),(R (R Z2615 u55 55) u59 59),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z194,Z1428,Z3489,Z194⟩,⟨Z529,(R u39 Z1867 39),Z3837,Z529⟩,⟨(R (R Z829 u96 96) u112 112),(R u48 Z2224 48),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R Z1155 u55 55),(R (R Z2726 u55 55) u61 61),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R Z1499 u77 77) u95 95) u125 125),Z3579,(R u39 Z309 39)⟩,⟨Z619,(R u98 Z1943 98),(R (R Z3903 u32 32) u96 96),Z619⟩,⟨Z961,(R (R Z2302 u47 47) u61 61),Z961,Z961⟩,⟨Z1235,Z2912,Z1235,Z1235⟩⟩,⟨⟨(R Z350 u103 103),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3721,(R Z350 u103 103)⟩,⟨Z709,Z2091,Z4127,Z709⟩,⟨(R u82 Z1012 82),(R u126 Z2374 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1277,(R (R Z3015 u114 114) u124 124),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1367 u59 59),Z3328,(R u1 Z101 1)⟩,⟨Z489,(R u98 Z1827 98),Z3792,Z489⟩,⟨Z778,Z2179,Z778,Z778⟩,⟨(R u18 Z1089 18),(R (R Z2641 u119 119) u123 123),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1446 u96 96) u124 124),Z3498,(R u1 Z212 1)⟩,⟨Z565,Z1888,Z3861,Z565⟩,⟨(R u82 Z910 82),(R u60 (R u48 Z2235 48) 60),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z317,Z1534,Z3620,Z317⟩,⟨Z628,Z1955,Z3950,Z628⟩,⟨(R Z966 u81 81),Z2329,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1248,Z2947,Z1248,Z1248⟩⟩,⟨⟨Z392,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3735,Z392⟩,⟨(R Z721 u77 77),Z2103,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1048 u17 17),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1286 u81 81),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1390 u75 75) u95 95) u123 123),Z3341,(R u65 Z126 65)⟩,⟨(R Z510 u66 66),(R u98 Z1837 98),Z3823,(R Z510 u66 66)⟩,⟨(R u48 Z784 48),(R (R Z2196 u47 47) u59 59),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1113 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1469 u61 61),Z3540,(R u65 Z233 65)⟩,⟨Z607,Z1905,Z3875,Z607⟩,⟨(R Z940 u17 17),Z2258,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u56 Z1186 56),(R u56 Z2756 56),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z329,(R u126 Z1546 126),Z3641,Z329⟩,⟨Z633,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),(R (R Z4035 u32 32) u96 96),Z633⟩,⟨(R u82 Z997 82),(R u48 Z2342 48),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1262,(R (R Z2960 u123 123) u125 125),Z1262,Z1262⟩⟩,⟨⟨Z403,(R u39 Z1763 39),Z3758,Z403⟩,⟨Z726,(R Z2114 u97 97),Z726,Z726⟩,⟨Z1057,Z2488,Z1057,Z1057⟩,⟨(R u82 Z1316 82),(R u128 (R u126 Z3219 126) 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1328 82),Z3318,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z420 1),Z1792,Z3765,(R u1 Z420 1)⟩,⟨(R Z749 u47 47),(R u98 Z2148 98),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1069,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1069,Z1069⟩⟩,⟨⟨Z184,(R u60 Z1403 60),Z3465,Z184⟩,⟨Z524,(R u39 Z1854 39),Z3832,Z524⟩,⟨Z805,(R (R (R Z2221 u75 75) u111 111) u123 123),Z805,Z805⟩,⟨(R Z1151 u55 55),Z2706,(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1495 u95 95) u125 125),Z3560,(R Z296 u66 66)⟩,⟨(R Z615 u75 75),(R u98 Z1936 98),Z3884,(R Z615 u75 75)⟩,⟨Z952,(R (R Z2297 u47 47) u61 61),Z952,Z952⟩,⟨Z1214,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z1214,Z1214⟩⟩,⟨⟨Z343,(R u63 Z1572 63),Z3686,Z343⟩,⟨Z675,Z2076,(R (R Z4074 u32 32) u96 96),Z675⟩,⟨(R u82 Z1008 82),(R u126 Z2363 126),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1271,(R u60 Z2969 60),Z1271,Z1271⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1363 u59 59),Z3324,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),(R u34 Z1801 34),Z3787,(R u65 Z452 65)⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u98 Z2157 98),(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨Z1076,(R (R Z2616 u55 55) u59 59),Z1076,Z1076⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1442 u96 96) u124 124),Z3493,(R u1 Z205 1)⟩,⟨Z531,(R u39 Z1868 39),Z3854,Z531⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u60 (R u48 Z2229 48) 60),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1161,Z2736,Z1161,Z1161⟩⟩,⟨⟨(R u39 Z310 39),Z1500,Z3591,(R u39 Z310 39)⟩,⟨Z620,(R u98 Z1944 98),(R (R Z3925 u32 32) u96 96),Z620⟩,⟨Z962,(R (R (R Z2325 u77 77) u111 111) u125 125),Z962,Z962⟩,⟨Z1236,(R (R Z2935 u59 59) u61 61),Z1236,Z1236⟩⟩,⟨⟨(R Z351 u103 103),(R u98 Z1735 98),Z3722,(R Z351 u103 103)⟩,⟨(R Z718 u77 77),Z2093,Z4128,(R Z718 u77 77)⟩,⟨Z1023,(R u126 Z2375 126),Z1023,Z1023⟩,⟨Z1280,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1369,Z3335,(R u1 Z102 1)⟩,⟨Z497,(R u98 Z1828 98),Z3803,Z497⟩,⟨Z779,(R (R Z2191 u47 47) u59 59),Z779,Z779⟩,⟨(R u82 Z1103 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1447,Z3500,(R u65 Z226 65)⟩,⟨Z603,Z1898,Z3863,Z603⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u60 (R u48 Z2240 48) 60),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z318 39),(R u126 Z1535 126),Z3632,(R u39 Z318 39)⟩,⟨Z630,(R u39 Z1971 39),Z3955,Z630⟩,⟨(R Z967 u81 81),(R u48 Z2330 48),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1256 u17 17),Z2948,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z400,Z1746,Z3739,Z400⟩,⟨(R Z722 u77 77),Z2106,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1051,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z1051,Z1051⟩,⟨(R u18 Z1290 18),(R u128 (R u126 Z3216 126) 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1392 u75 75) u95 95) u123 123),Z3427,(R u65 Z127 65)⟩,⟨(R Z511 u66 66),(R u98 Z1839 98),Z3826,(R Z511 u66 66)⟩,⟨(R u48 Z786 48),Z2198,(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u82 Z1115 82),Z2647,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1470 u61 61),Z3542,(R u65 Z239 65)⟩,⟨Z610,(R u34 Z1910 34),Z3880,Z610⟩,⟨(R Z941 u17 17),(R (R Z2275 u112 112) u124 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u56 Z1189 56),(R u56 Z2757 56),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z331,(R u63 Z1566 63),Z3642,Z331⟩,⟨Z634,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z4050 u32 32) u96 96),Z634⟩,⟨(R u82 Z998 82),(R u48 Z2344 48),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1264,(R (R Z2961 u123 123) u125 125),Z1264,Z1264⟩⟩,⟨⟨Z404,(R u39 Z1764 39),Z3759,Z404⟩,⟨Z729,(R Z2115 u97 97),Z729,Z729⟩,⟨Z1058,Z2499,Z1058,Z1058⟩,⟨(R u82 Z1319 82),(R u126 Z3223 126),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1331 82),Z3319,(R u65 Z24 65)⟩,⟨(R u1 Z421 1),(R (R Z1794 u97 97) u103 103),Z3774,(R u1 Z421 1)⟩,⟨(R Z750 u47 47),(R u98 Z2151 98),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1070 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z185,(R u60 Z1404 60),Z3467,Z185⟩,⟨Z525,(R u39 Z1855 39),Z3833,Z525⟩,⟨Z808,(R (R (R Z2222 u75 75) u111 111) u123 123),Z808,Z808⟩,⟨(R Z1153 u55 55),(R (R Z2722 u55 55) u61 61),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z300,(R (R (R Z1496 u77 77) u95 95) u125 125),Z3572,Z300⟩,⟨(R Z616 u75 75),(R u98 Z1937 98),Z3885,(R Z616 u75 75)⟩,⟨Z953,(R (R Z2299 u47 47) u61 61),Z953,Z953⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R Z348 u103 103),(R u63 Z1573 63),Z3716,(R Z348 u103 103)⟩,⟨Z681,Z2077,(R (R Z4076 u32 32) u96 96),Z681⟩,⟨(R u82 Z1009 82),Z2364,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1273,(R u126 Z2997 126),Z1273,Z1273⟩⟩⟩,⟨⟨⟨Z88,(R Z1364 u59 59),Z3325,Z88⟩,⟨(R (R Z455 u75 75) u77 77),(R u34 Z1813 34),Z3789,(R (R Z455 u75 75) u77 77)⟩,⟨(R (R (R (R Z776 u75 75) u77 77) u95 95) u111 111),(R u98 Z2158 98),(R (R (R (R Z776 u75 75) u77 77) u95 95) u111 111),(R (R (R (R Z776 u75 75) u77 77) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R Z2619 u55 55) u59 59),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1443 u96 96) u124 124),Z3495,(R u1 Z207 1)⟩,⟨Z532,Z1886,Z3858,Z532⟩,⟨(R u82 Z906 82),(R u48 Z2230 48),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1167,Z2745,Z1167,Z1167⟩⟩,⟨⟨Z314,Z1532,Z3596,Z314⟩,⟨Z621,(R u98 Z1948 98),Z3929,Z621⟩,⟨Z963,(R (R (R Z2326 u77 77) u111 111) u125 125),Z963,Z963⟩,⟨Z1242,(R (R Z2938 u59 59) u61 61),Z1242,Z1242⟩⟩,⟨⟨Z353,(R u98 Z1736 98),Z3724,Z353⟩,⟨(R Z719 u77 77),Z2094,Z4153,(R Z719 u77 77)⟩,⟨Z1038,(R Z2377 u112 112),Z1038,Z1038⟩,⟨(R Z1282 u81 81),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1388 u75 75) u95 95),Z3337,(R u65 Z115 65)⟩,⟨Z498,(R u98 Z1829 98),Z3806,Z498⟩,⟨(R u48 Z781 48),(R (R Z2193 u47 47) u59 59),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1107 82),(R Z2643 u119 119),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1458,Z3524,(R u65 Z227 65)⟩,⟨Z604,(R (R Z1900 u97 97) u103 103),Z3866,Z604⟩,⟨Z917,(R u60 (R u48 Z2242 48) 60),Z917,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z320 39),(R u126 Z1536 126),Z3635,(R u39 Z320 39)⟩,⟨Z631,(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),(R (R Z3966 u32 32) u96 96),Z631⟩,⟨(R u18 Z971 18),(R u48 Z2331 48),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z1259 u17 17),Z2958,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z401,(R u39 Z1751 39),Z3745,Z401⟩,⟨Z724,Z2109,Z724,Z724⟩,⟨Z1052,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z1052,Z1052⟩,⟨(R u18 Z1293 18),(R u128 (R u126 Z3217 126) 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1393 u75 75) u95 95) u123 123),Z3445,(R u65 Z130 65)⟩,⟨Z516,(R u98 Z1841 98),Z3828,Z516⟩,⟨(R u48 Z792 48),(R (R Z2217 u111 111) u123 123),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u82 Z1120 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z275,(R Z1471 u61 61),Z3543,Z275⟩,⟨(R Z612 u75 75),(R u34 Z1911 34),Z3881,(R Z612 u75 75)⟩,⟨Z948,Z2276,Z948,Z948⟩,⟨(R u56 Z1192 56),(R (R Z2778 u50 50) u62 62),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z332,(R u63 Z1568 63),Z3680,Z332⟩,⟨Z639,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z4068 u32 32) u96 96),Z639⟩,⟨(R u82 Z999 82),(R Z2354 u62 62),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1265,(R (R Z2964 u123 123) u125 125),Z1265,Z1265⟩⟩,⟨⟨Z405,(R Z1770 u33 33),Z3760,Z405⟩,⟨Z735,(R u34 Z2122 34),Z735,Z735⟩,⟨Z1063,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1063,Z1063⟩,⟨(R u82 Z1322 82),(R u126 (R Z3228 u125 125) 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z3321,(R u65 Z25 65)⟩,⟨(R u1 Z424 1),(R (R Z1795 u97 97) u103 103),Z3784,(R u1 Z424 1)⟩,⟨(R (R (R (R Z773 u75 75) u77 77) u95 95) u111 111),(R u98 Z2152 98),(R (R (R (R Z773 u75 75) u77 77) u95 95) u111 111),(R (R (R (R Z773 u75 75) u77 77) u95 95) u111 111)⟩,⟨(R Z1072 u81 81),Z2594,(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1423,Z3488,(R Z190 u66 66)⟩,⟨Z528,(R u39 Z1866 39),Z3835,Z528⟩,⟨Z814,Z2223,Z814,Z814⟩,⟨(R Z1154 u55 55),(R (R Z2724 u55 55) u61 61),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨(R u39 Z307 39),(R (R (R Z1497 u77 77) u95 95) u125 125),Z3577,(R u39 Z307 39)⟩,⟨Z617,(R u98 Z1942 98),Z3886,Z617⟩,⟨Z960,(R (R Z2300 u47 47) u61 61),Z960,Z960⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R u34 Z1719 34),Z3719,(R Z349 u103 103)⟩,⟨Z687,Z2080,Z4114,Z687⟩,⟨(R u82 Z1011 82),(R u126 Z2365 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1274,(R u126 Z2998 126),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1366 u59 59),Z3327,(R u1 Z99 1)⟩,⟨Z486,(R u98 Z1826 98),Z3791,Z486⟩,⟨Z777,Z2170,Z777,Z777⟩,⟨(R u18 Z1087 18),Z2623,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1445 u96 96) u124 124),Z3496,(R u1 Z211 1)⟩,⟨Z536,Z1887,Z3860,Z536⟩,⟨(R u82 Z907 82),(R u60 Z2233 60),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z315 39),(R u126 Z1533 126),Z3613,(R u39 Z315 39)⟩,⟨Z622,(R u98 Z1949 98),(R (R Z3946 u32 32) u96 96),Z622⟩,⟨(R Z964 u81 81),(R (R (R Z2328 u77 77) u111 111) u125 125),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1247,Z2946,Z1247,Z1247⟩⟩,⟨⟨Z389,(R u98 Z1739 98),Z3733,Z389⟩,⟨(R Z720 u77 77),Z2102,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1044 u17 17),(R u48 Z2448 48),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1285 u81 81),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1389 u95 95) u123 123),Z3339,(R u65 Z118 65)⟩,⟨(R Z509 u66 66),(R u98 Z1836 98),Z3813,(R Z509 u66 66)⟩,⟨Z782,(R (R Z2195 u47 47) u59 59),Z782,Z782⟩,⟨(R u82 Z1109 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1464,Z3525,(R u65 Z232 65)⟩,⟨Z606,(R (R Z1901 u97 97) u103 103),Z3868,Z606⟩,⟨Z935,Z2253,Z935,Z935⟩,⟨Z1182,Z2753,Z1182,Z1182⟩⟩,⟨⟨Z328,(R u126 Z1545 126),Z3639,Z328⟩,⟨Z632,(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),(R (R Z4019 u32 32) u96 96),Z632⟩,⟨(R u18 Z981 18),(R u48 Z2333 48),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1260 u17 17),(R (R Z2959 u123 123) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z402,(R u39 Z1752 39),Z3756,Z402⟩,⟨Z725,(R Z2112 u97 97),Z725,Z725⟩,⟨Z1053,(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z1053,Z1053⟩,⟨(R u18 Z1306 18),(R u128 (R u126 Z3218 126) 128),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z1394,Z3460,(R Z139 u75 75)⟩,⟨Z519,Z1850,Z3830,Z519⟩,⟨(R u48 Z795 48),(R (R (R Z2219 u75 75) u111 111) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1129,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1129,Z1129⟩⟩,⟨⟨Z287,(R Z1473 u61 61),Z3553,Z287⟩,⟨(R Z613 u75 75),(R u34 Z1922 34),Z3882,(R Z613 u75 75)⟩,⟨Z949,Z2283,Z949,Z949⟩,⟨(R u56 Z1201 56),(R u126 Z2787 126),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z334,(R u63 Z1569 63),Z3683,Z334⟩,⟨Z671,Z2064,(R (R Z4069 u32 32) u96 96),Z671⟩,⟨(R u82 Z1000 82),(R u126 Z2361 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1267,Z2965,Z1267,Z1267⟩⟩,⟨⟨Z406,Z1780,Z3762,Z406⟩,⟨(R Z747 u47 47),(R u34 Z2128 34),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1064,Z2525,Z1064,Z1064⟩,⟨(R u82 Z1323 82),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
