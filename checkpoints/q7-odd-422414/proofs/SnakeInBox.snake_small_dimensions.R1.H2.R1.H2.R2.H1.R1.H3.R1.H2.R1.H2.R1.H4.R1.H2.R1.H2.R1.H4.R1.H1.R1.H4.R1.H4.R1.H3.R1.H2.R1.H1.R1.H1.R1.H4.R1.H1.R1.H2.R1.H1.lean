import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126456051843126) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 1663051) (lf 1974385)) (node (node (lf 25840603750411) (lf 16242221170) (lf 25840603750411) (lf 25840603750411)) (lf 4058562945234340462606) (lf 132505178546321) (lf 1121530463204868280)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 136903762043081) (lf 3342667)) (node (lf 88521357615255) (lf 12685107373) (lf 126459139874978) (lf 133051376877596))) (node (node (node (lf 13355786375) (lf 13825065027) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 15906480331) (lf 1990771)) (node (lf 113810124955783) (lf 3288702993) (lf 1744981) (lf 134156258083004)) (node (lf 7896026202252887867526) (lf 828762948696850582) (lf 4501428942933745877018) (lf 83572547584016)) (node (lf 2214846489) (lf 576494840922374176) (lf 495453140528414758) (lf 133051511095326))) (node (node (node (lf 756688309946753158) (lf 131955220676686) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831894059) (lf 114912858267791) (lf 16443662517)) (node (lf 7674638256168252833928) (lf 1466419) (lf 16443416725) (lf 1056881)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 14832803997) (lf 136349106503696)) (node (lf 123705863954589) (lf 56630687948871) (lf 136905372803273) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 868442) (lf 86321394720907) (lf 86321394720907)) (lf 11879686315) (lf 62128917192721) (lf 2039929)) (node (lf 117108257235091) (lf 8929061901273685835922) (lf 66526426882133) (lf 3211559)) (node (lf 837755303000948874) (lf 102816351084699) (lf 4722803383716721393696) (lf 133051108442136)) (node (lf 1400995) (lf 1646665) (lf 13429734148748914294828) (lf 123156980039726)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 58829979607051) (lf 4722875450107926216784)) (node (node (lf 96216999387275) (lf 131956831289446) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 8855378520966094717072) (lf 8255266907)) (node (lf 118207768879251) (lf 279253966913945638) (lf 123709622493337) (lf 3318163)) (node (lf 720663361889681550) (lf 851282596235411612) (lf 860261) (lf 100066161770526))) (node (node (node (lf 11208417415) (lf 827459) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 15906611405) (lf 549502933931933746)) (node (lf 7600770206283894702214) (lf 7583703057) (lf 5704933397) (lf 1056831)) (node (lf 48932092911641) (lf 3825655833) (lf 53332555817045) (lf 95667175669776)) (node (lf 18143888220177) (lf 680003) (lf 15638257831) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 123159664394326) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 114363102478478) (lf 9150688575524852891828)) (node (lf 10403094675) (lf 63225878470707) (lf 48934106587159) (lf 3285391)) (node (lf 50029859676187) (lf 1116994424628641944) (lf 6510338135) (lf 95667712540696)) (node (lf 88521223381137) (lf 118211393167559) (lf 9150666052579048063144) (lf 16107044899))) (node (node (node (lf 774704907479523466) (lf 15369764960) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685025453) (lf 114912858316945) (lf 576527280542384216)) (node (lf 117108525703317) (lf 7852171315) (lf 66526426882121) (lf 3277107)) (node (lf 121506572230805) (lf 103366643761306) (lf 123709890961617) (lf 95667980976156)) (node (lf 1384611) (lf 7047159881) (lf 1080994217999302828) (lf 11677810734)))) (node (node (node (node (lf 1335443) (lf 12482986042) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 13691871370) (lf 132507057856689)) (node (node (lf 113809185431687) (lf 16241279082) (lf 113809185431687) (lf 113809185431687)) (lf 96768768655502) (lf 63228026216531) (lf 16443613373)) (node (lf 100615582834823) (lf 101717107957927) (lf 136904298930329) (lf 3178861)) (node (lf 87971601760398) (lf 516127) (lf 1908965) (lf 117658348077086))) (node (node (node (lf 1122313) (lf 16241279043) (lf 1122313) (lf 1122313)) (lf 12416524425) (lf 1695823) (lf 16309313715)) (node (lf 114908697059465) (lf 132503030849705) (lf 14832804051) (lf 909407)) (node (lf 101715631349911) (lf 8120639541) (lf 51133398229021) (lf 117657408552976)) (node (lf 53328528777233) (lf 1745097) (lf 1908841) (lf 13825761358))) (node (node (node (lf 13624254603) (lf 14362165334) (lf 13624254603) (lf 13624254603)) (lf 837765199746654370) (lf 44535523155985) (lf 2039991)) (node (lf 14161207443) (lf 102816485367955) (lf 423386199232135190) (lf 3326217)) (node (lf 87421711769747) (lf 67624059232307) (lf 6376087631) (lf 113259898847256)) (node (lf 725166411895472272) (lf 127007083520135) (lf 61030076801099) (lf 16643981347))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 132506252353743) (lf 16712114409)) (node (lf 954862087519273109) (lf 12685058227) (lf 66526963769369) (lf 3195205)) (node (lf 121506572181645) (lf 4094124077) (lf 123709823844560) (lf 113260167282716)) (node (lf 1482921) (lf 13490512009) (lf 7584210991) (lf 102266795671606)))) (node (node (node (node (lf 4765048839) (lf 12483117114) (lf 4765048839) (lf 4765048839)) (lf 8486322024707362447522) (lf 5167996941) (lf 132506990739632)) (node (node (lf 96217938911371) (lf 136355683172466) (lf 96217938911371) (lf 96217938911371)) (lf 3288719401) (lf 118211795902611) (lf 16376496316)) (node (lf 118208171532435) (lf 100617327796375) (lf 9150562459341049888920) (lf 3309941)) (node (lf 18144022470673) (lf 279256166004293664) (lf 57731273252903) (lf 15369224222))) (node (node (node (lf 110511187370119) (lf 123159127523406) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 4058707078566841499662) (lf 13724904574675183108148)) (node (lf 7674566190327676371080) (lf 797232803100295312) (lf 16443449557) (lf 8658034801)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 123709890928797) (lf 126453501706256)) (node (lf 6509830169) (lf 1876181) (lf 108807751488355205353373736) (lf 1335386))) (node (node (node (lf 11476885643) (lf 15033172058) (lf 11476885643) (lf 11476885643)) (lf 1417261) (lf 62127843434513) (lf 1892567)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 14430036119) (lf 3195173)) (node (lf 102814874558603) (lf 4501284809600976371738) (lf 6375989279) (lf 15369175064)) (node (lf 352291) (lf 963883583378350214) (lf 4501501009324950503466) (lf 11677491246))) (node (node (node (lf 43431850270727) (lf 1876074) (lf 43431850270727) (lf 43431850270727)) (lf 61026184060967) (lf 123709085556881) (lf 16712016057)) (node (lf 47830836387863) (lf 16443187381) (lf 119311441764505) (lf 3162439)) (node (lf 8117414157133615939724) (lf 11658617006051033448476) (lf 1013430876934635680) (lf 15369207836)) (node (lf 1876149) (lf 15638143177) (lf 7449927759) (lf 12214550582))))) (node (node (node (node (node (lf 548875) (lf 12214681654) (lf 548875) (lf 548875)) (lf 56628540153895) (lf 50033081294923) (lf 62129856913457)) (node (node (lf 25840603750407) (lf 16643981413) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510375) (lf 132506252353681) (lf 8255332459)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 119311441666201) (lf 3211601)) (node (lf 88521357615247) (lf 12685107357) (lf 1089997568963535010) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 14832771277) (lf 67627817787443)) (node (lf 113811198697607) (lf 7583703085) (lf 5973385299) (lf 1056891)) (node (lf 7896026205551422750854) (lf 1515577) (lf 4501428942933745811482) (lf 85771570872336)) (node (lf 2214846481) (lf 576493741410746400) (lf 495453140528185382) (lf 136350046027806))) (node (node (node (lf 900812294115631238) (lf 133054732320846) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831861259) (lf 113813078204559) (lf 16712114389)) (node (lf 1204243) (lf 32439284441139) (lf 9003002018649834406036) (lf 1056865)) (node (lf 7969822190145161560200) (lf 833265998702641304) (lf 14832738461) (lf 85772107743256)) (node (lf 88521357598865) (lf 56630151012359) (lf 136905372803241) (lf 15436374118))) (node (node (node (lf 112709673787531) (lf 16107044954) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 101553901283135817486237712) (lf 66528306077785)) (node (lf 99516339626131) (lf 1482805) (lf 53332287348809) (lf 3162411)) (node (lf 837756402512576650) (lf 846779546229620890) (lf 4722803383716721328160) (lf 136349643374616)) (node (lf 1466531) (lf 5436416071) (lf 16175177933) (lf 11677769774)))) (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 99740291179273090748661770) (lf 4722875450107926020144)) (node (node (lf 113809185431691) (lf 133056342933606) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 1728595) (lf 8255266875)) (node (lf 87421443301511) (lf 279253966913945622) (lf 136903762026649) (lf 3162467)) (node (lf 720663361889681550) (lf 516155) (lf 893029) (lf 102265185058846))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 14832738445) (lf 549502933931802674)) (node (lf 7600842263877932630150) (lf 97318524526737) (lf 6241853525) (lf 1007727)) (node (lf 3246879176145877778452) (lf 8120639543) (lf 53332555817037) (lf 100065222246416)) (node (lf 2214830105) (lf 811075) (lf 128108608413863) (lf 12215148598))) (node (node (node (lf 9597722763) (lf 14362124374) (lf 9597722763) (lf 9597722763)) (lf 96218878664843) (lf 114363102445710) (lf 2040051)) (node (lf 12013707411) (lf 63225878437907) (lf 423386749323591750) (lf 3293443)) (node (lf 50031738724379) (lf 1116994424494424216) (lf 6510338127) (lf 100065759117336)) (node (lf 123705863938201) (lf 127007486189767) (lf 8855486620552901755048) (lf 16107462768))) (node (node (node (lf 918820095555379338) (lf 126458870415456) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686285) (lf 123709085573321) (lf 576527280542384184)) (node (lf 810733705035423890) (lf 7852204085) (lf 66526426882073) (lf 3277117)) (node (lf 103914386186381) (lf 102816283967642) (lf 123709890961569) (lf 100066027552796)) (node (lf 1417379) (lf 14027399367) (lf 7584211051) (lf 131953073193006)))) (node (node (node (node (lf 89070240874630) (lf 123157785346106) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 1679437) (lf 132507057660081)) (node (node (lf 96217938927759) (lf 16643981418) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 50033618214931) (lf 16443482301)) (node (lf 118207768879239) (lf 12416639155) (lf 136903761928345) (lf 3285391)) (node (lf 87421510402190) (lf 4228341815) (lf 1941733) (lf 10603937822))) (node (node (node (lf 40133852274697) (lf 16643981379) (lf 40133852274697) (lf 40133852274697)) (lf 15637881001) (lf 61028331806791) (lf 1099011914909499570)) (node (lf 97317584773263) (lf 132503030849681) (lf 16443416787) (lf 909375)) (node (lf 119307817394327) (lf 8120639513) (lf 53332555767837) (lf 9664413712)) (node (lf 6509830173) (lf 1876169) (lf 66528037642343) (lf 14362001443))) (node (node (node (lf 10403045515) (lf 131955757547606) (lf 10403045515) (lf 10403045515)) (lf 783720904639398026) (lf 53331750412361) (lf 1990887)) (node (lf 12013756563) (lf 133603213615283) (lf 14564384967) (lf 3178773)) (node (lf 87421711769739) (lf 4501284810151336230954) (lf 6376087583) (lf 117657945423896)) (node (lf 1008894837821505680) (lf 127008023109831) (lf 61030076604459) (lf 16644333688))) (node (node (node (lf 25839664226315) (lf 136354475212896) (lf 25839664226315) (lf 25839664226315)) (lf 15906218125) (lf 123709085573265) (lf 16712114393)) (node (lf 1237015) (lf 16443154611) (lf 103972048106303450790821912) (lf 3260741)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 123709823844512) (lf 117658213859356)) (node (lf 1876137) (lf 14564335817) (lf 7449960551) (lf 12214362166)))) (node (node (node (node (lf 9597689991) (lf 131953878499386) (lf 9597689991) (lf 9597689991)) (lf 8486322021408760414342) (lf 6241787981) (lf 132506990543024)) (node (lf 113810124955787) (lf 3288719377) (lf 133055269994707) (lf 16376365244)) (node (lf 100615985488007) (lf 12282388647) (lf 9150593986187843141784) (lf 3342709)) (node (lf 2214846493) (lf 576494841190875184) (lf 61029808365639) (lf 126454441230366))) (node (node (node (lf 92919001391241) (lf 15369617486) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 4058707078566841466894) (lf 13724918087123332661300)) (node (lf 7674638247921714299016) (lf 1080961229026328720) (lf 14564368533) (lf 8658034785)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 15101305037) (lf 9664544784)) (node (lf 6509830161) (lf 125358554317000) (lf 136905372803303) (lf 15033172003))) (node (node (node (lf 13624369291) (lf 827482) (lf 13624369291) (lf 13624369291)) (lf 3288703019) (lf 62128917192781) (lf 1892535)) (node (lf 1220629) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3260709)) (node (lf 102815008776339) (lf 103916399648939) (lf 1843297) (lf 126454038577176)) (node (lf 417827) (lf 1035941177416278150) (lf 4501501008774590709802) (lf 113261375242286))) (node (node (node (lf 25840603766799) (lf 16107044965) (lf 25840603766799) (lf 25840603766799)) (lf 4058562945784431853606) (lf 132505178579089) (lf 136905641238745)) (node (lf 47832447000599) (lf 12685058197) (lf 123709622509769) (lf 3211591)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1859683) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 14564270217) (lf 7449927727) (lf 123157516910646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 58829979639883) (lf 62129856716849)) (node (node (lf 43433863667727) (lf 16644874360) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510351) (lf 8855446076609906966728) (lf 8255332443)) (node (lf 87421443301523) (lf 31339772796967) (lf 136903762043033) (lf 3162451)) (node (lf 88521357582479) (lf 12685058205) (lf 133056209641634) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 737347) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 15906513101) (lf 64329148424243)) (node (lf 113811198828687) (lf 3288670225) (lf 6241820755) (lf 1056879)) (node (lf 1253401) (lf 3825655861) (lf 4501428942383386017818) (lf 86871082516496)) (node (lf 53328528793617) (lf 581699) (lf 495452590436827174) (lf 11677319203))) (node (node (node (lf 900812294652502150) (lf 136353267253326) (lf 900812294652502150) (lf 900812294652502150)) (lf 90067113590792198824411146) (lf 114363102478534) (lf 16712114357)) (node (lf 5570453523) (lf 63225610018867) (lf 1761367) (lf 3162371)) (node (lf 1269787) (lf 1116994424628740264) (lf 1008927826794610844) (lf 86871619387416)) (node (lf 123705863954585) (lf 98530627489893313900199942) (lf 132506789159081) (lf 868387))) (node (node (node (lf 95118293082253) (lf 16241279066) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 123709085573325) (lf 66528306077753)) (node (lf 117110136283283) (lf 4094074931) (lf 66526963769431) (lf 3309867)) (node (lf 1286173) (lf 103366643826858) (lf 4722803383716452892704) (lf 86871887822876)) (node (lf 1859747) (lf 5973286983) (lf 16175177901) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 113813212455051) (lf 4722875450107657584688)) (node (node (lf 87420906365063) (lf 136354877866086) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688294) (lf 50033618231379) (lf 8255135803)) (node (lf 100615985504407) (lf 279253966913847318) (lf 136904298930377) (lf 3211625)) (node (lf 87971601793174) (lf 516151) (lf 958565) (lf 10603749406))) (node (node (node (lf 13356032135) (lf 868419) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 15906480269) (lf 549502383035138098)) (node (lf 2951695233922430500872) (lf 132503030849709) (lf 7852466261) (lf 1007711)) (node (lf 3246879176145877778440) (lf 66524279136281) (lf 53332555816989) (lf 102264245534736)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 15503777959) (lf 12483584058))) (node (node (node (lf 10403029131) (lf 15369683030) (lf 10403029131) (lf 10403029131)) (lf 102815948431499) (lf 113813011087502) (lf 2040039)) (node (lf 10403111059) (lf 92487031319405306755432466) (lf 423386749323591702) (lf 3326211)) (node (lf 50029859659787) (lf 1531963) (lf 6510338079) (lf 102264782405656)) (node (lf 123705863938193) (lf 113812943986823) (lf 9150634525732254580904) (lf 16241279011))) (node (node (node (lf 918828891648401546) (lf 15033253984) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 132505178595529) (lf 576527280542253112)) (node (lf 954862087250813074) (lf 7852236853) (lf 66526963769429) (lf 3350935)) (node (lf 121508719730843) (lf 1548349) (lf 123709890896033) (lf 102265050841116)) (node (lf 1482915) (lf 14564270279) (lf 7584211047) (lf 133052584837166)))) (node (node (node (node (lf 4764803079) (lf 15369453626) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 5436448843) (lf 132506789224625)) (node (node (lf 113810124972175) (lf 133057014022256) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 63228026183699) (lf 15906611389)) (node (lf 118209782161559) (lf 101717107859607) (lf 9150593986187843240136) (lf 3309935)) (node (lf 1318945) (lf 4228309039) (lf 2007269) (lf 123155906297886))) (node (node (node (lf 9740205152083657170950) (lf 117661569302606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749897) (lf 61028197556295) (lf 2007157)) (node (lf 114910844690577) (lf 132503030833297) (lf 14295916693) (lf 778303)) (node (lf 101715631349897) (lf 101717107974297) (lf 53332555702301) (lf 123154966773776)) (node (lf 2214797329) (lf 1745101) (lf 66527500754985) (lf 14362632278))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 837764100167843978) (lf 62128917192783) (lf 1990871)) (node (lf 14161240211) (lf 102816619585683) (lf 119311441649815) (lf 3162391)) (node (lf 102815008792731) (lf 4501284810151336230938) (lf 6376054863) (lf 10201284632)) (node (lf 1008894837687255184) (lf 118211393151111) (lf 4501501009324950700106) (lf 100067235512366))) (node (node (node (lf 43431850270731) (lf 15436914790) (lf 43431850270731) (lf 43431850270731)) (lf 8707709976289488486540) (lf 132505178595473) (lf 16712114361)) (node (lf 47830433718291) (lf 12685090997) (lf 123709622509781) (lf 3293509)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 123709823778976) (lf 10469720092)) (node (lf 1482925) (lf 15638077641) (lf 7449960527) (lf 113261912113206)))) (node (node (node (node (lf 10134560903) (lf 133053390143546) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 14027432139) (lf 132506722107568)) (node (lf 113811198697611) (lf 7583703087) (lf 117661972979858) (lf 15839494332)) (node (lf 118208171532423) (lf 12282388631) (lf 4501428942933745877066) (lf 3187075)) (node (lf 53328528793629) (lf 576494841190875168) (lf 61029808136231) (lf 10604068894))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 4058707078016750108686) (lf 16712114419)) (node (lf 7674638256168252850316) (lf 1080961229026295952) (lf 16443482325) (lf 1056889)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 123709890863261) (lf 131951059927056)) (node (lf 88521357631641) (lf 1630279) (lf 132506789404873) (lf 15033720928))) (node (node (node (lf 13624500363) (lf 1876058) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 53331750395921) (lf 1761463)) (node (lf 10182981059645553156114) (lf 8929061901273753084066) (lf 1777753) (lf 3309861)) (node (lf 102815008776331) (lf 103916399648923) (lf 53332555800609) (lf 10201415704)) (node (lf 811043) (lf 1035945575462789254) (lf 1941613) (lf 117659421818926))) (node (node (node (lf 43432789811215) (lf 16108003440) (lf 43432789811215) (lf 43432789811215)) (lf 4058562945784431853582) (lf 132506252353737) (lf 136905641238713)) (node (lf 47830836371475) (lf 16443220149) (lf 136904298930391) (lf 3293511)) (node (lf 8117414157133615890572) (lf 12685107381) (lf 63229100089443) (lf 10469851164)) (node (lf 1368103) (lf 15638012041) (lf 7449731119) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 50033081278475) (lf 62129722695761)) (node (node (lf 87420906365067) (lf 15435907174) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 8265082710607389065360) (lf 8255332411)) (node (lf 100615582834835) (lf 2287648496959042666518) (lf 136904298930389) (lf 3293529)) (node (lf 87421577519247) (lf 12684992669) (lf 827491) (lf 95668115193886))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 14027432077) (lf 549502933931933778)) (node (lf 6420178585566483398790) (lf 7583703081) (lf 7852433491) (lf 1056863)) (node (lf 48930482233367) (lf 3825655849) (lf 1810525) (lf 10939924496)) (node (lf 6509830175) (lf 614467) (lf 15638257863) (lf 11678277678))) (node (node (node (lf 1138699) (lf 14362034262) (lf 1138699) (lf 1138699)) (lf 90068884478223274941366282) (lf 936862535504150670) (lf 16443416757)) (node (lf 10134659219) (lf 32439284424723) (lf 48934106587207) (lf 3187075)) (node (lf 32437673631771) (lf 1116994424628740248) (lf 6510338139) (lf 10939990040)) (node (lf 123705863954577) (lf 98531217785703672605851654) (lf 136904835670185) (lf 1335402))) (node (node (node (lf 112710479126669) (lf 16643981402) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 132505178595533) (lf 66527500640313)) (node (lf 99516339658901) (lf 3557187605) (lf 53332287348761) (lf 3162419)) (node (lf 86322065875085) (lf 103366643826842) (lf 4722803382616941264928) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 15906480301) (lf 126455514972206)))) (node (node (node (node (lf 1335435) (lf 117660227125306) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 13826097355) (lf 132507057856721)) (node (node (lf 96216999387271) (lf 16107044970) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 63228026200147) (lf 16443613405)) (node (lf 118208171548823) (lf 279253416822489110) (lf 123709622395033) (lf 3309929)) (node (lf 87971601793166) (lf 516143) (lf 1876195) (lf 113260301500446))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 8707854109071898132620) (lf 16443662515)) (node (lf 114908697059469) (lf 97318524493969) (lf 14564368595) (lf 1007679)) (node (lf 119307280507029) (lf 3825639449) (lf 51133398294557) (lf 113259361976336)) (node (lf 2214830097) (lf 1679561) (lf 1044962122311188646) (lf 1335363))) (node (node (node (lf 11476770955) (lf 126458199326806) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 1712209) (lf 2040023)) (node (lf 12013723795) (lf 102816619602099) (lf 423386749323493398) (lf 3350935)) (node (lf 50031738740763) (lf 33539064487979) (lf 6376087639) (lf 10201096216)) (node (lf 123705863905425) (lf 118210990497927) (lf 9150666052578913616040) (lf 16241680498))) (node (node (node (lf 918828892453707914) (lf 131956428636256) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992653) (lf 114912858284177) (lf 576527279736946744)) (node (lf 954862087519248530) (lf 12416622771) (lf 66526963769417) (lf 3178821)) (node (lf 121508719763613) (lf 4094124085) (lf 123709622460577) (lf 10469531676)) (node (lf 1417385) (lf 15638012103) (lf 7584211023) (lf 136351119769646)))) (node (node (node (node (lf 4764917767) (lf 126456320278586) (lf 4764917767) (lf 4764917767)) (lf 6715398561535624495238) (lf 6241755211) (lf 132506990739664)) (node (node (lf 113811198713999) (lf 136355548954736) (lf 113811198713999) (lf 113811198713999)) (lf 3288719405) (lf 102158438020455122562727954) (lf 16376496348)) (node (lf 100615985488019) (lf 12416639143) (lf 9150593986187843240088) (lf 3277173)) (node (lf 18144022470681) (lf 4228309023) (lf 1892455) (lf 10604027934))) (node (node (node (lf 84122371432583) (lf 13825163342) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 4058707078566841499718) (lf 66528306159669)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 14832836821) (lf 576527829895462974)) (node (lf 119309428072601) (lf 136901614297269) (lf 15101305045) (lf 15369109520)) (node (lf 53328528744465) (lf 1876173) (lf 108807456308923179341512744) (lf 737315))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 837765199679471754) (lf 53331750412305) (lf 1990839)) (node (lf 14161436819) (lf 133603213631667) (lf 14564384919) (lf 3178789)) (node (lf 102814874558611) (lf 4501284810151336165402) (lf 6376054815) (lf 123155503644696)) (node (lf 319523) (lf 127007486173319) (lf 4501501009324950700074) (lf 102266258800686))) (node (node (node (lf 25839664226311) (lf 868453) (lf 25839664226311) (lf 25839664226311)) (lf 1433647) (lf 132506252353741) (lf 16712016089)) (node (lf 30238650343447) (lf 12416622741) (lf 136903762043093) (lf 3342661)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 123709555343520) (lf 123155772080156)) (node (lf 1876141) (lf 14027399305) (lf 7449960495) (lf 117659958689846)))) (node (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 14832738507) (lf 1085497268139327664)) (node (lf 96217938911367) (lf 62125695688721) (lf 133055135768722) (lf 134156258083004)) (node (lf 118209782210711) (lf 12282290327) (lf 3468402267056396386330) (lf 3219847)) (node (lf 18144022437905) (lf 576494841190809632) (lf 495453140528414790) (lf 131951999451166))) (node (node (node (lf 110512261243017) (lf 13825294414) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 114912858300559) (lf 16443662549)) (node (lf 7674638256168252850312) (lf 1080961228892078224) (lf 14832803989) (lf 8657969249)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 15101304989) (lf 133050571571216)) (node (lf 88521357631633) (lf 56630687899719) (lf 132506789404841) (lf 1876131))) (node (node (node (lf 7453250302387237781643) (lf 15435874394) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 53331750363153) (lf 1117025763931635894)) (node (lf 86321931657363) (lf 8929043885775664726162) (lf 53332287348821) (lf 3326245)) (node (lf 711654513434574986) (lf 103916399583387) (lf 4722803383716721393744) (lf 131951596797976)) (node (lf 1368227) (lf 1035945575865442438) (lf 59930564993069) (lf 11677679662))) (node (node (node (lf 43433863553039) (lf 16241279077) (lf 43433863553039) (lf 43433863553039)) (lf 4058562945784431820814) (lf 123709085524113) (lf 136905641107641)) (node (lf 47830836371463) (lf 16443154581) (lf 123709622509721) (lf 3342663)) (node (lf 1302559) (lf 103916399599773) (lf 106993846205060452603936802) (lf 131951865233436)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 110620845065368920025317422) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226e154829d0e51 0x22762f685ef1079 0x227e0eb81dd0b41 0x1122450c3f30775) (w 0xfac22448a3889e 0x226c30648a5889a 0x22242f887e6914f 0x17b42fd87ea9153)) (q (w 0xa6c1d048a99152 0x22b610285a49157 0x22be43585b310e5 0x223443584f10eb5) (w 0x22ce15483a09163 0xeea45ac14f1025 0x16cc3f348b78a06 0xe3c1c687d49173))) (q (q (w 0x22f619983a09177 0x69c45fc54d0ac9 0x230e34686b69183 0xc22462c5ed0d6d) (w 0x1682463c38d0656 0x107445048c983fa 0xeea466c44b1197 0xeea234c46908de)) (q (w 0xef4265446f881a 0x23462278564919f 0xe82469c2d706c9 0x14b43bf48d5853a) (w 0xdcc3bf48d790c6 0x236e1de844a91b3 0x204246ec10b0321 0x1fc246fc6890d16)))) (q (q (q (w 0x2222470c38b071a 0x211a471c5eb0be6 0x2162472c5470a92 0x239e47288490a9e) (w 0x229a466c8cd0899 0x15343c948a78b66 0x154c3ca48e98a8e 0x9f2474c8e910b2)) (q (w 0x68c39a48eb8482 0xe2c3eb48ed834e 0x13942b248ef871e 0x14b40de877291e3) (w 0x139427888470ea6 0x23ce0ca85650ac6 0x23d60f182d90025 0x1b9a47bc1c70321))) (q (q (w 0x47c0c946e78e3a 0x23ee2d9866e91f3 0xfac1ed84670775 0x98c133869891fb) (w 0x2406238861691ff 0x15da481c391073d 0x11c42bb49058a1e 0x24260878190920f)) (q (w 0x1f74485c10f0319 0x43c3fb490d8f0e 0x63a487c18d021a 0x1ed40094911814a) (w 0x4ea48ac0991227 0x1fd248bc4ff021e 0x4a48cc7d5014a 0x246e3ea87ab0132))))) (q (q (q (q (w 0x15da48ec38b073d 0x1b0c3ca491f88fa 0x248e2a685629243 0x1e2a492c54f0f25) (w 0x1b0c40943938726 0x24a63618858924f 0x564495c7b90025 0x239a496c81102ae)) (q (w 0x1ef4009490b9216 0x24c63d68012925f 0x1bda499c15102a6 0x24d636f83ad0d9e) (w 0x14ec29b846b0775 0x24e62b98577126f 0x15d249dc3d30889 0x14241dd853b08ca))) (q (q (w 0xeea49ec9390a1e 0x250629d893f8a6e 0x20da45bc4f9116d 0x211a4a1c7df014a) (w 0x20d24a2c5510aaa 0x153c2a8884d127a 0x24ac04d8836928f 0x245e0e289169293)) (q (w 0x252e497809b1071 0x253641c80a50fc1 0x20d24a7c4650775 0x1e424a8c78f0aae) (w 0x25464a885590aaa 0x254e3fb854f0ff1 0x2556426854f10b9 0x21723dfc7bf0025)))) (q (q (q (w 0x1a5a4abc8690a8e 0x48a4acc5930b2a 0x1eac009495b819a 0x257e125828e92bb) (w 0x1fdc4b0c32b10ad 0x1fdc272880892c7 0xcac43949658ff6 0x64a4b4c7fb12cf)) (q (w 0x26c0c7496b814a 0xa3a4b7c15d12db 0x1b243744971814a 0x7ea364c6db059a) (w 0xeb23dac84d0f6a 0x165434c49738dde 0xc7c14949758b26 0x79c36786de92ef))) (q (q (w 0x1b7e1c687888d9f 0x6324bcc099031d 0x25f60ad897b820a 0x1eae3f887ab0026) (w 0x25fe04d80990fb5 0x26060ae815b1255 0x5744c1c0990325 0xe3c1c68918930b)) (q (w 0x5740ad8012930f 0x262e1c687fa9313 0x25024c6c5490ac5 0x1e643cf898f88fa) (w 0x264e35e87a29323 0x215a4cac4910a41 0x263c40249978d7a 0x1aec3d149998ffe)))))) (q (q (q (q (q (w 0x1af4439499b8f2a 0x10ec3ed499d8d86 0x1e1c2ab87dc933f 0x111420f83ba9343) (w 0x1a3443049a38aea 0x1e4246fc8df1032 0x154c4234925924a 0x1e72492c9250aae)) (q (w 0xa4a4d2c79f0bd6 0x17e43c749a78426 0x124442f49a98f36 0x17d43ce49ab9116) (w 0xdcc3bd49ad8f1e 0xdcc40e49af902e 0x93c14949b18f02 0xe441c787869367))) (q (q (w 0x1e8c2a98866936b 0x26e61c883a0936f 0x3ba4ddc7a70025 0x26f606484bf02d2) (w 0x26fe41a85f9109d 0x1e723d8c7b10025 0xa3a4e0c7a10afa 0x18724e1c09d049e)) (q (w 0xfd42e648fd91fa 0x223a4e2c61b0c32 0x18724e3c5f30bda 0x1faa4e4c3f307f2) (w 0x1fa24e5c88f0bee 0x272e4e585f10bd6 0x27363ee84e50fdd 0x1f844e7c5f710d9)))) (q (q (q (w 0x11b42de83fe93a3 0x275607d830c93a7 0xd1a4ebc3d70895 0x22aa1a3c34903e2) (w 0x19b21a4c6b50d4e 0xb241aa49d989d6 0x43c0de818c93b7 0x7bc0fa834493bb)) (q (w 0x278616a836693bf 0xae24f1c1b30739 0x89410c49e58456 0x2541a487328433) (w 0x152c2a388371286 0x1fe4102885e93cf 0x27ae278866c93d3 0x4a4f6c23307fd))) (q (q (w 0x112a4f7c11d0232 0x195444549f1889e 0x194c42a49f38cb2 0xd9a4f9c9f3109e) (w 0xa024fac2ef05ea 0x27de35a86b10482 0xd9c1b5826304a5 0x27ee2a8885893f3)) (q (w 0x1c7436249fd9072 0x79c00286d713ff 0x27ee4fd894c9403 0x215a501c3fb0085) (w 0x213a502c88d0cb2 0x2816502864d0c9e 0x224a503c29b04fd 0x193c42a4a098656))))) (q (q (q (q (w 0x195442b4a0b8c96 0x283e5058899141b 0x28463fb865710a9 0x284432e8655100d) (w 0x1b1c36280049423 0x1b1e1f583dc8d8b 0x283a509c2c1061d 0xc34187832d0592)) (q (w 0x27ae19689ea942b 0xc3250bc02b0895 0xc3250cc6b5065a 0x112250dc6b50652) (w 0x952363c44d0d8e 0x2876149829104c2 0xe7250fc295073d 0xa541d04a2186da))) (q (q (w 0x77c0f082929447 0x1d8a50eca1d144b 0x176a513c3290656 0xcac3ea4a298afa) (w 0x151c2a588369457 0x81418649fd93fa 0x28be23683ba945b 0x279a140c2050501)) (q (w 0x242c0c981950656 0x151c3278867021e 0x239c32e87f89217 0x239c32a886493cf) (w 0x28ce05081909463 0xb04164836b1025 0x1954438865d0ff6 0x186c1fa8486946b)))) (q (q (q (w 0xcac1d04a378c32 0x28ee11c82929473 0xe7251ec02d0521 0x1ad43538a3f86e6) (w 0x290e16483089483 0x291631a836d0d35 0x291e2d984610c19 0x219a524c6b51485)) (q (w 0x21ca525c9e70656 0x1fda526c7fb0ca2 0x160a527c6510c9e 0xa022c1c6570cb6) (w 0x23fa140c6b50d62 0x1922528c1f50c92 0x81413f4a538972 0x295e07b830a94ab))) (q (q (w 0xb241854a59865a 0x27de10289f694b7 0x297634e82fd0d2d 0x297e133826d051d) (w 0x29861318269051d 0xa3a52fca5f0d3a 0xa410d4a638446 0x299614782930446)) (q (w 0x1ee63de85470f71 0x7f41028a1d0fbd 0x28c440889e71492 0xa4c3ef47bd8a8e) (w 0x16452481fd040a 0x217c52588110f7a 0x193c2a389e71462 0x64c3dc89890cb2))))))) (q (q (q (q (q (q (w 0xa4a3dec8e909b2 0x1692518ca1d00b2 0x28c43f04a498d62 0x15f452481fd040a) (w 0x21b43fd886b10e2 0xf543dc89890f7a 0xef432a86590cba 0x27f447484d90326)) (q (w 0x1a5c17e86488f73 0x107c21087bd8d3a 0x193c4ab8411076a 0x17524abc05b0caa) (w 0x151c4f34a498bba 0x299e32e89e78ff6 0x217c5258a2d0fbd 0x151c32c864f0d6a))) (q (q (w 0x1745328a6701e6 0x64c08e81190026 0x197432c88e912ae 0x28d44b3830a9497) (w 0x1ad4009805d1496 0x47408c80f30c9e 0x255c53388e90326 0x1eb41028a149497)) (q (w 0x28943a3836b1376 0x3c0f081e30f86 0x43c08e8a671496 0x255c0c980f30232) (w 0x196426288e90d6a 0x255e245862c8f5b 0x1ee43d6844d13f9 0x1ee6236844a8f5b)))) (q (q (q (w 0x283a50ac6130bd1 0x1a72525ca050afa 0x239a533c36d0bba 0xfec11b47ad8f5a) (w 0x29ae2de861694d3 0x159a536c1fd0b5d 0xdb41cf456788c2 0x63404a81d494df)) (q (w 0x21ac2a3885e94e3 0x75253ac65914e7 0x6343d680951216 0x27f447488e70232) (w 0x151c40883690706 0x242c4c088109217 0x242e00488e90a8e 0x262451a89670611))) (q (q (w 0x1ad4102890b1026 0x23a400880090c9e 0x19744f388e714ea 0x151c4a4490b91ce) (w 0x27f421880a11296 0xd224a5c7ad11d2 0x242c4a549678656 0x21b42a388609217)) (q (w 0x27f62ee86169313 0x26243d6807113ed 0x196432e8a7313ce 0x1a72485c90b11ce) (w 0x99c5288989897a 0x94c0fb826311fe 0x193c00680111216 0x252c13b88e70caa))))) (q (q (q (q (w 0x1bbc38e870491cf 0x151c2a589428e0b 0x1eb447488e713f6 0x239e31a866c8f5b) (w 0x26ea474c4710ae1 0x2372485c0a1014a 0x16c433748dd8142 0xdac0f089f89297)) (q (w 0x1ad435388b293cf 0x1fac14d873c93ef 0x1a9c47d49f99136 0x28d631a866a93f7) (w 0x64a528c89b0c15 0x19aa539c0a10052 0x12dc1dd4a758b66 0x29e6052844894ef))) (q (q (w 0x15c253dc3c90889 0x8bc2e64a7d9282 0x176253fc6170c36 0x12e41dd4a818bba) (w 0x2a1625c85729507 0x2a1e27a84fb0775 0xeea544c1c10ae9 0xfb41dd4a8b8a1a)) (q (w 0x2a3e0f7834a951b 0xaea548c2f10711 0x8da15dc2bd03de 0xb2431542bd8b62) (w 0x28661028a189527 0x111a4a7c46b129d 0x113254ac473012a 0x11c42224a97814a)))) (q (q (q (w 0x24ac2a789129533 0x1d1e3a380129537 0x2a7641d855110b9 0xeb400289ff0ddd) (w 0x21142a888668ddf 0x7a60f4801293ff 0x2a7e49585510f61 0x63a550c47d0775)) (q (w 0x15443fa4aa3810e 0x15443aa4aa58ff2 0x108c2b94aa78ea2 0xebc1da85190aee) (w 0x20dc2a788349553 0xb5c1b54aab928a 0x24d649a81e6955b 0x2abe2ba83f30ae5))) (q (q (w 0x1f72558c4b90d2d 0x1a5a559c7db0aaa 0x153c4084ab58c7a 0x52c3b94ab7901e) (w 0x153c42f4ab9908e 0x153c3ef4abb909e 0x153c3aa4abd8fba 0x153c4314abf8ea6)) (q (w 0x71c0c74ac190a6 0x163c2c04ac3810e 0x2b161f683d88b03 0x10e2563c4610ac9) (w 0xdcc48e4ac9889e 0x1abc351839c9597 0x2b3e0e2897c959b 0x188c364c6c903cd)))))) (q (q (q (q (q (w 0x1a344ca462385d2 0x100c20386ee95a3 0x2b4e35e839c880f 0x15c42b981cd0911) (w 0x1ada56ac3b50762 0xfc40224ad78d82 0x16ec30e40218042 0x2b6e0a7852295b3)) (q (w 0x1236249848d0ddd 0x1bbe28785090775 0x2b7614a85b10c39 0x2b7e19983a10cde) (w 0x2a82545c5071515 0x5242914aa188ee 0x176a570c689080a 0xbf41b24ae3880a))) (q (q (w 0x115c2b24ae585e6 0x16cc278866e95cf 0x2f400d804495d3 0x298c1494aeb8182) (w 0x16c029844894c7 0x1b34376870095db 0x19ba205c0050816 0x22a435b47018666)) (q (w 0x2bc604a844a95df 0x133a579c1c30321 0x70c0c44af581f6 0x4042674af7810e) (w 0x2bee296856095f3 0x133a229c4530ac9 0xe0c3b44afd8782 0x1bdc1d64aff8a5a)))) (q (q (q (w 0x2c06139817c8def 0x22a4581c5b30b3d 0x295a582c7e70fd6 0x26c0c94a57872e) (w 0x2c260d28564960f 0x167a585c32d0cdd 0x1f44cf457b8af6 0x71422787290f0e)) (q (w 0x1f6c2b98571039e 0x2c360e289b4933f 0x19ba587c3c1086d 0x2c4e2d98b119456) (w 0x111258ac1b90ac1 0x11c458bc449004e 0x2c6e0e2818c9633 0x1e1a58ec1c511b9))) (q (q (w 0xf7258fc729012a 0x15c2590c445162e 0x3e42674b2389fa 0x2c9e0a78520964b) (w 0x15c2594c3c10995 0x1472595c429084a 0x1c2438c4b2d8802 0x2cbe1d686390dea)) (q (w 0x1ada598c4e71629 0x27342b04b33936a 0x2cde0a28520966b 0xeb259cc1b90ac9) (w 0x6ac1ce46f58dea 0x87c2dc4b3b8666 0x2c7a2dcc59f0b4a 0x4a58fc1a70376))))) (q (q (q (q (w 0x27bc0c88151011a 0x1e1c3b4872902a6 0x69c0d981bb121a 0x1e9e26287a7032a) (w 0xeb2486c07d0875 0x2b6a24bc4970e0a 0xf042cf47058d1a 0x2b6e29b869693df)) (q (w 0x12dc2bb4b3d8c7e 0x33c0c64b3f8aea 0x2d0e4a086969683 0x2b4a5a2c5bb0c2d) (w 0xca41d04b478666 0x113c23988a69693 0x16060f28580914f 0x192210bc1df042d))) (q (q (w 0x7942c246498b2a 0xb7e0f182de8b0b 0x952128c1e104a1 0x784129425583c2) (w 0x86e0ef821a84a7 0xb72170c1e305c1 0x78c16d42dd83c6 0x95e0f0825685b7)) (q (w 0x17222f4c5930bd1 0x16442e545c98b22 0x173e2c885ce8b97 0x242a2e6c5910b99) (w 0x77c10c490b8136 0x294e2ca8a528433 0x91a0f2c1e50b05 0x16242db424783b2)))) (q (q (q (w 0x16de2c686388b07 0x18ea31cc6c31181 0x76c166463b8b1a 0x162e2c585e0859b) (w 0x822122c1d90489 0xe941e3420983ae 0xf161d283c4878f 0x274a2bfc1dd0afd)) (q (w 0x1aec4f545e18796 0x274e2c98a149183 0x2b1a4f5ca2514c9 0x14e456a4a158d7e) (w 0x188e2c68622944b 0x23ca205c3a70815 0xe5c52c48e591ca 0x29661cb830a91e7))) (q (q (w 0x101a532c549099d 0x1b0c2b04407874e 0x2b562a58564958f 0x1482246c3a90919) (w 0x15644864b4b8a8e 0x2ba635d8ae8921b 0x159a5a6c4e715e9 0x1b2c00245678d7e)) (q (w 0x1636680048d97 0x79a366c6d703cd 0x1b6c0f346d78db2 0x79e36e81e68db3) (w 0xeb236dc6f10759 0x1c542ff43ad8de6 0x1b7638e870a8bff 0x1b52378c71d0df1)))))))) (q (q (q (q (q (q (q (w 0x1c7437146d58e3a 0x1b5e38f86d68dc7 0x1b6236dc71f0db5 0x1c4c1d646d98e26) (w 0x1bce38486fc875b 0x1b2a37cc7090e0d 0x1c2437a46cb8e12 0x1b4637686d08deb)) (q (w 0x4a002c6ed0009 0x7b400941df83be 0x7860f0801283db 0x4a0f1c1e30025) (w 0x1ebc00941eb83d6 0x1bf63c280128ddb 0x4a383c7c30025 0x1f2c00947098f9e))) (q (q (w 0x1c4e3b380128e17 0x4a38ac7d30025 0x1c9c009471d8f8e 0x2e00581fa8027) (w 0x7ea007c00f03f5 0xeac2bf40118022 0x163c2c241fb8b0e 0x161621289d28aff)) (q (w 0x1c122c3c1db0c45 0x1aec47246238aa6 0x1c7e2ab8af88e0b 0x1342393c54f15a1) (w 0x138437a476781f6 0x1014587478589d2 0x2c0f147af8be6 0x17cc35b47c3801e)))) (q (q (q (w 0x1f2e34486b68f8f 0x94a3e7c4050a39 0x53c1aa47d380b2 0x274e202852491cb) (w 0x1f54568c0fb0999 0x24fe3f2893e95f3 0x17cc35b86571175 0x1a2432a8abd0fce)) (q (w 0x1fbc35e87e90fbe 0x178c53f4b0f8c96 0x2d460808a58969f 0x1ada5a9c5f50f95) (w 0x17d435b4b559396 0x2d6602b841096af 0x26d25adc44b088a 0xccc1ce4b5d838e))) (q (q (w 0x1a6c13885e896bf 0x2d8e0aa836696c3 0x2946227847314a1 0x1fa25b2c02b0321) (w 0x34424e4b6796ae 0x31c17d80ec81a3 0x2da60c6817502f2 0x14f423c81cd0ae9)) (q (w 0x2db602a825296d7 0x2dbe1b48aed11e9 0x26ea5b8ca230c35 0x2dce00780110016) (w 0x1ada5bac00902c1 0x9a415c4b778d16 0x185c30d869d0b7e 0x194c5874b798bc6))))) (q (q (q (q (w 0x2dee2388574961f 0x14825bec57d0c4d 0x17cc4f74b7f8296 0x2e0e1ee844a9703) (w 0x104402bc057000e 0x13325c3cb21170b 0x2e2e2758b8981f2 0x12242f781c71665)) (q (w 0x2c3c3f686850fb6 0x28ac1d04b338fd6 0x46c08b89ba9457 0x2e3e1c1869a971b) (w 0x1c025c4cb890f0d 0x1f9c3ee84eb0b66 0x2c3432d865d0e92 0x299c5284b919176))) (q (q (w 0x2946239889b073e 0x2944454865b1455 0x24fc59984731136 0x15cc3f58b91032a) (w 0x28ae3f7893f0ae2 0x1822528c02503bd 0x1a1435b46099172 0x177432d86089173)) (q (w 0x113c3f586971176 0x196c57c46098d66 0x2cfc30488b91152 0x12e426e87ef127e) (w 0x1f7424885090e92 0x1f941dd8a2b09ea 0xe8a304cb0f0fda 0x71c44d869b06da)))) (q (q (q (w 0x1fac0ca89b50666 0x2be6510869a94cf 0x6545338b338666 0x142425c87490c12) (w 0x24fc3f283bb1456 0x18d431346098fde 0x299e49f85729457 0x196c5c8cb290fcd)) (q (w 0x196c5c887da9727 0x24fc45d857508e2 0x13d43ee849109ba 0x2c3c3f687e50776) (w 0x1f5432d87e69723 0x1ca40da8af8972b 0x2e441998b3f0906 0x299c28484b90e92))) (q (q (w 0x1fbc49f87e50776 0x13ac5c94a678c12 0x1f6c45d8b0d0e92 0x101a5c8c49111d2) (w 0x10d426880ff01fa 0x1da40a486b70a4a 0x1d240e281cb0f0e 0x1e943f184eb09d2)) (q (w 0x149421a84ca880f 0x1e1c3b481490d6e 0x2e4e20381c50396 0x29161ce8a450cd9) (w 0x132c07d83c11729 0x101c5c98749099a 0x1f6c34284911722 0x197445d440791d2)))))) (q (q (q (q (q (w 0x2e4e32c87e69723 0x23a43ed86b70bf2 0x1b5c3868582972b 0x2e443428b948b07) (w 0xeec25084070fba 0x2c3c3f6893f0fca 0x2ca62488b28880f 0x1044003809b1705)) (q (w 0x1f9c59487db1642 0x1fb445d89b50cb6 0x1f742b784dd161e 0x1f941dd840709ea) (w 0x142425c87491666 0x18245338195080e 0x1fbc49f87e50776 0x18260468190880f))) (q (q (w 0x2d52533c57d0ba9 0xe82599c7e90d06 0x101c3ef4b918646 0x1ac44538570880f) (w 0x15443ed88e90fd6 0x229e3ef8abd1726 0x27da484c1c51211 0x13d455e4b938666)) (q (w 0x1f941dd8407114e 0x10da203c7ef127e 0x1492453c5f5080a 0x71c5c44b95828a) (w 0x101c32888ba9713 0x12443b38748972f 0x1f742fc83c1133e 0x194432787e70faa)))) (q (q (q (w 0x141c49f87db0c9a 0x1f7c3f283bb080e 0x1a5a3b3cb0f0fda 0x2d86321899f96c2) (w 0x1d9c474864d15dd 0x2c3c3f687df0d0a 0xeec2038507127e 0x1a5a3b3cb970fca)) (q (w 0x193c5594aef8c86 0x1d2419489f69567 0x193c3ea89a1038a 0x11cc3f587290ca2) (w 0x15c40ca8ab311d2 0x101c28387670ae6 0x101e3f283bb127e 0x14723b3c2fd0c91))) (q (q (w 0x4bc0ba493f8d0a 0x1d9c34e412f831a 0x1f945b947678d2e 0x2ace0d98ac69343) (w 0x1fa45b9c40514cd 0x150c1dd4b978bba 0x1a145cb4b998a82 0x2ac625b8ab0972f)) (q (w 0x1e9c3a44b9b8ece 0x2e7e0a889ba973b 0x2e724fec5b113f9 0xfac30b4b9d8372) (w 0xfd430c4ba187de 0xa5448e4ba38c36 0x19bc17585b6974b 0x6542b242eb8cd2))))) (q (q (q (q (w 0x2ea64e68564974f 0x15925d5c1a70739 0x1a243f44bad88aa 0xb7a5b3cb670fbe) (w 0xdac1b48baf85e2 0x2ece0ac83689763 0x15ca5dacaa10ae9 0x1d9a5dbcbb509ea)) (q (w 0x31c0774bb98bc6 0x26825ddc1410286 0x101421c4bbd8702 0x2f064fc83a0977f) (w 0xeea5e1c5e30d2d 0xeea280c50109ee 0x22825e2c5130a16 0x1a6a450c4b70846))) (q (q (w 0xb7a5e3c64506fa 0x2f261b2836901a6 0x1b8e36686e30489 0x2f2e1d883b5080d) (w 0x2f361c283871341 0x2b1a5e7c5e70d39 0xad430f4bd18372 0x2f56138869a97a7)) (q (w 0x2ce25ebc4230775 0x179434c4bd989ce 0x2ef617a8bbc97b7 0x2f7604a81bf031d) (w 0x17cc4e585bb0fcd 0x2540c74bdf8fd2 0x2f8e24884ca97c3 0x2f9622283ed1641)))) (q (q (q (w 0x24d25f3c8a10d2d 0xba431d4935843a 0x2b425f4c6270c5a 0x2d841dd4ad189ce) (w 0x2fb645488b897d7 0x1f9c3f485f31171 0x2fbe3f687df0c9a 0xf1a5f8c7c70fcd)) (q (w 0x2fce26684cb002e 0x1b6a070c0e101b1 0x158c1e286fb08b6 0x2e765ce856088b7) (w 0x1b3a5fac3b10a89 0x116a151c2a3054e 0x16cc2d080190f4e 0x1f643f187eb160a))) (q (q (w 0x13bc2be84c516ce 0x2e74278874909da 0xa9e32c87e70be6 0x116e2da82030b41) (w 0xc162d083050cd5 0x158c2278a230c39 0xc142d886670f4e 0xa9c27887490c52)) (q (w 0x15f434185f3173a 0x19743ea86590fce 0x1c40568728860b 0x96c222844d08ea) (w 0x175c20084150832 0x1b442ef80350baa 0x1bec37f86db0dae 0x16841de8019078a))))))) (q (q (q (q (q (q (w 0xc1431b86630b3e 0x13b427882a708b6 0x17cc2be8b9d09de 0x1f543f387e90d06) (w 0x1f8c262865d0cb2 0x2d9c3ed87a50fb2 0x1fb45f787ef0fc2 0x237402d8b9e8033)) (q (w 0x1da43c38449031e 0x1d240d981a7163e 0x157c0ca81b9089e 0x27345b387db0ac2) (w 0x663f08bef0032 0x1e1a01ac41f14ed 0x6540798191034e 0x96e1f78444815b))) (q (q (w 0x1fa2153c4210c2d 0x119c51743058f8e 0x10662368a7a878b 0x112a22dcab10775) (w 0x13b61e9893b16b2 0x157e1d783b50a29 0x1686226805b031d 0xdaa2dac3c916b5)) (q (w 0x192c59a45df85b2 0x195c58846378caa 0x1fac2d98655139a 0x192c3f786530fce) (w 0x15c2f184108cc7 0x1f94590866794fe 0x112402884108da3 0xebc01e8b1f0172)))) (q (q (q (w 0x6ec39484750da2 0x18dc0ca81b90e92 0x194c32a864b0cc6 0x1f845b387db0032) (w 0x18de160862c8033 0x1132331c3bd13e1 0x19643ee46d187ae 0x1bec18287e68df7)) (q (w 0xc163ef87ed0d0a 0x2d6a37dc3b51771 0x193429386fb119e 0x124400c868516aa) (w 0x1f6c18287ed0fbe 0x2fc43f088d116ce 0x1f7c3f686850fd2 0x1fa42be8be88dff))) (q (q (w 0x1bd438c864d0fce 0x1bfc27289cd09c6 0x1a1418284c50922 0x1f8c3ef852b0a52) (w 0x1fb400c87e10fb2 0x85e1118216860b 0xbae37a871905d5 0x1fa4344865317e1)) (q (w 0x1b3a182c7df060a 0xed42f443318662 0xe74176866a8dff 0x1e9650a872885db) (w 0x2b43d3c4910999 0x642ae86590fba 0x1f6c58f87e1060a 0x2b63f0830516ce))))) (q (q (q (q (w 0x1fb23f1c1510315 0x1fb2056c7df015a 0x2b605687df17da 0x2f405c822d1799) (w 0x24ee576806102f2 0x195c3258b130fdd 0x1f8400c83050aba 0x2b43f586530fce)) (q (w 0x2f7446e8b9e815b 0x2c7c0d3893b0f0e 0x11d40dc8749032a 0x1f7c2968769015a) (w 0x2d9c3ed80190a4e 0x6ec39487e1060a 0xd9a00cc7e1060a 0x3e43d340ad91ea))) (q (q (w 0x157608b818c860b 0x1fb249dc3ed16b5 0x2f7c35b49f19666 0x253c54585e30c2e) (w 0x1f6c00c87e51796 0x250437d4a2f96ce 0x28bc00c87e5080e 0x24ea517c7ed0d0a)) (q (w 0x27c45178a77875e 0x1f6c00c8bcb129e 0x27c63ef87e516ce 0x1fa45ad83cb17e1) (w 0x27c42b889410a76 0x2f2c4a787ed0d0a 0x643f28b670fb6 0x1f9a00ccb0f0fbe)))) (q (q (q (w 0x1b0c3f049f19652 0x29ee2968522945f 0x2502393c14b0e4d 0x2c162bb85750a1a) (w 0x64588c6c10fd5 0x185c2dd89f09627 0x2c3c2f187dd0fda 0x1f9426e8a8b09fa)) (q (w 0x1f74248851c93e3 0x1014325864f0fda 0x27c42b885270fd2 0x28bc3ed87df0d46) (w 0x2c7e320869a93e3 0x1fba599c6410d31 0x644f88b558d7a 0x183c34b49f19626))) (q (q (w 0x1f9c5cb869696b3 0x6435286430c9a 0x1f9455085370fb6 0x27c45aa8b0f0fda) (w 0x6451787df1626 0x24fe248893e93e3 0x28be1dd84290c2d 0xae2589c6c30031)) (q (w 0x19ec35082691712 0x178c30d8617045e 0x15d424886c10fd6 0x11943ee87490fda) (w 0x13f42888b0f1282 0x643f2850d1516 0x2c4c3f089f10fbe 0x2c3e00c8b5509ba)))))) (q (q (q (q (q (w 0x2cc2488b2d0891 0x1f7432589e50fda 0x179434783c90d02 0x170430b861d16b6) (w 0x1f7c35186c10fd6 0x250429389f11272 0x2c3c2b8853b0fca 0x2d5458987e10032)) (q (w 0x11c45884b0f8032 0x1f844f88019161e 0x119454540199626 0x1c66365871893e3) (w 0x178c34b867b0c2d 0x2c460868190961f 0x175a589c0950321 0x11842b14b2d8472))) (q (q (w 0x2d9e27387dc96ab 0x2e2629683830ed5 0x1fd25cbc6891005 0xda25cec8030bea) (w 0x5444ae4b9f849e 0x17bc2f889189773 0x2f7e1998808979b 0x7825f6c52d0ac5)) (q (w 0x54c5dc4bef80b2 0x139c2a485649773 0xccc15483a297e3 0x14b40df876a97ef) (w 0x287c1474bf98e56 0xa5c14c86cc943f 0x14f429c83ba97f7 0x2ace2968ab297fb)))) (q (q (q (w 0xcbe1b7832f0739 0xa6614b829903cd 0xda45ffc2f106d5 0x44007895c9803) (w 0x14dc34e4c038ffe 0x301e22b872a980b 0x16ba604c5f51005 0x194c466857f050e)) (q (w 0x17dc2f987d51002 0xec43ff88031392 0x30243fa83ed07f2 0x9414382169817) (w 0x16bc402861d042f 0x3036401857f0bd6 0x200c2f58c0b1009 0x20043298c0c9817))) (q (q (w 0x1fd422588030be6 0x2d6a606c8030bea 0x30342dd86590abe 0x17ac40285f31002) (w 0x303e40185f50fea 0xeea4d1cb3f1345 0x201460587ff0df6 0x2d6a608c56b0bd6)) (q (w 0x1ffc4d18c11076a 0x16ec2fa87f51816 0x20042f58805181a 0x194c60788030be6) (w 0x268e40185f31002 0x300a605c52d1695 0x19dc30b4c0d8016 0x30462fc87f4981f))))) (q (q (q (q (w 0x1a72609c5a90519 0x23c1484c158706 0x3066159828e982f 0xa4260dc7a7100d) (w 0x13745844c1d8c2a 0x1fec22786b10d4a 0x201423a872b08e2 0x17d43fa89a30bd6)) (q (w 0x2e9c0c74b099006 0x246454b841100b6 0x1a9426e8b090f12 0x17dc3ea844f0d62) (w 0x201423384710ff6 0x200c2fa87f50bd6 0x16a460e49a39346 0x2e9e04e844c9613))) (q (q (w 0x201a60ec4af0939 0x86c1494c1f97c6 0xbc434d4c2194c6 0x30962d682929847) (w 0x1ac426e8653183d 0x20041e987f7077a 0x1fe44d188030be6 0x309e15982909347)) (q (w 0x63a4d1c9a31739 0x30ae0aa8c298382 0x342616c0a50895 0xdf460140d1895e) (w 0x194c2bf85af041e 0x30be57e88009807 0xfb461687f51806 0x145c28c856f07f2)))) (q (q (q (w 0x1e2447086b509ba 0x4cc07987f70722 0x306a618c8bb14c2 0x1ad426e8c310c96) (w 0x30c607987f70ff2 0x2a5c619cae30fe9 0x201c40083dd0afa 0xec44d1864b0c9a)) (q (w 0x1604319865e986b 0x30dc4a58c02986f 0xccc2b78449158a 0x104461a88090a36) (w 0x30c41d883b50972 0xdac53082391006 0x2400680cf06ce 0x238435786a909ba))) (q (q (w 0x1d2c06887f91176 0xe443c4818f0266 0x306e3298c1a8a37 0x1134618c41d0821) (w 0x2ca44004c35985a 0x1374325864d100e 0x1fd460d8c2e9873 0x1c617c02b186a)) (q (w 0x63c099851b0242 0x1e2445d86b509ba 0x3cc3fb87f90722 0x334617895c8267) (w 0x1ad426e813302ba 0xe443c488bb11c2 0x4ce07987f70ff2 0x145c28dcaaf0a31))))))))) (q (q (q (q (q (q (q (q (w 0x306c61b84b90d26 0x1eac06783671872 0x27c0c2891b030e 0x34409989190132) (w 0x238435a84dd01e6 0x1e2445d838f0716 0x3463fb87f90722 0x1ad44d180710879)) (q (w 0x30da099c7f9080a 0x56c1b08c1d11ce 0x1d2c19981330326 0xe443c486a909ba) (w 0x30e440488e101a2 0xf0435a87f91006 0x2b52099c7f71002 0x1cac3fd851788ae))) (q (q (w 0x13740ca81c3038a 0x64404f87aa9837 0xe2c35481331836 0x93c06883910f12) (w 0x1daa099c8bb11c2 0x6540de87fb15f6 0x27c48d87ab159e 0x1dac60587fa9837)) (q (w 0x6440a28155038a 0x2e5260dcc1b0326 0x2e563fc86b50d5e 0x12bc06c835b0d35) (w 0x146425b84bb0972 0xa2456285af07f2 0x2e540c9809f1236 0x201c2bf84911836)))) (q (q (q (w 0x93c61c81330ca6 0x1ad435786a909ba 0x22ec1c7838b11c2 0x3443fb83910f12) (w 0x200c3fc87f5080a 0x300c1178c128267 0x1ffc32f83810022 0xb4459488010c9a)) (q (w 0x177c1b58369100e 0x27c48d8ac502b6 0xe3c47086b509ba 0x1fdc1c887891176) (w 0x2b1609987f90fea 0x2c1be82d306c9 0x148c3ff852714be 0x8544008b29100e))) (q (q (w 0x5740ad822312ba 0x64c1478293028a 0x1fd42028133158a 0x238435a86af09ba) (w 0x1fe41c887891176 0x4ce40180d10fee 0x12e428c8b1d0a29 0xd8460f864b0c66)) (q (w 0xf5c01685810526 0x30744ae83bd07da 0x64c0ae815b186a 0x1ad426e8133014a) (w 0xe443c488bb11c2 0x34606887f70ff2 0x4ce0ae815b12b9 0x2a1c0e386fb057d))))) (q (q (q (q (w 0x149c29687fb14be 0x1dac3fa84050a46 0x5740aa8223186a 0x6441478293028a) (w 0x134c32787f90326 0x19543ff84d71006 0x1d2c5fb8804958b 0x20242b784ff0c3a)) (q (w 0x654049872b0c9e 0xda41b684d7031a 0x86c11482170266 0x1ad44708ac5013e) (w 0x1e2445d86a90d5e 0x85e06886590722 0x2c7626e8b890ac1 0xa3419982950745))) (q (q (w 0x1fec27f82170e96 0xda40ca836d163a 0x2b1404f8133031a 0x1fe435a86af0d52) (w 0x1e2426b864f1012 0x34447088bb0722 0x268c5718918842f 0x135c61a8c3289af)) (q (w 0x15f410b8239049e 0x134c50888011006 0x1fe406884c50cb2 0x23841c788bb0f12) (w 0x3464d186af0722 0x15d210bc7ff1819 0xb641b344d388e6 0x112c20f8a8c89af)))) (q (q (q (w 0x55c0bb4a8d8892 0x20142f08800958b 0x259258ec5eb0be6 0x1ada5c4c64d0cb2) (w 0x2fde1c88b958d86 0x2e405e822d0041 0x139c52788089807 0x25c1484c0d89e2)) (q (w 0x38e0718ac49837 0xfbc590864f0b99 0x16b410d4ac58b4e 0x5e4064817c983f) (w 0x8d41fe8aea985f 0x9b434e4aeb8182 0x13640904c3384d2 0x8a410d4c398056))) (q (q (w 0x30f6107828c9877 0x30fe1b480d306c9 0x301a620c2690c35 0x24663ea89190126) (w 0x5d40bb826f00d9 0x301e202852284df 0x9042eb4c438fea 0x311e0fe827e988b)) (q (w 0x1112034c26b00d1 0x17742eb4c4988da 0x33c01181e29897 0x313e12085da989b) (w 0x31460f782ad1389 0xd22515ca2b0d2d 0xca41ce4c538652 0xdcc35a86a718ab)))))) (q (q (q (q (q (w 0x316618c836a98af 0x95262dc0cf03c5 0x2874610821b03de 0x112a62ecc2100b2) (w 0x15f42d24c319862 0x31861b98c5498bf 0xa4a631c24f1761 0x3082632c1e103be)) (q (w 0x112c22483d300ba 0x1ad43538b4898cf 0x168604d85a098d3 0xa6c43184750e65) (w 0x4740c84c6b853a 0x315e0d58c5698db 0x27da637c1af1595 0x11d439a4c71836a))) (q (q (w 0x31ce14e829b10de 0x203263ac1190319 0x31de16082c906d6 0x1d1a63cca270691) (w 0xe8263dc7530232 0xfc409d4c7d92c6 0x32061de85a498ff 0x80610382011401)) (q (w 0x1a6c34c84290a89 0x168e10285a2840f 0x16442c9861710f9 0x320e12083529403) (w 0x244a642c67b0d2d 0x482643c11b022e 0x1dca644c007001a 0x1a9c48e4c8b9596)))) (q (q (q (w 0x1ee61e687b8991b 0x2afa647c46d07b9 0x71c0e2873318a6 0x153c49287ad032a) (w 0x31a60da8c6898a7 0x15cc2bb8539129d 0x414085892a9923 0x3a44a785769927)) (q (w 0x325664987ad027a 0x1bbc4a7853d0ae9 0x32563d68c950a12 0x1eb4634893d0ea9) (w 0x314c2a78aab12aa 0x2546498190992f 0x2afc07d8a1a9933 0x249464b87331932))) (q (q (w 0x286e629854f1556 0x2fc22582350041 0x2b0404a8c990c3a 0xa6c14e8c6b0e66) (w 0x2aac4928a1b052a 0x275a010cc530a9e 0x22f44334a1b8142 0x22f635a86a70ca2)) (q (w 0xa6c0e28abf032a 0x1eb449281c70e66 0x314c4a94c6b8a9e 0x15f42eb4c5398d6) (w 0x15dc59f8a8c98d7 0x25423984d3192f 0x22ac3994c998f5a 0x2aac6298c991937))))) (q (q (q (q (w 0xcac353892512aa 0x81455d864d10ce 0x8635a854f0042 0x6d43ba8c950ea9) (w 0x32643998021035e 0x24944aa8aab18a6 0x24f43d640218a9e 0x2c1255dc9551556)) (q (w 0x32563d6893913e2 0xc82010c02112a5 0x157408b80d3188e 0x1ad403880a11292) (w 0x2aac4a289250d62 0x46c08b8a9a988f 0xa6c6234a9b924a 0x1ccc0108a9b0322))) (q (q (w 0x25544928c531932 0x2902010c54f1556 0x1ccc0108323035e 0x1dd44c08ab7012a) (w 0x2844a2894902a2 0x2a6c0c68aab0322 0x25024a4c54f124a 0x32541a34c478796)) (q (w 0x25543d68949127a 0x326a4a4c0211556 0xc8c4a48195038e 0x1eb435a86a70042) (w 0x2e0a010c54f124a 0x25263d684710b82 0x11ba5c1c3ef07b9 0x15d422484b707da)))) (q (q (q (w 0x1eb4238844b0aee 0x2adc3538c6e88df 0xa7c003818f1302 0x26c629846f1582) (w 0x2aac2a78021124a 0x300c54a429f92aa 0x13414f873308e6 0x1eb4092818f00b6)) (q (w 0x2494010809b0a9e 0xf7214fcc531556 0x2aec3aa446f87da 0xa7e629854f053e) (w 0x1dd454ac153031d 0x8404d8c53053e 0x862a78aab124a 0x168402c8c2507b9))) (q (q (w 0x63c0c88c930216 0x8455e89451286 0x1eb4235854f124a 0x269c1ee429f9556) (w 0x1c2d080591912 0x30d255dc18f0322 0xa7c55d892b0056 0x2af40c8818f019a)) (q (w 0x251449280211286 0x2aac3d6846b0a9e 0x2bb4015892a853f 0x63c066829f0896) (w 0x25142a789430322 0xa7e5558021124a 0x10841ee864d0ecd 0x10441d783b50a76))))))) (q (q (q (q (q (q (w 0x250c225802b0892 0x153c3d68925128a 0x104255dcaab0042 0x2aec32983dd075e) (w 0x2aac22584490056 0x153c49280211286 0x108434e4abb928a 0xa4c1af8411083e)) (q (w 0x112c2248981005a 0x252430e4c038326 0xa4456088670b5a 0xe7414a82a90666) (w 0x65435a86a718de 0x112c0e28abf0e66 0x243ba8ab706e6 0x2aac0e38c0302c2))) (q (q (w 0x64c3d6829f0382 0x25142a789431576 0x25264928021157a 0x64c149831f1911) (w 0x11244a4805b00ba 0x8455e89451286 0xa7c0e2854f1556 0x1fe2010c9250f5a)) (q (w 0x2afc0ca8c69117a 0x11c456082a9038a 0x71c3998aab0042 0x24943d6829f0a9e) (w 0xa7e2e086168043 0x22f603f80850e49 0x22f43c7807b0e5d 0x1eb427e895080f7)))) (q (q (q (w 0x250e22c860c917b 0x133235fc6bf1759 0x5540c649458202 0x2ade1e0843c9293) (w 0x29ee35a86af14f5 0x2aee3ea86570fd9 0x91612286cb0dc9 0x2204007800b0e11)) (q (w 0x3c0058930975b 0x27c0c84c03902a 0x1e22634c10b18a7 0x77c14643938726) (w 0x3256007800b03c2 0xa3c146805314a1 0x2d2a64dc24914a3 0x30fc64d4c9d8922))) (q (q (w 0x326e12483690492 0x29ea64fc0111805 0x149c34e4a7b880a 0x328e61f8a509943) (w 0xda264ac0111929 0xe4436f4ca39946 0x32960d783a28dbf 0x1bf2653c4b1093d)) (q (w 0x443cc800b001e 0x12f43244ca98f32 0xd92655c69d0d32 0x9841348cad8626) (w 0xa32657cca90f16 0x32a41248caf062e 0xcd44da838b0f16 0x294218bc6df0672))))) (q (q (q (q (w 0xe4418b4caf855a 0x32c604f8a60862f 0x32ce082815b0325 0x1692382c4570e09) (w 0x2efa65ac6b30782 0x32de35a86b308ae 0xa3265cc2f506c9 0x182265dc22b044a)) (q (w 0x115c4784cbd8386 0x33063578c9c997f 0x1272661c3811791 0x26243244cc58962) (w 0xe601c813a9313 0x10ea5eacbd50d2d 0x204c40683c108ae 0x1acc40788170e5a))) (q (q (w 0x159c43e4cc78d6a 0x13944ac86190a4e 0x164c442873710d2 0xa1400887b50b22) (w 0x294663836b0492 0x6340ca865b0cba 0xdaa2b3c19300e2 0x23bc4d089e104c6)) (q (w 0x6340e181c50ace 0xe3c1c583170626 0x159e19c833d066a 0x64a663c5e518a1) (w 0x29841b44cc9813e 0x32fc4974ccb8492 0x19740ca81c51226 0x1ec438a8013031a)))) (q (q (q (w 0x27c04c80931216 0xc5c35a86a90326 0x32fe2b3833d071e 0x197435a86a91751) (w 0x7143f08457032a 0x70c394890b0fb6 0x159c18b833d031a 0xc5c0c98cbf071e)) (q (w 0x1ad43548bec8acf 0xe341c783171232 0x6540de876b0ff2 0x159c18b818d0326) (w 0x2c6c3fd4ba9871a 0xe3418b85671752 0x4c448d818e8acf 0x159c086810b020a))) (q (q (w 0x159e1c6838f062e 0x2d2a58dc2ef1971 0xbe419f8c370916 0xf54148822b042e) (w 0x1fd461a802d07ae 0xd84124880314f6 0x27c0ae81450d5e 0x31a40e2898b0a5a)) (q (w 0x5543b581331176 0xc5c1c587f10ff2 0x1fc25d4c38d0ace 0x2ea41c6838b1636) (w 0x8ac112828a9973 0x32bc5aa8804997f 0x2ea465c8cbf042e 0x714395898b0a5a)))))) (q (q (q (q (q (w 0x1dac6348cbd032a 0x554085809f0ff2 0x22ec3f8813302b6 0xe2c18b86b50d52) (w 0x21025aac567071a 0xa4a5d4c45708c2 0x32e65aa8caf8422 0x204c0ae815b125d)) (q (w 0x33360e28190997f 0x206c40b8a470e59 0xe2c35986a9103e 0x333465f8365148f) (w 0xab415583110426 0xa3c1498a61052a 0xcf42b3838b1972 0x32e618b8b55021a))) (q (q (w 0x196c4078ab7102d 0x204440c84050cba 0x1ad4359815b101a 0x32e45aa80a500e2) (w 0x7ac18b838b0ace 0xc5c65c809f0132 0x2ef42f38698956f 0x3bc324813b0dde)) (q (w 0x1fa22f3c1f71796 0x195c2f387e114f6 0x60c050801b0fb6 0xce419a81450d52) (w 0x1f7c5aa833d021a 0x1da40ad815d1376 0x159c18b88ef02aa 0x2cd22f3cab7071e)))) (q (q (q (w 0xcf435a86a90cba 0x1f840d987df0a5a 0x1da45aa810d199a 0x159c18b88ef02aa) (w 0x179e55b85e7071e 0x29ee0ad88150021 0x220455bc52d1981 0x33343bc886910ba)) (q (w 0x43404f800b0cae 0x4a65cc38f1342 0xdb40498295194a 0x1c4c1b28293192a) (w 0x32e43df81e303be 0x5740aa865d0f6a 0x179c4d08a7b1806 0xe3c1c583230d52))) (q (q (w 0xce419a8567028a 0x32e22f3c31716aa 0x1ed40f08c0302aa 0x1640a2838b14f6) (w 0x195c4c488fe8f7f 0xce43df826704c6 0x159c5aa8335067a 0x2d5432e85e7062e)) (q (w 0xcf6550861c862f 0x159e35a86a915cd 0xcf22f3cae91035 0x1644f547bf8a6e) (w 0x29ee0a88c749343 0x14f42ba842702f9 0x2d5632e88e095cf 0x4a601c15b18e9))))) (q (q (q (q (w 0x31d604f80930132 0x329618b864f068d 0x2bea65cc28906d5 0x200a660c6b50d52) (w 0x19746524ccf871a 0x27c1c6891a994b 0x9341b44cd184ee 0x63c02a836899a7)) (q (w 0xe543ee4cd582ba 0x31341b34cd78fee 0x18f434c4c4d831e 0x336e03f843a99b3) (w 0x313266ec64b05bd 0x10a42f44c4d99aa 0x337e1be836499ab 0x22ec1c68c690e95))) (q (q (w 0x2643d54ce18dbe 0x1eac099818e8f57 0x1d2c1a688bb0f57 0x33861c686df19c2) (w 0x63a671c2250521 0x33440c74ce582b6 0x33a60aa8ce79176 0x85a675c38d1001)) (q (w 0xe343b54ced871a 0x1abc61a8c4299df 0x333c015815d0d6a 0x4cc0a287f90322) (w 0x3442b94c439176 0x310c293852d1316 0xa40c84c438ff2 0x33bc1c68c4299e3)))) (q (q (q (w 0x339c67488bb19a2 0x30de3298c369887 0x1caa668c38d0ff1 0x33946214ce7871a) (w 0x1ad43598ac899cb 0x29a2564ccd1080a 0x15dc1a3894107f2 0x262c5648b050aea)) (q (w 0x333c0f98cd1196e 0xdf4142828919da 0x4941b3836b0702 0x1c4621815b19c2) (w 0x33940498ce7130e 0x310c0ad8b411176 0x18cc32985809317 0x1a6a534c4d701aa))) (q (q (w 0xbe4564c69919aa 0x18cc32a8cc49683 0x32de10a82909887 0x1b7a667c20d182d) (w 0x23c145498b9316 0x15ca668c2af041a 0x11fc1dd4cd58a22 0xa41484ce188f2)) (q (w 0xab46544ce58046 0x30145504ce78562 0x2f5e25e8bd6980b 0x121a306c5f10c19) (w 0x8ac30c4ce9876a 0x33ce3cc894099df 0x33d6148805504a9 0x8ac11281ef1976)))))))) (q (q (q (q (q (q (q (w 0xad415b8ca899ef 0x33ee01e813a99f3 0x33f63d086850f25 0x1a7267fc6c30741) (w 0x18625ebc69917ae 0x1b0c2b145bb8b76 0x154445c4d018376 0x2dfe3468b7e9a07)) (q (w 0x3416322837d0d31 0x270418084910c6d 0x192c33c87910f42 0x19343cd861d0c9e) (w 0x1e743448545097e 0x27d231bc1650ab6 0x1e5233ccb1b0fa6 0x1e4c3b286371282))) (q (q (w 0x1e6430e85c11732 0x2f1c214837d0c8a 0x1b0c5ec46379a0a 0x193c19f87910e8a) (w 0x264434087ad0f2a 0x1e64227860f1142 0x1b0c5984bd98c02 0x156c3d6833f0e8a)) (q (w 0x156c3d68bd09663 0x3426594878e9a0f 0x342e5e28d070e89 0x1e44598868109ba) (w 0x149c32287990c9e 0x16415982529663 0x27d448f8b1b03a2 0x143429f8681067e)))) (q (q (q (w 0x184459887951282 0x34142148bd90c6e 0x18de3cc8645178e 0x1874347822b0d01) (w 0x14345ecc5c30c2e 0x18043cc89411322 0x343e36185649a1b 0x228430b85e31a15)) (q (w 0x149c2e1879909ba 0x1c92685cd0d0f2a 0x34062278cf91a02 0xd043a284e71a0d) (w 0x340430c868f0d02 0x193c3c88d0b17b2 0x149c68687ad0f2a 0x130434d4bd98b86))) (q (q (w 0xec1a081430776 0x1d943a284810706 0x6ec0d981b90e4a 0x16e2680c799032a) (w 0x1c5c3878be9098e 0x12ac27183ad0dea 0x34042b18565082e 0x1e5c3c686c30baa)) (q (w 0x177422786610c02 0x270430e8619084a 0x17cc32587a10d06 0x19343cd85c30f3a) (w 0xeb632787910a92 0x1a6c1a0838303a1 0x120c2b986430d02 0xeb43ca8aa1082f))))) (q (q (q (q (w 0xeb62e187990c3a 0xffa255caa10ae1 0x27042f183bb1902 0x1d12263c7990c2e) (w 0x74c5dd83c1169a 0x184c1e28c150f1e 0x12ac3d68795098e 0x1a042fd82050c86)) (q (w 0x339c115822d0f0e 0x170c3cc83ad19f2 0x19443c4864b17b2 0x19343cd864f0f22) (w 0xca4361839c875b 0x1b7c3a287950366 0xe0c5e28a8b0eca 0x1a5c34d85e306da))) (q (q (w 0x19443c483ad0ce6 0x18a21d6cbd90f32 0xeb465444c79382 0x1f1c3ce43ad8c6e) (w 0x1e6c3d086870d86 0xe4c3c5864d0c96 0x156c3d683ad0ca2 0x1ec1028a068c6f)) (q (w 0x33dc24187870e4a 0x193430e879b1352 0x19441c987890456 0x1ee68688e90b86) (w 0x1ec34086430955 0x170c31b87951a1a 0x296a03dc3ad0f32 0x1e443d0874501f6)))) (q (q (q (w 0xc8c19f87890726 0x1a04328864f0c96 0x130a31bc6450f16 0x12445bf470f92ae) (w 0x149c5cc87930eca 0xeea38bc7a10f32 0x270417d85e30e1e 0x152438b869b0d2e)) (q (w 0x1c3e3d086870f32 0x1e544a08b590ae1 0x1e443d082c90e1e 0x1944327864b0f12) (w 0x19343cd86370b82 0x1e6403d8ca90c8a 0x19dc03dc3ad0f16 0x1c3e34a86168c6f))) (q (q (w 0x178c5988a8b0f29 0x228438786450d32 0x2f64654470f8f32 0x1c3e31b807b0e1e) (w 0x1c940dd86c31691 0x1e241c9829519f2 0x1d143ca86510c3a 0x1a5c2f18bc51516)) (q (w 0x343a1c9c6730f32 0x2a8445e87950376 0x13743cc8ab1078a 0x33e43098725089e) (w 0x1b0c59c47178726 0x2a2c3a287ad0f2a 0x1c5c30c85e3178a 0xe4c22784dd0f32)))))) (q (q (q (q (q (w 0x1c3c31b807b075a 0x18de32286968727 0x19343cd86c30f8d 0x2a2c3ca87ad0716) (w 0x1e7434586370bc6 0x1e2c03d870f0726 0x2d7a03dc799075a 0xe141c587650366)) (q (w 0x1aec3c5869b06da 0xeb62758b148727 0x1d141c985270d76 0x195c57a87888727) (w 0x2d6c1de8be30f42 0x301c3c7470f8f26 0x237c29d85270e1e 0x52c30089910f3a))) (q (q (w 0x14fc3b2878b0f26 0x1c3e3d1879109d6 0xe2c3b289931675 0x1c3c34d836d070a) (w 0x1e8c3c583930f2a 0x2b7a1c9c7910e8a 0x264429f87650356 0x13ac3008b150f2a)) (q (w 0x264c34d85270f22 0x57a387c37d0f46 0xd941b3805914d2 0x1c3c3a2471785a6) (w 0xeb2387c07b0726 0x1e6a1d6c6a90a4e 0xef432d8b5b1a12 0x1e4c38b87a117c6)))) (q (q (q (w 0xeb43ca89910a7e 0x1a642f1870f0dbe 0x13ac1c9837d0d36 0x1ec3d186010f22) (w 0x7442bb43938e8a 0x14dc29f833d0566 0x18043cc8a871322 0x16412985e30d36)) (q (w 0xeb634c836506ce 0x2c52387c4810775 0x1e8c3ca899b09e2 0x1a6c293874500f6) (w 0xdf41c983ad06fa 0xeb61fc85ce8727 0x11cc38bc0970891 0x2e641c386a08f0f))) (q (q (w 0x22f64e687e08f2f 0x1d324abc3170279 0x1f724cdc81f09d6 0x194432e87ef09d6) (w 0x1d4a4e6c7d50e92 0x1d2a503c74b0cba 0x122257ac80909d6 0x173a58ac0a50126)) (q (w 0x13ac38a4b3187ea 0x13ac3ab4b398e8e 0x139c4394b3b89ca 0x1d4a5a6cb3b0ec6) (w 0x215c5ecc84909e2 0x14b45bf4b4d969a 0x320632e8912982b 0x33e643684e70eb9))))) (q (q (q (q (w 0x34063b084e710e1 0x1a82683c0550519 0x34261da85370bd2 0x10a464c6b31191) (w 0x2746334d0b87ee 0x341e683829098cf 0x247a686c42d00d9 0xa42687c3af0dde)) (q (w 0x2292688c22f0452 0x64a689c3af0822 0x32e608b82d51972 0x64a68ac2d106cd) (w 0x56c0ef4d1782ba 0x345e68b81931a33 0x274e35a86af13a5 0x316a68cc15d1a31))) (q (q (w 0x346e1b38369049e 0x1e5268ec38d0fed 0x23b647687250376 0x15da68fc19d15f5) (w 0x51c1aa4d21950e 0x34962fb86b69a47 0xeea693c6350601 0x17dc4754d298c8e)) (q (w 0xdcc0d9839e91d7 0x414085895c9a57 0x7962c781e49a5b 0x1612010c4c50041) (w 0x354653458584da 0x261e4c386de8b1f 0x321a068c38d01a1 0xb460f4c87823e)))) (q (q (q (w 0x2e2632d8b88983f 0x34b259dcb3b17b1 0x251c3d64bd9821a 0x38e1bd80e2928f) (w 0xa7a3e1c0110f85 0x155c4a24ca788da 0x34b62a787a6928b 0x331a65ec10b1979)) (q (w 0x15445704cc783ee 0x1ebe2a887ae95c3 0x29da594c5511651 0xe2c1974a7787e6) (w 0x15362a68bf6865f 0x250a58ec9a31639 0x1a2c62249438bde 0x31160038c6697ef))) (q (q (w 0x912546c4b71519 0x7dc3cb424583b2 0x2e2e2ab8b8a8f2f 0x14925afc6bb16bd) (w 0x153c28e4c678a9e 0xc162a983049a5f 0x2d2213ec38f04f9 0x75c1004b49871a)) (q (w 0x155e2ab8b248403 0x317a592c5f51a05 0x1aec2b24c5f8be6 0x34c61c788d49a07) (w 0x2b7a699c6bd16e1 0x151c2b04adf8d7a 0x2b462a48ad09a6b 0x29a25f1c54f17c5))))))) (q (q (q (q (q (q (w 0x17dc5fb42d985b2 0x2ace2a38ab294d3 0x314235fc54b0d7d 0x346314bf783ee) (w 0x318e2fa8ae298a3 0x2d7a5a9c55116a5 0x29461a4b5f8372 0x24fe2a7893e986b)) (q (w 0x17a2698c6c11a61 0x115c66d4d3784ce 0x10422a4c5490782 0x205464f4cdb80b6) (w 0x34e61c886b6993f 0x2c0a69dc2b30679 0x52c64e4b038bda 0x1c5ba4d3d8a5a))) (q (q (w 0xb42d58c3a96eb 0x34fe20085d48b57 0x350639184570ee1 0xa34683826704a9) (w 0x35160fe82909a87 0x323e53c8c8f152d 0x351e2c885930c31 0xf726a4c1510ab9)) (q (w 0x353661a8d4b9a26 0x319a6a7c05d0d8d 0x354e2248d518802 0x1d026aac05914a1) (w 0x1ad457e4d578ace 0x356604c8a9495fb 0x1ee26adc10d0319 0x46c6324d5d8142)))) (q (q (q (w 0x25dc4b54d5f822e 0x29e40528aed00ba 0x1cd422c88389ac3 0x35962488c669ac7) (w 0x24c47b4d678d5e 0x28c04e86fc91ef 0x35ae29f869a9ad3 0x31926b6c0a3142d)) (q (w 0x46c1904d6f8022 0x4438a4d718422 0x35ce442800b001e 0x35d642c8d2d1091) (w 0xef45324d7790e2 0x35ee22787ae9af3 0x357c4bbc05d12ed 0x35fe20285d89afb))) (q (q (w 0x2a2216c42d00dd 0x82c1904d8180a6 0x361606683669b07 0x1a723e9c7d306cd) (w 0x2c3445e4d878bca 0x26245ed4b0d939a 0x14f454349898bca 0x362e2758afc9b13)) (q (w 0x9d26c6c6510fdd 0xb3c3e1406b80d6 0x364600881de9b1f 0x364e39f84591085) (w 0x1baa6cac57d0c59 0x28f422646eb8db2 0x3240af4a3d8146 0xd941b38301049e))))) (q (q (q (q (w 0xda402d815e9b2f 0x2bd43fb4d99987e 0x1e6c4e089ee95eb 0x33724f7c6b30f22) (w 0x96a66ec365187e 0x2f9212dc5cb07ea 0x28c36845cb8ade 0xa441578d8e8da3)) (q (w 0x444108808f0642 0x36765a685609b37 0x1c926cfcce71369 0x14c37e49439286) (w 0x368e01180cd1b43 0x19bc2d983930f3d 0xe2c3c586b50d52 0xbe43d183170646))) (q (q (w 0x13ac32d879b0626 0xc5c3a286510f46 0x1aa44a5865d0f22 0x19443d184eb0646) (w 0x19743c883170e8a 0xe2c3c582491952 0x18621c9c6df136a 0x16cc3cf894b9896)) (q (w 0x8ac3ce89c10cde 0x1acc35786a90466 0x195c32d879b0646 0x1d1432e879109d6) (w 0x8e41c987a3062e 0x2d060fa8b408727 0x2c6c1a58cbb1369 0x1e2c36f86510726)))) (q (q (q (w 0x34b21c9c3170716 0xe046544da589d6 0x32ac37f86489b4f 0x131c3cd46ff9592) (w 0x36a6673828c898f 0x1b7a6d5c0cd06d5 0xdf46d34dad8ca2 0x3341908da78416)) (q (w 0xb541c98c3f06d6 0x26d41c5878b0dbe 0x1e2c6d389b49b5f 0x36026d3c6df0716) (w 0x32a41578d690046 0xdf41c08a510526 0x36bc1c5878b136a 0x36860118da09b03))) (q (q (w 0xe4c6d38d810641 0xe2c3c5836b0dbe 0x16cc4a1878e9b03 0x1e6c6b48295055e) (w 0x1e7c32d8293051a 0xe046c7820b1b52 0x36b43d186a90f32 0x360436f82cf1b5e)) (q (w 0x250e4da838b0f16 0x360637f826d1955 0x36bc30089b514a2 0x234c1b282cf06d2) (w 0x1e2c36f89431b5a 0x29444da48d38716 0xb3c469879f1b3e 0x36bc4a1836506d2)))))) (q (q (q (q (q (w 0x234e36f838b0f16 0xe2c3c582490dfd 0x250e36f865111a6 0x367c148801b046d) (w 0x363c18d86fd1286 0xe4c3cc82cf05aa 0x234c12782490dbe 0xc8211bc38b0f16)) (q (w 0x82c1488da39b46 0x1b7c1c98ca91b3e 0xe2c3c588d30492 0xe4c1448da29b3f) (w 0x349a6d1c8d30dbe 0x6d4095866d01b6 0x1d14392833309d6 0xa4407981110566))) (q (q (w 0xe4c35482110642 0x1e3a06dc9b50dbe 0x187465a8647078a 0xc846cb81fd0506) (w 0x36c37e80cd02ae 0x1b7c1c987991b3e 0xd9c6d188d3049e 0x32d64da838b0f16)) (q (w 0x366c3a2833313b1 0xa4406682bf0dfa 0x2b2431a88c90642 0x1e7c4a185b303e2) (w 0x8dc1b38da3196a 0x9241c986a90f32 0x1e4432887a3049e 0x196c3cd89c10cba)))) (q (q (q (w 0xe2c3c589b50dbe 0x2324190423791a6 0x32a406d86fd019a 0xd9c6d18d110b92) (w 0x93c12486df0726 0xe2c3c588d3136a 0x36e2d887a30f36 0x344405189ef0f1d)) (q (w 0x36c16a8d8f0dfa 0x1e444e082370b62 0x196c328865d0f36 0x93c12486df0f32) (w 0x234c1c5878b136a 0x6ac1c1876481b7 0x1d1419982378746 0x339408887a3052a))) (q (q (w 0x1aa410883210ca2 0xdb44da86df0726 0x1e2c46980db06b6 0x1aa411b41118716) (w 0xa541b6838b0f16 0x1b7c32887a30666 0xc7c08382910e8a 0x93c08886fd01b6)) (q (w 0x234c1c5878b136a 0xdf465442378dbe 0xe2c3c582490416 0xaf2464c6df11a6) (w 0x6ac096866f0062 0xe0c1be87651952 0x1d14142833309d6 0xc840798107046e))))) (q (q (q (w 0x1aa432887a31192 0xd6c12486df0726 0x93c08886fd01b6 0x234c1c5878b136a) (w 0x195c36f865d0f22 0x17422440318dbe 0x17b43cd40db80aa 0x1a4c2b586808223)) (q (w 0xaf619689d4846f 0x1d321c9c37d06cd 0x31e2464c38b1316 0x30b43a48a070c9e) (w 0x24e40ca81c70e42 0x1d144a083c909f6 0x1d540108abf0aa6 0x1d6449b87ad0eb2))) (q (q (w 0x31ea469caa70f5a 0x1d1a4a1c4c5023a 0x2c3ac800f0022 0x2c38e49d58eb2) (w 0x276643c8011001e 0x27be008800b03c1 0x44007800b0f61 0xe2c1ab4c799076)) (w 0x17ec2fb888698f7 0x349e4778018996b 0x6cbc1470ee9 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,95663820357678),(16,778327),(24,10603716638),(26,1026942225639629000),(28,65289410570967669760229511),(43,69521130771167260804972683),(52,797222905616375946),(53,4787153802823830210221431613161610),(61,1121528809910419486),(86,8965964399367460831366),(104,14564114495),(109,114363102224523),(112,64383048328715367900954771),(113,8117409665079062012051),(136,1035914783298019358),(151,544759207414955676838149693580),(153,6899902026121131114550),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,1859767),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,194620672491619),(256,2089335797133173826439968242941962),(259,1099001468609331356),(260,10847144907794660253702),(267,819754099772031030),(268,1035929631336022183),(269,1035927981128999046),(283,75264192573692292235722913),(290,163425616307353245215308726278),(291,10994736874783114616842),(296,102266259734699),(297,95669055742090),(298,102266125508746),(299,102266259726474),(301,8855486620551492485288),(311,544755278406032920444406988938),(318,495422350444281870),(320,3800457151388492054542),(332,14905419600110645796898),(335,1121528814205796553),(337,15089945614031377539106),(339,1085495067505434827),(349,131953275027600),(350,4464503913093844484121),(358,11289920815357093109778),(364,1099011912359174291),(365,837769598330101906),(366,1089973376620331187),(367,1089971177462849682),(368,1089973376620322962),(373,21270102386402460536704071311141961794),(374,38690090808142421167611936),(386,4243161012903637934105),(395,12416393279),(407,576493191453474841),(408,123617129618052972596756514),(414,8892375604000980631728),(419,136351858475160),(420,427872754080153617),(457,102816485359770),(470,1117024664621359272),(482,1085492868750647503),(483,12027736546106405347334),(515,8301953677456122576942),(517,262466865186225991416331452422),(523,338961285152703897763948327295278269145246),(524,1085485721589465289),(534,1067447680156934282),(553,38689205319405182030258208),(557,1062974870949298376),(564,1026937277300465809),(567,1035947225669755014),(582,2028466291749516060052333485178886),(587,2312442310028077872559061452996626),(597,8892357587952868196564),(611,599232498078472524454871580702),(617,1013430876330262673),(619,1094478076094660755),(630,1040449725382910156),(640,1121521666105204940),(651,4722803380417313636369),(653,614086269680446730454357508248),(676,33249260505578484384784401),(678,67077592064031),(683,396364600662286361),(686,824246703410593939),(687,1117015867454570701),(691,3579064710501799034897),(701,1022377595532795974),(703,1982691),(704,1884387),(705,2271889873848535090615370251567138),(706,15906513073),(707,37178785752499914044407826),(709,1639371844329504812),(711,133055739748507),(720,932353985255563403),(721,4058752127206894788655),(725,128106460790951),(730,968388282987151561),(731,1675403390463148084),(732,7301964596778011540718563023716422),(733,1121528814205984944),(740,1117024664621465768),(741,69521536640073127620591777),(742,1117020816129196200),(743,1117024664621220008),(751,1094477525197996179),(752,8892371093803075444872),(755,594267438372170602137740836889),(756,131957301805228),(767,122105640351707897185026094),(772,720663361621205127),(774,4722875446807511826479),(785,414381198463688735),(795,136905037152437),(796,53332220182559),(797,1675405039931916340),(804,1117027414004367540),(817,113808983597127),(819,5030634338326197125454892157722824),(828,842274847291981996),(863,508960090113040416),(866,14351864145614343323654),(867,8486466158039661658246),(868,2312442300355490579888528234397714),(869,14942159955973048975366),(870,14315123789751604543522),(871,15089887040847405711394),(872,1040445326933483655),(874,3186967),(875,14499591230488700059682),(876,14794739135668052885538),(877,14499591248083033849922),(878,3187043),(879,12215107647),(881,2028384577127457100133599765872650),(883,3186995),(885,11695686131284848214050),(886,80273610948675),(887,1026944424662892697),(888,3187015),(889,3318087),(890,14942313105852063088706),(891,15052993570294320398402),(892,3318105),(893,1117025764669882573),(894,711649014735487006),(895,9150675063623774535852),(896,576527279736946713),(898,64683471917113263037997073),(899,1035908187906162790),(900,1089951383434608754),(901,1080944184179867760),(903,8892357580805304320145),(905,702641815480746012),(906,1116972981198831736),(907,936862535503962257),(908,13761568335255637671942),(910,80273610948714),(911,396364600662482975),(915,4243165518152532975645),(931,684627416971264024),(947,1117025764334338260),(962,122408203798455938494070850),(963,1013423729169260689),(971,1099008064873668765),(978,430846659170219523820350717984),(979,4243174525351855054870),(981,3793261258953570530098275106111542),(982,1835103),(983,3948067152569081397327),(984,927821796849270862),(986,963869287847886934),(988,1085481323139809415),(990,9150675061427435962580),(991,8892375604000980705456),(993,1026919683100868776),(995,4722915980854969483326),(997,4722861937658837033022),(999,36876185524866912287866959),(1001,6936818042713322913963),(1009,5903674262249538740366),(1101,95667176218673),(1102,126457662546031),(1103,60480119693347),(1104,125359158403281),(1105,113813010628689),(1106,113813011112078),(1107,3948026620171965292614),(1108,131956831797359),(1109,4722645736836022140945),(1110,4058747620858488348719),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,4722875423716156899345),(1114,8264979067335235330075),(1115,1026940026482163865),(1116,4722884457306241327166),(1117,12215238719),(1118,9150593984535890436142),(1119,4722803380417380745247),(1120,544999333096251417),(1121,4722861930511809888315),(1122,4722915984153504366654),(1123,66524144877606),(1124,819743103312715800),(1125,1026940026280878283),(1126,8412692695292820635790),(1127,896268008799526994),(1128,7711315536895518900256),(1129,121506236194840),(1130,4722875423716157022240),(1131,1080949679992873053),(1132,1080949679992578107),(1133,114363101986887),(1134,932333094467477639),(1135,1523835),(1136,12483739711),(1137,131956831281259),(1138,36875595084923771172569119),(1139,1103452285570842680),(1140,1085491220020134095),(1141,3947882487389555646478),(1142,123155906691105),(1143,12483674175),(1144,38690090776634818042658848),(1145,544965794837291033),(1146,1094477525801844870),(1147,1013406134097330321),(1148,968374535870169230),(1149,4722911480553876947000),(1150,596757225119620152176533700742),(1151,16375980203),(1152,1085497268139466959),(1153,576493740873744415),(1154,1013424278857842841),(1155,1085491219751624864),(1156,1013428124329910414),(1157,932332543839166510),(1158,4058644027621698166801),(1159,5903674260600472125494),(1160,932341340871843994),(1161,963850593868234838),(1162,64683988425961073888247894),(1163,8302003194510626160776),(1164,55011991501149145550733358),(1165,55011991514685236757053486),(1166,576493741612072992),(1167,1085491219751575712),(1168,123155906568222),(1169,4722803382616404000799),(1170,14362591327),(1171,123157785616442),(1172,15033442394),(1173,80273610948698),(1174,707150362641645626),(1175,1008886590141939808),(1176,837749804301860922),(1177,6862904954082770862138),(1178,16617053857906804222948496783695994914),(1179,1026944424931369167),(1180,1026944424595808416),(1181,977395482241892553),(1182,1026944423991443609),(1183,517964540790104138),(1184,125359426871496),(1185,7932816107608877383704),(1186,396364601467789343),(1187,963858291455942747),(1188,842261101920100502),(1189,596757223126894354574133182506),(1190,8264857495984155508782),(1191,1026944424327389391),(1192,117661569892447),(1193,117659958763574),(1194,15369683039),(1195,7969714099905612644415),(1196,1876188),(1197,7896026205551691227270),(1198,819735405792378934),(1199,792729753295634571),(1200,1117010361103884343),(1201,1117010367546572857),(1202,9150593984536427307062),(1203,4464539938042035830801),(1204,1117015865104793657),(1205,932341340804694166),(1206,932333094467485835),(1207,932347937941610635),(1208,932341891634380959),(1209,14315123807345938333762),(1210,1876156),(1211,7490202348875288789131),(1212,788217906391629963),(1213,720663361889706131),(1214,842261101920067731),(1215,716150965162065966),(1216,842260551895662682),(1217,788217356300238987),(1218,842269348257251467),(1219,100065155334207),(1220,9150675064173530349741),(1221,102816552321087),(1222,4722803382616874156064),(1223,1085492869623161041),(1224,8302030243596516327454),(1225,136350046101534),(1226,36876480672772091640733722),(1227,136353804197974),(1228,8302030243598126940214),(1229,9150422813659485626426),(1230,16644833409),(1231,134156526518476),(1232,69519950030899164897984651),(1233,119309226336310),(1234,131951999442974),(1235,1040432130981970062),(1236,1035941174596984862),(1237,1089997560506671187),(1238,113260301770782),(1239,1035930179346415677),(1240,1089973374874959933),(1241,842269348726947979),(1242,11678236735),(1243,136350046027871),(1244,576491541850488863),(1245,783706608773414958),(1246,121508115734677),(1247,1035945575864721494),(1248,1089957978155278366),(1249,932347939015483531),(1250,74962293209726508034556072),(1251,16107036775),(1252,132505715417264),(1253,16107552879),(1254,783709904019308590),(1255,123152752181295),(1256,123156980162656),(1257,3948013104425213616154),(1258,810742502202212376),(1259,1040445877024571527),(1260,98967590600810),(1261,36876480528639309231087642),(1262,968361341596418201),(1263,136351858475181),(1264,846779546565034131),(1265,4722803366122387603485),(1266,833263249520951440),(1267,842270998531358858),(1268,1035927975893524519),(1269,8486322025257252348046),(1270,65289669010057027776749704),(1271,8412526040113959207050),(1272,9187505493132019638479),(1273,7651246166),(1274,102816753819802),(1275,508958988453543953),(1276,131953073455153),(1277,4464621029226829250616),(1278,132505110683753),(1279,136353267253343),(1280,15369633904),(1281,977373487780929670),(1282,8053899350),(1283,83568655515672),(1284,136346555850807),(1285,16711041110),(1286,136355750281302),(1287,8053997654),(1288,7651115062),(1289,806178421851078678),(1290,4169401061505165950993),(1291,936862532081139847),(1292,36573806500493921026777110),(1293,1040445877024710791),(1294,837765749099577482),(1295,52896777140706607632973856),(1296,851250702478409760),(1297,797207506949963808),(1298,8855450584058294812829),(1299,136349642858551),(1300,36876480744837932821069866),(1301,8707854061786857488466),(1302,3800308533151081553942),(1303,72846340947973834312122568),(1304,837765749099683982),(1305,932333094467453063),(1306,1103452285570973752),(1307,72846488503903778604712080),(1308,4722911452513108885536),(1309,96218408665131),(1310,932356185352691847),(1311,4722645738485893562397),(1312,427874403951575069),(1313,4243030392569445408806),(1314,66495642990271411838713888),(1315,614090803521065516708879917104),(1316,8744306190573187645514),(1317,65977879126102),(1318,123153356161078),(1319,16710811702),(1320,792729753094414482),(1321,1117027414004408500),(1322,33249260347934903160397838),(1323,252231819058208793),(1324,252231819058208790),(1325,4243030392569445408790),(1326,15839494325),(1327,120958024523918),(1328,103915594293390),(1329,96218677321870),(1330,436897548205604886),(1331,36876480744838482845556810),(1332,486447590205251631),(1333,1085497268072218825),(1334,1044962122311188519),(1335,851250702478344224),(1336,554659705377782681868703023247),(1337,932336942758183047),(1338,4722911482203815600184),(1339,14564319433),(1340,936862535503962271),(1341,968361891486474387),(1342,1026944424595816648),(1343,74962293209726508034818248),(1344,8744306190573187448874),(1345,1103507267595632840),(1346,1103505618529591456),(1347,1026944424662982860),(1348,1013430876397363357),(1349,1121521666642092236),(1350,8412710712440176369806),(1351,1116994424494465176),(1352,851282596168302748),(1353,4501528034769327579191),(1354,720663362090942603),(1355,932356186829086879),(1356,1085491219147604166),(1357,963870935705796703),(1358,15369617503),(1359,927821796849270879),(1360,1085492869623087313),(1361,720663361889640587),(1362,113261912252470),(1363,113259898986520),(1364,9150598488137598763160),(1365,14362984543),(1366,1094477526070542490),(1367,123709823721632),(1368,15839469781),(1369,53332421574685),(1370,136905507045596),(1371,34760196392146287500435482),(1372,963856087936098331),(1373,95665162469422),(1374,117659421892654),(1375,117657945497624),(1376,131955757547615),(1377,1013397337668722827),(1378,8597119600884155211944),(1379,436900847076180000),(1380,134156526256300),(1381,576493191117930525),(1382,67623992098848),(1383,1013412731167121555),(1384,436896998114123801),(1385,544969643799281696),(1386,4722803380417381130272),(1387,549501284328915006),(1388,1121528813870252208),(1389,134156258123989),(1390,132505110650929),(1391,72845455022300008533983257),(1392,3948017612972643049501),(1393,36876296263881448235851818),(1394,134702725243050),(1395,8301958174457740894356),(1396,4464621029226963206169),(1397,70427603630808318149271692),(1398,114363102093451),(1399,136905037152469),(1400,936862535235395729),(1401,716156463458951310),(1402,9150548930945954291766),(1403,5866758253904959512715),(1404,9003001970261188083744),(1405,38689205319406831901343773),(1406,3800425643785434161174),(1407,57128644842754463595454510),(1408,71636972226331059244212372),(1409,544997684231815238),(1410,1121521666642018464),(1411,932332544376094859),(1412,8892380109248801398926),(1413,4722911475605067718681),(1414,614082943437090065134238744622),(1415,9187564037178396377293),(1416,824246703410585742),(1417,932333094467453073),(1418,72543260834744847966658703),(1419,114363102478471),(1420,1085491219147604103),(1421,102816753819818),(1422,62569327575904597452873782),(1423,133605428265141),(1424,8486466158589753508040),(1425,1121520017039089872),(1426,4722884455656772460606),(1427,36875705900513246224801823),(1428,4243215057748501389391),(1429,130307229155533),(1430,6309335972843594014818),(1431,289712427268365160154757873716),(1432,1117024664621293736),(1433,133606502006965),(1434,5030567472635424364516660964868128),(1435,5719040153687721467986),(1436,74959009283906837427200087),(1437,1008923974476701785),(1438,133606502310101),(1439,123709354016928),(1440,131954013315253),(1441,1099008066753142984),(1442,1121528814205984976),(1443,544969643799085081),(1444,576490992094674969),(1445,4501442453732627988506),(1446,1117015867252736089),(1447,74962293182703809416765640),(1448,391843957598208031),(1449,576519582283063358),(1450,14429929535),(1451,4722915980854365380670),(1452,1099010815867715793),(1453,114363102494918),(1454,1013405584475693119),(1455,544988885387018265),(1456,1121528263376281804),(1457,846779546229530781),(1458,896304297448423559),(1459,7895990143215137570841),(1460,544757696257681158551681302668),(1461,123708816728209),(1462,95669055742095),(1463,601701730873113600380110192774),(1464,72846488431803294082859040),(1465,302092130261716851470801526863),(1466,102265051635847),(1467,4722861937658836795451),(1468,72846304018449742578434192),(1469,1085491220020060320),(1470,4501528034771005661266),(1471,3468402267056396263453),(1472,3948071662766516789327),(1473,1049465171377447046),(1474,69521130771167260872106184),(1475,8486466158589753524424),(1476,127008626122806),(1477,544983389170819097),(1478,6752292044734167334958),(1479,134155184070813),(1480,833236303968862240),(1481,4464621024824554364945),(1482,549499634189058110),(1483,100063813263414),(1484,125359158263965),(1485,1117025764334338265),(1486,113261912383542),(1487,846779546028163211),(1488,132506990485703),(1489,132506990485680),(1490,797207506815770656),(1491,932356186829086859),(1492,1080977166776803345),(1493,4722803366122387603487),(1494,8929034874177625145458),(1495,1089975025887764626),(1496,8929066404872709161106),(1497,846779545692643467),(1498,8892357587952868163744),(1499,8892357587952868188320),(1500,6715331001493094449206),(1501,534854176828936409132123234440),(1502,6973711534709032681518),(1503,33249408066022474269712398),(1504,72541969292404120653070368),(1505,134156593627341),(1506,1121521666105114777),(1507,136903963140277),(1508,8929070911221921120426),(1509,1013427025824710702),(1510,6715330993793694294070),(1511,120960037912749),(1512,436900847076179993),(1513,8892393620597372199057),(1514,16376365229),(1515,1062974870412394684),(1516,716156463526002742),(1517,134156593365165),(1518,932332544577454225),(1519,1116992766971658265),(1520,932333094467485841),(1521,517963990832963654),(1522,8486479672687237652682),(1523,1099008066753077457),(1524,112434602770209682158682194),(1525,9187559537977016811720),(1526,38689205319406831364472861),(1527,94018647244934),(1528,4722803379867624931353),(1529,807167736690852362737047683144),(1530,1008927826257715356),(1531,9150670557827942441133),(1532,450658839430619424624453533712),(1533,14315123789751940145186),(1534,1026944424931295389),(1535,851283146058317978),(1536,102816485294234),(1537,968376734960574611),(1538,8892393618399490089148),(1539,36876185524866912287842330),(1540,100063007858742),(1541,4501442453182267760666),(1542,819708464468508697),(1543,1121528814205870288),(1544,927841586246377526),(1545,1049465718582927530),(1546,3579091738697908314141),(1547,792729752825897095),(1548,1085463728873414798),(1549,932341891634348177),(1550,119311374639250),(1551,109413622153383),(1552,8486322025257252274310),(1553,134155184021683),(1554,1040440927074992270),(1555,1085463728604979342),(1556,1013397337870123150),(1557,1013412731167154318),(1558,936862535235526815),(1559,8117414157133615882380),(1560,932356736584630410),(1561,14765400237),(1562,932353986262196362),(1563,74962403921707350382526642),(1564,896316391606640786),(1565,1049465169229701254),(1566,1040428282691272873),(1567,103366643761299),(1568,1085497266528559277),(1569,9003105606939358675090),(1570,7933036814229268979851),(1571,8523422706478744199367),(1572,1085481323207401670),(1573,8744306190573187645482),(1574,6936818032816711483543),(1575,36876296263881447094837295),(1576,8929066404873044705419),(1577,788217906391597191),(1578,4722645739035582267417),(1579,427874403884441625),(1580,6899906535768877908119),(1581,98416425255046),(1582,69520097636387947350704262),(1583,517972787932479526),(1584,38687913889675890307342361),(1585,4501487493027436552234),(1586,788210208669253766),(1587,4501415429385480650778),(1588,788217906391621767),(1589,36876480744838482845556778),(1590,968361891486351495),(1591,576493191117905937),(1592,508958988453486609),(1593,8265082711149895884847),(1594,788217355763310608),(1595,62265952296756033513513011),(1596,927840490828922958),(1597,549472143847800858),(1598,614082943732089349876553744416),(1599,65289410746611903719719060),(1600,824239005419749462),(1601,36876185380734129878220847),(1602,1121526065225498841),(1603,824246153117778006),(1604,963870386017198219),(1605,64683287310041693490118688),(1606,427874953908846624),(1607,596756620066319953411897024646),(1608,8412728726288862544029),(1609,716156463526002778),(1610,8412526042313250930856),(1611,68917073748276913007493262),(1612,8412647630706022948959),(1613,846779546095444141),(1614,36876480686282890522845210),(1615,837768498281513018),(1616,15839232093),(1617,846779546095444138),(1618,14429921343),(1619,1121528814205788361),(1620,810742502202261534),(1621,1117025764334076084),(1622,846779546699489450),(1623,824254950485901447),(1624,851276548451590279),(1625,842260551761551502),(1626,15435948079),(1627,1040428282691043463),(1628,56524034363536646295732371),(1629,101716571013289),(1630,87421443252359),(1631,8264857502583775559738),(1632,3579078226248483471389),(1633,8929066404873380405418),(1634,121510397894802),(1635,1117025214175502509),(1636,788217356300238983),(1637,842269349196808334),(1638,1013397337601654926),(1639,792729753027223687),(1640,788223404620783751),(1641,846779545893945483),(1642,1121520017038639257),(1643,963870387493060671),(1644,136905507045564),(1645,13691871387),(1646,9187325328253854843050),(1647,102816485359786),(1648,1026944424327389329),(1649,833262699832221838),(1650,96768768532615),(1651,8892141388779454971934),(1652,8265100726655300206736),(1653,126456051843135),(1654,819754099772031039),(1655,1085497268139139241),(1656,752189109372567687),(1657,1013431425616298014),(1658,6862981525173181964454),(1659,102266997956777),(1660,1008889886528970839),(1661,65289410570967669760229521),(1662,133051511169054),(1663,436883252473888800),(1664,8929233021562488823895),(1665,4464548966684519170080),(1666,136905036882101),(1667,96768768655499),(1668,9003092095590183960748),(1669,941344690761965702),(1670,1067447679351627914),(1671,8892357587951592669337),(1672,128104850071694),(1673,113812943519882),(1674,846779546430816403),(1675,6899834472126385078406),(1676,842264950210781318),(1677,6936818041062713122950),(1678,117659958689855),(1679,38689205319406831901335581),(1680,8412728725739174199456),(1681,36874525164759746403885085),(1682,4722915980854365241391),(1683,102266259095598),(1684,1103507266723184821),(1685,4722803366122320429085),(1686,517963990832963606),(1687,4501419935184466886730),(1688,62126165450784),(1689,72846488431799445792161824),(1690,4722803382617142657056),(1691,131957301805227),(1692,576527829895462943),(1693,72846340947976033335107729),(1694,36876480686282340498366493),(1695,7489927593561005318242),(1696,7600761199081552486428),(1697,1067455378080784550),(1698,96768768458791),(1699,16175112368),(1700,824246703410618515),(1701,69521130766659259036942470),(1702,569517103240364572985693126790),(1703,69521130766643865874161798),(1704,7489927583114235363354),(1705,515045623493308057539496787994),(1706,792729752087707787),(1707,614061785242710218238216101920),(1708,788217906391654539),(1709,824246703410593945),(1710,1085481323139948679),(1711,6752296548333794738314),(1712,7674777880403098460299),(1713,8265069165717538734161),(1714,4501523517975896342554),(1715,4243161012353009967130),(1716,7637740263321761865758),(1717,134155519623325),(1718,936862533691826311),(1719,564555066033151200969620537478),(1720,6789226075725204021383),(1721,1116991675178483832),(1722,8265105178570498179094),(1723,8929233055646141317142),(1724,896269658066968598),(1725,7711220964601677668431),(1726,7490202348875825733774),(1727,36876296268389995665547306),(1728,9150675063623774535857),(1729,6789226075725204103318),(1730,846779546229465235),(1731,132505916637357),(1732,8412728729038313152669),(1733,36573806464478319221088278),(1734,100616991866926),(1735,8412557571359201657000),(1736,68915413320611904489603206),(1737,8929151952371149840465),(1738,4501523526773063172146),(1739,702611023852724251),(1740,7490224873471770607772),(1742,5030592243526353851597226603413536),(1744,5829869268257387700254),(1746,4464630029828476837910),(1749,842270998262898835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23aa5c0c57d1701 0x15f45344d9b8716 0x367e594881694d3 0x276a6d1cbc50d01) (w 0x53c6cb49db8d0e 0x203c594880c9b2f 0x369e40e88171022 0x188a33ec67d0d31)) (q (w 0x8145214da9880a 0x8e41464dad872a 0x139c1824daf83fa 0x2d443fc87fb0e96) (w 0x1ae12b806a9b63 0x206212bc07f1085 0x1d4a6d9c6870d06 0x1ada6dac10101ee))) (q (q (w 0x14b44954db78d76 0x24ba6dcc713125e 0x36ee00780110016 0x36f60d881ad0e41) (w 0xa3a521c38b1485 0x36fe003802504aa 0x37060a5814f0ec9 0x370e2a885530f1d)) (q (w 0x89410c8dbf0435 0x1d2c07c87f68433 0x3c0094dc59b6a 0x36ee4348dba9b8f) (w 0x3c008800b0e0d 0x445d64dc990ea 0x372e2758304975b 0x373640482051119)))) (q (q (q (w 0x18726e7c7ad0d6d 0x4041864dd188ea 0x37561c583549ba7 0xe726ebc1af0739) (w 0x26726ecc3290342 0x17ac4374ddb8c8a 0xa6c4dc4ddd90da 0x2a4e2488a929bbf)) (q (w 0x37526f0c3910061 0x10a6f1c791028e 0x221a058c3f70162 0x10ec21c83c1080a) (w 0x200c10288869bcb 0x20fa13fc27f11d6 0x225a475c5fd0bee 0x1e6a6f3c6c10d7a))) (q (q (w 0x31e26f4c75b0342 0x30626f5c33f0682 0x17e421d4ded8126 0x7144824def8782) (w 0x2a3e0fa8a8e920b 0x1dca00ac0150259 0x214a6b5c3731ad6 0x17946f8c8510bd6)) (q (w 0x37d610682909be7 0x37de08680a50321 0x31a46fcc1531225 0x37e66fc818e9bf7) (w 0x554626cc4d0319 0x114e27784529bfb 0xe7211dc23b04f5 0x24c61544ef92c6))))) (q (q (q (q (w 0x38060aa8bdc9bff 0x244a51dca3b0bad 0x18a442a4e0382ae 0x5540e08c4c9c0b) (w 0x38260a8897a9c0f 0xa3a705c093031d 0x28c50e4e0d813a 0x38460a98aa29c1f)) (q (w 0x244a709c2891a2d 0x192c2774e15813e 0x13be1c584ee9c2f 0x1ed270cc38b0739) (w 0x1ada70dc2b1055a 0x11cc2bb4e1d8716 0x38861c58dce9c3f 0x15dc2b9853919c1))) (q (q (w 0x38965b586ef1c47 0x258a713c7310ee6 0x10142ea4e298c96 0x66c71388489c57) (w 0x21340ca81a70346 0x15da713c1a10ea6 0x38be2388e2d838a 0x6bc3a98e090ee5)) (q (w 0x2643988913036a 0x38c60ca8093013e 0x1f8a719c0591225 0x5146ea4e35820a) (w 0xa3c6728e329c6f 0x37ec3b94e33819a 0x3340da81af0ea6 0x38c40ca8191031e)))) (q (q (q (w 0xd5c6d7830c9bf7 0x38e6691877286af 0x38ee2f68653109d 0x19b263dc23918f5) (w 0x192c6ce4e3d969a 0x2ae46ea4e3f8f5a 0x39061c58e169573 0x30b2721c4650ddd)) (q (w 0x194c4df83dd08e2 0x213471d88531a1e 0x1d4a71dc1c518d2 0x17b44f94e4598aa) (w 0x18841588e4790a6 0xe141c387b49c93 0x21243618e409c97 0x17844274e4d8396))) (q (q (w 0x21442fa85f3106a 0xc045cc8137026a 0x190407382bf0d36 0x393e0e4884d03ea) (w 0x1ed41368cd918f9 0x1b0c14a8e491c9e 0x20d2727c1cb1092 0x350c10c85f50bc2)) (q (w 0x22cc42945e190a2 0xc8c09b81350bc2 0x1a6c34c83011732 0x21340fa864101ce) (w 0x724398880f0716 0x4d60e588490d86 0x4de34e8ba31731 0x21346f888b38bca)))))) (q (q (q (q (q (w 0x17cc107884e9ca3 0x4dc729c8511a86 0x1ed47238137909a 0xdb472781351ca2) (w 0x1884407838b1c9a 0xa5471483a0826b 0x3936361880f0716 0x393e407836d1c81)) (q (w 0x203c1c58b7710a1 0x1eb442481350d86 0x2e4418041358396 0xab43da864101ce) (w 0x392c14a86a50716 0x2dde3108e471c92 0x26fc34b863f0789 0x18645d185bf1732))) (q (q (w 0x391c4268e530c36 0xfdc30e49bf8c42 0x27242f08b9187fa 0x1a641808b991c8e) (w 0x1ed432080e70d36 0x2ddc4df8e4b1ca2 0x1786310880f109a 0xac442986c11c81)) (q (w 0x21225bbc36d1c96 0x1a6c723c53f1c9a 0xab415887b50c82 0x1a6c31e8c7c9c93) (w 0x214c72386c1052a 0x203c1c58b771c92 0x50467280a896ef 0x2a841dd851508f6)))) (q (q (q (w 0x8d431f8d07078a 0x2ad411982291a22 0x186c30c8ba30d2e 0x1bbc2b94515909a) (w 0x258c35e8bab1092 0x14542f1864b141e 0x1e44407838b109a 0x2e8a28ac36d0c42)) (q (w 0x14545cc8bab8d2a 0x203a28ace4b109a 0x1b047274c7d9c82 0x4d45bb851510a6) (w 0x50c06f81228a2b 0x272401f8dbf0282 0xeec3da8d4319ee 0x1a7431f86410bc6))) (q (q (w 0x33de42688b30d36 0x2494424868d1729 0xe2c67b853f108e 0x1b0470e4b95901e) (w 0x214c42389250d1a 0x17845bb8515172a 0xe7a09ac80f026a 0x14561c588490d86)) (q (w 0x30ea2f0c68b1c39 0x1af45074b77804a 0xdcc310880f1c82 0x4d640781350ee6) (w 0x2e563b983731c81 0x212261dc68d1c39 0xa54194838b19fe 0xe2c1b6839899ef))))) (q (q (q (q (w 0x33fe14a87f70652 0x18f442b86bd0741 0x33dc29f8cff0d36 0xa543fb83290716) (w 0x1dcc1b9839899ef 0xca41c5829519ee 0xe2c5104cf78fee 0x288642486c3101e)) (q (w 0x1fdc3a983291c31 0x18f4460885699ff 0x21243a987f70c6a 0x1a6c2938e3e9183) (w 0x21243618a211182 0x23063fb87530652 0x33fc35e864b10ad 0x1ed2510c80f06da))) (q (q (w 0x350a71fc9bf1ca2 0x22cc19e87b50452 0x8a629f869d109a 0xe2c35b83510615) (w 0x1af471f8cff124a 0x1a6c31e864110ae 0xca4460853f1442 0x1e446e28cf70fee)) (q (w 0xd4640781350ea6 0xe2c6ec86a306ad 0x1dcc1b981470652 0x1d4c6e28cf706a2) (w 0x1e443fb880f026a 0x213c2f98850826b 0x1ed21abc20f06a3 0xe82460ce4b163e)))) (q (q (q (w 0x253c2b84a218d82 0x145614a8514963f 0x15e472586131809 0x215c42985110562) (w 0x72c48e86bd0d82 0x145614a884d0a2a 0x37c2253c4a70c75 0x17b4502463b855a)) (q (w 0x18ec3da82b110a6 0x258c195869b0c8a 0xa543fb838b0742 0x153442486c306da) (w 0x18ee42a86871092 0x3872602c5f510a1 0x2a8267bc8550d0e 0x15e43da8d6b0c8e))) (q (q (w 0x214c28882ad0562 0x33dc35e86c110ae 0x24f441a8951180a 0x21341b6863b0396) (w 0x72c49e463b8f22 0x254642687ad12a2 0x392a28ac63b0a29 0x18ee34d86971ca6)) (q (w 0x392c34885c30c31 0x22cc09b87b499ff 0x4de322884d19fe 0x22ce2f6864d109d) (w 0x18ec459813710a5 0x203c1c5839d12c6 0x11b430e41378d4a 0xeec41a884f0b7a))))))) (q (q (q (q (q (q (w 0x214432385f50be6 0x213472985e30f6a 0xe84301866a8c77 0x1934352885712c6) (w 0x18ec42985ed109e 0x18d4407838b1be6 0x4dc1b6869b0d3a 0xd042e186808c07)) (q (w 0x212442b88530a22 0x33dc36186bd0d82 0x18ec725869a8c77 0x190c67f82288c77) (w 0x212442b88530c8a 0x33dc36186bd0d82 0x203c28a89510c76 0x203c28a86030453))) (q (q (w 0x1a1c6f14515826a 0xdcc3fb88550592 0x1dcc1b98d228c07 0x1a1c3c8838b0a2a) (w 0x1fdc09a88550592 0x1a945d24515901e 0x18ec09b8e388c77 0x1e44407838b0d56)) (q (w 0x8a209bc5150582 0x2a4231dc13718fa 0x18f455a869b04e2 0x18ec3b9860309de) (w 0x8a2277c80f0a2a 0x1af442b81370c96 0x13bc3518e3909de 0xb043c8880f0716)))) (q (q (q (w 0x26fc46041378a2a 0x72468642299ca2 0xbcc0bb817b0d42 0x3406980cb03ea) (w 0x1a6a16ec2e105ba 0xdcc3b982dd0c5e 0x203c28a813706da 0xb2409a8854826f)) (q (w 0x4d63fb880f0582 0x3714194838b0615 0x4dc3a987f70f22 0x239209bc80f026a) (w 0x1e441c588470d1a 0xb862e0833c85bb 0x13ca277c9410a6e 0x21542908561091e))) (q (q (w 0xc9c0f386f90c96 0x1ecc42589630656 0x1a341f081250fee 0x118a247c6c3029e) (w 0x1c0c12382a5080a 0x1b6c37281e70546 0x128c20a86f50dee 0x14842b085630092)) (q (w 0x123c1d083590c46 0x2124346814f0d86 0x2e6429f884707c2 0xdc41b9836f0ee6) (w 0x2134425882305ba 0x1e4413b838b0f66 0x24d2024c9250a4e 0xc1c2b083710946))))) (q (q (q (q (w 0xcbc1d084150a42 0x188c36185631bb2 0xf84424868d029e 0x208c5cc853f108e) (w 0xe2c3d9884d1096 0xd52123c3290a4e 0x1dcc1b98147159a 0x1d4c6e28329048e)) (q (w 0x4d409b89250092 0x1e443fb880f0716 0xaac15788c08093 0x8a44df8e4a826b) (w 0x1e447138048826f 0xb2472688548093 0x51e424880f0fee 0x21541c581370d6d))) (q (q (w 0x4de40787f70592 0x4dc0a38e3b0d6d 0x1fdc16488550716 0x211c4a3880f0d1a) (w 0xe2c7228049037a 0x5da09bc7f7101e 0xd5c4898e4b01be 0xa3c146809f0132)) (q (w 0xd541a981450472 0x211c34681bd0716 0x203c0248137174a 0x63c0828914826f) (w 0x4dc35b4147831a 0x6f4423868d128e 0x3914024880f0716 0x4de3fb880f0716)))) (q (q (q (w 0x2ed4114c5070ae5 0x215c42981c1048f 0x1b0c35e86c11092 0x38dc0bb42a3909a) (w 0xca41cd42dd81ce 0x1a1c16482dd0ea6 0xabc42a8e4b0f6a 0xe2c14a81350556)) (q (w 0x6546fd87310546 0x38d46348df8826b 0x37ec398809305bb 0x1241518137032a) (w 0xcbe719818e860f 0x1d4c0dc884911ee 0x1cc40498195060e 0xa8c09b81351bf6))) (q (q (w 0x4d640787f70092 0x4de0de80a505b9 0x51c04c81511225 0x51e0de8c6905ba) (w 0xa8c1c58c050d6d 0x211c4a3880f0d1a 0x12409b8835037a 0xb761c58a22826f)) (q (w 0xc1e3a983290546 0xd4e0e0851b0ae5 0x18f431f88571c7a 0x290a1aac69b0c6a) (w 0x294148835783fa 0x1d4c1948c05106a 0x1d4c194835510aa 0x4dc09a836d060e)))))) (q (q (q (q (q (w 0x203c3fb80490546 0xcbe1978190882b 0x1a1c1c581c11b9d 0x6440a88e1488c7) (w 0x1a1c710448f831a 0x54406381768947 0x27c04c8913091e 0x215420a8463065e)) (q (w 0x1d4c194830706aa 0x12415187f7026e 0x4de407813506da 0x1a6a0bec4bb02f9) (w 0x15cc2ba8ce10972 0x51c3a981b91092 0x4dc0ca8dfb0e62 0x124426813506da))) (q (q (w 0x4de6378730826b 0x212436182950386 0x1dcc4078049038a 0xe2c4ed42a3826a) (w 0x203c09a8c8a860f 0x335442b432f852a 0xcbc36186bd1092 0x142467042a38546)) (q (w 0x2124197c5730aea 0x37ec0d9873106ab 0x12442682a3032a 0xe62151c1350ee6) (w 0xa8c3a983290356 0xdcc3fb838b052a 0xa8e40781350ee6 0x2e5220ac2a91239)))) (q (q (q (w 0x86a231c80f026a 0x350c6df838903e2 0xb2455c427184e2 0x1fdc23188550d0e) (w 0x203c09a877306e6 0x1a44338861888c7 0x123c1388696891f 0x19cc25542718c9a)) (q (w 0x214c138869b0c86 0x1af4360884910ae 0xa8c09a884d0d86 0x1cc41aa875284e3) (w 0x6546fd81ab0366 0x124426827108c6 0x58209ac1350ee6 0x63c06689051912))) (q (q (w 0x25040e388f708fe 0x1240498135109a 0x21240dc82dc84e3 0xa8e0a387530a7e) (w 0x170432682190d01 0x17946a18561169a 0x149c4e48ba30d1e 0x6e43d6884d1732)) (q (w 0xca4151853f1092 0x4d43fb81470ea6 0x367210cc80f0092 0x1d4c42481b90f5a) (w 0x28142f684a28547 0x214c15186611416 0x203c29f81470432 0x51e09a85270092))))) (q (q (q (q (w 0x1dcc1c58d2b1091 0x86614a880f028e 0xa5410c8271026d 0x4de40781470ee6) (w 0xdcc1c589e31091 0x258c40781470ee6 0x9c46eb87308433 0xdcc1c589630432)) (q (w 0x86640781470ee6 0x281434387c710a1 0x1984407838b1416 0x214a151c7ad0432) (w 0xdcc42682e1082a 0x9c43988773035e 0x86415189410a6e 0x203c4268147026e))) (q (q (w 0xca41cc4137826a 0x6541b982950ea6 0x247c3b982e1120a 0x250429b850d1542) (w 0x212442b88530a7e 0x4dc36186bd0d82 0x1fdc407838b109a 0xeea024c1350092)) (q (w 0x4d630d89c90852 0x10a42158aeb0c3d 0x15dc2ba8a8b0a22 0x214c39881c70906) (w 0x213414a829d0536 0x51e1c58308826f 0x349210cc2c913e5 0x2a2c2bb42718716)))) (q (q (q (w 0xa8e29c853d129e 0x15d42bb853d1515 0xc2636e81fa85bb 0x1e421aac68d108d) (w 0xe2c1cd4415834e 0x10ae32183c48853 0x7ec31484a70c59 0x1b3436786dd0e36)) (q (w 0x123e2fb885088c7 0x1243ee838b0d6e 0x203c42486c30f5a 0x1b2a251c80f06aa) (w 0x203a040c0830102 0x18fc34d40839c3a 0x17ec35e8e1c894f 0x2fc1fd894089e7))) (q (q (w 0x1e440e385770aea 0x213441180710102 0x1cc424182810f66 0xa7414d829910a6) (w 0x2144120839b052a 0x1ecc42582c3058e 0x51c27986bd0716 0x7345da4081840a)) (q (w 0xa7414d88530e62 0x1a6c31f827b109a 0xe2c164834f10aa 0x14fc1b682050bf6) (w 0x20604083730ee6 0x51e0e384830ae9 0x2061028081118d 0x128c42b89630432)))))))) (q (q (q (q (q (q (q (w 0x203c3fb80490fba 0x86464188508433 0x203c02487dd0716 0x7ec3298e0484f7) (w 0x231c0ff86cd0dba 0x18d442787b31096 0x20629f80810d36 0x249455581c116f5)) (q (w 0x7fe29f885303f7 0x1e42140c53f0d39 0x7040e582999b8a 0x12ec58085e88587) (w 0x15cc21286ef0a32 0xc2c1618575155e 0x21340ff86010502 0x38743fb838b0a7e))) (q (q (w 0x1dcc10c80810bee 0xdb41b8837306de 0x203c4b186bd04f6 0x128c02487dd0fee) (w 0x12dc09a408190ae 0x18cc06a8c42826b 0xd64120885083ff 0x11c430e42198716)) (q (w 0x8640a7884684f7 0x21543fb82c90f22 0x1243ee880f0c96 0x120c39842198102) (w 0x21340ca81b5160a 0x192c04042c38732 0x1a8432280ec858f 0x2b9c2138425185e)))) (q (q (q (w 0x15cc54585110a0e 0x1dcc29f81c105ba 0x3b6426836d06e6 0x343c279c9410ae5) (w 0x1d4a28ac511038a 0x1b0442985150586 0x4dc1c5884d0852 0x2ae209bc0ed0fba)) (q (w 0x14440e285730a7e 0x3b409b83290ea6 0x86416388550592 0x128c02487f7101e) (w 0x12640783550102 0x1c3a040c5c30f69 0xad43da40ed88f6 0x196c1a84137856e))) (q (q (w 0xbd434c42198092 0x1a1c04142c385f2 0xc0c40782191422 0x12442486c30f5a) (w 0x186c5d18bd68107 0xb1e08389128433 0x16da1aac8d510a5 0x10a6335866f095a)) (q (w 0x128e2de84810c39 0x213c256c5b30c19 0xe2c462451590ae 0x2aac0e28df68a37) (w 0x1f1c4274603924a 0x215c35e868d0716 0x124428865b101e 0x188e0248651108e))))) (q (q (q (q (w 0x7041a98a850d41 0xdb41b987730a7e 0x1d4c199839d06a7 0x203c1c589250c06) (w 0x188c02486a70106 0x7144a3460390ae 0x18ee14a8c8c8c53 0xd4c55584710c36)) (q (w 0x188c49288470c52 0x323231ec80f0106 0xd4c31e8853053a 0x203c42389250c52) (w 0x180c3ee86230106 0x29e46b0841086a7 0x3262301c5e308e2 0x214c4fb8731038e))) (q (q (w 0xd4c024884d0c06 0x18a43a983331556 0x20c3118847124a 0x29043b9460390ae) (w 0x18ec47e41fb83f6 0x35741e583ef06e6 0x14fc4a085370ee6 0x178c2388b5b03f6)) (q (w 0x1d4c1998aab109a 0xd5442389250c52 0x1d4c19986030fba 0xe2c42389250c52) (w 0x188c3538083101e 0x2f920fdc35310ae 0x19440fd43539a7e 0x2a2c2b941fb8092)))) (q (q (q (w 0x180e2ba847906ab 0x1d4a197c1cf065d 0x1cc42848623836a 0x21340a38573176a) (w 0x18ee7138791032a 0x18f629c8aa105b9 0x11f40d589050ea5 0x1e4429f89410ee6)) (q (w 0x20c4268e270c76 0x6ac3b9463b83f6 0xcbc643875302a6 0x38c43988191031e) (w 0x1e440ca884d1bf6 0x188c39846cb9c4e 0x15cc42686030a22 0x196c28a4603832a))) (q (q (w 0x6542ba844f0d82 0x214c02486cb0fba 0x20c0fd86030c76 0x12436587dd053a) (w 0x18ec42981fb0106 0x1cc423f89048a2b 0x6ac0d787910ea6 0x14fc4a087730336)) (q (w 0x7ec041884d0a2a 0x238c4e388868107 0x1456195839c83f7 0x180e44885f51085) (w 0x139442284571319 0xb04463463b8ac2 0x1b6e0fe8a128d97 0x1b761bd837f042d)))))) (q (q (q (q (q (w 0x26e2372c29b1471 0x93c5d946f98656 0x1c3e0798d2c8e07 0xa423d9c5bf1ba1) (w 0xea426847c78146 0x28c65b484b874a 0x137c22e86f69167 0xa941d048c189c6)) (q (w 0x194c08848e3864e 0x378435b41118f3e 0xde6375837891cb 0x298a375c4dd1289) (w 0x28c1494915813a 0xdac36d828c926b 0x251e2f588628db7 0x18ec2b084e50e81))) (q (q (w 0x17d42f588408c77 0x1e0c6a088f092a3 0x1cbc22a873c91e3 0x17ec41e498d9752) (w 0xadc30e49bf8bfa 0xa3a4e3c4750b86 0x1d2a4edc2490556 0x1d124f1ca2717be)) (q (w 0x282e2628dc501f6 0x29063a885f50eb9 0xa42542c38f0e91 0x27ba548c2af0416) (w 0x3c0af49ef801e 0x1a244484ab98022 0x4046964ae78d0a 0x2c0665a86b695d7)))) (q (q (q (w 0x2e641dd85e30d39 0x29562fd8a5496f7 0x34d25cac32b16a1 0x22625d2c77d0a5a) (w 0xef45f14ba99172 0x235619588d49767 0xd925efc68910d9 0x22045d647d38fa6)) (q (w 0x20dc344883e975b 0x310e1c08d86980b 0x18ee31d852d11e1 0x23c62fe85f11081) (w 0x31f63a0832b0e55 0x320e1cf839d0536 0x26ea645c38f0fc1 0x5244314c8d871e))) (q (q (w 0x1b143884c998efe 0x27bc55c836a8e23 0x14d429986f69573 0x14d61ba86ce8a67) (w 0x32de3c485150f45 0x161a66ac6c31091 0xe1c6c34587818a 0xdcc0a58dd499ef)) (q (w 0x16342c4866899ff 0x19a62f18c848b1b 0x321642381010ff1 0x2192460c6cf1181) (w 0x343657388610d06 0x5e2691c1591c05 0x240af4d2580ca 0x13945d24d2b800e))))) (q (q (q (q (w 0xe4a69fc89310c2 0x2ae26a0c00f1b1e 0x8e413e4ab98f86 0x2c0088dc684fb) (w 0x358617987c29abb 0x50a692c3871a49 0xe140bb4d6b8086 0x1374696417781ce)) (q (w 0x235635e88d49b0f 0x24ba15bc2b70f65 0x2e23d9c15902ae 0x8144634d9d80c2) (w 0x371e1c786b69b7f 0x373e0d981bb0e45 0x1bf22a4c5491119 0x13943374dd1820e))) (q (q (w 0x218a6eac6c30656 0x6226ebc88f0d12 0x21120c4c10b011a 0x35ca6f1c7f50656) (w 0x1c4a6f8c2170656 0x37ce007800b0022 0x327e1c38385193d 0x2bda6fbc38f073d)) (q (w 0x443854af782a6 0x1dc26fcc00f0016 0x284c1b24dfb8366 0x380e47786b69427) (w 0x1492702c5e31689 0x536344814d0812 0x2242204c26113dd 0x38566d9881d0d16)))) (q (q (q (w 0x2154710c68310a1 0x20fc59488869c63 0x13941e0871e9c67 0x38de5a988669c6b) (w 0x38e640f868b1125 0x38ee3ce868b0f15 0x38f6449868910cd 0x38fe443868910bd)) (q (w 0x39063f8868b1005 0x2142722c4670c35 0x6e43af4d3f9a7e 0x69c0dc87449c8f) (w 0x1d54346874c9c93 0x3c005892a9c97 0x21f46fc4e4d8022 0x301e3448c069bf3))) (q (q (w 0x207a726c85d1c99 0x1cdc6ae4e4f89e2 0x1d0c0db87229abb 0x393c3a64dbd9b7a) (w 0x34fe2fb8d3e9c9f 0x1dfa728c4e70eb5 0xda2729c75f035a 0x152442b4e5582aa)) (q (w 0x196c45445498e82 0x39661e085569caf 0x221a72dc65b1969 0x364272ec8170d16) (w 0x205a6c8c00f0016 0x23322f3c81f0bce 0x1de46f943d387a6 0x397e3288caa9be7))))))) (q (q (q (q (q (q (w 0x39863af84e710a5 0x203a4b6c15312d9 0x1822731c74d09ce 0x179c3a64e658236) (w 0x399e26183ba8bcf 0x2dc05e83f70089 0x2de0a9818c808b 0x39a63a0807f1089)) (q (w 0x336a12bc2570e7d 0x9cc2164cdb883e 0x2c600d80b084e7 0x3682216c0a51ad1) (w 0x43c4a14187830e 0x282e1818a0a9287 0xd6264fc383193d 0x15546f743598716))) (q (q (w 0x2d0617a8b408aab 0x1eb2453c551114d 0x151c60a46298c52 0x5362a9814c982b) (w 0x318a6b4c1bf1c21 0x33c6c24c638d12 0x36861c68dd89b0b 0x22aa229c54b08a5)) (q (w 0xe34471454b871e 0x238e6a389c49157 0x1b8a4c4c1f51311 0x56c65c41d983b2) (w 0x27163428a928dc7 0xb82138c68b04e1 0x72471242e18762 0x32e62a38d1e9527)))) (q (q (q (w 0x2952372c38f0dc9 0x68c6ef4a55872a 0xe561ca88d49a3f 0x19b246acd4711f9) (w 0xe2c13f48fd8d76 0x37661c7839a84ff 0x28e22a7c54f1bc9 0x151c3d34ddf871a)) (q (w 0x15262fe85488f4f 0x36522a3c54717d9 0xc465b4bed8d06 0xbae2c682ea996f) (w 0x343a0c3c0cd030d 0xe5c6e94d0f8766 0x296e1c58a5a9ba7 0x301a229c6bb08a5))) (q (q (w 0x1af43724c078aa2 0x9fe65a827e8dcb 0x4d26efc6bd1bbd 0x152442241359a8e) (w 0x33a61d88ce88a93 0x379608d811703c1 0x37be399852d0e45 0x1c22708c26713dd)) (q (w 0x26046dc8913193a 0x38960ae81450ab6 0x187a735c14b1815 0x196c4354e6d8b62) (w 0x1cb434687329cdf 0x39ce6b4892e9ce3 0x39d62bb8b3f0a31 0x203a73bc11b1465))))) (q (q (q (q (w 0x5f42b9499b9336 0x14245da417d8a72 0x217a73dc5731cf3 0x39f62678d2d0782) (w 0x1ada73fc44f0aa9 0x24ec73a4e819c2a 0x11642aa493b8aee 0x24ee554893a9d07)) (q (w 0x3a1642884eb0eb9 0x3a1e3bd814b10bd 0x206c3968a151025 0x13944094e898716) (w 0x17e4420480f901e 0x223244ec89d1112 0x207c44b851b8a36 0x3a362728d2c9d17))) (q (q (w 0x207a747cb2d06c9 0x23144464e919c3a 0x22442f9888a9d27 0x21ac2fc88389d2b) (w 0x2e465c880429d2f 0x342e2bb8d0b0285 0x3a6640c85f3102d 0x3a6e3bd85f30ef9)) (q (w 0x3a7642f85f310c1 0x6274fc2850891 0x17d441e4ea19602 0x21bc2f6886a9d47) (w 0x33d667a828c9d4b 0x1ed46b984e51b75 0x204c34388709d4f 0x214c272886e9d53)))) (q (q (q (w 0x1a1c40f4eab912e 0x203e407881e9d5b 0x1e4a757c52d10cd 0x301a6cbcdc11b2e) (w 0x9244f74dc18296 0x11613280449d63 0x1572132c3330e8d 0xc741b54eb382b6)) (q (w 0x2640ae81931d6b 0x28540094eb7849e 0x38960aa8e24942b 0xb5408b86e30641) (w 0x31d60dd8c748dc7 0x57475cc1b90e8d 0x39240ca8c75031e 0x3ace0ca8e491d66))) (q (q (w 0x157275dc1b90e99 0x26143854ebd837e 0xe44018810d0dc6 0x31d40c84ebf862e) (w 0x22f2760c195021a 0x3b0e2ad865d071e 0x25f2762c38f0fd5 0x25f47604ec78386)) (q (w 0x24c5794ec9832a 0x1cb41548a4695e7 0x20a523c10d15e6 0x3b362728ecb8cba) (w 0x1f9c2d987011509 0x5746ad4701871e 0x26d476381c3191a 0x1ca40dd87a49d9f)))))) (q (q (q (q (q (w 0x3b0c1c787011d9e 0xda41c08d408e03 0x99457487068e53 0x24c0ea42658e8e) (w 0x64c0c683830f4b 0x45c767c15b06ce 0x156c75b826505aa 0x26145798a1484cb)) (q (w 0x99418b810d0dc6 0x244a132c3910062 0xc5c08686e3130a 0x19742ad84e5169a) (w 0x9947648eb2942b 0x1c041c88031142a 0x1d3419985e684cb 0x2bcc74445e78716))) (q (q (w 0x23bc2ad85e7021a 0x179e13283910062 0xc41c58a471c9d 0x5443b647018722) (w 0x3aec0d98d5b1d82 0xc438085e7032a 0xe2c13288ef0722 0x754157828a84cb)) (q (w 0x63c39483830632 0x57404c8d1b06d6 0x21f408b870b049e 0x1c2c16a8ece8517) (w 0xc475f828b130a 0x206c1c783910fd6 0x9962ad838b04ca 0x3502145c0950325)))) (q (q (q (w 0x1a7a2f3c729049a 0xe0c6fe47018bba 0x9f613e836a8e53 0x291e3d088b90f25) (w 0xda41b382d503c1 0x210c34288369a83 0x45608a82c69c9f 0xb1e0ae81590ec9)) (q (w 0x1c4a6e8c10d1ba1 0x4e2744c15b02aa 0x632759c0df0392 0x3ade3a386fd1ba2) (w 0x1d0a34fcb990d3d 0x1d1a75fc153021a 0x1ada6e8c0cd1ba2 0x195c686426584ca))) (q (q (w 0x9960fd82651d93 0xe7400883231b05 0x4541c9836d0702 0x1d4c42682d51a82) (w 0x354436341159226 0x159430283a09aa3 0x69c3b246058d6e 0x69c5234d838366)) (q (w 0x3b3e0d3878e948f 0x3ada768c1a70f35 0x3b4e0d38eb78372 0x4e276ac3831a81) (w 0x1bf2501c13d1406 0x360c0ab86fd834e 0x3ae67608eb89daf 0x3b0640d868d10c5))))) (q (q (q (q (w 0x23125afc37316bd 0x223444b87ef071e 0x195c44c48c584ca 0x4345a687a71db3) (w 0x261476dc85701e6 0x156c1c887a30cba 0x225c44685ed0d6e 0x99443388c504ca)) (q (w 0x21140498d569dbb 0xc5c4b58193169a 0x1e8c32e86e3022e 0x355e35b855b0722) (w 0x22342f68edd0e2a 0x3a2c4628265112e 0x26447c48c584ca 0x3b7e08b896a9dbb))) (q (q (w 0x3b6643386851db1 0x3a4a462c8c504ca 0x225c0ae87a30722 0x207a749c8c504ca) (w 0x99444b8e930a36 0x56c69c87a28a37 0x1c5444b888d0bda 0x3a2c46282650a36)) (q (w 0x57438a451b84ca 0x3b6428d48c582b6 0x35a438a451b84ca 0x1e0c3a087a31a92) (w 0x6540d981bb034e 0x36da132c2650a36 0x146e59a838f1a7e 0x25e46f6810d03a9)))) (q (q (q (w 0x22e259ac24f130a 0x1da43c08e9b071e 0x3a746e34d398a5a 0x195c28d8d390fbe) (w 0x5ea28dc55b166a 0xbcc324804f0982 0xe0c34d836906ce 0x356a59ac5610a4e)) (q (w 0x2d3459a4d3f837a 0x99432b851b1a7e 0x17cc3ce451b8ab6 0xc435b8b358f36) (w 0xd4228dc65d0a36 0x14b40a48c9d993a 0xe4435b8e951d36 0x7743164dc78cae))) (q (q (w 0xefc37b800503b6 0x34b45f180ff01fa 0x8e462540058922 0xda40f88cab03b7) (w 0x3a820eec5e70706 0x1c0a1dfc17f136a 0x146c6e383bf0706 0xe4474e86b6877f)) (q (w 0x7721dfc51b077e 0x7761c189750afa 0xefa28dc0891831 0x2bfc2b043bf8cba) (w 0x179e7618d41071e 0x1dea57fc3bf0d6e 0x139469a8ed50a5a 0x197457f85fb109e))))))))) (q (q (q (q (q (q (q (q (w 0x179e1df85e70032 0x15740c983170f49 0x15846dc81170dc6 0xe440188ed50ab6) (w 0x378257fc5e7077e 0x2bfe2f38aff142a 0x1c7260cc3510d6d 0x22e26dcc7070be6)) (q (w 0x158429687811d36 0x371e1df8ed515fe 0x371c27284f10229 0x4561df85e715fe) (w 0x179e1d0829511a9 0x45632b865d0229 0x64c04985670e65 0x285476f8117106e))) (q (q (w 0xe441c780310fbe 0x24ac16a89e68acf 0xc8250ac115077e 0x1d541058339020e) (w 0x331c1c98adf0022 0xb5442e8d03089e 0x139432e884695ff 0x159c1328a1515fe)) (q (w 0x45608a83bf1256 0x64c24880f30999 0x3b7404c8083101e 0x23bc40e83910062) (w 0x1e3a1dfc55b0716 0x2c02002cb29000a 0x159e08a8d27077e 0x3f40a7840b18cd)))) (q (q (q (w 0x17e43e2879d01fe 0x354207ec0470be6 0x17d40a7883d013a 0x260c07e88870f36) (w 0x12442958e8d01e6 0x1adc74c8e950ac2 0xefc32e808309ca 0x380a07ec567022a)) (q (w 0xeea07fcd27196a 0x45407f43bf969e 0x3f632b80fc81ff 0x38cc002814d0f1d) (w 0x369a002c4911652 0x24c41c880311dbe 0x2b7c081440b8716 0x159e061830302fe))) (q (q (w 0xedc50ac42114fd 0x2bfe5ad8445075e 0x5c2c685670009 0x40a002cd2d17c6) (w 0x1f043628adf029a 0x1b5457f8e33000a 0xef400b83e312e6 0xc0c2488d2d17c6)) (q (w 0x16061858d089e 0x20c272840b0d6d 0x40e08a80fd01fe 0x14a429580050ac9) (w 0x1e74002c14f1696 0x17e4416883f1dbe 0x139413280ff0be6 0x124407e8db91d32))))) (q (q (q (q (w 0x1e6a0a6c1150106 0x17d441e8edf000a 0x12440a6882b110e 0x40c74c8e951b72) (w 0x99407f80fd0816 0x1608a808309ca 0x3f61da8467077d 0x1632b865d0009)) (q (w 0x3fe74e8e1d1021 0x40e158820b0519 0x3b2408a800501fd 0x4565cf8d40800b) (w 0x4f20a6cb7d1031 0xbcc611440b8392 0x159e751888685e7 0x1adc74e8afb1d35))) (q (q (w 0x1b560ae81591bc2 0x19746dc8e2511c9 0x1b5668680050daa 0x3a6c296865d1939) (w 0x34344728e9d1d2a 0x51436a815b02ae 0x197460c46d5800a 0x32040ae87c19bc2)) (q (w 0x239636a84e5000a 0x14472815b0f81 0x1b5668686d509ca 0x34e428d8a790c75) (w 0x3854132808301fe 0x1b540b0805900b6 0x1594227865d000a 0x36e470e40ff8ac2)))) (q (q (q (w 0x1407f81531262 0x3a0207fc6d51c2a 0x1b5407f863b9bc2 0x17cc2fc883e8f83) (w 0x234457645678ace 0x3fc0b187c10ace 0x1b5476686d5000a 0x204455b876c81ff)) (q (w 0x20c35b838b103a 0x34f474d47c19c2a 0x1f0474e8e951d32 0x5140a8865d0106) (w 0x1b5400280ff1c2a 0x2bfa002c6d50c76 0x159c24888d1119e 0x20c0028e9d1d2a))) (q (q (w 0x197413286d51d9a 0x16c02986c6800b 0x1632b800481ff 0x63408681b91509) (w 0x1c8231dc195136a 0x2a8c36ac1bb0372 0x291c3e0c195021a 0x2d346ad8414919f)) (q (w 0x23460ca855b09ca 0x1e6c3d081dd0f39 0x233c0c68d83034e 0x65431d8019196a) (w 0x140ca8ed31a1a 0x2e41f883dc83bb 0x18ee23a808b15fe 0x1e6c3d08b290f1d)))))) (q (q (q (q (q (w 0x18ec472c1a70f26 0x156c4768d8300c2 0x994467818d032a 0x20c2728005032a) (w 0x7744778d27196a 0x77600281951da6 0x2bfc1ee83ed18fd 0x37c27288e508ea)) (q (w 0x23b46c18415020e 0x156c0ee855d1c92 0x41e002819504ca 0x15740c687c11d6d) (w 0x41a0eec19502fe 0x6cc74441078cba 0x6e475f441582ba 0x65402981910366))) (q (q (w 0x374458987b08c77 0x6ec0dc8b290026 0x3b34383892b0e12 0x18ec20a817f032a) (w 0x2ca404a87708f83 0x1dd43c0877b0e46 0x5440c881b30376 0x6543e084e5019a)) (q (w 0x1420a8ecb000a 0x56476b4107820e 0x17ec52347c19b06 0x41c4da80191da2) (w 0x69c71d4107800a 0x41e32b8106919f 0x1e744e08ae30f1d 0x159c32b81a70f26)))) (q (q (q (w 0x93c05e88df08ea 0x146c03080890472 0xacc7688d83032a 0x360a28dc55b11da) (w 0x11d446d49b59daa 0x23444728be3012e 0x19742ad88ed0106 0x26d40d387a10f26)) (q (w 0x1408381dd0a36 0x373a28dc65704ca 0x3340a881910126 0x18ee0ca863b1d72) (w 0x2fc468c03d07b9 0x239404b84750896 0xacc72481950106 0x197432b855b11da))) (q (q (w 0x146c31d87c11d9a 0x161328107000a 0x34b2083c1a70f31 0x146e079810d169a) (w 0x215c2a4809b0326 0x219c44c865d0ab6 0x195c00287ef0e2a 0x2d342968bd08a93)) (q (w 0x70c47c87830ec6 0x152455180871ad2 0x1438a88670ab6 0x3b7476d89828a93) (w 0x219c2ad87150a92 0x2ea44334549800a 0x22343f785fb071e 0x355a31dc657000a))))) (q (q (q (q (w 0x22643428e910bf2 0x195c002888d0bf2 0x152431d8edf108a 0x7760ee800510ce) (w 0x224a2a4c4011451 0x22342a6863b8be6 0x1a140ee87a30a9b 0x195c00288671132)) (q (w 0x1eb40e38e6483bb 0x1e4c2ac883691b7 0x84470745599b86 0x26d60d0875091cb) (w 0xa44149822b1d61 0x11c450a84109383 0x344c5c98ac11632 0x215c4aa80070f5a))) (q (q (w 0x249455580a10042 0x33340ca8abf0cb6 0x236c0508a330e62 0x1eb44928aab1536) (w 0x236e0108651000e 0x285642f85530f35 0x291e3cc855310b9 0x2a6e42f85511079)) (q (w 0x2bee43185511081 0x236a580c5510e65 0x29463248db8cba 0x218c2a9879e9697) (w 0x2e7e53e87ac969f 0x2492020c04107fd 0x15f45814ba98cba 0xc741b580829607)))) (q (q (q (w 0x3fc363819300ba 0x2ea404d802111b6 0x20c16a827c863b 0x1c404a8abd1136) (w 0x8435881931dbe 0x9f40ad808284fb 0x321c46d89131582 0x19745d4831d0042)) (q (w 0x9f432e8aaa84fb 0x13d427d83be84fb 0x1ac623884fd063b 0xcf244dc46f15fd) (w 0x1a9c57f8b831446 0x14dc48381950d6a 0x255444d833311d2 0x18a455f87ad08e2))) (q (q (w 0x19440108857108e 0x19745d4827d11b6 0x16442c9861684fb 0x226c3588b9e9137) (w 0x2aaa46dc7ad08e2 0x1544408427d84fa 0x9f25d4c80d1447 0x15443ef427d8cba)) (q (w 0x2c043974bd18fb6 0x1dc42a887749603 0x308e14d8df69833 0x13f454384251735) (w 0x9f632d827c98ff 0x9f43c485530ff1 0x1ac43d645538656 0x32044fd8b4e9903))))))) (q (q (q (q (q (q (w 0x13742a98659142a 0x156452389250ae2 0x1eb459189b70f5a 0x28d44cf49fb924a) (w 0x16cc23285530d4e 0x26dc4928659142a 0x1eb44fd8471169e 0x154e492864f0ab2)) (q (w 0xc3414cca0b0531 0x250429d85b4936f 0x156449285530f5a 0x154c3d68937148e) (w 0x234a2a9ca470ab2 0x156626e84ff1616 0x1c82492c5e30f79 0x4743044937835e))) (q (q (w 0x27ee6388afa8c13 0x2a1c49288fb15f5 0x278c54e89ff1536 0x9f435386550cb2) (w 0x1eb427a84ff09ba 0x20fc2a88860924b 0x285654e89409417 0x278a492c7ad124a)) (q (w 0x154c13e87ad1c5a 0x2a744928b9e948f 0x163e2c7818c924b 0x1c8a492c9251555) (w 0x3172585c1ab036a 0x1354632896b02b6 0x2946168c4507aa 0x278c5e0855304fa)))) (q (q (q (w 0x6540e3865911b6 0x25045cf857509fe 0x9f43d686b50d4e 0x1cda26ac9250aa6) (w 0x7140e387591726 0x2d3e2a987ad032a 0x2d3c2bb85590ae9 0x236c43a887d0b66)) (q (w 0xedc44287ff09da 0x9f43d686a709aa 0x24dc3a144d5924a 0x156608e84da89db) (w 0x37e246dc55307aa 0x7dc44d873713ee 0x278c5cf81f903e6 0x15dc0ca81c5038e))) (q (q (w 0x24962a9827d0f5a 0x64a49bc0070821 0x110c5768b4f9912 0x154c13e8b5b0822) (w 0x146425c8af8973f 0x1ad40ca88470c52 0x25544a0857512c2 0x154c13e89530f5a)) (q (w 0x249426a80210d4e 0x18a60c1844889ab 0x1562492c34917a1 0x154c24f8a9f079e) (w 0x1eb455584fb0762 0x210c2a888648ab3 0x1a9c1f785e68aa3 0x242f3c3b10d6a))))) (q (q (q (q (w 0x31dc1648a2295f3 0x954316827d154a 0xa145d546ad8d5a 0x331c356836b06ce) (w 0x35406b81930156 0x46457c84db0916 0x13ec2a985590012 0x15442be87ad1556)) (q (w 0x179a2a8ca0b1536 0x259c5e845e7800e 0x60462b8ba918a2 0x3424f85e709b6) (w 0x9f455283b10aa2 0x196432a8b011832 0x15c40ca81c70382 0x15dc2a98905154e))) (q (q (w 0x135427d89ff148e 0x2c044fd8aab0f5a 0x24142bb8aa7038e 0x2aac27d8a470aa6) (w 0x16d22a8c7ad09aa 0x16d626a8551075e 0x65453c83491579 0x154c01081c70e62)) (q (w 0xebc5cf83498f5a 0x241455f832d0aa2 0x215c13e895309aa 0x1eb42a980210b6a) (w 0x1eb448285b51276 0x13562a884d50aa6 0x136a2a8cc571035 0x9ac03745b5879e)))) (q (q (q (w 0xe82135c0b9017e 0x6d400945e793c6 0x24ee1b68c548d5b 0x259e26a864f1555) (w 0x154c0e2841f173d 0x135432789670f5a 0x27ec1a4896693f7 0x843278a4f0652)) (q (w 0x154c0e288d309aa 0x7bc60f43498f5a 0x172a469ca1d04aa 0x19cc32686970842) (w 0x2c8c4b389551516 0x1eb426a83490ae2 0x259e3268b208693 0x13f45558955006a))) (q (q (w 0xd242bb85750a1a 0x154a1a4c4d50f5a 0x28543d644d592f2 0x154c2c784da93f7) (w 0xd243d685690ada 0x2644d084d48b1f 0x2a9a26ac55304fa 0x13540878bd11432)) (q (w 0x163c07981190ab2 0x196454d89fb07d6 0x2aac2a989ff0caa 0x1eb42b6827d154a) (w 0x1356555864f0692 0x2a9c5808a2718e1 0x154c3d681c5038e 0x15ca2acc27d154a)))))) (q (q (q (q (q (w 0x7142b9458f89fe 0x26862a987ad09fe 0x154c08c811d153d 0x126426d49fb9556) (w 0x27ec55583db153e 0x37d43238c9493f7 0xa5404f8cc70d36 0xe741d08bd106da)) (q (w 0x1ad435389fb0a96 0x2c045c98afb1542 0x15cc0ca8553038e 0x1eb41a48a9d18fe) (w 0x268455389ff065a 0x2aac32a865909aa 0x24924fdc27d154a 0x2ea44fd815d18a2))) (q (q (w 0x71c60c8b0118ae 0x31fc2b981950382 0x19544d08aa7065a 0xd242a987ad13fe) (w 0x9f45528a9d1556 0x2496555864f09aa 0x11f457d8559155d 0x249426a87ad0692)) (q (w 0x1dfa26acaab0c9e 0x11c413e88050aa2 0x154c0e0834909aa 0x315c39645518f5a) (w 0x1a9c1d082a90e46 0xd2426a84730d6a 0x1eb42a981c1032a 0x2e4c39545598aa2)))) (q (q (q (w 0x9f42a885591012 0xd243d684d508e6 0x5743854551832a 0x346c4b5455982b6) (w 0x152c1ce8bcb06da 0x12cc2a888db0ab2 0x65435a86a7129e 0x256413e89e30ade)) (q (w 0x1cf4232856d133e 0x154c0e2875f08e6 0xd243d684d508e2 0x27dc53a87388aa3) (w 0x18d432c84730d4e 0x13542328471133e 0x1d0246dc7ad0692 0x65423988db13ee))) (q (q (w 0x9f42a981c513c6 0x1eb41a4856d0aa2 0x2a1c49c455189aa 0x1354238846510fa) (w 0x154e2a883490f5a 0x37cc15481af0741 0x7dc39b853f1be2 0x24e42b981f903e6)) (q (w 0x11cc13e86b50d4e 0x2a1a353c3490f5a 0x1194353856912b2 0x15442a987ad0692) (w 0x25844fb455189aa 0x267c25c8939032a 0x2b04398894f1282 0x9f42a8895512a6))))) (q (q (q (q (w 0x11cc23884650042 0xd243d684d508d6 0x9f61278c208043 0x2faa2a8c64f0041) (w 0x842a889551282 0x1354232847108d6 0xdaa010c3490f5a 0x21f41dd4349975e)) (q (w 0x15460ae8ac289ab 0x154e08e80a10325 0x4ec0a082f71379 0x2c2c27646a7831a) (w 0x1ad601086b689db 0x223a207c41f081d 0x186a3d6c9510bde 0x295440b48db9a86))) (q (q (w 0x66c39149258fe2 0x8459347238346 0x1f3e01087ce92a7 0x21b24aacecf1071) (w 0x6843ab4961834e 0x20e40dd872e9343 0x27ee0dd873293ef 0x158a4ffc1bb0e75)) (q (w 0x69c3c945638042 0x25864b0879c9417 0x1dd250ac1bb0ac5 0x1dd250cc7550356) (w 0x1d0a511c7930336 0x6e43ae4a478342 0x1586010856094eb 0x2a6e5fe81c1123d)))) (q (q (q (w 0x1cd24ffc9ff10d9 0x1b5636a8757036a 0x2a7643085f5106d 0x387254fca0b10b1) (w 0x1eb441f4aa58042 0x35a438e47ad92a2 0x2a9e154873892a3 0x2952523c19b148d)) (q (w 0x842904aab80fe 0x11fc0e785768a43 0x1e3c0d1872e957b 0x2b0635e8844957f) (w 0x21b257cc6bd10cd 0x37043bb4a7594ea 0x2c0604380b895f7 0x360c3bb819b0f29))) (q (q (w 0x20e42fa886c9647 0x37c084813a964f 0x2e7e0108c3a9727 0x2fd25d4c3731c31) (w 0x1a344a94bab875e 0x2f060d9877492a7 0x21b442c8afb1071 0x2f4627d894095f7)) (q (w 0x1c825fac32b1a65 0x6ac0d787470aa2 0xb1c5618b0a9833 0x5fc60c87430e26) (w 0x1d140d58764858f 0x64404684ec9617 0xb1e60182c7023a 0x1f0a523ca471615)))))))) (q (q (q (q (q (q (q (w 0x2b2585c2d30492 0x2c2c1b340ad8e06 0x85460b4b0b86d2 0x55c0f08a50982f) (w 0x8428e4c1982b2 0x30ee0aa89dc8a3b 0xd9a622c4ff0aed 0x278c6ec4b37966e)) (q (w 0x315e6b4874698ab 0xd9259bc021166d 0x2b447a815703c2 0x93c0f040ad8e06) (w 0xa541b68ca28e07 0x8144024c5d873a 0x1b943994c719112 0x1e0c570889298ef))) (q (q (w 0x71c2bb4c7f8d7a 0xaa44dc4c8188fe 0x34e60108db6993b 0x1ade0108e3d0d6d) (w 0x1df23e5c0210f95 0x2d4c4014d3d8366 0x6bc3924d418ff2 0x31741d04d438eca)) (q (w 0x35466fd883898bb 0x355e3bf81b310dd 0x360e43981a70f45 0x369e3fd81a70f11) (w 0x36de3ae86890ea9 0x64a5cbcb970ff1 0x350a3d2c18d0f4a 0x17d444947238e46)))) (q (q (q (w 0x132a6e0c8451a87 0x842b244cb8042 0x148e01085228acb 0x133a28fc0210a3d) (w 0x8426844cf8042 0x133601084cc89a3 0x10e2292c0210a49 0x8421d44398042)) (q (w 0x10de01084368877 0x2b1a21ec0210879 0x8445c4ac78042 0x6601080189173) (w 0x2dfa5f9c02117e5 0x846814b7f8042 0x178601085e09a07 0x9c2693c0211a4d))) (q (q (w 0x8446142718042 0x212e010884a9187 0x2b5a5abc02116ad 0x844ca4ad78042) (w 0x2efe0108bbe932b 0x126e1c0211cf9 0x8413240058042 0x1816010860484cb)) (q (w 0xa4a010c02103b9 0xb5418c81e30046 0x371e0118cae83bb 0x12326e8c5f30d69) (w 0x10f4228807500f2 0x34bc1e084050f5e 0x1a8c3e6887f080a 0x27ac0c940758d4a))))) (q (q (q (q (w 0x29468980db15da 0x247c0e880751086 0x1944507833f1116 0x2eb4340864d0e7e) (w 0x1a3c69d82b11122 0xa7c2e082e10bca 0x21941f0850d08fa 0x22044a085370a7e)) (q (w 0x10845c240758cc2 0x1e6238861b1642 0x23a4228cb0f1515 0x21c444a84711282) (w 0x123644086c30d82 0x279455e8c81136d 0x1fb434082050646 0x193c35480750d1e))) (q (q (w 0x19344458651100e 0x149c13685c10a1a 0xb8414f88e900eb 0x26de23888810a1a) (w 0xa9a6ecc1490a45 0xa9e2388a8b0cee 0x2c84153894111d1 0x2204327864d136e)) (q (w 0x2d1459042a788e2 0xa7c03a8570936f 0x1d6440850d05c2 0x2504228888114f9) (w 0x2a8203ac88100ea 0x11f44408bfd0452 0x222c2aa8a0e8453 0x7043d0807d0c9a)))) (q (q (q (w 0xa9c42186610452 0x8a6241873f089e 0x1c403f89c10031 0x2eb41c482250aaa) (w 0x183c2f2868105ea 0x1aa450786970d36 0x113c42188810cc2 0x2504321864d1116)) (q (w 0x120c39f847d054e 0x8a44408aa10a0e 0x1554445407580ea 0xa9e202843c8453) (w 0x1e226f8c3c10d4a 0x133214ccdc50532 0x3ec2674dc581f6 0x37ee32580749bef))) (q (q (w 0x102701c3c109a1 0x9410d404187be 0xf046fb4025851e 0xa345bb828e9c33) (w 0x10142a7885096ef 0x389624884d09c3b 0x10146974e2d8782 0x113c4914e338922)) (q (w 0x39f615489029247 0x3812453c3bd114d 0x6d42a54e0588ee 0x3a26212869c9d03) (w 0x15da745c65b100d 0x113c2b14e8d826a 0x3a4e15488949d23 0x1874750c44f0ac9)))))) (q (q (q (q (q (w 0x3ac62f28c409d47 0x3ade0aa81bf0319 0x32f40c681510e11 0x1e040dd873f15ee) (w 0x1e840dc87610366 0x1c2257bc195034e 0x2bdc082810b1ad2 0x1e843b087810e7e)) (q (w 0x69c0dc81b30376 0x42c082870895ef 0x4ec45080c09d73 0x3b0e29f85749d7f) (w 0x15ca765c5fd0d69 0x42c6854ecf8a7e 0x26f409d4ed3827a 0x2af439f4ed78ae6))) (q (q (w 0x25043c0850f035e 0x2bdc43888810a7e 0x36760458d9c9db3 0xcba6aac00d1aa9) (w 0x3b6457b88711102 0x1e84213812e9db7 0x1cfc0d787810346 0x15cc44086ef1db6)) (q (w 0x2bdc4388ed9032a 0x2bdc43881950aea 0x366c4484edf9db2 0x15cc377846504ae) (w 0x2bdc43888810aea 0xa6c0aa881d1db2 0x54c3848c690fda 0x6bc3c08edf02a2)))) (q (q (q (w 0x1cfc0d187a1032a 0x37fc3f642579db6 0x366e1c5838f103a 0x382c0668ce50e11) (w 0x2bdc438819511ee 0x6d439f81a10f42 0x3b6614a82570ec2 0x120c0a381351535)) (q (w 0x3b643f6829d112a 0x6843d08881052a 0x6d439f8af710e2 0x95c3b081ab0f02) (w 0x182c1b687009537 0x17c444c83330736 0x338425c8a8b0d82 0x15d42b98895089e))) (q (q (w 0x654440853f028e 0x2dac0d087a11b36 0x6d439f8af710e2 0x95c3b081ab0f02) (w 0xe6e0148a1c8667 0x37fc70580cd0e12 0xccc00c809311ee 0x1e046cd81951536)) (q (w 0x1e840da873f0356 0x21c412b87610342 0x32045fe433395ee 0x18458047018ae6) (w 0x2ff42b483fb0666 0x1cfc0d587810e02 0x1d840d087a1036a 0x65457b887104ae))))) (q (q (q (q (w 0x54c0ba4a9b9102 0x338425d833300c2 0x1e043808a9b0aea 0x6d40d587a10e7e) (w 0x21c412b87610342 0x95e440819515ee 0xcce35786a31489 0xf6a522c38f15ad)) (q (w 0x1c2254dc4db0cb2 0x343435a4ad7819a 0x2c060df878095ef 0x13946cdc64d1131) (w 0x3b6e32c88551db3 0x291276fc65910a9 0xdf43e94a458be2 0x29c653881929dc3))) (q (q (w 0x46c6af8d4f0525 0x3b8e052865b063e 0x2522772c0710879 0x2740f149498382) (w 0xb546d54ee7926a 0x30c6618844c9dd3 0xdaa21dc4590875 0xef426843138626)) (q (w 0x3bb6248851c9dd7 0x93c5318ccb001d 0x3bbe22c84389997 0x36624d80f101b1) (w 0x112a078c2111a2d 0x147224dc3d50306 0xb245a84ef18a4e 0x3bd617a869a9de7)))) (q (q (q (w 0x189a77bc4051ac9 0x1ec3d14ef98d46 0x20c5e387b49df7 0x3bfe20285249dfb) (w 0x3bb22c5c7110b15 0x307c1ff47118802 0x35ba776c21b003e 0x9126b7c00f0016)) (q (w 0x2940e842018402 0x2cc0fa833f13ca 0x38bc15680a6848b 0x2cc12283430022) (w 0x3c063618dba9c5f 0x1b044374f0384d2 0x36b43fd4f058d86 0x3c1e361886b10e2))) (q (q (w 0x3c02784ceb10571 0x3c2e0fc81f303ee 0x341434c83811e01 0x3c3e1e48afe9e1b) (w 0x226c35888e91282 0x193c4ce8de708e2 0x2e8457f4f118cb2 0x226c474894114d6)) (q (w 0x3c4e6f3899d08e2 0x226278ac6bd103d 0x12443198f178d7a 0x2dfc3c14f198916) (w 0x2be429f85270d7a 0x2dfe6f3899d11d2 0xb0435e8cff0f05 0xd340418b7f1e32))))))) (q (q (q (q (q (w 0x160457c853f0d46 0x250429d8b5b0796 0x2674238889b11d2 0x2bb40af4b7f9bce) (w 0x11c41b48c3f118a 0x3c5435e8de7133a 0x1a3c29f8f1116fe 0x3c4c5ad83cd0d2a)) (q (w 0x226c47489410a76 0x33fe6f3899d08e2 0x36c12982851a25 0x2d6c1f7827b19fe) (w 0x14ec4a08f130bca 0x379c23888e91136 0x3a7c1294cff933a 0x3a7e13080db0822))) (q (q (w 0x11ac789c6c109a9 0x14dc29d8e9f08e2 0x8ac16189ee9e37 0x184c1e286430d02) (w 0x26da78ec2610c2a 0x3a7c1d785e3083e 0x3c6c7828f0b1e3a 0x185c3388bc2936f)) (q (w 0x15c474f8f050bc6 0x11c47858f1c9e3f 0x1a043218f129e43 0x11941428d110456) (w 0x3c1415d82bf08d6 0x9844db8f1f1e42 0x2faa78fccff1e22 0x119478983b90a6e)))) (q (q (q (w 0x1dda5f5cf0508d6 0x3c8636188710e4e 0x98c7868cd9124e 0x149c32181ef0bca) (w 0x1c04e8d4e9e47 0x3c32128c25104aa 0x3c9630c8f0d8b86 0x3bec6d882c1166d)) (q (w 0x12443518291014a 0x2cde7888cd51252 0x94c5b680071a9d 0xcfc1a08f009a9f) (w 0x28f43638289166e 0xc8c6a789c30822 0x1944325848d0d02 0x94479286950c1e))) (q (q (w 0x19842938b991e46 0x3c4466a846708da 0xf1432686431252 0x2fac78f8d4708e2) (w 0x1b0c4354b3799fe 0x179413186a09b63 0x34b46358cf89e47 0x123267cc6a50d46)) (q (w 0xd0414c8cf90c96 0x10443408a3d191e 0x32542ee860f0ca2 0x353c5e38f251386) (w 0x2cdc6d88f2304a2 0x24a41e286430c9a 0x11b42338d4719aa 0x33fc7888beb08e2))))) (q (q (q (w 0x2c8214ccf1f0472 0x36c2f185c10822 0x123656c861b0c3a 0x74251ec6c11129) (w 0x353c0088a790682 0x33fc3408b4111fe 0x3c142b8853f0aee 0xecc06d8b1703c2)) (q (w 0x389247fcf111642 0x218c4028b378202 0x12444314bc78f3e 0x22225f5c6c110a6) (w 0x1b04351888f16fa 0x28f447f863517d6 0x104458b8b830c96 0x15c429d80db16b6))) (q (q (w 0x3c7c14c848d1e0a 0x2d6a14ccf1119fe 0x193414c448d988e 0x11c4785429999fe) (w 0x3c0c5eb48ff9136 0x1854340822b0586 0x1b0c4364b178b0a 0x24a43258f2096fb)) (q (w 0x311e47f8b990a4e 0x1b0c4388ef30ff5 0x33546238696991f 0x190c79289271e22) (w 0x119c1dd8643162e 0x11c467f88ff08da 0x188f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,74961887142613322904313953),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,26598987721399481596559367),(12,11677450286),(16,74961887142624318423302241),(18,69519950035413760916914343),(24,10603716638),(26,1026942225639629000),(28,65289410570967669760229511),(32,315820256189040086022676158314906763001990),(34,3570132469184064351383507946291334),(36,117660227911766),(43,69521130771167260804972683),(52,797222905616375946),(53,39216363952735839507381492535377657994),(58,9187568552323432063090),(60,72846267147482891965497520),(61,1121528809910419486),(64,75264524651110567131840598),(65,14362820694),(86,8965964399368870273158),(88,114910240563337),(91,720663362091008139),(104,14564114495),(108,40213487833089871499438319610413367443),(109,114363102224523),(112,64383048328715367900954771),(113,8117409665079062012051),(118,1085492868750647441),(120,56524034363536646295699598),(126,74962293182703809349656776),(127,8486466158036507517062),(129,1085468127255675049),(131,125904685375521),(136,1094506661450473502),(138,6936818045462168944774),(151,544759207414955676838149693580),(153,6899902026121131114550),(154,1085489020795486384),(155,8892294512816187121750),(163,1085491220019667089),(166,56219552140115027360890938),(187,8117382631936224346265),(190,8301994203254759858316),(195,85222285762590),(196,5903674260600472608903),(236,247605539200129040543652315146),(237,8744526873552199966818),(238,56524034381555443589898378),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,1859767),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,16108011631),(255,9003105606939358675099),(256,140212951860156608998548150087440264151046),(259,1099001468609331356),(260,10847144907794660253702),(267,819754099772031030),(268,1085497267870728368),(269,1035927981128999046),(276,73148498102417163108868110),(283,75264192573692292235722913),(285,33247747701406211737231398),(290,616556708301394990082227929231),(291,9187564041576979857568),(296,8486466158038588162219),(297,95669055742090),(298,102266125508746),(299,16241279009),(301,8855486620551492485288),(306,74962256289190918019350625),(309,515044717463179285298995609736),(311,544755278406032920444406988938),(312,70375925309487),(313,130302598029450),(317,1085495068646301872),(318,69520134529876093897367686),(319,8486321961477389803534),(320,129757473112221),(325,932332544376094865),(332,972891330442297473),(335,1121528814205796553),(337,75264044999739703767072925),(339,4058765631409311236110),(347,1085494517682217105),(349,131953275027600),(350,4464503913093844484121),(353,15839207605),(355,557138004341028356952142577697),(358,11289920815357093109778),(364,1099011912359174291),(365,837769598330101906),(366,9187505493131415257245),(367,1089971177462849682),(368,9187564041576979701936),(373,2596448045215144054438988616368194),(374,38690090808142421167611936),(377,14765433011),(386,4243161012903637934105),(387,517946946456313882),(388,213862125977699),(393,842274847426166938),(395,12416393279),(398,614091105752709616088798388432),(407,1026944424863801489),(408,123617129618052972596756514),(409,8117121401712728801312),(414,8892375604000980631728),(419,136351858475160),(420,73146985798218124566413458),(424,126458199400534),(425,38219706691601532352730714061180592226),(426,9187505493132220924064),(427,752164363649351735),(428,549471593488007194),(444,247606446115881701997610811420),(457,102816485359770),(458,544997681010171936),(461,6862977008377401524359),(470,1117024664621359272),(479,74962293182703809685225672),(482,1085492868750647503),(483,12027736546106405347334),(489,69823878775441777262977166),(515,8301953677456122576942),(516,1026919682966642856),(517,65288783368158364753363089),(519,14832746699),(522,6899798441129268748321),(523,338961285152703897763948327295278269145246),(524,1085485721589465289),(532,112434824135641616947281972),(533,9187582063122516156623),(534,932341339932188702),(539,495439944778072134),(540,495439944778072078),(541,4169459600052776476686),(542,495439394686681102),(552,75264524628598618993664208),(553,544988886527975456),(557,1062974870949298376),(561,166077735810094322447788948107276836995106),(564,1026937277300465809),(567,1035947225669755014),(582,69823878811473872548389068),(583,117655193960495),(587,2312442310028077872559061452996626),(589,64987437582154625537237127),(593,1085494517279621265),(595,133605428469948),(597,8892357587952868196564),(598,38690090848697359412887599),(611,599232498078472524454871580702),(613,48384350765126),(614,48384350765078),(615,48384350666774),(616,47834259308566),(617,1013430876330262673),(618,1080980472493310064),(619,1094478076094660755),(630,85772108693537),(631,9187564041576979865776),(633,1026944424595751072),(640,1121521666105204940),(650,4722911452513444487200),(651,4722803380417313636369),(653,5030592243527497689371073267327063),(654,549489738181656650),(655,414381199000682522),(656,549489738181656602),(657,549489738181591066),(658,549489187821797402),(665,123314123386407213708361757),(666,123616354679154344234074141),(675,4722803382066648186909),(676,61357486868970853215559722),(677,576491541783379985),(678,9150620955552495968287),(679,69517293321412793862840334),(680,1013412731167056011),(681,968387730009702535),(682,463918595744325646),(683,396364600662286361),(684,8855279415932480438384),(686,824246703410593939),(687,1117015867454570701),(688,576514084792107040),(689,576514084792041504),(690,576514084523606048),(691,15436726383),(701,1022377595532795974),(703,1982691),(704,1884387),(705,2271889873848535090615370251567138),(706,15906513073),(707,37178785865093753489162280),(709,2271899769509577041454780643360774),(710,70376865177688),(711,1013430876867133593),(720,932353985255563403),(721,4058752127206894788655),(725,128106460790951),(730,7969961829224621981831),(731,1675403390463148084),(732,7301964596778011540718563023716422),(733,1121528814205984944),(740,1117024664621465768),(741,69521536640073127620591777),(742,1117020816129196200),(743,1117024664621220008),(751,1094477525197996179),(752,70376127029307),(755,74960116115567355374207008),(756,131957301805228),(767,122105640351707897185026094),(769,133054732320879),(770,316949526463956654768890773536),(772,968361891486376071),(774,4722875446807511826479),(785,963853888912629777),(788,7674777890847519400091),(795,136905037152437),(796,53332220182559),(797,136347495817319),(798,75264524628598619060306077),(804,1117027414004367540),(817,113808983597127),(819,5030634338326197125454892157722824),(820,9187564044325423358157),(828,842274847291981996),(830,1121526065225236665),(847,9003074082840069505181),(851,66801121247811466251387016),(854,5387097863744825597977),(856,72846267160999738832773327),(858,70376932360254),(859,1116963084386025534),(863,508960090113040416),(866,14351864145614343323654),(867,8486466158039661658246),(868,2312442300355490579888528234397714),(869,98414411309094),(870,14315123789751604543522),(871,15089887040847405711394),(872,1040445326933483655),(874,123155504037921),(875,14499591230488700059682),(876,14794739135668052885538),(877,463042773885921388897512120342),(878,6973711533059362496566),(879,12215107647),(881,6899911046515867771027),(882,544965794635972625),(883,3186995),(885,977328953398583327),(886,80273610948675),(887,1026944424662892697),(888,3187015),(889,3318087),(890,14942313105852063088706),(891,15052993570294320398402),(892,4722911448664348295199),(893,1117025764669882573),(894,5829828728713110102049),(895,9150675063623774535852),(896,68917073725732523370324113),(897,842269349062525062),(898,64683471917113263037997073),(899,1035908187906162790),(900,1089951383434608754),(901,1080944184179867760),(903,680106771759169623),(904,7489927596308710514775),(905,702641815480746012),(906,1116972981198831736),(907,936862535503962257),(908,13761568335255637671942),(910,80273610948714),(911,396364600662482975),(913,86871888756769),(915,4243165518152532975645),(916,102815075917981),(931,684627416971264024),(947,1117025764334338260),(962,122408203798455938494070850),(963,1013423729169260689),(971,1099008064873668765),(978,67706302975003145121497238),(979,4243188036150737166358),(981,3793261258953570530098275106111542),(982,16107815023),(983,3948067152569081397327),(984,927821796849270862),(985,8264983604474263158880),(986,963869287847886934),(988,1085481323139809415),(990,9150675061427435962580),(991,8892375604000980705456),(992,6899793937529641377825),(993,1026919683100868776),(995,932341891634348167),(997,576521232624345150),(999,4501487489728901693519),(1001,846779546229653676),(1009,5903674262249538740366),(1031,9150593984536695742522),(1061,5839020054),(1101,16175112400),(1102,131956832059503),(1103,60480119693347),(1104,125359158403281),(1105,113813010628689),(1106,113813011112078),(1107,896275155826376783),(1108,131956831797359),(1109,576490991624912913),(1110,4058747620858488348719),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,1040445325188653191),(1114,8264979067335235330075),(1115,1026940026482163865),(1116,576523981604741182),(1117,12215238719),(1118,9150593984535890436142),(1119,4722803380417380745247),(1120,136129065463174158265326177157794008154129),(1121,576521231550365755),(1122,9150427321111833264248),(1123,66524144877606),(1124,819743103312715800),(1125,1026940026280878283),(1126,8412692695292820635790),(1127,837756400364691489),(1128,69521130730605173451858054),(1129,60150922534374572320473226),(1130,72846340956976084891861126),(1131,1080949679992873053),(1132,1080949679992578107),(1133,8892267494516890919078),(1134,932333094467477639),(1135,1523835),(1136,12483739711),(1137,9150670557827942449320),(1138,7637789816663504404615),(1139,1103452285570842680),(1140,1085491220020134095),(1141,13825335343),(1142,123155906691105),(1143,12483674175),(1144,131955220668463),(1145,544965794837291033),(1146,1094477525801844870),(1147,1013406134097330321),(1148,968374535870169230),(1149,4722911480553876947000),(1150,544999333096521784),(1151,132506520772737),(1152,1085497268139466959),(1153,576493740873744415),(1154,1013424278857834649),(1155,1085491219751624864),(1156,1013428124329910414),(1157,932332543839166510),(1158,4058644027621698166801),(1159,5903674260600472125494),(1160,932341340871843994),(1161,963850593868234838),(1162,932341341543014539),(1163,8302003194510626160776),(1164,55011991501149145550733358),(1165,55011991514685236757053486),(1166,576493741612072992),(1167,1085491219751575712),(1168,123155906568222),(1169,7711315536895384223775),(1170,69520097636323618739052558),(1171,123157785616442),(1172,15033442394),(1173,80273610948698),(1174,707150362641645626),(1175,1008886590141939808),(1176,837749804301860922),(1177,6862904954082770862138),(1178,932341341542989959),(1179,13691871367),(1180,1026944424595808416),(1181,6973445754703065645081),(1182,1026944423991443609),(1183,517964540790104138),(1184,125359426871496),(1185,968361341193633816),(1186,396364601467789343),(1187,131948845293658),(1188,1013412731167154326),(1189,596757223126894354574133182506),(1190,8264857495984155508782),(1191,1026944424327389391),(1192,5866771760855215292522),(1193,414381199000559647),(1194,1008919576832491553),(1195,7969714099905612644415),(1196,1876188),(1197,7896026205551691227270),(1198,819735405792378934),(1199,792729753295634571),(1200,123155906379809),(1201,1117010367546572857),(1202,9150593984536427307062),(1203,9187442433390716469448),(1204,1117015865104793657),(1205,932341340804694166),(1206,932333094467510411),(1207,932347937941610635),(1208,932341891634380959),(1209,14315123807345938333762),(1210,1876156),(1211,7490202348875288789131),(1212,788217906391629963),(1213,720663361889706131),(1214,842261101920067731),(1215,716150965162065966),(1216,842260551895662682),(1217,788217356300238987),(1218,842269348257251467),(1219,100065155334207),(1220,1117025764669620397),(1221,102816552321087),(1222,1080977169931051089),(1223,1085492869623161041),(1224,8302030243596516327454),(1225,136350046101534),(1226,4501523518525920698394),(1227,136353804197974),(1228,8302030243598126940214),(1229,9150548933144977547322),(1230,16644833409),(1231,134156526518476),(1232,1008889885857423391),(1233,119309226336310),(1234,131951999442974),(1235,1040432130981970062),(1236,1035941174596984862),(1237,1089997560506671187),(1238,113260301770782),(1239,1035930179346415677),(1240,1089973374874959933),(1241,842269348726947979),(1242,927825091356794911),(1243,616560940685610409135783108737),(1244,576491541850488863),(1245,783706608773414958),(1246,121508115734677),(1247,126457662529583),(1248,68915671633582329186009230),(1249,932347939015483531),(1250,4280162589091381600311),(1251,1121528812259319953),(1252,132505715417264),(1253,16107552879),(1254,783709904019308590),(1255,123152752181295),(1256,123156980162656),(1257,3948013104425213616154),(1258,810742502202212376),(1259,1040445877024571527),(1260,98967590600810),(1261,842269349196734606),(1262,968361341596418201),(1263,136351858475181),(1264,846779546565034131),(1265,136351656902713),(1266,833263249520951440),(1267,842270998531358858),(1268,1035927975893524519),(1269,8486322025257252348046),(1270,65289669010057027776749704),(1271,1026919682631098536),(1272,9187505493132019638479),(1273,7651246166),(1274,102816753819802),(1275,1008919575892967457),(1276,131953073455153),(1277,79171347496993),(1278,132505110683753),(1279,123154966855713),(1280,15369633904),(1281,455612715245090992391564951686),(1282,8053899350),(1283,83568655515672),(1284,136346555850807),(1285,86867928891425),(1286,136355750281302),(1287,8053997654),(1288,7651115062),(1289,56826413369817163788238870),(1290,576514084792041489),(1291,936862532081139847),(1292,85772108251169),(1293,1040445877024710791),(1294,837765749099577482),(1295,52896777140706607632973856),(1296,508940846511816736),(1297,86871888314401),(1298,8855450584058294812829),(1299,136349642858551),(1300,36876480744837932821069866),(1301,8707854061786857488466),(1302,3800308533151081553942),(1303,72846340947973834312122568),(1304,837765749099683982),(1305,932333094467453063),(1306,1103452285570973752),(1307,72846488503903778604712080),(1308,4722911452513108885536),(1309,433329189410821919893883805794),(1310,133057014145138),(1311,4722645738485893562397),(1312,113259899117592),(1313,517946396499173414),(1314,8188207151),(1315,86871888822305),(1316,8744306190573187645514),(1317,65977879126102),(1318,123153356161078),(1319,16710811702),(1320,792729753094414482),(1321,1117027414004408500),(1322,463901001410535438),(1323,252231819058208793),(1324,252231819058208790),(1325,517946396499173398),(1326,15839494325),(1327,120958024523918),(1328,103915594293390),(1329,96218677321870),(1330,436897548205604886),(1331,36876480744838482845556810),(1332,4243237584543737667631),(1333,1085497268072218825),(1334,1044962122311188519),(1335,851250702478344224),(1336,67707483566623862532800662),(1337,932336942758183047),(1338,123155503726625),(1339,14564319433),(1340,936862535503962271),(1341,968361891486474387),(1342,1026944424595816648),(1343,74962293209726508034818248),(1344,8744306190573187448874),(1345,1103507267595632840),(1346,95667712679960),(1347,1026944424662982860),(1348,1013430876397363357),(1349,1121521666642092236),(1350,8412710712440176369806),(1351,136351858401432),(1352,824254950418817166),(1353,1026944420635943057),(1354,720663362090942603),(1355,932356186829086879),(1356,1085491219147604166),(1357,65289927305010855409795206),(1358,13825335386),(1359,123155906248737),(1360,1085492869623087313),(1361,720663361889640587),(1362,70376932360251),(1363,1035907086716551217),(1364,9150598488137598763160),(1365,3800385093794521276433),(1366,1094477526070542490),(1367,123709823721632),(1368,15839469781),(1369,53332421574685),(1370,136905507045596),(1371,34760196392146287500435482),(1372,68915671611059932532818076),(1373,95665162469422),(1374,1013428676904296593),(1375,927828394321231905),(1376,136353267327054),(1377,1013397337668722827),(1378,8597119600884155211944),(1379,53332488683552),(1380,134156526256300),(1381,576493191117930525),(1382,67623992098848),(1383,1013412731167121555),(1384,436896998114123801),(1385,544969643799281696),(1386,4722803380417381130272),(1387,8928922272640055427186),(1388,1121528813870252208),(1389,134156258123989),(1390,132505110650929),(1391,72845455022300008533983257),(1392,3948017612972643049501),(1393,36876296263881448235851818),(1394,134702725243050),(1395,16241352795),(1396,4464621029226963206169),(1397,4243161012903638130719),(1398,114363102093451),(1399,136905037152469),(1400,936862535235395729),(1401,788217356233130129),(1402,9150548930945954291766),(1403,133049497796670),(1404,16644055130),(1405,8265069172313467617339),(1406,3800425643785434161174),(1407,9150670554527931424966),(1408,8928949298636335759388),(1409,4464630041924447559750),(1410,1121521666642018464),(1411,932332544376094859),(1412,8892380109248801398926),(1413,73450656103665879947215002),(1414,614082943437090065134238744622),(1415,9187564037178396377293),(1416,824246703410585742),(1417,932333094467453073),(1418,72543260834744847966658703),(1419,41377170873504813524100001698655117441),(1420,1085491219147604103),(1421,102816753819818),(1422,62569327575904597452873782),(1423,8412728728488490205391),(1424,8486466158589753508040),(1425,123155906789409),(1426,4722884455656772460606),(1427,123159127646304),(1428,4243215057748501389391),(1429,130307229155533),(1430,6309335972843594014818),(1431,289712427268365160154757873716),(1432,1117024664621293736),(1433,133606502006965),(1434,126454441304094),(1435,4243161012352741466143),(1436,74959009283906837427200087),(1437,1008923974476701785),(1438,133606502310101),(1439,123709354016928),(1440,16107643061),(1441,1099008066753142984),(1442,1121528814205984976),(1443,544969643799085081),(1444,576490992094674969),(1445,7637740263871517638790),(1446,1117015867252736089),(1447,64684246680382504472526987),(1448,391843957598208031),(1449,576519582283063358),(1450,14429929535),(1451,576527829694013502),(1452,1099010815867715793),(1453,114363102494918),(1454,1013405584475693119),(1455,4464548949090386550809),(1456,1121528263376281804),(1457,846779546229530781),(1458,896304297448423559),(1459,7895990143215137570841),(1460,544757696257681158551681302668),(1461,123708816728209),(1462,95669055742095),(1463,601701730873113600380110192774),(1464,72846488431803294082859040),(1465,302092130261716851470801526863),(1466,102265051635847),(1467,8597218666330316988586),(1468,72846304018449742578434192),(1469,8892357580804700209309),(1470,15033442410),(1471,74962403800110160241762363),(1472,4243233079294843084879),(1473,1049465171377447046),(1474,69521130771167260872106184),(1475,8486466158589753524424),(1476,127008626122806),(1477,544983389170819097),(1478,6752292044734167334958),(1479,134155184070813),(1480,8892123369431062618246),(1481,65289927079803932852248712),(1482,544983387359035423),(1483,12214820918),(1484,125359158263965),(1485,1117025764334338265),(1486,113261912383542),(1487,70376126898235),(1488,132506990485703),(1489,132506990485680),(1490,47152829808888300381601824),(1491,932356186829086859),(1492,576493191654801437),(1493,123160135016604),(1494,1089970077414260850),(1495,1089975025887764626),(1496,8929066404872709161106),(1497,896279553872953431),(1498,8892357587952868163744),(1499,8892357587952868188320),(1500,6715331001493094449206),(1501,534854176828936409132123234440),(1502,6973711534709032681518),(1503,4058765631409378418702),(1504,85768417263649),(1505,134156593627341),(1506,1121521666105114777),(1507,72542264503352551319199814),(1508,8929070911221921120426),(1509,1013427025824710702),(1510,6715330993793694294070),(1511,120960037912749),(1512,1026944424931434711),(1513,8892393620597372199057),(1514,16376365229),(1515,1062974870412394684),(1516,716156463526002742),(1517,134156593365165),(1518,932332544577454225),(1519,123153557487707),(1520,932333094467485841),(1521,517963990832963654),(1522,8486479672687237652682),(1523,1099008066753077457),(1524,112434602770209682158682194),(1525,1080981566971076691),(1526,517972787932577842),(1527,94018647244934),(1528,4722803379867624931353),(1529,98531217830747915955060808),(1530,72846488431799445792153632),(1531,9150670557827942441133),(1532,450658839430619424624453533712),(1533,14315123789751940145186),(1534,1026944424931295389),(1535,851283146058317978),(1536,102816485294234),(1537,968376734960574611),(1538,13825433678),(1539,481935743771074586),(1540,100063007858742),(1541,4501442453182267760666),(1542,819708464468508697),(1543,1121528814205870288),(1544,927841586246377526),(1545,1049465718582927530),(1546,436899197137412125),(1547,1040428282691068039),(1548,6899875013319594303622),(1549,932341891634348177),(1550,119311374639250),(1551,109413622153383),(1552,8486322025257252274310),(1553,576493740806635537),(1554,1040440927074992270),(1555,1085463728604979342),(1556,1013397337870123150),(1557,1013412731167154318),(1558,936862535235526815),(1559,8117414157133615882380),(1560,113812742193290),(1561,14765400237),(1562,932353986262196362),(1563,74962403921707350382526642),(1564,896316391606640786),(1565,968376734893449369),(1566,1040428282691272873),(1567,103366643761299),(1568,1085497266528559277),(1569,132505916629165),(1570,1013428127618302105),(1571,8892393611801346564225),(1572,1085481323207401670),(1573,8744306190573187645482),(1574,846779545021571226),(1575,36876296263881447094837295),(1576,8929066404873044705419),(1577,788217906391597191),(1578,74960116115567355239989295),(1579,48060594291948071934803992),(1580,6899906535768877908119),(1581,98416425255046),(1582,56523739193092021818949664),(1583,517972787932479526),(1584,38687913889675890307342361),(1585,481939042305957930),(1586,788210208669253766),(1587,4501415429385480650778),(1588,788217906391621767),(1589,36876480744838482845556778),(1590,968361891486351495),(1591,576493191117905937),(1592,8855473083357954695207),(1593,8265082711149895884847),(1594,6457076578413041164321),(1595,5313207278264977317920),(1596,927840490828922958),(1597,770182610516664346),(1598,1116992772810154000),(1599,74959156781272941785112607),(1600,1013428676904345745),(1601,614073270923579870046956412960),(1602,963870381855465495),(1603,824246153117778006),(1604,963870386017198219),(1605,123156980039743),(1606,783706608773414975),(1607,599230685575218327299882942495),(1608,8412728726288862544029),(1609,716156463526002778),(1610,8412526042313250930856),(1611,68917073748276913007493262),(1612,1080949679992332315),(1613,846779546095444141),(1614,4722875420416011395089),(1615,103915124400186),(1616,15839232093),(1617,846779546095444138),(1618,14429921343),(1619,1121528814205788361),(1620,810742502202261534),(1621,1117025764334076084),(1622,846779546699489450),(1623,824254950485901447),(1624,851276548451590279),(1625,842260551761551502),(1626,15435948079),(1627,74960116142588953004081182),(1628,4722803382067185049629),(1629,101716571013289),(1630,87421443252359),(1631,8264857502583775559738),(1632,3579078226248483471389),(1633,8929066404873380405418),(1634,121510397894802),(1635,1117025214175502509),(1636,788217356300238983),(1637,68915671611061580860604555),(1638,1013397337601654926),(1639,792729753027223687),(1640,788223404620783751),(1641,846779545893945483),(1642,123159664664662),(1643,963870387493060671),(1644,136905507045564),(1645,14832722075),(1646,9187325328253854843050),(1647,102816485359786),(1648,1026944424327389329),(1649,833262699832221838),(1650,96768768532615),(1651,8892141388779454971934),(1652,1008923428546789520),(1653,126456051843135),(1654,819754099772031039),(1655,1085497268139139241),(1656,752189109372567687),(1657,1013431425616298014),(1658,837766299459616934),(1659,132505916514461),(1661,65289410570967669760229521),(1662,133051511169054),(1663,136353939054721),(1664,8929233021562488823895),(1665,544988887132012576),(1666,136905036882101),(1667,96768768655499),(1668,9003092095590183960748),(1669,4564077006535383658608659358941318),(1670,1982587),(1671,1085491218744606873),(1672,128104850071694),(1673,113812943519882),(1674,846779546430816403),(1675,6899834472126385078406),(1676,842264950210781318),(1677,6936818041062713122950),(1678,117659958689855),(1679,576491541783371793),(1680,8412728725739174199456),(1681,7896048723000072126550),(1682,8117346603139205382289),(1683,12483674158),(1684,1103507266723184821),(1685,86871888846983),(1686,517963990832963606),(1687,4501419935184466886730),(1688,62126165450784),(1689,72846488431799445792161824),(1690,4722803382617142657056),(1691,131957301805227),(1692,549505682375450686),(1693,72846340947976033335107729),(1694,85769021300769),(1695,824246153520562329),(1696,819725506227716150),(1697,136347495817295),(1698,96768768458791),(1699,16175112368),(1700,824246703410618515),(1701,69521130766659259036942470),(1702,569517103240364572985693126790),(1703,8486466158037782855851),(1704,1008919576698273825),(1705,515045623493308057539496787994),(1706,96768768565387),(1707,1080987066341130273),(1708,788217906391654539),(1709,824246703410593945),(1710,810742502202146832),(1711,6752296548333794738314),(1712,1103507265045233832),(1713,8265069165717538734161),(1714,4501523517975896342554),(1715,4243161012353009967130),(1716,87421711687819),(1717,4381495706021261492624337325392006),(1718,936862533691826311),(1719,8412526041763293757582),(1720,6789226075725204021383),(1721,1116991675178483832),(1722,8265105178570498179094),(1723,8929233055646141317142),(1724,896269658066968598),(1725,7711220964601677668431),(1726,7490202348875825733774),(1727,36876296268389995665547306),(1728,9150675063623774535857),(1729,1117015863494377505),(1730,103366643605651),(1731,977344347165614102),(1732,8412728729038313152669),(1733,36573806464478319221088278),(1734,100616991866926),(1735,8412557571359201657000),(1736,1026919682631073959),(1737,8929151952371149840465),(1738,4501523526773063172146),(1739,86871888060443),(1740,7490224873471770607772),(1741,133056410091634),(1742,62871780292669494613074056),(1743,569508637365048019613859307578),(1744,576493741343498265),(1745,75264635327079107953885337),(1746,4464630029828476837910),(1747,1008906382692761633),(1748,3948017612972643278879),(1749,842270998262898835),(1750,4243215040154167599151),(1751,96768767647783),(1752,126458870636646),(1753,12483256435),(1754,963853886832238615),(1755,10201554968),(1756,1035908187906162799),(1757,1008905284121591904),(1758,702645114417979425),(1759,544992183452057647),(1760,136353267253359),(1761,8486020236247892090902),(1762,396364601467789337),(1763,824254950485975175),(1764,1035926881885814886),(1765,4464630029828476887065),(1766,9150620988537844391975),(1767,85771571437601),(1768,576527829694210110),(1769,391843957598109727),(1770,544992736026746935),(1771,16107135088),(1772,4501419935183594053661),(1773,134705208270977),(1774,131956428628064),(1775,66524144861216),(1776,1294399),(1777,1117005969499996217),(1778,824252750724522122),(1779,16644964481),(1780,1035914785915191329),(1781,9187406391946964574286),(1782,1085463728873529489),(1783,702640713217318928),(1784,38991805749724359965663246),(1785,810742502202245148),(1786,792729753027199111),(1787,396364600662482969),(1788,1080962878159519856),(1789,1121528813466951794),(1790,846779545021571229),(1791,8301877102517555536017),(1792,932347937874485393),(1793,463918595878543382),(1794,1121528813870391501),(1795,1013413282802032797),(1796,720663362091032723),(1797,788217906391629969),(1798,932341891634380939),(1799,7637789812264853913735),(1800,1067478468093370536),(1801,56523739197617068433391750),(1802,16241868923),(1803,601703543339235547127562600480),(1804,3800425643785434095641),(1805,8892294512816187367510),(1806,569517099661317876882403319822),(1807,1013428677307007121),(1808,117655999504470),(1809,8412728726285708402833),(1810,517963990765715478),(1811,117653515804703),(1812,1094492369409720377),(1813,36876296268389996135407695),(1814,4243215057748434214934),(1815,12505464153222072709417864842483512038061132363744049747804294),(1816,133055269265494),(1817,36876480731318886796550223),(1818,36573806509518714615291935),(1819,9150161587290119987262),(1820,136351925100664),(1821,102265185591326),(1822,16644006008),(1823,15436046438),(1824,102266796204086),(1825,8412728726838752960665),(1826,1085497266461581488),(1827,1080947480969617441),(1828,86871619936289),(1829,102264782938136),(1830,98967590600794),(1831,133054732394574),(1832,8486186877131357364311),(1833,8855139800492855271457),(1834,846779545692659869),(1835,131953677680751),(1836,3800425643785433899033),(1837,12281831471),(1838,126456320450662),(1839,1090000864813703348),(1840,8855401009271242760281),(1841,7896044216647773003834),(1842,824246703410520199),(1843,604183656060523893427858374804),(1844,9150512881256066572303),(1845,4501442453182268006429),(1846,1085497266528452713),(1847,123157584068704),(1848,102264246067216),(1849,67705712670180088998838368),(1850,74961702814824861019668632),(1851,932345738918355079),(1852,72846193360509896332935321),(1853,8892357587952867737753),(1854,4722875422615034650641),(1855,941308952808382478),(1856,576491541783322641),(1857,4169428079254035374094),(1858,963853891262038105),(1859,1035913683047768091),(1860,120960306487484),(1861,133056410042422),(1862,8892344074954157195424),(1863,465521978620960357151515959394),(1864,941322697374924832),(1865,1090003058869805073),(1866,133056342933615),(1867,1035951073422860384),(1868,126456320352314),(1869,126454307086364),(1870,15435948122),(1871,936862535638196395),(1872,941322697374892064),(1873,72846340713735518679662624),(1874,1080990369439408224),(1875,74961665921321318558793817),(1876,1089994267609227360),(1877,9150666047630171045977),(1878,1116994970424639603),(1879,1116958684795871261),(1880,132505111339181),(1881,55616380669045303061651592),(1882,842273747041992855),(1883,842260552030011537),(1884,8928940288138948984946),(1885,837753100084658209),(1886,6752224489640446550161),(1887,37887480728195765903539943364824760456),(1888,131953878589552),(1889,123709018079389),(1890,131953073193023),(1891,842260551761551505),(1892,1499259),(1893,576527827814826031),(1894,837770144125821017),(1895,123709554950301),(1896,1035914782559707169),(1897,4564077006535383658611958229401744),(1898,6899906528621179781254),(1899,557138306314228841378277933192),(1900,8929264525868018638935),(1901,1089998111067873369),(1902,7932924206644854997131),(1903,133056410042454),(1904,842272648067399852),(1905,7896138809287613079703),(1906,644075225155715142),(1907,62568515887658852229988495),(1908,842273747041968275),(1909,109407246106646),(1910,574473699432974587808892387495),(1911,4169459600053044912142),(1912,995362593965752394),(1913,4243142982560129671199),(1914,134155184054453),(1915,36876480731318336772235290),(1916,581028131323527250),(1917,1085462078800461854),(1918,9187469458284666486870),(1919,4501487489178541875226),(1920,1008905284121591937),(1922,16107962497),(1923,599232500513712965305242157103),(1924,72845455328593718979920016),(1925,15369764993),(1926,616567892931509490427622809729),(1927,74962293182696662591201481),(1928,14430101633),(1929,1080980472493310081),(1930,136351925149754),(1931,136355683246194),(1932,614092012299275141704619581523),(1933,8302030242498280251521),(1934,616566985757439348351465562283),(1937,1099010814994915499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c36a8c730731 0x3c0465d83410032 0x183c340832305ea 0x1aa41b68c470bca) (w 0x119c1dd86430532 0x11c467f88ff08da 0x249c58d8bc8988f 0xc8c328864b1e0e)) (q (w 0x1a043078bd698e7 0x96012828c99f3 0x194463980191976 0x2c5c6238cf90d52) (w 0xeec32686430532 0x11c447f846d08ce 0x8ac30e4b1799fe 0x17045c34c478b86))) (q (q (w 0x186c56c861d0bc6 0x3ac417a8f00970f 0x2e1c308867c9e07 0x29464789208cfb) (w 0x307c1b28293124e 0x3c045ad865105de 0x192c2f285e30572 0x3354781867d0c2e)) (q (w 0xc8c7888b870532 0x19f667f8b17188e 0x386c10b8ef31261 0x9147178ab919ce) (w 0x1944610809d014a 0xae45ad864d079a 0x14ec4a08ca70bca 0x23a46fd89070a7e)))) (q (q (q (w 0xa641918c470cfa 0x33fc58b8b8711fe 0x1b0c43842459e22 0x1a8c2eb857d0cfb) (w 0x2df41208db10d4a 0x1b0c3fd4241924e 0xac41208018991f 0x1a445e485711e02)) (q (w 0x194432686450d1e 0x17742f286110d02 0x3c02120c64b0d52 0x339e34e8a5d1d62) (w 0x15c208841f0ae2 0x2d1430b8b210b86 0x2e1c1228241194e 0xa6467f8f11162e))) (q (q (w 0x12c02884488483 0x8dc347827500d6 0x2d6c4a083ef0d02 0x15c429f853b0aee) (w 0x1944661405183ee 0x3c1414c82bb00a2 0x14667f864b0482 0x20c05286c1178d)) (q (w 0x19343288cc31842 0x2d6c4a083bd079a 0x28f429d829900a2 0x3c441208f050ae2) (w 0x14667f864b03ee 0x206a035c6c11bf1 0x18d45e48805138a 0x171c3408651046e))))) (q (q (q (q (w 0x1b04429886309aa 0x15dc14c805100d6 0x192c51e853b0a6e 0x904782857119fe) (w 0x147443140519e22 0x193412d84010d82 0x1440f886450d02 0x1a8c3258a3d17d6)) (q (w 0x15c42938cff1e22 0x206a028c2411e0a 0x192c1b28a3d0e4e 0x8de516801880d7) (w 0x33fc17782f500d5 0x214c02885270532 0x1b043bf88631e22 0x90478285710a7e))) (q (q (w 0x28f45f584d080d7 0xffc32580fb077a 0x8c411988050ebe 0x1ac6fc833b0682) (w 0x3c44360885309aa 0x15c429d853719fe 0x1ae02882411e0a 0x1e7a122c64b1479)) (q (w 0x206c0e282c916a2 0x330c4028343147a 0xc8c78286510c96 0x1b0442981ef03ea) (w 0x3c442bb805100d6 0x904782829919fe 0xa544b889f880a3 0x96e164881a80d7)))) (q (q (q (w 0x33fa13ac4011ac9 0x1194789853716c2 0x904782805108d6 0x9060a4852480a3) (w 0xa662e18c470d01 0x3c1215dc33f0d01 0x224a2e3cde70a1a 0x1af46b947278d7a)) (q (w 0x26746238f02945b 0x2d1653b8050962f 0x2a2a5b0c64b0cf9 0x7b45164bc792b2) (w 0x1d8a623c1eb03d2 0x20c67fc5570d7a 0x12e40e8869b0706 0x2de44c983bb0dde))) (q (q (w 0x1374788809d0136 0x2d144a0857500a2 0x38be4ce847111fe 0x226440484911b89) (w 0x14243b186530cb6 0x186a781c6bd09ba 0x178c21781cb00d2 0x1a64a083bb0a32)) (q (w 0x1a435e8f0310ad 0x2c8457c80511c5e 0x112454c83bd1e22 0x23fc5a289410aea) (w 0xeea034c99d08e2 0x11c42838b211c0a 0x2d144b38068885f 0x5c38c49679e22)))))) (q (q (q (q (q (w 0x29346e28756802f 0x124402884dd0d86 0x24a47888cd50cfa 0x259c2338bc50cc2) (w 0x2d1447f8069085e 0x1a43258f1100a2 0x10be2328f1280d3 0x2d142838be51e0a)) (q (w 0x379c0288f051e22 0x1a46f3864d00d2 0x1c662be8ef880d3 0x28f4248857d1455) (w 0x170c78486a092cf 0x178c5c386170cf6 0x28ae0288f1108ce 0x319c015814512d5))) (q (q (w 0x38be3518c2d08de 0x379c44284710ccd 0x1a45a28f11133a 0xd458746678d7a) (w 0x199c0288a8b168a 0x259c4474ef980d2 0x3be442988631112 0xd45458421156a)) (q (w 0x1a45a28f110d46 0x280433380510d82 0x11c421749678d82 0x2d14028850712ce) (w 0x3d400b442f8cce 0x12446968be317d2 0x11c325867d0afa 0x128428584110eae)))) (q (q (q (w 0x137435188cb08ce 0x335478286670d7a 0x209c6d889291e22 0x21b402880690f76) (w 0x5e21786c31e16 0x38bc3bb82411241 0x3c0424886a1070a 0xab4158867d0cf6)) (q (w 0x1084515864b0c2e 0x5c02b8b870822 0x3c2c66a8929006a 0x1b0c333842f1e0a) (w 0x2d140288f110d46 0x267200bc0690802 0x90600b80f58c9a 0x264c0e086bd0f05))) (q (q (w 0xd22217c14b029e 0x319a1a4c69b0cb6 0x20c78a8491085e 0xd2635186210692) (w 0xd24250c6531e2d 0x17402d8471167e 0x10446f38af9001a 0xed425c84b70a0e)) (q (w 0x1a420080511e22 0x379a1a4c241002e 0x2974516450b96f2 0x16fc28582ad0ccf) (w 0xd4210861b0c2e 0x146447f84710dde 0x2d140288f111bce 0xd24120801700d2))))) (q (q (q (q (w 0x1a6360877e80a3 0x1e7a120c6c110c5 0x193402843498d82 0x1b043af4017802e) (w 0x142e360885280a3 0x90455a83051479 0x155c1de84450842 0x38141a480510a16)) (q (w 0x15c426e84fd1516 0x5c2ba81cf038e 0x146405983d2860b 0xebc1da85e30c36) (w 0x116e535845a87a7 0xfb43ddc0b31199 0x33fa251c3bb0946 0xdf40418b5b077a))) (q (q (w 0x28b425184b90d36 0xf4c543845b0bca 0xc146f38993056e 0x71c2b884dd12b2) (w 0xade00b8575039e 0x172c1d883b51709 0x15c46f389590d62 0x2722182c2b70aea)) (q (w 0xc1428c83ed0f76 0x15c44ac8de70d62 0xadc00b8575039e 0x2ad42488a3c860b) (w 0x13342e584210482 0x3e428685071e26 0x71c1a481cf00a2 0x137427e850b002e)))) (q (q (q (w 0x15d415b830508a2 0xd4a15bc9590ae2 0x256435286a30a02 0x19f42be85e30bba) (w 0x19346d88b7d0c96 0x5c78289c719ce 0x2e1a182c2b7133a 0xc1434086110c9e)) (q (w 0x3c046ed869b162e 0x3c144e38ce70bca 0xade00b82b7133a 0x5c23a84731e09) (w 0x26dc6398680860b 0xacc00c86950c22 0x3c046ed864d0d52 0x271c1828b87056a))) (q (q (w 0xd4e4ce8f05002e 0xf4e02b841f0821 0xd4c653841f9642 0x3c1418282b70c9a) (w 0xd4e4ce864f133a 0x3c2c2f18a770775 0xc1415b8353096e 0x3c141a98c0f1e0a)) (q (w 0x112a1a9c305133a 0x114630d8ba10166 0xf243478b7f1e29 0x247c228853b16b6) (w 0x5c47f894114ee 0x116e18282b706a6 0x1fe440883291b59 0x194449f875510be))))))) (q (q (q (q (q (q (w 0x149c041845b1bf6 0x641e583c9157a 0x100435485371a76 0xfbc13d80b30892) (w 0x29dc48f853b16b6 0xadc1a988ff1282 0x11246cc8017060a 0xfbc13d8f1b0166)) (q (w 0x3204228869516b6 0x23fc4a08a77123e 0xd4c29f853b002e 0x912059c305056e) (w 0x1a8c228c52117d6 0x3c441208de70a4e 0x171c64083490292 0x2cc78980690482))) (q (q (w 0xd4c29b853b0a7e 0x5e1828017056e 0x1404237893717c9 0x1b0c41c406996b6) (w 0x1a942cf40b3802e 0xb2c31642b78afa 0x162a165c6a3092a 0xb2c5718243047e)) (q (w 0xf0c44f86a50d46 0x180435282b7074a 0x17542be80b31e0a 0x104c2f186170b62) (w 0x15f45948cd50a02 0x3c1426e86a50d46 0x2cc202899d1e16 0x2df44ce892916c2)))) (q (q (q (w 0x19ec786423f9b62 0x90e782899d0c2e 0x13744948b2916c1 0xade66a80b3133a) (w 0x87c386823d0dad 0x16942dc85d703ae 0x6435286a30b3e 0x178c28082b6843f)) (q (w 0x36c411f89270486 0x19347858f05133a 0x1a8c715423d933a 0x1cd211fc57d0d4a) (w 0x2cc03f82438d86 0xb2e3268db0856f 0x2cc3528bbf1251 0xc1611e8b7d089e))) (q (q (w 0x2cc26e8b290595 0x19f449484f719aa 0x3c1411e80ed0c96 0xadc165c99d1e16) (w 0x18dc78042b7860a 0x3c144ce82ad0562 0xa3c0388438860b 0xc14334861886a7)) (q (w 0x641658487084a 0x8f445083f3056e 0x1aa44ce8f051e16 0x2a2c393423d802e) (w 0x2a2c56042b7847a 0x3c5a165c23d002e 0x2a2c446407580ea 0x2ed2182c23d0d7a))))) (q (q (q (q (w 0x8f42b785691562 0x20246e2876288b7 0x351c22d446f8d7a 0x8f42b4866688b7) (w 0x116c15682b1178e 0x116e11e84770ad2 0x11dc22d85931515 0x12442374487847a)) (q (w 0x1af4502446f8cb6 0x128e2cb84dd08de 0x34c1c4800d04dd 0x128c25042db85b6) (w 0x164c2438af90dde 0x128e11e847708b6 0x195c16d835b06a5 0x1a94319869b05e6))) (q (q (w 0x184c2f28483089e 0x2be420284bb0972 0x15a42b78bb5095e 0x164c15b82cb090e) (w 0x128c2c0823d08ee 0x2ca44cb42db88b6 0x128c18282db00ea 0xb2c2438a8715f2)) (q (w 0x11dc26e845b0b26 0x39a421c42db847a 0x2be420286a50d7a 0xee428382cb056e) (w 0x120c23b844f002e 0x8f435482db0032 0xadc550823c856f 0xade11e856912b2)))) (q (q (q (w 0x79631981e5186d 0x1af43b180fb1011 0xd4e4f1830a85b7 0x133a22dc6a91012) (w 0xc141e0848785b6 0x142426e86530cae 0x265c1dc83b50596 0x128e11e850709ea)) (q (w 0x2ca4182850908dd 0x137427a89970596 0x141c57c84a300ea 0xb2e1da83b9047a) (w 0x2be2251c373060d 0x2a1c18289971652 0x5c560823d09ba 0x7cc0fb8a2c8973))) (q (q (w 0x14ec37d44bb83f2 0x141e35e880889ef 0x1bbc4cb846f15f1 0x12ec27b84b9150e) (w 0x11be11e807509ba 0x38ca25cc23d1516 0x213443c885d0a4e 0x1a8c25c883b12b2)) (q (w 0x11bc27e8075002e 0x14ec5874075847a 0x8f423782b700ea 0xb2c2cb83be80eb) (w 0x1d43108dfb0976 0xb2e1fc823d056e 0x28b21dfc6bd1119 0xb2c1df85bf1d62)))))) (q (q (q (q (q (w 0x8f43108dfb056e 0x185c03a869d14ba 0x194c18242b7856e 0x5c56084dd1c32) (w 0x12ec54389970a0e 0x8f403a86211bf6 0x37ec25d86ef0ec6 0x195c11e80750c42)) (q (w 0x1af403a82b70bc6 0xb2e3298074856f 0xc164cb8657090d 0xc12237c68f0c2d) (w 0x265c16583bf0782 0xadc4a08bd10a1e 0x18846fd8ac10976 0x8f426e801700ea))) (q (q (w 0xade360888880eb 0xb2e03a864d1bcd 0xb2c15b8b290489 0x379c27e850b09ba) (w 0x1d4120823d00ea 0x5c3608840847b 0x1d603a823d048b 0x8f629f81cd0ae5)) (q (w 0x13ca165c64d056d 0x10da243c1c71902 0x134225cc6a50782 0x1b04328880501f6) (w 0x124432682b70782 0x192c51e864f0a16 0x243439e450d9bce 0x1d7c0e2832f0692)))) (q (q (q (w 0xadc28583c10a1a 0x379c352864d0c9e 0x15c422786c110fa 0x90478280750ae6) (w 0x3ec353875e856f 0x28f45f584d101e6 0x379c2b683f70c96 0x21f428582b71282)) (q (w 0x15a636080751e0a 0x15a4482850d00a1 0x21f415b82411282 0x4ea028c6c11e0a) (w 0xf04165450d81de 0x142c6f3880500a2 0x1466f386510d82 0x1142165c405127d))) (q (q (w 0x1a8c02883491932 0x90436085271bce 0x193c78282b70a7e 0xe0c70340519bce) (w 0x14fc0e085728483 0x11c100830c856f 0x1c544f182c9058a 0x46408e810f08b6)) (q (w 0xef41e184db01e6 0xea424580750d52 0x2972023c8830a0e 0xac423e8a2d1282) (w 0x6430c8617198e 0x16942cf8dcd0b62 0x17542ee825d008e 0x1af42028a4b0bb6))))) (q (q (q (q (w 0x267425d83bf0e4e 0x1a8c327865d0cb2 0x124402886a90d4a 0x190c3404047892a) (w 0x186430b822b1542 0x341466187b50b86 0x176c2ea82390bba 0x198442884051496)) (q (w 0x265c041884d0ca2 0x1a94351804719aa 0x1244310805100ea 0x80648f84f2808f) (w 0x4746238c51046d 0x141c35480f30232 0x64c1de8ee4846f 0x278c1df823709b6))) (q (q (w 0x3c540e2865d0cb2 0x12ec4cb8201085e 0x14403a86a5133a 0x12aa11bc1450c42) (w 0x190c3388aa108de 0x8ac17789ee858b 0xb841b483670d02 0x17944a086950b82)) (q (w 0xf0e6fd8b608693 0x1a64178857b1e31 0x646638a2d0c82 0x141c2d885c50b46) (w 0xefc1e086570c2e 0x250432a8a6b132e 0x1a9459e8aa10956 0x1d425d8f170d52)))) (q (q (q (w 0x14402383c3133a 0x32c17980ea85e3 0x14dc31f84c303ca 0x2bd4264835288a3) (w 0xb0435483050cae 0xc1624584c503ca 0xc121a9c653077d 0x131422884ab0d1e)) (q (w 0x3c5c15b8201038a 0x12ec1788075133a 0x14424580470786 0xbc41e0835285e3) (w 0x14402383c31e2e 0xbc432a899685e3 0x14402383c31e2e 0x15f4596836a808f))) (q (q (w 0x218442f815b0196 0x179417d838901d6 0x130c34b869b0bba 0x1a943518aa10ada) (w 0xb143268dfb056e 0x714245804715f2 0x3ae03a80510402 0x1c04f8e8f1439)) (q (w 0x39340208eed05de 0x1a542be89e50456 0x217c34085dd0bca 0x170414f82e110c2) (w 0x71407585711282 0x1a8c2438201058a 0x37ec03a80170d4a 0x2be4327864d0ca2)))))))) (q (q (q (q (q (q (q (w 0x11c42e8051008e 0x35ba023c0471252 0x9a430c40eb8562 0x9a4736859e85c3) (w 0x297466a8f010782 0x15f4352864f0d3a 0xf0c07a8db116fa 0x3352177c051133a)) (q (w 0x113c178c64f0f5e 0x2df46d8892905de 0x24a2177c99d01ea 0x3d45be8db105e2) (w 0x113c30b42f1933a 0x267417785c305e2 0x2df42028ef100a2 0xbbe49480470d46))) (q (q (w 0xbbc2ee8b7316f9 0x24a41e180f51b62 0x14435286a3133a 0x17043078a7c81eb) (w 0x32c73342ef8b26 0x19445d7869101ae 0x3a1c40b836b06d2 0x11f42928593028a)) (q (w 0x19342f182b70ae2 0xd0c58d89ae85e3 0x71414a822b0732 0xc8c100833d032a) (w 0x14dc34786810ca2 0x8fc2ec823905e2 0x164c15b86a9080a 0x188432682ef0bba)))) (q (q (q (w 0x14402380f51bf6 0x8fe35186a500ea 0x211c177c0fb1c05 0x11c328864f0ff2) (w 0x7143aa864d10be 0x1d402885930402 0x214211fc23f01ea 0x1944327880305de)) (q (w 0x221c10081c50eba 0x3d43268593047e 0x8fe03a8051008e 0x12aa177c64315b5) (w 0xbc617786970b2a 0x1d402885950589 0x1ebc4ec430581ea 0x8ac3da8e4d1b92))) (q (q (w 0x185c30c82e1089e 0x1a0432782c30d32 0x8fc0288075060a 0x16445a142e18c9a) (w 0x8fc17086710b82 0x29b211fc05101ea 0xb6c268830d077a 0xb6e354850713c6)) (q (w 0x1a8c29387cf0e4d 0xb8611f8af9008e 0x714023865b05b5 0x14411f84bb0402) (w 0x265a182c0f500ea 0x8fc18283438cb2 0xd4c53383be86a7 0x1c9c2bf85dd080a))))) (q (q (q (q (w 0xb842b886970c1e 0x14407a86a50d46 0x8fc57c862100ea 0x11c38c872685c3) (w 0xd4e1708635047e 0xe0451685bf05b5 0x8dc2178f150cb6 0x12ec10081c5008e)) (q (w 0x15fc07a807500a2 0x8fc39384050c42 0x11c3518bd70a4a 0x1c9c2028353077e) (w 0x191c259847d15f2 0x8fc25d80511542 0xc1211bc2e101ea 0xd4c1df82370c1e))) (q (q (w 0x14411f86210afe 0x8fc1a983bf0686 0x1a3c5358940846f 0xd4c1df82370ae2) (w 0x3d411f80750976 0x128411bc2e100a2 0x1ebc4cb42db847e 0x15c4227865515f2)) (q (w 0x8dc78b80f500ea 0xb6c11f8727077e 0x1014697899681eb 0x3d42938af90caa) (w 0x3c5c02386a30e4e 0x1c9a023c23f046e 0x3d657c8439080a 0x3d211bc6bd0e81)))) (q (q (q (w 0x2be207ac6a5089e 0x15c4293853f18fe 0x2674023899301ea 0x13c65140f580ea) (w 0x36a405d8f1504e6 0xff434a872715f2 0x187430d85271282 0x120c11e82b30ae2)) (q (w 0x21403e8019046e 0x12ec4c980f500e2 0x14403a86a9133a 0x1a8c719404f808e) (w 0x149c028804f1bf6 0x25042e08d3a81eb 0x6444d80f50e66 0x144354808500fa))) (q (q (w 0x3d62b68537009e 0x3bec4a085e5053d 0x1442b680f50f32 0x3d60278661008e) (w 0x3bec1dd85e505dd 0x11f423b86610f32 0x1ebc3268738846f 0x120c11b807d0e66)) (q (w 0x1d407a8571089e 0x3d6028804f008e 0x120c11b807d0e75 0xacc277423f8ae2) (w 0x1f400c889b0e76 0x8fc3ce856d010a 0x11c03a86a901ea 0x80207ac051009e)))))) (q (q (q (q (q (w 0x120c4c8807d0e6e 0x1d407a85770ae6 0x3d602380510c02 0x36c45be84050971) (w 0x24a4027844f0c9a 0x192c5c0867c847f 0x18746d885b116fa 0xacc027823f15b2)) (q (w 0x1f400c824300a2 0x1aa407a8921010a 0x193c66a40f5808e 0x1cc211fc0f5009e) (w 0x2644121c07d0c9e 0x1ea139c6010906 0xb6e14f85e50486 0x170416d8d3b0031))) (q (q (w 0x226c3c88941010a 0x1aa413985370c9e 0x120c1218236810b 0x3d411f80850ae2) (w 0x13c023805100ea 0x3d66718c94810b 0x213c2b8844f0a9d 0x2143528db110be)) (q (w 0x10145be423780ea 0x10f422785711252 0x1d435283c10aaa 0x105c2b8423f810a) (w 0x1d466a80830956 0x1442e181f3008e 0x8fc11b4243809e 0x193c027864d0486)))) (q (q (q (w 0x1efc4944237809e 0x187422784391c3a 0x7cc04286a50456 0x8dc327864d0b86) (w 0x185a11fc051009e 0x33546d88b7d1af6 0x1a04162868f1252 0x170c32681f3047e)) (q (w 0x14402782370c9e 0x404716423780ea 0x19443278c8f19aa 0x11c490864b0cfa) (w 0x13c3268db11252 0x15c42278438847f 0x2504550829e8487 0x7dc2f2804f0a6e))) (q (q (w 0x12aa139c051047e 0x179413982db95de 0x8fc03a81f704e7 0x1a02170c051009e) (w 0x183c4ec86451dea 0x2142177c57105e2 0x52432785210922 0xbbc293853f0efa)) (q (w 0x53c1a4876c85df 0x1a3c60381450292 0x164c25585270a7e 0x1a9429b824285e3) (w 0x11c03d82ef080a 0x8dc11f8dfb05c2 0x1d4028804f010a 0x1ec17782f10d46))))) (q (q (q (q (w 0x8fc6fd82e1008e 0x1d4028804f046e 0x53c29242f18d46 0x37246828816860b) (w 0xc142488a048687 0x101432686610686 0x1ec3518dfb05de 0xbc411b82e1008e)) (q (w 0x1d4028804f047e 0xd3432780828687 0x1ec17783431be2 0x1a8c11b82e1008e) (w 0x214028823f1bf6 0x90a1a4c075009e 0x90e2028c070a4e 0xd0c6f8864f1df9))) (q (q (w 0xb84023807b05de 0x8fc6fd86a3046e 0x1d4027808500a2 0x37cc682876c8687) (w 0xd4c29f834286a7 0xbc41a482430292 0x1a8c170807b05de 0x21402380750d4a)) (q (w 0x13c11f8dfb046e 0x2d64340408580a2 0x15c434d82f50487 0x34ec10f42e18c8a) (w 0x211c0e885dd0782 0x15f4327833f0586 0xf842e088610d02 0xb8429b853f1282)))) (q (q (q (w 0xb8c322864d10be 0x37ec33086010d52 0x80442d8047009e 0x14411f808510ba) (w 0x9cc726404780ea 0x8fc042885d008e 0x1d4028804f046e 0x1d441d82da808f)) (q (w 0x91400b8ac10166 0xa6c1cc404f808e 0x645968cba80a3 0x31e4340832300a2) (w 0x13c2ee85e50c1e 0x20f441f836d0afa 0x190c326872f0d36 0x15c425582e10906))) (q (q (w 0x37ec35486a50d46 0x20ec10081951582 0x11c12280b3002e 0x27c51d404f80ea) (w 0x3bb46f5804103a2 0x177434786810c9e 0xacc15882ad053e 0x187429f86a50d46)) (q (w 0x15f44a085c10ada 0x804027883f107a 0x2cc6fd883b00ea 0x11c12280171582) (w 0x31e433c880c8083 0x17742f2822b14d2 0x20ec162829f0d02 0x10400c883f0b82))))))) (q (q (q (q (q (q (w 0x17042b6861d0d52 0x2b046fd804f1282 0x20ec03a80b30402 0x5c023883d048a) (w 0x11c00b8ac10ca2 0x5c0238ac10c9a 0x6ec49c8dba802f 0x9fc4924041832a)) (q (w 0x13e65a86b4808f 0x184459083d30d2d 0x193c5c385c10ce2 0x1d600b89b880a3) (w 0x65472489391341 0xa5444d807b00ea 0x185c19f83230bca 0x144340864f170e))) (q (q (w 0x2d3c20840858c8a 0xae2059c44919b6 0x21405980a5012a 0x1a0417a833f0d36) (w 0x2e1c32881f10c8a 0x185c2f185e50c9e 0x30fc023408580a2 0xae434081e90d22)) (q (w 0x28404a801913ca 0x1c44c380a50136 0x13c00c40b3852a 0x10440038c21043f) (w 0x192c68686510892 0x1ed459b8e4c846f 0x11a11fcbad042e 0xac434880191792)))) (q (q (q (w 0x1944038823f0532 0x3a7c2f2864b052a 0x2d6c1de864f170e 0x1b7c03d82370bc6) (w 0x3a7c2f28651002e 0x11e3278b870bc6 0x1c61088bb043d 0x11c05984490822)) (q (w 0x17942f18e9f010a 0x2e1c02886171a1a 0x193c328864b002e 0x36e435a40478c9a) (w 0x204c51f877680a3 0x5c1ce4085802e 0x8de00b86b48167 0x18541288b77043d))) (q (q (w 0x9162f9886c847f 0x21c442c86850d6a 0x5c3258e9110d6 0x378423a847111da) (w 0x10aa139c0470c9a 0x23b4059427f8b2a 0xdb46f0847508e2 0x9fc34d82430646)) (q (w 0x9ce02382730a4e 0x21a439b85271429 0x1a0214cc01712b2 0x14214dc5c319de) (w 0x44495864b15ce 0x5c676800b001e 0xa7e00b856280a3 0x23746b542b9889e))))) (q (q (q (q (w 0x11d415c81951b7a 0x3aa411f42b988da 0x1a04470864f0572 0xe1417d837d0c96) (w 0xa6400b805105ea 0x113c23a84710ca2 0x14634a86930536 0x192c70a8971043d)) (q (w 0xe04131826911c2 0x146328801700a2 0x2c1c0c781311911 0x8da098c00701fe) (w 0x194445d821f9a1a 0x184c5eb423f8c96 0x8fa14dc46d12e2 0x8fe45d8019196a))) (q (q (w 0x11c432882990536 0xa6e028844f08ea 0x4c41128c1f1861 0x9fc78e8cf90522) (w 0x11b432880a50c9e 0x2f6c3278d4e8573 0x14414d82b904fe 0x113c23a84710532)) (q (w 0xa6e13f869a80a3 0x9fc121864f0261 0x62098c6510136 0x184c07a42b99176) (w 0xbd433a86970bca 0x3d6052827f0486 0xa64028829b047e 0x113c23a84710ca2)))) (q (q (q (w 0x4c020854a80a3 0x10600b80110016 0x1041a086d50739 0x1a5c19182f50bca) (w 0x22ec15c827f0486 0xa6c098836d01ea 0x194414c80510a4e 0x11c423a844f002e)) (q (w 0x106326804704e6 0x1ad2023c2ad1935 0x10432887f5071a 0x19340208567002e) (w 0x1043258e4e80a3 0x8bc2e4404180a2 0x3d647886b480a3 0x1dc2098c381179d))) (q (q (w 0x378435a423f8336 0xa541464243802e 0x9fe202885084e7 0x186a14cc5ef1ddd) (w 0x37f43c8429b88ea 0x2fa162c1951c4e 0x345216dc08f006e 0x51a170c9131a46)) (q (w 0x21243c884831d1a 0x6540dc81a105df 0x35a4763891285e3 0x389c3c8433f997a) (w 0x1d4c041833f0687 0x66c17742f185e2 0x65417887730366 0x32f42a8891285df)))))) (q (q (q (q (q (w 0x66c4248791159e 0xb12178c0830366 0x20c177813706f6 0x1d4c19f8790826f) (w 0xb1642481b9034e 0xbbe0d582f10ea5 0x315209bc1370ee6 0x244c6c287dd06da)) (q (w 0x2346438a8b053a 0x3adc5b587010fba 0x37fc5498c2b1586 0x4dc4298195109a) (w 0xbbc3b98083002e 0x5541a141378686 0xbbc3b98083026e 0x20c1778773058a))) (q (q (w 0x1cc40dd8848826f 0x55404142c5826e 0xbbe0ca810b031a 0x1cc417781a30f21) (w 0x6bc3b942ef826e 0x188c09b873105de 0x39ea177c1370e62 0xa62178cd0f17fa)) (q (w 0xbc4429884704fe 0x244c038809b106a 0x1dcc3c8897d1856 0x6d40d781a30ea6) (w 0x1cc416282ef0106 0x4de4268195026e 0x9fe33f82f90689 0x5d214cc5bf0c39)))) (q (q (q (w 0x8741bc42c581be 0x12fc077425f84be 0xec41f9850c81df 0x9e01383d885df) (w 0x211a19fc63511f9 0xdb456643438f96 0xd4e51a8ac88693 0x215432589631a61)) (q (w 0x1f7409b8a450d0a 0x71449e4379908e 0xefe2878abc8733 0x1ad21e1c32f1282) (w 0x16cc1a943d399ae 0x180462e8a0f0492 0x1ad21a9c39d06da 0x17b435a43d98bd6))) (q (q (w 0xff610a893487e7 0x105e2f58d1d046d 0x194c4278e2906a5 0x4dc20b86831c62) (w 0x347400b804906f2 0x11042d7435390a2 0x83c1bcc2910c3a 0x105e3da8e1b0b7e)) (q (w 0x10ae14886131d3d 0x10be1be8ae50d31 0x10f63fb81371bbd 0x29454b85ad0855) (w 0x16b4226442b8bc6 0x2e4409d44518512 0x12dc2288c1b03a6 0x1b44170895b040e))))) (q (q (q (q (w 0x7c44e1835310a6 0x10ac024837d0d36 0xbe417b869b19b6 0xdf41618b1b13ea) (w 0x214c1a389df082e 0xc02103c04906a6 0xdf4168864701ca 0x18641e285e5082e)) (q (w 0x8542d489130c3a 0x19b2072c9c3109a 0xc0409c86351676 0x74c1b3895b0192) (w 0xdf417082d11722 0x28c20b891303e2 0xa4460d8249014a 0x258c10380e5051a))) (q (q (w 0xd4c42986611386 0x169c5ad40e58092 0x39427b847104f6 0xa54330835310a6) (w 0xcf2072c017087a 0x81e4a085370b7a 0x9a110c2210b05 0xa6414885af07d6)) (q (w 0x2a02013c5bf041e 0x2d5c41a4299880a 0x5c718885101ca 0x177410c40e59a3a) (w 0x31741b682390bae 0x213c1a8857d073a 0xa5468e896301ca 0x4dc3308017087a)))) (q (q (q (w 0x38c44288855109a 0x396024835310a6 0x177468280810c31 0x20611c82490bae) (w 0x1a44170cda30ea5 0x32ec30c83290bc6 0x328c0128b7718ba 0x21343fb81370102)) (q (w 0x214c00b8d1d0092 0x1844170408186a6 0x341419183290bc6 0xa5470d83a10c8a) (w 0x213c1a8857d0102 0x21343fb81370092 0x214c68e801710a2 0x39442b864d06a6))) (q (q (w 0xbc2040c8551c62 0x15fc04040e58396 0xb8600b839e8103 0x1cc2178c32b15a5) (w 0x2041e943018dca 0x388404087dd091e 0x17dc35a408190aa 0x20600b8080867b)) (q (w 0xb641698cc503c9 0x17d43448d7e868f 0xfae41a884707a7 0x93c4898df50146) (w 0x1ed470d8ca30472 0xb642ee8851068e 0xfaa1a3c69b0d32 0xeec2e2861d078a))))))))) (q (q (q (q (q (q (q (q (w 0x18fc42685dd0bc6 0x386c65188510472 0x1ed470d82190c82 0x20442683470c82) (w 0x192c1a988530092 0x4dc70b42198102 0xdb468e80170102 0x3b418042198432)) (q (w 0xc06426813716e2 0x1f7442885f70685 0x86610c80171a3a 0x1f7442b89630601) (w 0x2f6c0238cd90c7e 0x1fdc10c83810bca 0x124040835310a6 0x1272024cd1d002e))) (q (q (w 0x200a040c4b101aa 0x201c3fc87f51dee 0x1e7477b87a08433 0x1e22180c78f0f26) (w 0x34435a43438aae 0x5c47483479346 0xd4e40187f90d12 0x1fc21f5cb6f06c9)) (q (w 0x235474f83eb154a 0xfbc34a8b1d0cbe 0xfc41e483cb079a 0x14ec4a08b5b1742) (w 0x5c3ff83530a6e 0x200c3fc868908e2 0xfae5628a9886a7 0x105e1c5898b0fe1)))) (q (q (q (w 0x10ae26f84e30ded 0x10f635c88fb1001 0x1146400864d1011 0x257222dca8711d1) (w 0x195408e811918a2 0x314432989ea88df 0x194c6a64477849e 0x17cc2a4447d814a)) (q (w 0xdac11c88010d8e 0x316c23e88070d06 0x29423b880308de 0x1fe2247c13312d6) (w 0x123c3268af51a5a 0x1245ec847d100e 0x25ac079846f08ee 0xafa23ec0a50266))) (q (q (w 0x16ba247c6151a22 0x28a224ac6530afe 0x20042f988070d06 0x75436e8b0a893b) (w 0x192c3ff83530562 0x1fec59e894e86a7 0x278c1a9880515d2 0x200424e864b1012)) (q (w 0x200c2c2848f092a 0x1134200874b0ffe 0x2874052818f016a 0x35b449a82610472) (w 0x29cc085802b19ca 0xd4e00380a512d6 0x30c2247c0171549 0x1c50e849d805a))))) (q (q (q (q (w 0x16145eb44a1814a 0x2941488d130ffe 0x30d4016893506be 0x12c61a984a1000e) (w 0x10842008ca10a45 0xd7c2588e9f0892 0x1a2401689350522 0x200c25087f9186a)) (q (w 0x2940038353028a 0x2946128c2086a7 0x128402e88d28943 0x12c6052844b0892) (w 0x7143fd8b8914c9 0x136461c82510092 0x2c1c125897901e6 0x1284469800d00b2))) (q (q (w 0xd4c23e80a5077a 0x107402e84108497 0x12c4052824b089a 0x1fea250c35308fa) (w 0x714248876b1cd6 0x2c1c64487f9037a 0x124208805b0b42 0x30843298659100e)) (q (w 0x92c226841d0942 0x1fc40528e410962 0x1592125c35308fa 0x8640244353802e) (w 0x298c10d86530cb2 0x28fa10cc24b0526 0x5c0ca81c513c6 0x52c63d82188437)))) (q (q (q (w 0x1fe43f88e4106e6 0x201c6d288088433 0x1243a586530c9a 0x2bd4267441d8ff2) (w 0x3894403447d8092 0xf04250c47d0c96 0x464024841d1002 0x4cc567819301e6)) (q (w 0x92c3fa87f90432 0x17e47208aa48433 0x5c12587f51002 0x22e440344b18fe2) (w 0x194c40185f50ff2 0x92c3fa80170962 0x2612258c7f10716 0x2574258813308ee))) (q (q (w 0x12843fc42198432 0x1fd420e88010782 0x71408e804901e6 0x864125818f0326) (w 0x1fd400b8d40883b 0x604250c4170496 0x8620c0c76b083a 0x12c63b5841d16ea)) (q (w 0x15f42ee8b33100d 0x85c259c5db0bb2 0x9241af84050d12 0x17e414788030472) (w 0x15ac77644b99002 0x1a6c2c286111282 0xafc572837d085e 0xffa25dc7ff042e)))))) (q (q (q (q (q (w 0xffe2b689410ad6 0x298452f8cdd00a2 0x1ffc25d81f5055a 0x7c01684b90506) (w 0x1fe43fa8215041a 0x1a2420284b280a3 0x359c02444b38bea 0x193432c88070bce)) (q (w 0x229a25cc0170ca6 0x8b4402802f08b2 0x200425984090562 0xa5440184050972) (w 0xa4c148823906be 0x1cac25887f900a2 0x64447b8ccd032a 0x86420e81450302))) (q (q (w 0x1dac12587f50ffe 0x14620b86b4805f 0x2f342b989990aed 0x39040c180511346) (w 0x27c04c895d02b6 0x17e435a4051805e 0x14600b80508303 0x17e41c586870d69)) (q (w 0x192c10d42199002 0xe2c00b8219100e 0x864326821a8433 0x1fe210cc38b0fea) (w 0x200c11c857d15c6 0x17e42628a1118ba 0x92c3fa86591002 0x20141d888d48437)))) (q (q (q (w 0xa5415483db07de 0xdb406b83a309b6 0x35e32c836906d6 0x15f43fa85f915c5) (w 0x284432c88011006 0x92c11c87f9098a 0x257410d80d101ae 0x6140ca809f0132)) (q (w 0x14410c87f1002e 0x1dac01780930e56 0x12840e2864f13c6 0x1a143fc40518496) (w 0x1462628a1100a2 0x34620285f50871 0x3442278ef10ae1 0x200c3fc8491080a))) (q (q (w 0x14402480710fea 0x346125802f172e 0xf0440182a70ff1 0x1fd432988010bf2) (w 0x34206bc04900e2 0x2e5c06b8807068e 0x92c017801700a2 0x5d2028c53f005f)) (q (w 0x3461378575084e 0x200406bc0170301 0x14406842198ca6 0x63404f895d018e) (w 0x7040c789791c16 0xf042284051805e 0x34624884d11b4a 0x4740248219100e))))) (q (q (q (q (w 0x39040c8874b01e6 0x2ee404f8c690ff2 0x105c12587f500a2 0xbc120802f0382) (w 0x1fd4068874a805f 0x115c5fc40518496 0x65400b85650ac2 0x115c3d7880281a3)) (q (w 0x20043a581c30e56 0x1fd40688b89181a 0x1fe401787fb0496 0x8665dc818c81a3) (w 0x12445dc8c150ed5 0x25e45ec818c8437 0xbc3fd8c690436 0x86a153c0d10ff2))) (q (q (w 0x3cc0c8818d013e 0x1fec3fc82a700a2 0x1fe210dc0d1005e 0x634028c0f300a2) (w 0x86c3f880d10266 0x27c0288190854f 0x1eaa028c0d1054e 0x86c3f8805118d2)) (q (w 0x2e7c3fc405181a2 0x243c63481330fe2 0x196440085f9002e 0x34612587f50092) (w 0x2b1c10dc52d0ff1 0x3443a58c0d035a 0x246a068c02f0ff6 0x6b60c7818d0232)))) (q (q (q (w 0x6b45dc80d10ed5 0x346028804904ee 0x124068809f18d9 0x2d7c3a540d180a2) (w 0xcc20d6c38b0386 0x31bc51f82a1054a 0x1cac22b85630a66 0x1ff41c58453035a)) (q (w 0x65400b87a90fe6 0x14b46038802835b 0x1fd401787fb0ff2 0x4740c981450496) (w 0xa9e04f80510092 0x1cac60684571a05 0x1dac0de81bf0e96 0x202401787fb054e))) (q (q (w 0x92c3fa8051149e 0x145a153c0d1032a 0x6fc3a5872b181a 0xbc3fd8017037a) (w 0x3440ca824b0fea 0x246410d85628663 0x1fc4099846f0326 0xa9c198876b035a)) (q (w 0x293c40480d1032a 0x1fd413b80510092 0xbc3fd80170496 0x64c079847c80a3) (w 0x1fe43d789191966 0x1fec13b815b1006 0xf0401786550c96 0x1fd440386531002))))))) (q (q (q (q (q (q (w 0x3460288a110496 0x2ec75b83af00dd 0x83400f80290b9a 0x93c148861d12ba) (w 0x20144ed8ded0566 0x246422b84550e56 0x92c3fa8277089e 0x192c329802f0ff6)) (q (w 0x7e0688051100e 0x5c0c8819515a9 0x195432589650ff6 0x92c3fa8807005e) (w 0x257404f801f00a2 0x2994079898501a2 0x195432589650ff6 0x194c40083c1005e))) (q (q (w 0x284412587f5100e 0x2594267401f80a2 0xf0401786550c96 0x1fd440386531002) (w 0x1be0288a110496 0x6540e18adf0e95 0x11540c8872b100a 0x9dc227891908ae)) (q (w 0x192c4b288090ff6 0x1fd4403802f0caa 0x1fc41c580510496 0x7e03780f3003e) (w 0x24c0c881950ac9 0x192c4b287fb002e 0xbc02888070caa 0x2ee00f806f01e6)))) (q (q (q (w 0x6443b5809f1771 0x15940ca81b1031a 0x3cc00f80bb0e56 0x1954325896500de) (w 0x1fec00b8051100e 0x117c4b9401f805e 0x3264291402f88ba 0x28fa028c52710c6)) (q (w 0x1be0bf8de10336 0x5c6f08dd70d69 0x4542ac80bb83f6 0x37e2068c2130422) (w 0x82c068837d0702 0x6b60fd86b481a3 0x6bc3cf88f70e79 0x6c63bf819b1aae))) (q (q (w 0x86e0ab81590e15 0x2ee32d89850175 0xa3465d82691bf1 0xa9e068824b85ea) (w 0xcc617a86510695 0x25ac4208b2910c5 0x13ac44482a706be 0xcc419d88970cb6)) (q (w 0x1d7c6f0865d10a6 0xa9e32b8895062e 0x1c2c149809f1bc1 0xa9c19082d506b6) (w 0x223a153c0bb01a2 0x27c4d388891b2a 0x2ec16082d50e16 0x214c43184910d5e))))) (q (q (q (q (w 0xcc632b88950cba 0xcc41a3ccad0641 0x1c2a198c2a701a2 0x2ec16a83611992) (w 0xf6e5a089c08747 0xc841b38559013e 0x21f46f083310746 0x1bfa153c2a701a2)) (q (w 0xe7a198c28d06b6 0xa4c04f879f0346 0x1cf46c0836d06b6 0x7bc1988295055e) (w 0xa341348d808663 0x19441988df90492 0xb3c15380d10cae 0x5c05d82d50e16))) (q (q (w 0xc8412583468177 0x6c2125c0d10176 0xdb400b839d0706 0x3441908323054e) (w 0x2d0437f41b18176 0x194412582490362 0x34432b80bb0642 0x371c029870a8177)) (q (w 0x35ba068c0bb0526 0x14c43e8a6106fa 0x34410582110e16 0x34605d8ee906d6) (w 0x5c3cf81a31205 0x22414a80990e7a 0xc64149828d03ba 0x34605d836d01a2)))) (q (q (q (w 0xc64149805303b9 0x2ec068836506d2 0x6c632d81ac81a3 0x379432d81fb0485) (w 0x195c44a8683049e 0x2ee068888f0176 0x207a068c48b0a39 0x66c3c141dd8656)) (q (w 0x92e5a887948487 0x238a153c07114a9 0x16ba198c1ef0bca 0xac461e434787a2) (w 0xf462758df68747 0xe9c1d585d51059 0x10e62728560883b 0x11463b08c610f01))) (q (q (w 0x3b7a229c32b1b35 0x114c1d044558202 0x117608084d088a7 0xc2237c6030d69) (w 0x8a442a447d872e 0x7260e48cfa8453 0x182a242ca250909 0x19443f844a1853a)) (q (w 0x12ce0e08aae8963 0x12e629f81cb0ae9 0x48a25dc3831ca9 0x55c0b944c38cb2) (w 0x13661c18b628993 0x64a26fc1950321 0xf0c39944ef9b0a 0x4d6450813489e7)))))) (q (q (q (q (q (w 0x141e36081a31cf9 0xa34285c2ad0f85 0x1e52286c2cf0206 0x145e72487570342) (w 0x2ff45b581cd06a9 0x4c629d813086ab 0x1fb43ee8d2d0fbd 0x322c1c78b668a3b)) (q (w 0xe3c35a4533950a 0x26c4d94549802e 0x153e730886e8137 0x643f085330f4d) (w 0x41c43445338fba 0x26346b1886e820f 0x1e8467e84c68aa3 0x155e55b8768898f))) (q (q (w 0x21622b4c7a710c5 0x2bec409456b8d1a 0x15be2488bec8adb 0x11fc239883b0775) (w 0x1fd44a782dc8af7 0x5fc23e86b48b07 0x244406681908b17 0x5542ab45a1814a)) (q (w 0x1f741c587d7028a 0x2fc22abc7df0cba 0x1f743a4805d1146 0x64c47c810d171a) (w 0xd9c0ca82d51216 0x1aa42ab8c4d06d2 0x1f6c3f6838b0fae 0x14cc0798a708b47)))) (q (q (q (w 0x196c32880208a67 0x1aa408681930142 0x169c32e85328b4f 0x1f5c1c1855b0fda) (w 0x168c2ab87df0716 0x359a299c7ed0fb6 0x1f740a284490802 0x242c4dd81910936)) (q (w 0x5740ad87df171a 0x1aa45e5894f0fda 0x126e1c587d70fca 0x1f743f784eb0a39) (w 0x64c47c80f30ca2 0xd9c28ec2d51216 0x1f5c3f283990e92 0x1f5a2abc49b0716))) (q (q (w 0x389228ec38b0a3a 0x17422387df077a 0x1fb40c980f3171a 0x2e3406c44478fba) (w 0xdac223897f1216 0xdf41c1851d0cba 0x1d244a7849b0aae 0x14cc3f083991796)) (q (w 0x1f5c3f287db0d52 0xc43ea86570716 0xc2223c38f071a 0x126e223838d003e) (w 0x1476052865d1a99 0xd8415f822b1ae1 0x24d41488a1d0492 0x2946af896b0422))))) (q (q (q (q (w 0x14cc32d851c8a67 0x14ce53083628a3b 0xed447486510a31 0x319458c841119b6) (w 0x19740ad851d1a26 0x14760528ccd12d6 0x6440e08b7512d5 0x9d43634557814a)) (q (w 0x155c408865d0106 0x147432b881d0cb6 0x51405286af0716 0x19741ee427592d6) (w 0x16454b88a5134e 0x25ac13a800700b6 0x25dc3634275814a 0x9d408f8ee28a3b))) (q (q (w 0x5741278eb484eb 0xc413a849a8aaf 0x316404d4275888e 0x126c6af815d049e) (w 0x26e2238031014a 0x2a5a2d1c0a51af9 0x20c73185a31af2 0x47c086809b1026)) (q (w 0xc424d838b01e6 0x3fa04dc275088e 0x2dd400245a3800e 0x6f432d8651103e) (w 0x6444b586a90716 0x84450e45a7814a 0x7540a9815118ca 0x2940c8896b0b4e)))) (q (q (q (w 0x35c22d3c38b1026 0x84449a831706c2 0x56c0aa8c6503aa 0x25ac0c885a7130a) (w 0xc4052849b0136 0x3fa04dc275088e 0xa4207fc059134e 0x269c10980db016a)) (q (w 0x357c07f89110a3a 0x9d6052811b023e 0x2d66aa80b515d9 0x2044660865d1cc5) (w 0x84468b8cbf0eda 0x1944132451d8716 0x996354838b197e 0xd2c17c82f51591))) (q (q (w 0x5841b08d710ca2 0x147413280090526 0x2944b58191032a 0x2a4415582b30cb6) (w 0x2d40df8af311ee 0x9d44b580a50322 0x2d428e8290816b 0x2bcc0c88195037e)) (q (w 0x26c13a896b11ee 0x126c2238031014a 0x15f462582c28137 0x35c432d89c1107a) (w 0x195c11c83611086 0x56c63282110526 0x20fc41d86b30d5e 0x111c24d838b101a)))))))) (q (q (q (q (q (w 0xc40c9809b0062 0x186458a8570816b 0x9961da83b11736 0x1acc35780d91896) (w 0x20fc32b88430afa 0xffc18b82850472 0x2114002894d0382 0xf7c13b86a90ca2)) (q (w 0x8cc118809f0cba 0x278413189f513de 0x20f42ae883b0626 0xb5422386e30cb6) (w 0xe2c04d880d02b6 0x27c3d880310936 0x111c018809b016a 0x20342238031130a))) (q (q (w 0x203205ac38b0136 0x45c3d8838b0aae 0x111c24d80b50236 0x378204dc09b0062) (w 0x1ad404dc09b02fe 0x15d453b8940816b 0x9d6238889b1272 0x226a223c0970895)) (q (w 0x13942b2449b88e2 0x155e4da878e8a3b 0x17a42d3c1f51985 0xe045d645ad9a6e) (w 0x170e3518c228b73 0x14522e3ca391125 0x224a2e4c6af0d46 0xf0c39d45d78c9a)))) (q (q (q (w 0x17a608d81928bb3 0x19444494623813e 0x1a8c511839c8c67 0x139447e46378d5e) (w 0x199e3258d0c8c87 0x19a65e086891a79 0x2582338cbdf10b1 0x19a426c8a0b0d12)) (q (w 0x1d72334c8df0ab6 0x6840d185d98bb2 0x21e446f84d90f3a 0x6ac0d785d88ceb) (w 0x19c443c86750efa 0x13cc6db45d98cd2 0x21743ba81ab035e 0x1f4c15782da89e7))) (q (q (w 0x38446db873319c2 0x190431f892d04ce 0xd9c1b281a10346 0x14fc34e87930d36) (w 0x2174279838309b2 0x19a433885d90d12 0x237c1a681951a1a 0x15ee23c857a89e7)) (q (w 0x3af22eccbbd1a4d 0x14fc544464182a2 0x10ee2f7843a8cd3 0xc12002c6bb0009) (w 0x73c49e46758d1a 0x19e63288cdc839f 0x29fa09acd470269 0x15c590467d9136))))) (q (q (q (q (w 0x19fe4ba8bd680af 0x62340cd191bc1 0x2bf404d4683961a 0x1a466c5809a8d0b) (w 0xc32163c195058d 0x1b0464e4397872e 0x8862c482208d27 0x3fa177c3f705dd)) (q (w 0x68c2e140ff80a6 0x170e4e9809a8b13 0x12b2353c0a51a99 0x43c54d44ad8d72) (w 0x1aee0ae8cca8d53 0x9a360c38f1905 0xec424240278562 0x160e3ff8582890b))) (q (q (w 0x1ad2302c6c30c09 0x9943b346bd8d7a 0x11cc04a844884cb 0xe461c882e08da3) (w 0x1a4a002c6610009 0x1c07f46938346 0x1aee04c86ba81ff 0x3b4a242c3b50909)) (q (w 0x195402446dd838a 0x13342c3866c8dbf 0x194c44345878d46 0x1bde3298d0c8dcb) (w 0x175a37dc0a31be9 0x42c66445d789ca 0x1abc5698e3c8e03 0x192c4f1836d09e6)))) (q (w 0x1c361b38ec91a1a 0x217a372c6e51a19 0xf0437286890ca6 0x133c1de8c35180a) (w 0x5743258e3d09d6 0x3b245cb80fb1a1a 0xdcb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1035928528602734689),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,26598987721399481596559367),(11,129),(12,11677450286),(15,100067303481398),(16,74961887142624318423302241),(18,8486322025807343861928),(19,72846304045474638944657577),(23,117269494288329120636485649),(24,10603716638),(26,1026942225639629000),(28,65289410570967669760229511),(32,136905372663886),(34,3570132469184064351383507946291334),(35,1085470876840091821),(36,14362787926),(39,1035898291227181103),(40,72543703340386949700075551),(43,8486466158589753491595),(52,75264118800224598531629260),(53,8855369493972610318385),(55,576493191654793245),(58,30789547065375),(60,72846267147482891965497520),(61,1121528809910419486),(64,121510397894811),(65,14362820694),(66,67706708789828976325885984),(77,639039),(86,8965964399368870273158),(88,114910240563337),(89,34088887451680),(90,70376932360270),(91,720663362091008139),(93,1080966727188471920),(104,950326597759230026),(107,67077122154558),(108,40213487833089871499438319610413367443),(109,114363102224523),(112,64383048328715367900954771),(113,8117409665079062012051),(114,1085492869622636697),(117,72846193157824270782791822),(118,1085492868750647441),(119,995394484165582994),(120,56524034363536646295699598),(122,8855364967280755064879),(126,74962293182703809349656776),(127,7896138809287613046923),(129,1085468127255675049),(131,125909115060257),(136,1094506661450473502),(138,6936818045462168944774),(151,544759207414955676838149693580),(152,123708816973997),(153,6899902026121131114550),(154,132505983983792),(155,14362001441),(163,1085491220019667089),(166,56219552140115027360890938),(187,8117382631936224346265),(190,8301994203254759858316),(192,576527829425578046),(195,85222285762590),(196,5903674260600472608903),(214,1080990362997047358),(216,1080964524473794622),(228,65289410557456870878118033),(231,1026944423991386257),(236,247605539200129040543652315146),(237,8744526873552199966818),(238,1116994966062047287),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,9150684072474041794738),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,16108011631),(255,9003105606939358675099),(256,1085492869623120032),(259,8892371100401353334960),(260,10847144907794660253702),(267,819754099772031030),(268,55012028466727876987764790),(269,8855279414832968810608),(271,16241246270),(272,277330306866150144393750085666),(276,73148498552791969252892686),(283,8188182590),(285,33247747701406211737231398),(286,123709554925713),(287,927827290380050463),(288,123707608785053),(289,1116978477548183583),(290,123152752238688),(291,9187564041576979857568),(293,67705675501939922743779378),(296,8486466158038588162219),(297,95669055742090),(298,102266125508746),(299,16241279009),(301,8855274888140710928435),(303,247606446115881704746322771996),(306,41210976796834300306523474204109824143),(309,515044717463179285298995609736),(311,544755278406032920444406988938),(312,70375925309487),(313,96218677297201),(314,132506252337312),(317,1085495068646301872),(318,69520134529876093897367686),(319,1103501218134016168),(320,129757473112221),(325,932332544376094865),(332,71633356313175552722329642),(333,1085497266461343889),(335,53332488618016),(337,75264044999739703767072925),(339,644071375254192175),(347,123709554942109),(348,12215238702),(349,9187577554574280925337),(350,4464503913093844484121),(353,15839207605),(354,66496823744058005826723980),(355,68010010295535138147336225),(357,4243233072696968011855),(358,11289920815357093109778),(364,1099011912359174291),(365,62870636662092568835793031),(366,9187505493131415257245),(367,1089971177462849682),(368,34088887386144),(373,2596448045215144054438988616368194),(374,38690090808142421167611936),(375,517519691585273118271856623762),(376,544969643799273504),(377,14765433011),(384,73147612856879250577539098),(386,4501415426636164587551),(387,517946946456313882),(388,213862125977699),(393,842274847426166938),(395,12416393279),(398,614091105752709616088798388432),(407,1026944424863801489),(408,1117025214175510701),(409,8117121401712728801312),(414,576527829693874223),(415,1103448435669532728),(417,55011954359957520329916441),(419,8560329705973458714759),(420,103912103673888),(424,126458199400534),(425,53332220182560),(426,9187505493130878361745),(427,752164363649351735),(428,549471593488007194),(444,596757225156504630374375481510),(456,32988570320927),(457,102816485359770),(458,544997681010171936),(459,252231818252902422),(460,1026944423991435417),(461,6862977008377401524359),(465,1085494515534741673),(470,1117024664621359272),(479,123708548259985),(481,125359426314385),(482,1085492868750647503),(483,12027736546106405347334),(488,544983388365709337),(489,486447589735653418),(492,576527830096896062),(493,72543961734450208927170702),(501,72846377827944035687940264),(505,576527830096863294),(510,1040445325121503367),(511,70126110266377529170600072),(515,8301953677456122576942),(516,1026919682966642856),(517,65288783368158364753363089),(519,14832746699),(522,6899798441129268748321),(523,100066296062006),(524,1085485721589465289),(526,67077592154179),(527,8486497687085747134664),(532,112434824135641616947281972),(533,123314123386405015691821122),(534,932341339932188702),(535,129754922918058),(539,495439944778072134),(540,4722911471757045719072),(541,508950193299922958),(542,69519949787681691047231542),(547,936862535235526801),(552,4908729407319865306524227962593312),(553,599232799203086725201732698144),(554,8929264525865199591447),(557,72846193360509896199102668),(558,391858252256043039),(561,166077735810094322447788948107276836995106),(564,1026937277300465809),(567,8929151943575593697342),(571,56523997470041351514079371),(574,10603716663),(578,8855410050012112601245),(579,1026944424595415185),(582,69823878811473872548389068),(583,8188182587),(586,127558852591782),(587,2312442310028077872559061452996626),(589,132506520920271),(590,932336941617201287),(592,4722875450107926020143),(593,517946396431851546),(595,133605428469948),(597,8892357587952868196564),(598,4464621029225822289967),(600,136901680382006),(601,1013430875927601309),(604,123709018054809),(605,102815747006621),(609,8523215504057547505798),(611,8929260046458921828382),(612,56826413324833400558870668),(613,48384350765126),(614,48384350765078),(615,48384350666774),(616,47834259308566),(617,1013430876330262673),(618,1080980472493310064),(619,1094478076094660755),(620,102816283877533),(623,87421241901089),(630,85772108693537),(631,6936818032266620067982),(633,11946385441),(635,1117025764669923533),(640,1121521666105204940),(643,62126433755153),(645,72846193157825370428661928),(646,596756014607177867081553363110),(650,4722911452513444487200),(651,123155906756641),(653,5030592243527497689371073267327063),(654,4722911471756710117408),(655,414381199000682522),(656,549489738181656602),(657,549489738181591066),(658,549489187821797402),(665,56523849896099208473297038),(666,123616354679154344234074141),(675,4722803382066648186909),(676,8188182575),(677,576491541783379985),(678,9150620955552495968287),(679,8855446079355061403737),(680,1080987069696835665),(681,968387730009702535),(682,463918595744325646),(683,927828394858102817),(684,8855279415932480438384),(686,824246703410593939),(687,1117015867454570701),(688,576514084792107040),(689,576514084792041504),(690,576514084523606048),(691,15436726383),(692,72539792432471194164977686),(693,123153557487675),(694,8265069188810168598620),(695,4243233078744281964594),(701,1013426478417846350),(703,1982691),(704,1884387),(705,616562149463711930147339354166),(706,15906513073),(707,20439334824658866588895419905951989782),(708,553975742669774865),(709,576527829895143455),(710,70376865177688),(711,1013430876867133593),(720,932341340871843987),(721,1035945575932190859),(723,1089973926376087722),(725,128106460790951),(726,8929305125891811532982),(730,7969961829224621981831),(731,1675403390463148084),(732,8929075414821414174834),(733,1121528814205984944),(737,481935193411149850),(739,74958123660005527530111008),(740,554009278647033888),(741,69521536640073127620591777),(742,1117020816129196200),(743,1117024664621220008),(747,1040389794549145687),(748,851282046076911662),(751,1094477525197996179),(752,70376127029307),(755,74960116115567355374207008),(756,824246153319137415),(767,122105640351707897185026094),(769,133054732320879),(770,36876406899304394714972192),(772,968361891486376071),(774,4722875446807511826479),(785,824254949747802247),(788,7674777890847519400091),(793,12281905258),(795,5829873756460093505592),(796,53332220182559),(797,136347495817319),(798,75264524628598619060306077),(800,824246153520504977),(801,544999333096513592),(804,1117027414004367540),(817,113808983597127),(819,2039931),(820,123709018071197),(824,15033393248),(826,409872651033993247),(828,1121499673859096746),(830,9150670557827942711496),(831,129756399468732),(832,842264949942173759),(833,74961296806285408341508142),(834,463919145969770518),(840,4464575984432314523670),(841,62126165319697),(847,9003074082840069505181),(851,69521130766646066038259846),(852,534855084482648927517646463110),(854,5387097863744825597977),(856,72846267160999738832773327),(858,70376932360254),(859,1116963084386025534),(861,8412557569709665673355),(862,67078330368062),(863,508960090113040416),(864,74960116079538558221017120),(866,14351864145614343323654),(867,8486466158039661658246),(868,2312442300355490579888528234397714),(869,98414411309094),(870,14315123789751604543522),(871,15089887040847405711394),(872,1013423729169129617),(874,123155504037921),(875,14499591230488700059682),(876,14794739135668052885538),(877,463042773885921388897512120342),(878,557138306461838824963996549264),(879,16308944982),(881,6899911046515867771027),(882,56523739143567273418743833),(883,3186995),(885,977328953398583327),(886,80273610948675),(887,1026944424662892697),(888,3187015),(889,3318087),(890,14942313105852063088706),(891,1892475),(892,4722911448664348295199),(893,932341891634372743),(894,5829828728713110102049),(895,9150675063623774535852),(896,788217356300263559),(897,842269349062525062),(898,64683471917113263037997073),(899,1035908187906162790),(900,1089951383434608754),(901,1080944184179867760),(902,842270997189165179),(903,680106771759169623),(904,7489927596308710514775),(905,702641815480746012),(906,1116972981198831736),(907,936862535503962257),(910,80273610948714),(911,396364600662482975),(913,86871888756769),(916,102815075917981),(931,684627416971264024),(947,1117025764334338260),(962,122408203798455938494070850),(963,1013423729169260689),(971,1099008064873668765),(978,67706302975003145121497238),(979,4243188036150737166358),(982,16107815023),(983,3948067152569081397327),(984,927821796849270862),(985,8264983604474263158880),(986,963869287847886934),(988,1085481323139809415),(990,9150675061427435962580),(992,6899793937529641377825),(993,1026919683100868776),(995,932341891634348167),(1001,846779546229653676),(1009,5903674262249538740366),(1031,9150593984536695742522),(1061,5839020054),(1101,16175112400),(1102,131956832059503),(1104,125359158403281),(1106,113813011112078),(1108,131956831797359),(1109,576490991624912913),(1110,4058747620858488348719),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,1040445325188653191),(1114,8264979067335235330075),(1115,1026940026482163865),(1116,576523981604741182),(1117,12215238719),(1118,9150593984535890436142),(1119,4722803380417380745247),(1120,136129065463174158265326177157794008154129),(1121,576521231550365755),(1122,9150427321111833264248),(1123,66524144877606),(1124,819743103312715800),(1127,837756400364691489),(1128,69521130730605173451858054),(1131,1080949679992873053),(1132,1080949679992578107),(1133,8892267494516890919078),(1134,932333094467477639),(1135,1523835),(1138,7637789816663504404615),(1139,1103452285570842680),(1140,1085491220020134095),(1141,13825335343),(1142,123155906691105),(1143,12483674175),(1144,131955220668463),(1145,544965794837291033),(1146,1094477525801844870),(1147,1013406134097330321),(1152,1085497268139466959),(1154,1013424278857834649),(1155,1085491219751624864),(1156,1013428124329910414),(1160,932341340871843994),(1161,963850593868234838),(1162,932341341543014539),(1163,8302003194510626160776),(1166,576493741612072992),(1167,1085491219751575712),(1169,7711315536895384223775),(1173,80273610948698),(1175,1008886590141939808),(1176,837749804301860922),(1177,6862904954082770862138),(1178,932341341542989959),(1180,1026944424595808416),(1181,6973445754703065645081),(1182,1026944423991443609),(1184,125359426871496),(1185,968361341193633816),(1186,396364601467789343),(1187,131948845293658),(1188,1013412731167154326),(1189,596757223126894354574133182506),(1191,1026944424327389391),(1192,5866771760855215292522),(1193,414381199000559647),(1194,1008919576832491553),(1195,7969714099905612644415),(1196,1876188),(1197,7896026205551691227270),(1198,819735405792378934),(1199,792729753295634571),(1200,123155906379809),(1202,9150593984536427307062),(1204,1117015865104793657),(1205,932341340804694166),(1206,932333094467510411),(1207,932347937941610635),(1208,932341891634380959),(1209,14315123807345938333762),(1210,1876156),(1212,788217906391629963),(1213,720663361889706131),(1214,842261101920067731),(1216,842260551895662682),(1217,788217356300238987),(1218,842269348257251467),(1220,1117025764669620397),(1223,1085492869623161041),(1226,4501523518525920698394),(1229,9150548933144977547322),(1231,134156526518476),(1233,119309226336310),(1234,131951999442974),(1235,1040432130981970062),(1236,1035941174596984862),(1237,1089997560506671187),(1238,113260301770782),(1239,1035930179346415677),(1240,1089973374874959933),(1244,576491541850488863),(1246,121508115734677),(1247,126457662529583),(1248,68915671633582329186009230),(1249,932347939015483531),(1250,4280162589091381600311),(1253,16107552879),(1254,783709904019308590),(1255,123152752181295),(1256,123156980162656),(1258,810742502202212376),(1259,1040445877024571527),(1260,98967590600810),(1261,842269349196734606),(1262,968361341596418201),(1263,136351858475181),(1264,846779546565034131),(1265,136351656902713),(1267,842270998531358858),(1268,1035927975893524519),(1270,65289669010057027776749704),(1271,1026919682631098536),(1272,9187505493132019638479),(1273,7651246166),(1274,102816753819802),(1275,1008919575892967457),(1276,131953073455153),(1277,79171347496993),(1278,132505110683753),(1279,123154966855713),(1281,455612715245090992391564951686),(1283,83568655515672),(1284,136346555850807),(1286,136355750281302),(1289,56826413369817163788238870),(1291,936862532081139847),(1292,85772108251169),(1293,1040445877024710791),(1295,52896777140706607632973856),(1296,508940846511816736),(1297,86871888314401),(1299,136349642858551),(1303,72846340947973834312122568),(1304,837765749099683982),(1305,932333094467453063),(1307,72846488503903778604712080),(1312,113259899117592),(1313,517946396499173414),(1314,8188207151),(1315,86871888822305),(1316,8744306190573187645514),(1318,123153356161078),(1319,16710811702),(1320,792729753094414482),(1321,1117027414004408500),(1322,463901001410535438),(1323,252231819058208793),(1324,252231819058208790),(1325,517946396499173398),(1326,15839494325),(1328,103915594293390),(1329,96218677321870),(1330,436897548205604886),(1333,1085497268072218825),(1335,851250702478344224),(1338,123155503726625),(1339,14564319433),(1340,936862535503962271),(1341,968361891486474387),(1344,8744306190573187448874),(1345,1103507267595632840),(1346,95667712679960),(1347,1026944424662982860),(1348,1013430876397363357),(1349,1121521666642092236),(1350,8412710712440176369806),(1351,136351858401432),(1353,1026944420635943057),(1354,720663362090942603),(1356,1085491219147604166),(1358,13825335386),(1359,123155906248737),(1360,1085492869623087313),(1361,720663361889640587),(1362,70376932360251),(1363,1035907086716551217),(1364,9150598488137598763160),(1365,3800385093794521276433),(1366,1094477526070542490),(1367,123709823721632),(1369,53332421574685),(1372,68915671611059932532818076),(1373,95665162469422),(1375,927828394321231905),(1379,53332488683552),(1380,134156526256300),(1381,576493191117930525),(1383,1013412731167121555),(1384,436896998114123801),(1387,8928922272640055427186),(1388,1121528813870252208),(1390,132505110650929),(1391,72845455022300008533983257),(1392,3948017612972643049501),(1394,134702725243050),(1397,4243161012903638130719),(1398,114363102093451),(1400,936862535235395729),(1401,788217356233130129),(1402,9150548930945954291766),(1403,133049497796670),(1407,9150670554527931424966),(1408,8928949298636335759388),(1409,4464630041924447559750),(1410,1121521666642018464),(1411,932332544376094859),(1412,8892380109248801398926),(1416,824246703410585742),(1417,932333094467453073),(1420,1085491219147604103),(1423,8412728728488490205391),(1425,123155906789409),(1426,4722884455656772460606),(1427,123159127646304),(1428,4243215057748501389391),(1429,130307229155533),(1431,289712427268365160154757873716),(1432,1117024664621293736),(1434,126454441304094),(1435,4243161012352741466143),(1436,74959009283906837427200087),(1438,133606502310101),(1443,544969643799085081),(1444,576490992094674969),(1445,7637740263871517638790),(1446,1117015867252736089),(1448,391843957598208031),(1449,576519582283063358),(1450,14429929535),(1451,576527829694013502),(1453,114363102494918),(1454,1013405584475693119),(1458,896304297448423559),(1460,544757696257681158551681302668),(1461,123708816728209),(1462,95669055742095),(1467,8597218666330316988586),(1469,8892357580804700209309),(1473,1049465171377447046),(1477,544983389170819097),(1478,6752292044734167334958),(1479,134155184070813),(1481,65289927079803932852248712),(1482,544983387359035423),(1483,12214820918),(1484,125359158263965),(1486,113261912383542),(1487,70376126898235),(1488,132506990485703),(1489,132506990485680),(1490,47152829808888300381601824),(1491,932356186829086859),(1492,576493191654801437),(1493,123160135016604),(1494,1089970077414260850),(1495,1089975025887764626),(1496,8929066404872709161106),(1497,896279553872953431),(1498,8892357587952868163744),(1499,8892357587952868188320),(1500,6715331001493094449206),(1501,534854176828936409132123234440),(1505,134156593627341),(1506,1121521666105114777),(1512,1026944424931434711),(1513,8892393620597372199057),(1514,16376365229),(1516,716156463526002742),(1517,134156593365165),(1518,932332544577454225),(1520,932333094467485841),(1521,517963990832963654),(1522,8486479672687237652682),(1523,1099008066753077457),(1527,94018647244934),(1528,4722803379867624931353),(1529,98531217830747915955060808),(1530,72846488431799445792153632),(1531,9150670557827942441133),(1533,14315123789751940145186),(1534,1026944424931295389),(1535,851283146058317978),(1536,102816485294234),(1537,968376734960574611),(1538,13825433678),(1539,481935743771074586),(1540,100063007858742),(1541,4501442453182267760666),(1543,1121528814205870288),(1544,927841586246377526),(1545,1049465718582927530),(1546,436899197137412125),(1547,1040428282691068039),(1548,6899875013319594303622),(1550,119311374639250),(1551,109413622153383),(1552,8486322025257252274310),(1555,1085463728604979342),(1556,1013397337870123150),(1558,936862535235526815),(1559,8117414157133615882380),(1560,113812742193290),(1561,14765400237),(1562,932353986262196362),(1564,896316391606640786),(1565,968376734893449369),(1566,1040428282691272873),(1567,103366643761299),(1568,1085497266528559277),(1569,132505916629165),(1570,1013428127618302105),(1572,1085481323207401670),(1573,8744306190573187645482),(1575,36876296263881447094837295),(1576,8929066404873044705419),(1577,788217906391597191),(1579,48060594291948071934803992),(1581,98416425255046),(1582,56523739193092021818949664),(1583,517972787932479526),(1585,481939042305957930),(1588,788217906391621767),(1589,36876480744838482845556778),(1591,576493191117905937),(1592,8855473083357954695207),(1594,6457076578413041164321),(1595,5313207278264977317920),(1596,927840490828922958),(1598,1116992772810154000),(1600,1013428676904345745),(1602,963870381855465495),(1603,824246153117778006),(1604,963870386017198219),(1606,783706608773414975),(1608,8412728726288862544029),(1609,716156463526002778),(1610,8412526042313250930856),(1611,68917073748276913007493262),(1612,1080949679992332315),(1613,846779546095444141),(1615,103915124400186),(1617,846779546095444138),(1618,14429921343),(1619,1121528814205788361),(1620,810742502202261534),(1621,1117025764334076084),(1623,824254950485901447),(1624,851276548451590279),(1625,842260551761551502),(1626,15435948079),(1627,74960116142588953004081182),(1628,4722803382067185049629),(1629,101716571013289),(1630,87421443252359),(1631,8264857502583775559738),(1632,3579078226248483471389),(1634,121510397894802),(1635,1117025214175502509),(1638,1013397337601654926),(1639,792729753027223687),(1640,788223404620783751),(1641,846779545893945483),(1644,136905507045564),(1645,14832722075),(1647,102816485359786),(1648,1026944424327389329),(1650,96768768532615),(1652,1008923428546789520),(1653,126456051843135),(1654,819754099772031039),(1656,752189109372567687),(1657,1013431425616298014),(1658,837766299459616934),(1659,132505916514461),(1664,8929233021562488823895),(1665,544988887132012576),(1667,96768768655499),(1668,9003092095590183960748),(1669,4564077006535383658608659358941318),(1670,1982587),(1671,1085491218744606873),(1672,128104850071694),(1673,113812943519882),(1674,846779546430816403),(1677,6936818041062713122950),(1679,576491541783371793),(1680,8412728725739174199456),(1682,8117346603139205382289),(1683,12483674158),(1684,1103507266723184821),(1685,86871888846983),(1686,517963990832963606),(1689,72846488431799445792161824),(1690,4722803382617142657056),(1692,549505682375450686),(1693,72846340947976033335107729),(1695,824246153520562329),(1697,136347495817295),(1698,96768768458791),(1699,16175112368),(1700,824246703410618515),(1701,69521130766659259036942470),(1704,1008919576698273825),(1705,515045623493308057539496787994),(1706,96768768565387),(1707,1080987066341130273),(1708,788217906391654539),(1709,824246703410593945),(1710,810742502202146832),(1712,1103507265045233832),(1714,4501523517975896342554),(1716,87421711687819),(1720,6789226075725204021383),(1721,1116991675178483832),(1722,8265105178570498179094),(1723,8929233055646141317142),(1728,9150675063623774535857),(1729,1117015863494377505),(1730,103366643605651),(1731,977344347165614102),(1732,8412728729038313152669),(1734,100616991866926),(1735,8412557571359201657000),(1736,1026919682631073959),(1737,8929151952371149840465),(1739,86871888060443),(1742,62871780292669494613074056),(1743,569508637365048019613859307578),(1744,576493741343498265),(1746,4464630029828476837910),(1747,1008906382692761633),(1749,842270998262898835),(1751,96768767647783),(1753,12483256435),(1754,963853886832238615),(1755,10201554968),(1756,1035908187906162799),(1757,1008905284121591904),(1759,544992183452057647),(1760,136353267253359),(1761,8486020236247892090902),(1764,1035926881885814886),(1765,4464630029828476887065),(1767,85771571437601),(1768,576527829694210110),(1769,391843957598109727),(1770,544992736026746935),(1771,16107135088),(1772,4501419935183594053661),(1774,131956428628064),(1775,66524144861216),(1776,1294399),(1777,1117005969499996217),(1778,824252750724522122),(1780,1035914785915191329),(1782,1085463728873529489),(1783,702640713217318928),(1785,810742502202245148),(1786,792729753027199111),(1787,396364600662482969),(1792,932347937874485393),(1796,720663362091032723),(1797,788217906391629969),(1798,932341891634380939),(1799,7637789812264853913735),(1801,56523739197617068433391750),(1807,1013428677307007121),(1809,8412728726285708402833),(1818,36573806509518714615291935),(1819,9150161587290119987262),(1820,136351925100664),(1821,102265185591326),(1822,16644006008),(1823,15436046438),(1824,102266796204086),(1825,8412728726838752960665),(1826,1085497266461581488),(1827,1080947480969617441),(1828,86871619936289),(1829,102264782938136),(1830,98967590600794),(1832,8486186877131357364311),(1833,8855139800492855271457),(1835,131953677680751),(1836,3800425643785433899033),(1837,12281831471),(1838,126456320450662),(1839,1090000864813703348),(1840,8855401009271242760281),(1842,824246703410520199),(1847,123157584068704),(1848,102264246067216),(1849,67705712670180088998838368),(1850,74961702814824861019668632),(1851,932345738918355079),(1852,72846193360509896332935321),(1855,941308952808382478),(1856,576491541783322641),(1857,4169428079254035374094),(1858,963853891262038105),(1859,1035913683047768091),(1860,120960306487484),(1861,133056410042422),(1862,8892344074954157195424),(1865,1090003058869805073),(1866,133056342933615),(1867,1035951073422860384),(1868,126456320352314),(1869,126454307086364),(1870,15435948122),(1871,936862535638196395),(1872,941322697374892064),(1873,72846340713735518679662624),(1874,1080990369439408224),(1875,74961665921321318558793817),(1877,9150666047630171045977),(1878,1116994970424639603),(1879,1116958684795871261),(1880,132505111339181),(1881,55616380669045303061651592),(1882,842273747041992855),(1884,8928940288138948984946),(1885,837753100084658209),(1887,37887480728195765903539943364824760456),(1888,131953878589552),(1889,123709018079389),(1890,131953073193023),(1892,1499259),(1893,576527827814826031),(1894,837770144125821017),(1895,123709554950301),(1896,1035914782559707169),(1898,6899906528621179781254),(1899,557138306314228841378277933192),(1900,8929264525868018638935),(1901,1089998111067873369),(1902,7932924206644854997131),(1903,133056410042454),(1904,842272648067399852),(1907,62568515887658852229988495),(1909,109407246106646),(1913,4243142982560129671199),(1914,134155184054453),(1915,36876480731318336772235290),(1919,4501487489178541875226),(1927,74962293182696662591201481),(1937,1099010814994915499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9238cc6890e39 0x1b946db47279276 0x239c0f246e58e1a 0x13ac19684cd0916) (w 0x94c1338cd91c7a 0x131468686a306be 0x3b245cb80fb0dca 0x1a8c393815d1b6e)) (q (w 0x3b245cb86af09e6 0x24ec1b3448b9b6e 0x1a8c6db8b970916 0x122e2798ec90d5e) (w 0x1a8c1b3836d0a29 0x3b245cb84f30d5e 0x1b96686864b1c7a 0x1c360ad87191301))) (q (q (w 0x13cc35186891749 0x794040869a8e4f 0x1394195833f1a1a 0x1c3404f8ccd0ce2) (w 0x122c26286e506be 0x192c71e8ec9172e 0x1c62040cd0d049e 0x2040828c930216)) (q (w 0x3932040c48b049e 0x27c53189d90d12 0x574386838106fa 0x206040836b06ca) (w 0x31da19fc64b0d81 0x136427984e50e4e 0x1abc00c8ec9172e 0xd9c0ae870d197a)))) (q (q (q (w 0x1b9671e848b0102 0x1a7437789bd0db9 0x277c37286710262 0x32f43e981ef1d92) (w 0x2041b3815d0e1a 0x99c6868cd90916 0x1b7604087d312ea 0x38f436e836d0b91)) (q (w 0x2e5c2798d0d0c96 0x1a2444346dd9d92 0x1b740fa8ee08dcb 0x108420846dd8102) (w 0x3434351833e8e33 0x1abc00c8ec909e6 0x1c3465e836506da 0x20436e836b02ba))) (q (q (w 0x202a040c8df0916 0x38f219fc82d0d16 0x33446b9448b8cce 0x1b7619587888d17) (w 0xe741f482e50441 0xa5c14e866b0cda 0xe5c4dc8b5103ae 0x16641e341d78202)) (q (w 0x88406284d08443 0xa5e1548a208443 0x10a416680010441 0x1b34379871b0dce) (w 0xb941bb81e70d9e 0x2d441ce83a1043a 0x88619581011ba6 0xfa63ce86890f25))))) (q (q (q (q (w 0xddc214c21d0b0d 0x8841ce83a109d2 0x1abc3518b51072e 0x97a2ccc1010656) (w 0xe5c1ce83a105ca 0x166412fc10116a2 0x343431086af0d46 0xcac46f834d09e6)) (q (w 0xfa42458ec9172e 0x1a2443b87c50102 0x1abc351825e85cb 0xcac46f834d09e6) (w 0x2e5c04083e90916 0x21dc3e285999d92 0x124c28f46e78d12 0x1e1416685310806))) (q (q (w 0x1b640f385870dd2 0xe841ba8377043a 0x5245a88397073a 0x21dc41682e50dce) (w 0x1abc35186890f8a 0xd342798d0d0c42 0x404245832b11be 0x3b245cb808107d2)) (q (w 0xf040eb820883cf 0xb3400080c509a2 0x1ba437084e10b6e 0x1b6436b85870e36) (w 0xddc1d0821d0d9e 0x18dc5a8839706ea 0x59442d87b70202 0x188435186af0656)))) (q (q (q (w 0x237c1a684f31a1a 0xfa42458ec9172e 0x1a8c12f81e70102 0x237c1a684f30d5e) (w 0x2041f4848b0656 0x216c3db8ec9172e 0x1edc2cc400183ce 0xe820ebc1e710b6)) (q (w 0xddc11084e90852 0x59431b8b51072e 0x1edc42d800103ae 0xcac1f4810103ce) (w 0x237c1a6848b172e 0x3b2435786a30102 0x62798d0d0c42 0x2063be86890ee9))) (q (q (w 0x343476480010dbd 0x75e0a587768003 0x204a0f3c07f1d05 0xbcc3e142099d76) (w 0x2b61c180ac843b 0x1e8a12fc1451dfd 0x7743f842cd8dba 0x2014195889683bb)) (q (w 0xbce0848eb285cb 0x142a1bac8b71725 0x17e4446439d8562 0x1a2443c4403908a) (w 0x1954686442990ba 0x81437289e88917 0x124e7738292840b 0x416b8205172d)))))) (q (q (q (q (q (w 0x2a62102c8df1a1a 0x11c406d42d79dd6 0x6de0db856489c3 0x1e6a24fc655093d) (w 0x28ba274c8010202 0x2052279c4b71142 0x1cd2285c85d0d1a 0x147e6e78777035e)) (q (w 0x654085801b0321 0xdc0e1813a8b0f 0x6e42b582088b33 0x199c71c45b79c96) (w 0x1a8e01886b48c6f 0xb7616e847f06a9 0xd21aac23918c5 0x1e1c70f832f077e))) (q (q (w 0xcbe00b86a2806b 0xcba1dfc0df0991 0xc40c0432f934a 0x338424184848063) (w 0x8f45578a828303 0x11cc0c044858a7e 0x6065b58d21150e 0x387a264c5fb0a91)) (q (w 0x196402446a38a22 0x1b5e2f68aa68d9f 0xdcc4d785ed0efd 0x13542f688748db3) (w 0x1b7629d85371282 0x1e6c42f8dd90ef5 0x1443cf46df8d56 0x320436fc6df0bda)))) (q (q (q (w 0x25c3c38a8d0802 0x22a4355853f0a4e 0x227436e846b0766 0x1aac29f80508dc3) (w 0x1d6c2f9875c80a3 0x25ac68d8e988dcb 0x34ec29181d10296 0x3a7474d8cdb0032)) (q (w 0xfbc5d08695196a 0x9d444d8941079a 0x14fc293840f08e2 0x100435586b30a6e) (w 0x1e7a092c1fb024a 0x227443e80510732 0x3a746ec8e9a80a3 0x103c13a81c5166a))) (q (q (w 0x149c09286e500a2 0x14620086ab0a7e 0x226c4a083c906a1 0x1804028412588e2) (w 0x2ea4110405183f6 0x195c44b880505ca 0x148424888950c96 0x218c429879f1932)) (q (w 0x149c3bf887b0f92 0x1aac35986a50a7e 0x2941e483e10862 0x6544548051114a) (w 0xecc44e83ed1272 0x1b5c37c42218dba 0x192c32b888d1002 0x1e6c0a485211356))))) (q (q (q (q (w 0x17b442f877b109e 0x29449c81950442 0x22941d983c907da 0x227445486dd0dc2) (w 0x1aac352853f0a4e 0x2b2c74c414980a2 0x6404e8db9187e 0xa5474f8cb51d36)) (q (w 0x2e0c5d0827b0d2a 0x226c0ca84c51282 0x9d458c81250892 0x1a9429d853f08e2) (w 0x159c0a480510d66 0x159c2388b5a80a3 0x1b7a092c0510a76 0x30b4355853f0a4e))) (q (q (w 0x11ac22284011152 0x49444e80510dba 0x4960038c3080a3 0x52640d85eb1031) (w 0x2242110c5c71005 0x30cc02880170bc2 0xd46134826d19b2 0xd4440e81f50cf1)) (q (w 0x9a41368cd904c2 0x14435a43518c9a 0x343400b838b0c9a 0x30cc134826d19b2) (w 0x336413085a6879b 0x205a1f0c26904da 0x12441f0864d029a 0x194434c86351a1a)))) (q (q (q (w 0x536134826d19b2 0x19440a685a71021 0x33641308351079a 0x20a0a6c26904da) (w 0x9840fa814d0cf2 0x2c0a0a6c64f04d2 0xbdc09d42618782 0x17d43be42f78282)) (q (w 0x7dc44d82be86a3 0x179453542bf83e6 0xd461a88770879b 0x2b7a1f0c3730ee1) (w 0xca43aa440f89d6 0x171e0d1872a88d7 0x276233cc1a30e65 0x19244cf46958bea))) (q (q (w 0x1dfa352c3af0762 0x222236bc79f0336 0x2254431888f0ade 0x101c250856f90a6) (w 0x4c400b8c9b0cb6 0xd94160826d0bba 0x1a742f286a504ce 0x294c2b8844f0702)) (q (w 0x19740fa8bd50ca2 0x4c432d81fa8263 0x4c61c0869d0bca 0x113c5f286290aed) (w 0x15bc368806b0c16 0x5c32e85a302be 0x30fc1b482c119b6 0xe042ee826706ca))))))) (q (q (q (q (q (q (w 0x4c432d80510a7e 0x1ae1c081f51cbe 0x4c61c081f51cbd 0x210a203cb290fbd) (w 0x128604d88371172 0x1fa43ee82610fdd 0x87c1c78abb0fce 0x22e2130c65d0606)) (q (w 0x225443187eb071e 0xc6c14684a104c2 0xd943d680170ca2 0x1ac098826d04ce) (w 0x2622035c65b0702 0x195c1c0806b0ca2 0xeb4598857680d7 0xf1c37886d28263))) (q (q (w 0x12a4173803301ba 0x2e2c062812b025a 0x3dc52b801509d6 0x3bd200ac32d09d6) (w 0xf0c439403385f2 0x6bc0d987630e82 0x1d0206ec8850356 0x1b32095c8730376)) (q (w 0xc941938bfb0476 0x34341698000825b 0x9862a084a68477 0x99e3a181b30ead) (w 0x99c0dc81ab0eed 0x92e12587fa84db 0xa4c610802d0249 0x2ff454442e7814a)))) (q (q (q (w 0xcb65768b068637 0x37b4634810517dd 0x1c1a1d6caf31c16 0x4346348acf130a) (w 0x27c38343c7838a 0x26140c6819102b6 0x14dc54082648943 0x36411c82850466)) (q (w 0x19841c9836b0696 0xf1c32e86b30d5e 0x1b8c16a84a10382 0x26c20286570326) (w 0x1f9c6f0815b110e 0xe2c40b8ceb071e 0xcdc0358dc881b3 0x1b8c06c888d0676))) (q (q (w 0x33ac1c787e71bc2 0x1c1c42f838b102e 0x205c1c787e7130a 0x221a06ccde10716) (w 0x64c42f89ab04be 0x1abc06c809f0cae 0x1f9c32e884f0136 0x3666758de1071e)) (q (w 0x97e39e81a30f3d 0x39219bc5c70f11 0x6840d187210e6e 0xd2e00b851c8677) (w 0x8da0dbc457036d 0x34340d843c78136 0x12bc09d41b18cae 0x8764ac821c88af))))) (q (q (q (q (w 0x12860ca8e7711d9 0x6b2253c6790f25 0x195c68680170136 0x13a0d6c65b0862) (w 0x195c68680170136 0x26c00c865b0862 0x9d4250404f8862 0x340c6dd44a1832a)) (q (w 0xc841678d731d4e 0x11c400b83a10646 0xa54218809b089e 0xafc07e8e9e8953) (w 0x9243dc865b0952 0x84414882b1126a 0x28c0038c310056 0x19440d6804f0942))) (q (q (w 0x6b631c887081fb 0x18342568ed1115d 0xa766c18017053a 0xafe3cf81a710dd) (w 0x309c0d8429d853a 0x10c404d804f0422 0x13e07e8091002e 0x2bfa048c023142d)) (q (w 0x12d422b40fd878a 0x115e00388e48363 0x9f2250c56b1025 0x1de213ec007013a) (w 0x17a254c7990336 0x2bb4206806301b6 0x17f42a4405f8116 0x22e2d98dd480c7)))) (q (q (q (w 0x36e2ba8e430ae5 0x10360a980870315 0x346c35d824f17fd 0x12be0df840c895b) (w 0x22ea28ece5110d5 0x27c498456b803e 0xdaa2b7c18f12f2 0x71c70545b39c26)) (q (w 0x182e0e28d5a8b8f 0x266a306c44f13f9 0x15742b74629838a 0x18e632780488adf) (w 0x2a9233cc4910d9d 0x84c44646a58bd6 0x1c52366c5f3051a 0x7340c046d1813a))) (q (q (w 0x5f40328d088303 0x15d45b58ce1090a 0x56c384417d8a7e 0x22442f5821e890b) (w 0x196c32e82288da7 0x364c369838d100e 0x1c405280931086 0x201c2f481148453)) (q (w 0x8a44e04115871a 0x93c1058de50642 0xe3c1c687ed100e 0x98c1c989ef1bc2) (w 0x2074440836706d6 0x26438442298716 0x1a443b045e9813e 0x1944079810d1132)))))) (q (q (q (q (q (w 0x196c44585e90326 0x201c32e82d510aa 0x37841c7838d0fda 0x8a6114838b103a) (w 0x201c38485e9195d 0xe3c1c6815d0fda 0x207406983611bc2 0x1b4e11486918716)) (q (w 0x17a410883db1ae1 0x56c3f688070e12 0x37841c7838d02ba 0x18041c5881d1102) (w 0x1872114c6d30452 0x1c419082331cfe 0x2eb40c982b10416 0xdac35d83811bca))) (q (q (w 0x196c445839306ce 0x197442a809b1102 0x22546f0838d100e 0x1fb41c5881d0452) (w 0xa64161420b871e 0xa4c4e088910472 0x17a438482111ae2 0x82c0ae815b10ca)) (q (w 0xe3c1c687ed100e 0x26c35986af1102 0x82e6f0838b103a 0xd6c14742998d22) (w 0xb3c2f4839d022a 0xe2c40e888105aa 0x225414c820b1bc2 0xe3440341158452)))) (q (q (q (w 0xe3c3f64115822a 0x82e35a8115822a 0x2242114c3d70e11 0xa6608a8d0d067a) (w 0x226219ec0170415 0xa621edc9f309ca 0x15d214cc7ed002e 0x343419e45e99d1a)) (q (w 0x1a460808e8a8c03 0x30d41eb8c5b09b1 0x1b4e14c86031d2a 0x6dc44a8c270e7d) (w 0x5c14c88430d7e 0x1afc75080908d7f 0x47401488551a02 0x156c12b8299013e))) (q (q (w 0x1afe75c8761002e 0x2eb236ecc2703a9 0x83c0ea89db0726 0x3a542f588950dba) (w 0x3ae462d88910da6 0xa6448880a50ab6 0x1ad435f870902b6 0x7566868017022a)) (q (w 0x1cfc2968b011c15 0x210c2b081b710ca 0x46442a8d0103aa 0x1d8435f870902b6) (w 0x156c12b82991d72 0x12b414c41b7802e 0x6dc0ae8881000e 0x14b44918aec836f))))) (q (q (q (q (w 0x1ad443287810c06 0x5c12b811502b2 0x269c26141d59a1a 0x9f2256c2991d2a) (w 0x3414c81230cb2 0xd8a091c1b7000e 0xa4c091831914de 0x454706809d052a)) (q (w 0xa64127801704ae 0x11bc0db87a103aa 0x48e6868017022a 0xff43848c5b1b55) (w 0xa6410586031d2a 0xe4a0dbcd0d002e 0x48c38480cd18b6 0x83c158837883ab))) (q (q (w 0x7545d6420b8b7e 0x225410582990492 0x15fc3018e950bd6 0x48c14c81b71122) (w 0x5c08a8d0d0d6a 0x16bc30a88948247 0x180c74a85eb0122 0xa401588910afe)) (q (w 0x1ad4048c29919ca 0x343400b81150246 0x2d5c5d388428247 0x45400b831f183e) (w 0x88c02d88911a1a 0x355412780530526 0x17ac11b41b78532 0x19640e28c8883ab)))) (q (q (q (w 0x27425689a7031e 0x48c43886031d2a 0x6dc14c824f001a 0x2262091cd0d067a) (w 0x196c32688070a2a 0xdb400b86011d2a 0x48c38480cd1a36 0x24412b8299022a)) (q (w 0x2466868115046e 0x2eb42f5820b1129 0x9242bf88910c06 0xab45d641238532) (w 0x180c2f588950416 0x6de14c857f1122 0x3a52111c37d0b71 0xa6430e88db0b52))) (q (q (w 0x137402083da8633 0x17cc23888710aca 0x113c44886030bea 0x191c350433d8632) (w 0xde623683c51732 0xf6e32d8453100d 0xde442185f91116 0xa5408a88810c26)) (q (w 0xa6415882ad175a 0x22645fa880686f3 0x1a8474a86450cb6 0xf6c74a4453822a) (w 0xd3408a833d052a 0xcf66868017154a 0x225468686a51121 0x3a52256c017067a)))))))) (q (q (q (q (q (q (q (w 0xf8c17541238246 0x133c45f85290a56 0x22642d884e50872 0x69c4188ad90c3a) (w 0x113402e8c3085d7 0xa442d5844a8987 0x12b612b84ac8a2b 0x25ac0ad82291861)) (q (w 0x26143018e95014a 0x8a630082990122 0x8a611484ad1039 0x2072256c5150c39) (w 0xb441c945ab867a 0x3a5445987090246 0x16ac14c86010c06 0x22442f5889504ae))) (q (q (w 0x3b6453241238c02 0x201c42a83bd08aa 0x1741098659089a 0xa640918d07013a) (w 0x3a5430182290f42 0x16a4751405d8c02 0x225402e828d1db6 0xa644488e950bd6)) (q (w 0x176300801704ae 0x125a091ce950c01 0x113c20d83e305d6 0x15942b084cf094a) (w 0x17ac44a8edb128a 0x196c40381011122 0x1c24061865910aa 0x95c43f88311166)))) (q (q (q (w 0x355411487a1002e 0x48c14c860100ba 0x6b4219871e80bb 0x196c76d89f3100e) (w 0x165c11487a10ab6 0x180402e88430246 0x6b61e58c4880bb 0x3a540db81f10445)) (q (w 0x3a52109c05d0c02 0x1c22111c6011db6 0xa1404e80a3187e 0x17414c86030426) (w 0x198c2b242138c02 0x1a4410982eb899e 0x95c111865910aa 0x180c11487a1002e))) (q (q (w 0xbaa109c6011d2a 0x3b64301801704ae 0x3a5411487a10d22 0x18442d742238c02) (w 0xde41de852708a6 0xdb44d884cf0ac2 0x1a4411182870722 0x1e8400b82571db2)) (q (w 0x6dc2bf82950452 0x22442f588951d2a 0x84c02e82990c02 0x1763008e951dbe) (w 0x2ff20dbc59713e5 0x368209ac135123e 0x4541ec4213802e 0x88e00b88911a1a))))) (q (q (q (q (w 0x8dc30184710631 0x343402e8871022a 0x88e1118895069a 0xa9415082ed0d91) (w 0x25c52c89b90e7e 0x201c28a81010656 0x16c438480c30cb6 0x9ec45989c308e2)) (q (w 0x95c08a887f0f9a 0x2264111881d002e 0x21c414c81b70c9a 0x180c30041b780ba) (w 0xf6444a41b7836e 0x22446868115036e 0x12140c941b7802e 0x24614c8091130a))) (q (q (w 0x1d8419e8e931691 0xa6447b8ccd0e7e 0x5c02e887104ae 0xa646aa8ad68447) (w 0x30a40e284508453 0x20741118229031e 0x95c08a82890122 0x1e8400b805d10e2)) (q (w 0x17614c8215036e 0x45402e897108dd 0x1e8400b8d0d0532 0x294237405d836e) (w 0xa6408a805d0522 0x6dc3d080171a1a 0x4541ed405d9d16 0x5c02e829504ae)))) (q (q (q (w 0x178c33e405d8246 0x17dc2a44091875e 0x1d742f980b4822b 0x1d44358875f0d72) (w 0x1d6c27e87630eb2 0x17205ac6590916 0xe3450341238caa 0x88e35a81b7898a)) (q (w 0x1d7c35c80b50bea 0x195468684fd0ec6 0x196418e40b58eba 0x13d405a8aa109fa) (w 0x29245d040b58eb2 0x1d6c2be8d0d00a2 0x25043ae840500ba 0x12ac3aa87510caa))) (q (q (w 0x342114c759016a 0x1d22068c4051a1a 0x5c4f184770a96 0x250c0c2874d0e42) (w 0x1d140a2814b090e 0x34426d8ae10a46 0x1d443ae84050452 0x1d542938201032a)) (q (w 0x14fc3a186551a1a 0x19743ac80b50956 0x25043278f0f0c9e 0x2d43ac8aa10956) (w 0x1d442fc822281a3 0x5c3ad853711d2 0x34432a8d0d016a 0x195410f40b58cb2)))))) (q (q (q (q (q (w 0x1d7c3ad85ed01a3 0x2d60db8659016a 0x17820c2c6551761 0x278c19941b78bd6) (w 0x1d242fb875c8447 0x5541cd87468453 0x382c0498191019a 0x172114c2291ab2)) (q (w 0x5443a342578ca6 0x4b60968a42850f 0xa66294852b12e5 0xa867328d4918ad) (w 0x39240ca87290b6d 0x1ad2152c2670eae 0x1b0c0ca82a11192 0x99c15282291c92))) (q (q (w 0x65436a87571c92 0xeec1e48af08453 0x192c02e426788d2 0xa96183805c8543) (w 0xbba175c5f318d5 0x69443942ed8216 0x20120d2c7a30e82 0x219a18cc75f01f6)) (q (w 0x13ac433431d9a5a 0x133c26884910eaa 0x3ec6bb4333877a 0xc642b4433d8eae) (w 0x2f445db437990de 0x250473c439b8402 0x35821e5cd0f0402 0x3dc05a43d98b2a)))) (q (q (q (w 0x178c33f861a87b7 0x2d44024441b875e 0x112623884488867 0x3f2228c5550091) (w 0x3f62e683b107de 0x32aa1f7c6210cbd 0x2e8c33f44538c42 0x149c4a944558c36)) (q (w 0xa9632a82a488df 0x3d21edc3db1b69 0x11c41f540f5802e 0x28c1ea812487d7) (w 0x26c6e88892824b 0x1d02242c0170862 0x6643b18873006a 0x22140ca8197033a))) (q (q (w 0x424240358f06 0xb5c43940d381a6 0x359429084010a5a 0x17ac44b82570922) (w 0x40437b86b51126 0x196432d88571012 0x1e0c43380d3111a 0x5140ad81570f46)) (q (w 0x34e00b84310136 0x124406283770d91 0x13441cf8327064a 0xef40808397061e) (w 0xa4c226880903fa 0x215c01a88670f06 0x56404e805b01fe 0x231438a86590f46))))) (q (q (q (q (w 0xd343e8888307fa 0x294414a84310136 0x317c44940c5802e 0x195c0fe83bd00ba) (w 0x16c13e8293174e 0x284a02dc88d013a 0x5fc080815f193e 0x298c218809b069a)) (q (w 0x215c0fe804f1012 0x1c5449a80a3024a 0x287a02dc0c500b6 0x5c1b684310136) (w 0xe4414a86da818b 0x28c38a87a301a6 0x2024062809d014a 0x3161b684310136))) (q (q (w 0x1ad414a86cd1125 0x26c05287a30722 0x287c00b8ec90862 0x10c404d836d018a) (w 0x18ec44640c5802e 0x26c35a89a701ff 0x65e00b8ec90862 0x1c5406982d506c5)) (q (w 0x3140cb809d0146 0x6660628368832f 0x314218809b1425 0x3160fe81971012) (w 0x31449a86d10525 0x30fa062c19901a6 0x68c14a839106da 0x24540518715051a)))) (q (q (q (w 0x25c3a080a50f46 0x17cc45c419794c6 0x10c404d88671126 0x83c446805d002e) (w 0x28c38a80d30bbe 0x65e0cb891514c6 0x1964062810110ad 0xdfc3d18025006a)) (q (w 0x35cc404896b04d2 0xdac60082d518b6 0x2400680d3187e 0x28c0f540d3832e) (w 0x35cc1348a611c1a 0x34c0cb8c0106d2 0x65c069805a832f 0x33342a3887280b7))) (q (q (w 0x65406280fb0ec6 0x215c5198809089e 0x8443c1844b10ce 0xa4c0928029005a) (w 0x1e8c21688c502aa 0x5c069819700b6 0x1d042838896805b 0xa4c1468089073a)) (q (w 0x1e8c1b4836d06d6 0x16e4428c010d76 0xb0418781011419 0x1aec23e87a306d6) (w 0x7f440488851802 0x1ada02dc05b155a 0xe046b94089802e 0x9cc1c840c5841a))))))) (q (q (q (q (q (q (w 0xda41b68c01018a 0x1a2c3a040c58f46 0x31412181a306fe 0x3163d183691802) (w 0x27c6588a631ae5 0xda402d88f5018a 0x2bda02dc36b1802 0x2ebc31180171bc2)) (q (w 0x2402d802d0806 0x100c35a40c586d2 0x16c6868017005a 0x1c5416a8809071a) (w 0x1aec6f040c5818a 0x87c44280c51802 0xdac02d802d0806 0x31604f88c480b7))) (q (q (w 0x1e941ff8c4b04c9 0x27bc11982311daa 0xa144f082f5031a 0x16c1ef857d0472) (w 0x196c547805d111a 0x1b8c08b83170cae 0x1c541c688090cba 0x378404f8099018a)) (q (w 0x1abc359809b0862 0x224a062c893110a 0x34e42280c51c6e 0x3432092c017014a) (w 0x34004800111ea 0x66600b8b56832f 0x34a0cec5df00b9 0x374444640d3802e)))) (q (q (q (w 0x224c00b8653043f 0x28c38a80c5032e 0x27ba121c0d3013a 0xb541908339066a) (w 0x40407c88090ec6 0x87a07cc0f3110a 0x224c07c88570cb2 0x92409287a3018a)) (q (w 0x1c540cb802d0512 0x5c069809d0146 0x2234105889681f3 0x5c35a85f30bd6) (w 0x9962108b5a843f 0x9ec30d83eb0886 0x99430d427388e2 0x2972132c443087e))) (q (q (w 0x113c30785630a4e 0x13441de84450b5e 0x196442b88670922 0x1741398873002e) (w 0x22342f5889704ca 0x65c10f89ef0be6 0x15fc4428893018a 0x27405187150486)) (q (w 0xb412482850512 0x38a07cc0d301f2 0x65401a81a5026a 0x1e8c2f5889701f2) (w 0x90c2bf821f13de 0x2740518715032e 0x3140928097050a 0x34c01682491126))))) (q (q (q (q (w 0x1c540cb86b5110a 0x314069809d0146 0x14ec2464035802e 0x1c8c25483c281a7) (w 0x3e65918a4701c7 0x8a2092c0171d95 0x68c39c413581f6 0x1c940d08720832f)) (q (w 0x6d40d18744834b 0x5c2c541a5834a 0x90e32b8048843f 0x6da132c10b03d5) (w 0x195c02e41b7802e 0xb4e169805c84e7 0x17216bc6210c91 0x18842bf433591ea))) (q (q (w 0xd8e318805c8673 0xb7a1c8c0170741 0x18fc02e42df8c42 0xe8600b866c873f) (w 0x19aa1efc0170cdd 0x18bc02e43eb802e 0x100e00b891c87ff 0x22fa210c62114a5)) (q (w 0x18843de442d802e 0x110e59e805c887f 0x2d4a23ec6210ecd 0x5c45c4485802e) (w 0x125e00b8d34891b 0x31ba252c62118a1 0x7fc02e44a9802e 0x12ae00b8b2483ff)))) (q (q (q (w 0x172267c4d700b9 0x18844c442d985b2 0x141e66c805c89af 0x360228ac6210dfd) (w 0x5c13845238c42 0x151e00b8b9e84e3 0x32da088c11100b9 0x5c65c4561802e)) (q (w 0x159600b858c8ac7 0x22aa2a5c0170a95 0x5c68f4569802e 0x8600b80208aff) (w 0x31722c5c0170bcd 0x188427b458d802e 0x7960f2805c89ef 0x1ba2d5c0171d01))) (q (q (w 0x5c5d4406f802e 0x16e600b86c08b6f 0xc022dfc01717e1 0x5c21c43018c42) (w 0x16b631085ac8873 0x34322efc6211761 0x188426345e18c42 0x169e31085a6898f)) (q (w 0xc2056c0ad00b9 0x5c4614031802e 0x5c3108af68bcf 0x88600b82208c03) (w 0xfca130c26100b9 0x188419e4017802e 0x176121805c867b 0x90e720832b0c6d)))))) (q (q (q (q (q (w 0x21ca1f9c8d91035 0xf5461a46039d5e 0x159c06843d5800e 0x7c1c6865907aa) (w 0xe3411b40d18cba 0x133c381836887ab 0x18463d682368c1f 0x17d438683d50265)) (q (w 0x56c5a5871d0f62 0x4ce32e815d01a2 0x1ec40ccc38d0331 0x34438e80d11696) (w 0x25ac32c856681a3 0xe3411b81190266 0x159c11b40d181a2 0x34432e801e8c43))) (q (q (w 0x26423b40d18916 0x4cc0688edd130a 0x4ce0a9898281a3 0x203423bc5f51031) (w 0x1a6c2f18d288c5f 0x1fd2318c1f90d3a 0x139443343d387a6 0x23ac11b463b90b2)) (q (w 0x1acc2fb80188c7f 0xf4e1e988028c93 0x2182325c52d0871 0x58c0bc4653928e) (w 0x17ac4024163985e 0x367c04d41799006 0x6e411446558716 0x197e3048e728caf)))) (q (q (q (w 0x123210ccbd90431 0x157a331c7f91346 0x15ac6f0455f8a76 0xf0c39546638cc6) (w 0x19b669c88088cd7 0x14fc337c1ab0ed5 0x1a2e3a581b90ff6 0x6cc0d7866b0ff5)) (q (w 0x1a46345866b8ffe 0x1dac29f81bb0ff5 0x37c4ae46a58d22 0x2f62206c40d0392) (w 0x1ffc5cc840d1ad2 0x42c0b481c8881b 0x1ffc5cc840d0312 0x2e40308bd882d3))) (q (q (w 0x144c33641898316 0x1ca472081691346 0x2e6429f87fb082e 0x1a943958da70ffe) (w 0x1a2c348876b0a7e 0xf0c6d34169832a 0xb144ae440d8ffe 0x2bc043808d1772)) (q (w 0x32f45dc40af831e 0x8ac13f40af815e 0x2f642cc81390d36 0x1845dc816702d6) (w 0x2bc05f80b90312 0x21c0468218815f 0x5dc10b4087815e 0xdc01d8bb91a4a))))) (q (q (q (q (w 0x5a40ca840d010e 0x21c335876a810f 0x21c337874a810f 0x201412b843c811b) (w 0x1374331880913c6 0x1fec11e82dd028e 0x5a40ca87ff0372 0x23604680870e96)) (q (w 0x1d2c04681a10f11 0x23619b8087810e 0x268c057ce41046d 0x6ec3fd82b70e52) (w 0x1cac0ca8417011a 0x6bc3b5408d810e 0x21e043872b011a 0xc6a046c2f50689))) (q (q (w 0x73471141678ffe 0xdb44f180b282d3 0x105c0438ce104c2 0x198c0e682dd1526) (w 0x73476187ff02d2 0x8dc29f822282d3 0x10c404d8809010e 0x10c41e3416b95ea)) (q (w 0x626331812282ef 0x62447482971009 0x10c404d872b010e 0x5a40b589e30a7e) (w 0x2014154858a82d7 0x5a4395808711d2 0x14fc4d184310136 0x48c28c416b82d6)))) (q (q (q (w 0x11420c4c663076a 0x15d40c4844f150e 0x5ac3fa87ff0966 0x12210cc1c11002) (w 0x12cc27d87891cb2 0x122111c4dd0fea 0xf0426e82190686 0x88c0c48a870092)) (q (w 0x20043ff853f0e96 0x5ac3fa866304ae 0x1f5400f87888313 0x62403f807d0433) (w 0x5a4395816b0fea 0x4bc0aa80ae80fb 0x143c29e8167084e 0xadc4d1807d0dde))) (q (q (w 0x1f60e084170ffe 0x79c3ea407f8542 0x7c2c188051002 0x14e431e8a4f0c9a) (w 0x1f403f86630ae6 0x1ffc0e081690e56 0x20142f6860080fb 0x1fe400807d1bc2)) (q (w 0x14fc47480d70fe9 0x2004331807d1bc2 0x180203fc07f0bc2 0x5aa03ec07d1bc2) (w 0x1f2057c1cb0c9a 0x324203ec7f51812 0x198c03f807d015e 0x72c2c7407d8ffe))))))))) (q (q (q (q (q (q (q (q (w 0xe0c74484b880ff 0x2a742968350815f 0xb842b48534825f 0x1f443c187410856) (w 0x2b1c27288331106 0xcc20b3c55b0a3e 0x5ae134816984ae 0x2aac15c41898d3a)) (q (w 0x79e1818295055a 0x8da111c48117a5 0x19ec020423d8cce 0x9fe2b386190862) (w 0x18ba14bcc130571 0xa6c11b8a9d138a 0x50c00e8043056a 0xe342f08049027a))) (q (q (w 0x7bc18181f5068a 0x82409a8a5a803b 0xc0c0248195003a 0x50e1c38baa803b) (w 0x741d8843f09ae 0x6540fb82010bca 0x135c0a1847c803b 0x186a0a1c3b10bca)) (q (w 0x1e5c28f847b056a 0x7dc0fa82d70776 0x3743c142c58bca 0xae414d863e81bb) (w 0x9a428f8b231bda 0x13043508f230f2e 0x740a182c5097e 0xe342f083030bca)))) (q (q (q (w 0x760ca81f70402 0x3c8c6f6863f0571 0xa6c1c685e10606 0x15b2162c5e5056a) (w 0x11216ec8eb1a72 0xeb46f68c170126 0x149c16e82b917ee 0x37415a829b058a)) (q (w 0x7bc3cb851f1646 0xe342f083030bca 0x18d40ca81f70402 0x7dc1008143003a) (w 0xe1c26b401d832a 0x187c13484d6808b 0x12dc2af83bb07f2 0x2f542f281f71142))) (q (q (w 0x760fa801d0842 0x50e0fa838108a5 0xf5200ec5e5003a 0xc0c15682b90bfa) (w 0x12840dd8e70858b 0x112c153886a85bb 0xeec1e28a6b1742 0x29ac2fd8738854f)) (q (w 0x6ec1dd83c5046e 0x7dc16289f7054e 0x742f28699073e 0xab415c838d052a) (w 0x102425d82dd0606 0x150c0fb81ef03ea 0x740b485e50d3a 0x5a2153c51f11da))))) (q (q (q (q (w 0x5a600e82a7056a 0x36da153c53b0775 0x8dc040c0810356 0xf346878a770ace) (w 0x14fc5508577054e 0x1a641cf838d02d2 0x6542f281f70d3a 0x7600e816b003a)) (q (w 0x50425a85870d51 0x43c0ca88b7027a 0x11ec240826d01da 0x147c591829b1882) (w 0x9a41c385e503ee 0x5a60f781f5068a 0x5a2162c1af0025 0x6540fb83030736))) (q (q (w 0x5a426b812282d3 0x32d469c401d803a 0xd9409582b905ba 0xffc15a82ad0812) (w 0x135c34c845504ae 0xe3451383cb12d2 0x7dc0f781f50606 0x4ae00e81950bca)) (q (w 0x741c3832b01b9 0xe3411e401d8256 0x1db40d9881281bb 0x49609282b88257) (w 0x147c14d8ded1aa2 0xe1c1c685e50606 0x74333826304d2 0x91c4c78b0482d3)))) (q (q (q (w 0x5a4591423d832a 0x740fb8387047a 0x16ec2b380dc82d3 0x7428f82b50536) (w 0x170411140dd8bca 0x88c5cc8cf68447 0x28da111c5e503ee 0x124431c4247994e)) (q (w 0xb2434c86350c56 0x178418181bb0e5a 0x23b439485e50a0e 0x5a411189fb032a) (w 0x18aa16ec01d01ba 0x91c0f3886b0cf2 0x2f1402086990c6a 0xb2467b85431732))) (q (q (w 0x1cd442c88130daa 0x88c476872905ba 0x6540fb830301ba 0x17940b485070bc2) (w 0x7dc00e823d003a 0xe1c2f28280803b 0x141c2f0862081bb 0x10421883870bca)) (q (w 0xcf20b4c38d0c9a 0x14045e28049158e 0x149c2a1816909ba 0xc0c28380dd19ee) (w 0xe1c00e85e503ee 0x190a022c04501bb 0x122c33880490656 0x1a6431a82370606)))))) (q (q (q (q (q (w 0xe1c2f2869d0a7e 0x331c15c8cb5071a 0x32d4044830301ba 0x3741818cc70572) (w 0x1160228257071a 0x2062044c38d0721 0xf5206ec77d0b6e 0x92401241698bc2)) (q (w 0x11c15c402583de 0x11e40b8381196a 0xae415680251d31 0xc0c0b480470bf6) (w 0x186c5f38040808f 0xae41568bf704fe 0x17940fb85f90bf6 0x3a1c251877a83cf))) (q (q (w 0x11c022830303ce 0x774059404782d2 0x75e0eb885883cf 0x2161c6829f0109) (w 0x25a20a5c14b10cd 0x81c1818085053e 0x9a4758844f0a4e 0x114326814309ae)) (q (w 0x7dc2f2801d008e 0x378c1f58844810b 0x81e6cb830683df 0x11c40f785fd052d) (w 0x5a430c85b104c6 0x193426b82691d62 0x18d418185e5008e 0x81a111c08517aa)))) (q (q (q (w 0x17f467482b91bda 0x79c0b482630862 0x50c26b836d1d62 0x179423e801d071a) (w 0xc0c02280470c9a 0xae20b4c223010a 0xc1c6cb89710b72 0x18d40b481ef0536)) (q (w 0x16c40f3808517aa 0xdb413482630c32 0x11c32684d70286 0x11400e85e50606) (w 0xcac1f54047871a 0x50e0a58782810b 0x113c3c18603053d 0x16c4022801d010a))) (q (q (w 0x52e2f2861b0c32 0x16c40a5808510e5 0x11c15085e50c32 0x108c12b867c810b) (w 0x15140238bab0a0e 0x9a434e8699097a 0x21602285e5010a 0x52e09181670091)) (q (w 0x21431a816b17b5 0x21602382a1008e 0x59e1c68051046d 0x90c6994169810a) (w 0xc0c12b81690c6e 0xd34023838d003a 0x110c0fb8aa10bca 0x62402380850bca))))) (q (q (q (q (w 0x5a602382a10bca 0x5ae1508c4303cd 0x8da0c4c38d05e1 0x241463e82cd0b12) (w 0xe341818a270786 0x331c02882b90166 0x7dc4a08aa114d6 0x5ac15085e50886)) (q (w 0xe34023808502d2 0x59a042c303003a 0x12f4550894114d6 0xdb40fb869d0d32) (w 0x20b3c5e5010a 0x59c1028e3d0d96 0x25045358cc70572 0x1a7434c84bd1542))) (q (q (w 0x2141b6850703ee 0x59e18180470bca 0x149c1c682590295 0xc0c4b482950826) (w 0x1514211861b056a 0x1a740b38699097a 0x2141b68507008a 0xa5404480470bca)) (q (w 0x59c2a284230c36 0xdb434e8699097a 0x179400e8045010a 0x16846ac8706803b) (w 0x21ac0d98ed10ef6 0x1d6a022c19504ea 0x21ac76881b911ba 0x1160ca804504ea)))) (q (q (q (w 0x1872023c5e31c89 0x21ac1a9844f0cee 0x11443a80471516 0x10426e85670c92) (w 0x2002023c8870bea 0x1acc1c883290ca2 0x11c14a8567008a 0x116443864903f6)) (q (w 0x2acc3bd83850d3d 0x2f1443585e310be 0x1143ad85110a26 0xac41568dc90c8a) (w 0x21d402084dd008e 0x221c32485f503f6 0x1fe42f985e6808b 0x1522023c8010fe2))) (q (q (w 0x17c410f40858c92 0x11ac0948d2c8113 0x6e46ba412994b6 0x4dc09a81288297) (w 0x139c2758a4c8253 0x14fc09b82290252 0x4d629f82290296 0x2c4c41c8b291cdd)) (q (w 0x49c0dc88590daa 0x4a4043813501e6 0x4dc11481950412 0x1ca2093c53f0a2e) (w 0x14fc0938517032a 0xc0c6ac8124824f 0x29ec304892e824b 0x6e42f08195024a))))))) (q (q (q (q (q (q (w 0x197404341258716 0x99c1048839024a 0x1b540dc88690e52 0x150c09385170452) (w 0x4960ca853f0a82 0x49e3ac81ab0ef1 0x1da42fe838f0919 0x4a604a80930ee2)) (q (w 0x9ac05c804d031d 0x1d242fe848c809b 0x4a40d58751150a 0x65402680950126) (w 0x49c24383fb19c2 0x2864276826d148e 0x14dc29d81271282 0x63a026c12504da))) (q (q (w 0x57425285df16da 0x241417681e8824b 0x14dc0ca81f3054e 0x35740d78df2824f) (w 0x5746ad81248253 0x1340ca8acf024e 0x2b22092c1290a3e 0x3b5c0c641278712)) (q (w 0xb5c0934135820a 0xfc5dd81250682 0x7cc153850f1a1e 0x14dc02681950252) (w 0x234564403f8a3e 0xbec564408d83e2 0x2360f8808d1a16 0x7c417c82ff1a15)))) (q (q (q (w 0x434687808c824b 0xfdc17b810b024a 0x7e4153850f120a 0x13428f803f0a6e) (w 0x42c09282bb032a 0xfd40ca83f705ee 0x7e4153850f120a 0x13428f803f0a6e)) (q (w 0xbbc1268264807f 0x7d40358acf0b4e 0x4d40f5408d920a 0x24176412583ea) (w 0x3d62f080f4824f 0x3d4693809912bd 0xbbc08689df029a 0x2340938125001a))) (q (q (w 0x24f41fb8bbb062e 0xa9c28789051a1e 0x65401f81f503ee 0x1c8c28f8537009a) (w 0x27c63a892e807f 0x574252404d8132 0x4c0dd892e811b 0x206c60a877e81eb)) (q (w 0x49e32d82b8824b 0x56c61f828909dd 0x351c0ea84d48253 0xee41db83b30506) (w 0x4d4365836a826b 0xdf46c88d7313b2 0x17840ef815b0252 0x8540fe838d011a))))) (q (q (q (q (w 0x196c00f864d041e 0x4d634a8c788253 0x1ec20a5c5e10c21 0x26046b2871d080a) (w 0x5362f0814502b6 0x1c743d884851255 0x59e1be836705a2 0x39340a5c0270295)) (q (w 0x27620b4c0a50672 0x5ae05283390296 0x5ac255814b18f1 0x53419c816702d2) (w 0x2341c6809f014a 0x148a0a5c65b0092 0x377a075c97501d6 0x7c0a58291052a))) (q (q (w 0x4c20b3c65b0252 0x13b413685af0566 0x3ac085802b03e2 0x6440aa835f029a) (w 0x196c0468195031e 0x3ae14882930672 0x1c040a28ef710cd 0x224c2c58cb30e2a)) (q (w 0x2340758167108a 0xa4414a85e1071a 0x4a4326801f0296 0x2cc2075c65b0092) (w 0xf5c2d78615045e 0xccc61a41319436 0x32cc0ad819301e6 0xa4407581310e06)))) (q (q (q (w 0x4a419c814b0526 0x124046864d003e 0x4d2046c1270cb6 0x20ea075c7ad004e) (w 0x16442fc81fb1202 0x7cc0fb8dc90b26 0xe343ff412783f2 0x1ed416588788253)) (q (w 0x26c09482730cba 0x149c0fb81f303f2 0x2172094c85d12b2 0x4c643c8129090a) (w 0x20ec24d81d510f9 0x178409488790262 0x49c21482368263 0x49e094813104ae))) (q (q (w 0x196444284390f69 0x7e42f988750c9a 0x49c43481f703e6 0x4a448881068253) (w 0x49c32485f51076 0x5bc2858879046e 0x7dc0fc838902da 0x149c2c985950d32)) (q (w 0xe0c2a2410792b2 0x164c2ca8699020e 0xedc1dc8959024e 0x21747538b28820f) (w 0x194432e8dc90f6a 0x26c67682730cb6 0x7cc0fc8127020e 0x23c400c410783ee)))))) (q (q (q (q (q (w 0x4a622b8004824f 0x4c619584e50c09 0x24ba09ac1070785 0x914435414b8dfa) (w 0x5a62bb851682cf 0x217a0b5c9f905c1 0x11320b6c8630bda 0x3b240bb416f8822)) (q (w 0x79e0de8d58835f 0xeea0c0c1070301 0x41c49e41ef820e 0x7de083894083e7) (w 0x253a0fcc107116d 0x41c5434207820e 0x87e0838a8a841f 0x42111c1070ddd))) (q (q (w 0x41c0074011820e 0x2e083800a801f 0x2282117c1071769 0x41c5e2423d820e) (w 0x91608389f08487 0x1f0a123c1071731 0x41c670424d820e 0x98e0838c9484b3)) (q (w 0xa8a132c1071b1d 0x41c5494267820e 0x9ae0838ab884d3 0x1ac213fc10713dd) (w 0x41c4e04281820e 0xa260838d888507 0x3b2148c10717f9 0x41c75f40ed820e)))) (q (q (q (w 0x1a60838068852f 0x80214dc107090d 0x41c0724201820e 0xa8e0838a8c81cb) (w 0x73a153c1071a41 0x41c1cc41cf820e 0xaee0838468856b 0x1432165c1071b21)) (q (w 0x41c5bd42dd820e 0xbbe08384f285db 0x325a178c1070739 0x41c58f42f5820e) (w 0x36e08380da85f3 0xe6a0bec10702f9 0x41c07e42fb820e 0x34e08380d281fb))) (q (q (w 0x116a17fc1071921 0x41c1ba431b820e 0x349c3248c4e820f 0x202c19f83ab074e) (w 0x1e34080884a8663 0x1bdc0cc88208667 0x21604282b88333 0x208c00e808d0665)) (q (w 0x21413b82570cb2 0x2092042c6f70606 0x7143b78827182a 0x3ec0c8874f037a) (w 0x29440583a901e6 0x212c0cc80850662 0x196441140858666 0x1f62042c82d010a))))) (q (q (q (q (w 0x2e8433e4199915a 0x10dc30685d48573 0xeac1d383a50b3e 0x1a2441243318be6) (w 0x21441583310667 0x37d40054331905a 0xcd4178801d0146 0x9f400085e10476)) (q (w 0x21419888210606 0xac41718010866f 0xa340ec86ed055a 0x7f4101825d126a) (w 0x176c11c85a50baa 0xe941a6827d066e 0xc41483ab074e 0x20ac41685f30606))) (q (q (w 0xcc44108277010a 0xc19f83c68007 0x214415882d0be6 0x20b42f981990662) (w 0xeac1d280851056 0x20ac2f681768007 0x20b2042c003105e 0x21641280850d12)) (q (w 0x167c21b86070839 0x17b41d583a7074a 0x2084001882f1056 0xccc4164085810a) (w 0x21637b808502ef 0x20bc11b85eb1059 0xe042838d0006 0x21600182730fe5)))) (q (q (q (w 0x6661d483a50995 0x20ca0ecc0d30ae1 0x1fcc0cc84e50ca2 0x197441141998006) (w 0x209c00187f30332 0xc32d87f28333 0x17ec0bb82368407 0x1f641c782031056)) (q (w 0x20ac2f9882c82ef 0x31a44c286ec8407 0x5dc0e2810d159e 0x1fcc6f0838b1016) (w 0x132a0bbc1990006 0x208c0bb874f09d6 0xe9410182370cba 0x20cc00187f30752))) (q (q (w 0x194400187f30cb6 0x2142f080030fe6 0x15d407284888007 0x2abc09a81f3015e) (w 0x1a3c2b840858a7e 0x5de1bd8d14815f 0x6920ccc0bb1035 0x145c101ca470302)) (q (w 0x38624c80e084bb 0xb8e44981d5112d 0xc2958529165d 0xcce0d585b68663) (w 0x1f8a19bc1010d9d 0x664762433d837e 0xe2c25841998716 0x12442e1433f871a)))))))) (q (q (q (q (q (q (w 0x269c34288168683 0x45c08d893100b2 0x2c440c8899b01e6 0x1fc42b7865d0106) (w 0x37841c588ef071a 0x13744ab899a80b3 0x3240bf81870cba 0x16404f80991262)) (q (w 0x23bc1c687f10ade 0x9ca02ccde10716 0x196c40b80591652 0x1fc432e80830136) (w 0xcfc1c58811071a 0x19541c5881080b3 0xe2c314880e8133 0x20c04c86511bc2))) (q (q (w 0x1641c687f116aa 0xe2c3f882730716 0xe2c3f8865b071a 0x101c3ee4059871a) (w 0x182c4e6809b071e 0x1c0ae80050fc2 0x197402c838d1bc2 0x19443f7865b0fce)) (q (w 0x333204cc38f04e6 0x273434181410036 0x1f7c59484dd117a 0x194404c8b8d191a) (w 0xe346f0809b04e6 0xe3c3f3865d0fba 0x2d743f0401b8cb6 0x64c3f780ab000a)))) (q (q (q (w 0x45c0ad86510aba 0x10c400d8009001a 0x1641c78de10136 0x2ca4495401b8cb6) (w 0x9cc04d81c51672 0x24bc383865d1226 0x196c32880c5000a 0x27c02c86e3130a)) (q (w 0x148a04cc01b1bc2 0xd841ae828d05ba 0x6343408321059e 0x6c6f0809f0132) (w 0x266328827300b2 0x16414983610641 0x378404c81930036 0x1646f0809901e2))) (q (q (w 0x2ce46e140998036 0x26c75a824f190e 0x16400d86e30cb6 0x3784086811b01e6) (w 0x3c604c865104e6 0x321c3838b391651 0x1944078815d1302 0x26408d810d04e6)) (q (w 0x26c32d801b0dc6 0x53200dc0591bc2 0x378402c815d0862 0x3a1431940998136) (w 0x2f8c00d8317194a 0x26c1e081450682 0xa4c0ed82c281e3 0x6c35986af0506))))) (q (q (q (q (w 0x378402c8211013e 0x26407888610afa 0x13ac6c6409984e6 0x6c18b8a85071e) (w 0x2643ef82731652 0x21aa04cc38f0136 0x1dec06c81ab1982 0x46c32d875b10be)) (q (w 0x1640aa801b062e 0x196c38340f19bc2 0x378402c815b02ba 0x196c06c851c821b) (w 0x3784086811b01e2 0x26604c801b062e 0x15f404d83550525 0x196c1398851109e))) (q (q (w 0x244c423809f0422 0x5740ad80990fba 0x37846528059071e 0x188c6f040998036) (w 0x318c42340f18132 0xc4c11c88510136 0x6c04c8059194a 0x6c65288510afa)) (q (w 0x329432d884f04e6 0x318c04d410d8036 0x116430e81988237 0x26c39d8555089e) (w 0x15f408d414d821a 0x10ec04d414d829a 0x61c4a58198830f 0x1abc43087330afa)))) (q (q (q (w 0x26c08683c10d66 0x8cc0498071029a 0x1646f089f50022 0x21aa04dc01b0132) (w 0x314002809b01b2 0x2340f081170ca2 0x6c652838f050a 0x92407882391bc2)) (q (w 0x26e1398059049e 0x26400d89f500b1 0x6c02c809b0506 0x15f408d87de8137) (w 0xe3c13982390fd2 0x26c1c787e70136 0x16404c83130cb6 0x3c42d9409b8036))) (q (q (w 0x26c18a83111bc2 0x31604c80590036 0x1641c785d906cd 0x26c18882250132) (w 0xe342b580c50036 0x16606b801b9bc2 0x19c404cc01b046d 0x31633380988137)) (q (w 0xc2a06bc01b0c01 0x99466f40d98036 0xdb410940f18016 0x2e4c118813c821b) (w 0x46e06f84ff0396 0x2620a6c64d112d 0x3aac56341878002 0x66632d889c8327)))))) (q (q (q (q (q (w 0x7ea0edc6591139 0x7ec04c41e18c9a 0x8962a885be8423 0x5aa118c65910a5) (w 0x95c454428392d6 0xb7628782908587 0xc2e0e180950315 0xa7c19283771181)) (q (w 0x152c0b58569158e 0x1cf400c887b0f92 0x21bc46b801b0006 0x6540de81c50efe) (w 0x2014082830b12f6 0x32cc1f9431190a6 0x70c0de816b0156 0x6c0068009032a))) (q (q (w 0x25f4760823682d7 0xc440b5c8f102d6 0xa7a188c01b0032 0x714437855111ae) (w 0x6340ca81bd0627 0x414188896b15e6 0x27740ca83128623 0x4144b58af3031a)) (q (w 0x5ac00c43138622 0x206a0b5c01b0626 0x1dc65986c5025a 0x31c452a807100e6) (w 0x48c32c88891152 0x6443d87c90186 0x27e4001801b100a 0xc4c0b5830b0e7a)))) (q (q (q (w 0x64a039c1050622 0x49203bc86f11ae 0x194403b40c38922 0x34fc2ae81950cba) (w 0x2b1a039c0730c16 0x1dfc46b81b31d9a 0x168444e4077912e 0x9cc32d848d1152)) (q (w 0x21bc0e2801b10c6 0x15640a8865100ee 0x26203bc00900e6 0x21bc15a812d8f5a) (w 0x242ac8ec111ae 0x218a0b5c07302a2 0x227412b8231132a 0x242ac8ec1028a))) (q (q (w 0x136a118c16b00e6 0x13fc48b86a907e2 0x3b0411882368617 0x6c03980090ab2) (w 0xa92118c1c503e6 0x156440d814507e6 0x214c03981510012 0x64a03bc077100a)) (q (w 0x1314061886f0542 0x15644318d5700ee 0x5ac03981510012 0x2272039c23110de) (w 0x95c0fd407784ae 0x5ae19485aa8187 0x64e46b8e53158d 0x894118c1bf1c15))))) (w 0x156c3af88f10032 0x112c01b10a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1458299),(1,67),(2,1035928528602734689),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,164713615011443249617939263883297801052177),(11,67077793439806),(12,11677450286),(13,63),(14,16174653495),(15,100067303481398),(16,9150620989089882620001),(18,8486344547104082747565),(19,72846304045474638944657577),(22,9150517408498885935224),(23,117269494288329120636485649),(24,711635818246692894),(25,14765465781),(26,1116995523670302840),(28,65289410570967669760229511),(31,995381289220464673),(32,136905372663886),(34,136904633606246),(35,8486340043499823939638),(36,14362787926),(38,8264929562377642434593),(39,963884132261617799),(40,126458938499183),(43,8486466158589753491595),(44,8188125263),(45,74961887160650264221007992),(46,14362230870),(47,936862535705043083),(49,8187928623),(52,9187514495932623872204),(53,123707608981677),(55,32439351369757),(57,1080951332012187760),(58,30789547065375),(59,131955220693103),(60,72846267147482891965497520),(61,1121528809910419486),(62,1013409982253522998),(63,1013430876867109017),(64,85772108521505),(65,14362820694),(66,1013412731234263193),(67,12214255649),(68,549501280637542431),(69,4464621029226963460151),(70,69823362131476081516896302),(72,1117025214175772877),(76,999534),(77,15033286752),(86,842269348122902642),(87,1103512215934927056),(88,114910240563337),(89,34088887451680),(90,123709487775768),(91,720663362091008139),(93,1080966727188471920),(97,16107061359),(98,2039918),(104,118210050777247),(105,1040455223813472463),(107,942190),(108,30790016974870),(109,1013430876330262681),(110,837755299711877152),(112,64987621918987124745617555),(113,1013396788047192097),(114,132506251927705),(117,571996610354788217590484664431),(118,132505379938449),(119,995394484165582994),(120,6899906536868590977159),(122,8264798949741574537249),(124,10604478497),(126,9150670556178675261608),(127,136354877866095),(129,1085468127255675049),(131,64987289796530653948436616),(134,103907540066329),(136,1080950779638833182),(138,8188157999),(141,68010010214469245141696659),(145,1761394),(146,72542412068296291466829906),(147,1080977171944431678),(148,69520872417657841049870433),(149,1008908581581832225),(150,16107815034),(151,927827292595167325),(152,302093943761077187263051784224),(153,788217356501565579),(154,15100747921),(155,14362001441),(161,1116978477548396571),(163,1085491220019667089),(164,131953878491194),(165,8264852994036614610977),(166,131956898463856),(177,544750443661998666759114162314),(179,126458870489184),(180,7969930276536554029089),(181,30239724085265),(182,131956831281242),(183,932357286340444298),(187,842272646657949843),(188,131953610055734),(190,8855450568661574852753),(192,123709487816849),(194,7932942224892393373842),(195,1458286),(196,66524480462880),(201,8855139800492855271512),(203,1035907085977788447),(204,131955221258351),(206,842266599142613106),(210,86871620321313),(214,1085494517682487497),(215,13893034094),(216,7859263322892843270280),(219,7584178235),(228,65289410557456870878118033),(231,123708950913169),(234,67077793472574),(235,1008892084880891931),(236,1040455223477928143),(237,131955825426543),(238,1116994974383554617),(239,91819019944070),(240,16712073327),(241,98416089710726),(242,9150684056530854494322),(243,788217356501590155),(244,92918531571846),(245,95117554827398),(246,99515601338502),(247,14228750536),(249,123708950970521),(251,15101305032),(252,119311441690777),(253,16108011631),(255,9003029042994028437618),(256,132506252411040),(257,1013428124262793249),(258,126452091969575),(259,123709286916303),(260,1008908581313396769),(261,8892371099300633370793),(263,123709622509772),(264,16108011642),(265,32989040074777),(267,819754099772031030),(268,100059182383134),(269,8855279414832968810608),(270,120958292951208),(271,136904298930380),(272,9150404773970396446752),(273,123709622419609),(274,326706633271558262165197359891532779102240),(276,123155503128600),(279,1085491220020101280),(280,788217356501598353),(283,8188182590),(285,12550840443),(286,14832836817),(287,927827290380050463),(288,123707608785053),(289,136903761952921),(290,1121520016837714127),(291,14832697501),(293,67706561224883587581935666),(294,98968060395688),(296,8486466158038588162219),(297,95669055742090),(298,102266125508746),(299,1892466),(300,123709286916241),(301,8855274888140710928435),(302,118208104431649),(303,1080950781652107297),(304,117110606110834),(305,810744701695393960),(306,842273747646120104),(307,9187491980133442781341),(308,123705595469969),(309,6899893026069574566044),(310,123155772538913),(311,544755278406032920444406988938),(312,7181131823),(313,1499250),(314,132506252337312),(317,1085495068646301872),(318,8486434621845811880075),(319,98967590625448),(320,8892366595151921602767),(321,4868290860113148651656473886556192),(323,48060594305462168882036760),(324,1013431426757615773),(325,932332544376094865),(328,123709890822301),(331,4482848325663525781442146834940040),(332,117269494288334069109948482),(333,123709554942097),(334,614090803521236661190160408609),(335,53332488618016),(336,2039922),(337,995414828620832910),(339,1013428127618662560),(346,123708950962329),(347,123709554942109),(348,9150670557827942711495),(349,116562259992721),(350,4464503913093844484121),(351,1080987066475348001),(353,131953073209455),(354,5387097863744825597981),(355,68010010295535138147336225),(357,98967590600871),(358,1116992773749678110),(361,102816485367922),(363,1117027411990839411),(364,1098981675721973874),(365,62870636662092568835793031),(366,1013431426757140633),(367,819754100241612915),(368,34088887386144),(369,1117024657171480638),(370,1117024661197946937),(371,8486434619096563007647),(373,4501523527323087593514),(374,1085484071852146845),(375,1085495068377948360),(376,1085466478256726191),(377,64986551913254707258335368),(378,8302030243050049241230),(379,7969808679346279465096),(380,1013430876934668495),(381,132506252402848),(383,1013428677307007133),(384,62265509430783077012193306),(386,4501415426636164587551),(387,517946946456313882),(388,213862125977699),(389,4564074538514724863389201629085830),(396,8855256894083166822423),(397,8892344074404871397580),(398,9150125555743046950934),(406,936862532618076299),(407,131951999533086),(408,289712427268423716297037643828),(409,32439351353369),(410,842271545871089778),(411,1040431573171953687),(412,1859699),(413,8892344039765488967711),(414,5866771763054372855950),(419,8560329705973458714759),(420,103912103673888),(421,544988887064903712),(425,53332220182560),(427,752164363649351735),(428,549471593488007194),(433,15235178610),(444,594278925418180404388435787863),(456,34088618950688),(457,102816485359770),(458,544997681010171936),(459,252231818252902422),(464,66528238829624),(465,1085494515534741673),(470,8892118861434395500689),(479,56826413324833400894414988),(488,544983388365709337),(489,7600878272880251945002),(492,134702188298408),(493,1013393482733314071),(495,66527433523256),(496,927827290380279867),(500,10604208158),(501,66528238960696),(503,1117019165787865203),(505,1080966175620202557),(510,1040445325121503367),(513,32989308649504),(517,65288783368158364753363089),(519,72845455022299458778169369),(522,6899798441129268748321),(524,1085485721589465289),(525,132504910004400),(527,8486497687085747134664),(528,1117027412326383731),(534,436897547735531551),(535,129754922918058),(537,7896026149469886496799),(540,544988887400505376),(547,936862535235526801),(548,1085491219147604110),(555,932347389729431687),(558,391858252256043039),(561,166077735810094322447788948107276836995106),(567,995345550931353631),(571,102262031114298),(581,1761403),(582,63229301317694),(583,8188182587),(585,7637758287067730985106),(586,127558852591782),(587,436899747497443360),(590,932336941617201287),(591,118211728793746),(592,123157785567328),(593,517946396431851546),(595,86871083008033),(596,32438814482449),(598,72845455409661261185933454),(599,716158662482206859),(609,113812742430862),(611,8486213906426910621726),(612,8188125231),(614,48384350765078),(615,846779544618819698),(616,47834259308566),(617,1013430876330262673),(618,1080980472493310064),(620,102816283877533),(623,87421241901089),(624,1085491219147350155),(628,8486322015906839584791),(630,85772108693537),(635,1117025213840203891),(650,9150666027836680536179),(651,123155906756641),(653,5030592243527497689371073267327063),(655,123155772473377),(656,549489738181656602),(658,549489187821797402),(665,56523849896099208473297038),(675,7382720571),(676,8188182575),(678,9150620955552495968287),(679,8855446079355061403737),(681,968387730009702535),(683,927828394858102817),(684,8855279415932480438384),(686,824246703410593939),(688,9150404802557564420126),(689,436899197539835933),(690,8121000024),(691,15436726383),(701,1013426478417846350),(703,30789479948305),(704,1884387),(706,15906513073),(710,6899870506964811710496),(720,932341340871843987),(721,1035945575932190859),(723,842273197487636595),(726,8855504620655008465011),(730,7969961829224621981831),(731,32439351377949),(735,436896997979717657),(739,1013406134097363089),(740,554009278647033888),(741,69521536640073127620591777),(742,1117020816129196200),(743,1117024664621220008),(747,1040389794549145687),(751,6899902032168378056819),(752,1007731),(755,60479246942267),(756,1085491219214500000),(767,122105640351707897185026094),(768,7718420542),(769,1117015860944019485),(770,36876406899304394714972192),(772,968361891486376071),(775,6936818041062712983666),(791,113262180819002),(792,1085488469898657973),(797,1117015858930720855),(800,824246153520504977),(804,11677851755),(805,4464548965035184226333),(809,16107036762),(811,123155503652897),(815,554662123266328911722218397792),(817,119309226369078),(819,2039931),(820,123709018071197),(824,15033393248),(826,409872651033993247),(831,129756399468732),(841,62126165319697),(849,9187491972433707212945),(851,69521130766646066038259846),(852,534855084482648927517646463110),(854,5387097863744825597977),(862,67078330368062),(867,8486466158039661658246),(869,98414411309094),(874,123155504037921),(875,1080950782457413665),(876,72544035516906956923576379),(882,126454038650904),(885,977328953398583327),(888,3187015),(890,14942313105852063088706),(893,932341891634372743),(896,788217356300263559),(897,842269349062525062),(898,64683471917113263037997073),(899,1035908187906162790),(901,1080944184179867760),(902,6899798441129537486971),(903,680106771759169623),(904,7489927596308710514775),(905,702641815480746012),(907,936862535503962257),(908,15906463882),(910,80273610948714),(911,396364600662482975),(913,86871888756769),(916,102815075917981),(979,4243188036150737166358),(982,16107815023),(983,3948067152569081397327),(984,927821796849270862),(985,8264983604474263158880),(988,1085481323139809415),(992,6899793937529641377825),(995,932341891634348167),(1031,9150593984536695742522),(1102,131956832059503),(1108,131956831797359),(1112,9150621011629736509529),(1114,8264979067335235330075),(1123,66524144877606),(1127,837756400364691489),(1128,69521130730605173451858054),(1131,1080949679992873053),(1134,932333094467477639),(1135,1523835),(1140,1085491220020134095),(1141,13825335343),(1142,123155906691105),(1144,131955220668463),(1145,544965794837291033),(1147,1013406134097330321),(1155,1085491219751624864),(1156,1013428124329910414),(1160,932341340871843994),(1175,1008886590141939808),(1177,6862904954082770862138),(1185,968361341193633816),(1188,1013412731167154326),(1192,5866771760855215292522),(1194,1008919576832491553),(1197,7896026205551691227270),(1200,123155906379809),(1202,9150593984536427307062),(1204,1117015865104793657),(1205,932341340804694166),(1206,932333094467510411),(1207,932347937941610635),(1208,932341891634380959),(1212,788217906391629963),(1216,842260551895662682),(1226,4501523518525920698394),(1229,9150548933144977547322),(1231,134156526518476),(1233,119309226336310),(1234,131951999442974),(1236,1035941174596984862),(1238,113260301770782),(1247,126457662529583),(1253,16107552879),(1255,123152752181295),(1256,123156980162656),(1258,810742502202212376),(1259,1040445877024571527),(1262,968361341596418201),(1265,136351656902713),(1267,842270998531358858),(1270,65289669010057027776749704),(1276,131953073455153),(1279,123154966855713),(1281,455612715245090992391564951686),(1284,136346555850807),(1297,86871888314401),(1304,837765749099683982),(1312,113259899117592),(1313,517946396499173414),(1314,8188207151),(1315,86871888822305),(1320,792729753094414482),(1322,463901001410535438),(1325,517946396499173398),(1338,123155503726625),(1339,14564319433),(1340,936862535503962271),(1341,968361891486474387),(1354,720663362090942603),(1356,1085491219147604166),(1358,13825335386),(1359,123155906248737),(1361,720663361889640587),(1364,9150598488137598763160),(1375,927828394321231905),(1379,53332488683552),(1380,134156526256300),(1383,1013412731167121555),(1384,436896998114123801),(1390,132505110650929),(1391,72845455022300008533983257),(1394,134702725243050),(1397,4243161012903638130719),(1398,114363102093451),(1401,788217356233130129),(1407,9150670554527931424966),(1412,8892380109248801398926),(1425,123155906789409),(1427,123159127646304),(1429,130307229155533),(1432,1117024664621293736),(1434,126454441304094),(1435,4243161012352741466143),(1443,544969643799085081),(1445,7637740263871517638790),(1446,1117015867252736089),(1448,391843957598208031),(1453,114363102494918),(1458,896304297448423559),(1460,544757696257681158551681302668),(1461,123708816728209),(1467,8597218666330316988586),(1473,1049465171377447046),(1479,134155184070813),(1481,65289927079803932852248712),(1482,544983387359035423),(1483,12214820918),(1486,113261912383542),(1488,132506990485703),(1497,896279553872953431),(1505,134156593627341),(1518,932332544577454225),(1520,932333094467485841),(1529,98531217830747915955060808),(1536,102816485294234),(1537,968376734960574611),(1538,13825433678),(1539,481935743771074586),(1541,4501442453182267760666),(1543,1121528814205870288),(1544,927841586246377526),(1546,436899197137412125),(1547,1040428282691068039),(1548,6899875013319594303622),(1550,119311374639250),(1558,936862535235526815),(1560,113812742193290),(1562,932353986262196362),(1564,896316391606640786),(1565,968376734893449369),(1566,1040428282691272873),(1567,103366643761299),(1570,1013428127618302105),(1577,788217906391597191),(1581,98416425255046),(1588,788217906391621767),(1598,1116992772810154000),(1602,963870381855465495),(1604,963870386017198219),(1612,1080949679992332315),(1617,846779546095444138),(1620,810742502202261534),(1626,15435948079),(1629,101716571013289),(1630,87421443252359),(1631,8264857502583775559738),(1634,121510397894802),(1635,1117025214175502509),(1639,792729753027223687),(1641,846779545893945483),(1656,752189109372567687),(1657,1013431425616298014),(1658,837766299459616934),(1672,128104850071694),(1673,113812943519882),(1685,86871888846983),(1686,517963990832963606),(1689,72846488431799445792161824),(1697,136347495817295),(1698,96768768458791),(1701,69521130766659259036942470),(1704,1008919576698273825),(1705,515045623493308057539496787994),(1707,1080987066341130273),(1708,788217906391654539),(1714,4501523517975896342554),(1730,103366643605651),(1731,977344347165614102),(1742,62871780292669494613074056),(1746,4464630029828476837910),(1751,96768767647783),(1753,12483256435),(1755,10201554968),(1756,1035908187906162799),(1759,544992183452057647),(1760,136353267253359),(1765,4464630029828476887065),(1771,16107135088),(1774,131956428628064),(1775,66524144861216),(1777,1117005969499996217),(1780,1035914785915191329),(1783,702640713217318928),(1787,396364600662482969),(1792,932347937874485393),(1796,720663362091032723),(1799,7637789812264853913735),(1818,36573806509518714615291935),(1820,136351925100664),(1821,102265185591326),(1822,16644006008),(1823,15436046438),(1824,102266796204086),(1827,1080947480969617441),(1829,102264782938136),(1835,131953677680751),(1837,12281831471),(1838,126456320450662),(1840,8855401009271242760281),(1848,102264246067216),(1850,74961702814824861019668632),(1858,963853891262038105),(1860,120960306487484),(1867,1035951073422860384),(1868,126456320352314),(1869,126454307086364),(1870,15435948122),(1874,1080990369439408224),(1877,9150666047630171045977),(1878,1116994970424639603),(1888,131953878589552),(1892,1499259),(1895,123709554950301),(1896,1035914782559707169),(1899,557138306314228841378277933192),(1913,4243142982560129671199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x544431870f12d5 0xbc3788bf2854b 0x14a42df800308be 0xa9400c85fb092e) (w 0x12443af887b0e7a 0x89421888531cc2 0x1cc06181511c8e 0x2012017c01b10c6)) (q (w 0x1d7c017864115a2 0x30c429849100e6 0x361c17f402f90c6 0x5442ae831910c6) (w 0x89606181c100e6 0x1984554853f04dd 0x22740c680c7029a 0x5440e0800d044a))) (q (q (w 0x1cc429802f10de 0x171c5ee8126818f 0x544017886f018e 0x171c4e5402f8036) (w 0x33447b89ca818f 0xa2c0cc40c7818e 0x4941bc80f302b6 0x31c437854f0f4e)) (q (w 0x30c429849100e6 0x395a063c02f10c6 0x6c14141278176 0x45c09383f30332) (w 0x1cc3af873d0352 0x45e01780c70efe 0x6a4093c3290b6d 0x6a6402814d8e7a)))) (q (q (q (w 0x89600d816b0031 0x1a9c04682490a65 0x1eb44b580a5019e 0x6a440d822504ee) (w 0x340048117100a 0x1cf43bf80730ebe 0x45e061802f018e 0x395c32d80a50d8d)) (q (w 0x20140cc85250802 0x5142ac881b029a 0xbc3bf80c7022e 0x218c00488530922) (w 0x30c35580730ebe 0xba061c65d005f 0x25ac4fc40c783b6 0xe443bf8151037e))) (q (q (w 0x31c01781190666 0x30c4028329032a 0x30e00d80730ebe 0x34408bc6591151) (w 0x168408b4119805e 0x31c08c881b0186 0x65453d402f805e 0x31e01782368187)) (q (w 0x64a08bc3290665 0x218a08cc86f0a9e 0x31a0a6c01b0bce 0x64e00d88630d1a) (w 0x31e00d848b018d 0x391c56384d911ad 0x21bc0c9881b05aa 0x66603980c70a9e))))) (q (q (q (q (w 0x34b419a84d90231 0x214c2a781990632 0x218c0068009018e 0x31e0c9881b00e6) (w 0x1d7c1508b47112d 0x56c1b3836d00e6 0x180400d81931036 0xcd208cc01b005e)) (q (w 0x3400481190c02 0x6c0c9881b005e 0x1dfc039875f0356 0x64c40d80c70482) (w 0x55c08684ce805f 0x206a039c02f0f3e 0x1ce43180730a8e 0x5d40a6821b1035))) (q (q (w 0x88c29e8575084e 0x1d7c06f80091d9e 0xa546a2407380e6 0x6841948075072e) (w 0x1cc161875f07b6 0xbd2063c02f0f3e 0x31c06d82ff047a 0x36a063c07300ee)) (q (w 0x167400a40db85ba 0x225c42983d1057a 0x5941338289002b 0x46600d819f0862) (w 0x1194122820f0029 0x1d7c0cf81190aea 0x25c39e82ff01b6 0x1dc21882c3018e)))) (q (q (q (w 0x594017879f00e6 0x9cc40240158036 0x36c17f4015802a 0x55c086860e80e7) (w 0xca42bf80190012 0x20140e6873d0ebe 0x1e7c00a81cb04e6 0xbe2063c01b005e)) (q (w 0x1dc06dc3a109ba 0x225c34d82370c6a 0xdb4150853f04c2 0xca40638ec10426) (w 0x72c3af8273100a 0x6c017879f002a 0x1ce0e58072802b 0x1d7c039889d0bcd))) (q (q (w 0x196c32888971b96 0x1e7c32e8853002a 0x6c40d8863005e 0x2ec72b80d680ef) (w 0x1e7a03bc01500ee 0x1dc402802f0dd6 0x214c43180150922 0x72c04240bb89fe)) (q (w 0x54248846e818f 0x1e7c063881b10c6 0x2ec0e58573005e 0xebc1fb82a6818f) (w 0x4245c9811b0086 0x9a405d80c710a6 0x16b2021c0090396 0x14fc1c1869d1656)))))) (q (q (q (q (q (w 0x31e52d881a8177 0x2e3c27e81770841 0x31c0ab853f0176 0x10c1ed875f0652) (w 0x1e7c00a8077100a 0x78411b40bb805e 0x17846d288970036 0x5403b880507b6)) (q (w 0x1d7c431802f0f3e 0x5605d88530086 0x10d42e8859b0bfd 0x189c31a899e8087) (w 0x113405382770086 0x1bd4420846508e6 0xef41f284350ae2 0x14bc298840109ba))) (q (q (w 0x359469684d10a4e 0x340048491132a 0x8dc3bf886310f6 0x1e7c00a8c990bc2) (w 0x56001801b005e 0x178411b865903f5 0x6c00a804390a6 0x540808042802b)) (q (w 0x5600d802f0f3e 0x10e153853b0ae9 0xe8456382e90661 0x1c7c2168b5107c6) (w 0x201443d82e5034e 0xf9c1984077912e 0xe841ef8ac705d2 0xe42053c42d01b2)))) (q (q (q (w 0x6c17040bb8036 0x43600d830c818f 0xc3a059c01b0165 0x6c69941198036) (w 0x53600d848c8237 0x620b2c01b15bd 0x6c30240198036 0x66600d86bc8327)) (q (w 0x8820cfc01b0b19 0x6c00b41a98036 0xe0018298802f 0x4c20d5c01b081d) (w 0x6c02341318036 0x6fe00d81d4808f 0x2ca00dc01b05c5 0xd3404141cb86da))) (q (q (w 0x76e2ad865683ab 0x33120f0c4150f81 0x3ac2b3420f893e 0x84e068808c81d7) (w 0x86e476833b0e45 0x64110ccb50131 0x26940808178844b 0x9062f5877c846f)) (q (w 0x262122cdb30131 0x189406c426f8bde 0x15d2141c32b0742 0xa5405d428b85ea) (w 0xa9647580988533 0x1d7a153c9bf01ad 0x69c0d0886f04d2 0xaf63cf86d704be))))) (q (q (q (q (w 0xb0e18285d306b1 0x2d4416ec6590105 0x2d2a171c2c905c3 0x16845a542e999e2) (w 0x1e7a17ac96d11ba 0x69c3c542f9834e 0x18e03187b085ff 0x218a12dc25b1009)) (q (w 0x23ca182c8370bde 0x36bc1ac430d8592 0x91c318430f918e 0xaac4764247870a) (w 0x44c01b82f68557 0xc4e53d865e8623 0x300c65f8aa3125d 0x2da218ac609069a))) (q (q (w 0x48a144c4f50512 0x159c04c431781ae 0x4660fe81188633 0xe2190c5ed091d) (w 0xa9a01cc5030226 0x196404f80190142 0x48c08e81950322 0x2c1e789ec823b)) (q (w 0x2e033806503de 0x193c115865d0689 0xdc18881410182 0x23b2153c113032a) (w 0x4740ca82a70aee 0xa9e08e819502d2 0x5a608e819502d1 0x15e414881710071)))) (q (q (q (w 0x4ec074800a8073 0x23b401b83110282 0xa9c0b481130072 0x2c8a005c11d032a) (w 0x4740ca800b0aee 0xe6768886a8017 0x21a0b4c2ff1025 0x196432e803914aa)) (q (w 0x1c404782950032 0xdc03380b90182 0x13fc0fc8b2311da 0x974005811d032a) (w 0xa442b9400b823a 0x694476872309fe 0x2c1fb811d032a 0x23e0c08a4680e3))) (q (q (w 0x1c401b80c18a2e 0x4741014037823a 0xa4410785b480e3 0x4ec00480e90ae6) (w 0x65403884ff0226 0x3bc2b94171806e 0x13fc17b813b02e2 0x240ca80710226)) (q (w 0xa7400c4071806e 0x193c1a2822b199e 0x504188844f0cba 0x4ec07480ed0cb2) (w 0x145c01b81950226 0x47403888ed1646 0x8f434b40378016 0x145c01b81f9084a))))))) (q (q (q (q (q (q (w 0x3b608e800b00e2 0x48a077c8cf0941 0x141407682fd05ae 0x1c428b803709f2) (w 0x196401c40ed823a 0x8f40768e888227 0x145c01b800b03f2 0x137a005c11d00e2)) (q (w 0x17f42474037821e 0x4ac01b80951aa2 0x43c28f8af30032 0x43c0ed403784da) (w 0x3b6264801880e3 0x24cc00c85fb091d 0x62c19e8b4b0e0e 0x2c0ca84af0cb2))) (q (q (w 0x18a04ac071012a 0x76c57980190016 0x1c425780950186 0xdc0ca8313006e) (w 0x2c06180f480c7 0x1b540878195016e 0x13b201bc03700c6 0x6542bb806389fe)) (q (w 0x2c476b40718cd2 0x250c27f89dd1212 0x7b40f481b5016a 0x65453d800b0026) (w 0x12c14482b6812b 0x2540a98a9513ba 0xc2a025c071032a 0x35406484db0882)))) (q (q (q (w 0x24240c6805302c2 0x12c03184ed021e 0xdc005819500e2 0x19740f683448097) (w 0x6c424c813d0076 0x11fc12c86a9096a 0x654327800b08e6 0x13fc2bb810f09fe)) (q (w 0x6542bb4053832a 0x10e0ca804280c7 0x13d42bd826f09a9 0x120c23c847f0536) (w 0xde02580370086 0x3b3a021c135011e 0x69439184ff032a 0x532021c0370086))) (q (q (w 0x17e4089404b8bde 0xc5c01b804312aa 0xe400b82f880e3 0xc8443740178cb2) (w 0x11d432c8039002e 0x1c401b88ed02d2 0x6940398722802f 0xdc038801708e6)) (q (w 0x69462288ec802f 0x5c0314071832a 0x187468885cc80c7 0xaf400c82b3012e) (w 0x1c404c85ed0bf6 0xdc0318039002e 0x3674083814a811f 0x2c8c04783af007a))))) (q (q (q (q (w 0x1c4005819500c6 0xe201ec037002e 0xdc01e84ff01da 0x58c1c2801080c7) (w 0x2f4151803b0556 0x52c03180970172 0x19c005819500be 0x1c428184f903de)) (q (w 0xf427f8b23002e 0xdc03880c1006e 0x16401c4017802e 0x10c01b801712aa) (w 0x9bc4aa40178c9e 0xf61598018806f 0x5e2458659002d 0x10e073837b02e5))) (q (q (w 0xefc0a5815919a5 0x2c0ca806506fe 0x23b45918517002e 0xe0c1b4801680b3) (w 0x17e00b8b2302b2 0x2584031c5e10229 0x5c02f824f0032 0x8ac14b405f8246)) (q (w 0x5d4008803b05e6 0x55c08480df0086 0x2c0ca805f0296 0x23b45918517002e) (w 0xb44070404380b2 0x72401d81ef0022 0x41c0ab810901be 0x184033814b03f2)))) (q (q (q (w 0x2c8c47680590086 0x5c00581950a2e 0x97404280e28077 0xee01d8017032a) (w 0x10e63e81a30599 0x34400c88f1062d 0x275202cc0170076 0x7a40f581b51212)) (q (w 0x34400980ab03da 0x65400b803b1806 0x14c01d40138016 0x51c29f82c680a7) (w 0x5c01d801300a6 0x47c0c2401380b2 0x5740c7818d00aa 0x5c01d8c030026))) (q (q (w 0x1ab44a14013832a 0x4c4b789491c02 0x65400b803b1806 0x14c16240558016) (w 0x25bc02a82c70e26 0xec601800b0026 0x632009c195002e 0x147c087831503c2)) (q (w 0xec005819504da 0xc4a005c013002e 0x30ec11486d50372 0x5c01d80130016) (w 0x4144a8400b832a 0x54438e4013831a 0x1df465e801302a6 0x258453a89ff0366)))))) (q (q (q (q (q (w 0x2142009c1950ab6 0x383a00bc6590bae 0x196465a403b842a 0x6a456e83de80a7) (w 0xd4c22786610026 0x17840098193111e 0xab400c40558606 0x17e124801880b3)) (q (w 0x62030c565014d 0x38f404c4065833e 0x1c603b811080cf 0xf4203bce390131) (w 0xa0c266408f8782 0x29e45a8858812b 0xc72055c1010129 0x2d608080b1812a))) (q (q (w 0x53c44180030a41 0x18ec27284e30922 0x2d40ea400383aa 0x2e60988862816f) (w 0x200205ec15702ed 0x17b42a340c19822 0x30e2728eab111a 0x200a06fc1670131)) (q (w 0x13a408080e18be6 0xab401240e3966a 0x20142f68800804b 0x219c195806e81cf) (w 0x1dfa037c7f90eea 0xdcc2b040ed8482 0x4160e98a0281eb 0x41e40181bf1009)))) (q (q (q (w 0x1d52084c28f0031 0x288c0d0810f81ca 0x35c12b411182fe 0xcac00b80548227) (w 0x17d42188b27173a 0x5e089865b1a86 0x1d7208ec4770225 0x282418680dd01ca)) (q (w 0x17d42188dc1173a 0x5c32d811d0226 0x47615985e881bb 0x3740ca821b0906) (w 0x17f400c817f002e 0x2a7a00bc2570226 0x111206ec17f0222 0xd4c200844f1766))) (q (q (w 0xb8a088c4910cea 0x5c40687f51bc6 0x207c40780948227 0x25208fc0830202) (w 0x47c23881d909ba 0x1fc432c80830202 0x47e32d8113103e 0x202444982c90585)) (q (w 0x92a09dc491029e 0x259427282c90656 0x2bac08887fa827b 0x44609d817f027a) (w 0x76426e8aeb1345 0x1964041811108e2 0x178432d8113023e 0x13942b1411181ae))))) (q (q (q (q (w 0x44608882568227 0x18ec275810f00dd 0x204432c80b70106 0x44432d87f910ce) (w 0x39411f406f84ae 0x2de0bf855712aa 0x35944e884010e2d 0x65413a80a701ae)) (q (w 0x5fc10d847501ba 0x2c09b8017016e 0x95c03781a70bc2 0x2034025881a802f) (w 0x2034137881a80df 0xb9412d82e0814f 0x12c00b810f900a 0x47e15480ba8223))) (q (q (w 0x1fd409dc13105b9 0x196c0888841108a 0x151a088c0170bc2 0x44441c886f0bde) (w 0x29e2f08017014e 0x29c088c3050131 0x43a053c5e1002e 0x12c087c0170cb6)) (q (w 0x20c29f807e8097 0xc345a883e10ea2 0x1fd46f182c9060e 0x1bc0a7804b108a) (w 0x44405380170cb6 0x203a025c5e1002e 0x139416e406f8cb2 0x7740c9881280ff)))) (q (q (q (w 0xb2423140a780de 0x44419380ba8223 0xaa4063837106de 0xc2400140c78b2e) (w 0x20c2488aeb0c5a 0x202416488730bc2 0x35c2f585970cb2 0x178432d810f014e)) (q (w 0x19641a580828007 0x4464b48c7d08c2 0x47c395813b0e69 0x3a420541118222) (w 0x305407982bb0ed6 0x25942488d2d1aa6 0x25a433186590106 0x53c191832b13c6))) (q (q (w 0x2bac0c987fa81d3 0x3a432c8083027a 0x29c0018111012e 0x43c06b85f10032) (w 0x196c02585e102fe 0x216409d87f88007 0x5c001886710c6 0x31a001c65b0bc2)) (q (w 0x207c3e88883036e 0xf6c06c40a79012 0x29c3a0813513c6 0x29e40f88090592) (w 0x19641de8b370105 0x1cb423980970896 0x7741ca80190d26 0xc08780a70fe2)))))))) (q (q (q (q (q (q (q (w 0x31e2f0804b0cb6 0x36615484a90ed5 0x29c1958c7d00fa 0x1f406c872a814f) (w 0x29c32c80831de6 0x20c2488d5280fb 0x17c400c80970cb2 0x53c03e84730132)) (q (w 0x12c2f0810f018e 0x296a001c0030cb6 0x1fe41958659190a 0x196c001881110ce) (w 0x17840bf80368007 0x2afa01bc10f0006 0x2642f78557026a 0x1784087803702fe))) (q (q (w 0x25a477940378006 0x5fc0b4865b010e 0xc00581a7026e 0x97c0e7875e8097) (w 0x1cb40e7874c80fb 0x21c0218a5a814f 0x11cc04b8d528087 0x53c04480190086)) (q (w 0x21c080807d014e 0x5c0bf84910cb6 0x6840d181370bc2 0x12c01b80030016) (w 0x129c0e78754802f 0x68401b804b002e 0xe12b817f0006 0x225a00bc53f09a5)))) (q (q (q (w 0x69201bc8930bd6 0x10e0ca807309a6 0xc025c5e10631 0xc74c80d680e7) (w 0x219c07f854680fb 0x115c11240898006 0x1cc0018089000a 0x532039c07d0bc2)) (q (w 0x200a053c85902ce 0x29c0398047808e 0xa5418740738006 0x17840a7832b0176) (w 0x3a7465a80190592 0x1cc001808901ae 0x3fc04c407380fa 0x226070880080fb))) (q (q (w 0x62053c1fb01ad 0x3ab403e40c78252 0x3943ad407d8006 0x11c40b240d98ef6) (w 0x1442b388e909ba 0x23a404882230dca 0x2642b3805108e2 0x1ce03e80730006)) (q (w 0x84203ec1cd02f9 0x1ce2f0800300e6 0x237c04c40e18246 0x43e38c869c81d3) (w 0x2e52088c4570031 0xc74c411f8582 0xcac030412981d2 0x3a7404480e309ca))))) (q (q (q (q (w 0x5fc070808302ce 0xc03980e904e6 0x15c20885ca80c3 0x29dc04885750502) (w 0x1442b3847111d2 0x15e074800300c2 0x20c061813100e1 0x1aac0bf8ea50246)) (q (w 0xc073807301fe 0x36a030c12901d2 0x1b6434d82610c6a 0x18402880b306da) (w 0x22740b680e70656 0x4a407f827300ae 0x146001807301d2 0x2fc16d88d1088d))) (q (q (w 0x641598475012e 0x15e2fd8ea51d2e 0x227405b85f901b1 0x37a2030c1a10336) (w 0x1840bf8197039e 0x1d7c239811c80e3 0x86a039c195034a 0x97a041c17f039e)) (q (w 0x3bc04c40b3839e 0x23b402b805102fe 0xc0bf80390a2e 0x1440d3800b032a) (w 0x39c41348e4a8073 0x1cc07280b280af 0x1c42f685fb0032 0xe402b809900c2)))) (q (q (q (w 0x68c001817f01f2 0x193401cc0510342 0x15e7558d2c80a3 0x186324801313a1) (w 0x262009c01310d9 0x25c25640718112 0x1324400407388ea 0x25e6dc80988113)) (q (w 0x2942d082e91461 0x409640b39222 0x30e32c88b0817f 0x1c2a06cca790031) (w 0x2cd404c403b8076 0x30e0618b4c81b7 0x62051c0a30031 0x83400c40e1842a))) (q (q (w 0x27e04f801881c7 0x62073c28d0031 0x9dc12940ef8562 0x4a61498018823b) (w 0x6209dc24f0031 0x27400c40938126 0x2960528018813b 0x6209ec2850031)) (q (w 0x9dc4e54141855e 0x52e5188018828f 0x620a7cb090031 0x30f400c4151986a) (w 0x566634801882a7 0x620b1ccc70031 0x294400c416d9946 0x5ce65d801882e3)))))) (q (q (q (q (q (w 0x620bac2630031 0x30b400c417792d6 0x5fe688801882fb 0x620c0c8f70031) (w 0x25e400c41038206 0x62e60c8018830b 0x620c9c27713cd 0x2ddc00c4197982e)) (q (w 0x67e4b880188337 0x620d0c9110031 0x9c00c401f803e 0x68e1d18018804f) (w 0x620d4c3fd0031 0x1bec00c41b18e02 0x6d624980188367 0x620dbc2f10031))) (q (q (w 0xb9c00c41b98416 0x7261d68018837f 0x620e7c27d0031 0x1f1c00c41d39ab2) (w 0x76e2e3801883ab 0x6202dc05b0031 0xb400c4035806a 0x2b60568018805b)) (q (w 0x620eec7030031 0x3ac00c41e783ce 0x96012801881d7 0x620f4c60f0031) (w 0x84c00c40d181a2 0x4ce099801883d7 0x62026c04d0031 0x8c400c41ed99ea)))) (q (q (q (w 0x80e629801883f3 0x182105c2f50031 0x1cc00c406184ee 0x2ce059801880e7) (w 0x4da00cc03b0031 0x3cc08c403b8016 0x6f410541198296 0x6f6704851e826f)) (q (w 0x82e0ca8ecf01f1 0xa2a106c5dd0571 0x562107c471014a 0x2dac5234213838a) (w 0x82c288821f034a 0x1cb449981f88417 0x82409581bb02b2 0x10a095c1951026))) (q (q (w 0x1ca021c19504ce 0xca414c4073807a 0x70e0e181c88377 0x4ca05cc0b910cd) (w 0x2e442c41c99912 0x305409887828173 0x1a1c05c8491024a 0x128a05cc3030092)) (q (w 0x2e605c877703ae 0x76c64480cd02c1 0x49600584ed0302 0x50e43381431329) (w 0x3ec0c68203050d 0x5a20b0c1d301e6 0x45c3be412b8256 0x73400b41178eba))))) (q (q (q (q (w 0x5a66d98210802f 0x4c62f5813110d9 0x2e40c0c1370391 0x36cc098802f0032) (w 0xc4d280370292 0x5a43d686590092 0x34b4329402f8606 0x1243ae8e8501f6)) (q (w 0x72407640b98606 0x543af8019024e 0xbc15a80b90bd6 0xc01b8659134a) (w 0x5243d681690606 0xe0b4864d048a 0x65402681bd0da9 0x82c6ee40158126))) (q (q (w 0x664d28039034e 0x2940d081190321 0x1eb40a482c90032 0xe0018195048a) (w 0x355c723813705f1 0x1eb400985eb10de 0xc0a380988027 0x237c10840039b66)) (q (w 0xe00182570033 0x2ca009c0130131 0x5da017c1c103a6 0x2042026c0a50296) (w 0x19643b680490c96 0x4ac4098303026e 0x9540dd81088127 0x12407d80948173)))) (q (q (q (w 0x1bc049874d0cb2 0xc0c1228e990c5e 0x1be01c878b103e 0x6543a6899b02c9) (w 0x9d423882b50cb2 0x1bc1228e990c5e 0xc01c881f0f16 0x1874236824680df)) (q (w 0x7b40dc85a91952 0xe419c8003003a 0xa6401c89ad166a 0x1cc47680f50eca) (w 0xc0c1668245135a 0x24e03780030072 0x340998c390985 0x74181819f04aa))) (q (q (w 0x3a6c09b80a50006 0xcac05d85b7052a 0x24c03780ff0ace 0xd5c0f6400d848a) (w 0xcac0378003003a 0x50a04ac32b0532 0x36cc09b87830c06 0x2e40c0878281db)) (q (w 0x3b44f187630b6e 0x370405286590092 0x74181800d012a 0x914049806f0006) (w 0x79c0e1851e801b 0x52c01481df0242 0x540c8818f019a 0x24c00681950016))))))) (q (q (q (q (q (q (w 0x1d12006c0030606 0x46c2f1822302ca 0x2cd423881d909ba 0x340018245135a) (w 0xe43d18303059a 0x1e4c4d6814c8053 0xa4049c19504ea 0xa600680030072)) (q (w 0xcac01785b71d35 0x34b2017c0ff0ace 0x137454e804902c2 0x3940e082b705f6) (w 0x13746fb40b98606 0x7643b18049077a 0x11c415a865902fa 0x91401780951b82))) (q (q (w 0x3403780030606 0xfc117402f8052 0x2e409281350a12 0x65410780990402) (w 0x36cc0068029005e 0x1e8a006c0030606 0x95c59a40298332 0x3401c8e3b0052)) (q (w 0xc0c12881be8053 0xc0918257003a 0xbc2b380e8805f 0x36006802904ae) (w 0xe43ce8e3b0229 0x15240064029801a 0x346df8e5c805f 0x95a01fc0010582)))) (q (q (q (w 0x1dc017803f1b66 0x282402a8256805f 0x273c449807f1126 0x340178cb50bee) (w 0xad40e08116807f 0x17dc475881904ea 0xfc014800d005e 0x14143ae400d8006)) (q (w 0x296c5a880f70092 0x10474c82c90606 0x1142f982a10bf2 0x132014c003001a) (w 0x290c52d81fd01e6 0x32d400e802900f6 0x3415085671d32 0x119c607401d8006))) (q (q (w 0xca43ae82430bc6 0x17e42f98041003a 0x3400180450ace 0x1934006400381d2) (w 0xbbc5e140038006 0xf42f4400d875e 0x394391401d8906 0x1e8c06387948053)) (q (w 0xbe01c80030f12 0xe4001865b0f11 0x116001801e807f 0x65405985a30309) (w 0x352c618404d8016 0x64028878880df 0x196c001801f0006 0xe410c40198032))))) (q (q (q (q (w 0x11e0018046803f 0x11c001864d003d 0x100410685d4803f 0x14623884490896) (w 0xbac1a78665098d 0xa542ee84030176 0xef413d86170b3e 0x9540818aff01fa)) (q (w 0x1e2c23887a302c6 0x1e6c2be8051013a 0x3b24017879d166a 0x14601c8019003e) (w 0x113c04c835302cd 0x7c328805080ef 0x168c01080de80a3 0x19740888ec900de))) (q (q (w 0xc7c094407b814a 0x24420884e1065a 0x6403d84710892 0x194402880a5003e) (w 0x14600f8273003e 0x7e028865b003d 0x15d40d2850f19e5 0xbc238801d120e)) (q (w 0x7c0ca8019009a 0x7c043865b0072 0x7c04386510006 0xc04440198006) (w 0xc720401f8032 0x88400c401f803e 0x291a00fc01f1d92 0x6540f981a5002e)))) (q (q (q (w 0xbe08a879c802f 0xc3f882711005 0x6600f865b0032 0x26200fc44f0ae9) (w 0xe400c89a91c76 0xc0604039807e 0xe201fc6510032 0x193401c803f018a)) (q (w 0x642b340398072 0x35c01c80450cb6 0x17f432d87f48073 0xc06b8039137e) (w 0x11c13980038032 0x6400182568033 0xa00cc34d0007 0xb440014039859e))) (q (q (w 0x1161698002807f 0xa023c37d0005 0x574001404d866a 0x1ee1b0800280a3) (w 0xa03fc1550005 0x55c001408782b6 0x2561b280028113 0xa04ec3690005)) (q (w 0xe0c00140b386ce 0x3061b580028173 0xa02fc05f0005 0xb5400140c78276) (w 0x3961ad8002819b 0xa074c3810005 0x260400140ed86be 0x3d6567800281e7)))))) (q (q (q (q (q (w 0xa07bcae50005 0x30fc00140fb833a 0x6600c8cbe8213 0xa088c16d0005) (w 0x994001411785b2 0x46e6c280028233 0xa090c3930005 0x1f0400141258f66)) (q (w 0x4a60c58002824f 0xa032c0650005 0x9ac001412b8326 0x4de21780028267) (w 0xa09dc5df0005 0x169c00141438e1a 0x1ae03580028293 0xa0a5c23b0005))) (q (q (w 0x13c001414d839e 0x16e02d8002809f 0xa0aacc010005 0xb40014035806a) (w 0x55e3948002805b 0xa0adc1e10005 0x77400140ad815a 0x96012800282bb)) (q (w 0xa0b0c1e90005 0x7ac00140d181a2 0x5964b7800282c7 0xa046c08d0005) (w 0x2f40014085810a 0xe0788002817b 0x6ca078c65d009d 0x377c10b416981de)))) (q (q (q (w 0x59a0b6c0ef052a 0x9cc06b80ff000a 0x3b2404c416781e2 0x28c24e81d482fb) (w 0x38fc045805c8303 0x8446eb8b970916 0x7ec04d81fb00ce 0x38c165405d814e)) (q (w 0x3040f181b501d2 0x19e07d8155013a 0x22e04c85c9172d 0x38e03d81fb030d) (w 0x10ca074cddf0f11 0xfa424582c10656 0x3ee71e8001172e 0x29c150418b8132))) (q (q (w 0x3a7406b405d80ba 0x1d742f980c28323 0x18d434d84bf027e 0x3f4119823507d6) (w 0x1374278861d0b62 0x4fe14f8ac7089e 0x3a6c260812902f5 0x4fc293852d0d36)) (q (w 0x57420c811b03de 0x106c0c0841100da 0x62405d836d052a 0x1cc0a680990656) (w 0x15340c883ef004a 0xb4195806480db 0x17406d807100da 0x219c74e819880cb))))) (q (q (q (q (w 0x28c3dc82ec80db 0x1c605c80ad04c2 0x26407f81131d35 0x662036c07100da) (w 0x12403687a3166a 0x19602e80650246 0x1c402681690265 0x1362f080010296)) (q (w 0x19dc006807700d1 0x10c402084dd0ce6 0x1a403280de80d3 0x174012814d009a) (w 0x13602e807311da 0x38d471e405d8096 0xc645cb8c051c7e 0x662032c1230092))) (q (q (w 0x17403287a307d2 0x37a02ec04d0ace 0x159c062805d0ce2 0x14016404d809a) (w 0x1974037405d81e2 0x17400280c7006a 0x59c026400581e2 0x19440268ec90632)) (q (w 0x3441f74035809a 0x2d94037404d806a 0x344052814d02a2 0x36420f810e80bb) (w 0x1960528d1301a2 0x344c03285850cfd 0x344052806f0302 0x1bc015817701da)))) (q (q (q (w 0x6fc0a880d1014a 0x19601a802b829a 0xd240b040698632 0x1c146f7406d8362) (w 0x50c65e81590872 0x36dc036807f00a2 0x38f419583c107a2 0x1a45cb8c051c7e)) (q (w 0x19402680d10092 0x1942b3809b006a 0x5640ad8018809b 0x55c00a826d031e) (w 0x5601a804d032a 0x212400c851b02ed 0x3c4139800510b2 0x12c139400581a2))) (q (q (w 0x1600a8035000a 0x1944002866700d1 0x159c0c34005800a 0x660cd827a802b) (w 0x7da01ac0e50a29 0x13dc18d8b5b0792 0x141f780a708e2 0x482026c5e10632)) (q (w 0x3ec1084065808a 0x9ec2e2807880d3 0x408f8b9680ef 0x48c02480991c7a) (w 0x1e3c1f4803080f3 0x1dc2b380790f36 0x17c032827f01de 0x13400280690246))))))))) (q (q (q (q (q (q (w 0x1960a680668063 0x7ec04e836d0115 0x22a033c03100b6 0x94091836301d6) (w 0x2741b6806500ce 0xc402d81550182 0x89c0734031809a 0x38c018405b845a)) (q (w 0x45c0578ba080cb 0x34ac0af822307ba 0x9d4038809103a2 0x2bfc002812308e2) (w 0x3b4032807308e2 0x5340268031000a 0x35460e88e880cb 0x11407b81e503fe))) (q (q (w 0x9400c812302da 0x1604032802d00d2 0x660268031000a 0x6600c85670315) (w 0x65400e80290349 0x2e403e81a4803b 0x3e400e8195010a 0x3200cc019000a)) (q (w 0x3610f86770ce6 0x3402084310631 0x29c2f080050032 0xac006c0190542) (w 0x1b40478db68033 0x38fc6028b970656 0x34402480991c7a 0x642b3804d001a)))) (q (q (q (w 0xa600c8318804b 0x301c3d78527003d 0x3cc38e87b10e0e 0x12400281c502b2) (w 0x21c028814501a2 0x84c6db401f801a 0x30140a18b97011e 0x140148e3d1c7e)) (q (w 0x14400c80d10092 0x5200cc00d004a 0x6340c7809f18b6 0x65400681a1030a) (w 0x17400f40158032 0x3400c8195002a 0x7c0408028803f 0x3400c801500fe))) (q (q (w 0x343338028801b 0x7ec00ac17d001b 0x7e32e800c8033 0x1bc5c1813d0c39) (w 0x3407880c7003e 0x7e002847115fe 0x187402c81190181 0x3400f810301fa)) (q (w 0x32012c00508e2 0x6401280298ca2 0x942b38014804b 0x6400f8318802b) (w 0x25a00fc00d1d92 0x2540238011001e 0x40c764806b0006 0x340028019003e))))) (q (q (q (q (w 0x3340db81708007 0x7c00c80030072 0xe0148015001a 0x8dc329813100ad) (w 0x40c38179006e 0x400986590092 0x72c05940058006 0x61c0bc80370656)) (q (w 0x173a002c005002e 0x112c2d783f502fe 0x3607083d70146 0x2fc001800504ad) (w 0x7c45988494800b 0x3841eb80a313ae 0x3e001815d05be 0x14007803f0069))) (q (q (w 0x3e2f0812d00be 0x95a008c1390349 0x198a007c003001e 0x5e2009c4dd016a) (w 0xdb400ac0990312 0x1784007802d013a 0x5240aa824c8033 0x178400c812c803f)) (q (w 0x3c00f80048033 0x32c0678010804b 0x5cc02d82df0282 0x65401281f102a6) (w 0x3c00280030032 0x112a002c00304ae 0xf5c05185af029e 0x48413f400f81c2)))) (q (q (q (w 0x1419c80030372 0x3c0ae803f00be 0x1400181b904fe 0x9fa008c33900be) (w 0x17c0908659004e 0x966e080988033 0x1419c80110031 0x16f41a340198006)) (q (w 0xae21c87948053 0xaa018c3d30ff1 0x7dc0188025172a 0x5742ee80e10052) (w 0x87401f86990a4e 0x124013827f07b2 0x8e400280030cb2 0x442f0833900be))) (q (q (w 0x4600c80e50582 0x9c0ae80bd04fd 0x23b401e8073032e 0x44005801d1646) (w 0x14001805f0672 0x68c00f80c08023 0x95c0088003000a 0x4c475540058006)) (q (w 0x12408380990156 0x81c00981d88023 0x1240088ac90c8e 0x17c19780118cb2) (w 0x1403d800101da 0x1ec000801b0006 0x3b402f8515000a 0x1ec000812d000a)))))) (q (q (q (q (q (w 0x5c5914013800a 0x340ae80890033 0x4c09683390006 0x36002807b0002) (w 0x124429085270065 0x2c4061863b020a 0x124460540138202 0x1fe43b587fb0037)) (q (w 0x4e02485970026 0x104406981ad0c61 0x1e5200fc4f708e2 0x4c3c987650036) (w 0x3b40638145003e 0x9fc039807b0002 0x1244ad805f0372 0x57406480890cb2))) (q (q (w 0xc0068339001e 0x265431d400f800a 0xa2009c1010162 0x224123815d01c2) (w 0x4bc009401b8006 0x404c8b9d164e 0x2a40a740138092 0x149c09a85710b5e)) (q (w 0x290426e81fd077a 0x2c41cb845d0a42 0x40419584911b96 0x2645ce8dc1153a) (w 0x1ec00080c70026 0x6c69581450092 0x3c32c802704fe 0xce4006805f0006)))) (q (q (q (w 0x19640248301000a 0x1ec00081450006 0xc12b800f000a 0xb42f08014801b) (w 0xa54074400f86da 0x52428a81110022 0x34007802d0bc2 0x3e2f0812d0006)) (q (w 0x46088804702e9 0x4243098aed03c5 0x5b40238137012a 0x6a40d181490022) (w 0x3c002802d0006 0x377c6e04013801a 0x4414a8099173a 0x3400781a30292))) (q (q (w 0x3e00985e10006 0x5c00c81270249 0x3c00680030352 0x462f0812d000a) (w 0x5c2009c01d11d9 0x4c591803d0112 0x140078011003a 0x196c0018257001a)) (q (w 0x16001864d0006 0xc02f816304ad 0x524046400d800a 0xc002800d01a2) (w 0xc32d800304ae 0x162f082210007 0xcdc03a82790219 0x193406b85f71412))))) (q (q (q (q (w 0xc01780050006 0x18c401400d8bc2 0x4b2006c003001a 0x1934002400f8bc2) (w 0x17841528002800b 0x12c32d800c8023 0x562fe80d68027 0x396c00681af0025)) (q (w 0x2da006c00d0006 0x34001800f002a 0xc52282be801f 0x1c8a009c5e1001a) (w 0x6540218a470d46 0x3400b8012802b 0x18406b4013801e 0x2a6200bc00d0006))) (q (q (w 0x149c1f680dd0e22 0x542ba8e750bc2 0x11d400b8083120e 0xec00581950436) (w 0x2e0078013001a 0x24c00585e1065d 0x2e005800d002e 0x4ec16f81f50239)) (q (w 0x51c06b400d8256 0x316c095400f8006 0xf5c233816e8027 0x14c001401593ae) (w 0x139402a401781ae 0x200c3268a091126 0x5c0248cb5139e 0x5e00180d70bee)))) (q (q (q (w 0x194432d802110d5 0x5c00180d70bf6 0x154c027800c802f 0x2c00b80070012) (w 0x1c72003c0110006 0x26005808700a2 0x2405080151969 0x17dc008800700a2)) (q (w 0x3c005800301ae 0x260e38be0800f 0x200a006c1150e39 0x17dc3ae873b02d6) (w 0x44004800301ae 0x6aa004c00b000e 0x1d74428889308e2 0x194406b85f7028e))) (q (q (w 0xc00880090cba 0x5940064009800e 0x63408585e10022 0xc00480f5038a) (w 0x4a004c0070016 0x5940c6818f0046 0x2c00481950022 0x104422440098006)) (q (w 0x1c13a84f70306 0x44005800900a2 0x95c002c005001e 0x8143658b96800f) (w 0x32d404c80011c7a 0x1c00280030542 0x504e6 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h95 h96 h97 h109 h117 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4044,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,Z1852,Z2859⟩,⟨⟨Z314,Z4148,Z314,Z314⟩,(R Z1155 u151 151),Z2056,(R Z3123 u128 128)⟩,⟨Z531,Z1337,Z2257,Z3670⟩,⟨Z751,(R u126 Z1535 126),(R (R Z2537 u97 97) u117 117),Z3958⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),Z2912⟩,⟨Z344,(R u32 Z1196 32),Z2117,(R (R u126 Z3229 126) u128 128)⟩,⟨Z562,(R Z1388 u95 95),(R Z2299 u173 173),Z3895⟩,⟨(R u32 Z783 32),(R (R u32 Z1631 32) u160 160),(R (R Z2616 u59 59) u179 179),Z3978⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4110,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1038,Z1991,(R u126 Z2998 126)⟩,⟨Z405,Z1235,(R u98 Z2163 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z616,Z1440,(R u126 Z2374 126),Z3916⟩,⟨Z807,Z1763,Z2690,Z4005⟩⟩,⟨⟨⟨Z275,(R (R Z4128 u109 109) u117 117),Z275,Z275⟩,(R u82 Z1103 82),Z2031,Z3071⟩,⟨Z489,Z1287,Z2226,Z3500⟩,⟨(R Z669 u109 109),Z1490,(R Z2458 u176 176),Z3937⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R Z2779 u62 62),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,Z1872,(R Z2880 u184 184)⟩,⟨⟨Z329,Z4154,Z329,Z329⟩,Z1167,Z2060,(R u63 Z3138 63)⟩,⟨Z542,(R (R Z1363 u59 59) u155 155),Z2262,Z3756⟩,⟨(R Z771 u95 95),(R Z1547 u96 96),(R u34 (R u18 Z2557 18) 34),Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4087,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z2934 u59 59) u185 185)⟩,⟨Z348,(R u32 Z1202 32),(R u34 Z2126 34),(R u63 Z3236 63)⟩,⟨Z584,(R u32 Z1400 32),Z2330,Z3900⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),(R u123 Z2629 123),Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4115,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,(R (R Z2008 u111 111) u119 119),Z3015⟩,⟨(R u65 Z437 65),Z1248,Z2174,Z3324⟩,⟨Z622,(R Z1445 u96 96),(R u63 Z2388 63),Z3922⟩,⟨Z814,Z1777,Z2695,Z4009⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4134,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1113 82),Z2041,(R (R Z3092 u59 59) u188 188)⟩,⟨Z498,(R u18 Z1297 18),Z2231,Z3559⟩,⟨Z704,(R (R Z1497 u95 95) u125 125),Z2472,Z3943⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R Z2802 u117 117),(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4055 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R (R (R Z1903 u97 97) u109 109) u117 117),Z2898⟩,⟨⟨Z333,(R Z4159 u117 117),Z333,Z333⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R u126 Z3221 126)⟩,⟨Z546,Z1369,Z2268,Z3810⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 (R u32 Z1563 32) 63),(R u98 (R u82 Z2583 82) 98),Z3970⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,(R u82 Z1010 82),Z1958,(R u123 Z2953 123)⟩,⟨Z386,Z1215,(R u98 Z2148 98),(R u63 Z3244 63)⟩,⟨Z597,(R u32 Z1407 32),Z2338,Z3907⟩,⟨Z792,(R u98 Z1736 98),Z2647,Z3994⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4119 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1071 u117 117),Z2015,(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u65 Z447 65),Z1267,(R (R Z2196 u59 59) u171 171),Z3359⟩,⟨Z645,Z1454,(R u63 Z2396 63),Z3928⟩,⟨(R Z824 u96 96),Z1782,Z2712,Z4013⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,(R u82 Z1120 82),Z2045,(R u123 Z3099 123)⟩,⟨(R Z511 u66 66),(R u82 Z1319 82),Z2242,Z3633⟩,⟨Z715,(R u32 Z1502 32),(R (R Z2482 u111 111) u128 128),Z3949⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R u63 Z2815 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4060 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,Z965,(R u34 Z1912 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z340,Z4165,Z340,Z340⟩,(R u32 Z1187 32),Z2094,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z551,Z1381,Z2273,Z3848⟩,⟨Z779,(R (R u32 Z1627 32) u160 160),Z2604,Z3974⟩⟩,⟨⟨⟨Z176,Z4105,Z176,Z176⟩,Z1023,(R Z1982 u167 167),(R Z2990 u62 62)⟩,⟨Z401,(R Z1229 u96 96),(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨Z612,Z1428,Z2368,Z3912⟩,⟨(R u32 Z796 32),(R u98 Z1742 98),Z2673,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4124 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1076,Z2021,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z455,Z1280,(R u123 Z2216 123),Z3489⟩,⟨Z652,(R Z1473 u157 157),(R u63 Z2402 63),Z3933⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1794 u97 97),(R Z2724 u181 181),Z4020⟩⟩,⟨⟨⟨Z307,(R Z4144 u117 117),Z307,Z307⟩,Z1136,Z2052,(R u123 Z3106 123)⟩,⟨Z519,(R u82 Z1329 82),Z2253,Z3642⟩,⟨Z721,(R Z1525 u62 62),(R Z2487 u128 128),Z3954⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R u63 Z2823 63),(R Z4040 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4045 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,Z926,Z1854,Z2866⟩,⟨⟨Z317,Z4149,Z317,Z317⟩,Z1156,Z2057,(R u63 Z3135 63)⟩,⟨Z533,Z1341,Z2258,Z3690⟩,⟨Z752,(R u126 Z1536 126),(R Z2538 u97 97),Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u98 Z1942 98),Z2919⟩,⟨Z345,(R u32 Z1197 32),(R u34 Z2119 34),(R u63 Z3232 63)⟩,⟨Z564,Z1394,(R Z2300 u173 173),Z3896⟩,⟨(R u32 Z785 32),(R (R u32 Z1632 32) u160 160),(R (R Z2619 u59 59) u179 179),Z3979⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4111,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1043,Z1997,(R u126 Z3003 126)⟩,⟨Z406,Z1236,Z2166,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z617,(R Z1441 u96 96),(R u126 Z2375 126),Z3918⟩,⟨Z808,Z1765,Z2691,Z4006⟩⟩,⟨⟨⟨Z277,(R Z4129 u109 109),Z277,Z277⟩,(R u82 Z1107 82),Z2034,Z3085⟩,⟨Z491,Z1288,Z2228,Z3517⟩,⟨(R Z670 u109 109),(R Z1494 u95 95),(R Z2459 u176 176),Z3938⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R u126 Z2793 126),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,Z1875,(R Z2883 u184 184)⟩,⟨⟨Z330,Z4155,Z330,Z330⟩,(R Z1176 u95 95),Z2064,(R u63 Z3139 63)⟩,⟨Z543,(R (R Z1364 u59 59) u155 155),Z2265,Z3765⟩,⟨(R Z772 u111 111),(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2560 18) 34),Z3965⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),(R u98 Z1949 98),(R (R Z2935 u59 59) u185 185)⟩,⟨Z349,Z1211,(R u34 Z2128 34),(R u63 Z3238 63)⟩,⟨(R Z588 u140 140),(R u32 Z1401 32),Z2331,Z3901⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1669 1) 34),Z2630,Z3984⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1052,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127)⟩,⟨(R u65 Z440 65),Z1254,(R (R Z2191 u59 59) u171 171),Z3325⟩,⟨Z628,(R Z1446 u96 96),(R u63 Z2390 63),Z3923⟩,⟨Z816,Z1778,Z2696,Z4010⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4135,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1114 82),Z2042,(R (R Z3093 u59 59) u188 188)⟩,⟨(R Z506 u66 66),(R u18 Z1303 18),Z2233,Z3602⟩,⟨Z705,(R (R Z1499 u95 95) u125 125),Z2474,Z3944⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R u63 Z2808 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4056,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,Z1905,Z2901⟩,⟨⟨Z334,(R Z4160 u117 117),Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),Z2077,(R u126 Z3222 126)⟩,⟨Z547,(R u123 Z1371 123),Z2269,Z3823⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1566 63),(R u98 (R u82 Z2586 82) 98),(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,(R u82 Z1011 82),Z1964,(R Z2963 u125 125)⟩,⟨Z387,Z1218,(R u98 Z2151 98),(R u63 Z3245 63)⟩,⟨Z598,(R u32 Z1413 32),Z2342,(R Z3908 u109 109)⟩,⟨(R u32 Z793 32),(R u98 Z1737 98),Z2652,Z3995⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1072 u117 117),Z2016,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u65 Z449 65),Z1268,(R u123 Z2204 123),Z3412⟩,⟨Z646,(R Z1469 u157 157),(R u63 Z2398 63),Z3929⟩,⟨(R Z827 u96 96),Z1789,Z2716,Z4014⟩⟩,⟨⟨⟨Z303,Z4139,Z303,Z303⟩,(R u82 Z1121 82),Z2046,(R u123 Z3100 123)⟩,⟨Z512,(R u82 Z1323 82),Z2247,Z3637⟩,⟨Z718,(R u32 Z1503 32),(R (R Z2484 u111 111) u128 128),Z3950⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R u63 Z2817 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4061,(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128)⟩,⟨Z341,(R u32 Z1190 32),(R (R Z2111 u97 97) u109 109),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z555,(R u123 Z1382 123),Z2274,Z3849⟩,⟨(R u32 Z780 32),(R (R u32 Z1628 32) u160 160),Z2606,Z3975⟩⟩,⟨⟨⟨Z184,Z4107,Z184,Z184⟩,Z1025,(R Z1983 u167 167),(R Z2991 u62 62)⟩,⟨Z402,(R Z1232 u96 96),(R u98 Z2158 98),(R u63 Z3270 63)⟩,⟨Z613,Z1429,(R u126 Z2369 126),(R Z3913 u117 117)⟩,⟨(R u32 Z797 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z3999⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4125 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1077 18),Z2025,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z459,Z1282,(R Z2218 u111 111),Z3493⟩,⟨Z656,Z1478,Z2435,Z3934⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1795 u97 97),(R Z2726 u181 181),Z4022⟩⟩,⟨⟨⟨Z308,Z4145,Z308,Z308⟩,(R Z1151 u151 151),Z2053,Z3111⟩,⟨Z522,(R u82 Z1331 82),Z2254,Z3644⟩,⟨Z722,Z1532,Z2488,Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),(R u63 Z2824 63),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,Z1866,Z2869⟩,⟨⟨Z320,Z4150,Z320,Z320⟩,Z1158,Z2058,(R u63 Z3136 63)⟩,⟨Z539,Z1343,Z2259,Z3697⟩,⟨Z755,(R u126 Z1545 126),(R (R Z2539 u97 97) u117 117),Z3962⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4083 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R u98 Z1943 98),Z2922⟩,⟨Z346,(R u32 Z1199 32),(R u34 Z2122 34),(R u63 Z3234 63)⟩,⟨Z565,(R u32 Z1395 32),(R Z2302 u173 173),Z3897⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u59 59) u179 179),Z3981⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4112,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1044,(R (R Z2005 u111 111) u119 119),(R u126 Z3004 126)⟩,⟨(R u1 Z426 1),Z1239,Z2170,Z3317⟩,⟨Z618,(R Z1442 u96 96),(R Z2377 u109 109),Z3919⟩,⟨Z810,Z1768,Z2692,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z287,(R Z4130 u109 109),Z287,Z287⟩,(R u82 Z1108 82),Z2039,Z3086⟩,⟨Z495,(R u18 Z1293 18),Z2229,Z3524⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R Z2460 u176 176),Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1801 34),(R u126 Z2794 126),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4053,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,Z1882,(R Z2884 u184 184)⟩,⟨⟨Z331,Z4156,Z331,Z331⟩,(R (R Z1177 u95 95) u119 119),Z2065,(R u63 Z3140 63)⟩,⟨Z544,(R (R Z1366 u59 59) u155 155),Z2266,Z3794⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2561 18) 34),Z3967⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4093 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R u98 Z1950 98),(R (R Z2938 u59 59) u185 185)⟩,⟨(R Z376 u136 136),Z1212,(R u34 Z2131 34),(R u63 Z3239 63)⟩,⟨(R Z590 u140 140),Z1404,Z2333,Z3902⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R u123 Z2640 123),Z3986⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4117,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1057,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u65 Z443 65),Z1260,(R (R Z2193 u59 59) u171 171),Z3327⟩,⟨Z633,Z1447,(R u63 Z2392 63),Z3924⟩,⟨Z818,Z1779,Z2697,Z4011⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4136 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),Z2043,(R (R Z3094 u59 59) u188 188)⟩,⟨(R Z509 u66 66),(R u18 Z1306 18),Z2235,Z3613⟩,⟨Z707,Z1500,Z2476,Z3945⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),(R u63 Z2811 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,Z962,(R u34 Z1906 34),Z2904⟩,⟨⟨Z335,Z4162,Z335,Z335⟩,Z1182,Z2083,(R u126 Z3223 126)⟩,⟨Z548,Z1375,Z2270,Z3824⟩,⟨Z777,(R u63 Z1571 63),(R u98 (R u82 Z2587 82) 98),Z3972⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4103,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1012 82),Z1970,Z2965⟩,⟨Z399,Z1224,(R u98 Z2152 98),(R u63 Z3246 63)⟩,⟨Z608,Z1423,Z2344,Z3909⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),Z2656,Z3996⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1074 u117 117),Z2019,(R u127 (R u123 Z3056 123) 127)⟩,⟨(R u65 Z450 65),Z1273,Z2205,Z3422⟩,⟨Z647,(R Z1470 u157 157),(R u63 Z2399 63),(R Z3930 u109 109)⟩,⟨(R Z829 u96 96),Z1790,(R Z2721 u181 181),Z4017⟩⟩,⟨⟨⟨Z304,Z4142,Z304,Z304⟩,Z1126,Z2047,(R u123 Z3101 123)⟩,⟨Z516,(R u82 Z1325 82),Z2250,Z3639⟩,⟨Z719,(R u32 Z1512 32),(R (R Z2485 u111 111) u128 128),(R Z3951 u109 109)⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R u63 Z2820 63),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z342,(R u32 Z1191 32),(R (R Z2112 u97 97) u109 109),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z556,(R u123 Z1383 123),(R Z2297 u173 173),Z3866⟩,⟨Z781,(R (R u32 Z1629 32) u160 160),Z2613,(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,Z1027,(R Z1984 u167 167),(R u126 Z2992 126)⟩,⟨Z403,(R Z1233 u96 96),(R u98 Z2160 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z614,Z1430,Z2370,Z3914⟩,⟨Z804,Z1746,Z2679,Z4000⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4126 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2026,(R u127 (R u123 Z3063 123) 127)⟩,⟨(R Z484 u2 2),Z1283,Z2223,Z3495⟩,⟨Z658,Z1479,Z2448,(R Z3935 u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),Z2753,Z4023⟩⟩,⟨⟨⟨Z309,Z4146,Z309,Z309⟩,(R Z1153 u151 151),Z2054,Z3112⟩,⟨Z525,(R u82 Z1332 82),Z2255,Z3649⟩,⟨Z723,(R u126 Z1533 126),Z2499,(R Z3956 u117 117)⟩,⟨Z917,(R u98 Z1841 98),(R u63 Z2826 63),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,Z1867,Z2871⟩,⟨⟨Z328,(R Z4153 u117 117),Z328,Z328⟩,Z1161,Z2059,(R u63 Z3137 63)⟩,⟨Z541,(R Z1362 u155 155),Z2261,Z3730⟩,⟨Z761,(R u126 Z1546 126),(R u34 (R u18 Z2551 18) 34),Z3963⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R u98 Z1944 98),(R (R Z2933 u59 59) u185 185)⟩,⟨Z347,(R u32 Z1200 32),(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨Z572,(R u32 Z1399 32),Z2329,Z3899⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1666 1) 34),(R u123 Z2628 123),Z3982⟩⟩,⟨⟨⟨Z194,(R Z4114 u109 109),Z194,Z194⟩,Z1046,(R Z2006 u111 111),(R u126 Z3010 126)⟩,⟨(R u65 Z434 65),Z1247,Z2172,Z3318⟩,⟨Z621,(R Z1443 u96 96),(R u63 Z2385 63),Z3921⟩,⟨Z812,Z1769,Z2693,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z288,(R Z4131 u109 109),Z288,Z288⟩,(R u82 Z1109 82),Z2040,Z3091⟩,⟨Z497,(R u18 Z1296 18),Z2230,Z3553⟩,⟨Z702,(R (R Z1496 u95 95) u125 125),(R Z2461 u176 176),Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R u126 Z2799 126),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R (R (R Z1899 u97 97) u109 109) u117 117),Z2897⟩,⟨⟨Z332,(R Z4158 u117 117),Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),Z2070,(R u126 Z3220 126)⟩,⟨Z545,(R (R Z1367 u59 59) u155 155),Z2267,Z3799⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2577 82) 98),Z3969⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,(R u82 Z1009 82),Z1955,(R u123 Z2942 123)⟩,⟨Z383,Z1214,(R u98 Z2145 98),(R u63 Z3240 63)⟩,⟨Z595,(R u32 Z1406 32),Z2336,Z3906⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),(R Z2643 u119 119),Z3991⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,Z2011,(R u127 (R u123 Z3050 123) 127)⟩,⟨(R u65 Z446 65),Z1262,(R (R Z2195 u59 59) u171 171),Z3328⟩,⟨Z634,Z1452,(R u63 Z2394 63),Z3926⟩,⟨Z821,Z1781,Z2699,Z4012⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4137,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1119 82),Z2044,(R (R Z3096 u59 59) u188 188)⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),Z2240,Z3632⟩,⟨Z713,(R u32 Z1501 32),Z2479,Z3947⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R u63 Z2814 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,Z964,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z336,Z4163,Z336,Z336⟩,(R u32 Z1184 32),Z2089,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z550,(R u123 Z1376 123),Z2272,Z3847⟩,⟨Z778,(R u63 Z1572 63),Z2594,Z3973⟩⟩,⟨⟨⟨Z172,(R Z4104 u109 109),Z172,Z172⟩,Z1021,(R Z1979 u167 167),Z2969⟩,⟨Z400,Z1227,(R u98 Z2154 98),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z610,Z1424,(R u126 Z2367 126),Z3911⟩,⟨Z795,(R u98 Z1740 98),Z2670,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1075 u117 117),Z2020,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u65 Z452 65),Z1274,(R u123 Z2206 123),Z3488⟩,⟨Z650,(R Z1471 u157 157),(R u63 Z2401 63),Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,(R Z2722 u181 181),Z4018⟩⟩,⟨⟨⟨Z306,(R Z4143 u117 117),Z306,Z306⟩,Z1129,Z2051,(R u123 Z3105 123)⟩,⟨Z518,(R u82 Z1328 82),Z2252,Z3641⟩,⟨Z720,(R u32 Z1514 32),(R (R Z2486 u111 111) u128 128),Z3952⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),(R u63 Z2821 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),(R u98 Z1936 98),(R Z2911 u128 128)⟩,⟨Z343,Z1192,(R (R Z2115 u97 97) u109 109),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z557,(R u123 Z1387 123),(R Z2298 u173 173),Z3868⟩,⟨Z782,(R (R u32 Z1630 32) u160 160),(R (R Z2615 u59 59) u179 179),Z3977⟩⟩,⟨⟨⟨Z187,(R Z4109 u117 117),Z187,Z187⟩,Z1032,Z1988,(R u126 Z2997 126)⟩,⟨Z404,(R Z1234 u96 96),(R u98 Z2161 98),(R u63 Z3272 63)⟩,⟨Z615,Z1436,(R u126 Z2371 126),Z3915⟩,⟨Z805,Z1754,Z2680,Z4004⟩⟩,⟨⟨⟨Z244,(R Z4127 u109 109),Z244,Z244⟩,(R u18 Z1087 18),Z2029,(R u123 Z3068 123)⟩,⟨Z486,Z1285,Z2224,Z3496⟩,⟨(R Z666 u109 109),Z1481,(R Z2456 u176 176),Z3936⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1798 u97 97),Z2763,(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z310,Z4147,Z310,Z310⟩,(R Z1154 u151 151),Z2055,Z3113⟩,⟨Z530,(R u82 Z1334 82),Z2256,Z3651⟩,⟨Z724,Z1534,Z2511,Z3957⟩,⟨Z922,Z1850,Z2829,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
