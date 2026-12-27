import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2576214 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105565330604086) (lf 286739) (lf 286739)) (lf 1368227) (lf 13490512009) (lf 134156727894226)) (node (node (lf 25840603750407) (lf 133055940280416) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 14430134419) (lf 3260709)) (node (lf 100615985504407) (lf 8929043885775664726162) (lf 136904298930329) (lf 3309929)) (node (lf 14832345237) (lf 3959840795) (lf 1612345848116297798) (lf 102265050841116))) (node (node (node (lf 2617368583) (lf 123157785346106) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 7315628109) (lf 1693419988130136120)) (node (node (lf 44533509398543) (lf 136354877866086) (lf 44533509398543) (lf 44533509398543)) (lf 131403384971407) (lf 14832836821) (lf 3359031)) (node (lf 7896026205551489900678) (lf 1482901) (lf 120960373571738) (lf 3187075)) (node (lf 18144022470681) (lf 105565197271196) (lf 66528037642343) (lf 102265185058846))) (node (node (node (lf 110511187435657) (lf 133053792796736) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 183623408467982) (lf 8389566557)) (node (lf 5570256915) (lf 62125695639569) (lf 122609976631447) (lf 3227973)) (node (lf 17044376608787) (lf 1515577) (lf 1008927826794610844) (lf 13087408144)) (node (lf 35736342700049) (lf 1859779) (lf 7315742763) (lf 12483584058))) (node (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 132505178579089) (lf 3547567)) (node (lf 954862087250813074) (lf 132504104607913) (lf 66526963769369) (lf 3490135)) (node (lf 10671579275) (lf 106115288719513) (lf 1013431976714764496) (lf 105563317338136)) (node (lf 123705863938201) (lf 127007083520135) (lf 1657386792527921200) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 15638143177) (lf 2007157)) (node (node (lf 96216999387275) (lf 1876074) (lf 96216999387275) (lf 96216999387275)) (lf 1941677) (lf 5973385299) (lf 3309863)) (node (lf 118209782161559) (lf 3557187605) (lf 9150562459341049888920) (lf 3482023)) (node (lf 1288047087694594070) (lf 12550758555) (lf 128108608643271) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 12483117114) (lf 11208302727) (lf 11208302727)) (lf 88859811120682653817520134) (lf 13758980237) (lf 136905574121688)) (node (node (lf 97316510998665) (lf 16643981418) (lf 97316510998665) (lf 97316510998665)) (lf 1071953480082833550) (lf 14832803989) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 1396146674501828646) (lf 53332555767837) (lf 3416479)) (node (lf 18144022437905) (lf 175926222913568) (lf 136905372803303) (lf 123155906297886))) (node (node (node (lf 900812294652559497) (lf 14362894422) (lf 900812294652559497) (lf 900812294652559497)) (lf 2751782921) (lf 6510223433) (lf 1949918)) (node (lf 12013707411) (lf 97318524526737) (lf 999917878962077846) (lf 3211591)) (node (lf 87421711769747) (lf 35737953558569) (lf 1827031) (lf 15369109520)) (node (lf 88521357631641) (lf 1745091) (lf 110016382146554406048989228) (lf 1597603))) (node (node (node (lf 7453250302387237781643) (lf 14362124374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827831894059) (lf 132506252353681) (lf 3522841)) (node (lf 30238650343447) (lf 8855301943827497320616) (lf 119311441764505) (lf 3293533)) (node (lf 6862900449933387776138) (lf 136901614297241) (lf 1859683) (lf 15369175064)) (node (lf 106113677861009) (lf 1035937878814244998) (lf 1085498367919587536) (lf 1015843)))) (node (node (node (node (lf 1597579) (lf 12214681654) (lf 1597579) (lf 1597579)) (lf 1417385) (lf 7181262859) (lf 112434676543674628493180980)) (node (node (lf 96217938911371) (lf 16242221170) (lf 96217938911371) (lf 96217938911371)) (lf 1360113478899417102) (lf 5973385237) (lf 3440943)) (node (lf 100615985488007) (lf 7852171285) (lf 14967087259) (lf 3309941)) (node (lf 122606352326807) (lf 12953542829) (lf 131407143526567) (lf 10469851164))) (node (node (node (lf 11208417415) (lf 12483264570) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 15906611405) (lf 136904768684216)) (node (node (lf 7674638247921714299016) (lf 16107143280) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 1540279456911474758) (lf 3408193)) (node (lf 101715094446217) (lf 101717107957927) (lf 12839492372788570325020) (lf 86871082516496)) (node (lf 53328528793617) (lf 12953460897) (lf 136904835915945) (lf 131951999451166))) (node (node (node (lf 5033287691) (lf 1876163) (lf 5033287691) (lf 5033287691)) (lf 11879653543) (lf 7583965201) (lf 3260675)) (node (lf 12013756563) (lf 132503030849705) (lf 48934106603545) (lf 3490127)) (node (lf 102814874558611) (lf 66524279136281) (lf 53332555800657) (lf 133050571571216)) (node (lf 88521357598865) (lf 1745101) (lf 16175194343) (lf 1876003))) (node (node (node (lf 918828891648401546) (lf 131955757547606) (lf 918828891648401546) (lf 918828891648401546)) (lf 837765199746654370) (lf 1080987069898653840) (lf 3359007)) (node (lf 47830836371475) (lf 102816619602099) (lf 136903762043081) (lf 3473761)) (node (lf 10478164982626875817996) (lf 106115288604825) (lf 893029) (lf 133051108442136)) (node (lf 7084274890716363292816) (lf 4899528713) (lf 1085498367650955440) (lf 117659421818926)))) (node (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 1876141) (lf 6241755211) (lf 1103514964915290292)) (node (node (lf 783713206245908618) (lf 1876092) (lf 783713206245908618) (lf 783713206245908618)) (lf 131403519221931) (lf 14564368595) (lf 3211569)) (node (lf 6715326495144419672198) (lf 16443154611) (lf 14966939803) (lf 3424633)) (node (lf 999887088878043278) (lf 12953493661) (lf 1044962122311188646) (lf 10469998620))) (node (node (node (lf 84122371432583) (lf 15369502784) (lf 84122371432583) (lf 84122371432583)) (lf 127005875364007) (lf 5436399631) (lf 1024059)) (node (lf 1812111379) (lf 35737416605713) (lf 122610110882003) (lf 3522881)) (node (lf 7969822186296669536392) (lf 101167352135846) (lf 14832803997) (lf 100065222246416)) (node (lf 53328528777241) (lf 680003) (lf 136904835670185) (lf 11678277678))) (node (node (node (lf 9597722763) (lf 16107724912) (lf 9597722763) (lf 9597722763)) (lf 12416589993) (lf 53331750363153) (lf 3350935)) (node (lf 46731190542357) (lf 106114751766673) (lf 48934106505241) (lf 3342675)) (node (lf 12550643867) (lf 106115288719541) (lf 123710025179297) (lf 86871619387416)) (node (lf 123705863954577) (lf 5839069255) (lf 1974385) (lf 15436374118))) (node (node (node (lf 2080514063) (lf 15369764960) (lf 2080514063) (lf 2080514063)) (lf 7315234859) (lf 133605092925651) (lf 3490079)) (node (lf 87421443301523) (lf 133603213631667) (lf 123709622493337) (lf 3424615)) (node (lf 121506572230805) (lf 7084382990303170461848) (lf 1941733) (lf 10469269532)) (node (lf 319523) (lf 7047028745) (lf 7852679219) (lf 131953073193006))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400995) (lf 14564335817) (lf 134156727894194)) (node (node (lf 2080497671) (lf 136354475212896) (lf 2080497671) (lf 2080497671)) (lf 1450157) (lf 133605092909203) (lf 3309861)) (node (lf 118208171548823) (lf 8929061900174174208146) (lf 136903761928345) (lf 3309933)) (node (lf 8117288054694580748428) (lf 3959775259) (lf 1612345848116068390) (lf 105563585773596))) (node (node (node (lf 4764852231) (lf 12483076154) (lf 4764852231) (lf 4764852231)) (lf 30239724199943) (lf 14027432139) (lf 1693419987324829752)) (node (node (lf 114908697059469) (lf 15436054630) (lf 114908697059469) (lf 114908697059469)) (lf 792729753094504590) (lf 16443449557) (lf 3424567)) (node (lf 7896026205551422750854) (lf 2007221) (lf 122059885199514) (lf 3219847)) (node (lf 18144022470673) (lf 1581121) (lf 66528037642313) (lf 105563719991326))) (node (node (node (lf 110512261177481) (lf 136352327729216) (lf 110512261177481) (lf 110512261177481)) (lf 8486322021408760414342) (lf 1712209) (lf 8389501021)) (node (lf 5570453523) (lf 62126769446929) (lf 999917878962176198) (lf 3260741)) (node (lf 17044376608779) (lf 35737953558581) (lf 1843423) (lf 117657408552976)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 1941613) (lf 12886237248))) (node (node (node (lf 11476885643) (lf 1015875) (lf 11476885643) (lf 11476885643)) (lf 15637749897) (lf 132506252353737) (lf 3383707)) (node (lf 954862087519248530) (lf 132503030800529) (lf 103972048106303450790821912) (lf 3539287)) (node (lf 12550660251) (lf 136902151184567) (lf 1013431976714764448) (lf 13087473688)) (node (lf 106113677893777) (lf 127008023044231) (lf 1657386792527724592) (lf 16241680498)))) (node (node (node (node (lf 1597575) (lf 12214640694) (lf 1597575) (lf 1597575)) (lf 1384611) (lf 14564270217) (lf 68727597867123)) (node (node (lf 87420906365063) (lf 16107044965) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 6241820755) (lf 3326247)) (node (lf 100615985488019) (lf 7852171315) (lf 9150593986187843141784) (lf 3506545)) (node (lf 1288047087694594062) (lf 102816351084699) (lf 128108608643239) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 131953878499386) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 14832771277) (lf 136905574121656)) (node (node (lf 114910844559497) (lf 1015914) (lf 114910844559497) (lf 114910844559497)) (lf 1071952929991475342) (lf 16443416725) (lf 3326265)) (node (lf 84628054252200188107210760) (lf 1396146674501828630) (lf 68725987057741) (lf 3383707)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 132506789404873) (lf 15369224222))) (node (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (lf 7046766631) (lf 7583965257) (lf 3162371)) (node (lf 10403111059) (lf 132503030849709) (lf 999917328870719638) (lf 3359055)) (node (lf 87421711769739) (lf 35737953558553) (lf 1826975) (lf 126453501706256)) (node (lf 88521357631633) (lf 1679561) (lf 132507057627309) (lf 14362001443))) (node (node (node (lf 86321394720907) (lf 15369683030) (lf 86321394720907) (lf 86321394720907)) (lf 90068884532266470469812234) (lf 1080987069898653896) (lf 3244315)) (node (lf 47830836387863) (lf 8855234388183685070992) (lf 123709622509769) (lf 3318163)) (node (lf 1286173) (lf 106115288703129) (lf 1035953273856082082) (lf 126454038577176)) (node (lf 123705863905425) (lf 5436416071) (lf 1085498367919587504) (lf 1335420)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 1482921) (lf 13758980235) (lf 136905641320661)) (node (node (lf 96217938911367) (lf 16643981413) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899384334) (lf 7852499029) (lf 3457327)) (node (lf 118208171532423) (lf 12416622771) (lf 14832787611) (lf 3342709)) (node (lf 720663361889681550) (lf 12953542813) (lf 131407143297191) (lf 131951865233436))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 14832738445) (lf 1121530463204868280)) (node (node (lf 7674638256168252850316) (lf 136355683172466) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622097) (lf 1540279456911474710) (lf 3440961)) (node (lf 6789122479188201341064) (lf 101717107957911) (lf 15101305045) (lf 9663963152)) (node (lf 53330676293663) (lf 106115221553312) (lf 136905372803273) (lf 133051511095326))) (node (node (node (lf 2885902347) (lf 15436636262) (lf 2885902347) (lf 2885902347)) (lf 12416524455) (lf 62128917192781) (lf 3285391)) (node (lf 14161240211) (lf 106114751783057) (lf 53332287348809) (lf 3539279)) (node (lf 10537361555) (lf 66524816023605) (lf 1585320401323098144) (lf 136349106503696)) (node (lf 106113677910169) (lf 1876173) (lf 16175194287) (lf 1335397))) (node (node (node (lf 918828892453707914) (lf 133055269191766) (lf 918828892453707914) (lf 918828892453707914)) (lf 783720904639398026) (lf 1080987069898621072) (lf 3408159)) (node (lf 30238650327047) (lf 133602945179827) (lf 119311441666201) (lf 3490145)) (node (lf 10805813403) (lf 136902151184553) (lf 958565) (lf 136349643374616)) (node (lf 8264866511433774596240) (lf 7047094345) (lf 1085497268139327664) (lf 123156980039726)))) (node (node (node (node (lf 1006706695) (lf 12482797626) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 6241787981) (lf 1117027413064843444)) (node (node (lf 783713206245908614) (lf 15435907174) (lf 783713206245908614) (lf 783713206245908614)) (lf 97318524477583) (lf 14832804051) (lf 3227955)) (node (lf 7895918115861830975622) (lf 1515701) (lf 122060556353738) (lf 3449251)) (node (lf 999887088878010510) (lf 12953428125) (lf 1071984270166769830) (lf 10940039198))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 127005338427527) (lf 183623811153990) (lf 942187)) (node (lf 1812127763) (lf 62126769446957) (lf 119311441748119) (lf 3547567)) (node (lf 7969822190145161576584) (lf 101167352135830) (lf 14832738461) (lf 102264245534736)) (node (lf 35736342732817) (lf 1630403) (lf 8855486620552901755048) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 16241279043) (lf 11476770955) (lf 11476770955)) (lf 11879653513) (lf 62128917192721) (lf 3449251)) (node (lf 86321931657363) (lf 132504104607917) (lf 66526426882073) (lf 3359063)) (node (lf 102815008776339) (lf 101717107974297) (lf 123709890961617) (lf 10939990040)) (node (lf 123708011454623) (lf 6912925767) (lf 62129722499121) (lf 868387))) (node (node (node (lf 3154255887) (lf 126458870415456) (lf 3154255887) (lf 3154255887)) (lf 7315267629) (lf 118211795902611) (lf 3522847)) (node (lf 100615582834835) (lf 133602945163411) (lf 136903762026649) (lf 3457383)) (node (lf 10805813389) (lf 9150449853405433594024) (lf 2007269) (lf 10940022812)) (node (lf 352291) (lf 14027399367) (lf 134706483716275) (lf 136351119769646))))) (node (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 1466531) (lf 15638077641) (lf 134156727763122)) (node (node (lf 3154370575) (lf 15033401440) (lf 3154370575) (lf 3154370575)) (lf 15906250925) (lf 16309182611) (lf 3326245)) (node (lf 100615582834823) (lf 1482805) (lf 8265118743802991411352) (lf 3285391)) (node (lf 1302559) (lf 12550824107) (lf 1612345298024710182) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 15369453626) (lf 9597689991) (lf 9597689991)) (lf 56628540203047) (lf 14832738507) (lf 136905641238745)) (node (node (lf 97316511015049) (lf 16107044970) (lf 97316511015049) (lf 97316511015049)) (lf 1071953480082866342) (lf 14564368533) (lf 3473719)) (node (lf 1253401) (lf 1499191) (lf 1810525) (lf 3375485)) (node (lf 35736342749213) (lf 175926222979120) (lf 108807456308923179341512744) (lf 13087522846))) (node (node (node (lf 110512261243017) (lf 12885917760) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 6510223437) (lf 1711436585663037532)) (node (lf 10134659219) (lf 91882494582086001678942224) (lf 8191327264458147414166) (lf 3293509)) (node (lf 32437673631771) (lf 31339772813337) (lf 15101321431) (lf 123154966773776)) (node (lf 53330676293657) (lf 1646787) (lf 68727060930667) (lf 1597475))) (node (node (node (lf 13624369291) (lf 1597564) (lf 13624369291) (lf 13624369291)) (lf 8560118009301034123400) (lf 123709085524113) (lf 3424537)) (node (lf 1237015) (lf 132504104607889) (lf 123709622509781) (lf 3211609)) (node (lf 12550627475) (lf 101717107875993) (lf 1013431976714698912) (lf 117657945423896)) (node (lf 123705863938193) (lf 1035945575462789314) (lf 1657386792259289136) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 15369420854) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 15638012041) (lf 68727597867061)) (node (node (lf 96216999387271) (lf 16108003440) (lf 96216999387271) (lf 96216999387271)) (lf 26941189316623) (lf 7852433491) (lf 3162411)) (node (lf 118208171532435) (lf 3825639445) (lf 9150593986187708924056) (lf 3539313)) (node (lf 1288047087694561294) (lf 102816283967642) (lf 131407277777095) (lf 10469810204))) (node (node (node (lf 11208351879) (lf 133053390143546) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 15906513101) (lf 136905573990584)) (node (node (lf 6493974569610265067656) (lf 133057014022256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 1761367) (lf 3350935)) (node (lf 101715631349911) (lf 1396146674501730326) (lf 53332555702301) (lf 83572547584016)) (node (lf 53328528793625) (lf 12953526449) (lf 132506789404841) (lf 126454441230366))) (node (node (node (lf 1006739467) (lf 1876035) (lf 1006739467) (lf 1006739467)) (lf 3825606697) (lf 7584096337) (lf 3187075)) (node (lf 12013723795) (lf 106114751783081) (lf 1777753) (lf 3440975)) (node (lf 102815008792731) (lf 66524816023607) (lf 14967038111) (lf 9664544784)) (node (lf 106113677910173) (lf 1745097) (lf 131957302001836) (lf 14362632278))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 1008921229187940496) (lf 3326235)) (node (lf 47832447000599) (lf 1466419) (lf 136904298930391) (lf 3375457)) (node (lf 51129237069845) (lf 136902151184565) (lf 1089996469384528034) (lf 10201415704)) (node (lf 123708011454617) (lf 5973286983) (lf 8892402629997261095088) (lf 105564793733166)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 1876137) (lf 112163810721930) (lf 136905641320629)) (node (node (lf 711647915559436422) (lf 16644874360) (lf 711647915559436422) (lf 711647915559436422)) (lf 1360112928808026126) (lf 6241820693) (lf 3506479)) (node (lf 118209782210711) (lf 1482931) (lf 14967005387) (lf 3252619)) (node (lf 8191075032088930599054) (lf 12550840477) (lf 1071984270166999238) (lf 133051376877596))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 15906480269) (lf 1024115)) (node (node (lf 7674638256168252850312) (lf 16241361010) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446959) (lf 1540279456911376406) (lf 3473729)) (node (lf 7969714099905612644488) (lf 101717107859607) (lf 15101305037) (lf 10939924496)) (node (lf 18143888220177) (lf 1597507) (lf 136905372803241) (lf 136350046027806))) (node (node (node (lf 5033385995) (lf 868419) (lf 5033385995) (lf 5033385995)) (lf 11342766217) (lf 53331750395921) (lf 3293443)) (node (lf 14161436819) (lf 132504104607919) (lf 66526963769431) (lf 3162451)) (node (lf 102814874558603) (lf 66524816023577) (lf 1585320401323032608) (lf 9664692240)) (node (lf 123705863954585) (lf 1026937276964864194) (lf 16040911023) (lf 1876131))) (node (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 837764100167843978) (lf 1728595) (lf 3440927)) (node (lf 47830836371463) (lf 133603213615283) (lf 136903762043033) (lf 3514795)) (node (lf 86322065875085) (lf 136902151184537) (lf 1876195) (lf 10201563160)) (node (lf 8265006124671624773776) (lf 5436416009) (lf 1990771) (lf 15369355310)))) (node (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (lf 1026919682631073954) (lf 7315529805) (lf 2039929)) (node (node (lf 783713206178758790) (lf 131956831289446) (lf 783713206178758790) (lf 783713206178758790)) (lf 96218744414351) (lf 16443416787) (lf 3277107)) (node (lf 7896026205551489900690) (lf 12416622741) (lf 122060556353690) (lf 3506553)) (node (lf 999886538786652302) (lf 105565599989932) (lf 1071983720075411622) (lf 95668115193886))) (node (node (node (lf 110510650499207) (lf 12885770304) (lf 110510650499207) (lf 110510650499207)) (lf 127005875298439) (lf 183623811153934) (lf 942139)) (node (lf 5570224147) (lf 35737416572945) (lf 122610110881943) (lf 3178821)) (node (lf 7969822190145161560200) (lf 101167352037526) (lf 123709890928797) (lf 105562780467216)) (node (lf 53328528777233) (lf 1663171) (lf 9150634525732254580904) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 16241942642) (lf 10403045515) (lf 10403045515)) (lf 15637815465) (lf 132506252353741) (lf 3482023)) (node (lf 99516339658901) (lf 132503030833297) (lf 66526963769429) (lf 3424599)) (node (lf 10671579283) (lf 136901614297269) (lf 123709890961569) (lf 100065759117336)) (node (lf 88521223381137) (lf 98531217821732469624815622) (lf 62129454063665) (lf 1335402))) (node (node (node (lf 25840603750411) (lf 15033253984) (lf 25840603750411) (lf 25840603750411)) (lf 11879686315) (lf 16309199059) (lf 3178789)) (node (lf 118207768879251) (lf 133603213598867) (lf 136904298930377) (lf 3539303)) (node (lf 14832378013) (lf 9150449853405299277976) (lf 1892455) (lf 95667980976156)) (node (lf 417827) (lf 14564270279) (lf 134706483585203) (lf 11677958190))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 14027399305) (lf 133605831098546)) (node (node (lf 87420906365067) (lf 868453) (lf 87420906365067) (lf 87420906365067)) (lf 1417357) (lf 8929188018558074372242) (lf 3162407)) (node (lf 118207768879239) (lf 3825639475) (lf 9150593986187843240088) (lf 3457393)) (node (lf 17044242358287) (lf 12550824091) (lf 131407277777123) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 126456320278586) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 15906480331) (lf 136905641107641)) (node (node (lf 114908697059465) (lf 16241279082) (lf 114908697059465) (lf 114908697059465)) (lf 1071953480082866318) (lf 16443482325) (lf 3506487)) (node (lf 84628054144109948558278664) (lf 31339772698647) (lf 68725987057749) (lf 3391869)) (node (lf 53328528793629) (lf 175926222979104) (lf 108807751488355205353373736) (lf 117658348077086))) (node (node (node (lf 900812294115631238) (lf 14362001475) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 7583965261) (lf 1958111)) (node (lf 10403094675) (lf 106114751783085) (lf 999917878962176150) (lf 3342661)) (node (lf 10404224881745549475850) (lf 66524279136309) (lf 15101321375) (lf 9664503824)) (node (lf 53330676293649) (lf 1679555) (lf 62129722712109) (lf 1335363))) (node (node (node (lf 13624500363) (lf 123159664394326) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 132505178546321) (lf 3490073)) (node (lf 17044108140563) (lf 7084346957107568115856) (lf 136903762043093) (lf 3244381)) (node (lf 12550627467) (lf 136901614297257) (lf 1013431976446263456) (lf 123155503644696)) (node (lf 123708011454621) (lf 963880284776317062) (lf 132507192074449) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 1663051) (lf 112434528969722038816768052)) (node (node (lf 96217938927759) (lf 16241279077) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417126) (lf 6241853525) (lf 3359023)) (node (lf 118209782145171) (lf 7852204085) (lf 14967087315) (lf 3277173)) (node (lf 122606352326811) (lf 12953542837) (lf 131407143526599) (lf 15369207836))) (node (node (node (lf 13355835527) (lf 136351925076026) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 14027432077) (lf 1121530463204868280)) (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622125) (lf 48934106488855) (lf 3375425)) (node (lf 119307817394327) (lf 1396146124410372118) (lf 68725987057693) (lf 85771570872336)) (node (lf 35736342749201) (lf 12953526433) (lf 136904835915977) (lf 10604068894))) (node (node (node (lf 1812062219) (lf 1597541) (lf 1812062219) (lf 1812062219)) (lf 7046897705) (lf 6510223377) (lf 3227907)) (node (lf 14161207443) (lf 97318524493969) (lf 53332287348821) (lf 3457359)) (node (lf 10671595675) (lf 31339772715033) (lf 1843297) (lf 131951059927056)) (node (lf 123705863954589) (lf 1876169) (lf 130307430383788) (lf 15033720928))) (node (node (node (lf 112710479126669) (lf 14362165334) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649227) (lf 1080978823225868432) (lf 3391773)) (node (lf 30238650327059) (lf 92487031319405306755432466) (lf 123709622509721) (lf 3440993)) (node (lf 10478164982626875818004) (lf 136901614280857) (lf 860261) (lf 131951596797976)) (node (lf 123708011454609) (lf 7047028807) (lf 1085498367919390896) (lf 13087653934)))) (node (node (node (node (lf 873787397950750854) (lf 12214829110) (lf 873787397950750854) (lf 873787397950750854)) (lf 1482925) (lf 1679437) (lf 136905641074869)) (node (node (lf 783705509597364358) (lf 1015909) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524510375) (lf 7852433429) (lf 3522863)) (node (lf 118209782145159) (lf 12148170901) (lf 14967005339) (lf 3375481)) (node (lf 999887088878043286) (lf 12550774941) (lf 1071984270166999206) (lf 136349911810076))) (node (node (node (lf 7305658333200028598407) (lf 123158187999296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059360903) (lf 8707854109071898132620) (lf 1024107)) (node (node (lf 7674638256168252833928) (lf 16644014200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688721) (lf 1540278906820018198) (lf 3506497)) (node (lf 7969822190145161576596) (lf 100617327796375) (lf 15101304989) (lf 95667175669776)) (node (lf 35736342732825) (lf 581699) (lf 132506789159081) (lf 10604216350))) (node (node (node (lf 5033517067) (lf 1597546) (lf 5033517067) (lf 5033517067)) (lf 15637749927) (lf 62128917192777) (lf 3326211)) (node (lf 29139004497941) (lf 132503030849681) (lf 53332287348761) (lf 3277139)) (node (lf 10537361547) (lf 94300641436780481642561560) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 106113677910161) (lf 1630279) (lf 131957436235950) (lf 15435874339))) (node (node (node (lf 25840603766799) (lf 14362312790) (lf 25840603766799) (lf 25840603766799)) (lf 1417261) (lf 12470512450370236071954) (lf 3473695)) (node (lf 47832447049751) (lf 102816619585683) (lf 136904298930389) (lf 3539297)) (node (lf 10537361557) (lf 136901614182553) (lf 1908965) (lf 86871887822876)) (node (lf 1335331) (lf 7047159881) (lf 7852679251) (lf 11677810734)))) (node (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 5436448781) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 133056342933606) (lf 1187857) (lf 1187857)) (lf 131403384971431) (lf 14295916693) (lf 3309875)) (node (lf 7896026202252887867526) (lf 16443187381) (lf 122060556288154) (lf 3539321)) (node (lf 1318945) (lf 102266662387868) (lf 1908841) (lf 100066161770526))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 183623811121166) (lf 876603)) (node (lf 3422773267) (lf 62126769446953) (lf 119311441649815) (lf 3195205)) (node (lf 1269787) (lf 100617260679318) (lf 123709890863261) (lf 9664225296)) (node (lf 53330676293661) (lf 1728707) (lf 9150666052578913616040) (lf 12482723875))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 12416524425) (lf 123709085556881) (lf 3514795)) (node (lf 117108525703317) (lf 106114751733905) (lf 66526963769417) (lf 3473751)) (node (lf 102815008776331) (lf 106115288719529) (lf 123709622460577) (lf 102264782405656)) (node (lf 106113677893785) (lf 127008023060679) (lf 1657386792527921232) (lf 16107462768))) (node (node (node (lf 2080497675) (lf 131956428636256) (lf 2080497675) (lf 2080497675)) (lf 1417387) (lf 16309215443) (lf 3195173)) (node (lf 87421443301511) (lf 6863008549520194945170) (lf 123709622395033) (lf 3211625)) (node (lf 10537312397) (lf 1531963) (lf 57731273252903) (lf 100066027552796)) (node (lf 811043) (lf 15638012103) (lf 133605898215603) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb245cc47f0985 0x1cf23f6c2b70586 0x1fb63f68737056a 0xf5245dc44d0875) (w 0x1dc14848bd8806 0x19c63958670917f 0x230e0c488c18d5e 0x1aba348c71b0d21)) (q (w 0x13843b748c58e56 0x1ae2463c8af10fe 0x197c35b46b98cc2 0x1c62464c6790756) (w 0x233635988cb8e36 0x1a3a467c4f307a9 0x1c6c37748d18e56 0x234e2ab87198e32))) (q (q (w 0x6cc2ab48d58c42 0x23662d0861e91af 0x63446dc6710dd9 0x237e395871691bb) (w 0x1aca470c72b0dd9 0x197437d48e38e36 0x1a3e462868e8df7 0x22f246fc8df0d41)) (q (w 0x10dc1ea48e58846 0x23a6376855691cf 0x62c475c6610cf5 0x23be17c833a91db) (w 0x23c608282370679 0x19da479c2b50755 0xa4247ac6930e12 0x9a63ce87a104d2)))) (q (q (q (w 0x23de0d981af0e89 0x23e610282fd002d 0xca247dc1150339 0xc7c30d4329869a) (w 0x6b4074818c91fb 0xc4e18982fe91ff 0x2392480c1ed0ac5 0x14742b185650932)) (q (w 0x18c2481c5430a3e 0x23040c6490589ea 0xe4c41849078752 0xdac10e4909908a) (w 0x2436280813c9217 0x5a487c1030335 0x1bca488c8490f9a 0x245635b89138dea))) (q (q (w 0x1c2436749178aaa 0xdd428086329233 0x18ce2bb857b112a 0x159a48dc2e10765) (w 0x140c09e491d88c6 0x1a5437a86d0923f 0x1b46149843f0d2b 0x155232dc65b0d45)) (q (w 0x55c00b492191b6 0x56440e87c102a6 0x249648b83a89247 0x249e3f58865002d) (w 0x1f0e41987c3002d 0x1f3e3e7884b002d 0x1f0640e87c1002d 0x1a141e186590d8d))))) (q (q (q (q (w 0x242e1b8890a903b 0x1a4a467c4e9119d 0x1ad414986938cba 0x4400a81689253) (w 0x1f563ea801682d3 0x24ae1de83bf0a35 0x1882496c72b0d41 0x24b435748cd919a)) (q (w 0x1a9a498c32d125f 0x1c6c36e49338cbe 0x12d449ac6750dbb 0x24e639586da926f) (w 0x196c33a493b8e2e 0x19e4499832e927b 0x25060658122927f 0x1ef640287bd002d))) (q (q (w 0x21d2330c6610d2d 0x1a5e41a8807069a 0x20524a1c239067d 0x2516404880709aa) (w 0x1c9a4a3c9390dd9 0x197c33c47278e52 0x19e627a862c8cbf 0x1b6a4a4c2570439)) (q (w 0xd3444146db918a 0x242a462c809106e 0x242e1c888990fd6 0x1fac3fe82c70439) (w 0x194c34e494b9132 0x1ff2329c68105de 0x872340c94b059a 0xf0a3e6c86b0f9a)))) (q (q (q (w 0x1fac10e486b8d7a 0x196434247eb9132 0x2440cc46598412 0x252e07c81968d0b) (w 0x18544a4494d82b6 0x80431686310af6 0x253e2bd86029293 0x24541d449518aea)) (q (w 0x25560b1819c92a7 0xcfa4abc481098d 0x6724acc201040a 0x25760af895b8122) (w 0x257e1dd83bf0995 0x65a494c9290751 0x1cac365496182ba 0x10fc395c6ed0d97))) (q (q (w 0x228c2d488b092c7 0x24361ba890c92cb 0x259e43885a910d9 0x872348c6910d45) (w 0x18b4318832304ba 0x81419c49698506 0x140431989690402 0xd840f683b30c3a)) (q (w 0x12a40c080e28c67 0x24dc0c649698642 0x25b6062896892d7 0x18e43d982f90f41) (w 0x16724b7c7b70c6a 0x6324b8c3bb0782 0x1fbc00b48c99192 0x256400b47b98f72)))))) (q (q (q (q (q (w 0x5e407147ef92be 0x38a0bcc0c70952 0x14ec0c14959862e 0x15d42bd860092e7) (w 0x25de13782a692eb 0x25e614988f50319 0x13a6274847b098d 0x16f2120c2010481)) (q (w 0x25ee2f785eb080a 0x25f611582cd0551 0x25fe2bb857b0c55 0x260607d82f70675) (w 0x260e20184090be1 0x1fea4c2c65d0e0d 0xeaa3f8c7f109aa 0x17c05647fb8566))) (q (q (w 0x7240cb498780b6 0x13124c5c1031313 0xe7a262c3bb077e 0x15e42e7498d8636) (w 0x1a463488294931f 0x19f44c8c7210c95 0x20f24c9c2090006 0xea24cac8a9069a)) (q (w 0xa4cbc2910d1e 0xcaa325c64d0c96 0x188a326c6630d42 0x1502331c32d11be) (w 0xd343b948df8936 0x58c28e49998696 0x26761a886209337 0xeaa4cfc2250b09)))) (q (q (q (w 0x197435a49a1869a 0xd343d1465d8e0e 0x20cc1a688608e0f 0x269606781969347) (w 0xe9c4d3c92f0655 0x26ae0b2851c9353 0x26b613f8283054d 0x121a4d7c251054d)) (q (w 0x238c1d349b1893a 0xefc29146a38d46 0x1c8436a48e3877a 0x26ce0ed81968dab) (w 0x1fe63fc82b30e9d 0x1fe24dac28b056a 0x99c1c647f98fda 0x26e61a88842936f))) (q (q (w 0x178a4ddc47f0a45 0x1c6c37c45c58b8a 0x26f629a83d48df3 0x26fe01880350995) (w 0x16f24e0c4a107a9 0x270e2f485ef04ba 0x271627284eb07a9 0x26f24e3c4fd07a9)) (q (w 0x136c31049c98a66 0x2736176838c9397 0x18c24e7c25906f1 0x97431849d18b3e) (w 0xcec129824093a7 0x1d8c3ad801693ab 0x275e18d83b28eb7 0xf0c00189910d79))))) (q (q (q (q (w 0x264618a82fe8d7b 0x186a4ecc5d50ad5 0x126c2b149db8646 0x82c00b49dd898e) (w 0x277e23183d48417 0x6624f0c40507a9 0xbe419f49e3810e 0x159c215856293cb)) (q (w 0xf2c1e8850913cf 0x27a617c838c8a13 0xeca40ec81d0411 0x100c2b149eb8506) (w 0x7640cc49ed8aca 0xc8c1d049ef810e 0x15ae2ba856a93e3 0x27ce10a804307a9))) (q (q (w 0x154a4fac3fd07cd 0x116c2ab49f792a6 0x1c2e37a870a93f3 0x18024fdc47f098d) (w 0x11f428e89fd894e 0x151c0ea894c93ff 0x280e26b85529403 0x98631482610c59)) (q (w 0x24be195892f0755 0xc2c2fc86530411 0x62449a84b28bf3 0x148c212851c8ca7) (w 0x281e0758188940b 0x1592504c2f90c0d 0x166a505c1ef08be 0x1052506c40507f6)))) (q (q (q (w 0x283e28e851b00ca 0x2846195893d0319 0x11ba466c8cd074d 0xf342b0856303ca) (w 0x10c42e74a1387a2 0x28562d485f08b9f 0x251c2ab4a178c8e 0x13e41ea4947896a)) (q (w 0x167c2f84a1989fe 0xeac31182ad1437 0x13dc4e34a1d86aa 0x277e22e89de938f) (w 0x260c2f585cb07a9 0x288646d8556943f 0x234c3114a238316 0x1d5a469c5a109c2))) (q (q (w 0xaaa512c72d0346 0x1c2c37949af935e 0x1c2e17c86028de7 0x662513c44d0bc5) (w 0x11342aa4a29829e 0xcac49986e09457 0x28b6176832a9267 0x624517c93d0655)) (q (w 0x12cc49a818c9463 0x28d651081889467 0x62251bc44d0bbd 0x28e607b8937926e) (w 0xeca51dc4490aad 0x75c0c94a3d85be 0xd9419e4a3f810e 0x1b1c1e14a418462))))))) (q (q (q (q (q (q (w 0x1a8647086a08d8f 0x1552470c0750319 0x7144a34a438886 0x1bd43704a4581da) (w 0x291e0f585668dc3 0xe9a524c3e90985 0x293637b8a4b8d72 0x293e0ce812f0331)) (q (w 0x131a354c6bb0d51 0x2c2528c4c30066 0x29445244a538076 0x29561b386309493) (w 0x90252bc4ed0ac1 0xce419d8a598062 0xcec1098a5894b7 0xf6c2584a598672))) (q (q (w 0x297e07b818894bb 0x184436286eb0e21 0x1b742594a618786 0xd7c19c4a638dde) (w 0x165c129863094cb 0xbcc3014a678b62 0x1b041e14a698c2a 0x165c01a83e68d83)) (q (w 0x16a43144a6b8b2a 0x29be24e862894db 0x2ba538c4ed1491 0x95c2dd4a738072) (w 0xf0a53bc63114eb 0xc6430d46c58d8a 0x279a53cc6010c0e 0x1c6430f4a7b83b6)))) (q (q (q (w 0x161412585a694fb 0x19ec0c6424b8b02 0x15522c0c6bb01ca 0x62a2d3c43d0e56) (w 0x19ee36787090cee 0x155a367c079087e 0x128428d470992c6 0x2a060b3852294ff)) (q (w 0x2a0e07581ad128d 0x154a542c0f70655 0x16a42f44a87949a 0x2a2e1a583aa9513) (w 0x2a3619d80310671 0x2562547c3630c59 0x81c2b549598192 0xc0e10283028ad7))) (q (q (w 0x186211fc201047d 0x81c2b646198af6 0xf961dd83e48adb 0xc021f3c3bb07cd) (w 0x80c1384301840a 0x9d6101827484e3 0x121a139c20304e5 0x8041214487877e)) (q (w 0xfa61dd83e88487 0x23f217fc20505fd 0x15ec30d48fd8af6 0x10561de84148c37) (w 0x16ea472c3bd11c9 0x15dc2df45bb8aee 0x17362bc85cc8b7f 0xc4a2dec5770b79))))) (q (q (q (q (w 0x15244dd4313840a 0x1fe61d187f89377 0x27624d8c3bf1361 0xeec4fa49d9840e) (w 0x276e25389da93eb 0x295a53dc54714f5 0x15bc2d24a578a8a 0x18462b986108b4b)) (q (w 0x9aa1eec3b707b9 0x15cc307426b83f6 0xbbe0fe82ee8c1f 0x11da2e4c5710b91) (w 0x7e411444778772 0x89e0fc82268453 0x2432274c0fd09d1 0x151c4f7490d83da))) (q (q (w 0x29060828a4093df 0x284a4c8c2051321 0x15cc2fc4a138a7a 0x291626b8a448bf3) (w 0xa32ac6550005 0x193c00146578cae 0xe32880028c9f 0x822328c67d0411)) (q (w 0x1a0c104467d8cfe 0x19fe35f83c28413 0x19ba1e1c6c30785 0x1c6c332466f8e52) (w 0x199e37a86668ccb 0x1a1a334c6bb0cd1 0x1c8434646838e42 0x19f6391867c8d0f)))) (q (q (q (w 0x1a6a33fc7230cfd 0x1c54327468d8e2a 0x1a6e38a86c08c9f 0xf0a001c7050005) (w 0x1bac37443c38e0a 0x195637586548d77 0x19b235fc6eb0d89 0x1ab4345466d8d5a)) (q (w 0x1aae35686aa8d17 0x5a32bc6ad0cad 0x83c00b42018402 0x81e1038016841f) (w 0x5a0fbc1f7002d 0x81400b42038406 0x8361068016840b 0x5a356c7c7002d))) (q (q (w 0x1e6c00b46c18fa6 0x1b163ec80168d87 0x5a374c7e3002d 0x1dec00b46eb8fbe) (w 0x1c163f380168deb 0x5a38ac7dd002d 0x2410e40178e6a 0x3e007821c8013)) (q (w 0x872009c0130439 0x21443ea421d8f92 0x15ae1e0856a8e37 0x27622b6c5750ad9) (w 0x15ec4ed47218aea 0x81e1e082068e47 0x1ab20fbc7c503ed 0x213c36043b5876a)))))) (q (q (q (q (q (w 0x876428821c8d5b 0x1b12360c7a50d85 0x217437446c390a6 0x1ba642c86ea8d8b) (w 0x1c12375c7870de9 0x215c38a46f590c2 0x5e3a080168e0b 0x17c22fcc1fd0bf1)) (q (w 0x263c14282110b7a 0x1c5601482408b7b 0x1ca600780090409 0x9ca39ac02b023d) (w 0x1e6e1c6877b84fe 0x1a7a3e2c00d01a6 0x18dc3fe469f8caa 0x188449d84b28f8f))) (q (q (w 0x19d446586228f93 0x1f56354832a8fa7 0x181a3ecc49b13f9 0x19223eec603093a) (w 0xa144c747df8ba2 0x195a3f1c5e90be2 0x1f9e0c680f501e2 0x382427c61314d9)) (q (w 0x65c0c180c50642 0x117c0f28564818b 0x17c13940e18a7e 0x216615683a890a3) (w 0x3c00980090f71 0x19ee33d843c8f73 0x6a442ec07908a2 0x1e407b88c893b3)))) (q (q (q (w 0x1f1e3e387f693b7 0x27a23fbc2510671 0x108c28d49fd8ef6 0x14d42a18a5708fe) (w 0x2a4e1f184ca9523 0x12da54ac4f7109d 0x3b43e44a9781ca 0x29c62a28a708f93)) (q (w 0x12ca54cc8c1074d 0xb41004a9b81da 0x1f261a887c8953b 0x1c0a54fca4b0dc5) (w 0x66a2e4c5c90d7e 0x1abc50e47038116 0x2a8633a86711196 0xbaa551c1d5121d))) (q (q (w 0x158a552c3b30506 0xd041d34aa78a86 0x2aae09f81889553 0x1792556c40f0a35) (w 0x132a32ec3ab0cba 0x1fd43dc4aaf805e 0xf7601183dc8f73 0x131a3fac24f0b49)) (q (w 0x17aa558c54d0206 0x10ea559c5ef080a 0x17c21eec43d07ba 0xc3c3084ab585ca) (w 0x10ea187c61f0c46 0x195a55bc41b0832 0x10fc21d8051003e 0x12d405e84770db2))))) (q (q (q (q (w 0x1fd4310401f8962 0x1b9c29840518c3e 0x152432440bd8d36 0x1b9e17283b28d37) (w 0x2a4a3fac429015d 0x58c0cb4a93822e 0x2aee207843c9573 0x2af62ce83ff0b2d)) (q (w 0x105255fc0f71351 0x298c2a94ac180ce 0x186c47e8a5894c7 0x2b0e191861a94b3) (w 0x2b161c683150601 0x28b2563c9210311 0x277c2b24a2d8d52 0x1f1606a87c49593))) (q (q (w 0x25b609d896d0279 0x151456484e50ac5 0x17442d587e29597 0xbe419c4acd8796) (w 0x2b462a58648959f 0xf5254bc475152d 0x8fa569c53b0a72 0xd62cb8595006a)) (q (w 0xf5256ac5b307a9 0x29aa56bc4f109ce 0xf5256cc59507fa 0xeca56dc50309f6) (w 0x10ac45e4add86ea 0x60409e442b8942 0x2b7e30c862c917b 0x92a570c3750c61)))) (q (q (q (w 0xcfa125c6bf0e02 0xd743164ae385ee 0x2b9e191861895cb 0x17ba574c03313e9) (w 0x18545724aeb8886 0x2bb6242860695cb 0x2bbe2e582dd0be5 0x1922578c4031599)) (q (w 0x113451a4af38bae 0x2bde20a852095eb 0x2be630a82f50c09 0x296a57dc54b0331) (w 0x1408c4afd85f2 0x2c0624e83d495ff 0x2c0e2da85a90481 0x18a254dc4d71535))) (q (q (w 0xd043174b05880a 0x62c0a187e68c5f 0x2c1e569851e8fcf 0x154a584c9390961) (w 0xafc32c47198e32 0x3dc0c642bb8576 0x1afc388860e857f 0x2c3621289c09617)) (q (w 0x11e4587c6130c01 0x12140b285229623 0x2c5624184c69627 0x109e4e184270b79) (w 0x155a2dec2fd0719 0x29402349c389aa 0x29f653e8556814b 0x2c5e2d883770c61)))))))) (q (q (q (q (q (q (q (w 0x179258cc251047d 0x116c4fc86f38de6 0x2c7630588cc9637 0xf5258fc10b032d) (w 0x3a45084b21894e 0x2c961b986309647 0x18ac593c4a30c31 0x261422685e49653)) (q (w 0xc406782009657 0x2cbe2978a86965b 0x2052598c52f13ed 0xa2c04b4b3386aa) (w 0x2cde37b8554966b 0x27e259cc44f0aa9 0xd545434b3b9226 0x18dc4084a8789c2))) (q (q (w 0x2cfe1ca800e967b 0x19425a0c353074d 0xf525a1c2af0562 0x8225a2c53f0a7a) (w 0x148a5a3c2af0562 0xc541c64b4982c6 0x4c00787bc9697 0x113c39c4b4d901a)) (q (w 0xb414d8b18969f 0x2d360048b4c9633 0x2d4625184990c01 0xa9a5a9c08d0551) (w 0x3e40ce4b558596 0x12844de4b5782ba 0x25ae075896a937b 0x6625acc2d70551)))) (q (q (q (w 0x2d6e2a3814d039e 0x148a5aec5250aa5 0x33c5afca05082a 0x1cae395843c96c3) (w 0x141e28383cd0a15 0xeca285c80d1699 0x2d3616f880d86e2 0x20143de88f915d9)) (q (w 0xbd430a860295db 0x2d960eb83b296c7 0x2d9e1c8838f0a15 0x1c60c1828700e1) (w 0x18d441082f91101 0x6f43bb48818c72 0x2dae10f829296d3 0x16742cf821f0cc5))) (q (q (w 0xb2c4bd4b6d8b2a 0xc541d0497b8422 0xeaa5b8c28316df 0x33410249319262) (w 0x180418c82fe96e7 0x4344b04b758c0e 0x131c1fe83e892c3 0x11fc30343e98996)) (q (w 0x180418c860696ef 0xbfc3034b7988fe 0xcf25bdc47f16f2 0x8041554b7d8472) (w 0xd2c4984b7f8406 0x2e0608681969263 0x2e0e3b2810d0eb5 0x27325c2c3df07a9))))) (q (q (q (q (w 0x22524e6c32f04ce 0x1a1c3284b8792fe 0x2a2e15a8a8a9713 0x1dea147c68f051d) (w 0xbc2ce468f80be 0x33c0ce477b805a 0x126c28f4b8b82ba 0x47a5c6ca81090e)) (q (w 0x286a5c7c005001a 0x11443674a1b8886 0x1ec04287308d9f 0x2e4e1ed843e9723) (w 0xe825cac4510bc9 0x1d125cbc1830766 0x1cac2ab4b9988a2 0x25aa5cdc44d0e57))) (q (q (w 0x3dc2594b9d87b6 0x1e8c0d8873c973f 0x18e44424ba1906e 0x14bc2a94ba39042) (w 0x2e9e07b8a10974b 0x10f25d4c47f0c01 0x243624bab889a 0x225d6c891001e)) (q (w 0x1ca25d7c2cd058e 0x1f025d8c2cd058e 0x2ece412800f0012 0x66a5dac1630719) (w 0x252a5dbc0ff0126 0x1754121494b82ba 0xa925dcc2a70546 0x3c00482030402)))) (q (q (q (w 0x17454e4bbb843a 0x2eca54ec2a7054a 0x8741014bb38026 0x2eee0098bba977b) (w 0x1eac004800f0d81 0x1f0a5dfc7ab0026 0x20e4004800f0026 0x8dc082833e9783)) (q (w 0x25ee2e9897a9787 0x2f1630187dd11f9 0x263a5e3c0930f85 0x10b62f585f1085a) (w 0x2f260488093041d 0x18825e3c091178d 0x57c3e147198e32 0x9fc1c64bcb82b6))) (q (q (w 0x96412982a4979b 0x2f460e88702979f 0xa8a584c3db1611 0x1f3a5e9c25904a6) (w 0x2086410815f02b6 0x180a5eac44d0aad 0x277c2f84bd78e42 0xfa62ea83e897b3)) (q (w 0x2e025edc1491701 0x5a5c0c54d02b6 0x2f76049808f0122 0x44c5efc0930339) (w 0x2d7a5f1c54d17c3 0x238c5f182030902 0x2f8e137854d02c6 0x225f2c237067d)))))) (q (q (q (q (q (w 0x155a5f3c36d06e6 0x22c3f74be9889e 0x2fae08a854d010e 0x251a5f6c5d10ad5) (w 0x96c0994bef87b6 0x56c07c819297e3 0x2fce30288408327 0x342a589a516bd)) (q (w 0x2fd61b983b2934b 0x5400388f91789 0x294408c4bf7801a 0x8b45a94bf9898e) (w 0x2ff604682a297f7 0xf525ffc2cf045a 0xaa2600c45f08ca 0x191c601c02b0062))) (q (q (w 0x301619e833916e6 0x29d2603c6370f5d 0x29d6315862d0812 0x186425183cd14ed) (w 0xf2c2394a7794ea 0x1e944e4447188e2 0x17c13a44738f56 0x94c1088bcf0552)) (q (w 0x1ae41d44bcf84b2 0x254e4a985569813 0x302e2d485d10bd5 0x30363d0863f0f5d) (w 0x1b42607c9df0ac1 0x1b461ed82250566 0x165a608c46707a9 0x1a541494c138b62)))) (q (q (q (w 0x1f2626d87c88d2b 0xce260ac6390f41 0x1fc43f94c1786c6 0x1fce20285be8fe3) (w 0x2e1a60cc3630c61 0x1d9a60dc87909aa 0x220a60ec4d509b6 0x307660e877309ae)) (q (w 0x307e43384e10ec9 0x279c2b184051641 0xc0a590c5470ace 0x308618c85fd01aa) (w 0x11ba611c3db0b05 0x21d2612c3cd07a2 0x2c260ecc1d183e 0xffc524440d881a))) (q (q (w 0x135c3b64c1f8986 0x17c1524c2790fa 0xce406683029853 0x101c0234c2b867a) (w 0xe6c1cc8bbe985b 0x30a661482a8985f 0x30c61e58a191239 0x1e745c882690f5d)) (q (w 0x97412b82a884d3 0x30ce2da842c8f3b 0x2f9c00780130e09 0x30d61b9836d1112) (w 0x30de26183ff0c61 0x30e626686311839 0x15d42b5822f1775 0x30f62ea86489877))))) (q (q (q (q (w 0x1ea261fc5250a39 0x23de47b8731038e 0x3244ac839305fd 0x185e30b83d48193) (w 0x159a620c5371205 0x37409e4c43938a 0x311e042818c988b 0x3112624c0850315)) (q (w 0x26f2622cadb06de 0xf4428249bd89d6 0xf042b64c4b8796 0x1c861e087208adb) (w 0x173a596c3bf1659 0x152445c45cf8af2 0x2a262e88a889173 0x2e8247dc54d11f5))) (q (q (w 0x7a45a648f791ee 0x2c361de8b0c9743 0x2bba551c54d1545 0x152c5ab4aef88c2) (w 0x28a62a58a2896af 0x1ca24b0c54d12c1 0x152c5c547298026 0x2f4607f8bd09717)) (q (w 0x2f924a5c54b1295 0xc5c0644be5822e 0xc5e32383e88193 0x283a1f4c4f1186d) (w 0x25d453c4a0f9256 0x15ce2b98b0a94f3 0x2c82541c4d71505 0x25fc53a4b0b8aee)))) (q (q (q (w 0x2c860df8b3094eb 0x30ca0aec15d1349 0x86c62249a58422 0x287e10c8a1e9663) (w 0x26604c80050135 0x26e08e80070241 0x25ea08ec21d0e51 0x71454341218432)) (q (w 0x113c03d843e8e53 0xe3c30d497b87b6 0x22140d38798950f 0x2ece4128bb2986f) (w 0x31163ee861b0c05 0x2eea557c02b155d 0x2eec3dc4c4d8f3a 0x17c42f785770512))) (q (q (w 0x31462278754989f 0xaa2629c44f0e5d 0x21da62ac075043e 0xd643dc4c578c72) (w 0x15e42f547b986be 0xf6c4514c598aee 0x3176015833c98b7 0x80262fc149163d)) (q (w 0x6e43c14c61843a 0x26ce2a389b298c7 0x3196048814b0331 0x65a633c061054d) (w 0x15b42ca4c698202 0x31ae2c886028adb 0x22a2636c3230c55 0x2dfa637c89b0b42))))))) (q (q (q (q (q (q (w 0x2ebc0078c718026 0x31ce16382cd043a 0x2400780130de9 0x150c61e4c75912a) (w 0x31e6065811898ef 0x2eea63dc5430a3d 0x2f1263ec391071e 0x8cc2b54c7f85f2)) (q (w 0x14fc4e24c81988a 0x2bf41288ace8a7f 0x224430588989907 0x182c5d64c85912a) (w 0x3c00986f5124e 0x81a642cc850012 0x15d4004800f0026 0x3226178811c990f))) (q (q (w 0x3c645c0130401 0x108c20a4c8d843a 0x324661e856a991f 0x195a649c47f14a1) (w 0x148a64ac1430282 0x1b8425b4c978a86 0x260447886c09933 0x32761cb8c889937)) (q (w 0x2341554c9f871a 0xb6416f8c889943 0x2b3c018833a9947 0x322419d4ca585f2) (w 0x2702118c0310462 0x131c265895f07fa 0x27064898bd487fb 0x18c262ec02d18b9)))) (q (q (q (w 0x46a653c4050806 0x1862654c4ed0a02 0x1cc2655c2f905e2 0x8e419c4cad856e) (w 0xcf41198c88995f 0x301c3db4cb18676 0x2ca65948c189967 0x59454e4cb58b6a)) (q (w 0x16161ed8584996f 0x18c200fc3db003d 0xdcc2d8862b164e 0xdc40f683b29973) (w 0x136c07686629977 0xc8c385466386a2 0x32fe2a483e6997b 0x18e03180671375))) (q (q (w 0x2e0e25681131705 0x1da400780130eb5 0x1c123b4c7690012 0x2224009800f0012) (w 0xd94115833c9983 0x4c00482029987 0xc6c129821d198b 0x3112663c33f0676)) (q (w 0xd8c1af8cc9990e 0x2ecc31f8cc09997 0x333e2d48034999b 0x334631f863b1059) (w 0x3344453863d1051 0x334e2e987c699a3 0x1d9607b80e90ec9 0x3c00980090f9d))))) (q (q (q (q (w 0x1bac0de801699ab 0x335e00780130012 0x33660de81b90e59 0x1d7c3d080eb103d) (w 0x1d74075880699b7 0x6b43a247658eca 0x3c00b4cdd8352 0x21e643c8cd499bf)) (q (w 0x228266ac0131759 0x1472670c815044a 0x152423f8a0507fa 0xffc20488b899c7) (w 0xfec20188b887ff 0x22e42c48c1e99cb 0xffc1ea8b0d0fb2 0x147450288e31376))) (q (q (w 0x23721ffc47f0a92 0x339e5158c1f810a 0x33a6005892302d1 0x11061ed80850881) (w 0x3122675c0f70659 0x65a676c6af0ce2 0xad41d44cef8056 0xd2c0d583a699e3)) (q (w 0x33d62d88b2499e7 0x23224bcc08512f1 0x219a67bc2b300ee 0x152c2a487a901ee) (w 0x18b4585863099f3 0x15dc3144b0b8a02 0x1fb441f4cfb8af6 0x96c17447ed936a)))) (q (q (q (w 0x29e24dac0b3015e 0x33f61e083bf0792 0x2a2a67fc2f90c09 0x131a4d3c34b134e) (w 0x1c841394a8b819a 0x340e11682a89a03 0x34162a381db0331 0x1b1a683c5270d7d)) (q (w 0x28ea684c52b0a4e 0x14ac68344df89be 0x341e4ff83d49477 0x29ae2ca83fb14d5) (w 0x1552243c0df090d 0x1ad44c285e30c86 0x26aa685c6b71226 0x41409b49ab890a))) (q (q (w 0x23e04781989a1b 0x2af42ce877b07cd 0x25de04489768ef7 0x342255ec40f1175) (w 0x14bc3c44d0f8cae 0x344e0a589e29a23 0x18b268ac5a90c55 0x8bc6094d178a02)) (q (w 0x34660a287889827 0x159c2b1853d1801 0x346e0708a190a7b 0xcba5cac2c31729) (w 0x2a544ef4d1d843e 0x347e03a82a8952b 0xa8a690c5d30c91 0xdb43164d23843e)))))) (q (q (q (q (q (w 0x3cc325436d8c2a 0x2b6c42783d49a4b 0x285e50b846108ce 0x1b1a62bcc57103d) (w 0x16a42b544dd89ba 0x34a6338818a9a4f 0x1abc33883810311 0x34ae2a1851c8703)) (q (w 0x158a5ecc5b317b1 0x3002696cac909ee 0x34be2b1856509f2 0x2172698c3770f99) (w 0x290c2f7485d881e 0x34ce0e9880c9487 0x10b431884a3143d 0x21c44b38d150ba2))) (q (q (w 0xf52436c86d1092 0x10c62f789830862 0x3492193c3270319 0x894197496781de) (w 0x24764e3891c943f 0x672692c9c70acd 0x1c3c3084d358a96 0x1c3e0f480b48c23)) (q (w 0x34de040807d0ca9 0x1e9a69cc0d505fd 0x12842184d3b8eca 0x34f61ba8d168863) (w 0xcea148c8f50521 0x18d44394d3f978a 0x19fc37284e29a83 0x17c42e58ad489c7)))) (q (q (q (w 0x118460845cb8bde 0xcf22e5c5cb0dcb 0x1abc07288d116d6 0x296a468c3a9120e) (w 0xb743e64ad585e6 0x18dc43742e385c6 0x30a46018b7296d7 0x2df611c8b7d0672)) (q (w 0x29da608c08511a1 0x301218cca750632 0x13344e84a759852 0x160e10f858293a3) (w 0x16ae2d584670be1 0x301618a831b0671 0x63410f80e50679 0x34be0f58d2e9a87))) (q (q (w 0x296a6a2c0dd0739 0x351e1b185a905aa 0x22a46a4c637116d 0x35361a683a69a97) (w 0x204a6a7c845102e 0x27dc1d382c3069a 0x35462a986f70d72 0x10b26a9c54b03e9)) (q (w 0xe546a88c59189a 0xbba626c2a704da 0x1e415f469f8d3e 0x23ac62687a31aa3) (w 0x205a626c5530dee 0x19044664d55967a 0x20f26acc34d1aaf 0x35666ac8d5b8c6e))))) (q (q (q (q (w 0xd342ab86a119d5 0x35644228c510f6e 0x3554154821f189a 0x23a622788e8989b) (w 0x7240cf8c4d1a95 0x356626a8d4a989b 0xafa626cd53189a 0x357e1a68d5d9532)) (q (w 0x2cf415f8d4d0f45 0x2fa437b86b911d6 0x357c3db4d6180ea 0x1d46b08845102e) (w 0x23a633888e89ac3 0x20543da8d63857e 0x358603a8d611acb 0xd0c1a482b90411))) (q (q (w 0x28ec6b3c3a70752 0x19c437686af0aaa 0x1ed42278d69857e 0x224c3f28843116e) (w 0x1354269894510be 0x12b462680751ac2 0x31366a981c9033e 0x254a4d0c2b31341)) (q (w 0x35861598953889e 0x244c5f44d6b9002 0x358c3d14d6d8d6e 0x35ac5c88d6d1342) (w 0x1ed403b8d649343 0x3dc48349a19342 0x35ae15980771ac7 0x13544a288430f6a)))) (q (q (q (w 0x12b462687c71342 0x31366a981c9033e 0xd346b6cd6d0755 0x35c646e85569adf) (w 0x1e8c07b844f00f2 0x35be1568b3d1ade 0x205c3db834d13b5 0x276e1568d6f108a)) (q (w 0x276c3da80791ac9 0x1ed403c8d6293b7 0x276c26a89451086 0x67c2568c4d055a) (w 0x32224edcd530392 0x8dc38d8c9f04da 0x39419d833d1986 0x26040c5818d027e))) (q (q (w 0x1f44426864e989b 0x330c0a38c9f0cd6 0x3d4078804b04de 0x62c0c68c4d01ca) (w 0x23a40ac816b06fe 0x12c6b087c68097 0x326a3e8cc070097 0x1f1c153826f00f2)) (q (w 0x356c3e880751722 0x2c11b8a748fa3 0x30a41158c9e909b 0x249c474c26f02aa) (w 0x155a626c899109a 0x302437b8d6198a2 0x211462687c70566 0xaaa3e8c9810fa2))))))))) (q (q (q (q (q (q (q (q (w 0x330c13780e511c2 0x2f043d187c304a2 0x23ac1ca82830752 0x26045f486f70d72) (w 0x241a470c8f1055a 0x330c15580e500ea 0x9bc0aa8c9f04a2 0xb9c13e8c9e97d3)) (q (w 0x1f441568952989b 0x210631a884092a7 0x5646268251159e 0x23844a98839108a) (w 0x55464f47d18fa2 0x29d437a822b04de 0x241a470c861109a 0x1b4c227843f095e))) (q (q (w 0x1f1c15980771812 0x13543da8c1b11c2 0x23c45f486f491c3 0x166a4a9c2ad1302) (w 0x10fc4508a7587ae 0x974128844f1726 0x30243698159189a 0xab44a987c700ee)) (q (w 0x306c42187b511c2 0x276c4c087d109aa 0x23860cf8d530392 0x254e15f8c5519d5) (w 0x2c74466860d05dd 0x8405f80030d3a 0x297c675832b009e 0x152c39880f7057e)))) (q (q (q (w 0x1ce41a68a990d46 0x1ccc39f819f06fe 0xe26a873d0eaa 0x1d2442688e9002d) (w 0x39447787508c1b 0x1bdc475818d0c6a 0x213631a87508d3b 0x2cfc00b48e9959e)) (q (w 0x95c64f82810462 0x1d3c2f785f111d2 0x1a742ab8443089a 0x1cdc0ac8b910e92) (w 0x5a140c7310c1a 0x26043a488f117d2 0x944474460d855a 0xa043068159189a))) (q (q (w 0x1d240cf873103ea 0x2132306c9810e7a 0x18340c8833b05f2 0x1d543a984d50006) (w 0xc6c1bd460d91c2 0xc3a9473784b2 0x2fdc448400393b6 0x2c7410e8c8716fe)) (q (w 0x113c46a48e1998e 0x279413688e9990a 0x9bc47048ef854a 0x8dc1c68397053a) (w 0x5641a088ef0662 0x2eb416588ac91c3 0xe32477cae313ca 0xcc411b82971246))))) (q (q (q (q (w 0x18844fc860b11de 0x1acc35b88cb1226 0xd041bf82ad0756 0x35b214bc19f11c2) (w 0x67c14b87c70566 0x2eea14bc1f50682 0x80419f4331872e 0x8740098009001e)) (q (w 0x2cec35b460b9912 0xab416583ab1162 0xcc644c83410662 0x22c42218c4d0be1) (w 0x27e42ab813f0b3e 0x232c489818b0c46 0x1abc35986b70ce2 0x1f1c15980770756))) (q (q (w 0x22643db860b0662 0xd040cf84d5052e 0xe5c63a429783ea 0x2f0214bc1f5052e) (w 0xa5e0fa8297072e 0x321c26a8c7f11d1 0xa5a198c34118ea 0xd6c1b2812d0a96)) (q (w 0x7d214bc60d0006 0x1d24305854b072e 0xc1b2835b052e 0x1ef2001c60d025a) (w 0xd3459e42978112 0x238631b87908c1b 0x2cf44a982ad1642 0x1ddc26a86a31532)))) (q (q (q (w 0x183626a860d165e 0x23a61c6827f0741 0x177415685f11161 0x1abc31183ab0b3e) (w 0x19d433884431196 0x155a2eec189146a 0x244c15f84b50872 0x1abc35b86711272)) (q (w 0x205c3db80f71a9e 0x7746a584d50c1a 0x18360cf800303a2 0x1952477cd5b1089) (w 0x62c07a80f10286 0x8244758085031a 0xac415783530dee 0x14bc5908b2f0aa6))) (q (q (w 0x202c3dd88030efe 0x19ac0a349db89aa 0x2b8e05f89f98c9e 0x1e143bc822300fa) (w 0x33ac195818d0312 0x3dc54c86a3165e 0x276e26a89db069a 0x1e7c3bb834d165d)) (q (w 0x23224edc4d513b6 0x23a41828b47010a 0x50411182ed0caa 0x33ac195813f0286) (w 0xd3407b86a30bba 0x205c3f487990f6e 0x13544ed8863112e 0x50469b4b1d86fe)))))) (q (q (q (q (q (w 0x2d1c47582bf14be 0x2cbc2a983430dee 0xafa59dc52f1642 0x18d43074b3f810a) (w 0x1afc389841d0c8a 0xd241a18b470cb2 0x15541d3860f855e 0x1c9c35786ed0752)) (q (w 0x133c59f86730ce2 0x1ed42978b3b09a6 0x1f9445b8797102a 0x1f1c58e885f1126) (w 0x7740cf88ef0c1a 0xe32306c00303a2 0x8ac1648c8902ce 0x9bc04482ab054e))) (q (q (w 0x2dfe3c786eb0e27 0x2fa65678c290d89 0x2eb436280891359 0x1b125d6c8e905f2) (w 0x9bc191856b0e16 0x2eb65d682f1071a 0x1d419d838b054d 0x4fc0c4818b01ca)) (q (w 0x2fdc0b38c9a97ef 0x2fa41158239175a 0xab437b88eb0c6a 0x2dfc2978b210aa6) (w 0x249a5bfc8f11302 0x13545bf88990e26 0x2aaa389c8f11302 0xe343388aab81ca)))) (q (q (q (w 0xea464486af0676 0xa9c11582ad0592 0x1bd413780890556 0x23c438988950f6a) (w 0x18d43ca46f59302 0x23a444ac2f90e27 0x63447a829496ff 0x87c072826711eb)) (q (w 0x2eb619c833b071a 0x22563e38085112a 0x59c3758ca50e25 0x1bd44c08777112a) (w 0x1f844478992912b 0x50423a83b90c0a 0x624259807d0102 0x23a40728323031a))) (q (q (w 0xbe445349938676 0x2fa44c987ae97d3 0x216c32a8b469327 0xcec17c87e1111e) (w 0x1f404080e501e2 0x1b0203ec18b0312 0x1f43d98167194a 0x18d431b8993027e)) (q (w 0x1bdc37688eb1272 0x154c15882af06a6 0x22542978b21165e 0x135437a87c71302) (w 0x1ece23a8cfe80fb 0x22d444ac63b1155 0x137c22489629327 0xbe44c9496387b2))))) (q (q (q (q (w 0x1f1c0428bad17ef 0x306e03e87b70dea 0x59c4938ca51325 0x1f64c0807d1836) (w 0xbe45d6c0851759 0x18d44594c1b8f8e 0x1ed437a8c1b1167 0x7740e8807d116e)) (q (w 0x59c10046f5833e 0x22cc4308acf194a 0x67c03e88b70dea 0x1bd64c081d103ba) (w 0x12cc31a847517e5 0xcec47480e50646 0xbe44204861908a 0xcec55588609083))) (q (q (w 0x24e437b88eb1082 0x14bc26a85530dda 0x1e8c42188450f06 0x7740cf860d0dea) (w 0x254a306c00303a2 0x276c3bf877d0e6e 0x1ddc54c86a306fe 0x1bd61a084d5165e)) (q (w 0x29323becb2f16fd 0x112468748418682 0x21042a9855700fe 0x6240c580f501e2) (w 0x1bd41ad877d027e 0x1e143c687790eee 0x13541a08b2f1532 0xc6c47446f591de)))) (q (q (q (w 0x1774195813f05da 0x13541a080f70d46 0x2fdc474477d908a 0x167c3e9818a8f0b) (w 0x195c16e85f100fe 0x112422686c71162 0x155c294852d0886 0x3d40788a4d0aa6)) (q (w 0x182c3c2813f0bba 0x1df440b836506b6 0x22643f487990f6e 0x1bd44318897108a) (w 0x1fc22eec34109aa 0x205459f873712a6 0x1af2305c341095a 0x136078841f009a))) (q (q (w 0x6240c5817101ea 0x22cc17c88e9027e 0x244c2aa860b06b6 0x133c338892d0cde) (w 0x1abc35886b709a6 0x1ed41d3852f165e 0x1f9442188b70f2e 0x4b42ee885f1126)) (q (w 0x7740e8860d0682 0x21f2001c19f0006 0x182e442841f8c6e 0x16d440940038006) (w 0x19b436c460d8a16 0x19b60608477028e 0x1af639c82c30c19 0xede1db83b9096d))))))) (q (q (q (q (q (q (w 0x7f436cc1f9065d 0x193c17786d88deb 0x8c0a3866b0d1a 0xedc25a804f0182) (w 0xd0c15f8a5f173e 0x24e41d3881101ee 0x1bdc37686b90d52 0xea2060c37f0aa6)) (q (w 0x2d3c35e860d1a16 0xa3415487c6828f 0xbbe1568075043e 0x193e0fe80bf0d3d) (w 0x1552335c79d1981 0xea435b89130872 0xd0c327832f05de 0x1a36011804f06fe))) (q (q (w 0x33ac19581f915c5 0xedc25b80230d1a 0x19b407b892d1272 0x1d3a346c37f009e) (w 0x2842ed85c30bde 0x155432282ad0886 0x1abc37687250752 0x51c15f8a5f0d1a)) (q (w 0x133c31686310c12 0x18d431b80c1099a 0x1cfc041864e8183 0xbbc1a180a1065e) (w 0x1bb41d483a70aae 0x1b8c49c86b90d52 0x20e02780f7173e 0x18c45c8866b0f8d)))) (q (q (q (w 0x13c3368083099a 0x149c15f8a5f00ea 0x204431a837f0182 0x359c3a640838c6e) (w 0x21ac36a84770002 0x14ac29383eb1476 0x154c5cf84b50aae 0x644380f7076e)) (q (w 0x9ec2ed841d0b91 0x1d32060c6450aaa 0x1bd432c41478572 0x18240608d09028e) (w 0x133426984cf0c5a 0x9341a188870002 0x1bb41db83a9074e 0x1c9c32d86dd0d5e))) (q (q (w 0x20c33986750ce2 0x18dc31a881101ee 0x60b58395072e 0x1d32041c5b50be1) (w 0x67c000414780f2 0x301c00181c903ba 0x28bc52f441d8392 0x3dc32645c381ee)) (q (w 0xe5c1d3850b0d5e 0x297c0278ae28b93 0xafc67583b70042 0x3dc338892d1272) (w 0xe9c28581fd0d5e 0x67c1bf83970b92 0xe5c5df45c982d6 0xd041b783770b92))))) (q (q (q (q (w 0x10760e48003083a 0x18c42cf8b9512c9 0x1bb45c98557099a 0x19dc33889851232) (w 0x67c6288079057e 0x1edc0ee87550006 0x172620e88170392 0xdbc1bb83970fd5)) (q (w 0x1076001841d0b92 0x4bc19e82571939 0xda44bf862d0c56 0x176e1cb80088b93) (w 0x1f1c3fc8b91120d 0x16d419e80e5054a 0xe14644825704ba 0x17245938631072e))) (q (q (w 0x7240cf82f905e2 0x17261b4897f03ba 0x18c412b800f1779 0xe541cb812f020a) (w 0x17241c6833b0672 0xda44c0897f02b2 0x25ba2e4c41d0006 0x95c318464d8392)) (q (w 0xe541cb812f177e 0x1724326833b0672 0xc20e83690392 0x172603b8906883b) (w 0x18b409c861312b1 0x221c3ed8b3a8273 0x18dc3c8881110aa 0x287c44d464d899a)))) (q (q (q (w 0x19d432d86371022 0xcc2ce866b8312 0x18b409c85fb01ca 0xbb465087c70c9a) (w 0xb2465b468d8072 0xc409c864d0f8e 0x25fc09f811d0d1a 0x2c06883010716)) (q (w 0x394335464d8072 0x19ae1768139162e 0x26a41d48343168d 0x1e343bc877f0d7e) (w 0x154c1f5852f0a4e 0x1b7435786ed096a 0x194c33a86710772 0x20421dcc189146a))) (q (q (w 0x105c31b83b901ee 0x1f1c33584cd15b6 0x25fc09f864d17fe 0x344180838b05da) (w 0x215a1dcc0390016 0xc041dc88f90c6e 0x18d445343b981a2 0xee417a83eb8c6e)) (q (w 0x7d40cf81670773 0x1936001818f083a 0x191632285710181 0x154c26984cf0752) (w 0x1b7435786ed076e 0x19cc33a86710e4e 0x19ae31b80f714be 0xad4409860d0859)))))) (q (q (q (q (q (w 0x19ac408460d855a 0xf6c4cf466b8c6e 0x19ac29787908d1b 0xfac30286090c6e) (w 0x1934335c13f0a2e 0x18c2326c41d033e 0x154c51584cd12ca 0x189401981388d3f)) (q (w 0x4e62fd85970b3a 0x18ac2668af512c9 0x89445181390c5a 0xcbc10f8ca10f8e) (w 0xe409f82ed0716 0x133c1ed824a8273 0x28ac34f8449088a 0x218c30e8ac70aa6))) (q (q (w 0xad4458424b912e 0xa0c54e85cb0f8e 0x1f1a2cbc3a10752 0x1fac2f2826d056a) (w 0x15ac2be8b1712ca 0x259235ec59f0aa2 0x28d425a844d07b6 0x1faa35ec6310d7a)) (q (w 0x22c42cd8aef046a 0x12d422683d718b6 0x13343128adb146a 0x184c12585970d7a) (w 0x4e430386050ad2 0x196c07b897f15f2 0x261433a86f90dba 0x19c437686af0cee)))) (q (q (q (w 0x264c005813f14be 0x145c0b28139924e 0x67c326881702ce 0x63c20e81f50006) (w 0x92e54c8a5e846b 0x62c0b8804d0aa9 0x19c433789130312 0x133c35786b10d6e)) (q (w 0x2cbc1d3801909a6 0x200c3bf87bd0a5e 0x594125880b0f76 0x205a026c13f02ce) (w 0x8d41a0804d0496 0x32cc20e813f033e 0x1334531404d831e 0x185457c862d08ea))) (q (q (w 0x2144d687c682e3 0x15cc060423580ea 0x154c2248445099e 0x1abc37683a90aaa) (w 0x30633986710e4e 0x133c31686090c89 0xea42a984cd09a6 0x1b7435786ed076e)) (q (w 0x19cc33a86710e4e 0xafc11a83a08497 0x3dc0b886370496 0x14bc470457387d6) (w 0x10740cf85730b2f 0x2afa2b9cb3d0006 0x23a459e864585da 0x15cc1a0836f0c9b))))) (q (q (q (q (w 0x13420e8003033e 0x1ac62a587768ae7 0x301a35ec5b90c61 0x15cc20e8d5303a2) (w 0x1b5629786b08ae7 0x1b6614482831815 0xb1237ac235174d 0xcbc34f8a2b044a)) (q (w 0x19d4338865b0dda 0x19f415f89070d32 0x1fa444b8277046a 0xd241a183a101ee) (w 0x3dc47482ed1352 0x5c44c942c5813e 0x251a0b8c0f7058a 0xb161ec84d30892))) (q (q (w 0x1f1c0428b47120d 0x82413b83a087b3 0xbb44d483490686 0x3dc3f4889711d2) (w 0x1a7e17a89928d33 0x81c32980191929 0x2be45b18475090a 0x9bc455863b116a)) (q (w 0x13341ec87e910c6 0x1a7c1c683230c5a 0x1afc3638699060a 0x5c4294852d058a) (w 0x1e643f4889710c6 0xbb437a417181ee 0xdbc1bb88e90fd6 0x6140fa81710682)))) (q (q (q (w 0x1342b98817033e 0x1eda026c003083a 0x1362b9804d0a96 0x23a419d812f15c9) (w 0xa520fac36905f2 0x1baa1ecc21f00a6 0x92a2b9c795194a 0x1b040c4863b8a5e)) (q (w 0x2fa419d80e5020a 0x4fc0c781670ae6 0x18dc1b48981033e 0x7d4453418f8c6a) (w 0x63e31b8635031e 0x249a2b9c2dd0b95 0xcec082865382ce 0x2fdc0c783691302))) (q (q (w 0x7d44c94699831e 0x1074026818f0d32 0x236c15f40038006 0x13622780790aaa) (w 0x63e5d382351781 0x3472001c00311dd 0xacc2e441f58cb6 0xe001860a846b)) (q (w 0xafa0fac1f50ce9 0x25942cd441d80ea 0x1a6626a85528b93 0x2ce42a984d50ea5) (w 0x1e5c62989c28d3f 0x22dc62889c28deb 0x1a7e34f86f50a5e 0x10b237ac2e11865)))))))) (q (q (q (q (q (q (q (w 0x11343a74725855a 0x113c3a54737889e 0x133457087370b52 0x308a3bec5550aa6) (w 0x13341128ae10b3e 0x1be437685530efa 0x204415f86750ce2 0x16d4627477d9722)) (q (w 0x133416a8ae1071e 0x15542a984430e6e 0x51e0a382be8f0b 0x1e1437b88eb1022) (w 0x1df631b877d0f8e 0x1df440b804d0ea9 0x9ec16086588efb 0x1fac51b85e5060a))) (q (q (w 0x2b8467a859f12ca 0x2e4c2ab88a3099a 0x19c44c289190dda 0xb1415f86c70cee) (w 0x14a429680f700f2 0x1e6440b875518a2 0x165c43188970fd2 0x77c0cf83910efa)) (q (w 0x74c65981d303d2 0x20440cf814684f7 0x35443aa41478c6e 0x23ac0a382c1902e) (w 0x32cc0cf869f0dee 0x74c0f481df04f6 0x9ee191800e828f 0xe440728cb1113d)))) (q (q (q (w 0x23ac365818d1726 0x15543c2c6f70dda 0x1d4422780790a5e 0xbe44bf86350f2a) (w 0x39465888a28f2b 0x1f4e0c68b930722 0x67c17c87951325 0x51c1b081e903be)) (q (w 0x18d436247958006 0x9ec3f8c9270d8b 0x2b84547894904ae 0xce41c8812f020a) (w 0x26044bf87950676 0x9ee001814706c2 0xe444be8c731775 0x1e5603a80770f8e))) (q (q (w 0x1a7c22780790f09 0xbe431a87511122 0x23ac36587d28ea3 0x1a7c62886f70dda) (w 0x1d4444c87550f2a 0x9bc630475185e2 0x1f1c1c6897d071e 0x62403a8b91027e)) (q (w 0x1a7c37b88eb031a 0xcec07283910672 0x9ec3a8833b020a 0x74c0f481df033e) (w 0xc0a383611302 0x182c00181d31966 0x51e44088848007 0x1d3213dc5b10b35))))) (q (q (q (q (w 0x19140c747858c6e 0x129c655418f85da 0x22dc26a87d08c8b 0x22cc45b47958eaa) (w 0x26a22eec5dd0fa3 0x14123e9c34b01da 0x18b431584a10812 0x9b416482a68ff3)) (q (w 0x1036653840c9083 0x1db242fc0ed134d 0x2292430c7750c6e 0x2ccc3ae48a79736) (w 0x26e43b048e19332 0x3b43ac49539332 0x311a4b7c4ad0eca 0x3c662499981d6))) (q (q (w 0xad4409499f843a 0x276e1598c089373 0x335250fc30b0c9d 0x1ec4cb4a2f9122) (w 0xd3439c4a378566 0xad44834a4d8ea6 0x289a54ec08501ee 0x27442ab4a27856a)) (q (w 0x1adc4c289130bca 0xad422683a90d6a 0x2aae100833893a3 0x1fc2571c009001e) (w 0x227a572c2071412 0x12d425983db0bee 0xa57ac4d50c3e 0x1bcc5154b278c8e)))) (q (q (q (w 0x2dac43b46f3889a 0x2c9c59cc5491667 0x1bce15a86f2964f 0x17ba2c0c5810ded) (w 0x110c438828905c6 0x1adc48985551456 0x21dc3c4852f074e 0xb8e10b8647106a)) (q (w 0x2456515891511e5 0x2cee08e899f0719 0x23ac3fd83270525 0xc9e15986b90cc2) (w 0x149c1f6c3ed09c5 0x10fc2aa85570832 0xc9c36986f7087a 0x18546a04419889e))) (q (q (w 0x1bcc43885b50f9a 0x14bc318862d0b3e 0x18dc029826a89c7 0x23ac11282950316) (w 0x1bdc43686870cc2 0xab415a82af1686 0x2cbc59085530686 0x1f2c43484e3099a)) (q (w 0x138e04288770a5e 0x1e24271836f1a61 0x152441a88070f4e 0x1afc5a344e386fe) (w 0x2cda3bcc78d0ef2 0x13723c6c44f064e 0x14a436344dd888a 0x13742a947fb8a5a)))))) (q (q (q (q (q (w 0x3cc64a87fb0aaa 0x244c0c6818b09be 0xe9c35786b70ce2 0x1a5c3d38789010a) (w 0x219c41a880710ea 0x1f1c42388690f96 0x137e292855489bb 0x1a5e4048d6b0e89)) (q (w 0x3dc22782c51ad1 0x208c39d8831106b 0x21b63ff87bf1036 0x3dc31c82350ea9) (w 0x2c8631c881690eb 0x1a5c5c8886d10ea 0x2e4a34bcc57030a 0x2aa234ac2250d2a))) (q (q (w 0x18dc338824b0d5e 0x3dc042852f031a 0x1ffc3d088310f02 0x21d631f88aa90db) (w 0x21b64368b2f8c72 0x18845cf80c30bf1 0xabc15888cb0dba 0xafc4648ba70cea)) (q (w 0x20bc04284d5069a 0x18fc41e45f981ee 0x18dc41448199032 0x1fea59bcb271062) (w 0x1f9c46b85530892 0x1d5259fc65f1226 0x2b543f54b6b8c72 0x2cbc59b4ad58b6a)))) (q (q (q (w 0xb9e12e82e6966f 0x265c35783831a51 0x23742a94b7f8752 0x2dfe0428b7e91bb) (w 0x22a25cac63f0f21 0x34542b54b9b8c7e 0x87c1a0833c977b 0x1a4c35782930756)) (q (w 0x18c25e0c6770ce2 0x6cc4684be98b52 0x2fce03b82b311a3 0x16525fbc233159d) (w 0x1faa2cac3c10776 0x1bc0574bff8c2a 0x306e6448a5a980f 0x191c437807d1151))) (q (q (w 0x4cc25289589847 0x9f405649598276 0x31740048c9f00da 0x9f61ca80391482) (w 0x176e4bf83950bb5 0x1ab44888835124d 0x5c3de83b503ee 0x3dc40b41f78366)) (q (w 0x64838001076b 0x6cc0c286470fda 0x2356c7c7010a 0x1ab42da842d055a) (w 0x1f1c04281850c8e 0x176c000c1b30422 0x10fc1f688d68bb7 0x201c20c887687db))))) (q (q (q (q (w 0x6cc42388690e86 0x40094419810a 0x2140fb8395072e 0x1f1c30e841912fe) (w 0x400746ad824a 0x176c3568395072e 0x49430e897f0832 0x35ac3a940018f8e)) (q (w 0x2a622edc1b3102a 0x357c39c46ad869a 0x6cc0c284d51342 0x176e59980850bb6) (w 0x1d22000c7c70002 0x243dec0f719ee 0x6cc3e383970a16 0x3dc11a8748906b))) (q (q (w 0x7dc1cb850b0026 0x7de3e380850366 0xe5c28587bd001d 0xddc20c883503ee) (w 0x1f1c0d981250c3a 0x42ed831b0682 0x18dc38240018f8e 0xe5c59d41f7924e)) (q (w 0x227220cc97f02b2 0x89413285b10b6a 0x273414a45db843e 0xea415682b50bb6) (w 0x19c432d86930d5e 0x3dc15f86750cee 0x191c30645db8366 0x62c02989f88c1b)))) (q (q (q (w 0x3c43dec6af0ce2 0x265c48383a901ea 0x200c30688358366 0x84401f85db0f76) (w 0x2141bf83950832 0x1f3220cc15902d6 0x18361ca85db872e 0xab415a8c3310e1)) (q (w 0x1ef2401c2110c8e 0x241c1d480ef01e6 0x201c3068803132e 0x6cc20c88470f96) (w 0x5ac3e3808506fe 0xe5c6ae850a81df 0xddc2ed80850366 0x1f1c07783410636))) (q (q (w 0x27e402a844081df 0x62c0c682290176 0x198447586cb052a 0x1a0c2a986f70dda) (w 0x6cc5a38b431476 0x28ec0604055810a 0x22dc5a386350c6e 0xd341a188930fca)) (q (w 0x1b7435783b7074e 0xb1448386750ce2 0x2140d980f7057e 0x1bdc02988ec8177) (w 0x28ec343855304d6 0x6cc5a38b4300aa 0x237202ac2af010a 0x2d1c02a8a3b01ea))))))) (q (q (q (q (q (q (w 0x355202ac0850366 0x2ccc07787c70176 0x16d439240018002 0x1cfc399874f106a) (w 0xe5c5f989d11912 0x5ac042837f0c8e 0xda45d6861d170e 0x3060d987c702b2)) (q (w 0x1f1c0608bf30e85 0x2e1c64e40c186d2 0x2342077c3690c3a 0x269437440f3810a) (w 0x121c29042298c8e 0x1846538ad3172e 0x4403580ad016e 0x274407982ad0452))) (q (q (w 0x2eb417c8981072a 0x2e1c0ac827d0366 0xfc10883690c3a 0xda45d680c101de) (w 0x3060ac87c70366 0x322426a804b0e91 0x12e1ca81b318ea 0x2eb2077c84d0ea9)) (q (w 0x1f1c04281b30096 0x31fc426404b82b2 0x321c3f5804b0662 0x12e1ca81b3072e) (w 0xacc3a984d50501 0x1e540798647055a 0x191c02583651302 0x12e3e381b3030a)))) (q (q (q (w 0xe5c3e6836517e5 0xe543e3804b0e86 0x12e59b80010182 0xe5c6448c591119) (w 0x191c07982ad056a 0x2332114c1b3175a 0x321c26a8c7f190a 0x8a41a0839718ea)) (q (w 0x5641ca81b30f8e 0x15435c8b408453 0x1bdc3f0885b111e 0x110c46b86350c6e) (w 0x1354362806b016e 0x2140d988b312c6 0x2e5a02ac2ad02d6 0x119c56983d501be))) (q (q (w 0x4403580b708c2 0xad402a89271162 0x2eb417c80f3055a 0xfc1b28a411302) (w 0x8a41088215048a 0xc943e3837f0366 0x350202ac159072a 0x8a60d98bad05f2)) (q (w 0x21dc11483650bb5 0xe54060804b00aa 0x1f1c59b81590002 0x1cbc07b863a8003) (w 0xea2025c1b30e72 0x6cc31b804b0566 0x2492025c6710d5e 0x1ce45a7852f0566))))) (q (q (q (q (w 0x6cc02582bf0efe 0xed4483404b810a 0x4c66f40558366 0xacc3aa40c18012) (w 0x1f1c025808500aa 0x4fc54c818a8097 0x91604282298366 0x2d3c1d3852f122d)) (q (w 0x191c474818f0efe 0x19c415f418f8366 0xe9c15986af0e72 0xddc122818f00aa) (w 0x6cc025834106de 0xfb2025c7c7010a 0x1b4c37b852d0a52 0x1e2422783270f1a))) (q (q (w 0x211c4348743100e 0x2140d981250096 0x12e30e80010f8e 0x6cc32383b90cd5) (w 0x191c09c881680ab 0x5940b385170366 0x12c000816700aa 0x149c1a1877880ab)) (q (w 0xedc1d3852f0a56 0x18dc36e86af0496 0xb1448386750ce2 0x2140d980f7057e) (w 0x5c440b4139967a 0x15409c81b30c8e 0x15602580010f8e 0x205a09cc1b30c99)))) (q (q (q (w 0xe9c3578671057e 0xdbc11481390366 0x1f1c04280550682 0x112430740558002) (w 0xea42a985550922 0x1c9c35786ed02de 0x62c33986710cde 0x4e629780850366)) (q (w 0xbb40c68223127d 0x50c47489670caa 0x194409c813f0282 0xb8c1a483430412) (w 0x138c43b821704ee 0x21a43e588070f12 0x18740258055108e 0x1f1c04281b3030a))) (q (q (w 0x2ec3e3404b8002 0x15458e881480ab 0x6143e381b30c8e 0x12c26e804b0002) (w 0x12e00081b3030a 0x2a3419e802912b1 0x59c5724055820a 0x148205dc9810a2e)) (q (w 0xf241de83c70a82 0xfac4c94139877e 0x2eb40c7c2f902e3 0x6cc1b480550176) (w 0x12c00087c7166e 0x2aa402a80ba8447 0x4fc0c586710d5e 0x1f1c0428b370366)))))) (q (q (q (q (q (w 0x276c34e87548177 0x8a60d9869f0dee 0x8a403e8d491845 0x1f1c04281b30c8e) (w 0x614000804b0446 0x1bdc4ed80ee80fb 0xccc2ee81b30d3e 0x1f41ad88e905f2)) (q (w 0x2ec3e381b30c8e 0x614000804b0446 0x12e59f86b68003 0x2cca03ec4cd0275) (w 0x18e441540018002 0x1b0a077c8b10177 0x4c643800f199e 0x2cc2111c6470012))) (q (q (w 0x8a61078039180e 0x2b6c02086170c59 0xac09142459662 0x2b6a125c13b015e) (w 0xac142813b086e 0x9f601c80af016e 0x4ec01588590159 0x9f422188d7099a)) (q (w 0x83455480390366 0x33a213ec06d0366 0x2da140c185165e 0x26d404e803910b2) (w 0x2502171c1b3030a 0x2b6c09b813d004e 0x15aa0bac06f02ea 0x18643038c87162e)))) (q (q (q (w 0x1334316832305fe 0x329c23588d707a2 0x1a5c59b82e30886 0x1bb4357851702a6) (w 0x21409f818b0ce2 0x55c00081b30f8e 0xf542d9863085c7 0xac09942ff95b6)) (q (w 0x374114820f0072 0x16d43184229873a 0x91456d8223064f 0x8a422184611726) (w 0x9f448c817505c6 0x19c435786ed0502 0x21409f818b0cee 0x55c0a985110a32))) (q (q (w 0x315c0d98697030a 0x2aa459b87c70002 0x4fc0c586710d5e 0x5d63e381b3010a) (w 0x26e2111cb2f1049 0x1ae447583a9057e 0x1f446b42298366 0x2dc05684430056)) (q (w 0x184473407d8072 0x9f605b80b30082 0x133403480a70275 0x329c23588d70846) (w 0x48c106827d0886 0x37c11486f700fa 0x60c144828304fe 0x92a03ec06d030a))))) (q (q (q (q (w 0x2b4c56d8041194e 0x37c2e540a78a76 0x29c0c1807d0506 0x1f603681850c8e) (w 0xa0c569840d0c61 0x2744b9818315b6 0x1f4003800d01b6 0x63203ec06d030a)) (q (w 0x244c21f88d7095e 0x1adc22186710d96 0x4c41d380b70d5e 0x1b40d981830506) (w 0x15cc07740a78682 0x29c2928539122a 0x6cc323807d0682 0x1f63e38223010a))) (q (q (w 0x4400a8b750fe1 0x29e1e0800b077e 0xe72091cd450305 0x48c0378131848a) (w 0x3bc2cf86f28453 0x14e456d82ff0c62 0x6cc11485250a76 0xdbc1bb8ccc8453)) (q (w 0x88c0ba807d0452 0x1f1c0d98b370d2e 0x1f60008c57014e 0xf3406f80470279) (w 0x11e4bf8adb05fe 0xda44bf8adb064e 0x11c06f8d0c814f 0xda44bf8adb05fe)))) (q (q (q (w 0x17a2023c0a71482 0x29e32385ef05ce 0x4c61b4897f0261 0x5d629c80df0305) (w 0x2b8a06ec0dd0265 0x4145e04223823a 0x55c0a9818b041a 0x1cea114c1b3027e)) (q (w 0x2dac39d42458c72 0x9f63e38bf30497 0x3174056428186d2 0x8a410682ad0072) (w 0x8a6036815702a6 0xa0c4e885cb01dd 0x6cc323822902ea 0x1f1c042836912fe))) (q (q (w 0x18e4493406d80da 0x4400a81758f82 0x1b414042298016 0xa406e406d8452) (w 0x414520833d0012 0x3763f680f28053 0xda411487c7008e 0xa061028aaa808f)) (q (w 0x3720a9c15702a6 0x48c21a842f014e 0x54c3e380470a76 0x8a44bf806d0052) (w 0x14ec091404786d2 0x54c023813100de 0x25fc114806d0052 0x459b807d06d2)))))))))) (w 0x1f1c0c2886c8053 0xa40008c570366 0x8f 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,37222907389215630917161391803781881887),(1,71939351412820989820739671),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,56831271426894235268499945912483201058),(20,338958460360643925239958578486734806851615),(26,71939646596776408078729384),(35,338958460360643925240253802953107824975903),(37,3579405733429607905960610948468681470676017166),(38,29319845718407726342856721),(40,931039717331005828323848421448),(42,6789226065828324253831),(49,133605092581515),(56,544755278406032920444406988938),(65,9187564047073396785321),(71,8191142586633432547473),(76,95668115996815),(77,963870386419859607),(82,7379494858986439647366),(93,131953878605936),(94,307039356319737415769300418588),(96,8412526040113757683728),(98,4503239689706928515274841466798220),(100,954869236089905301),(112,1013431975707648145),(119,16107651184),(121,55617339647488820936826911),(142,1026919683100868776),(144,9150670557827942441133),(156,123158389817498),(163,123157584699488),(174,10738720915),(180,878304192523108507),(184,242),(186,102264380407942),(188,121508115734677),(199,12550856883),(201,6899802946929194852494),(250,1292624905967648790),(251,9799024774),(256,873790146729820294),(257,873792345753075846),(258,873796743799586950),(259,124804368777350),(260,14905419600110310195234),(261,873791246241448070),(262,873793445264703622),(263,873797843311214726),(270,107214464712872),(273,564559297605610791693488291986),(275,10847144907794660253702),(276,1597626),(280,68915671629080378624761991),(282,2398288416358994722833),(287,819750800968704134),(288,1035923583082487942),(289,1035927981128999046),(290,102264246083600),(293,12483428368),(304,136905573990569),(308,91280762353413128888647710),(309,10994736881380184383498),(312,102266259734699),(313,95669055742090),(314,102266125508746),(317,9187550532425552830630),(318,460569311954155771688716345375),(320,7158165463545855164550),(327,1445681871819456550),(328,1292559484488859662),(331,55012581810496695578968118),(349,123616834470152191827386402),(351,10551929453568162258958),(352,86444911365875338169286687),(354,436896997509955606),(375,130845172359183),(384,1089971177462849682),(385,1089973376486105234),(391,931043344219167655751412547668),(393,837771247731761298),(395,8818512056613516525702),(396,616567288431679170616388640935),(404,11437526296992653131814),(438,1121529912375124149),(448,11843075435739241242646),(475,188022327369750),(481,14794739153262386675778),(492,11142585547498675355659),(494,100957333674372041076719688),(498,126458200129735),(499,117661167575174),(500,9187478466036227449016),(510,68916963067816319242567830),(511,1094502817858248858),(522,13691871370),(526,10552181672741024563231),(527,15033409632),(531,614091106047866530116069318856),(533,1026942225639678146),(534,1085498367650693292),(536,596759038434531075377449156784),(568,131956429430928),(569,1013431425616298014),(571,1522279351851835410),(610,999917878962053270),(623,1585388571379499040),(628,999917329071677587),(643,1117015867454570648),(644,74961702850856956909060248),(645,819754099772031030),(670,564568668182813981154997411985),(671,68917073748281861346967709),(693,1884387),(694,1090001967278514374),(704,1589853683737419790),(705,1612380482799722566),(706,1612345298024849446),(714,130857454854339),(715,85770296369245),(722,13282160193960348811304),(723,3579082725450802528270),(725,8892402627246401388689),(733,1080992019110232232),(734,1094477525197996179),(735,1117024664621220008),(737,26296202859679909463449626),(738,13577366650333239574576),(740,616566079173674013383478607974),(741,5050916750347700426093199841665169),(742,16108069036),(743,15906611372),(764,41209840637705335426995233172763181087),(773,1835104),(776,14757953769650516557876),(781,136355885252788),(791,1121530463204868153),(793,1121520015226888345),(802,1103503417291497651),(805,14351864145614343323654),(807,282270278373146871828672757766),(808,14315123789751604543522),(809,842258352268427388),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,34155991687204313848217632),(815,3514655),(816,3547439),(817,4464580488031405129753),(818,3449113),(819,3514649),(820,3547417),(822,34457485285851971472023562),(823,3416349),(824,3383583),(828,1121530462063755417),(829,2951812335760220307470),(830,14499591230488700059682),(831,14499591248083033849922),(832,869293696008290350),(834,8191142586633432547467),(837,3350823),(838,13208332681419566800943),(839,11678343311),(840,1400645325454360590),(841,3481903),(842,31133049948863736691679246),(844,12987052816778924843040),(845,1949911),(847,106394622413788640529014816),(848,2892087),(849,170978420654112),(852,3547447),(853,3350841),(854,1292599617871339552),(856,122606015725596),(860,3547457),(861,3318109),(862,1121515067961442473),(863,14942313105852063088706),(864,711649014735487006),(867,15052993570294320398402),(869,3383631),(871,4169279430226541232145),(872,255041945181136770822800809998),(874,8227950487142316875806),(876,136905372786861),(877,2810177),(878,3449175),(880,3514711),(882,8892357580805304238225),(883,1085473625417711761),(885,702641815480746012),(890,9187564047072390119593),(892,3449191),(893,3481959),(897,8191075032088662122631),(898,80273610948714),(899,7084261359569871495198),(900,3579064711052024610830),(901,1099011914909311159),(903,62871263855890825760325768),(905,133051376967708),(906,1035923583082487945),(908,36574286124867380446691360),(909,125903880405126),(912,16040878255),(913,16645005533),(916,544988887400325145),(917,3579064711052293046286),(922,7896026202252887867535),(923,131951059804241),(936,22655929430036682076093431091303423051284036714527),(941,684627416971264024),(946,963870386016215063),(948,810742502202212376),(957,8781690634858845749391),(958,22747273282369863467854437325619819853583143403551),(962,9664700432),(973,842270998531358858),(974,1071984816164249742),(985,1099011912292032595),(988,7121276478999942758446),(993,864771402066083904),(994,116011027513491),(995,1425454),(996,4464634531228745654297),(999,1008886590141939808),(1000,16644980856),(1001,3210026233041166532633),(1002,1950089428668399638),(1004,133605831188693),(1006,133605831123122),(1007,16175128798),(1009,1085498367650955468),(1011,8296213655892576140887563882962958),(1013,98967590600828),(1014,8855301942176215605295),(1015,67103315912804819283296390),(1017,1117024664621293736),(1018,62871706699349633019265160),(1019,828762948696940713),(1020,75264635291046463315312792),(1021,123314123386407213708361757),(1030,869291496448458905),(1036,12886425664),(1038,2028448957264014187371642338213922),(1040,8264857502583775559738),(1050,132044015058578268361220007532637500702734),(1056,8781492448434943303822),(1063,9187573055923462799573),(1064,95669055742095),(1070,7489887018278237454353),(1071,279800745413397015364444094489),(1072,1245208),(1077,14315123807345938333762),(1082,1015867),(1084,1008905284121591904),(1088,1008906933858443360),(1098,1015923),(1107,72539460323518924240191502),(1116,133605160050886),(1117,1504264404458881094),(1118,66801121355898407332552840),(1119,11142049619144025038865),(1120,2629919),(1121,1445673074652561430),(1122,9150593972441799458873),(1123,9150666047626010296409),(1124,19647110820264355939139598),(1125,3449209),(1126,4464634531777360625696),(1127,8412692696941886718105),(1129,299615645461932312132019552281),(1130,36574286124865180886564896),(1131,12986944725439260139551),(1132,13872496542763753201752),(1133,2892063),(1135,1008927826727501980),(1136,1116992773347090489),(1137,14899765402),(1138,1026940026280878283),(1140,7084391996402779259034),(1141,3547423),(1143,1572928),(1144,828762948495417479),(1145,11806425149669892284448),(1146,14206428078128464511811598),(1147,1008911880251637793),(1148,8965991420966902775942),(1149,968374535870169230),(1150,136355885252793),(1151,10551974489564368805902),(1152,8302034753247350628505),(1153,8412728728487013384346),(1154,1121523864993988761),(1155,2398292919958622093326),(1156,86319984803898),(1157,869297544836096124),(1158,9187491964736656015496),(1159,8191322730618527359118),(1160,963850593868234838),(1161,3514721),(1162,34155733486830477442932768),(1164,3481935),(1165,1085473625417785504),(1166,5050916747325275241633680157327520),(1167,75263048690878600000471176),(1168,1292586425543950368),(1169,86322065752122),(1171,80273610948732),(1172,2398292928205429145614),(1173,14899970243),(1174,3383607),(1175,19647110851799450076315670),(1176,19647073926779507122053142),(1177,1544765462205054998),(1178,2810143),(1179,26599578080260235488083990),(1180,3383639),(1181,3088727),(1182,2547999),(1183,1292563332980850710),(1185,1040432131183337622),(1186,9150593984536427307062),(1187,29319698144468883111936022),(1188,9187573042176412975271),(1189,87971601784979),(1190,8191196629828960985235),(1191,133606032556210),(1192,16309330098),(1193,1116998270905163831),(1194,999901932284985486),(1195,999917878961684627),(1197,8191142586083341156491),(1198,8191196638075298168971),(1199,122060220686486),(1200,118208238706835),(1201,4464548962835221446670),(1202,1121524408642306150),(1204,14832279698),(1205,26599578080260235488075790),(1206,8154433759264942268552),(1207,6715326495140123959319),(1208,130857387450534),(1210,16309330130),(1211,8781492448984833335435),(1212,1771099121151472033814),(1213,12322888965331752443921),(1214,8781519474430888452238),(1215,16711983288),(1216,842274297670213779),(1217,1085498366644265136),(1218,3481969),(1219,6494024117452704669832),(1220,8191070527389791625366),(1221,8191322730068637335705),(1222,102266997932188),(1223,15906472108),(1224,102266796662930),(1226,1116998267818156087),(1227,2398292928205697581070),(1228,10551929449170115747865),(1229,999920077649698975),(1230,13872496542762075086873),(1231,1026919682631098536),(1233,1116999922856960055),(1234,1121528814339752105),(1235,279794095952431733781381193750),(1236,2398328961401299927062),(1237,1094496770007195795),(1238,130853629173902),(1239,1071952929991499918),(1240,1103514963975757970),(1241,1013416029702013078),(1243,102816283836459),(1245,133605092835482),(1246,8412728729038313152706),(1247,999917328870465671),(1248,1932106369059192864),(1249,12987052816778589241376),(1250,8412728726839155589314),(1251,9187505493132019597506),(1252,1026944424931295426),(1253,13872496542762007986201),(1255,7084382990303170535576),(1256,75262421181789879809728544),(1257,1121515066820534441),(1258,69519986937908557633470598),(1259,106115020226720),(1260,4169297444074959347729),(1262,68010268680587349425651862),(1263,8892357587952331268290),(1264,8597209675625951494338),(1265,8191075032088930558091),(1266,1094477526070509718),(1267,1013431976446238880),(1268,1094477526070542490),(1269,106115221528736),(1270,1013431976714641568),(1271,1013397337668722827),(1272,134703060713628),(1273,7822338328240803946633),(1274,119311374540934),(1275,3579082729848245190688),(1276,163425615864559321056148537350),(1277,1094496769738989718),(1278,8965959893570152513674),(1279,1094498969164882074),(1280,1013412731167121555),(1281,12986944727638752886809),(1282,122059885224090),(1283,10551929440923711389721),(1284,1094498968359362743),(1285,8302034753246612430993),(1286,1071983718934585510),(1287,122060556353740),(1288,16926990841650492131688462),(1289,8855450587357031080093),(1290,9187564047074940551344),(1291,41377150591096116714399758262404849809),(1292,8412728726838417309849),(1293,1085498363892015185),(1294,62480206769723252257225476491819876377),(1295,289712426013869455805281026054),(1296,1292586425275514912),(1297,29319698112917294823981070),(1298,5756068777307792465944),(1299,13577312604388260847663),(1300,87971601817742),(1301,1585329197751697440),(1302,1950157048700657686),(1303,1089970077414260850),(1304,16926990841650492131721238),(1305,26599578134303431016497166),(1306,29319698112917294823981078),(1307,292759817121169425),(1308,26599578080272879938953242),(1310,869295894494970001),(1311,7121159369465101688971),(1313,871582634219252620298099064864),(1314,29319661219450040407744537),(1315,8302034751047790174353),(1316,69521425955105635693035714),(1317,238048629948448),(1318,9150404794861318774800),(1319,8191331737267690741902),(1320,999917878962176135),(1321,62870636635062723996123271),(1322,1121523865061089449),(1323,1121520017039089872),(1324,74962440756647601322213550),(1325,8486331036855090659496),(1326,1540287703315832914),(1327,10551929453568162258970),(1328,2515308503280075497729613917339700),(1329,29319845722928921511723030),(1330,869295345343209638),(1331,9187550532427432263849),(1332,1121529913046130869),(1333,71939646596776410226499778),(1334,1121530463808970968),(1335,1121523865061335251),(1336,75264118786712700272050370),(1337,62870046267194771252543623),(1338,1071984270166507591),(1339,616567288431679170616388649127),(1340,1117026313418997970),(1341,1013428677173059743),(1342,36574286156395326617550880),(1343,999918428583772362),(1344,999914579554689163),(1345,3579060207452397232153),(1346,11437373169657520209951),(1347,1117027411990945979),(1348,1121528814205984976),(1349,8191327264458147258515),(1350,101167352135815),(1351,1121530462130938039),(1352,1121529912979284173),(1353,8523395679382683443335),(1354,616567590700032066023480500418),(1355,1540347081171591238),(1357,12618009843415447429145),(1358,34155364430346315150655519),(1359,188570606698528),(1360,5821648315285725622554399351242777),(1361,1013428124329910414),(1362,72542670448848202592682128),(1363,123709823844512),(1366,122060556353611),(1367,999917328870269063),(1368,972895731106177177),(1369,1085498367919333552),(1370,8892402627796627103889),(1371,183624683593798),(1372,999901932352168086),(1373,183632065593358),(1374,1504313883556061254),(1375,26296534905579585849786399),(1376,13691871403),(1377,16645005524),(1378,8929066404872709161106),(1379,29319845686869884500394006),(1380,596756016009306079611418329248),(1381,72846193360509896198996128),(1382,132506654998729),(1383,1094477526137757862),(1384,1949855),(1385,1026942224498704541),(1386,41377150591096721250920895438914945148),(1387,9187505488733838868674),(1388,71939646596776410427867330),(1389,9187505488733100589209),(1390,1121502421899804825),(1391,9187568538578664751284),(1392,1121523865061171353),(1395,16443654356),(1396,119311374540951),(1397,1085498367919128657),(1398,73450582312183234219262006),(1399,1085495067303846033),(1400,132506655072457),(1401,131956832190638),(1402,7627032835108397413463904974725142),(1403,990907380433895562),(1404,1121529911972421813),(1405,87971601793166),(1406,73450729886136926427529384),(1407,6715326495144419672203),(1408,9039931532844889342146),(1409,9187564044322335940742),(1410,1121530462131069129),(1411,68916962982239678911193242),(1412,1860043276859138130),(1413,75263934179643328942039193),(1414,1026942225639629000),(1415,1121529913046376658),(1416,1121529913046393045),(1417,1094496768799236243),(1418,8966117537701803770003),(1419,1121523315305160857),(1420,100067437764751),(1421,34155991763778151360233489),(1423,8191178615430451511443),(1424,12214296630),(1425,16926990841650492131713038),(1426,1121523865061171369),(1427,1008928924628164761),(1428,75264561540083570320007348),(1429,1914091971019546672),(1430,116009685147786),(1431,59),(1433,1753174),(1434,648596970684858415),(1435,123160268906649),(1436,1826902),(1439,4783645974150261555603539735191692991998959630),(1442,8412728729037172129949),(1443,122105197422654854925770786),(1444,999914579554689183),(1445,102816485294234),(1446,869287647553724561),(1448,133605831155925),(1449,8781442908838572466311),(1450,8892402596458196713614),(1451,87421443268750),(1452,8892402596457726746766),(1453,1013412731167154318),(1454,1585388571379564576),(1455,122059884806282),(1456,999883789806231690),(1457,1121529913046163637),(1458,869295894964723857),(1459,869297544634892342),(1460,5829873742162616893457),(1462,4827785482278861670450123736801302),(1463,105565130162332),(1464,105565130203292),(1465,873796744135131270),(1466,8966135548799832473746),(1467,133605831139506),(1468,133605831139509),(1469,8966135551548611543186),(1470,71939609536631984769859759),(1471,2398342468351690014751),(1472,968376734960574611),(1473,7932816107608877383704),(1474,69823878766432928203858114),(1475,15369437304),(1476,11031603344631304355874),(1477,116009148244110),(1478,599230082293228958457462407307),(1479,963870386017198219),(1480,86871082655759),(1481,1504258906229702670),(1482,10469466140),(1484,1008885488952279121),(1485,16643981371),(1486,31133086873864435977625614),(1487,12617969311018801094687),(1488,106114214731921),(1489,15033909344),(1490,12987070831177165439005),(1491,26296202859679909463449614),(1492,134156727894231),(1493,1504264404458881038),(1494,463045192032744552131226501151),(1495,8412584591307564245127),(1496,564559297937638673671957897362),(1497,837768498281513018),(1498,102816283967647),(1499,8191142586633432539271),(1500,55012618834602977764950150),(1501,71939498793112749145948328),(1502,1121530463808938168),(1503,810742502202261534),(1505,824256600088977543),(1506,1117026313418776754),(1507,7084337941660231131200),(1508,7158151948349799022735),(1509,7084391984856363483200),(1510,102816283992218),(1511,1071958978312134825),(1512,999886538719502471),(1513,833262149740863630),(1514,1585329197751664672),(1515,9003105614084372316335),(1516,5050916750347700484649892280025264),(1517,8191322730618527391891),(1518,788217355763310608),(1519,8191142586083341156487),(1520,8191322738864864575623),(1521,968376735967305887),(1522,968374537145409671),(1523,9187505475537685807239),(1524,1121528813870317752),(1525,7932924197847889485967),(1526,16175194339),(1527,31133418919791602235080726),(1528,55617118610871343442477204),(1530,1121502421899878560),(1531,8966158054153451397289),(1532,549710667370013839713662861458),(1533,8781442908838773792903),(1534,6494042137350181625991),(1535,9187582064218269352060),(1536,8412728724089973784721),(1537,1071953480082710663),(1538,12282405030),(1540,238048629882912),(1541,1121528814205984944),(1542,12483543070),(1543,596756016009306079611686912194),(1544,55617339503364286944903199),(1545,9187550532427431927977),(1546,102265185607710),(1547,1121502422369714342),(1548,1121523865061171383),(1549,569521333742904006832356163752),(1550,1117015867252736089),(1551,1589796509132775446),(1552,134704335896755),(1554,131955691233424),(1555,1008889886528970839),(1556,1071953480082833547),(1557,8929061902373466046630),(1558,941344690761965702),(1559,869287097663725598),(1560,596756016009306069164849627289),(1562,1121502422503882858),(1563,1008892086759727135),(1564,8560298174177856389209),(1565,71939461899624601726845095),(1566,15503966383),(1567,122059884806237),(1568,8412728714191080497306),(1569,564568668182809485254904529056),(1570,1117026313418735794),(1571,1288055334098952214),(1572,1288055334098952218),(1573,1008925627905581208),(1576,79173159493713),(1579,14362820694),(1580,132507124932784),(1581,126452159406151),(1582,101167351849095),(1583,8191178615430451536019),(1585,7084252339176946802713),(1586,8191142586633432572043),(1587,8781564506578871468171),(1588,8191178615430451511449),(1589,9003105614086855344295),(1590,136904768422069),(1591,1117019159009247337),(1592,39549157744366023161490262293113553030),(1595,15503990959),(1596,6715326496793754263686),(1597,123709823729818),(1598,71939498851665591682850984),(1599,9150679559526753444023),(1600,74962366757984531475931303),(1601,73450729886136926427553966),(1603,124806650757288),(1604,8412557571359201657000),(1605,564559297457987292910505246854),(1606,8412526040113757872262),(1607,14027415690),(1608,15235530927),(1609,1094496769738989703),(1610,123615100178952994481725446),(1611,123709152641178),(1612,1932092074401251350),(1617,68915893003520062491336849),(1618,1094477526137757831),(1619,136903225057464),(1620,75263934283211826116313222),(1622,5829819707764255350814),(1623,1040432681274720431),(1625,1294366),(1626,616567288468406001388272124073),(1627,71938244446040934288015515),(1628,9187568546823726858409),(1629,1013416030842986649),(1630,1094498966815826101),(1631,122608969900166),(1632,98967590600810),(1633,824254950418882710),(1636,9150679534237381918888),(1637,73449364818067722708861100),(1638,102266662387880),(1640,1982650),(1641,16175194158),(1643,564555065922452715531917860897),(1644,684626314707345437),(1645,7896044219949998620695),(1646,1008885483583037465),(1648,9150620988537844391975),(1649,1094500068206264470),(1650,133605092892873),(1651,34155733486820580227538966),(1653,11437373169657520111647),(1654,1445681321056919578),(1655,8191075032088930541703),(1656,1441214007527989280),(1657,1441187618577702937),(1658,1121523315305357481),(1660,1008928918520389655),(1661,16711983320),(1662,16644989123),(1663,1099011913835569335),(1664,1076485117055426698),(1665,8781442908838773768327),(1666,1013416029702013070),(1667,601707776203341080061535600794),(1668,123315045737123898500644930),(1672,7895909093815544946774),(1673,8191075032089131884683),(1674,1121530463808970936),(1675,1121530462734844057),(1676,7895909072372517560347),(1677,564568668182714883271296229521),(1679,1071953480082833423),(1680,16175055023),(1681,792729753094307879),(1682,616563056637872157412197679264),(1683,136905372803299),(1685,123709823795354),(1686,616566985757479887895810031776),(1687,68917073752787108832157841),(1689,869291496448450713),(1690,87421510402190),(1692,950361788171845811),(1693,7896026205551489368087),(1694,1121530462734917785),(1695,9150679559526484951190),(1697,86444985328445285539766286),(1699,616566985941803192001534238888),(1701,2031736),(1702,1441218405574565920),(1706,1490998),(1707,37783396393906147640672288),(1708,136345952133207),(1712,12987156414414096891936),(1720,29319698112917294823948302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576214,get4 s2576214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b458186131855 0x85c2e584fb0c62 0x1b61b4897f0c8e 0x296c17986351059) (w 0x10b42da85a91766 0x3cc41582ad00da 0x6cc323883113a2 0x1f61b482290f8e)) (q (w 0x22d42168a1715a9 0x18f431c88b100da 0x1f460889d1055a 0x1f1c323827d0452) (w 0x1541b4897f0366 0x2cdc014804706d2 0x17e43ff40298002 0xe044d440478366))) (q (q (w 0x18fc454834d074e 0x11c59081b301ee 0xea2023cc570f8e 0x21426a88350096) (w 0x1efc40d88230366 0xcf41ec86548097 0x63407280f501e2 0x1b633088eb0316)) (q (w 0x1afc2cf84930c3d 0x235c22184450be2 0x1b437b871f0aa6 0x191c1a08353168e) (w 0x6cc042896309aa 0x286c46b407d855a 0x1adc46589130c46 0x20ac03e83a70d66)))) (q (q (q (w 0x135402582ad056a 0x1efc40d8823105e 0x2dfa025c1b30c8e 0x12a03ec7c70366) (w 0x2f2053c7c71736 0x14206ec4450926 0x122c24984b107b6 0x154c22287fb0a62)) (q (w 0x1b8c37b871f11ae 0x196435d806d0dfe 0xd041a98b470cfa 0xac415782b509aa) (w 0x1460d9808512c6 0x2cfc46b80dd0aa5 0xe9c46686b71226 0x2144b184d500a2))) (q (q (w 0x1f6c42a88870366 0x29c03e863f0c72 0x315c01480470096 0x182c2a487c70002) (w 0xa6348832e8003 0x32ca023c06b015d 0x1dea000c0010a96 0x71c397404b8c8e)) (q (w 0x18543164051837e 0x7a036c36f00d7 0x229200fc6cb1272 0x188a03ec8b10c6e) (w 0x60a053c34d09aa 0x4c37540af8856 0x1c5206ec00f0012 0x35418940f384aa))))) (q (q (q (q (w 0x180a06ac6010c06 0x3452091c6011a72 0x326435341318c2a 0x55e197847502a7) (w 0x1e0a0c1c5fb0c55 0x44774229834e 0x9560aa87c28003 0x2b8431584fb15cd)) (q (w 0xabe31a889484fb 0xac61c68391133d 0x2140d381450315 0xb8e41487af0f22) (w 0x18fc3ff82bf0f41 0x25ec3a642e785c6 0x25ec39d42ff9136 0x246417f863f104e))) (q (q (w 0x152462b82e70cee 0x2e6c41742ff9722 0x69c0d8872e864f 0xcc451082e68663) (w 0xd6e6068b910e6e 0x1d34437807b0d29 0x1ec21c0c8111136 0xc54301439d995a)) (q (w 0xb6c1708ccd0c2a 0x15ac0988c86876b 0x2b7417082db076a 0xc8c30143b586ea) (w 0x33341e4c3150773 0x47462243d98ad6 0x191c01a83c90aee 0x130425c8136806b)))) (q (q (q (w 0x1a7c46d82e687d7 0x315c606833107db 0xc8c190860507d6 0xd46438399062a) (w 0xb941ec854b1722 0x1f1c1d9828305c2 0xd60008171076a 0x2f1406a857b0239)) (q (w 0x18dc61b43d9990e 0x23ac48982e30aae 0x1354311871f0e3a 0x152462b8327181a) (w 0x17ac221859f0a96 0xb6c1cd82890bde 0xd041b8836b07b2 0x432383b5006a))) (q (q (w 0xf2201ac1710f8e 0xec41cf842d1a4e 0xbfa1d8c1df0c8e 0x67c0b883b10db2) (w 0xd40e981e903be 0x315a17fc7c70002 0xec65c8854907da 0x77c0f481d305fe)) (q (w 0x1f1c0008035033e 0x18545de83c8806b 0x2b7417082db0fd6 0x18dc48442ff86ea) (w 0x1cdc1c083b58c7e 0x1f1c1d18ccd05be 0xe061cc8283055a 0x2b741418b4d1999)))))) (q (q (q (q (q (w 0x251c07b8d5487d7 0x1cdc606824b0362 0x944266859b07ae 0xfac5528b170b62) (w 0x2b743238c570702 0x152c1cc803506ea 0x974666424b8002 0xa0c1cc824b120a)) (q (w 0x92e000837515ba 0x2a605580a9086d 0x2ae31f86371061 0x12cc37188eb05c6) (w 0x2a409980e505c7 0x2b6c2a585150a1e 0xf0462b84cd08ea 0x2a9433c862d0c0a))) (q (q (w 0x185418a83210792 0x1f1c125839f0426 0xa0c2e6897f02e2 0xd4000837515ba) (w 0x12ac251813c8153 0xdc41ec424b8c36 0xe061cc83b30736 0x4ca1ecc39b1999)) (q (w 0x82a1f5c13d15d2 0x10dc03483d507c2 0x5fc06486050a2a 0x37c06d817712d2) (w 0x48c2b5859b07d6 0x92c10a83990c8e 0x97412884710132 0x17341ec82df04b6)))) (q (q (q (w 0xe6467e839b04e2 0xe041d680010702 0x30dc3db40c98002 0x48e59087fe81bf) (w 0x2cc25a87f314e9 0x1a9c11f809d0dc2 0xc4c1958007001a 0xb8c23a860505da)) (q (w 0x303426a812301ee 0x191c06a856b064e 0x2dd206ac3410f8e 0x2742cd800d0ad6) (w 0x2dc012823f07ce 0xf442df846b0166 0x35447e849d079a 0xd6a04ecc570c8e))) (q (q (w 0x2ce3e3832709aa 0x275c1cf82870139 0x27662b80b30766 0x48c26a80f705c5) (w 0x181423a8327181a 0x1f1c1cf83150646 0x2cc5a6809d05b2 0x462b854b0192)) (q (w 0x152401a80a902e2 0xadc3218754813b 0x1bb42f285df0aaa 0xb9c33b8671130a) (w 0x167c5c8873700fa 0x315c1ad84cd15c2 0x7a40e983b10a92 0xd404e819f03be))))) (q (q (q (q (w 0x1f8a01ac7c70002 0xf3c1e9857708da 0x24440268016813b 0x2400785490a5e) (w 0x32cc06e8cd70026 0xb84172838f16ce 0xdd44bf82ff15ba 0x42a583930722)) (q (w 0xdc408e8cc8809b 0x2a63238c590766 0x321c622809d0239 0x191c05482e105ca) (w 0x41c8838f009a 0x2a60018b38809b 0xd40b88b270099 0x2ce31b8cc0809b))) (q (q (w 0xecc1c883711216 0x145c1c640c9871e 0x321c4cf811d0c0e 0x1df42cb82c081ab) (w 0x1bdc47586471666 0x13341c983310aae 0xb7c12e873715c2 0x25fc064838f01aa)) (q (w 0x152c1ba8cb30722 0x18dc3f540d58a92 0x171440841779982 0x23ac4c282bf0582) (w 0x1a7c37b86f100fa 0x2e4465983311666 0xe4c0bb82df0e6e 0x324156854b071e)))) (q (q (q (w 0x5c401a804d01aa 0xe442a480010f8e 0xd405480350002 0x88a01ac60b0c8e) (w 0x1b9a026c21d0026 0x18e445540c983d2 0x27206ac0ab1052 0x2da4398409d8c8e)) (q (w 0x94419e417f8662 0x74c08083b3154a 0x424599422386c2 0xe3c0268257067a) (w 0xecc1c88003085a 0xd84064809d0c8e 0xb841c7804c8007 0x32404e800305b6))) (q (q (w 0x354000803506c2 0x328c51f871a8007 0xecc02a833b070e 0x26040e981010446) (w 0x5da02ac3610726 0x7a45a6838f0722 0x1e242978ce6813b 0x394084887110ee)) (q (w 0x191c05483b282ef 0x1d440bb40a986c2 0x2b3c19e833904fa 0x32cc175825d04a2) (w 0x2740bf86470722 0x15405483610726 0x1f1c01a80d50006 0x22d2000c60b0002))))))) (q (q (q (q (q (q (w 0x28aa001c63d0c72 0x68c3c540358a5e 0x27631c878080ab 0x1d82054cd19103d) (w 0x1d620bbc1b3035a 0x1d5a111c1b3038a 0x1dda11fc1ad034e 0x8fe11f87590372)) (q (w 0x92e4cc844d1441 0x21422681451445 0x96e3ab876f0ebe 0x3ba054c0a91891) (w 0x350c14942718496 0x155a13ec66111d6 0x1d2406042c18e6e 0x1d5c0e1872e8183))) (q (q (w 0x26643db42e399b2 0x152460e42e78eea 0x2a43d342eb8a9e 0x344443b40a98a92) (w 0x23ac05442ff8a92 0xc4e17f85530dee 0x18e43d089990ebd 0xcc637b88eb05ce)) (q (w 0xa2c00082eb0626 0x26643ab435b8a9e 0x4173852f0daa 0x1e5a1c0c54f0516) (w 0x14bc04e43b18a5e 0xf4e2a980ab1156 0x1d0a1f0c5490f4d 0x1e4a1f5c44f0a92)))) (q (q (q (w 0x92c1f6c8b10a5e 0x28aa12dc55304b6 0x10363db87b10daa 0xa2c5c8827d04d1) (w 0x135c43b42698cc2 0xec445b427d8eea 0x340658af68763 0x46c3fc83d10932)) (q (w 0x18ac2d784bd0a0a 0xcec52d8a8d151e 0x96a20cc3150646 0x191c189855715d6) (w 0x96e2a7828b0002 0xd63ab80350edd 0x135c43882ff1455 0x4e201ac27d006a))) (q (q (w 0x184c389413982d2 0x4e42aa83d50a5e 0x17bc559844308c2 0x191c2a4827d006a) (w 0x2a3c2a7828b0002 0x7cc4bf825b099a 0x153c14580010766 0x103436a8a4282d3)) (q (w 0x5a632381690f6e 0x26643ab81450ebd 0x23ac0548c0d1892 0xa2c00081690dee) (w 0xa24141839b0a9e 0x44bf8419009a 0x1e02054c54f0516 0x181400188310a5e))))) (q (q (q (q (w 0x154c256811b019e 0xa2c00082eb0626 0xcec546835b0a9e 0xe1cc83150646) (w 0x41ad82eb07a5 0x33341cd854f0516 0xe054800302d3 0x15ec38586351121)) (q (w 0xe4402687eb190e 0x28ba001c003071e 0x321c63f80a98c6a 0xd8c0b483910fd6) (w 0x1da2001c00306b2 0xe64617839b035a 0xa2c0008003047e 0xb8404140038a9e))) (q (q (w 0x2fd20b4c6470107 0x20a12dc2df03c6 0x191c2ab82c10886 0x260c05588a68107) (w 0x15242908505081e 0x30840be86470a9e 0x30643158bf50946 0xcf419d825704a2)) (q (w 0x31240c6813f01ca 0xd7c2a7828b0002 0x2ae12d8b910726 0x2ac37a839d04d1) (w 0x191c04186f711d6 0x96c1c9835f0422 0x2aec29040838006 0xf82055c7371232)))) (q (q (q (w 0x19dc0c6875909ae 0x5cc0728c210156 0x2fd419e833902fa 0x306412e82570b6a) (w 0x404184cd151e 0xe4c1af854f0516 0x20e001825b1722 0x12cc23a84270a41)) (q (w 0x3940c686750dba 0x78c19e8b9107d6 0x95c2d685b702e6 0x191c17085f10766) (w 0x110c001835f042a 0xbac2a985250aae 0x153c14580010106 0xb7c0f183b28157))) (q (q (w 0x96c05582c084b7 0x20c175800306be 0x20e2a7828b0002 0xcf410f83830529) (w 0x6340c580e519b6 0x20c37b866111d6 0xe4c2a7828b0002 0xc1af825b1722)) (q (w 0x20e1c98c0d0a92 0x94412e8acf1651 0xfb2055c35f0426 0x155c226844302d2) (w 0xe0417f41698aa6 0xa56173887684d3 0x39465c83190679 0x2145d6818d05f2)))))) (q (q (q (q (q (w 0x23ac624813f0dea 0x85432381690dee 0x20c1cf8cb306be 0x5a600182110426) (w 0xd404285810679 0x5a461c82570b6a 0xd7c14580010a92 0x153c00180831966)) (q (w 0x2b3c0728af4806b 0x167c12b85ad067a 0xfb41af8647156a 0x1a7c33a88cb0dba) (w 0xbfc1d882690886 0xe7c2a98557089a 0xc10882130106 0xa2c000803505d6))) (q (q (w 0x26643b840358a9e 0x18d45d682f910e6 0x4fc2a4829506be 0xd437b88eb1892) (w 0x84c041839f1966 0xa2c00080030422 0x113446340358a9e 0x20e2a785530aaa)) (q (w 0x5a60d881c30eb1 0x5a439881ad0e59 0xd411f825b02d3 0xa2c000800306be) (w 0xe477854b0a9e 0xce419d823d0235 0x1b9c05d403594b6 0x1134122809d03c6)))) (q (q (q (w 0x2ee2ab852f089e 0x2ec1ac83d90139 0x494198409d8a5e 0x47204ec09d0177) (w 0x6b46174245970e 0x276092809d047e 0x27604e80bb0aa5 0x27604e81ad1829)) (q (w 0x25ac45887df18b5 0x2ee0d680850496 0x35c204ec09d0f6e 0x22b212dcb910e6e) (w 0x9a626b81ad0496 0xd42c88a690025 0xbe45678afd0722 0xd6324836312fe))) (q (q (w 0x46c00680cb13f9 0xa5617c8ca50676 0x135c1d180030139 0x6b43ef8270813b) (w 0x9c61d1800309ae 0x192457e8bed18fd 0x92c03e42c18fbe 0xc16084d7035a)) (q (w 0x2792125c28b0746 0xd412542c18056 0xc09284ad013a 0x9a204ec28b0746) (w 0x2145ce424b8c6a 0x92c3ef8635113e 0x6b41d180030176 0x27604e80bb89ae))))) (q (q (q (q (w 0x92e413863f1135 0x1744042896b07b6 0x9a413885d684d3 0x192426b81ad0516) (w 0xa52134c3a30006 0xd7c25681250516 0x27605d8269013a 0x29241ea862515dd)) (q (w 0x2ee2bd83e91622 0x186c39183d1141d 0xe6c09c81f30176 0x11fc2bd811d13d6) (w 0x296c1798c571752 0x2ee3ef856b0a9e 0x14940c488db0105 0x181a09cc51b027e))) (q (q (w 0x9a660b81f38b22 0x22e20c1c5870305 0x132a138cc190b1a 0x1662173c33d0b26) (w 0x9c43128337097e 0x11fc13481831752 0x7ce0f9833884d3 0x150209cc1390a45)) (q (w 0x133412d81e30942 0x163c68341e38a9e 0x283c0f188b907be 0x27ac09c841300ca) (w 0x7cc179811d16e6 0xb9c072826919fa 0x315c23f8a9312ea 0xc14586490bae)))) (q (q (q (w 0x307c04141e38746 0x2d4453c40838a4a 0xf442538a0e84b7 0x2ec0f1427191fa) (w 0xc09281ad013a 0x143205dc28b0746 0x1fbc1ef806514fe 0x2a4c67184cb098e)) (q (w 0x18142b582fb0666 0x11fc4ba82710c02 0x153c05d836318ae 0x27409283a30006) (w 0x147423f8c568177 0xecc1cf817302fa 0xd7c108821305c2 0x78e04e8c5682e7))) (q (q (w 0x2dcc03280830a39 0x394134813919fa 0x175c54982e703e6 0x11fc1af828b0c92) (w 0x5cc0f183a30006 0x4941d180030176 0x2992032c09d035a 0x332a041c2131902)) (q (w 0x9a452d409d86b2 0x192417c8363006a 0x31141c88c86806b 0xbe41c780350177) (w 0x31fc2c8856a806b 0xbe419d89e506c6 0xd632480350273 0x15ac504847f0529)))))))) (q (q (q (q (q (q (q (w 0xd41af8a650466 0xc145806505f2 0x1faa01ac1250746 0xe4460d40658152) (w 0x5c20b9c36312fe 0x11346b84035806a 0x102456f41e3810a 0xbc459485bb079a)) (q (w 0x32d2134c36314b6 0x175a138c35f0426 0x2464542958516 0x10b2173c00f043a) (w 0x84417082eb8b5a 0x9c6138817285f7 0x1dd201ac0351965 0x305a17fc75f0c72))) (q (q (w 0x27d2189c0130402 0x1d3218cc033097e 0x16a460c43318192 0xd601a88608667) (w 0xe3c0f9800f1659 0xcec5c386490722 0x7ce567823305f2 0x35401a836102e2)) (q (w 0x20a19bc3a30006 0x95c1d9812f1832 0x2b3c57e8c830676 0xd8419b828b05f2) (w 0x14721adc0d5006a 0x42431689b10c8a 0x305c19e8387025e 0x84c0558a770766)))) (q (q (q (w 0x25fc138898104d2 0xd841d180030516 0xd41ad87d101aa 0x16446224109866e) (w 0xbe45678649071e 0xd41b0817104d3 0xc06a81090c3a 0xe3c05d42718746)) (q (w 0x2bf205dc2f90106 0x187414582f90106 0xd41b082710212 0x37201ac17101aa) (w 0x309c43740dd8f1e 0x21c0b081988213 0xcde088870284e3 0xcf65f581150335))) (q (q (w 0xf2c653898f0be5 0x320c2da89490a0a 0xd8c0b98391182e 0x31143ee81150202) (w 0x1f7c1c78bed0272 0x324a09cc2f90c92 0xa2c3f6435b8a92 0xe060818b8286c3)) (q (w 0x33e21c1c57707fd 0xc944b7439d8a86 0xec62e885aa864b 0x9c21e9c1cb1a25) (w 0xf1461842718a96 0xf7e2ea8b7c87b3 0xcf21f0c5b51a8d 0x1c8461d433d8a9a))))) (q (q (q (q (w 0xfb61e68bd887d7 0x8d21ffc1dd1a35 0x238c5834235835e 0x103610c85ca8813) (w 0x29da20cc3631651 0x1534487442792fe 0x10d60e68a288857 0xfb21ecc3cf07b1)) (q (w 0x316421843c5878a 0xb7616e840c87db 0x2e32206c44f1725 0x4e40b8443180c2) (w 0xe8c001803501aa 0x175a09cc28b0a9e 0x10de324861d03e6 0x10dc134856b1889))) (q (q (w 0x5c41d782f9071e 0xe8c00180d50272 0x42c10141398516 0x8141c642698222) (w 0x2c7c015843104d2 0x58c4718199032e 0xc01a80d50272 0x320c1d944318746)) (q (w 0x10c405d861d03e6 0x3541d180030516 0xe4404e40038272 0xc21882f9013b) (w 0x27419d400381aa 0xc08a817105f2 0x175a001c03501aa 0x11fc5574035847a)))) (q (q (q (w 0x7ce3c287548273 0x2ee0b880bb01a9 0x2e4a218c08512d5 0xefc30044379232) (w 0x11161e987ce8883 0x1d62230c1a90e5d 0x6843cc4467944a 0x28642b3446d8f6e)) (q (w 0x119c0d0846088e3 0x158c27c8ac888c3 0x240078312890f 0xe3c055821d048a) (w 0xa0c1b1897f0c3a 0xc4e2288b928157 0x1db21dbc3b7108d 0xf7a248c86f09b6))) (q (q (w 0x127611c85d512e2 0x5fc3a280550f51 0x221426a887680ab 0x12860d0878a82ff) (w 0x12ae3db80790ea9 0x12be2758ce50acd 0x277225cc47f0a35 0x117c4af8c01138a)) (q (w 0x12f6144898c88bf 0x1cc225fc7f714b5 0x11842338777036a 0x3740d08bbe88c3) (w 0x119e23082d90ed2 0xf6c260c44d128d 0x137616683b2898f 0x267a271c0031745)))))) (q (q (q (q (q (w 0x316c4a3450d84da 0x5dc11187a28a23 0x70e0e1873c8a2b 0x5ee05a817b0161) (w 0x14665e381c717b9 0x1c845eb83231889 0x2792293ccfd05f2 0x1ada295c2f913aa)) (q (w 0x19044fb45319382 0x1e0c0a882548a73 0x9565e587a3034e 0x14ee1c68267132d) (w 0x15ce0af81550eed 0x56e0ad814d0dd5 0x298a147c28f0751 0x148c28f84750a4a))) (q (q (w 0x70e0e187608b03 0x1bb2114c2290f45 0x6cc3bb45939612 0x1b02114c229037e) (w 0x9540a885978366 0x165c3e141518452 0x16ae04888fa8b2f 0xa922d6c9e902e1)) (q (w 0x256c20a45b78456 0x34406986068b7f 0x71c0e2872c8b97 0x57c0df815a8b9b) (w 0x5540a8415b84aa 0x6f439e41518452 0x1432028c0510f06 0x55615482ab04b2)))) (q (q (q (w 0x146a12ac26f0719 0xeec261450d8826 0x15e42f445d7877e 0x59c28f45798aee) (w 0x143450745db8826 0xc961928d3a8a1b 0x1c0a2eec1bb0e59 0x2f8c1c645e58226)) (q (w 0xf4423e8a0e8bd3 0x6dc0e0872e8bd7 0x4360868b148bf3 0x6722eec5dd0ead) (w 0x175c5c2460d971e 0x76c2b1460f9172 0xfee1fd84c28c2f 0x177230cc15f13dd))) (q (q (w 0x254c40045dd8bf2 0xbc01584c88c6b 0x6bc0d2872e8993 0x1d9c66e87a88c73) (w 0x6cc41e416982d2 0x71c3a6463b90fa 0x190e31d87ae8c7b 0x1e0c3b081a10f45)) (q (w 0x19360d587568c8b 0x196641e81c50ed9 0x230a330c1ab1065 0x21f2335ccf301d2) (w 0x7043a2463d8c7a 0x159a2e6c5cd0ece 0x1624300467988ca 0x274c5fa45898c52))))) (q (q (q (q (w 0xe643f5467d86e6 0x69432646839742 0x13761b884dc8c9b 0x21f2343c465148d) (w 0x6943d446598cb2 0x8a611488370f16 0x4d21d8c2d70761 0x1942348c0db01fa)) (q (w 0xad41d2435386a6 0x17340e18836874b 0x19460d180168387 0x2fd233cc1ef0cf1) (w 0x1864396469785be 0x18660db81bb0eb6 0x1bac2b989ef0bf1 0x15ce0c286190eae))) (q (q (w 0x17e63ac81b70eed 0x44c0cd808b0bb9 0x15ce5c085450ae6 0x1776322864d0bf1) (w 0x5ce60c85b502e5 0xbaa2fcca8b17f1 0x2d4a175c5d10422 0x23e43cd46198476)) (q (w 0x5342a6898a8c8b 0x1a761e9875a8c9b 0x9ee2ea822f04f5 0x311a34fc5d51825) (w 0x9bc10146bb81d2 0x1b1604288fe8d87 0x119623281d90acd 0x1cc236ac6650d65)))) (q (q (q (w 0x1db2373c7770376 0x33c2374c89b11a6 0x18e437346f39182 0x2f9408782028c73) (w 0x5543e3410f867e 0x1bd62da8b248dcf 0x1e7a220c3c10881 0x226a192c765064a)) (q (w 0xbcc12246ff87b6 0x1c4e4e785f28e07 0x12da38ac935096d 0x29bc507471b87b6) (w 0x303c2b083d10bce 0x179e2a1892b19f6 0x63238ec02d0485 0xb0c483472580f2))) (q (q (w 0xf7c3e3472780f2 0x33c41d38341055a 0xfb42b343df8752 0x18b42d98b0087db) (w 0x174c5aa45b38c62 0xa46148818c8e5f 0x21447a473380ee 0x23cc36a81288e77)) (q (w 0xa142e88a148dab 0x2e40c442859512 0x159205cc0e70252 0x5e409a40e79392) (w 0x14c447941798ac6 0xc442298a608a63 0x154c2d185390926 0x244c31186210aae))))))) (q (q (q (q (q (q (w 0x1b5435986b71196 0xc4615a835511e6 0xc3a249c44d0e11 0x65a187c6c707e6) (w 0xadc45f43f383a6 0x168e0b1851e8a73 0x33fc390831f02a9 0x224420431f9412)) (q (w 0xbdc065838c8dab 0xbde17b833b0197 0x1672384c16516c1 0x5f428f459d8baa) (w 0x1d0e30487b28e7f 0x2dbc5b882111771 0x1d404286e68e93 0x300c0ce46e78c8e))) (q (q (w 0x3c0048c708ea3 0x98413f899e8ebf 0x267a3b2c62d0636 0x16521b7c37706de) (w 0x18d23b7c5a90ba2 0x30042b2463591c2 0x175c424477183b2 0x19ae0d5866a8eef)) (q (w 0x1de626d80eb0965 0x2523bdc1ab1495 0x1df64be822b1852 0x158a3bfc80d18f9) (w 0x2d1424347898a6e 0x150c1ff478d87b2 0x28e05180ae87ff 0x2b4132806f13c1)))) (q (q (q (w 0x2b625480e280df 0xba2057c31b18d9 0x1832174c213042e 0x1412254c27310a2) (w 0x170429c460d8002 0x19dc4c286930bc6 0x150c00045c1856e 0xa9c38e82a48f2b)) (q (w 0x238ec26d0506 0x21414847978a8e 0x1a1e27f86868523 0x282c2f589ed07a9) (w 0x7843c645eb83de 0x1e862b58b628f1b 0xee617a8bed0771 0x1b1a3d3c9c90ac5))) (q (q (w 0x2872267c4cf09a6 0x1b1a269c6af0e2e 0xc02223c44b088e 0x155a180c48108fe) (w 0x26bc121444b89ae 0x118c4e442438556 0xae415e83528557 0x21aa15cc3a9074e)) (q (w 0x295a15ec45508b2 0x15ac50443539392 0x9bc5678239165a 0x5de0bb883688b3) (w 0x173a231c7230a39 0x2ac1d944818512 0x191c63e40ab86c6 0x27cc20180b08f67))))) (q (q (q (q (w 0x164039440387aa 0x1fd202cc0b5016e 0x1f145af40b58846 0x11aa3dec00d02ca) (w 0x73c4f6446b9426 0x1f160b1808e8f83 0x1f2e1a581ab1645 0x14ec09f86f30315)) (q (w 0x24e454d453b856a 0x1f3662387c68de7 0x1f4607b8715057d 0x1f8628f88df0a45) (w 0x46a393c1af0e4d 0x51a3f1c4ed1a2e 0x4720a3c7c70006 0x152408d42cb8596))) (q (q (w 0x1fb62a187e58002 0x5da3f7c1ad03c5 0x14543b387a90356 0x1dd462d843082ef) (w 0x22143db827d10ee 0x145615a85c48863 0x22c43ba89d90ea9 0x1fce2a5899a8fe3)) (q (w 0x1fd645882b51089 0x21fa3f1c7e30c59 0x16da3fbc7371732 0xbe43238065059a) (w 0xe441c2814705e2 0xe3c115804c828f 0xbdc133873a85e3 0x6443e38cb30fca)))) (q (q (q (w 0x13412883b3033e 0x2a341c882f1071e 0xcec0728339043e 0x1c2c054404d828e) (w 0x8541c8821b0aea 0x136026857b1132 0x15ec10c870b00c9 0x1341af83590aea)) (q (w 0xd7c1d687b280cb 0x21e400187b88153 0x2a41c8835f06b2 0x2e92026c04d00ca) (w 0x13406a406591b6 0x67c16c83b28153 0x6461b38bf6828f 0x213c68a84fb06f1))) (q (q (w 0x85c2e882dd0c26 0x2a5414242518422 0x114421f42d98432 0xbc603c873885bb) (w 0xbde129831b133d 0xeca098c35d0261 0xde60f7835985a6 0xeb626b80ed0969)) (q (w 0x323227dc1db1951 0xce41158237071e 0xd8c4bf8391031e 0xb601682c08aeb) (w 0x253a160c27f0195 0x9fc17b85b7990e 0xc6c12982f913d2 0x81c1df8a088f67)))))) (q (q (q (q (q (w 0x340450447b98406 0x3406580cf0582 0xcec3d9833e819f 0x164429547b385f2) (w 0xcfc3d985cb0e42 0x33e17c8007019e 0xbe419f80350c91 0x2f5c6358240806b)) (q (w 0x84c1918c050882 0x1ebc634876c8483 0xcfe0cf81a5036e 0x2362220c1630bd1) (w 0x214483452b89aa 0x14ee042853a8bd3 0x167c26784210bbd 0xd041a186310576))) (q (q (w 0x174c2f847f9899a 0x200e0c783388fff 0x17b23ffc5b50ffd 0xab415a88a50dca) (w 0x173c51b828f0e9a 0x215c444851f067e 0xa3c2a587ec851f 0x1f1c4f4826700ce)) (q (w 0x90411c858b02ce 0x11f42b58485040e 0x329419d821f0f22 0xe5441e870b19fe) (w 0xe3c191831b180a 0x28a210bc171042e 0x46c2a585a302fa 0x9060b883a108fe)))) (q (q (q (w 0xa3e43784910965 0x8cc56783650481 0xe243d9827f1982 0x19c006800502e2) (w 0x147c2a587e4867f 0x11448f45cf98f6 0x2b4c0be824106ce 0x173c4f887230302)) (q (w 0x222419f856b0c06 0x33040b887b310ae 0x1413f8851042e 0xe243cd8067001a) (w 0x6443918520808b 0x11467f8a090ad6 0xe243cd806702e2 0x11610b827f1982))) (q (q (w 0x25242e7855d0155 0x29941af808310fa 0x3403380450006 0x1ecc3cd8cc1000a) (w 0x85c0b8838904fe 0x33b41d340458f8e 0x27441e4083834a 0x1ebc65283410106)) (q (w 0x5940b187910e0a 0x4fc3e3815902ce 0x1160b8804513d2 0x32c041c1670e09) (w 0xe240b88ca50676 0xa8c1418cc08303 0x1c14016823717a6 0xe240c0816702ca))))) (q (q (q (q (w 0x606022821702e2 0x24e467f8475051d 0xe9c46686af0c12 0x22a43b681ab0922) (w 0xd943d7810f107a 0xd0417b835f06ce 0x9bc22c8cc104d2 0x1ecc4f480e504da)) (q (w 0x22240b880450302 0x9ca022c21710ae 0x81c11c80cb0582 0x5c45968a090ad6) (w 0x173c2878648821f 0x321c2c8832319fe 0x5c413f8389001a 0x8cc087826f00ce))) (q (q (w 0x32f42bd899e8303 0x2b3c11981810c06 0x5c4652833b04fe 0x18c42ae85ce8303) (w 0xc1d98a87110a 0x3294567810f001a 0x22f20c8c7c702e2 0x173c0be8ad30a06)) (q (w 0x441d08a590482 0x3cc02f827f001a 0x64410a8cbd1412 0x180c3ee8afd04ae) (w 0x19c0c084bf0ad6 0xe24567810f04de 0x18dc0b8833b194a 0x59c4f440f3808a)))) (q (q (q (w 0x2b3c19d810f01e6 0x2112079c171194a 0x19c435783a7013a 0x21dc3ba81a1140e) (w 0x18dc0b88cb30f32 0x5640798341008a 0x194c08b81050222 0x5c44f480cb027e)) (q (w 0x149a04ec0450c6e 0x9cc3f58d0306ce 0x2ea065c02d000a 0x16dc0aa410f86c6) (w 0x272088c29904b2 0x44406541178712 0x45c18d879b04fe 0x18dc0b88005005a))) (q (q (w 0x2740798335008a 0x32e0678648805b 0x2a02088c5b7133d 0x152c02f80670482) (w 0x42e13f810b04d2 0x45e242847f0235 0x1c8c3cd80670a41 0x1d408b8cff063e)) (q (w 0xe9c3578671031a 0x21140858cb30356 0xd941af8cfd0eea 0x9fc088821506ce) (w 0x274016831b0712 0x18dc0b880e5066a 0xb60798341008a 0x192401a85e70861))))))))) (q (q (q (q (q (q (q (q (w 0x144c28b862706d2 0x28243018d3f16ee 0x8f40d287c70ad6 0x8046598845046e) (w 0x5940b1810f0f32 0x18dc432815902ce 0x1ecc4f280f3008a 0x12ca016c171005a)) (q (w 0x3ac0d58035953e 0xb601680d4808b 0x1e0204ec27102e9 0x68c39e40f3972a) (w 0x42e31c87830f46 0xa2c34082cd0165 0x23e2a5808e8167 0x32cc3a6810f82c6))) (q (q (w 0xdc43b681a1036a 0xe3c0cf87911982 0x1d52088c3930722 0x1dd40da846d021e) (w 0x44431b87991216 0xe3c0cf80b30766 0x1e6a087c3930722 0x45e0b1811184e2)) (q (w 0x1dd40da846d0eaa 0xe4c0cf87991216 0x32cc08b874c82ab 0xdc43b681a1036a) (w 0x55431b87911982 0xe4c1c8838f033e 0x1a3c682411781aa 0x32cc0aac163071a)))) (q (q (q (w 0x1d340de81a310fa 0x3543c88cc105be 0x22140aa87b682eb 0xb7c3aa81bd0346) (w 0x5d431b87990fd6 0xe4c08781170766 0x3540cf838f0722 0x58c3e28110821f)) (q (w 0x22143db87550a86 0x67c0df81a50376 0xac0ae820a8223 0x152c514819700be) (w 0x1dd41ff8754822f 0x6cc0d581af110a 0xe343f581171966 0x1e640ac8395072e))) (q (q (w 0x219444c88450222 0x44608780d5033e 0x45c6598c410c75 0xe541cb838d1982) (w 0x222406a819f02b2 0x43c088863710ae 0x5561388704822f 0x1d342a1894b17a2)) (q (w 0x6ec43e8cb30eda 0x1e440df81a5036e 0x44431b883d022e 0x2212087c10f033e) (w 0x18ec31b88450366 0x45e2a484b88223 0x168a086c54d0219 0xf3c1e241758a96))))) (q (q (q (q (w 0x6462e882fa8303 0x1862100c54708c9 0x151c3e042178baa 0x8f62a58b48846f) (w 0x1772120c76f05b1 0x34384425988ce 0xb062eb8a4884e7 0x12ba16cc59515b1)) (q (w 0xccc0b942f78a8a 0xbee0cf857282e7 0x1d7a18fc59514d5 0x151c3b8421d843a) (w 0xcfe1df85b2866b 0x9421afc5451885 0x151422f42518ede 0xda610a840286cb))) (q (q (w 0xc421c4c3cd08d5 0x15443fc431189c2 0xf3e67d8764878b 0xe221ffc5490c1d) (w 0x150c2f5438987a2 0x10c6166877c8807 0x15aa22cc4ef06b5 0x11fc5bb84cb07c6)) (q (w 0x62459980e50a92 0x117e087817114be 0x21f2232c4f506b5 0x119e2668501174a) (w 0xb0c3e382170e99 0xab45f4807d056a 0x181c23a871a88d7 0x119c235856b1136)))) (q (q (q (w 0x22a42328b3301ee 0xea41d38341069a 0x19c436e86af0dda 0x19ac3b6845f0cea) (w 0x20f445587911022 0x4fc087802d02e2 0x59c0b281f702b2 0x316c25b446781aa)) (q (w 0x15ac303847508d7 0x117c33a86dd02e2 0x3540b3816503ee 0x18dc40b80f7027e) (w 0x1722236c02d08ce 0x1d5415482c3005e 0xab411d82170baa 0x1744216423b8afa))) (q (q (w 0x1fd44b2875504a2 0x8ec3e382b50566 0xb4156846d0afa 0x3540b3816503ee) (w 0x5c42338637108a 0x43c2328b330752 0x117c33886af108a 0xb42338637102e)) (q (w 0x3540b3816503ee 0x1dd211dc171027e 0x1abc422823b19e6 0x18dc40b845f0ce2) (w 0x5940fb802d08ce 0x8ee09f80d502ce 0x1abc11d8d4d116d 0x211440b845f0ce2)))))) (q (q (q (q (q (w 0x43c01684670c6e 0x59c0b281f7027e 0x23f44b6423b81aa 0x14cc4e484070c0a) (w 0x7b42b185670a26 0x5fc26d85430eea 0x7dc0058171099a 0x12b406a816702ca)) (q (w 0x158a128c8b71132 0x119e2a181ed0e46 0x15fc11381e30b49 0x1b5c23b80c3065e) (w 0x1afc1e1868b0e02 0x154c296848b0ff6 0x128c54340c387de 0x30c44283ef88ce))) (q (q (w 0x188412783510eea 0x11d430286090c3e 0x22dc12884b3126e 0x6408781710bea) (w 0x1bb432d88cb0476 0x19d436e83b70ce2 0x59c0b281f708be 0x1e6425680f7027e)) (q (w 0x30e44b80d502b2 0x14d45058aad0fe1 0x2fb431889c70a02 0x4fc303856b0b0e) (w 0x59c0b281f70016 0x5c42a186491132 0x316a127c0d50476 0x94631887eb0b62)))) (q (q (q (w 0x2e7c25b84cd06da 0xe44127846d88ea 0x117c33a86dd01ee 0x3540b3816503ee) (w 0x8ec0618171027e 0x11de1c88be6849f 0x59c0b281f7049e 0x8ec061889901aa)) (q (w 0xfc406b881c849f 0x4a4296848b0492 0xeb454d8a030256 0x2f9c3ba827d04ee) (w 0x226425683b706ea 0x2f52124c8970fd2 0x64467a807d099a 0x181c57c856b190e))) (q (q (w 0x11b40b880d5021e 0x33ac12482778722 0x196c33280f7021e 0x19c437686750dba) (w 0x59c0b281f708be 0x3540ac8799027e 0x221411d80c302e2 0xd0413b4249849e)) (q (w 0x30c12788850492 0x1b7407b823b02e2 0x117c33886ed0cea 0x3540b3816503ee) (w 0x16c437f40c3827e 0x13341b686311982 0x19d436e8b9f096e 0x5c407b813f08be))))) (q (q (q (q (w 0x146c42e874c8493 0x150c4e385351416 0x1f42668bd510fa 0x15ac643819119ea) (w 0x92423a860715f2 0x1bb4005810f0722 0x5940fb845f0ce2 0x222409f80d502ce)) (q (w 0x8ec0b880c30c6e 0x21f40848ba48493 0x8ec23b8248849f 0x22240b3816503ee) (w 0x92606a80c30c6e 0x11d44e586090c09 0x12b40b8828f0eda 0x119c43e42779152))) (q (q (w 0x18841b6c4cd09aa 0x21f21dbc8a90c12 0x2e7c26684d51202 0xfc623a85170a26) (w 0x5c413b83b70c0a 0x22a213bc8a901ee 0xfbc43e436d86da 0xfc4302836d174a)) (q (w 0x22a413b83510eda 0x30c31b87910492 0x19c446586dd0dda 0x43c0b8845f0cea) (w 0x5940fb8159027e 0x30e06a823b02ce 0x2a1c29083d11581 0x5fa124c38d0e46)))) (q (q (q (w 0x22dc39188cd1a56 0x924422834d0c12 0x35408781710c0a 0x92645b802d1aaa) (w 0x193c0b5830511d1 0x2fc027802313f2 0x1abc3388a5f057e 0x21141a683a71352)) (q (w 0x1fa443180f706fe 0x25b420389c88047 0x7b42b185671216 0x219444c8023017f) (w 0x1de43ba40238a86 0x12dc266817f0046 0x8e07b84ad173e 0x211205fc543017d))) (q (q (w 0x1dd413bc0bf1a9a 0x12b4266817f09b6 0x9da1b6c8651132 0x29ca13bc8651132) (w 0x10a4392875503d6 0x176c28f81f70846 0x9dc27f8a191392 0x1214432889901ee)) (q (w 0x23ac15f80750d72 0x92423a80230dc6 0x35406188b7095a 0xb46aa81710bea) (w 0x193a0f5c543021e 0x4ac542830b0036 0x13c07b83510f92 0x18840108a1e8037))))))) (q (q (q (q (q (q (w 0x860278ceb150a 0x2040fb826f0ff9 0xc3a13bc0d50032 0x9dc32a86570e22) (w 0xe343cc81410a52 0x841a688450726 0x22142a985570836 0xdb400d877503d6)) (q (w 0x1c5c52f82bf009e 0x23ac33486a90dda 0x8c37189390d72 0x22dc1248475090a) (w 0xdfc08781710bea 0x355406184ad01aa 0x225c3f48863005a 0x1d5406488b08037))) (q (q (w 0x192c36382bd08ae 0x1e640a08529192a 0x225c3f488630726 0x2af403e40218836) (w 0x17542e9858118b6 0xa3417787fd0c8e 0xea41a1864f065e 0x154c2ab8021108a)) (q (w 0x3dc1bf81710bea 0x297c15f804f10c6 0xb46aa80c3021e 0x3102011c34101aa) (w 0x2fc30a88e903c2 0x8c44285011a2e 0xb46aa80c301aa 0x5c400d88651132)))) (q (q (q (w 0x2842f040238682 0x7bc2e387550bbe 0x1bd433e859f00fa 0x1d52050c6370c62) (w 0x271c29a8a0b0e4a 0x219444c85430142 0xfd409340a18c6e 0x280c2ab816d0ff6)) (q (w 0x195410480a1110a 0x1e643f58141192a 0xd144228909071e 0x8c3ba834b069e) (w 0x24e44c289190dda 0x3dc1bf84b30dbe 0x6c44b87e910c6 0x297c15f804f0c6e))) (q (q (w 0x30c1c6827f021e 0xd0406a802d1aaa 0x133a011c6a90cd2 0x16e464a83d5082e) (w 0xe3c57087990fd6 0x1fa444c88630726 0xe3413f8865112e 0x286256827d099a)) (q (w 0x98c0ee806f02f5 0x1c9447487eb0eaa 0x1ff45eb86310c2a 0xcbc10f828d05de) (w 0xea41a182ad0c9e 0x17d413e80a1108a 0x218c07b84ad06fe 0x13c03a88651132))))) (q (q (q (q (w 0xe3413f8a5f057e 0x1582037c4cd0682 0xf544e48c7b0846 0x18b430a87eb0b72) (w 0x1bc44285430c62 0x43c3548023099a 0x18dc00d88651132 0x9fc0b8847d08ea)) (q (w 0xb46aa80c3071a 0x942011c34101aa 0x1334035838d04fe 0x8c3718b9f096e) (w 0x18dc00d80f70682 0x3554061817108ea 0x1b1a011c0d5005a 0x1dd420b84d109b2))) (q (q (w 0x22142dc81ed07aa 0x133405086310cfa 0x325443288971132 0x218c1bf89090f32) (w 0xe3c3f583730fd2 0x1ae422838d04fe 0x243403e8bd51109 0x155a037c2630b6a)) (q (w 0x140444285530042 0x4a43ba806f0c62 0x1bb4542864f0612 0x1b8c49c86690d52) (w 0x1fac1b9806b0966 0x2114484838f01c6 0xdfc2fa8023074e 0x18dc00d886301ee)))) (q (q (q (w 0x43c52f82bf009e 0x5c423e848508ea 0x3554061838d04fe 0xafa010c0d5005a) (w 0x7da011c9f9009e 0x1ae06a879b042e 0x1ac033873f130d 0x1022037c0d5071a)) (q (w 0x1ac033806f0086 0x1412021c0d5071a 0xda40f481ef0796 0x23a41b98cf50766) (w 0x219444c87eb0086 0x126c02d805f04fe 0x1ac03385230a3e 0x2112021c0d5071a))) (q (q (w 0x1f4021838f0a76 0x1f1c28f84811816 0x43c035826f00ce 0x30c1c6801b095a) (w 0x10e06a802d1aaa 0x1c0068c3d0c89 0x5c4432804300b7 0x3540168d550186)) (q (w 0x35402d81708087 0x7dc01782a880b7 0x175434f83eb04f6 0x22c2017c0d504de) (w 0x1ccc42282b70322 0x1fac01787c7046a 0x1c9c03e406f84ce 0xe3c68a88450143)))))) (q (q (q (q (q (w 0x16c037831b0c2a 0x43c0b880430eaa 0x9fc00d886501ee 0xb46aa80c3071a) (w 0x30f4174404381aa 0xc6c30a838f1a2a 0x1d5202dc0d502e2 0xb3c16888450142)) (q (w 0xa443e3406f859a 0xe3413380f7021e 0x3540168d550186 0x1faa050c043055a) (w 0x9fc07b805b00de 0xe3400d80430142 0x3540168d550186 0x1f1c112873a8087))) (q (q (w 0xe3413380f7021e 0x30c02188a301aa 0x8202dc02d1aaa 0x11aa010c6b911d6) (w 0x7dc00c80210dc6 0x11d4242805b04de 0x3dc021856b0c0e 0x30c1c681711156)) (q (w 0x10e06a802d1aaa 0x133413d8bff079d 0x12dc5cf83d718b6 0xba02dc27f01ee) (w 0x2be42b58c8700de 0xbe06a81710c0e 0x11d401086e300b5 0x1c00c879b005e)))) (q (q (q (w 0x22ac07b8171000a 0x30c1c6827f0036 0x8606a802d1aaa 0x1dd433a86dd1535) (w 0x9bc3e38001188e 0x5c423a848503ee 0x150c44280f701aa 0x14843768b5c805f)) (q (w 0x311c033827d0ce2 0x12b43e3879b0002 0xbc2a1888501ee 0x30c1c680430042) (w 0x43c0168d5501aa 0x9f4373849280b7 0x2b3458b863100fa 0xf5c1f389f5141a))) (q (q (w 0x16c402d822f04f6 0x181c57c856b190e 0x150c4428021005e 0xe3413f80430c8e) (w 0x30c25680d5021e 0x6c44c802d1aaa 0xacc399401b82e2 0x3dc08785e88043)) (q (w 0x10b2017c02d1aaa 0x174445480438b52 0x8941d3889b069a 0x21433888f50d5e) (w 0xe34133827f188e 0x3dc06180d5021e 0x6c31b802d1aaa 0xbc15a807d055a))))) (q (q (q (q (w 0xbe00d8637107a 0x12cc43e8475192d 0x1bb433a86dd174a 0x32ec248405b8ce2) (w 0x33d445484d510fa 0x89444d805b099a 0x3dc256818d11ea 0x19c00782df010a)) (q (w 0x1e441c8838f04ce 0xbc1c9838d0f36 0x355406180d5021e 0x6c31b8889005a) (w 0xe3c158402f8516 0x89403e889b0322 0x8447a8539107a 0x1a4c44480c301aa))) (q (q (w 0x1d3403b818d0cee 0x3dc00d8637005e 0x26dc087802d1aaa 0xb46aa80c301aa) (w 0x2eec2d487a08043 0xd3445489a5085a 0x1abc03e83a70ba6 0x241c33882ad0586)) (q (w 0x3544448171031a 0x193c3388a5e805f 0xd341d389a90d5e 0x17d41828b631152) (w 0x215407b837f02e2 0x1e4017405b8c6e 0xe3413f80f7021e 0x3540168d550186)))) (q (q (q (w 0x18dc41e80210f8e 0xd24113402f8036 0x19544d4832f0d12 0x297c02781410c9e) (w 0xea43578671125a 0x1ac00c82ad120e 0x18143c8848503ee 0x17d41828323072a)) (q (w 0x1f6c07b837f021e 0x30c1c6826f10aa 0x1f1c06a802d1aaa 0xbc3a6883d0042) (w 0x5c42be801b0c6e 0xd0c15d8d0880df 0xe9c03e82c51456 0x1abc37682eb10fa))) (q (q (w 0x241c5af86710a86 0x1ac03a8485031a 0x267c11782cf0552 0x43c0b885d500de) (w 0x221c3ed888901ee 0xe34137827f10aa 0x3540168d550186 0x1d3441e80210f8e)) (q (w 0x1ae00d8637005e 0xe9c1d483c50aa9 0x24e435c89850dda 0x12dc4a386e30dbe) (w 0x311403e887d07b6 0x5ec2e984431802 0xb3c474803b1a06 0xb46aa810f0426)))))))) (q (q (q (q (q (q (w 0x215c44387db1112 0x11f423a883d10aa 0x181c24281f7011a 0x3541c6826f02e2) (w 0x22a43568a5e8077 0x16c5b187910286 0x6401d8cc1072a 0x226c303848503ee)) (q (w 0xbc3a6806b0ad6 0x3dc0878171107a 0x9bc13f801b0c6e 0xb46aa80c3071a) (w 0x6601087c701aa 0x2fd41bc81e9049d 0x43c0b88c45186a 0x1f42017c0b30c6e))) (q (q (w 0xba01dc3db00f2 0x12dc3a689390dda 0x181c23a83db0076 0x43c0b8856b1136) (w 0xe4c3c880f7095a 0x6c31b8889133e 0x30c1c6827f071e 0x1f1c06a802d1aaa)) (q (w 0x22a2017c0190042 0x2e9426684d519ea 0x19c43768c7710fa 0x8bc1548075031a) (w 0x267c059802f0baa 0x641c9838f0f22 0x843e3838d04fe 0x3dc00d86371112)))) (q (q (q (w 0x355406a810f0186 0x152461e4019805a 0x6e0b88b770ad6 0x26ec1c680670f35) (w 0x8600d80d502e2 0x2e9443e84ed150d 0x133425186710dda 0x1e440fb835b08be)) (q (w 0x4fc0b3815902ca 0x355406a810f0042 0x64599847f0c0a 0xbe4558171005a) (w 0x22a44a9871910f9 0x13344678ad7138a 0x147429284a707fe 0x43c017823b140a))) (q (q (w 0xf044a885491aaa 0x18143048b770ad6 0xb400c8b3308fe 0x78c03e402f82e2) (w 0x22dc27687df110a 0x41c4658775133a 0x1334265867501ca 0x7dc1ad83e308be)) (q (w 0x1f1c09f816702ca 0xbc31b801b0042 0x2ddc302856b0c12 0x64599854908fe) (w 0x355406a810f02e2 0x18c3cd4019805a 0x58c1c6817117c6 0x6e06a80191966))))) (q (q (q (q (w 0x267c0fb802704c9 0x189c303819d1716 0xa6414f83230c4a 0x238c5eb87210542) (w 0x5c44a8827f0a96 0x32cc0b1838d04de 0xd2010c0d50032 0x1dd407688450696)) (q (w 0x12a40108ad0804f 0xe3413f854b005a 0x35400c8cb302c6 0x3fc5ef40218036) (w 0x152c13781f7005f 0x293a01ac0d502c6 0x2814242803510a2 0x152c471802115b6))) (q (q (w 0x32cc0b1838d04fe 0x5c44a880d50032 0x74c4f883ce8043 0xd442881990392) (w 0xe3413f80210a96 0x35400c8cb302c6 0x1e6c50285be8043 0x3424280f91626)) (q (w 0x58c2a581710042 0x8606a80191966 0x84254826f16bd 0x6c13f854b005a) (w 0x646598163071a 0x9f4013403b81aa 0x29142bf8b1a80b7 0x1d3444d81091262)))) (q (q (q (w 0x16c31b876d107a 0x32cc2a58c9080c7 0x1be5688cb280d7 0x20f43a682c300c5) (w 0x16c0e586370e6e 0x182c072819911d2 0x2d8c03785d300fa 0x2cb4019806b0b3a)) (q (w 0x12140fb8093033a 0xec23a826f02e2 0x12a40878d551666 0x9fc2a5802d0042) (w 0x32cc0b1801b071a 0x2fba02dc0d50032 0x1442031c89b0212 0x1cdc031863704fa))) (q (q (w 0x174c02d8be716ca 0x394305806f0532 0x67459680330b3a 0x12140fb806b0126) (w 0x152c254803b04de 0xb400d8b330042 0x58c1c6827f021e 0x254406a80191966)) (q (w 0x2d6c474403382e2 0x1ac5b1803303b6 0x12140fb80930332 0x84254826f0076) (w 0xe3413f854b02e2 0x35400c8cb302c6 0x22da010c02d0036 0x9e3ba802709b6)))))) (q (q (q (w 0x3b41d386db051d 0x18dc3b6883d1152 0x7da013c953004e 0x76c4d9802b02ba) (w 0xce06a81631a0a 0x5c43f987230c09 0x8400c8cb301aa 0xcc01a80268077)) (q (w 0xe346aa810f0f36 0x35400c8cb302c6 0x84016801b1666 0x5c401d848508ea) (w 0x12a40ea81988067 0xb4019826f00be 0x58c1c6827f0a96 0x6c06a80191966))) (q (w 0x67407285808067 0x43c3cd885100ce 0x58c1c6827f0a96 0x135406a80191966) (w 0x6c59980211a96 0x19c0330c16 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,106115153797167),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,1458207),(13,1761458),(15,8376917447770183825685918350065698),(16,2039986),(17,3189124992620875076991142087282901426303549446),(19,614082944101132318292899717152),(20,16624574905800796888285198),(22,1499314),(23,8191142586083341181063),(25,1458350),(26,788223953705574546),(29,1720498),(33,9187564047074940289196),(34,26599578134321574636150809),(35,62870046285209169762017416),(37,8523413698179507732623),(38,1008928925031030967),(40,864776900026572833),(42,1008893188419747873),(44,515044718053547161499015979144),(50,10588994101594923728925),(54,1121529912375025817),(56,544755278406032920444406988938),(62,1966192),(65,842258352268427370),(71,788217906391629969),(76,95668115996815),(77,963870386419859607),(78,6862909458781305970822),(81,37887399680271670017446015595208384655),(82,7379494858986439647366),(83,113643491624268673533354039),(84,123160269168823),(85,1121502422638190752),(86,995394484165582994),(87,16712007861),(89,869293696008708268),(90,7564079388915934544008),(92,708186330525489717430808944659),(93,16644579511),(94,307039356319737415769300418588),(96,810742502202146832),(98,4503239689706928515274841466798220),(100,1085473625417654417),(101,1094496767792570515),(103,1094506113641406611),(106,186),(110,810742502202245148),(111,1008893188419584033),(112,1013431975707648145),(115,68917073752780512165380256),(119,16107651184),(121,12483526684),(132,1008923974476578905),(133,864778000343892001),(134,1094493471136538771),(135,1458209),(136,123158187483167),(139,133605428486346),(142,1026919683100868776),(144,9150670557827942441133),(145,12483739702),(152,9187573055923462529205),(156,1094496769671291015),(163,869295894763282465),(168,58035339135439730027274273),(169,1400667318371532822),(170,5903674256201889136746),(171,63774047033422728269185046),(173,58035339139943329654644769),(174,10738720915),(180,1008893188151312417),(184,242),(185,75264524574537829064302766),(186,120959836577951),(187,1008911880251703329),(188,4564091871487704361947860422541448),(191,1008923972597653593),(192,9187564047074537840816),(193,75264598465117808737321139),(199,12550856883),(201,6899802946929194852494),(225,1008911879848984609),(241,34155733468806181718056982),(249,1179664),(250,1292624905967648790),(251,9799024774),(256,1013428676904345745),(257,873792345753075846),(258,873796743799586950),(259,124804368777350),(261,873791246241448070),(262,873793445264703622),(263,873797843311214726),(267,1040428282691068039),(270,71939498793112199188775054),(273,711652310518341665),(276,1008911880251736097),(280,68915671629080378624761991),(283,1013430875927601309),(286,115462278439071),(287,711654513232846881),(288,9187573055923462873261),(289,71939572589095693147291782),(290,6789212565475876470904),(293,15436562534),(298,842270998598467723),(300,54408192786752015330115617),(301,1117026313419038930),(304,136905573990569),(308,7158160953350030549130),(309,10994736881380184383498),(312,87971601719435),(313,122058341277843),(314,102266125508746),(318,963853891463290969),(320,7158165463545855164550),(322,1121528813870252205),(330,131957436235823),(331,55012581810496695578968118),(341,8892357587952935248066),(343,115),(348,960738189015586725192555298833),(349,123616834470152191827386402),(351,10551929453568162258958),(352,8486502191785355919560),(357,72846193157825370428661928),(364,8781695141208057913558),(366,1504264402646474766),(369,702645114417979425),(371,1026919682631073959),(376,819734300642762767),(379,1094498418939207840),(381,557138004341023851702978617377),(383,12483493912),(384,968389930576674995),(385,1089973376486105234),(392,164715609380834053906844411840907626881046),(393,12322934004626560786446),(395,8818512056613516525702),(396,14564253847),(399,8781695141208057888977),(402,963870386419859479),(403,16644522104),(404,11437526296992653131814),(408,8892199939421424664592),(409,9187564043225643098295),(410,68917073743775511530954897),(411,8191178615430451437703),(414,7932924198398517723281),(415,75264524628593670587252920),(425,75264044999736405299626178),(428,869295894897623185),(429,133605160050823),(431,68917073721255315042222240),(432,1080969473349263407),(434,68917073721255861844885649),(439,9187505471138766872729),(444,1013416031379906705),(448,968361341193633816),(449,133606300901530),(452,8855437073259412725917),(462,122601989398551),(466,1441214007528063023),(470,12618009843414642122777),(472,1085494517279613073),(474,10536968256),(476,1094507216642728117),(481,14794739153262386675778),(484,16309305525),(489,999886538987937931),(492,8892344075503443116185),(494,100957333674372041076719688),(495,96722588838731328396992544),(496,75264524651099022461124785),(498,126458200129735),(499,117661167575174),(500,9187478466036227449016),(502,4888650041949021116283637539930272),(505,8191223650876633850006),(509,8191327264458147504329),(510,68916963067816319242567830),(511,73450766964290252902662348),(513,73450656270317209377054865),(518,12322888965331752198158),(522,13691871370),(524,9187568547373482696884),(526,10552181672741024563231),(527,15033409632),(531,75264561576132708304060583),(533,968361891486441614),(534,1085498367650693292),(536,589317796122933970541485359238),(538,106113543676046),(539,1914086472320417806),(544,968376736168665247),(546,554664238849610735929219137632),(547,15053052125886106181698),(549,12986944724889504055321),(556,1094498418938814599),(560,711654513233231905),(561,1117027412662173850),(562,1121529912307687559),(568,564568668182777957857818312857),(569,1013431425616298014),(576,1941725),(579,596756016009306079610210091161),(585,4169401058205423108110),(590,1040432681274704047),(592,8264843959342521901081),(597,86871083286543),(606,130304611655836),(607,8486331036855090684078),(608,34155733468828174500757526),(610,999917878962053270),(611,34155954870290006558375958),(612,999917878961627271),(615,123314123386405015691821122),(617,8356949515742184425547805761994777),(622,869290946692645017),(623,1585388571379499040),(625,1008912431886819375),(628,999917329071677587),(637,616562149648228911029689663622),(643,1117015867454570648),(644,74961702850856956909060248),(645,819754099772031030),(646,122060556353675),(650,111225787599529898595065903),(652,58034896418080613427060769),(661,113643491678320666228826199),(664,34155733468816078933450784),(670,564568668182813981154997411985),(671,68917073748281861346967709),(693,1884387),(694,1090001967278514374),(698,1121502422638190767),(700,132507124932816),(704,549706433878633453079281008662),(705,1612380482799722566),(706,1612345298024849446),(708,75264635376620353927921863),(713,1589827299216908370),(715,58034269170230913495998497),(723,3579082725450802528270),(725,7932924206644854997131),(726,102816619511962),(733,1080992019110232232),(734,1094477525197996179),(736,86744597003439445391958033),(737,26296202859679909463449626),(738,13577366650333239574576),(741,133605830647955),(742,1008889889078911009),(743,66498373347121390960132230),(747,122060287959235),(749,999920077314154635),(750,864778000343957537),(754,8191322730618527293575),(764,549710667370013839715072196760),(773,1835104),(774,67708074123674889355853998),(776,14757953769650516557876),(779,8302034753247350628511),(781,136355885252788),(791,1121530463204868153),(793,1121520015226888345),(794,1116998272919207993),(798,1008885488482263073),(801,1008911880251326497),(802,73449401720558119835222150),(805,14351864145614343323654),(806,968376734893449369),(807,282270278373146871828672757766),(808,44131105699797611298676765),(811,15089733908562725388294),(812,1008911879848673313),(813,3449143),(814,34155991687204313848217632),(815,3514655),(816,878307482668359705),(817,4464580488031405129753),(819,3514649),(822,34457485285851971472023562),(823,3416349),(824,3383583),(828,8302034751047320739985),(829,2951812335760220307470),(830,1121515067424448672),(831,14499591248083033849922),(832,869293696008290350),(833,7121217917909726273660),(834,8191142586633432547467),(835,1013431975439179921),(838,13208332681419566800943),(840,65289927079803932852248712),(841,3481903),(842,31133049948863736691679246),(843,1121502421430042769),(844,12987052816778924843040),(845,1949911),(846,549693438037000790127145959448),(848,2892087),(849,170978420654112),(852,3547447),(853,3350841),(856,122606015725596),(860,3547457),(861,10551785333982039891993),(862,1121515067961442473),(864,711649014735487006),(865,7158178969948368552070),(866,10551974489565442596889),(867,15052993570294320398402),(869,3383631),(871,4169279430226541232145),(872,255041945181136770822800809998),(874,8781492448434943303819),(876,136905372786861),(878,3449175),(880,3514711),(884,4665330579186002438049520207462432),(885,702641815480746012),(889,15237447501882203758617),(892,3449191),(893,3481959),(897,73449032767664997121982584),(898,80273610948714),(899,7084261359569871495198),(903,62871263855890825760325768),(905,4888645092303967519637040748986520),(906,1292580927314640918),(908,36574286124867380446691360),(910,71939572611617539910639784),(912,16040878255),(913,16645005533),(914,1288047087694561297),(916,544988887400325145),(917,3579064711052293046286),(919,1085463729074946190),(921,14508844018487257410486289),(922,7896026202252887867535),(929,1094477526070108243),(932,475423987815101092980480655494),(936,589326560576871754073241665671),(941,684627416971264024),(948,810742502202212376),(955,122060287795286),(956,12618117929806504124441),(957,1950094376537677849),(959,589328374592844527065915195545),(962,9664700432),(964,1013431976445870237),(966,72846193360510994301034649),(970,14966702233),(971,122607224742041),(974,1071984816164249742),(979,68917073752784910211891360),(985,1094477526070411414),(988,73449143448125039587704966),(990,122058341466259),(993,864771402066083904),(995,1425454),(997,2398324455051618361358),(998,1288125153087315990),(999,1008886590141939808),(1000,26297162157928485549760526),(1001,3210026233041166532633),(1002,1950089428668399638),(1004,133605831188693),(1007,16175128798),(1008,8265141256302898675866),(1009,616567892340979451651708567686),(1011,8296213655892576140887563882962958),(1013,98967590600828),(1015,34155733468806181650898966),(1017,120960373448863),(1019,131956428898385),(1023,9187564030578574876841),(1025,102816686727334),(1036,12886425664),(1040,8264857502583775559738),(1056,8781492448434943303822),(1064,95669055742095),(1071,279800745413397015364444094489),(1072,1245208),(1082,1015867),(1084,1008905284121591904),(1088,1008906933858443360),(1116,133605160050886),(1117,1504264404458881094),(1122,9150593972441799458873),(1124,19647110820264355939139598),(1125,3449209),(1127,8412692696941886718105),(1130,36574286124865180886564896),(1136,1116992773347090489),(1137,14899765402),(1138,1026940026280878283),(1140,7084391996402779259034),(1141,3547423),(1143,1572928),(1144,828762948495417479),(1145,11806425149669892284448),(1147,1008911880251637793),(1148,8965991420966902775942),(1151,10551974489564368805902),(1153,8412728728487013384346),(1155,2398292919958622093326),(1157,869297544836096124),(1161,3514721),(1162,34155733486830477442932768),(1164,3481935),(1165,1085473625417785504),(1166,5050916747325275241633680157327520),(1168,1292586425543950368),(1169,86322065752122),(1171,80273610948732),(1172,2398292928205429145614),(1174,3383607),(1175,19647110851799450076315670),(1177,1544765462205054998),(1178,2810143),(1179,26599578080260235488083990),(1180,3383639),(1181,3088727),(1182,2547999),(1183,1292563332980850710),(1185,1040432131183337622),(1186,9150593984536427307062),(1187,29319698144468883111936022),(1188,9187573042176412975271),(1189,87971601784979),(1190,8191196629828960985235),(1194,999901932284985486),(1195,999917878961684627),(1197,8191142586083341156491),(1198,8191196638075298168971),(1199,122060220686486),(1200,118208238706835),(1204,14832279698),(1205,26599578080260235488075790),(1211,8781492448984833335435),(1212,1771099121151472033814),(1218,3481969),(1220,8191070527389791625366),(1223,15906472108),(1224,102266796662930),(1226,1116998267818156087),(1228,10551929449170115747865),(1230,13872496542762075086873),(1231,1026919682631098536),(1233,1116999922856960055),(1234,1121528814339752105),(1235,279794095952431733781381193750),(1236,2398328961401299927062),(1237,1094496770007195795),(1238,130853629173902),(1241,1013416029702013078),(1245,133605092835482),(1246,8412728729038313152706),(1247,999917328870465671),(1249,12987052816778589241376),(1250,8412728726839155589314),(1251,9187505493132019597506),(1252,1026944424931295426),(1253,13872496542762007986201),(1259,106115020226720),(1263,8892357587952331268290),(1265,8191075032088930558091),(1267,1013431976446238880),(1269,106115221528736),(1271,1013397337668722827),(1273,7822338328240803946633),(1277,1094496769738989718),(1279,1094498969164882074),(1280,1013412731167121555),(1281,12986944727638752886809),(1282,122059885224090),(1284,1094498968359362743),(1285,8302034753246612430993),(1287,122060556353740),(1288,16926990841650492131688462),(1292,8412728726838417309849),(1296,1292586425275514912),(1299,13577312604388260847663),(1300,87971601817742),(1302,1950157048700657686),(1304,16926990841650492131721238),(1305,26599578134303431016497166),(1306,29319698112917294823981078),(1308,26599578080272879938953242),(1310,869295894494970001),(1318,9150404794861318774800),(1320,999917878962176135),(1321,62870636635062723996123271),(1322,1121523865061089449),(1323,1121520017039089872),(1325,8486331036855090659496),(1326,1540287703315832914),(1327,10551929453568162258970),(1331,9187550532427432263849),(1334,1121530463808970968),(1336,75264118786712700272050370),(1340,1117026313418997970),(1341,1013428677173059743),(1342,36574286156395326617550880),(1344,999914579554689163),(1345,3579060207452397232153),(1346,11437373169657520209951),(1351,1121530462130938039),(1352,1121529912979284173),(1355,1540347081171591238),(1357,12618009843415447429145),(1358,34155364430346315150655519),(1360,5821648315285725622554399351242777),(1361,1013428124329910414),(1363,123709823844512),(1368,972895731106177177),(1371,183624683593798),(1372,999901932352168086),(1374,1504313883556061254),(1375,26296534905579585849786399),(1377,16645005524),(1378,8929066404872709161106),(1379,29319845686869884500394006),(1381,72846193360509896198996128),(1384,1949855),(1385,1026942224498704541),(1387,9187505488733838868674),(1389,9187505488733100589209),(1390,1121502421899804825),(1392,1121523865061171353),(1395,16443654356),(1398,73450582312183234219262006),(1400,132506655072457),(1401,131956832190638),(1405,87971601793166),(1407,6715326495144419672203),(1409,9187564044322335940742),(1410,1121530462131069129),(1413,75263934179643328942039193),(1414,1026942225639629000),(1415,1121529913046376658),(1419,1121523315305160857),(1420,100067437764751),(1425,16926990841650492131713038),(1429,1914091971019546672),(1431,59),(1433,1753174),(1434,648596970684858415),(1445,102816485294234),(1446,869287647553724561),(1451,87421443268750),(1452,8892402596457726746766),(1455,122059884806282),(1456,999883789806231690),(1457,1121529913046163637),(1462,4827785482278861670450123736801302),(1464,105565130203292),(1465,873796744135131270),(1466,8966135548799832473746),(1467,133605831139506),(1468,133605831139509),(1469,8966135551548611543186),(1472,968376734960574611),(1475,15369437304),(1476,11031603344631304355874),(1479,963870386017198219),(1480,86871082655759),(1481,1504258906229702670),(1484,1008885488952279121),(1487,12617969311018801094687),(1488,106114214731921),(1489,15033909344),(1490,12987070831177165439005),(1491,26296202859679909463449614),(1492,134156727894231),(1493,1504264404458881038),(1495,8412584591307564245127),(1496,564559297937638673671957897362),(1498,102816283967647),(1499,8191142586633432539271),(1501,71939498793112749145948328),(1503,810742502202261534),(1505,824256600088977543),(1508,7158151948349799022735),(1510,102816283992218),(1511,1071958978312134825),(1512,999886538719502471),(1514,1585329197751664672),(1515,9003105614084372316335),(1517,8191322730618527391891),(1520,8191322738864864575623),(1524,1121528813870317752),(1526,16175194339),(1528,55617118610871343442477204),(1530,1121502421899878560),(1532,549710667370013839713662861458),(1533,8781442908838773792903),(1534,6494042137350181625991),(1536,8412728724089973784721),(1540,238048629882912),(1542,12483543070),(1547,1121502422369714342),(1548,1121523865061171383),(1550,1117015867252736089),(1554,131955691233424),(1556,1071953480082833547),(1558,941344690761965702),(1562,1121502422503882858),(1563,1008892086759727135),(1566,15503966383),(1567,122059884806237),(1568,8412728714191080497306),(1570,1117026313418735794),(1571,1288055334098952214),(1573,1008925627905581208),(1576,79173159493713),(1579,14362820694),(1581,126452159406151),(1582,101167351849095),(1583,8191178615430451536019),(1585,7084252339176946802713),(1586,8191142586633432572043),(1587,8781564506578871468171),(1591,1117019159009247337),(1596,6715326496793754263686),(1597,123709823729818),(1598,71939498851665591682850984),(1603,124806650757288),(1604,8412557571359201657000),(1607,14027415690),(1619,136903225057464),(1623,1040432681274720431),(1625,1294366),(1627,71938244446040934288015515),(1629,1013416030842986649),(1631,122608969900166),(1632,98967590600810),(1633,824254950418882710),(1640,1982650),(1641,16175194158),(1646,1008885483583037465),(1648,9150620988537844391975),(1649,1094500068206264470),(1650,133605092892873),(1653,11437373169657520111647),(1655,8191075032088930541703),(1658,1121523315305357481),(1661,16711983320),(1666,1013416029702013070),(1675,1121530462734844057),(1679,1071953480082833423),(1680,16175055023),(1681,792729753094307879),(1682,616563056637872157412197679264),(1685,123709823795354),(1686,616566985757479887895810031776),(1687,68917073752787108832157841),(1689,869291496448450713),(1690,87421510402190),(1694,1121530462734917785),(1701,2031736),(1702,1441218405574565920),(1706,1490998),(1707,37783396393906147640672288),(1708,136345952133207),(1712,12987156414414096891936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c1c780b30ea1 0xd45eb81f7004e 0x11f4561803304de 0x8401d8475090a) (w 0xe3413f801b1666 0x32cc2a5816311c6 0x5c406a8d550032 0x262200cc10f005a)) (q (w 0x208a00dc54b029e 0x1c62010c8870c7e 0x136c022402789aa 0xce0b38254805b) (w 0x347a01ac7070f3d 0x79c2b1403b855a 0x58c0ed8902808b 0x18e1c88c0c80b7))) (q (q (w 0x2e1c12282e70671 0x19e05d83630c3a 0x1ae05d80ab01a9 0x1be1c7839100cd) (w 0xd8c40180778466 0x13ea050c0d50176 0x295419d85590196 0x8c40c7842704ae)) (q (w 0x2841c8838f00de 0x2e1c03580d51006 0x28605d83630c3a 0x221405d8881182d) (w 0x2fe05087c70006 0x2bcc061c5750175 0x13605080d5009a 0x28405f80a91879)))) (q (q (q (w 0x3540268077009a 0x263c25f85f2809b 0xd8c1e58ca715e2 0x181a03bc0bb009a) (w 0xab42168ae717da 0x45425d87a912f2 0x18ac25180770a0a 0xa2c0b98b03025e)) (q (w 0x67c401821f0462 0x63c19d80e50156 0x18745c3804d0722 0x1f1c00180bb06c6) (w 0x75c3aa40038186 0x1de042807b0f6e 0x138a021c6d90085 0xc642b640038006))) (q (q (w 0xf842e883330262 0x2ec1b1833b097e 0x13416d82e100ce 0xb6c17087028143) (w 0x13405d83630c3a 0xc69087c68157 0x2a3a001c04d0152 0x17bc2af89df0c26)) (q (w 0xc5418180670512 0x174c001861d170e 0x13416a83b30186 0xcfa054c0bb06c6) (w 0x46c1a98a7108ba 0x34054833b09f6 0x76c21880950022 0xde40c083b3093a))))) (q (q (q (q (w 0x18745c385d305aa 0x31740018633009a 0x28204ac0bb06c6 0x3342050c04d05aa) (w 0x28605080ab031e 0x9fc02680950e5d 0x2ae0c780d48153 0x17c2021c5d10085)) (q (w 0x157c27d839f019e 0x13460c80af0832 0x284001806b03ce 0x2ac19d83390062) (w 0x9d2057c0bb06c6 0xc8c15387e3001a 0x1bc03385d3012a 0x13405785b51606))) (q (q (w 0x284001806b03b6 0x2ac19d83390062 0x296a001c0bb06c6 0x10c00182110152) (w 0xd8c02680a10156 0x184c2c440038176 0x8fc25087668063 0x13649f8c468087)) (q (w 0x19e24182fd0c0d 0x22ba01ac0350f69 0x1ae409883f069a 0x2e62037c4a30c35) (w 0x2fea04ac43d1756 0x1d12050c2cf0c8e 0x2be66e80a98e4a 0x26a205dc2d10595)))) (q (q (q (w 0xd3435140bf869a 0x54c19740c38652 0x203c07b87ac8197 0x38e11687c6819f) (w 0x1e2c41b81bb0e89 0x940cd405180a2 0x1ffa087c19f01fe 0x167c2c1411b85a2)) (q (w 0x4be18a8018824f 0x12cc25883db019d 0x4c62c98bd4819f 0x5c20a0c1591881) (w 0x1a1c073414385ea 0x11a41c440e78a86 0x3841af89c51802 0x1e9432886ea81c3))) (q (q (w 0x54e0058011002a 0x4ee09d831d0269 0x5ce3a681a30f21 0x16616f89f300b1) (w 0x4f20bdc2ed0031 0x6944194181880e 0x136c26941918f0e 0x5c417a8018833b)) (q (w 0x1d9c0df876083af 0x6dc3c541dd8eae 0x1e421b8676836f 0x5c20f3c725089e) (w 0x152409c41eb8f66 0x82634389c88273 0x75c1738bfb11f1 0x2104154801902e2)))))) (q (q (q (q (q (w 0x33bc514422792ee 0x4d2116c14f0a96 0x159a09ac49f0932 0x8c62a28cfb06ca) (w 0x20e43d581a50f1d 0x1f0c0d286ea8467 0x150c34387a6834b 0x8ee13886ea846b)) (q (w 0x652124c25b14a1 0xfca0a5c14b010e 0x11e416041958206 0x93e2a483cd09ce) (w 0x52a128c3fb0581 0xc4261414b8396 0xc62a48ad707aa 0x72e0e785470331))) (q (q (w 0x38212ac54d17b5 0xaac1af40e183ca 0xbb4591425b9596 0x282c4e3426586a2) (w 0x272424342678ac6 0x272213ac54307b2 0x150c6968535123a 0x9ee1f6856484ef)) (q (w 0xa361ed84d50969 0x147420785250b4d 0x137c28d428f8a46 0x19ec338840f0dda) (w 0xa3e147813f0316 0xc7a148c5d316b1 0x1372142c2850b52 0x7b423841df83be)))) (q (q (q (w 0x127417980ba853f 0x135c0f140bb995e 0x8e01181888543 0x2b12086c10d02e1) (w 0x33944e442a79376 0x1d9c2a582228557 0x179412a875a8563 0x2e3c0a542bd87a6)) (q (w 0xcdc62f869c8297 0x8b45b0875a8587 0x65c2e682c30296 0x1d9c111814f033e) (w 0xaf41d181dd0562 0x173411181dd0562 0x52e3b3819f0746 0xbfa0eecb7702e1))) (q (q (w 0x88e0a587610726 0x9c42f289610eb5 0x1524111823f05c6 0x251a111c767033e) (w 0xa4a158c3db089e 0x196c1108ceb049a 0x88633b86930cea 0x5c2126c0e910c1)) (q (w 0x11d42b482938c0e 0x151427682c0857b 0xb1603c83128587 0x118a165c1610d09) (w 0x5c2168cba90602 0x1c00c82db91f2 0x16f40b842df801a 0x1ddc277823485d3))))) (q (q (q (q (w 0x8d2175c4ad0a8a 0x42c2ee82290322 0x8d2177c19f0466 0x8cc0cf82ef0f4a) (w 0x8d611485dd0216 0x1e94073cc0101cd 0x13e40858233033e 0xbbe2ee8229046a)) (q (w 0x13e4177819101cd 0x42c119819f046a 0x12a073c2290bba 0x1aa44d6832f043e) (w 0x16bc371811d0c1a 0xb645cf85770b62 0x3dc1768647099a 0x4444d488ee8323))) (q (q (w 0x2ccc07b82ed0722 0x47417c8d550a92 0x299c1a081d70032 0x11f40c88cfb0c5a) (w 0x150c323860108ea 0x1524599854b1966 0x35417c81d71aaa 0x6b415041918032)) (q (w 0x182c3e3800110c2 0x8ce6aa8cb301ee 0x26b211ac39111dd 0x218411a87cb00ea) (w 0x8cc6aa8cb305da 0x15ec08e828500fa 0x75c0c8864714ce 0x1524599854b0a86)))) (q (q (q (w 0x8d606a801905f2 0x1d402581f5057d 0x191c4d641f581ee 0x67c3bf811085df) (w 0xbbc025829b03ea 0xa1403e8233046a 0xbb43238a67023a 0x32cc2a185491666)) (q (w 0xbe40eb8d550a96 0x6442bd801901aa 0x12c31282d88097 0x12e2a486470322) (w 0xe4403a8111057d 0x152c659854305de 0x436288608323 0x94c64381910f8e))) (q (q (w 0x1b8425a83d70b36 0x3dc54286a70cbe 0x191c659860b1aaa 0x2ccc00c82ed03ae) (w 0x18ac1a085430a96 0x17ec06a82f90a92 0x7d626680190096 0xa9433b82ad1655)) (q (w 0x182c323826d0322 0x21820c8c07d0a86 0x6443e380010fde 0x182c6aa807d01ee) (w 0x16c42d48c871966 0x13340fa859f0b16 0x35417c8b3303ae 0x152c00c804b0a92))))))) (q (q (q (q (q (q (w 0x5b433641f58a86 0x154c027849502db 0x2c8c0948189173e 0x1b8448981ad09ae) (w 0x1a9c43086670cbe 0x3dc0c88a850002 0x321c659860b1aaa 0x9841a0859f0b16)) (q (w 0x7d43168a6d0c52 0x75c2fa854b0a86 0xbe4599837f05da 0x12c2fd854901aa) (w 0x2fd4088404b8032 0x23ac20e4191833e 0x2f543e386f70552 0x7d607b864703c6))) (q (q (w 0x218400083850549 0x1f40c881f509ae 0x191c12e85b504ae 0x150c30580d50032) (w 0x226a0fac54b1966 0xf6c62d82338c6e 0x311c08d87c6846b 0x251c221844d00fa)) (q (w 0x46e25a86e311d6 0x64443082cd0001 0x6463058111035a 0x21841bb81f50c61) (w 0x64408d84cd09ae 0x355407b85430c16 0x12c11a854b1966 0x6406a82f91666)))) (q (q (q (w 0x1c74000411b8a92 0x135c67d8861023a 0x182c08d8647099a 0x152417c8b330a86) (w 0x12c00c80d503ae 0x1f1c4d6811c8323 0xafc623857900ea 0x110c22688eb00fa)) (q (w 0x64425a89470dc6 0x3dc2a1860b0c8e 0x8d42a58cb31aaa 0xbe4599804b03ae) (w 0x46c2a4801901aa 0x2b7416380b28097 0x4440d688610002 0x32cc305804b033e))) (q (q (w 0x3540eb854b0a86 0x2ce0a587608097 0x87208dc2d315b9 0x52e32382cf0592) (w 0x1cb20c8c0890f8d 0x1d620d5c7310356 0x6ae0d581c1035e 0x7ec0fe81f90051)) (q (w 0x1de43a189ca8053 0x5c43bd86e30e3e 0x7ee63788a483eb 0x7f622789210e49) (w 0x5c210ec38f01a9 0xbcc0b8425388fe 0x986300817084af 0x5c2142c60502e1))))) (q (q (q (q (w 0x11f40b8429b8bfe 0xaa62428170854b 0x5c2163c48302e1 0x184c0b842d98bfa) (w 0xbce17e817085df 0x5c217ac94902e1 0x28240b842f99376 0xbfe4ff817085fb)) (q (w 0x5c2181ca7902e1 0x1f640b843059522 0xc2e45c81708613 0x5c2187cb7b02e1) (w 0x2d8c0b8431396f2 0xc665768170862b 0x5c218dcbd702e1 0xd6c0b8431d988a))) (q (q (w 0xca65d48170863f 0x5c2199cb7502e1 0x33940b843378706 0xcfe67181708673) (w 0x5c21a2c9ab02e1 0xbdc0b843498792 0x60e0c1817085ef 0x5c21a7c5cb02e1)) (q (w 0xffc0b84117822e 0xd6e322817086a7 0x5c21b1c40302e1 0x9040b843658772) (w 0xda63dc81708483 0x5c21b6c46502e1 0x19c0b84379961e 0xc6018817080cf)))) (q (q (q (w 0x5c21c1c45902e1 0x9240b8438993f6 0x93e12781708493 0x5c209cc13902e1) (w 0xaac0b840bb8176 0xb4616881708557 0x5c2036c06d02e1 0x824697404b8096)) (q (w 0x15340b18be082e3 0x15ac168831c8413 0xc2a6838f187a 0xe565c081f685a3) (w 0xaac2b3439f8d0a 0x13b467d85d70ac6 0xe7a1d3c54d03b6 0x1fca1cfc2090a9a))) (q (q (w 0x94c10284130a82 0x153422088e305f2 0x15ac12780670412 0xe9c1cf81cd187a) (w 0x7360b182d10a9a 0x1534168c25316bd 0x5f43a4439f82c6 0x73410482530fe6)) (q (w 0x16ac2a686850122 0x58c1cf826f071a 0x8260f48358839b 0x1eba1acc5e50889) (w 0xc921cfc791034e 0xe9e07289b303da 0x3161ea842f0189 0x12945c780a300e1)))))) (q (q (q (q (q (w 0x65c06283d109ca 0x14dc11b85650396 0x1c60e78547029e 0x28e4cc84d71441) (w 0x14f2062c14f1881 0x73c06241cb83ca 0x442cb884a818b 0xdc400742378016)) (q (w 0x17943e143b786d6 0xee62a6825507a6 0x20da0dbc1c5036d 0x6de05981b718c6) (w 0x1f3a1e2c23f0f51 0x15342f2827112c2 0x3040de80dc8793 0x1e440de874c879f))) (q (q (w 0x7c2468a5c837b 0xcfa00fc939089a 0xc3c0ee834f019a 0xc3e2a685e4819b) (w 0x24404985190f9d 0x2e3c0e9868487a3 0x22221e9c95d02be 0x9e413543d98c6e)) (q (w 0xf661ec87ea84d7 0xf621f0c54b12a9 0x85610d8219042a 0x22da10cc5970f9d) (w 0xa1c058417f82fe 0x86e4c880188163 0x382143c1c918c9 0xdc448d40e1842a)))) (q (q (q (w 0x174c1cd8bba87b3 0x8541ea43eb842a 0xfb610a88e487ab 0x240a1f7c215119d) (w 0x8544e243f1842a 0xfee10a89de87eb 0x28621ffc215138d 0x8540094403842a)) (q (w 0x3e10a800e8027 0x2b5a004c2150011 0x8545654407842a 0x106610a8ad28813) (w 0x472213c21515b5 0x8545d8411d842a 0x10b610a8bae8853 0x2c32217c2151801))) (q (q (w 0x8546444431842a 0x10f610a8c7c886f 0xcfa1fec21507f9 0x8544cf433f842a) (w 0xd4e10a83528883 0x14fa222c2151391 0x8541b74457842a 0xcd610a833486df)) (q (w 0xd7a22cc2150f19 0x8541b1435f842a 0xb9e10a82e686c7 0x16a22ec2151881) (w 0x8540a0405b842a 0x117e10a877e8283 0x9d2018c2150061 0x85413b4275842a))))) (q (q (q (q (w 0x96e10a825a84ef 0x89a133c21504cd 0x8540b84227842a 0xbae10a82ea82e3) (w 0x34920a5c2150295 0x8541554463842a 0x2ee10a80ba8557 0x1c214fc215053d)) (q (w 0x8540e54071842a 0x31610a80c48397 0x3321dbc215076d 0x8544de40cd842a) (w 0x119631b8862842b 0xb540ef839907d5 0xfae232885483bf 0x632232c18f0031))) (q (q (w 0x1ae447583ab0076 0x4c42fb8a7c8077 0x283a098c44d0b42 0x151407043ab8a82) (w 0x2ff21e3c3c701c3 0x6a43d144678592 0x6ae0d587610e7a 0x11ae3d286610ec5)) (q (w 0x1f1a11bc015046d 0x1e742cd446d859e 0xafc25a807507ae 0x1bdc37688eb1272) (w 0x8be07b822f0c8e 0x352238ca0b07e9 0xb7c06a44778726 0x196c0bd832a88f3)))) (q (q (q (w 0x11fe0b380d488fb 0x132c06883e3040a 0x257c00c8253067e 0x16143eb44838a92) (w 0x46a0fcc1f903fe 0x15244ab411b83d2 0xa4a0ffc0fd09ea 0x97c09b42a98552)) (q (w 0x36c27781e10d22 0x5c62a1817081b7 0xff212fc54905a1 0xaac2b142d181fa) (w 0xbbc217846e87fb 0x34f42b389e7194e 0x12160f6850106ea 0x2f2243c3eb0cad))) (q (q (w 0xfac1e140bd87d6 0x12361f586c68787 0x192a248c3eb0cfd 0xfac327449587d6) (w 0x126e1f587e68933 0x133a188c3eb0621 0xfac223449d87d6 0x8e1f58022888f)) (q (w 0x159a00fc3eb003d 0x26ca1f5c4ef07fa 0x28b414243fd8226 0x10a250c6090dee) (w 0x15241c44043830a 0x10e02183c4830b 0x26421c4c5470c2d 0x56c0a843c58006)))))))) (q (q (q (q (q (q (q (w 0x56e0d881fc82a3 0x28a0fec003074d 0xc1e940a3835a 0x1661088058874f) (w 0x84607b871514bd 0x63449c84390969 0x3ac45b8aa1033a 0x78c0cec8b10886)) (q (w 0x43ba80eb0146 0x5fc43b86470f8e 0xea1e9c8850366 0x316c37b84398472) (w 0x21140d98a830896 0x672251c0eb0006 0x1dd41aa84a3089a 0x6cc45b88770c8e))) (q (q (w 0xf7a0cec003108a 0x2f5437b86b910ca 0x5fc00188450366 0x1edc2a188850096) (w 0x7a1efc5490a96 0xf7c451852b0262 0x2f5437686ef1196 0x5fc45b88770fd2)) (q (w 0x21140d985490096 0x22142a587b70006 0x15ac130401f8a86 0x482098c4750c12) (w 0xcec41884370512 0x7c458834110ea 0x22140bf819d1986 0x12c001884507a6)))) (q (q (q (w 0x15242a1854b0f6e 0x126c03f84868243 0x122c224848d017a 0x48401388d5156e) (w 0x39407a80f10262 0x1b2c49c828d14ba 0x22dc3f488970ce2 0x5fc00188450366)) (q (w 0x1edc2a188850096 0x21dc62d88a30a96 0x25dc140407f8a92 0x484478883101f6) (w 0x167c311834110ea 0x110c62882d70be2 0x219437687170aae 0x6740d988b70c8e))) (q (q (w 0x5fc001884507a6 0x1edc2a188850096 0x152400f88b10a96 0xb5c614407f80fe) (w 0x41439289270eaa 0x250a05ec0e501f6 0xb5c6b041218156 0x249c3388c290dda)) (q (w 0x6cc07d8105017a 0x8e40908003108a 0x67400f88b100fe 0x191c001884507a6) (w 0x5fc442854b0f6e 0x7e2a185490096 0x29c2c5803b0e3d 0x17c465f859f16da))))) (q (q (q (q (w 0x314416b83b1042e 0x3dc0bf86470886 0x1edc0d9854910ee 0xd342a188850a96) (w 0x12c45b801f102e 0x155c23e86ee80ff 0x6cc1a6807f014f 0x12c0bf88b7110a)) (q (w 0x7c40b80f70a86 0x152443b854b0f6e 0x205c07b80a680ff 0x242c25e40a790ee) (w 0x110c62885ef0192 0x51421e8830817b 0x2f42ab8a35045e 0x191c0ef8799186e))) (q (q (w 0x21dc40b80f7110a 0x107414840bd85aa 0x198c38f821f11d6 0x31442f8859f0c46) (w 0x6b41a880a70886 0x211416a80bd0eea 0x1edc43b864700fe 0x5fc45b88850a96)) (q (w 0x205c2a185490096 0x11f433a407f803e 0x2143ba88ff06a2 0x3dc44287c70002) (w 0x21141cd8682817b 0x6cc06f87550eea 0x22143db81b1035a 0xafc10484aa8193)))) (q (q (q (w 0xd4447588450eea 0x29c37b8341069a 0x1fc458844d17aa 0x22143db8877017a) (w 0x1524025817f116e 0x150c064801f102e 0x49c2f8407f8a96 0x1f1c03a82d70522)) (q (w 0x1bec4588c47057e 0x1d54221844d11d6 0x79c4a386e30dbe 0x1fc4518c5b051a) (w 0x7c40b80f70192 0x221402588b702fe 0x152c2a188770f6e 0x147200fc6470a92))) (q (q (w 0x19c066407f84a6 0xe601c80b4814f 0x982022c5370089 0x119441840b58c4a) (w 0xe443f540bd86fe 0x66c1c7879709ba 0x9f415840c983a6 0x21dc3ba80ed10ee)) (q (w 0xab434a8680820b 0x155c0bf8add071e 0x21dc5c986cb0dda 0x48600188170a9e) (w 0x1b0c1d386470485 0x3243e380ff124e 0x48403a807b0326 0x21940018817020a)))))) (q (q (q (q (q (w 0x57c49340c99146 0x64c3e38199176e 0x1a12090c07500f6 0x25345db892702be) (w 0x49c36887c6824f 0x324422801f0242 0x326451810510ee 0x352090c07b0da1)) (q (w 0x3262be844f0192 0x10cc49386c300d1 0x58c0ba802f0fc2 0x103c06a8b5710ca) (w 0xf6c00f854f0876 0x211409087c70392 0x113c08280c903a6 0x2a5c3f9406990ee))) (q (q (w 0x1bb42aa852507c2 0x1b3436580d50dba 0x21dc1ed844f00d2 0x24c23c892680d3) (w 0x4843e380690122 0x219406481d3108a 0x1a60828877089e 0x1a43db80f703cd)) (q (w 0x2f440b406990ee 0x9d2034c0d500d2 0xb1439e40bd83aa 0x32641d883f0f46) (w 0x2e425a801d0045 0x199c32f86e10256 0x760748a850d4e 0x8e3db81b31089)))) (q (q (q (w 0x2e61bb84270279 0x214082c44d051d 0x49e49d86208243 0x257c2eb84ef0231) (w 0x135451041318a92 0xd440748a30827b 0x5fe2218aa0828b 0x8fc0c9c3931819)) (q (w 0x184103419d835a 0x8b41c98523019a 0xc2a4814f086a 0x8ea0d9c96104a6) (w 0x25840d982e3061e 0x88c0ce81b9033e 0x15241ac419d8a9e 0x6745d141b384aa))) (q (q (w 0x278c3e741df8726 0x15241bf8b811042 0xf243a24209861e 0x67c0ef878b036a) (w 0x3320cec19d10c2 0xc0cf8961040e 0xe5210bc19f061e 0x9c40cf8217061e)) (q (w 0x6d43c94217833e 0x14d42b242238e9e 0x45a117c54906be 0x8bc612855b07da) (w 0xaac1c442398bb2 0x6740cf822f0472 0x29ec12d422f842e 0x8bc1118409042a))))) (q (q (q (q (w 0x85c0ce8861033e 0x1d040da87868447 0x6d610b88610446 0xc1e083bf0665) (w 0x1c210bc19f04aa 0x6d410b80450006 0x7da022c19d0a92 0xbe2038c16307fa)) (q (w 0x58c0cc807100c2 0x6740228b810a92 0x73406a4045833e 0x1d020cec7c700e3) (w 0x2e8a0d4c7a50352 0x5409841b58726 0xc0ef80e10016 0x11cc5054015808a))) (q (q (w 0x1e942a484eb07ea 0x158c33c84728263 0x19e2098c5490262 0x158a0efc54909d6) (w 0x1e1c222854908e2 0x77c0cf81310342 0x11443080150086 0x5a429b8460802b)) (q (w 0x45a098c045002a 0x158c2b283f50846 0x540b481a90262 0x67c2a48861008a) (w 0x15242778788802b 0x4c62a483ea808b 0x67c00a804502a6 0x67c00a84ef05d6)))) (q (q (q (w 0x67c5a68014808b 0xe6c64380cc82a7 0xe4c0a980030732 0x2efc0d3887882a7) (w 0xdc403180dd81ba 0x18e0a98045002a 0x28f45df4147828e 0x18e0318147033e)) (q (w 0x2e8a0a3c39f10f9 0x2e8406e4169808a 0x5a40d380f28343 0x682031c06302a6) (w 0x54c00a80630722 0x69c6064063808a 0x1140a980f31746 0x1eda031c063071e))) (q (q (w 0x3ce44287550362 0x18dc65981b10e99 0x3cc022841f00c6 0x2fc2022c04500c6) (w 0x31c0098d3306e2 0x81c10281dc8027 0xc72009c05d0026 0x10aa031c207040a)) (q (w 0x4c21540c78272 0x1524081895f032a 0x67c00a8045018e 0x13d403782848027) (w 0x83416380d1021a 0x10ac02e80c70026 0x40c4af8195033e 0x4e2a48015008a))))))) (q (q (q (q (q (q (w 0x4cc279810f0149 0x15244eb8321026e 0x114081819f0856 0x4c00a836b0426) (w 0x152427781788027 0x1d540e38884802b 0x44c00d4045908a 0x6e009808b00a2)) (q (w 0x44c0cb8025002a 0x6a00ac19f0a92 0x67c00a813b09de 0x21ea00ac0250226) (w 0x6e41d874b038e 0x67c2a480150335 0x44c24140158226 0x1be0cf830e804b))) (q (q (w 0x1394045c56b0605 0x70c0c2825309da 0x44c00a802500de 0xf1c0d540158026) (w 0xc7c00584ef07ea 0x9600a801301ce 0x5dc47b803907dd 0x4c0cf8117004a)) (q (w 0x4e418f80150016 0x10642798176804b 0x39c18f802508ae 0x2e00a800b0026) (w 0x562ee80e10355 0x1312011c0231109 0x704430838109de 0x152400888330e82)))) (q (q (q (w 0x83c1bd40258026 0x11ec09b803f067a 0x10bc558849f026a 0x67c118800b0026) (w 0x40c2a484ef098a 0x67c2a484ef0ace 0xfe00880e08073 0x3f434880db1859)) (q (w 0x1be277800b033e 0x1b0400b81af0f85 0x31e15187c6814b 0x1f1a00ac46b0029) (w 0x18402340d185ae 0x106410c80410672 0x1fc17c8a0505a2 0x67c2a4815904a6))) (q (q (w 0x23dc11481770016 0x11e06a8013046e 0x67c274842f0acd 0x13bc2a484ad0eee) (w 0x1b040e581a481b7 0x1524256877701b6 0x11c277800b0026 0x294037856681b7)) (q (w 0x152427780db0216 0x11c0058013033e 0x560238013002a 0x4c0738047007e) (w 0xfc0a0810a807f 0x35400a8011008e 0xa9a008c013033e 0x3540cb81151702))))) (q (q (q (q (w 0x17c008819f0a92 0x15240af819900c2 0x5606a8011033e 0x8340e08aa30ed1) (w 0x5c04b820f0416 0x2e043e181cd004a 0x4c0cf80d50022 0xe400840178016)) (q (w 0x53429b807e804b 0x1f0c00b802505f6 0x2c0098549002a 0x354008819f1702) (w 0x8240a88196802b 0x15240db80510206 0x440058013033e 0xee2005c01501aa))) (q (q (w 0x2cc0e181b3038a 0x4400a800b0c9a 0x2e0cf801301aa 0x6f2008c20f00c5) (w 0x4e0cf839304e2 0x1c140cb80ff0ed9 0x152c00981630372 0x67c17983930f22)) (q (w 0x3302009c0d50032 0x1db41cd83991742 0x51c0d881ad0e9a 0x4e2a780130f5e) (w 0x564a5822d0139 0x54179822d02a9 0x196431e81bf0f22 0x64009883d0c86)))) (q (q (q (w 0xf12009c19f0a9e 0x560e980191296 0x18b433e83231981 0x1740698704802f) (w 0x2b741418016804b 0x9200bc1d306ea 0x10ac55881950992 0x22a426a886f0a92)) (q (w 0x5e26681d3002e 0x20a200ac37f0029 0x74c07f80151572 0xe3c216845e804b) (w 0x74c01286470f2e 0x3302012c0151052 0xe3c1c8845f059a 0xe60e986470f2e))) (q (q (w 0x394030858110dd 0x57c1f98199032a 0x9401c894d0e0a 0x4c00a8829002e) (w 0x1e4147401583a6 0x27ac0f482530e9a 0x2fa466088a5089a 0x543d7801319ea)) (q (w 0x13d41ba806d0a92 0x3340538082802f 0x5c2b5836d066e 0x5e27a8ae10006) (w 0x3302012c9d71981 0x1d340f4839107b2 0x1f1c042828f089e 0x34841298313019a)))))) (q (q (q (q (q (w 0x543d780030026 0x48201cc56b0a92 0xfe2a4801304a6 0xe445280150f5e) (w 0x1d34020870e808f 0x1d403c82c104a2 0x113453e828f099a 0x10a412983290c12)) (q (w 0x11c3e3801903ae 0x1ebc009885700ce 0x15ac4548549002a 0x5c01c81fb114a) (w 0x5e001856b019a 0xc24180fd0435 0x10a46334039802e 0x1f1c3618a810baa))) (q (q (w 0xfc16f810716e6 0x215c00c848303ae 0x1f7c45280150f5e 0x94c00b85490072) (w 0xe608d87c6802f 0x91c1ab830d02dd 0x19bc07b85c3065e 0x297c33a865b0ce6)) (q (w 0x115419888a4807f 0x11dc3c8404188a6 0x176455852f008f 0xfc02086ab0939) (w 0xb6428e813f158e 0xe4c3c8801905da 0x153c443800101aa 0x3dc09283a30026)))) (q (q (q (w 0x543d780031022 0x22a41ba862d00ba 0x133400b886f09aa 0x46c0ad874c8083) (w 0x1354454804100cf 0x204400b886f01ee 0x17400a87af0006 0x2e844d680248083)) (q (w 0x56c3a681e905a6 0x14743238795004b 0x12cc03a813f08ea 0x23ac49c82bf14be) (w 0x1042a986f70dda 0x5c43780f70026 0x543d780031022 0x191c012404180ba))) (q (q (w 0x204400b886f01ee 0x17400a87af0006 0xf6c61e889a804b 0x12d415f8075004a) (w 0x1bb449c86f711d6 0x3dc02e80130aa6 0x543d780031022 0x23ac3e6801710de)) (q (w 0x3dc00985530dee 0xc408801710de 0x9602e80150f5e 0x1aac502813f007d) (w 0x6424e82ed05b2 0xe4c3c88541082e 0x153c443800101aa 0xc40883a30026))))) (q (q (q (q (w 0x17400a87af024a 0x22a41ba862d094e 0x133400b886f09aa 0x22a40338041004a) (w 0x3dc02e802509aa 0x543d7801710de 0x46200ac0031022 0xc7c06680a7039a)) (q (w 0xc3248721030a 0x542a78109099a 0x256c0388b8e802f 0x9600a800302c2) (w 0x1401281190309 0x3600a800d0006 0x229411a844d1505 0x543b68d21187a))) (q (q (w 0x1ebc006803f90de 0x1a845ea400d804a 0x348417688a50656 0x22a41a880130032) (w 0xc40880150eda 0x1060728482804b 0x229422686e9004a 0x22a428383511a42)) (q (w 0xc40880130a9e 0x3400b80150eda 0xc5c0b08c78804b 0x14129869b05f2) (w 0xc42b84070826 0x36012800d002a 0x3541d3803f1965 0x131c452400d801a)))) (q (q (q (w 0x4c61e8d211136 0x1db443780ed002e 0x5e0018811002a 0x26fc216838b0545) (w 0x50c129825f0272 0x5c00c80d505b6 0x9a006c00d10ae 0x267200bc5530942)) (q (w 0x244c38b86990c82 0x22ac19586a7125a 0xd44009886f01da 0xc40880150eda) (w 0x153c084801905da 0x960068549002a 0x34012804b1151 0xcdc1d78630801b))) (q (q (w 0x1c140b180610332 0xc0418f8bf9047a 0x6400184cd0212 0x215c16f81d70096) (w 0x30d4318402581aa 0x281419b8391080e 0xc04025885702ce 0x3540eb80030032)) (q (w 0x1aec03288aa804f 0x58c0ac87af0f22 0x2044009802704be 0x343e3876d0006) (w 0x153c00a802501aa 0x1e440328998804f 0x58c0ac803f8f5e 0x1f1c00a876d0026))))))))) (q (q (q (q (q (q (q (q (w 0xd043ea405d801a 0x312c54d862d0dc6 0x2d7c20a847505b2 0x19607682ed0a9e) (w 0x2e3c1f08393007d 0x1742c0806500c2 0x9c43780ed1156 0x6402580d5004a)) (q (w 0xc40880130a9e 0x343e380150eda 0xc41e68352801b 0x58c1994025880e) (w 0xcfc129856b069e 0x3a443787af0906 0xc40880e501da 0x1842013c0150eda))) (q (q (w 0x35c1fc841b0786 0x2e944ce862301b2 0x4a409585570aa6 0x24b433389130e2e) (w 0xabc176832b0d4e 0xfe27083510032 0x344548047004e 0xc40880150eda)) (q (w 0x3532006c013110e 0x9e2ab86f70d72 0x11e2a4804b1839 0xaf202ec26d0f8d) (w 0x894346832f05da 0x11e2a1804680cb 0xc9a033c35503e9 0x119462b406d88ca)))) (q (q (q (w 0x355c394406f8a92 0x2f3c1be407186aa 0x95c00186470176 0x5fc0514079831e) (w 0x191c03c87c71332 0x10e43e34079808e 0x3bc5ea83110dee 0xd54023864700f2)) (q (w 0x3ac00c818f0042 0xa34304812680f3 0x1e42b5824b04c2 0x3034075802d08ea) (w 0x11c1aa8019031e 0xed441e402d8a96 0x1bc01688ee80f3 0xb600182af00da))) (q (q (w 0x152c3d480671745 0x20dc441854910ce 0x5da016c003005a 0xb6001802d0a96) (w 0x5c37684750de5 0xbb44d440178aa6 0x24cc1d640678032 0xb4091406d85da)) (q (w 0xc94470806680df 0x1524016854b00de 0x18fc3df801c80cf 0x8401f800d05da) (w 0xd4440c8c0d0032 0x11c037832700ce 0x15242a583251666 0x52c113401d805a))))) (q (q (q (q (w 0x19e0168d548043 0x2a6c4ce849702d9 0x199c37087170252 0xcac02786a7125a) (w 0x6417681451422 0x11c6a58351002e 0x152c1928b33055e 0x741bf802d0a92)) (q (w 0x5e2a58cb300ce 0x8200ec35108f9 0x1d43e38ba303ae 0x19d405782bf188e) (w 0x1ea44258647003a 0x5c40488830a96 0xb4599854b064a 0x64c0bb40178a92))) (q (q (w 0x6e40d6854b0d62 0x6d4021401d802e 0x5c00e854b02ee 0x5e02588610a86) (w 0xcb200ec2a506f1 0x1032016c03b043e 0xb201dc73905e2 0x1d4a016c6470d52)) (q (w 0x9a023c8a103ce 0x1e8c3da879f09aa 0xb4371828c804f 0xbf428b85ac805b) (w 0x7aa033c20706d2 0x2f0c03380fb02ca 0x5c000818f0066 0x86323802080cf)))) (q (q (q (w 0x1be2a48d591665 0x20e227813d0e49 0x26a204bc8150e72 0x64176873d149a) (w 0x2ccc04b8d4b0106 0x25e06a80670a92 0x2014010808d052d 0x23404482da813b)) (q (w 0x268c5b640218042 0x352c01083c10776 0x191c0378097013a 0x75c03380170002) (w 0x1be06a801905e6 0x104435c84950571 0x113c4e1872b0dee 0x204404e873905e2))) (q (q (w 0x202c3dd8945102a 0x3c407b80f51002 0x75c00c82f300de 0x19c59980170002) (w 0x9a037c0d50a92 0x640108731089e 0x1bc013c7a503ae 0x2ccc2a580170002)) (q (w 0x1be06a80670a92 0x6433a80210151 0x23141ce847d03ae 0x22642587a91012) (w 0x152c00b800100de 0x2f32037c0d500ce 0xb240468cb705b6 0x191c13686d51082)))))) (q (q (q (q (q (w 0x1ba04bc0170002 0x1bb44e1406f8096 0xec39c86cb089e 0x2844bb83188077) (w 0x15ac1a4850b059e 0x203c402803b012e 0x5c0008647102a 0x152406a80671666)) (q (w 0x2934016403b80de 0x11c041874b0e7a 0x11e2a48b3301ee 0x20cc42989a30059) (w 0x640238d4b0042 0xec07b856b0692 0x1bc59980170002 0x9c06a80670a92))) (q (q (w 0x2ccc2a580170002 0x22406a80670a92 0x19c2a580170002 0x32ca000c04b01aa) (w 0x62a580010222 0x5c30586370029 0x62a18001003e 0x432440158fbe)) (q (w 0x7e15a8c08802f 0xd4a010c0011879 0x9e2998535042a 0x1d52016cd230f8d) (w 0x4690403b80d2 0x124c0c38946808f 0x812025c4d5089a 0x19e00082930a1a)))) (q (q (q (w 0x1f1a034c0010209 0xaec223406f811a 0xf3427883528113 0xc7c033408d8796) (w 0x2b1c51a8525099a 0x16bc1ea409784a6 0x158c33c8444813b 0x92050c00103de)) (q (w 0x9d2012c253060a 0x13f422240a383da 0x29600080a104ce 0x21f2009c01310f9) (w 0xc1c24c400d801a 0x894040832f065a 0x1aa40c4818d009e 0x4165404f91d6))) (q (q (w 0x2a62c7830a8103 0x132a057c0ed007d 0x42b340b38002 0x33600085608177) (w 0x146a069c0010a45 0x40cb40d78002 0x36e000850881b3 0xbfa070c0011409)) (q (w 0x454040eb8002 0x3c60008bb681df 0x2d7a07ac00117a1 0x41f440fb8002) (w 0x40e0008c3e81fb 0x1602082c0010689 0x428641098002 0x43e00085da821b))))) (q (q (q (q (w 0x17e2089c00112b9 0x413941158002 0x46e0008458822f 0x1f82090c0010f79) (w 0x401741238002 0x4960008250805f 0x9ea093c0010491 0x423141298002)) (q (w 0x4ce000829e8257 0xe9a09ac001050d 0x41d541378002 0x4ee00084848273) (w 0x1fa09ec0010329 0x8ac3e340018002 0x24e04987c680ff 0x1f1a0a1c2d50f8d))) (q (q (w 0x2443e3414584de 0x51e14e87c68123 0x1f1a0a5c2990f8d 0x10a43e341518e42) (w 0x55621687c682a7 0x1f1a078c0f10f8d 0xa2c04c41598636 0x8601087c68133)) (q (w 0x1f1a0adcbc90f8d 0xa2c428415f887a 0x44e08987c682c3 0xd6a023c0470f8d) (w 0x23c3e341658516 0x59e3a487c6811f 0x4820b4c4dd0f8d 0xcc3e341218516)))) (q (q (q (w 0x5b614585ce8067 0x1f1a017c02f0f8d 0x1b0c3e3416f97f6 0x4d609a87c682f3) (w 0x1f1a09bc1370f8d 0x119c3e3417f87a2 0x20604087c6830f 0x3620c4c00b1665)) (q (w 0x1cd457d40f981f2 0x636005819f01b2 0x3c4493814901f1 0x1d52078c1c9026a) (w 0x2e3a07cc7990376 0xad42f0414983a2 0x64e23a80d2831f 0x8e01180f10f31))) (q (q (w 0x3c63a681bb0f21 0x4a2061c2250185 0x346669846901a2 0x1a2085c11b0215) (w 0xa5400b412984a6 0x94c0928a56832b 0x18459a412589da 0x28a411680d902da)) (q (w 0x53e0e78537029e 0x7641008445154d 0x13f4222833482db 0x228a0b6c16d09ee) (w 0xb6c06a403b8076 0x58e0b180d4832f 0x3520ccc38b01a9 0x53406a419b870e))))))) (q (q (q (q (q (q (w 0x6861c680d4829b 0x35202ec05d01a9 0xe4406a4145828a 0x69e17980d4834b) (w 0x3520d4c38501a9 0x2cbc49141ad872e 0x6c650080d4835f 0x3520d9c2e901a9)) (q (w 0xc5406a40ef81de 0x57e0af80d4836b 0x352082c10501a9 0x44c06a410f821e) (w 0x6e647480d48227 0x3520b2c16501a9 0x45c06a41bb8fe6 0x5d60ba80d4822f))) (q (q (w 0x352090c12101a9 0x8f406a41bd86ca 0xce01980d4837f 0x3520e0c80301a9) (w 0x16c06a41c583d6 0x5060a080d480b7 0x3520e3cb4b01a9 0x5e406a41c9976a)) (q (w 0x72e597826a82f3 0x35209bc13701a9 0x2cbc02740d587c2 0x5e40cb82a8809f) (w 0x18dc1a68844839b 0x5be236816e83af 0x28e20ecc1a90031 0x352c11a84d50096)))) (q (q (q (w 0x355403e860b1966 0xc4c09380628097 0xb2031c253014e 0xc24086402d80ea) (w 0xca412980630c36 0x100405c40638626 0x6b40be830b023a 0x25a409c840707aa)) (q (w 0x407080050232 0x2e6129825f067e 0x32cc074844d012d 0x65c1b688610c16) (w 0x7405c813f08fe 0x29c0ee831300c6 0x25e2b5807d1aaa 0xcba025c04b1665))) (q (q (w 0x23ac07b82bf005a 0xea403c402d8d52 0xea03cc2ad16e2 0x182c00680390c6e) (w 0x1ae403c802c8073 0x103c0c9407985da 0x1b4c37188bb096e 0x35a03cc0f700f2)) (q (w 0x11d42928919157a 0x297c1088ac70cee 0x218401c8079027e 0x8d422680f71506) (w 0x1f43058cb30032 0x25c599804b1aaa 0x18dc06f403983b2 0x8a025c01308ee))))) (q (q (q (q (w 0x39c0bb816b0c6e 0x8e01c80130096 0x8c01cc0ab0031 0xd9c03f81c08047) (w 0x355415f8cb28097 0x8a03cc6e311d6 0xec4424023808e 0x6a456181588077)) (q (w 0x50c4d2815e80ff 0xd740e0409799a6 0x12c02e81470882 0x2f54023807c8097) (w 0x11d425889390dda 0x3ac6ac8303046a 0x58c2b5819d1666 0xf3a053c60b0046))) (q (q (w 0x1f3c105820d08ee 0x574049817f02b6 0x23e040808f15f6 0x8c0b180a7033e) (w 0x2e3c09a8166814f 0x5e408981370122 0x67400c8479032e 0x135c26040918046)) (q (w 0x39411a886100fa 0x24c01780d5008e 0x58c0ce8b330122 0x23a017c60b0046) (w 0xbc0cf802302c6 0x12c13480d4805f 0x2ac0e4404b828a 0x8c053802f0096)))) (q (q (q (w 0x14cc1528d2a8047 0xbc129808a805f 0x5140e6404b8046 0x8d40658d548117) (w 0x31c65d821f064a 0x2ccc0d28153001e 0x11d417681c70096 0x22c0d081b3040a)) (q (w 0x322047c0230ad6 0xcac05f86a51232 0x7840f28635064a 0x23c0b38d550282) (w 0xbb46a5804b1666 0x22c0d0801719a6 0x3552047c0230ad6 0x1d465982350fa2))) (q (q (w 0x12c5998475011e 0x8c0178ac304c2 0x323c066408f8ad6 0x136c4b5409198f6) (w 0x218403a8cb3046a 0x4740718cbb018e 0x352c59981a502aa 0x23ba053c1a1038e)) (q (w 0x32cc6aa80f7017e 0x352c0d082ed014e 0x12c599808f03b2 0x297c178404b8046) (w 0x66c00c408f8316 0x2ae0eb8994814f 0x6aa025c0a70095 0x2fe0cf80d10216)))))) (q (q (q (q (q (w 0x1fc0b4816f08c1 0x11dc097808b0882 0x16203fc19f034a 0x4740b48461085e) (w 0xfc429a807f0342 0x69423b812f005e 0x1fe2b58023033e 0x39c0cf845d0045)) (q (w 0x12e053804b00fe 0x1fe072833f03f9 0x34612980fd0585 0x34c07d8061018d) (w 0x12dc266847505ea 0xb411a86e3096a 0xdcc1768cb31aaa 0x68409781a5023a))) (q (q (w 0x2fd403f80d11666 0x4bc0d2811d06e6 0x6cc0d081530342 0x8c025812f03b2) (w 0xc94276818480ff 0x13b418f40df81ca 0x1fe053807e81c7 0x2cca075c2630b75)) (q (w 0x33e26684ed019e 0xaac095812d0229 0x94c19f81dd01a2 0x3f609284ed060a) (w 0xcc23782d91609 0x34ac63d80910846 0x1840b34033808e 0x34c07d8005028a)))) (q (q (q (w 0x6e4202862905b2 0x10bc0198537088a 0x5c0a8801d036a 0x11040398a528067) (w 0x1740a2808b0296 0xf4058408b82a2 0x22c0b383a116e2 0x1bc0cb403d8372)) (q (w 0xf60dc803d0322 0x1741b786bd0881 0x87c0ab80fa80bb 0xbb40b380c7000a) (w 0xd0c044406f96e2 0x10fc48387470912 0x12d425b81f9174e 0x1bf403a80c905ba))) (q (q (w 0xb403786d30dc6 0x1f46aa823501ee 0x1746598b7105da 0x11140dc803d03e2) (w 0x33405d85370a6a 0x6d4023807f0066 0x5c0a880fd1666 0xda016c0230096)) (q (w 0xd0410f862b01d6 0xbb416c8a85065e 0x32cc00c8d5503ee 0x1b8c03c86a900ea) (w 0x43c0828475019e 0xf9406f809b01c2 0x13f428083ff088a 0x11c07e8b33005a))))) (q (q (q (q (w 0x8c025801702a2 0x12ac3678784805b 0x1f411a8919087e 0x10bc659808f0cee) (w 0x4940668b330886 0x4740c381f28067 0x18c419785b9043e 0x1b3c33a83410cb6)) (q (w 0x8d407b8a5f1462 0x11140da807d1aaa 0x38c599819905da 0xcc2898293032e) (w 0x544023801d027e 0x12c016847f002e 0x24da019ccb30046 0x37c6598b33046a))) (q (q (w 0xcc26684ed0a02 0x12c011802d027e 0x8c04b80be805b 0x1182019c02d0096) (w 0x50407380a50276 0xb4019803d833e 0x7da016c0230096 0x20457d815d0126)) (q (w 0x24c3ad403382c6 0x39407680d50226 0x8c0ea8032808f 0x2e3c089404b805a) (w 0x6a4037405d833a 0x355411a8093008e 0x73c23c8019032e 0x12c02e803303b6)))) (q (q (q (w 0x8c016819d1666 0x8e01c802d02c6 0xb609781a505cd 0x19ea010c0210045) (w 0x72a011c05700a6 0x302019c2791712 0x6941d982e505c2 0x12e03284b6808f)) (q (w 0x14e62389350519 0x15bc2b8818f1115 0x11dc0d280dc80af 0x1760cf8697043a) (w 0x17402ac47700a9 0x3640158b3480bb 0x52457d406595f6 0x12a037c0871a6a))) (q (q (w 0x2c64699404b87b6 0xb657d8003005a 0x204a03cc2030341 0x232433a82b508fa) (w 0x1fe0108085188e 0x2bfa040c17b134d 0x21e19f825f022e 0x6443082ed0f95)) (q (w 0x23bc01080851aaa 0x592044c0391966 0x534037818d000e 0x1e01081b70386) (w 0x5d2045c1630389 0x18bc48a40918a4a 0xf54292843105de 0x234000833701c2)))))))) (q (q (q (q (q (q (w 0x840b1825305f2 0x23bc305807d0016 0x5f457d40938112 0x97c07080610272) (w 0x58c12982f90002 0x840498194812f 0x202407680808127 0x171440b40b18ece)) (q (w 0x1bc41a589851022 0xad426b844b0a62 0x1f43058861089a 0x844778089000e) (w 0x5d2049c0931666 0x124436483dd081e 0x1494210848f07ee 0x24545138bd50cba))) (q (q (w 0x1b2c15a84ad089a 0x15c35b89130d5e 0x2c47986b5130a 0x2024020808080af) (w 0x15c010800b0ece 0x8447780890afa 0x65403e80930c6a 0x14c405840418042)) (q (w 0x2ccc0038c1d00fa 0x8404986350082 0x25a020c8ef0112 0x24e00a8057849e) (w 0x3b400c823500d9 0x2ccc6aa88610696 0x10400a88ef0126 0x102036c60b0112)))) (q (q (q (w 0x1c8c0dd4093802a 0x6409783010652 0x224049856b012f 0xbb43e9409380da) (w 0x6405dc8610163 0x2c60588018817f 0x2c43b980c30ed5 0x2ccc00c82ed0042)) (q (w 0x1b40498007002a 0x10604488ef0082 0x202440a8071102d 0x307447780410eba) (w 0x224049800700da 0x2184176885e800f 0x94599801900fa 0x4840c688ef052a))) (q (q (w 0x22400b81630042 0x12043894041800e 0x58c09280d1066e 0x1b600b81bd002a) (w 0x1b459987d310c1 0xfec0de81b905da 0x63401788ef0082 0x5c0b180210242)) (q (w 0x1e0038089018a 0x11443868515102d 0x1ce44088813003e 0x3552017c02102da) (w 0x9c0004007800e 0x63405f88ee8003 0x22409081631666 0x202013cd550042))))) (q (q (q (q (w 0x355403e833f01ca 0x634477802710c2 0x2240b180210242 0x6405d8d54804f) (w 0x542b580631666 0x4840c68007004e 0x84477808902c6 0x9e31b8798800f)) (q (w 0x582003c039000d 0x58c0e48afb04fe 0x18c4177809c8083 0x69c0c6406d8c5a) (w 0x1c601081630082 0x82034c08500d1 0x4a4305404b8096 0x21400b85d100fa))) (q (q (w 0xa8430540818042 0x840408b3300fa 0x20607480170ba2 0x19a044c1ef0149) (w 0x14d42c68049006e 0x1b431882d90796 0x5c0c18cf50c5a 0x166201bc0070112)) (q (w 0x28cc1eb8475016a 0x26401b84cd12d6 0xd0410f81830112 0x11e41768b23065e) (w 0x94599809b0032 0x311c33a865b0102 0x5c0018021010a 0x355443080e9000e)))) (q (q (q (w 0xde00380031966 0xc043819b03b9 0x228a024c56b000e 0x2ccc02580818466) (w 0x196c36e86f90092 0x841268c470cea 0x1c0018d55006e 0x99443040379966)) (q (w 0x840428d4b0032 0x1c00180371aaa 0x4bc00440379966 0x94c07080308013) (w 0x1dc57d4031811a 0x1134207872b00ea 0x9f403e80ed0212 0xc45998861110a))) (q (q (w 0x5400681630c6e 0xc600380370042 0x12cc50184750205 0xcbc35386e11226) (w 0x9f404080ed044a 0x15c5998861110a 0x340b182ed0c6e 0xdc01080310032)) (q (w 0xfc3cc4031800e 0x21843058d4b112e 0xc423b848301ca 0xfe003800d0c6e) (w 0x352c44b80af0f31 0x18dc5998861110a 0xfc2b54049801a 0xc0188049012e)))))) (q (q (q (q (q (w 0xc6003803708ee 0x111401582f7023d 0x58c02d89b31a0a 0xc01881db08f2) (w 0x3552015c007006e 0xae01580070006 0x1c01584770085 0xac00a803c8063)) (q (w 0x9dc01840378062 0xdc14a802b033e 0x2da01bc021002e 0x102c007825900e6) (w 0x36c21783d500b2 0x694050800b006e 0xac0cf847708c2 0x14cc09780070062))) (q (q (w 0xac23b846106c6 0x1c2018c0070062 0xac0cf80070006 0x13540f140078062) (w 0x12a015cb3301ee 0x1bf43718c47127a 0xabc01080f7009e 0x338201bcb330063)) (q (w 0xcfc599403f869a 0x82021c0e501ee 0x94c03e804980d2 0x8454e807c8097) (w 0x54305804b1666 0x15e0ca8020809f 0x19c07784250a81 0x94c0ff81dd032e)))) (q (q (q (w 0x16600e800706da 0x77402c81af0171 0x6d4003836d03fe 0x20200ec56b003a) (w 0x13c00e8b330062 0x766598d5511de 0x8401582530091 0xae41b883f1086)) (q (w 0x8454e806b00fd 0xc60258b3301ee 0x39407b84831665 0x21fc46282b5125e) (w 0x8400c82ed0062 0xae6aa801d0056 0xbb4018c2b5125d 0x352c00c807d069a))) (q (q (w 0xae00a802a8093 0x2842025c0ab1a95 0xfe042804d007e 0x352c30580530101) (w 0x2ccc6aa802101ee 0x74015856b00c6 0x1ec407280308057 0x1e7c01080150906)) (q (w 0x14c400a87b08063 0xc459984d50042 0x30c3d6403185da 0x8400c82ed0062) (w 0x1ed401a87a30f3e 0xe400e802b0f52 0xfa00eccb30222 0x108c066402b81ee))))) (q (q (q (q (w 0x1b416c853501ae 0xd8449783411a2e 0x2ccc08e80f70482 0x14040128b1702e2) (w 0x9617680070042 0x41c1847f03ed 0x2cca000c479000e 0x940258001157e)) (q (w 0x64176812f003a 0x3f2000c8ef1aaa 0x1c1b681f708fe 0x7401b856b08f2) (w 0x966aa80010102 0x94031802b1665 0x355447780010ad6 0x32cc00c82ed0042))) (q (q (w 0x39c08d803c8003 0x96000801d000e 0x23bc23e86b30749 0x3554010804b00fa) (w 0x1c00080e70236 0x62407b8025003a 0xe465980011aaa 0x155420780908003)) (q (w 0x7c36986f7012a 0x182c0f9845b00f6 0x3d413881f6803b 0x23bc03e801d03a2) (w 0x11e400080070042 0x394497401d802a 0x1bc07a81f6803f 0x2c31b8163008a)))) (q (q (q (w 0x4009819f1296 0x1e2009c01d000e 0x9c40b2401d832e 0x3d40e8802102c6) (w 0xae0008025800e 0x89403d82b31251 0x23bc0408d5503e6 0xc601580130042)) (q (w 0xbb40658475037d 0x394030805f0342 0x3640328afb07b6 0x6246aa814d044a) (w 0xc400d8051033e 0x401080130056 0xd84176801e8027 0x94020802f01b2))) (q (q (w 0x754477802102c6 0xd040098001000e 0x4c0ea8b0b002a 0x355200dc0070002) (w 0x58c06c80e50092 0x23bc00d81d50042 0x5400380010026 0x400980bd00ae)) (w 0x1b800e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13020692638),(1,1581239),(3,1589400),(4,11544100999),(5,1761313),(6,15033966698),(7,98967590600843),(8,1116999370014802054),(9,123158323003574),(10,1974503),(11,238),(12,178),(13,106665514287136),(14,873782999904239750),(16,1589294),(17,2951672724171771723787),(19,10469859356),(20,247723820377620494),(22,7121195401561259589785),(25,269902968788015713165857013770),(29,8486511197880333598752),(33,84666086580247),(35,8892199939423237046288),(41,299612622925977292534741983254),(42,1008912430007451681),(44,9187496485382874742940),(45,1013430875458117791),(46,1121519465470869537),(49,1117016966831816886),(62,1966192),(64,1884262),(65,36573585103523594035707921),(69,12282224790),(71,86444911365854993513177114),(81,1085491218275115161),(83,155),(84,1076487319770038487),(86,995394484165582994),(89,118211594469526),(105,14094516378),(108,87971601793174),(120,702640713821069345),(121,1008893187614277665),(122,87421443252359),(124,702640715029028897),(144,1204271),(145,1008918480274292890),(151,181),(152,1013428126678778009),(153,8301971694054998024345),(157,9187559536326004449433),(158,968380033428308121),(167,8301750991831511990319),(177,1302683),(184,123708078497937),(185,702640713820807199),(192,65289705903537476936605844),(203,106664641511558),(210,1581229),(216,123705729687699),(223,14094516383),(228,11946770591),(249,1179664),(257,873792345753075846),(259,124804368777350),(270,1581237),(272,86743637538542289527496718),(290,6789212565475876470904),(297,1761491),(312,87971601719435),(330,131957436235823),(333,15235440819),(351,10551929453568162258958),(475,869296444452053131),(492,1085473624411078809),(499,117661167575174),(513,1013429226861772953),(546,123709890822338),(571,1581213),(574,231450956193814),(575,1269899),(693,1884387),(736,86744597003439445391958033),(773,1835104),(843,1121502421430042769),(921,14508844018487257410486289),(1019,131956428898385),(1143,1572928),(1189,87971601784979),(1218,3481969),(1271,1013397337668722827),(1384,1949855),(1405,87971601793166),(1433,1753174),(1480,86871082655759),(1488,106114214731921),(1571,1288055334098952214),(1625,1294366),(1701,2031736),(1706,1490998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576214 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x53c07c863701e1 0x7e00381b10042 0x3d40b189ef0039 0x23ba00ec0070362) (w 0x4c00d801d003e 0x40404540138002 0x600380010026 0x4e08383e30165)) (q (w 0x5c27a80a900b1 0x6e000800708ee 0x1a5c0d282450031 0x7a430e8375043a) (w 0x3a00cc0070002 0x24008400f825e 0x45d081a5001e 0x48400c8009800e))) (q (q (w 0x170404740118042 0x84659807d03e6 0x1fdc00680010006 0x311a00cc0011666) (w 0x35540f980430b82 0xc0108cb300fa 0x6409f801d8002 0x1fdc006805d0036)) (q (w 0x6600080150022 0x4c103847f0039 0x1c005825300c6 0x84090800d0006) (w 0x400a80110fee 0x3dc04140138032 0x182c6aa8d4b03e6 0x40018b331966)))) (q (q (q (w 0x5431b80f2802b 0x3400880190026 0x3dc02940118002 0x87402382948027) (w 0x1c010801706ea 0x4c6a540158002 0x32cc040860b1aaa 0x2ccc00080030042)) (q (w 0x54004401380c6 0x8404f81e90242 0x260088001000e 0xea00ac4770001) (w 0x17402c80178c6e 0x442b5800908ee 0x15ac0098001001a 0x15400080030022))) (q (q (w 0x722004c0010012 0x3fc4a58203032e 0x40e9816301b2 0x9742cc4011800e) (w 0x40e983b3005a 0x3400b8013800e 0x6fc1e5829b07ce 0x17c03081c90246)) (q (w 0x44138800f076e 0x4f457d81a501fe 0x74c23b816301b2 0x3600480070002) (w 0xf9c009829515a1 0x48c0df829b0796 0xedc02f80610392 0x2bec0d28005001e))))) (q (q (q (w 0x74c23b81630022 0x2c01080070012 0x42002c00d0002 0x141ec81a5001e) (w 0x24003800103a6 0x8c01985e2800b 0x1ccc4c28347110e 0x88423e80290b82)) (q (w 0x114415b86750cee 0x7cc65982bf01ee 0x2e446aa8d4b00fa 0x5c40988b330042) (w 0x28c09d800303da 0xe0008005000e 0x32cc0d1802702e5 0x54001817103e6))) (q (q (w 0x602001c007000a 0x6941db81330806 0x4429a8445015a 0x11dc09781ed00b6) (w 0x1400181b10002 0xe1df8001800e 0x34a000c3bd0001 0x18001014e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h94 h95 h109 h117 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576214 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4035,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z317,Z4138,Z317,Z317⟩,(R u82 Z1109 82),(R u109 Z2103 109),Z3493⟩,⟨Z544,Z1285,Z2268,Z3799⟩,⟨(R u94 Z716 94),(R u61 Z1466 61),(R (R Z2615 u55 55) u59 59),Z3945⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,Z922,(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z363,Z4156,Z363,Z363⟩,Z1171,(R u98 Z2154 98),Z3572⟩,⟨Z563,(R u94 (R u82 Z1331 82) 94),(R (R u109 Z2327 109) u125 125),Z3866⟩,⟨Z778,(R (R u94 Z1552 94) u126 126),Z2652,Z3965⟩⟩,⟨⟨⟨Z185,Z4076,Z185,Z185⟩,Z966,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u61 Z3183 61)⟩,⟨(R u1 Z424 1),Z1201,Z2209,Z3635⟩,⟨Z619,Z1394,(R Z2381 u126 126),Z3905⟩,⟨Z794,(R u98 (R u65 Z1695 65) 98),(R u61 Z2709 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),Z2053,Z3339⟩,⟨(R Z509 u66 66),Z1226,Z2242,Z3722⟩,⟨(R u109 Z659 109),Z1426,(R Z2482 u128 128),Z3925⟩,⟨Z816,Z1782,(R (R Z2881 u55 55) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2965⟩,⟨⟨Z329,(R Z4144 u117 117),Z329,Z329⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2119 34),Z3505⟩,⟨Z548,(R u18 Z1296 18),Z2273,Z3830⟩,⟨(R (R Z747 u31 31) u47 47),(R u94 Z1481 94),Z2623,Z3950⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4060 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z391,(R Z4160 u117 117),Z391,Z391⟩,(R Z1180 u95 95),(R u98 Z2161 98),Z3579⟩,⟨Z588,(R (R Z1363 u31 31) u59 59),Z2342,Z3875⟩,⟨Z782,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2678,Z3972⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4082,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z973 18),(R u39 Z2016 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z440 65),Z1211,(R Z2221 u123 123),Z3644⟩,⟨Z645,Z1399,(R u127 (R u109 Z2420 109) 127),Z3911⟩,⟨Z804,(R u98 Z1732 98),Z2776,Z3992⟩⟩,⟨⟨⟨Z244,Z4116,Z244,Z244⟩,Z1038,Z2057,Z3439⟩,⟨Z518,Z1230,Z2253,Z3747⟩,⟨Z665,Z1430,Z2488,Z3933⟩,⟨Z820,(R Z1795 u103 103),(R Z2906 u128 128),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4045 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z906 82),(R u39 Z1868 39),Z2990⟩,⟨⟨Z340,Z4148,Z340,Z340⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3539⟩,⟨Z555,(R u18 Z1308 18),(R u109 Z2306 109),Z3848⟩,⟨Z757,(R u94 Z1528 94),Z2633,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z402,(R Z4164 u126 126),Z402,Z402⟩,Z1187,(R (R Z2191 u47 47) u59 59),Z3615⟩,⟨Z605,Z1369,(R Z2354 u45 45),Z3897⟩,⟨Z786,(R u94 Z1646 94),Z2682,Z3977⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4090,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z997 82),(R u39 Z2021 39),Z3323⟩,⟨(R u65 Z449 65),Z1215,Z2227,Z3686⟩,⟨Z650,Z1404,Z2446,Z3915⟩,⟨Z808,(R u98 Z1739 98),(R u127 Z2837 127),Z4002⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4120,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1071 u117 117),(R Z2061 u103 103),Z3460⟩,⟨Z525,Z1262,Z2257,Z3761⟩,⟨(R Z695 u30 30),Z1437,(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨Z824,(R u34 Z1803 34),(R Z2910 u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R u82 Z912 82),(R u34 Z1910 34),(R Z3016 u126 126)⟩,⟨⟨(R Z350 u103 103),(R Z4152 u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1159,(R u98 Z2145 98),Z3546⟩,⟨Z559,(R u82 Z1323 82),(R u109 Z2317 109),Z3860⟩,⟨(R Z774 u95 95),(R u94 Z1538 94),(R Z2644 u123 123),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z172,Z4072,Z172,Z172⟩,Z961,(R u39 Z1965 39),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u1 Z411 1),Z1196,Z2197,Z3619⟩,⟨Z615,(R (R Z1389 u95 95) u123 123),(R u109 Z2362 109),Z3901⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),Z2693,Z3982⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1007 82),Z2029,Z3328⟩,⟨Z472,Z1222,Z2232,Z3706⟩,⟨(R u109 Z654 109),Z1421,Z2468,Z3919⟩,⟨Z812,(R u39 Z1751 39),Z2859,Z4006⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4134,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1083 18),Z2093,Z3465⟩,⟨Z539,Z1274,Z2262,Z3787⟩,⟨Z704,Z1441,(R u98 (R u82 Z2586 82) 98),Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),(R u61 Z2919 61),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u39 Z318 39),Z4139,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u94 (R u82 Z1113 82) 94),Z2106,Z3495⟩,⟨Z545,Z1286,Z2269,Z3816⟩,⟨Z719,(R u61 Z1467 61),(R (R Z2619 u55 55) u59 59),Z3946⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4057,(R u1 Z101 1),(R u1 Z101 1)⟩,Z934,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z383,(R Z4157 u126 126),Z383,Z383⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3575⟩,⟨Z564,(R u94 (R u82 Z1332 82) 94),(R (R u109 Z2328 109) u125 125),Z3868⟩,⟨Z779,Z1606,Z2664,Z3966⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,Z967,Z2011,(R u61 Z3185 61)⟩,⟨(R u1 Z426 1),Z1202,(R Z2217 u123 123),Z3637⟩,⟨Z620,Z1395,(R u127 (R u109 Z2411 109) 127),Z3907⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),Z2753,Z3988⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4101 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1012 82),Z2054,Z3341⟩,⟨(R Z510 u66 66),Z1227,Z2247,Z3724⟩,⟨(R u109 Z660 109),Z1427,(R Z2484 u128 128),Z3927⟩,⟨Z817,Z1792,(R (R Z2883 u55 55) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z901 82),(R u98 Z1840 98),Z2966⟩,⟨⟨Z331,Z4145,Z331,Z331⟩,Z1129,(R u34 Z2122 34),Z3506⟩,⟨Z550,(R u18 Z1297 18),Z2274,Z3831⟩,⟨(R (R Z748 u31 31) u47 47),Z1490,Z2624,Z3952⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,Z948,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z398,(R (R Z4161 u117 117) u126 126),Z398,Z398⟩,(R Z1181 u95 95),(R u98 Z2163 98),Z3587⟩,⟨Z590,(R (R Z1364 u31 31) u59 59),Z2343,Z3881⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),Z2679,Z3974⟩⟩,⟨⟨⟨Z194,Z4086,Z194,Z194⟩,(R u18 Z974 18),(R u39 Z2017 39),Z3317⟩,⟨(R u65 Z443 65),Z1212,(R Z2222 u123 123),Z3680⟩,⟨Z646,Z1400,(R u127 (R u109 Z2424 109) 127),Z3912⟩,⟨Z805,(R u98 Z1735 98),Z2795,Z3995⟩⟩,⟨⟨⟨Z275,Z4117,Z275,Z275⟩,Z1048,(R Z2058 u103 103),Z3445⟩,⟨Z519,Z1231,Z2254,Z3756⟩,⟨Z671,Z1432,(R Z2537 u117 117),Z3934⟩,⟨Z821,(R u34 Z1800 34),(R Z2907 u128 128),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z907 82),(R u109 Z1887 109),Z2994⟩,⟨⟨Z343,Z4149,Z343,Z343⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3540⟩,⟨Z556,(R u82 Z1316 82),(R u109 Z2309 109),Z3849⟩,⟨(R Z771 u95 95),(R u94 Z1529 94),Z2639,Z3957⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4066,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,(R u98 Z1949 98),(R Z3123 u128 128)⟩,⟨⟨Z403,Z4165,Z403,Z403⟩,Z1190,(R (R Z2193 u47 47) u59 59),Z3616⟩,⟨Z612,Z1370,(R u109 Z2356 109),Z3898⟩,⟨Z787,(R (R Z1657 u95 95) u128 128),Z2690,Z3978⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4092,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z998 82),Z2025,Z3324⟩,⟨(R u65 Z450 65),Z1216,Z2228,Z3688⟩,⟨(R u109 Z651 109),Z1407,(R (R Z2458 u47 47) u64 64),Z3916⟩,⟨Z809,(R u98 Z1740 98),(R u127 Z2841 127),Z4003⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4121,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1072 u117 117),(R Z2062 u103 103),Z3462⟩,⟨Z529,Z1265,Z2258,Z3762⟩,⟨(R u94 Z700 94),Z1438,(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨Z825,(R u34 Z1811 34),(R Z2911 u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4051,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),(R u34 Z1916 34),(R Z3017 u126 126)⟩,⟨⟨(R Z351 u103 103),(R Z4153 u117 117),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1161,(R u98 Z2148 98),Z3557⟩,⟨Z560,(R u94 (R u82 Z1325 82) 94),(R (R u109 Z2323 109) u125 125),Z3861⟩,⟨(R Z775 u95 95),(R u94 Z1540 94),(R Z2645 u123 123),Z3962⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,Z962,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u1 Z417 1),Z1197,Z2200,Z3620⟩,⟨Z616,(R (R Z1390 u95 95) u123 123),(R u109 Z2364 109),Z3902⟩,⟨Z791,(R u98 (R u65 Z1689 65) 98),Z2696,Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4097,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1008 82),Z2031,Z3333⟩,⟨Z486,Z1223,Z2233,Z3716⟩,⟨Z656,Z1423,Z2472,Z3921⟩,⟨Z813,(R u39 Z1763 39),Z2875,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4135,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1089 18),Z2094,Z3467⟩,⟨Z541,Z1277,Z2265,Z3789⟩,⟨(R u94 Z711 94),Z1442,(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2947,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u39 Z320 39),(R Z4140 u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1115 82),(R u109 Z2109 109),Z3496⟩,⟨Z546,Z1288,Z2271,Z3823⟩,⟨Z724,(R u94 Z1478 94),(R (R Z2620 u55 55) u59 59),Z3947⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,Z935,(R u98 Z1936 98),Z3111⟩,⟨⟨Z385,(R Z4158 u117 117),Z385,Z385⟩,(R Z1177 u95 95),(R u98 Z2158 98),Z3577⟩,⟨Z565,Z1341,Z2329,Z3873⟩,⟨Z780,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2670,Z3968⟩⟩,⟨⟨⟨Z187,(R Z4078 u126 126),Z187,Z187⟩,Z970,(R u39 Z2013 39),(R (R Z3203 u30 30) u64 64)⟩,⟨(R u65 Z434 65),Z1205,Z2218,Z3639⟩,⟨Z621,Z1397,(R u127 Z2414 127),Z3909⟩,⟨Z796,(R u98 Z1730 98),Z2755,Z3990⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4102 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1021,Z2055,Z3434⟩,⟨Z512,Z1228,Z2250,Z3726⟩,⟨(R u109 Z663 109),Z1428,(R Z2485 u128 128),Z3929⟩,⟨Z818,(R Z1793 u103 103),(R (R Z2884 u55 55) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),(R u98 Z1841 98),Z2978⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,Z1135,(R u34 Z2125 34),Z3517⟩,⟨Z551,(R u18 Z1302 18),Z2275,Z3832⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),Z2626,Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,Z949,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z400,Z4162,Z400,Z400⟩,Z1182,Z2170,Z3613⟩,⟨Z597,(R (R Z1366 u31 31) u59 59),Z2344,Z3895⟩,⟨Z784,(R u94 Z1643 94),Z2680,Z3975⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4088,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z981 18),(R u39 Z2019 39),Z3318⟩,⟨(R u65 Z446 65),Z1213,Z2223,Z3683⟩,⟨Z647,Z1401,(R u127 Z2427 127),(R Z3913 u117 117)⟩,⟨Z806,(R u98 Z1736 98),(R (R Z2801 u117 117) u126 126),Z3996⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,Z1051,(R Z2059 u103 103),Z3449⟩,⟨Z522,Z1235,Z2255,Z3758⟩,⟨Z678,Z1433,(R Z2539 u117 117),(R Z3935 u117 117)⟩,⟨Z822,(R u34 Z1801 34),Z2908,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z909 82),(R (R Z1901 u103 103) u117 117),Z2995⟩,⟨⟨(R Z348 u103 103),Z4150,(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2135 34),Z3542⟩,⟨Z557,(R u94 (R u82 Z1319 82) 94),(R u109 Z2313 109),Z3854⟩,⟨Z772,(R u94 Z1532 94),(R Z2641 u123 123),Z3958⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,(R u98 Z1950 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z404,(R Z4166 u126 126),Z404,Z404⟩,Z1191,(R (R Z2195 u47 47) u59 59),Z3617⟩,⟨Z613,Z1375,(R u109 Z2357 109),Z3899⟩,⟨Z788,Z1659,Z2691,Z3979⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4093 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z999 82),Z2026,Z3325⟩,⟨(R u65 Z452 65),Z1217,Z2229,Z3697⟩,⟨Z652,Z1413,(R (R Z2459 u47 47) u64 64),(R Z3917 u126 126)⟩,⟨Z810,(R u98 (R Z1745 u66 66) 98),(R u127 Z2850 127),Z4004⟩⟩,⟨⟨⟨Z300,Z4122,Z300,Z300⟩,(R Z1074 u117 117),Z2064,Z3463⟩,⟨Z530,Z1268,Z2259,Z3763⟩,⟨Z702,Z1439,(R u98 (R u82 Z2577 82) 98),(R Z3939 u126 126)⟩,⟨Z827,(R u34 Z1812 34),Z2912,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),Z3071⟩,⟨⟨(R Z352 u103 103),Z4154,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1167,(R u98 Z2151 98),Z3559⟩,⟨Z561,(R u82 Z1328 82),(R (R u109 Z2325 109) u125 125),Z3863⟩,⟨(R Z776 u95 95),(R (R u94 Z1548 94) u126 126),(R Z2646 u123 123),Z3963⟩⟩,⟨⟨⟨Z174,(R Z4074 u117 117),Z174,Z174⟩,Z963,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u1 Z421 1),Z1199,Z2203,Z3632⟩,⟨Z617,(R (R Z1392 u95 95) u123 123),Z2368,Z3903⟩,⟨Z792,(R u98 (R u65 Z1692 65) 98),Z2697,Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4098,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1009 82),Z2051,Z3335⟩,⟨Z497,Z1224,Z2235,Z3719⟩,⟨(R u109 Z657 109),Z1424,Z2474,Z3923⟩,⟨Z814,Z1770,Z2878,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z314,(R Z4136 u117 117),Z314,Z314⟩,(R u82 Z1103 82),(R u109 Z2096 109),Z3488⟩,⟨Z542,Z1280,Z2266,Z3792⟩,⟨(R u94 Z713 94),Z1446,Z2594,Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2948,(R Z4033 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z328,(R Z4143 u117 117),Z328,Z328⟩,(R u94 (R u82 Z1119 82) 94),Z2114,Z3498⟩,⟨Z547,(R u18 Z1290 18),Z2272,Z3829⟩,⟨Z735,(R u94 Z1479 94),Z2621,Z3948⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4059,(R u65 Z116 65),(R u65 Z116 65)⟩,Z940,(R u98 Z1937 98),Z3113⟩,⟨⟨Z386,(R Z4159 u117 117),Z386,Z386⟩,(R Z1179 u95 95),(R u98 Z2160 98),Z3578⟩,⟨Z587,Z1349,Z2341,Z3874⟩,⟨Z781,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2673,Z3970⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4081,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),(R u39 Z2014 39),(R u127 Z3260 127)⟩,⟨(R u65 Z437 65),Z1210,(R Z2219 u123 123),Z3641⟩,⟨(R Z643 u45 45),Z1398,(R u127 Z2418 127),Z3910⟩,⟨Z797,(R u98 Z1731 98),Z2757,Z3991⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4115,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,Z2056,Z3437⟩,⟨Z513,Z1229,Z2252,Z3745⟩,⟨(R u109 Z664 109),Z1429,(R Z2486 u128 128),Z3931⟩,⟨Z819,(R Z1794 u103 103),Z2891,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),Z1852,Z2989⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3536⟩,⟨Z554,(R u18 Z1303 18),(R u109 Z2303 109),Z3847⟩,⟨Z754,(R u94 Z1527 94),Z2632,Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,Z950,(R u98 Z1944 98),(R Z3121 u123 123)⟩,⟨⟨Z401,Z4163,Z401,Z401⟩,Z1184,Z2179,Z3614⟩,⟨Z598,(R (R Z1367 u31 31) u59 59),Z2345,Z3896⟩,⟨Z785,(R u94 Z1644 94),Z2681,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4089,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z985 18),(R u39 Z2020 39),Z3321⟩,⟨(R u65 Z447 65),Z1214,Z2224,Z3684⟩,⟨(R u109 Z648 109),Z1402,Z2435,Z3914⟩,⟨Z807,(R u98 Z1737 98),(R (R Z2804 u117 117) u126 126),Z4000⟩⟩,⟨⟨⟨Z288,(R Z4119 u117 117),Z288,Z288⟩,Z1063,(R Z2060 u103 103),Z3452⟩,⟨Z524,Z1260,Z2256,Z3760⟩,⟨(R Z694 u30 30),Z1436,(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨Z823,(R u34 Z1802 34),(R Z2909 u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4049 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z910 82),Z1905,Z3007⟩,⟨⟨(R Z349 u103 103),(R Z4151 u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1156,(R u34 Z2137 34),Z3543⟩,⟨Z558,(R u82 Z1322 82),(R u109 Z2315 109),Z3858⟩,⟨(R Z773 u95 95),(R u94 Z1534 94),(R Z2642 u123 123),Z3959⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,Z960,Z1955,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z405,(R Z4167 u126 126),Z405,Z405⟩,Z1192,(R (R Z2196 u47 47) u59 59),Z3618⟩,⟨Z614,Z1381,(R u109 Z2359 109),Z3900⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),Z2692,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4094 u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1000 82),Z2028,Z3327⟩,⟨Z471,Z1218,Z2230,Z3703⟩,⟨(R u109 Z653 109),Z1420,(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨Z811,Z1746,(R (R Z2855 u103 103) u117 117),Z4005⟩⟩,⟨⟨⟨Z308,(R Z4123 u126 126),Z308,Z308⟩,Z1076,(R Z2089 u45 45),Z3464⟩,⟨Z531,Z1273,Z2261,Z3764⟩,⟨(R u94 Z703 94),Z1440,(R u98 (R u82 Z2583 82) 98),Z3940⟩,⟨Z830,(R u34 Z1813 34),(R u61 Z2918 61),(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,(R u34 Z1918 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,Z1168,(R u98 Z2152 98),Z3560⟩,⟨Z562,(R u82 Z1329 82),(R (R u109 Z2326 109) u125 125),Z3864⟩,⟨Z777,(R (R u94 Z1551 94) u126 126),Z2647,Z3964⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z964,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u1 Z423 1),Z1200,Z2205,Z3633⟩,⟨Z618,(R (R Z1393 u95 95) u123 123),Z2370,Z3904⟩,⟨Z793,(R u98 (R u65 Z1694 65) 98),Z2699,Z3985⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1010 82),Z2052,Z3337⟩,⟨Z498,Z1225,Z2240,Z3721⟩,⟨Z658,Z1425,Z2479,Z3924⟩,⟨Z815,Z1780,(R (R Z2880 u55 55) u64 64),Z4010⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4137,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u94 (R u82 Z1107 82) 94),(R u109 Z2102 109),Z3489⟩,⟨Z543,Z1282,Z2267,Z3794⟩,⟨(R u94 Z714 94),Z1447,Z2604,Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2958,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
