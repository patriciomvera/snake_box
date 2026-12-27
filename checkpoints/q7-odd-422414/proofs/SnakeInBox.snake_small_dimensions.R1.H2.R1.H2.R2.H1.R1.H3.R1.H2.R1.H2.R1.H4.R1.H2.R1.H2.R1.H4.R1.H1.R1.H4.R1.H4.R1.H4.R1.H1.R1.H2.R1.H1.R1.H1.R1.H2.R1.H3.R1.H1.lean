import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 12684992653) (lf 1794139) (lf 3342701)) (node (lf 1187857) (lf 16443154581) (lf 127008828350631) (lf 128653464518686)) (node (lf 32437673615371) (lf 117661167575174) (lf 133605831098546) (lf 32437673615371)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 3506479) (lf 123705863938201))) (node (node (lf 13355835527) (lf 11745452199) (lf 53332555817037) (lf 3359103)) (node (lf 3422773267) (lf 136901614280857) (lf 136904835915945) (lf 1490998)) (node (lf 120409073901723) (lf 6107521035) (lf 16712114361) (lf 120409073901723)) (node (lf 10847144907794660253702) (lf 120410953375891) (lf 3350935) (lf 10847144907794660253702))) (node (node (lf 11476770955) (lf 132503030849681) (lf 794719) (lf 126453501706256)) (node (lf 30238247673875) (lf 4094124077) (lf 129207784521898) (lf 128657893703776)) (node (lf 18144022454287) (lf 14832738507) (lf 3285391) (lf 18144022454287)) (node (lf 12416589993) (lf 14832803989) (lf 3539279) (lf 12416589993))) (node (node (lf 3154255887) (lf 133602945163411) (lf 1859683) (lf 1245208)) (node (lf 118208171532435) (lf 175930450772000) (lf 132506990739664) (lf 118208171532435)) (node (lf 53328528793625) (lf 1504253957957533710) (lf 3490079) (lf 53328528793625)) (node (lf 129205167055019) (lf 16711950551) (lf 3514795) (lf 129205167055019)))) (node (node (node (lf 1204363) (lf 26941189349415) (lf 12765570287955624935450) (lf 3482023)) (node (lf 114910844559501) (lf 170427993702422) (lf 127008761233574) (lf 119858445107246)) (node (lf 85232590957988797898440714) (lf 7047094345) (lf 1675403390463148084) (lf 85232590957988797898440714)) (node (lf 1008894837821472912) (lf 63227757764691) (lf 3277107) (lf 1008894837821472912))) (node (node (lf 13745036271623) (lf 3288719401) (lf 123709890977997) (lf 3473791)) (node (lf 12013723795) (lf 33539064487963) (lf 1117020816129196200) (lf 126456320278586)) (node (lf 1286173) (lf 120410282221707) (lf 25636634718) (lf 1286173)) (node (lf 127005875364007) (lf 1089988771796639890) (lf 3506497) (lf 127005875364007))) (node (node (lf 13624369291) (lf 1080961229026328744) (lf 6376087583) (lf 1179664)) (node (lf 47832447000599) (lf 1532087) (lf 1639371844329504812) (lf 128658296356966)) (node (lf 10551960966121102983182) (lf 15906513101) (lf 3449251) (lf 10551960966121102983182)) (node (lf 1400875) (lf 1540282755446358038) (lf 3473751) (lf 1400875))) (node (node (lf 25840603750407) (lf 1482805) (lf 194621209395299) (lf 123155772080156)) (node (lf 6715326495144419672198) (lf 1745097) (lf 1990771) (lf 6715326495144419672198)) (node (lf 18143888220177) (lf 6510223433) (lf 3260709) (lf 18143888220177)) (node (lf 1053944579064430763) (lf 16711868569) (lf 3342691) (lf 1053944579064430763)))) (node (node (node (lf 2617368583) (lf 1360113478899417126) (lf 120410684874907) (lf 3342709)) (node (lf 7674638247921714299016) (lf 12282388647) (lf 66528037642313) (lf 102266795671606)) (node (lf 120407194837147) (lf 1712329) (lf 134706483601589) (lf 120407194837147)) (node (lf 1482925) (lf 63228026183699) (lf 3424567) (lf 1482925))) (node (node (lf 900812294652502150) (lf 3288702993) (lf 123709890928797) (lf 85771570872336)) (node (lf 14161436819) (lf 1414163272303001626) (lf 1630362445917470762) (lf 1523770)) (node (lf 6936696433977169445004) (lf 119860459298954) (lf 8657969249) (lf 6936696433977169445004)) (node (lf 1035927981531660455) (lf 7852499029) (lf 3342661) (lf 1035927981531660455))) (node (node (lf 95117487743115) (lf 32439284424723) (lf 53332555735073) (lf 102264782405656)) (node (lf 30238650327047) (lf 1499295) (lf 132507057627309) (lf 131957099724906)) (node (lf 10805829787) (lf 15906480269) (lf 3383707) (lf 10805829787)) (node (lf 58827831894059) (lf 14430134423) (lf 3391835) (lf 58827831894059))) (node (node (lf 87420906365067) (lf 12416622771) (lf 16242262243) (lf 136349911810076)) (node (lf 1261025489527685128) (lf 56630687899719) (lf 1666395641519816754) (lf 1261025489527685128)) (node (lf 2214797329) (lf 132506252353741) (lf 3211559) (lf 2214797329)) (node (lf 7315234859) (lf 16711950537) (lf 3506535) (lf 7315234859)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 120960977551514) (lf 3449251)) (node (lf 3422724115) (lf 828762948696850582) (lf 136905372803303) (lf 126456051843126)) (node (lf 120407060603019) (lf 1646729) (lf 1693423836756607080) (lf 120407060603019)) (node (lf 56628540153895) (lf 118211795902611) (lf 3359035) (lf 56628540153895))) (node (node (lf 5033287691) (lf 7583703057) (lf 1008927827197264028) (lf 102264245534736)) (node (lf 117108525670547) (lf 12550824091) (lf 129207851638955) (lf 131956025983066)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 3187075) (lf 8117414155484147122316)) (node (lf 7046832169) (lf 1810645) (lf 3359055) (lf 7046832169))) (node (node (lf 17043571204107) (lf 11289920815357093109778) (lf 12987084341976450596896) (lf 126454038577176)) (node (lf 84023517438318590189256710) (lf 175925887369248) (lf 62129454063665) (lf 1966192)) (node (lf 18144022470681) (lf 5436399631) (lf 3359007) (lf 18144022470681)) (node (lf 10994736874783114616842) (lf 15101255893) (lf 3342685) (lf 10994736874783114616842))) (node (node (lf 783705509597364358) (lf 12685090997) (lf 1612345848116297766) (lf 117658348077086)) (node (lf 50029859676187) (lf 127008023060679) (lf 133605898215603) (lf 50029859676187)) (node (lf 123705863954589) (lf 123709085524113) (lf 3359023) (lf 123705863954589)) (node (lf 15906218155) (lf 1117015867253227720) (lf 3391851) (lf 15906218155))))) (node (node (node (node (lf 141838208024582) (lf 15906349229) (lf 50033349713947) (lf 3285391)) (node (lf 97316511015053) (lf 1499191) (lf 127558852821190) (lf 131951999451166)) (node (lf 50029859659787) (lf 126457260597382) (lf 2007157) (lf 50029859659787)) (node (lf 123705863938193) (lf 1080978823225868432) (lf 3522863) (lf 123705863938193))) (node (node (lf 13355901063) (lf 792729753094504590) (lf 53332555816989) (lf 3383707)) (node (lf 5570256915) (lf 833265998702641304) (lf 136905372803273) (lf 117660227125306)) (node (lf 6862900449933387776138) (lf 7181262859) (lf 16712016057) (lf 6862900449933387776138)) (node (lf 10847144912192706764806) (lf 133605092909203) (lf 3375425) (lf 10847144912192706764806))) (node (node (lf 11476787339) (lf 132503030833297) (lf 6510338079) (lf 128652524994576)) (node (lf 17044108140551) (lf 4094124061) (lf 1941613) (lf 131956428636256)) (node (lf 18144022421519) (lf 15906480331) (lf 3293443) (lf 18144022421519)) (node (lf 11879653513) (lf 1761367) (lf 3342675) (lf 11879653513))) (node (node (lf 25840603750411) (lf 133603213598867) (lf 63229100089443) (lf 86871887822876)) (node (lf 118209782145171) (lf 696393) (lf 132506990739632) (lf 118209782145171)) (node (lf 2214846481) (lf 1504253957554880526) (lf 3522847) (lf 2214846481)) (node (lf 129204361715851) (lf 15101255833) (lf 3539297) (lf 129204361715851)))) (node (node (node (lf 9799024774) (lf 26941189349391) (lf 12765570287405265141786) (lf 3506545)) (node (lf 114910844690577) (lf 170427993604118) (lf 1908841) (lf 131953073193006)) (node (lf 87421711769747) (lf 1646791) (lf 1675405039931916340) (lf 87421711769747)) (node (lf 160532187676712) (lf 63228026216531) (lf 3309875) (lf 160532187676712))) (node (node (lf 84122371432583) (lf 3288719377) (lf 123709890977949) (lf 3506559)) (node (lf 14161207443) (lf 33539064422427) (lf 1117024664621220008) (lf 128655343566906)) (node (lf 88521223397517) (lf 129206375243915) (lf 8658034801) (lf 88521223397517)) (node (lf 127005338427527) (lf 1089990970819895442) (lf 3522881) (lf 127005338427527))) (node (node (lf 13624500363) (lf 1466419) (lf 778327) (lf 85772107743256)) (node (lf 30238650327059) (lf 1532079) (lf 132507057873101) (lf 131956831289446)) (node (lf 10551960966121102950414) (lf 14027432077) (lf 3482023) (lf 10551960966121102950414)) (node (lf 32438747504683) (lf 1540282755446259734) (lf 3490135) (lf 32438747504683))) (node (node (lf 2080497671) (lf 4094074931) (lf 133606435250403) (lf 126454307012636)) (node (lf 7895918115861830975622) (lf 1745101) (lf 64329148424243) (lf 7895918115861830975622)) (node (lf 2214830105) (lf 7584096337) (lf 3309861) (lf 2214830105)) (node (lf 1053937981860438154) (lf 16711950549) (lf 3408231) (lf 1053937981860438154)))) (node (node (node (lf 2617434119) (lf 1360113478899417102) (lf 120960977617098) (lf 3252619)) (node (lf 7674638256168252850316) (lf 12282388631) (lf 66528037642281) (lf 117659958689846)) (node (lf 102814874558611) (lf 15638077641) (lf 134706416484532) (lf 102814874558611)) (node (lf 12081004712) (lf 12470512451469814947858) (lf 3473719) (lf 12081004712))) (node (node (lf 900812294652559497) (lf 7583703085) (lf 123709890863261) (lf 86871082516496)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 1630361895557480490) (lf 1753174)) (node (lf 8117288054694580748428) (lf 128656552321162) (lf 1056881) (lf 8117288054694580748428)) (node (lf 1035923583082487942) (lf 1745107) (lf 3162439) (lf 1035923583082487942))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 12987084341976450695248) (lf 117657945423896)) (node (lf 47830836371463) (lf 1433759) (lf 130307833036972) (lf 136355146301546)) (node (lf 10671579287) (lf 8707854109071898132620) (lf 3277079) (lf 10671579287)) (node (lf 58827026554891) (lf 14430036119) (lf 3473755) (lf 58827026554891))) (node (node (lf 87420906365063) (lf 12685058227) (lf 1892455) (lf 1277980)) (node (lf 6789122479188201341064) (lf 6912925767) (lf 1666395090623021106) (lf 6789122479188201341064)) (node (lf 6509830169) (lf 123709085556881) (lf 3309863) (lf 6509830169)) (node (lf 4094042157) (lf 15101141145) (lf 3178857) (lf 4094042157)))) (node (node (node (lf 13355786375) (lf 11879702699) (lf 120410617757850) (lf 3187075)) (node (lf 1812127763) (lf 136901614297269) (lf 132506789404873) (lf 128655075131446)) (node (lf 120409073885339) (lf 1663051) (lf 206716776947828) (lf 120409073885339)) (node (lf 30239724199943) (lf 133605361361107) (lf 3391803) (lf 30239724199943))) (node (node (lf 2885902347) (lf 91882494582086001678942224) (lf 995415378645057692) (lf 117657408552976)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 129758144512202) (lf 136354072559706)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 3195139) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 2007253) (lf 3440975) (lf 11879653543))) (node (node (lf 17043571204103) (lf 133602945179827) (lf 15101305041) (lf 128653061865496)) (node (lf 118207768879251) (lf 175930450870320) (lf 13577380161132188794928) (lf 1982578)) (node (lf 2214846493) (lf 5033746447) (lf 3408159) (lf 2214846493)) (node (lf 10994736881380184383498) (lf 16711868629) (lf 3318163) (lf 10994736881380184383498))) (node (node (lf 783713206245908618) (lf 16443187381) (lf 1612345848116068390) (lf 119857371365406)) (node (lf 50031738724379) (lf 118210990497927) (lf 134156727894226) (lf 50031738724379)) (node (lf 123705863954585) (lf 132505178546321) (lf 3408175) (lf 123705863954585)) (node (lf 12685025453) (lf 1008923978503880856) (lf 3441003) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 12765570287955625001034) (lf 3375473)) (node (lf 114908697059469) (lf 30239992635415) (lf 127558852821158) (lf 136350046027806)) (node (lf 50031738740763) (lf 5436416071) (lf 66528306159701) (lf 50031738740763)) (node (lf 123705863905425) (lf 1728595) (lf 3211569) (lf 123705863905425))) (node (node (lf 13356032135) (lf 1450033) (lf 12839366271999003951132) (lf 3408255)) (node (lf 10403094675) (lf 1531963) (lf 136905372803241) (lf 119859250413626)) (node (lf 8043618171440365453450) (lf 12175328519691929477130) (lf 136905574121656) (lf 8043618171440365453450)) (node (lf 127005338443943) (lf 133605361344659) (lf 3440961) (lf 127005338443943))) (node (node (lf 13624270987) (lf 132503030800529) (lf 6376087639) (lf 131951059927056)) (node (lf 30238650343447) (lf 11658617006051033448476) (lf 62129722712141) (lf 136354475212896)) (node (lf 17044242358287) (lf 13758980237) (lf 3326211) (lf 17044242358287)) (node (lf 15637815465) (lf 47834326425623) (lf 3408215) (lf 15637815465))) (node (node (lf 2080497675) (lf 837769598330101906) (lf 194620672491619) (lf 102265050841116)) (node (lf 118208171532423) (lf 178126521466952) (lf 132506990543024) (lf 118208171532423)) (node (lf 53328528793617) (lf 1712209) (lf 3178789) (lf 53328528793617)) (node (lf 129205167022219) (lf 16711868617) (lf 3162467) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 26941189316623) (lf 121510733439179) (lf 3391859)) (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 66528037642343) (lf 136351119769646)) (node (lf 87421711769739) (lf 15638012103) (lf 136905641320661) (lf 87421711769739)) (node (lf 1417385) (lf 50033618214931) (lf 3359031) (lf 1417385))) (node (node (lf 92918464454791) (lf 7583703087) (lf 121510733455517) (lf 3539327)) (node (lf 12013756563) (lf 32439015923739) (lf 1925227) (lf 131953878499386)) (node (lf 121506840682651) (lf 129207314768011) (lf 8658034785) (lf 121506840682651)) (node (lf 127005875298439) (lf 6241820755) (lf 3547567) (lf 127005875298439))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 6376054815) (lf 86871619387416)) (node (lf 47830836371475) (lf 1532063) (lf 132507057873069) (lf 136354877866086)) (node (lf 10551960965571011592206) (lf 15906611405) (lf 3514795) (lf 10551960965571011592206)) (node (lf 58827026571307) (lf 12617996332616565440534) (lf 3539287) (lf 58827026571307))) (node (node (lf 3154239495) (lf 7852171315) (lf 15705358563) (lf 128653330300956)) (node (lf 1253401) (lf 14228750536) (lf 63228563054643) (lf 1253401)) (node (lf 2214830097) (lf 6510223377) (lf 3326245) (lf 2214830097)) (node (lf 3288703019) (lf 15101239449) (lf 3424615) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 1360113478899384334) (lf 990912328639266970) (lf 3375481)) (node (lf 7674638256168252850312) (lf 100617327796375) (lf 13282160193960348811304) (lf 119858981978166)) (node (lf 120407060603027) (lf 14027399305) (lf 136355885252788) (lf 120407060603027)) (node (lf 1368103) (lf 120410953392339) (lf 3506487) (lf 1368103))) (node (node (lf 1812062219) (lf 3288670225) (lf 1008927827197329612) (lf 95667175669776)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 130307900334283) (lf 123159932829786)) (node (lf 8117414157133615939732) (lf 1679437) (lf 1056865) (lf 8117414157133615939732)) (node (lf 1384489) (lf 14832804051) (lf 3211591) (lf 1384489))) (node (node (lf 774704907479523466) (lf 63225610002451) (lf 12987084341976450695200) (lf 119856968712216)) (node (lf 47832447049751) (lf 102266796621982) (lf 131957301805228) (lf 1917034)) (node (lf 720663361889681550) (lf 5436432455) (lf 3522841) (lf 720663361889681550)) (node (lf 58827831861259) (lf 118211661586583) (lf 3490139) (lf 58827831861259))) (node (node (lf 96216999387271) (lf 12148170901) (lf 57731273482279) (lf 100066161770526)) (node (lf 1269787) (lf 5839052807) (lf 134706483716307) (lf 1269787)) (node (lf 6509830161) (lf 132505178579089) (lf 3162411) (lf 6509830161)) (node (lf 11879686315) (lf 16711950489) (lf 3211625) (lf 11879686315)))) (node (node (node (lf 10134610055) (lf 11879702695) (lf 1810525) (lf 3219847)) (node (lf 3422740499) (lf 136901614297257) (lf 132506789404841) (lf 131953610063926)) (node (lf 120407194820755) (lf 6107537483) (lf 206716776947816) (lf 120407194820755)) (node (lf 56628540203047) (lf 120410819158163) (lf 3522875) (lf 56628540203047))) (node (node (lf 5033385995) (lf 132503030849709) (lf 1008927826794610844) (lf 119856431841296)) (node (lf 1237015) (lf 1548349) (lf 129758144512170) (lf 1785946)) (node (lf 1302559) (lf 7315628109) (lf 3227907) (lf 1302559)) (node (lf 11342766217) (lf 1745045) (lf 3457359) (lf 11342766217))) (node (node (lf 1140973575) (lf 133603213615283) (lf 15101206689) (lf 131951596797976)) (node (lf 87421443301511) (lf 175930450870304) (lf 13577380161131920359472) (lf 2031736)) (node (lf 18144022437905) (lf 1504253957957566534) (lf 3440927) (lf 18144022437905)) (node (lf 129205167038635) (lf 14430150809) (lf 3375457) (lf 129205167038635))) (node (node (lf 783713206245908614) (lf 12685058197) (lf 1612345298024710182) (lf 123155906297886)) (node (lf 32437673615379) (lf 127008023044231) (lf 134156727894194) (lf 32437673615379)) (node (lf 123705863954577) (lf 132506252353681) (lf 3440943) (lf 123705863954577)) (node (lf 11879686285) (lf 1117010369560772760) (lf 3457387) (lf 11879686285))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 12765570287955625000986) (lf 3457393)) (node (lf 97317584773261) (lf 170427993702438) (lf 127558852591782) (lf 1294366)) (node (lf 85231410240267290920763402) (lf 7047028807) (lf 66528306159669) (lf 85231410240267290920763402)) (node (lf 725166411895472272) (lf 50033618231379) (lf 3162419) (lf 725166411895472272))) (node (node (lf 7305658333200028598407) (lf 3288719405) (lf 123709890978005) (lf 3441023)) (node (lf 14161191059) (lf 33539064487979) (lf 1080992019110232232) (lf 123157785346106)) (node (lf 8043618172539877081226) (lf 129207314784459) (lf 1056863) (lf 8043618172539877081226)) (node (lf 127005875314855) (lf 981902380739747986) (lf 3473729) (lf 127005875314855))) (node (node (lf 11476885643) (lf 797232803100295312) (lf 778331) (lf 136349106503696)) (node (lf 47830836387863) (lf 103916332548268) (lf 62129722712109) (lf 1835104)) (node (lf 10551960966121102983190) (lf 14832771277) (lf 3350935) (lf 10551960966121102983190)) (node (lf 15637749897) (lf 1540282755446358086) (lf 3424599) (lf 15637749897))) (node (node (lf 3154239499) (lf 1089973376620331187) (lf 194621209362531) (lf 119857237147676)) (node (lf 118209782145159) (lf 1679561) (lf 132506722107568) (lf 118209782145159)) (node (lf 6509830175) (lf 6510223437) (lf 3195173) (lf 6509830175)) (node (lf 837765199746654346) (lf 14430052505) (lf 3309923) (lf 837765199746654346)))) (node (node (node (lf 1543626759) (lf 25841409253391) (lf 121510733439131) (lf 3424627)) (node (lf 7674566190327676371080) (lf 12416639155) (lf 66527500754985) (lf 1425454)) (node (lf 102815008792731) (lf 13490512009) (lf 136905641320629) (lf 102815008792731)) (node (lf 1482921) (lf 63227757748243) (lf 3408183) (lf 1482921))) (node (node (lf 110511187435657) (lf 62125695688721) (lf 121510733389981) (lf 83572547584016)) (node (lf 14161240211) (lf 1414163272303001642) (lf 1630362445917470794) (lf 136351925076026)) (node (lf 121506572230797) (lf 128657491853515) (lf 1056889) (lf 121506572230797)) (node (lf 819750800968704134) (lf 7852433491) (lf 3178821) (lf 819750800968704134))) (node (node (lf 86321394720907) (lf 63225610018867) (lf 778271) (lf 100065759117336)) (node (lf 47832446984211) (lf 1499311) (lf 130307900154029) (lf 1884262)) (node (lf 88521357615255) (lf 14832738445) (lf 3547567) (lf 88521357615255)) (node (lf 32438747488267) (lf 14430134471) (lf 3359067) (lf 32438747488267))) (node (node (lf 3154370575) (lf 7852236853) (lf 16242229475) (lf 131951865233436)) (node (lf 1261025489527685140) (lf 1630279) (lf 1666395641519816786) (lf 1261025489527685140)) (node (lf 6509830173) (lf 7583965201) (lf 3162407) (lf 6509830173)) (node (lf 4094009387) (lf 16711852185) (lf 3457383) (lf 4094009387)))) (node (node (node (lf 10134560903) (lf 1360112928808026126) (lf 120960977617050) (lf 3424633)) (node (lf 1204243) (lf 12282290327) (lf 13282196226605859799080) (lf 123157516910646)) (node (lf 102814874558603) (lf 1908937) (lf 2039929) (lf 102814874558603)) (node (lf 30239724216359) (lf 133605092925651) (lf 3522871) (lf 30239724216359))) (node (node (lf 2885804043) (lf 7583703081) (lf 1008927827197329564) (lf 100065222246416)) (node (lf 99516339626131) (lf 12550824107) (lf 130307900137643) (lf 126458467762266)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 3162371) (lf 8117414157133615939724)) (node (lf 3288670247) (lf 16443416787) (lf 3293515) (lf 3288670247))) (node (node (lf 1171471) (lf 11289920813158069854226) (lf 106390194929471084095471648) (lf 123155503644696)) (node (lf 47832446984199) (lf 4094042145) (lf 1974385) (lf 136355548954736)) (node (lf 1318945) (lf 5436432399) (lf 3244315) (lf 1318945)) (node (lf 10994520702001000833034) (lf 118211594469526) (lf 3178845) (lf 10994520702001000833034))) (node (node (lf 96217938911367) (lf 16443154611) (lf 1612345848116297798) (lf 102265185058846)) (node (lf 32437673631771) (lf 12027736550504451858438) (lf 134706483716275) (lf 32437673631771)) (node (lf 88521357631633) (lf 132506252353737) (lf 3309867) (lf 88521357631633)) (node (lf 12684992683) (lf 16711753881) (lf 3342697) (lf 12684992683)))) (node (node (node (lf 11208351879) (lf 97318524477583) (lf 53332555817045) (lf 3416479)) (node (lf 5570224147) (lf 136901614297241) (lf 136904835915977) (lf 136351656640566)) (node (lf 120407194820747) (lf 7181393995) (lf 16712114409) (lf 120407194820747)) (node (lf 56628540137479) (lf 133605361377491) (lf 3277117) (lf 56628540137479))) (node (node (lf 10403029131) (lf 132503030849705) (lf 6510338139) (lf 123154966773776)) (node (lf 17044108140563) (lf 4094124085) (lf 129758144315562) (lf 126458870415456)) (node (lf 18144022454295) (lf 14027432139) (lf 3260675) (lf 18144022454295)) (node (lf 15637749927) (lf 16443482325) (lf 3490127) (lf 15637749927))) (node (node (lf 2080514063) (lf 133602810945683) (lf 123709823778976) (lf 136349643374616)) (node (lf 118208171548823) (lf 1441222253529661472) (lf 132507057856689) (lf 118208171548823)) (node (lf 2214846489) (lf 1504253957957566478) (lf 3473695) (lf 2214846489)) (node (lf 129204227498123) (lf 15101255881) (lf 3490145) (lf 129204227498123))) (node (node (lf 783713206178758790) (lf 16443220149) (lf 128108608643271) (lf 126454441230366)) (node (lf 50029859659795) (lf 126458200129735) (lf 134156727763122) (lf 50029859659795)) (node (lf 88521223381137) (lf 1080987069898653896) (lf 3457327) (lf 88521223381137)) (node (lf 15906250925) (lf 1117015867118911640) (lf 3178861) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18d611c822d0c69 0x1b7e1b5844106b9 0x1562370c31105d9 0x1b8e2d185598c46) (w 0x168a372c6190af9 0x4140a346e78c46 0x16ae2a785aa8dd3 0x15342d446eb85c2)) (q (w 0x185a376c56105c2 0x1bbe2d286178c32 0x1a9a378c23905c1 0x11ac24146f3820a) (w 0x1bde1f382ec8deb 0x11622bcc6230af1 0x177237cc1670886 0x1bf60a586fb8ab2))) (q (q (w 0x1bfe2a886210a51 0x1774380c6230c41 0x1c1622c87038a52 0x17ba2ccc6230b31) (w 0x1c2623e87078a96 0x12aa380c7010c29 0xcfc370470b837e 0x1c362a785628dc3)) (q (w 0x1812387c19d0421 0x8b417047118af2 0x1c5631585288e27 0x158c294854f0c59) (w 0x15fc304855e8ac7 0x1c66161866e8e2f 0x1c6e16e82c30ccd 0x84a38ec1050291)))) (q (q (q (w 0x58c31f471f83a2 0x98c005472182ce 0x159430d85868e47 0x145212bc18b04ae) (w 0xd24271458784f6 0x64018472589ce 0x1ca638b81488e4f 0x168a395c27104c9)) (q (w 0xecc370472d8b32 0x1cbe20c841708be 0x177a398c1a90909 0x1cd62d487338bc2) (w 0x16fa2dec6090b79 0x1cde2c085bf8bc2 0x173a2a4c5490b21 0x1ce62ee85cf8c46))) (q (q (w 0x1b1a39dc61f0b35 0x1cfe0c0873d8a6a 0x15b417285470b61 0x189e31385288e83) (w 0xb7a37bc3dd0ded 0x152c2bf47358e6a 0x113c22586788e87 0x1636311858c8e8b)) (q (w 0x15742e3c6190b8d 0x15242ae47478796 0x15fc30486288abb 0x1d2610a857f8a52) (w 0x8542c1c54f0b05 0x15342b0474b8b9a 0x9642a085888a9b 0x16bc17245418ad2))))) (q (q (q (q (w 0x62c2a3856c8ac3 0x15b60f084be8a8f 0x16e22c4c46b0979 0x1d362ee85b98c46) (w 0x17143a7c61f0ba1 0x1b3c24c86d88b8b 0x157e2de855e8ea3 0x1c1c2e4475386c2)) (q (w 0x164637285908eab 0x16ea372c7470295 0xb0c33945bb8c32 0xb7c37386208e8f) (w 0x1bb40a546e78a52 0x1d5e23186808ddb 0x139a3acc4d109c1 0x18aa3adc1bb037e))) (q (q (w 0x158c0a5462b8bc2 0xc4418b84e68ebb 0x1d862a586068ebf 0x106a3b1c22b05c1) (w 0x18643074765870a 0x183430f858e8c1f 0x154430a851c8ecf 0xb7439682b08aa3)) (q (w 0x85c2c882868ed3 0x14da2c8c25303a2 0xc2b2876b8c36 0x7340e9876d8316) (w 0x1dc6282851a8edf 0x85a306c61f0c19 0x14dc001477383a2 0x47400545378a72)))) (q (q (q (w 0x166c30f857a8a73 0x1abc0e8868c8af7 0x1dd622086c68b37 0x11f22a7c54f0b39) (w 0x152c2c9459d833a 0x11c02484c08eef 0x10c02284c08ef3 0x152e2a585a68087)) (q (w 0x1da629382c30ed1 0x1da22a5c54b0c0d 0x18242fe460784a6 0x17be3bb85ee8ed3) (w 0x17e23bbc2530561 0x153c15745f98c3e 0x1c4638882128ef7 0x146a3bec19d050d))) (q (q (w 0x149c378477f8a06 0x1a2c11586448de3 0x1e06103822d0d17 0x106a31ac6350d15) (w 0x18642f6468b873e 0x1e0e21482ec8c33 0xc443c2c3b905d9 0xc2c1814787868e)) (q (w 0x1e261a084168607 0x138427281c50951 0xf641ef82ec8f17 0x1e3e0bc845e8f1b) (w 0x1e0a3c8c3f105d9 0x17bc1454783884e 0x9c415145ef88f6 0x1c4638884da8f27)))))) (q (q (q (q (q (w 0xb94001876b0b5d 0x934128876c8b5f 0xdde1bb82ec8ed7 0x117a3a0c7410315) (w 0x1cd422a47958622 0x10dc17584388e6b 0x10e62f0860a886f 0x105c1dfc3bf09f5)) (q (w 0x10ac20b460b8736 0x1e6618583d68f2f 0x2422a0c5410315 0x106a3cdc347069e) (w 0x31c0a347898f12 0x187c2ad479d889a 0x14a4380851a8c3f 0x1e7e38184548e03))) (q (q (w 0x10143d0c74f0c49 0x11ac27d47a38a52 0x104c02483328f4b 0x15740a547a7882e) (w 0xd3426947a98512 0x6c18780308f57 0x1eb624c84e6861f 0x16ba2e8c61f0ba1)) (q (w 0x14a21c3c38d070e 0xfb4176461f8c52 0x122c273462987e6 0xb8428e82250f5f) (w 0x1e461f587908f63 0x10221bbc37106ed 0x1eaa3d9c31f01f2 0x1eae27384e103fe)))) (q (q (q (w 0x10142fe86090ba5 0x11622e9c31f0966 0xdb40a485fd8df6 0x3dc0a3460980be) (w 0xbb41ca83308df7 0x10e621c85de8f6b 0x115a2efc36b09b5 0x17f40a347b786d6)) (q (w 0x1ee61b484588bfb 0x18ae294862b0b95 0x158c37447bb8796 0x189631285288f7b) (w 0x172a172c5b105c9 0x3543dd45b18bc2 0x1eee00481e68b97 0x153c31647bf84ca))) (q (q (w 0x1f0e29482b50f83 0x18b42cbc5ad0b2d 0x1e7a3e2c5290512 0x55c22f47c782e6) (w 0x188c2ee84528f93 0x1882229c5290c42 0x12342a8c5290aa2 0x188e17983c68c43)) (q (w 0x1f2e25081a70909 0x1f36287825b09f9 0x114a3e7c3b3074d 0x94180445386d6) (w 0x1f4e24187d1890a 0x1c2e241870b0911 0x1f560e4831b097d 0x1f5e19384290825))))) (q (q (q (q (w 0x1f66287825b09fd 0x14523edc3270825 0x1f7627d850104ee 0x14a22eac5e10ba9) (w 0x35414445e18f82 0x17862f082b08f83 0x12f425d804b0661 0x16ee2dd85ec8fbf)) (q (w 0x17b629487a1080d 0x1b7a3d0c2f306b9 0x126427046df85e6 0x1f8e02f81488fc3) (w 0x1d4e02f87530291 0x1be20dec1bd0e4d 0x112437446f98a6a 0x1c9e29a87348dd3))) (q (q (w 0x17f2304c44f0c11 0x113c3a945fd8886 0x150e2a180028e6b 0xa2a2c5450005) (w 0x14f4001453b8a76 0xe29f80028a7b 0x62a29fc5650315 0x15a40c545658ace)) (q (w 0x62e2b5818a8acf 0x1552294c62d0a51 0x186c2f245558b5a 0x15ae30d85b28ad3) (w 0x15d22b7c61b0add 0x187429d45758c36 0x159630e85648a77 0xa29ec6130a79)))) (q (q (q (w 0x180c2b340038c06 0x16b62ed85b68acf 0x15122a1c5db0a85 0x59430445458b42) (w 0x168622685ca82cb 0x9922d9c75508ed 0x79c2448191035a 0x2c15b83a705fa)) (q (w 0xbf41d345b78162 0x1e822e5c0b10016 0x12a427345db863e 0x12a626981ff031a) (w 0xb722f2c31f0815 0xc7c3d146038586 0xe9c05884fc8c13 0x186e1a684e48c27))) (q (q (w 0x162a30ec6ff0b45 0x3dc158458b8a86 0xed41df462d8586 0x13f41db8500877f) (w 0xd8c2af8148876f 0x17162e2840a8abf 0x138427381ff09a5 0x2ae05583a68ea7)) (q (w 0xdcc3aac18308bd 0x187417047a18866 0x1f962b181468f47 0x122c17086ef0a39) (w 0x1f9e27284e1044a 0x1fa6125838509fd 0x1eaa3f5c5a305c1 0xcfc20947ed8932))))))) (q (q (q (q (q (q (w 0x158e2b1879c8fdf 0x1e9a3f8c2fd07ad 0x187416e47f38736 0x1fde0fc84d48feb) (w 0x17d424a47f98982 0x1da42e445f58aca 0xbcc23183c7095e 0x14e23fdc38b063e)) (q (w 0x152c26e4539823e 0x29405d454b85c2 0xf5a052c13b026e 0x5bc39347fd8042) (w 0x122c0ca84848e4f 0x1ffe129851d050e 0xd8a400c46b0fb9 0xbd617a83cb001e))) (q (q (w 0x121a401c46b0975 0xcdc1ae480585f2 0x16ac3d8433b8676 0xd9431386170a52) (w 0x201e196841886bb 0xc9c25d48098232 0xd14047480b8996 0x1fc607387f0901b)) (q (w 0xcf619e8337095d 0x1302407c1f703cd 0x20461968419008e 0x204e244830d0909) (w 0x1452393c2c30e4d 0xd043ef481584fe 0xea240bc46b1006 0x1f5c40cc419015e)))) (q (q (q (w 0x206e1758429064e 0x1bd240ec37708bd 0xf6440e481f8616 0xb9c24d87529043) (w 0x209618d84189047 0x1c12413c3ef05d9 0x10b4176482986d6 0xd343fb442d885e)) (q (w 0x115a3fbc4bb0982 0x940d747038e06 0x1382012c4850906 0xf32415c4cb06ea) (w 0xbb2416c38f019a 0xf6c176482f8946 0x11c0f3483187ca 0x133e25d84c1099e))) (q (q (w 0x20ce241830b0fa5 0x13821fbc3f7104d 0x206420948278996 0x20d608a84169033) (w 0x75a41bc5430ae5 0x13ba0ebc53f0aea 0x1bb2277c6270c1e 0xe143c4457580be)) (q (w 0x20ee0fa82469073 0x209a311c38b0c45 0x18ac311482786ee 0x20f61d285008c57) (w 0x51a41fc3111045 0xd0c2094841818a 0x97427f4843869a 0xcfc27048458a1e))))) (q (q (q (q (w 0x184e30984fa908f 0x79a424c4cb05d9 0x15942c2484b83f2 0x10b420c423b8476) (w 0x123c0cc84788b0b 0x213e06a814a909b 0x13ea3c2c3410f09 0xd0c27048518a1a)) (q (w 0xb9c17583f890a7 0x215606a86e887f3 0x1d4a254c3430951 0x12a43c5475390a6) (w 0x10e621c84588953 0x20d2429c1ad090d 0xecc1d54835874a 0x21660dd81ae90af))) (q (q (w 0x116428e84d905c1 0x1bfc39986170b46 0xf2226cc7150c4e 0x42c0aa485b8716) (w 0xf84214881890bb 0x153c159485f8f22 0xbb41a684e090c3 0x144e1dd851290c7)) (q (w 0x1c2a432c0fb080d 0x11ac260486788d6 0x21ae18f840890d3 0x21b611382290a7d) (w 0x21be07f81030a85 0x21c6219843105d9 0x62a439c2bf05b9 0x216243ac2270452)))) (q (q (q (w 0x13ea10fc01f043e 0x11ac42cc3bb0766 0x1064057841290ef 0x1b9606386e490f3) (w 0x209e1f588270f21 0x188a055c3b30155 0xcc22e2c38b0b8a 0x1c52311c4bd0686)) (q (w 0x70c187487b8a6a 0x1fe243ec08f0126 0xbb23fcc80308d6 0x21dc419887f862e) (w 0x143c27e488188d6 0x654244488384ba 0x221e30c8478910b 0xe02444c5830425))) (q (q (w 0xee420b488b867e 0x2a4005488d85da 0x13ec13b8264911f 0xc0c1eb48918a02) (w 0x22561cf85009127 0xe7c27d82770a01 0x22660f7876c912f 0xe7c44b82650a01)) (q (w 0x22363c4888c912f 0x226e07280e10015 0x120c24481bf035d 0x227e0b98654913b) (w 0x2232378c1710de1 0x228e1d088a18f32 0x12ea452c3e70859 0x842425c4c11096)))))) (q (q (q (q (q (w 0x94c14348a78b06 0x22ae10482ae9153 0xc0a451c11d1145 0x1222181c3d70042) (w 0xbb2456c01f0042 0xed41d448af8ebe 0x22c60ce86be8753 0x21223d7c3650f5d)) (q (w 0x21fc29248498ebe 0x139c26a487f8e56 0x1494151818d0382 0xfdc17686e1062e) (w 0xadc44184bd0982 0x13f427d80b110fe 0xd0c260487f90b2 0x1cd434348b3897a))) (q (q (w 0x158c317473586de 0x14cc39a86330c76 0x3d40ab86d90e8a 0xfec20c809108be) (w 0xbbc17e85cb061e 0x22b40d582d30912 0x6440c7800b03ce 0xc3e05882b704ca)) (q (w 0x78c44e83cf0601 0x168431b4563800a 0x1cfc39a86330c76 0xc3c07981570db2) (w 0x8c17782750e56 0x86c00d809105fa 0x106409180f5115a 0x2c0d584890b96)))) (q (q (q (w 0x9940c881e705a6 0x129c2b180b1056e 0xd241a183510996 0x9940c782e7069a) (w 0x8e05888b3056e 0x8842728489094d 0x184c0f383cf0436 0x12ec193832b067e)) (q (w 0x63c0c885250046 0x22cc15b82650e56 0x13ec058887f05ce 0x18ca011c85909fa) (w 0x1d72079c06100de 0x22c434b430f80de 0xd461b7863e8657 0x129e19384290831))) (q (q (w 0x19ba2b1c77d0d1d 0x172e356868301ee 0x12f231dc0c50dd9 0x14cc36c4735899a) (w 0x1d161b5835e8e7f 0x19fa3bdc77b0a51 0xed41d5477d85e6 0xedc2c343ab881e)) (q (w 0xd24269440f89fa 0x22c627184e710ff 0x122245ac8130601 0x11ac24248b788d6) (w 0x22ee17784889173 0x19ca1dac3b5074d 0xddc27348bd8846 0x23061d18892917f))))) (q (q (q (q (w 0x1a6245ec8bd0d79 0xc741c348c388c6 0xba421d431d8642 0x22f4363438785ce) (w 0xdcc1bc82ec917b 0x23160fc819286f3 0x13f2463c1190831 0x64a138c27b04e2)) (q (w 0x2326121827b848a 0x208e17483771045 0x138a2b5c56b0a7d 0x108c3cf48cb8932) (w 0x48e0248122919b 0x21aa3e3c5350f8d 0xbb2467c6250e9e 0x16ec23b48d186f6))) (q (q (w 0x1f3e41887ce8b77 0x207a469c1d10961 0x1284242481f862e 0xc0400383a691ab) (w 0x236639b821491af 0x236e27e825b0045 0x2376265849b05d9 0x6a60d482c903cd)) (q (w 0x49a46fc6110a11 0x14b436e41278092 0x14d43d148e18d8e 0x1c2430f48e382e6) (w 0xbcc23d470988c6 0xba4175838288f7 0x239e18f86d491cb 0x3ca474c2e70c51)))) (q (q (q (w 0xeec42448eb86fa 0x22c2424c8b10a4a 0x56442048ed894a 0x18cc0ba867c9083) (w 0x10ac39747218e42 0xcfc1a484be91df 0x23ce037814a91e3 0xfea47ac3df0f05)) (q (w 0x2aa1fdc2e705d6 0x2bc1d540ab87a2 0x216e222885a8757 0x176a3d9c4470f65) (w 0x113c3f145db888e 0x1126224871c8fc7 0x213a38ec44d1059 0x110c43d482d889a))) (q (q (w 0x1ede29887b6909f 0x23b2315c4470c55 0x111c2e9487b831a 0xbd622582f48ba7) (w 0x1712229c53108a5 0x113437245c5888e 0x6a60d48298889b 0x1f9a372c3eb10bd)) (q (w 0x14bc3d847e78a5e 0x1ec002807c8f63 0x1f6220874480f7 0x1c4a3a2c4410f6d) (w 0x110422947b78a66 0x1826223860888a7 0x13f23fdc44b0ff5 0x1ff242fc3b70a2a)))))))) (q (q (q (q (q (q (q (w 0x107420b401d803a 0x1bd423587d08ffb 0x23b623184788fa3 0x131626384c50e81) (w 0x11a23a0c36d0c91 0xcfc19848f78bd2 0x23ee17986ce91f3 0x23f624288130955)) (q (w 0x1236367848d0db9 0x12f425d804b03cd 0x12c0fa81e691ff 0x14922c4c5891006) (w 0x22cc26a427f84fe 0x22d42444901897a 0x240e219878c916b 0x167a482c1ef03ad))) (q (q (w 0xcfc19945678ace 0x167e08d84188667 0xa223fec3850ff9 0xa740c9490784a6) (w 0x12c345429b8536 0x3dc333429d808e 0x242e0a484491213 0x1ad2486c4990049)) (q (w 0x414484490f863e 0x35406286529213 0x17be0ce85ee8ca7 0x198a488c52d0e09) (w 0x1792489c0fb020a 0x3e433245e5888e 0x19dc06386a2922b 0x31c34946a38ca2)))) (q (q (q (w 0x14a2327c6530c9e 0x6743664653914e 0xe7c45046938d3e 0x1a2c18b8784914f) (w 0x1bf248bc39f082e 0x157a37ec74500de 0x354145455f889e 0x84401b88989233)) (q (w 0x1bc33e4899842a 0x24760e482109237 0xb7248fc22d05bd 0x944146492182be) (w 0x4c402984349247 0x6743644925826a 0x249e10a871f0d36 0x24c04781c30491))) (q (q (w 0x19640af867e9253 0x24b617983609257 0x81610281ff0125 0x12c20d0c0130341) (w 0x40429b492f8ed2 0x24ce24c85249263 0x110e0b384430fe9 0x69623581a511a9)) (q (w 0x14a246ac48b0909 0xc9c25f486190c2 0x1e8431449358996 0x14041db83a6926f) (w 0x24ee1f583769273 0x88a49ec0d10a6d 0x142a111c0570392 0x15bc29f43af875e))))) (q (q (q (q (w 0x15be2f484648a17 0xde249fc3eb1039 0x1f8a4a0c45f07da 0x250e22b85e30e1a) (w 0x1f824a2c4230e05 0xc1c24b494786ca 0x1f8223ec47908fa 0x220224bc4cb06ea)) (q (w 0xbb24a4c46b1016 0x1d7e272875f069a 0xa1a4a5c499104d 0x3f4498494d832e) (w 0x24f24a7c53f1263 0x7443bd493d8196 0x117c21987908ef7 0x110e29a844292a3))) (q (q (w 0xebe27883af09e5 0x151c2b4861108ca 0x141c27845698a7e 0x13c62f3818b08ca) (w 0x18e03480630a85 0x5f4034c37d08bd 0x255640f82ec92a7 0x19e24abc37d0ea9)) (q (w 0xee43af46798c9e 0x256623588b48ebf 0x256e0fa81ff097d 0x139427384d1105d) (w 0x23461ba88d0905f 0x1841af482f905e 0x1bfc2d1871292bb 0xce619c84c88e27)))) (q (q (q (w 0xdee24d837b09cd 0x121a4afc22d0dcd 0x17dc23e49618616 0x1d524b2c54712c7) (w 0x98441e47558856 0x25060c28940907b 0x259e218837712a1 0x74438f857b0565)) (q (w 0x138e42484e28567 0x42212cc58b04b1 0x962084c53d0aae 0x8d417040a18142) (w 0xb162b382c484b3 0x16722b3c0410271 0x1ac084457b85e6 0xdac322458b80ca))) (q (q (w 0x324326484986da 0x1cd24b4c3c30c9e 0x31c47941dd83ba 0x1d260ce87488e6b) (w 0x25ae0ce82f30e11 0x17fa2efc22d0bbd 0x236449645ff8a6e 0x9dc0c948d9833a)) (q (w 0x25be029813292db 0x2522cdc59b0da5 0x14bc38949718376 0x257e299895e8e27) (w 0x178245dc4611175 0x155c083497384a6 0x18c2051c0a30a7a 0x11ea083c16f02ea)))))) (q (q (q (q (q (w 0x14d428e447b833a 0x155e3c381328a7b 0x25d6129838b09e5 0x80616382010265) (w 0x16ba445c88b0fc1 0x4fc20345af8712 0x64a4bbc38b10b6 0x23f24bcc1c503ea)) (q (w 0x744368497b835e 0x1124343497d8d5a 0x1bc33b497f8d62 0x72426187109303) (w 0x59c0b9864c8e23 0x261624386a89307 0x4c409b83c10175 0x25fe4bf86bc8783))) (q (q (w 0x1af2240c48107ad 0x13924c3c6b1020a 0xbac1ff49898686 0x38c073800a9317) (w 0x1ac40e886d4931b 0x26460f284c0931f 0xffa4c9c48b0aa1 0x1a0a185c3d70616)) (q (w 0x3e4352499586d6 0x1ba433349978cca 0x71424246fb8df6 0x1ca41094999834e) (w 0xc9c3fb88188e53 0x47c453499b85d6 0x24c18a8030933b 0x1843234315811a)))) (q (q (q (w 0x25a61418968933f 0x1ee2496c44b1259 0x112c39a47b98882 0x110622086fc8e6b) (w 0x25aa187c44f061d 0x11144bb46fd8896 0x10fe21f88cc888b 0x21aa3dcc52d0f71)) (q (w 0x14cc2ef486b888e 0x233629787628bbf 0x20ba3d1c52f0f45 0x202c4cd482f8486) (w 0x25de42b801c92d7 0x19ca4cdc06f0899 0x12342a849a181f6 0x1a1c0ac86729347))) (q (q (w 0xfb61f6881c82b3 0x1132101c2031201 0x192433088fb00be 0x1b62226c6b30d0e) (w 0x188436749a39346 0x1a1c02f8648934b 0xac43f48864934f 0x1e323f4c5990b9e)) (q (w 0x104a4d4c39f0fae 0xdcc3c649ab873e 0x15c400081a286e7 0x19ea000c56504ae) (w 0x8420d1c9131212 0x5cc3284257845a 0x15c616886828acb 0x1b62484c2d10d0d))))) (q (q (q (q (w 0x10e426e4913934a 0x26960bf81308873 0x26b60b781670cc5 0x2a4d7c1670cfd) (w 0x244c36e41138226 0x187630e87629227 0xd76489835d1221 0x6ca488c3410661)) (q (w 0x244e14c81b38eb6 0x26c605680af0a01 0x26ce0ba81730c5d 0x1a1a4dac86b0d01) (w 0xd7416889b782ce 0x26e6194858486bb 0x26ee08c81150015 0x16ba4dec3bf0869))) (q (q (w 0x112c35945af871e 0x113e22786868897 0x1a3c10a80610c91 0x149c17085a30af2) (w 0x1c4bb45798c6a 0x9841d185008c6b 0x26fe194841292ef 0x20624e0c8f50ee9)) (q (w 0x61a4e1c2eb0686 0x78412349c58272 0x111e22386bc83c3 0x1c2a4e3c2d1089d) (w 0x1c2e1cf83cf08e2 0x1e9a4dfc9bf0f4d 0x25a433c47a78fde 0x2c08e88a08cf3)))) (q (q (q (w 0xf4c1e784130652 0x11c422789c7113a 0x113a1e9c7750f1a 0x1f9c34f47ef82a2) (w 0x267c2c84969938e 0x1dd4227817d0db6 0x1f9c34686af0da6 0x1064166834312d2)) (q (w 0xbf424481950fde 0x113c22f815707a6 0xf4e3ba878d08e2 0x1a822c8c7ef0831) (w 0x12a42c8468d938e 0xb4c3ba845f07a6 0x1fbc45043d3889e 0xca400544a98e16))) (q (q (w 0x15e40ce868e8b23 0x1dd4227817d02ae 0xb4c254868d0d9e 0x164420a44a9889e) (w 0x38407283d1029e 0x1dd43c6844f0952 0x53e3ba845f07a6 0x53c1cf87ef1119)) (q (w 0x1520a7c77508be 0x53c2234055807e 0xf4e0b6862e829f 0x113c0a884a70f19) (w 0x53c3ba845f0eea 0x2704223414f888e 0x141c262414f829e 0x124428d877109b6))))))) (q (q (q (q (q (q (w 0x152c30b87610926 0x1bc41b785a50b4e 0x1b6c36a86490472 0x5f40ab85270db2) (w 0xa1a248c775089e 0xbac3f944a7849e 0x53e0a7844a8953 0x13160b581710c61)) (q (w 0x201a1e9c3d30c95 0xf7c3ba4579823e 0x112a0a7c44b029e 0x53e3ba814f07c2) (w 0x7822c8c4991065 0x12f427081c503ea 0x6ec43d41e189ca 0x169e4868499090a))) (q (q (w 0x1a360a7845b0ee9 0x16942c686170ffd 0x1dd2385c5270b46 0x12342a5477187c6) (w 0x53c1b285270472 0x11740a7452782e2 0x1e0c3d3454b8eea 0x53c3ba8311073e)) (q (w 0xdc43c647a7888e 0x1f9e0a787750db2 0x1fbe223872f0ee9 0x19823f9c3110f05) (w 0x113c3ba817b0922 0x1c2c293449189ae 0xf641bc86490de2 0x53c3ba87710cc2)))) (q (q (q (w 0x1ac44e386a10dba 0x1f9c3d384710db6 0x149c09087ee8a4f 0x111c227868d0922) (w 0xf8436e87a70fce 0x12a2090c44b0eea 0xc9c3c644918f06 0x4843ba89ab0a4f)) (q (w 0x48634684470896 0x19cc35886070db5 0xf641bc84c50d42 0x152c39780f50222) (w 0x111c0a7844f0eea 0x271c090844b0d1a 0x1dc422782cd0cc2 0x13141e941218896))) (q (q (w 0x19440b58664829f 0x111e29586d887a7 0x112e36a886b0d79 0xcba227c9a10d79) (w 0x4843fa454b8682 0x58c0ad86308c0f 0x19ec30486808d1b 0x8e406285748de3)) (q (w 0x6040c186510c72 0x1d222bac12102ae 0x1a6c364870b80de 0x1b023b8c1210d02) (w 0x59c33d477582ce 0x1f9e3ba86808f4f 0x1fbe33d815b0ccd 0x19c23fac15f0c95))))) (q (q (q (q (w 0x196a3ffc1210aa2 0x4843cf480782e6 0x22363a6845490f7 0x11ac1a683bf0875) (w 0xba421a490d902e 0x5c431f42e985ce 0x19224b4c9b30cae 0x2576090874112ba)) (q (w 0x85a4cfc5d110d5 0x15fe090819d0afe 0x26f24d0c7a70d69 0x205e40b846b069a) (w 0x139425284cd0325 0xdb44a149b389ce 0xd1c30d49438242 0x48446786c08c37))) (q (q (w 0xd1c1a6878a919f 0x14524dec4350f17 0x314220451584d2 0x111c36e444182c2) (w 0x1fd60ad87f49383 0x1b124e3c99309c1 0x1e7a4e4c6d708a6 0xdac35c49cb9306)) (q (w 0x19740b08682939b 0x273e090879f08a6 0x16943f486170efd 0x14bc0b582dd0b46) (w 0x19cc35e841d0e8e 0x1b743308121089e 0x16961f083e31206 0x1dfe09089c70db9)))) (q (q (q (w 0x1cf43bf84530db1 0xd343c3841d0d8e 0x1dfe2d283b9086a 0x10741f487c70cc1) (w 0x4842d286c70efe 0x1dfe09086fe8b4b 0x19f23e3c8070d81 0x1fa64d6866902b6)) (q (w 0x199a1bdc24106f5 0x8b416d480782de 0x1b9e09086e6935b 0x1e8a4e3c52f0db9) (w 0x2746090861b044a 0x19c436987b30d09 0xb842d187a30b9e 0x1b723d9c121083a))) (q (q (w 0x48430d82250f46 0x1abc1e989d093a7 0x1ffc0b5864c93a3 0x1eac4e9848b0fea) (w 0x10ec4e889c7059a 0x16941dc845b07c6 0x8b43d947ff886e 0x1ece4e382cd0db2)) (q (w 0x48436c87130db9 0xb2c3d9868e93a3 0x1ece3ff85a50d62 0x1ffe326816b0cc5) (w 0x1ffa4e9c7f5059a 0x274c3d947f58fea 0x10dc1f185a50d62 0x1e2e3c5878c8f67)))))) (q (q (q (q (q (w 0x27423ffc5a50d61 0x1ffc2b6868f0f16 0xf6421d834d0682 0xe1c21b87b3121a) (w 0x10ee0ad8672870f 0xe1c16683e30fe9 0xe1e35e84370ffe 0x1a1434f80f91081)) (q (w 0x1e2e090865f0ce2 0x18da3d9c06f0afd 0xe1a31bc641033a 0xffa1c3c43707c2) (w 0x10de17483b90fda 0x10c4219882305d9 0xd402e80a28863 0x173c1af840510d6))) (q (q (w 0xdb422b85dd0b72 0x1a043198121063e 0x28e16587fe80bb 0x250c0a4899f0c85) (w 0x1e7c36344338242 0xe1c218873d083a 0xd1c21b48418242 0x10de1dc83e9086a)) (q (w 0x1abc3c389930f55 0x1452486c1210e7a 0x66c27f80a10772 0x40c3e2828b0496) (w 0x21ac166867d027e 0x18243a78549070a 0x1b0434b86250c4e 0x243439e84e9083a)))) (q (q (q (w 0x1456090868f0862 0x243428a82cd136d 0x28c42085a50862 0x10c448682c9070e) (w 0x1e9a28ac5a5070e 0x145435286b5059a 0x16944208431086e 0x18243554437870e)) (q (w 0x1e9e30486c08a2b 0xe1a3bac6090ee9 0x21ec3d348419206 0x11b43ee8385138e) (w 0xb343ba86f0921b 0xe1428a8841121a 0x169420e89c70fba 0x1bc621b846d077e))) (q (q (w 0x158a3bac2cd0ffd 0x189c28085490496 0x1afc34b87a7070a 0x21ec3d3c12108da) (w 0x1c2c33e490d8e7a 0x1c2e09086bf0d2e 0x1bc41f0841d1219 0x260a486c0a3086e)) (q (w 0x107448687a707d2 0x1bc41f0873d0146 0x1ffc1648775086e 0x26dc3cf44378d7a) (w 0x271c20e82cd0d8e 0x16941c386b11206 0xdac36846f18242 0x176219805c8eeb))))) (q (q (q (q (w 0x10ce17e81ab0911 0x1dd2089c1170225 0x4841b18361063e 0x45c0378686822f) (w 0x1b1c22a85dd0b72 0xf041eb815705de 0x3a6090873d01d2 0x1b1c08b87370425)) (q (w 0x1e6c177878101e6 0x6340d78031090e 0x147c0e481eb03ea 0x98c03f84ff0576) (w 0xb3408980e90012 0xf8420e82c90d1e 0x20c41a783e9108a 0x3cc02e86c680ff))) (q (q (w 0x3d4096808f0e42 0x17639e8129083a 0x178c38688f30d0d 0xf040ab86c708aa) (w 0x39400b868f00ba 0xbf400e83d7017a 0x1e1c1a7807f000e 0xba442283e91062)) (q (w 0xf8405186b10e7a 0x169421b83870de2 0x196a00bc121083a 0x17634d86d10882) (w 0x1fe2e986c10d02 0x1774363898308a9 0x3d408784070b9e 0x1fa074c1210e7a)))) (q (q (q (w 0x3a415d82cd0392 0x13e4164868f07d2 0x11843588017070a 0xe1c37883e10146) (w 0x5e20e85a5086e 0x176435805d1369 0x178c2d5891f0db1 0xaf4166898308aa)) (q (w 0x1cf4363812107d2 0x1ac400b807f8d1e 0x10742d2843707c2 0x18ea00bc0a30de2) (w 0x19f432b822d00de 0x3a609086970d86 0x1a0c32e80c511e5 0x45a089c1210d3a))) (q (q (w 0x55c02b80e9111a 0xadc39183c1009a 0xf3c28082630572 0x1a3c166889d05de) (w 0xfa4441873d0592 0x57c07441eb8242 0x172074c67d0cae 0x3a44c184550e72)) (q (w 0x17609080f5021e 0x6421c82250f35 0x120c24488ad0916 0x178c386811306d6) (w 0xb34074818908aa 0x1a3c02e83c102ae 0x7ac00382fd0592 0xd3c1f0873d083a))))))))) (q (q (q (q (q (q (q (q (w 0x1fc09083e91106 0x5c1df84350d62 0x107437883e10146 0x10dc2a583870b4a) (w 0x240c22986b4802f 0xe1c00b86b9083a 0x107428a4017886e 0xe1416580199382)) (q (w 0x5c23683bf0fba 0x1b4202ec5a5086e 0x1a3c3048771045a 0x270420e805d0592) (w 0x1f741c28019059a 0x10dc00b846d077e 0x1d2434a40198b4a 0x1a24164806f045a))) (q (q (w 0x270416682cb0cf6 0x1a9409086b70d72 0x5c21b85a50032 0x273a02ec3e10033) (w 0x1cfc3d382cd07d2 0x64358841d0146 0x10dc00b805d0b4a 0x1af42d286b10592)) (q (w 0x661dc89bc802f 0x1761a683410ad9 0x6203fc1670e89 0x5c420881705d2) (w 0x1b2c4d784d88033 0xa1c2b186930d7e 0x19d2087c1210d1e 0x1fe34e869700fe)))) (q (q (q (w 0x2c01e800d0141 0xe141d18405080e 0x13a4281826d09fe 0x2724380810f0242) (w 0x1fc25f81e5056e 0x18943a782cd083a 0x189c2a487150e66 0xd341a0812111c2)) (q (w 0x1ffc2d283b9086a 0x210400c8017102e 0x663ff82c90146 0x1d14356407f87c2) (w 0x19dc10d81670c36 0xd3420e82d3097e 0x89448e40a18682 0xd041a6861b097e))) (q (q (w 0x28c22986ac8147 0x1074050868f033a 0x160c2ee86a90d4e 0x169434885290dfe) (w 0x5c40b83b9086a 0x286090807f0e7a 0x1cf41f489cb0e15 0x186c11282cd0242)) (q (w 0x10d402e868f083a 0x1b2c0ce869c821f 0xfa44e780e88227 0x1a3c39e841d059a) (w 0x28402e8019021e 0x1fc40b83b9086a 0x1ecc341405d802e 0x244a050c6cb0d3a))))) (q (q (q (q (w 0x96c3ec80050156 0x129414d819303ce 0x186c27084bf12b6 0x10d41a3834d0682) (w 0x205c00c83b9059e 0x5e00b805d00fe 0x5c356841d08a5 0xb2403f85a50d4e)) (q (w 0x122c443401780ba 0x12ec270857d08c2 0xd041a683470146 0x17600b86bc8033) (w 0x140203fc1210c4d 0x8e437640a38496 0x1e8a055c12100be 0x5b431940e98242))) (q (q (w 0x59c342410f8cc6 0x4842f641898d8a 0x8e625284e083d7 0x51a087c68d021d) (w 0x4840a541478242 0xd0609083c68297 0x11521a7c12108b1 0x4840a443878242)) (q (w 0x536090814c8293 0x115a1dfc1210811 0x4841e543c18242 0xf2e09083cc878f) (w 0x102a1e4c1210791 0x4841af43cd8242 0xd86090836086bf 0x1d721b1c12106c5)))) (q (q (q (w 0x4843d444058242 0x102609087c4880f 0x14a2205c1210e01 0x48431244378242) (w 0x110609087148873 0x1f0a229c1210c3d 0x4843f244558242 0xcee090833a88af)) (q (w 0x219222cc1210e09 0x48438444898242 0x13be09084ee89f3 0x1c9a28ac12111c5) (w 0x48438145298242 0x15b6090890a8a97 0x1dea2d2c1210bc1 0x4844a245b98242))) (q (q (w 0x174e09086528b9f 0x23622f0c1210e91 0x48443045ed8242 0x189609087128c3f) (w 0x25ca313c12112bd 0x484310463b8242 0x194e09087288c43 0x1bea331c1211345)) (q (w 0x4842a846898242 0xd76090835c8aa3 0x20a230ec1210c39 0x48426c468d8242) (w 0x48609087bc89b3 0x1a3a289c5131265 0x1ade0378693859e 0x139c14d81c10f25)))))) (q (q (q (q (q (w 0x132c23684991266 0x3242f741c189a2 0x198447d86a10d9e 0x1fd422645ef8d66) (w 0x2ec16881270272 0x1a3c2f782c904c2 0x7ec0fe895b047a 0xfd41f081931192)) (q (w 0x16c41e3412788da 0x1b46169844c847b 0x904330864902e2 0x49c12d85ef0d1e) (w 0x12943eb83f507c2 0x1f84270846d0916 0xddc3c881c109ca 0x49e1fa84ff09f6))) (q (q (w 0x70632786790ce9 0x23ec36785b30681 0x209c24586b30b67 0x17be23083e108da) (w 0x55c0a8879d0d0d 0x1af420c881d01ea 0x1c343b484af063e 0x3241e485cd0b92)) (q (w 0x1acc36a86610d42 0x130c26883430536 0x17bc3f0893308d6 0xf8423083770f22) (w 0x17be093838507ea 0x6c2327c3e10b21 0xb5233ac21d0522 0x64c123825d02fa)))) (q (q (q (w 0x4e4166818684bb 0x7ec12182650176 0xb4c4e241398322 0x97413982750482) (w 0x9a09cc1390326 0xa4c464807b0066 0x4e412d82d1059e 0x1394252800b0cea)) (q (w 0xd143a984110652 0xbfc05883f50686 0x1e4422f83f107c2 0x7f409580548067) (w 0x1562728353010e 0x1a1a03dc28f0e55 0xf242e6870d028e 0x64c12d86b30382))) (q (q (w 0x134403d8525094a 0x3d415c815100aa 0x55c40580330832 0xe141fa845f0f22) (w 0x49c27e80b10c9e 0xddc1f085ef0c26 0x32414c86a08067 0x17ec2e383c7017a)) (q (w 0x118427b82ef0962 0x1a3c242848703a2 0x1ac40c9823f0376 0xf8435986d50cc2) (w 0x22c4290850f07ea 0x147c1bb84e10986 0x2643b740558066 0xa24258826b0052))))) (q (q (q (q (w 0x1da416c80f101de 0x17242d585550b2e 0x5c406483c70b9a 0x192423082ef0d42) (w 0x1a3c24284870592 0x6d411f81bb048a 0x1acc36a86610326 0x130c02a88b1044a)) (q (w 0xfd41f0837709c2 0x1d64019851f0a1e 0xcc28f83770f22 0x6743a583c68053) (w 0xb4435040558192 0x5c402a844d00f7 0x914347864900c2 0x19840c988fb047e))) (q (q (w 0x134411286b30d9e 0xddc3c888bf09c2 0xd0204cc3f507c2 0x171c07a844f1072) (w 0x84c3a3857d0566 0x2c636a898f0d62 0x3be47d899b0d0d 0x147c28780290131)) (q (w 0xcc28f88270066 0x184c28781928053 0xbcc2dd83628067 0x3c6169868e8133) (w 0xa636d83eb0051 0x15405882c90d41 0x156112868f0d9e 0x152058c2410da1)))) (q (q (q (w 0x192441d8061097e 0x15634786cf05e6 0x11b4350819d0031 0x154417803305a2) (w 0x5ac058868f01de 0x1d7c27084a50ce6 0x19841a687e10d9e 0xfd43c2879110e2)) (q (w 0x1b6c35983eb07e2 0xa436d80170052 0x5e014845b0d7a 0x5c00cc3f10f05) (w 0x1ba448a40178052 0x17c0a54029828e 0x156165868e8067 0x17e41384710b21))) (q (q (w 0x2c61b384210781 0x522077c33f06fd 0xdac1a7412781ee 0x4e625184e68257) (w 0x1eb20a8c74d0781 0x232a0dac7e103fe 0xafc16d41c1899a 0x72c0e785430316)) (q (w 0x85410981970336 0x2a0ffc5ab0b06 0x1bc0a6424380e2 0x9d62a6844084bb) (w 0x4bc047428f829a 0x226044813a825f 0x4ee1be875f12a5 0xa4e027810d0265))))))) (q (q (q (q (q (q (w 0x1152159c18f0955 0x152448c42b983a2 0xb663a783cc8597 0x1b4a17fc38b03d5) (w 0x17441e6434588c6 0x17e24c805e86ef 0x5e41fa83e1089a 0x13a44a887a102ae)) (q (w 0x271c3c88371002e 0x1b521f5c73d0e7e 0x122c2d984630976 0x13841c586cf08de) (w 0x1e0c1a686bd0fc2 0x1acc1f8801709d2 0x271c3c8837107c2 0x61a226c73d0e7e))) (q (q (w 0x7f4043824705a6 0x13842728353094a 0x1e441b8845f07ea 0x21e39e873f138e) (w 0x1b543fd86e50d79 0x1b3c04384c30996 0xf84359801709d2 0x271c3c8844d07d6)) (q (w 0x13a402f873d0e7e 0x271c1f0873f002e 0x17fc264405f8e7a 0x12bc25981f1006e) (w 0x16fc2d885f905ea 0x2641c785f10bd6 0x138424585b308ee 0x135c00b86d508c6)))) (q (q (q (w 0x23ec367831b066a 0xdc402f83430fc2 0xf84359873f0f22 0x782043c73d138e) (w 0x113c34386b112a6 0x206c35e85c501f2 0x1f84367846f010e 0x17c18d83430f0a)) (q (w 0x5c27483eb0ce6 0xdc41f086b307e2 0x1cf439f89c70f22 0x17043868148802f) (w 0x21e12986ac80bf 0x2660be837908bd 0xd7a0bec15f0e69 0xddc224405f80be))) (q (q (w 0x1dfc3f54187820a 0x1aa42f0869083c3 0xa435241f1924e 0xcfc3ef40298d12) (w 0x10741e042f58976 0xdde3b08452866b 0xf2a063c0c70791 0xf141b143c18b62)) (q (w 0xf2a1e2c5bf029a 0xfae1e6814d06b6 0x1d603a802b0129 0xfc6474887107d9) (w 0x1534226c0170881 0x1d4347445b828e 0x216042855680eb 0xe1a251c0b50265))))) (q (q (q (q (w 0x5c43d4387802e 0x9fa266c41d0993 0x644124427984f2 0x1bc0a4427f831e) (w 0x13de3b4845289a3 0x1486299822d03c1 0xefa2a0c26b0a81 0x6e42fa44238846)) (q (w 0x6060c083f08aab 0x7821f8c5bf0881 0x5c3034557844a 0x167a2ddc2bd0b67) (w 0xc6c1af459f864e 0x172611586ea8b8b 0x176a2e6c0170e35 0x3ec21143f187e2))) (q (q (w 0x174600b86e68847 0xbcc11ec23d0881 0x104c09184168bb7 0x17ae0ad86028247) (w 0x12ca21cc0170871 0x5c0f044f789ee 0x1a943f785cc8bdf 0x1ae408286ac8b9b)) (q (w 0x17d612984548be3 0x14fa2fdc2bf0315 0x51449e82b1057e 0x10dc2a7876b0812) (w 0xcfc4c445ff802e 0xcfc40646038832 0x193e0628120867f 0x222096c12d025d)))) (q (q (q (w 0x1bc1b140898116 0x4be3c3875e8117 0x260c32b815f0cf9 0x21ec3fe83c88ceb) (w 0x1e4233cc07f0b8e 0xfdc07546898f42 0x8b436c40eb9062 0x1ba6037867e8da3)) (q (w 0xd4642483510d85 0xc52077c31301dd 0x1a1a028c00500a2 0xc4e3588673024e) (w 0xa8a13ac2750891 0x20bc286893307de 0x6d2151c18d0322 0x2b400543159276))) (q (q (w 0x11262e3807e87df 0x1bb617983850681 0x11b2252c4a509cd 0x120644a839f0902) (w 0x4aa149c1770525 0x14b41ae412b8a62 0x1bc61a689c286bb 0x14212cc52f04b1)) (q (w 0x14cc0554051831a 0x136629a84d88157 0x10fa223c4470cc5 0x5c16f443f82de) (w 0xd7628b835c85bf 0x2aa295c52b0c41 0x64428940ab82c6 0x14be298868c8a27)))))) (q (q (q (q (q (w 0x10fa223c517088d 0xa8c43f443f8a6a 0x4aa151c8cb0f5a 0x4ae3db85a90e66) (w 0x2a298c2270aa9 0x229c1eb811d05fa 0x19a208ec39f133a 0xdf4324453381f6)) (q (w 0x15962b286a68a6b 0x13822d4c4d50fbd 0x132c17a84e512f2 0x31434a42f59166) (w 0x80409a46218caa 0x179608285e48403 0x1a5c32b864f0d4d 0x522327c67d0d6a))) (q (q (w 0x14022b6c56d132e 0x61a131c3a304c6 0x1af435886d5063e 0x239c35e41878d0e) (w 0x55c09b87e88cc7 0x11042a684d08d1b 0x3cc3c0865289a3 0x36e06d80b28ca7)) (q (w 0xd0237dc7470d61 0xea420d434185e6 0x231426043a98832 0x94c36d46ff8976) (w 0x203c25f4701856a 0x164c2de808a8e07 0xee43c388628b27 0x19a40b6863e8e0b)))) (q (q (q (w 0xdac3564107820e 0x14a6112852882db 0x8e211fc23f0949 0x143c46d42398996) (w 0x23ba31fc6ff094b 0x1e843c6411b8236 0x1c2e24c87048e13 0x17b2389c3e10d65)) (q (w 0xf12117c061045e 0x74430f43c58a9a 0x1c560b1863c8bdb 0x1e0432281630dd5) (w 0x56c337471b802e 0xf1416c47238d06 0x1bc18f8439089a 0xe1405185a485b3))) (q (q (w 0x175407d84890586 0x1a2c02e40a38882 0x1b140ba864681f7 0x122600388c0878b) (w 0x1a2e0e780670afd 0x18ba393c0cf1245 0x18cc390815f0c52 0x232c1a487ac8e53)) (q (w 0x1cde23589b08e57 0x195a17ac80b05e9 0x19a232bc64b02de 0x195e32b817302d6) (w 0x1ce635584630d51 0x1c3a34dc8c30d35 0x21c43c7473d83a2 0x1d162df83628e7f))))) (q (q (q (q (w 0x723a3c57703b5 0x5c224401d873e 0xfce1f987828893 0x1c4625d87110981) (w 0x191632281630d05 0x57c0b181810c5d 0x1d2e43b89548e93 0x37603980dd02a9)) (q (w 0x13c05d827d026d 0xddc26e40bb8012 0x9f638a867a826f 0xdde32f815f0d09) (w 0x552101c2030979 0x224225ec10d00e2 0x20c226ec89d07aa 0x5dc25e465f8e56))) (q (q (w 0x11fc05483d6897b 0x147c33dc4fb09fe 0x51c02d89308d0b 0x21cc4a7405b8296) (w 0x23a43c183ec8e2b 0x6600c893e87db 0x116420f836905c9 0x110439980b110f6)) (q (w 0x78611481e08163 0xf323a6c75f08bd 0x175407f8457013e 0x5441af44418882) (w 0x106c20b831b083a 0x177419a841282a3 0x52402f85590636 0xa2202fc15101ea)))) (q (q (q (w 0x165c06284570552 0x3341f54151886e 0xc242aa40cd871a 0x7140dd8486866b) (w 0x181c1548408838b 0x532154c01708ae 0x8ac31743eb820a 0x115e3f9805c8837)) (q (w 0x10e22acc0170efd 0x22dc36d46078e9e 0x187c16b85d28eb3 0x107c21085608ebb) (w 0x10860ce828a883f 0x2ea2b0c0bb0525 0x2ee0868293077a 0x22a2149c05310f9))) (q (q (w 0x1b6a3afc2531156 0x14b41a74761912a 0x14b60628660869f 0x1b6a23ec5f308f9) (w 0x124436d45018a02 0x17ce3b582ae8923 0xe1423084ed0a01 0xfae03783ea89db)) (q (w 0x12ca3b4c49f12c1 0x176a0eac1d50646 0xdbc11744b3802e 0xdbe24486da845f) (w 0x1ab438c87230dcd 0xfd43fa4489802e 0xb6e00b82da8bb7 0x134221dc43b0d0d)))))))) (q (q (q (q (q (q (q (w 0x58c32044d1802e 0x1b9e00b89ac8c83 0x29209bc017026d 0x18ba0fdc1fd03f6) (w 0x19320fec63302be 0x7f60fe817102c6 0x18be08183210799 0x1e92066c0ff0199)) (q (w 0x18da07fc8010a22 0x11ac252406180c2 0xe7e1cf86da8a23 0x1b6a12dc25b0db5) (w 0x143c36d425f84be 0x13f627e86da8a1f 0x1b6a27dc4fb0db5 0x11ac36d44ff89fe))) (q (q (w 0x11c6274847088d7 0xb8227ac4f50db5 0x5c28d42e1802e 0x147600b851c8a37) (w 0x1b6a28cc0170a31 0xe6c36d4397872e 0xe961d286da8737 0x136a1d1c3a30db5)) (q (w 0x13a413344db802e 0x143628686da84cf 0xb72130c2610db5 0x5c20242dd802e) (w 0x11be274846e880b 0x1b6a305c60b0db5 0x5c0b246338fba 0x102600b840882cb)))) (q (q (q (w 0x1b6a2fec0170bf9 0x5c2d0464d8fb2 0x1dbe40086da8b43 0x102a37ac6f50db5) (w 0x5c21b440b802e 0x1fe00b807e886f 0x1822229c01708a5 0x5c22a4609802e)) (q (w 0xede1db86da88ab 0x20623b8c8030db5 0x184c36d477589d2 0x1dee274881a8c27) (w 0x1b6a315c0170c55 0x216436d477f90ce 0x1b9627486e48f0b 0x21ca3c7c8770db5))) (q (q (w 0x20d436d4793802e 0x1e7644b86da8f37 0x1162011c0230db5 0x1fe436d4459802e) (w 0x1e8e44086da8f3f 0x13e21d5c4e90755 0x5c27744f9802e 0x9c613886da89df)) (q (w 0x1b6a207c40f0db5 0x1f4436d47a590be 0x152e00b854a8f4f 0x1b6a3d4c8910db5) (w 0x5c2d2429d853a 0x1ece00b89208b4b 0x1b6a3dbc9170db5 0x5c2dc47bd914e))))) (q (q (q (q (w 0x16262c486da8b73 0x1b6a3e1c7cd0db5 0x5c2e747c59272 0x1f3643486da8b9f) (w 0x174a0d2c1a50db5 0x5c3b145d3802e 0x178600b85e08ec7 0x187a187c017061d)) (q (w 0x5c37e461f802e 0x18ee00b863a8dfb 0x15423e8c9a90db5 0x13a44b54551802e) (w 0x187600b861c8faf 0x1b6a3ecc9770db5 0x5c09047dd907a 0x1bc627486f08243))) (q (q (w 0x1b6a31ac4e90c69 0x17436d47e59362 0x15fe00b857e80bb 0x1b6a254c4a90db5) (w 0x5c0f547eb9356 0x28600b80a083d7 0x144a2bac0170ae9 0x5c375451389d2)) (q (w 0xbfe00b82fe8dd7 0x7c20ffc01703fd 0x5c2f541f1802e 0x17d600b85f48bd7) (w 0x13da3f9c8b90db5 0x5c1f844f7802e 0x19e600b867887e3 0x8f2147c017051d)))) (q (q (q (w 0xa8c36d423d802e 0x1fe627488568547 0x1b6a240c4810db5 0x13a41d447fb90a2) (w 0x3ee07d86da8753 0xae2252c4a50db5 0x13a438042b9802e 0x9d600b827489d3)) (q (w 0x1b6a327c0170c9d 0x28c36d426384c6 0x18fc36d40a3802e 0x1a2e00b868a8c7f) (w 0x7822abc0170aad 0x207c36d41e1802e 0x17b600b85ec8e03 0x1b6a08ec11d0db5))) (q (q (w 0x19ec36d47378e6e 0x1d2e3a586da8cf7 0x2c23fec017119d 0x137436d40b1802e) (w 0x1c4600b871089bb 0x1c522e4c0170b91 0x1a1436d4715802e 0x54600b81508d0b)) (q (w 0x17a00ec01d0db5 0x5c220405f802e 0x1ffe4ac86da8883 0x1b6a22bc4570db5) (w 0x5c3ae48019292 0x3fe07f86da802f 0x2502288c5110db5 0x1c6435643f387e6)))))) (q (q (q (q (q (w 0xf3c18c80268db7 0x159a1ffc30b07fe 0x118c4974567808e 0x1a2431e471988a6) (w 0x5ac0b886b50cce 0x1982333c655113e 0x14bc353475d82e6 0x1022406c6ad1007)) (q (w 0x94c15c480f84a6 0x13fc281840a8573 0x536035814c902f 0x1dd240cc2e71315) (w 0x1dd240dc2eb064e 0x216a40ec4130766 0x15642d144498892 0x2b427f481f85b6))) (q (q (w 0x209e2c18436815b 0x4e2414c24b09fd 0xc9c3f541398482 0x19940b786a6906b) (w 0x20f61f486b29073 0xb72299c5330d69 0x1742377c5190dde 0x18743234841844a)) (q (w 0x56c07c84d0908b 0xa240d0828681f3 0x21262cb84368343 0x1d7a428c319011d) (w 0x215e0ff875f85ae 0x216635f816f0cd5 0x1d843f280a90f79 0x140c41440a98f3a)))) (q (q (q (w 0x17ae2d185ea8f3b 0xe261c483b109dd 0xbc618482f108ed 0x1caa1d8c6ed082d) (w 0x9cc13344778482 0x13be307807e84cf 0x2032414c8bb09e5 0xa2c34f480d8aca)) (q (w 0x146630b85490a32 0x113242fc5210d59 0x10341da43c18782 0x10dc0308888876b) (w 0xd1c3d540618ba6 0x326064828a881b 0x2186235880b0e95 0x1fea431c70708a5))) (q (q (w 0x103c0d447fb8736 0x105a0d4c19104b6 0x1bfa207c3270f6a 0x1ea413b82b70c46) (w 0x1bd40df84fb0a02 0x6b42358007000a 0x1e2c31042778eb2 0x185c28c854d0a36)) (q (w 0x1a1c108857d0b02 0x13f416681830a06 0x7d41128589048e 0x237427281c90b6e) (w 0x1dfc45983711042 0xf8c02e870105da 0x65413b878f074e 0x11ac37a81bf0916))))) (q (q (q (q (w 0x6ac3478005000e 0x8a0d5c759035a 0x11ac0d582118a3e 0x6ae3ac81ad0dea) (w 0x88413bc8b30e95 0x6ac235889d0eb2 0x9de23582768357 0x237425582e70f3d)) (q (w 0x1bfc12d87c3076e 0x11ac13b804b0ee2 0x6ac3ac86f5037e 0xa4428f84fc837f) (w 0x6a43d242b788d6 0x11ac15b82970522 0x6fc0d586f50eb2 0x6a431187cc8353))) (q (q (w 0x1e9a0d4c46b037e 0x6ae26a818d0956 0x1e9a0dfc3cf11ad 0x13ec3b783e10a3e) (w 0x6fe0d4846b037e 0xa4623587df05ce 0x11ac14882eb0fbd 0x63c12d80248523)) (q (w 0x69c132429788d6 0x11ac3f982970dfe 0x6fe3c781be834f 0x943e282c90f75) (w 0x184c0dd821912da 0xc3417c879f117e 0x6a423582e71026 0x9dc14881f9096e)))) (q (q (q (w 0x5220d4c1bf0f1e 0x1392081c0650206 0x1b8c17041bb91a2 0x141c2aa41bf8292) (w 0x7f20fcc51d0a36 0x165c48c42198e12 0xa4623587a484ef 0x57436387090c91)) (q (w 0x566343815902c2 0x1bd424585510db9 0x1bd43ac81ad0422 0x1dba0aec46b05fa) (w 0x58623583a30f0a 0x84613282b3034d 0x8443d2818f12f5 0xb9c459834303c6))) (q (q (w 0x584005846b0e96 0x2c1a1899102ba 0x5843a5846b0996 0x1c442f8421182ba) (w 0xd443c0865301e6 0x26640e3868d0122 0x1e940c982c7034e 0x1a3c23580430352)) (q (w 0x1c5c2b640438d0e 0x1a342b3806f042e 0x13f40ca88150502 0x10c0c7825b11fa) (w 0x132c10882d10d0e 0xd2402080fb0d1e 0x78c0ef81e50ee2 0x58400580470096))))))) (q (q (q (q (q (q (w 0x22cc0e482eb02ba 0x1060d4846b0e96 0x11ac3e587c30325 0x22741e787a88087) (w 0x78c0ef81e50086 0x1d2c459815d0012 0x1efa021c04108d6 0x97c11081af031a)) (q (w 0x1f6434285010fe6 0x10c00583a304c6 0x1d2c459815d0082 0xfbc3b0404188d6) (w 0x22cc020829d0f7a 0x106235815d0e96 0x10e03680670a6d 0x12e268803b1279))) (q (q (w 0x1ab402582cd0d05 0x21b40218217054e 0xa1c074809d04d6 0x1a7408986d70516) (w 0x1d0c03f85490a42 0x2172048c5b308a6 0x7842a340fb82ee 0x83413b40b18162)) (q (w 0x35420284370bde 0x40c49e841e82c3 0x13242a68369034f 0x51a0e3c44d08b2) (w 0x20120a3c2890aba 0x154436b41df862e 0x82c09341e187c2 0x1134244861f0a9a)))) (q (q (q (w 0x1b6c33786ad0d06 0x134434741e38e46 0x8f41ac845883cb 0x1012108c4050417) (w 0x209c38f423d81aa 0x206c1ce82ec84bf 0x1a3a13bc42d082e 0x554169805710ae)) (q (w 0x384020428182ae 0x2c63c980b0852f 0x14b2064c19d0191 0xb3c0f2429d87c6) (w 0x69e3dc81a683cb 0xace205879d0811 0x24fa0fdc19103f5 0xaac10942b792ce))) (q (q (w 0x52416fc2df058f 0x10dc2a685ab0b06 0x1d2408742f9889a 0x954146430d8e42) (w 0x9bc0f985548687 0x154422185ef06d2 0xd660b384590816 0x1b1a1b8c39f082d)) (q (w 0xede343839d82ce 0x5660ac83e30cc1 0x1be21f7c687073a 0x1d042e4841f8bc6) (w 0xe7c0c344898c92 0x261c2af4187870a 0xbf442944ab8cc6 0x104a25bc6cf0ea2))))) (q (q (q (q (w 0x61c2558843108e 0xb4434383ef00de 0xbbc41882c9081a 0x61c28f84fa8957) (w 0xb4434383ef00de 0x11cc23682c90956 0x24220c3c4d7096e 0xe7c2ea86bd0bca)) (q (w 0x61c1eb844d070a 0xb2435880e70daa 0x13441cf8986830f 0xb3c34782c907ae) (w 0x39c16883ef0d0e 0x20bc11c81928957 0x1934363848906ea 0xfbc25583cf07c2))) (q (q (w 0xb3c168868f0d0e 0x1a4a244c3db1062 0x23b20c3c489030e 0x3d4268448990c6) (w 0x146c27582888957 0x5ee0bd83ec8513 0x5f633b817d0ca1 0x19720f1c5cb03c5)) (q (w 0x59c0af86c3126e 0xfb634187230c8a 0x19da25bc46b0f51 0xdac02f44eb82ce) (w 0xbcc3a2844c89f7 0x21e043869c89fb 0x138e24c851309c5 0x140e3bb872d05b9)))) (q (q (q (w 0x69e2a68733034d 0xd9c1af83370a95 0xd821b3c44d0b7e 0xc3a08bc117139a) (w 0x73c3b64507818a 0x5a433245138396 0x73c3b545198c72 0x153c158861f0396)) (q (w 0x17422f41cb886e 0x190c0b4866c8563 0x147e235802482d3 0x1b0229dc53b0b69) (w 0x3cc347455d8bda 0x159e21688348abf 0x97e360825f0d4d 0x7603c801d00b9))) (q (q (w 0x1b1a03cc3a30159 0xbda056c64902ea 0xc1c13781ef0ad6 0x65c2a8840b103e) (w 0x160c1b082150426 0x178422684370b7e 0x18e2137c057001a 0x8ac11482d70396)) (q (w 0x138426581f0860f 0x122c1b28351090e 0x34183855104de 0x160c010801f00ae) (w 0x9be1e286a1086e 0x1544155848b1309 0x15c2f08213103e 0x10dc2c18021003e)))))) (q (q (q (q (q (w 0x154424587248043 0x9bc01082250f02 0xf8c35083c50786 0xfa416882cd0dee) (w 0x86169868f00e6 0x1b2a137c7f907ad 0x23c2a888d1091a 0x55c366885900a6)) (q (w 0xc2a980d88557 0xf0c2b1828b013a 0x1c3c01b868f033a 0x10dc2cb85830bc2) (w 0x232183c68f0d42 0xaaa046c0950696 0x234112800d060e 0xfa41ee86f702ae))) (q (q (w 0xb4416980ed027a 0x841f180ad0056 0x2742498898812b 0x25f4145881f04d6) (w 0x166c46882870aa2 0x174c04785830b2e 0x1040928053086e 0x340038005023a)) (q (w 0xf740aa82d30d1e 0x65416886a107d2 0x23411282fd004e 0x1bdc1f180ad0056) (w 0x55c01082cd012a 0x1bec31d400d81ca 0x9bc0888839004f 0xf8c04a82fd001a)))) (q (q (q (w 0x55435082cd01ea 0x1c0ab802105a2 0x264262400d81ca 0x44432b80218cc2) (w 0xecc0ab81550756 0x15440b886468057 0x121c33083e10916 0xac039801f12d2)) (q (w 0xbf413783d7001a 0x1922015c00701ca 0x1984384809582e2 0xb340038125001a) (w 0xbf41eb839f000a 0xf3204cc0e50056 0x5cc35a890f0c0e 0x26408ec6610f8e))) (q (q (w 0x1041c2800d01ea 0x39417e83d7073e 0x4dc0f040998056 0x117c245878106ca) (w 0x1a3c4b484871042 0xb4c039801f003a 0x55c015809902aa 0xbf400680e5000a)) (q (w 0x1e342148634803b 0x724478845e803f 0x7c41087810426 0x15c0ab84370b06) (w 0x7c200fc9690f1a 0x1dc347805705a2 0x1e0c4108781059a 0x7c21b858307be))))) (q (q (q (q (w 0x25a40ab80770d1e 0x18d400e800d00e6 0x1b642468136803f 0x20841b283e10f02) (w 0x55c4b488710e7e 0x159415c87c68057 0x49447a845e80ef 0x1c002870906e6)) (q (w 0x5a415c85188133 0xac17d826e826f 0x198404c81370222 0x1a84006800700ee) (w 0x55407a82cd05a2 0x39400f82d30d1e 0x1cfa015c01d02ae 0x44413788f905f6))) (q (q (w 0x53c0728007000a 0x212c0aa800d12d2 0x7423780050056 0x39400f82cd05a6) (w 0xa4c198407782ae 0x195c088826f11f2 0xac42580770132 0x7c0aa82d3059a)) (q (w 0x1c002815708de 0x7e00e800d01ca 0xffc1c283cd0ccd 0xcfc43e81bd07ae) (w 0xcc417382eb00a6 0x3d4002831b11f2 0x195c088844d0baa 0xb340aa8099001a)))) (q (q (q (w 0xae0ab80e500e6 0x137c23682710a49 0x64c124850f0996 0x24c1a9802d03f6) (w 0xb60298819011e 0xffc18c89710361 0x1c01687cf05da 0x17416982d1003a)) (q (w 0xb3404c86570222 0x1cc0ab8155001a 0x7c1eb83b30056 0x644052402d81ca) (w 0x47425f81e703ee 0xc441bf80530692 0xe141d9802d11a2 0x3d4169800507ae))) (q (q (w 0x26432b811100ba 0x55c0aa800d059a 0xac00f80e500e6 0xaf42f687c6805b) (w 0x9fc0f380a5097e 0x14c1a4808d03f6 0x1a3c0ab837f05d6 0x7fa03bc5650cae)) (q (w 0x102410782090182 0x13fc1258455050e 0x165c34783970776 0x234403b408d886e) (w 0x2341768053011e 0xac016801b05f6 0x195c2b2811100ba 0x1a8404c80f50cc2)))))))))) (q (q (q (q (q (w 0xb4416982cd02aa 0x394002815700e6 0x18e200dc01f001a 0x5c416d8287054e) (w 0x5c431b402b841e 0x1a84030802b042a 0x165c2c185590b46 0xb3400e82d1086e)) (q (w 0x208434787810cc2 0x344b4801f08ae 0xac2015c01b02ae 0x3400d8969003e) (w 0xae0ab82d30056 0xf841ec846d0c65 0x25a4015839f0fa2 0x3400e801f0036))) (q (q (w 0x10b41f38674801b 0x3600683ee8037 0x1a9a00ec9af0d7d 0x45420a401f89d6) (w 0x231c005402b8742 0x6c3f4800d0056 0xca437b401b8fd2 0x9cc100402b8cea)) (q (w 0xe8406d88a5026a 0x55c015800b016a 0x26ec3f48675001a 0x6e00687e90036) (w 0xae00d821907c6 0xb63fa83f3021d 0x228a00dc01b0056 0x23d4010402b81c2)))) (q (q (q (w 0x37c3cb83d90043 0x18600685391142 0x8203bc00d0a71 0xe5403b88ef07c6) (w 0x2a010c15700c2 0x18600d802b001a 0x55402283e70b09 0x203a022c15701be)) (q (w 0x1de4b484bd017a 0xdc4216831110a1 0x1c402786a100ee 0x1144b4856505a2) (w 0x6c010815700c2 0x37c1218154808b 0x340228657020e 0x6c01081570056))) (q (q (w 0x6e006801b0a72 0x114427385290cd9 0xd8408b831f06ca 0x19c2010c80706c6) (w 0x364350816f0566 0x1b403380030aa6 0x1cdc3f2847f0042 0x16fc17780af012e)) (q (w 0xf0c4498027089a 0x3b441c801b001a 0xf5c32b86a101ea 0x4f416883e9015e) (w 0x195c06f82d30d1e 0x1572001c01b024a 0x9e07a836f0e6e 0xb0c013863b00f5))))) (q (q (q (q (w 0x3d409280030cd2 0xb4c34788390036 0xdba001c65701be 0x17b431d86c10082) (w 0x2c33485330586 0x37c169868f001a 0x28c33640278cae 0xd8423f831f08a2)) (q (w 0xa5c177802106c6 0x201c1d1836f07ae 0x153c2cb82808043 0x10dc2df8021008b) (w 0x9c0058097089a 0xb440aa86a100ae 0x6c00681570006 0xe32b80df1072))) (q (q (w 0x1184289839109e5 0x22a43bc81970336 0x183c0b782bf0cda 0x17d421b807f0b2e) (w 0x3d415c82530c76 0x22f42ea844a8043 0x81449484cb089a 0x23c01782ed06a6)) (q (w 0x17b421f866c804f 0xbb41a484bf0df6 0xf7402e80270622 0x20e400d88070042) (w 0xb4435082d30d1e 0x11c01f804901ea 0x41c001807102aa 0x860ab865701be)))) (q (q (q (w 0xbb41a484bf0ab9 0x18ec02e80270622 0x1a84169868f0036 0xfc02480f505a2) (w 0xc0388155008e 0x55c32b80df020e 0x20e401086690586 0x2a001c65707ba)) (q (w 0x2ea010c89b01f6 0x2f406f880f00ba 0x1a9c16886a1097a 0x99c14b402782ae) (w 0xee418181350166 0x8408583990172 0x34013889b0016 0xc00d815705a2))) (w 0x7a40fa80508043 0x1c402780df009a 0x13c10d097a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,8265109721207016751137),(6,14429511713),(11,2176927492972508094490),(12,1121528813467689120),(13,120410953170977),(14,1035951070201561121),(15,1008908581716049953),(16,4766920918983364355009428866203681),(17,9187577556224219463794),(18,8560329705972183711912),(19,38884280094957571733670817501111525515),(20,86446239720617418101612566),(21,120410952949907),(22,1013430323286081569),(25,1288047087694561297),(32,1058472920454709362),(33,213858165866511),(34,8782677069862844640828310251905042),(37,117570065311063619425001495),(42,1531950),(45,117578587760862821385158673),(46,121510666362994),(47,66196436693305051794628622),(49,1823983689688825871),(52,1085491220019675281),(58,62870636594534725597585454),(60,1098996516981465202),(61,1302582),(62,1504264404458881038),(63,420),(66,63172277740117775260721295),(67,8855274924974552252467),(68,66498631664601462463430801),(69,1504242962169978911),(72,9150666050926557913120),(74,9663946777),(80,72544035498893657992716330),(84,8338914727845095194738),(85,62124487524369),(86,15033565217),(88,96717644647380638467719200),(93,66496823753066854281781387),(99,1540278906819698713),(100,11437445244293988343833),(102,104584702257691367991140371),(109,64987511238522682488291475),(110,5903674260600472608903),(116,8120565792),(117,9187397369902893514886),(119,1080992018707652811),(120,1302574),(121,86871082655759),(124,50030933434397),(125,5866771763054372855950),(127,9150643533480057020530),(129,1288079523354763275),(132,27202970889757340920266758),(137,8855473083357954695207),(141,1013430325232271517),(144,409860003831472150),(145,66499000698567076326113426),(147,10551803340134145040398),(149,62128916914208),(150,66800826086393288456257672),(151,16175046832),(156,9187564030580252598417),(157,1085491217066877073),(163,2029367045683685834774),(164,1288047087694594062),(165,1288047087694561294),(166,1288046537603203079),(168,2250768519609297657881),(172,123709487824929),(174,1058472920454586482),(176,391843407305375775),(178,53328394534929),(182,1080966171660525626),(189,1085491219952558233),(190,86445059002893715791888431),(192,132506251927705),(195,9187564034427335008370),(196,1117015863494377505),(197,222104838832168),(208,93702598165046504173453352),(209,981871590654828571),(210,9187537021625127215218),(211,8701453330775956303810168661205015),(212,1058472921126355058),(213,5030631864561997070001467347763314),(217,8892366585803186692230),(218,1121528813870252205),(221,1085497266796888209),(223,216190376380416014),(224,9187564045425672847533),(226,127006882013353),(227,3579078208104461230103),(229,18136064257743956060880902),(234,1630361895557357579),(235,17531343052985563827470346),(238,1085496717980688557),(239,127008023060646),(241,8855274911783164182575),(242,100607461679130),(245,50583642456090),(248,747786514375157185341655736334),(252,930967483791904905448063901740),(254,86871620321313),(255,130868396936808676827742222),(257,1080993118353334442),(258,8744693534779314937998),(261,436896994758410255),(264,436896994758483990),(271,100067437764751),(273,792729752825061391),(279,4169428079252425007121),(284,9187564045424129581225),(285,33851841631294956146851856),(286,391843406298734606),(287,1121528812326477993),(299,1360149213027319846),(300,1441218403963764753),(301,100617462112370),(302,1288055334031802390),(303,70730425426523139070091278),(304,100617327632498),(305,1017931725836279922),(307,851282596369686643),(311,8043748798918967836787),(314,409860003831472142),(315,581898015048859899945064489075),(316,136904768463029),(317,1085466478122467473),(318,981871589849776161),(320,589421237993840665280265473181736889491474),(324,113650464570099624745295894),(327,17044175241230),(328,9150643533478043730034),(331,8671010164365583343730),(333,136901614297260),(334,1013428117349589015),(337,616566985978867816384903127154),(340,265742616732360726),(347,1121528813467205789),(348,4243233054552609906714),(354,2250764014361208225820),(355,91276150149420264703877134),(357,1896063275570085919),(364,3948013107171844939802),(366,21475328032),(367,792372901218956279758641651726),(368,21475229728),(370,224306009833544),(372,123160135155913),(376,13208332681419567013961),(378,1085496717980836020),(380,2176931999320511864846),(383,517964540790104090),(389,74961665925842512922214550),(390,1085454381278830623),(391,25840670990358),(393,10552375366564442275854),(394,1121528813870391469),(398,3357699280217485934598),(405,8486511180284925698087),(409,128656887865482),(410,33853797224876791600390188),(412,1639371844329496620),(413,183624683593798),(414,1630361895557636173),(416,188023401275474),(417,11437499269896189689875),(418,9150638968851158327395),(423,1585333595798110240),(428,544997134408884255),(430,126456119107681),(431,183623811153934),(435,53331481591822),(439,1035946121862733938),(440,990912328974418034),(441,123709488242833),(443,1116979579208007713),(444,123709286916241),(445,1085494517279613073),(451,193520556802080),(452,517967839459205205),(461,120410819158130),(462,15032655903),(463,120410953375858),(465,118211661160562),(466,120410684416114),(468,8080637785666051260531),(471,112443752355270242096021554),(472,12618563858742213664855),(474,995413179554685074),(475,15033679905),(479,1558296054712582170),(480,47834259308566),(483,188022327394326),(484,188022327492630),(485,1540278906820018198),(486,1558295504352788506),(489,837755302798901281),(501,10551947470166701629462),(502,131951999451169),(503,14429700129),(504,481941791085092944),(505,123709756219537),(507,16711778457),(508,136354475983053),(509,123159665287320),(514,17594266599438),(515,2029367045683685801998),(516,3691397142),(517,991348),(518,1085496168627806413),(519,581898317464849823625718743178),(525,684626311486234648),(527,237501021814815),(528,1396172513025056790),(529,12765583798203610259485),(534,121510733349021),(536,8892384612849502888093),(537,1040455773166362759),(539,432),(540,416),(541,10604478497),(544,409868250168680467),(545,6510051359),(546,856757874586225719177164103711),(547,16108011641),(548,63228026216470),(550,428),(551,119857236893723),(553,424),(554,32438948806682),(556,6510215200),(557,17594266632214),(565,129208120270962),(567,15436898419),(568,15705333875),(571,9187564043224904753297),(573,13208337187767973240879),(574,960749673774033640112840310822),(576,70730241089731879131857010),(580,517972787999858726),(584,8634089656823047585906),(587,9187564045425673085073),(593,66496823744058005826723980),(594,1121525514999603314),(595,1396179110094872614),(596,1053963273782337650),(597,85215305531423),(601,6912925718),(603,71032915243979706371031154),(606,716158662482206859),(612,6510313504),(614,14831853600),(615,71032730754029767500349595),(616,25840670990362),(620,66528037576736),(621,1657386792527724592),(622,38386042735230309766337391595998986354),(625,9187564043223495475315),(628,11585073224686030372890),(630,97863179329587),(631,371),(632,8195009592078595304595239553302568),(634,134705409843314),(635,58830449360938),(636,517972787932479526),(637,66196436765371991681392654),(638,56630687907854),(640,124258908258418),(641,4243021385370123370522),(643,247723820176367641),(645,162181455118376),(646,136905641074802),(647,136905640812658),(648,1121525515335147634),(650,6509953049),(653,25233924212),(654,25233924200),(655,71032952232041246404968562),(656,7583686688),(659,1058469622188794059),(661,8121098343),(662,83566574952471),(663,7584096288),(664,33853797224871843798065199),(666,132506252353552),(667,213856219643910),(669,179771359182854),(670,206716307046497),(671,213308745809960),(672,34456636623030742931537938),(673,222652312666118),(674,224851335921670),(675,224853617901608),(676,3449143),(677,53332488618016),(678,3514655),(679,3547451),(680,991336),(682,33853797224871843798065196),(683,1450016),(684,413),(687,95668115996687),(688,4462655047742924050855373231497355),(690,1008908581313396769),(691,71032472544650382047158386),(692,7504788693721075031186426613301288),(694,86446239720617418101612558),(695,224307486441571),(696,131953677172766),(698,557129238669591922963502260255),(700,1058466873409265803),(701,13208332681419566800943),(703,463901001343385614),(705,3547439),(706,986399382491603098),(707,136355885252793),(709,27202970903268690162237455),(710,3383607),(712,1121528813870399702),(713,1400660170740457503),(715,3547447),(716,3383611),(718,13208332681418425950255),(719,8670960626971792859293),(720,47833453879327),(722,32989308665882),(723,75264524655623515695136942),(724,8855495625552462184620),(725,3547457),(726,3318091),(727,34759827421229969580310534),(728,3514711),(729,491552),(732,481918149437308975),(733,1548320),(734,3481935),(735,3514703),(738,183632065593358),(739,3449175),(742,11806898094158065664090),(743,436899197002973213),(744,4026925088),(745,26391433527334),(746,3514715),(749,1121520012877856801),(751,1657386792527863855),(752,463901001410535438),(754,12765628834200420835359),(757,226503354998813),(759,393248),(760,8855419042361449373723),(761,6368825186185023938097789209231366),(762,517946396431958042),(764,3416427),(765,1819487788522111016),(766,3579028655864109285398),(767,146093548989188213104221175814),(769,8892321555856307388570),(772,58830046847058),(773,1017933926604423282),(774,3416435),(775,3449203),(779,3449209),(780,3449191),(781,132505983885488),(782,3154378769),(784,8043600154838469697559),(786,66528037167136),(787,62126433886240),(788,15101165721),(789,63228831555671),(790,1414162721943052317),(791,1558295504352436235),(795,8486322008206566809616),(797,517946946456313882),(799,9187537018878160076914),(800,1035907085977788447),(806,1121511768218574962),(807,554663030920027897868583698464),(811,123155772538913),(815,1121528813870309552),(817,15705260107),(826,123155906756641),(828,8080367511959551344662),(829,73753072219680453824766066),(836,136904298438801),(837,463903200903553035),(841,1499182),(845,8634112154473641828406),(849,7896044219949998620695),(859,12281176079),(872,16106528815),(879,12322934004627232448586),(880,14228791499),(882,1121520016971874419),(883,175929444237359),(884,1035914782559297551),(885,29058531360),(886,188030649163863),(887,544999333566054432),(888,1067473522573025395),(889,8264979067335235330075),(891,14430077081),(893,12483526717),(894,4243233078744013266991),(895,1058470170803470504),(897,71335294236808805858263178),(898,132506722214088),(899,3481959),(901,1121528813870358728),(902,3547423),(903,11142297321521979711530),(904,581900130225930512271197724686),(905,16711950422),(906,792299458421976331781568421894),(908,517973337956999210),(909,15975961310915394396191),(910,12618090908207934595091),(911,11142315338119512449038),(912,123155906691105),(915,11437373171306787553299),(916,918821195066122256),(917,1121528813870227632),(919,1013430877135569050),(920,1044962122311065775),(921,3514721),(922,10551929449170115747865),(923,1058472916428152946),(924,8634112156672665083962),(925,3416379),(926,91277847448039477437923375),(927,1013424278790725789),(928,9664471121),(929,3481903),(931,14905446625006609326090),(933,129208120082546),(934,1085491219214500000),(935,3416411),(937,1085496168627699915),(938,1013430326641533073),(939,8633787858466026315806),(941,132505111175335),(942,10201341985),(943,777520040665255825968759955489),(944,1017933926738837618),(945,175925014822929),(946,120410080493651),(947,3039543),(948,136904701452454),(949,17833685210871661313736710),(950,1918659564040838266886),(951,9150643533480191475826),(953,11142315338119445266446),(954,8117553798412569755763),(956,129207784136843),(957,8670983144970533838963),(958,1035914781552861214),(961,123709890977992),(963,1810641),(964,120410617782426),(968,16711950540),(970,123709823721632),(972,118211594494102),(973,990912325082046578),(976,123708816728209),(977,1058472920388042866),(979,8671014676764995158130),(981,1085496168627806416),(982,1121528813870252208),(983,132502963167313),(984,13873392827815452155936),(985,175925887229977),(987,1049459124130234482),(988,1585333595798052896),(990,986406526230118514),(992,1396163716932059167),(993,1121520564311597170),(994,8338910223695174844530),(996,123709823778849),(997,1121523315976364201),(998,1058472919582457970),(1000,1058469622188793970),(1001,1044962122311319752),(1002,129758143275051),(1003,8670987648570161209459),(1005,1058466873409683661),(1006,1017933924591100018),(1008,1121528814205984976),(1009,1288047087694594065),(1011,1053965468711075873),(1013,990912328974811250),(1014,9187564044875917402320),(1015,981871590655082529),(1016,1040449725516931207),(1017,1058473471284396146),(1018,86871888822305),(1019,1080993118353596618),(1021,1121520566727778418),(1022,8634085085595334041626),(1023,8671010163816297185394),(1024,8892389116448727548018),(1025,1008908578696151072),(1028,1058466873409249419),(1029,1085496717980950733),(1030,1080987068354723898),(1031,63225878470678),(1032,1058470172011749515),(1033,127008761258150),(1035,115460667285618),(1038,990912328907702387),(1039,491568),(1040,1085491220020125856),(1041,1085496168560730313),(1042,120960977158219),(1044,111834161457776018038775858),(1045,1085496718383489169),(1046,10551929453568162258958),(1047,1121528812594897041),(1048,16711868620),(1049,127558852821206),(1051,162179173138438),(1052,1008908581581832225),(1053,797232803033186448),(1054,16711360598),(1055,132506856513737),(1056,11878760480),(1057,130306826453197),(1058,1116971880478531616),(1060,311),(1061,8670987639222433071242),(1062,13208413748962376736809),(1063,28723388447),(1064,7674750846158937112716),(1066,86441553801713007995387935),(1069,1540294300586926102),(1071,1080966169043001376),(1072,1085496718316494962),(1077,1558304301117038618),(1078,213308745850927),(1079,1824007878944710662),(1082,222104838873135),(1084,120960977551507),(1090,127008761233447),(1093,616566986052654815771297906832),(1095,98416425255046),(1097,1035946125889290374),(1101,118208171532426),(1102,8523413684433464967302),(1108,1396179110363324454),(1111,132505379897520),(1112,1085496168627437740),(1113,129207784546474),(1114,1040455773099180166),(1119,1085495068646342832),(1124,132503232192657),(1125,1121528814205984944),(1126,1441218404366417937),(1128,132505379938449),(1129,13355929156955920621615),(1130,127008760971369),(1135,1837532977048485940),(1138,131955691233424),(1139,15704219723),(1141,8892344068353730928655),(1143,1013430323420307610),(1146,123709890978007),(1147,224308023345251),(1150,9150666051479267508390),(1151,8707921672960638042284),(1152,1080993118353195178),(1153,123709890945181),(1154,18438258805648117498970122),(1155,1396179110363324438),(1160,121510666264714),(1164,1396163716931960863),(1165,1008893184392421391),(1170,4543799557155107736773363735101585),(1173,1035914785915191329),(1174,1504258906229702670),(1176,1751932692720738310),(1177,1121530463808970936),(1178,1085496717511073962),(1179,123705595469969),(1181,136905372737745),(1182,1751930493697449994),(1183,1121528813467697312),(1184,123709823328401),(1187,1121528814205984849),(1189,1121528814138876129),(1190,1396146124410445865),(1192,1121520016233332893),(1195,1085491220019650705),(1198,1504281446889111599),(1201,1010267275345448851108805279782),(1202,7261399777570449922909246547361830),(1207,66498483964537087903039633),(1210,111829881506892948957519927),(1215,10552519497145815138318),(1216,837756396002205711),(1219,119859249930267),(1222,118209782145162),(1223,128655343083563),(1224,1058470170803527819),(1226,1080950778497736734),(1232,1008926173902356513),(1234,56825306493165181198278796),(1235,10604380175),(1239,1035914782559707169),(1241,9187564045424129376432),(1243,10603995169),(1244,8080597252170094690443),(1247,1053963273782313099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc15e824b0b71 0xe6405c83b9026a 0x9c44d800b0216 0x1a3c01086c1065e) (w 0x340ab86a705a6 0x8617580030036 0x8601083dd0eb9 0x23c04981c30061)) (q (w 0xbe0868560804f 0x10d41748347004d 0x226c038804f005e 0xbe006815701be) (w 0x55c005810b0945 0xc602984bd001a 0x1aaa01fc045086d 0x1c0c01f86a50c12))) (q (q (w 0x269413380db070a 0x2c04b810b016a 0x1074488805d069a 0x343ae82d30062) (w 0xbc25e82d10d42 0xc029801b0042 0x1e6401f83a28063 0x1a8404b810b05da)) (q (w 0x1e64176403f85a2 0x3401f800a808b 0x1bdc2b2400d897a 0x6c010802f001a) (w 0x2b436380310006 0x3604a86608007 0x18e200dc00307c6 0x5ac339402182e2)))) (q (q (q (w 0xf8c33087c91206 0xe00d800306e6 0x19da00dc1a30c75 0x562017c66502b6) (w 0x58c32140318006 0xc41db403f8d0e 0x8dc29f40038006 0x11e29583ec8063)) (q (w 0x1a3a024c63b0d41 0xb341f7404d8482 0x168c05840038006 0x10c29f40518ab2) (w 0xb0415382290afe 0x94412685b30bde 0x21240ce8003050e 0xb4435082d30d1e))) (q (q (w 0x3d447383cc8087 0x5dc0aa844d0baa 0xbf41eb838500e6 0x55408886bd01ca) (w 0x1b3c039817701ca 0xbf4137804080c3 0x44402180610d9e 0x394039817702aa)) (q (w 0x10e16686b10016 0x186198891112dd 0xbb4029834d0265 0x23440dd84e7062e) (w 0x7c411286d100e7 0x10dc2c180611096 0x224c2378399014e 0x1c34782d106de))))) (q (q (q (q (w 0x15c08581770056 0x2492030c0e101f6 0xc36c8627057a 0x5dc01582d30d1e) (w 0xae05383990216 0x1cc04185bb0261 0xc1cc80a70056 0x38407d810b02ee)) (q (w 0x9cc098402b8086 0x11403980531192 0x1eb4417827a808b 0x2dc05c830b11a2) (w 0x19ec2734073816a 0x4d409982670106 0x21402283b90776 0xb440bb80730166))) (q (q (w 0x38408580fb059a 0x1ce29086d8808b 0xc030802b008a 0x10c169868f059a) (w 0x9e42880268057 0x9c0bb87870175 0x13c038800502ee 0x9e01584bd01be)) (q (w 0x1542015c1c70241 0x108a021c4590f5e 0x13b2022c5cf06aa 0x6742bd828d0496) (w 0x18642d86ba809f 0xbc2038c4b31255 0x1de18e854511ee 0x15242e382890791)))) (q (q (q (w 0x8943d640838c2e 0xf427e408586ca 0xd042d780650292 0x171c2de833b06d2) (w 0x132422c80d30e1a 0x12cc21b807f08a6 0x1bcc35a403d85e6 0x171c0418060811b)) (q (w 0x23e06a821080c3 0xaba021c2250085 0x1ac204ac25305ae 0x25e35e86a110aa) (w 0x6ea04cc2e70601 0x35435040a38482 0x29e28581a0814b 0x17a2057c36d08b1))) (q (q (w 0xefa058c4690a8a 0x16ca059c54b06ae 0x10c2f740b58df6 0x23408286af0087) (w 0x1b740d386a0816f 0x15340a4845b0166 0x25fa059c6c7089a 0x1bc226854d027a)) (q (w 0xafc37740b98d1e 0xb9443684950a0a 0x4c2a285370bee 0x5404540bb8452) (w 0x13c42d68543064a 0x2ca00ac217055a 0x10e43a782cf016e 0x2ce09e83b70172)))))) (q (q (q (q (q (w 0x4f44d080430d75 0x14b2021c0b30d6a 0x48405a86a10302 0x414268868f059e) (w 0x1112059c0430d62 0x117c3a785b1083a 0xc341be8439089a 0x2cc0ab80030d66)) (q (w 0x1aca05bc043027a 0x117a05cc52d07c6 0xc3421d837d0862 0x2dc0d480b302ae) (w 0x1882059c043027a 0x1d3205bc5cd0302 0x894060c37d0306 0x60432a40d98c7a))) (q (q (w 0x36e09e87ef02be 0x187437580d90ad9 0x11342a6843700de 0x1a5405b82a881b3) (w 0x16ac06c868f059e 0x2cc35280db086e 0x1aca021c13d0086 0x2ce05e80d50082)) (q (w 0x2de09e80db1341 0xb7412c82c10bf5 0xc240fc40d98a86 0x38629e834f01bf) (w 0x1a9c072c4d90d59 0x4140f240ed8d5e 0x1ae426c86b481f7 0x24f429f41078d76)))) (q (q (q (w 0xafc01b82370217 0x17bc13a81210582 0x1b5c12985a508aa 0x1a72086c1050d3e) (w 0x8dc2ff410f8056 0x45e29786b4822b 0x1ab408ec5210d25 0x4c607d8043024b)) (q (w 0x3a2099c0430db1 0x12416086a1022a 0x4cc13a806500d6 0x4c43588105021a) (w 0x1a4a024c6bd0086 0x4f41f6410d8c3a 0x13ca08ac0490086 0x34c15385450ade))) (q (q (w 0x8b412e86e70426 0x4f4167868f1236 0x16ac0b386b308e6 0xc21b870d0b06) (w 0x4d606a880e8267 0x18bc09981378d42 0x175430680cd0bca 0x113421c870d0b62)) (q (w 0x2684046838b086e 0x59c359813d003e 0x45608a80490006 0x17a423283890849) (w 0x34c29b85450bae 0x18bc167868f07d6 0x1c3423980cd0bca 0xf3419b85b1086e))))) (q (q (q (q (w 0xbfc1c5844d0baa 0x4ce08280030d66 0x53e21b870d04b9 0x1ac40ad81670265) (w 0x24dc32a41338092 0x4cc3f7815984fa 0x454024815f027a 0x35440786b0822b)) (q (w 0x45435080030d66 0x79408740498092 0x17c435c86ad0d86 0x35405c410f8086) (w 0x794090869d022b 0x1ab42f886b9021e 0x3ec401410f8086 0xafc0184107820e))) (q (q (w 0x16cc2f7893d0582 0x484032852f0d2e 0x43c083880304ea 0xc608781170086) (w 0x20da083c1310d79 0x150420481a101a2 0xc7c11982370882 0x1aac07482dd0c4a)) (q (w 0x165c2d586af0d22 0x45e21b870d0206 0x15142e180a50725 0x17944358441075a) (w 0x48403586d5063e 0x40c08b810504ea 0x11342ea84370e1a 0xc40d481070d7a)))) (q (q (q (w 0xc60248473021e 0x41e31c89370ca1 0x58c09e843b003e 0xcc2087c03102be) (w 0x1ffc3e688b3000a 0x85410981950392 0x8b403784370b06 0x11ac16786c30d1e)) (q (w 0x160b380030352 0x4f43f382d90d25 0x45e08280030d66 0x4c61bb89370c8d) (w 0x10ec01f89370cb5 0xb6401fc15f027a 0x1408b82cf0d1e 0x1acc021810f020a))) (q (q (w 0x1601880490006 0x14021c1591341 0xc40af813d0876 0x65400387fe800b) (w 0x165c12589190f8a 0x12423584370812 0xc35986a101aa 0x119c19e41058062)) (q (w 0xeb42f385d9084a 0x179403285430a8a 0x1ff4066828f029a 0x4a400f808d0fce) (w 0x1acc35080d50876 0x17542d884370e1a 0x4f421c85f9089a 0x41c21d408d8006))))))) (q (q (q (q (q (q (w 0x23409e815f02c6 0xc40b38005020a 0x205a066c4730092 0x11342ea85e5070a) (w 0xfc36e84090496 0x124239808d019a 0xc35986a101aa 0xc40b38005020a)) (q (w 0x57c09e843b0086 0x43431840058062 0x49c167855e8063 0xfe21b870d027a) (w 0x40407e80bb0029 0x160c202844d0b7e 0x13441138229086e 0x15642ee87b906ce))) (q (q (w 0x10dc2c185ab05be 0x79400ac06f0d8e 0x1ac436e82cf0d1e 0x100423984390c1a) (w 0x10e26b84ad000a 0x15da024c0e90db9 0x2ee0ec808d8a86 0x15cc27887670341)) (q (w 0x150c0808164819b 0x101c06580d1019a 0x19241298231046a 0x12436e84730d42) (w 0x269c25680430d62 0x183400a4049827a 0x211400ac4d10872 0x11cc35886c70092)))) (q (q (q (w 0x135c25680050802 0x202420785848093 0x6fc11184e8820b 0x77c216810501ea) (w 0x18b40ca86b30ce6 0x16342cc82870f82 0x41612982e10b46 0x8ec0db88491151)) (q (w 0x20426b82c1057e 0x7b42a180cc820f 0x241c1578013036e 0x168c2c68599050e) (w 0x40407e810705ba 0x4e12984ad08e6 0x52427480650175 0x16542c7854d0e76))) (q (q (w 0x34411d81b71152 0x51c16082bf0196 0x12b408280130a06 0x1a3c120808109ae) (w 0x100400a86a104a6 0x12435886dd095a 0x11cc00284d70086 0x1b6200ac0ed0027)) (q (w 0x12600980438a5e 0x29a040c11d0d85 0x17bc16082bf046e 0x1a5c129862505ba) (w 0x10dc2d185970102 0x12436186c50ab2 0x4e2398013002a 0x135c357847306b1))))) (q (q (q (q (w 0x11cc26b8358802b 0x5600a86a68093 0x1bac18d85c100f9 0x1ab203ec22d0e22) (w 0x5635380150a5e 0x12066c0f503c9 0x842076c01310c2 0xdac03e40fd814a)) (q (w 0xd6203ec06f0dae 0x1a3c03e81018a5e 0x4c2358473059e 0x1ac2ff407d81da) (w 0x1014119823700ca 0x3f435941058bde 0x11ac002807d0152 0x2cc082407d8026))) (q (q (w 0x3b436180810d2e 0x4e009801500fa 0x223c3f987790f6d 0x1040ae8761052a) (w 0x354041401588d6 0x206066841880fb 0x4c04088f50009 0x140098527000a)) (q (w 0x1bec42088be8103 0x1e0c213842b0936 0x18e40c2872e8107 0xc3c30e80f50d46) (w 0x22ba066c13d09a2 0x3d411284170766 0x20c03784d105f2 0x1dec167868f0d62)))) (q (q (q (w 0x20600980050102 0x1a3c041c6d105f1 0x1ac404086b7059e 0x1a8414e880e8103) (w 0x3b604086b10026 0x102409482550b15 0x35405a845b080a 0xaa207ec4010d22)) (q (w 0x3f4350810781aa 0x1404080ed0d66 0x20400a88008103 0xed43b740ed800a) (w 0x3f623584270fee 0x23f40d5818d11fd 0x2c19381ad1026 0x11ac3ee80151096))) (q (q (w 0x3f4408810d859e 0x4c00a87dd01da 0x56040846b000a 0x182c1cd8737096d) (w 0x2a440040ed88d6 0x1d5437d410f88d6 0x2ac31c83790b66 0x1a82055c0050d5a)) (q (w 0x3b408780ab0552 0x11ac05486b3014a 0x4c0028081002a 0xc3200ac39d0027) (w 0x1a60ab813d00d2 0x1dec09e81630e51 0x5400280130006 0x2ae0af86608103)))))) (q (q (q (q (q (w 0x10ac4a0410f8026 0x4f40168081021e 0x20600a80050026 0x43e350880f0c71) (w 0x152417788851231 0x1a84235807f0782 0xe1400186b3014a 0x2024034810d096e)) (q (w 0x54016842b0f36 0x204002813d0026 0x1a3c03783128027 0x4f4226854d059e) (w 0x1b7408086c6802b 0x235428e406988e6 0x1a3c0378773032a 0x156430a8471059e))) (q (q (w 0x1aca040c4370b06 0x4f400f8101826e 0x6243f380810006 0x4c09e8069003e) (w 0x4362ac85ea8103 0x35422d80f50cf1 0x12602486dc822f 0x4a63cd89bf0015)) (q (w 0x17c099c36b0db1 0x9b4205413780de 0x8a411385b90002 0x246c12f877305ae) (w 0xa0c23982cf0d1e 0x1f9c0b384370b06 0x4c09e8069003e 0x1542000c6dd0102)))) (q (q (q (w 0x1ccc3dc80698aaa 0x110c42781f3057e 0x3440a5414781d2 0x1b7423981468297) (w 0x3d43de86b2828f 0xc3c2688161017a 0x12602486c6829b 0x1b7407284d9028d)) (q (w 0x11840ea40e58092 0xafc0c580a90a86 0x34406586b30bf2 0x10e42d98233046e) (w 0x1b0c2f78105020e 0x39436086a70d2e 0x20400980050092 0x52000c39d0002))) (q (q (w 0x5600280010856 0x168c410845d0f61 0x1542024c5590c2a 0x5402487d30916) (w 0x423886dd1046 0x148436b40158026 0x52436882de8093 0xb3c347885f00de)) (q (w 0x168c2a68583002a 0x562ac844d086e 0x1e424085870531 0x4a4091898d04c2) (w 0x23d42548371137e 0xc203cc39f0fe2 0xff40c083f3007e 0x1a3c2488783019a))))) (q (q (q (q (w 0x4f403c82cf1046 0x217c03780828063 0x4c01882cf0d1e 0x5600280150002) (w 0x23bc40e81190665 0x56c339842b08be 0x4c00281570006 0x1922018c0150002)) (q (w 0x55c01fc45f06f2 0x10ec21584a902c6 0x1400080150062 0xaa200ac013027a) (w 0x1ac435081070172 0x1942018c0150002 0x1a84087880f07e6 0x1acc06a816302be))) (q (q (w 0xc400a86a10006 0xfa00ac0050002 0x10ec21581630952 0xc40ab8015027a) (w 0x600980050002 0x1f8a002c35d0db9 0x67411d853f1262 0xafc160819f036e)) (q (w 0x1a8412982dd050e 0x1436e80e90d9e 0x15642d184d70d62 0x1fc2a4844d0a9a) (w 0x1b1c02186c70002 0x12c419c84f6800b 0x180430883af054e 0x183c15f82c10a8e)))) (q (q (q (w 0x6dc244401580fe 0x16cc2f780150372 0x60432c401588c6 0x1640a440318cd6) (w 0x30c05f87150a86 0x62c29f823b00b6 0x16e2478550807f 0x187403cc0c10c91)) (q (w 0x17bc112805b007e 0xafc16081810cc2 0x168c35884d70df6 0x16cc226854d0ab2) (w 0x1b7400280010d9e 0x422386dc800b 0x14ac35c4005800a 0x16e06a84b2807f))) (q (q (w 0x1acc1c3841d0761 0xc601886be8103 0x3d404084cd06e1 0x11342d885590bba) (w 0x31c35940818d9e 0x198420b8371070a 0x20436381810856 0x11342d880f70ce6)) (q (w 0x144c380f50d62 0x436e84470002 0x8dc11985fe8103 0x362032c5ef00ca) (w 0x2040f2405980b2 0x1b1c41086d88107 0x9d402e802b00ca 0x1984324817f0d7a)))))))) (q (q (q (q (q (q (q (w 0x314359867300b2 0x1a8404b810d0196 0x3c2d1854d0106 0x9d42ac844d08b6) (w 0x20400286dd0d7a 0x159c37b402b8d62 0xe7c054879908da 0x31433986b30cc2)) (q (w 0x1ac4350810d01aa 0x4041845b017a 0x160158081000a 0x72015c0a30d1d) (w 0x1acc09e80010c56 0x4f44d080050006 0x24dc4954059800a 0x56c320866b00bb))) (q (q (w 0x4002813d00b2 0x16431586bc80b3 0x16600280030d66 0x1acc27e81430965) (w 0x12040c31f0006 0x1743204083873a 0x1409e843b0002 0x58c09840018106)) (q (w 0x14041813d0876 0x13f420183ca80bb 0x1acc09f814105e6 0xc22685b10002) (w 0x1dc4964097800a 0x12cc190814301a6 0x186422685bf0102 0xc359838d00fe)))) (q (q (q (w 0x255c20e81eb077e 0x175409e843b061a 0x4f40234077889a 0x402e809700ee) (w 0x11e00280590106 0x11c35d80db007d 0xfe0008083000a 0x104a023c8ef0059)) (q (w 0x50c27e831b0dda 0xc35982f3078e 0x4215844d0b62 0x14041813d005a) (w 0x132c4184001807e 0x87412340058fc2 0xfe0da87ad0eb6 0x149202cc2f50e95))) (q (q (w 0x19202ec50f0542 0x1ac0a5407780d6 0x20607d86b080d7 0x193412d83d10531) (w 0x8e441581930a46 0x20bc0c381b31062 0xf6c1b28741059e 0x25e071836e8107)) (q (w 0x1a82040c0810d79 0x1af43588121038e 0x35441e40a38102 0x1ad434b864f0242) (w 0x4f404080a30d4e 0xf9438540818002 0x106419388308147 0xd943a940b98146))))) (q (q (q (q (w 0xf3c05fc05f0826 0x11c424180a30932 0x1e1c3d540a38932 0xd9400240c18932) (w 0x1bc0a4870d083e 0x2e416780f50d1e 0x1a3c03780a2800b 0x126400284710e62)) (q (w 0x138c0e0829a800b 0x1a3c03782f9044a 0x142c88471059e 0x1600086b10102) (w 0x107a051c7f70831 0xb3c347822d0dd6 0x1600281330db2 0x1bc421894700bd))) (q (q (w 0xe7c167868f1062 0x2e409b86928173 0x1d2a05cc001073e 0x1f2c3e186ff064e) (w 0xa7c49940c788d6 0x1f4c17684f507f6 0x1bc06080bf0952 0x31c24c82cf0d1e)) (q (w 0x26e205fc0c7107e 0x1cc34740c18232 0x2e400080bf059e 0x180a002c081000a) (w 0xbe407a82250c36 0xb3c347806f09a2 0x41f283db05da 0x13f205cc0810d62)))) (q (q (q (w 0x1324367841d104a 0x1bc05fc4d101ea 0x2e435982cf0d1e 0x1b2a05cc0050102) (w 0x30c38a40c7823a 0x8b411482270cba 0x1bc268830f05f2 0x168c167868f07d2)) (q (w 0x2e409280010ab2 0x1acc01e80c68187 0x2e600280b90186 0x1ef43c480e701d5) (w 0xad2061c39f027a 0x11b4280824b131e 0x1cec09b839f0106 0x30c07a81490ab6))) (q (q (w 0x1bc1cf809700be 0x2fc359405f8d62 0xb3c347806f00be 0x20405c80050002) (w 0x155c32f40058d8e 0x354105882c80bf 0x11342a6805f0d66 0x197a041c0010d22)) (q (w 0xb5405786490482 0x20c0808001027a 0x75c0f685d08107 0x12241918199120a) (w 0x122c1348719095e 0x20bc27381930986 0x81c120823f0376 0x12c23e409791a2)))))) (q (q (q (q (q (w 0x15fc2f7830f0452 0x25c3478981033a 0x202c31c86ab0e72 0x1aa434882ed015e) (w 0x186426b8517027a 0x12e1ed846f00fe 0x202c36a80150d9d 0x11bc26b851705da)) (q (w 0x12e1f283db0096 0x1acc047803d0d31 0x20c21c85f90096 0xf600280810002) (w 0x11dc44540438086 0x103416a88430fd6 0xf941cf84991062 0x17f2025c0a908d6))) (q (q (w 0x19443c480c501ea 0xe7c0b683e91062 0x19427d40838d42 0x11342a6806b0db2) (w 0x1a840258083073e 0x10c0028081027a 0x1e9c151404b8002 0x20e24c824106f6)) (q (w 0x12c35981170d41 0x1d2a025c0050102 0x1c7c36a409787f2 0x117c3ca8382815f) (w 0x2fe0a082c68173 0xbb2061c3270f45 0x31e23580ed1016 0x32c01b81ef0175)))) (q (q (q (w 0x2ee007863b0bea 0xc35980d5029d 0x150c3a340cd8d42 0x15fc2f0803b03da) (w 0x34e06580d1028a 0x29406cc7d10d65 0x1aa41178638814b 0x47c19683a881b7)) (q (w 0x25d435e40e38012 0x35c02783c081cb 0x15ec34587270162 0x165c256819d05e6) (w 0x13e03f8619086e 0x6ba073c62b0d49 0x81c12340eb840e 0x3ee10382d481ef))) (q (q (w 0x1a3a080c2210d1d 0x81c012410f8436 0x45e10384ce804b 0x227208cc2071095) (w 0x81c47f411d840e 0x48e0d2868e8243 0x1a3a092c2070b4d 0xdec34741298866)) (q (w 0x4ce103883a8263 0x1a3a09bc20709b9 0x81c28f41398272 0x20e041868e827f) (w 0x11aa0a0c0030d65 0xcc20a1c46112ea 0x26608c811d0132 0x1a1a0a2c0cf0ed9))))) (q (q (q (q (w 0x52e07881478002 0x186439380b10af5 0x2c621b807f0b2e 0x53e36c852f0d8d) (w 0xa1c35980d70ed5 0x1a2c0ce80270516 0x165c37d86cf0c92 0x10dc2d982270452)) (q (w 0x1ac40a5861d01d2 0x15c2bf4159828e 0x55607a82ad02aa 0x55400b82a70395) (w 0xa1c14580bd01ae 0x10dc2a88597091e 0x55c35886cf033a 0x5540e541658282))) (q (q (w 0xa1c14580bd01ae 0x8a421b8597033a 0x5940784169903e 0x56636e814702b2) (w 0x19220b2c6250295 0x187407482250276 0x5640a581650db2 0x11d42a8413b828e)) (q (w 0x183c07388a901ca 0x39621b807f0b2e 0x55400b81cf0161 0x19440bd80e4802f) (w 0x111c0a381591152 0x10dc2cb80c9033a 0x2c609d81410296 0x35c05880170d61)))) (q (q (q (w 0x165c143828b017a 0x51c256819d086e 0x52c09d814102ae 0x52200bc6dd0d9e) (w 0x4d40a040b18176 0x130c04a84da8193 0xc6c26084bb0392 0x32433e89950dbe)) (q (w 0x1cec00f814108de 0x16fc2ac86050872 0x25600e83ed089a 0x7bc0ed809d0119) (w 0xa1c1458037001e 0x6742f0870f1152 0xafc0cb8568801f 0x1aa412982c11152))) (q (q (w 0xde11686e7001e 0x3e116800f0dcd 0x1e440fe87a10fe9 0x10c33b408d87ea) (w 0x39607880c98d4e 0x34429f89310161 0x17bc15481f3057e 0x2c621b870d0886)) (q (w 0x3c434380430d8d 0x10e078809500e6 0x15642d180370db1 0x183c21b85970b06) (w 0x33c140403780fe 0x153c2cb8141017a 0x12b401b8042812b 0x2d2021c0170a2e))))))) (q (q (q (q (q (q (w 0x2ec22d413b8aea 0x1c34343897f130e 0x45408240bb886e 0x10c35886870db2) (w 0x1a2431c415581e2 0x19dc017816302cb 0x50409a8686805f 0x10c0b6c02f02d7)) (q (w 0x10e0788155002e 0x10a0aac3f50ca1 0x5c28b84ad006e 0x29425980d8806f) (w 0x10e35480370506 0x454014803302c9 0x1c340a786770086 0x1b62014c017086e))) (q (q (w 0xdc14180a5020a 0xce3438029029e 0x1b644bf806b00c9 0xcc01484370e1a) (w 0x13c38940298d0e 0x217c07880338d9e 0x5c014814f01e2 0x168433e4029806e)) (q (w 0x7417989b70087 0x19607880290282 0x1b7c12b84c30fa9 0x1aa4356819d0bbe) (w 0x160c2ac86050d4e 0x50422685bf086e 0x1b3a035c0650052 0xdc035804f809e)))) (q (q (q (w 0x19603280290282 0xf4a035c3f503f9 0x36c34480a587ea 0x23407881410d5a) (w 0x13c00b80650052 0x50401b808d01e2 0xa600b80650052 0xde367819d1151)) (q (w 0x19da032c4370b2e 0x1b1a01ec6a7007a 0x1b3a06cc687011e 0x16e359868700b6) (w 0x36e00b80f107d2 0x1eca082c5150cc1 0x168c343866102a2 0x1ac406d81158ab2))) (q (q (w 0x20ac1fb40db81e2 0x10c07889b682a3 0x36c0a0801d05e6 0x194358404381e2) (w 0x1e220b2c04301b7 0xbbc1eb883102a6 0x2a41cf84610b3a 0xa0c07d807f0c32)) (q (w 0xbd441841538d9e 0x8ac2f0416f894a 0x9c4ae864906b6 0x11842ce80450ce6) (w 0x16fc36786bd02de 0x1fc30c844d0baa 0xa0c0a980fb0d62 0x5c02181650052))))) (q (q (q (q (w 0x13c35840278d8e 0x1acc0b28043008b 0x15ec3544027804e 0x232446884e682a7) (w 0x122c01184a50a1a 0x5d423d84610c72 0xa435386a902a6 0xa0c00b807f0c32)) (q (w 0x10c0b280270282 0x5940138141009e 0x5e405a40238086 0x1bec227863a804f) (w 0x1a1c0138019056e 0x1ac41f086b3026a 0x9e0148023002e 0x8c07883e100b5))) (q (q (w 0x9c3588033002e 0xba013c023002e 0x9c011801701e2 0x1bec078801a805f) (w 0x9c0ab8019005e 0xadc00b80290046 0x5c011802702ae 0x39c354401b8052)) (q (w 0x640a0801b00ca 0xa4011802702ae 0x1140784019802e 0x50400c82b70876) (w 0xa4011802702ae 0x6dc0534017802e 0x17bc45482c1057e 0x94c21b85970b66)))) (q (q (q (w 0x5c00986868033 0xd42fa401b81e2 0x7fc0c5820f0a86 0xb0415f88a9129a) (w 0x207c2cb80d7019e 0x94c21b84090282 0x1a0c33b8521045a 0x6c31286d88047)) (q (w 0x7fa013c01b0092 0x16942fa82d7041e 0x33c454828101ea 0x10242cb854f017a) (w 0xa61298141086e 0x6c011802f8d62 0x8e01380170026 0x1b1c28e80df08b1))) (q (q (w 0x6c23980e9044e 0x5c2ac861509ae 0x1bea013c0230dba 0xb74466822500f2) (w 0x15642d186dd01d2 0x8e011801b004e 0x1ac4013c0290d0d 0x5c00980230036)) (q (w 0x10414b81368037 0x1a2011c46b02ba 0x3a42d98227057e 0xc242a840338a42) (w 0x148401986c308b2 0xcc09586ac8067 0x1a1c07884730d8e 0xce36e80170026)))))) (q (q (q (q (q (w 0x940c782650521 0x31c3b7849b074a 0x1a1c078846b01da 0xcd429e40258026) (w 0x1ac415f86c708b2 0x3a430a85b3044e 0x1a1c07884730ab2 0x5c01984d70026)) (q (w 0x30c08c40338dba 0x1dbc1d280fd0af2 0xcc0d480ed004a 0x4c34380f10046) (w 0x6c141801708d6 0x8c00180968047 0x1cba019c0170036 0x3f42bc81190822))) (q (q (w 0x3b4012876f074a 0xc07880330352 0x1a1c235802302ae 0x5c14180130036) (w 0x6e25088328027 0x1982011c3f70ce9 0x13bc0a1402587ee 0x23c35340338d6a)) (q (w 0x5c23980190cee 0xd441886b2806b 0x1d445a40358026 0x55c00187210cea) (w 0x43c24280ef006a 0x48425d80f10202 0xd600b890109aa 0x4c01a88310b21)))) (q (q (q (w 0x4a40054035802e 0x1fdc43c8779022e 0x202c19387d70146 0x1d9201ac017006a) (w 0x94c2fa84f301ea 0x72425c807f0c1e 0x8c06c404388c2 0x4c41886b301e2)) (q (w 0x4c1fb880c8047 0x114014814e808b 0x8e141802301f6 0x232c188804d0701) (w 0x7c06440298fc2 0x4c401f8768808b 0x12d440e87050f0e 0xa641884990052))) (q (q (w 0x22437d86570ba1 0x64c13c83f7077a 0x894122870b05da 0x1f8446583110702) (w 0x5c00980230932 0x4b400383a8807f 0x3dc10f843d01d6 0xee43b483190eb6)) (q (w 0x20743828787025e 0x20c4014803f096a 0x4c14180230932 0x1ac2011c035002e) (w 0xc9c01a84bf0086 0x94c07240298046 0xe1403f860f09e6 0xa437888430006))))) (q (q (q (q (w 0xfe011803508c2 0x183c27985df010d 0x1b1c2ac807f0c0a 0xa42618843070a) (w 0xd42308283007e 0xf3c0e240298046 0x43c09987db0eea 0x24d4395882b0e16)) (q (w 0xbac19380290932 0x5c009802305ce 0xa6078801e8047 0xd635884ad0175) (w 0x10e011803f81e2 0xeda022c0f10089 0x10e021804981e2 0xeda01fc049007d))) (q (q (w 0x10c039802f805e 0x4141138050809f 0x1acc0a1859080a3 0x1fc307805107d2) (w 0x5c35886c70d7a 0x10c02780230026 0xfdc24b863880a3 0x196353856502ea)) (q (w 0x1940198167004d 0x14400181410b22 0x5c011804f0086 0x155c0e040238026) (w 0x8c00b8013029e 0x2c3b482768067 0x44431c80dd01d6 0x20e4022817501c6)))) (q (q (q (w 0x634353801f0aca 0x12200fc00302ae 0x7c3638167004e 0xcc01180130506) (w 0xcc017803f002e 0x239437086e4803f 0x4ec05a868912a2 0x11cc00c86ad0cee)) (q (w 0xd400f8013002e 0x3c2011c28301f6 0x5c4a5802300e6 0x7a011c013003e) (w 0xbe011801302da 0x294344802102a9 0x9c078802e8043 0x7c017813d0042))) (q (q (w 0x1a9a00fc0230026 0x1dc36140218096 0x84059804b080a 0x3c400b801f0d0e) (w 0x30c31f402180e6 0x840d483e10036 0x7c00b801308d6 0x8626a81208037)) (q (w 0x8e07883b70035 0xc9c21586890171 0x6a4078863f0876 0x55c23581230046) (w 0x5c009801f0036 0xcb408f80a28047 0x4fc0c68020805f 0x46419382ed093e))))))))) (q (q (q (q (q (q (q (w 0x8623580ed005e 0x99417581910b51 0x11ac25b87c5074e 0x1c0048098805f) (w 0x3ea003c46b005e 0xc01180070042 0xa0c00b80130036 0x144402c4007803e)) (q (w 0x4c00f846b000e 0xedc0a74007802e 0xfd408a400981e2 0x3c43588009028e) (w 0x240b586b08013 0x5e039801381e2 0x1a1a00dc0070da9 0x203c07a80bf012a))) (q (q (w 0x5c00d82b90b72 0x1ac412984370b06 0x5c358875f0026 0x4c21b85970a9e) (w 0x5a416b873c8027 0x204054805a802f 0x514204401b8506 0x131c2f9876b057e)) (q (w 0x65c0cd85df00ce 0x1b643688257015e 0x156430286d503a2 0x50421b85830a9e) (w 0x53c00386b10092 0x1484004401f8d8e 0x2340a340098db2 0x3c4004801f0043)))) (q (q (q (w 0x102404d84548013 0x13dc01c876b0a6e 0x151c29f85e908ce 0x1c7c12b8011032e) (w 0xafc160898f0e7a 0x4c11686e70daa 0x160c2ac85a30d62 0x1b640048007086e)) (q (w 0x4639c81528013 0x4e0e682270e1d 0x7e22c80850bdd 0x66400a80b10d81) (w 0x10dc2cb88a90032 0x1ac2011c4390bf2 0x165c0a5802f806e 0xf40044033886e))) (q (q (w 0x8c343403581e2 0x62011c51709ae 0x5621c85f9002a 0x2401a80f10045) (w 0x165c0178033000e 0x440144023886e 0x1fc30c80230282 0x1240114011800e)) (q (w 0x10dc2cb8011006e 0x51c28b80148023 0x1ac436a800909ae 0x4200ac0f1000e) (w 0x36c07880150042 0x1c236801a8023 0x19ca00ac6870022 0x2408681150302))))) (q (q (q (q (w 0x3c400a86870d62 0x1b43b58286802b 0x4c0ce85970d16 0x1ac436a873d0452) (w 0x1b3c2bf84370b06 0x4e00a8007131e 0x210c06083a50015 0x20bc09c807509a6)) (q (w 0x55c3fd88d10056 0x1c8402686750876 0x24c02984d2802b 0x13f42728057040a) (w 0x26841f8831f06ca 0x1c8400e804d002a 0x5040ab846d0876 0x4400480f10daa))) (q (q (w 0x460ac8013000e 0x5040ab80170d9d 0x1ac400883b7002b 0x1c21b85830daa) (w 0xadc0a340118026 0x4400981570876 0x5e07880118012 0x10dc2c180150da9)) (q (w 0x5c00980070d62 0xcd41a740118022 0x1b1c16082bf0a3a 0x2426b82dd01d2) (w 0x17742d1801108e6 0x1ac436e85590c2a 0x19241be873e8027 0x1b7416e88cd0df6)))) (q (q (q (w 0x52c0a380131046 0x242ac85a30022 0x6e42e94013800e 0x237a00ac1970aa2) (w 0x89c298854705c6 0x5e2dc881f049a 0x184424a82e30a11 0xb0415f85470bee)) (q (w 0x14f428d8015002e 0x7442ac86150d8e 0x11cc26b86b1004e 0x52c00480010022) (w 0x1b7400980070daa 0x8ac29a874c802b 0xdf40064017844a 0x207c37d81810e7e))) (q (q (w 0x208c0ab8687002e 0x40098007002a 0x3600480110296 0x4e04180f10e41) (w 0x4423980190069 0x540018590802b 0x34008800708e2 0x7c00440158012)) (q (w 0x5e353800d0022 0x1acc07881070d0d 0x242f782250cbe 0x5e00b800d0022) (w 0x5400b80030025 0x3400480110506 0x89415186488027 0x49423885ef0ec6)))))) (q (q (q (q (q (w 0x2400985590b46 0x1c00682830022 0x18e446482a2802b 0x1a9c2b2817500ba) (w 0x4c09284710932 0x3414180110012 0x9200bc015000e 0x1b1c056817306ea)) (q (w 0x5c46984c30fc2 0x5436a84390bf2 0xa0c009812508c2 0x3400880070012) (w 0xc542ab88b08027 0x440068499000e 0x1fb200ac0130012 0x540ab893f1276))) (q (q (w 0x44003800d0026 0x49c32540078012 0x3600386a08013 0x4e29080118d26) (w 0x600680010ae2 0x1a0c0f186890e35 0x400982d1086e 0x60a78011001a)) (q (w 0x2639a806f0011 0x1c35082d1028d 0x4e1db8000801b 0x3400986890bb5) (w 0x1ac39040138002 0x60098001001a 0x4006c00700f5 0x1c00286a08003)))) (q (q (q (w 0x1e0a383f5000b 0x4e0a383e10009 0x1cd417c86890835 0x11342a6806f0012) (w 0x51c226854d02fa 0x1acc0028011000e 0xeda002c6870026 0x140ab843b056e)) (q (w 0x60068001028e 0xaec0004005854a 0x261648000800f 0x2006c0550001) (w 0x141624011859a 0x5600281088027 0x200bc9910001 0x46c000401983ba))) (q (q (w 0x7613180008037 0x34a000c59f0001 0x142a0401f800a 0x27c34d84f2800b) (w 0x1b32010c0cb013a 0x24dc0384023868a 0x12cc32040258282 0x1a840a080d5004a)) (q (w 0x6c01640258876 0x9e048800c8037 0xa634181131231 0x8b4109870f0dd1) (w 0x114c3a186a10142 0x522015c1c9001a 0x19fa00fc405003e 0x92c003400f801e))))) (q (q (q (q (w 0x35440f8409057a 0x1a1c11686a10282 0x9c0a086a10052 0x34015807f0a92) (w 0xa6039800c804f 0x1e0e48203000d 0x18dc19586890cd5 0x1a016c00d033a)) (q (w 0xb414682570496 0x3540b3815b02c6 0x1d0c350814108de 0x3403f854908a6) (w 0xfb435084ad001e 0x114c3a185590b46 0x1e006807f0a92 0x56c0b1802d1231))) (q (q (w 0x1524350814102ce 0x1df427c400f80fe 0x3c33f8681033a 0x1a840a0800d000e) (w 0x1962003c0270052 0x141c06a800f907a 0x1bc00f4027861e 0x11342a684ad001a)) (q (w 0x11342a6801e805b 0x1a1c01686ce803f 0x21340c5402f8d42 0x74c0e684630a86) (w 0x15fc00f802101a2 0x183c2298707080a 0x1fc2a4819d094e 0x258a019c00d00de)))) (q (q (q (w 0x3440dc81d30a8a 0x10142f0857f0042 0x67423c807f0c1e 0x1bc010c4530e0e) (w 0x135c01980230da6 0x8e34386cf001a 0xce003802f0d42 0x101441680c5001d)) (q (w 0x9a007c44d0a9a 0x9e019800d005a 0x26cc26083650b89 0x17842bf82250392) (w 0x116448d402d8cfe 0x23244d9836511d6 0x11342df802d01e6 0x11bc0038033004e))) (q (q (w 0x118c0104027801a 0x7e26b806f003e 0x1bc007800d0a2e 0xcc0138687001a) (w 0xc2010c6a1000e 0x9e4d7815b02be 0x50435080d50841 0x9c006807f0a92)) (q (w 0x1e0108007004f 0x1a1a010c6fd0d01 0x6444804007800e 0x114c3a18212805b) (w 0xce06583428063 0x7340e981970215 0x1d0c0188215080a 0x9a4006806f08a6))))))) (q (q (q (q (q (w 0x8340198062806b 0x8c01a8875001e 0x1524014800704d2 0x1b2433f800d00fe) (w 0x89c4b2400f805e 0x17bc00f87570452 0x1c13480230a2e 0x114c383802909ae)) (q (w 0x34007819d005e 0xb2c03f400f8d42 0x1a1c013800e803f 0x11bc015802c8047) (w 0x502003c023000e 0x1a84367819d003e 0x504010800d001e 0x1a8400680070d9e))) (q (q (w 0x342558007801e 0x8f4359400f8d0e 0x86187800c803f 0x13ca011c05f003d) (w 0x7241c28217050a 0x202c49a878908c2 0x1fc30784370b06 0x9c37b8660804f)) (q (w 0x93c2784027801a 0x3e443782dd0026 0x8a401386bd0dba 0x5242f780f5044e) (w 0x3442a685ab0c1e 0x113421b807f018a 0x12b4239800d080a 0xa40078023003e)))) (q (q (q (w 0x1a1c006806f0d0e 0x7e23980e08027 0x135c00f83f30d8d 0xbda00fc0c50cc2) (w 0xd7c08183050a76 0x8e33186bd0116 0x2334113801f0c91 0x1134399800d01d2)) (q (w 0x156430a84370b56 0x16fc23986dd0046 0x344065800d105a 0x494226854d080a) (w 0xa40378471001a 0x1a1c009800d001e 0x1c72007c0090d42 0x5412a838f1052))) (q (q (w 0x85401d81950336 0x35448d825d0062 0x160c22685b10a9a 0x50403f860f086e) (w 0x23422489a08027 0x1a8200ac14101aa 0x8b400d84010026 0x56c0b3815707da)) (q (w 0x3a009c00d001e 0x1fc0098061002a 0x3c0a086a101aa 0x16440a884708027) (w 0x1f40c440158932 0xc340018675002a 0x3d402381410d42 0x3540ab807f051e))))) (q (q (q (q (w 0x3c03781410d42 0x2da001c00d0026 0x35400980030892 0xe00781410d42) (w 0x3d400680cd001d 0x1a1c0048003000e 0x14b435040038022 0x1a1c055800d061e)) (q (w 0xfa4003c0110012 0x62178000801f 0x82009c1610d65 0x1a8400786b301aa) (w 0x164c146400f8d0e 0x92c24e87f3032a 0x3fc280831b0326 0x2c17783d5002e))) (q (q (w 0x57400e80bd023a 0x11ac00c800d0082 0xa400680130006 0xa1a005c6a1001e) (w 0x8a4367819d000a 0x16cc2a480cb044e 0x1b7403f802101d2 0x1a84002c003001a)) (q (w 0x24343800f0016 0x18a200ac3b70017 0x10ec00380150002 0x6a401240018016) (w 0xc00480150002 0x532000c6870016 0xe350800d0006 0x34406585bd0045)))) (q (q (w 0xc3c1e1806f08a6 0x11cc006844d0a9a 0x3400980010006 0x1a8400780050d42) (w 0xedc00480018d0e 0x449b843a8007 0x58c3248003000e 0x4400486870002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1119 82),Z2276,Z3817⟩,⟨Z353,(R u82 Z1334 82),Z2636,Z3976⟩,⟨Z632,(R (R Z1794 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z632⟩,⟨Z816,(R Z2059 u103 103),Z3542,Z816⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1166 95),Z2331,Z3880⟩,⟨(R u1 Z423 1),Z1436,Z2682,(R (R Z4049 u62 62) u126 126)⟩,⟨Z660,(R u39 Z1867 39),(R u108 Z3113 108),Z660⟩,⟨(R Z940 u17 17),Z2103,Z3613,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1218,(R u63 (R u39 Z2390 39) 63),Z3912⟩,⟨Z515,(R u32 Z1502 32),(R (R Z2752 u119 119) u125 125),Z4136⟩,⟨Z726,(R u98 Z1936 98),Z3324,Z726⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3688,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1277,Z2488,(R (R Z3939 u62 62) u126 126)⟩,⟨Z551,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z2906 u119 119) u128 128),Z551⟩,⟨Z784,(R (R u39 Z1983 39) u55 55),Z3465,Z784⟩,⟨Z1064,(R u108 Z2255 108),Z3763,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1130,(R Z2300 u61 61),Z3830⟩,⟨Z395,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z4024⟩,⟨Z643,(R u34 Z1811 34),(R (R Z2990 u50 50) u62 62),Z643⟩,⟨(R Z828 u96 96),Z2067,Z3559,(R Z828 u96 96)⟩⟩,⟨⟨Z146,(R u32 Z1187 32),Z2357,Z3884⟩,⟨(R u65 Z446 65),Z1453,(R Z2697 u114 114),Z4059⟩,⟨Z671,Z1887,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z671⟩,⟨Z961,(R Z2114 u97 97),Z3618,Z961⟩⟩,⟨⟨(R u65 Z238 65),(R Z1230 u96 96),(R u63 Z2398 63),(R (R Z3917 u62 62) u126 126)⟩,⟨Z522,(R u127 (R u95 Z1592 95) 127),(R (R Z2779 u50 50) u62 62),Z4153⟩,⟨(R Z748 u31 31),(R u98 Z1943 98),Z3333,(R Z748 u31 31)⟩,⟨Z1023,(R (R Z2193 u44 44) u59 59),Z3721,Z1023⟩⟩,⟨⟨Z317,Z1288,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3952⟩,⟨Z559,(R u98 Z1736 98),Z2912,Z559⟩,⟨Z788,(R u39 Z2016 39),Z3493,Z788⟩,⟨(R Z1071 u81 81),(R u108 Z2259 108),Z3774,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1151 u31 31) u55 55),Z2320,Z3849⟩,⟨Z402,(R u95 Z1378 95),Z2664,Z4034⟩,⟨Z648,(R u108 (R u98 Z1836 98) 108),Z3001,Z648⟩,⟨(R u82 Z910 82),Z2083,Z3575,(R u82 Z910 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1196 32),Z2368,Z3896⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),(R (R Z4064 u62 62) u126 126)⟩,⟨Z718,(R (R Z1900 u97 97) u103 103),(R u63 Z3272 63),Z718⟩,⟨(R Z965 u81 81),(R u34 Z2134 34),Z3641,(R Z965 u81 81)⟩⟩,⟨⟨Z276,Z1247,Z2450,Z3924⟩,⟨Z529,(R u127 (R u95 Z1598 95) 127),Z2795,Z4158⟩,⟨(R u95 Z753 95),(R u98 Z1950 98),Z3341,(R u95 Z753 95)⟩,⟨Z1038,(R u108 Z2200 108),Z3735,Z1038⟩⟩,⟨⟨Z328,(R u82 Z1316 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3959⟩,⟨(R (R Z590 u28 28) u44 44),Z1754,(R (R Z2934 u59 59) u61 61),(R (R Z590 u28 28) u44 44)⟩,⟨(R u32 Z794 32),Z2051,Z3500,(R u32 Z794 32)⟩,⟨(R u18 Z1083 18),(R u108 Z2266 108),Z3791,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,(R (R Z2326 u111 111) u125 125),Z3861⟩,⟨(R u1 Z414 1),(R Z1391 u123 123),Z2678,Z4044⟩,⟨Z653,(R u108 (R u98 Z1840 98) 108),(R (R Z3092 u44 44) u59 59),Z653⟩,⟨Z926,Z2094,Z3589,Z926⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1202 32),(R Z2379 u126 126),Z3902⟩,⟨Z492,(R u95 Z1485 95),Z2745,Z4129⟩,⟨Z722,(R u34 Z1911 34),Z3318,Z722⟩,⟨(R u18 Z983 18),(R u108 (R u98 Z2154 98) 108),Z3680,(R u18 Z983 18)⟩⟩,⟨⟨Z302,(R Z1260 u17 17),(R Z2460 u44 44),Z3934⟩,⟨Z534,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2878,(R (R Z4164 u62 62) u126 126)⟩,⟨Z778,(R u39 Z1965 39),Z3460,Z778⟩,⟨(R Z1046 u17 17),(R u108 Z2250 108),Z3749,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),Z3970⟩,⟨Z622,Z1780,Z2958,Z622⟩,⟨Z807,Z2055,Z3536,Z807⟩,⟨(R u82 Z1109 82),(R u108 Z2270 108),Z3803,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1120 82),Z2294,Z3823⟩,⟨Z382,Z1341,(R (R Z2641 u119 119) u123 123),Z3977⟩,⟨Z633,(R (R Z1795 u97 97) u103 103),Z2965,Z633⟩,⟨Z818,(R Z2060 u103 103),Z3543,Z818⟩⟩,⟨⟨(R u65 Z129 65),(R Z1178 u119 119),Z2333,Z3881⟩,⟨(R u1 Z424 1),(R Z1441 u96 96),Z2690,Z4054⟩,⟨Z665,(R u39 Z1868 39),(R u108 Z3117 108),Z665⟩,⟨(R Z941 u17 17),Z2106,Z3614,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z232 65),Z1224,(R u63 Z2392 63),Z3913⟩,⟨Z517,(R u32 Z1503 32),Z2753,Z4137⟩,⟨Z729,(R u98 Z1937 98),Z3325,Z729⟩,⟨(R u82 Z1008 82),Z2170,Z3706,(R u82 Z1008 82)⟩⟩,⟨⟨Z314,Z1280,Z2499,Z3940⟩,⟨Z554,(R u34 Z1720 34),(R (R Z2907 u119 119) u128 128),Z554⟩,⟨(R u32 Z785 32),(R (R u39 Z1984 39) u55 55),Z3467,(R u32 Z785 32)⟩,⟨Z1065,(R u108 Z2256 108),Z3764,Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1132,(R Z2302 u61 61),Z3831⟩,⟨Z399,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2647,Z4030⟩,⟨Z645,(R u108 (R u98 Z1827 98) 108),(R (R Z2991 u50 50) u62 62),Z645⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2076,Z3560,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z172,(R u32 Z1190 32),Z2359,Z3885⟩,⟨(R u65 Z447 65),Z1455,(R Z2699 u114 114),Z4060⟩,⟨Z699,Z1888,(R u63 Z3269 63),Z699⟩,⟨Z962,(R Z2115 u97 97),Z3619,Z962⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u63 (R u39 Z2399 39) 63),Z3918⟩,⟨Z524,(R u127 (R u95 Z1594 95) 127),Z2782,Z4154⟩,⟨(R Z749 u31 31),(R u98 Z1944 98),Z3335,(R Z749 u31 31)⟩,⟨Z1025,(R (R Z2195 u44 44) u59 59),Z3722,Z1025⟩⟩,⟨⟨(R u39 Z318 39),(R u18 Z1293 18),Z2525,Z3955⟩,⟨Z560,(R u98 Z1739 98),Z2922,Z560⟩,⟨(R u32 Z789 32),(R u39 Z2019 39),Z3495,(R u32 Z789 32)⟩,⟨(R Z1072 u81 81),(R u108 Z2261 108),Z3786,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1153 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨Z403,(R u95 Z1379 95),Z2665,Z4039⟩,⟨Z650,(R u98 Z1837 98),(R (R Z3016 u114 114) u126 126),Z650⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2088 u33 33),Z3577,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z193 u66 66),(R u32 Z1197 32),Z2370,Z3897⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R (R Z4123 u62 62) u126 126)⟩,⟨Z719,(R (R Z1901 u97 97) u103 103),(R u63 (R u32 Z3273 32) 63),Z719⟩,⟨(R Z966 u81 81),(R u108 (R u98 Z2145 98) 108),Z3642,(R Z966 u81 81)⟩⟩,⟨⟨Z288,Z1248,(R Z2456 u44 44),Z3929⟩,⟨Z530,(R u127 (R u95 Z1599 95) 127),(R (R Z2804 u114 114) u126 126),Z4160⟩,⟨(R u95 Z762 95),Z1955,Z3427,(R u95 Z762 95)⟩,⟨Z1039,(R u108 Z2205 108),Z3738,Z1039⟩⟩,⟨⟨Z331,(R u82 Z1319 82),Z2594,(R (R Z3960 u62 62) u126 126)⟩,⟨Z612,(R u39 Z1763 39),(R (R Z2938 u59 59) u61 61),Z612⟩,⟨(R u32 Z796 32),Z2052,Z3505,(R u32 Z796 32)⟩,⟨(R u18 Z1087 18),(R u108 Z2267 108),Z3793,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u95 Z1157 95),(R (R Z2328 u111 111) u125 125),Z3866⟩,⟨(R u1 Z417 1),Z1424,Z2679,Z4045⟩,⟨Z654,Z1852,(R (R (R Z3094 u28 28) u44 44) u59 59),Z654⟩,⟨Z934,Z2096,Z3591,Z934⟩⟩,⟨⟨(R u1 Z211 1),Z1205,(R Z2380 u126 126),Z3907⟩,⟨(R Z509 u66 66),(R Z1498 u125 125),(R (R Z2747 u119 119) u125 125),Z4131⟩,⟨Z723,(R u34 Z1916 34),Z3319,Z723⟩,⟨(R u82 Z997 82),(R u108 (R u98 Z2157 98) 108),Z3683,(R u82 Z997 82)⟩⟩,⟨⟨Z305,Z1265,(R u108 Z2472 108),Z3935⟩,⟨Z542,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2883 u55 55),(R (R Z4166 u62 62) u126 126)⟩,⟨(R u32 Z780 32),(R u39 Z1971 39),Z3462,(R u32 Z780 32)⟩,⟨(R Z1048 u17 17),(R u108 Z2252 108),Z3756,(R Z1048 u17 17)⟩⟩,⟨⟨(R Z350 u103 103),(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),Z3971⟩,⟨Z628,Z1781,(R (R Z2959 u123 123) u125 125),Z628⟩,⟨Z810,Z2056,Z3538,Z810⟩,⟨(R u82 Z1113 82),(R u108 Z2271 108),Z3805,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),(R Z2297 u61 61),Z3826⟩,⟨Z383,Z1355,(R (R Z2642 u119 119) u123 123),Z3979⟩,⟨Z634,(R u34 Z1800 34),Z2968,Z634⟩,⟨Z821,Z2064,Z3546,Z821⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R Z2355 u62 62),Z3882⟩,⟨(R u65 Z437 65),Z1447,Z2691,Z4055⟩,⟨Z669,(R Z1877 u33 33),(R (R Z3119 u123 123) u128 128),Z669⟩,⟨Z950,Z2109,Z3616,Z950⟩⟩,⟨⟨(R u65 Z233 65),Z1227,(R u63 Z2394 63),Z3914⟩,⟨Z518,(R Z1525 u62 62),Z2756,Z4139⟩,⟨Z735,(R u98 Z1938 98),Z3327,Z735⟩,⟨(R u82 Z1009 82),Z2185,Z3718,(R u82 Z1009 82)⟩⟩,⟨⟨(R u39 Z315 39),(R Z1282 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3945⟩,⟨Z556,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2909 u119 119) u128 128),Z556⟩,⟨Z786,Z2011,Z3488,Z786⟩,⟨Z1069,(R u108 Z2257 108),Z3765,Z1069⟩⟩⟩,⟨⟨⟨Z88,Z1135,Z2307,Z3835⟩,⟨Z400,(R (R Z1367 u31 31) u59 59),Z2652,Z4032⟩,⟨Z646,(R u98 Z1828 98),Z2994,Z646⟩,⟨(R u82 Z906 82),Z2077,Z3572,(R u82 Z906 82)⟩⟩,⟨⟨Z173,(R u32 Z1191 32),Z2362,Z3886⟩,⟨(R u65 Z449 65),Z1464,Z2700,Z4061⟩,⟨Z701,Z1898,(R u63 Z3270 63),Z701⟩,⟨Z963,(R u34 Z2122 34),Z3620,Z963⟩⟩,⟨⟨Z244,Z1236,(R u63 Z2401 63),Z3919⟩,⟨Z525,(R u127 (R u95 Z1595 95) 127),Z2783,Z4156⟩,⟨(R Z750 u31 31),(R u98 Z1948 98),Z3337,(R Z750 u31 31)⟩,⟨Z1027,(R Z2196 u59 59),Z3724,Z1027⟩⟩,⟨⟨(R u39 Z319 39),(R u18 Z1297 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3956⟩,⟨Z565,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2932,Z565⟩,⟨(R u32 Z791 32),(R u39 Z2020 39),Z3496,(R u32 Z791 32)⟩,⟨(R u18 Z1077 18),(R u108 Z2262 108),Z3787,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1154 u31 31) u55 55),(R Z2324 u111 111),Z3858⟩,⟨Z404,Z1381,(R Z2670 u50 50),Z4040⟩,⟨Z651,(R u98 Z1838 98),(R (R Z3017 u114 114) u126 126),Z651⟩,⟨Z917,Z2091,Z3578,Z917⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1199 32),(R Z2376 u126 126),Z3900⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),Z2732,Z4124⟩,⟨Z720,Z1905,(R u63 (R u32 Z3274 32) 63),Z720⟩,⟨Z970,(R u98 Z2148 98),Z3644,Z970⟩⟩,⟨⟨(R Z294 u66 66),Z1251,(R Z2458 u44 44),Z3930⟩,⟨Z531,(R (R u95 Z1600 95) u96 96),(R (R Z2805 u114 114) u126 126),(R (R Z4161 u62 62) u126 126)⟩,⟨(R Z772 u111 111),(R u39 Z1959 39),Z3439,(R Z772 u111 111)⟩,⟨Z1043,Z2211,Z3739,Z1043⟩⟩,⟨⟨Z332,(R u82 Z1322 82),Z2598,Z3964⟩,⟨Z618,(R u39 Z1764 39),Z2946,Z618⟩,⟨(R u32 Z797 32),Z2053,Z3517,(R u32 Z797 32)⟩,⟨(R u82 Z1103 82),(R u108 Z2268 108),Z3794,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1160 95),Z2329,Z3868⟩,⟨(R u1 Z420 1),Z1429,Z2680,Z4046⟩,⟨Z657,(R u39 Z1854 39),(R (R (R Z3096 u28 28) u44 44) u59 59),Z657⟩,⟨Z935,Z2097,Z3596,Z935⟩⟩,⟨⟨(R u1 Z212 1),Z1212,(R Z2381 u126 126),Z3908⟩,⟨Z512,Z1500,(R (R Z2748 u119 119) u125 125),(R (R Z4132 u62 62) u126 126)⟩,⟨Z724,(R u34 Z1922 34),Z3321,Z724⟩,⟨(R u82 Z999 82),(R u108 (R u98 Z2158 98) 108),Z3684,(R u82 Z999 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1268,(R u108 Z2479 108),Z3936⟩,⟨Z543,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z2884 u55 55),(R (R Z4167 u62 62) u126 126)⟩,⟨Z782,(R (R u39 Z1979 39) u55 55),Z3463,Z782⟩,⟨Z1058,(R u108 Z2253 108),Z3758,Z1058⟩⟩,⟨⟨(R Z351 u103 103),(R u82 Z1331 82),(R (R Z2620 u55 55) u59 59),Z3972⟩,⟨Z630,Z1792,(R (R Z2960 u123 123) u125 125),Z630⟩,⟨Z812,Z2057,Z3539,Z812⟩,⟨(R u82 Z1114 82),(R u108 Z2273 108),Z3806,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,(R Z2299 u61 61),Z3829⟩,⟨Z393,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2645 u119 119) u123 123),(R (R Z3980 u62 62) u126 126)⟩,⟨Z639,(R u34 Z1802 34),Z2969,Z639⟩,⟨(R Z824 u96 96),Z2065,Z3553,(R Z824 u96 96)⟩⟩,⟨⟨Z139,(R u32 Z1184 32),Z2356,Z3883⟩,⟨(R u65 Z441 65),Z1452,(R Z2696 u114 114),Z4056⟩,⟨Z670,Z1886,(R u63 Z3235 63),Z670⟩,⟨Z952,(R Z2112 u97 97),Z3617,Z952⟩⟩,⟨⟨(R u65 Z237 65),(R Z1229 u96 96),(R u63 (R u39 Z2396 39) 63),Z3916⟩,⟨Z519,(R (R Z1548 u96 96) u126 126),Z2757,(R (R Z4140 u62 62) u126 126)⟩,⟨(R Z747 u31 31),(R u98 Z1942 98),Z3328,(R Z747 u31 31)⟩,⟨(R u82 Z1012 82),(R (R Z2191 u44 44) u59 59),Z3719,(R u82 Z1012 82)⟩⟩,⟨⟨(R u39 Z316 39),(R Z1283 u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3951⟩,⟨Z558,(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),Z558⟩,⟨(R u32 Z787 32),(R u39 Z2013 39),Z3489,(R u32 Z787 32)⟩,⟨(R Z1070 u81 81),(R u108 Z2258 108),Z3773,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1141,Z2309,Z3837⟩,⟨Z401,(R u95 Z1368 95),Z2656,(R (R Z4033 u62 62) u126 126)⟩,⟨Z647,(R u98 Z1829 98),Z2995,Z647⟩,⟨(R u82 Z907 82),Z2080,Z3574,(R u82 Z907 82)⟩⟩,⟨⟨Z185,Z1192,Z2364,Z3895⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4063⟩,⟨Z706,(R (R Z1899 u97 97) u103 103),(R u63 (R u32 Z3271 32) 63),Z706⟩,⟨(R Z964 u81 81),(R u34 Z2125 34),Z3632,(R Z964 u81 81)⟩⟩,⟨⟨Z275,Z1239,(R u63 (R u39 Z2402 39) 63),Z3923⟩,⟨Z528,(R u127 (R u95 Z1597 95) 127),Z2789,(R (R Z4157 u62 62) u126 126)⟩,⟨Z751,(R u98 Z1949 98),Z3339,Z751⟩,⟨Z1037,(R u108 Z2198 108),Z3733,Z1037⟩⟩,⟨⟨(R u39 Z320 39),(R u18 Z1306 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3957⟩,⟨(R (R Z588 u28 28) u44 44),Z1746,(R (R Z2933 u59 59) u61 61),(R (R Z588 u28 28) u44 44)⟩,⟨(R u32 Z793 32),(R u39 Z2021 39),Z3498,(R u32 Z793 32)⟩,⟨(R u18 Z1081 18),(R u108 Z2265 108),Z3789,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3860⟩,⟨Z406,(R u95 Z1384 95),(R Z2673 u50 50),Z4041⟩,⟨Z652,(R u108 (R u98 Z1839 98) 108),Z3071,Z652⟩,⟨Z922,Z2093,Z3579,Z922⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1200 32),(R Z2378 u126 126),Z3901⟩,⟨Z491,(R u95 Z1484 95),Z2736,Z4127⟩,⟨Z721,(R u34 Z1910 34),Z3317,Z721⟩,⟨(R u18 Z971 18),(R u98 Z2151 98),Z3668,(R u18 Z971 18)⟩⟩,⟨⟨Z300,(R Z1259 u17 17),Z2459,Z3931⟩,⟨Z532,(R u32 Z1620 32),Z2859,Z4163⟩,⟨Z777,(R u39 Z1962 39),Z3445,Z777⟩,⟨(R Z1044 u17 17),(R (R Z2222 u111 111) u123 123),Z3742,(R Z1044 u17 17)⟩⟩,⟨⟨Z343,(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z3965⟩,⟨Z621,(R Z1770 u33 33),Z2947,Z621⟩,⟨Z805,Z2054,Z3524,Z805⟩,⟨(R u82 Z1107 82),(R u108 Z2269 108),Z3800,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1161,Z2330,Z3875⟩,⟨(R u1 Z421 1),Z1430,Z2681,Z4048⟩,⟨Z659,(R u39 Z1866 39),(R u108 Z3111 108),Z659⟩,⟨Z937,Z2102,Z3602,Z937⟩⟩,⟨⟨(R u65 Z225 65),Z1215,(R u63 Z2385 63),Z3909⟩,⟨Z513,(R u32 Z1501 32),(R (R Z2750 u119 119) u125 125),Z4135⟩,⟨Z725,(R u98 Z1932 98),Z3323,Z725⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3686,(R u82 Z1000 82)⟩⟩,⟨⟨(R u39 Z309 39),Z1271,(R (R Z2485 u111 111) u128 128),Z3938⟩,⟨Z545,(R u32 (R Z1630 u31 31) 32),Z2898,Z545⟩,⟨(R u32 Z783 32),(R (R u39 Z1982 39) u55 55),Z3464,(R u32 Z783 32)⟩,⟨Z1059,(R u108 Z2254 108),Z3762,Z1059⟩⟩,⟨⟨(R Z352 u103 103),(R u82 Z1332 82),Z2623,Z3975⟩,⟨Z631,(R (R Z1793 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z631⟩,⟨Z814,(R Z2058 u103 103),Z3540,Z814⟩,⟨(R u82 Z1115 82),(R u108 Z2275 108),Z3810,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
