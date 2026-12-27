import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369109520) (lf 155655) (lf 155655)) (lf 4094009357) (lf 8707854109071898132620) (lf 132507057627309)) (node (node (lf 43431850270731) (lf 12885426211) (lf 43431850270731) (lf 43431850270731)) (lf 93091568025198314593337364) (lf 14295916693) (lf 2039929)) (node (node (lf 819738705199775878) (lf 14362894422) (lf 819738705199775878) (lf 819738705199775878)) (lf 12617859226) (lf 121510733439131) (lf 3178789)) (node (node (lf 123155772539024) (lf 136355146301546) (lf 123155772539024) (lf 123155772539024)) (lf 118211393167559) (lf 1908965) (lf 3514795))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 97318524510375) (lf 62128917192783) (lf 1695919)) (node (node (lf 927837190414786694) (lf 16912449571) (lf 927837190414786694) (lf 927837190414786694)) (lf 101717107957927) (lf 118761685926086) (lf 68727329235005)) (node (node (lf 14563877013) (lf 119860592590926) (lf 14563877013) (lf 14563877013)) (lf 16980091037) (lf 68725718556701) (lf 3522869)) (node (lf 1876137) (lf 7047028745) (lf 62129454243913) (lf 3457387))) (node (node (node (lf 756688309946753158) (lf 119857237147676) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446929) (lf 132506252353681) (lf 1666395641519816754)) (node (node (lf 5570224147) (lf 136351119769646) (lf 5570224147) (lf 5570224147)) (lf 66524816023605) (lf 53332287234073) (lf 3195139)) (node (node (lf 981870491076804746) (lf 138552827412566) (lf 981870491076804746) (lf 981870491076804746)) (lf 12953559225) (lf 139103053717661) (lf 3375433)) (node (lf 8486285992611741450374) (lf 50033081278475) (lf 9150634525732254580904) (lf 3506547))) (node (node (node (lf 11476787339) (lf 13825064990) (lf 11476787339) (lf 11476787339)) (lf 8855234388183685070992) (lf 133605361361107) (lf 68727329415221)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 136904298930377) (lf 3490065)) (node (node (lf 121508719730829) (lf 138553498501216) (lf 121508719730829) (lf 121508719730829)) (lf 1679561) (lf 15101272273) (lf 3424599)) (node (lf 1400875) (lf 5436448843) (lf 68727060930667) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 133050571571216) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 1504246261309063182) (lf 8855504637150434525356)) (node (node (lf 43432789811215) (lf 14362632278) (lf 43432789811215) (lf 43432789811215)) (lf 16443154611) (lf 16443482325) (lf 1693419988130136120)) (node (node (lf 48929945346057) (lf 1876163) (lf 48929945346057) (lf 48929945346057)) (lf 68723839311901) (lf 120960977617050) (lf 3309861)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (lf 127007083520135) (lf 57731273482311) (lf 3342691))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 11745452199) (lf 62127843418129) (lf 62129454063665)) (node (node (lf 26939175837705) (lf 11677491246) (lf 26939175837705) (lf 26939175837705)) (lf 828762948696850582) (lf 118761685827734) (lf 1711436585662906428)) (node (node (lf 1269787) (lf 128656685744206) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 139103322218715) (lf 3277117)) (node (lf 1026919682631073954) (lf 15638012103) (lf 66528037642313) (lf 3285391))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 8855446076609772716176) (lf 134706483716275)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 123709622509781) (lf 3350935)) (node (node (lf 51131384569877) (lf 126458467762266) (lf 51131384569877) (lf 51131384569877)) (lf 581699) (lf 9298167940976811344028) (lf 3342667)) (node (lf 3825606697) (lf 120410416455883) (lf 1630362445917470762) (lf 3375481))) (node (node (node (lf 13624500363) (lf 827422) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 8043744303020015894674) (lf 139104933028083)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184537) (lf 9150593986187843240088) (lf 3473689)) (node (node (lf 2080563215) (lf 16108003440) (lf 2080563215) (lf 2080563215)) (lf 1876181) (lf 106993846205060452603936802) (lf 3211609)) (node (lf 11745468587) (lf 5436448781) (lf 68726792478765) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (lf 12684992653) (lf 14027448519) (lf 1974503)) (node (node (lf 96216999387275) (lf 1876131) (lf 96216999387275) (lf 96216999387275)) (lf 16443154581) (lf 48934106587207) (lf 136905641107641)) (node (node (lf 10330428896601853558792) (lf 16107724912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953559221) (lf 1810525) (lf 3309863)) (node (lf 1466531) (lf 7896134315035445444742) (lf 1612345298024710182) (lf 3457383))) (node (node (node (lf 11208417415) (lf 10469228572) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 123709085573325) (lf 1657386792259289136)) (node (node (lf 10035389073414974177288) (lf 119858445107246) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 101167352037526) (lf 53332287348809) (lf 139104664395965)) (node (node (lf 50029725442067) (lf 138552290541646) (lf 50029725442067) (lf 50029725442067)) (lf 532511) (lf 139103053766861) (lf 3473729)) (node (lf 100617059377319) (lf 15638143177) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 106114751783057) (lf 63228026200147) (lf 134156727894194)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 136904298930391) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 136354072559706) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1630403) (lf 1843297) (lf 3440975)) (node (lf 12416524455) (lf 129207314800843) (lf 15906726091) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 16107044894) (lf 42333143965709) (lf 42333143965709)) (lf 133602945163411) (lf 7852433491) (lf 139104664576181)) (node (node (lf 47832447049751) (lf 15369502784) (lf 47832447049751) (lf 47832447049751)) (lf 9150449853405299277976) (lf 1794139) (lf 3277083)) (node (node (lf 15100780697) (lf 16913309820) (lf 15100780697) (lf 15100780697)) (lf 56630151028807) (lf 8634112179769926238370) (lf 3473755)) (node (lf 15772016811) (lf 14832738507) (lf 139104396091627) (lf 95667175669776)))) (node (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 1712209) (lf 1925327)) (node (node (lf 113811198697607) (lf 16107462768) (lf 113811198697607) (lf 113811198697607)) (lf 3825655847) (lf 1540278906820018198) (lf 136905573990584)) (node (node (lf 10330573028832560971784) (lf 16644595832) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12685058205) (lf 68725987057749) (lf 3522861)) (node (lf 1417379) (lf 7047028807) (lf 15504007335) (lf 3342697))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446957) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 9731956877) (lf 126455514972206) (lf 9731956877) (lf 9731956877)) (lf 35737953558553) (lf 66526963769429) (lf 139104597278908)) (node (node (lf 10537361547) (lf 128657222615126) (lf 10537361547) (lf 10537361547)) (lf 1432179869500162078) (lf 123709890928797) (lf 3195205)) (node (lf 100617059360903) (lf 58829174317131) (lf 136905372803241) (lf 3359091))) (node (node (node (lf 10403029131) (lf 12214255646) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 63227757748243) (lf 68727597867123)) (node (node (lf 46731190542357) (lf 128655075131446) (lf 46731190542357) (lf 46731190542357)) (lf 101717107875993) (lf 136903762043033) (lf 3326221)) (node (node (lf 14832345243) (lf 128657893703776) (lf 14832345243) (lf 14832345243)) (lf 11953940565911115726914) (lf 193520556769360) (lf 3342675)) (node (lf 15637815465) (lf 8634004080183119200394) (lf 15772442795) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 11677319203) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074931) (lf 102762974726248130400632852) (lf 9298276040563618513076)) (node (node (lf 118207768879239) (lf 133053792796736) (lf 118207768879239) (lf 118207768879239)) (lf 12013887643) (lf 1558296054712647706) (lf 3408159)) (node (node (lf 12953264273) (lf 136354877866086) (lf 12953264273) (lf 12953264273)) (lf 56630151012359) (lf 860261) (lf 3408225)) (node (lf 3288703019) (lf 15906513101) (lf 139104127639725) (lf 113259361976336))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126453501706256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234829) (lf 1695823) (lf 139104127393965)) (node (node (lf 17043571204103) (lf 12886237248) (lf 17043571204103) (lf 17043571204103)) (lf 12416622771) (lf 14832836821) (lf 66528306077785)) (node (node (lf 963853893275631750) (lf 14630469699) (lf 963853893275631750) (lf 963853893275631750)) (lf 103366039781530) (lf 121510733373595) (lf 3195173)) (node (node (lf 123158188490904) (lf 138554169589866) (lf 123158188490904) (lf 123158188490904)) (lf 113812943986823) (lf 1941733) (lf 3539297))) (node (node (node (lf 79187223900077411688054791) (lf 15369175064) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879702699) (lf 53331750412305) (lf 1080992568866095278)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (lf 101717107957911) (lf 972895731106496662) (lf 68726792364093)) (node (node (lf 14564139161) (lf 123159127523406) (lf 14564139161) (lf 14564139161)) (lf 106115557138589) (lf 68725718491165) (lf 3522871)) (node (lf 1482925) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3506539))) (node (node (node (lf 900803498022609030) (lf 123155772080156) (lf 900803498022609030) (lf 900803498022609030)) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 1666395641519685682)) (node (node (lf 5570256915) (lf 138550143057966) (lf 5570256915) (lf 5570256915)) (lf 66524279119897) (lf 66526963769369) (lf 3260675)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 12953559217) (lf 139103053652125) (lf 3457353)) (node (lf 8486322021408760414342) (lf 58829174300683) (lf 9150666052578913616040) (lf 3539315))) (node (node (node (lf 13624270987) (lf 14362001438) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 133605361377491) (lf 68727597867093)) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (lf 136901614280857) (lf 136904298930329) (lf 3522833)) (node (node (lf 8117414155484147122316) (lf 15436914790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1745097) (lf 123709823844560) (lf 3473751)) (node (lf 58827026571307) (lf 6241755211) (lf 62129722712141) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 1504246261309030414) (lf 9298226494919463764140)) (node (node (lf 43433863553039) (lf 14630469667) (lf 43433863553039) (lf 43433863553039)) (lf 12685090997) (lf 14832803989) (lf 1693419987324829752)) (node (node (lf 48929945329673) (lf 15436636262) (lf 48929945329673) (lf 48929945329673)) (lf 68723570810909) (lf 120960977551514) (lf 3326245)) (node (node (lf 811043) (lf 136355683172466) (lf 811043) (lf 811043)) (lf 127008023109831) (lf 1612345848116297798) (lf 3359079))) (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 11745452175) (lf 62128917192777) (lf 1657386792527921232)) (node (node (lf 44531361882121) (lf 13087653934) (lf 44531361882121) (lf 44531361882121)) (lf 101167352135846) (lf 118211594469526) (lf 1711436585126035516)) (node (node (lf 17044376608787) (lf 131955220676686) (lf 17044376608787) (lf 17044376608787)) (lf 9298023808193998979228) (lf 123709890977949) (lf 3309885)) (node (lf 1368103) (lf 13490512009) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 1812045835) (lf 131951865233436) (lf 1812045835) (lf 1812045835)) (lf 106114751783081) (lf 1728595) (lf 134706483585203)) (node (node (lf 12013723795) (lf 113261912113206) (lf 12013723795) (lf 12013723795)) (lf 94298575369917379513745432) (lf 136903762043093) (lf 3449251)) (node (node (lf 51131384569869) (lf 128657491050586) (lf 51131384569869) (lf 51131384569869)) (lf 614467) (lf 9298167940976811278492) (lf 3457357)) (node (lf 7046832169) (lf 129207314784459) (lf 1630362445917274154) (lf 3408249))) (node (node (node (lf 7453250302387237781643) (lf 1875998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16308936883) (lf 8929188018558074372242) (lf 136905641320661)) (node (node (lf 30238247673863) (lf 119859653066816) (lf 30238247673863) (lf 30238247673863)) (lf 136901614182553) (lf 9150562459341049888920) (lf 3490073)) (node (node (lf 1288046537603203086) (lf 16242221170) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1026937276964864194) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 11611234443) (lf 7315496973) (lf 68727060930637) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 95667712540696) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 14027448463) (lf 1974479)) (node (node (lf 96216999387271) (lf 15436374118) (lf 96216999387271) (lf 96216999387271)) (lf 9002857885867424759956) (lf 1540279456911474758) (lf 136904835801273)) (node (node (lf 10330573011789929414664) (lf 16241279043) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953559213) (lf 68725987057755) (lf 3162411)) (node (lf 1859747) (lf 8486430125394151096454) (lf 128108608643271) (lf 3506535))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (lf 62125695688745) (lf 123709085573321) (lf 16175177937)) (node (node (lf 10035389090457605750796) (lf 123156980039726) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 100617260679318) (lf 66526963769431) (lf 139104127525053)) (node (node (lf 50029725442059) (lf 123159664394326) (lf 50029725442059) (lf 50029725442059)) (lf 450607) (lf 121510733389981) (lf 3522881)) (node (lf 96218610196615) (lf 15638012041) (lf 136904835915977) (lf 3482023))) (node (node (node (lf 5033385995) (lf 286750) (lf 5033385995) (lf 5033385995)) (lf 132504104607919) (lf 63227623530515) (lf 134156727763122)) (node (node (lf 14161436819) (lf 12214640694) (lf 14161436819) (lf 14161436819)) (lf 106115288719529) (lf 123709622509721) (lf 3383707)) (node (node (lf 10478164998020038557708) (lf 138553095848026) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1663171) (lf 1585320401323098192) (lf 3457359)) (node (lf 11342766217) (lf 120410416439435) (lf 15906726059) (lf 3506553))) (node (node (node (lf 9887797121270329483274) (lf 16241279006) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16308920467) (lf 6241853525) (lf 139104933028053)) (node (node (lf 84022336846697872777953286) (lf 126456722931776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685041835) (lf 51133398278219) (lf 3490077)) (node (node (lf 12953297041) (lf 128658296356966) (lf 12953297041) (lf 12953297041)) (lf 56630687899719) (lf 8929260084949279064226) (lf 3490139)) (node (lf 15771984011) (lf 15906480331) (lf 132507057873101) (lf 100065222246416)))) (node (node (node (node (lf 1543626759) (lf 113259898847256) (lf 1543626759) (lf 1543626759)) (lf 3288719403) (lf 62127843434573) (lf 1925295)) (node (node (lf 783705509597364358) (lf 16241279011) (lf 783705509597364358) (lf 783705509597364358)) (lf 3825655831) (lf 119311441748119) (lf 136904768684216)) (node (node (lf 10268893333) (lf 16912449603) (lf 10268893333) (lf 10268893333)) (lf 16980091061) (lf 53332555767837) (lf 3211569)) (node (lf 1482915) (lf 4899528713) (lf 1044962122311188646) (lf 3359083))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672337) (lf 123709085556881) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 128654538260526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023607) (lf 53332287332377) (lf 139104060407996)) (node (node (lf 14698127515) (lf 131955757547606) (lf 14698127515) (lf 14698127515)) (lf 1581121) (lf 139103322218701) (lf 3293509)) (node (lf 127005875364007) (lf 58829979623499) (lf 136904835670185) (lf 3391859))) (node (node (node (lf 11476770955) (lf 12885426206) (lf 11476770955) (lf 11476770955)) (lf 106114751733905) (lf 102158438020455122562727954) (lf 66528306159701)) (node (node (lf 954848893111279762) (lf 131953610063926) (lf 954848893111279762) (lf 954848893111279762)) (lf 136901614297257) (lf 136904298930389) (lf 3211535)) (node (node (lf 121506572230805) (lf 131956428636256) (lf 121506572230805) (lf 121506572230805)) (lf 1646787) (lf 1585320401323098192) (lf 3391829)) (node (lf 12416524425) (lf 8634058123378647646346) (lf 15772246187) (lf 3375485))) (node (node (node (lf 918828892453732493) (lf 11678277678) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094107701) (lf 14564368595) (lf 9150688575524852891828)) (node (node (lf 118209782161559) (lf 136352327729216) (lf 118209782161559) (lf 118209782161559)) (lf 103366039781530) (lf 1558296054712582170) (lf 3440927)) (node (node (lf 15100747921) (lf 138553901154406) (lf 15100747921) (lf 15100747921)) (lf 56630687883271) (lf 893029) (lf 3440993)) (node (lf 3020251149) (lf 14027432077) (lf 130307900154029) (lf 117657408552976))))) (node (node (node (node (node (lf 1138823) (lf 128652524994576) (lf 1138823) (lf 1138823)) (lf 90673421238059478307651596) (lf 44535523139655) (lf 9298240007368016167116)) (node (node (lf 43431850270727) (lf 1597603) (lf 43431850270727) (lf 43431850270727)) (lf 12685058227) (lf 16443449557) (lf 1693419988130267224)) (node (node (lf 1253401) (lf 14631329882) (lf 1253401) (lf 1253401)) (lf 11946770586) (lf 120410684874907) (lf 3227941)) (node (node (lf 319523) (lf 133057014022256) (lf 319523) (lf 319523)) (lf 127008023060679) (lf 2007269) (lf 3162467))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 62127843434513) (lf 1974385)) (node (node (lf 26939175854093) (lf 100067235512366) (lf 26939175854093) (lf 26939175854093)) (lf 101717107859607) (lf 118761685926038) (lf 1711436585663037532)) (node (node (lf 119309428007049) (lf 15369617486) (lf 119309428007049) (lf 119309428007049)) (lf 139101174472885) (lf 123709890978005) (lf 3211577)) (node (lf 1876141) (lf 14027399367) (lf 66527500755017) (lf 3539307))) (node (node (node (lf 900812294115631238) (lf 15369207836) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783085) (lf 8855446076609906966672) (lf 1666395090623021106)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 66524816023593) (lf 66526426767385) (lf 3293443)) (node (node (lf 15944730714125) (lf 14630559834) (lf 15944730714125) (lf 15944730714125)) (lf 12953526449) (lf 9298167940976811344076) (lf 3162443)) (node (lf 1384489) (lf 99739700883462732043010058) (lf 1925227) (lf 3309941))) (node (node (node (lf 11476885643) (lf 14630469662) (lf 11476885643) (lf 11476885643)) (lf 11289650596080848748562) (lf 133605092909203) (lf 68727597867061)) (node (node (lf 17044108140551) (lf 13087801408) (lf 17044108140551) (lf 17044108140551)) (lf 106115288604825) (lf 136903761928345) (lf 3211543)) (node (node (lf 2080595991) (lf 15704342629) (lf 2080595991) (lf 2080595991)) (lf 1745101) (lf 1859683) (lf 3490135)) (node (lf 58827026554891) (lf 5167996941) (lf 62129722712109) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 138548129792016) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 1504245711217672206) (lf 9298240007367613317292)) (node (node (lf 43433863667727) (lf 14631067738) (lf 43433863667727) (lf 43433863667727)) (lf 16443187381) (lf 9003002018649834406036) (lf 136905641238745)) (node (node (lf 48932092846101) (lf 15704342595) (lf 48932092846101) (lf 48932092846101)) (lf 68723570745373) (lf 990912328639266970) (lf 3162407)) (node (node (lf 1368227) (lf 138554706460786) (lf 1368227) (lf 1368227)) (lf 118211393151111) (lf 1612345848116297766) (lf 3408231))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 62127843385361) (lf 1657386792527921200)) (node (node (lf 44533509398541) (lf 113261375242286) (lf 44533509398541) (lf 44533509398541)) (lf 101167352135830) (lf 1777753) (lf 139104664527069)) (node (node (lf 17044376608779) (lf 133054732320846) (lf 17044376608779) (lf 17044376608779)) (lf 532535) (lf 139103053766869) (lf 3244351)) (node (lf 88858040197222780681601030) (lf 14564335817) (lf 62129453998121) (lf 3408241))) (node (node (node (lf 2885787659) (lf 133051376877596) (lf 2885787659) (lf 2885787659)) (lf 97318524493969) (lf 50033618231379) (lf 133605898215603)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 106115288719541) (lf 119311441764505) (lf 3482023)) (node (node (lf 10478020865789331144716) (lf 131956025983066) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 680003) (lf 9298154428528259072156) (lf 3359055)) (node (lf 7046897705) (lf 120410282221707) (lf 1630361895557480490) (lf 3424633))) (node (node (node (lf 15944059559947) (lf 15435874334) (lf 15944059559947) (lf 15944059559947)) (lf 12282388627) (lf 8929206032956583854226) (lf 136905641320629)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 7084382990303170461848) (lf 9150593986187843141784) (lf 3522841)) (node (node (lf 10537345169) (lf 16644874360) (lf 10537345169) (lf 10537345169)) (lf 1630279) (lf 106994141370980030466244642) (lf 3391835)) (node (lf 15772000427) (lf 100344827939109294114947084) (lf 68727060930605) (lf 9663922192)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 13893198023) (lf 1974447)) (node (node (lf 113811198713999) (lf 15704342563) (lf 113811198713999) (lf 113811198713999)) (lf 1499191) (lf 1540279456911474710) (lf 136905574121688)) (node (node (lf 10330573028832560988180) (lf 16241942642) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12953559197) (lf 53332555816989) (lf 3309867)) (node (lf 10773348927599370633250) (lf 8486466154191170060422) (lf 15638257831) (lf 3211625))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 132506252353743) (lf 16175145169)) (node (node (lf 10035389090457605750792) (lf 11677769774) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1515577) (lf 53332287348761) (lf 139104597410012)) (node (node (lf 10404368998033136959498) (lf 15369683030) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 450591) (lf 139103053766813) (lf 3547567)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 136904835915945) (lf 3506545))) (node (node (node (lf 5033517067) (lf 1335326) (lf 5033517067) (lf 5033517067)) (lf 106114751766673) (lf 63228026216531) (lf 133605831098546)) (node (node (lf 15944596496403) (lf 15369420854) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719513) (lf 136903762043081) (lf 3408135)) (node (node (lf 10537361549) (lf 15369764960) (lf 10537361549) (lf 10537361549)) (lf 1728707) (lf 193520556802136) (lf 3490127)) (node (lf 15637749927) (lf 129207314768011) (lf 130307900334251) (lf 3539321))) (node (node (node (lf 774704907479523466) (lf 16643981342) (lf 774704907479523466) (lf 774704907479523466)) (lf 8929043885775664726162) (lf 7852466261) (lf 139104933028021)) (node (node (lf 100615582834835) (lf 128655746220096) (lf 100615582834835) (lf 100615582834835)) (lf 12685041819) (lf 50033349713947) (lf 3522845)) (node (node (lf 15100780689) (lf 131956831289446) (lf 15100780689) (lf 15100780689)) (lf 56630687948871) (lf 8929278099347788546210) (lf 3318163)) (node (lf 8633859947400709554314) (lf 13758980237) (lf 132507057873069) (lf 105562780467216)))) (node (node (node (node (lf 4764852231) (lf 117657945423896) (lf 4764852231) (lf 4764852231)) (lf 3288719399) (lf 62127843434569) (lf 1892559)) (node (node (lf 927820697673220230) (lf 16241680498) (lf 927820697673220230) (lf 927820697673220230)) (lf 30239992635415) (lf 119311441649815) (lf 1121530463204868280)) (node (node (lf 12416393367) (lf 16913031292) (lf 12416393367) (lf 12416393367)) (lf 12684992669) (lf 68725987057741) (lf 3162419)) (node (lf 1417385) (lf 5973352521) (lf 1908841) (lf 3391851))) (node (node (node (lf 40133852274697) (lf 113260167282716) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 132506252353737) (lf 64329148555347)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (lf 31339772715033) (lf 66526426865689) (lf 3162371)) (node (node (lf 14698111123) (lf 133055269191766) (lf 14698111123) (lf 14698111123)) (lf 4362543153) (lf 123709890863261) (lf 3342661)) (node (lf 127005875298439) (lf 58829040082955) (lf 9150666052579048063176) (lf 3424627))) (node (node (node (lf 13624254603) (lf 548894) (lf 13624254603) (lf 13624254603)) (lf 132504104607913) (lf 120410953392339) (lf 66528306159669)) (node (node (lf 954862087250813074) (lf 133053121708086) (lf 954862087250813074) (lf 954862087250813074)) (lf 136901614297241) (lf 123709622493337) (lf 3375377)) (node (node (lf 121508719730843) (lf 133055940280416) (lf 121508719730843) (lf 121508719730843)) (lf 1679555) (lf 15101305049) (lf 3359063)) (node (lf 15637881001) (lf 8634058124478159274122) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 7852204085) (lf 14832804051) (lf 9298262528114529304756)) (node (node (lf 118209782145171) (lf 138551351017536) (lf 118209782145171) (lf 118209782145171)) (lf 12617924778) (lf 1558295504352788506) (lf 3473695)) (node (node (lf 15101075609) (lf 131957099724906) (lf 15101075609) (lf 15101075609)) (lf 98530627489893313900199942) (lf 958565) (lf 3473761)) (node (lf 4094042157) (lf 15906611405) (lf 139104396091597) (lf 119856431841296))))) (node (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 1504246261309063238) (lf 9298240007368016167084)) (node (node (lf 25840603766799) (lf 13825761358) (lf 25840603766799) (lf 25840603766799)) (lf 12148170901) (lf 14564368533) (lf 1693419988130267192)) (node (node (lf 48929945346069) (lf 15033983072) (lf 48929945346069) (lf 48929945346069)) (lf 1548349) (lf 120960977617098) (lf 3260709)) (node (node (lf 352291) (lf 136355548954736) (lf 352291) (lf 352291)) (lf 118210990497927) (lf 1892455) (lf 3309923))) (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 62128917192781) (lf 62129722695729)) (node (node (lf 26939175854089) (lf 105564793733166) (lf 26939175854089) (lf 26939175854089)) (lf 100617327796375) (lf 972895731106496662) (lf 1711436585663037500)) (node (node (lf 7969822186296669536392) (lf 126457662455886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557073053) (lf 123709890977997) (lf 3244349)) (node (lf 1876149) (lf 14564270279) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 900812294652559497) (lf 126454307012636) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524526737) (lf 8855446076609906933904) (lf 134706483716307)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 66524816023577) (lf 103971162662587912732344344) (lf 3326211)) (node (node (lf 51131384569883) (lf 15369715802) (lf 51131384569883) (lf 51131384569883)) (lf 106115490054320) (lf 8265136760400524181660) (lf 3293515)) (node (lf 3288670247) (lf 99740291233316286277107722) (lf 1630362445917470794) (lf 3252619))) (node (node (node (lf 13624369291) (lf 15033171998) (lf 13624369291) (lf 13624369291)) (lf 12282405043) (lf 133605361344659) (lf 112434528969722038816768052)) (node (node (lf 30238650343447) (lf 113262583201856) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184553) (lf 8265118743802991411352) (lf 3424537)) (node (node (lf 2080595983) (lf 15705350250) (lf 2080595983) (lf 2080595983)) (lf 1876173) (lf 63229100089443) (lf 3539287)) (node (lf 10994466657705893576714) (lf 6241787981) (lf 68726792478797) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 10200793112) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 14027448523) (lf 1974507)) (node (node (lf 81605370723245044522893318) (lf 15033720928) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 16443220149) (lf 1761367) (lf 136905641238713)) (node (node (lf 48932092846089) (lf 15705071722) (lf 48932092846089) (lf 48932092846089)) (lf 11658630518499183001628) (lf 120410617757850) (lf 3211559)) (node (node (lf 1400995) (lf 138555109113976) (lf 1400995) (lf 1400995)) (lf 127008023044231) (lf 1612345848116068390) (lf 3424615))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 62128917192721) (lf 1657386792527724592)) (node (node (lf 10035244958226898321416) (lf 117659421818926) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 828762948696850582) (lf 53332287348821) (lf 139104664527037)) (node (node (lf 50029859676187) (lf 136353267253326) (lf 50029859676187) (lf 50029859676187)) (lf 532527) (lf 121510733455517) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 108807751456828358694338600) (lf 3441009))) (node (node (node (lf 1812062219) (lf 136349911810076) (lf 1812062219) (lf 1812062219)) (lf 132503030849705) (lf 63227757764691) (lf 134156727894226)) (node (node (lf 12013756563) (lf 119858981978166) (lf 12013756563) (lf 12013756563)) (lf 101717107974297) (lf 123709622509769) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 133055537627226) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 811075) (lf 9298167940976408625308) (lf 3408207)) (node (lf 11879653543) (lf 129206375243915) (lf 15906726115) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 15704342558) (lf 24740957921293) (lf 24740957921293)) (lf 16308953267) (lf 5973385299) (lf 139104664576213)) (node (node (lf 47830836371475) (lf 12885729344) (lf 47830836371475) (lf 47830836371475)) (lf 9150418326558640242840) (lf 9150593986187708924056) (lf 3244315)) (node (node (lf 12953297049) (lf 16912449637) (lf 12953297049) (lf 12953297049)) (lf 47834058006599) (lf 133606435250403) (lf 3440987)) (node (lf 11745452171) (lf 14027432139) (lf 110016824868412175078228012) (lf 10939924496)))) (node (node (node (node (lf 873787397950750854) (lf 105563317338136) (lf 873787397950750854) (lf 873787397950750854)) (lf 8707709976289488486540) (lf 936862535504150670) (lf 1925351)) (node (node (lf 113811198697611) (lf 15704809578) (lf 113811198697611) (lf 113811198697611)) (lf 3825655859) (lf 1540279456911376406) (lf 136905574121656)) (node (node (lf 10330573028832560988168) (lf 16643981379) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16980123837) (lf 68725718605853) (lf 3326251)) (node (lf 1384611) (lf 1646665) (lf 15504007367) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688721) (lf 123709085573265) (lf 132507057856721)) (node (node (lf 10035389090457605734408) (lf 15369355310) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 31339772813337) (lf 66526426882073) (lf 139104597409980)) (node (node (lf 10537361555) (lf 126458199326806) (lf 10537361555) (lf 10537361555)) (lf 385055) (lf 139103322218709) (lf 3178821)) (node (lf 127005875314855) (lf 1663051) (lf 136905372803273) (lf 3539313))) (node (node (node (lf 9597722763) (lf 11677319198) (lf 9597722763) (lf 9597722763)) (lf 132504104607917) (lf 50033618214931) (lf 2007157)) (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184567) (lf 119311441666201) (lf 3293453)) (node (node (lf 12684861595) (lf 126458870415456) (lf 12684861595) (lf 12684861595)) (lf 1859779) (lf 193520556802128) (lf 3539279)) (node (lf 12416589993) (lf 8043708269824413548682) (lf 15772442827) (lf 3187075))) (node (node (node (lf 918820095555379338) (lf 16912449566) (lf 918820095555379338) (lf 918820095555379338)) (lf 1482805) (lf 7852499029) (lf 139104664330421)) (node (node (lf 100615582834823) (lf 131954281152576) (lf 100615582834823) (lf 100615582834823)) (lf 12684976283) (lf 1558296054712647754) (lf 3359007)) (node (node (lf 15101075613) (lf 133056342933606) (lf 15101075613) (lf 15101075613)) (lf 47834057990151) (lf 827491) (lf 3375457)) (node (lf 1417261) (lf 14832771277) (lf 139104127639757) (lf 13087408144)))) (node (node (node (node (lf 4764917767) (lf 119856968712216) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 44535523123217) (lf 1892527)) (node (node (lf 927837190414786698) (lf 16644333688) (lf 927837190414786698) (lf 927837190414786698)) (lf 11437233557518980268054) (lf 118211661586583) (lf 2072701)) (node (node (lf 14563877015) (lf 117661569302606) (lf 14563877015) (lf 14563877015)) (lf 16980091053) (lf 68725987057693) (lf 3391797)) (node (lf 1482921) (lf 7047159881) (lf 66528037642343) (lf 3441003))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 123709085524113) (lf 1666395641519816786)) (node (node (lf 1812127763) (lf 133052584837166) (lf 1812127763) (lf 1812127763)) (lf 66524279136281) (lf 66526963769417) (lf 3187075)) (node (node (lf 14698111115) (lf 136353804124246) (lf 14698111115) (lf 14698111115)) (lf 1441187618913452080) (lf 139103322218653) (lf 3211591)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 8855486620552901755048) (lf 3473779))) (node (node (node (lf 10403045515) (lf 1597470) (lf 10403045515) (lf 10403045515)) (lf 132503030800529) (lf 133605092925651) (lf 68727329415253)) (node (node (lf 954862087519248530) (lf 136351656640566) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288703129) (lf 136903762026649) (lf 3457297)) (node (node (lf 14832607389) (lf 136354475212896) (lf 14832607389) (lf 14832607389)) (lf 1745091) (lf 15101305041) (lf 3408215)) (node (lf 8560118009301034123400) (lf 1679437) (lf 1941613) (lf 3416479))) (node (node (node (lf 17043571204107) (lf 12215148598) (lf 17043571204107) (lf 17043571204107)) (lf 7852236853) (lf 16443416787) (lf 9298276040562678857908)) (node (node (lf 118209782145159) (lf 13826023502) (lf 118209782145159) (lf 118209782145159)) (lf 12617924762) (lf 121510733439179) (lf 3522847)) (node (node (lf 15101075601) (lf 133056611369066) (lf 15101075601) (lf 15101075601)) (lf 98531217821732469624815622) (lf 1876195) (lf 3490145)) (node (lf 7315267629) (lf 14832738445) (lf 139104396091565) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229a4c8c4630941 0x1fd24c9c2370482 0x8d64c987f1046a 0xdaa4cac421080d) (w 0xdb42c54997875a 0x8d611a86309333 0x257a4cdc7e90f15 0x20a24cec9570b3e)) (q (w 0x20a64c3895b0986 0xbfa4cfc0610135 0x1b4439949a18192 0x1e3c3e786fa8e67) (w 0x269609482fe9347 0x1eba4d3c7cf0f99 0x18c44d4c7cd0f9e 0x135e26b836a9357))) (q (q (w 0x26b6197832d1149 0x1f344d7c7cf0ef5 0x1a244d9c5591363 0x26de2cf8684936b) (w 0x1f224dcc7e90f91 0x1dd438449bb9336 0x26f61ac81950e76 0xab24dfc6cd0f21)) (q (w 0xf4428349c183a2 0x271623185069387 0x1eaa4e3c3ef132d 0x1ddc2ac49c98fd2) (w 0x1b4437f49cb8da6 0x1b863c086e08da3 0x18bc05b86ff8f6a 0x3dc0dc82b0939b)))) (q (q (q (w 0x274613782fc939f 0x216a4e9c42f0ab1 0x12a24eac8c5066a 0x167c11a49d781f2) (w 0x6441398016846b 0x1c763eb871c93b3 0x18b24edc28d0cfd 0x1e2a119c2330b56)) (q (w 0x277e31589dd9392 0x278634589a90c59 0x1ada4f1c5e10b3e 0x23f24f2c2090416) (w 0x279e47588ed0a52 0x6a24f4c31511f9 0xc844f449eb85be 0x1f743ef877893d3))) (q (q (w 0x2404444801693db 0x27be36987da9203 0x1d4a4f8c7810efd 0x1e043aa47538f66) (w 0x4dc09c80168eab 0x1dae3f4876a93e7 0x223400b49f58eee 0x1dac3ed488d920a)) (q (w 0x228c48e8016920b 0x2394441801693ef 0x223c48380169107 0x14ec29b836a911f) (w 0x27ae17289ea920f 0x229a266c4cd09ad 0xdaa26bc8e70c42 0x224400b49f98862))))) (q (q (q (q (w 0xd4c1aa85069123 0x27f63e7876093f7 0x280624b89ff8df6 0x1f24501c7e90eb9) (w 0x1bda503c497140b 0x27fc24c46f79392 0x232443f80169413 0x282e4fe875090ff)) (q (w 0xdaa506c40b092e 0x12cc46f4a0f8a62 0x1dda508c8d1119a 0x1f7c3ee4a139406) (w 0x285e0ea81a8942b 0x1b3e367877f0aad 0xc5c4b888a313d5 0x9140d44a198626))) (q (q (w 0x286e4b888a31186 0x230a500ca0102d5 0x6a250dca1b0496 0xd62444c9351112) (w 0x64417e49358e6e 0x161435b4a1d831e 0x28744f58a1f8b06 0x25c445181a893d7)) (q (w 0xb7c17289eb1147 0x287619a885693d7 0xccc42c4a21914a 0x28965108a23866e) (w 0x1b260ca86c90e15 0x102a385c75d092d 0xcb442c4a278e9a 0x28ae33486989453)))) (q (q (q (w 0xc4c1a3820705f9 0x16143368a16945b 0x285e0c686990d36 0xbfa517c5850ca1) (w 0x19417e4a31862e 0x7bc4474a3385fe 0x6441594a359166 0xd542554a37831a)) (q (w 0xccc4534a3986a2 0x289e3698a269477 0xd1a51ec9fd092d 0x19a43284a3f84a6) (w 0x290e4f7874c9483 0x1ddc522c7e90e99 0x1db63ef876c948f 0x292e27c8a498ebe))) (q (q (w 0x102c526c7530df9 0x163c4df8762949f 0x134434d4a51892e 0xe561a8839494a7) (w 0x102a52ac7cf0ea1 0x28344304a579416 0xc244614a5990c6 0xcbc42b4a5b906a)) (q (w 0xcdc4534a5d90b6 0x163a52eca5d0662 0x22ac00b4a5f8b3e 0x28dc00b4a6190f6) (w 0x56c06f4a379472 0x239a062c0c50916 0x5a0adc8e9141a 0x21ba245c8ff110e)))))) (q (q (q (q (q (w 0x37a443c8730ace 0x4bc4a140df850e 0x161432748ff9086 0x6340e04a638afe) (w 0x299e13382fc94cb 0x161434b4a698622 0x9b41564a6b8b02 0x1ec2537c0f514db)) (q (w 0x29ce3188a718d9a 0x29d645784b31181 0x210c4b085171285 0x29de3f4879a9087) (w 0x26a43454a798f92 0x6740d182ee94f7 0xedc225850e94fb 0x2a063e787bc94ff))) (q (q (w 0x1e6a541c13b0301 0x1fa43dc479b9392 0x1ee2543c7ab150b 0x2a2635489ef93de) (w 0x172a545c7c90d15 0x1f823cdc62f0f36 0x1b2e3e686a90d96 0xbfa305c5830c15)) (q (w 0x1f2a546c2830516 0x8240fa4a8f942a 0x1af2548c2ff060a 0xc3808a938fae) (w 0x78c0f28a95832a 0x79632c887483c7 0x1f2254bc7df0f75 0x2a6e3208a99950a)))) (q (q (q (w 0x2a7636987b90c81 0x1eee3dd87df0f19 0x171a0f2c1e510ed 0x1af40014a9f876e) (w 0x28543d646bd8d7e 0x2a8632b86a68d7f 0xae615c82bb1059 0x15ca15dc6590d51)) (q (w 0x1a922b9c1930afe 0x26c43454aa38a3e 0x167c3454aa58ab6 0x27264e4874c954f) (w 0x1b363d886cd0e61 0x19ea398c52d141d 0x14041804a0f890a 0x2aae32b86b89553))) (q (q (w 0x1e82556c13d0a11 0xa3c33d4aaf8f66 0x1e72558c6bb0d6a 0x11fc235479d8fbe) (w 0x2ad616983469567 0x1e7a55bc0a7022d 0x1aea3dec7bd0f9e 0xd542874ab98912)) (q (w 0x167c5524abb86a6 0x1f5c3a24aa5885e 0xd641e287370e8b 0x2afe21a8562957b) (w 0xc14548c18f1521 0x2b0e18b86b89583 0xc12562c5e10d55 0x280c3d54ac783c2))))) (q (q (q (q (w 0x2b2e15f88fa9593 0x18ba566c4630a1d 0x1f3c3c74acf8bc2 0x27064e08a6495a3) (w 0x141a569c5270a15 0xd42554ad58a4a 0x120c1b54ad78062 0x26e64dc874c95b3)) (q (w 0xdaa56dc3f10a11 0x231256ec4c9099e 0x2b7e15a82bf0562 0x1422570c38d0955) (w 0xdaa571c36b0906 0x6741784ae589c2 0x1a2454c864295cf 0x1b4c3dc863e95d3))) (q (q (w 0x1a6c146867c8da7 0x12dc34447b98d2a 0x2a26544864295d7 0x1a52576c69911f5) (w 0xbb2577c59d0cae 0x7742df4af18506 0x27e2579c6950d32 0x270415944338866)) (q (w 0x2064408801693f3 0x206620884a09023 0x1cda57ac7af0c61 0x1cde1ac80031526) (w 0x36406a803d0072 0x15c2549c115022e 0x19fa57bc61f0c36 0x5a57cc6b1051e)))) (q (q (q (w 0x10f41b54197832e 0x2bf613782b295f7 0xaaa57fc26f0609 0x2c060cf82cd0382) (w 0x26f2581c3130601 0x1ad2582c6650cc6 0x15fc2b84b07890a 0x2c261d383908ae3)) (q (w 0x15262a483650a95 0x6a22a5c7810f69 0xacc14581ed03a2 0x9bc17f8305055a) (w 0x275e26689d69617 0x1424586c4890c9d 0x14a435c4b0f88c2 0x16ec26a86949623))) (q (q (w 0x1a540ee86989627 0x2c5e35c88c2962b 0x2c6607e80ff002d 0x195256dcadb0a1d) (w 0xb2408b4b1b84de 0x19c1ec4b1d8076 0x19ea58fc5090a0e 0x110a590c2890c96)) (q (w 0xd941b1856302ea 0x2c8e2f085c682eb 0x125c592ca130ab1 0x115c2268736964f) (w 0x2b9626d8ae4889b 0x13ea57dc43915f5 0x1dc2594c3bf025e 0xbf23d0c7a10f66))))))) (q (q (q (q (q (q (w 0x1a2a595c289051e 0x167c4d9c4c31366 0x2cbe28984fa965b 0x2cc627c89f50aa9) (w 0x1dcc31f87810f81 0x152e2a5877e9667 0x18aa59ac26f0ca1 0x101a59bc5a10856)) (q (w 0x2cee2ac8b39948e 0x1e2a59ec3070601 0x6a24e5c58b1396 0x155259fc8a705ce) (w 0x18aa3b0c761135e 0x7cc57f49af8842 0x2d0e13786529683 0x29925a2c4c30aa9))) (q (q (w 0x15b42c54b47839e 0x1de42aa4b498f0e 0x1a945a5c7dd0fbe 0xc8441a4b4d8a26) (w 0x2d3e28985151186 0x2c5a385c7e90e15 0x229258bc513169e 0x2d3e42b826f066a)) (q (w 0x19ac5a8cb431441 0x19bc5a688c296a7 0xb641584b4d8cae 0x144458b4b55836a) (w 0x15542a5862a962f 0x1cf639e835896af 0x1a2a5acc4190ac5 0x26ee2cf858b1376)))) (q (q (q (w 0x162a5adc8b9117a 0x18dc34a49df93be 0x2d762e7864e8c6f 0x2d7e2cf842113bd) (w 0x110a5b0c7810ec9 0x5ee307856302f6 0x18aa5b1c17d14b9 0x167c4db8b659352)) (q (w 0x229a5b3c8b9117a 0x1c8a5b4c9ad062e 0x4bc42b47238e6a 0x2db65b1881296d7) (w 0x2dbe25080330949 0x1952324c6491635 0x19265ae86490b9e 0x28825aec3751159))) (q (q (w 0x1f9435546498c92 0x2dc62aa877f0f02 0x2dce45e842116cd 0x2dd624b87b30ec5) (w 0x2dde3e687cf0edd 0x18aa5bcc30705f9 0x2dee21089951392 0x1a6a5b6c4b716d9)) (q (w 0x18ac2a9859d095a 0xb9c30c88ad0842 0x12825bec9ad114e 0x155a5bfcb6f0726) (w 0x26b459f4b818842 0x2d5c2ce86970506 0x22dc43d8af3095a 0x16745ab4b3f917a))))) (q (q (q (q (w 0x2bcc16d8697095a 0x2e162688af29707 0x1fc25c3c4d10ac5 0xc45324b8982fe) (w 0x2e3615582ad1717 0x1e425c7c26f1149 0x3842c884ad16ea 0xaac15681ab142e)) (q (w 0x2dd633681a905b6 0xaac156819f1715 0x2e462ce89de9717 0x2cfa5c9c42f0aad) (w 0x1eb45be4b3f8c96 0x6a43ee87df0ef2 0x21ec32b866d0d4a 0x2cfc3284b7d916e))) (q (q (w 0x22b42108b7d0b9e 0x22f432485df0c32 0x9a45c181a8967f 0x12b42a94b7d8c96) (w 0x1f7c1558a170ef2 0x1a940d487dd05b6 0x2df432886570cda 0x173c30c88ad0842)) (q (w 0x19242ef88b710f6 0x230c2898b3f117a 0x2bca3eec5f70bf6 0xdac23d8b3f88fe) (w 0x192445588b70fba 0x1ecc3be85568fbb 0x10843158b7d8f62 0x230c2898619115a)))) (q (q (q (w 0x23042cf85df0bee 0x22e445e88b30fba 0x18ac56484929707 0x1562564c42106ea) (w 0x18ac3d887b30efa 0x2e5630c88ac8f63 0x22bc53a8ac99592 0x167c5c1836b08be)) (q (w 0x22dc45e87dd1182 0x192422585df1156 0x1f7630788b31172 0x11fc5c1cb4f0ca1) (w 0x10845928492972f 0x1a6c2b68b90964b 0x6a43ba82eb0f0e 0x204c1ac866d0e76))) (q (q (w 0x12c425a84af15e6 0x10841ba8b25095a 0x21e44548619115a 0x18ec45b88b510f6) (w 0x192422585df0b8a 0xf7c2fd88bd1172 0x17cc4598463115e 0x1f74458846106d6)) (q (w 0xbae45b88ab0c92 0x230453a859f1591 0xdac2f988bd05d6 0x22c42318461115e) (w 0x22ac45b88b30fba 0x22e4324844b0bbe 0xff41fc856285d7 0x1344258c36b095f)))))) (q (q (q (q (q (w 0x2de455045fb88be 0x1f6c510826f0ca2 0x12b4249875d0fd2 0xff41fc88c30ac6) (w 0x22bc22585df0bee 0x2cfa3eec5d30b9e 0x1f72550c36b15ca 0x2a84457861916ba)) (q (w 0x22ac32482eb0bf6 0x158a2fdc8b9116e 0x2b9423f847d0c6e 0x22dc2fd85f306d6) (w 0x17ce17586491156 0x2e0c45b8b2b0cfd 0x173c2e985fb86ca 0x29722e7c5f30bee))) (q (q (w 0x18de22185f382fe 0x2b2630c87dd8ac6 0x173c1b5847b08fa 0xbac32488ab116e) (w 0x2c2c45242eb8c1e 0x215c45b887b066a 0x192618b8a5c8b9f 0x2c964618b0b8d72)) (q (w 0x125259fc59f0b15 0x2e463bd8b5d93fa 0x1a925ccc2d30555 0xbaa5cdc62b0d7e) (w 0x11fc34a42eb8c2e 0x2e7e5a78654973b 0x2e86255826f0201 0x194c32b8b790d51)))) (q (q (q (w 0x1dfc3c087e51742 0x2da25d0c5130aa6 0x19a432986b704de 0xbac1c98ba11186) (w 0x13642568b9f0bb2 0x22b421088ab16fe 0x2bf25b4c619117a 0x2b5c5108ba181fe)) (q (w 0x3f45104b6996d2 0x2da400383930956 0x1ad25b4c8ab0c32 0x4fc58c4ba38cd2) (w 0x2e825d2c3930956 0x28744528ba515ae 0x2b6c30c88ab10f6 0x22ac1b58b691162))) (q (q (w 0x18645bf4b69916e 0x2da445984d1174b 0x28b45ba4b699156 0x9bc16b85650ca6) (w 0x2d225baca5d1636 0x113436285a10eea 0xf0422b801b0006 0x26542058493092e)) (q (w 0x1fa43c9874d0eba 0x154c3bf87770f02 0x16fa1e0c42106ea 0x115e34d844d83aa) (w 0x1864456837516e9 0x22bc45c88b710f6 0x13ba3a6ca2116d2 0x2d2625084ab01f6))))) (q (q (q (q (w 0xd625b4c42f0fe1 0x1dd41b8873b8e76 0x6542b287090b16 0x198c33281c90c9e) (w 0x26dc34586310cae 0x1e043e987930f6a 0x2d5c2a985ed0efe 0x204a3bfc4210b3e)) (q (w 0xa2433f4b75858e 0x19fa5d3c64f0caa 0x9bc2ec865314d2 0x215c52e8335114a) (w 0x1d3434f88b7174e 0x1f3c0ff8af49753 0x2dcc3d387cd0bde 0x1e1432b87d70d0a))) (q (q (w 0x22a42b2856d0c9e 0x171431d88b510f2 0x22f421088b90b3e 0x22e42cf89ca8bdf) (w 0x28823d3c8bd0842 0x17bc3d3836d1692 0x18644568b7f095a 0x22ac1b583df1166)) (q (w 0x2ea43a688c1116e 0x241c32486ba9397 0x22ac17589cb15eb 0x272e5d488c3116e) (w 0x22b41ba85ef0f4d 0xf7c45c8a750c32 0x22ca2f7c8af1182 0x230c4e585ef15ea)))) (q (q (q (w 0x22ac1b582eb1752 0x1a122f7c74d116e 0x13445bf474d9362 0x102452385569397) (w 0x17ba523c4230112 0x1e043b945ef8c1e 0x2dce09f850e95eb 0xf025a9cb530bdd)) (q (w 0x22f25d4c5130bd6 0x2d345d48bab8c1e 0x22bc53a8619115a 0x22d443c88a9174a) (w 0x2d4c2e2863b1156 0x19bc46184851172 0x26e44db4b4d8bde 0x29d41ba8bab132a))) (q (q (w 0xf444568b7f115e 0x2d344588507076e 0x22e45a988c11156 0x17bc24484850cae) (w 0x26564558ba487a3 0x12dc0748a070d09 0x204c42b83750b3e 0x183c0bd88ad117a)) (q (w 0x22cc4ca88af0c32 0x2d4c460836507a2 0x122424286571172 0x17ac5ab417b8bde) (w 0x167c45885130efe 0x175c45e85070842 0x22d443c88a90c1e 0x22cc30c88ad07a3)))))))) (q (q (q (q (q (q (q (w 0x22e45a988c10992 0x1ad446184ad0c9e 0xbac0bd85ef0906 0x204c15f8b8e8eff) (w 0xf445ad88b309ba 0x186430788ad06ea 0x193c2b286531172 0x1dfc4578483095a)) (q (w 0xbac24186b51186 0x5ec5a988c10bde 0x29d45d48b5e87a3 0x230445a88791152) (w 0x2e3a3bfc8af06ea 0x1d8c5ad84970536 0x167c2c587910f66 0x22cc5b688b9117a))) (q (q (w 0xdd445e863b0efe 0xa6e46088b9115e 0x14dc4598a750f4d 0x171414d88c30d6a) (w 0x193c2b286531182 0x22b445783750c1e 0x154a14dc8b90c32 0x14944598a750842)) (q (w 0xa6c45885070a22 0x162c3c587e90eee 0x22f4457859f06ea 0x183c2eb88ad16fe) (w 0x22e417588ab0c32 0x15945a988c10bde 0x5ee1e8817b0c9e 0xa6e45c8b3f1179)))) (q (q (q (w 0x102a1e8ca550f1d 0xc1c1a345d78112 0x1dfe48386b48bdf 0x2e7a3c7c375080d) (w 0x12820bdc17b0ade 0x11f43ee438b8716 0x5ec30c836508f6 0x344182456f8c1e)) (q (w 0xc123d3c8ab08d2 0x1e9c232853d0282 0x22ac2b7836b0a4e 0x5ec32685d9116e) (w 0x281e0d5858c932b 0xd043c082ab0f26 0x13e452e81010ee6 0x2d8c17e83050252))) (q (q (w 0x29562548773800a 0x22940d482d30559 0xcd417e83130622 0x22dc43d885714ba) (w 0xe4c2ae8a54969b 0x1e9c2328995000a 0x112c28885271162 0x176432685650c32)) (q (w 0x183c45e859f02f6 0x22ac2b7836b1172 0x55c0a04995916e 0x1e9c23282fd060a) (w 0x5ec32685d90ade 0xc144f9883482af 0x22ac43d87730a2e 0x1dce2cf84a9000a))))) (q (q (q (q (w 0x2d324f9c2ad1149 0x141c987730936 0x22c43d3846502ae 0x19342b286190896) (w 0x191c3bf88c30bb2 0x183c45e82eb02f6 0x22dc455856f1172 0x10ec0be823482af)) (q (w 0x12dc2b188130832 0x1eac3b18493095a 0x1e2c3c887e90f66 0x118c45783750536) (w 0x15bc1b5899502ae 0x186445688b90896 0x22dc455817b0aca 0x29720abc60f117a))) (q (q (w 0x1dce50e88a505ae 0x1e4c2c5859d0d2e 0xdd424987650f02 0x2bcc5c284ad115e) (w 0x159432381571182 0x22e40bd844b116e 0x55e3078619115a 0xab415981d10381)) (q (w 0x1c06680d31442 0x22ac43d856f08d2 0x1a7c2fd41c182f6 0x13f409483048adf) (w 0x26dc3e687cf0ede 0x230c3bf86570c96 0x158c46084ad0ade 0xedc1f883ef170e)))) (q (q (q (w 0x22e422582eb0bba 0x22c40ab860f117a 0x5ec0e0845f06d6 0x173a2b7c8b71156) (w 0x5dc45281411632 0x21ec42b8a5d066a 0x102a2fdc1f31156 0x17ec2b7476586da)) (q (w 0x7060bd81c108ca 0x3a40448a570931 0x2d8c3f8881310ae 0x149c2b184190876) (w 0xab401882aa8adf 0x26dc46086910bf7 0x124c3ae87e90f92 0x2874452856f095a))) (q (q (w 0xbe4328865706ea 0x17742858065002e 0x22bc1b583cb0a4e 0x704231846108ce) (w 0xbac45588b710f6 0x22b445c817b0896 0x55c30788bd0c32 0x70604487f082af)) (q (w 0xbae20c84410816 0x15ca2b7c2d70d31 0x31c06f457386ae 0x15c60c9857081bf) (w 0x11a20dfc18d037d 0x161433d446986aa 0x19f62c2867c8cf7 0xe422bac1930ae9)))))) (q (q (q (q (q (w 0x64413a439186a2 0x11b61aa846c84eb 0xf5a0fac18f03e9 0xd5423543d786a6) (w 0x70e0c681c288d7 0x19e21c9c3510725 0x16144ed46798b0a 0x19fe2c2867e8ebb)) (q (w 0x18221edc35307b5 0xd4c1ec46098b06 0xf761a983dc87b3 0x16f23bfc353138d) (w 0x16042df45bd8b02 0x170e2c085c28b7f 0x1812306c5830c19 0x160c30346058b06))) (q (q (w 0x17062c085c08c0f 0x283a3c5c3551565 0x64c57b47918b0a 0x1f361a88b088f4f) (w 0x2be23f4c5851641 0xcec52e487b8912 0xcce1998a1c932b 0xf1a1bfc34906fd)) (q (w 0xd2c1e243c78696 0xf162bc85ae8697 0x9922d7c57d0ccd 0x6140d641898312) (w 0x9961a6845a835b 0x6ba0f3c18703cd 0xd241be4185830a 0xd360c5856a835f)))) (q (q (q (w 0x15b21bec18b0ad1 0x3dc5aa418b8316 0x15a650c89ea88b7 0x2c022b5c2c715bd) (w 0x14e40ba456d8336 0x78e0c381e282eb 0xa333c6c50005 0x1b0400146c58d8e)) (q (w 0xe36180028d83 0x652011c6d50045 0x1c0c0ca46c38e02 0x1b5638281948d8f) (w 0x652380c7070329 0x1c6410241958e12 0x1c0e38f8280840b 0xce2140c7210501))) (q (q (w 0x1ce41ac43398e5a 0x1c163a183a286b3 0xfb21d1c7410745 0x1d6c23c43ed8e96) (w 0x1c0e3ef870288f3 0x1b9a23cc7df08f1 0x1ecc36f46e78f9e 0x1c163d987048dbf)) (q (w 0x1baa1f6c7b307d9 0x1e0437946eb8f02 0x1b8e39a86e28de7 0x1bd2376c7350dd9) (w 0x1cd410246f58e6a 0xa0639a8280840b 0x1c32383c7d70f09 0x1f5c38947098fae))))) (q (q (q (q (w 0x1b063ec86c08e1b 0xd62363c7d90d8d 0x1f1c36a43598fb2 0xe3d480028dab) (w 0x1b5a380c7a90e01 0x1dd43a346d78eea 0x199e3ba86668e27 0x1b6238cc7750e75)) (q (w 0x1cbc38b46d98e5e 0x1b1639786c48e2f 0x5a0c6c18d002d 0x64c00b419b8336) (w 0x63e0c780168327 0x5a0c8c191002d 0x215400b41998332 0x1c8644980168e3f))) (q (q (w 0x5a396c89d002d 0x20cc00b472f9132 0x1ce644f80168e6b 0x5a39dc897002d) (w 0x240d440178fde 0x3e00781a88013 0x6a2009c0130351 0xd3c1a641a9910a)) (q (w 0xdf61a7837c869b 0xd320c5c34f0315 0x15dc1be434d8aee 0x62e2bb818a869f) (w 0x15c21bec9091121 0x15fc2ba457786ae 0x1d062bf87a68aeb 0x21ea3a1c47f0fd1)))) (q (q (q (w 0xd5c0c947478b0a 0x6a648481a88327 0x1c8238fc85f0e3d 0x245439647219216) (w 0x1cbe488872e8e5b 0x1ce239ac83b0e69 0x243c39d47399232 0x5e3fb80168e77)) (q (w 0x4a3a5c45d15a9 0x185c0ab475b8cda 0x17845b68b6682af 0x1dd620c88bb117a) (w 0x22b43c0c3bf0f1d 0x22ac2b88b9e8f0b 0x2e5c3d3c1570f1f 0x22dc1b581570ae2))) (q (q (w 0x1db43a747a99156 0x106421a87848f67 0x1f1e16b88a48f0b 0x1f3e28b81771069) (w 0x55c45585711705 0x3c00481908faf 0x11a406986508fb3 0xe761ce89bc8fbf)) (q (w 0x1fa621c84310c45 0x26f23f7ca8f136d 0x7d22d3c5a50b4e 0x3344fc47f780ca) (w 0x2dac41a4833800e 0x215603281409077 0x1aa41838b7905fe 0x20ec27c876b0fb6))))))) (q (q (q (q (q (q (w 0x14f448388c31066 0x22ac51085630a22 0x112c32b88b1116e 0x1f5c3d387e90c96) (w 0xbfa41dc1570f52 0x5dc002887b8282 0x7441788a650682 0x126c15682b3051a)) (q (w 0x28845b1883309d6 0x340688ac0910b 0x221426884691123 0x1ea41b281571076) (w 0x1e9e3eb87a70c96 0xaac15680310205 0x28845b184eb0d22 0x2d3c32887e90ac6))) (q (q (w 0xd940ab88ab0ae2 0x119c23187a90a4e 0x281424a47a78f4e 0xc5c58847a98d12) (w 0x55c3d3878e8faf 0x1e9e56188c28f1f 0x2c323f4ca0b0819 0x11fc32a483b88fa)) (q (w 0x187445648858ca2 0x225e1c588ac9127 0x226623e848916a1 0x2d3c32984850fb9) (w 0xdac44c84030c22 0x2276455878f116e 0x18bc35287cf1325 0x224a3e7c7ab0fb6)))) (q (q (q (w 0x18da44ec78f113a 0x11ec2b1878f0c22 0x22dc1b58899113a 0x84c30448999156) (w 0x187444c42138d72 0x241427d48998f1e 0x16ac2d489bc913b 0x11040e08408913f)) (q (w 0x145c59441c18832 0x1b36366833e9213 0xbf2485c0cd08d1 0x20d40f0890f862a) (w 0x1db43ce89090b96 0x109404484090e9e 0x2d3c52e817f0fe2 0x22b41df85e110ae))) (q (q (w 0x22f43c788bb0c3a 0x1afc353491582ae 0x1e3a4e3c62f1327 0x298248ac9150c22) (w 0x276e00780130012 0x1fda4f5c44b0ca5 0x1aec17f82fd0c06 0x27e65a786490a76)) (q (w 0x4a427e4a0b82ae 0x245450588c2941f 0x12dc5ae49159132 0x3dc0b588130df6) (w 0x2240de8afd01c2 0x4a409f885714c2 0x5fc3f88a211182 0x112c285861d115a))))) (q (q (q (q (w 0x141c23188af08ce 0x6f45304a0b8a4e 0xb5c137813f0556 0x141c28584671416) (w 0x28662938a2107de 0x1d3c2b2879d0b8d 0xedc2318409174e 0xd9445b8a0b09d6)) (q (w 0x2245b18563084a 0x1fc430e88ad10ae 0x27e446185e102fe 0x184445e88bb1432) (w 0x55c2938995114e 0x1d6c08141578f1e 0x16640de81b70ca2 0x2e1c51682ad0556))) (q (q (w 0x2d8c5a7815705ae 0x26544538a211432 0x55e293878f116e 0x12523adc3170d75) (w 0x3fc530478f8896 0x73c15549f981fa 0x4a422585089417 0x9bc5488afe9433)) (q (w 0x24540ab88b0943b 0x119425541579132 0x24561c784aa9133 0x178431f89ef0d49) (w 0x18aa52ac6590ace 0x28543544a578d7e 0x2ace54087509523 0x2b5604283790815)))) (q (q (q (w 0x22ea56fc7b309ed 0x2dfc457860f0f0a 0x1e1621a88b91156 0x12dc27c8b77136d) (w 0x28543c64af788aa 0x178414d86a515f3 0xdb430c88bb0ace 0x2bdc4578b7f0942)) (q (w 0x5f442b8813025e 0x20d423e84830a22 0x196429288b10a72 0x14dc4618157117e) (w 0x22e445588b706d6 0x2dd4343429b917a 0x1aa43f089a716c6 0x144414d88a714b6))) (q (q (w 0x55c45f86590a72 0x22dc1b585371186 0x22e445e859f1156 0x13e452484948537) (w 0x115425b80e91493 0x22bc3098b7e94b7 0x215c409812f14b6 0x55c45f847d02fa)) (q (w 0x14944588539106a 0x120c460829b0a22 0xa6e45588b706d6 0xa6c57bc995114d) (w 0x1a9448284f68537 0x22ec45685e1077e 0x101a580c6170c3a 0x17841df86a51486)))))) (q (q (q (q (q (w 0x2c2630b88ba9487 0x1284456836d1486 0x2c0422a88af0716 0x109444b88ae8717) (w 0x2c041c587f108aa 0x230c32c8af702fe 0x55c45f88c10a22 0x22c423e8483117a)) (q (w 0x22dc1b585370a4a 0x1be21c5c29b1156 0x3b43d445379522 0xa6c308838a8f53) (w 0xe2e16b8a208537 0x122424187730d31 0xa6c45588b706d6 0x13dc57a87928537))) (q (q (w 0x1dce1df83750b16 0x10323e3c3350f8d 0x1ccc19f48978ea6 0x18ac4e484069487) (w 0x2bde0bb8a5c9523 0x2b22580c12f14b5 0x27fc0b54ac98536 0x3a4044849513ff)) (q (w 0x5fc40987f1096e 0x20d40978a5d16c6 0x2c36456885715ee 0x1f7258cc47f0d71) (w 0x16ac4de47dd8536 0x8c415a83469643 0x230c318868b0c92 0x280c28b8a710f92)))) (q (q (q (w 0x4bc24a8a5b0ec6 0x204c25b885701d2 0x115457b883516c6 0x8d41638a7a969b) (w 0x22e42cf8b4d114e 0x12dc31b84370c3a 0x204c45e8157117e 0x295211ac41916c6)) (q (w 0x5dc41a8b250a2e 0x112c23f8995114e 0x187420888b90942 0x158c11a88af0fba) (w 0x22dc1b58157117e 0x230445e829b1156 0x1ea211acac91176 0x145c3d347a9857e))) (q (q (w 0x1e9e42b812f14b6 0x2972365c6cb0d11 0x204c57b88350f4e 0x132426e8485115e) (w 0x22ac45b836b046a 0x55c45f88c10536 0x1e5e38c8796846b 0x2c023d3ca970c7d)) (q (w 0x5dc41a88570a2e 0x1f765b1881314ba 0x295622a8abf1619 0x1efc3a981c110ad) (w 0x1ad446186590c7e 0xefc2b3844b08fe 0x18cc45d88b916fe 0x22fc455860f0c22))))) (q (q (q (q (w 0x158c55f88ad02ae 0xbae17588568383 0x22ba53dc5671175 0x22dc1b58a550382) (w 0x55c45f829b1156 0x171c55787628383 0xefc1ba85670926 0x1f745924a5588aa)) (q (w 0x12140ab88bf0536 0xdac0e084c9115e 0x230411a88ab116e 0x141c20a84a08383) (w 0x103c283423588ba 0x186430e8774882b 0x192458847758cb2 0x105423f87751186))) (q (q (w 0x158c2218235115e 0xdac0ab88bf0be6 0x8d614d88ab116e 0xdd44db89b9080d) (w 0x105430b88b8882b 0xedc45588ad163e 0x105645684250a0e 0x159c4db8a791645)) (q (w 0x187445c47758cb2 0x270c45d87750fbb 0x230445f8659082a 0x105628383b7117a) (w 0x1fc420a87d71185 0x22bc4ca88a70be6 0x12b4264847b090a 0x22dc1b58157046a)))) (q (q (q (w 0x22c4460829b1156 0x11745bf42358382 0x1d440748a3c882b 0x141c1db840710ae) (w 0x1d8c3a982ea8faf 0xdd43eb844b0926 0x204c20a88af096e 0x158c4568b630832)) (q (w 0x184445c88ab157e 0xdd40448a0085d7 0x1f5e30988ac882b 0x1fc442b80e9082a) (w 0x142440981290be6 0x132423d84dd115e 0x184445c82eb095a 0x22ac45b836b046a))) (q (q (w 0x70445888c10536 0x8d60648a608383 0x26f2175c5e51529 0x18aa26ec5ed0bd6) (w 0x183c22148a78bc2 0x136c14d89958ac6 0x17cc45588b706d6 0x1e9a4dcc6190382)) (q (w 0x1e14457874f08aa 0x159c32b847f1396 0x184431a88b90d2a 0x55c45f85630886) (w 0x22ac45b836b09b6 0x115436947858be6 0x159c32b88af0f9e 0x22e45508af30942))))))))) (q (q (q (q (q (q (q (q (w 0x106430e84110bc2 0x1e1455f8563117a 0x136c14d8157117e 0x70445588b706d6) (w 0x22ec45885f30fe2 0x19cc58544119372 0xdac14d84111186 0x10460e088ab116e)) (q (w 0x110c58f86351739 0x1e1626d8563132a 0x18742078aa10a0d 0x10442b18785157e) (w 0x70426d829b0be6 0x70645588b706d6 0x84e33982130d69 0x162a14dc6570d31))) (q (q (w 0x145c27c441186ea 0x20ca3d3c12f0f0b 0xa3c33d47cf81a6 0x2656540876e9067) (w 0x29724dccb3309ed 0xbc2554a0182de 0x1ad441986ba947b 0x276e45b89da9067)) (q (w 0x29e62a0854306d5 0x20ce4198483160d 0x16ac31881c90d0d 0x2afe2f086a49543) (w 0x12a425080cd08d9 0x19bc22f864e9593 0x2c0633886508cdf 0x101c028801b0d89)))) (q (q (q (w 0x30413287590816 0x5ea00dc493092e 0x22dc455836b08c2 0x101c02883c68183) (w 0x10842ac40518816 0xf1e07f891484cb 0x1282230c6c90f31 0x2d2c3544759870a)) (q (w 0x245632c8abe8f33 0x2afe09f83d50a15 0x2c1e09f83d50a19 0x1552585c3170601) (w 0x1d745c54b0d9722 0x4ec17f4b258cfe 0xe3e1c784a89667 0x2d36338826b0ca1))) (q (q (w 0x7cc5a8c1390601 0x142c068846a96a7 0x2d6e1ba849296ab 0x1aa2448c0d31121) (w 0xdd424b4b5f860e 0xc4c0f6830096cf 0x106c2f5862a96d7 0x2dd61ec850a96db)) (q (w 0x2c7c235800d01a2 0x2e0e13782aa96ef 0x155a5c5ca4d0811 0x14bc1b54b8f8a3e) (w 0x195c34b452f8a66 0x1443a289348a67 0x24d61c384a88e8b 0x18ba3cbc7970789))))) (q (q (q (q (w 0xd1a5c8c4091392 0x12b434c4b9785ae 0x11640778498973b 0x1354265836a81df) (w 0xe3e07f838e973f 0x137e27284df06d5 0x265a5d2c4890f71 0x1a624cbc48307ee)) (q (w 0x2d542834ba98cfa 0x74415281be96ab 0x6fe254859b0062 0x2eae33a82d10d2d) (w 0x2eb62fc831f0d75 0x2ebe33a831b0d71 0xbf418080cf04e9 0x2ece30b85729763))) (q (q (w 0x2ed61b183af0f71 0x2ede361870d03cd 0xaca5dcc5730bb9 0x2bbc3154bbb84da) (w 0xa3c33e4aef8d4a 0x2efe16d869a977b 0xd940e04bc18b6a 0xfc45c341c186c6)) (q (w 0x67c33e4bc387de 0x1b3a5e3c5bf178b 0x1cda367c7e50832 0x9b4530404b8096) (w 0x6dc13389da9793 0x7b44fc82b1055a 0x27d427d4bcb83e6 0x11545ad4bcd8aaa)))) (q (q (q (w 0x2f3e3b584f696b7 0x2f4613781ed05f9 0x2d5a233c4670ca9 0x141a5abc4210bc2) (w 0xdaa5e9c3fd07e6 0x9bc17f4bd587ee 0x22f4210805097af 0x62c3c3860f0e26)) (q (w 0x1d8c3a989bf0b16 0x185c45c83750926 0x5ec060844b07be 0x146458863b0b8a) (w 0x151a060c421114d 0x19a45d186b70642 0x229e2ff86b68e27 0x17723efc7df0c9d))) (q (q (w 0xc4c1a34ba38a06 0x2f6e1378b8c97b3 0x2d525eec1d90b7d 0x1b1c38d4bdf8792) (w 0xd8c3398af297c3 0x16e42d88a6497c7 0x2f9e2fc86b697cb 0x270e244847f1385)) (q (w 0x18ba109c21306d5 0xe045644be98a96 0x26c42aa4beb86c6 0x2fb622584aa9363) (w 0x151a39fc3590e7d 0x8f43644bef86c6 0xc5c17e42398472 0x1c643e285ae97e3)))))) (q (q (q (q (q (w 0x1f161f88ad88b5f 0x11d613f84750b5d 0x16be23280fd0949 0x11d635584750d49) (w 0x2d7a5f9c2a30951 0x9744ed4b5f8cae 0x2fde32b865297eb 0x194a5fcc2730609)) (q (w 0x11b25afc2ff16be 0x1d342ac4bfb88f6 0x2ff621585a90e9b 0x18225ffcb610f81) (w 0x152c3184c0186ca 0x301621789d31807 0x124a603c4550929 0x276417f4c0988aa))) (q (q (w 0x30362938bde9817 0x1344607c52716a9 0xe042504c1195ca 0x98c155438188c6) (w 0xefc56f87809827 0x305633886b895bf 0x11aa5fac25717e9 0x10c45724c1781a6)) (q (w 0x3066173869a8863 0xd1a60dc20f0d6d 0x29c1214c1d8462 0xdc438d840b0e0a) (w 0x197c33084dd0d8e 0x7fc43c88a9116a 0x1c16538862b0c62 0x126c59881290b9d)))) (q (q (q (w 0xf040bd88af0896 0x144c3548705117e 0xcec43c88a9116a 0x28543bb8a450762) (w 0x30445d8b6d0ef2 0x12b42ac877d14e2 0x22ba1e0c4210b3a 0x22fc0bd805108c6)) (q (w 0x20d428f86a90e0a 0x7141e088b1062a 0xd1c45c85bf060e 0x18c445d82310c2e) (w 0x29145388a150182 0x15643bb877d0ef2 0x12b419d88bd0842 0x14634983b10b3a))) (q (q (w 0x20d40bdc51f16e1 0x17841a38307062a 0x18642df88bb03b2 0x22b21e0c8bd0c3a) (w 0x22cc46183c100a2 0x14634983b1095a 0xf065ec831113b5 0x2c222e7cb4f117d)) (q (w 0x1de450a86ab0bc2 0xc5441a851f0aaa 0x7640ee8347060e 0x230c45e85bd0b86) (w 0x1441d884ad1166 0x185c1db8bb880a3 0x224103840903bb 0x5cc3f8826110ae))))) (q (q (q (q (w 0x114406c84788b7b 0x19f432b827709ba 0x136426588130d2e 0x22a445a8b5b115e) (w 0x22fc25688c310f2 0xccc24d89f288a3 0x1a5c33e85070512 0x22ac5cf84cb0796)) (q (w 0x113c3a24333916e 0xccc45783750926 0x168c2d084511162 0x22a445a86171172) (w 0x178445d85eb095a 0x230c28f88bf1186 0x121433e43338842 0x67c23cc69708a3))) (q (q (w 0x1de419988350b7a 0x18c43bb8a03148a 0x18bc2f088bb0bbe 0x12b42ac877d14e2) (w 0x230c21083470462 0x2d3c5164333917a 0xcd415588a48997 0x73c2dec857169e)) (q (w 0x132e33684cb13b6 0xd1c45683330d2e 0x9840d184788667 0x1a922e1c34702e6) (w 0x186445d85e10a66 0x147c2aa8779142a 0x230c45e85c3106a 0x186445d4693895a)))) (q (q (q (w 0x1df4538862f0bc2 0x96c3f8842f13a6 0x12b446188bd0d26 0x274a349c3470462) (w 0x276a382c42f17d2 0x1c143f8825b04aa 0x19b430c88bb0bc2 0x230c45e86930d2e)) (q (w 0x1a4e1a38231095a 0x7cc45289f90559 0x5e42738857066a 0x1a5c4ed82610512) (w 0xfc42b985dd040e 0x170c2a7861706c2 0x120c5e28483068e 0x178445d86970996))) (q (q (w 0x1df4538862f0bbe 0x22b419984210ab2 0x22f41a382310d26 0x14425688b31186) (w 0x285429986a88667 0x14ce33e86968997 0x147c2aa84cb0ef1 0xc1c4618315106a)) (q (w 0x147c3cc44cb895a 0xc1c18a88350a9f 0x22cc26583328b87 0x1562028c38b00a2) (w 0x22e4210859f1806 0x12b430c8617115a 0x132e18689bc8667 0x109c21585ab0cc6))))))) (q (q (q (q (q (q (w 0x18bc31686a50d56 0x1df43bc8a71142a 0x276c28f82770aaa 0x96c0b98255106a) (w 0x22a445a87050fe2 0x22ea213c23110f2 0x8c421385e10666 0x230425688b3068e)) (q (w 0x1e240c5858a8d27 0x72426e86c906e2 0x189c45688b90d16 0x22d419986190c2e) (w 0x17b425688791152 0x1aac199c5e11176 0x1dec4cd8a15134e 0x147c2aa87770ef2))) (q (q (w 0x20d432c86650cc6 0x1a4c18383150b86 0x1a4e46084ad1166 0x1ca428c830f0d51) (w 0x2a84161870109ba 0x29c450a89a70d12 0x274c3be87790ef6 0x5bc3f88813085e)) (q (w 0x22a445a814302e6 0x2ff42f6833b10f2 0xa5c0c445198cb2 0xd3c31f864108a6) (w 0x1b2436187890e3a 0xc2c2d5818989ba 0x1aa434289b70d12 0x1dec5428a15134e)))) (q (q (q (w 0x147c2aa87770ef2 0x19645fe8519106a 0x178443c88a9116a 0x73c13042978bda) (w 0x6ac2b2858c869f 0x114e5a785bd0ca2 0x224a28cc6931179 0x1df4538862f0842)) (q (w 0x1a4e4f188b90bc2 0x22ec1a681e10b91 0x2d3c30b870705fa 0x7dc45f83330d86) (w 0x16ac32c86650cc6 0xb4c345868913b6 0x266c53b89a7059a 0x1ddc3bd88a51172))) (q (q (w 0x10bc4e98335165a 0x22d40b987f110ae 0xd0415a84ad10f2 0x79a199c1231026) (w 0x2c8c1dec5c9077a 0x1c1c386873d069a 0x22ec18686c30d92 0x22e426e86170d56)) (q (w 0x16a432c86650cc6 0x1a2c344859f0b56 0x1dec53b8a15134e 0x147c2aa87770ef2) (w 0x22a445a8333106a 0xcce15a84ad10f2 0x1c1e35586270d15 0x1cf4187851d0d55))))) (q (q (q (q (w 0x1c0436484dd0e52 0x16a4332866303ee 0x1a2c34489db0b56 0x28544d382cd05a6) (w 0xcd43bc877b114a 0x5cc3f8885713a6 0x21e445488b50286 0x1462380c2b50676)) (q (w 0x22f402888c10666 0x1372028c8b31186 0x1e2199c6650cc6 0x16a40c4407987ea) (w 0x26dc186830b0b56 0x245435286890d0a 0x1ddc54286590d52 0x1dec4d38779142a))) (q (q (w 0x196414b86a48313 0x16ac164868a8a33 0x185c1de88ba8e3b 0xef6121807107da) (w 0xfb621585a90c61 0x1084215cb951175 0x1ca631686310bc2 0x1df4538869b0b3a)) (q (w 0x8d23a2c2310aaa 0xbfc156803103e6 0x2d3c2de88bb05fa 0x146421388bf0bc2) (w 0xcd445287451182 0x15543bc8a1510ae 0x22cc02888bd068e 0x114c45c42359186)))) (q (q (q (w 0xccc2de85a9036e 0xcd41e088a5038a 0x21e445488b510ae 0x230428c88bf0cae) (w 0x170c35586570d32 0x285411a83070686 0x15543bb87791336 0x230c4598051117a)) (q (w 0x1df45388728846b 0x3fc30e8a6488a7 0x99c45782ad0556 0x95440989db096a) (w 0x10bc45687f102f2 0x76422985570842 0xcd4452869b0b3a 0x1aa2229c23110ae))) (q (q (w 0x16ac34184dd0616 0x29c450a86310c5e 0x10bc2ab877d0ef2 0x5bc0bc88350fe2) (w 0x12e425f84c31026 0xd1c11884531182 0x114e43c88a9116a 0x190214dc29b0d51)) (q (w 0x22fc131861914f6 0x22e40ea85bd0556 0x2c545e0869b0cae 0x215c19a83c1114a) (w 0x27c42ab8421115a 0xa6c3ed87e5150a 0x14662298343060e 0x285435483330d55)))))) (q (q (q (q (q (w 0xf042ab81c50ef2 0x204c0bc87f1085e 0x146446084bf0986 0x8d422983070686) (w 0x22f443c88a9116a 0x8d646188b300a2 0x23042618297084d 0x22fc13081d90d36)) (q (w 0xbfc1808b4f040e 0xc5440983470276 0x22c441a817302de 0x22f411a85130a3e) (w 0x14602888b31186 0x22e430b86931175 0x1dec4d3868b0b3e 0x28544d38706846b))) (q (q (w 0xa5e3bc877b046a 0x1c6c386834d0779 0x1b0c45c87890e7a 0x18a433186c90d8e) (w 0x72c313859f0b52 0x624185868b0d12 0x20d453b89a703fa 0x1ddc3be877b046a)) (q (w 0x22d42aa82970e02 0x230c45e88791152 0x288211ac2b50676 0x8d4460429785aa) (w 0x8d645980510716 0xd3642b87c71181 0x8d428f88350e02 0x230c4598051117a)))) (q (q (q (w 0x8d4261834c846b 0x22cc02882971026 0xc4066818c80a3 0xd360f78300846b) (w 0xc121c5c2c711bd 0x167c53943bd83e2 0x1d9425443c18efa 0x1940c74427948a)) (q (w 0x14662f5862e88a7 0x16f629e853906d5 0x2354009800f10fd 0x189e09d83008b87) (w 0x170a314c5151661 0x11ec32745c38012 0x7c41804693890a 0x302422a8a4a8e03))) (q (q (w 0x1c36607836a8e0f 0x2a2a38dc47b1215 0x1fa45ad47299406 0x9ac17e474586ea) (w 0x17343d084fa8ecb 0x13a41b184ec8f13 0x29143c0801a89d3 0x23542e1401b9406)) (q (w 0x21fc4ec846689db 0x33c17e44679192 0x10943f945c38602 0x76c023479991b6) (w 0xac20b4047824a 0x1422092c38d15c2 0x2e9434a47a18e62 0x1ee45e38af28f8f))))) (q (q (q (q (w 0x224e543862a8fd3 0x1902485c7bb0c7d 0x2a6431f49f38f76 0x2b6c5714a21936e) (w 0x834142832a9497 0x29ee153830494e7 0x642545cbfb0951 0x11f45ea4a998196)) (q (w 0xe4a550c50f0a16 0x12ac2528ae1874e 0x2c264d3868695c7 0x19525b8c4630ca9) (w 0x2e56231864f0512 0x12ac35c83870e61 0x1914320844b0cae 0x8ec0ca4ba58ace))) (q (q (w 0x2f160dd82b09773 0xc04182831104e9 0x2f561c2836a978f 0x156e567854b0ab5) (w 0x1ae435b83fd0a8d 0x2fee32882f517d3 0x167432b89930c59 0x25b24c9c69b0d32)) (q (w 0x1cfc0d74bfd94d6 0x2ed43f441af8692 0x303e12b8bd8976b 0x307e1d883a90951) (w 0x2c54145834105d9 0x1ac45de4c218d32 0x173453f86449847 0x12940178ae094ff)))) (q (q (q (w 0x13bc2524ae18956 0x309e334864e984b 0x2dcc235847d0a15 0x30ae288850a9853) (w 0x1a9a616c20f0c11 0x2c643d04a8f951e 0x1e8655d83630a5a 0x1a6258cc5e10d4d)) (q (w 0x10c621984310912 0x2a56036806f1529 0x30be09880d5029d 0x2cd2618c5670c81) (w 0xbcc2ee4c338cd2 0x1ad435b83f1186b 0x13fc61a4c378bee 0x2aa227fc6b50d6e))) (q (q (w 0xbd42854aa98d66 0x17442e98aa90d72 0xd545cf87df09fe 0x19a4328864f186e) (w 0x134c1764aa98d26 0x13fc18b87df0e26 0x6842c18bfd0d6e 0x1a043498aa9034e)) (q (w 0x19a4328864f186e 0x17e418f86b685db 0x1a5414185810fb2 0x34c1768699162a) (w 0x19a4328864f06aa 0x22c04687ec85db 0x218404387f8811b 0x13640c14087811a)))))))) (q (q (q (q (q (q (q (w 0x134e1ba840a811b 0x231227fc4250c61 0x1ec23efc9ad1476 0xf2c56947b18842) (w 0x28ee0f685dc935b 0x2dea554c33510e1 0x21b4430886706ea 0x2d3a569c86310e2)) (q (w 0x5642a64b4f9446 0x186c5a74b7b8ac6 0x10842044b4f8ca2 0x102c10f858e986b) (w 0x30de1ba8a451336 0x135a2e7c3370b9d 0x1c5261cc3370662 0x1c5261dc1e70cce))) (q (q (w 0x1340f380730dae 0x3c004872c809b 0x283c17f46d792d6 0x1c5658d826f0896) (w 0x177c507c5110eb5 0x92c1228008987b 0x92c12287d8987f 0xcd40be88d09883)) (q (w 0x187c0e14c4385aa 0x1ecc2044c45845e 0x21ac00747b389f6 0x31264358008988f) (w 0x311e6248c470e3d 0x4a624c4ed066a 0x13b419a8c4910d6 0x31262598b3089db)))) (q (q (q (w 0x118c22f8bfb10ed 0x29c425280c10e86 0x155c259877d10c6 0x167c4338421154a) (w 0x180c58f40c190ea 0x21dc35c86bb0e86 0x144428a851f10ca 0x21b443882750182)) (q (w 0x170c17e886f10c2 0x188430f86150e82 0x20c43f683010c36 0x3060f4885f10ce) (w 0x180c22fc621163d 0x1ae435d8bad0e86 0x145428f88cf11c2 0x7a417e88c90a22))) (q (q (w 0x2844213877697f7 0x108446f8aa50aae 0x235c46d808917f6 0x188430f86151196) (w 0x310c41b87f3066a 0x5bc09180c1066a 0x13b4189811d02f2 0xba416f82d5056a)) (q (w 0xa5a060c17d05ca 0x30606082d51446 0x144428b86bb11c1 0x27541988a288247) (w 0x140423e846c852f 0xb964e4840885bf 0x10941df8427959e 0x21ac0098c4693ab))))) (q (q (q (q (w 0x1adc244867a9453 0x2b12621c6bb17f7 0x1a1a44ec3bf113a 0x221c0f28c479536) (w 0x21d4131826f10e6 0x2a3e54786869897 0x195c0f2865110e5 0x312c17e8307151e)) (q (w 0x167c43788770bc2 0x10943f64c4d90ea 0x1c7c1ba809313be 0x8bc570805f10c6) (w 0x1ae42ef820f05be 0x313e43688610d6e 0x313c628c657188d 0xa8c1508873110e))) (q (q (w 0x170c180826304de 0x167c626831f05fa 0x18543a0886d10e2 0x7a430d86210c3e) (w 0xad442f88751452 0xb6416e82cf14ba 0x23a2627c0c1052e 0xdd413182b301f6)) (q (w 0x16342c586410356 0x244414c538ace 0xbfc0f481ef01a2 0x23e458d826f05fa) (w 0x1d0426b88f518a6 0x239447882190c36 0x3156009888298a7 0x23c40f481ef0012)))) (q (q (q (w 0x266c5428c5298af 0x314e2cf86870f92 0x314c62cc61f11e5 0xb7447d82b518a7) (w 0xa5c52e82cf05b2 0x316e0608c4f0662 0x277a62ec61f14b9 0x1fd4474842506ea)) (q (w 0x159c049802f13ae 0x23d444185df0c06 0x30e430d805f0d6e 0x23cc2cf8c1b045e) (w 0x23e462d865718ba 0xc0413782a10fb2 0x239447882fd0b86 0xb6462b82dd11f6))) (q (q (w 0xcc452e8297059e 0x315261cc0c1189e 0x31564788009001e 0x30e462dc61511ed) (w 0xcc462a8a5d063e 0xa5c16782d9189e 0x314c47b4c398182 0x9bc47c86590c2a)) (q (w 0xb7447d82b505fa 0xb3c16c8a5d18ae 0x30461c88fd052e 0x2a3a167cc4f0662) (w 0x1d72629c5e10b3e 0x23d262fc651110a 0x2cd447c4c618c36 0x23dc62986570cb2)))))) (q (q (q (q (q (w 0x18543a088f511e6 0xb3c183861b0c3e 0x239447d8c3911fa 0xa5c16e8c4f0662) (w 0x30606082b514ba 0x13ea167c5131139 0x1a2216ec641132a 0xc2c4de49b19362)) (q (w 0x23cc1ba88e89873 0x318e14582fc989f 0xc7c2fc8bfb1759 0x2fee4cd858c975b) (w 0x2ec2624c4551891 0x2ae433d4c65863e 0xff430a86089573 0x279435c86b703ea))) (q (q (w 0x318e1418c6293cb 0x8ba633c6211195 0x19e2634c1d703a2 0x10bc4954ab99572) (w 0x14544284c6b8846 0x2df43184c6d8a26 0xf1e1e38ae096fb 0x1942637c2370e09)) (q (w 0x307c2e04c718e82 0x31d62178b2c98e7 0x12a401b84d5008d 0x31de30f8ae2808f) (w 0x2b3c5dcc7191771 0x102238ec71d0b52 0x2b6c1ec4c79877e 0x2a1453f4c7b8a1e)))) (q (q (q (w 0x1ef43224a7f94ee 0x14241db844b0b9a 0x1ddc2ab85110a16 0x2a423dec56714fe) (w 0x225c3b84a7f8bc2 0x2a460dc82b2912f 0x31f617082e70011 0x309263fc27505fd)) (q (w 0x30961b0836508da 0x15da63fca8d18fd 0xbf462f81bd0bb2 0x254a640c26f15fa) (w 0x31b663688410a3e 0x320e40686591011 0x26c2642c659129d 0x2ba2643c4c30cb2))) (q (q (w 0x190a574c44b095a 0x15da644c76f1502 0x32363078c8b8c22 0x323e28b84551491) (w 0x2832648c6690d6d 0x22e1ba84250116 0x235a3b0c761180d 0x29141d14a0d8ace)) (q (w 0x107c01e85a50816 0x102c1cc86308747 0x1b743708a450f6a 0x107e212803d016a) (w 0x186432a861d0ae1 0x16961fe86088ae3 0x1b7635c86b703e2 0x1c7a649c28d18c6))))) (q (q (q (q (w 0x27aa64ac87f066a 0x10943cd49eb8cae 0xd8c2a6479b877e 0x31b44214c9786c2) (w 0x219c19a88d09087 0x2aa655488da98db 0x21cc26181e51361 0x169435c4c9990ea)) (q (w 0x92c27645a58d6e 0x327626187049937 0x327e2528b6f0201 0x328604980910e3d) (w 0x6cc651c093045d 0x1e7459141b3849a 0x10ec21f836a994b 0x93c1248a288877))) (q (q (w 0x1a641d8844c8493 0xd8c22b424f8d2e 0x10fe127867d090a 0x72413d83e70739) (w 0x1a9c352862b03fa 0x131426e41c98c5a 0x21b213dc2c90586 0x266c30b839d8b1a)) (q (w 0x219428986a90fb6 0x21bc31d84630316 0x144c55f88648317 0x2a143ed86a90a22) (w 0x21bc0c588730c86 0x5bc06f418b8896 0x1c7c01381270902 0xac406981ab0316)))) (q (q (q (w 0x218c26380fb055a 0x1c643c3880f095a 0x21a442e83590ed2 0x11141b08446804f) (w 0x2cac03282fe81bf 0x18b20c5c289051e 0xc8431343598b3e 0x111e18b8346888b)) (q (w 0x115e31c86110b81 0x131e33a831b0d6d 0x1a6417082d1052d 0x154427885470906) (w 0x1fdc54645c18286 0x189e30a869718c6 0x20c42e0890710cd 0x16dc3988a7910ca))) (q (q (w 0x19d4435885f0c4e 0x131c2f88baf07fa 0xb9c16d8296898f 0x111a2f8c69b0b83) (w 0x2bec2b1462785ce 0x16e42e086968ed3 0x1e1e30a8a5c8b83 0x9742234ca78676)) (q (w 0x17043488ca710b6 0x329e25088628b83 0x28a42dc85c10be1 0x28fc51244c7898e) (w 0x21922e0c2670506 0x221c43645f1877e 0x32a650a875e947f 0x1c1a655c4db0d35))))))) (q (q (q (q (q (q (w 0x2ef42568289134a 0x1a7c655869b0cfa 0x2184436887306ea 0x32ae57d87e8934b) (w 0xd94307861b0c6d 0x26941d7868d1956 0x21bc34f886b10be 0x21b4439845515be)) (q (w 0x218c20c851710c2 0x32ac23f868f1396 0xebc42f886b0d1a 0x178443786190d3e) (w 0x195c20c85171736 0x30ea31bc8710b3a 0x116413c830d03c6 0x1904353837b00aa))) (q (q (w 0x218c2e385c90c7e 0x128453b8a85142a 0x18ac1b687ab0f5a 0x21bc44385e113be) (w 0x214c31b88651386 0x195c20c886910ba 0x71423f868d0b3a 0x10d443883af0b7e)) (q (w 0x19ac439867310ee 0x21b4435885f0866 0x9e609d850883c7 0x171c31f84f31735) (w 0x21cc43788870bc2 0x2a1413c88650c32 0x90431887ab14ee 0x78c418817710b6)))) (q (q (q (w 0x19cc335847f10ee 0x10cc21888710fda 0x21ac42f8435086e 0x1a3c2ce86570832) (w 0x5d441841e390da 0x19cc43b84db0c6e 0x162a0bac1e30cd6 0x21bc443878107a2)) (q (w 0x242c2c5437b86ea 0x5d631a817487a3 0x10ec043861b10ad 0x21ac42f840b02ea) (w 0x5d60f188610832 0x38414e82af10b1 0x1154321849904c6 0x1c1c9429d8356))) (q (q (w 0x272c23f846d1592 0x2b4414e858e855f 0x1d3c3a88a9713fa 0xa740ba837a853b) (w 0x21cc157886306ea 0x13c432b841910be 0x1a341d7868f0b3a 0x5d60f1886110da)) (q (w 0x20c20f1c9070425 0x1ea2109c3090276 0x144435d429d896e 0xdee1378a24855f) (w 0x2892218c5b306d5 0x9bc5ef44378c3e 0xab45c38ae509b6 0xaf4164885910ea))))) (q (q (q (q (w 0x44c08c80e1056a 0x8fc31687b70dda 0xc3418586c90076 0x214c435885f0292) (w 0x5f44078563095a 0x10b439e851710ca 0x21740bb88310a42 0x1094430886907ce)) (q (w 0x144420c817f0fda 0x8dc310885687cf 0x1a9c3f18a710c5a 0x1fb4212886107ce) (w 0xf408c43e782fe 0xd1c36482b50e7a 0x26f221dc231047e 0x2dc01e84598076))) (q (q (w 0x52c186830b0876 0x1fb429185210292 0x5f40bf8831101e 0x21a442e885302ee) (w 0x7341f344f3860e 0x1b8c37680b70232 0x52c0a486a30d42 0x73431643e78076)) (q (w 0x18d630e886c8b1f 0x1094430862d0b46 0x46437486df016e 0xec1f387b70b1e) (w 0x52c0a486a310e2 0x10b401e89cc816f 0x203c05b86c90e7a 0x52c186830b02fa)))) (q (q (q (w 0x217442985230a42 0x1a8c256887110d2 0x12cc34d8874816f 0x5e43f643e7895a) (w 0x18de16b8bd88b1f 0x19ae309861d0b7d 0x2052374ca751165 0x16323d4c8df096e)) (q (w 0xb5c34d485f835a 0x12cc25b88209217 0x20b425a895e9043 0x130c40e48219042) (w 0xd9422149a59266 0x1ee42b189c386c6 0x269449f49cd8f8e 0x28dc48049a59042))) (q (q (w 0x12841d4836a946f 0x158c3a585010a4e 0x6c4125822e8e97 0x2b7e443858c94eb) (w 0x1a9a5efc0fd0e3d 0x187c4364cab93de 0x12841d48b7e995b 0x2be657c858c995f)) (q (w 0xac2658c78d0b19 0xca41a34cb3845a 0x10bc5be4cb5848a 0x22744384b7d8fda) (w 0x186c30a886110de 0x10bc5c74cb78c42 0x5e40b787ed1062 0x32e607d8862971f)))))) (q (q (q (q (w 0x32ee12e82571451 0x10d621a8441010d 0x110617382e11451 0x11546038bff0c89) (w 0x167c26e8a8e997b 0x330619a886e997f 0x2a62593c375164d 0x330e17f830103de)) (q (w 0x331628885091085 0x15e41a4836f0f2d 0x1e5e0f88b2a8693 0x1d022bac3570ae9) (w 0xd5411a474186ae 0x1c6e24d871a846b 0xb7a611c4891845 0x17403c42df81a2))) (q (q (w 0x11362c0844c80f3 0x1f623e2c3530f89 0x7ec02647d98026 0x7ee07f8a90809b) (w 0x275a548c1a31759 0x27ec58f49d78016 0x2e9e5318ba6975b 0x2a825f1c36917c5)) (q (w 0x61c61d4aa19576 0xda61b487a09877 0xf1a127ca6b049d 0x186c22f43c78056) (w 0xd261ba834888bf 0xcca26ec57b09b9 0x15e42d343338af6 0xe8e1b883a28af7)))) (w 0x2d3c9fb16ed 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,4605259070036403376382635194481843891018940450),(17,125730867955240634914242567),(19,86810058371826722112754672036536264590514567022731442492700606488),(35,5050852365374812762992500056113287),(37,16617053857906804222867419894030376966),(38,342298863333408781),(40,9298240000218438680622),(60,111611974123661),(67,113259361722383),(69,279805581965369832402776670225),(70,9187487474335329288348),(91,326708461183243142313704913591571707043857),(96,1515673),(98,121508115734677),(111,1080987069898670224),(119,12618090908207934595091),(145,71333560152741101678542877),(146,7933045821979957477511),(171,1094498417932353582),(173,4340945744509329376183600873127950),(186,5050926655077125077272603241701406),(189,4612172460519363936285),(194,10847144907794660253702),(196,480499473734255572127530993747382554083357),(197,16443154571),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(214,10846928735012546469894),(215,247614002861602096447494873094),(217,788223404620783751),(223,574474002033400409435051335854),(224,123709353738286),(225,1035927981128999046),(228,34714767393885933500583382057903757640672481845282),(238,1090000867967713355),(241,5132066196407620016684224682197186),(242,1135043453391888414),(243,1342097980676988938),(250,1053937981860438154),(253,968374537145409671),(258,130870204740245898366631948),(265,8080372030950865346590),(281,13577348635934796931113),(282,116009685147786),(284,123616834470152191827386402),(292,1085466478122491934),(295,9187577558973266985127),(306,1585329197751664719),(314,1089971177462849682),(316,120960977617053),(317,170161290326087664951897333753144326504473),(320,130870499888155476302905364),(331,1573046),(333,114857140314817161924935740),(334,4464634531228745654297),(343,139104060145757),(348,1116976274834137143),(349,14020088512500852293692),(359,309519165923789312969746645018),(366,287236849347498364010905354266),(367,133055739748507),(370,1661872248267030542),(373,153825742750172190511994113535416440274950),(374,9335174031210683580598),(409,2535600817311215543840439949131810),(412,1783460640435060766),(420,297137346941367964621597106216),(421,12175256455500821782538),(422,103365838323851),(423,8855234388183685062800),(428,13577348635934797389872),(436,1139531116543705242),(445,16308920494),(446,125903880405126),(447,12027736550504451858438),(448,8966104026902922125513),(453,9150404751430072582169),(455,1040450275608289415),(456,963883583378350214),(457,1035941177416278150),(458,1035945575462789254),(462,13208904641871515795486),(465,299612622593899884704132374542),(478,129204563075226),(480,13023946313723175108656),(482,13282196222757367775272),(483,7933045820878834753671),(488,35063091988392191936053318),(491,981897982156300426),(492,1053955576194228362),(493,1053962173263995018),(494,1053962173398212746),(499,8560117965864955469854),(502,13577348635934058946608),(520,13208337187768711700559),(522,255042247670909128711262617617),(527,34155069318466083049578510),(531,309519165923712745178675937294),(533,95664625795118),(536,75264229494205887253414082),(537,8412728724089973891266),(538,1085491219280551951),(539,1892534),(541,14061891114512337950584915026486743304050870191740474152353809),(543,5111783787408652626005323712725159),(544,1121502422503882782),(546,139102919147677),(547,139101174431920),(550,1080992019110232231),(552,1135041812513890484),(553,873792346357121158),(555,74962293209714411527602344),(556,136126905203972540194394063128540955680777),(557,100616656593031),(559,8117553796213009563823),(560,13318999609771288756258),(563,73450582456298422295117878),(564,981902380739747986),(565,1089988771796639890),(566,1089990970819895442),(570,517249969341432039186687935647780430217282),(572,76171514204269013099806900),(581,927821796849270862),(599,130307229155533),(600,71637267540893067799756994),(611,1139547611097038878),(613,170157800514327138535910292746713447022621),(614,8412692696941886718105),(617,12322888959833724805134),(619,105558351282222),(622,2535581007851665260734022372622370),(623,9187505488733100589209),(628,1117015867454570648),(630,100067639132328),(633,381161449267327809678549537938841824370718),(639,13577312602188029493265),(652,13577366650331427610672),(663,8412710713539151020189),(665,76171514204269012764262580),(667,1292601820317450300),(676,1135030266232520860),(677,3023201),(679,4612208489316382900253),(685,309519165923789313520106602544),(692,869296444452053116),(693,7084297404314104045593),(694,69520355895311878990446726),(695,1121530462130938039),(696,1094490172065071282),(697,16242229475),(698,16242262243),(699,15705358563),(701,2454431560583041301546289728946210),(711,106113139982352),(722,9335151511563211866284),(723,599233709292125307270466224332),(727,1094493471136735379),(734,8412728729037172129949),(735,1080992019110232232),(736,1085473625686319283),(737,12617859219),(743,98417968562207),(747,12322785372643577290769),(759,106115221553213),(760,981843547941068830),(761,15100919953),(765,101167352135815),(770,1135039063399416012),(771,1135039063399415980),(772,1080994218401956012),(773,1135037413930401964),(774,1135039063399170220),(787,1139547607875846313),(788,3579078226249758515226),(794,13892370462),(795,1121502422369697965),(804,16980091054),(819,14942159955973048975366),(821,128106997809320),(823,1139544311555875029),(828,1135043461982863540),(829,1117027414004367540),(830,1135041812513849524),(831,1135043461982617780),(841,133605831155925),(862,14351864145614343323654),(863,3121521),(864,14499438098204019736582),(865,14315123789751604543522),(866,15089733908562725388294),(867,14499591230488700059682),(868,15089887040847405711394),(869,37783396497491139636985912),(870,1661864000654606384),(871,209470991638620),(872,3547423),(873,1860050425496748114),(874,14647165183078376472610),(875,8929034874177625145458),(876,3350797),(878,76473561182700541968744619),(879,3481873),(880,3514641),(881,3547409),(883,3449113),(884,9150593984535890436142),(885,3514649),(886,3547417),(889,3514653),(890,3547421),(891,3023135),(895,3023121),(896,129205234163866),(897,126034796609696959604080660),(898,4169450602750334599185),(899,34760011924706101771681818),(900,3186983),(901,1860035030454681622),(902,4908907692751776367114646720151746),(905,626472924476854022259917619404),(906,104581049532202128614580298),(907,3350827),(908,14942313105852063088706),(909,119861331779735),(910,154695908942040670056164735454049429049322831961492369447328096273),(911,80273610948638),(912,1035908187906162790),(913,3547447),(916,1544801199621603384),(918,1089951383434608754),(919,1080944184179867760),(920,9335079443522806939842),(921,3547457),(922,702641815480746012),(923,2028448957264014187361744988487686),(924,1116972981198831736),(925,1053922586415644778),(926,15052993570294320398402),(927,12064621030353373036610),(928,1859759),(929,136355885244595),(930,284757342233196325944452268046),(931,136355885326525),(933,38718390323764521716186893381057134747),(934,4464634540575601393744),(937,3481935),(938,3514703),(940,1040450275608510665),(941,139104060408001),(942,1135043461982617785),(944,34760196396652087829258262),(946,133603280724138),(948,72846193360509896266252482),(949,3383643),(950,3416411),(953,2170475350252355925755882562535503),(954,309521584070648513799190675530),(959,1026940026280878283),(960,100949254004974105169363023),(962,12765709898993713258522),(963,1974464),(964,32342381650910975959056410),(965,1103514963975757970),(967,1540347076943732758),(968,1117027414004408500),(971,134705946468527),(972,8855256889683039871030),(973,279807093823638639888784769041),(974,3416427),(979,12765709898993713274909),(980,9150404799260976144438),(984,4169450606599229603919),(985,27808651518889292021841934),(988,76171514204269013838266580),(989,3039591),(990,4442229023492381101045572880973866),(994,1026942225639629000),(995,76171514204269013838307544),(998,977398780709625990),(999,1035943925054292115),(1003,132502828728366),(1004,8412589094907325808808),(1006,113811131252782),(1007,12886393006),(1012,5111783787408652626005325860470984),(1015,14056963983500848717912),(1019,1053937981860438171),(1032,684627416971264024),(1036,972895731106586831),(1040,1117015863091470423),(1044,9150666047626010296409),(1049,9335169527061367455961),(1053,133605831188693),(1057,1135030266030686301),(1066,981878737481195666),(1071,7261830578286269596016752739024902),(1085,8043627190734315208842),(1087,819735405792378934),(1089,864771402066083904),(1090,133605831123122),(1091,1089999759597133854),(1092,963869287847886934),(1094,981864992377716826),(1095,1008886590141939808),(1096,128657021845651),(1097,1670897591410032720),(1099,1562792506373488654),(1100,1094492920239800467),(1102,309519165923766794971609792538),(1103,20106865608529699711243525526577840162),(1105,1135006073687965820),(1107,1139544862318100653),(1151,8265123215508995563547),(1152,963850593868234838),(1154,3121499),(1155,9335079445721964413122),(1156,104576695564619044209549341),(1157,1121523865061171383),(1159,106114818850973),(1162,114852565094406983399596124),(1178,972895730502123655),(1224,1094495120471548102),(1225,616559428347343398083389521968),(1226,3039579),(1227,1026942225639678146),(1228,1612398074985767010),(1229,3383655),(1230,9150621011627119288416),(1231,783720353071489158),(1232,103366039625875),(1233,2941215),(1234,1117015867252736089),(1235,3449209),(1236,3088753),(1237,1697919188905623600),(1238,1058469622188712090),(1239,13577312604388730871887),(1240,4464634536726975152184),(1241,4464580493530641137689),(1242,4464634536726706651192),(1243,13872496542763753201752),(1244,35063091961364546388115530),(1245,36574175471427834488602680),(1246,2028448957264014187371642338213922),(1247,3481959),(1248,69519986937908557633470598),(1249,1080981022584717456),(1250,1094495670428688586),(1251,37783212016548399215509552),(1252,3023183),(1253,616563661100750440629039333570),(1254,41875732786451682386022610691887317136),(1255,828762948495417479),(1256,133603280740522),(1257,1585329197751664657),(1258,309519165923762284772831928334),(1259,8412683683694915035271),(1260,1094481374092542086),(1261,810743601982406702),(1262,3023207),(1263,34156139369264188121284678),(1264,36574175493949131160223792),(1265,309521583996834513706558095408),(1266,9335151508261589835914),(1267,8154325639884241059904),(1268,103914385932352),(1269,133602609111123),(1270,3121505),(1271,3121523),(1272,3514721),(1273,1616856045618741298),(1274,2892123),(1275,1134987379708313724),(1276,7932924206094562181166),(1277,14765744323),(1278,3449175),(1279,1544751716363321358),(1280,11678228633),(1281,3383639),(1282,3088727),(1283,1612380482799722594),(1284,1292580927314640918),(1285,828762948696940713),(1286,8486321992267675230262),(1287,139104060186717),(1288,9150593984536427307062),(1289,2892119),(1290,3416445),(1291,9187573042176412975271),(1292,120960976576539),(1293,9298028306845622304814),(1294,8966171562752638926986),(1295,16980418748),(1296,299616552599090951114170499154),(1297,1490991),(1298,1491118),(1299,1860030631871299598),(1300,98967590600734),(1301,1139547611231617208),(1302,106115221569709),(1303,133606032556210),(1304,139101174382746),(1305,12617924747),(1306,8264911540831501680686),(1307,6752183951195412414550),(1308,14430003350),(1309,1062978719843958957),(1310,968389378673074311),(1311,1089999768119959582),(1312,1139547611231699122),(1313,1950094376806318128),(1314,3383631),(1315,3579082724901046706193),(1316,27808651554922487624187926),(1317,68916852369334729025536154),(1318,2744607),(1319,1292577078822617102),(1320,31435871735624143372337174),(1321,1121523865665331384),(1322,284758853980834210783664201807),(1323,1715933587683737680),(1324,529900599740840194487313678350),(1325,299616249518986732073845473305),(1326,1573038),(1327,13208413754460270542886),(1328,783706608773414958),(1329,16309330130),(1330,1035923583082487942),(1331,103366375415978),(1332,106115154485418),(1333,16711983288),(1334,101167351906451),(1335,101167351931027),(1336,3481969),(1337,9298023808193931911324),(1338,7121267467402373046414),(1339,3383659),(1340,9335079443521531822237),(1341,824252201505603735),(1342,1116994424628682904),(1343,309519165923820832119824400454),(1344,3449203),(1345,1008926723457351824),(1346,3383667),(1347,3039601),(1348,37783212025546802511446066),(1349,73148055835491134084399250),(1350,12416622746),(1351,37783396497499936803749944),(1352,1139547061408850093),(1353,3122240455364105195389349438561857214248787978),(1354,16616688715103144019930474951534026758),(1355,3416435),(1356,873796744135131270),(1357,1697920838911410226),(1358,1860050425496748082),(1359,1630414672786972770),(1360,8412701700842472407194),(1361,14020088509751603503133),(1362,299615645461932318731236999185),(1363,13872496541113814548536),(1364,16107618416),(1365,139102986403957),(1366,120960977617043),(1367,3481963),(1368,76473708765686722736128212),(1369,3039567),(1370,869298094457880745),(1371,693273020434100502167935918095),(1372,9150688575525389566132),(1373,14698438810),(1374,2028463814962558657141726528421898),(1375,129207382007947),(1376,1053940181017772170),(1377,139104597278913),(1378,14020088508102268911676),(1379,11946639403),(1380,8929206035155875692742),(1381,9150449786876590481433),(1382,1094495120404332698),(1383,13577366650333239574576),(1384,3449191),(1385,4868347825002214209357479223574558),(1386,12322888955985366491143),(1387,118211594215559),(1388,8412710712439907877058),(1389,120410617782426),(1390,8412728726839155589314),(1391,108207790133540480881049630),(1392,8486470663288824971407),(1393,8486470663288824971398),(1394,9187505493132019597506),(1395,9150449853405299318936),(1396,65592010785092072462811186),(1397,13872496542762007986201),(1398,9002983991055238496320),(1399,7708226848520150628444872972664912),(1400,7084382990303103352984),(1401,75264635363109006095352008),(1402,3514715),(1403,15100919965),(1404,1715928639545819174),(1405,8892357587952331268290),(1406,133602945056918),(1407,133602945089690),(1408,1139544311555596466),(1409,106114483306650),(1410,20771641895409547508742027653908070434),(1411,1058466873409683595),(1412,1896081971361939512),(1413,139101174317210),(1414,3579082729849721864214),(1415,1094498968963555482),(1416,1139544861244612796),(1417,1121530462063894697),(1418,136905573990569),(1419,9002794787637979471918),(1420,14020088509751939129404),(1421,133605831098551),(1422,84629271881429188815798289),(1423,70730278001252019864174786),(1424,164715443065075300034506988143020549177378),(1425,13356005721448725102666),(1426,623996742240588306150480822446),(1427,31133418919791602235465750),(1428,104576031414278396255133725),(1429,16443154602),(1430,36574175471427284195803161),(1431,12765709902292852490266),(1432,3579082731499056414746),(1433,120409141166237),(1434,134156727894199),(1435,13577312604388663763017),(1436,1589814654229102662),(1437,3579064711052628934726),(1438,11409768509),(1439,13208413754460270772294),(1440,1094503914349478027),(1441,134156727763127),(1442,1585333595798208537),(1443,1035925232752582790),(1444,614085967264501865862003212471),(1445,209463475404888),(1446,139104530219189),(1447,1099011915513610422),(1448,103365502804107),(1449,129205234016395),(1450,8929215044004330766538),(1451,309519165923820841466545766479),(1452,123709823844433),(1453,103367400792108542938767439),(1454,1896063827473743894),(1455,114856918926863383057637468),(1456,3514711),(1457,15100919961),(1458,1697919189174255696),(1459,12618036865563303206934),(1460,6420115518126182506542),(1461,129205569691802),(1462,13577366650333038239821),(1463,118761685926023),(1464,1094498968963571890),(1465,120410617757835),(1466,70730278001249820706291850),(1468,11946770493),(1469,623989789920938291659305222299),(1470,43525498938715002382975006),(1471,69521204589670402503540930),(1472,1585329197751697487),(1473,133603012305062),(1474,616567892894588977933727752392),(1475,1121520017039089872),(1476,1013416030707761168),(1477,1292577078822649870),(1478,8486331036855090659496),(1479,106392593258419289309585438),(1480,34156139261164601313984526),(1481,1585329197751697425),(1482,1094498968963571893),(1483,1121502422705299632),(1484,869295345343209638),(1485,37783212016548400826384464),(1486,136905573728345),(1487,9187505488733838868674),(1488,1094492919233298567),(1489,71335294344912791315759259),(1490,33800046717918654716766549120943940397504488333362),(1491,9298276039463033012434),(1492,76171514204260216671240372),(1493,1139547610493149365),(1494,8634067138824709456076),(1495,139104932823221),(1496,1089974476131958954),(1497,16242270435),(1498,5111783787408652626005325860470993),(1499,247603725590029681966163705866),(1500,153824246902122092289668271055942659096593),(1501,100616455241875),(1502,1135041812513849533),(1503,1121523865061089449),(1504,1121523315305275561),(1505,1121520016703463627),(1506,1040432681274695830),(1507,8929093426470473384082),(1508,6752314570977768947758),(1509,581901641863140188680963317806),(1510,3579082731499056349210),(1511,1860037229746470986),(1512,1094503914685259949),(1513,130306826453197),(1514,69823878766432928203858114),(1515,133603280740506),(1516,106115221553325),(1517,8966153548904489402536),(1518,1080992019110232241),(1519,7932924193449306013726),(1520,11252964273515818975266),(1521,9335174029561080512725),(1522,9187564044322335940742),(1523,1139544861915447469),(1524,76473561110659443088392348),(1525,8929206035155875651785),(1526,118210788769875),(1527,8265136760399987286172),(1528,139101174382762),(1529,7969961822626478743731),(1530,8892199937224012578862),(1531,133604757094517),(1532,133602072543379),(1533,1860043827621675046),(1534,15369437304),(1535,3039575),(1536,1080994218402029740),(1537,1589832797848731696),(1538,4169432588351825117201),(1539,12618090910408166268950),(1540,12618090910408166268998),(1541,8965991421514980868230),(1542,73148314107924214735036621),(1543,132504104665261),(1544,5050919223205353798890578637308098),(1545,101167352037427),(1546,1139544311153000629),(1547,1089988771796639923),(1548,1121523865061171369),(1549,1139544858761240749),(1550,106115490054193),(1551,128107534688406),(1552,9187577545776375971992),(1553,134706416558269),(1554,5030636812392518036413970671386770),(1555,1139547611231699154),(1556,73148092724470731120984203),(1557,120410080493661),(1558,1080994218401956017),(1559,85837127803408787347546131),(1560,13651113095330943262770),(1561,1139547611231699127),(1562,12322934001327489499150),(1563,124825428261896389619474479),(1564,170157800514327138535910292742315400511517),(1565,19948973322278186973741062),(1566,139101173817437),(1567,8412584591307564245127),(1568,564559297937638673671957897362),(1569,9335169527061367193780),(1570,55012618834602977764950150),(1571,36574286205938771480215602),(1572,36574249231379233229168666),(1573,5111781309108619257439356522528798),(1574,41875712484230805057375261561979338782),(1575,8486466149785069477952),(1576,74051171081433012991623218),(1577,309521584107542001946609549368),(1578,864790096045736000),(1579,7084360468456138932288),(1580,105564861153344),(1581,105564861235264),(1582,1892544),(1583,9298276039463032791218),(1584,105564861186112),(1585,12416622762),(1586,9335142472474495918250),(1587,100067302817846),(1588,833262149740863630),(1589,1080977166776803345),(1590,15033876576),(1591,4169450602750334590993),(1592,1099011912761753775),(1593,9150634525731381903510),(1594,36574175471427282584936465),(1595,7933045820878297940102),(1596,12322906976431257542670),(1597,8634062630277010899082),(1598,9187505475537685807239),(1599,8929070910122409279634),(1600,623996742166612163827885850759),(1601,9298248963432396005392),(1602,8929205985121787617370),(1603,37783396492990289057087513),(1604,1562812850090164274),(1605,16175153379),(1606,1974499),(1607,309519769796362775326603034646),(1608,1139547611231781052),(1609,76473413374559122804301996),(1610,100065357152390),(1611,1135028616763613340),(1612,623996742129308796978561531929),(1613,7121262966551994556588),(1614,36574175493945280184918033),(1615,7969961829223346929810),(1616,788210208870621214),(1617,6494042137350181625991),(1618,15385147569556775780426),(1619,972892981521203230),(1620,3121495),(1621,1670904189016703036),(1622,11744886814),(1623,70428415467721786926940354),(1624,1873554626503786534),(1625,828762948495392911),(1626,1139516820946280621),(1627,52895116708539651305226266),(1628,824242854582468638),(1629,1085473625149415454),(1630,34760233285634986286137366),(1631,93547158688907147978818045741793365900804588872990754),(1632,15704342583),(1633,7158183473546855112838),(1634,9298167934925336166493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292a3d0c4db1821 0x118c5254b779576 0x2e960058ba49497 0x27e04f80050141) (w 0x2faa050c1a90fb1 0x188463b47d989aa 0xa1614285c097d7 0x2f2a1d1c4c50745)) (q (w 0x82c30445c183e2 0x235c5b388ca9797 0x19fa5b3c61f0c42 0x2f62608c3170622) (w 0x140c1ed4c7794fa 0x19fc32843db80ce 0xac51e467f910a 0x28f622a8628910b))) (q (q (w 0x21604283770815 0xdd41bbc61f11ad 0x9441298798998f 0x22cc21188ac8f33) (w 0x332630a86130fe2 0xd1a665c0210359 0xd1a666c2cd064a 0x2b942b74ccf859a)) (q (w 0xb4c16689da99a3 0x33561c984a899a7 0x2b1266bc02b0561 0x336e3bc8cd9942a) (w 0x93a66ec1bb049d 0x126c0814cdf836e 0x167c394849699c3 0x1084593472986ea)))) (q (q (q (w 0x219c0bf87ec99c7 0xb2a672c421084a 0x40a165c6c70e4a 0x167c4c747258056) (w 0x110c2b14ce792f6 0x110e1b1836508fa 0x2ee2674c50910c9 0xccc315862d0852)) (q (w 0x1eac3e489b70cc6 0x1c3c0d64bb98b3e 0x118623083c4835b 0x54a387c5990ca1) (w 0x1fbc15d4ceb952a 0x2f3628a8bcc8fdf 0x248a676c69b11f5 0x1c7a3ffc7ff084a))) (q (q (w 0x21d2677c099012e 0xa241564cf18b3e 0xdd46564cf38d2e 0x167c34b887499eb) (w 0x2acc2054cf78b3a 0x33ee4e9886699f3 0x33f64bb859f1315 0x30fc00780130e41)) (q (w 0xb3467fc24b048a 0x1ce2680c96311e6 0x25b4004800f0026 0x91416682d71a07) (w 0x2b3c47e4d0583ae 0xffe1ff807a9a0f 0x13f2684c5e10e09 0x19644a04d0b877e))))) (q (q (q (q (w 0xefc2e6493d927a 0x130c4d84d0d94ee 0x344623f84a49a1f 0x2e2e0b583bf1715) (w 0x26ca482c9050d51 0x4dc17f49b38846 0x345602f83009a27 0x18da68bc2a105f9)) (q (w 0x12145de4d1984ae 0x16e45cb890b0d2e 0x9bc050825d0c4e 0x346416b8a6b050a) (w 0x33825dec615144a 0x32343078b1b1122 0x1a5c242811f0cfa 0xc4416b84471216))) (q (q (w 0xcdc4ed4ce1972e 0x18445324d199976 0xc45f28ce104ba 0xb5c5de82ad0556) (w 0x1c7a5dec615144a 0x7cc2e08be5866e 0x170651282cd14d2 0x68c53487f705fd)) (q (w 0x2f9453047f78622 0x40c2e087f697cb 0xaac018819f14ca 0x289416682ad1342) (w 0x170630a82850622 0x170408d818b0525 0xaac4d0803117ca 0xb341888285055a)))) (q (q (q (w 0x1d6a08dc615144a 0x2fd41a3418b8a52 0x130c32c89b1056a 0x22c445988c3162e) (w 0x19e445f88131182 0x144c15a89b0850b 0x219c1a381e50986 0x21dc407887510ca)) (q (w 0xa1419b8cbb10e6 0xa1608d8bbd0c2a 0x5ea2e0c25d1569 0x3ec1564ab58986) (w 0x95c12e8d18962f 0xac212bc11b0c2a 0x32e44074bf593f2 0x7942a784c30966))) (q (q (w 0x21d4418886710e6 0xcdc5144cb990ee 0x18545128cd31977 0x1c541424ce18236) (w 0x1ddc32b876b0d6e 0x10643198559136a 0x30415a8615144a 0xa12319cc8d0682)) (q (w 0x5cc38a85471562 0x26cc3e487f10ed6 0x16741b083630d16 0xad4512863908ae) (w 0x18cc64681a50682 0x22cc06088130986 0x22ec30988ad077e 0x22c412b8ce10c1e)))))) (q (q (q (q (q (w 0x2ef430a83371182 0xbf413782848c67 0x2894319820b0bfe 0x185467083410182) (w 0x1c5652d88ae8c67 0x2dec2e7851715ba 0x180458182fd1186 0x70457d820b0bfe)) (q (w 0x22c409781a51156 0x195c5844601866e 0x153459486b70ede 0xd841d885630a22) (w 0x180431c84570b3a 0x5dc0e0883515f6 0x204c30988ad0c66 0x22ac46088bb1162))) (q (q (w 0x95c5de8615066e 0xd0406082b50c1e 0x5022a6cce1034a 0xbfc17e889103d6) (w 0x32341378b1b0c03 0x317a319c6b71572 0x7843c449b384de 0x1e2617f82fd0252)) (q (w 0x31cc25285610c71 0x115443187890546 0x21cc0f289b90896 0x21b41df89b3110e) (w 0x3234309861110c2 0x18cc43b851710de 0x18ce4188865144a 0xefc3c4c61310c1)))) (q (q (q (w 0x1a943ed876b09f6 0x4a4137887303ca 0x21dc28b8b0305fa 0x18cc2ef820b0bfe) (w 0x46c51281771062 0x1854670834104ae 0x21945de860f10de 0x180432946338a9a)) (q (w 0x4a4598460184de 0x9bc32982ff0896 0x26c432b88a7050a 0x1aea142c615144a) (w 0x144428988770bfe 0x219c2618865050a 0x18cc4078bbd10ea 0x3041a08ce10a9a))) (q (q (w 0x32ec4ed4285856a 0x18541428bd90a9b 0x1f5a142c2570236 0x1aa43ed876b1212) (w 0x18ce28b83370cb2 0x1f5e33f81b70aed 0x22fc2e789b99706 0x22c446188350c66)) (q (w 0xb4c19b88c11176 0x26e613789b88c67 0x13ec2e68129158d 0x218432083bf04c6) (w 0x6dc4368613110e 0x21b2558c87310de 0x98c32088870c22 0x1f6c5428a250556))))) (q (q (q (q (w 0x145c43981e50d52 0x2ac443b883110ca 0x1f6c3b58a77150a 0x26e443981e50d52) (w 0x219443b88310a2e 0x111c18383150c66 0x183c14282d3068e 0x46c5de8615144a)) (q (w 0x304c320428584ae 0x28943ed8a850c67 0xa02558c87303ca 0x1c640ca82c301ae) (w 0x98c43080870746 0x18cc3e182ab0c26 0x2d8c0bf880f0fda 0x179c28f852110ce))) (q (q (w 0x2ac435386a90bd2 0x21cc43681e5110e 0x21bc43a88771062 0x2174429886910ae) (w 0xc1c2238bbd144a 0x185412b8347062a 0x1da424d846a8c67 0x147c45981c10a12)) (q (w 0x2a143ed86a90a22 0x98c13682f50c82 0x22ac18382ab0562 0x22e432c8567117e) (w 0x22ec4618835117e 0x289431983371182 0xc542238285177a 0x68430a8257068e)))) (q (q (q (w 0x1f6a319c611038a 0x2f4c353844b0da6 0x1422305c5df0c16 0x27e4250813f132e) (w 0x98c22588af055a 0x190431f836d06ea 0x22ac4cd8a850b22 0x22cc0e08afa8da7)) (q (w 0x1b4c3ed86a90a3e 0x19642b3860b0c72 0x20d445f88b9115a 0x22ac46088bb1186) (w 0xb0c34446d38c26 0x218c38c84b7032a 0x1fb45d6845d0746 0x10e457d8435101e))) (q (q (w 0x27ec4338b6302fe 0x179c288851f0a42 0x1f6c35386a90bd2 0x68430a82850f92) (w 0x21a4429885d038a 0x21845de887510de 0x158465c4435866e 0x112c43182ad0942)) (q (w 0x18fc1b6837504c6 0x266c54285910c82 0x221c3058639086a 0x21cc436886103ca) (w 0x1b4c19b88771062 0x6ac0ea81b70c26 0xa145de8a250c66 0xc541838bd9088e))))))) (q (q (q (q (q (q (w 0x68430a8257068e 0x21b419b88b8886b 0x21dc19b88c28b23 0x203c5b188668bcf) (w 0x10d22f4c4b70966 0x183c4dc44358c1e 0x46c5de8a25086a 0x153430a8257088e)) (q (w 0x95c08d861517b2 0x2c6c28086ba886b 0xbf41058c8d1366 0x20c22a6c26f05fe) (w 0x108c28f87ed02e6 0x179c0f289b51362 0x203c43a84c3056a 0x33842a688730182))) (q (q (w 0xa1421a834105a6 0x182e30a8a25177a 0x18ce2ff8ab9114d 0x1534319860b0f11) (w 0x33841a082850236 0x2ef430a8a2505a6 0xc2c2bd411b886a 0x1a2435383b9097a)) (q (w 0x2abc3e487db0b8e 0x79432087bf150a 0x9bc6258873110e 0x177c10582fd04c6) (w 0x21d4429885d03ee 0x10e431c454d90de 0x4fc62580770b3a 0x5fc58182fd042e)))) (q (q (q (w 0x184c43085e70a9a 0x95c308860f0b22 0x46c43381771062 0xb4c67080c1101e) (w 0xa1421a82b50682 0x15ee30a8a25177a 0x10f421c83d91541 0x312c17c859d0c72)) (q (w 0x18fc1ba8cf8887b 0x2c7c22e844b10c6 0x10642af8afb0872 0x266c208443990c2) (w 0xf643a587c910c6 0x16741b083b10d0e 0x2c21c863908ae 0x10f417f813d17ca))) (q (q (w 0x221c0f2857b03d6 0x179c2a689b310e6 0x203c43a81a5056a 0x15dc0bb88310182) (w 0x18442c88bbd0c1e 0x3384309808710c2 0xa1421a834105a6 0x5fc30a8a2504ae)) (q (w 0x10e619b811b10ce 0x10e42ff85290d75 0xa1419b811b10ce 0x10d41698ce10682) (w 0x22ba08dc615144a 0x18fc1ba844b195e 0x1f244cd8a850b16 0x22fc2b386590d0e))))) (q (q (q (q (w 0x158c29485e71366 0x115c45d859d0762 0x15dc2c888ad0c72 0x18443098afb0c1e) (w 0xad414282570382 0x10d41698ce1034a 0x46c46088ab144a 0x26c20d2cbbd0c2a)) (q (w 0x7b4645425797ee 0x10e613782fd18be 0x147c41a81731991 0x22fc32c89b51362) (w 0xd0415a85e70872 0x130c51282d319c2 0x2ef446081a51166 0x30430a811b1026))) (q (q (w 0x195c4d84439886a 0x10e435d88a70a22 0xad40d288b30986 0x28941698ce10682) (w 0x46c4098bbd1182 0x69621a80c10c2a 0x10e6261851f1361 0x171c07180551875)) (q (w 0x1b44557816b0b92 0x22432087c30f7e 0x184c2c888ad0ace 0x22cc0bf87f10c22) (w 0x20d432c80190872 0x4fc13185cf17ca 0x22ec2f381290276 0x17fc58182fd0b86)))) (q (q (q (w 0x6942ef820b0bea 0x215c45488c11026 0xb4c67081f70236 0x10d415a80c10682) (w 0x18545128bbd050a 0x12bc5748bd28237 0x10945b28686834b 0x18642c888ad0b3e)) (q (w 0x22f40d286050c2e 0x12b434442858bbe 0x22bc3f084a5134e 0x11b428b8a5b0d4a) (w 0x98c15182851162 0x2c0c17e85c30252 0x70442b85e70236 0x1fc40bb88350626))) (q (q (w 0x82c2ef863b02fe 0x1eca142ca2519a6 0x22ec21283bf0112 0x10d630e8617115a) (w 0x24541db8a3b1175 0x1f2c3b58a1509f6 0x16442cf86870f92 0x145c09784350ae6)) (q (w 0x177221ec8570c76 0x185c03b85730796 0x7b45b58217027e 0x10942eb43cb8626) (w 0x6fc30e836d115a 0x16742cf88af1172 0x1a2434384ad096e 0x1f6c3f08a45134e)))))) (q (q (q (q (q (w 0x1a1c2628b2088af 0x42421d454d8d12 0x2240b580b10166 0xe8422c40b1884a) (w 0x12b421d81190c5a 0x2c445684330ac6 0x1b4437186ed14e2 0x51c2a687d50fa2)) (q (w 0x148c18581490296 0x1a9435385110a42 0x22ec2ba85e108ae 0xa1421e88b10796) (w 0x179c08d88bd0c76 0x22d443c88b710ae 0x7dc0e088ab1152 0xd145128cd30626))) (q (q (w 0x5fc3f88177106a 0x12dc5ae879e8213 0x178407088af0b92 0x22ec5308c8108c6) (w 0x7b40f585650c02 0x317c22580d103c2 0x173c32982ff05fa 0x5dc0848119917e)) (q (w 0x215c2f3811b117a 0xc4c34081c10eba 0xab2084ca2519a6 0x2fd44fc81b51792) (w 0x1fc096816a850b 0xa1445780e91526 0x178445888bb157e 0x276c28885170a46)))) (q (q (q (w 0xc1c18886cb0d4e 0x1b4445488b510f2 0x1f2c50a87d50dda 0x524353407f8d12) (w 0xe6c06b84dd0d4a 0x125408b8115089e 0x14621d0c0e9092e 0x1240708a930852)) (q (w 0xe844578bf50562 0x7140e78b83117e 0x1fc1a3823104c2 0x22a445a8879117a) (w 0x280c3ea86ed0fe2 0x29c43e58a150f92 0x227a03fc6890fa2 0x18b429085230616))) (q (q (w 0x13fa1d0c6a50d4e 0x185c45685910b3e 0x178445d83cb8c32 0x7dc5ec82310742) (w 0x1f4450a8a7100fe 0x22f451286890f96 0x22d443c88570236 0x22b203fc7f11152)) (q (w 0x18b4212859f0fba 0xf2c45d85e1159e 0xdfc038873e8797 0x2d420580b30072) (w 0x187445684250112 0x269c343859f1172 0x1eac3d786e3148a 0x22d442b83cb0f6e))))) (q (q (q (q (w 0xeac021437f9152 0x2a3c2ce81df0b36 0x185c45d85750bc2 0x10e18381b71706) (w 0xc1428b813f1161 0x1c0c50a82630d52 0x22ec06b87cb03e6 0x167c6298cbf0d0e)) (q (w 0xa1400280430b22 0x2f64183831113b6 0xdfc118823f068e 0x12dc26284bd115e) (w 0x5fc41a87f100fe 0x179c08d88bd02ee 0x289445488b510f2 0x2d8c4098109020a))) (q (q (w 0x1fe37b816a8087 0x1874456808909fe 0x13442df88af01d2 0x33442b7859d06c2) (w 0x9bc094867d0d2e 0x22dc45e8a2d1606 0x5f440981c11156 0x42616b819d0346)) (q (w 0x8c410382550fe2 0x7645c1853286ff 0x9821e5c19f039e 0x7041bf83cb02fe) (w 0x4bc647437f85ae 0x11ac21ecadb1162 0x22bc13682f501c2 0x12b426882ab0562)))) (q (q (q (w 0x1a5c668856f03aa 0x22ac45b867d117e 0x20d418882d70382 0x138450b4457862a) (w 0x276c22b8b8302ae 0xdfc5cb86370622 0x268c0b5437f85ae 0x167c04481290b1a)) (q (w 0x3842c888ad1682 0x6dc2b28619046a 0x26e432982ad0356 0x28941378b830cfe) (w 0x2a5222cc8c110ae 0x5ac0a88c2f0106 0x1aa43f386d10dea 0x298409f88b10a2e))) (q (q (w 0x22d443c81290192 0x1a9a041c0e11152 0x14662f0856715f2 0x14ce25b837514a1) (w 0xc140f98285115e 0x71415680e10106 0x26b430685dc8107 0x2b8c38a457b87aa)) (q (w 0x22c4236812f0a2e 0xbcc1538a610af6 0x22b4041826d05ea 0x15cc0da81c10c32) (w 0x167c28c88bb036e 0x22f418388bf0356 0x215c2f381b70b22 0x20e3f888c1144a)))))))) (q (q (q (q (q (q (q (w 0x4bc28b853702d5 0xbd4070857b1162 0xa1415582b103e6 0x1c2c5dc4285860e) (w 0x22bc25b80e906ea 0x22b404483a3050a 0x22d443c88bd0c32 0xa160e288c11152)) (q (w 0x10b425b84bd035d 0x26dc01083e1084a 0x269c2c585c70c56 0x1f844cd8a7714e2) (w 0x146435387db0fc6 0xa1445d85e10ace 0x28942c885730b3e 0x22d442b85e7117a))) (q (q (w 0x6be45f83071182 0x18ac1b6859d0b35 0x1f8c5228a710816 0x224142c6a70fb6) (w 0x15d445685e1084a 0xf8630b861d1176 0xb0c22c8083035e 0x20d44ed87f11026)) (q (w 0xc44608817f02fa 0xd1c5ec8307062a 0x10c15a81c1117a 0x179c42b837f1182) (w 0x1fc2041c11b144a 0x73c12d8b8307c2 0xc1c106831113b6 0x289442b811b117a)))) (q (q (q (w 0x2b3c4e4840a835f 0x1094044836d07c3 0x22ec2ba88ad0b36 0x7645c186170c3a) (w 0x28941188857039e 0x22403f8ace8a6f 0x22ec456807f884a 0xac407086170c3a)) (q (w 0x4a45128857117a 0x22c428b84348baf 0x175c0de8be5027e 0x22f458185c30252) (w 0x20d451288570236 0x81c0bf87f102ee 0x5fc3f8853704c2 0x8c408d88bd035e))) (q (q (w 0x18c421684dc835f 0x132c35344358c5a 0x269c4db827b098a 0x10d43d687af142a) (w 0xb0c2cf85210a46 0x26dc25e827a886b 0x1ebc50a89a70d4a 0x1784215427b8f5a)) (q (w 0x10d413d862d09fe 0x5f441a88130592 0x22a445a887902ee 0x6bc2c8859f0462) (w 0x230402182b50106 0x28942f3885706fe 0x2e0a021c11b117a 0x2e22041cbdb039e))))) (q (q (q (q (w 0x81c08440438086 0x196446083cb04c2 0x5fc1a282310fe2 0x19411a41098382) (w 0x194c15682fd05fe 0x42445f85cf1706 0x42632b83450686 0x28945c18cdf08b1)) (q (w 0x196446041af917a 0x276c0d788bf08ae 0x195c1a38bd90622 0x10c084817f0fe2) (w 0x46c51285e710ae 0x230432c81188213 0x42416b8cd30682 0x195c0bb817d1026))) (q (q (w 0x22f42f388570086 0x26ca021c11b144a 0x25c2084c2d70e82 0x4664b6896b0cb2) (w 0x1ce44fb86590dad 0x464004800f0026 0x9ee1e18c3a835f 0x5ac20485c901c6)) (q (w 0x1efc3688753155e 0x293c0b542c98f86 0x2b8449f80e906ea 0x109416486450896) (w 0x4a413185e10ace 0xbf44bc8981125e 0x1884581807d0056 0x6e4117861f0c36)))) (q (q (q (w 0xc4c12281f70032 0x85a164c91703d2 0x2c0a03bc60500ee 0x345c117437f83d2) (w 0x20b2215c05f0797 0xb264c3880b0592 0x30408d81e50cb2 0xf0c39b443585ae)) (q (w 0x5ac20480e30772 0x1edc3d586d1148a 0xe8c2f084250c56 0x25fc496882b0cc6) (w 0x262c67e89771012 0x261443989131136 0x188404e8019086a 0x30408d861f0c36))) (q (q (w 0x7a41e5807d0afa 0xb4c0d782450626 0x4a40bf82cd05ae 0xc4c0f4837f0856) (w 0xb4c08481af048a 0x10d602182cd05ae 0xec27f86ff0169 0xf7c38c8195047e)) (q (w 0x339c4bd80770746 0x24c4212861f0c36 0x203432d865d0c42 0x228448d898d105e) (w 0x1f421a8989131e 0x5fc1bf842b0796 0x91418981e902ee 0x46c2be81af03ee)))))) (q (q (q (q (q (w 0xb4c16b82cd0182 0x2a6a01dc0430212 0x25ec4c186870ace 0x26244c7898d19ce) (w 0x158c5748506886b 0x69410b83fb07ea 0xb2443a41a58a4e 0x9140bf811b034a)) (q (w 0xc4c0f482fd04c6 0x17842128b64834b 0x20244bf892d0d0e 0x6944c2898b19fa) (w 0xbf403b8263086a 0x1c0a0861f0c36 0x30415a811b013a 0xf2c01d810905ae))) (q (q (w 0x5dc0f4837f0856 0xc4c021824502fe 0x314a0d2c0430c42 0x63c39d82fd060e) (w 0x27dc39c87210e5e 0x24050800f0026 0x4c0c942c98352 0xdfe2bf8009001e)) (q (w 0x162c59184050c55 0x266c53b8a7107f7 0x167c34387c90fa2 0x25c44b185e10ace) (w 0x24944b4896d12d6 0x186c31082c912ce 0x42401d81a50c3e 0xad416682d705a6)))) (q (q (q (w 0x146201dc0430236 0x4260d582250bde 0x29c44df8aaf07f5 0xaac13186410f7e) (w 0x6bc4b585670212 0x24942cf85e1166a 0x25b44b8896312ce 0x187c0d3858512d2)) (q (w 0x4263a086210c36 0x6320d2c2670141 0x6a400781a78026 0xfee1148a690593) (w 0x69415682ab0062 0x9145ec41098212 0x8a459582c8880b 0xab4155803119ba))) (q (q (w 0x10140848a6b034a 0xb2623f867c8213 0x13444e68699195e 0x159c4f7864488af) (w 0x263c4bc8981158a 0x24b222cc9871316 0x190c265c809084a 0x17843ed8b9b150a)) (q (w 0x4ac17545378d52 0x1b44538816b0c56 0xf443e187bf06f2 0x159c32282c3084a) (w 0x20bc4068931086a 0x246c4b7898d10a2 0x116429b88771142 0x10d64f7864285d7))))) (q (q (q (q (w 0x16464c18a8912fd 0x164429b82eb12f5 0x2624544898485d7 0x19644c242eb85d6) (w 0x109452b45379312 0x25fc4968333158a 0x164632c89131136 0x2b5409585e30e6d)) (q (w 0x29c43a9816b0c56 0x19143e187bf0da2 0x260c32d8567084a 0x2634428893112f6) (w 0x164443b88a11236 0xbac2be8c830a6e 0x10d448a42eb88b2 0x339c67e89730cb2))) (q (q (w 0x14dc54445cf8b3e 0xbac2e78989130a 0x149c1b5839708b2 0x110c564850b0a22) (w 0x384225849b093e 0x145c482890885d7 0x24ac425897d0a6e 0x21c44c48987129a)) (q (w 0x249c59488468887 0x11662b3886d1292 0x21244a5812f02d5 0x1164320449f90de) (w 0x24b42128b9a88b3 0x178422c8cfd1012 0x1b443b58a85093e 0x116635487e70fb6)))) (q (q (q (w 0x24b441583a30b21 0x262c67e89771012 0x2544097889c893f 0x19644c0892f109e) (w 0x116622c849f03ca 0x127e427851712a1 0x14644ef87111995 0x159c21285e10e32)) (q (w 0x24844a583a30b3e 0x207c4a48903128a 0x145c29085230ffa 0x224c32045918cb2) (w 0x167c2b384250bc2 0x211c41e87eb1092 0x253a2c8c6590b22 0x127c2c8884d0a2e))) (q (q (w 0x10945c5445988b2 0x260c4a98591825e 0x21dc428880d1262 0xbac287844308b2) (w 0x44024806308ae 0x1f4015809d0206 0x98c13680e114ea 0x5f418382f505e6)) (q (w 0xaac158817702fe 0x92c0d883471706 0x4240cf81a1038a 0x46c30f861b0c42) (w 0x10e01d82950086 0x2b140a886f50fcd 0xd1a084c30d00de 0xc4453481a18442))))))) (q (q (q (q (q (q (w 0x110e66088d885d7 0x167c3208a870c59 0x1c9c18744578ace 0x1a9c1d084598daa) (w 0x18b42d58a850fb6 0x20da2e7c7bf14e2 0x21922ebc831066a 0x13b428982891666)) (q (w 0x27c412585570d32 0x12b422087b5068e 0x10bc38288750c5e 0x289440787ed193a) (w 0x5bc0b9811b1552 0x17d614b817718da 0x1b8c059808918cd 0x1fcc217862f0f6e))) (q (q (w 0x5dc63685f5066a 0xc3410085d702e6 0x28940fb81fd0bda 0xc1c14b811b1552) (w 0xc3c13b827483fb 0x1cac17f80d308c6 0x233c38c813b04f2 0x1444289851d119a)) (q (w 0x155c25a84c10976 0x234c463830713a6 0x19842304201885e 0x1ef43218915072e) (w 0x237422585110a5e 0x8fc566850f0a16 0x172c567862b076e 0x7c413188d90bc2)))) (q (q (q (w 0xc0417f8abb03c2 0x2354469887d0276 0x9fc22c430f885e 0x178456786a5047e) (w 0x116630d88d884ff 0xc3c467851304fe 0x234c43e8307144a 0x1ddc5428a77085e)) (q (w 0x1de450a877d14e2 0x1fcc0b788150402 0x175c0bb8c6d02e6 0xcec08d8aa903fa) (w 0x3a45b34461852e 0x118446684b50a3b 0x205410087771406 0xcec51288590fe6))) (q (q (w 0x5cc0fe811b1552 0x175c0bb8c6d02de 0x186c4374201852e 0x29c450a827f08c3) (w 0x28942ab877d0ef2 0x21a442981fd0676 0x80419a87ed085e 0x175c0bb8c6d02e6)) (q (w 0x9fe14b811b1552 0x3741b2848108bd 0x1e40b18287018e 0x7a4285807986a6) (w 0x219409d830105fe 0xcd413f85110a26 0x5bc0bb8c6d0402 0x289414b85d702e6))))) (q (q (q (q (w 0xcd446740c7860e 0x2c4633420190ca 0x234c3f9881504ff 0x120619a88c710fa) (w 0xd1c173829d10e9 0x118c62084ed10c6 0x203c42c887304d6 0x2a04321848110d6)) (q (w 0x1e7c36886e30dda 0x112c06985cb0f4a 0x7840f48263076e 0xc0417f850b0a12) (w 0x5fc08d8aa9144a 0x12064fd829702fa 0x1bb457984ad09e5 0x1dc3b383610dc6))) (q (q (w 0x10941ba84410932 0x3b414e886110ea 0x218c43683470c42 0x118c325861f1882) (w 0x2aa4512869f04d6 0x4fc4fd81430236 0x5f4407886b027a 0x216414b817f0fda)) (q (w 0x110c24082f90896 0x147c63685170402 0x52c0a386a10d46 0x144429185210292) (w 0xc1c0fe80c70616 0x13ce2ce869c853b 0x173c31680b710ea 0x1efc1a38a710462)))) (q (q (q (w 0x9d43218c630512 0x98c17c829d10e6 0x4f408d8aa90676 0x1a8435184430902) (w 0x14840a4814b028e 0x7f418585110a46 0x217428b8201060e 0x5fc3f6886910a6)) (q (w 0xa5c063851f18da 0x131438c429d8896 0xe8411f843b032a 0x1f443768a1514e2) (w 0x21d42a687d50f96 0x46c55482b518fa 0x148c18581fd060e 0x1a8c35081490a42))) (q (q (w 0x21a4429885d10d6 0x5fc3f6817d101e 0xa5c063851f18da 0x10ec11183468877) (w 0x289414e82fd03d2 0x4fc09e8c95052e 0x147c63684430902 0x52c0a386a10d46)) (q (w 0x144429185210292 0x80418381fd0616 0x2d6214ec0c70a2e 0x1eac118862f016e) (w 0x172c21d8a77068e 0x2aa451281e103d2 0x1a8c28883070236 0x147c636817f0fda)))))) (q (q (q (q (q (w 0xf62262c297018e 0x158c24683ef0866 0x310405b8289050e 0x123643585110462) (w 0x10ec1f983f5042d 0xbf4246834708be 0xa7428383b7098a 0x5fc08d8a250fda)) (q (w 0x4f464a89fb052e 0x31b42218481027e 0x51c35086a30a3e 0x148c29081490296) (w 0xc1c0fe830b0a22 0xa7606385170402 0xfd43ae821718f9 0xf64327836507e6))) (q (q (w 0x28240b5443b8a0a 0x118c46680e906ea 0x22421d85070896 0x318c46b88cb04ea) (w 0xd1c30f86210e82 0xcd446a813d027e 0x1e84279448d85fa 0x173c53888df0c5a)) (q (w 0x141c22586430f7e 0x234c43e88c713f6 0x235a262c8dd11aa 0x2c8c46585670c3a) (w 0x1b8c3768aaf0162 0x231c3e187bf0da2 0x2c619a88d310fa 0x2c4320856706ed)))) (q (q (q (w 0xa2446e84c5076e 0x8c41a28c4104d6 0x1a7c17e8263091a 0x4f44fd84430676) (w 0x5f440a817f0fe6 0x9fa058c33511aa 0x1f5436886e30dda 0xad463e88df0a9a)) (q (w 0x2c40f48223068e 0x234c3f9881511aa 0xa7419a88c710fa 0x120409f813d192a) (w 0xc1c08d8aa9144a 0x148c288830b03fa 0x51c0a581490a42 0x5f40bf86a30d42))) (q (q (w 0x110c28b8201052e 0x186c063851f18da 0x196446f40b1944a 0x794439414791ba) (w 0x28920a3c147066a 0x18f459141498c36 0x1eac5018a77092a 0x218c31784ad01da)) (q (w 0xfbc5e184250ac6 0x17841db83d910c2 0x21cc310869f03ca 0x289440787ed10b2) (w 0x5f40bf811b1552 0x2e420a5c443052e 0x188446584250112 0x28940a583350fe6))))) (q (q (q (q (w 0x110c2f083b702fe 0x52e14b811b1552 0x218213fc7991195 0x289413f833519ca) (w 0x9fe14b811b1552 0x1f8c538862f0c42 0xd1c118814b0d4a 0x2c4512826b18c6)) (q (w 0x110c2f0813f0a06 0xc1c17e83010292 0x52e14b811b1552 0xd1a14ec6211449) (w 0xf641b38c410876 0x9d430f8577053a 0x4fc64a81490296 0x1a7c17e85c30602))) (q (q (w 0xd4c14b8307144a 0xbe452582748297 0x51e34f81468877 0xbfc28284818ca6) (w 0xd1c63e84eb0876 0x195c0f4817d187e 0x158c1b2836706c2 0xf64293829707de)) (q (w 0x28940f7818f03e2 0x31f4240443b86a6 0xa5c17f82930a0a 0x2e1c23542938cae) (w 0xbe41358509028e 0x63c06d843b0526 0x5f40638143060e 0x1f6c35281e906a6)))) (q (q (q (w 0x7841db85cb14ee 0x46c55484430bc2 0xfbc1b283670162 0x7c41ec8527052e) (w 0x36e512814b03de 0x4f455680d305fd 0xc1c1ec852701b6 0x28940a581f103de)) (q (w 0x52e125834681b7 0x188406d429385ce 0x19c0a040db944a 0xf721a9c5c30602) (w 0xd4c0f781f10c42 0x50c1838a2501b6 0xcd443040db818e 0x1ea446643dd9196))) (q (q (w 0x29c450a8aee8877 0x1da240c7630ebe 0x1de1a2844103d2 0xd1a246c4890fd1) (w 0x1674347862b04fe 0x9fe14b811b1552 0xbf42e1864b193d 0x273433684ed03d2)) (q (w 0x1a943f18a7104fe 0x134430d84430bc2 0x2c408d8aa90d3e 0xc1c149817d02fe) (w 0x161432b8297144a 0x109419a87f284ff 0xa5c08d8aa919ca 0x224074816a898b))))))))) (q (q (q (q (q (q (q (w 0xcd43f98815119a 0xee4237871889e7 0x16842038499092e 0x186c221857906ea) (w 0x3b4384829f030a 0x218c0ca86c3010a 0x214c40787ed10b2 0x15e40e584f310ba)) (q (w 0x280c5388b9b0c5e 0x1f8c3688723148a 0x288c35287e70fb6 0xc2c0fe811b1552) (w 0x13140be80b1018e 0x9145ec82b502fe 0x98c14b8b030252 0x289427681e905fa))) (q (q (w 0x186c2214085860e 0x10dc2df41858bc2 0x46c34c869709c2 0xa7e14b8a250526) (w 0x218c43688870821 0x1a9432b829e8823 0x8c431787ad142a 0x2aa40c280b1068e)) (q (w 0x131451283070236 0x2a4a21bc29702fe 0xf0c1dc836f08ea 0x1b9c3a984090816) (w 0x1bf404480e9142a 0x205446686f90df6 0x13cc463887d0fe6 0x2adc205436f866a)))) (q (q (q (w 0x29c43a984ad0c5e 0x1d9c3b184810dda 0x193c1ba844b0932 0x3b430f874110da) (w 0x203c3f6885910c6 0x4a413a863b06de 0x15f432b82fd0b86 0x13b404281e91606)) (q (w 0x31c21b82b505c2 0x2aa40c2817d0162 0x110c14986810236 0x131451283070c36) (w 0x2dea042c29702fe 0xebc0f48b030e96 0x13b41ad836106c6 0x187c17085810b7e))) (q (q (w 0x134413f86990d2a 0x46c34f83dd010a 0x2894183829301b6 0x7a45d84085852e) (w 0x21206dca2509da 0x235a042ca250c42 0x1a1a13fc86d066a 0x12dc394436f8b3e)) (q (w 0x218c15f80ed086f 0x2aa4407885910ea 0x147223ac2970236 0x205451288cd0876) (w 0x120614b817d066a 0x193c59484630401 0x18843a0844307ba 0x280c3b584810c36))))) (q (q (q (q (w 0x28942cf862b0f56 0x237c14b811b1552 0xefc5e74481866a 0x118c31582010f56) (w 0x112c43a84750b3e 0x9fc221864f0902 0x2aa430f861b0e82 0xf74262817d0236)) (q (w 0xa5c0bf8a250c42 0x2c40638657028e 0x21408d8aa9030a 0x21d2240c297144a) (w 0x9fc2cf88df066a 0x13142408b9b0c3e 0x614042862107ba 0x46c5548a2502fe))) (q (q (w 0x1162042c0b1052e 0x307431744598bc2 0x60406084590903 0x31c0a18307144a) (w 0x2e043be8a710842 0xa5c08d8aa90162 0x141619a808518da 0x18bc0e58be10485)) (q (w 0x116428ec421135e 0x21f446985050146 0xcec5118a25066a 0x29c4063830b03fa) (w 0x2aa40588b810efa 0x21463682970236 0x14162f0846088b3 0xcec5118a250a3a)))) (q (q (q (w 0x29c4063830b03fa 0x2aa40588b810efa 0x21463682970236 0x7f622c886910a6) (w 0x46c55485051449 0x3042408459052e 0x29c40fe80a30302 0x2aa42108b810efa)) (q (w 0x50c18382970236 0x21463680b1018e 0x2c631083dc810b 0x2892042ca25010a) (w 0xa5c08d8aa9030a 0x13140bf8c6c818f 0x2aa42048c35030b 0x6120fec2970236))) (q (q (w 0xa5c08d8aa90842 0x11660688654830b 0x221c2b3833511b9 0x264c46f44c58886) (w 0x205438284c3095a 0x17d463683350fe6 0x46c554816f02ee 0x94411880c7010a)) (q (w 0xd0c5128245068a 0x221c13f4505852e 0x740fc8c3a8a3b 0x7f420385cb0c5e) (w 0x4c45228a7714e2 0x22743ed87e30266 0x2aa45118517158a 0x31c04282970236)))))) (q (q (q (q (q (w 0xa741ee83bf030a 0x80200ec1490886 0x31b4094813b059e 0x2aa418a81770602) (w 0x110c04282970236 0x4ce14e83dd0292 0x35406b80191529 0x4fc0a8814f192a)) (q (w 0x7e62e183010252 0x53c06a80d71529 0x14c0fe42cf82a2 0xc378404f809e) (w 0x12b40894003826a 0x3540a980a90d36 0xb3c0278003017e 0x9fc2cf8ad510ea))) (q (q (w 0x203c0fc83410c3e 0x31b40bf817d0fda 0x18ac5c081cb0b3a 0x291453889f10c5e) (w 0x1f8c3f286ed0dea 0x289456287e70fb6 0x21414b811b1552 0x6140a48443018e)) (q (w 0x21a4429829d07ba 0x4cc2eb801d0402 0xdd453f404f90ba 0x192c2318cf710c6) (w 0x34c30f8bc704fe 0x142c2848341076e 0x2aa45128301060a 0x52422182970236)))) (q (q (q (w 0x80414e83dd030a 0x175c0278511003a 0x51a069c85d0266 0x14440a48411170e) (w 0x175c027851f18da 0x1a9c3d5899b0266 0x61431587ad142a 0x46c554829d07ba)) (q (w 0x14be0638085052e 0x6a2bcc4630c9d 0x18ec2bc886306ea 0x285435386570a5e) (w 0x2aa431587ab0f5a 0x31c04282970236 0xa741ee81850886 0x148400e820110a6))) (q (q (w 0x217409985d7009e 0x6e0a485870aee 0x18bc06a80a70225 0x2043768a710d8a) (w 0x125c52c87670ec6 0x2e1c43180ed0692 0x16842d188750e7a 0x46c554801b0b3e)) (q (w 0xa741ee8185018e 0x144442c886910a6 0x5fc3f685210a46 0x147c636817d101e) (w 0x217409985d7009e 0x158c2568cad052e 0x144428f8c6d144a 0x4fc64a8019009e))))) (q (q (q (q (w 0x7410080d3027a 0x6e42e81330bae 0xebc34d834100ed 0x126203bc86b06d6) (w 0x195c22586a71952 0xd841f78af30a0e 0x9fc23a837500ee 0x1a7c43180ed0c3e)) (q (w 0x5240638085144a 0x203c42c886b07ba 0x4fc28889fb02fa 0x158400e820101a6) (w 0x31b40bf801b1386 0x4cc2eb804f0a3e 0xa5c08d829d10ba 0x2062318b6e80ef))) (q (q (w 0x21d42cf82bf151d 0xa5c08d8aa9028e 0x29e42c80c7010a 0x1a7c30f827f176a) (w 0x21ac14b811b144a 0x15844e180770102 0x4f409f8c950036 0x80414e811b01a6)) (q (w 0x5f4407817f003a 0x175c027851f18da 0x6e14b885d0266 0x27f42798a190931) (w 0x102c3ab87510da2 0x233407487f30112 0x23346638335102a 0x741008185144a)))) (q (q (q (w 0xf7414b817f02fa 0x4cc2eb8511053a 0x13e00d8335118e 0x1de096812b0d89) (w 0x16241e181e70b91 0x18bc31581fd0476 0x1bf43ce8a710ea6 0x46c5548a230df2)) (q (w 0x237a069c185052e 0x13441e188dd0eea 0x12a43628463095a 0x5ac07080e30956) (w 0x1cf438b807701a6 0x2aa41b6837106f2 0x52422180c70236 0x5f440a88d310fa))) (q (q (w 0xf740bf87f30112 0x9fc2908523053a 0x74100804f0c3e 0x231c14b81330bae) (w 0x34e512801b066a 0x15e446f84d11399 0x18ac32b859d0b3e 0x291450a87ab0d4e)) (q (w 0x1a7c069840b0e9e 0x31c042811b1552 0x1fcc04488d5030a 0x9fc14e83dd02fe) (w 0x804027861f0aee 0xa5c09985d7003a 0x289400d8335118e 0x294c46f404f8292))))))) (q (q (q (q (q (q (w 0x9fc1ba859f119a 0x16740fc83410c3e 0x102c317862b047e 0x1f8c37a8a4514e2) (w 0x13c56287e70fb6 0x5f43f988150112 0x46c5548a2502fe 0x110c0638085052e)) (q (w 0xa741ee81850292 0x7410088d310fa 0xcd446381330bae 0x336c5c0401b8036) (w 0x175c00d8c6d0a3e 0x110c14e83dd0266 0xa5c08d8aa90292 0x2e04058401b810a))) (q (q (w 0x2b143f289f1003b 0x21414b811b1552 0x289400d81f10886 0x172c1db850a809f) (w 0x13b2069c7db14ee 0x237c58a86990506 0x1e3a071c4ad0986 0xedc466850d01d2)) (q (w 0x2a1453885cb061e 0x1df411d8a0314ee 0x38c2ac87050eee 0x10bc06986a70cae) (w 0x4ec3f9881505fe 0x80418a817302de 0x144428f85130bae 0xa5c08d8aa9009e)))) (q (q (q (w 0x7a40f080c7010a 0x289400d81f10886 0x1a0c38e404f90b2 0xd1c63e88df0cca) (w 0x231c317862b0462 0x34e46a88d310fa 0x1094071c29d07b9 0x46c554817f0fe6)) (q (w 0x44e0278c6d052e 0x233424c858906ed 0x544052816a825b 0x4bc28782008267) (w 0x3a4096844b0266 0x175c42c8a25119a 0x20540bf87f302ee 0xf72096c29702fa))) (q (q (w 0x2b343108201077e 0x4b430f827f098a 0x18ac1db8443144a 0x29c42e485cb0c5e) (w 0x1b4437a8a0314ee 0x2b143f387db0fc6 0x31c042811b1552 0x6c0f8844303c2)) (q (w 0xa5c0278c6d144a 0x13443dc412d8226 0x1a7c231845d028e 0x1f6c353850911aa) (w 0x1eac315859d010a 0x142c1db85cb14ee 0x4b428b82010a22 0x13c63681770bae))))) (q (q (q (q (w 0x6c0f8844303c2 0x2aa408980c7144a 0x10ea0a3c2970236 0x3a424a84ad0d2a) (w 0x167432b8147119a 0x1eac3ed862b0d4e 0x172c3cf8a7713fa 0x142c28483b70896)) (q (w 0x4b428885170402 0x31c042811b1552 0x6c0f8844303c2 0x5dc2eb8859144a) (w 0x13c636817d102a 0x10ea096c113052e 0x9fc1a3841518fa 0x18841ee861f0446))) (q (q (w 0x7a40f7813d192a 0x5fc3f988d5144a 0x6c09682f70252 0x5f440a80e9091e) (w 0x216414b804f18da 0x29c4099862e828f 0x1f9c3f186d10dea 0x8040918133958a)) (q (w 0x21455480e9028e 0x7a43038443018e 0x1a7c08d8a2503e2 0x1fcc0bb85d710b2) (w 0x31b40be881502fe 0x4a40898297009e 0x48e00d812d05ee 0x1eac3ed80d30d4d)))) (q (q (q (w 0x17243cf8a77134e 0x4f45b88c95098a 0x148c28b85210402 0x31c042811b1552) (w 0x110c0f481ef03c2 0x5fc3f981770bae 0xbdc089817d102a 0x187c2bb827f05f2)) (q (w 0x13c6368123119a 0x6c0f8812d052e 0x8fc31740d3944a 0x39437a8a71059e) (w 0x2b1409987e70fc6 0x44c096812901a6 0x5f42eb87f3102a 0x13c636817702fe))) (q (q (w 0x2164463887d11a6 0x21414b811b1552 0x6c0f88443018e 0x3ac167404f944a) (w 0x5dc0be85d7101e 0x217414b855718da 0x34e19a886910a6 0x218c30f8b710a39)) (q (w 0x142c40782f901da 0x145c636820102fa 0x6c0f882970a3e 0x15940278335144a) (w 0x4ec28540e58a22 0x31b428982010227 0x144407285d702ee 0x18bc1db823f01a6)))))) (q (q (q (q (q (w 0x29c44f885c90b96 0x1f8c3f286f514ee 0x46c55487e70fb6 0x7840638085052e) (w 0x289400d81f10886 0x1e417f40d3809e 0x144c100813b0a16 0xc540b7817718da)) (q (w 0x289400d81e9052e 0x308414f40798a22 0x15e405384d10882 0x218c30f827f0aee) (w 0x8040be880f01da 0x175c28f851718da 0x2b14353865700f2 0x21414b811b1552))) (q (q (w 0x7c422181e9018e 0x13c19a8a250036 0x39667280b080f3 0x2aa4051807901a6) (w 0xcd451282970236 0x1bd40a740d3809e 0x5ec56281070fce 0x31b42eb880f0a3e)) (q (w 0x1fb40bf817302f2 0xa5c08d8aa901a6 0x7c422180c7010a 0x13c19a8a250036) (w 0x155c1f4804a81a7 0x1f9437a89f102a6 0x130425d81070fce 0x147c0bd80eb158a)))) (q (q (q (w 0x5e463685d7101e 0x46c554817f02e6 0x110c0638085052e 0x2174512801b03e2) (w 0x13c19a886910a6 0x38a025c0d3017e 0x3ac0018107877e 0xcd405f885310ba)) (q (w 0x29dc2e58053009e 0x78402580790fb6 0x6c0f88443018e 0x31b205fc0d3144a) (w 0x46c554817d171e 0x34e0278335052e 0x27c406980bf101d 0xcd402580790fca))) (q (q (w 0x8ec4c9404b809e 0xaf443a86c309a2 0x218c15a82b7057e 0x46c55484951526) (w 0x214c42e80c7010a 0x2d84375804b10d2 0x60402783350fda 0x1e614b8143020a)) (q (w 0xadc15e810d19d5 0x2a5411d8204817f 0x2a431740eb8d86 0x1bac08881530156) (w 0x8fc07540a98de6 0x51406b810b015e 0x13d403c80bf0152 0x1bcc370804b10d2))))) (q (q (w 0x1fb43f18a710fce 0xefc04783bb0d7a 0x2b143ed8a770b96 0xa5c08d8aa9010a) (w 0x7c422180c703c2 0x1b0436d8a250036 0xcd4511885310ba 0x16b43164079809e)) (q (w 0xb3c06c823f0e7a 0x21a41dd8079029e 0x172c3f18a710de6 0x21456287db14ee) (w 0x78414b811b1552 0x6c0f88443018e 0x214c36287ed144a 0x1e6027833510ba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,222849155601905810708910653446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,12215206013),(14,12987327579238557294684),(17,125730867955240634914242567),(19,86810058371826722112754672036536264590514567022731442492700606488),(29,9298172429181061095470),(33,1135030814108999726),(35,5050852365374812762992500056113287),(37,12214837271),(38,342298863333408781),(39,12214837302),(40,9298240000218438680622),(59,123615100178952994481725446),(60,583954784494211005883572563256685048709126),(63,2535581007247017775380336434397201),(64,1094495120471548039),(65,8966153548904489427118),(66,12214837309),(67,113259361722383),(69,279805581965369832402776670225),(70,9187487474335329288348),(79,113261375783055),(80,1026919683100868776),(83,74962329859962542825390105),(84,4784010759506462453775863924047418544533700625),(88,12215246926),(91,326708461183243142313704913591571707043857),(96,1515673),(98,121508115734677),(99,12214837357),(105,193526261555325),(109,1089974476131958952),(111,1080987069898670224),(113,1491022),(114,7121262963798919749662),(119,12618090908207934595091),(131,100062739521611),(132,309519165923766769679486631953),(137,120960977551517),(140,1135043461781430389),(141,1974465),(146,7933045821979957477511),(164,1925302),(165,869298094524981417),(171,1094498417932353582),(173,4340945744509329376183600873127950),(186,5050926655077125077272603241701406),(189,4612172460519363936285),(194,12214476879),(196,480499473734255572127530993747382554083357),(197,1139540463198101697),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(208,7121289990348647784615),(210,1026921332368310440),(211,564559297457987292910505246854),(212,107214464712872),(214,14462490573459618586630),(215,76171477310752275358351477),(217,788223404620783751),(223,574474002033400409435051335854),(224,123709353738286),(225,1035927981128999046),(228,34714767393885933500583382057903757640672481845282),(238,1090000867967713355),(241,5132066196407620016684224682197186),(242,1135043453391888414),(250,1053937981860438154),(253,968374537145409671),(256,14631223386),(265,8080372030950865346590),(281,13577348635934796931113),(282,116009685147786),(284,123616834470152191827386402),(292,1085466478122491934),(295,9187577558973266985127),(299,601702334265810460760647335992),(306,1585329197751664719),(314,1089971177462849682),(316,120960977617053),(317,2170413444786730120627591636467718),(319,15436529766),(320,130870499888155476302905364),(322,314458461093017578392584524678025190014990),(329,1121502422705234089),(331,1573046),(333,114857140314817161924935740),(335,9187577550724111204534),(343,139104060145757),(348,1116976274834137143),(349,14020088512500852293692),(356,1135041812513841332),(357,2028399433919380983149711151349784),(359,3166841946425577600608726120151796729356886022),(366,287236849347498364010905354266),(367,133055739748507),(370,1661872248267030542),(373,7121271975400785174695),(374,9335174031210683580598),(409,2535600817311215543840439949131810),(412,1783460640435060766),(421,12175256455500821782538),(422,103365838323851),(423,8855234388183685062800),(425,981896331814846620),(428,13577348635934797389872),(436,1139531116543705242),(439,13872496542763753201720),(443,100067303014454),(445,16308920494),(446,125903880405126),(447,124806650757288),(448,8966104026902922125513),(453,9150404751430072582169),(455,1040450275608289415),(456,963883583378350214),(457,1035941177416278150),(458,1035945575462789254),(462,13208904641871515795486),(464,34714767393886764328940357050597903606720961462301),(465,36573806428446221117038606),(478,129204563075226),(480,13023946313723175108656),(482,13282196222757367775272),(483,7933045820878834753671),(485,56826339641450344322777230),(488,35063091988392191936053318),(491,981897982156300426),(492,1053955576194228362),(493,1053963822531436699),(494,13825917006),(496,309519165923712745178407501838),(499,8560117965864955469854),(502,13577348635934058946608),(509,564558995337226366693441593478),(511,995390086119030925),(514,106115221545133),(520,886438216774531133957932179486),(522,255042247670909128711262617617),(527,34155069318466083049578510),(531,309519165923712745178675937294),(533,465521374342761220692191174795),(536,75264229494205887253414082),(537,8412728724089973891266),(538,1715935237420761138),(539,299615645461887275585989976086),(540,37783396497493886268317721),(542,2341857306300423308321942664387048190721105942),(543,5111783787408652626005323712725159),(544,1121502422503882782),(545,15704965226),(546,139102919147677),(547,139101174431920),(550,1080992019110232231),(552,1135041812513890484),(553,873792346357121158),(555,2454458798891753094050231674617904),(556,1094498966211616915),(557,100616656593031),(559,8117553796213009563823),(560,11744919582),(563,73450582456298422295117878),(564,981902380739747986),(565,1089988771796639890),(566,1089990970819895442),(570,74961296842309258497875998),(572,76171514204269013099806900),(576,111228296694536228559487056),(581,927821796849270862),(582,41875732793879927379801613684080050376),(591,9150566931049000927325),(599,130307229155533),(600,71637267540893067799756994),(611,1139547611097038878),(613,8929151952371149840465),(614,8412692696941886718105),(617,12322888959833724805134),(619,105558351282222),(622,2535581007851665260734022372622370),(623,9187505488733100589209),(628,1117015867454570648),(630,100067639132328),(639,13577312602188029493265),(642,100067437682813),(652,2535588437306359771240771785031718),(665,299612925378793142669138927638),(667,9298249016208954138736),(676,1135030266232520860),(677,3023201),(678,34346637830270525305691522727291511717613986398233),(679,4612208489316382900253),(685,309519165923789313520106602544),(692,869296444452053116),(693,7084297404314104045593),(694,69520355895311878990446726),(695,1121530462130938039),(696,1094490172065071282),(697,16242229475),(698,16242262243),(699,15705358563),(700,1099011914909573335),(701,41875550227429857472329841547200905355),(711,106113139982352),(712,2292177231887022950708860485246990),(722,9335151511563211866284),(723,599233709292125307270466224332),(727,1094493471136735379),(734,8412728729037172129949),(735,1080992019110232232),(736,1085473625686335657),(737,12617859219),(747,12215091228),(755,16912859260),(756,783692861589348382),(759,106115221553213),(760,981843547941068830),(761,15100919953),(765,101167352135815),(770,1135039063399416012),(771,1135039063399415980),(772,1080994218401956012),(787,1139547607875846313),(788,3579078226249758515226),(793,76473708765689468830515373),(794,13892370462),(795,1121502422369697965),(804,16980091054),(819,14942159955973048975366),(821,128106997809320),(823,1139544311555875029),(828,1135043461982863540),(829,1117027414004367540),(830,1135041812513849524),(831,9298276039463032750258),(841,133605831155925),(863,3121521),(864,14499438098204019736582),(866,15089733908562725388294),(867,14499591230488700059682),(868,15089887040847405711394),(870,1661864000654606384),(871,209470991638620),(872,3547423),(874,14647165183078376472610),(875,8929034874177625145458),(876,3350797),(878,76473561182700541968744619),(879,3481873),(881,3547409),(884,9150593984535890436142),(885,3514649),(886,3547417),(889,3514653),(890,3547421),(896,129205234163866),(897,126034796609696959604080660),(898,4169450602750334599185),(899,34760011924706101771681818),(902,4908907692751776367114646720151746),(903,1099011915244781735),(905,626472924476854022259917619404),(908,14942313105852063088706),(909,119861331779735),(911,80273610948638),(912,1035908187906162790),(914,963853893275631759),(916,299615645461891783585207615510),(918,1089951383434608754),(919,1080944184179867760),(920,9335079443522806939842),(921,3547457),(922,702641815480746012),(923,2028448957264014187361744988487686),(924,1116972981198831736),(925,1053922586415644778),(926,15052993570294320398402),(928,1859759),(929,136355885244595),(930,284757342233196325944452268046),(931,136355885326525),(934,4464634540575601393744),(937,3481935),(938,3514703),(940,1040450275608510665),(941,139104060408001),(944,34760196396652087829258262),(946,133603280724138),(949,3383643),(950,3416411),(953,2170475350252355925755882562535503),(959,1026940026280878283),(960,100949254004974105169363023),(962,12765709898993713258522),(963,1974464),(965,1103514963975757970),(968,1117027414004408500),(971,134705946468527),(973,279807093823638639888784769041),(974,3416427),(976,616567287988934789903635005634),(979,12765709898993713274909),(980,9150404799260976144438),(984,4169450606599229603919),(985,27808651518889292021841934),(989,3039591),(994,1026942225639629000),(995,76171514204269013838307544),(998,977398780709625990),(999,1035943925054292115),(1003,5111781311830583937523975525310631),(1004,9187568539678377894089),(1007,12886393006),(1012,5111783787408652626005325860470984),(1015,2535600817009057893944520178597948),(1019,8633945521841614766254),(1023,8265069165717538734161),(1032,684627416971264024),(1036,972895731106586831),(1040,1117015863091470423),(1044,9150666047626010296409),(1049,9335169527061367455961),(1053,133605831188693),(1057,1135030266030686301),(1066,981878737481195666),(1071,7261830578286269596016752739024902),(1085,8043627190734315208842),(1087,819735405792378934),(1089,864771402066083904),(1090,118211594018951),(1091,1089999759597133854),(1092,963869287847886934),(1094,981864992377716826),(1095,1008886590141939808),(1096,128657021845651),(1099,1562792506373488654),(1100,1094492920239800467),(1102,309519165923766794971609792538),(1105,1135006073687965820),(1151,8265123215508995563547),(1152,963850593868234838),(1155,9335079445721964413122),(1156,104576695564619044209549341),(1157,1121523865061171383),(1159,106114818850973),(1162,114852565094406983399596124),(1178,972895730502123655),(1182,9298249001915302977622),(1224,1094495120471548102),(1225,616559428347343398083389521968),(1226,3039579),(1228,1612398074985767010),(1229,3383655),(1230,9150621011627119288416),(1231,783720353071489158),(1232,103366039625875),(1234,1117015867252736089),(1235,3449209),(1236,3088753),(1237,1697919188905623600),(1239,13577312604388730871887),(1240,4464634536726975152184),(1241,9298276039463032791223),(1242,4464634536726706651192),(1243,13872496542763753201752),(1244,623996742166819328860989325481),(1245,36574175471427834488602680),(1246,2028448957264014187371642338213922),(1247,3481959),(1248,69519986937908557633470598),(1249,1080981022584717456),(1250,1094495670428688586),(1251,37783212016548399215509552),(1253,616563661100750440629039333570),(1255,828762948495417479),(1256,133603280740522),(1257,1585329197751664657),(1258,309519165923762284772831928334),(1259,8412683683694915035271),(1260,1094481374092542086),(1261,810743601982406702),(1262,3023207),(1264,36574175493949131160223792),(1265,309521583996834513706558095408),(1266,9335151508261589835914),(1267,8154325639884241059904),(1268,103914385932352),(1269,133602609111123),(1270,3121505),(1271,3121523),(1272,3514721),(1273,1616856045618741298),(1274,2892123),(1275,1134987379708313724),(1277,14765744323),(1278,3449175),(1279,1544751716363321358),(1280,11678228633),(1281,3383639),(1282,3088727),(1283,1612380482799722594),(1285,828762948696940713),(1286,8486321992267675230262),(1287,139104060186717),(1288,9150593984536427307062),(1289,2892119),(1290,3416445),(1291,9187573042176412975271),(1293,9298028306845622304814),(1294,8966171562752638926986),(1295,16980418748),(1296,299616552599090951114170499154),(1298,1491118),(1299,1860030631871299598),(1300,98967590600734),(1301,1139547611231617208),(1302,106115221569709),(1303,133606032556210),(1304,139101174382746),(1305,12617924747),(1306,8264911540831501680686),(1307,6752183951195412414550),(1308,14430003350),(1310,34760196392146838866862106),(1311,1089999768119959582),(1312,1139547611231699122),(1313,1950094376806318128),(1314,3383631),(1315,3579082724901046706193),(1316,27808651554922487624187926),(1318,2744607),(1322,284758853980834210783664201807),(1326,1573038),(1327,13208413754460270542886),(1328,783706608773414958),(1329,16309330130),(1330,1035923583082487942),(1331,103366375415978),(1332,106115154485418),(1333,16711983288),(1334,101167351906451),(1335,101167351931027),(1336,3481969),(1337,9298023808193931911324),(1339,3383659),(1340,9335079443521531822237),(1341,824252201505603735),(1342,1116994424628682904),(1344,3449203),(1345,1008926723457351824),(1346,3383667),(1349,73148055835491134084399250),(1350,12416622746),(1351,37783396497499936803749944),(1352,1139547061408850093),(1353,3122240455364105195389349438561857214248787978),(1354,16616688715103144019930474951534026758),(1355,3416435),(1356,873796744135131270),(1358,1860050425496748082),(1359,1630414672786972770),(1361,14020088509751603503133),(1362,299615645461932318731236999185),(1363,13872496541113814548536),(1364,16107618416),(1365,139102986403957),(1367,3481963),(1369,3039567),(1370,37783396461465089517789209),(1372,9150688575525389566132),(1373,14698438810),(1374,2028463814962558657141726528421898),(1376,1053940181017772170),(1377,139104597278913),(1378,14020088508102268911676),(1380,8929206035155875692742),(1381,9150449786876590481433),(1382,1094495120404332698),(1383,13577366650333239574576),(1384,3449191),(1385,4868347825002214209357479223574558),(1386,12322888955985366491143),(1387,118211594215559),(1388,8412710712439907877058),(1389,120410617782426),(1390,8412728726839155589314),(1391,108207790133540480881049630),(1392,8486470663288824971407),(1393,8486470663288824971398),(1394,9187505493132019597506),(1395,9150449853405299318936),(1397,13872496542762007986201),(1398,9002983991055238496320),(1400,7084382990303103352984),(1401,75264635363109006095352008),(1402,3514715),(1403,15100919965),(1406,133602945056918),(1407,133602945089690),(1408,1139544311555596466),(1409,106114483306650),(1410,20771641895409547508742027653908070434),(1411,1058466873409683595),(1413,139101174317210),(1414,3579082729849721864214),(1415,1094498968963555482),(1416,1139544861244612796),(1417,1121530462063894697),(1418,136905573990569),(1419,968375087236792473),(1420,14020088509751939129404),(1421,133605831098551),(1422,84629271881429188815798289),(1425,13356005721448725102666),(1426,623996742240588306150480822446),(1427,31133418919791602235465750),(1428,104576031414278396255133725),(1429,16443154602),(1430,36574175471427284195803161),(1431,12765709902292852490266),(1433,120409141166237),(1434,134156727894199),(1435,13577312604388663763017),(1436,1589814654229102662),(1437,3579064711052628934726),(1438,11409768509),(1439,13208413754460270772294),(1440,1094503914349478027),(1441,134156727763127),(1442,1585333595798208537),(1443,1035925232752582790),(1444,614085967264501865862003212471),(1445,209463475404888),(1446,139104530219189),(1447,1099011915513610422),(1448,103365502804107),(1449,129205234016395),(1450,8929215044004330766538),(1451,309519165923820841466545766479),(1453,103367400792108542938767439),(1455,114856918926863383057637468),(1456,3514711),(1457,15100919961),(1460,6420115518126182506542),(1461,129205569691802),(1462,13577366650333038239821),(1463,118761685926023),(1464,1094498968963571890),(1465,120410617757835),(1466,70730278001249820706291850),(1467,8412701705241055789210),(1468,11946770493),(1470,43525498938715002382975006),(1471,69521204589670402503540930),(1472,1585329197751697487),(1473,133603012305062),(1474,616567892894588977933727752392),(1475,1121520017039089872),(1477,264946674421302464850402918414),(1478,8486331036855090659496),(1479,106392593258419289309585438),(1481,1585329197751697425),(1482,1094498968963571893),(1483,1121502422705299632),(1484,869295345343209638),(1485,37783212016548400826384464),(1486,136905573728345),(1487,9187505488733838868674),(1488,1094492919233298567),(1489,71335294344912791315759259),(1490,4125982265370929530853476849990690563553026098),(1491,9298276039463033012434),(1492,76171514204260216671240372),(1493,1139547610493149365),(1494,8634067138824709456076),(1495,139104932823221),(1496,1089974476131958954),(1497,16242270435),(1499,247603725590029681966163705866),(1501,100616455241875),(1503,1121523865061089449),(1504,1121523315305275561),(1506,1040432681274695830),(1509,1080994218401956011),(1510,3579078226249221644314),(1512,1094503914685259949),(1513,130306826453197),(1514,69823878766432928203858114),(1515,133603280740506),(1516,106115221553325),(1517,8966153548904489402536),(1518,1080992019110232241),(1519,7932924193449306013726),(1520,11252964273515818975266),(1521,9335174029561080512725),(1522,95667310641286),(1523,1139544861915447469),(1524,76473561110659443088392348),(1525,968389380350853254),(1526,118210788769875),(1527,8265136760399987286172),(1528,139101174382762),(1529,7969961822626478743731),(1532,133602072543379),(1533,1860043827621675046),(1534,15369437304),(1535,3039575),(1536,1080994218402029740),(1537,1589832797848731696),(1538,4169432588351825117201),(1539,12618090910408166268950),(1540,12618090910408166268998),(1541,8965991421514980868230),(1542,73148314107924214735036621),(1543,132504104665261),(1545,101167352037427),(1546,1139544311153000629),(1547,1089988771796639923),(1548,1121523865061171369),(1549,1139544858761240749),(1551,128107534688406),(1552,9187577545776375971992),(1553,134706416558269),(1554,5030636812392518036413970671386770),(1555,1139547611231699154),(1556,73148092724470731120984203),(1557,120410080493661),(1558,1080994218401956017),(1559,85837127803408787347546131),(1560,13651113095330943262770),(1561,1139547611231699127),(1563,124825428261896389619474479),(1564,170157800514327138535910292742315400511517),(1566,139101173817437),(1568,564559297937638673671957897362),(1569,9335169527061367193780),(1570,55012618834602977764950150),(1571,36574286205938771480215602),(1572,36574249231379233229168666),(1573,5111781309108619257439356522528798),(1574,41875712484230805057375261561979338782),(1575,8486466149785069477952),(1576,74051171081433012991623218),(1577,309521584107542001946609549368),(1578,864790096045736000),(1579,7084360468456138932288),(1580,105564861153344),(1581,105564861235264),(1582,1892544),(1583,9298276039463032791218),(1584,105564861186112),(1585,12416622762),(1586,9335142472474495918250),(1587,100067302817846),(1588,833262149740863630),(1589,1080977166776803345),(1590,15033876576),(1591,4169450602750334590993),(1592,1099011912761753775),(1594,36574175471427282584936465),(1595,9150454355355390812312),(1596,12322906976431257542670),(1597,8634062630277010899082),(1599,8929070910122409279634),(1601,9298248963432396005392),(1602,8929205985121787617370),(1603,37783396492990289057087513),(1604,1562812850090164274),(1606,1974499),(1608,1139547611231781052),(1609,76473413374559122804301996),(1610,100065357152390),(1611,1135028616763613340),(1612,623996742129308796978561531929),(1613,7121262966551994556588),(1614,36574175493945280184918033),(1615,7969961829223346929810),(1616,788210208870621214),(1617,6494042137350181625991),(1618,15385147569556775780426),(1619,972892981521203230),(1621,1670904189016703036),(1622,11744886814),(1623,70428415467721786926940354),(1624,1873554626503786534),(1625,828762948495392911),(1626,1139516820946280621),(1627,52895116708539651305226266),(1628,5111781311527983547725648088236062),(1630,34760233285634986286137366),(1633,7158183473546855112838),(1634,9298167934925336166493),(1638,1139516820879220912),(1639,869298094457921712),(1640,616567892451844588970341572791),(1641,7121276478999942758446),(1642,69521204589668203077222534),(1643,828762947891355783),(1644,15385147569556775731260),(1646,75264635363083714307678375),(1649,34155954870290006558760982),(1650,869256855925940254),(1651,9298276032309361516649),(1652,990907377077927966),(1654,8560262133286209257536),(1655,932341339932188702),(1656,1116954837042126878),(1657,9187523484988258820246),(1658,788177768847826974),(1659,9002839832431151603742),(1661,12987516696336368123921),(1662,9150675058121249792105),(1663,69521647212432485109850214),(1664,69520060747404500412448832),(1665,1116991675178483832),(1666,7121276479000144109688),(1667,911200038324734293855363924016),(1668,37783101309056312416796689),(1669,12765628834200420999194),(1670,15237492543926395592746),(1671,4464634536726974890009),(1672,1103500670391722134),(1673,103366039675027),(1674,103365502689419),(1675,846778447053537447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc1a58185159d 0xc0a882cf00e2 0x2174362874900f2 0x29c4379886910a6) (w 0x1f6c53b85cb0fc6 0x46c5548085158a 0x110c06381e1052e 0x1fb4512801b03e2)) (q (w 0x102a001c04f066a 0x18ac05283c50b12 0xd2c1cb81850c5e 0x149c3ca874906d6) (w 0x142c36386c90a4a 0x1c415b82bf057a 0x804005812900de 0x32540a781530152))) (q (q (w 0xc05e80d5185e 0x21a4429886b03de 0x29c43aa86f30096 0x172c1db85c90fc6) (w 0x21456287db14ee 0x78414b811b1552 0x6c0f88443018e 0x13c19a87ed144a)) (q (w 0xe0a181050302 0x1b6029806d02a1 0xe7c01182991525 0x65431587190732) (w 0x285411f80ad014a 0x1c401c87e314e2 0x1c60728ace8047 0x42406c80d70046)))) (q (q (q (w 0x214c42e8151029e 0x29c4375804b10d2 0x172c03680030fc6 0x2aa456287db14ee) (w 0x31c0f082970236 0x289400d81f10886 0xcd43f680850de6 0x41c09a4023809e)) (q (w 0xadc15e86d50dde 0x2aa40a2806f0152 0x214c22182970236 0x1bcc036833510d2) (w 0x168431a40798002 0xf7438c842d0c56 0x1bbc09a83bf0776 0x8fc11d86d5032a))) (q (q (w 0x217414b811b1552 0x35c038886910a6 0x8c03c815301b2 0x1fb403680030002) (w 0x1bcc025804f066a 0x29dc2e587e314e2 0x2aa40428ac50fb6 0x31c0f082970236)) (q (w 0x289400d81f10886 0x5fc00e8c6c8003 0xa5c08d8aa9144a 0x5dc5c98c6c8007) (w 0xc3f680010bae 0xcd414b811b1552 0x11041a34001809e 0x31b44e984c310ea))))) (q (q (q (q (w 0x5cc0bb85050fda 0xa5c08d8aa9062a 0xcd4512801b03d2 0x8c44c94003809e) (w 0x18841ec401d868e 0x7417b850b07de 0x21408d8aa90882 0x7a40f881ef018e)) (q (w 0x13c19a8a250036 0x15e200ec2970ac6 0x15dc62980a70cae 0xafc431861f04fe) (w 0x12b400e8875096e 0x110c042811b1552 0xcd4512801b03e2 0x32b2011c297009e))) (q (q (w 0x1c640ca823b13c6 0x45408b80d7007a 0x46c55482bf163a 0x6c0f88443052e) (w 0x21a4429885d144a 0xf6025804f066a 0x61417b87ab0901 0x172c1ee8b7714ee)) (q (w 0x12541db83c90896 0x2b9427088630802 0x110400e856109a2 0x1d4011803d10ea) (w 0x8040bf89fb0fda 0x148c28b852118da 0x2d8400085110a3e 0x7840638aa90dd6)))) (q (q (q (w 0x7a4303844303de 0x46c512801b03e2 0xcd4435869f052e 0xc2eb804b009e) (w 0xa5c220829e8003 0x13c19a8a2503d2 0x7600d850b05ee 0x1a2c30f859f04fd)) (q (w 0x8c00e8875057e 0x145c32b8c6d0402 0x1a9c1db85110a3e 0x1e8c3f285cb158a) (w 0xc2eb80010fa6 0x21414b811b1552 0x7c422181e1018e 0x13c19a8a250036))) (q (q (w 0x7401e88748003 0x1fb428b82010046 0xcd40bb817f0bae 0xedc3c186ed009e) (w 0x1ddc53b85cb07c6 0x11dc32b851103c2 0x285456280c70d4e 0x7c422180010ef2)) (q (w 0x2aa40428a250036 0x175a001c2970236 0x144c28f82010226 0xedc288800318da) (w 0x29dc50a85cb158a 0x2aa400087770ef2 0x31c04282970236 0x6c0f8844303c2)))))) (q (q (q (q (q (w 0x147c66c4001944a 0x34c63685d70ef2 0x4407817d02de 0x7c4221804f066a) (w 0x46c55480850036 0xce2000c297144a 0x18bc0e582370daa 0x1fda001c42f0c56)) (q (w 0x96c12a8a29034a 0xc2c7401b84a2 0xc24185830d10b6 0x1de45388a15158a) (w 0x214c00082950efa 0x6a001c5e110d2 0x188452e401b90d6 0x10844308b8f003b))) (q (q (w 0x9a001c0030aae 0x2e6c18384a50bd6 0x12fc2cf834710c6 0x7940e784b30972) (w 0x21b421f8a6510ea 0x1430d861714ba 0x12b4060886b0d3e 0x9bc439826704c6)) (q (w 0x18944378001054e 0x8c41e04023901e 0x10fc5ec8875171e 0x6f452e81a510da) (w 0x8c38f81b908b6 0x29bc312886b0d3e 0x99c137880f0182 0x2d8424c40238002)))) (q (q (q (w 0x190c43687c106ea 0x2c1c43284550c2e 0x195c33e878b0912 0x218c43988610d32) (w 0x1c7c43184b310ea 0xac407080f701f6 0x98c13782670046 0x453784ad0d3e)) (q (w 0x186443084210182 0x219c407800310de 0x186c5ed843e8047 0x1a6430b81d5051e) (w 0x7cc43a82fd07ce 0x3dc431871f0966 0x8c15682ab162e 0x434f84ad14de))) (q (q (w 0x21bc31280c110d6 0x8e433880f0006 0x112c22a865310e5 0x1b0437280f2804f) (w 0x13dc0298131003e 0x280c3148b0d0926 0x7e2aa87770ed6 0xc1c0a081f305f9)) (q (w 0x195c2a78a6f16be 0x112c22a802710e6 0x217414a84f1003e 0x2c5c431814310a6) (w 0x2854000880f0182 0x4fc43285550ef2 0x3dc38f81f3060a 0x3040008a6f055a))))) (q (q (q (q (w 0x7e407800310de 0x10fa013c3d516e5 0xf607b82b1037a 0x21ac34f8617087d) (w 0x12e000826704de 0x2c34432844b004d 0x38407d8863180e 0xf438f804b0562)) (q (w 0x1ddc0c48a0310ea 0x99c13688730aaa 0x21bc011801f04de 0x434f86250006) (w 0x21a4429885d10d6 0xe40780c110ce 0x1c7a00fc11b0f0d 0x21c2011ca6f139e))) (q (q (w 0xe001803d803e 0x1de443a8a150535 0x21844318b810966 0x304158862101f6) (w 0x21ba025c001095a 0x7945a9859f0a32 0x21cc21f831d10ea 0xab41378267034a)) (q (w 0x6c40dd886d14f6 0x1a7c438804b0356 0x7bc09c80c110d6 0xc74180404b8002) (w 0x1854025404f834a 0x12e0f78139167a 0x219a029c6bf159d 0xc418880f0096)))) (q (q (q (w 0xc418880f1402 0x9042ad84608097 0x216c43387ed085e 0xc12036c87114ba) (w 0x99c17d404f809e 0x185403640718632 0x12c0b7816d14ba 0x12e0018831101e)) (q (w 0x203c06080230001 0xc4188a010096 0x2ecc2ee4003901e 0x21940ee8b2e8097) (w 0x177c18081290276 0x29c4567862f10de 0x155c3bb877d0ed6 0x21c442b8237085e))) (q (q (w 0x1b652e83150236 0x1d612a825b0349 0x1b603681730fd9 0x1e6000826f14ba) (w 0x13745018373092d 0x5ec22786610eee 0x12d4586854f0aaa 0x32e42da886310da)) (q (w 0xac40ef80e101fe 0x6940e281b5007e 0x1d41a383070626 0x214c42e886b0d3e) (w 0x9bc439811b10e2 0xc43388310002 0x41443380790302 0x326201fca5d0006))))))) (q (q (q (q (q (q (w 0x9bc01f82b505ae 0xc43380010d3e 0x243c52e403f94ba 0xb4c0da82aa80f3) (w 0xbf418883130012 0xfc38f886b0002 0x2d4201fca5d0e3e 0x19c0254085862a)) (q (w 0x18bc43785df0602 0x10bc3be8a71159e 0x9bc03a87ed1726 0x46c438886b0002) (w 0x4140c0408f8462 0x297404782fc814b 0x29741a18867007e 0x2960528002811f))) (q (q (w 0x185c10e85650739 0x16a41f6826f0ca2 0xccc4cd8a7110e6 0x1ddc3be81890cae) (w 0x426185550a9e 0x215c434885310ba 0xc4451481c5060e 0x21c42f0886f0626)) (q (w 0x2e7a053ca5d0236 0x15cc08185dd079e 0x7542da8b830562 0x4400286990d2e) (w 0x1b6403981528153 0x137439e86f501ae 0x1aa426084bb0fce 0x21d405486570a9e)))) (q (q (q (w 0x17ac2f6886f014e 0x217443585df0bc2 0x46c438886910a6 0x28a416981c50092) (w 0xc1c00083130622 0x2b7a039c10514ba 0x8744368b830c32 0x2f04430859d03aa)) (q (w 0x21d45c0890b1326 0x12b4261899b13e2 0x1aac0bd87db0fca 0xb4c05280a300e6) (w 0xc1c18883131452 0x46c43888570002 0x219c418803f14ba 0x2744439403f8006))) (q (q (w 0x21d426185550312 0x4418803f172e 0x219c434885310ba 0x297408d88710006) (w 0x9bc036403f811e 0x219c000803f00f2 0x4dc17d403f94ba 0xc12039c31500db)) (q (w 0x23e15680798192 0xc441898a2905a6 0x401f826d0b86 0x194c21f403f94ba) (w 0x153c053865710ea 0x6dc43184b502f6 0xab415580fd019a 0xc4c4188a2905a6))))) (q (q (q (q (w 0x1a7c18383150622 0x9b452e811b10d6 0x130c12b40a78002 0xad416b88751932) (w 0x324000869f055a 0xc43382ff01a2 0x219c053800104da 0x2452053ca5d0006)) (q (w 0x21ca054c4c31696 0x172448a85651366 0x1ddc3bc8a77142a 0x178443a80010d3e) (w 0x2b1436780ba8157 0xd1c1838315014a 0x73c0e9806100b6 0x1fdc5168a2903ea))) (q (q (w 0x46c43880010556 0x21bc433803f14ba 0x31bc256890a80c3 0x21d40d287ed03b2) (w 0xd1c05482070036 0x413782f310e6 0x21c443785e110d6 0x297442b80610236)) (q (w 0x6e4338003007e 0x9bc5c180310559 0x6d40d282ac80c3 0x186443040a58062) (w 0x185c217886d164e 0x218c12d84b50fda 0x69407080ff068e 0x29415582b105e6)))) (q (q (q (w 0x6c0f981ed0e3e 0xfc053886b0002 0x297408d88710006 0x2ac437401b90ce) (w 0x28a426181ed0aaa 0xb3416b82d310ea 0x21c401f81e10036 0x219c0008a5d0236)) (q (w 0x152c56740038006 0xfe0dc871e8037 0xefc38f8b7310c9 0x171c07f849b076e) (w 0x17144cd8a770822 0x107411c873c814f 0x2a65b6862b0c5a 0x28a40d282d10555))) (q (q (w 0x84c52140ab90d6 0x275456788650f6e 0x275443240ad884a 0x46c2ca824e815f) (w 0x2a7c38640bd8d2e 0x125400588650c7a 0x136c4318103180e 0x219c5018a7709a2)) (q (w 0x178431687050f56 0x12b4070887310d6 0x2fc30b886e817f 0x1adc43b40bf823e) (w 0x1a641d885bf017e 0x2fe2ce88710cae 0x91457b80b71061 0x1a943538c5d0462)))))) (q (q (q (q (q (w 0x1c143d68867142a 0x185c43785e10c5a 0x12b42ce86250b7e 0x2de0ec82310762) (w 0x31e08d824914b9 0x1fb2069c49d0205 0x187c52e8075016e 0x21dc06388710b7e)) (q (w 0x2ac106820f0d6e 0xec4133886b03b2 0x2fc3f640b78d32 0x2dc107807504da) (w 0x2e0c15582b10462 0x297418982d7068e 0x104205bc19d10d6 0x186c4cd869917e6))) (q (q (w 0x1fb427f82fd0f56 0x8c4106824713a2 0x187c310886103d2 0x109465087ec817f) (w 0xdd43c987550816 0xa8c60f88630822 0x1f4436859d04da 0x32402f871e81ab)) (q (w 0x36615983050056 0x1d0434c8b3501aa 0xea405f822f0c36 0x187c43085bf0762) (w 0x167405b81e90c42 0x2b3a05bc19d10e2 0x109412088770d9a 0xc043f68307063e)))) (q (q (q (w 0x2fe0f4805f0122 0x2a142088bed0c89 0x90431887ab1336 0xbc04987ed084a) (w 0x9b415180bf0e3e 0x21cc44380d904c6 0x21bc59a885b056a 0x186c3a086370d2e)) (q (w 0x21840f4886d045e 0x2e1467d40d58c42 0x1a5420884ad09aa 0x1ed430d899b13e2) (w 0x27443f684ff0f56 0x354118820d048e 0x7a405b887110d6 0x17c206ac62110c2))) (q (q (w 0x1adc43b8b230426 0x2a1419f86410cae 0x1edc3d5873314ee 0x2194294886681cb) (w 0x1d4c4f887810aae 0x12943df87c110c6 0xb7c32b86910c82 0x21dc35d86b70a22)) (q (w 0xbc415180e5159e 0x6740d182b50182 0x159c131829710b6 0x502072c42510e6) (w 0x14fc29d81e30022 0x154c43384e10a52 0x190425687c113e2 0x21d428886570d36))))) (q (q (q (q (w 0x16742cf86bb0d6e 0x21ac567863110ee 0x3ae437856710e2 0x1adc0f280b70d2d) (w 0x1eac54286410cae 0x159c21280e501d6 0x21bc436886104c6 0x188417e83010b86)) (q (w 0x83c118861b0c3e 0x1fb40d180c710e2 0xa5c4e88873048e 0x3ce10681e9048a) (w 0x3ca083cb8110cd 0x218a084ca5d044a 0x102c38f8375078e 0x42e201807d00be))) (q (q (w 0x6ac1278cf10b19 0x112c085822f0796 0x98c32086450cae 0xbf418085c3110e) (w 0x21cc2c386250c36 0x266c542810913a2 0x7a414b8425148a 0x394004410994ba)) (q (w 0x17c075871f05b6 0x36418085c304c6 0x1894435822b045a 0x16745d5862f0bbe) (w 0x2b3c43b8c3310e6 0x1d0414b861b10de 0x18c42cf887514ba 0x396212885b0482)))) (q (q (q (w 0x1a1c31f846f0391 0x2a043d587db0d0a 0x17243cf8a77134e 0x214c42e88870b3e) (w 0x21cc43785e110d2 0x2ae16d80aa81d7 0x144c418817710cd 0x1f2c50a89150a2e)) (q (w 0x188a085c11b10e2 0x15c415986550b32 0x50400a80c91122 0x56468788670a52) (w 0x310c32b826f143a 0x7ac10589e50eb6 0x30440782b503d2 0xb5c43a82cd0236))) (q (q (w 0xb7c35c410d8626 0xe9c56c41118e86 0x44e25284ab1472 0x13fa08ac55d09d1) (w 0x218411b8a710b3a 0x105c42b8771076a 0x13e41b68041120e 0x14008805f0856)) (q (w 0x21940a084550e0e 0x5fc588855f0fda 0x21cc2e1811b10e2 0x218c25b81590252) (w 0x44c08a8875101e 0xa8c3018b030222 0x83c35c886b05fa 0x28a418989d11886)))))))) (q (q (q (q (q (q (q (w 0x10606082d7059a 0x21b41b583890b35 0x1c7c2ce859f0016 0x269c09f852d0d16) (w 0x1554624877b10ca 0x218c25b804110ce 0x21ac35c83db0226 0x21c4060880f056a)) (q (w 0x21cc2e188750236 0xa8c15081290aea 0xbf40888c430c06 0xc4c08689d11606) (w 0x10616b82cd1452 0x21b442b823708ad 0x1fb44e1861d0c42 0x343c433817f0ac6))) (q (q (w 0x195c33d86ad0f22 0x310c13185df0082 0x4344e882fd10e6 0x30440782b510de) (w 0xb5c43a811b10e2 0x1061668a290626 0xc4c0f689d11521 0x21b430e8bac821b)) (q (w 0x190422a888710ca 0x1a243e48a850c86 0x4442528863096e 0x21cc3c882630546) (w 0x195c4e88b0305fa 0x1d6c35c86030416 0xad408680410a22 0xb5c43a80c1101e)))) (q (q (q (w 0x1061668a290626 0x339443384c31369 0x203c15a8605095e 0x43608d88710182) (w 0xe841db821b0b95 0x4ec22588310a0e 0x285453888650c86 0x1f440858a77150a)) (q (w 0x214c42e87c90f96 0x46c43885e110d2 0xd1402c82168217 0x21d4086838f0e3e) (w 0xc4c4e8887303ca 0x12dc43184ad05ae 0x215c430810b0d12 0x3134436861f0c3a))) (q (q (w 0x203c15a886f0aea 0x21d408d88710182 0x170c581887703ee 0x21cc0f282fd04c6) (w 0x16616b831313a2 0x297c3f6821d09fd 0x167c255836d02fe 0x30da085c11b10e2)) (q (w 0x167c085886319ca 0x42e4cd811b10e2 0x12b4085826510cd 0x219a086c11b10e2) (w 0x30dc20c84210ac6 0x112c08684a510c6 0x2a1453889f10c86 0x1a1c3e487d10fa6))))) (q (q (q (q (w 0x215c43688610b3e 0x16430d86170c32 0x46c43882b50a22 0xbf4151826310ea) (w 0xc4c4e8887303ca 0x112c085410d85ae 0x1f445428a710c86 0x21842cf86870f92)) (q (w 0x186442b800310da 0xad402c861b0c2e 0x21dc43a811b10e2 0x79417e82a304c6) (w 0xb5c18989d110e6 0x2e8c4324059821a 0x11542b285df10de 0x190c32086a5122a))) (q (q (w 0x1f243e58a85142a 0x203c15a84b70d12 0x1574277410b8182 0x12942558483074e) (w 0x16416f810b10c6 0x98c15181e5021a 0x274458182fd10e6 0x21d408d88710182)) (q (w 0x16643b831305ae 0x29c44308425159d 0x245443687e30c3a 0x15944d98873110e) (w 0x42e437887710ea 0x1a9421684291609 0x1eac3ed8233159e 0x8dc08585c914ee)))) (q (q (q (w 0x2174001817f0fda 0xb5c43a886910a6 0x21dc43785e110ae 0x18b2085c11b10e2) (w 0x4362cf858d043a 0x17cc418851f10cd 0x1874430411582e6 0x2b3c4368ce5022f)) (q (w 0x29dc56887ab021a 0x21c42f085c90f3e 0x269c2a6410d8236 0x2b3c4e387af0616) (w 0x21b430e886119ca 0x26cc439888703ca 0x1484291810d0aca 0x327443381771062))) (q (q (w 0x42c08a87ed046e 0x7b442b886f0bc2 0x21dc02c81e103d2 0x21d451481f70082) (w 0x46c16b82cd10e2 0xad4434885310ba 0x3aa020c0c1101e 0x317c43a887303ca)) (q (w 0x7a411481a50156 0x186c34f886b03c2 0x21b430a88710e82 0x1660208a5d0c3e) (w 0x219c1528a3915b9 0x33d42ac822f10c6 0x1024203823100fa 0xf7c20d83b9159e)))))) (q (q (q (q (q (w 0x1a5436484ad0e7a 0x2a42ce85a10b46 0x29dc3aa89f10f56 0x197c33085c90f46) (w 0x195c59a8873110e 0x21a4429885d10d6 0x21bc2f08a5d10b6 0x2a615a869f189a)) (q (w 0x1904353826316f1 0x1e7c53b8a810fb6 0x328a055c5670b92 0x219409f871f0372) (w 0x172c12083bf0fda 0x1f6c3998a77067e 0x83406886a70fce 0x274457f8b1b060e))) (q (q (w 0xad405480ab10e6 0x187c436874110b6 0x21bc2f0862110c2 0x297430a88710c36) (w 0x36411740a983ee 0x4fc3c288648157 0x1dac05581b90e3e 0x34435388310fb6)) (q (w 0xc7410681290896 0x274457f8b1b060e 0x21bc2f0874104de 0x36630a88710c36) (w 0xc1406b81290299 0xee41318bb7009a 0x190411e824100aa 0x29dc542833f0b8e)))) (q (q (q (w 0x1f9c3ed87330dea 0xc1c18e86a71062 0x203c15a886910a6 0x7dc2f0832f0182) (w 0x39404987ec809b 0x1efc2158a710e3e 0xa8432080f3045e 0xbf418085c304c6)) (q (w 0x3644398887009a 0x21bc30a887110b6 0x218430f886d0c36 0x1360548a5d0c42) (w 0x24c3f682410159 0x8bc215807d0e3e 0xc042e182a101e6 0x21c442d82b505fa))) (q (q (w 0x218430d886f0c2a 0x2b92054ca5d0c42 0x5ec39e886707be 0x1c7c25686c90016) (w 0x2fc34a85a10b46 0xa8411780b701aa 0x214c42e886b04da 0x21b452e82b510d2)) (q (w 0x216c0fb88710bc2 0x2fe28b889c815b 0x219409f813d0e3d 0x2ac09481b9017e) (w 0x83441880ad060a 0x19840548307063a 0x195c59a88730cbe 0x318c6268a29009a))))) (q (q (q (q (w 0x21bc436886100b2 0x1d0430f862110e2 0x297415a86150c36 0x301a026c69f0082) (w 0xc7c5144059896e 0x1eaa056c28b0153 0x24c3f680e50212 0x21c41e5842b0e3e)) (q (w 0xc04436861501e6 0x18840f4861f10c2 0x21ac13682a1034a 0x21dc056804114ba) (w 0xa344f240d5809a 0x7a40f781f11452 0x21dc05680d505fa 0x1060208a5d009a))) (q (q (w 0x7ec026c43710c5 0xacc06480e10e3e 0x30440782b505fe 0x21c416d887503a2) (w 0x218430f886d0c2a 0x1041698a5d0c42 0x221c62889e4815b 0x98c1378c4b10e6)) (q (w 0x186c15a81ef015a 0x21d430f886d0b3e 0x297430a887105b6 0x2aaa056c04105a6) (w 0x98c3048c4707fa 0xbf46218873110e 0xad40568c4d13a2 0x1d0430d819d033e)))) (q (q (q (w 0x21d430f886d0b3e 0x297430a887105b6 0x158a056c04105a6 0xefc5708ad309d6) (w 0xfcc285886508da 0x1acc1b0836507f2 0x218443785df0c12 0x21c443a886d0b3e)) (q (w 0x12dc1ba89ba81ab 0x14a44f8810681cb 0x11f4322846d0f82 0x3944318ae10896) (w 0x195c06a86b50a22 0xbd44398887188e 0x98c137826d0546 0xad462680ab045e))) (q (q (w 0x7440ce80c1101e 0x21843a0861b03ae 0x187c436859f0c42 0x185443882db10ea) (w 0x2b402082d314ba 0x1340fd8bde8157 0x7bc17982b301c2 0x21b443080ad0156)) (q (w 0x185430f862110e2 0xb4c16d8a5d10ea 0x203c15a804103a2 0x11d405840418182) (w 0x1360208a250182 0x28940f48441195a 0x11a2055c041052e 0x1ae4327883b0a02))))))) (q (q (q (q (q (q (w 0x2b617786690e82 0xb9c30f804d04fd 0xbf42e18275015a 0x3040558c630602) (w 0x21dc14b8341144a 0x502026c0410002 0x118c63686b90a7e 0x6144428b2d0c96)) (q (w 0x17c13f83dd192a 0x8bc13a861f0c42 0x318c18082fd0b86 0x289430a8aa9056a) (w 0x2ae14b8341068a 0x343c636855d193d 0x12b45b740ad8a22 0x172c3cf89a70d12))) (q (q (w 0x4941ee8201077e 0x18241fc83f3159a 0x3254056875b0bbe 0x30440782b518fe) (w 0x169432b886f009a 0x18541a0800110ee 0x2b60208297144a 0x16946218c010cf5)) (q (w 0x1d0c13980ac8163 0x7bc0f0887505f2 0x30453e81f10b4a 0x18541a0800110ee) (w 0x2b60208297144a 0x356261842f1369 0x5cc0bb87ed18da 0x2aa4060880f056a)))) (q (q (q (w 0x10414b8a250c2a 0x5043a08b7081e7 0x3445f54107944a 0x41c00380c90217) (w 0x3cc0f780ad05fe 0x2ac0f885a50cae 0x30453e880f009a 0x18541a0800110ee)) (q (w 0x10443a8297144a 0x3ce14680b0815b 0x2ac0f885a5015a 0x304407887514fa) (w 0xa5c1a08a250c2a 0x134020800110ee 0x17c0ac81408157 0x170c11786b90af2))) (q (q (w 0x7a458186690e82 0xb9c170844101b6 0xd041a28a250156 0x1040008877052e) (w 0x140a040ab809a 0x1ae42bc81c302b2 0x19a43a0861f0b86 0x110406d81e91606)) (q (w 0xa5c1a08a2505c2 0x134020800110ee 0xbba026c0ab03a2 0x7440268a7d1926) (w 0x18541a088770156 0x10414b8a250002 0x88c22340418182 0xa5c020800110ee))))) (q (q (q (q (w 0x140c1a9404d944a 0x2b630d85a48157 0xc5c30a804d1656 0x111c1258cb509da) (w 0xa5c020800110ee 0x4438f404d944a 0x120c34c41078016 0x1244653410d8ce6)) (q (w 0x162c27c855506da 0x1f044df8af513e2 0x21cc44386410f7e 0x8c412a8b7c822b) (w 0x29740d28871172e 0x21ac30f8bc10b62 0x134020869b0b3a 0x48c08a886c8247))) (q (q (w 0x1344e8869b0b3a 0x190208ac04104c6 0x2184542861d147e 0x2f342aa83bf0eee) (w 0x12c4378115095a 0x21941fe86b70cae 0x1cc41b588310156 0x98c439886b14f2)) (q (w 0x170c083812905fa 0xc044e882df0a22 0x456020804d021a 0x12c3bb88871539) (w 0xc040a180ab0aaa 0x98c02689d110e6 0x20c2091c51105fa 0x195c356812302b2)))) (q (q (q (w 0x10425683b10d2e 0x49a092c1150602 0x218c25a880f01ee 0x48c09f871f0942) (w 0x1ab40ac88310a8e 0x1a641d483b30cae 0x170c43681250d36 0x99c06289d105be)) (q (w 0x134086830105fa 0x4541b085510082 0x48e03a8180818b 0x187c52e8b9702b2) (w 0x3142d9869b09ca 0x1044358551022a 0x31618082fd009a 0x21bc44383bf05b9))) (q (q (w 0x21b420b804b10c2 0x16cc1d486570d5a 0x17c34d8699075e 0x21941a9814109c2) (w 0x219c29489070a7e 0x1044358511018a 0x98c02689d110e6 0x41c180812905fa)) (q (w 0xebc2b140c58b86 0x19cc35d84b1022b 0x2182092c69b0d72 0x29745388621135e) (w 0x76432084470f7e 0x17dc0d28871110e 0x10443586030bfa 0x177c1318873009a)))))) (q (q (q (q (q (w 0x29c44d7412d8b3a 0x190431087bf10c2 0x17e431b888714ba 0x16ec43881a5041e) (w 0x219c096836b0b6e 0x21ac34d859d024a 0x1344e888730082 0x170c08382fd04c6)) (q (w 0x177c35c86730cae 0x49643680c50d76 0x170c083845f14b9 0x4b40918b96825b) (w 0x218c3c58a3d10ca 0x21ac1b084d509ca 0x274443985c305fa 0x1ae41808129009a))) (q (q (w 0x20c42a884ad018a 0x145428d8abc8247 0x15642aa80550842 0x27c459b85c70b92) (w 0x1efc3e08a71155e 0x21c443788870c82 0xdac1ef85fd0bee 0x21a442e886b0246)) (q (w 0x41c17e826310e6 0x1ae433986570b86 0x21b406286bb0bbe 0x12b4418804d13a2) (w 0xe5420b4123824a 0x2954002805f10c2 0x1e8443788650282 0xfcc2fb83f910c6)))) (q (q (q (w 0x219c57284d109c2 0x21ac09284ad0246 0x1344e888730602 0x1aec2ef85c3020e) (w 0x1262091c86d018a 0x2d8422a886106ea 0xcc3e08863082e 0x1904070802b01fe)) (q (w 0xfe405288870562 0x21ac1f986030bee 0x496439804d0082 0x1a6a016c02d19ad) (w 0x105a096c3af075a 0x4243f641318706 0x8543d586370176 0x69443389af041e))) (q (q (w 0x16ec1d9811510e2 0x177c34d859d0b6e 0x4941b5812d005a 0x219418081390e3e) (w 0x195c4368123088a 0x274417e82630d76 0x19cc2e1810710d6 0x10402680c50d72)) (q (w 0x2d6c5ff86428213 0x12b45cf886308aa 0x41c439886b0212 0xc0409c871f024a) (w 0x48c22288650b86 0x1aec35c865710da 0x274417e8263018a 0x322427e4109809a))))) (q (q (q (q (w 0x4c443183b708aa 0x4b408488610fb2 0x1c7c092836b005a 0x48c222813910ca) (w 0x21cc020886b10da 0xbf4131804d13a2 0x170c08383010252 0x1ae433986570d76)) (q (w 0x31bc3f64109818a 0x46c5cb887100ea 0x219c30f8a5d10ae 0x16cc34d84ad15ca) (w 0x134020886b06d6 0xcc24e8390822b 0x2f040db82b10b36 0x17dc0d285750b6a))) (q (q (w 0x187408a83610c06 0x1aec33985df0212 0x170c08380c50d72 0x10443589d105fa) (w 0x187c32440c5809a 0x5d406f4109818a 0x244285840110ca 0xac38f806300ae)) (q (w 0x1ac41b5822f0c42 0x2f8c2dd81d90d5e 0x131c435869b0d32 0x32c08382f51706) (w 0x19240d882ab0562 0x31418d831f1452 0x15e0848041009a 0x10444e984d110cd)))) (q (q (q (w 0x1eac3da899b13e2 0x2443f6824109fe 0x186c01588610e3e 0x16740ec822f0c42) (w 0x131c438831710b6 0xaac15880cb1706 0xc7c51486490362 0x10402680c50636)) (q (w 0x37e02b84ad0212 0x33d443384d110c5 0x1d4c4f8840b13a6 0x109432087bf0f82) (w 0x24430d87ed110e 0x456256887300fa 0x48e26884e30205 0x1f044f889d310ce))) (q (q (w 0x93444387ed0c82 0x1c7c08a822f0c36 0x2e0c43984c710e2 0xaac13182b10196) (w 0xc7c51486490362 0x12b4084886d0636 0x37c34b865700ae 0x456062804d0082)) (q (w 0x1e2c4438cbd19d1 0x21cc07f861b10c6 0xac406580e11706 0x10402682ab04c6) (w 0x188408a8860824b 0x37c34b86b1024a 0x4244368057095a 0x28a40d882ab05ea))))))))) (q (q (q (q (q (q (q (w 0x31418d831f0c92 0x11e202bc04d0082 0x1045c182ab04ce 0x20c2062c057009a) (w 0x219c001851f010a 0x9bc228408594ba 0x37e08182ad19e6 0x1a5c04284d109c6)) (q (w 0x15c43b804d0082 0x37c34b41098e3e 0x19f206fc4d109c6 0x28a208ac26f04ce) (w 0x195c43b845101b2 0x1a5c595804d00ae 0x13406281090362 0x29415540c58082))) (q (q (w 0x121422881150346 0x21ac06280610d2e 0x31602b804d0082 0x6f4127811b14b9) (w 0x186444341098372 0x21940458cbd10c2 0x15742f985090fda 0x21cc256846b09ce)) (q (w 0x46c438885710c6 0x147c001412594ba 0x20c409284db10ce 0x21b41a382f5062a) (w 0x2dc51485b503b2 0x1841d88a5d0236 0xac407b80ff01c2 0x424155826704c6)))) (q (q (q (w 0x49602680410d1a 0x187c11780c717b9 0x4241558267024a 0x21dc0268041005a) (w 0x3141d8868d00ae 0x18ac05387aa818f 0x221c3f685e1084a 0x8bc30d809110de)) (q (w 0x167443685bf03b2 0x1340208b830762 0x16d451440a790e2 0x218430a80b7014e) (w 0x1a3402b88770c42 0xac4063871f018a 0x13402082ab04ce 0x29c0918084814f))) (q (q (w 0x21dc02680410562 0x29e063871f00ae 0x1a3402080bd14b9 0x1c205bc0c5014e) (w 0x185466e40718272 0x31405b868d0082 0x1632053c0a7009a 0x36433e40b793e6)) (q (w 0x195c59583631452 0x187c34d86990b7e 0x15c43b804d0082 0x104205ec0a70c2a) (w 0x190465787bf137e 0x195c33e888708fe 0x1a6443688610b3a 0x187c310861b0d36))))) (q (q (q (q (w 0x2e0c155887304c6 0x10405e819f0362 0x29c0838057009a 0xc0ba8562817b) (w 0x15bc28488650a2e 0x20c40268a5d1216 0xbd418a8c2308fe 0x2e0c1558b970cfa)) (q (w 0x67c5e081d503b2 0x15bc02b88770082 0x13405e8a5d1216 0x2bc43740c5814e) (w 0x185c4308087175a 0x122423f85bf0cd6 0x4543f6836306ca 0x2f6451682550462))) (q (q (w 0x21c40628a691452 0x215c08d856f1216 0x10405380bd14ba 0x15e02b8877009a) (w 0xc4421f81b71451 0x104435811b0626 0x9b404740a7809a 0x15e026804100ae)) (q (w 0x2a643b831b0151 0x1341368041011d 0x2be13682fc811f 0xc5409c803f14b9) (w 0x177c316403f809a 0x1f8c4378a710bba 0x79415d85190ae6 0x21b42cf88770c76)))) (q (q (q (w 0x13fa05ec05710ea 0x1594430858d13ba 0x21cc4dc867f0c32 0x167c3f68237017a) (w 0x2140db886d0be6 0x21dc4388a290a2e 0x192408d83130622 0x15c43a8a5d10ae)) (q (w 0xfc41881ab060e 0x1c7c09f886500ce 0x13415582ad0062 0x2f6182808f0082) (w 0x4a41838517196d 0x4fc432803f1062 0x23c15680310e3e 0x13415580bd060a))) (q (q (w 0x2f40d880a90082 0xfe02680410556 0x90411780910fd9 0x109417240a98462) (w 0x1f404887ed09fe 0xb042f28bb6817b 0x29dc19f85cd0b8e 0x13fc3db87ab0e66)) (q (w 0x2f4117824d0fda 0x15c43a886910a6 0x218402481c50432 0x1340d880a90c42) (w 0x1ec298850a817b 0x1ee117806b049a 0x104416380fb101d 0x1eac399899b067e)))))) (q (q (q (q (q (w 0x2443f684ff0f6e 0xedc1df886500f6 0x186c4378887017a 0x216c31088610152) (w 0x167c02681b11616 0x1ee02b887510da 0xb1c430888701c9 0x203c310861b10c6)) (q (w 0x1ec38f802301fe 0x23c02b887510da 0x1041588b0b10b6 0x21c430f804d0362) (w 0xc8418f81a50c2a 0x134137830710d6 0xac2011c03f05ea 0x10419580431972))) (q (q (w 0x99c137830700ae 0x21ba021c219009a 0x271c2ef85e10096 0x18c04887ed084a) (w 0x23c67788610152 0x2a6016871e80f7 0xc5403dc85b00f6 0xc1c020819d0086)) (q (w 0x21cc01181e510ee 0x1854438805704de 0x10e047804d007e 0x10c0d2831300f5) (w 0xc1c047804110d6 0x21cc01181e510ee 0x1854438805704de 0x115a021c04d007e)))) (q (q (q (w 0x8c4437807b8bc2 0x187c117861b10da 0x21d430a88710086 0x8c0f2887704c6) (w 0x13401f826f10e6 0x1854438404380ae 0x1efc4df858d0b3e 0x21b430d88870c82)) (q (w 0x79402181ab0376 0x98c02b88750046 0x13401f826f10e6 0x1eb450a82ba8047) (w 0x219411b84ff0a2e 0x18642bd87ed10c2 0x167c28c886f0be6 0x1c7c4368573010a))) (q (q (w 0x1340d581b5036e 0x21dc42b808f10ea 0x21c402b887303ca 0x329a021ca5d0236) (w 0x102a042c36d06ea 0x297c10f80bd99ca 0x1a1422584ad010a 0x266c54289a70c86)) (q (w 0x167c3ed87e1148a 0x190a042c11b10e2 0xedc22584091566 0x33940258509010e) (w 0x145c2ef88650be6 0x21415d86a70a22 0x215c439805710ea 0x218452e811b10e2))))) (q (q (q (q (w 0x21b430c82b11972 0x79443b804d0082 0x185c418805710e6 0x1fb411b89c6810b) (w 0x178442b85f319ca 0x31652e811b10e2 0x21840628cc50005 0x221c225886d0c3a)) (q (w 0x1f6c54286410c86 0x21443785e10d4e 0x21c441881a50086 0xc54189887703ca) (w 0x8c52e86490236 0x98c13782f510e6 0x15c026886b007e 0x167c28c4003860e))) (q (q (w 0x28a40db886d0047 0x46c189831110e2 0x19640d58307009a 0x8e32c8022807f) (w 0x10e0018a670099 0x15c43a859f0079 0x31600182fc810b 0x178448a84730391)) (q (w 0x2c41078c42818f 0x31c43b844701b3 0x29c43e487db136e 0x190462387bf150a) (w 0x214c42e886f110e 0x15c43a804110d2 0x13400189d110e6 0x21c406282630086)))) (q (q (q (w 0x2f2063c085003e 0x1284430808706da 0x215c2f488630c32 0x13443580751882) (w 0x23c083805710ea 0x112c1a384ad10e2 0x2a144d38643136e 0x1043d587af148a)) (q (w 0x2744439805710ea 0x98c021804d0006 0x31c00f8871018a 0x1041a3404390b6) (w 0x109443040bd8006 0x1d431887ed0c32 0x31c02180bd0462 0x314026886b10b6))) (q (q (w 0x10e042801f10e2 0x6b2063c61b14b9 0x2cfc2f280210d8e 0xb144df84570b1a) (w 0x311c3df833d0582 0x31c43788870c82 0x98c021833b065e 0x21400f8871018a)) (q (w 0x21d414a886910a6 0xc4e8887300ae 0x17c0544021809a 0x26aa021c04d0082) (w 0x2184342823119ca 0x167430e84b7068e 0x3dc431859b101e 0x6f415880ff0066))))))) (q (q (q (q (q (q (w 0xc02b88750082 0x216026802110da 0x45a054c0bd14b9 0x1f6c3b584fb077e) (w 0x36443b8517122a 0x4fc41888650152 0x2974042871f0272 0xc0413381290c3e)) (q (w 0x23c02b887505fa 0x21bc010886d10e6 0x13400189d10aea 0x7c43886170c4a) (w 0x26f2010c02110da 0x102403783e50736 0x291405980b50816 0x18b43db87ab0dc6))) (q (q (w 0x21840438cf719ca 0x71430b861910da 0x177c0ac81a51062 0x1ae442b87ed1522) (w 0x310403a80d90d6e 0x217443584470462 0x41c020886910a6 0x196c32e8657011e)) (q (w 0xbf4133830110ea 0x2744439802103ca 0x1894026800300ae 0x219422a877280df) (w 0x1c7c571813f10c6 0x8bc28881b9054e 0x36435c811110c2 0x195c04786210086)))) (q (q (q (w 0x21d42cf862504ce 0xbf4063888710de 0x1bc52e861f10da 0x21cc01081e50602) (w 0xc02b804d13a2 0x32438f4003807a 0xbe415582ad0062 0xc026804100ca)) (q (w 0x29c01f88748043 0x219a01ec87710e6 0x195c25680df0a9e 0xf44dc8651142e) (w 0x1c7c0f9886f0aee 0x21dc18382ad0062 0x6dc18a88310c92 0x29741888a2903aa))) (q (q (w 0x8417f82090452 0x10402682ab0006 0x21d467b8532807b 0x2c6c43080a70cf2) (w 0x203c43185d90c32 0x29bc07e80cd03ea 0x6dc436803d001a 0x46c18888711452)) (q (w 0x3841048a5d0c92 0xab417f81ab0452 0xc02680410556 0x1d41a7403d8042) (w 0x297408d8347040e 0x22a01fc2f30452 0x3fc4078863096e 0x1c7c436886108b6))))) (q (q (q (q (w 0x3840f986170c32 0x984438803f0562 0x310442b811b040e 0x1fb4136810704ce) (w 0xbcc020834700ea 0x134435803d0006 0xdb467283e08087 0x18742cd8861010e)) (q (w 0x21dc0f280eb10da 0x21c401f887303c2 0x9840ec88570462 0x9b408382671882) (w 0x21ac03a811b040e 0xc1798041068e 0x21d4021857510de 0x2c4026803d04de))) (q (q (w 0x99c13788750086 0xd1c103811b009a 0xc01e82f30082 0x6042a181628087) (w 0x16c08184d1173e 0x218202bc11f000a 0x1864431886d0116 0x1c7c0fa80ff0c2e)) (q (w 0x47c22880dd00ae 0x1a6c34b84ad090a 0x215c3f681d90086 0x81c620807504c2) (w 0x8408d834710e2 0x41c179826704de 0xfc15880e104da 0x1344358003007a)))) (q (q (q (w 0x143c43240438082 0x17342258455076e 0x1e345b0879d0932 0xdd42ce858b0f26) (w 0x94443886303be 0x21bc436886101fe 0x187c3108cc3034a 0x29740f481f10446)) (q (w 0xfc15880e10086 0x9b41798873020e 0x21ac010803d04de 0xc0f0804d0082) (w 0x8607e82ac8007 0xab415881b70349 0xfe1798346807b 0x10627c89eb0d51))) (q (q (w 0x1a6a021c4791215 0x16d402bc69708a2 0x32ac320406f85ce 0xb4416d837e810b) (w 0x187c2e981f4810f 0xc6c17f408b8416 0x1940348acc811f 0x3c0098810814f)) (q (w 0x2a641180091046 0x4c00780090e75 0x7a42e140bd92ce 0x4c004818e818b) (w 0xb4c1bf867e81bf 0x2424540e585ae 0x3ae4928013001e 0x250a083c6690d2d)))))) (q (q (q (q (w 0x1ada084c923077e 0x26543224117862e 0x3c4073881c824b 0x4c004888e81cf) (w 0x3a446640f1801e 0x232a073c0e7102a 0x3c2098c8d918f2 0x2439040f192aa)) (q (w 0x4ce4b1800f0026 0x142209ac0130dad 0x50e2318adb0226 0x5161d483b11321) (w 0x51e1d283ad1321 0x32c0c883d3195d 0x2044c886530b26 0xdac3e284891076))) (q (q (w 0x2aec0a18acd028a 0x536231850915b6 0x30620a7c2d70555 0xcc400141518b6a) (w 0x5b619b800282a7 0x5d62c285810d29 0x10241ba83bf12e5 0xd7c5d341ad8816)) (q (w 0x27420dac35706aa 0x12920e1c31303d6 0x17640fa41c98196 0x68c57341cb8e82) (w 0x75e0f8844483a7 0x1a620eecc6305e1 0x1db402041df89c6 0xd946064041942a)))) (q (q (q (w 0x79633486b883c7 0x218a0f3c4211659 0xcd443141ed81ce 0x15d42cd41f9919a) (w 0xa2421f41fd8c2e 0xec453c4205849e 0x41e515810703ca 0x162a109c2691601)) (q (w 0x17445aa421586e2 0x1964428421b8ce6 0x7a40d2421d909a 0x8ae0f78b50843f) (w 0x23ea116c139009d 0x824195423382a6 0xaea11bc2ff060a 0x257432c8455086a))) (q (w 0x2d3a11cc26304de 0x201a11ec64b0c9a 0x90663587f90842 0x4026833511c1) (w 0x2f641038b028003 0x10bc2598986809b 0x124c5570aaa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2064566),(1,30),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,13023964328121953026096),(14,1695936),(15,241),(16,968375087236792467),(17,309521584070648513799190446118),(19,129207314825355),(22,101167351849095),(29,9298172429181061095470),(30,8523422683936205406358),(31,869295895166189739),(32,1032515441575152628765896966170),(33,623997044361371742119478616244),(35,5050852365374812762992500056113287),(37,1090000867967975594),(38,106115221528730),(39,8412539549813128274074),(40,9298240000218438680622),(41,14056981996249687916592),(43,9298280542513306992820),(44,103367622207080622914215958),(48,133603012305031),(54,846774597890318483),(55,76171514204268461733347497),(56,824258249020907659),(57,869292596027170963),(58,8412584592956965920913),(59,123615100178952994481725446),(60,97867944616083),(61,2535600817009057893946719939739696),(63,2535581007247017775380336434397201),(64,1094495120471548039),(65,8966153548904489427118),(66,37783212025555599678210098),(67,1121521114201645228),(69,130307631440010),(70,9187487474335329288348),(71,139100369076378),(79,113261375783055),(80,1026919683100868776),(82,8412544060559849742471),(83,1094495120404078731),(84,810742502202212376),(85,8154375214669480820891),(86,9335151511560124752044),(87,103366375325843),(88,626472622208523650349258932396),(91,35063091988392191935791142),(94,1053941280395296874),(95,309519165923762284773637333018),(96,1515673),(98,103365838479507),(99,1925312),(105,8006783227888810475654),(106,36574286196927721115951121),(108,626472622208523650349258932401),(109,1089974476131958952),(111,68915929865476964667949194),(113,1491022),(114,623995229164649726271867469996),(115,963870386016215063),(117,927840490828922958),(119,12618090908207934595091),(120,1008905284121591904),(121,5132063722038993922395282962063532),(131,626472924476817976968210743453),(132,8265123242997524987979),(133,7932888166852115718278),(134,1139547609755197624),(136,76473708765672976156090523),(137,8412710711340798935190),(138,1135041810500346035),(139,139104597409985),(140,1135043461781430389),(141,1974465),(145,9187491977930661314694),(146,1562812299193499698),(150,136903225057464),(152,827014676003959742973000204302),(153,1035926881885814886),(154,8929251051358054056050),(161,8966144560948835467414),(162,1094502817254269129),(163,1094495120404390089),(164,1925302),(165,869298094524981417),(166,8966167083895043580058),(167,1121502422369714342),(168,1121523315305357481),(169,65),(171,1094498417932353582),(173,4340945744509329376183600873127950),(182,47),(186,16711983320),(189,4612172460519363936285),(194,12214476879),(196,480499473734255572127530993747382554083357),(197,1139540463198101697),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(208,7121289990348647784615),(210,1026921332368310440),(211,564559297457987292910505246854),(212,107214464712872),(214,827014676888993628745944915982),(215,76171477310752275358351477),(217,788223404620783751),(218,138555110088899),(223,574474002033400409435051335854),(224,123709353738286),(225,1094480824605450379),(228,972895731106341011),(229,124806113878154),(233,1116998273120706712),(235,1139539913039274141),(238,9150449853404628189336),(239,1121530462734844057),(241,8929237562002467578061),(242,1139547611231649980),(243,36574175471427284128694297),(246,963870386016665623),(250,1053937981860438154),(252,14362787926),(253,968374537145409671),(254,1089998668676251814),(256,14631223386),(258,5111783787408652626005323712716967),(265,1139544311555612853),(266,13208337187768711635017),(269,5132066197919072479645585781776598),(270,9298248970029465772060),(271,8412539554761400475816),(277,103365838348427),(278,8412539549813128274059),(281,16644571256),(282,116009685147786),(283,9298023803246062305434),(284,37222096006155430157567737596012585020),(286,1094503916228755635),(288,1080977169931051089),(292,106394622792065170369339409),(295,9187577558973266985127),(306,1585329197751664719),(314,1089971177462849682),(316,120960977617053),(317,2170413444786730120627591636467718),(319,15436529766),(320,130870499888155476302905364),(322,314458461093017578392584524678025190014990),(329,1121502422705234089),(331,1573046),(343,139104060145757),(348,1116976274834137143),(349,14020088512500852293692),(356,1135041812513841332),(357,2028399433919380983149711151349784),(373,7121271975400785174695),(374,9335174031210683580598),(422,103365838323851),(428,13577348635934797389872),(436,1139531116543705242),(439,13872496542763753201720),(443,100067303014454),(445,16308920494),(446,125903880405126),(447,124806650757288),(448,8966104026902922125513),(453,9150404751430072582169),(457,1035941177416278150),(465,36573806428446221117038606),(478,129204563075226),(485,56826339641450344322777230),(488,35063091988392191936053318),(491,981897982156300426),(493,1053963822531436699),(494,13825917006),(509,564558995337226366693441593478),(511,995390086119030925),(514,106115221545133),(522,255042247670909128711262617617),(527,34155069318466083049578510),(531,309519165923712745178675937294),(536,75264229494205887253414082),(537,8412728724089973891266),(540,37783396497493886268317721),(542,2341857306300423308321942664387048190721105942),(543,5111783787408652626005323712725159),(545,15704965226),(547,139101174431920),(550,1080992019110232231),(552,1135041812513890484),(553,873792346357121158),(555,2454458798891753094050231674617904),(556,1094498966211616915),(559,8117553796213009563823),(563,73450582456298422295117878),(564,981902380739747986),(565,1089988771796639890),(566,1089990970819895442),(581,927821796849270862),(582,41875732793879927379801613684080050376),(591,9150566931049000927325),(599,130307229155533),(613,8929151952371149840465),(614,8412692696941886718105),(617,12322888959833724805134),(619,105558351282222),(622,2535581007851665260734022372622370),(623,9187505488733100589209),(630,100067639132328),(639,13577312602188029493265),(667,9298249016208954138736),(676,1135030266232520860),(679,4612208489316382900253),(692,869296444452053116),(693,7084297404314104045593),(694,69520355895311878990446726),(695,1121530462130938039),(698,16242262243),(699,15705358563),(700,1099011914909573335),(712,2292177231887022950708860485246990),(722,9335151511563211866284),(723,599233709292125307270466224332),(727,1094493471136735379),(734,8412728729037172129949),(735,1080992019110232232),(736,1085473625686335657),(737,12617859219),(747,12215091228),(755,16912859260),(759,106115221553213),(761,15100919953),(765,101167352135815),(770,1135039063399416012),(772,1080994218401956012),(787,1139547607875846313),(788,3579078226249758515226),(793,76473708765689468830515373),(795,1121502422369697965),(819,14942159955973048975366),(821,128106997809320),(823,1139544311555875029),(829,1117027414004367540),(831,9298276039463032750258),(841,133605831155925),(868,15089887040847405711394),(872,3547423),(878,76473561182700541968744619),(879,3481873),(881,3547409),(884,9150593984535890436142),(896,129205234163866),(897,126034796609696959604080660),(898,4169450602750334599185),(903,1099011915244781735),(905,626472924476854022259917619404),(908,14942313105852063088706),(909,119861331779735),(912,1035908187906162790),(914,963853893275631759),(916,299615645461891783585207615510),(918,1089951383434608754),(919,1080944184179867760),(920,9335079443522806939842),(922,702641815480746012),(923,2028448957264014187361744988487686),(924,1116972981198831736),(925,1053922586415644778),(926,15052993570294320398402),(928,1859759),(930,284757342233196325944452268046),(931,136355885326525),(934,4464634540575601393744),(937,3481935),(940,1040450275608510665),(941,139104060408001),(944,34760196396652087829258262),(946,133603280724138),(949,3383643),(950,3416411),(959,1026940026280878283),(965,1103514963975757970),(968,1117027414004408500),(971,134705946468527),(973,279807093823638639888784769041),(974,3416427),(976,616567287988934789903635005634),(979,12765709898993713274909),(980,9150404799260976144438),(984,4169450606599229603919),(985,27808651518889292021841934),(989,3039591),(995,76171514204269013838307544),(998,977398780709625990),(999,1035943925054292115),(1003,5111781311830583937523975525310631),(1004,9187568539678377894089),(1007,12886393006),(1012,5111783787408652626005325860470984),(1015,2535600817009057893944520178597948),(1019,8633945521841614766254),(1023,8265069165717538734161),(1032,684627416971264024),(1036,972895731106586831),(1040,1117015863091470423),(1044,9150666047626010296409),(1049,9335169527061367455961),(1053,133605831188693),(1057,1135030266030686301),(1066,981878737481195666),(1071,7261830578286269596016752739024902),(1085,8043627190734315208842),(1087,819735405792378934),(1089,864771402066083904),(1090,118211594018951),(1092,963869287847886934),(1094,981864992377716826),(1095,1008886590141939808),(1099,1562792506373488654),(1100,1094492920239800467),(1105,1135006073687965820),(1151,8265123215508995563547),(1152,963850593868234838),(1155,9335079445721964413122),(1156,104576695564619044209549341),(1157,1121523865061171383),(1162,114852565094406983399596124),(1178,972895730502123655),(1182,9298249001915302977622),(1224,1094495120471548102),(1226,3039579),(1228,1612398074985767010),(1229,3383655),(1230,9150621011627119288416),(1231,783720353071489158),(1232,103366039625875),(1234,1117015867252736089),(1235,3449209),(1236,3088753),(1240,4464634536726975152184),(1241,9298276039463032791223),(1242,4464634536726706651192),(1243,13872496542763753201752),(1244,623996742166819328860989325481),(1247,3481959),(1248,69519986937908557633470598),(1249,1080981022584717456),(1250,1094495670428688586),(1251,37783212016548399215509552),(1253,616563661100750440629039333570),(1256,133603280740522),(1257,1585329197751664657),(1258,309519165923762284772831928334),(1259,8412683683694915035271),(1260,1094481374092542086),(1261,810743601982406702),(1264,36574175493949131160223792),(1265,309521583996834513706558095408),(1266,9335151508261589835914),(1267,8154325639884241059904),(1268,103914385932352),(1270,3121505),(1271,3121523),(1272,3514721),(1274,2892123),(1275,1134987379708313724),(1277,14765744323),(1278,3449175),(1279,1544751716363321358),(1281,3383639),(1282,3088727),(1283,1612380482799722594),(1285,828762948696940713),(1286,8486321992267675230262),(1287,139104060186717),(1288,9150593984536427307062),(1289,2892119),(1290,3416445),(1293,9298028306845622304814),(1294,8966171562752638926986),(1295,16980418748),(1296,299616552599090951114170499154),(1298,1491118),(1299,1860030631871299598),(1301,1139547611231617208),(1302,106115221569709),(1303,133606032556210),(1304,139101174382746),(1305,12617924747),(1306,8264911540831501680686),(1307,6752183951195412414550),(1310,34760196392146838866862106),(1312,1139547611231699122),(1314,3383631),(1315,3579082724901046706193),(1316,27808651554922487624187926),(1318,2744607),(1322,284758853980834210783664201807),(1326,1573038),(1328,783706608773414958),(1329,16309330130),(1330,1035923583082487942),(1332,106115154485418),(1333,16711983288),(1334,101167351906451),(1335,101167351931027),(1336,3481969),(1337,9298023808193931911324),(1339,3383659),(1340,9335079443521531822237),(1341,824252201505603735),(1342,1116994424628682904),(1345,1008926723457351824),(1346,3383667),(1349,73148055835491134084399250),(1350,12416622746),(1351,37783396497499936803749944),(1354,16616688715103144019930474951534026758),(1355,3416435),(1356,873796744135131270),(1361,14020088509751603503133),(1362,299615645461932318731236999185),(1363,13872496541113814548536),(1364,16107618416),(1367,3481963),(1370,37783396461465089517789209),(1372,9150688575525389566132),(1373,14698438810),(1376,1053940181017772170),(1377,139104597278913),(1378,14020088508102268911676),(1380,8929206035155875692742),(1381,9150449786876590481433),(1382,1094495120404332698),(1384,3449191),(1386,12322888955985366491143),(1387,118211594215559),(1389,120410617782426),(1390,8412728726839155589314),(1392,8486470663288824971407),(1393,8486470663288824971398),(1394,9187505493132019597506),(1397,13872496542762007986201),(1398,9002983991055238496320),(1400,7084382990303103352984),(1401,75264635363109006095352008),(1402,3514715),(1406,133602945056918),(1407,133602945089690),(1408,1139544311555596466),(1409,106114483306650),(1413,139101174317210),(1414,3579082729849721864214),(1415,1094498968963555482),(1416,1139544861244612796),(1417,1121530462063894697),(1418,136905573990569),(1419,968375087236792473),(1420,14020088509751939129404),(1421,133605831098551),(1425,13356005721448725102666),(1426,623996742240588306150480822446),(1428,104576031414278396255133725),(1429,16443154602),(1430,36574175471427284195803161),(1433,120409141166237),(1434,134156727894199),(1436,1589814654229102662),(1437,3579064711052628934726),(1439,13208413754460270772294),(1440,1094503914349478027),(1441,134156727763127),(1442,1585333595798208537),(1443,1035925232752582790),(1444,614085967264501865862003212471),(1446,139104530219189),(1449,129205234016395),(1451,309519165923820841466545766479),(1457,15100919961),(1460,6420115518126182506542),(1461,129205569691802),(1464,1094498968963571890),(1465,120410617757835),(1466,70730278001249820706291850),(1471,69521204589670402503540930),(1472,1585329197751697487),(1473,133603012305062),(1474,616567892894588977933727752392),(1475,1121520017039089872),(1477,264946674421302464850402918414),(1478,8486331036855090659496),(1481,1585329197751697425),(1482,1094498968963571893),(1483,1121502422705299632),(1484,869295345343209638),(1485,37783212016548400826384464),(1486,136905573728345),(1487,9187505488733838868674),(1488,1094492919233298567),(1490,4125982265370929530853476849990690563553026098),(1491,9298276039463033012434),(1492,76171514204260216671240372),(1494,8634067138824709456076),(1495,139104932823221),(1496,1089974476131958954),(1499,247603725590029681966163705866),(1501,100616455241875),(1503,1121523865061089449),(1504,1121523315305275561),(1506,1040432681274695830),(1509,1080994218401956011),(1510,3579078226249221644314),(1512,1094503914685259949),(1513,130306826453197),(1514,69823878766432928203858114),(1515,133603280740506),(1516,106115221553325),(1517,8966153548904489402536),(1520,11252964273515818975266),(1522,95667310641286),(1523,1139544861915447469),(1524,76473561110659443088392348),(1527,8265136760399987286172),(1528,139101174382762),(1532,133602072543379),(1533,1860043827621675046),(1534,15369437304),(1537,1589832797848731696),(1538,4169432588351825117201),(1539,12618090910408166268950),(1540,12618090910408166268998),(1541,8965991421514980868230),(1543,132504104665261),(1545,101167352037427),(1546,1139544311153000629),(1547,1089988771796639923),(1549,1139544858761240749),(1551,128107534688406),(1552,9187577545776375971992),(1553,134706416558269),(1554,5030636812392518036413970671386770),(1555,1139547611231699154),(1556,73148092724470731120984203),(1557,120410080493661),(1558,1080994218401956017),(1560,13651113095330943262770),(1561,1139547611231699127),(1564,170157800514327138535910292742315400511517),(1566,139101173817437),(1568,564559297937638673671957897362),(1569,9335169527061367193780),(1570,55012618834602977764950150),(1571,36574286205938771480215602),(1575,8486466149785069477952),(1578,864790096045736000),(1579,7084360468456138932288),(1580,105564861153344),(1581,105564861235264),(1582,1892544),(1584,105564861186112),(1585,12416622762),(1586,9335142472474495918250),(1587,100067302817846),(1588,833262149740863630),(1590,15033876576),(1592,1099011912761753775),(1594,36574175471427282584936465),(1595,9150454355355390812312),(1597,8634062630277010899082),(1601,9298248963432396005392),(1602,8929205985121787617370),(1603,37783396492990289057087513),(1606,1974499),(1608,1139547611231781052),(1611,1135028616763613340),(1613,7121262966551994556588),(1614,36574175493945280184918033),(1615,7969961829223346929810),(1618,15385147569556775780426),(1623,70428415467721786926940354),(1624,1873554626503786534),(1625,828762948495392911),(1626,1139516820946280621),(1633,7158183473546855112838),(1634,9298167934925336166493),(1638,1139516820879220912),(1639,869298094457921712),(1640,616567892451844588970341572791),(1641,7121276478999942758446),(1642,69521204589668203077222534),(1646,75264635363083714307678375),(1649,34155954870290006558760982),(1651,9298276032309361516649),(1654,8560262133286209257536),(1662,9150675058121249792105),(1663,69521647212432485109850214),(1664,69520060747404500412448832),(1665,1116991675178483832),(1666,7121276479000144109688),(1667,911200038324734293855363924016),(1668,37783101309056312416796689),(1669,12765628834200420999194),(1670,15237492543926395592746),(1671,4464634536726974890009),(1672,1103500670391722134),(1673,103366039675027),(1674,103365502689419),(1675,846778447053537447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95e0af815905fd 0x139a134cc230d31 0x1a6434b84830762 0xae41c588148507) (w 0xae456588168533 0x39c076880e8537 0x3c06f40ed891e 0x3c0a040df8352)) (q (w 0x2fec3bb429d8026 0x96412f80a0853f 0x4d64b5813484b3 0x2e0212fc18d0555) (w 0x253215bc4211806 0x1ff215cc9890a26 0x253215ec80d0a26 0x2e3215fc84b025e))) (q (q (w 0x1c0a042c1834a 0x69404742c5800a 0xa2405042c7801e 0x97e0c8825e859f) (w 0x63a16ec26d1a25 0xb7e17e8a330bf6 0x24aa172c1150d31 0x1cd2173c9290bc2)) (q (w 0xc2600780090026 0x3c00480130e5d 0x260c289894a8617 0xc6618f8c54861f) (w 0xc12197c31f0141 0x81c06f4333827e 0x2c412e80a08673 0x169212ec317143e)))) (q (q (q (w 0x98219ec1a3064a 0x14219fc19f0346 0x5b402843418236 0x3c004888c8693) (w 0x25a4185434b8026 0x206c261892e8617 0xd2e4a3834a869f 0x6941a9c0df17e1)) (q (w 0x130c4c74371943e 0x147c4274373905e 0x2e0c0214379931e 0xb4c0cf81cf03b2) (w 0xd3c21088288707 0xd3e2a885550aae 0x20f44908a3d1259 0x6244a74389923e))) (q (q (w 0x21044a9888b129a 0x249a0c4c90312a2 0x24bc3fc892b18ea 0xb9c355438b9036) (w 0x24f435442e79262 0x2821c7c941127e 0x284520439197fa 0x2c6c2ec8a1c872b)) (q (w 0x343e780c917f2 0x18415681b70206 0x2f421cbc26f1706 0x1d45c643998626) (w 0xbfc1b48c168737 0x9e609d853504f2 0xac4255803515c5 0xe7624e859a86d3))))) (q (q (q (q (w 0xe7e16680a101c9 0x2e621d0c36509dd 0x3921d2c19f0fae 0x16642bb40e5859a) (w 0x2bf416b89b30753 0x64a1d6c26f055a 0x1fda1d7c0fd01fe 0x309430243b384ce)) (q (w 0xd8c1d88ba88777 0x2e3413380430b7e 0x26dc4b143c185ae 0xc2c68181a5035e) (w 0x140416243c384ce 0x240d343c582b2 0x16920d3c00f0352 0xca45f343c79836))) (q (q (w 0x12ac1d384ee8793 0x73c1a343cf894a 0x2eb21e9c2ab171a 0x1aec33d860308fe) (w 0x2ae41e443d58d72 0x19ea1e4c3290bf2 0x63a1ecc7911a22 0xd543e782d300c2)) (q (w 0x17641098b1b01be 0x19450f86230732 0xc5c4e8826f05fe 0x1d6c1e2818e8427) (w 0xf6408986b8878b 0x96e12d839a8227 0xab415881cf0349 0xe6e18b8a1f088e)))) (q (q (q (w 0xbfc10580d10789 0x9bc0e189d11636 0x83c13043c5862e 0xcfc1478b9687bf) (w 0xd601a8a6487c3 0x26144be85371861 0xf9632c8b1887c7 0x19fa1f3c1791015)) (q (w 0x9bc5c183b30b32 0x147c48a43e98c2e 0x1cbc39687350e76 0x211418443ed93ee) (w 0xfbe259854e8613 0x25dc42389370cb2 0x56458543f992f6 0x287c60782c08803))) (q (q (w 0x47c1cd42c1862e 0x212a203c2d51216 0xe7a208c7eb085e 0xb4c16b81b50332) (w 0x6bc687439f86fa 0x27da20cc0a91a06 0x1cb44088739190e 0xf6e1f883da8837)) (q (w 0x3b20a6c5810299 0x258c67f40ed852a 0xf260d183c8883b 0x1ba214c0cb1341) (w 0x5b401d406f833e 0x10ae0d186328077 0x10a0c3c187176d 0xc8413c404385ae)))))) (q (q (q (q (q (w 0x2ae055830084f3 0x26e2216ca6b087d 0x29ac1024435833e 0x6264a28188840b) (w 0x30a2175c2cd05d5 0x1784551443780c6 0xc2c45181af0612 0xf8c4ba443b817a)) (q (w 0xd945ba43e3930e 0x10fe63d846b08fa 0x1106442802f1515 0x5c39c8c9d0e5d) (w 0x82c06f44459022 0x24ec51e884a889f 0xd4a22dc985129a 0x167c60243538142))) (q (q (w 0xc9419f8cce88bb 0x118610381f4867f 0x248c4a181090e89 0x1a142c4863e8213) (w 0x280c54289a71812 0x11be22a87db0fc2 0x2f6a239c2d3088d 0x9bc1cc80e5072e)) (q (w 0x97423943978c2e 0x2c2c17f844f0416 0x97618b8c43143e 0x158c283840f1759) (w 0x2c443c8878b095e 0xc5c6218529027a 0xaca207c3b304ba 0x5406483c50752)))) (q (q (q (w 0x82c3ad85290282 0x274417f806503ea 0x1d6a1d4c31704de 0x78e29481e3185a) (w 0xd62029c0531229 0x9b4039447394e2 0xc8c1938d0280e7 0xc4c1888d028647)) (q (w 0xc4c1888134864f 0x4c0c6814e88eb 0x6a41c88009001e 0x29ac34083110706) (w 0x10a009c20d05ae 0x134a1c1c19f03b2 0xfa40414477884a 0xcc2cd88b888f3))) (q (q (w 0x9b4131810308ae 0x178415582b116c6 0x14446088bb0cb2 0x73c0ec88bf117a) (w 0x67c118824b1436 0x25e20cfc57505a6 0xb9c1c784d307f2 0x1ddc3bc8a45142a)) (q (w 0x250a173c2410aae 0x257c4b089330472 0x27421b884305ce 0x1f4016810302f2) (w 0xbcc17a8621045e 0xaac158826d062a 0xd1c18380510362 0x5e6169816d033e))))) (q (q (q (q (w 0x6ac11ccc130109 0x8c32c85e10ace 0x230445d88c31172 0x40a173c8bf117a) (w 0xbcc065822f005a 0xb9c0d882ab0562 0xd1c183817902fa 0x5e6169816d033e)) (q (w 0x31ec50180591161 0x204c35380050fb6 0x19642f0810308d6 0x230c45781c116c6) (w 0x22f402888c11176 0x32c070861f117e 0xaac158861d05ea 0xd1c1838179036e))) (q (q (w 0x5e6169816d033e 0x67e1ac89a9136d 0x25744ac810912ad 0x4bc4ff41099266) (w 0xfe630d8050871f 0xdd40448425144d 0x186434288ad0f92 0x215c32c859f096e)) (q (w 0x22bc3f888b91026 0x22fc45e88c11186 0xfe40be817f0c36 0x5e430b817902da) (w 0xfe620c80f082f3 0x12cc2374419856a 0x6bc09a834b0876 0xd2e122841d1112)))) (q (q (q (w 0x107615480f510f5 0x694133834b12a9 0x7bc20e434b848a 0xd2e1a582fd0442) (w 0x202c124842f0035 0x24fc4c789871302 0x210c1a5801b92be 0xd140c0823104a2)) (q (w 0x88c17e424984a2 0x1dec4d383c30697 0x258a20ec9a50aaa 0x25c44b5896900f6) (w 0x1ee13181a50232 0x8c420e830f0696 0x178432c819e8233 0x25744ad895912ae))) (q (q (w 0x8c44d2811912c2 0x2604684880a8233 0x4644af898f130e 0x944124816f134a) (w 0x6b208cc231048a 0x1ddc0c4893d148a 0x15544d8845b0842 0xbec09481090712)) (q (w 0x18141ae819904da 0x2e40488093042e 0x7a41e5807d012a 0x6264d28843056a) (w 0x20b44a880e90ec1 0x262c4af893f10ea 0x210c0c084190312 0x25da0c4c2d5134a))))))) (q (q (q (q (q (q (w 0x14dc552897b0cb2 0x2a2124c9b11906 0x3560d7830b01aa 0x1a2c673865919f9) (w 0x10bc3bd89b5134e 0x92415e82b913a6 0x11542b38a208493 0x25644ab89430cb2)) (q (w 0x2584499895d12b6 0x144c58642498492 0x20b44a8845501d2 0x257c49f898f10ea) (w 0x6240b982491316 0xd1c15a82d5134a 0x1440bc8119199e 0x1ec4b3411982da))) (q (q (w 0x4ec17f807b834a 0x94412282310302 0x4f407b83ec8313 0x29a417f82a903de) (w 0x269c21d83c305d6 0x9143bc877b142a 0x2032124c16f068e 0x104428f898913a6)) (q (w 0x94412485550ab2 0x2e6a124c16f068e 0x17842cf851f085e 0x24e449b883f0ff6) (w 0x12cc49e89411276 0x5bc1a382510492 0x28d407b82a88493 0xbfc17e82eb027a)))) (q (q (q (w 0x9244aa80f1034a 0x6240288347048a 0x1441a3811902f2 0x5bc410418982da) (w 0x6c2f083790e0a 0x263c4c389811016 0x9440c4895f127e 0x5b402883470462)) (q (w 0x35440080de8037 0x62609d830103d2 0x106a124c2b50302 0x3141e580910126) (w 0xb3415a841903d2 0x10e418442b985aa 0xaf60d788a30152 0xf2c04880930331))) (q (q (w 0x27ec15e81e9018a 0xb3415a82b90a22 0xb34124817305aa 0xbf2124c2d5068a) (w 0x159c623826303d2 0x25644ab8659133a 0x3c44b0895d12b6 0x92616682b50492)) (q (w 0x4ec0cc80930301 0x3141e58301027e 0x2464681819983d2 0xb341a282d50492) (w 0x1440bc81190036 0x5b4028861f02da 0x6e0b680510c36 0xd1c3e8823108e5))))) (q (q (q (q (w 0xec2f084b7136e 0x22bc45c88130cb2 0x22f446088bb1186 0x3241544119917e) (w 0xbfc11081ef0282 0x1ec1a5424985fa 0xec1a384050462 0x5f40bc816d0232)) (q (w 0x6941a542b98036 0xec4b68347080a 0x5e40b681190572 0x22b208cc01b02fa) (w 0x2dac0948619082a 0x22e4409826101d2 0x204c25b88af0fe2 0xc1a3861b115e))) (q (q (w 0x46430d88c10076 0x5fc0be817902da 0x4a403f41198036 0x81c30e8b03115a) (w 0x22ec46187f104c2 0xec1a380e90462 0x22bc4098857117a 0x5fc08c86170c3e)) (q (w 0x5e40b6801b02fa 0x6bc1f788a28037 0xc4c07883091112 0x1fe18383150622) (w 0x5ec5c983e71041 0x213c35587e513e2 0xc8c4c7895f06f2 0x263c4c389810bc2)))) (q (q (q (w 0x186c183807f127e 0x6c0bc816d00a2 0x269c4db813280ff 0x178425b86a70fc2) (w 0x6bc451830b0152 0xc4418980bd1112 0x276a08cc327060e 0x46418883130c36)) (q (w 0xc4418989da8233 0x5f408c861f02f7 0x5b40bc801b00fe 0x145c10e401b8236) (w 0x1a9c64286ab0d4e 0x46615e80f080ff 0xec21a83e91719 0x1441378b63072e))) (q (q (w 0x19fc1758b8282f3 0x5e43a089b3043b 0x5e600d816d04de 0x26cc30a83a51719) (w 0x5e4307857704de 0x6e0bc86110036 0x98c4cd8a070555 0x178431684570f56)) (q (w 0x22ec2cf86590ace 0x230446188b9117e 0x8c41a2816d117a 0x25841f2895882f3) (w 0xb9a15cc95d12b6 0x14401d82e78bde 0x1a12187c17902da 0x269c05a8687021e)))))) (q (q (q (q (q (w 0x13fc3db87af0dc6 0x12f43f7410f884a 0x2e6a191c6590a42 0x65426e87190a46) (w 0x1dc070816a832b 0x29141318ad5055a 0x1f2439e86d10502 0x2a3c34385eb0faa)) (q (w 0xc8c0ca82c301ae 0x8ec11f8347060e 0x2241d1810f0462 0x5fc41a87f1084a) (w 0x22a443c88b502ee 0x14442b86590b3e 0xec46188bf117a 0x230440988b9115a))) (q (q (w 0xc3c30c816d00a2 0x15dc1d9867e80ef 0x104658428184de 0x230c45c85170b3e) (w 0x20d445888bd1182 0x1594094813f02da 0x19fc5a08139060e 0x15b40c681ab068e)) (q (w 0x1845c184790042 0x6d4140839901ca 0x10600d807704de 0x1de1a8835f1691) (w 0x29a417e807b1a05 0xd0c12582310446 0x178455a40e5880a 0x27dc408872f0503)))) (q (q (q (w 0x6cc04887350e76 0x1ec17981b1045e 0xc22187c30704da 0xc2c184c0a90502) (w 0xaac0d880bd1146 0x1f8a187c307061e 0x256415c85e108e6 0xc3c4ad895712c2)) (q (w 0xa0440842b9860e 0x8bc04887350e76 0x2f2140c1b10366 0xbcc14043098612) (w 0xc240d882ab04da 0x19745f04281860e 0x7140ff874d0486 0x24c445187b10842))) (q (q (w 0x22844b7837319ce 0x86419d8281131a 0x28e05183150622 0x14dc42588290a9d) (w 0xc5418380a31312 0x17840d882388147 0x256407886590ace 0x25744ad895712c2)) (q (w 0xc4418382b90146 0x27b41a740a3862a 0x261c4c08379158a 0x604051895f131e) (w 0x3941a38307062a 0x28e02084050c42 0x1fa072c0e50081 0x1fe2f08ac51856))))) (q (q (q (q (w 0xd6449384251005 0x1fc3f18a710c5e 0x167c08741ff8bc2 0x209c49488050cb2) (w 0x18c0ff897f12e6 0x8bc03e802d013a 0xbd403d82f30362 0x258c007407b860e)) (q (w 0x2f409a825f0046 0xaac0d581b10352 0x2120d4c1fb0042 0x18ac26586590ace) (w 0x2dca042c5e10b3e 0x242432189490896 0x25dc49388470cb2 0x1dac5428a71010a))) (q (q (w 0x1fe03f87db0fc6 0x35c34387030f95 0x8ec11f81950586 0x167c1d18323084a) (w 0x24a442488050cb2 0x24344b28973104e 0x18c03f897f112a 0x8bc07f807d013a)) (q (w 0x258a042c0030562 0x2f409a81a50046 0x1ec04281ab0362 0x6a413182f505e6) (w 0x2a5203dc3070c42 0x5ac0598ad50256 0x197436886e3148a 0x18c408787b70f56)))) (q (q (q (w 0x2e2a042c089084a 0x1c4442f409d825e 0x5ac56a812b0cce 0x1efc3688753137e) (w 0x2dcc22586450f86 0x224031809d12a6 0x24c41178049084a 0xbcc07080ff1532)) (q (w 0xaac158862104c6 0x228c2b381c50362 0x25ec6738851101a 0x228448d891d1306) (w 0x86414a807b131a 0x30ac15f407b8006 0x1b443ed816b0d52 0x2243e18a8500c6))) (q (q (w 0x24ac1f1822f0e5e 0xbd417980e101fe 0xac4310826304da 0x201c18581b10556) (w 0xc03d89890a6e 0x27bc562407b860e 0x142c22585110c8a 0x18c04e895116e6)) (q (w 0x24bc11784250112 0xbcc07080ff1532 0xac4310826305ea 0x213c2b381b10556) (w 0x25e419389811016 0x262c48c898f130e 0xd1c183831100f6 0x28c0bf817701ca)))))))) (q (q (q (q (q (q (q (w 0x10420280030036 0x3c426189e280f7 0x286c05e830b0152 0x8c41228d011a0a) (w 0xb3415a82190676 0x6243fe40a385a6 0xaf406a851302e6 0x85a054c0f107f2)) (q (w 0x55409d82a30776 0x6040398b0305fa 0x664564407383d2 0xd941ae839309de) (w 0x24c10b860506c2 0xf2c03980950172 0xb3415a80a903d2 0x2a601d80a305a6))) (q (q (w 0x2e618983150231 0x10841e580951261 0x228c59681e900e6 0x25844c4897b105e) (w 0xb3415a80b90152 0x2a601d80a305a6 0x24bc1a789f51651 0x25424f8951109e)) (q (w 0x1cc0cc83cb02e6 0xc9c4c08d0303d2 0x2a44af8919131e 0xb34169803b0146) (w 0x10400d800300f6 0x26cc137821c80e7 0x10430d857700e6 0x5e40b682e68083)))) (q (q (q (w 0x10416a8b1704de 0x159c05b40738036 0x6bc0d289630b3e 0x340c05e81350616) (w 0x98c03984050362 0x3ec15881ab04ce 0x10416a8b1704de 0x5f41a440738036)) (q (w 0x10602080730c36 0x1560e38055030d 0x20944018c9d12ad 0x1ce0b7817302ee) (w 0x1484291830d1871 0x178420f8053138e 0xa12029c4250cb2 0x14c1188347060e))) (q (q (w 0x19642f081c5036e 0x16ac029407b884a 0x5ec1a38231021e 0x215c3f8808900f6) (w 0x2d8c0bf86591026 0x22d443c88a9115a 0x22ec0288835117e 0x185c2ba861d02da)) (q (w 0x142029c5e70082 0xee029816d0076 0x187c01d816d1179 0x70c1cf403b8082) (w 0x3fc07e867f06fe 0xeb41d283b307d2 0xec30b826f0c3e 0xd2200dc01b0082))))) (q (q (q (q (w 0xdaa00dc01b02ee 0x187c00d403b8eb2 0x5b4460401b8082 0x46c020861f0036) (w 0x171c02a85c88037 0x1f244cd8a770b1a 0x311c34589e10cba 0x2fc44098263096e)) (q (w 0x177c22782b505aa 0x159c0ce81f717b2 0x22ec0588c4301b2 0x22d418b8a1f0766) (w 0x230445e859f117e 0x1ba467188b28083 0x7140424053915e 0x20d440987f104c2))) (q (q (w 0x14c0bb817d02fe 0x22b41cd80e10006 0x22a443c88b50c32 0x230445e859f117e) (w 0xf2466983470462 0xc5c0b688af0082 0x1060b688b90036 0x2fc415181110225)) (q (w 0x6745ec8603089e 0x9740588c4301b2 0x14e18b8a1f0766 0x6045a98445111d) (w 0x1fc42cf808480ab 0x204c4568857106a 0x21e445488b9117e 0x5b445e88c1116a)))) (q (q (q (w 0x1541308177038a 0x96c19f8c430bbe 0x38407d80ff01fa 0x287c11883450736) (w 0x14c30c83c9062e 0xdc202ac01b0082 0x1542238ccf05a6 0xc5c02080530792)) (q (w 0xd541e240418036 0x15dc0fa8b1b00ab 0x84c17f80650c32 0xc5c020826f13a2) (w 0xb3416040418036 0xc5c2e0842b06e2 0x19402a81f480f7 0x27442bb82ff0caa))) (q (q (w 0x10403d860f04de 0x29a2020c01b062e 0x15618b80d90446 0x25f44958a551299) (w 0x1e6c497407b9276 0x67c4c089511016 0x21403d8984810b 0x25e4039897480f7)) (q (w 0x1aec2ef862100f6 0x26940c0827902b2 0xf1c32b82510462 0x12cc22e4073862e) (w 0x1cbc3908739002e 0x1cc07b8901146a 0x78412882310432 0xaa40648a6903de)))))) (q (q (q (q (q (w 0x364047834505d6 0x1041258245034a 0x5e00d8317143e 0x14a42d38bd30d75) (w 0x5c0bb824903c6 0x19dc15480c90f16 0xf1c0d2808f05d6 0xd14122824b01b2)) (q (w 0x6c0208317143e 0x122c2cf87b0802f 0x1cbc3908739111e 0x24fc0d6895080e7) (w 0x195c3bb89b5148a 0xe2c12086b90ab2 0x6640c0810902b2 0x2694039800b0126))) (q (q (w 0x17c03e80c5056a 0x50429483d480e7 0x17c310807302ee 0x177c22780c50796) (w 0xb4c621837104ba 0x5c2238ccf05aa 0x10400d8317143e 0xa8c0888ae0802f)) (q (w 0x9742278bf10796 0x111c66782d31886 0xc5c50f862100aa 0x10430d80170c36) (w 0x2e641b840178036 0x15dc580822903d2 0x5c30d826f13a2 0x6c18b80410c2a)))) (q (q (q (w 0x1065058b8c802f 0x2cea02ac38f00b1 0x1b2439e836d0772 0x16a432e865b0b36) (w 0x26d4150859d0b56 0xad45f884210f62 0x1ba445988ad117e 0x21e445488bd1176)) (q (w 0x7dc10588c1116a 0x2c40b685df088e 0x15d40298c4301b2 0x187430b83b3062e) (w 0x204a02cc0170036 0x5b446088b31a1e 0x195c28882b505aa 0x7d44f2875b145a))) (q (q (w 0x274417f80650116 0x185c18b805904de 0x15202cc01b002e 0x1fc445880e90112) (w 0x22fc41a881310ae 0x22bc20788c1115a 0xea430e805302da 0x5dc00d80170c2e)) (q (w 0x187c02c817f02fa 0x14e00b8611002e 0xbf2010c26d0041 0x37a02ac2ab0442) (w 0xd5403b405983d2 0x69402a407386b6 0x194c24283ce80ab 0x11942d7827101fa))))) (q (q (q (q (w 0x1ee0298a5c80ef 0x2caa042c31d05f5 0x26cc33f8b830452 0x6d4137874118e2) (w 0x9bc4e08afc8117 0x17843d884d6812b 0x23d426180a38b3e 0x205c47988f711fa)) (q (w 0x86430d80030662 0x2972054c05300f6 0x28c47a40b78116 0x8640a988f311fa) (w 0x54c47b40a38c36 0x14c52e80a30173 0xdb422583d08147 0x12942cf86590ace))) (q (q (w 0x23e447a80fb0952 0xcc447488f311fa 0x297405c861b0006 0x14c05184ad0966) (w 0x3ec51b40a38152 0x14c05b80a28153 0x266c10a873c8147 0x1ddc13e865b0d92)) (q (w 0x2cb43a685e30bca 0x159c21087b10ab2 0x71431088f511ce 0xc1418f81a50c36) (w 0x239447888e31986 0x7bc2cf888111de 0x23d41df84d6816f 0x20e4475861b179a)))) (q (q (q (w 0x2dc0948139027e 0x338c26b40b78432 0x3f406bc8e901ab 0x86407080b71106) (w 0x15ac0f388e6816f 0xb1a06cc1b10c42 0x2662072c301063e 0x159c3bb84ab1336)) (q (w 0x23d45a288e90896 0x186c28a8a3d0c52 0x4e409f883911d6 0x7bc06c80e50252) (w 0x318a06cc59f11e2 0xab40d882f10452 0x364441826d1776 0x2de0298817016e))) (q (q (w 0x23e182808f18ad 0x4dc4758a3d1071 0x23e0478129027a 0x2de02980b711e5) (w 0x86407080fb01ad 0x159c14f40d791e6 0x186c28a88f50aaa 0x4e409f883911d6)) (q (w 0x23c40d581b101ca 0x23a06cc2b103de 0x8415488e90362 0x35c06c888304da) (w 0x220a047c0c111e6 0x366190822b05ba 0x23cc2cf808f016d 0xc7c088408f80a6))))))) (q (q (q (q (q (q (w 0x6c462b800f01ca 0xac453782670322 0x3ec25280c1055a 0x12cc26188e9102e) (w 0x23c47288f1095a 0x2e0a047c05311f2 0x17c14e81b118d2 0xc1418d831f027e)) (q (w 0x2de13781ef13a2 0x1dc47480e901a9 0x205c00180b71106 0x23cc47882190aa2) (w 0xab205bc15301b2 0x54c05b80c101ae 0x30458b40b784de 0x12cc26188e9102e))) (q (q (w 0x54c047826f016e 0x2e4051805300f6 0x7ac163408f80a6 0x9b40c740a381ca) (w 0x2eea05bc30105fe 0x2a440840b981fa 0x7c413683048153 0x66c08282f081ab)) (q (w 0x1cc054825f032e 0x342c4734073891e 0x8ca054c8f511d6 0x3352047c08f00a6) (w 0x35e236836308f6 0x1ee047861500f5 0x30a2047c0d715c5 0x2da034c069001a)))) (q (q (q (w 0x1a418040d7869a 0x49a034cabb016e 0x239a05bc3a70756 0x1cc48040d9989e) (w 0x33e067845880e7 0x182072c55d0769 0x1c22040f19366 0x4260f7830481fb)) (q (w 0x242c0a78c970899 0x119432a410f82ee 0xf34283411184e2 0xd541a884a08227) (w 0x4ae152869a8233 0x15d40c983af1131 0x44e0898bac826b 0x327a076c0ed03d9))) (q (q (w 0x134408c4155823a 0x5ee2468af282f3 0x5c408e8a2b192d 0x264408c8bd482e3) (w 0x2c545788650830f 0xa6c46241898d32 0xbc01584a8832b 0xee531803a805f)) (q (w 0x14f40ba84310d29 0x5d457941978a72 0x1a542c9864e8333 0x6fa0d4c4a10337) (w 0x13ba0d6c69b0c3e 0xefc59141af82de 0x70e1c389d6837f 0x24d20e2c36117dd))))) (q (q (q (q (w 0xa8c0c441c781fe 0x307c2bb81710ca2 0x5d451589070b66 0x129a0f1c6690d2a) (w 0x133c483419b8336 0x6d40bc854483cf 0x2c920bcc35d06be 0x22c0dacb3504de)) (q (w 0x22e62e8577052e 0x1324250859716fd 0x325c045847d1076 0x2045c0c70a92) (w 0x311200dc08b0036 0x67411785bf0256 0x12a417e832b041a 0x5041c9805f00ca))) (q (q (w 0x188c2688237058a 0x13440cc864b0cda 0x325c62e89cb08ca 0x22e00f85490036) (w 0x187c095c16d02ad 0x192c087800082af 0x22c0ab81991396 0x6c2688c97003e)) (q (w 0x186c095401b8a92 0x6e64b85490036 0x22e13581e90141 0x327a087c3bf148d) (w 0x8ac605412b8392 0xc0404582fe82af 0x7260de8ba08117 0x2f5c0328137031d)))) (q (q (q (w 0x2abc0df41eb93a2 0x57c0f541ed8ee2 0x6b20ffc7df0392 0x191c2de85b3070a) (w 0x13440cb803b02ea 0xbf201dc5390a7a 0x55c4ec8137031e 0x3456041378456)) (q (w 0x21c0db82aa82af 0x187c0ff419784de 0x7ac51241ad8036 0x6c0d6861f062a) (w 0x1340b782ee83ff 0xbfc0fa826b033a 0x1418a81590602 0x6b400d861f0392))) (q (q (w 0x56404541ff83fe 0xec30f83488117 0x7c00d81ad03fe 0x4dc07882968077) (w 0x297400d803b0aee 0x20afc01b02be 0xc542bb813701e2 0x3c40da800081e3)) (q (w 0x15dc41d801b02be 0x7bc0c740f18076 0x7ac311815d15fe 0xa5c2bb81c70222) (w 0x3c426881750b7a 0x5dc00d801f0076 0x9bc12b41378036 0x22a0aec01b052e)))))) (q (q (q (q (q (w 0x5741a483150526 0x6c09b854506ce 0xec2bb883b003e 0x2dfa01dc61b01e2) (w 0x2892045c47d0906 0x12245a1403b8076 0x95c00d40f188fa 0x195200dc03b04de)) (q (w 0xb140c7403b8256 0x192c5f882ff03de 0x31da095c31708ca 0x4de18b85a5078e) (w 0xee09b812b0075 0xea095c24b0141 0x185418b8a1f03ce 0x13bc01d41378e82))) (q (q (w 0x1d043378137038a 0x289400d82970c2a 0x32d45a68c9a8077 0x28940608741088e) (w 0x4dc0a4803a826f 0x1fca01dc01b052e 0xcd40f888d9021e 0xf740018c6d1616)) (q (w 0x5640b98201144a 0x144414b803b0a7e 0x13440f1403b8036 0x6c01d8183026f) (w 0x29041978be88293 0xec33485770116 0xe520aec1c50036 0x11f45f4831f06fe)))) (q (q (q (w 0x2c54171815d0352 0x52426c81751456 0x6c01d8669026e 0x17541628302826f) (w 0x5c46108c910202 0x32bc60f8465047a 0x19a426889070d2a 0x4dc176857f0c2e)) (q (w 0x2c520a4c01b0076 0xc6c18f837f011a 0x5240e2808b17d2 0x4dc17686170cd2) (w 0x307a045c01b0076 0x23648382c50202 0x11f40cd82c50201 0x2340e28be90332))) (q (q (w 0xba42278b0b0b86 0x28ac34a8b1505c2 0x45c50f83fd173e 0x19a4045811b062e) (w 0x307a045c01b0076 0x41c2bb8189023a 0x287c5cf86950b66 0xc0a046c6690642)) (q (w 0x17541bf826b02b2 0x2c4c04682ed0bf2 0x287c53c86690a86 0x113c200408d8642) (w 0x41c589808d05c2 0xc843898a1f14f2 0x22c2a185410a7e 0xee00d803b0cd2))))) (q (q (q (q (w 0x2f5c4e881c708a5 0x16143a3890703ce 0x2972045c111166a 0xec00d808b0e82) (w 0x2f5c42a89d08117 0x32340888b350e8e 0x2f5c03289d0811b 0x2e0c16c81828203)) (q (w 0xc6c18f870f001e 0x72403981010d62 0xd9c137801b091e 0xec04580f10a8e) (w 0x1d1c0808072801f 0x15dc3118b3503f6 0x234137848f001e 0x2b8a007c03b0116))) (q (q (w 0x3d408881350b2e 0x1c006807708ca 0x3e01d808b001e 0xdac0fa81c303a5) (w 0x287c08081fb00c2 0x150c19081eb13a2 0x6c13780f1001e 0x2f42007c0c70076)) (q (w 0x14c01d4073863e 0x65c1bf400f801e 0x64c080831b063e 0x2d0c2328c330392) (w 0x1c6c15640778cd2 0x15dc03980871456 0x30cc1378b4300ee 0x6c01d800f0cd2)))) (q (q (q (w 0x21fc19688e4801f 0x2c00880151636 0x151a00ac35706aa 0xd6c08c855d035e) (w 0x19a400a835d06be 0xd5c1aa81790c9e 0x3b442c400f801e 0x9a42b1401581ce)) (q (w 0xc5c1708bb08037 0x287c02c403b888e 0xc5c313803b05c2 0xc5c009403b888e) (w 0x2f043e6859a8027 0xb6c10f40598b6a 0x6e40fd82b1045e 0x29ec117407381fe))) (q (q (w 0x16fa03bc1ef027e 0x9b40364087983e 0x22e09d804e80db 0x236002800d0205) (w 0x372073c90b00a5 0x58c24382870242 0x3418082ff00b6 0x2ac025405b8272)) (q (w 0x5a444b80a88157 0x2a206ec40302ca 0x1d4c3b6840d02ce 0x37424c87630ebe) (w 0xefc42d80a98806 0x37627883750b8a 0x1854479847711ed 0x1ca426b40ed8c3e))))))))) (q (q (q (q (q (q (q (q (w 0x3a415a816d11ee 0x185442d80c1102e 0x23cc14b82d111f6 0x4a420a40f194ba) (w 0x83412383010fea 0xb6c62a8c57045e 0x135c47b872911f6 0x29740b680f10c2a)) (q (w 0x3a447982b5052e 0x3c642d80c1102e 0x2240b58a4d08ed 0x91c18087f50252) (w 0x135c11788f7041a 0xb6c62a8c570c2a 0x3c425b88fb05a2 0x29740b6885b01d2))) (q (q (w 0x23cc0608817052e 0x2a3462b830481e3 0x634010826d0362 0xa5c4728a5d0372) (w 0x6e4472818d0216 0x316a07aca5d052e 0x2a1432241018b3e 0x42e3bb8567020f)) (q (w 0x313a03cc26d00f1 0x315c04541118c3e 0x23d41df80a88233 0x13c442d81110c36) (w 0x2e0c47c88e908aa 0x2a614b8a5d0362 0x135a08ec7bb167d 0x10fa054c16d0152)))) (q (q (q (w 0x31ea090c26d05f2 0xaaa09ac13d019a 0x2e0c0f7801d0242 0x23ac14b8a5d0362) (w 0x12dc67641378152 0x10940ec815b095a 0x1fd411788170112 0x216c0d9802b01ee)) (q (w 0x185447b88e90362 0xa5c00e88e70222 0x33b20a4c0e114ba 0x56c56884ad167e) (w 0x22407684250ea2 0x93447987f50ace 0x10dc117861f03b2 0x1e40a48883027e))) (q (q (w 0x2e0c47c885b01c2 0x2a447588e90362 0x44430a88f711ea 0xa5c09b801d11ce) (w 0x29740d882b114ba 0x7652e861b052e 0xe406184710e6d 0x1914320862f07d6)) (q (w 0x1eac0b580b3016a 0x291436886e3152e 0xffa01cc7570e9e 0x142c06b806b02c2) (w 0xedc1df88eb027e 0x109420f80390812 0x89c12687f50112 0x220447788e50462))))) (q (q (q (q (w 0x1240ce885b11c6 0x185447b862111ce 0x23cc2b3829703de 0x279a01cca5d0c3e) (w 0x23ec03d87db0576 0x126c3228699150a 0x2dcc2888c230896 0x23cc2b388eb0a16)) (q (w 0x35c18380630c3e 0x7bc01c822f00be 0x205c06388f511ca 0x384010888301f6) (w 0x2e0c47c82ab04c6 0x29740d882b101fe 0x27a2024c297003a 0x102441c874f194a))) (q (q (w 0x109402483bf013a 0x17c04880d70fea 0x159c01c822f00fa 0x31c47a861f11e6) (w 0x188430a88e711ee 0x3ec441881703de 0xac413180e101fe 0x23e400e80210556)) (q (w 0x216c47281b11706 0x23da00ec29714ba 0x4bc01cc615017e 0x35c47e8839060e) (w 0x239447880a3009e 0x7bc002829710b6 0xe452e404994ba 0x2a618d83188073)))) (q (q (q (w 0xe6183803911fa 0x23dc3fa80890b21 0x6941178615048e 0x20e401c82fd054e) (w 0x124094805f0272 0x7bc14b885b11e2 0x2bb201cc0e114ba 0x2dcc03f8c230936)) (q (w 0x23dc03180910a16 0xc1c30f8615045e 0x35c15388fd14e6 0x4fc04583050146) (w 0x2394478803911d6 0x100c00e829710b6 0x12652e81ef000a 0x28c21b8a7300ed))) (q (q (w 0x4fc034808b060a 0x1a60f7800d000a 0x1de22a80dd18b1 0x124474806911d6) (w 0x297400e829711e2 0x21462a404991f2 0x316a034c0710272 0x24243b88aaf037e)) (q (w 0x1fe05482fc80e3 0x23f4038833311d5 0x98c034883900fe 0x7414b885b0092) (w 0x3162024ca5d03de 0x23e452e80490ace 0x2422024ca5d18c2 0xda4474406983da)))))) (q (q (q (q (q (w 0x13f2038c44b08aa 0xefc0388645132a 0x23ac30d88f50ace 0x23cc2018129027e) (w 0x1241568263178a 0x21614b8a5d11f2 0x216c03881251211 0x2f1447985670806)) (q (w 0x1aa038c29714ba 0x35c0d282111966 0x7bc156800511ca 0x297400e88f1052e) (w 0xedc5918c5a80d7 0x23f43df8aaf00d6 0x28c30d88f50ace 0x2f14479801d11e2))) (q (q (w 0x1ae47c829714ba 0x10dc30a8cdd045d 0x195c32c836911f6 0x1ac32286410896) (w 0x23d42b3807111d6 0x23f441c8a730c36 0x214051804f01ae 0x34002840311ca)) (q (w 0xab41318bc511e6 0x29740f788f90092 0x12600e88f1052e 0x4fc035c03911d5) (w 0x7bc14b826f060a 0x9bc1568c6114ba 0x7414b8a5d0092 0x2c6c06a85768093)))) (q (q (q (w 0x220c0dd82350192 0x372030c0611706 0x23a447a807188aa 0x220c47980210c36) (w 0xa5c52e81b90376 0x220a042c8f90092 0x23d2010c02101fe 0x23e452e861b00ee)) (q (w 0x2974030802111d2 0xa5a03bc049052e 0x23a2045c077055a 0x214158407180e2) (w 0xa5c03b808b04de 0x216158829680ef 0x2140dc8a6d1105 0x21614b8a5d0092))) (q (q (w 0x22e09e80d50269 0x3b4054ca4d02d5 0xc043fa81290112 0x484117820d048e) (w 0x38442d88f1034a 0x6e4015861b11d2 0xa5c201808b1106 0x220c0dc82ab14ba)) (q (w 0x21403080210116 0x100c024807711d6 0x135c00e829714ba 0x2e74524401d82da) (w 0x1261148a5c8043 0x74060868103b9 0x1b618e806c80c3 0x27f424c862101b1))))) (q (q (q (q (w 0x3a452e87a70ede 0x74060881711d2 0x1d0432a407790b6 0x23ac03b845511f2) (w 0x20e4182813d01a2 0x23ec1688c5500da 0x12403f88fd00c2 0x6c407a818d11d2)) (q (w 0x239415981b90376 0x12600e829714ba 0x297422a861f00ed 0x123c14b826f11f2) (w 0x3bc13d40619072 0x1e744fe85c70b92 0x1d3c3a885670bc2 0x185407688f511ee))) (q (q (w 0xb6c00481f70c36 0x5b442d88e311e2 0x6400e829714ba 0x125c5028aea8033) (w 0x6447d84b70cb2 0x9bc47c8267056a 0x30440b80e9052e 0x316a00cc85b003a)) (q (w 0xad452e84b70e52 0x30442d881701d2 0x4a4054406d803a 0x315c18f830101da) (w 0x1b447d82db0012 0x3643fa801911fa 0x1f404c809311ce 0x23c430f88f301e2)))) (q (q (q (w 0x644150826714ba 0xa5c024826d11ca 0x216c40b80e9091e 0x318200cc01d0182) (w 0x1b6473845501ba 0xad452e81010d15 0x23c408c4077803a 0x159c08387c8810b)) (q (w 0x186c47d88f500ee 0x112c04282db00ef 0xbc07e8885095a 0x187c47988f904c6) (w 0x99c13688e50322 0xa5c00e804904de 0x26600c88e914ba 0x23ec322836d0239))) (q (q (w 0x76c16d844b006e 0x98c09d808518f6 0x159c30a88f70c42 0x23cc04c861b11ea) (w 0x9b447281910c3e 0x297400e82670542 0xa5c024826f11f2 0x279432c88fc806f)) (q (w 0x167c6348c4705e6 0xad447d83d905e2 0x23dc00c88e904c6 0x186c47a85670c2a) (w 0x304133861f11e6 0x9bc47c8a5d003a 0x23f2054c2970092 0x10944ea87b3055e))))))) (q (q (q (q (q (q (w 0x13c3fa81290112 0x8c4106820f048e 0xb6c039800918ae 0xdc47583bf0152) (w 0x185426b88f511ee 0x216c47880990c36 0x741338a5d02da 0x12413688e50322)) (q (w 0xde00c88e9052e 0x2a5c3d58ba51a0d 0xdb4205874f148a 0x11c1628089084a) (w 0x83412383010fea 0x23dc0048c570462 0x135c47a82db00e6 0x216c30d80a90c2a))) (q (q (w 0x23cc47c826302da 0x9b447281910c3e 0x12413782670542 0x23c452e8297003a) (w 0x2601b801911d2 0x23d447b810b13a5 0x134430d861511da 0x1dc01bc4ad14ba)) (q (w 0x221425687f50896 0x23a4004802f0126 0x23e430f88f30032 0x98c137826d0322) (w 0xa5c52e88e50092 0x14a4295832a8013 0x662858a8d01ae 0x64475808f00e1)))) (q (q (q (w 0x187c479807b11da 0x34002829711ca 0x25c473806300be 0x3040e9800914ba) (w 0x297463088f9003a 0x112c01b87c68033 0x10dc287850b010e 0x23cc2b3806911d6)) (q (w 0x186c30f88f711ea 0x13c13188390c2a 0x18c006885b060a 0x2443fa809711ce) (w 0xb6c05188fd11f2 0x29740f78aff0032 0x17c4788297003a 0x29cc11740198012))) (q (q (w 0x28c18280d70542 0x2394478813f010a 0x646348005052e 0x297400481ef18c6) (w 0x184474402f803a 0xc14027808f11fa 0x144788aff0146 0x31a414b861f001a)) (q (w 0x240f7801d0032 0xbc4758a5d0c42 0x23c07888e8806f 0x1400e826f0542) (w 0xa5c00c861f001a 0xbc52e86210012 0x23f418380be808f 0x20e4023807f05fa))))) (q (q (q (q (w 0x23ac01b81290272 0x185426b88f7005e 0x7400c8c6902da 0x318452e800903de) (w 0x17c441400994ba 0x241518079060a 0x3c200cc01d052e 0xa94060848f0e4a)) (q (w 0x187c00e82970012 0x64634402f94ba 0x220c47581ef0072 0xbc47480ff16e2) (w 0x241518b1b019a 0x135c3a0801d052e 0x297430d88f502da 0x4fc634806a806f))) (q (q (w 0x220c0f783050032 0xa8c15280b901fe 0x135c00e82970012 0x297430d88f502da) (w 0xbc04588ea8033 0x64474808d00da 0x187c479803711f2 0x7406080090c42)) (q (w 0x12ba004ca5d052e 0x6dc02c401989d6 0x105c30c83da803b 0xf5a01bc55f005f) (w 0x318c5d8403987e2 0x12614c8194808f 0x22027c2f50d75 0x166189800982a6)))) (q (q (q (w 0xd1a030c2d30295 0x156202806100aa 0x158c35c86730865 0x2e4c61e862e80c3) (w 0x3442344069885e 0x235a035c47d0a02 0x301a036c8df154e 0x1c625a85591426)) (q (w 0x1ce2af80e5120d 0x2cc2ac86df0ef9 0xc2c14582ac80ef 0x1640d88969034a) (w 0x6e448880d680f7 0x684057407f80f6 0xb34062830a810b 0x152043c1b1010a))) (q (q (w 0x21c39780651a2e 0x6e403d807f0012 0x14a02ac2b112d2 0x154004806585ae) (w 0xc2c169800880ab 0x1ec166800880f7 0x7a402c82fc80f7 0x16602a82a300f6)) (q (w 0x5e30f80170011 0x17c1178c410011 0xc0417e89691222 0x8d42bb8b1a80f7) (w 0x7bc0f88b830376 0x21e1a3800880ff 0x3374042828f0615 0x2a6439782ab0362)))))) (q (q (q (q (q (w 0x5c20280551222 0xbcc117408580b2 0x99c0d28c410526 0x1c018802b0556) (w 0x25a44888405010a 0x2400b805900aa 0x44c484894c810b 0xc544c482c91096)) (q (w 0x1f0457a80091616 0x186c4be85670c82 0x21c404281ef12ea 0xbd41338263130a) (w 0x308c32b892b0556 0x602045c0591706 0xc5408f808d170a 0x76411780910012))) (q (q (w 0x22c34c86970762 0x1544b486210c3e 0x16400b808503de 0x694202800880ab) (w 0x164155896900aa 0x7bc006807a80ab 0xaac133808500aa 0x2cac185405580b2)) (q (w 0x6c4004840519ba 0x5c04281ef00aa 0xcd4001401780b2 0x7d431b827480ab) (w 0x16618082ff08c2 0x7640db839d0039 0xce4002803d02a2 0x7616b8461040e)))) (q (q (q (w 0x1ee35c8b2b1761 0x142c287849b02f5 0x16ec04e89531852 0x23f44f4804310a2) (w 0x18c40684250662 0xac54c88770122 0x247406580e100fa 0x260c17a826f1312)) (q (w 0x8bc31089310c36 0x1854137805703b2 0x29ac05081b10562 0x13440ef81028087) (w 0x1cec5ab888e810b 0x126c0488cc50916 0x47c04281030302 0x12b42288009062a))) (q (q (w 0x16e400b861b0b3a 0x15c0ea82b10056 0x23fc12085568117 0x1f9436889f102d6) (w 0xc66286a90fce 0x24431089c30ac6 0x143418a830700fa 0x104c5c3407d80c6)) (q (w 0x5f40bf8103013e 0x10a047c3490056 0xd7c54c808f00fa 0x1fa416482f305ea) (w 0x16ec223834702f6 0x67408d8bc103b2 0x384133826d04de 0x242c1518a6b0056))))) (q (q (q (q (w 0x26a03ec56f0cae 0xc4c10380751a2a 0x23e0508bd9080a 0x29ac015826700fa) (w 0x99c047407d8546 0x23e1518a6b0056 0x16d420380d303f9 0x2c2a037c19d00de)) (q (w 0x1d44cf809b00be 0x2141a4405f8c4e 0x29ac133805f08a2 0x1f4047811b0546) (w 0x17e137826d0056 0xbd402186210115 0x92c149844705e6 0x23c0ce806f00be))) (q (q (w 0x99c136826f00fa 0xae01582a70546 0xec417240438012 0x9bc02b85bf06c6) (w 0x9b45f2405f84ce 0xbcc111808680df 0x24202812a80fb 0x99c037807d045e)) (q (w 0x9b41be82a70546 0x1d4541406f8086 0x9bc18b844700b2 0xf7a03ec26704da) (w 0x2da4038408783b2 0x111c45888bd00ea 0x174435a407180a2 0x22e284850b0f16)))) (q (q (q (w 0x11ac18085db0a1d 0x22c08682830d62 0x1ab4281804a8117 0x86c35c408f8506) (w 0xbd417c808f0d76 0x9b4137807d0116 0x1884090822e80fb 0x9b4137861b1882)) (q (w 0x1f4028408b84ce 0xa9c08d8a6b0116 0x3dc151802d0016 0x240b6806f01fe) (w 0x310401f822e80fb 0x22fc03888ae807f 0xfc0b688b31026 0x1f4004811b14d6))) (q (q (w 0x384133826d04de 0xa8c016800b054e 0x1c603780ff01ee 0xce435d81d900e5) (w 0x16658580590ba6 0x179c08a85170041 0x50422a812f00b2 0xcc01280e11162)) (q (w 0x9bc45f81c10006 0x5dc41a80ff115e 0x29ac01f816d0026 0x1bc005802d00e2) (w 0x9b413382a3054e 0x109404484268043 0x1e8445688bb076e 0x17c34c861d0c2e)))))))) (q (q (q (q (q (w 0x9bc2f38383022a 0x8c445e81c10006 0x5b453580750fe2 0x83c2e88608804b) (w 0x14a435d850707e6 0x46c0098021004a 0xfc0b681c108d6 0x2c016807114d6)) (q (w 0x9bc13382a3054e 0x4e136806f01fe 0x334441a84ad0879 0x45417a83150d32) (w 0x4c22383470bce 0x70445f88af08d6 0x384137816d0006 0x1c4535803f01fe))) (q (q (w 0xa9c037800b005a 0x2413682670546 0x2e7c26f81028017 0x9b401f80088027) (w 0x29ac00882a704ce 0x86021800b0546 0x9608a81c100a1 0x224212809d1069)) (q (w 0x1d458587f10272 0x3841338447003a 0x22f41518a6b0016 0x297442b88ad003e) (w 0x10e45d826f0aea 0x14401284d10d31 0x9652e801f0546 0x74458813f1615)))) (q (q (q (w 0x99c13785750086 0x40c012844714d6 0x2974136800b000a 0x7630b82a30042) (w 0x134402580870d35 0x2d4c585818100ce 0x188c223831703e6 0x942238075003a)) (q (w 0x9bc081802114ba 0x7c005800504da 0x283a00ec2a314d6 0x16740ec82b707be) (w 0x8c403a811f0d36 0x14445e88ad088e 0xac0be803f1166 0x44153826704da))) (q (q (w 0xa8c535801f0016 0x16a00ec009003a 0x7cc05540218a86 0x760b6801c804b) (w 0x256a021c0850d31 0x40a02cc2410ffe 0x5f400d82c91032 0x141a480430246)) (q (w 0xac01f801d003e 0xa9c005801114d6 0x99c151826f04da 0x76430e805e8037) (w 0x9bc02b801b068e 0x99c151801d003e 0x714335869a8037 0x4fc0c086bb023e))))) (q (w 0x28c19c822d07be 0x10e18b844714d6 0x101c00980210301 0x10c0ce81d91216) (w 0x111c5358011000a 0x13862e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2064566),(1,30),(4,192),(5,1121496924542918794),(7,1094496220117393614),(9,189339823388921153811222352788947399411422363772911755),(10,117659959230487),(11,131953677688944),(12,614089896642359503180113969304),(13,9298280515571983736983),(14,1121509569195303063),(15,241),(17,309521584070648513799190446118),(18,73148720008355277062766731),(19,129207314825355),(21,9187347844052766875791),(22,101167351849095),(23,8154397743114857177230),(26,1035937327380496551),(27,8302030242499689406606),(28,995415378242396298),(29,76473745659151227567866031),(30,8523422683936205406358),(31,37886933145233683195313913124984340622),(32,8486331036855090684078),(35,1089974476333301930),(36,1116998272919207993),(37,1090000867967975594),(38,106115221528730),(39,1139540462862229659),(40,9298240000218438680622),(41,16644579511),(42,55),(43,9298280542513306992820),(44,1080987069696835665),(47,623997044287575753677516202152),(48,5132066192780510480413265766138044),(50,12953526455),(52,911230263721087727847162118161),(53,121510397894811),(54,931005871429744064899861381174),(58,8412584592956965920913),(59,29319698112926089977380876),(60,100616723685523),(61,9335142493365753790634),(63,8965946382771337650327),(64,1094495120471548039),(65,8966153548904489427118),(70,117657945956491),(74,8966153548354129412230),(78,264946674421302464850604245006),(80,1026919683100868776),(82,8412544060559849742471),(83,1094495120404078731),(86,9335151511560124752044),(88,626472622208523650349258932396),(91,7416487435122425118868),(94,1053941280395296874),(96,1515673),(103,133605830647955),(109,1089974476131958952),(111,1026919682631098536),(113,1491022),(115,127557845917879),(117,927840490828922958),(121,5132063722038993922395282962063532),(132,97868280184971),(135,32342344757422828875407377),(138,1135041810500346035),(139,139104597409985),(141,1974465),(145,9187491977930661314694),(150,136903225057464),(152,827014676003959742973000204302),(153,1035926881885814886),(161,8966144560948835467414),(162,1094502817254269129),(163,1094495120404390089),(166,1094502817254269082),(167,1121502422369714342),(170,65289927304999309329752210),(171,1053940181017772179),(182,47),(194,12214476879),(195,601708682971479263127449272524),(197,1139540463198101697),(199,873792345753075846),(207,36574286196933771584536624),(210,1026921332368310440),(211,1026919682631073959),(229,124806113878154),(235,1139539913039274141),(242,1139547611231649980),(252,14362787926),(256,14631223386),(258,623997044361407791257462661287),(295,9187577558973266985127),(300,8892357563211104788625),(306,1585329197751664719),(319,15436529766),(329,1121502422705234089),(347,4169432588352093806640),(354,119857237680263),(357,2028399433919380983149711151349784),(359,1103507265045233832),(367,7158183478496603816082),(373,869295345544585383),(403,1116998823144915064),(412,1026919682966642856),(414,9335151511563211907253),(416,1135030264353112110),(420,1135039062526664878),(425,9335079428127026675880),(439,13872496542763753201720),(443,100067303014454),(445,16308920494),(447,124806650757288),(448,8966104026902922125513),(449,76171514204247570341306537),(456,6789212565475876470904),(461,9334921797192467710102),(464,9150593986187239162008),(473,1053948427959181486),(478,129204563075226),(480,5111783787408652625986082192081064),(489,69520355917831526730317998),(495,8855504605810728960144),(496,616568195125877223662843969680),(509,564558995337226366693441593478),(514,106115221545133),(532,12617703571),(534,623997044361407791257462669479),(545,15704965226),(547,139101174431920),(551,1067478468093370536),(559,8117553796213009563823),(560,1053939631262097546),(563,73450582456298422295117878),(570,1089977225380692082),(599,130307229155533),(614,8412692696941886718105),(630,100067639132328),(692,869296444452053116),(699,15705358563),(700,1099011914909573335),(722,9335151511563211866284),(737,12617859219),(747,12215091228),(761,15100919953),(770,1135039063399416012),(772,1080994218401956012),(795,1121502422369697965),(841,133605831155925),(878,76473561182700541968744619),(896,129205234163866),(898,4169450602750334599185),(916,299615645461891783585207615510),(920,9335079443522806939842),(928,1859759),(931,136355885326525),(941,139104060408001),(946,133603280724138),(949,3383643),(959,1026940026280878283),(968,1117027414004408500),(971,134705946468527),(980,9150404799260976144438),(984,4169450606599229603919),(1004,9187568539678377894089),(1049,9335169527061367455961),(1053,133605831188693),(1087,819735405792378934),(1090,118211594018951),(1105,1135006073687965820),(1155,9335079445721964413122),(1157,1121523865061171383),(1224,1094495120471548102),(1229,3383655),(1235,3449209),(1240,4464634536726975152184),(1243,13872496542763753201752),(1250,1094495670428688586),(1256,133603280740522),(1261,810743601982406702),(1286,8486321992267675230262),(1288,9150593984536427307062),(1295,16980418748),(1298,1491118),(1302,106115221569709),(1303,133606032556210),(1304,139101174382746),(1314,3383631),(1328,783706608773414958),(1332,106115154485418),(1333,16711983288),(1342,1116994424628682904),(1346,3383667),(1350,12416622746),(1364,16107618416),(1377,139104597278913),(1382,1094495120404332698),(1387,118211594215559),(1389,120410617782426),(1390,8412728726839155589314),(1394,9187505493132019597506),(1407,133602945089690),(1409,106114483306650),(1413,139101174317210),(1415,1094498968963555482),(1421,133605831098551),(1428,104576031414278396255133725),(1429,16443154602),(1433,120409141166237),(1436,1589814654229102662),(1437,3579064711052628934726),(1439,13208413754460270772294),(1443,1035925232752582790),(1449,129205234016395),(1464,1094498968963571890),(1482,1094498968963571893),(1483,1121502422705299632),(1487,9187505488733838868674),(1491,9298276039463033012434),(1495,139104932823221),(1496,1089974476131958954),(1503,1121523865061089449),(1509,1080994218401956011),(1513,130306826453197),(1515,133603280740506),(1516,106115221553325),(1522,95667310641286),(1528,139101174382762),(1534,15369437304),(1546,1139544311153000629),(1555,1139547611231699154),(1568,564559297937638673671957897362),(1586,9335142472474495918250),(1587,100067302817846),(1590,15033876576),(1626,1139516820946280621),(1638,1139516820879220912),(1670,15237492543926395592746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872411 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x40c48385290fb1 0x4c091817d00c2 0x6c18b844700ea 0x9b4137802b007e) (w 0x4400282a704ce 0x29ac00e801f0016 0x15a002c0090546 0x812005c2db0b72)) (q (w 0xb6c00582b1007a 0x14133826f0142 0x74454680de8017 0x101417580ea8023) (w 0x2419b88ad0362 0x29a400440138006 0x14c26880e68037 0x276c0be808d03aa))) (q (q (w 0x46c19b805114c2 0x7601880030012 0x6c17e83130c42 0x4c0048bf10192) (w 0xa9c18282a7054a 0x7430c81568027 0xc5c1538337115a 0xc44009831305ee)) (q (w 0xc9a00dc0030012 0x4cc23a80bd0046 0xef403f842d1146 0x6c00b81bb0362) (w 0xc5c17b83130622 0x6ac004811b060e 0x5e00982a5054e 0x884455842905bd)))) (q (q (q (w 0xa940098017068e 0xc0048337054e 0x240a780528027 0x240028052802f) (w 0x6c00980168037 0x4c63388a48027 0x4e0018337066a 0xab420281b10349)) (q (w 0x249403280178562 0x2407180130c42 0x2402980e28037 0xfdc0968448803b) (w 0xd43ad802d005e 0x73c03a820f168e 0x111c1cd861d009a 0xab415888b70682))) (q (q (w 0xb401b402185ae 0xf045a380350eb6 0x2f640ce861d1606 0x2f641ef833905ae) (w 0x2a011c2d7033a 0x842f980230736 0xac4156837b04ce 0x22b445b801d05ae)) (q (w 0x4c08d83370036 0x4e001800901c6 0x6e1948255172d 0x10200ec6750679) (w 0x99c16683b30c2e 0xe0c02f4021999a 0xb5c5cb83d30106 0x6c40dc83fa8047))))) (q (q (q (q (w 0x101400b80050556 0xac200bc2d714d6 0x8242144005800a 0xdfc517402b80f2) (w 0x9bc57f82090022 0x2c6a008c28b03a2 0x1e4066802b0396 0x445eb400d801a)) (q (w 0x4613782ad0566 0x33c3a085990129 0x1c00682b30022 0x68c632400784de) (w 0x465e58609001b 0x113a002c0050555 0xc84599402b8b06 0xbe00f8aa8805b))) (q (q (w 0x4a018c1850025 0x4430240358e52 0x965a980248023 0x42201bc5290589) (w 0xc9460a403d827e 0xc5c50f8352807f 0xe440d382aa8083 0x14c16b868117fa)) (q (w 0xf8408a8a2d0087 0x6dc34b890b090a 0x14c16b80050376 0x2e5c1888042809b) (w 0x132028c0530c6e 0xb5c002817f0b2a 0x5c011404d80a6 0x48a00bc04d00a6)))) (q (q (q (w 0x7545df82ad000e 0x144052800b085a 0x5c1a183130622 0x1a045fe8005009a) (w 0x111c003c05305ae 0x1aea005c05305ae 0x83c5858b47006e 0x19d40218339196a)) (q (w 0x1418b824f039e 0xb5c3408bfd0016 0x2e029800702ee 0x1aec2ae85950d35) (w 0x73c0dd817f07be 0x14c16b8005062e 0x1c223800b000e 0x111a003c05305ae))) (q (q (w 0x22c2005c05305ae 0x1fc445d8857021e 0x4c09f816d1166 0x1d6c30b85110036) (w 0xce45858043041e 0x2ff400382250042 0xb5c00281cf0d02 0x6f45f280530016)) (q (w 0x89401083390b86 0x140e7868117fa 0xc5c005805305ae 0x942818038802f) (w 0x1d6c00b86230096 0x10c58589d1041e 0x73c11280210672 0x100c0058005062e)))))) (q (q (q (q (q (w 0xb5c3408bfd0026 0x1e003834900a6 0x10140d882eb0085 0x14c16b8005000e) (w 0x1e00480058236 0x240028ac30001 0x5e00380008017 0x1a6a00dc0051449)) (q (w 0x12bc304402195ca 0x960bb80088047 0x236201bc4030025 0x118c4424039941a) (w 0x12e18887648087 0x14242bc87470601 0x1a7c00b404d88c6 0x1402a88dc80a3))) (q (q (w 0x15e5b880538012 0x16e3d5877700d1 0x6202fc0f30b49 0x236a00cc60906c2) (w 0xcd43d488df006a 0xd600a81f904fe 0x1863f980891195 0xad400180050069)) (q (w 0x1694334869f0ad2 0x185430d8317068e 0x1ac61340358c3e 0x30453e406583ca) (w 0xd40f48b0300ca 0xc5c1a380050e82 0x12c33886dc806b 0x94c12582450082)))) (q (q (q (w 0x1fca01ac317006a 0xc5c056404b8e0a 0x80c165406584a6 0x26c40e680770e0a) (w 0x234c46f87f300c2 0x15463682b710fa 0xcec0018013005e 0x1545084067800a)) (q (w 0x604082806700d3 0x19e2888159000a 0xbc02a804b18d9 0x19c3ad85df00d2) (w 0x944118800500b2 0xbfc33a865704ee 0x19412983170512 0x272025c24b0082))) (q (q (w 0xc42eb820100c2 0x4c02a84430006 0x5f400c80150316 0x944002804b02ee) (w 0x19d433b879704a6 0xdc125804100ca 0x7c430a805e802b 0x541a3803b008e)) (q (w 0x5601a8317000a 0xd400a81e90019 0x112006c01b000a 0x128c09380b70052) (w 0x662c282ce802b 0x154004800511bd 0xde2318052806b 0x14a01dc27300a5))))) (q (q (q (q (w 0x18ec3c84041959a 0x12e5878052808b 0x14a02ccba700a5 0x264402940659076) (w 0x1a631d883280cf 0x14a035c69300a5 0x2e54029406f8702 0x1ce233805280e3)) (q (w 0x14a03ac08100a5 0x18ec06d40778af2 0x1f631d80b080f3 0x14a03fc0a700a5) (w 0x51c0294081829a 0x2160a180528107 0x14a043c14500a5 0x18ec5d8408983ca))) (q (q (w 0x3e00780528117 0x14a046c9c500a5 0x18ec023408f830e 0x2466138052808f) (w 0x4203dc63b00f5 0xfc02940118c76 0x1360268052807f 0x17a021c04300a5)) (q (w 0x14447040538c76 0x186c53e805280a3 0x6041288317088e 0x157400f8a250012) (w 0x2ca446c405f802e 0x186c46780030127 0x17c2668a250a62 0x20dc46488d5002e)))) (q (q (q (w 0x15543bb876b0026 0x12b4288855d11a2 0xc30d809280bf 0x233c2888013144a) (w 0x232446a8b9f0a62 0x23442aa87770ed6 0xe25685110aba 0xc006c00d0011)) (q (w 0xa4c03c4003906e 0x289403cc009062e 0x1440018baf0127 0x3600680008007) (w 0x111c118819f06ed 0x195c02285df051a 0xbc004800b0eb6 0x3402f8a250002))) (q (q (w 0x6256800311be 0x2ebc149802b0115 0xe82001c3170eb6 0x94000402b86c2) (w 0x116002827e804b 0x26dc2b2865700ed 0x23c1b688d7167e 0x45a02fc8d500ce)) (q (w 0x26dc3d886570bbe 0x1b446580490b3e 0x185c30c84cd11ae 0x14c430788db00be) (w 0x266c46488d50a5a 0x15543bd89a70eee 0x118202fc8df0a22 0x111c1808c4100fe))))))) (q (q (q (q (q (w 0x23444d882b50092 0x2b7446f874700b2 0x232425684cd173e 0xec03b865700e2) (w 0x15dc02588d500ae 0xdc284851115b6 0x1fcc12c80ba8093 0x2354210842311b6)) (q (w 0x1b459c855680db 0x1640aa80208117 0x17404588d10a52 0xdb41d588cb00c6) (w 0x1d4033806f10fe 0x14441db80830092 0x14240208adb06d6 0xdc46480810096))) (q (q (w 0x15dc02b803b00e2 0x13c56d402191aa 0x2b7402c852717a6 0x1ac02b803709a2) (w 0xac22f8a248083 0x232403380410122 0x142409f807301f2 0x5c01b84ab11aa)) (q (w 0x21fc01380208093 0x2b6c5cf8075011e 0xec01b88c9010a 0xba013c8d500ae) (w 0x269c2cd88d7136e 0x1dec043838711be 0x5c2aa87310122 0x2b5c256804111a2)))) (q (q (q (w 0x232409f807300ea 0x1dc32b88d5006e 0x17c010404b8a22 0x2b5c01984ad0b36) (w 0x2354042808100ea 0x9c02c852911a2 0x132010c03700ca 0x9c010887f00fe)) (q (w 0x12c03280570076 0xfd40368b3a8043 0x1dfc1b588cb11a2 0xa4256806b0082) (w 0x10c03a8387071a 0xedc09f836d00e6 0x8404685090092 0x2354464805700e2))) (q (q (w 0xcdc4524021806e 0x8601088590e82 0x1c040f8815900f5 0x240b980610262) (w 0x4c2018859144a 0x9943bb8a450642 0x12b400f88db0842 0x4c01288d10002)) (q (w 0x42013c8cf00a2 0x289429a806903ae 0x23544648b9f002e 0x340138001003e) (w 0xc0b7802a8023 0x400b80090a86 0x65128011004a 0xe00480050019))))) (q (q (q (q (w 0x52003c007005d 0x2a1407c863f0896 0xa4409e818f0302 0x2fc401e802d00b6) (w 0x643f984ed1462 0x8c4128824b0cae 0x1c65a84470b4a 0x186c01c80011192)) (q (w 0x1402a801f062e 0x154400d80170c3e 0x14c14680788023 0x1402381e90b4a) (w 0x5600b8317003e 0x4446880230315 0x430d8015196a 0x7c002801700aa))) (q (q (w 0x7404940018036 0x5c30d801f000a 0x1eaa008c005144a 0x2cac31881e11a1a) (w 0x111c03e85a50462 0x542218039080a 0x4c022861b0b3e 0x1c00b8317003e)) (q (w 0x14100803100aa 0x4400d80350002 0xbba000c01b0c3e 0x140ce8cb50182) (w 0x600080028023 0x1ebc15a89a706dd 0x167c125862b088e 0x177c008803509da)))) (q (w 0x1d6c044803f0cae 0x187c00780450016 0x3401883170042 0x100c00b800700aa) (w 0x289400080050026 0x9000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h31 h55 h59 h61 h79 h80 h93 h95 h119 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3911,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1093 18),Z1955,Z2795⟩,⟨⟨Z304,Z3987,Z304,Z304⟩,Z1311,(R u98 Z2152 98),Z3071⟩,⟨⟨(R Z559 u79 79),Z4082,(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2309,Z3488⟩,⟨⟨(R u80 (R Z825 u79 79) 80),Z4160,(R u80 (R Z825 u79 79) 80),(R u80 (R Z825 u79 79) 80)⟩,Z1777,(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1156,Z2019,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R Z351 u79 79),Z4015,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1369,(R (R Z2217 u111 111) u123 123),Z3196⟩,⟨⟨(R u80 Z604 80),Z4104,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u93 Z1536 93),Z2348,Z3570⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2653,Z3806⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3951,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1202,Z2057,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4032,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1407,Z2241,Z3319⟩,⟨⟨(R Z666 u79 79),Z4123,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u80 Z1644 80),Z2374,Z3652⟩,⟨Z966,Z1867,Z2697,Z3840⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3969 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1231,Z2096,Z2972⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,Z1433,Z2266,Z3397⟩,⟨⟨Z717,Z4140,Z717,Z717⟩,(R u98 Z1735 98),(R u80 Z2479 80),Z3719⟩,⟨Z1023,(R u34 Z1906 34),Z2755,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),(R (R Z1982 u47 47) u55 55),Z2802⟩,⟨⟨Z309,Z3996,Z309,Z309⟩,(R u82 Z1323 82),(R u98 Z2160 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z574,Z4090,Z574,Z574⟩,Z1516,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4164,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1782,Z2597,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 Z1168 119),Z2027,Z2878⟩,⟨⟨Z365,Z4020,Z365,Z365⟩,(R Z1388 u95 95),(R (R Z2221 u111 111) u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,Z1541,Z2358,Z3602⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2664,Z3823⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,Z1212,Z2063,Z2947⟩,⟨⟨(R u65 Z443 65),Z4037,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1414,Z2250,Z3328⟩,⟨⟨Z690,Z4127,Z690,Z690⟩,(R u34 (R u1 Z1663 1) 34),Z2378,Z3670⟩,⟨(R u18 Z981 18),Z1880,(R (R Z2722 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3973 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,Z2112,Z2992⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,Z1439,Z2272,Z3436⟩,⟨⟨(R u31 Z741 31),Z4146,(R u31 Z741 31),(R u31 Z741 31)⟩,(R u98 Z1742 98),Z2511,Z3726⟩,⟨(R u93 Z1051 93),(R u34 Z1918 34),Z2762,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3921,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1119 82),(R u119 Z1990 119),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z329,Z4004,Z329,Z329⟩,(R u82 Z1334 82),Z2172,Z3113⟩,⟨⟨(R Z586 u16 16),Z4096,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u93 Z1527 93),Z2329,Z3505⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,(R (R Z2620 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3940 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2039,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z375 u16 16),Z4024,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1392 u95 95) u123 123),Z2228,Z3222⟩,⟨⟨Z625,Z4113,Z625,Z625⟩,(R u63 (R u31 Z1563 31) 63),Z2363,Z3617⟩,⟨Z948,(R u98 Z1839 98),Z2678,Z3829⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1216,Z2070,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1424,Z2255,Z3339⟩,⟨⟨(R Z695 u16 16),Z4131,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u98 (R u65 Z1689 65) 98),Z2435,Z3683⟩,⟨(R u82 Z998 82),Z1892,(R u119 Z2729 119),Z3862⟩⟩,⟨⟨⟨Z262,(R Z3977 u79 79),Z262,Z262⟩,Z1277,(R u34 Z2125 34),Z2998⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,Z1446,Z2276,Z3446⟩,⟨⟨(R u80 Z816 80),Z4152,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1752,Z2537,Z3738⟩,⟨(R u93 Z1064 93),(R u98 Z1936 98),Z2781,Z3900⟩⟩⟩,⟨⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z1129,Z2011,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z345,Z4010,Z345,Z345⟩,(R u31 Z1346 31),(R (R Z2196 u47 47) u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z591 u16 16),Z4100,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u93 Z1532 93),Z2341,Z3534⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),(R u119 Z2633 119),Z3800⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,Z1197,Z2051,(R Z2911 u128 128)⟩,⟨⟨(R u80 Z381 80),Z4028,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1400,Z2235,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u93 Z652 93),Z4119,(R u93 Z652 93),(R u93 Z652 93)⟩,(R u31 (R Z1574 u29 29) 31),Z2368,Z3633⟩,⟨Z960,Z1855,Z2691,Z3833⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3964 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,Z2080,Z2966⟩,⟨⟨Z472,Z4045,Z472,Z472⟩,Z1428,Z2259,Z3380⟩,⟨⟨(R u80 Z701 80),Z4136,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3706⟩,⟨(R u82 Z1009 82),Z1901,(R u119 Z2739 119),Z3868⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3981,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1293 18),Z2140,Z3013⟩,⟨⟨Z547,Z4076,Z547,Z547⟩,(R u93 Z1490 93),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨⟨(R u80 Z820 80),Z4156,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1765,(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),Z2788,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3912,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1095 18),Z1958,Z2799⟩,⟨⟨Z305,Z3988,Z305,Z305⟩,(R u82 Z1316 82),(R u98 Z2154 98),Z3085⟩,⟨⟨(R Z560 u79 79),Z4083,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R u93 Z1498 93) u125 125),Z2311,Z3489⟩,⟨⟨(R u80 (R Z826 u79 79) 80),Z4161,(R u80 (R Z826 u79 79) 80),(R u80 (R Z826 u79 79) 80)⟩,Z1779,(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨Z113,Z3933,Z113,Z113⟩,(R u119 Z1159 119),Z2020,(R u119 Z2855 119)⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,Z1370,(R Z2218 u111 111),Z3197⟩,⟨⟨(R u80 Z610 80),Z4105,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1538,Z2349,Z3579⟩,⟨(R u82 Z910 82),Z1824,Z2654,Z3808⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3952,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1203,Z2060,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4033,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1410,Z2242,Z3323⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,(R u80 Z1646 80),Z2375,Z3656⟩,⟨Z967,Z1868,Z2699,Z3841⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3970 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2102,Z2977⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,Z1436,Z2268,Z3399⟩,⟨⟨Z722,Z4142,Z722,Z722⟩,(R u98 Z1736 98),(R (R Z2482 u111 111) u128 128),Z3721⟩,⟨Z1027,(R u34 Z1910 34),Z2756,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3916,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1109 82),(R (R Z1983 u47 47) u55 55),Z2804⟩,⟨⟨Z310,Z3997,Z310,Z310⟩,(R u82 Z1325 82),(R u98 Z2161 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z580,Z4092,Z580,Z580⟩,Z1519,(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4165,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1789,(R (R Z2615 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u119 Z1171 119),Z2028,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z366,Z4021,Z366,Z366⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z619,Z4110,Z619,Z619⟩,Z1552,Z2359,Z3603⟩,⟨Z917,(R u98 Z1829 98),Z2665,Z3826⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3957,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1213,Z2064,Z2948⟩,⟨⟨(R u65 Z446 65),Z4038,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1415,Z2252,Z3333⟩,⟨⟨Z691,Z4128,Z691,Z691⟩,(R u34 (R u1 Z1666 1) 34),Z2379,Z3675⟩,⟨(R u18 Z983 18),Z1886,(R (R Z2724 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨Z244,(R Z3974 u79 79),Z244,Z244⟩,(R u93 Z1268 93),Z2114,Z2994⟩,⟨⟨Z520,Z4069,Z520,Z520⟩,Z1440,Z2273,Z3437⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4148,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u98 (R Z1745 u66 66) 98),Z2512,Z3733⟩,⟨(R u93 Z1057 93),(R u34 Z1924 34),Z2767,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R u119 Z1994 119),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z332,Z4006,Z332,Z332⟩,Z1337,(R (R Z2191 u47 47) u59 59),Z3117⟩,⟨⟨(R Z587 u16 16),Z4097,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u93 Z1528 93),Z2332,Z3517⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,Z2623,Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3942,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1189,Z2042,(R u119 Z2888 119)⟩,⟨⟨(R Z377 u16 16),Z4025,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1393 u95 95) u123 123),Z2229,Z3223⟩,⟨⟨Z627,Z4115,Z627,Z627⟩,(R u63 (R u31 Z1571 31) 63),Z2364,Z3619⟩,⟨Z949,(R u98 Z1841 98),Z2681,Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3961 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1217,Z2074,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4042,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1425,Z2256,Z3341⟩,⟨⟨(R Z697 u16 16),Z4132,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2456 u47 47) u64 64),Z3684⟩,⟨(R u82 Z999 82),Z1893,(R u119 Z2730 119),Z3863⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3978 u79 79),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u93 Z1280 93),(R u34 Z2128 34),Z3003⟩,⟨⟨Z533,Z4073,Z533,Z533⟩,(R u93 Z1478 93),Z2281,Z3456⟩,⟨⟨(R u80 Z817 80),Z4153,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1754,Z2538,Z3739⟩,⟨(R u93 Z1069 93),(R u98 Z1937 98),Z2782,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3928,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u31 Z1131 31),Z2014,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R Z347 u79 79),Z4011,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u31 Z1347 31),Z2200,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z592 80),Z4101,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u93 Z1533 93),Z2342,Z3546⟩,⟨(R u82 Z903 82),(R u34 Z1803 34),(R Z2644 u123 123),Z3801⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z1198,Z2052,Z2912⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,Z1401,Z2236,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u93 Z654 93),Z4120,(R u93 Z654 93),(R u93 Z654 93)⟩,Z1606,Z2369,Z3639⟩,⟨Z961,Z1860,Z2693,Z3835⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3966 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1225,Z2089,Z2968⟩,⟨⟨(R Z507 u66 66),Z4046,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1429,Z2261,Z3384⟩,⟨⟨Z704,Z4137,Z704,Z704⟩,(R u98 Z1730 98),(R (R Z2461 u16 16) u64 64),Z3708⟩,⟨(R u82 Z1010 82),Z1903,(R u119 Z2742 119),Z3873⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3982,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1299 18),(R u98 Z2145 98),Z3015⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,(R (R u93 Z1494 93) u95 95),(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨⟨(R u80 Z821 80),Z4157,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1766,(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R u18 Z1082 18),(R u98 Z1944 98),Z2789,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3913,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1100,Z1959,Z2800⟩,⟨⟨Z307,Z3992,Z307,Z307⟩,(R u82 Z1319 82),(R u98 Z2157 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2320,Z3491⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4162,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1780,(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u119 Z1162 119),Z2021,Z2859⟩,⟨⟨Z356,Z4017,Z356,Z356⟩,Z1375,(R (R Z2219 u111 111) u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z611,Z4107,Z611,Z611⟩,Z1539,Z2356,Z3582⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2655,Z3809⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3954,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1210,Z2061,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4035,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1412,Z2243,Z3325⟩,⟨⟨Z676,Z4125,Z676,Z676⟩,(R u80 Z1649 80),Z2376,Z3661⟩,⟨Z970,Z1874,Z2700,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3971 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1256 u29 29),Z2106,Z2978⟩,⟨⟨Z517,Z4066,Z517,Z517⟩,Z1437,Z2269,Z3424⟩,⟨⟨(R u31 Z736 31),Z4143,(R u31 Z736 31),(R u31 Z736 31)⟩,(R u98 Z1739 98),Z2488,Z3722⟩,⟨Z1039,(R u34 Z1912 34),Z2757,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3917,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),(R (R Z1984 u47 47) u55 55),Z2805⟩,⟨⟨Z320,Z3998,Z320,Z320⟩,(R u82 Z1329 82),Z2166,Z3111⟩,⟨⟨Z581,Z4093,Z581,Z581⟩,Z1520,(R Z2327 u125 125),Z3498⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4166,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1790,(R (R Z2616 u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u119 Z1174 119),Z2030,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z369,Z4022,Z369,Z369⟩,(R (R Z1390 u95 95) u123 123),Z2223,Z3220⟩,⟨⟨Z620,Z4111,Z620,Z620⟩,(R u63 (R u31 Z1560 31) 63),Z2361,Z3609⟩,⟨Z938,(R u98 Z1836 98),Z2666,Z3827⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3958,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1214,Z2065,Z2958⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1421,Z2253,Z3335⟩,⟨⟨(R Z692 u16 16),Z4129,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u34 (R u1 Z1668 1) 34),Z2380,Z3680⟩,⟨(R u18 Z985 18),Z1887,(R (R Z2726 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z249,(R Z3975 u79 79),Z249,Z249⟩,(R u93 Z1273 93),Z2115,Z2995⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,Z1441,Z2274,Z3439⟩,⟨⟨(R u80 Z814 80),Z4150,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1746,Z2513,Z3735⟩,⟨(R u93 Z1058 93),Z1929,Z2768,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1121 82),(R u119 Z1996 119),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z336,Z4007,Z336,Z336⟩,Z1341,(R (R Z2193 u47 47) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4098,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1529 93),Z2333,Z3524⟩,⟨(R u18 (R Z900 u2 2) 18),Z1796,(R u119 Z2627 119),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,Z2045,(R u119 Z2891 119)⟩,⟨⟨(R Z378 u16 16),Z4026,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1394,Z2230,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z644 u29 29),Z4117,(R Z644 u29 29),(R Z644 u29 29)⟩,(R u63 (R u31 Z1572 31) 63),Z2365,Z3620⟩,⟨Z951,Z1850,Z2682,Z3831⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3962 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1222,Z2076,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,Z1426,Z2257,Z3342⟩,⟨⟨(R u80 Z699 80),Z4134,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3686⟩,⟨(R u82 Z1000 82),Z1898,Z2733,Z3864⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z3979 u79 79),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1285,(R u34 Z2131 34),Z3004⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,(R u93 Z1479 93),Z2294,Z3458⟩,⟨⟨(R u80 Z818 80),Z4154,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1763,Z2539,Z3756⟩,⟨Z1072,(R u98 Z1938 98),Z2783,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3929,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u31 Z1134 31),Z2017,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R Z348 u79 79),Z4012,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1355,Z2205,(R Z3123 u128 128)⟩,⟨⟨(R u80 Z597 80),Z4102,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u93 Z1534 93),Z2343,Z3553⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2647,Z3803⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,Z1200,Z2054,Z2920⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,Z1402,Z2239,Z3317⟩,⟨⟨(R u93 Z663 93),Z4121,(R u93 Z663 93),(R u93 Z663 93)⟩,(R u31 Z1611 31),Z2370,Z3641⟩,⟨Z963,Z1862,Z2694,Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3967 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1226,Z2091,Z2969⟩,⟨⟨(R Z509 u66 66),Z4047,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1430,Z2262,Z3392⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,(R u98 Z1731 98),(R u80 Z2474 80),Z3716⟩,⟨(R u82 Z1011 82),Z1904,(R Z2751 u125 125),Z3874⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,(R u18 Z1303 18),(R u98 Z2148 98),Z3016⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2302 u47 47) u61 61),Z3464⟩,⟨⟨(R u80 Z822 80),Z4158,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1768,(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨(R u18 Z1087 18),(R u98 Z1948 98),Z2793,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),(R (R Z1979 u47 47) u55 55),Z2801⟩,⟨⟨Z308,Z3994,Z308,Z308⟩,(R u82 Z1322 82),(R u98 Z2158 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z569,Z4086,Z569,Z569⟩,Z1500,(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4163,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1781,Z2594,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u119 Z1165 119),Z2025,Z2872⟩,⟨⟨Z359,Z4019,Z359,Z359⟩,Z1381,(R Z2220 u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z615,Z4108,Z615,Z615⟩,Z1540,Z2357,Z3601⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2656,Z3810⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3955,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1211,Z2062,Z2946⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1413,Z2245,Z3327⟩,⟨⟨Z681,Z4126,Z681,Z681⟩,(R (R Z1654 u95 95) u128 128),Z2377,Z3668⟩,⟨(R u18 Z971 18),Z1877,(R (R Z2721 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3972 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u93 Z1262 93),Z2109,Z2989⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,Z1438,Z2271,Z3434⟩,⟨⟨(R u31 Z738 31),Z4144,(R u31 Z738 31),(R u31 Z738 31)⟩,(R u98 Z1740 98),Z2499,Z3724⟩,⟨(R Z1044 u29 29),(R u34 Z1916 34),Z2761,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3919 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u119 Z1987 119),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z326,Z4000,Z326,Z326⟩,(R u82 Z1332 82),Z2170,Z3112⟩,⟨⟨Z585,Z4094,Z585,Z585⟩,(R Z1521 u29 29),(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4167,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1792,(R (R Z2619 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1176 u95 95),Z2031,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z374 u16 16),Z4023,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1391 u123 123),Z2224,Z3221⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,(R u63 (R u31 Z1562 31) 63),Z2362,Z3613⟩,⟨Z940,(R u98 Z1837 98),Z2671,Z3828⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3959,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1215,Z2067,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1423,Z2254,Z3337⟩,⟨⟨(R Z694 u16 16),Z4130,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u34 (R u1 Z1669 1) 34),Z2381,Z3682⟩,⟨(R u82 Z997 82),Z1888,(R u119 Z2727 119),Z3861⟩⟩,⟨⟨⟨Z261,(R Z3976 u79 79),Z261,Z261⟩,(R u93 Z1274 93),(R u34 Z2119 34),Z2997⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1444,Z2275,Z3445⟩,⟨⟨(R u80 Z815 80),Z4151,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1751,Z2525,Z3737⟩,⟨(R u93 Z1063 93),(R u98 Z1932 98),Z2778,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3925,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1126,(R Z2006 u111 111),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z342,Z4008,Z342,Z342⟩,(R u31 Z1342 31),(R (R Z2195 u47 47) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z590 u16 16),Z4099,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u93 Z1530 93),Z2339,Z3525⟩,⟨(R u82 Z901 82),Z1799,(R u119 Z2632 119),Z3799⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,Z1192,Z2046,Z2897⟩,⟨⟨(R Z379 u16 16),Z4027,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1397,Z2233,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u93 Z650 93),Z4118,(R u93 Z650 93),(R u93 Z650 93)⟩,(R u63 (R u31 Z1573 31) 63),Z2367,Z3632⟩,⟨Z952,Z1852,Z2690,Z3832⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3963 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1223,Z2077,Z2965⟩,⟨⟨Z471,Z4044,Z471,Z471⟩,Z1427,Z2258,Z3378⟩,⟨⟨(R u80 Z700 80),Z4135,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3688⟩,⟨(R u82 Z1007 82),Z1900,(R u119 Z2738 119),Z3866⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3980 u79 79),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1288,(R u34 Z2134 34),Z3010⟩,⟨⟨Z546,Z4075,Z546,Z546⟩,(R u93 Z1481 93),(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨⟨(R u80 Z819 80),Z4155,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1764,(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨Z1076,(R u98 Z1942 98),Z2787,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u31 Z1146 31),Z2018,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R Z350 u79 79),Z4014,(R Z350 u79 79),(R Z350 u79 79)⟩,(R Z1365 u59 59),Z2211,Z3177⟩,⟨⟨(R u80 Z598 80),Z4103,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u93 Z1535 93),Z2345,Z3564⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2652,Z3805⟩⟩,⟨⟨⟨Z173,Z3950,Z173,Z173⟩,Z1201,Z2055,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4031,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1404,Z2240,Z3318⟩,⟨⟨(R u93 Z664 93),Z4122,(R u93 Z664 93),(R u93 Z664 93)⟩,(R (R Z1632 u16 16) u64 64),Z2371,Z3644⟩,⟨Z964,Z1866,Z2696,Z3839⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3968 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1227,Z2093,Z2971⟩,⟨⟨(R Z510 u66 66),Z4048,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1432,Z2265,Z3395⟩,⟨⟨(R u80 Z713 80),Z4139,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u98 Z1732 98),(R u80 Z2476 80),Z3718⟩,⟨Z1021,Z1905,Z2753,Z3875⟩⟩,⟨⟨⟨Z302,Z3984,Z302,Z302⟩,(R u18 Z1306 18),(R u98 Z2151 98),Z3017⟩,⟨⟨Z558,Z4080,Z558,Z558⟩,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2307,Z3467⟩,⟨⟨(R u80 Z823 80),Z4159,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1770,(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨(R u18 Z1089 18),(R u98 Z1949 98),Z2794,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
