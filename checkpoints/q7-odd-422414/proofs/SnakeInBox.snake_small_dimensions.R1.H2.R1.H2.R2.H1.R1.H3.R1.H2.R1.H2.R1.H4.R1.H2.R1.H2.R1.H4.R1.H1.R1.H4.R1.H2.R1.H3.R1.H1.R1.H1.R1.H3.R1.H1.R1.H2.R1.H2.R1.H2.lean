import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 113260167282716) (lf 548875) (lf 548875)) (lf 96768768688294) (lf 7583965257) (lf 134156727763122)) (node (node (lf 116560313417877) (lf 133053121708086) (lf 116560313417877) (lf 116560313417877)) (lf 11437260579666835849238) (lf 5973401685) (lf 3244303)) (node (node (lf 33537319477261) (lf 16913309820) (lf 33537319477261) (lf 33537319477261)) (lf 139100906021021) (lf 6376087631) (lf 3244363)) (node (lf 1876149) (lf 14564270217) (lf 59930565173323) (lf 3506547))) (node (node (node (lf 900812294652559497) (lf 113260301500446) (lf 900812294652559497) (lf 900812294652559497)) (lf 132503030849681) (lf 63227757748243) (lf 16712114409)) (node (node (lf 14429659287) (lf 14362001475) (lf 14429659287) (lf 14429659287)) (lf 3825541145) (lf 1117012018828214424) (lf 3522847)) (node (lf 17044242358287) (lf 1441185969377509408) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 1384489) (lf 129207314784459) (lf 68727060930667) (lf 3359103))) (node (node (node (lf 43431850270731) (lf 14630469667) (lf 43431850270731) (lf 43431850270731)) (lf 133603213615283) (lf 6241853525) (lf 1711436585663037532)) (node (node (lf 119307817394313) (lf 131955220676686) (lf 119307817394313) (lf 119307817394313)) (lf 94902964506261946789871642) (lf 120410617757850) (lf 3309875)) (node (lf 2214846489) (lf 1630279) (lf 1892455) (lf 3473761)) (node (lf 15637749897) (lf 15906480331) (lf 8855504637150434525356) (lf 119856431841296))) (node (node (node (lf 936845490254913676) (lf 15436464230) (lf 936845490254913676) (lf 936845490254913676)) (lf 12148170901) (lf 48934106587159) (lf 2040049)) (node (node (lf 32437673615371) (lf 128657491050586) (lf 32437673615371) (lf 32437673615371)) (lf 4094124085) (lf 121510733455517) (lf 3506497)) (node (lf 88521223381137) (lf 15503909063) (lf 1908841) (lf 3391851)) (node (lf 4094009387) (lf 12322848423588720590862) (lf 16174948529) (lf 117657945423896)))) (node (node (node (node (lf 1630345) (lf 15369207836) (lf 1630345) (lf 1630345)) (lf 11745444006) (lf 132505178595533) (lf 68727329415221)) (node (node (lf 30238650343447) (lf 113262180548666) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 5973286937) (lf 3424537)) (node (node (lf 121506840682651) (lf 16644882534) (lf 121506840682651) (lf 121506840682651)) (lf 516151) (lf 6375989279) (lf 3408207)) (node (lf 1324087979945549858) (lf 50033081294923) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 5033287691) (lf 15369224222) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 120410953392339) (lf 136905641238713)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 101717107875993) (lf 51133398212635) (lf 3260709)) (node (lf 86441664369572064459407374) (lf 680003) (lf 128658297356515) (lf 3359067)) (node (lf 3288670217) (lf 128657491853515) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 1216014781417381898) (lf 16107044899) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 133053390684339) (lf 14564368595) (lf 16980549869)) (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584825526706189451290) (lf 8389369947) (lf 3522871)) (node (lf 2214830105) (lf 56630687948871) (lf 1612345848116297798) (lf 3162467)) (node (lf 58827831861259) (lf 14027432077) (lf 62129722695729) (lf 131951059927056))) (node (node (node (lf 3422724115) (lf 2031790) (lf 3422724115) (lf 3422724115)) (lf 16443187381) (lf 12617996333166656897046) (lf 3227907)) (node (node (lf 85232590831888008332066826) (lf 138553095848026) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 68723570860085) (lf 139103053717661) (lf 3195205)) (node (lf 88521156264080) (lf 7047028807) (lf 13282160193960214593576) (lf 3244397)) (node (lf 7315267629) (lf 114363102478534) (lf 64329148424243) (lf 126454038577176)))) (node (node (node (node (lf 108862792450184) (lf 133051376877596) (lf 108862792450184) (lf 108862792450184)) (lf 3288670225) (lf 132505178595473) (lf 136905641320661)) (node (node (lf 47830836371475) (lf 15369453626) (lf 47830836371475) (lf 47830836371475)) (lf 101167352135830) (lf 136903762043081) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 16644915306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228309023) (lf 5973352481) (lf 3539279)) (node (lf 127005338443943) (lf 50033081278475) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 15944059559947) (lf 133051511095326) (lf 15944059559947) (lf 15944059559947)) (lf 32439284424723) (lf 119861130461395) (lf 16711884985)) (node (node (lf 48929945346069) (lf 2031683) (lf 48929945346069) (lf 48929945346069)) (lf 136901614182553) (lf 12765570287405265141786) (lf 3309863)) (node (lf 10738720922) (lf 11953940565911115726914) (lf 827491) (lf 3490139)) (node (lf 12416524455) (lf 6241755211) (lf 139104396091627) (lf 85771570872336))) (node (node (node (lf 114910844559501) (lf 12215238710) (lf 114910844559501) (lf 114910844559501)) (lf 4094107701) (lf 14832836821) (lf 16980484285)) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 68725718605853) (lf 3440955)) (node (lf 270365) (lf 127007486189767) (lf 128108608643271) (lf 3408231)) (node (lf 129204361732267) (lf 8707854109071898132620) (lf 1657386792527921200) (lf 85772107743256))) (node (node (node (lf 5570256915) (lf 113261912113206) (lf 5570256915) (lf 5570256915)) (lf 9002857885867424759956) (lf 119311441748119) (lf 3350935)) (node (node (lf 120409073885339) (lf 15705350250) (lf 120409073885339) (lf 120409073885339)) (lf 8389107765) (lf 1135028616763703452) (lf 3342661)) (node (lf 811043) (lf 99135754527527676485877768) (lf 136904835915977) (lf 3457393)) (node (lf 11611234445) (lf 1712209) (lf 1666395641519685682) (lf 16644243480)))) (node (node (node (node (lf 11342651529) (lf 11678236702) (lf 11342651529) (lf 11342651529)) (lf 97318524526737) (lf 63227757764691) (lf 134706483601589)) (node (node (lf 10671562903) (lf 133053390143546) (lf 10671562903) (lf 10671562903)) (lf 3825655861) (lf 136903761928345) (lf 3408159)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 3825606689) (lf 1585318751787155488) (lf 3342675)) (node (lf 12282355879) (lf 99740291179273090748661770) (lf 129758144315562) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 92487031301390908245950482) (lf 1744981) (lf 68727329366109)) (node (node (lf 84628054252200188107210760) (lf 13825253454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064487979) (lf 120960977617098) (lf 3326251)) (node (lf 18144022470681) (lf 1745101) (lf 1876195) (lf 3318163)) (node (lf 11879653513) (lf 7315628109) (lf 139104127639725) (lf 102264245534736))) (node (node (node (lf 114910844690577) (lf 14362722390) (lf 114910844690577) (lf 114910844690577)) (lf 7852236853) (lf 16443416725) (lf 778303)) (node (node (lf 50029725442067) (lf 138552827412566) (lf 50029725442067) (lf 50029725442067)) (lf 103366643826842) (lf 6241755165) (lf 3350935)) (node (lf 270353) (lf 15503794375) (lf 127558852821190) (lf 3211625)) (node (lf 128654538801323) (lf 44535523106831) (lf 16175177937) (lf 100065759117336))) (node (node (node (lf 10182981059645553156114) (lf 15369420854) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 31339772698647) (lf 972895731106496662) (lf 3547567)) (node (node (lf 119859250954395) (lf 16242221170) (lf 119859250954395) (lf 119859250954395)) (lf 103916399665309) (lf 778327) (lf 3342663)) (node (lf 1482921) (lf 14564335817) (lf 8855486620552901755048) (lf 3359091)) (node (lf 15906349229) (lf 5436465169) (lf 134706483585203) (lf 11678220316))))) (node (node (node (node (node (lf 1161964990027153418) (lf 117658213859356) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 96768768688294) (lf 5436416017) (lf 133605831098546)) (node (node (lf 1237015) (lf 16644489270) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 5973401673) (lf 3522833)) (node (node (lf 51131384569877) (lf 128658296356966) (lf 51131384569877) (lf 51131384569877)) (lf 1135011022429913260) (lf 6376087583) (lf 3342667)) (node (lf 125356406571176) (lf 15638012041) (lf 59930564976683) (lf 3539315))) (node (node (node (lf 5033271307) (lf 117658348077086) (lf 5033271307) (lf 5033271307)) (lf 132503030833297) (lf 63228026183699) (lf 16712114393)) (node (node (lf 118209782161559) (lf 14630469699) (lf 118209782161559) (lf 118209782161559)) (lf 11511025036863824265240) (lf 1794139) (lf 3178789)) (node (lf 86441664369572614550798358) (lf 1441184869865881632) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 3288670247) (lf 129207314800843) (lf 62129722712141) (lf 3383707))) (node (node (node (lf 43432789811215) (lf 1876003) (lf 43432789811215) (lf 43432789811215)) (lf 133603213631667) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 119309428072601) (lf 133054732320846) (lf 119309428072601) (lf 119309428072601)) (lf 11584834534455804051498) (lf 1810525) (lf 3326259)) (node (lf 2214846481) (lf 47834058006599) (lf 57731273482311) (lf 3490145)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 9298240007367613317292) (lf 15369109520))) (node (node (node (lf 936845490254913672) (lf 15704899690) (lf 936845490254913672) (lf 936845490254913672)) (lf 16443154611) (lf 48934106488855) (lf 16913465584)) (node (node (lf 50029859659787) (lf 131956025983066) (lf 50029859659787) (lf 50029859659787)) (lf 4094124077) (lf 139103053766861) (lf 3522881)) (node (lf 88521290514584) (lf 1646665) (lf 62129454243913) (lf 3457387)) (node (lf 7315234859) (lf 12322848423038629232654) (lf 1085497268139327664) (lf 119856968712216)))) (node (node (node (node (lf 1368215) (lf 126454307012636) (lf 1368215) (lf 1368215)) (lf 1450033) (lf 114912858316945) (lf 13724904574675183108148)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 12691760790363645214744) (lf 3522841)) (node (node (lf 121506572230805) (lf 138553901154406) (lf 121506572230805) (lf 121506572230805)) (lf 516127) (lf 6241853521) (lf 3440975)) (node (lf 1324114368224616482) (lf 58829174317131) (lf 1630361895557480490) (lf 3342709))) (node (node (node (lf 2885902347) (lf 126454441230366) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 133605092925651) (lf 136905641107641)) (node (node (lf 14429905047) (lf 15704342595) (lf 14429905047) (lf 14429905047)) (lf 136901614297257) (lf 12765570287955625001034) (lf 3309861)) (node (lf 88521357615255) (lf 811075) (lf 133056343867619) (lf 3391835)) (node (lf 7046832169) (lf 128657491869899) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 1187857) (lf 16241279011) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 14832804051) (lf 16980549853)) (node (node (lf 7969822186296669536392) (lf 14362124374) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834533905444192282) (lf 6241869853) (lf 3211577)) (node (lf 2214830105) (lf 12027664488512367419458) (lf 1612345848116297766) (lf 3309923)) (node (lf 10994520700901422022666) (lf 15906611405) (lf 62129722499121) (lf 133050571571216))) (node (node (node (lf 3422740499) (lf 16912859260) (lf 3422740499) (lf 3422740499)) (lf 12685058197) (lf 12617996333166656798742) (lf 3260675)) (node (node (lf 85232590957988797898440714) (lf 15435874405) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723570860077) (lf 139103053652125) (lf 3227973)) (node (lf 319523) (lf 5973352521) (lf 136905372803303) (lf 3285391)) (node (lf 7315365933) (lf 13960339658) (lf 63228563054643) (lf 128653061865496)))) (node (node (node (node (lf 40133852274697) (lf 16644276252) (lf 40133852274697) (lf 40133852274697)) (lf 7583703081) (lf 1080978823225868432) (lf 136905641320629)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 101167352037526) (lf 119311441666201) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 138554169589866) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094107697) (lf 1585318752055656528) (lf 3244369)) (node (lf 12282306727) (lf 58829174300683) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 16644292638) (lf 24740957921293) (lf 24740957921293)) (lf 63225878470707) (lf 133055269994707) (lf 136904835801273)) (node (node (lf 48932092911641) (lf 16912449603) (lf 48932092911641) (lf 48932092911641)) (lf 833265998702641304) (lf 121510733439179) (lf 3162411)) (node (lf 10738720918) (lf 1679561) (lf 860261) (lf 3539291)) (node (lf 11342766217) (lf 6241787981) (lf 132507057873101) (lf 86871082516496))) (node (node (node (lf 97317584773257) (lf 12483674170) (lf 97317584773257) (lf 97317584773257)) (lf 3825639445) (lf 16443449557) (lf 16980353213)) (node (node (lf 17044376608787) (lf 131955757547606) (lf 17044376608787) (lf 17044376608787)) (lf 102816351084699) (lf 8389369941) (lf 3473723)) (node (lf 2214797329) (lf 13893181639) (lf 128108608643239) (lf 3424615)) (node (lf 129205167038635) (lf 1695823) (lf 1657386792527724592) (lf 86871619387416))) (node (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (lf 1499191) (lf 118211661586583) (lf 3449251)) (node (node (lf 120409073901723) (lf 16107044965) (lf 120409073901723) (lf 120409073901723)) (lf 4094009373) (lf 1135028616763637916) (lf 3162439)) (node (lf 368681) (lf 14027399367) (lf 136904835915945) (lf 3482023)) (node (lf 15906218155) (lf 5436465229) (lf 1666395090623021106) (lf 138548666662936)))) (node (node (node (node (lf 13490135177) (lf 100066161770526) (lf 13490135177) (lf 13490135177)) (lf 132503030849709) (lf 63228026200147) (lf 9150688575524852891828)) (node (node (lf 100615985504407) (lf 16644522042) (lf 100615985504407) (lf 100615985504407)) (lf 3825655849) (lf 1117012018962530504) (lf 3440927)) (node (node (lf 1302559) (lf 16644980850) (lf 1302559) (lf 1302559)) (lf 1441185969646010416) (lf 1585317652275527712) (lf 3359063)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 1062978719843958954) (lf 3473789))) (node (node (node (lf 112161729937549) (lf 12482723875) (lf 112161729937549) (lf 112161729937549)) (lf 92487031319405306755432466) (lf 5973385299) (lf 68727329366077)) (node (node (lf 119307817394327) (lf 15369617486) (lf 119307817394327) (lf 119307817394327)) (lf 33539064487963) (lf 120960977617050) (lf 3211569)) (node (lf 2214846493) (lf 1876173) (lf 1908965) (lf 3375457)) (node (lf 15637815465) (lf 100344827939109294114947084) (lf 130307900154029) (lf 9664225296))) (node (node (node (lf 792721505079361672) (lf 14631157850) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852171285) (lf 9003002018649834406036) (lf 25636356158)) (node (node (lf 50031738724379) (lf 14630559834) (lf 50031738724379) (lf 50031738724379)) (lf 103366643761306) (lf 8389369885) (lf 3375425)) (node (lf 88521357631641) (lf 127008023109831) (lf 127558852821158) (lf 3309929)) (node (lf 128655344107691) (lf 43435743043599) (lf 16175177905) (lf 102264782405656))) (node (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 118761685827734) (lf 3383707)) (node (node (lf 119859250970779) (lf 2031717) (lf 119859250970779) (lf 119859250970779)) (lf 139100906021045) (lf 778319) (lf 3424585)) (node (lf 1876137) (lf 15638077641) (lf 9150634525732254580904) (lf 3391859)) (node (lf 15906218125) (lf 62127843434513) (lf 133605898215603) (lf 100066027552796))))) (node (node (node (node (node (lf 1237129) (lf 119857237147676) (lf 1237129) (lf 1237129)) (lf 11812593834) (lf 7583965201) (lf 2007157)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957927) (lf 5973401625) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135011022027194524) (lf 6376054863) (lf 3375437)) (node (lf 1368103) (lf 8560262142083443769480) (lf 1630362445917470794) (lf 3178869))) (node (node (node (lf 1812062219) (lf 119857371365406) (lf 1812062219) (lf 1812062219)) (lf 132503030800529) (lf 102157552558725185994768402) (lf 16712114361)) (node (node (lf 12282224791) (lf 827459) (lf 12282224791) (lf 12282224791)) (lf 101717107974297) (lf 51133398278219) (lf 3195173)) (node (lf 86441664369572614550798350) (lf 581699) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 3825541159) (lf 119860593524939) (lf 62129722712109) (lf 3408255))) (node (node (node (lf 43432789794827) (lf 15435874339) (lf 43432789794827) (lf 43432789794827)) (lf 102266796671155) (lf 5973385237) (lf 1711436585662906428)) (node (node (lf 6789122479188201341064) (lf 16644685902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455804051482) (lf 6241869909) (lf 3359031)) (node (lf 2214846481) (lf 56630151028807) (lf 57731273482279) (lf 3514795)) (node (lf 1400875) (lf 14832771277) (lf 1974385) (lf 126453501706256))) (node (node (node (lf 7674638256168252833928) (lf 16107552880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685090997) (lf 47834326425623) (lf 3162371)) (node (node (lf 50031738740763) (lf 133055537627226) (lf 50031738740763) (lf 50031738740763)) (lf 4094124061) (lf 121510733389981) (lf 3547567)) (node (lf 88521290514576) (lf 5436416071) (lf 62129454243881) (lf 3506539)) (node (lf 4094042157) (lf 114912858300615) (lf 1990771) (lf 10201374744)))) (node (node (node (node (lf 1630359) (lf 128653330300956) (lf 1630359) (lf 1630359)) (lf 3288702993) (lf 132505178595529) (lf 13724936101521842143284)) (node (node (lf 47832447000599) (lf 119859250413626) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 136903762043093) (lf 3244315)) (node (node (lf 121508719763613) (lf 131957099724906) (lf 121508719763613) (lf 121508719763613)) (lf 4228341815) (lf 6241853473) (lf 3457359)) (node (lf 100617059377319) (lf 58829979623499) (lf 130307900334283) (lf 3252619))) (node (node (node (lf 5033385995) (lf 128653464518686) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 133605361361107) (lf 16712016089)) (node (node (lf 963870386419859607) (lf 16107044931) (lf 963870386419859607) (lf 963870386419859607)) (lf 136901614297241) (lf 12765570287955625000986) (lf 3326245)) (node (lf 87971601793174) (lf 696393) (lf 133056612303075) (lf 3440987)) (node (lf 7046897705) (lf 1679437) (lf 62129722466349) (lf 3539327))) (node (node (node (lf 26940249612303) (lf 2031651) (lf 26940249612303) (lf 26940249612303)) (lf 3825639475) (lf 16443416787) (lf 16980549821)) (node (node (lf 7969822190145161576584) (lf 15369683030) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648939) (lf 68725718605909) (lf 3359035)) (node (lf 2214830097) (lf 12027736546106405347394) (lf 1612345848116068390) (lf 3342691)) (node (lf 10994736873683535806474) (lf 14832738445) (lf 62129454063665) (lf 16644177936))) (node (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 102815008792731) (lf 15436914790) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 1135028616763703500) (lf 3260741)) (node (lf 352291) (lf 7047094345) (lf 132506789404873) (lf 3375473)) (node (lf 11879686315) (lf 13960339654) (lf 1666395641519816786) (lf 131951596797976)))) (node (node (node (node (lf 1188972293469110281) (lf 138548935098396) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 7583703057) (lf 1728595) (lf 139104664576213)) (node (node (lf 47832447049751) (lf 128655343566906) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 136903762043033) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 133057014022256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094107681) (lf 1585318752055656480) (lf 3162451)) (node (lf 127005875314855) (lf 58829979607051) (lf 129758144512202) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 138549069316126) (lf 42333143965709) (lf 42333143965709)) (lf 63225610002451) (lf 133055538430163) (lf 1121530463204868280)) (node (node (lf 84628054144109948558278664) (lf 117661569302606) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1116994424494424216) (lf 121510733373595) (lf 3244331)) (node (lf 10671571094) (lf 1745097) (lf 893029) (lf 3244381)) (node (lf 15637749927) (lf 7315529805) (lf 132507057873069) (lf 11678122000))) (node (node (node (lf 114909770817673) (lf 1425475) (lf 114909770817673) (lf 114909770817673)) (lf 7852204085) (lf 16443482325) (lf 139104664395965)) (node (node (lf 32437673631771) (lf 133055269191766) (lf 32437673631771) (lf 32437673631771)) (lf 846779546229620890) (lf 6241820701) (lf 3506491)) (node (lf 2214797329) (lf 127008023060679) (lf 128108608413863) (lf 3457383)) (node (lf 129205167055019) (lf 44535523139655) (lf 1657386792259289136) (lf 10200834072))) (node (node (node (lf 15944596496403) (lf 119858981978166) (lf 15944596496403) (lf 15944596496403)) (lf 31339772796967) (lf 118761685926086) (lf 3482023)) (node (node (lf 102265185861787) (lf 16108003440) (lf 102265185861787) (lf 102265185861787)) (lf 8389107757) (lf 1135028616360984732) (lf 3211591)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 136905372803273) (lf 3506545)) (node (lf 12685025453) (lf 5436465225) (lf 134706483716307) (lf 86871887822876)))) (node (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 63228026216531) (lf 9298262528114529304756)) (node (node (lf 118208171548823) (lf 138550948364346) (lf 118208171548823) (lf 118208171548823)) (lf 3825655833) (lf 977398781112287384) (lf 3473695)) (node (node (lf 18144022454295) (lf 138554706460786) (lf 18144022454295) (lf 18144022454295)) (lf 1441185969646010400) (lf 1859683) (lf 3408215)) (node (lf 15503581351) (lf 120410416455883) (lf 129207784521898) (lf 3506557))) (node (node (node (lf 112161730035853) (lf 13825064995) (lf 112161730035853) (lf 112161730035853)) (lf 102816619602099) (lf 6241820755) (lf 68727329235005)) (node (node (lf 119307817394325) (lf 126457662455886) (lf 119307817394325) (lf 119307817394325)) (lf 33539064422427) (lf 120960977551514) (lf 3162419)) (node (lf 2214846493) (lf 1876181) (lf 1941733) (lf 3408225)) (node (lf 12416524425) (lf 14027432139) (lf 9298240007368016167116) (lf 113259361976336))) (node (node (node (lf 936836693155217544) (lf 1425509) (lf 936836693155217544) (lf 936836693155217544)) (lf 12416622771) (lf 1761367) (lf 2072825)) (node (node (lf 32437673615379) (lf 15369715802) (lf 32437673615379) (lf 32437673615379)) (lf 102816283967642) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 88521357631633) (lf 14430101703) (lf 127558852591782) (lf 3342697)) (node (lf 1417261) (lf 12322848423588720623686) (lf 16175145169) (lf 10201096216))) (node (node (node (lf 117108525703317) (lf 128655075131446) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835947558) (lf 118211594469526) (lf 3178761)) (node (node (lf 1286173) (lf 2031845) (lf 1286173) (lf 1286173)) (lf 103916399599773) (lf 778271) (lf 3162443)) (node (lf 1482925) (lf 14027399305) (lf 9150666052578913616040) (lf 3424627)) (node (lf 8707709976289488486540) (lf 7583965261) (lf 134156727894226) (lf 102265050841116))))) (node (node (node (node (node (lf 1368201) (lf 10469810204) (lf 1368201) (lf 1368201)) (lf 11812593830) (lf 101553901283135817486237712) (lf 68727329415253)) (node (node (lf 47830433718291) (lf 12482797626) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957911) (lf 5973385241) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 133056342933606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 516155) (lf 6376054815) (lf 3359055)) (node (lf 56628540153895) (lf 1663051) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 2885804043) (lf 10604027934) (lf 2885804043) (lf 2885804043)) (lf 1080961228892078224) (lf 102158438020455122562727954) (lf 136905641238745)) (node (node (lf 14429708439) (lf 1876035) (lf 14429708439) (lf 14429708439)) (lf 136901614297269) (lf 51133398278171) (lf 3227941)) (node (lf 86441664369572614550765582) (lf 614467) (lf 133606435250403) (lf 3211609)) (node (lf 3825606697) (lf 128656686547147) (lf 68726792478765) (lf 3441023))) (node (node (node (lf 1215988393138315274) (lf 15704342563) (lf 1215988393138315274) (lf 1215988393138315274)) (lf 133053122248883) (lf 7852499029) (lf 1711436585126035516)) (node (node (lf 7969714099905612644488) (lf 138552290541646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455803985946) (lf 6241869901) (lf 3424567)) (node (lf 270367) (lf 56630687899719) (lf 56631493189671) (lf 3539297)) (node (lf 58827831877675) (lf 15906513101) (lf 62129722695761) (lf 128652524994576))) (node (node (node (lf 1812111379) (lf 16241770610) (lf 1812111379) (lf 1812111379)) (lf 12416622741) (lf 12617996333166656897094) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 16644784218) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 8389107771) (lf 139103053766813) (lf 3178821)) (node (lf 88521290481808) (lf 5973286983) (lf 13282128667113555558440) (lf 3539307)) (node (lf 3288702989) (lf 114363102478534) (lf 64329148555315) (lf 15369175064)))) (node (node (node (node (lf 1630375) (lf 131951865233436) (lf 1630375) (lf 1630375)) (lf 7583703085) (lf 114912858284177) (lf 139104933028083)) (node (node (lf 30238650327059) (lf 12483076154) (lf 30238650327059) (lf 30238650327059)) (lf 101167352135846) (lf 119311441764505) (lf 3277083)) (node (node (lf 6936696433977169445004) (lf 133056611369066) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4228341791) (lf 6241787937) (lf 3490127)) (node (lf 11745435815) (lf 58829979639883) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 5033517067) (lf 131951999451166) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 133605361377491) (lf 16712016057)) (node (node (lf 1253401) (lf 16241279043) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 12765570287955624935450) (lf 3162407)) (node (lf 87971601793174) (lf 696397) (lf 1876069) (lf 3473755)) (node (lf 11879653543) (lf 5436448843) (lf 110016824868412175078228012) (lf 83572547584016))) (node (node (node (lf 82209907429036952849055752) (lf 16912449571) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7852171315) (lf 14295916693) (lf 16980484317)) (node (node (lf 7969822190145161560200) (lf 126458199326806) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 68725718605901) (lf 3391803)) (node (lf 2214830097) (lf 118211393167559) (lf 1612345298024710182) (lf 3359079)) (node (lf 102816082665643) (lf 15906480269) (lf 1657386792527921232) (lf 138548129792016))) (node (node (node (lf 3422773267) (lf 12214362166) (lf 3422773267) (lf 3422773267)) (lf 16443154581) (lf 119311441748167) (lf 3326211)) (node (node (lf 120407194837147) (lf 15704342629) (lf 120407194837147) (lf 120407194837147)) (lf 4094074909) (lf 995415378645057692) (lf 3293509)) (node (lf 417827) (lf 7047159881) (lf 132506789404841) (lf 3408241)) (node (lf 12684992683) (lf 13893189830) (lf 1666395641519816754) (lf 133051108442136)))) (node (node (node (node (lf 10268844169) (lf 10603487262) (lf 10268844169) (lf 10268844169)) (lf 11216124826914660876304) (lf 50033618231379) (lf 139104664576181)) (node (node (lf 10256632915856673923090) (lf 131953878499386) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1515577) (lf 136903762026649) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 16644964464) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4094042145) (lf 1585318752055590944) (lf 3277139)) (node (lf 15503532199) (lf 99739700883462732043010058) (lf 129758144512170) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 1425443) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 133055538446547) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 119860592590926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1531963) (lf 120410684874907) (lf 3309867)) (node (lf 1318945) (lf 1876169) (lf 958565) (lf 3342685)) (node (lf 12416589993) (lf 5436448781) (lf 139104127639757) (lf 100065222246416))) (node (node (node (lf 114910844559497) (lf 13825851470) (lf 114910844559497) (lf 114910844559497)) (lf 4094074901) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 50029859676187) (lf 16644751446) (lf 50029859676187) (lf 50029859676187)) (lf 103366643826858) (lf 8389369933) (lf 3522875)) (node (lf 270361) (lf 14430052551) (lf 127008828350631) (lf 3506535)) (node (lf 102266259734699) (lf 44535523139599) (lf 16175177961) (lf 11678187544))) (node (node (node (lf 10182981059645284720658) (lf 12214640694) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772796951) (lf 118761685926038) (lf 3514795)) (node (node (lf 119857371906203) (lf 16241279077) (lf 119857371906203) (lf 119857371906203)) (lf 8389107741) (lf 778331) (lf 3293511)) (node (lf 1417385) (lf 15638012103) (lf 136904835670185) (lf 3539313)) (node (lf 15906250925) (lf 7583965263) (lf 134706483716275) (lf 10469269532)))) (node (node (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 50033618214931) (lf 9298276040562678857908)) (node (node (lf 12282175639) (lf 13825065027) (lf 12282175639) (lf 12282175639)) (lf 3825639449) (lf 1117012018962432152) (lf 3490079)) (node (node (lf 18144022421519) (lf 16913465468) (lf 18144022421519) (lf 18144022421519)) (lf 1441185969645944864) (lf 63229100089443) (lf 3424599)) (node (lf 15503646887) (lf 129206509478091) (lf 1941613) (lf 3539325))) (node (node (node (lf 17043571204107) (lf 14362001443) (lf 17043571204107) (lf 17043571204107)) (lf 133602945179827) (lf 7852433491) (lf 68726792364093)) (node (node (lf 119307280490633) (lf 128656685744206) (lf 119307280490633) (lf 119307280490633)) (lf 32439015923739) (lf 990912328639266970) (lf 3277107)) (node (lf 2214846489) (lf 125358554317000) (lf 2007269) (lf 3440993)) (node (lf 15637881001) (lf 14832738507) (lf 9298240007368016167084) (lf 117657408552976))) (node (node (node (lf 936845489248239752) (lf 1876142) (lf 936845489248239752) (lf 936845489248239752)) (lf 12685058227) (lf 48934106587207) (lf 2072817)) (node (node (lf 50029859659795) (lf 126458467762266) (lf 50029859659795) (lf 50029859659795)) (lf 1548349) (lf 139103053766869) (lf 3473729)) (node (lf 88521357598865) (lf 15503843527) (lf 127008761233574) (lf 3359083)) (node (lf 3288703019) (lf 12322848423588720623630) (lf 16175145137) (lf 113259898847256))) (node (node (node (lf 116560313385109) (lf 131953610063926) (lf 116560313385109) (lf 116560313385109)) (lf 11437260579666835947542) (lf 1777753) (lf 3211535)) (node (node (lf 51131384569883) (lf 16912449637) (lf 51131384569883) (lf 51131384569883)) (lf 139100906021037) (lf 6376087639) (lf 3195211)) (node (lf 1876141) (lf 15638143177) (lf 1925227) (lf 3473779)) (node (lf 97318524510375) (lf 5436448785) (lf 134156727894194) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed2490c42f08e9 0x13ec1ee4923842a 0xcfa493c3f7124b 0xfb41cf892986f2) (w 0xdcc1f5492b87de 0x8543e6492d87de 0x24c6050847a925f 0x24ce1cf833f069e)) (q (w 0x1a5a49ac7a30e9d 0x24e636d89378f46 0x1e8c36d493b8246 0xc2c0728122927b) (w 0x226c27b8147127f 0xfaa4a0c8e71066 0x19e437149438816 0xb624a2c3210dc7))) (q (q (w 0x48c4a0894781a2 0xc8436d867b0d2e 0xc240a3829d042a 0x20cc3f887cd09ee) (w 0xc8234bc8e71106 0xde42504949842a 0x16541f385f508ea 0x252e30a86490cba)) (q (w 0xfb24a6c5270ab1 0x28423e494f86f6 0x124e249833e92a3 0x17d42ca839f1266) (w 0x1854324853f12a2 0x254e18488509267 0x1cfa4aac53f1255 0x13f428c473f8f1e)))) (q (q (q (w 0x3944494957828e 0x1a5c48b495991be 0x2ac0538385081e 0x255423d8083000a) (w 0x193432f865d0bf2 0xe7c19f894f0746 0x24cc4a5853f0c2a 0x1a5c49584748d2f)) (q (w 0x1cea34bc6150a7e 0x1eac32d492b926e 0x252e34f86771267 0x1e8432d4955824e) (w 0x1e8c39d495b8cf6 0x257e3d187a092bb 0x258e32d89618e76 0x13dc18489658a32))) (q (q (w 0x1b324b3c8e71106 0x25a639d86cd8f46 0x25ae41784050f65 0x5d437787390d55) (w 0x1d524b7c33112db 0x25c62a787558cea 0x156234bc35d0d2d 0x12e24a7c351129e)) (q (w 0x1a5c46b49738746 0x6d42be46978cba 0x25de21784b892eb 0xfb44bcc3bd1251) (w 0x25f63d1876c92f7 0x1974488497f8f42 0xcfa34bc6971303 0x26162058983881e))))) (q (q (q (q (w 0x25024c3c00d0265 0x56c190854f04f2 0x20436d87530d3e 0x32c33d86730cee) (w 0x1e843d387ab019a 0x6dc242865b0fe2 0x56410a818312ce 0xc240ea820703a2)) (q (w 0x242444188690f9a 0x25cc14a84f9122e 0x17d42fb83f10816 0x16642ca83eb0a3a) (w 0x2419f849b073e 0xd7c1a9800f001a 0x197c32e853f0682 0x117430b86150c96))) (q (q (w 0xdf400849678c92 0x262633c86a086fb 0xfbc1f6839f1305 0x1da63c687689307) (w 0x15940ba85af0d4e 0x174c17082e3098e 0x1db418f85170baa 0x1e8433d86db0e76)) (q (w 0x1baa4c5c3070cb6 0x16be19885af0ed2 0x174c24084c703d6 0x1db418f85190a2e) (w 0x256c27c86db0e76 0x56410a84051162 0x8223b4c8fb09f2 0x263e0cc898d83aa)))) (q (q (q (w 0x1da418488691106 0x854202898b1136 0x213447d84f902b2 0xe7c473833f06c6) (w 0x24243e683ef0746 0x197c32e8637122e 0x260434b89671306 0xa423b4c53f0c2a)) (q (w 0x66414949838486 0x264612182d69317 0x157c0da894f0af9 0x259c3b485270ab2) (w 0x260432f865d0a7e 0xd041f746978d2e 0x253e172880e8ed3 0x259e40c81d51039))) (q (q (w 0xa524c0c0830521 0x21b24c9c54f030a 0x23224cac3070612 0x4924cbc4f709f2) (w 0x25ec1f7499981ca 0x15740df828e92f7 0x13f4412499b832a 0xc1c429499d89ee)) (q (w 0x26860ce855c933f 0x1a8c35ec7910d79 0x4d24d1c1750472 0xb9c18d49a58152) (w 0x26a6134861e934f 0x1d3e2e7897d0e9d 0x49a4a3c2df128d 0x25f618881410112)))))) (q (q (q (q (q (w 0x1b6a4d5c25d0489 0xe8c40649ad8d9a 0x25e24d7c8051002 0x66c2ad49b18892) (w 0x1e5c3cc873c9367 0x26de04e8132936b 0x3124dcc09d025d 0xc1c18f49bb8552)) (q (w 0x26fe3a28742937b 0x270e28b89c18dc2 0x1c3a4e2c7730e19 0x19cc363470f8e8a) (w 0x1b1e49585168ce7 0x1ca24e3c30d1039 0x272e39d89c98f46 0x1b3a36ac6770da9))) (q (q (w 0x273e34c89cd8f32 0x1e5236ac6d50e61 0x19c437849d19392 0xf9a4e9c6ad0662) (w 0x1e9c32d49d586b6 0x138c1ce84bc93af 0x124e247849293b3 0x276e41085071169)) (q (w 0x276c28485051045 0x27763d186c493b7 0x1a6c4efc78f0e3d 0x278e3d1871a93c3) (w 0xa524f2c9df0e15 0x138c19f49e78336 0x27ae4f1873a93d3 0x1a7a4f6c7990f2d)))) (q (q (q (w 0x1e4c35246778cee 0x60a34fc1750d96 0x1b9c19849ef919a 0x27ce480818293e3) (w 0x19c60ba86710d59 0x94e198825312d9 0x17fa356c3091035 0x27d629c896d8a7e)) (q (w 0x4d24fbc9c1063d 0x13e444549f981e6 0x27f60ea820293f7 0x17fa4ffc1d50b31) (w 0x13e428b4a018c1e 0x28163d187069407 0x28261f08a078e76 0x1c74505c7990e55))) (q (q (w 0xd3c1f64a0d895a 0x28464e2869c941f 0x284e42b85091031 0x82250ac19b0ab9) (w 0xb9440a4a178336 0x24f43d04a1985ce 0xbdc49ec65b063e 0x1fe417b886a9437)) (q (w 0x203417b8912943b 0x28861858818943f 0x208a34fc69f0545 0x20b2511c4f909fa) (w 0x289e4188a258a3e 0x9840404a2989fa 0x28b627e88289457 0x28be29c853f0bf9))))) (q (q (q (q (w 0x104a518c7450f55 0xfb41f78379077a 0x28d633a87709467 0x28de19a83390825) (w 0xfb23afc7a30ebd 0x10542604a3986be 0x1df63c7877c9477 0x1de251ec3bd0751)) (q (w 0xd741f647798f46 0x29060ad812e947f 0xefc1d34a43813a 0x42522c4bb0982) (w 0xfc41f64a4786ba 0x97413282d89493 0x29364d682c49497 0x1e443324a4f863a))) (q (q (w 0x5d400186a314a3 0x29563cc877a94a7 0x153c3bd87990ea1 0x1994001477b8be6) (w 0x27b43b746658cce 0x295e00683ec8ccf 0x1fc252cc1ed03b5 0x26b41634a5b853a)) (q (w 0x297627d88c2935b 0x231252fc4fb10e1 0x3cc25d4a6189f6 0x13dc27d88b694c7) (w 0x299e206833e94cb 0x29a632c82330595 0x1f8233cc6790dad 0x14e42954a6b853a)))) (q (q (q (w 0x29b636687948a57 0x22d2537c3a307dd 0x265c1d18a7189f2 0x19d436f499789f6) (w 0x13ec27e88208ceb 0x29d64ce83a314e7 0x81a53bc1c50411 0x7541024a79801e)) (q (w 0x6bc0dc8a4694f7 0x19d633a877094fb 0x17ca3b8c4fd1035 0x137c4f44a7f8466) (w 0x29c2540c4b913d3 0x13f440c4a7189f6 0x2a1627e882c9507 0x1b4c3b1c7730ec5))) (q (q (w 0x812369ca690b16 0x2a260f78a8783ea 0xb12545c1af0409 0x1e643b04a8d8466) (w 0x2a3e22684328ec3 0xb0a548c40d07d9 0x1e4438a4a938cf2 0x1bf63c886fc8e2b)) (q (w 0x2a5619883970dce 0x191a4a4c6591291 0x2c09a4a978b42 0x2a6e1a7847a9533) (w 0x174a54ec42f0981 0x1e3c3a94a9f8b42 0x2a8e1ad83ee9543 0x2c552c00f08f9))))))) (q (q (q (q (q (q (w 0x2aa6228833e954f 0x11da555c00f08f5 0xefc25d4aad86ea 0x2ac60be8226955f) (w 0x1b4a4d8c9b108f5 0xd7423e46d38a3e 0x2ad60bb82b49567 0x191a55bc7630b11)) (q (w 0x1b9a33dc67b0f2a 0x2946198800314a2 0x2ae6115823114a5 0xb7255dc2430529) (w 0x13fc42d4abd8486 0xa743eb4abf90b2 0x14e42944ac190a2 0x2b0e27d88568a53))) (q (q (w 0x13ca4fbc9f70a29 0x1462278c4f10672 0x1d143ba44f3880a 0x2b1621784768eeb) (w 0x17f2563c4931261 0x10b425d8ac988aa 0xb9452689bc9597 0x2b361d183e6949b)) (q (w 0x1302556caad08f9 0x90c3014aaf955e 0x2b462ab852a959f 0x1e92569c9630a29) (w 0x196c2558ad59416 0x2b6627b84c915af 0x2b6e1c4839114a1 0x2b761bd83730ab9)))) (q (q (q (w 0xc7256fc3a70971 0x17e430d4ae185ee 0x3cc16c4ae384c6 0x2b9e4a9865a95cb) (w 0x2ba62c582bf0be5 0x19ee255867b0e51 0x1462575c5a10b09 0x2942576c46b13d6)) (q (w 0x622577c41f082e 0x6262a785490aca 0x2bc61c780d7095d 0x494579c92b0a31) (w 0x48a57ac04307f2 0xe9257bc30f01aa 0x11f257cc33f0852 0x13242574afb86b6))) (q (q (w 0x2a2e545820895fb 0x2bfe25689cb0a29 0xe6433786d90e05 0x16dc2ca4b018006) (w 0x4ca582c39f1607 0x1dd43a14b0782be 0x2c2604c8b068eeb 0x5d42b282130ba1)) (q (w 0xcc437787390d56 0x191c221825905ea 0x2c2e3b687950c82 0x267c586c2430bfd) (w 0x182418e886712a6 0x2c3e178860504aa 0x3cc588c0a50269 0x28844a9899f1627))))) (q (q (q (q (w 0x13e451f8858962b 0x145c18b8646962f 0xbc458786429633 0x158c20085ce961f) (w 0x2c7607681309637 0x2c8650e8b1f82ba 0xc8c3da8a21133e 0x174c0d684050642)) (q (w 0x1db436d82130ba2 0x132459086469647 0x28844cf8b1510b6 0x2c5c28a4b158c6e) (w 0x159c19884d31616 0x1e4c39c87590dde 0xbd40ba86a50d56 0x2c54190831f04a2))) (q (q (w 0x101420088570f6a 0x174c1f883f707fa 0x217441b88550ba2 0x1e543b6873b0db6) (w 0x274a3acc6371646 0x2c8c28a81750886 0x1cec42e883710aa 0x20624e9c40107fa)) (q (w 0x2c5609b8147163a 0x1e5443589d30c81 0xfc41fb8857162e 0x2c5e32e886893a7) (w 0x3bc09849d393a6 0x2874591c15d1643 0x13dc541864710b6 0xbc43234a8390d6)))) (q (q (q (w 0x248c541851713a6 0x1e5439d886b0eb2 0x60c2da857c8eb3 0xf724e9c6190c22) (w 0x1452541c519140e 0x48a39fc71f0e7e 0xfdc2e74af395e6 0x2c9e2b7855a964b)) (q (w 0x16c428c83f710c9 0x13243d1886b0e76 0x16c632d8ad30f42 0x2ca63a585250a91) (w 0x1c8a595c1410fad 0x28c6235865b1462 0x196a4a5c94b127d 0x136c5694b2d8f4a))) (q (q (w 0x21ac18087f8965f 0xa4a598c4c90996 0x2b4a599c1930552 0x1e643d24b358992) (w 0x2ce632d8b378f2e 0x1bc41984b3b8c82 0x153c13d846a8de3 0x1d143d187570e36)) (q (w 0x190a13dc7430e76 0x65c5934b3d8f2a 0x156a0cbc1830b86 0x2cfe2ac8b27801e) (w 0x18540cb817713a6 0xce429385fd0c32 0x170c0bb8578832f 0x18d433085788c33)))))) (q (q (q (q (q (w 0x274e12289ab02f2 0x1dcc5a0c7a90cb5 0x1d3e3a785489687 0x1d625a2c6610825) (w 0x13240ee865b12be 0x197443585c3028e 0x167c42f88190622 0x2bb24afc8650672)) (q (w 0x4ba5a3c08d02ae 0x2c642e94b49826e 0x2c6639d876d0f2a 0x25763d0895d0a25) (w 0x28c2391c7450e45 0x191a518c0950622 0xb9c59bc65b166e 0x2d2e1218853133e))) (q (q (w 0x4cc38f808308d5 0x16c43d381370f1e 0x1eb22d8c5010cb6 0x2d3632d82cb0cf2) (w 0x2062536ca6d0c8d 0x1b943644b4f825e 0x196c13f87ad0d93 0x11d4006847696a3)) (q (w 0x2d4c246886896a7 0x2d5e308886896ab 0x267c5acc15715a5 0x125c5aec7d716b7) (w 0x60c2da866296bf 0x127c5b0c09f1666 0x18d224fc85f16be 0x2d8e3eb8b5f855a)))) (q (q (q (w 0x170c0bb8b5b0af2 0x2d725b2c85f0cc2 0x217c24f8b6516c2 0x2afc26486370672) (w 0x1804121823f10b6 0x9ea24fcb5516ae 0x1d143d5865b0ed2 0xfac1f885130e86)) (q (w 0x20644a985b084f7 0x9ec42b83491462 0x13245ab85fd0a3a 0x216455f849f10a2) (w 0x9ee430885b16aa 0x1e8c3fc81510eb1 0x2b9c16d87a101da 0x170c4af81dd03f2))) (q (q (w 0x21444e9866110ca 0x18dc19c859f10be 0x186224fc6110992 0x127c15686350bae) (w 0x1f5c2fe86010b1e 0x217c43484850c22 0x2d5442c86370672 0x2d5455f827b08fe)) (q (w 0xd741f7427b90b6 0x9ec58b886a8b63 0x16345ab85fc84f7 0x191a13dc27b0baf) (w 0x14543a187450f3a 0x1fe42cf8a1d02a2 0xb1230cc4f910d6 0x25440c495f85da))))) (q (q (q (q (w 0x274c4a9827f01e6 0xa5c15686c510a2 0x15e43ac86350f46 0x170c0bb81dd02a2) (w 0x167c42f866110ca 0x12143eb82290ff2 0x180442c861910d2 0x137c228845516a6)) (q (w 0x130425c84c309c2 0x9ee2eb827b0672 0x137e2e787750a25 0x75a2ebc00d0269) (w 0xb5c429461985a6 0x217c0cb827a8d8b 0x9ee23f8b52832f 0x4dc10580610f69))) (q (q (w 0x2c6c585404d809a 0x1e8c39d876d0a26 0x21544a9865b0f42 0x2184432885d106e) (w 0x274e1f5885707ee 0x341494b5590ca 0x2d2c5aa4b57801e 0x1925a5c4c909ee)) (q (w 0xaac14789230366 0x82c43486130306 0xfdc28b85d3026e 0x1dbc57383eb10ae) (w 0x1e5c3cc87a50e7a 0x2d2c30086050c82 0xf1c1e083ad0b3e 0x16cc43283cf0b76)))) (q (q (q (w 0x16dc43584c909ee 0x19642f8197067e 0xa3c0d9c00b0521 0x19425c885a9697) (w 0x65c19f83cb0782 0x15cc59f406590be 0x98c0c1861f16ab 0x19429385fd0c06)) (q (w 0x65c19f85b70b76 0x167c4e9406590be 0x29b4161419790ca 0x214c0e2830705ce) (w 0x8a42fd82430b3a 0x145a4e9c0650b3e 0x3940a384ad1396 0x145c0a3881894db))) (q (q (w 0x1e64218873d0152 0x189432082910f2e 0x132427b84a30c0a 0xb7c17386c496bb) (w 0x55c2b08b628d8b 0x144c28b85cf08fe 0x1e5c3cc873d0ede 0x17fc2c786c50c8e)) (q (w 0x215c1fb89d316ba 0x21ac264819707d6 0xce41d685b7078e 0x219427b80650b3e) (w 0x191c4cf8b388edf 0x16742fd86c505ae 0x170c26481f303f2 0x217c3b7865d10d6)))))))) (q (q (q (q (q (q (q (w 0x21a427b80650b3e 0x1dbe33088688d8b 0x90c4cf46c58d8a 0x21ac24f8ad913a7) (w 0x112427b84150cba 0x16441c3886900ca 0xcfc2c6844d0bfe 0x1b14032885f0782)) (q (w 0x174c02683e0893f 0x1cec3b6870b0a32 0x1c6c38f87a30f1e 0x1361fb84f908ce) (w 0x136c065809f032d 0x6407887f90102 0x16740c182b103ae 0x12f427c85f50c26))) (q (q (w 0x12143eb847f0796 0xfac42b8349009a 0x21ac1e083ad0b76 0xf3c2d988650b6e) (w 0x217c216833f078e 0x21642cf841510c2 0x19424f885b085e 0x1b1604a81228b1b)) (q (w 0x1b9407786a11032 0x143426d87ad0ff2 0x21440cb895315ce 0xf2c25e80d109f2) (w 0xfac42b8349009a 0x16dc43583c1075a 0x21841e383cf10ca 0x167c20a842f10b2)))) (q (q (q (w 0x216c216833f0b66 0x2d7c42f8065093e 0x12143eb847f0b1a 0x1d2c292874f0ac2) (w 0x120419886ef0e72 0x215420a804d0906 0x217441b85e50afe 0xfac42b83f70692)) (q (w 0xf041e383ad079e 0x10b419f85b310ca 0x216c217885910be 0x167c4308065093e) (w 0x3cc40c404d90d2 0x25fc32d419790a6 0x1d243c886e6893f 0x1ce43c4458d8662))) (q (q (w 0x1a860db82928b6f 0x21aa373c00d0529 0x16ec0c1474f8cba 0x25fe2268613067e) (w 0x156a5aec1d70b39 0x2d862b98b5f832a 0x2d8e309823f0bfd 0x217c5b2cb5512fd)) (q (w 0x2d9e026852700ca 0x137c2b083610ab1 0xf1c4ea885707ee 0x217c19f84310782) (w 0x19402685270b3e 0x182c2db86f689bf 0xfdc2008259069a 0x1c74289864108ce))))) (q (q (q (q (w 0x1e8c3cc873b0f2a 0x12ac33d87290e56 0x21640f9859d070e 0xce421c842b0b86) (w 0x128c27b84c909be 0x179442f885d10aa 0x150403284150b3e 0x18dc432804d0a4e)) (q (w 0x167430c84bc89bf 0xcfc1e083cb0b76 0x216c2dbc527085a 0x149c5b384df0bfe) (w 0x19432e886b009a 0x1bac19844df90be 0x1e643d28ae68c33 0x25fc3208b610f2e))) (q (q (w 0x134293859f0c0a 0x197443584c909ee 0x196a375c85f00ca 0x1e8c3d08ae713a6) (w 0x275442b83f71632 0xcfc21883c1078e 0x13dc251804d0b3e 0x217c32e886b0992)) (q (w 0x4643fc46f780ca 0xeec28b8101026e 0x1dac376833107fa 0x190412c860b0f0e) (w 0x1e8c382873b0f2a 0xe1c255867b0e52 0x7e40fd84830b3a 0x112c2e1885903e6)))) (q (q (q (w 0xce421c842b089e 0x132437585ff0dee 0x179442e885509ee 0x13429384150b3e) (w 0x197443584df10ca 0x17fa080c85f00ca 0x40442d85b716ca 0x134293806510be)) (q (w 0xeee1af855e8203 0x157a26fc561167d 0x21a22dbc55912ea 0x1e6459641018202) (w 0x1b3e163867b8d9e 0x60c12083a516b9 0x15be2938b3f0ade 0x17fc2b785d91471))) (q (q (w 0x16cc19f842d089a 0x19442f81010b6a 0xfaa026c04d0a4e 0x13dc5734065870e) (w 0x2ac55d8b5a8203 0x1d0c3a287ab0202 0xfdc27b84c90a26 0xb9c1614101954e)) (q (w 0x16d659588188adf 0x16c22ecc1590f69 0x40442b46eb873e 0x12543eb847f10ca) (w 0xcfc375874f16a6 0x2b0c32d410190be 0xc3418881968dd7 0x2ac55d899e832f)))))) (q (q (q (q (q (w 0x1bac0cb8851154e 0x144c3a187450f56 0x2b0c5a983f708fe 0x12e426185b110ae) (w 0x40442d8aaf0742 0x406432885f067e 0x280a315c62b0521 0x1ed43d181590e76)) (q (w 0x196c1f8840b0f42 0x13e41cf895307d6 0x24c23646eb90b2 0x12041c88aef15b6) (w 0x1c3428989270906 0x1e3c3b9873b0e3e 0x1e843d387a90f46 0x2b9c1fb834909f2))) (q (q (w 0x215437588570def 0xcfc1d6885d106e 0x2144430886510be 0x1bae264885909f2) (w 0x1ed4382c01700b9 0x121409b814f0fae 0x1e8c39d85131406 0xfdc32d84f90f42)) (q (w 0xf143fc83eb10ae 0x12e426184e5079a 0x216c55783a1032e 0x217c19f84f90dd6) (w 0x404428885910ca 0x189414841978e9e 0x267c1218601014a 0x1d143d5865b1442)))) (q (q (q (w 0x1ed40ac8a030e86 0xe7c1f583f10816 0x622375c85909f2 0x1ce43a586b10a4a) (w 0x120c24083310dde 0x1e3c39d87530a26 0x21543d087a70f46 0xd2427c885d106e)) (q (w 0x1ce4594418987ee 0xc577866d0ac6 0x249c2338391083e 0x1e8c3ab87070e36) (w 0x144c3a1873b0e8a 0x1c1e1fb834909f2 0xab404d89d30521 0x288438384850fae))) (q (q (w 0x1bac42b81890cb6 0x179442e883710aa 0x218443283ad0afe 0x132442c84f904e6) (w 0x2884079899e8dd7 0x196c42f833f155e 0x215c0c4885909f2 0x12e426183c507d6)) (q (w 0x1794375885b0742 0x217c19f83ad0afe 0x2184432810110b2 0x4063a7819704e6) (w 0x20dc42a86f710a1 0x394257418990ba 0x1bae3778330832f 0x17f2377c5030cb5))))) (q (q (q (q (w 0x98c30f46f78a3a 0x21a2383c5fd0c06 0x2bc04b41018202 0x1c7609e85148e37) (w 0x196a080c6610201 0x29c099471f92ba 0x4dc0a388190e53 0x40608088688e87)) (q (w 0x10c1ef8a070a2d 0x1d5e50485188e9f 0x1cc23cbc48d16a5 0x2c543fc47318e8a) (w 0x145c2b7815110a6 0x1e8c372873b0dae 0x132432d87a10f5a 0x254a3d5c65d10d6))) (q (q (w 0xfc43d5495d93a6 0x1eae2518abf07d6 0xd2449383890311 0x214c12187ab10ae) (w 0x1342cc81c50ade 0x1b5c26488650452 0x1dcc38687ad0dca 0x21644ae865b0f52)) (q (w 0x198432e886b10c2 0x2c2a0c4c4a3157e 0x117c1fe85490b8e 0x1cec56985170906) (w 0x1e3c3a987a10f46 0x20622b7c65b0f4e 0x1ed436bc7d71612 0x15bc0ac8157028e)))) (q (q (q (w 0x1cac0c483870956 0x257432d87a50f32 0x198443588650992 0x217441b88550cba) (w 0x218442c84a3157e 0x18042fe851d0f2e 0x214a0c4c1010c22 0x71406882d3169a)) (q (w 0x15be11485990982 0xd244938b430e19 0x15bc1c383a310ae 0x13e4308860112ba) (w 0x1984432879710b2 0x2184026818910b6 0x25413f41018202 0x116e03e845a8313))) (q (q (w 0x4ca2b7c3f107d5 0x1d4e0ad872b8132 0xb123cbc3a50b29 0x40443447a18cf6) (w 0x1e8e1d185b08203 0x145a3d2c45116a5 0x1bbe26486ef12c2 0x1e9e32d8ad50959)) (q (w 0x249a3d5c34907b9 0xd6c23a49618692 0x21a43108b3e92eb 0x40608085270bfa) (w 0xf824bfc0430249 0x1dcc23d870d0682 0x196c4aa87a90106 0x186e29f861a8e1b))))))) (q (q (q (q (q (q (w 0x26a230ec53f0c39 0x14fc30f47738a7e 0x170629e85c08c3f 0x15f22bcc53b0af1) (w 0x14f42e1457d8a76 0x16f629e85bc8b87 0x15ea2dfc53d0b7d 0x14fc571457b8a76)) (q (w 0x7360b681cc8f53 0xe621cdc3270735 0xc9c1cb4399864e 0x159e2998566872f) (w 0x18322b4c5330ad1 0x14dc305460d8a6e 0x8ee0b7823a8c17 0x8da11cc16f0471))) (q (q (w 0xca4213423782de 0x10961948424884f 0x62a0e5c16d0395 0xc941a6418b82d6) (w 0xd2e192834a869b 0x1482291c1710a45 0x5c4292452182e2 0x25f627e897c8a4b)) (q (w 0x2cca49fc503127d 0x13dc57e49a9813e 0xdf61a9837c93a7 0x1b124d3c307134d) (w 0x5bc4d146c58622 0x27561938b009347 0x2b6a504c4f915d9 0x13ec5414abf864e)))) (q (q (q (w 0x2b562848af49507 0x2bba56dc4f71669 0x13f45794ae38652 0x2bb627b8afe95cf) (w 0x2d1a377c4fd0ddd 0x19b40014aef890a 0x19be33780028cdb 0xa334c6690005)) (q (w 0x1a8c0ba40038cd6 0x1a8e35281748cd7 0x5d2352c6a702e9 0x1aac0ba46a78d52) (w 0x1aa6374833082eb 0xdc2198c6ed0661 0x1eb432d43718df6 0x1a463cc86908cb7))) (q (q (w 0xdc2344c78f0d11 0x1d1434943718f1e 0x1a0e37286828d27 0x1a52345c6e50d15) (w 0x1e443a446958dca 0x1b963c886f28d57 0x1aca357c7910d5d 0x1e4c37f46b38f22)) (q (w 0x1a8e3c986a28dd3 0x19a2354c7930d51 0x1e3435246698f1a 0x18663c686188d4b) (w 0x1a9a001c76b0005 0x1dac19846a78ed6 0x19b639c866c8663 0x1ae2375c7390dd5))))) (q (q (q (q (w 0x1b6436146b98db2 0x19be36c866e8d87 0x1482291c32b0a45 0xcac29245218656) (w 0x148e29885228a4b 0x1492290c5310a41 0x14e429645258a62 0x1b6622687a88a5b)) (q (w 0x2b52362c5070d89 0x141c51846ed828a 0x1bee1a083e68de7 0x12c4236812107c5) (w 0x2d0450589df138a 0x1eaa37fcb2d13ae 0xb9418e4739871e 0xb640f781d88e8b))) (q (q (w 0x256c36d474985ba 0x1e3624f85d28ed7 0x1b0233ac6750ba5 0xe741f546c18cda) (w 0x1e462258ac88f1f 0x1e4e2ff844d0c05 0x4c23ccca110249 0x1d8c5a047a981a2)) (q (w 0x1eae431886515d6 0x49c3d6c0910cdd 0x28c617a86709423 0x2942564c35f07dd) (w 0x105437b4ad58686 0x2bce3b583208def 0xa5257ac19f0525 0x19d418f4afd833e)))) (q (q (q (w 0x2bfe33787188ceb 0x4b2580c4150c01 0x1e641ef4b0b8106 0x25ba3ccc04307f6) (w 0x168459b4b15838e 0x1e3258cc86310ca 0xbc1cb478d8b42 0xb9c07888529653)) (q (w 0x2cae570831d0ff2 0x11f2599c4150975 0x19dc0914b3586c2 0x108c55f4b379266) (w 0x140425684af1687 0x2d6e371831c968f 0x19125aec76b0639 0x7cc2e14b658bd2))) (q (q (w 0x2da62ca859d16cf 0x11a25b5c08308f5 0x8a44c04b6d811a 0x2dbe375875a9303) (w 0x12f25b8c3a30979 0x10a45a94b7381e6 0x2dde25b83ea96eb 0x25ba5bcc0a50265)) (q (w 0x173a5bdc5ab0b52 0x16842e7449f893e 0x19bc37c834c96fb 0x10541c384b896ff) (w 0x277c387846d07ba 0x2da25c0c9d71266 0x105423b4b698746 0x2e1642f81829707)))))) (q (q (q (q (q (w 0x2b5a5c3c15113ed 0xf542894ad7871e 0x282c4df84670956 0x275c596893313be) (w 0x1c7e1fb871e87ab 0x11da1eac41d07a9 0x13ac19f4b89813a 0xe1c2554b8b89d2)) (q (w 0x40429384150b2a 0x1854215845a971b 0x2e3e0ab831c8c2b 0x11d25c8c5a10c81) (w 0x35c5a34b93886a 0x5840af87f91032 0x4dc28b83f90f6a 0x15625a3c83710ba))) (q (q (w 0x15625cac3550ada 0xccc3cb4b9786aa 0x2e6e3a185169733 0x2e7643283f712c6) (w 0x2e32498c3611261 0x2e3625185271732 0xf725ccc5270b29 0x19ba5cfc3b30762)) (q (w 0x2e861f083dd0052 0x119c235806d084d 0x109c5d087189747 0x2e96233846b00da) (w 0x2e925d3c3c1074d 0xcc25d4c3f50686 0x105438b810106c6 0x215442e84671746)))) (q (q (q (w 0x10b4080433190ce 0x13725d5c85f067e 0x109239ac6190e6a 0x2eb62f785ed00e6) (w 0x16ce2d983a10b29 0xf841ee80290735 0x2ec61e1805c975f 0x243eb81610926)) (q (w 0x20c337847d010a 0x1bc40928123008a 0x217c1f883f50a1e 0x135c41b885510ba) (w 0x2ece26d87f909a6 0x5041a089510fad 0x1ed45d9851907ba 0x3bc40c8b530dda))) (q (q (w 0x12e425d838701a2 0x136c3fc84c3085e 0x29c05085b48ddb 0x25460558b348b6b) (w 0x2cd61d0885f158d 0x16125d9c36108f5 0x2d4a5dac3b90762 0x19c43ae4bb7885e)) (q (w 0x2eee1d08baa9773 0x26d632289b50a29 0x17bc5d6807315fd 0x98c30d40738bda) (w 0x7cc19985c28c37 0x149c5cc859d009a 0x157c1bb855a977b 0x180432a82d8977f))))) (q (q (q (q (w 0x194e32982d88cab 0xb625e0c7731695 0xb945c34bc381e2 0x187e136861e970f) (w 0x1fe440c84db0e39 0x1e5a38ec0f101e6 0x2f162938b99077e 0x91a5e3c08308f9)) (q (w 0x2f2616e82db04be 0x9fa5e5c6c70245 0x9042ff4bcd8452 0x1b6c1904bcf8c2e) (w 0x2ce659c864497a3 0x2f4e173876b1379 0x19125eac41508cd 0x25344304bd785be))) (q (q (w 0x2e0e0418b8297b3 0xa3a1d3c3a70979 0x26fc5014bdb8486 0x2f7e07787f897bb) (w 0x20c28b84db025a 0xd244998b81137e 0x174c0d5856697c3 0x10542f686390b9e)) (q (w 0x1d6c5f084bb0a42 0x1bac0ad80ef0d56 0x135c3eb87f913e2 0x1214240848309b6) (w 0x28d44df85190a2e 0x275c5a089330efa 0x21743b7886507ee 0x21ac2bf881910aa)))) (q (q (q (w 0x2640964be190ce 0x55c3fc87d701de 0x2f8409b812d82a2 0x2f744994be19032) (w 0x2f763b7886507ee 0x2f8e27284e1067d 0x4b609b812d1031 0x16542ce83cb16cd)) (q (w 0x130c0968bdc96cf 0x1ad40e64bdd97c2 0x29c5d946a58d4a 0x2f86316855c8d6b) (w 0xd5c5f2c0a708f5 0x12f41d08af917cf 0x11fc3fc80ef0976 0x26fc28b851909b6))) (q (q (w 0x1dbc43283f71266 0x21ac40c83d310be 0x2fae2da812e97d3 0x2fa45f6c1370e51) (w 0x258c28b4be99032 0x1dbc43283f717df 0x21645f484c317e3 0x2fac40c4bdd97ba)) (q (w 0x2f725f4c13710b2 0x1bf44f84bdd825a 0xd241d88beb975e 0x11041fb89610906) (w 0x21a432e8bdc97e7 0x2dbc2b34bdd90b6 0xdbc26984d716df 0x174c28b85190356))))))))) (q (q (q (q (q (q (q (q (w 0x24cc51a89bf0b9e 0x2fde2d08bf59682 0x1504330886507ee 0x218c434885510ba) (w 0x18e42c24bf990d6 0x2ff60ae813097f7 0x10541c38bfb0bd9 0x1fe407784bb097a)) (q (w 0x1dbc4324bfb89b6 0x26fc5fd851707ee 0x2cb4499877d0ec2 0x2fe4430851f13ae) (w 0x21ac431881910b6 0x21925fccbdd10ce 0x30061fb8bff8cc2 0x21942d084df0b9d))) (q (q (w 0x2fe226fca350cc2 0x922096c85b025a 0x2fe614a829304ba 0x2162601c0a5033e) (w 0x3c2a7847b0692 0x21440528295030a 0x4b2602c2290466 0x2d02096c8690cba)) (q (w 0x3004434886309be 0x257a26fc86b10d2 0x3bc42987f9180a 0x20624afc0d101e6) (w 0x257c09b8c058262 0x2fc4600851308fe 0x24cc55089cd137e 0x218428f89d7165a)))) (q (q (q (w 0x2064434886b09be 0xc8226fc4c310c6 0x197426f495f852e 0x21a45ee852d025a) (w 0x11b2096c85b10ce 0xcfa26fc4210122 0x145a5eec491091a 0xf8408f851917e6)) (q (w 0x27142bf83491702 0xfdc49989bf1682 0x17c411a8664823f 0x121c31c885113e2) (w 0x16d428c85170156 0x11d423d87d7082a 0xd041a28045166a 0x1f5c0a08518966b))) (q (q (w 0x17b25c0c49508fe 0x1bf42908baf08be 0x120c31c89f10d56 0x16a44ab85170902) (w 0x2fd43be89c5137e 0xfdc4eb8b411266 0x15c42ac4bf1828e 0x249c19f83411803)) (q (w 0x301e2ca83870742 0x18e4603851d00e5 0x167c022851709a6 0x1c343be89c5137e) (w 0x275c5a0893317ea 0x2e5a039c3f70a82 0x2ac5d9470d8ae2 0x217c5ba8072972f))))) (q (q (q (q (w 0x219c41b885510ba 0x2164434885b025a 0x15740cf8ac080e7 0x12f4371846f1656) (w 0x255c1d087470972 0x11fc3168bdd092a 0x51c5f8885900e6 0x217c330886507ee)) (q (w 0x4b4433885510ba 0x1504435885b0afe 0x1204289407390d2 0x125c19f4ac189a6) (w 0x47c5ff44998932 0x216c434885510ba 0xf7c59a83dc823f 0x20dc42a885d070e))) (q (q (w 0x15941078670966b 0x2c3c2e785d30de2 0x20dc42a885d1636 0x167c59a8594961f) (w 0x145c26984d7161e 0x275c3be886b028e 0x28d44e28b2d13da 0x1b8c49989bf1682)) (q (w 0x21941fb88670cb6 0xfdc5c088690cc2 0x47c42c866110ca 0x14ac42d812d10d2) (w 0x1cc4308933137e 0x11441e2892880e7 0x130c0a38bee823f 0x1cc3b7886507ee)))) (q (q (q (w 0x10cc25c4073825a 0x1ce58b80729253 0x215442e814717e9 0xb9c18e4b358a82) (w 0x2e060d58b6e96eb 0x2fc62e785d306de 0x21941fb85a11669 0x301e434886b0cc2)) (q (w 0x218a604c2e71379 0x8bc2f74c07980e 0x1ae433881cb0c12 0x1902605c83710ba) (w 0x302c37884d30c0e 0x173c2e981df0aca 0xe4c1c58b1b0b0e 0x21943d583f70b42))) (q (q (w 0x1db428f885510ba 0x275c3be895b0f2a 0x19844318b2d0ec2 0x21a44358c0710c2) (w 0x1974039812d10ce 0xe84581407390d2 0x2c0e12382d6825b 0x15842ba85cf10c9)) (q (w 0x301e1c389288aeb 0x1c0a605c5cb0c8d 0xf845d780450cde 0x72a606c34909be) (w 0x17b2607c66b0d66 0x1562608c9d70efa 0x3446024c138ac2 0x145c5a384ad028e)))))) (q (q (q (q (q (w 0x256c499873b0e62 0x1f5c330886507ee 0xf542418481090a 0x13244338869083a) (w 0x2e721eac07310d6 0xf5442c8b478cc2 0x1cc43584c910d2 0xf5600e80cc80e7)) (q (w 0x19740394b9d8562 0x106c5a1407390d2 0x2d0e38f8bfe8837 0x27da2a9c5530525) (w 0x272c2574c1585ce 0x18cc2a94c178a2a 0x21a42648b428aa7 0x30662938b3e8c67))) (q (q (w 0xb5a315c62b0bfd 0x2ef260dc24303a6 0x30525ddc5711776 0xaf42c54c1d82ae) (w 0x182c1968566983f 0x30860448122865b 0x1462611c09f15e9 0xf1419f4c2582ae)) (q (w 0x1f5c2428c24984f 0x90c16c4c25855a 0x18ce23f86329853 0x19dc38786ed1685) (w 0x21a44ad89330e76 0x1cc319885b08fe 0x152428e85948ddb 0xd2423387210eaa)))) (q (q (q (w 0x10541d08b9910c2 0x216c080804d1756 0x2d0e1fb8b7c809b 0x14a41a48bd50bf9) (w 0x2d0c432856b10c2 0x256c499876d0e46 0xdfc313804d10c6 0x18cc23f88690ac2)) (q (w 0x136376885900e6 0x1c3c39184d31749 0xfdc1a489330e3e 0x179441b88550c4f) (w 0x3064430863308fe 0x1bb442c8073009a 0x184c1208600809b 0x21a40268bfe97ab))) (q (q (w 0x135c5d48b80809b 0x189c38f8ac10ba6 0x1cec1fb85a11686 0x1c8c387895b0eda) (w 0x218c5ff8b819266 0x18cc3768859009a 0x20dc42a885d10d6 0x11fc43480730bca)) (q (w 0x2e32026c8690cba 0x2d0c2e788630b3e 0x21943b6873107ee 0x15842b5895b1266) (w 0x1324039886907a6 0x13245a388688c67 0x1baa376c86b10b2 0x12ac24184810712))))) (q (q (q (q (w 0x17f43a5841508ce 0x14742f2857f0a4a 0xfcc0128a50968f 0xf8c20b841f07ea) (w 0xe3c56b873913a6 0x24cc398870f0992 0x18845a34ba98692 0xd242a48ba910c6)) (q (w 0x218439187311542 0x1584319893313ae 0x1cc41b885510ba 0x2c02310c4c910d2) (w 0x34407684ad048a 0x20643fc82af0262 0x4dc0a381510fae 0x1c7c28b8c25090a))) (q (q (w 0x18d4330886507ee 0x1cec026886900e6 0x18ce499873112b6 0x2dec18b85650ba9) (w 0xbc428b8ac10906 0x198443283f70e3e 0x215442e8b8d10c2 0x1cc43483d3106e)) (q (w 0x24cc398876d0e76 0x1814320859f0c8a 0x256c3ca86210c66 0x16845ff4b478992) (w 0x18143208b4710c6 0x21a44ad87950c66 0x21ac37686210992 0x1fe459088188c43)))) (q (q (q (w 0x18ce09b8151028e 0x1bb61a0834917b1 0x216c1fb86330a2d 0x2ffc4ad873b0c42) (w 0x2fcc313463390d2 0x2d0c4318bbb10c2 0x20dc42a885d0b8a 0x256c3b6886b0bca)) (q (w 0x2edc42c89330e1e 0x188442d88690c66 0x2ffc2b0804d00e6 0x120c30c462790d2) (w 0x1bb45d783310e02 0x179442a885d0afe 0x15042948b0e8663 0x16845c08bf10a1a))) (q (q (w 0x21741fb833110c6 0x1b6c2f2883710aa 0x1c3c4ad87950eda 0x135c26989330e46) (w 0x18cc5db885910d6 0x134039862110b6 0x1364348bff0c4e 0x4c2039c03700b5)) (q (w 0x51c3fc881901e2 0x132198c13702a2 0x24a2026c8690cba 0x18865b48b670672) (w 0x20c08e80d1169d 0x1c8c3988469095a 0x2f7c5f44627826e 0x52e0a0814b1032))))))) (q (q (q (q (q (q (w 0x2a52319c35b0ab1 0x11244b946ed805e 0x24cc3138ad2961f 0x2d1e1ce89288c4f) (w 0x1aea0ebc1f303ad 0x183210bc2170d46 0x1aee2f685f3049e 0x2db25a7c1471809)) (q (w 0xce45a34b6d890a 0x2e062da847a968f 0x145c5c6c3f1147d 0x215c3a1895b0e76) (w 0xa5c31a4743809a 0x2b625ddc6051753 0x13442b8bd980ca 0x2f7e20e865d10d6))) (q (q (w 0x145c0688137169d 0x256c505873b095a 0x2f7c1f88b4f965a 0x216c3a18859083a) (w 0xe8c3104bdf90ce 0x214c19887588c43 0x16844ad82e705ea 0x21ac43288631632)) (q (w 0x1884564852a8663 0x1d0c19887598746 0x215c330865d17be 0x240654331809a) (w 0x2f8c25e4743801a 0x2fc61a6846697bf 0x2e4e19a834f1725 0x195a587c451161d)))) (q (q (q (w 0xfc45cd4bf38db2 0x2ffe1d183ea9737 0xe8c4b98b770979 0x10543b4846696ef) (w 0xfb23b4c3a312e6 0x1bd41a54c0586b6 0x105423e434b8d52 0xf9c1c384ab0b6a)) (q (w 0xe742498b808b6b 0x52c3eb885f07ce 0xcc4434414b88ba 0x1bd619a84ee8663) (w 0x2e0610782130ce1 0x268a60cc095024d 0x10545ec4c25849a 0x16d62da834f0202))) (q (q (w 0x10bc5ecc34f0201 0x1cc42da885b0296 0x215c43583311266 0x144c1f88515009a) (w 0xd4c1f6414b92c6 0x189c20a81011857 0x144c1f8804d10ae 0x189c5ff885a8c4f)) (q (w 0x144c1f8814b10b2 0x13442b833112c6 0x1d743c5832c8297 0x174c0d581e50ce2) (w 0x182a196c2590b9e 0x215a313c6eb0f12 0xfb23c4c04d147e 0x10fc616c4670682))))) (q (q (q (q (w 0x1c8c32082590c4e 0x2c644ad89330f2a 0x13442b885510ba 0x216443288630b42) (w 0xfc41fe84010f12 0x21ac0a589630a26 0x52e43283310bca 0x52a3c4c3bf1551)) (q (w 0x2ef20a5c8690cba 0xff43134c2f8746 0xcb6320832d04b2 0x2b625cdcb9b147d) (w 0x25342b88101082a 0x30bc1c3885b06be 0xcb25dec86b177a 0x2c644ad876d0f2a))) (q (q (w 0x21745de88630b42 0x21942f2883710aa 0x216424084830a82 0x21a443589631736) (w 0x189a196c04d10ae 0x17f25cdc2590886 0x30be2158bbd8c22 0x2e6e3238b9b0c81)) (q (w 0x16d25eccbd908e9 0x2fa22dac85f130a 0x145c2da87b5028a 0x10ac25680d1171a) (w 0x24cc3988bd9082a 0x215c42c87a310b6 0x52c23f8331009a 0x2b6442d45b590d6)))) (q (q (q (w 0x117c1f383870746 0x1d2c29285490682 0xff45cd86eb0b8e 0x15fc42a885d07e2) (w 0x30aa3a5c4810906 0x10545a74b8d881e 0x13442b8b8d0202 0x2eaa080c1590f6a)) (q (w 0xe8c5c683eb0816 0x5643da810110b6 0x1e54550874b0a2e 0x21942f2895b13ae) (w 0x16d4026885710c2 0x52c435832d12c6 0x79435341018662 0x173c2e987870aca))) (q (q (w 0x110c12c83fd0c16 0x1e5458d86411736 0x16844ad8b190eda 0xcb4430810110c6) (w 0x20dc42a885d10d6 0x52c43283310bca 0x250a080c8690cba 0x18145eb414b873e)) (q (w 0xcc62048a66865b 0x1d1a080c76f0201 0x25449f4409928a 0x190635f82368b6b) (w 0xcb616c832d0c01 0xfc42e787750a31 0x1d2e3198561180a 0x28d42c38b1b0dd9)))))) (q (q (q (q (q (w 0x2cb45a087ab0ec2 0x13442a885d0a3e 0x1bb643188650b42 0x275c4ef834d08d5) (w 0x16240148124928b 0x25124b1c1c901c2 0x1bc44f886e50f5a 0x135c269850b0802)) (q (w 0x13243d1885a8f5b 0x251602688570202 0x1bb42d0874b10c1 0x215c4a288630a5a) (w 0x132426b84d3009a 0x1d2e43288670202 0xd6c23d800b0abd 0x1e8c29686ed10c2))) (q (q (w 0x135c269874b08fe 0x40443584c910b6 0x1d2e433804d10ae 0x214c233871d1665) (w 0x27c44b186e5069a 0x217428c84010f5a 0x134c261883710aa 0x404264885b09ae)) (q (w 0x256c39d85a1009a 0x1d8449987230cee 0x142c59a471d965a 0x1bb42d088610e3a) (w 0x1d2c42c875910c6 0x134c026885710ca 0x404264885b09ae 0x1da238ec86b10ce)))) (q (q (q (w 0xfc428c873b13c6 0x215c08084c316ee 0x1dbc38e4759809a 0x16842028bf48e3b) (w 0x215442e88650dda 0x7242c546ed90c6 0xcfc2068a0e8ed3 0x12ec42f874b0852)) (q (w 0x206407784bd073a 0x130c26d87f90e3a 0x132442d804d10ae 0x11a2206c10110d6) (w 0x1ed4391815d1616 0x216c07786ed1266 0x105420688590ede 0x3bc25e83a30976))) (q (q (w 0x13442b885b0986 0x1fe4433871d1032 0x132426984d709b6 0x2fea206c86b0202) (w 0x147c596876114aa 0x3bc25e83a310c6 0x216c26184db0ff2 0x13442b81010992)) (q (w 0x19845fb88648ddb 0x1bb4206850b10d2 0x3bc25e83a310c6 0x2174433871d1032) (w 0x136c3fc84c310aa 0x40443584c910b6 0x2b9a206c04d10ae 0xd7455980831492))))) (q (q (q (q (w 0x12ec06880ef1032 0x130c5db842f08fe 0x13442b84db0ff2 0x21ac264885b081a) (w 0x67c1dd46ed8202 0xfac1c387aa8e3b 0x13442b85410a46 0x1dbe1af855c8e97)) (q (w 0x16343a547ab833e 0x1cec28c83f10802 0x215442e886512b6 0xcfc1af8a908b1b) (w 0x12f425d839d085a 0x28e442b474b90be 0x93411c47ad809a 0xb9c59586bf058a))) (q (q (w 0x19e4092803f0006 0x25404886e31312 0x146457387b50e8e 0x20643d683f10822) (w 0x34407880ef10a6 0x21543ac858d0e96 0x179426b84d3106e 0x215c20686ed10b2)) (q (w 0x216c26d87f9009a 0x404261886b0992 0x8a40138b4c8b1b 0xcfc38b87930006) (w 0xd041a9806d1746 0x20641f68123024a 0x34407880ef10a6 0xe7461684150976)))) (q (q (q (w 0x1c8c28c83f107d6 0x256c499873b0cee 0x217c2c687590a52 0x1794269883710aa) (w 0x215c20686ed10b2 0x216c26d87f9009a 0x404261886b0992 0xe1420789228b1b)) (q (w 0x16843b685750ba6 0x21941a9801b12b6 0x10b44318661067e 0x12f425d83a3073a) (w 0x13442b886b10be 0xb1c17482388037 0x49433780270596 0x19dc4e680950122))) (q (q (w 0x1b0c4998b2d166e 0x3c407788531032 0x1bc43eb801b01a2 0x142c4348483090a) (w 0x1bb442c858d08fe 0x216c3fc840d0bca 0x132426d84d309ae 0x20dc42a885d10d6)) (q (w 0x10d200dc1010986 0x2c5c00d404d8892 0x15641bf85b68037 0x8e6005847a8203) (w 0xcfa206c3511801 0xfc45734575878e 0x1afe20e84688b1b 0x1b5a361c41d08cd)))))))) (q (q (q (q (q (q (q (w 0x176400d8157028e 0x8a4147401b8036 0x1b5e1c389608bb3 0x53e26d814f1369) (w 0x161a376c09b0265 0x6ec2be4717838a 0xf0c01d474b86fe 0x1eb606d84ac8eb3)) (q (w 0x16da491c48510b1 0x67429445b78a4e 0x21ca4a2c1d5040e 0x1dc427c8135014e) (w 0x4ec098881a8ee3 0x29c09a4963826e 0x2c2e330888294cf 0x1e5458cc4db0c8d))) (q (q (w 0x21ec28f85870ebe 0x21f429685a10abe 0x2c10481c503aa 0x265440d8135001a) (w 0x21442f282f70616 0x256a595cb0b10fe 0x2cac18f86db0ee2 0x2b224b1c2f712c6)) (q (w 0x19744414b2b8746 0x136c59ac8851667 0xfe45bbc517169f 0x1b844df887114be) (w 0x2eae1ae847a9747 0x280c28d887308fe 0x1b844df8405169e 0x21fa28dc7b71746)))) (q (q (q (w 0x57c28d8a039616 0xc2c4ad451b863e 0x12143ec8b071036 0x26fc36d84db0a2a) (w 0x21cc59a84f90dc2 0x21425a7c3ed06ba 0x2f5e1058ba3840e 0x132c44283010ff5)) (q (w 0x132460a4bd98992 0xedc222825297d3 0x41c08281a703ce 0x16842cc887c83cf) (w 0x136c4fb42538b3e 0x75443e43b785ee 0x2fd60ea82dc888b 0x21b25fbc65d1109))) (q (q (w 0x12b443a80f31812 0x60a5fdc0d1082a 0xb44302821f04e2 0x82410382d3039e) (w 0x2a9c436814f0cc6 0xbdc24a80c3017a 0x11fc42881691812 0x1b8c4e48bfb08ee)) (q (w 0x136c28b87470e76 0x12c099813710f2 0x2f659988850ff6 0x19942a7834513e1) (w 0x1a42f380350062 0x19143038107020a 0x21b444082ed0592 0x24d44f680f3085e))))) (q (q (q (q (w 0x1cf443a86950cf2 0x146457687470e76 0x11ec43d847f09b6 0x2a9c007819d082a) (w 0x81410381c5030a 0x221405e820b10a2 0x20e443787fb1666 0x4cc09b80d110ee)) (q (w 0x1a610a8a02806b 0x2f626489c31811 0x21d44368069166a 0x4dc01a80ef01da) (w 0x2c10340358266 0xb26105885100d3 0x1fea49ac5270b39 0x21ea4e1c4db1642))) (q (q (w 0x270c43a4bfb9342 0x221427c8adb15a6 0x55c24288830cba 0x1f6405388730256) (w 0xfbc43849c38132 0xea2600c387071e 0x30561f683ef0816 0x175439c856117f5)) (q (w 0x1cbc1fb8a35138a 0x305443884cb095e 0x21d443f887d1802 0x3cc11081d50ff6) (w 0x2654103820901da 0x21cc4e1865912a6 0x344053800b001a 0x8124e1c2c90f6e)))) (q (q (q (w 0x21441638bfb838a 0x265410580d10cf2 0x5743fd886d05ca 0x30ae3db89c30266) (w 0x221458cc5cb1631 0xb94330865d10fe 0x4cc0ae87fb10da 0x30ac3cf87b71386)) (q (w 0x1fec09b8b771106 0x1edc4e1813302ba 0x1e7e0798c2b0e8e 0x2acc1ae84b707dd) (w 0x297c27c88731857 0x25ea3cfc9c30f3e 0x2acc1ae847b0892 0x305453d8850985b))) (q (q (w 0x3c5d14c158416 0x12ba5d1c20b182a 0x7544e4887d1802 0x21445bb82050e76) (w 0x3c585887f07ee 0x34407c8ba310e2 0x1fec265820b026e 0x21d427b8bd702ba)) (q (w 0x1edc4e181330f3e 0x12b44e58b768f3f 0x21fc438841507ee 0x21cc3308c2d08ee) (w 0x21e423f84851106 0x4dc0af87d901a2 0x4cc0ae87fb0996 0x94a585c7b71386)))))) (q (q (q (q (q (w 0x191c42885a1088a 0x197443f888505ee 0x12bc1c388830cc2 0x1cec39e89c913da) (w 0x132c07c8b0b0a2a 0x5743fd80d10946 0x270c09981370f6e 0x21c41fb8a0284a7)) (q (w 0x2ddc1f88b4f1617 0xb944de86e1137e 0x94c43a80f310da 0x1edc3cf815d0ff6) (w 0x94e4e18133026e 0x297c27c8c2d10e5 0x21e44e182530f3f 0x1e7e43c879e84a7))) (q (q (w 0x145c4e1c4051405 0x30b401a8870969f 0x2b8a5bbc25310f2 0x12b408380230b52) (w 0x27b417b89d30c8e 0x1cec39e86951392 0x21dc41c8b4f0e8e 0x1fec076886c8047)) (q (w 0x21fc10a8023017a 0x2ccc2418661110a 0x270c5bb88731106 0x4ac3cf825301a2) (w 0x84412789a28047 0x307432282c5041a 0x107c20e8b3505ce 0x21b44ca87d915da)))) (q (q (q (w 0x34443b80ed02b6 0x27b43a3867904a6 0x1e7c01185150e7a 0x1a1403b49c38256) (w 0x105c0a7825b0cca 0xc40828aed083e 0x14543a38695020e 0x2bc599888505ee)) (q (w 0x21cc4e187fb02d2 0x12c068883910de 0x8c095879f04a6 0x21c41fc80348047) (w 0x94c43c8023185a 0x2cd2011c12b0f3e 0x8e01180318992 0x136c1638969169d))) (q (q (w 0x81432f81c5110a 0x82c10a885110fe 0x1fec0b482e50a36 0x3cc077886d132a) (w 0x4ac3cf802310ea 0x8e129804b01a2 0x1fec4368995170d 0x4cc1648b2101e6)) (q (w 0x1e40198174806b 0x2e405a829f0542 0x19940098685009e 0xfe41c88abf0cda) (w 0x105c1c383ef10e2 0x21d457684af083e 0x1a0c34589c9006a 0x21bc28a87470e76))))) (q (q (q (q (w 0x20c06888771072 0x13e400682530592 0x1f640538873090a 0x4e01181330132) (w 0x26fc27940318062 0x26f432f86e110fe 0x21b426d82e5110a 0x21d459080f30ff6)) (q (w 0x13e424280130062 0x29c04c88730fb2 0x94c01181330592 0x54c04c87d88027) (w 0x94c00981370266 0x2a7c222886c8027 0x220c32e88851812 0x1b8c51a88510412))) (q (q (w 0x101427987470e82 0x2c0988137042a 0x2643ec848509f2 0x4c09a80a710e6) (w 0xfb458540239406 0x4c09a800d07e2 0xcb412081828063 0x11a40e7821d082a)) (q (w 0x22044368209040e 0x258c26d8c0910a2 0x2c5eb808310f2 0x8c3db815d0ff6) (w 0x1cec4f187470dc6 0xc428c873d13da 0x4dc04c87d9090a 0x29c43984f90262)))) (q (q (q (w 0x4e59a8013026a 0x8e06e80e10cdd 0xbc418e82550c89 0x37c071866c8063) (w 0xb8414f831c8067 0xb6c12f82dc806b 0x1de07882da809f 0x2bb203cc66110fd)) (q (w 0x147460940b58996 0x114c22485fc820f 0x54e1108204829f 0x53a12dc1d505b5) (w 0x112421842c98a4e 0x1b0c20e8a0c865b 0x111601489d4882f 0x822229c00f0411))) (q (q (w 0x81a28dc20714b2 0x6442ad46838442 0x1e7e009881a8d0b 0x258e28a89cb0955) (w 0x16742cb83c10749 0x270e43c818292d3 0xcfa4eac30b1265 0x149c1648b3f06fe)) (q (w 0x90430985fe8593 0x1bde37b8aea941b 0xcfa52cc1910405 0x614104435186a2) (w 0x2c2e5ee8832957f 0x29cc5118a2d073a 0x288a59ac4fd133a 0x12e25a7ca730b62))))))) (q (q (q (q (w 0x267419f84290f4a 0x11d25bbca2d1446 0x2ddc1f28b35966a 0x28b419f842914e6) (w 0x102c207899d1446 0xd741f4440b94e6 0x2e1e4f484ba96ef 0x288c539840b147d)) (q (w 0x158458583848817 0x2cd659a8a22870b 0x29cc511835d169e 0x2f5e33088329747) (w 0x17b2600c6050c69 0x1b8c3bc89491776 0x85454f87770eda 0xcfc5ee837b02b2))) (q (q (w 0xe745a74c13880a 0x1ecc5398a2d1826 0x10a420a88350816 0x288c4ce842f1062) (w 0xe741f34c13905e 0xf9a60ac99d14e6 0x1db43af8aeb070e 0x1ecc2028a730b9e)) (q (w 0xe121f3c5a10816 0x2f7423d83e7000a 0x28b46098c15067e 0x2a1441a88330852) (w 0x10bc5148bd7105e 0xd745d18a23133a 0x16c2002ca731446 0x29cc511800514ea)))) (q (q (q (w 0xe1632e8832800b 0x2c2c11c4005800a 0xd6c516852d0abe 0x29d451180051056) (w 0xf9e539899d073a 0x26741f3842f1669 0x29cc002882b06b6 0x1627e8b4f1446)) (q (w 0x2abc19f84510975 0xf9e23e847706ea 0x71417289ad1379 0x196410382090416) (w 0x82c526440b826e 0xc122d8c1370cb2 0x2fec534499d84be 0x124d6c2330b62))) (q (w 0x13423d4a23814e 0x12f42258c269453 0x146a1b9c3730982 0x3400583ef132e) (w 0x4cbc005014e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(2,1294431),(9,12215115830),(13,11677712446),(17,15089733922307694649371),(24,114859759342597480827494432),(25,14942272563556993196059),(26,11806195462790160056345),(38,133055538471123),(39,102816485294234),(50,13960339531),(52,11812593815),(57,6494033124652764766344),(59,986391685037899933),(60,136901412388918),(90,3357703783264471457818),(94,37782400260714569620914208),(128,74962256293719262833090758),(131,127006881423459),(143,125359158403281),(150,1139539913509396685),(165,129206509478033),(167,133605831155925),(169,132502896590993),(186,14905419600110310195234),(196,93694961032856553415655455),(197,161635054714919),(203,104575551798932479471476767),(217,101167352135847),(229,1342104577746755594),(230,1342130966025822218),(235,130304611565739),(243,212523165492200682788326650029407069528578917757329434),(267,277328793864097631546246447120),(283,11289668611578937106450),(284,118761685827751),(285,11289920815357093109778),(297,819742553758154768),(301,1058449279075868826),(317,14430126169),(356,8966176092744169758924),(406,119861331804371),(408,1085492868750647503),(421,247614002861602096447494873154),(422,1468229558850879559),(424,8523422699330979070151),(440,127243279833567804797796360),(441,8412701700842472399002),(446,941366135064150166),(450,16979836958),(459,12175256455500821782538),(460,12175328513094859710474),(461,12175328519691929477130),(467,8634067138824441004186),(475,37782400247193874395824157),(477,127008761307302),(490,65288783422205408773849233),(499,8412701704141543784598),(516,1589804757080735776),(517,52896629652304268733161498),(518,1121523315976560841),(523,284754622187009192525403045914),(525,284756435538809092576119423010),(530,12470404365078758055954),(531,12470512453668838203410),(546,32039412254177977467813903),(553,13356097706),(557,73752592536779443454320793),(585,1026940026482163865),(588,1121521666105114777),(591,4169450606599028211774),(623,103367400751573946060759059),(632,138553297944732),(633,12987016786332369551377),(653,128655344132262),(656,194620672491619),(657,194621209362531),(658,194621209395299),(660,15705358563),(661,16242229475),(662,16242262243),(681,75264229494205337832972438),(691,1621353597059530792),(692,1621357445551554600),(695,13893189713),(698,1067478470241165512),(700,1080992019110232232),(701,1117020816129196200),(702,1117024664621220008),(710,63169620981062118423085078),(727,2515288693821595292415957181939756),(728,53500907797413479005265946),(729,1085496717980950733),(730,86441553801713007995387935),(731,614091710584585833374241325254),(734,1135039063399416012),(735,1135039063399415980),(736,1080994218401956012),(737,1135039063399170220),(747,13355966618),(748,101167352037427),(773,1675403390463148084),(774,1675407238955171892),(778,626471110239484295984830455961),(780,14647165200672710262850),(781,1117027414004367539),(782,1135041812513849524),(783,1135043461982617789),(784,623994928667413969166757707983),(787,289712427268365160154757873716),(789,75264598406563314047271062),(793,1044962122311327951),(800,14757656497436332810258),(809,1139532214310420634),(810,76473524203656097062863002),(813,28991799358),(818,1751936541212688394),(819,3121521),(820,1787965338231652362),(821,14315123789751604543522),(822,1823994135250616330),(823,1842008533760098314),(824,15089887040847405711394),(825,3449143),(826,34156139261155254525624352),(827,3514655),(828,3547451),(829,21140062270),(833,132502896558225),(834,1044962122311000233),(836,3449113),(837,3547417),(840,3416349),(841,3514653),(842,3547421),(843,1139545412208287850),(847,247605237042488134778759692312),(848,824256049930616982),(849,14499591230488700059682),(850,262473513392650549699564290058),(851,14794739135668052885538),(852,14499591248083033849922),(853,3187043),(854,100066161844254),(855,3186983),(857,3186987),(858,127008090284191),(860,3350827),(861,112443752373284640605765714),(862,3186995),(863,103367400751576146292432918),(864,1382641371768307722),(865,103367400751576146292432966),(866,10551929453568162258970),(867,1292584776276508704),(868,3547447),(870,3383611),(871,3468267142023601274906),(873,2332742054721694239882280083734554),(874,2842939),(875,12323339334091656585295),(876,136355885244595),(881,3547457),(882,3187015),(883,109413689344166),(884,3219787),(885,14942313105852063088706),(886,100616052662425),(887,4612095889978104741919),(888,15052993570294320398402),(889,396364600662482975),(890,995415378108162204),(891,896342341883292443312474710090),(893,114363102478407),(894,3187019),(895,1906771834127569157532403368443935),(898,936836693692129420),(899,76171477315282266889027794),(902,1121523315976626377),(903,3514703),(906,3187027),(907,1630397080600928354),(909,10257078785414325788690),(910,127008761307319),(911,4169387549606772596798),(913,3514711),(916,14429716639),(917,10738720921),(920,3514715),(922,2515266406971510306941989988876316),(924,826976288808761382545797021775),(927,1544786355409322016),(929,972886933268275348),(930,11806195462790361382941),(932,1053945129088696474),(933,1117024664621359281),(935,232760535631337505000222089233),(937,10671595673),(938,3481959),(939,28413003748232164083499022),(940,111611974123661),(943,3383659),(944,3416427),(945,3481963),(948,13355924648406880313355),(949,21542715454),(951,127558852665510),(952,100065893670966),(953,1135043461982617785),(954,3023201),(956,3383667),(957,34760417784597621097512998),(958,3449203),(964,1026942225639629000),(966,37783101309054662612598832),(967,120410483581133),(968,133605831188693),(969,133605831123122),(971,8707921672962785788108),(972,2292145041819039744150326808363025),(975,12214255646),(976,3468267142023601340442),(977,129207314866383),(978,121510465020114),(979,3468402267056396288026),(980,10738720795),(981,127558852665527),(982,104575551798932480008347677),(1168,1094495120471548102),(1169,117659421843481),(1170,1504246261309063238),(1171,1504264403250921542),(1172,8929215044004330766538),(1173,2892063),(1174,13893189833),(1175,136349106446385),(1176,127008090284185),(1177,28723363902),(1178,1094503917571096746),(1179,3383583),(1180,2629919),(1181,97019765291200619829477398),(1182,423372453860212768),(1183,10551947470165694996502),(1184,10552654622728702378006),(1185,113813212446865),(1186,1022419931562893483),(1187,102816283074587),(1188,11806425166162566578193),(1189,28413114347620815381717014),(1190,1094503917638443206),(1191,1080949679992578107),(1192,127008023134391),(1193,12215238719),(1194,3468267126628559273998),(1195,193519952723999),(1196,8486484160886587252763),(1197,27716730942),(1198,133602676686911),(1199,1441253589745270816),(1200,12322934004626561294410),(1201,28413151371729298268962848),(1202,423386748853665824),(1203,1058439931279917086),(1204,1058470171877425322),(1205,1080950781651853342),(1206,133606032556210),(1207,2028448957264014187371642338213922),(1208,1914086473058533414),(1209,1058466873409683663),(1210,1040450275608510671),(1211,1094495670428688586),(1212,1026940026280878283),(1213,1026940026280861894),(1214,1288059732078305294),(1215,708130115142863265445177409553),(1216,101167351095319),(1217,1094477526137757846),(1218,1026937277300465809),(1219,13355974815),(1220,3547423),(1221,101167352111254),(1222,129205167055014),(1223,129205167120559),(1224,1094478076094898346),(1225,108205613165563492789141574),(1226,12483739711),(1227,932347389192364127),(1228,708130115585585138057680773134),(1229,1040440377856114857),(1230,1135011021960085660),(1231,12483674175),(1232,127558852591791),(1233,282280554095039643588122443794),(1234,118209782210714),(1235,1441220604195176496),(1236,12282306713),(1237,102266998014131),(1238,6369109943223881814715832960524314),(1239,7490080713748104462364),(1240,68916704768359992030445718),(1241,1044962122311065775),(1242,37783211930971210739318816),(1243,118208238706841),(1244,968361891486449817),(1245,55314591967526261657600136),(1246,1441184870067208224),(1247,3514721),(1248,2892097),(1249,819754099772031030),(1250,3481935),(1251,837756396337815582),(1252,3383643),(1253,2892123),(1254,3416379),(1255,2580767),(1256,3121499),(1257,1558314196654440474),(1258,28723363871),(1259,28186492990),(1260,1139531116141191322),(1261,117661569892447),(1262,3383607),(1263,3449175),(1264,2810143),(1265,3383639),(1266,2810191),(1267,1040432131183337622),(1268,1139536064883155144),(1269,2892119),(1270,3416445),(1271,963869287847886934),(1272,14315123807345938333762),(1273,1135006073687965820),(1274,16309330098),(1275,28413151358204204259082272),(1276,120409073901718),(1277,117660227199034),(1278,1058448728581857446),(1279,1062978718233223343),(1280,1139547611231699122),(1281,12214730806),(1282,3383631),(1283,2892111),(1284,3247018814125625311254),(1285,3416411),(1286,1121529913046163637),(1287,118211460325577),(1288,556749474090266561228193417926154848944138),(1289,113261375897695),(1290,1044962120432017583),(1291,127005875364010),(1292,138548934582331),(1293,4612109390880442679325),(1294,138550143320125),(1295,1135035759427665981),(1296,11678236735),(1297,14429642847),(1298,8633787858466026315806),(1299,8929278060856559296542),(1300,8929206034605851328662),(1301,116560246309013),(1303,16309330130),(1304,123617277192007761833295906),(1305,1080983221473689744),(1306,3481969),(1307,131955691233424),(1308,15503851727),(1309,120410080493651),(1310,128657491894475),(1311,14430109903),(1312,716158662750707862),(1313,968361341596418201),(1314,1053962723422486682),(1315,968387730479431816),(1316,13893156945),(1317,102816753819802),(1319,18740564079058765050282010),(1320,247613398103517356855681761290),(1321,247607957051759260403119570954),(1322,3416435),(1323,13960339607),(1324,1040428282691272873),(1325,136349642858551),(1326,133054732320863),(1327,113261912252470),(1328,16644685919),(1329,990912328639144095),(1330,14631419999),(1331,14429708442),(1333,963853888912826423),(1334,28413151371725999599738911),(1335,129207314800838),(1336,14362984543),(1339,11745411115),(1340,13356105903),(1341,129205167063215),(1342,968387731217784982),(1343,13651108582383788974135),(1344,9335079442422691348680),(1345,3246987288378746650656),(1347,103915594293418),(1348,12685009069),(1349,11745444009),(1350,94904919870141509616984090),(1351,134706416500947),(1352,132505044328646),(1353,15975159623998677336106),(1354,2028463814962558657141726528421898),(1355,14020088508102268911676),(1356,11208482970),(1357,972895730905194646),(1358,1094495120404332698),(1359,13577366650333239574576),(1360,3449191),(1361,127008023109834),(1362,118211594215574),(1363,14430126247),(1364,1026942225639637192),(1365,118761685573782),(1366,118211594494102),(1367,120410617782426),(1368,1080963428250878096),(1369,118211594543254),(1370,1116994424494465176),(1371,1914089222441615402),(1372,2028404386284037923462673126932490),(1373,1094477526070509718),(1374,1094477526070542490),(1375,11745443879),(1376,12987070829527831322704),(1377,13825851487),(1378,1094495120471548054),(1379,1026938926232289433),(1380,15503843530),(1381,1094498968963555482),(1382,1058466322915647686),(1383,1094498968359362743),(1384,133056142303399),(1385,423388948413792288),(1386,16617114724944771795730637837180223498),(1387,32342234076958386819817534),(1388,562999986703908926),(1389,562999987106463776),(1390,127007620407462),(1391,8634067138824709456076),(1392,11806479191216153165853),(1393,247615514129579597174357114890),(1394,986391685037965471),(1395,26599319789814406535397398),(1396,7505387856700126030729720984199195),(1397,13356005721448725102666),(1398,3394610785512663023642),(1399,3468379743010140119065),(1400,856686849419560108616812060701),(1401,423372453591777312),(1402,127005942538390),(1403,86441664356061815668711446),(1404,68916704768358342830153928),(1405,1040449725517127830),(1406,127005875388566),(1407,1526756559844163594),(1408,134156727500883),(1409,8929070911221921120426),(1410,1139539913509298381),(1411,87421443293329),(1412,10671562897),(1414,1099011914909311159),(1415,1058466323519676623),(1416,12282224794),(1417,120409074098335),(1418,145657470096019569166547312004427082432546),(1419,2072750),(1420,114852565058359491125714973),(1421,1657386792527913033),(1422,102815075917981),(1423,102815008792721),(1424,120407261962397),(1425,120407194837137),(1426,1657386792527921231),(1427,127558852821191),(1428,12175256455500821782571),(1429,129208120205519),(1430,27918057534),(1431,4612109405175033364509),(1432,851283145587925083),(1433,16980033590),(1435,3468267126628559306774),(1436,4612208487667383910460),(1437,4612208495364099768382),(1438,1855551773738893372),(1439,15571149026),(1440,28454928446),(1441,13577366650333239771215),(1442,1121511219872202896),(1443,8929215044004330725581),(1444,87421510402081),(1445,12349530290),(1446,3468267141473241481242),(1448,3468267139824309649430),(1449,14497276114),(1450,136904701657257),(1451,13356171447),(1452,423388948413792281),(1453,1950092727538876448),(1454,423372453860278304),(1455,1044962122311065769),(1456,1121523315976364201),(1457,1121529913046130869),(1458,114852565067372739238002739),(1459,9298240006267967611082),(1460,76171182131347190535807180),(1461,118761685827607),(1462,12617996332616565317657),(1463,259998239548057189669654773800),(1464,1058466873409659034),(1465,990912328102273183),(1466,11806479191216354689056),(1467,118211460325578),(1468,12282232991),(1469,20771479616325677961960456857401491490),(1470,13577366650333239771216),(1471,252563344724350999822212415498),(1472,15089945614031377539106),(1473,118761684885527),(1474,98967724851368),(1475,9335079442422691332250),(1476,972895731106177177),(1477,1139536064882999453),(1478,13893181585),(1479,1441185969646010393),(1480,14020088509751939129436),(1481,8929206035155875651785),(1482,1085494518957662409),(1483,127008090284215),(1484,1094504467595583690),(1485,63140865383266934065693321275441217602),(1486,75263602025646816876478609),(1487,12322848430735546228806),(1488,8296332500252484433236495423520786),(1490,31243321877580584061201579937868077580969868541986),(1491,130307833053387),(1492,1121530463204868153),(1493,118761685901462),(1494,916177787583101432530488442964),(1495,6775141880085588885621298107613254),(1496,7674768884197953249416),(1497,127008090284182),(1498,1630361895557636173),(1499,133605361385687),(1500,13318999609771288756258),(1501,1121523865060548665),(1502,1121529913046376658),(1503,127008761258150),(1504,9298276040561604878514),(1505,986391685037965469),(1506,73450951463264434129682638),(1507,118211594469399),(1508,1089973926376063130),(1509,232760535631260920716745457686),(1510,11437787504121840328726),(1511,1139544311555645621),(1512,1855517135095595040),(1513,4612109390881181007904),(1514,1121529911972421813),(1516,6973711533054328791094),(1517,1094477526137757862),(1518,1121521666105204940),(1519,8412701696994047139994),(1520,1121523315372507302),(1521,1026942225773822109),(1522,118761685827743),(1523,118761685852319),(1524,309513422935809784781553926176),(1525,3724368744495445259213762556098501381221564482),(1526,14429708321),(1527,423388947876921376),(1528,6937391252185562137352696987500616),(1529,76473708738656327737770163),(1530,1058448728716075162),(1531,136901412487222),(1532,1089973376687325334),(1533,11812593707),(1534,87421711761553),(1535,129207314809039),(1536,1121523865061097589),(1537,1089998115900416159),(1538,127008023118031),(1539,8929215044004330766411),(1540,1441220604195110944),(1541,114852565058365539849044017),(1542,255945292832306852942358054504686526229012144997023775),(1543,247605539200120032794440384522),(1544,4280162592940142247998),(1547,28413151371729297731747866),(1548,708130115438011183268981104654),(1549,8966176069101918019757),(1551,109411734719749163661615131),(1552,708130114515642441741661061145),(1553,127005942538393),(1554,282280554205729115229634494482),(1556,1094478076094898330),(1557,986406529786929302),(1558,125358755668118),(1559,1121529913046393045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c2fe82630489 0x29361568290945b 0x28f61f78a3d07d9 0x190a4d8c9b107d9) (w 0x1ca40024a698b4e 0x10bc3014a7194e2 0x17f4131860294e7 0x9143014263885e)) (q (w 0x1f7a53ac42f04c6 0x9f45308495053a 0x26b411986d10ce6 0x2a9c23d842f14ba) (w 0x19642058185001e 0x3cc44480d114e2 0x29c09a80ef1002 0x1453284f9116a))) (q (q (w 0x66420546d189f6 0x3cc07788891002 0x299427d800501a2 0x26943688a5f14e2) (w 0x22d400286d114be 0xa4a368c4f909f6 0x2c4400249ad8336 0x162c2a285d494bb)) (q (w 0x27743af8a350502 0x2b7436d86df119e 0x234c2098a6b1292 0x71446887bf0bc2) (w 0xe741f8820b00b2 0x81c10483870746 0x2643b883ef07da 0x2974053800d0016)))) (q (q (q (w 0x4c409a81370106 0x1b4400284f90cb2 0x180c36988d48a8b 0x7140ed817d048a) (w 0x2352369c8d110e6 0x16c411482330c06 0x12dc29486d3040a 0xfbc46783870746)) (q (w 0x664007819d10e6 0x13e44fd88030816 0x265c09980ef01a2 0x14368854501e6) (w 0x151407989971856 0x30b2205c0050da2 0x23744648545814e 0x13e427b86d10816))) (q (q (w 0x55c3f1440b800a 0x1b46205885a8b63 0xd74559844908f5 0x16740eb85948da7) (w 0x1dc61ad855e83af 0x21624a4c3410a9d 0xfaa4cbc4f90816 0x265a1b9c3ef06e6)) (q (w 0x1b424fdc0050e52 0x140958c2b09ee 0xc941a5412b93f6 0x17c652a85f08697) (w 0x4d2368c23304f9 0x1609580051446 0x14e429d863311d9 0x2a8c4d88afa8257))))) (q (q (q (q (w 0x11bc4bd49b186b6 0xd6c2ae446f8892 0xdfc1bb847a93f7 0x15602a802086ef) (w 0x2b0a511c5790c69 0x170a002c40b000a 0x144cb440b83f2 0x3bc27384bc800b)) (q (w 0x2976006855e932f 0xa4a52fc3f100c9 0x112c2194a61814a 0x29ae1a98a9094cb) (w 0x29c619f842d170d 0xb0a542c56b0ab5 0xc36186822b05d2 0x824548c2d30529))) (q (q (w 0x36403a81049547 0x36628f85ee80eb 0xf062cb83c10b39 0xf82509ca130035) (w 0xfec2ea4ac38692 0x284e5108a129617 0x200259ac09508d1 0x2d3e444882101aa)) (q (w 0x225c41780d5101d 0x2f5e26d85149747 0xf8a609c3f707bd 0x305646089050692) (w 0xf042ce84b70749 0x102c16d4c1d85a6 0x196a205c3c10b2e 0x102a549c2e71526)))) (q (q (q (w 0x19742ff85fd183a 0x72c33686b68817 0x309e4488182983b 0x8124e3c9c71035) (w 0xc2c3564c2b839e 0x1ab415688328d5b 0x30ce41481829863 0xa5261ac1cf0305)) (q (w 0x1dca61bc199013e 0x30c23b9c5ff0f26 0x86c1034c318616 0x30ee06181329873) (w 0x156a61ec5270abd 0x99416b4c3f8a4e 0x6dc0d882029883 0x31161a0855e9887))) (q (q (w 0x10c2581c2ff1605 0x74428d4c478896 0x16e42cb4c498412 0xb6a626c1d11897) (w 0x21a2627c1cf1512 0x4c6184c51855a 0x9746204c318612 0xfe420288c09883)) (q (w 0x1324265881498a7 0x315e0cc820898ab 0x31446184c599862 0x23f40c14c5198b2) (w 0x31640e7886898b3 0xa9415682a918a2 0x6641034c5b9862 0x7b462d899f18bb)))))) (q (q (q (q (q (w 0xa9415682a918b2 0x15ea618cc511862 0xfe43ab437786ee 0x97414a457b8cb2) (w 0x30c44cf82b50332 0x6c4103899e8eaf 0x2a43ab4c51836e 0xc1c613475798a2)) (q (w 0xa9c4cf81991892 0xf723abcc510eae 0x1d5c4ca4c5b871e 0x2a9c0078a288eaf) (w 0x4d418482529453 0x6c41034253814e 0x2a8e0cc8aa298bf 0x1d5c053813504a6))) (q (q (w 0x31860cc829484a7 0x94c0258c3102d1 0x318e0768a6684a7 0x94e394875704a6) (w 0x11fc42d8b3115d9 0x4cc20a847b026e 0x3440798aa7001e 0x1d5c14282dd05ae)) (q (w 0x2cc612989530152 0xf82632c2ab10d1 0x19a41fa8681008e 0x272425783910836) (w 0x108c28a873b140a 0x215c3fc80b50996 0x215441b885b10ce 0x11fc1a0865910ba)))) (q (q (q (w 0x108e23b847d1566 0x17cc28f859d10c5 0x132c256872d0efa 0x218442d88670ff2) (w 0x1b4c57c8b970a56 0xcd419e83390892 0x12c2118415086a 0x34407980ed02d2)) (q (w 0x196409989a5026e 0x8a43ab8abb0236 0x2a46188b31052a 0xa52211c25312a6) (w 0x2a44d282d3154e 0x94c4d289529663 0x2e140e98528972f 0x10d443482a70c56))) (q (q (w 0x6c4007847b0892 0x3cc1698295033e 0x2a42118b31172e 0x94e129875712a6) (w 0x315440284db11d1 0x18ae39f86be8847 0x2b8a39fc51f10f5 0x1ab23abc3910712)) (q (w 0x7544b44b318026 0x270e18489c292d3 0x4a5cbc3090ff5 0x2c0994c678612) (w 0x2c063028b0098d3 0x2212635c30910e9 0x16844164c6d8612 0x31c663386ac98df))))) (q (q (q (q (w 0x81a639c19d040d 0x73c6198c75831e 0x63c1004c77840a 0x7cc6194c79843a) (w 0x87c10d8c3298f7 0x31fe1fb851698fb 0x32060bb81db1885 0x279623389e507b9)) (q (w 0x2d6203bc30100ed 0x12ba641c0050612 0x3c425d4c85871e 0x127e2d0849e990f) (w 0x20925f4c00517d1 0xdd44a64c898992 0x15cc2ad4c8b86fe 0xcfc1d08430991b))) (q (q (w 0x2e642b98c7a991f 0xcfc6478b3f0782 0x149c414836106b2 0x31ee41986130c22) (w 0x149c6198573164d 0xa4c1224b279066 0x2cfc2aa8629001a 0xcfc1e08b2703a6)) (q (w 0x20cc30986111052 0x31ec1ac85270c06 0x1c8c5b687d286b3 0x271c31689330196) (w 0x8fc12e82611036 0x17f420a85ff141a 0x18bc14945558a4e 0x2cfc2ff82450c53)))) (q (q (q (w 0x74c20549c78a4e 0x15ac2aa8c33138e 0x240068b3f0ae6 0xd8441189db001e) (w 0x20cc1af852706b2 0x102e35e866a86b3 0x149c2af819d1031 0xa74579435986b2)) (q (w 0x25c45a0455582ae 0xdec2be456b8a3e 0x25c624287f09033 0x235a4e3c0a90265) (w 0xe3c48949db92e2 0x1f7c24288b495e7 0x2cfe24287ea964f 0xa3a63dc4850fdd))) (q (q (w 0xd644184c8f8492 0x6ec0da82069923 0xccc1d4892c9927 0x4e609c8c20992b) (w 0x21ca504c3491411 0x12ec2114c218612 0xd0c5b74c978986 0x1eca5b7c533064a)) (q (w 0x21c264cc14702b2 0x33a64dc87f07ee 0xce424e40cf80f6 0x140c0cb4c9d8666) (w 0x2cd62838b34832f 0x318235fc4ff0d7d 0x14045784c9f8156 0x1856247861495e3))))))) (q (q (q (q (q (q (w 0x25fa39cc5010e71 0x13e4560497f8a12 0x266628189989583 0xd226fc50709bd) (w 0x141c60c4035860e 0x275627e89d49833 0x2bba383ca2f0e0d 0x14dc3134a2f89f2)) (q (w 0x2bbe0b68c1c8c4f 0x2dba1dbc151076d 0x14243cc4b6f8692 0x2dee29a8b7a8f33) (w 0x2f4a05ec4f70179 0xc1c5494bd3860e 0x279628289e49527 0x28422aac3090aa9))) (q (q (w 0x142437f45078a0e 0x14262848c0c8dff 0x2db2274c4e90c29 0xc3c4cc461589f2) (w 0x1b0e27f86c2861f 0x30624ccc4911725 0x13ec6094a118622 0x2e4e27d8c7e96db)) (q (w 0x2b5a38fc4fb0e3d 0x13fc20b4ad78a02 0x13fe172893c882f 0x122606c1f30b81) (w 0xea2609c6690d02 0x6645fc4c19896a 0x2d620e80b4983b 0x152a63fc4c30975)))) (q (q (q (w 0xe8c1b94ca18a3e 0x32962d1896e9947 0x329e46383f90f9d 0x242a654c185040d) (w 0x2a5a655c8c70692 0x15f2656c73d13da 0x2822657c55b177e 0x26c0974cb187ee)) (q (w 0x2ee65dc85669967 0x305a65ac19914c1 0xf042e14c178996 0x2941464cb78b2e) (w 0xe3c2c54cb98332 0x32f61fc8a089977 0xa4260bc659182d 0x28c1484cbf84a6))) (q (q (w 0x1dce12187728147 0x60a660c41d0bd9 0x8f40c14cc38a72 0xbc0f08c0e998b) (w 0x113c2268270998f 0x332e04586be9993 0x17f2666c19d0a55 0x32b45c94ccf885e)) (q (w 0x334607884bc995b 0x199e54b8667153d 0x6ce12181b317b5 0x2c0c98cc50521) (w 0x33565c086f099a7 0x30cc66282a7051d 0x73c1044cd79052 0x336e32e883499b3))))) (q (q (q (q (w 0x288263ecc7d1441 0x335a66ec6ad0332 0x1ab466e88330556 0xc1c40e8a21039e) (w 0x30cc153883299af 0x11f41ba8aa899bb 0x73c5434cdf88ee 0xc1c40e82651866)) (q (w 0xa1466c4a879442 0xc1c40e81cf05ae 0xa1666e8a871442 0x6dc0d88cd70405) (w 0x1572142c2851442 0x1ab2543c52906c2 0xd4c1f44285850a 0x1ab462b8a2099af))) (q (q (w 0x337652a85ee99b3 0x338665b81f70b2d 0xc1c40e82d31695 0x2d2e66c86ad050a) (w 0x6641478c931989 0x73c35682851052 0x3364183881d1442 0x161c2d08cda99c7)) (q (w 0x33640e2877f0ec6 0x20945198a4499b7 0x181420a841d0c6a 0xa1466d85ef0be6) (w 0xc1c40e81d5105a 0x20cc4178b4b19b2 0x3463e821d1046 0x8a411e8cc50156)))) (q (q (q (w 0x6641478293040e 0x338c4d9882b144e 0x73c35682851052 0x28840ea852d1062) (w 0x2d2e66c8307103a 0xa3a63ec3870981 0x6cc5a54cd98336 0x1ab41428307103a)) (q (w 0x2d2e20a8c7e850b 0xa4414981951989 0x12b4580864499b7 0x256c39887951603) (w 0xd244104ce39266 0x2e961a48ba499cb 0xd6641883591059 0x9fa673c0a91359))) (q (q (w 0x310c6614ce98466 0xaac6614c419882 0x3466d4ceb854e 0x6542ad855f037e) (w 0x33be17d82d899db 0x6a678c7e70305 0x2243f04cf3933e 0x20c23b4cf5812a)) (q (w 0x1b4618386d099ef 0x21ca67cc0d70ff9 0x33d667a87d90116 0x162267dc8ed0305) (w 0x10bc1f34cfd870e 0x33fe1838b4087cf 0x1e82680c0950501 0x74c62547a1860e)))))) (q (q (q (q (q (w 0x1dcc3128b0c9897 0xa7409f831c9a07 0x165c2ed8ce09a0b 0xb1401581cc9a0f) (w 0x170a684c3070586 0x9540ba43cf879e 0xa12685c537034a 0x90c3004d0d8616)) (q (w 0x2ad60be8ab49a1f 0x34460fd81f700c1 0x167c2c0859511a1 0x2da22c0c3870a3a) (w 0xfc41fb88b50f1e 0x29ec4454d1391a6 0x345e6188cb49a2b 0x232268cc4d30dd5))) (q (q (w 0xbc45184d1b8746 0x75468382049463 0x18dc173888b1a3b 0x51c39588229a3f) (w 0x34860ab87e1026e 0x348e4458d1d10b1 0x162253cca7907d9 0x71467e4d25838a)) (q (w 0x1e2a67ec20507d6 0x2c744014d279702 0x4dc0a381511046 0x269c44583211a53) (w 0x34b60cc82029a57 0x34be16c80f30861 0x1b8c698c0050cb5 0x34d66908c089a67)))) (q (q (q (w 0x274c68d4d3791b2 0x34cc69b8d229a37 0x147446888d70cba 0x302e6058bee9a6f) (w 0x2dea69cc95b0f2a 0x7141b38a93045e 0x167c2c08597124e 0x271428e883f1142)) (q (w 0x1984469800519fe 0x160646b865d11b2 0x173c58d854317d5 0x235431088b50b02) (w 0x271451a88cb1142 0x344c469800519fe 0x198432e88d11192 0x34222c0c51d11ae))) (q (q (w 0x1d3435c8b81049a 0x25942c085e50a4a 0x135c26988c91a26 0x196c33c8d390992) (w 0x83c002883f1196 0xc7468e888b0426 0x216468f8d211a66 0x236433088d31a6e)) (q (w 0x147446888d70cba 0x18862878a968b03 0x1e5436d82e71812 0x27ba689c76d153e) (w 0x216467e8219043a 0x1efc689888b141a 0xfc41fb8405116a 0x2d043b68763153e))))) (q (q (q (q (w 0x1684002851d12b6 0x1984469865d11b2 0x160428f88d511ae 0x134c12a86269a6f) (w 0x2a5c321831d09ae 0x134c3784d3b8b42 0x110c3134d3d89ae 0x2fbc59d8ad307fa)) (q (w 0x34ec1788b811a7a 0x1b6c3b687951636 0x33f269dc5a112b6 0x182a67ec8b507e2) (w 0x34ea693c2551a4e 0x160428f8d371a42 0x1441f88cb1142 0x1984469865d11b2))) (q (q (w 0x340c65a458191ae 0x3474468851f11aa 0x3084686888b10b2 0x235c32e8581060e) (w 0x71465b45818a3a 0x34ee3b981b29a6f 0x34d268cc4d71a31 0x34fe4458d359a66)) (q (w 0x234431b851d1a39 0xa4a69fc8591a7e 0x308c3f04d41813e 0x19c414d82a110e6) (w 0xa5c18f82f105ea 0x34a441f88cb1a56 0x93433d8d089847 0x83c5c08d21063a)))) (q (q (q (w 0x232c330800511a6 0x19ee17386b9107e 0x1d3469f8d3311ae 0x147469185810a42) (w 0x256a691c8d10c6e 0x6741dd4d3f800a 0x350e69f8d128777 0xdbc4b24d459a46)) (q (w 0x2e0469e8401093e 0x2a5c321831d04aa 0x34fc00287951a42 0x168441f88cb1142) (w 0x348c4698d451a8f 0x351644582e71a66 0x35146a4c66111ad 0x34a46a3831e9a8b))) (q (q (w 0x33b26a5c66111a6 0x33b60cd8caf02ee 0x34cc6a28d4b11ad 0x1a44d64d4d9a46) (w 0x10040d68bb89a9f 0x232c6958a9f0ba2 0x145a6a8c5a1107e 0x232267ecb9319fa)) (q (w 0x33f426184c919a2 0x8140e28589070e 0x1d8c6a8820b10b2 0x1db469485a11682) (w 0x34fc00288d30e76 0xbdc40188d70cc2 0x35146a682f105ea 0x33f669185811a66)))))))) (q (q (q (q (q (q (q (w 0x32bc0dd81bf1a9d 0x235a691c9b30336 0x33f446c8d338cba 0x156c6498cae99fb) (w 0x66c3178a609a8b 0x308468688591366 0x33f42c088cf0a3a 0x308467688589a9b)) (q (w 0x1604467851d119a 0x353467e83071116 0x177c1034ced8b8a 0x308442c89b30336) (w 0x233c67e8ced11a6 0x24f22c0c51d0b02 0x197446c80051a3e 0x29743144ced9a42))) (q (q (w 0x2a5267ec9b30336 0x132426b84d307ee 0x2a5c54f8b1b005e 0x27b451a8aeb0b0e) (w 0x344c36e86df0ebe 0x2a562d082e71812 0xbd42b2802f181d 0x1744575858705e2)) (q (w 0x1b6c3b68763063e 0x2a542d0895b1682 0x33b44688cfd119e 0x197400288d91a42) (w 0x160441f88cb1142 0x2f4c445402f91ae 0x197446c80051a3a 0x350c46c4a959a42)))) (q (q (q (w 0xa646634ced8cba 0xc7c57585870536 0x2d0436d87631a56 0x160441f88cb12b6) (w 0x2a544688ced0b42 0x197400288d91a42 0x714186487390e6 0xbc43988d6952b)) (q (w 0xa8c2438ad2805f 0x5d43658d190dd6 0x6b417882f50d46 0x34ac18f836d07fa) (w 0x28d436d85d10ba6 0x232c4508b4112b6 0x1a8e6908005107e 0x2b4a439c0f116e1))) (q (q (w 0x34643758b3b0886 0xbd41fe840102ea 0x352c54f829b0532 0x1b6c3b68d291a56) (w 0x350c69f80051116 0x168441f88cb1142 0x33b6216833e96e3 0x200a017c02f10b1)) (q (w 0x132426d88c910e6 0x2ffc45a48738986 0x8da689c3f107ee 0x744675440b8816) (w 0x22d41b38bae9a3f 0x132426b88731a7a 0x232c45085190a2e 0x346a695c70311a2))))) (q (q (q (q (w 0xe1c2c982db01a2 0x34d669a88d89a37 0x181c569843b1821 0xff420086f11a7a) (w 0x34a461189c51a56 0x232c45080051682 0xbc29388d50b02 0x236469f873b0db6)) (q (w 0x308e4688d351116 0x34ae2e9863f0a2d 0x171c68d86fb0a91 0x2cb45cd87551416) (w 0x160446588a11682 0x21cc20083fd07e2 0x21cc28a83f7116a 0xb7c69583f7116a))) (q (q (w 0x17940028d29063e 0x222c61188cf0a56 0x1b6c01788d91a6a 0x34fc3ca876d0e76) (w 0x1a8a017cd3311a2 0x197446c85a116e2 0x2352017c02f11ae 0x2eb40a5897319da)) (q (w 0x173c5d78639116a 0xd8c4b2836f06ce 0x1bc438187191a26 0x135c269867b1192) (w 0x1b8c52a84c30992 0x2cb469c8a35138a 0x22841738cff0cb6 0x1efc2c088cd1196)))) (q (q (q (w 0x197446c8005042a 0x3454468802f1a42 0x234401788590416 0x19ee1d985ce8c73) (w 0x16ba31cc63911ad 0xb9c66345af8772 0x351c575858705e2 0x34fc5a086db0ec6)) (q (w 0x197400288d90b42 0x84c2c0883f1196 0x2fba017c639005e 0xbc46b46398996) (w 0x1a8e3b18586805f 0x176237dc4c90a2d 0x234a2ecc19b052e 0x2aea017c02f1a92))) (q (q (w 0xc1c44580a50332 0xbc42c8c211a1a 0x75450b8c208f7f 0xbc42c83071116) (w 0x20fc2958d1c907f 0x2164183888b0f7e 0x29455d47bf805e 0x21ce10f8d2c907f)) (q (w 0xe1c1f883eb1169 0x26fc57585171726 0x2a5c3ca879d0ebe 0x1efc46886590b02) (w 0xc1c4458d290c6e 0x16066a488d3005e 0x2c4232ccb111a19 0x136c464880301e2)))))) (q (q (q (q (q (w 0xc1c44585810992 0x16060178c211a1a 0x2c423dfcc21005d 0x343417b880301da) (w 0x160401783071116 0xbe3df8d3311b2 0x32322c0c0e10cc9 0x1a8c67f47bf8322)) (q (w 0x51c5ae48cd8b42 0xd9c2a448d589fa 0x2dc6068813496bb 0x2eb630187930861) (w 0x12ba610c3f917dd 0x2c022c1c6470b06 0x802580c9ed1416 0x101437d4c23830a))) (q (q (w 0x160606e85808df7 0xc1c07284c91795 0xff466a4c8d89fa 0x33b6183895a998f) (w 0x1832689c4cb0f59 0x1abc335460d887e 0x2a361838a8c8d5f 0x18e268ac6db0d9a)) (q (w 0xda42b44639860e 0x17422b4c54b0a9e 0x16043354d1b8b42 0x34a604786649a43) (w 0xc6a695c5250a95 0x18342f9431b8db6 0x1e2c290860d8bde 0x148633586710d56)))) (q (q (q (w 0x174c2e8836d0acd 0x208a2b3c1e503d6 0xe3c0cb46ab99ea 0x1aa4393848a9047) (w 0x7b40fb85989a5b 0xb0c0378c249a67 0xf7269ac307058e 0x1bc41cd834507ea)) (q (w 0x71450b43dd8e06 0x350e1178d089a73 0x2d7a6a3c51f0be5 0x1d842c54b5f837e) (w 0x15a26a4c51f165a 0x9941474d4b8eba 0xd142a4425f84be 0x35464a9801a9a9b))) (q (q (w 0x239a11dc6c10475 0x2312360c91f0992 0xc126a9c51707f2 0x355616c82dd03de) (w 0x3ae334868d01d5 0x11b26abc20b040d 0x6a6acc3250652 0x356e1058185040e)) (q (w 0x8ee0b7806f0475 0x357614d82110641 0x16626afc4c90c89 0xbdc40045bb8b76) (w 0x358e14c866a9ac3 0x3aa6b2c29b1461 0x74c2dd4d67808a 0x354e6a987cc8b77))))) (q (q (q (q (w 0x35a640984db123d 0xfdc3e44d6b9aa6 0x245a3decc530f7a 0x15726b6c517080a) (w 0x132459c4d6f8ae6 0x35c610c82049673 0x296c4414d73839e 0x33d404687d29aeb)) (q (w 0x6341034d7788ba 0x11842564d79843a 0x8940c144618e62 0x118459b42238446) (w 0x11a2112cad31266 0x2b4c59b8723094e 0x288400d44619266 0x16462c88ba69443))) (q (q (w 0x2c925d3c7751725 0x274a6bdcb930eea 0x13243e04d7d871e 0x322441a4d7f8f9e) (w 0x203c17b89189913 0x360e1fc86ee9b03 0x361626c84d50de1 0xca44518ad71155)) (q (w 0x89607282249b0f 0x1e826c4cca717dd 0x6546474d8b8452 0x232404a8874832b) (w 0x323e06f8a509193 0x2fbc50583af095d 0x165a6c6c4c7165a 0x28c469e4d8f83a6)))) (q (q (q (w 0x364e56d88849b23 0x3126cac0e510d9 0xaa41ea4d9780f6 0xa9411f80a28553) (w 0x366603d80c887ab 0x1e826cdc36d0c4d 0x1a340734d9d8466 0x1a3603880e78cd2)) (q (w 0x367e114808316a1 0x36860a881590f61 0x106e257841b0959 0x368e50289e31749) (w 0x19b26d2c3490a9d 0xbe46194da7804e 0x16844604da985fa 0x27045c94dab917e))) (q (q (w 0x36b614c86709383 0x36be24b807d0191 0x17ca6d8c1511001 0x13fa6d9c233083a) (w 0x22b44b74db582a2 0x23824b7c84911e6 0x1dea6dbc9130992 0x12fa3bdc3490a3e)) (q (w 0x106452844bf8986 0x2bc62658af08833 0xe5607183950961 0x20d20f6c1ed0305) (w 0xa4a6dcc89d061e 0x4f457b4dbb8136 0x2f3604a8bcc9b7b 0x1fb26dfcadb10e9))))))) (q (q (q (q (q (q (w 0x55c3e94dc182ae 0x22c2304dc3828e 0x23d40c14461890a 0x371e1a489049b8b) (w 0x239c6e4c0e51135 0x373646e81829b97 0x373e40084db118d 0x374648c84db101d)) (q (w 0x247a66bc3a919ad 0x23626e9cd530992 0x245a6eac7f3090a 0x375e28b88c507ee) (w 0x5560a281550fa5 0x5543d981410f5d 0x376624287e882ab 0x191a6edcdab118d))) (q (q (w 0x1fa6eec8c71b56 0x115e087811508ae 0xa4a0ebc3a303ad 0x53c3834aa5954a) (w 0x37861fb89649bbf 0x23a26e9cdd311cd 0x3944744db99b72 0x40423d4de3913a)) (q (w 0x379e19c84a09bcb 0x37961ad812b1bc9 0x32ba40cc81907d9 0x15046f24de98016) (w 0x6560bc81949bcb 0x11ea6f5c53b0ab1 0x101454f4ded86b6 0x2bdc49f88049bdf)))) (q (q (q (w 0x37ce2d08b3a9be3 0x60a6fac42101d5 0x2d9c4944df79012 0x234a494c3390742) (w 0x203a6fcc7ed090a 0x238a6fdc7b1080a 0xfb43de4dfd952e 0x2cfc4684dff87e2)) (q (w 0x1f6c242888a9c03 0x1f4424288029117 0x38160cf8a609c07 0x16fc2de83c71a21) (w 0x30661df8c189a23 0x32fa0fdc1fb079d 0x5ac68543cf8152 0x342e1398d76997f))) (q (q (w 0xb1a162c3070589 0xc1c16542c7860e 0xb0618382c08597 0x2b0a161c3070585) (w 0x140462d4ac38a0a 0x344e27b8d1298b7 0xe526bbc4fd1b79 0xc4409c43958a06)) (q (w 0x140e1848d048273 0x357237dc4f70df5 0xc1c5f44d058612 0x2ee62998bb897d3) (w 0x16ba607c16d181d 0xc1c5a645af8a6a 0x13f627e8bca969b 0x2ae20b9c1730acd))))) (q (q (q (q (w 0xc1c367456782de 0x2ae627c8d6c8d9f 0x13fa315c4f70c55 0x13e46b544ff860e) (w 0x2f2e2828da289f3 0x34026aec5270bf9 0xc1c6744d018622 0x626188818899d3)) (q (w 0x2352188c5011909 0x13dc59c48d58616 0x24a62d9892889ef 0xf7220dc5010835) (w 0x14145d243dd89f6 0x112c19c83a689f7 0x28a21d3ca450866 0x60a280c0a901e6))) (q (q (w 0x339441541f383e6 0x28a64e28ac28a0b 0x1ff259cc0db1029 0x22825d2c88d09a2) (w 0x7e465b4c859ab2 0x27f60c689fc83f3 0x1902657c19b195d 0x94c65a46418006)) (q (w 0x2dae1a08b6a99cb 0xb1a6acc4051afd 0x6d46f44d6b838a 0x6d631987711bca) (w 0xbb4319c0d50589 0x368e26588e69adb 0x13ca6dec1850a35 0x55c3ed44f3828a)))) (q (q (q (w 0xd3c4ec833e9bcb 0x381e1218bac9bd3 0x38260a881470fe9 0x12ea705c1471041) (w 0x51c4154e0d89ce 0x369e6d381749c1f 0x100421d824d19a9 0xc745698d8d0f42)) (q (w 0x36d406d86391a26 0x256c36d82e50996 0x335618389330e62 0x2f4c17384c91815) (w 0x302e183895b0f2a 0x32ca6dac4e71025 0x5c42f94e1182b6 0x10746a34e1382de))) (q (q (w 0x38561838ada9a8f 0x1eba70bc4c30971 0x208270cc15902ae 0x32ea70dc82d0622) (w 0x1e442764e1d8a3e 0x38860a388289c3f 0x1062711c65f123d 0x90c4cd44198842)) (q (w 0x389e0cc851a9c4b 0x81c10481b71869 0x1b4c21a8ab29c53 0x4066f581009c57) (w 0x2efa0cacb5f0329 0x342c3554deb8472 0x342e07981308d57 0x1622716c2f7152d)))))) (q (q (q (q (q (w 0x147c5754e2f8b42 0x38b6716887e9c63 0x6a719c3c70b29 0x38d6002820b040a) (w 0x38de3ed81490ff9 0x244c463831111d1 0x2ce659c88e89c73 0x12b46fecdfd11c1)) (q (w 0x144f68a0b1c72 0x50c09d87b09c73 0x208456b882c9c77 0x3942564e3d904a) (w 0x10c3e74e3f800a 0x140ac85169c83 0x39160ac87c09c87 0x2dd2723c1590f8d))) (q (q (w 0x51c4124b75860e 0x392e0a3882c9c93 0x2a5a726c9c90621 0x1e542c48311057a) (w 0x24cc4ad87630e62 0x142d0830719fe 0x39460ab87ea9c9f 0x208e4718823105d)) (q (w 0x37940ac8b090f71 0xc1c6c58ce29ca7 0x22449d4ce3800a 0x13b249dc0050a06) (w 0x2dd26c5c333066a 0x141838d750ed6 0x39560848a668ed7 0x395439589c70ed5)))) (q (q (q (w 0x4c23b5c66109e2 0x2fb43b54e55826e 0x2b5c20a8b528ed7 0x390c3e74e57918e) (w 0x12b40688bfd194e 0x2cb44998a0b137e 0xc1c2618b53082a 0x143b588e909e2)) (q (w 0x149c1e58e1e8ed7 0xc43134bc5978a 0x27b422183f307ea 0x13dc56d8bef0dc6) (w 0x329e002865b165a 0x141fc86c712fd 0x65e1eb81968d8f 0xb9c41980e519c5))) (q (q (w 0x1dac33084c31c3f 0x36e2721c66111ce 0x2fbc4c48a0b032e 0xadc183865b165a) (w 0x51c002883511d2 0x1dac41a88c70986 0xb9c6ee41979c86 0x338e1738ce28ed7)) (q (w 0x2eca721c38f1c9d 0x3946714e4f813a 0x10545c48dc09cb3 0x4ca5c4cad70b42) (w 0x390c41141098212 0x390e39e8b929047 0x17944868b89194d 0x1459689ed0c8e))))) (q (q (q (q (w 0x55c72787ea9713 0x191c5c485a11816 0xc1c59689ed05ce 0x208c4164b89800a) (w 0x1dac6c38b891047 0x2cb40728a0b13da 0x65c18384c319c6 0x302a5c4cbc5000a)) (q (w 0x2b5c4868bc59caa 0x191430285fd082a 0x344072882305ce 0x130c67185290ed6) (w 0x2e2459689ed1416 0x1dae0028307032e 0x2302411ce591041 0x329a5e2c005178a))) (q (q (w 0x4c45e28307026e 0x12b406884ab064e 0x2cb45058b53082a 0x130c1738005060e) (w 0x35325e2c1970bca 0xb0c127862706de 0x16542cc851d038a 0xb9c38f84f70886)) (q (w 0x207c1c383890796 0x12ac276882b105e 0x130c20a844b1c7e 0x208c5a98005060e) (w 0x282c550876b178a 0x196c59689d70cf2 0xc1c2f284c31712 0x41a32dc005032e)))) (q (q (q (w 0x316c2c28b430682 0x1e6c502875f146a 0x2a5c2d083f70f2a 0x4244d24107871e) (w 0xab405141098152 0x2a5c4e883108147 0x1e6e637882e8ed7 0x208e002830717dd)) (q (w 0x4dc72287050b61 0x13b41e283cd1046 0xfdc2618b530896 0x65c32d88e3116e) (w 0x1fcc06889b88b63 0x282c09b8157095a 0x142618b2d17de 0x196c53688348cb7))) (q (q (w 0x130c5a983f7082a 0x246446388e9060e 0x65e00281970b62 0x27409780d119c5) (w 0x13c42618e1f02b6 0x65c6c584510942 0x56c09945b191ce 0x2fb470a465b813a)) (q (w 0x1f8a382c19708fe 0xc1c261870516b2 0x65c2d8849508fe 0x370c5694705800a) (w 0x130c2d884950e0a 0x140cb847f060e 0x22dc1fb88e28b63 0x1fb40a0882e8e0b))))))))) (q (q (q (q (q (q (q (q (w 0x208e0028ad30e3e 0x20d24e8c38f15d5 0x128456981470cb6 0x13c423f83070986) (w 0x16c40cb84511b16 0xc1c5ac465b800a 0x11fc26184950fe6 0x142d881970cb6)) (q (w 0x16c61ab8ac6832f 0x1f7a32dcad71221 0x197c0cb4a6d96b2 0x2f160a888049713) (w 0x1bd2605c0051bad 0x9142ff46f58666 0x2e2c0c085390a7e 0x197c6eb4c6f8212))) (q (q (w 0x142618933137e 0x338e0cb8307194f 0x353641083f7105d 0x24cc39887ad1025) (w 0x10545e28005060e 0x1eb667184c316a6 0x2f9c5c58c6f1c41 0x65c67187ad056e)) (q (w 0x2f9e0a388328f5b 0x65c32e8ce30f5a 0x9144d580ce8f5b 0x21c464187de819f) (w 0x31be0a8880e9357 0x145698db10e3e 0x2e2423f83070986 0x1c7c5364ce38f5a)))) (q (q (q (w 0x1423f8ad31b82 0x22ec38f88f494db 0x130c23f8a6d0926 0x13ac5c487ad060e) (w 0xc820cbc19719c6 0x146a847ad9aea 0x2e264cf8ad694db 0x2f0658682431781)) (q (w 0x1bda671cd61118d 0x37cc56b87610c0a 0x226a37bc38f165a 0x2aac55d4d61832e) (w 0x1bde00286f69b0f 0x33ca6d8ce571225 0x19842504dd7800a 0x1ad470acd8b08a2))) (q (q (w 0x30d270fc4f102b6 0xfe43a74c358482 0x24c649881668e9f 0x884727c0691765) (w 0x387c5108e1f1262 0x1ab45694931800a 0x387c09b84c3135a 0x385406180bb08fe)) (q (w 0x387c51080051262 0x9434640c3800a 0x27241ef84ab0622 0xfe428b873b140a) (w 0x1d3a346c005071e 0x198444d474f800a 0x1eca502c1971263 0x20b440f88170d1a))))) (q (q (q (q (w 0x38546c187cc9c2b 0xb626c1c6ad118a 0x360a61ac2db186a 0x281458e80fd0986) (w 0x360e0cb84f10186 0x362270ac243193d 0x130c70a86ad1b06 0x13c40618a05163a)) (q (w 0x31ca6c1c661000a 0x360e6c18d898442 0x2c746c18d891931 0x281627880c3140a) (w 0x22dc2618c210f81 0x39246868d89000a 0x65c502888d163a 0x2882502c0c309e2))) (q (q (w 0x13c46eb8005163a 0x2aea061ca050186 0x3432502c19f0156 0x225456b89950212) (w 0x31d2610c4c31112 0x2c740868c35043e 0x196c462410d81da 0x1e4438384150cb7)) (q (w 0x1ab426180c30a52 0x13c4610810d1a76 0x1c1c20a84ed0676 0x30c2948791032e) (w 0x51c729881c821b 0x22245c488949843 0x2f044a9865a9713 0x14a438384150a52)))) (q (q (q (w 0x1c1c20a810d1712 0x14a43c881970986 0x290a061c6610186 0x1984473410d81da) (w 0x196e33180c38186 0x2a7a5c4c3f71219 0x26fc3b68b93062e 0xc5e1fb87650ebe)) (q (w 0x2a7c0158e4d0ed9 0x1d3435c8b810396 0xc5c57585890a46 0x16841fb82f505e2) (w 0x227444b838f020e 0x20ec4448895111e 0x9c466143178a82 0x42c0e7862f0ae6))) (q (q (w 0xb6416b83611342 0x2a1a085c5f50bf6 0xbf40c1819d0ae6 0x2d4c29c810b05f2) (w 0x42e26185e5062e 0x18b418bc3611341 0x36ac2c3410b8216 0x35ba291c8c7117e)) (q (w 0x6742af45f58322 0x65c085876586c2 0x42e278865b0186 0xf8c1f0838f1711) (w 0x27444174a87800a 0x35425c4c835105a 0x140858dd7140a 0x35be002801a8217)))))) (q (q (q (q (q (w 0x3b45928e49174d 0x17d42ae8c350ac2 0x2e9e46e8361033a 0x1d7c101851d0e2d) (w 0x1e5410581910f7e 0xbf46fe86671b9a 0x16845d382df05f2 0x216c47183f711c2)) (q (w 0x22dc474888d11ce 0x13c40cb84c30216 0x5143a7410b8186 0x1c5e4ca86f68ccf) (w 0x1c5c0848d0d0ded 0x225c44488950986 0x43470546f7913a 0x2c6c5cd89ab15a6))) (q (q (w 0x2cb44ad89ed0eda 0x230445e88710612 0x22e444f88c71b56 0x12544114717800a) (w 0x2b5a3a7c6ad08fe 0xfdc37748238d5a 0x38f4411890d028e 0x1d3c5a98db1082a)) (q (w 0xeb438b8c630d5a 0x1bdc294879109da 0x30c085865b032e 0x196e26185e509e2) (w 0x196c0848e151441 0x65c27880c30dee 0x158c5cd4109800a 0x2cb438f849f13da)))) (q (q (q (w 0x168446d88a318d6 0xeb470a800507ee 0x1e442f284c309da 0x238c47088e9116e) (w 0x42444688df0186 0x216c0858529032e 0x82c10240c38212 0xf2c1df89fe8213)) (q (w 0x13c622587a48217 0x3584061810b09da 0x330a32dc0051aa2 0x2aec250819307aa) (w 0xefc2dd80ab1b0e 0x362c27884ed1782 0x115468743d58186 0xf5432d444b8896))) (q (q (w 0x2e4c44b43d59ac2 0x256c39d86611842 0x65c2618889132a 0x35420cbc00507aa) (w 0x13c427681970216 0x6a0cbc0050186 0x327c679401b8216 0x11560028b530bf6)) (q (w 0x18c467980ab1315 0x16541ea819708aa 0x13c427683bf0796 0x260a22ac0050186) (w 0x11542dd8ceb0156 0x13b41e583bf0b2a 0x65c06183d509e2 0x65e27884ee8187))))) (q (q (q (q (w 0xf56061865d1ac1 0x4ba22ac65f0185 0xc4406886551b3e 0x2b5c20a8b2d1416) (w 0x2fba276c0050986 0x9ea2ddc3f702a2 0x1456b8ad3082a 0x13b44db8a5a84f7)) (q (w 0x19560a8880c89db 0x9ee473827b1221 0x382409b84ed0ca9 0x2314061827b178a) (w 0x21fa13dc4c307aa 0x231413d87fb0b76 0x31c400284c308aa 0x11564dc87e684f7))) (q (q (w 0x5363fa814d0f65 0x13ba084c1090641 0x9ec1ea84f10036 0x42c0cb401b800a) (w 0xf5413d801b12a6 0x65e0a3881a8037 0x2f9a13dcca70185 0xf5413d8137163a)) (q (w 0xe944ff427b8036 0x1ab2275c4eb0c9e 0xf5400d827b18c6 0x9ee00287a68037) (w 0x6e061865d0035 0x192c5868a050a51 0xf5600d80c31ac2 0x361c1488c3b0941)))) (q (q (q (w 0x13b650982430152 0x13b2278c2ff1835 0x112c37a84ef0216 0x42e00d8d6107aa) (w 0x13ac61480ed1425 0xf546b0810b0602 0x30c32e80c30036 0x30e71d814c8037)) (q (w 0xa5414b8229149d 0x48a085c19b135a 0x140934123800a 0x5360028466824f) (w 0x14521eac0050a31 0x14092444b800a 0x4a60028128824b 0x12b2233c005095d))) (q (q (w 0x1425544ad800a 0x12be00285168957 0x11aa275c0050a25 0x14236446b800a) (w 0x11a6002846888db 0xf7a258c0050961 0x141f043df800a 0xf8e00283e287c3)) (q (w 0x286a276c00512a9 0x1456944ef800a 0x145600289f68a27 0x2d4228bc00515ed) (w 0x144eb4519800a 0x193e0028b2c8b77 0x2d0232ac0051265 0x145d7465b800a))))))) (q (q (q (q (q (q (w 0x1bd60028ba08ddf 0x2cda37bc0051699 0x145cf4717800a 0x1e960028bea8e9f) (w 0x2fc23d3c00519d9 0x1460a4823800a 0x254e0028bd29267 0x2a4a4aac00512c9)) (q (w 0x141db495b800a 0x127e002849e876f 0x30422b5c0050ad5 0x145ac4965800a) (w 0x155600285549307 0x2fba27fc00509fd 0x1409c49ab800a 0x26de0028b3a8273))) (q (q (w 0x33fa3d0c0050f41 0x1446649b9800a 0x160e0028582919b 0x24f23c6c0050f19) (w 0x14580493d800a 0x18e6002863893af 0x8924fbc0051a91 0x146ad4225800a)) (q (w 0x28160028d8c93ff 0x354a367c0050d9d 0x142304a13800a 0x286e0028d9c88c3) (w 0x37c2510c0051be5 0x145eb4a4f800a 0x2b4e0028dd29527 0x321257bc005165d)))) (q (q (q (w 0x144da4b01800a 0x2c760028de0936b 0x13ca4a5c0051295 0x1466a44f3800a) (w 0x160028962965b 0x35ba4b1c7310ca9 0x1c8c2354b2f9c52 0x33d4355881a966f)) (q (w 0x2cee1038d6e8d57 0x11b25a0c9e108d9 0x24fc67c4b4d8692 0x10c0934b518246) (w 0x174c0f58bb896b3 0x2dac1f04b9f8baa 0x2e86330891496d7 0x121e24384890de1))) (q (q (w 0x121a244c34107c1 0x353c6b74ba78046 0xc7c18e82970416 0x12bc1dc85d2975f) (w 0x2f061fe873b0eda 0x12ba5e9c0ab1755 0x2a5a5ebc3f3098e 0x3540924beb8986)) (q (w 0x10f40388a5097df 0x2fc650384ae94a3 0x3046076815d025d 0x48a5dcc1ad1771) (w 0x19e04280b700ce 0x1fbc0ac8b090f95 0x1f2e0a3883102ae 0x4623f7c6770ca9))))) (q (q (q (q (w 0xf1c2cc4c1580a2 0x306e4f6864e878f 0x186a18dcd3f0635 0x2a2a30dc6570cba) (w 0x281c1f04c3b83aa 0x2b32503c3f707aa 0x119a1bcc37906ea 0x6cc2804acd9396)) (q (w 0x11a2642c25314c2 0xb4c1d34ca793c6 0x2fae16f8bea99ab 0x17cc2f6824f0815) (w 0x66c2af440b860e 0x33ce20e827a99db 0x244267cc41d0961 0xefc1d24cff8a3e))) (q (q (w 0x1c444c48124874b 0xac415781828e23 0x352611988969a1f 0x35ba6a8c2091add) (w 0x78c1634d538442 0x26346b74d5b83d6 0x1c4638883de9ac3 0x12b25e8cd3f17a1)) (q (w 0x273c1634d83883a 0x362e20e846c9b0f 0x293e5278b511119 0x30aa4c3c98707dd) (w 0x1df42dd4b518436 0x367626184ae9b1b 0x42249dc13f1275 0x28d432d4d9f83aa)))) (q (q (q (w 0x36c610a85d29b57 0x35c24ebc4d113ad 0x25438b4d7183a2 0x17c62f8864e9ba7) (w 0x13342588395191d 0x2b5c1a18a0b099e 0xd0e1c786ff0c9e 0xe5629b853112c9)) (q (w 0x13360b681710b15 0x1bfc1ca83250685 0x193c3b084cd083a 0xf6c2364343871e) (w 0x3332094c4b10252 0x34c21cac98d0482 0x367c6b744cf96b6 0x323e00b806296b7))) (q (q (w 0x26ea55bcab70cb5 0x112a00cc019013e 0xe3c33349bb8992 0x33363b1865a8ccf) (w 0x2cf62d08d3f1679 0xfac1f6839d06a1 0x10142574351930a 0x37c61fb83d49bc3)) (q (w 0x37ba6f9c19d0411 0x9d42b44def842a 0x37f638786548ad3 0xb5a55bc38f156d) (w 0x13244d541d983b2 0x387e1c784b09c2b 0x21d4438887d083a 0x38f660d86469c77)))))) (q (q (q (q (q (w 0xb1c01381c714a5 0x273432a8677024a 0x1bc2726c3070c9e 0x1ce272bc4810906) (w 0x12141ea47399bfa 0x396e26d89aa9cb3 0xd2459bcb370ca9 0x397e18389549cbb)) (q (w 0x6a40f2825714a5 0x2e41908067016e 0x2e61738e3c80cf 0x27c20d4cae30299) (w 0x1e2212bc3ff0806 0xdd61f583ed06ea 0x46c686813b0e89 0x310c0fa8dc494a7))) (q (q (w 0x38a2621c2650406 0x23d44c5823d0332 0xc7271ec199052a 0xaac6e2406780ce) (w 0xb5a6e2c917054e 0xa1c6e281cf1886 0x6cc143ce3d0512 0x11a457b8df48513)) (q (w 0x27c3f68df908c2 0x51c38b84ed004a 0x22b422e865d1232 0x38f404182b71092) (w 0x245432a8723122e 0x38f405588d30512 0xa1c65a882f1a1a 0xa26686864e850f)))) (q (q (q (w 0x1952230c13b09dd 0x37160a68c438e46 0x2092666cccd0b15 0x37d6361846b1192) (w 0x225a71ec13b1025 0x1992730c8e301ca 0x8cc37b4e638052 0x273e4e78d6c9ccb)) (q (w 0xc9c19585851155 0x11b421d84269adb 0x111c3054e6788d6 0x1e5417380b90c86) (w 0x34840924e699a7e 0x262414c829b05c6 0x34866988bd1127a 0x34a416282e10cd5))) (q (q (w 0x16046b14e6b8242 0x159c73587170a32 0x1146b1cd310cf2 0xc8469082e30536) (w 0x348669f86db063e 0x69c13e82b90639 0x1adc0e642b98346 0x2ec61de8bb0839b)) (q (w 0x252a244c48908f5 0xf52735c3070112 0xe8c4964e6d93d6 0x186c22686569cdf) (w 0x39c618084e7190e 0x31406483811551 0xe0649581228193 0x2cea495c0591829))))) (q (q (q (q (w 0x14f432b4aa98416 0x2d045084b3b8a7e 0x86c0c14b41812a 0x8f44398203182b) (w 0x39ce1fb878c90e7 0x22fc45e8d471169 0x20d273ac8b71186 0x20b4410882f1686)) (q (w 0x39e624287ae9cef 0x277c2898b4b08d1 0x2a7c59f4b4b8b76 0xfc46e18b4b1baa) (w 0x335432d8a57146a 0x315c143820b05a6 0x198462e865d005e 0x90c6868d6f131a))) (q (q (w 0x27c052828b0106 0x16846ea4b3f8156 0x2e4c4aa85d31b6e 0x196c51a8dc307ee) (w 0x39d46868655137e 0x82c2af85bb0efa 0x28f462e82870a5a 0x395a66acd0d131a)) (q (w 0x33546b74e7b8cde 0xa2c11486610cba 0x2cfc00680ab013e 0xa2e0528d0d0486) (w 0xf259fc3491b15 0xa1c4324cd58786 0x74e0e985989b17 0x23821e3c3bd078d)))) (q (q (q (w 0x248c3eb40d981b2 0x39f62d28c0e9247 0xc7a73fc4cb1355 0x33741444e819b02) (w 0x20c6418882b144e 0x165a1f4c3c907d1 0xfdc5934cdd83aa 0x1fbc1874e839bf2)) (q (w 0x3a162648224861f 0x3a1e0d88a4b0305 0x15e2744c19b1891 0xe1c60b4e8b9926) (w 0x3c61883ef1246 0x90c55d81b3079e 0x102a746c133026e 0x218c28f854b0356))) (q (q (w 0x1d4191859f1b1e 0x2e1450e81dd0c8e 0x6143eb8869054e 0xa5414b8c310362) (w 0xc1c42988370522 0x21ac268885d10a2 0x191a03ac41d0ff2 0x218c2cb859f143a)) (q (w 0x8a416985f30a3e 0x1d543be879500ea 0x1cb44e486e30d2a 0x107425687330e5e) (w 0x21ac2688e2b10b2 0x21844338133026e 0x3b43fc8e8d0a56 0x344079885b014a)))))))) (q (q (q (q (q (q (q (w 0xa14183885310a2 0xdf40df805480eb 0x67c2ae80111862 0x4cc51c835f1c0a) (w 0xa1442880a500ea 0x4d4052885080ab 0xa1442b8b1700aa 0x4c14240558612)) (q (w 0x2a8c09a40758612 0x1d4052828483bb 0x6dc12e818286fb 0x6641038c49052a) (w 0xc1c205c891196a 0x30c41698cb890a7 0x3b40b481990412 0xdf409a813310a6))) (q (q (w 0xdf602a828500ea 0x2a440ed83a301f1 0xfac09a81990412 0x4cc0ae821900b2) (w 0xa141be8c5d014a 0x22220edc07500aa 0x15403a83071546 0x294142813503b6)) (q (w 0x343202ac28500ea 0x15602a80758236 0x76e1f783bd07d9 0x35ba1bec9cf0a2d) (w 0x3c1f643bd80aa 0x38fc2f48d5e90a7 0x1c5c4c087a08bd3 0x2176145829290af)))) (q (q (q (w 0x23124c0c0691add 0x177451c49cf8cc2 0x17760cf835f0aba 0x2c5e007800d1575) (w 0x358465cc1991add 0x177469d85291b1f 0x15432f8661139e 0x2b74317857c8bbb)) (q (w 0x30a24cdc99b0aba 0x17fc68184b70c9a 0x90c1d48529159e 0x33ac33149cf8366) (w 0xb7407b830105fa 0x29bc5d685931322 0x76c1f7899b139e 0x2c05580a507da))) (q (q (w 0x266e58b81b30486 0x266c1218cb90529 0x2ad471481d89337 0x340c31286170c9a) (w 0x23120ecc2430bfe 0x764294855d0c5e 0x2aec04f8d611176 0x32e40d98b1700aa)) (q (w 0x7662ee80551336 0x25b22eec7550cb5 0x7bc74386179986 0x9940d88243157a) (w 0x90c14882951852 0x1ec424283b683df 0x2d1a132c7af0f9e 0xb44102462589c6))))) (q (q (q (q (w 0x17040be8b0285a3 0xe741f745c1981a 0x217414747af86ba 0xcd42148b8690bb) (w 0x64c155885c92db 0x273e65c80109337 0x18402f801702c5 0x7ce29e81f280c3)) (q (w 0x1b6a30bc6170305 0xc045e14b03994e 0x17f630785fc968f 0x152307c30717dd) (w 0xc2449d457b8af6 0x16c619985b09277 0x25b23a2c3070e89 0x282402a496d867a))) (q (q (w 0x4b609689289413 0x252a494ccb100a9 0x514363494b860e 0x1a960b686a48d8f) (w 0x2e2185c30b08c1 0x17042de40b9860e 0x896183822488c3 0x37d22dec32914a1)) (q (w 0xca420c45c188ba 0x42e183810a8833 0x16c2528c1511659 0x13240834337866e) (w 0x16c6333868c820f 0x2eda333c6c5005d 0x10c5a0468d892a 0x26409a4b2d8692)))) (q (q (q (w 0x29060778a409683 0x330a5c3c08308d1 0x206217dc2ff05f6 0xd7c4d08c730376) (w 0x2d3604a8b4c9033 0x62417780250475 0x1b2418e8a110d8a 0x3402177c6e31312)) (q (w 0x261451f4bc393fe 0x24b42ba83ea97df 0xbae1758a688aeb 0x380a534ce411069) (w 0x30a64aa8dd51cb6 0x1f8a653c4851505 0x12bc2428dd50992 0x12b2658c45d07aa))) (q (q (w 0x170c3cb4d03882a 0x1f8c04488748f2f 0x1a140dd8a589a77 0x29666b98d6e8d0b) (w 0x209440e80bd1069 0x22dc0728888817b 0x39470f4df59042 0x1a860d786a09c3f)) (q (w 0x38ae3568c891355 0x386a579caf311d1 0x1ab44128c8912c6 0x5141fc89aa8d5b) (w 0x8ee126823a828b 0x45609b81151c11 0x2e0270dcb1d122d 0x8543d94e3f8532)))))) (q (q (q (q (q (w 0x2f605e8e41905e 0x2f6a743c2151279 0x27f60c689fd036e 0x2272746c4c9118d) (w 0x286650c87fd05ee 0x3052746ce8d116d 0xd240a64c15843e 0x3a460ae8b789d1f)) (q (w 0x5d45c082a10641 0xa8669686eb0de2 0x17542e883f71bb5 0x12f453284c08dd7) (w 0x16540f9859c94cb 0x17cc11489e683e7 0x3a4e2f2851d0a56 0x10c274ac00f1319))) (q (q (w 0x2ec0984e97946e 0x371c46040bb826a 0x21ec04a882a9b8f 0x3a6e1fb88969d33) (w 0x24941d883270f49 0x3a7e04a85169d3b 0x278623489e1149d 0x27ae6f889eb1d1d)) (q (w 0x34f2527c15b1641 0x3a8622583d507ea 0x191c01881e90cd5 0x3a8e18f831d034e) (w 0xb0c01581df0d49 0xdac0f34ea5858a 0x86410e8c3283cf 0x5e463bcc771d4f)))) (q (q (q (w 0x306e60d8a969d53 0x3a9c16b839519c1 0xadc4b38a7b0442 0xc54310878c872b) (w 0x314041827f0632 0x16ec00b89ed0ce6 0x8f412e881b0c9e 0x1ec14281370452)) (q (w 0x289c1dd882a8c43 0x2adc3b088210b0e 0x20b4142852d0c9e 0x1474506866292cf) (w 0xa1432787610b0e 0xe5441a879b105a 0x259c7048ea91b52 0xb640e280f1104a))) (q (q (w 0x20bc3cd862105ae 0x36a41ca882d106a 0x18866e18e091d52 0x81c20881990d59) (w 0x88406880f1191e 0xe403480c88d5b 0x1ab40878a4b0226 0x4dc03d86210442)) (q (w 0x36a41ca8dc31052 0x3442064cea91c12 0x73c01b81fd16a2 0x4dc0648ea71866) (w 0x38247548da9072a 0x7f604185188193 0x2a32064c3850191 0x33746b743958daa))))) (q (q (q (q (w 0x22c465289108c43 0x14cc2b28563109a 0x3432356c5d50ba6 0x99c063496784a6) (w 0xb944004267819a 0x21c44bf87b6994b 0x1c5c32a80950cee 0x33866ca887492ff)) (q (w 0x4ee417813b101d 0x36c2688c0951105 0x351c48243fb87f6 0x234c48a88e3121a) (w 0xef61e983bc9b2b 0x23121a5c34b0a91 0x79c2254da99c36 0x1cec4de831d095e))) (q (q (w 0x1a6449b86910db6 0x3612348c2e5060e 0x386e25789570906 0x1f3254eca9d0035) (w 0x5743e64ea782b2 0x6942a54ea99026 0x123c23b4eab835a 0x322c6f5448f8856)) (q (w 0x2e3a645c52706aa 0x1f425c7c7f114b6 0x147c4494deb82a2 0x1cfc43e4ead912a) (w 0x10c514869c8e7f 0x28f234ecb5907f2 0x3abe1048a29801e 0xde65878379067d)))) (q (q (q (w 0x11b2587c70f07c5 0xab46a04eb19886 0x156431681009a83 0x15663418d6e8203) (w 0x3ace09b8b791b85 0x10b407a8be312e5 0x12c24b9c3351946 0x3ade20e8eb581ca)) (q (w 0x15475cce271add 0x30c5e84ebb87a6 0xa5c7148a4b01e2 0x2442061c2070416) (w 0xa3275ec90913ee 0x29941f782d3001a 0x66410483d303b2 0x71402a8ebc9d7f))) (q (q (w 0x263c296871d0412 0x66442e83d303b2 0x217475f83871236 0x66458980550186) (w 0x3afa061c3d303b2 0x50c1c38bd1052e 0x23b4478882913ee 0x2c4c02a87c311f2)) (q (w 0x81c1058209038a 0x263c296871d0332 0x35bc06183d303b2 0x1672061c3d300aa) (w 0x14ac007800d1522 0xe8c5958a6f14ca 0x2cba548c3d303b2 0x3414a8293047a))))))) (q (q (q (q (q (q (w 0xf4c02a83ef001e 0x6f411e82b4965f 0x4414a8293002e 0x3acc4b88954837b) (w 0x6f275ec3d300aa 0xbc75e809f1972 0x19741e9805507e2 0x27c00b89ce837b)) (q (w 0xf9459749cf93b6 0x197462c41bd837a 0x2cbe0c0817b02fe 0x130c60341bd837a) (w 0x147c0a389ab15d6 0x23c441488f51202 0x1d8c19e88f911da 0xab46b448298cb6))) (q (q (w 0x30a404f80170196 0x26ac25c8cd1089e 0x19544df83d508fe 0x32c22c863491db) (w 0x116604f8017055a 0x37e46ea8e3118f5 0x15e401784591c02 0x1d8c4e7847f1336)) (q (w 0x19544df83d50cb6 0x242422c87e88af3 0x242c5be84850ac2 0x15e448188cf120a) (w 0x11fc476838707ca 0x19544df840f07aa 0x20a44c28d3f0eda 0x14b438e83f10822)))) (q (q (q (w 0xf4c02a81d91626 0x1f422480c687cb 0x382404f8017190e 0x26141f281371d66) (w 0x14b438e8b131052 0x7641f8841100aa 0x38244d543e587a6 0x20a41f284c317c6)) (q (w 0xfc4208840f037a 0x14b438e8b1300aa 0x6f61e981d91522 0x1d8c1118aeb105d) (w 0x18c32d823d070e 0x289c41a874914ca 0x3c400b80c9105a 0x38246e181471c1e))) (q (q (w 0x2c4c02a81371c42 0x764548852d0e3a 0xf9606181bd07a6 0x6f41f6829716ad) (w 0x31746b7440f8186 0x1541f28bd10416 0x35421f2c3d3081e 0x82c030803d03e2)) (q (w 0x103c5898e0917a2 0x1541f28625037a 0x39c201ec3d303b2 0xf45a38077181a) (w 0x7641f286251522 0xf4c02a855907a6 0xf606181bd10a6 0x186199837b19ad))))) (q (q (q (q (w 0x236c47b8cc11195 0x2012061c5370a62 0x6f667c88e909de 0x76c1f78d8f0751) (w 0xf4c01e805516ae 0x28f411e86e683e3 0x8f60cc898f1c52 0xf9609b8b791931)) (q (w 0x198447e823d1add 0x89a207c3d300aa 0x8f410381cf02f6 0x103c6b781990412) (w 0xf41e9805503e2 0xa540df8cc483e3 0x2ad40dfc53b0526 0x332c419423d8526))) (q (q (w 0x235c48d88e70fe2 0x1fc409f8832881f 0x186030857c88b3 0x2f4414b8cb5081d) (w 0x81c1058eb313b6 0xef40cc86550e46 0x381c1e98055007a 0x1a0c03087ab0a52)) (q (w 0x7c44c6803d1af2 0xa32030c3bd0332 0xa360f68cc5054a 0x27c146818118b1) (w 0x35e41038d7300c2 0x7c41de81990412 0x7c64c58d6e80c3 0xf4c02a809f055a)))) (q (q (q (w 0xa5c5e8428d80c2 0x21741058eb3081f 0xa341de8199040e 0x1861e9805500c2) (w 0x2da44f98be91b99 0xcec24286610cba 0x60c6788c271986 0x18428d8c49005e)) (q (w 0x3acc0cc82070416 0x108c50c8514851b 0x14547438df88a2b 0x99601782651432) (w 0x115c3ac83e90075 0x29bc18180fb04ca 0x32d45ab865d02ce 0xa340db821f1af2))) (q (q (w 0x146c62483d300aa 0x664103820b00c2 0x14408742659d66 0x81c1138a5700b2) (w 0x984149825f02f2 0x19840cc82a7051e 0x2d5c53780fb1892 0xa9c65a81990a36)) (q (w 0x1f4a028c06104ca 0x380c242888b06fa 0x15402885151baa 0x81c105802f07a6) (w 0xa4c0418cb51d66 0x2d5c537828f0452 0x18428d8265054e 0x6646a0865d0332)))))) (q (q (q (q (q (w 0x2dd449c893e80a3 0x4402b83ec821f 0x2f4c055835d1466 0x19840cc820700a2) (w 0x2ec45bb4051877a 0x5c1ae8ac7130a 0x1b4c09b8b791c42 0xa946cb425f813e)) (q (w 0x31c228892a84cb 0x7d402e898500fa 0x126a01bc073006e 0xaa4008807d06a6) (w 0xdc0c181930032 0x2de47048e2104ca 0x4dc1f2801704be 0xef200cc09f00a2))) (q (q (w 0x2ac559403798ba 0x6600c8eb280e7 0x28646b7820b1855 0x1fe20c9c31d0642) (w 0x97e6868b97196a 0x2e2132c85d1972 0xa364a989ab0b96 0x3d20f8c25f03e1)) (q (w 0x7c613281f1014a 0x38240ab8cb31bd5 0x82c4a942a5826e 0xa946b782a998ba) (w 0x205413287fd03e2 0x20520f8c25f0cba 0x159a132c65d12a6 0x714367895b01c2)))) (q (q (q (w 0x84c1078d6f040a 0x1ffc40382650416 0x1fec12f8661101e 0x197440a82e703e2) (w 0xc0e06886ce854b 0x8140e28069026a 0xb9c12f820b1ade 0xa943fa865d102a)) (q (w 0x2c246f5426584ca 0x38240ab8da1054b 0x96a132c26506fb 0x2f821f2cbf5133a) (w 0xd842178921154e 0x2a9c5f08b5287d3 0x17ec3a4445186c2 0x18b408089a1129a))) (q (q (w 0x35ec40044578cc2 0x15844068a3d0b42 0x115c11c855d187a 0x19844078e0901ee) (w 0xfa42118361102a 0x331a1f4c4510cba 0x133c269840105e2 0x55c28989550aaa)) (q (w 0x11fc24a87d1053a 0x203c3ff87f7100e 0x97c32e88150cc2 0x2002228c1f10ff6) (w 0x203c1f883f7147e 0x2f44105898088af 0x382405087d1053a 0x1fec12f8be508f6))))) (q (q (q (w 0x9bc511449b83e2 0x9be227808102f2 0x1f4414e815717a1 0x24554826f0196) (w 0x126c007800d06ae 0x11440f887fb04be 0x3584296426f8cc2 0x1ad411c83e90abe)) (q (w 0x97c228826f06c2 0x1ff2137c2650ffa 0x20021f4c19d131a 0x203c1f883f71472) (w 0x158424f89ae88a3 0x11341c3863515b2 0x38240ab82a4889b 0x2aa43c6880c854b))) (q (q (w 0x11446b7819d07d2 0x197440a8661101e 0x3ac21f4c26504be 0x97c58487f5012a) (w 0xd2451787d1082a 0x1fec330880f07ee 0x1146137880303e2 0x341c16b85fb086d)) (q (w 0x96c53d81d501e6 0xb7c6b787f5101a 0x8547438b2d0f1a 0xfdc2288da10f62) (w 0x1fec12f865d102a 0x10540f882650ffa 0x1984407826f1006 0x8a3)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134346),(2,3394610785512663367712),(9,12215115830),(12,13893034017),(13,1094496220117393614),(17,15089733922307694649371),(23,1753174),(24,114859759342597480827494432),(25,14942272563556993196059),(26,1441184319908610073),(27,13893034160),(30,986405980031377591),(38,133055538471123),(39,102816485294234),(40,16711803063),(42,639039),(48,117661637238967),(50,13960339531),(51,239478555724302879372056975248413221087493977796689930),(52,11812593815),(57,118211594543287),(58,516127),(59,1139531114798727325),(60,136901412388918),(81,1121514516997619865),(90,34759975017706602023329818),(92,68726725247035),(93,119307683184793),(94,5111761497232397998807280209100830),(97,1666464917665529957),(100,6899870500373311791134),(103,534846318737317434148089176200),(108,916146359274931756155043266610),(115,163425615864568328805763137546),(117,222849156487367541195838472202),(128,1080990919330308294),(131,69820078277728850099691580),(132,11806704430571552440352),(133,571983612963129055019895357466),(134,968376734893449369),(135,37782289436121743336136726),(138,8117414156033902870561),(143,125359158403281),(145,10551816850933027127318),(146,10551816850933027127310),(147,10551816850933027094542),(148,471007626116393116615566973361070117437462),(149,125908511481958),(150,8929282601847367581901),(156,10551785325185745502233),(157,1080950782457413665),(162,414374600588386321),(165,129206509478033),(166,1540279456911474758),(167,133605831155925),(169,132502896590993),(170,86871620321313),(185,13578424996245335941165),(186,14905419600110310195234),(196,11437373169657520209951),(197,161635054714919),(201,96723363507391985193779232),(202,8929264587446643253417),(203,100066161770529),(212,56826525286097205461726660409856114698),(217,133603213639863),(218,9150666051479267893455),(222,470992670922397623931455498364110084767770),(223,8597025012095827361942),(229,1342104577746755594),(230,1819512526527094794),(233,1062978718233223341),(235,8670987648569691291822),(236,133603213631566),(237,13893214406),(238,842273747377578134),(243,25942769225122153660669548427196984680334556897306),(246,1026919682966642856),(247,1094477526070411414),(248,1121497474567208988),(249,1058470170803470504),(252,76171182140359338062487722),(253,138554573168781),(254,680077632351952946),(267,277328793864097631546246447120),(273,1085492866602901649),(274,3394610784961363705887),(283,11289668611578937106450),(284,118761685827751),(285,34456821090474779031592970),(286,74961997841119104256376982),(297,118209916428351),(299,14315123807346273828881),(301,1058449279075868826),(303,101165539254300),(305,1094498968963571893),(306,1121497472754475036),(307,7969808679346279465096),(311,9187446938638067400732),(317,414381199000584218),(322,10603716638),(323,1080966727188471920),(324,3408030),(325,1121499123834839191),(326,4612194975766976880672),(336,239462751230767198360411412969347189093790166393569312),(338,10470170657),(340,824254947465322528),(348,6491138614733418638985928229855264),(352,11584825526706189451290),(353,1414163272303001642),(354,1414163272303001626),(355,1414163272302936090),(356,8966176092744169758924),(357,1414162721943142426),(360,851283145722814619),(373,14020088509751536082989),(375,589388002770738416113124974973249449615389),(381,1139535512979595432),(385,85216178167850),(389,68722698215453),(390,11585118260682304167978),(391,3357586677029776121870),(392,12765628834750780792858),(395,127558852731055),(397,34088887451696),(406,119861331804371),(408,1085492868750647503),(411,14430052505),(417,309519770386672096487546535967),(421,59485062437019639940397353020015870024),(422,1468229558850879559),(424,8523422703179605336209),(428,1040418382992457758),(440,127243279833567804797796360),(441,1026941125456904346),(442,1026942225639669967),(443,9150634525731381903510),(444,8670996655769617293516),(446,1277985),(448,13023680556810107043862),(450,16979836958),(458,12802558334100885135386),(459,12175256455500821782538),(460,12175328513094859710474),(461,12175328519691929477130),(466,121510666289355),(467,8929278094399113904282),(475,562998336094076957),(477,127008761307311),(478,1695918),(480,129207784546474),(483,129206643695786),(487,968374537145278527),(490,193519952724000),(494,555396320233986056471557229193251877568522),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(498,76170997447705630625464474),(499,8966144560948835467414),(500,1121523313157570588),(509,1657386792527716369),(516,1589804757080735776),(517,6863013050369700970554),(518,1121523315976560841),(519,101708986712096),(523,34760011924706101771681818),(524,284756435391235138336973930506),(525,7017998479299053705295269300813850),(529,138553096110173),(530,12470404365078758055954),(531,12470512453668838203410),(546,32039412254177977467813903),(549,193520221224992),(550,186343653387462714119432501019679784163596988475490332),(552,75263417625757871812239388),(553,13356097706),(554,8449577147650461089816),(555,1080982118538551324),(556,136350046289953),(557,73752592536779443454320793),(560,73148867591322213893497014),(563,1558296054712582170),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(567,1026940026482221263),(579,15052993573043099418649),(580,100953275899617767240359950),(583,1094492921246458006),(585,1026940026482163865),(588,1121521666105114777),(591,4612194984016132833342),(597,1558296054712647754),(598,1558296054712647706),(599,193520221159456),(600,1558295504352788506),(607,986403780672307293),(614,199018785882147),(615,34088887451680),(623,12618090908207934595091),(628,9335146994218279608473),(629,193520221225040),(630,279240771163570190),(631,562984041503260701),(632,9335147005211651268781),(633,1585329197147217937),(635,563013731203137596),(636,871585959134056323021737222176),(637,3813882065134531181969828853543102339344777250),(638,27808245609429035710103574),(639,32438814507037),(640,73147945028910507017625755),(641,1441184869798633497),(642,8486430102296889712670),(643,67962582269071984779177599206112215050),(644,31243321878943707634555287773012210295862385197087),(649,50583440965664),(651,10551803340134145040406),(652,279253966913945622),(653,128655344132262),(656,503638508409663170661393010583121042931746),(657,896344759624742151614636867626),(658,194621209395299),(660,15705358563),(661,16242229475),(662,16242262243),(674,125358755668127),(681,75264229494205337832972438),(682,3691380761),(691,247607957310063223078939590666),(692,7302553856236453104770742550421544),(693,4243233078742872473638),(695,13893189713),(698,1067478470241149130),(701,3246942243583560917006),(702,1117024664621220008),(704,14351864159359312584731),(705,7708172341677700124820318760296474),(710,63169620981062118423085078),(712,130305953980587),(727,307042076882487431396084695084),(728,17780290650635751623875466738102665233),(729,1085496717980950733),(730,86441553801713007995387935),(731,614091710584585833374241325254),(733,3440702),(734,247616118444883924500303011850),(735,1135039063399415980),(736,846816880043695580120248672326),(737,1135039063399170220),(747,13355966618),(748,1040432130981044275),(750,2940990),(756,63145347823026137274167280543772074015),(760,522480784197009458),(762,1121523314097250473),(766,1139547611231699154),(773,1675403390463148084),(774,112443752373284640605503538),(775,10551803340134145040398),(778,1540278906819895321),(779,1094473677444317352),(780,14647165200672710262850),(781,76473487377727443290259635),(782,1135041812513849524),(783,1135043461982617789),(784,1062978719843835966),(787,35365286459720864111280180),(788,1121524412602171542),(789,34760011924706101771370518),(793,11584825526706189361181),(796,409871550515511325),(800,163425616602537183590800834570),(807,3407934),(809,1139532214310420634),(810,3506238),(812,12282183743),(813,3473470),(818,1751936541212688394),(819,10552501410720838311962),(820,1787965338231652362),(821,14315123789751604543522),(822,1823994135250616330),(823,1842008533760098314),(824,15089887040847405711394),(825,3449143),(826,34156139261155254525624352),(827,3514655),(828,3547451),(829,13577312604388730839117),(833,132502896558225),(834,1040455770481967273),(836,3449113),(837,3547417),(838,1121529912576630937),(840,5821299172063615574813113483239450),(841,3514653),(842,3547421),(843,1139545412208287850),(846,255041945144229759231042174993),(847,247605237042488134778759692312),(848,100617193595030),(849,1914089222441812010),(850,32040223802813787805122570),(851,14794739135668052885538),(852,14499591248083033849922),(853,963870386419859479),(854,61149518423077930108209971155012288556),(855,10884029392041627942946),(857,3186987),(858,127008090284191),(860,3350827),(861,112443752373284640605765714),(862,3186995),(863,12618090910408166268950),(864,138555109883997),(865,12618090910408166268998),(866,10551929453568162258970),(867,3394556728020060815377),(868,3547447),(870,3383611),(871,32989308600346),(872,11437499272096421175334),(873,118211795869846),(874,2842939),(875,12323339334091656585295),(876,136355885244595),(881,3547457),(882,3187015),(884,3219787),(885,911200040096166714914433204272),(886,100616052662425),(887,827043686533867342118183862342),(888,15052993570294320398402),(889,396364600662482975),(890,1012735900393213761054998544402),(891,32438948806682),(893,12987070839973459787793),(894,3187019),(895,225331384312137681361747558431),(898,1080983771161509969),(899,9298276039463033012434),(902,1121523315976626377),(903,3514703),(904,198094285300995596590237564942),(906,3187027),(907,279240771163602966),(909,10257078785414325788690),(911,508957341333971006),(913,3514711),(916,14429716639),(917,10738720921),(920,3514715),(922,2515266406971510306941989988876316),(924,32342566113845914806902846),(927,8634112154473641828406),(929,972886933268275348),(930,1441184320109936669),(933,1117024664621359281),(935,1504253408134668358),(937,10671595673),(938,3481959),(939,247615514129579598823826194466),(940,111611974123661),(943,3383659),(944,3416427),(945,3481963),(946,127008761372847),(948,13355924648406880313355),(949,309519165923766794971609792538),(951,127558852665510),(952,1040455773166624934),(953,76171477315281164759933111),(954,3023201),(956,3383667),(957,284758551601733291994249576486),(958,3449203),(964,1026942225639629000),(966,4612194984014522073136),(967,120410483581133),(968,133605831188693),(969,133605831123122),(971,623994324019996184319509495980),(972,279798327893830694733579763729),(973,8855491084563197567006),(975,12214255646),(976,32989308665882),(977,129207314866383),(978,454634856505781752285016908601761049657410),(979,3383355),(980,10738720795),(982,96723215973969593140379680),(983,120410953343181),(990,131955220938833),(991,1121523315976298665),(997,16241279009),(1015,2351166),(1036,1117024664487059631),(1041,846849518089030855946956030024),(1048,73148646198826344638726174),(1055,1094477526070509727),(1067,455617245100933824002987909146),(1070,1121499123901980838),(1081,596756014607177867081553363110),(1093,963872585039945786),(1124,8043744286519219970071),(1126,4612194984015730008106),(1130,4026990623),(1168,1094495120471548102),(1169,117659422359641),(1170,1504246261309063238),(1171,1504264403250921542),(1172,34155954829757058545614870),(1173,66498631664601462463430801),(1174,13893189833),(1175,136349106446385),(1176,16174759994),(1177,827016490278240978391219650574),(1178,1094503917571096746),(1179,3383583),(1181,270246216292581401),(1182,34088887386144),(1183,10551947470165694996502),(1184,10552654622728702378006),(1185,113813212446865),(1186,1022419931562893483),(1187,102816283074587),(1188,1612398074918617126),(1189,409860003831472150),(1190,1094503917638443206),(1191,1080949679992578107),(1192,127008023134391),(1193,68723436552224),(1194,48383880839200),(1195,193519952723999),(1196,8486484160886587252763),(1197,68723436568618),(1198,133602676686911),(1199,1441253589745270816),(1200,12322934004626561294410),(1201,2842686),(1202,522480785270915134),(1203,14429921343),(1204,8670987648019868377263),(1205,1080950781651853342),(1206,1139531116678127770),(1207,594245071879327059109264850984),(1208,136349643120727),(1209,601709891897298876106819453086),(1210,1040450275608510671),(1211,1094495670428688586),(1212,1026940026280878283),(1213,1026940026280861894),(1214,1288059732078305294),(1215,510086307623423279368828608538),(1217,50583440965657),(1218,1026937277300465809),(1219,113813010776223),(1220,3547423),(1221,101167352111254),(1222,129205167055014),(1223,129205167120559),(1224,1094478076094898346),(1225,108205613165563492789141574),(1226,12483739711),(1227,1139531115805270173),(1228,9187568539678377894089),(1229,136901748514985),(1231,12483674175),(1232,127558852591791),(1233,282280554095039643588122443794),(1234,118209782210714),(1235,1441220604195176496),(1236,12282306713),(1237,50582904094752),(1238,1040432681274695830),(1240,1040456872678252694),(1241,1044962122311065775),(1242,4612208486567603830816),(1243,563013732344234046),(1244,3473467),(1245,1585335794418778144),(1246,1441184870067208224),(1247,3514721),(1248,1445717608967561248),(1249,819754099772031039),(1250,3481935),(1251,118209782218911),(1252,3383643),(1253,2892123),(1254,3416379),(1256,109412398870107956041179215),(1257,1558314196654440474),(1258,3506207),(1259,1032515441575152628214060523546),(1260,1139531116141191322),(1261,136353804386393),(1262,3383607),(1263,3449175),(1264,36225235799589128582500562273663442966),(1265,3383639),(1266,26599578134329822517215302),(1267,1040432131183337622),(1268,1139536064883155144),(1269,34155954829757059821068320),(1270,3416445),(1271,963869287847886934),(1272,14315123807345938333762),(1273,1135006073687965820),(1274,16309330098),(1275,4243233078743140909098),(1276,120409073901718),(1277,1044962121573064870),(1278,8966176068551893704873),(1279,4161151015),(1280,1139547611231699122),(1281,12214730806),(1282,409869901449396250),(1283,4169360520860974448654),(1284,31133086873890826404233238),(1285,3416411),(1286,1121529913046163637),(1287,118211460325577),(1288,10551929453568162258958),(1289,12987624833858474311712),(1290,1044962120432017583),(1291,127005875364010),(1292,138550948626493),(1293,517946946456313882),(1294,138550143320125),(1295,1135035759427665981),(1296,4612208498113751253054),(1298,8633787858466026315806),(1300,128657491878055),(1301,116560246309013),(1302,1094498968359354550),(1303,391857152744415257),(1304,15089999657227509891106),(1306,3481969),(1307,131955691233424),(1308,15503851727),(1309,120410080493651),(1310,128657491878086),(1311,14430109903),(1312,986375740105891990),(1313,968361341596418201),(1314,1053962723422486682),(1315,968387730479431816),(1316,13893156945),(1317,102816753819802),(1318,1121496924475826326),(1319,120407194837145),(1320,34155844162791870029905949),(1321,1441184320109928477),(1322,3416435),(1323,13960339607),(1324,102815948218430),(1325,136349642858551),(1326,127008760971415),(1327,13892198475),(1328,101167352037535),(1329,990912328639144095),(1330,1089991520709853338),(1331,14429708442),(1332,9297870661063897899023),(1333,16174932169),(1334,1491118),(1335,129207314800838),(1336,76473524235186243397812378),(1337,1094498968963571890),(1338,8966135553749580988598),(1339,11745411115),(1340,114363102265519),(1341,129205167063215),(1342,968387731217784982),(1343,13651108582383788974135),(1344,9335079442422691348680),(1345,3246987288378746650656),(1346,1121528813870399654),(1347,100954161428869262558674958),(1348,12685009069),(1349,11745444009),(1350,11585073225236054728730),(1351,134706416500947),(1353,1585335794216992797),(1354,11585325462549315379253),(1355,14020088508102268911676),(1356,11208482970),(1357,972895730905194646),(1358,8966113033551817031834),(1359,13577366650333239574576),(1360,3449191),(1361,842273747377545366),(1362,968389380955103382),(1363,14430126247),(1364,11140579377),(1365,118761685573782),(1366,118211594494102),(1367,120410617782426),(1368,1080963428250878096),(1369,118211594543254),(1371,3984978655114472964138),(1372,106394622792062421254275089),(1373,1094477526070509718),(1374,1094477526070542490),(1375,11745443879),(1376,1585335794150318160),(1377,12322888959833724805134),(1378,1094495120471548054),(1379,1026938926232289433),(1380,15503843530),(1381,1094498968963555482),(1382,1589821252104175642),(1383,1094498968359362743),(1384,133056142303399),(1385,106394770402113085169074208),(1386,16617114724944771795730637837180223498),(1387,3948017612972844769342),(1388,562999986703908926),(1389,562999987106463776),(1390,127007620407462),(1391,8634067138824709456076),(1392,11806479191216153165853),(1393,247615514129579597174357114890),(1394,986391685037965471),(1395,26599319789814406535397398),(1396,7505387856700126030729720984199195),(1397,13356005721448725102666),(1398,3394610785512663023642),(1399,2435231450700189941770),(1400,12765628834200219279389),(1401,9298212975317508284491),(1402,127005942538390),(1403,562998336093945885),(1404,68916704768358342830153928),(1405,1040449725517127830),(1406,127005875388566),(1407,1526756559844163594),(1408,188030850195478),(1409,1445703864736694294),(1410,1139539913509298381),(1411,87421443293329),(1412,10671562897),(1413,13577312602188029493265),(1414,1099011914909311159),(1415,1932087675817869326),(1416,12282224794),(1417,120409074098335),(1418,145657470096019569166547312004427082432546),(1419,133604018970807),(1420,114852565058359491125714973),(1421,1657386792527913033),(1422,508955141706596384),(1423,102815008792721),(1424,120407261962397),(1425,120407194837137),(1426,1657386792527921231),(1427,963883580156223566),(1428,12175256455500821782571),(1429,129208120205519),(1431,2072805),(1432,12214329398),(1433,16980033590),(1434,12617969311018801094687),(1435,396364600662540310),(1436,9298140883638609731611),(1437,139103590645948),(1438,4612208498113751007292),(1439,103367400792108542871592982),(1440,10671571097),(1441,13577366650333239771215),(1442,1121511219872202896),(1443,1139531114798792861),(1444,87421510402081),(1445,66194370617440249982484502),(1446,103366957998188231465033759),(1447,7600896314770914394139),(1448,132503701938349),(1449,14497276114),(1450,136904701657257),(1451,13356171447),(1452,86441110967250403264217105),(1453,11806974655895043506208),(1454,13208337187768711716937),(1455,1040455771153162409),(1456,1121523315976364201),(1457,1121529913046130869),(1458,114852565067372739238002739),(1459,9298240006267967611082),(1460,76171182131347190535807180),(1461,100953275899579284265820174),(1462,1504264403250921486),(1463,31737512876698645807292456),(1464,10671538203),(1465,990912328102273183),(1466,1441220604195176480),(1468,12282232991),(1469,2535581007851665260734022372622370),(1470,13577366650333239771216),(1471,252563344724350999822212415498),(1472,15089945614031377539106),(1473,118761684885527),(1474,98967724851368),(1475,1540314091594899538),(1476,7342856270845887489854323978526750),(1477,1139536064882999453),(1478,13893181585),(1479,11807033183448745869367),(1480,14020088509751939129436),(1481,1585329197416046624),(1482,1085494518957662409),(1483,100066027626524),(1484,1094504467595583690),(1485,63140865383266934065693321275441217602),(1486,75263602025646816876478609),(1487,61146779970955291979548794257175543842),(1488,136905438937200),(1489,8855274911783164182555),(1490,8043618171438351753274),(1491,2028461336664185648710412946071577),(1492,1121530463204868153),(1493,118761685901462),(1494,1094498968896454834),(1495,11806956639297510801440),(1497,127008090284182),(1498,1630361895557636173),(1499,133605361385687),(1500,31738066224965565326655522),(1501,1121523865060548665),(1502,1121529913046376658),(1503,127008761258150),(1504,1855545174051389472),(1505,93694961032856553415647263),(1506,119857237147681),(1507,118211594469399),(1508,1089973926376063130),(1509,562165413741641321675455296180960576946210),(1510,93698355346359405259448351),(1511,1139544311555645621),(1512,34088618950688),(1513,118761685901495),(1514,1121529911972421813),(1515,1585317101915709472),(1516,6973711533054328791094),(1517,1094477526137757862),(1518,1121521666105204940),(1519,8412701696994047139994),(1521,1026942225773822109),(1523,16644292641),(1525,14020520895449146466411),(1526,14429708321),(1527,1026938926769234065),(1528,184174372323360),(1529,76473708738656327737770163),(1531,136901412487222),(1532,1089973376687325334),(1533,11812593707),(1534,87421711761553),(1535,129207314809039),(1536,1121523865061097589),(1537,1089998115900416159),(1538,127008023118031),(1540,1441220604195110944),(1541,12987624852554332733472),(1542,1080994218401956011),(1543,30225285546889652440727562),(1544,842260552030011537),(1545,23576488605835282576695306),(1546,1085492866602901679),(1547,27506309356490795795062810),(1548,128657693171867),(1549,4612194984015327379516),(1550,1089973376687399062),(1551,109411734719749163661615131),(1552,12482723873),(1553,96768768688167),(1554,282280554205729115229634494482),(1555,837768498281513018),(1556,76170222544830295817306144),(1558,125358755668118),(1559,1121529913046393045),(1560,12416393279),(1561,810742502202261534),(1562,73450656103665879947215002),(1563,100617260753049),(1564,132502896615590),(1565,129205167055017),(1566,1094503917571063974),(1567,1094503917638443174),(1568,8375664084311025746090),(1569,2809918),(1570,127008760971335),(1571,121510666354899),(1572,102266326851750),(1573,1139539913509134509),(1574,1139539913509036205),(1575,102816082665626),(1576,102266997907519),(1577,131955220422673),(1578,138548934844507),(1579,12282355882),(1580,136351522848936),(1581,12322906976431257542726),(1582,12282364079),(1583,101716638163113),(1584,100617260753046),(1585,118210050646173),(1586,101717107916969),(1587,12215115839),(1588,11208491167),(1589,119858981978175),(1590,138550679928895),(1591,131951865233441),(1592,1491007),(1593,15503589551),(1594,11812593833),(1595,6899893027718170812446),(1596,96218677321873),(1598,120410617364555),(1599,120410617364573),(1600,1053944579802652841),(1601,50583440908313),(1602,7932942225441410998335),(1603,990912328639144093),(1604,1135026963468754974),(1605,1094503917571203273),(1606,37782289530698984778358806),(1607,936845490254979217),(1608,1058472916629209118),(1609,15637799081),(1610,128657491878089),(1611,1135022565288525917),(1612,10604380193),(1613,1080977172481056822),(1614,119311374590104),(1615,118209782366383),(1616,13208386729564038815782),(1617,1058471271456170138),(1618,927827290380279867),(1619,26297088411495035268497433),(1620,11812593703),(1621,9298194954321929101383),(1622,37783101309053563033845792),(1623,74962256293718160435437736),(1624,106394770266968804477763616),(1626,101167352111263),(1627,9298240006267967209642),(1629,13355924648408021327914),(1630,31133086873890274567962641),(1631,1819518574713471015),(1633,124806650757288),(1634,8412557571359201657000),(1635,2292159898610926742703633380810786),(1636,7859263338288086687922),(1638,481939041164967978),(1639,1099011914909573335),(1640,990912328102273181),(1641,8412557571909225906343),(1642,111611974221965),(1644,1040432681274720431),(1645,69823878640316744065187990),(1646,1062978719843836079),(1647,8412710711340798935190),(1648,8043618185727237677083),(1649,1135020366264647741),(1650,968374536943951935),(1651,8523364137141049614495),(1652,11437499272096421175318),(1653,1121521114201645228),(1654,1040455772025577647),(1655,1139513522210095258),(1657,4243165518152533000218),(1658,963870386016215063),(1659,118761685925911),(1660,12765664862997775466522),(1661,1035926881885814886),(1662,1121523315976364207),(1663,1117021358166696035),(1664,11437373169657520111647),(1665,1558361475721682970),(1666,1441182120080048145),(1668,94911671576630870917136428),(1669,120409073909919),(1670,1294399),(1671,1121521663957368985),(1672,1116992768984735767),(1673,1558295504352665629),(1674,11843327642267988451354),(1675,824254949747793983),(1676,14942425704639981224002),(1677,13577366650333239771184),(1678,1135036313881764015),(1679,75264303263144142135746731),(1680,16616952421096962606098828193041743903),(1681,9150666051479267631279),(1682,1630397080600928330),(1683,289712427748052568062283882530),(1684,117570471175457090184601610),(1685,108211921663782136115421222),(1686,247614909629780805311978291224),(1687,64685353719232801715667103),(1688,3539006),(1689,129206173704365),(1690,52174511276858908223245567086349860904),(1691,9298240006267967209515),(1692,127005875363883),(1693,8043600154838469697559),(1694,15053106169082238533698),(1695,3383358),(1697,777516413888008654013172457516),(1698,9150666051479267565734),(1699,111829881547431942942285874),(1700,8855274888140710928435),(1701,123323641973908741550309414),(1702,1080977170870444062),(1703,1040432681274704047),(1704,11409866814),(1705,132503030603838),(1706,9298001285247925452954),(1707,11745411121),(1708,9298140877040802046033),(1709,1414190210337841178),(1710,1099011915513651410),(1711,1711436585662898236),(1712,129205166981182),(1713,1115127104774112050517557689388554705292091402),(1714,123617277192007762168963106),(1715,14955417426364607916704153666395979791),(1716,138555109376093),(1717,1414224295265525786),(1718,199027308986435),(1719,1425470),(1720,129204361732241),(1721,102816082665617),(1722,136351656902713),(1723,1288061931101593622),(1724,100617059377297),(1726,12765709907790410670106),(1727,1135026962529230864),(1728,1135039057962598461),(1729,12765664863547799822362),(1730,15052993575241854238749),(1731,1292566082363932698),(1732,132506654728337),(1733,131953946189936),(1734,3039294),(1736,309515236398254127625273671714),(1737,76169041660440417046806560),(1738,7505090788874315469965556129333298),(1740,65288783476248604570755222),(1741,289712427452832603640900894772),(1742,193528878202912),(1743,96722736381154319212675104),(1744,10470162465),(1745,136354072338461),(1746,13208332681419566997542),(1747,2028404384168011874736454016057359),(1748,9150666037726110269472),(1749,3022910),(1750,123616354661145993307029538),(1751,75263491412736369298186390),(1752,1657386792527724561),(1753,111829881506892948957519927),(1754,1139547059999432732),(1755,1135035763588415581),(1756,708177872841491411418101317646),(1757,828762947891486873),(1758,128655344132135),(1759,65893172346838456392400928),(1760,131951596797985),(1761,10604445729),(1762,396364601467912254),(1763,8855473096552094556231),(1764,1116994968276426779),(1765,1117012566837813275),(1767,1135020366264770638),(1768,1135039057962598493),(1769,3210012722241076453402),(1770,1135024764043100249),(1771,1523886),(1772,1035911484024758359),(1773,9298240005716868702286),(1774,940910601039015841510602686524),(1775,9298276039463033053394),(1776,1585329197415661585),(1777,9298140900131283918875),(1778,102264782405665),(1779,1117012018358452376),(1780,626466576730762747728709083290),(1781,85772107784216),(1782,1040450275608486038),(1783,1657393389933256721),(1784,1585329197147611168),(1785,15503581354),(1786,8043708259925788049435),(1787,810742502202245148),(1788,1080981568514555993),(1789,1080949682140225564),(1790,2744382),(1791,131954684067921),(1792,1053959970750283865),(1794,127005942538399),(1795,8966135553199758074039),(1796,10604478497),(1797,113260301500449),(1798,1139531116342124698),(1799,126454441230369),(1800,824246153520562329),(1801,203417369329699),(1802,562999986569592864),(1803,120410617757789),(1804,10201727009),(1805,8276094658303894024842818558877725),(1806,109412029908202684592807978),(1807,104576031409769848825667615),(1808,15369224225),(1809,16644972668),(1810,8966158060200966676649),(1811,128655344197807),(1812,8412557572458780418214),(1813,76170370235879774339989534),(1814,940906972121243738287561424925),(1815,13356005721448724906026),(1817,1058470171273437386),(1818,11409014833),(1819,837755302798901281),(1820,69291121041790809157195973726378098714),(1821,7018293144695921571928420030791706),(1822,136349911097375),(1823,123616834470147793982201890),(1824,1080950781651591198),(1825,1873559573567758368),(1826,119856431841313),(1827,128652524994593),(1828,119857371365409),(1829,128653464518689),(1830,1193225992035504769351963476334033625973735442),(1831,1040450275608232111),(1832,128653061865505),(1833,102265252167713),(1834,10671570977),(1835,15052993573043837698114),(1836,1585314902959194137),(1837,562993938047434781),(1838,3800425643785434152982),(1839,48383880814624),(1840,8855419042361449373723),(1841,14351904695604249509903),(1842,517946396431958042),(1843,846853145309220564801958363154),(1844,112434713423648675944947764),(1845,3357573164031870754841),(1846,188572150399008),(1847,129207314800841),(1849,4612194984014454964272),(1850,7505090787060779112545627602010162),(1851,911200040096166714917453103134),(1852,684626314170916880),(1853,247614909666638259162269761546),(1854,2292182188483658255549408313933834),(1855,409871550716837917),(1856,792357796324418876072712863776),(1857,8855401038960740999249),(1858,37782289562225833249341471),(1859,508940846780121105),(1860,1040433780786323629),(1861,1080992019110232239),(1862,1135026966689980494),(1863,12618036865563303231567),(1864,100615985537169),(1865,111834013960417611940257874),(1866,129205972459695),(1867,8855419057761257398416),(1868,8486322015906839584791),(1869,1080966170586767418),(1870,55497419007054343473973257905663180870),(1871,86441406101657428185833501),(1872,1010265462141132818458998226976),(1873,64475265903537215234865255472750149664),(1874,6368939089060312379133258705018920),(1875,16644177953),(1876,1116981228944457744),(1877,1612345298024603689),(1878,8634112156672665083962),(1879,1053962173465092266),(1880,391858252256100374),(1882,12765556771658043711519),(1883,104576326557677776622018591),(1884,128655344197694),(1885,128656753508535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19841f68a6f1d2d 0x37ec10a878d101a 0x97c32e88150f62 0x2004330880f04de) (w 0x126e1f4880b08a2 0xfbc1f8844d1309 0x1144400849b07da 0x203c40483e91016)) (q (w 0x97c32e88150cc2 0x28c472b43e9882a 0xff4391829b029a 0x1e3432a8bd1127a) (w 0x11466b0880c889b 0x1fdc40382a5089a 0x1fec32e88150ffe 0x10540f882650ffa))) (q (q (w 0x2aa41a0826f1006 0x203c12f83e9001e 0x9ac69742a58cc2 0x59422780811456) (w 0x28bc3e880cd0196 0x3400482a51bf6 0x1fec33083e90682 0x200c13287fd03e2)) (q (w 0x2ffc400408184de 0xf546f8880d07e2 0x2aa44f1873b089a 0x201c1a0800f029a) (w 0x198440787ff0fee 0x1fec12f865d102a 0x200c20a837d03e2 0x9bc040832d08fe)))) (q (q (q (w 0xfdc4bd88008197 0x9ae330880f1012 0x1fd4152c0f31681 0x278c30a8b350fa2) (w 0x32c13583d50e76 0x20423f8449065a 0x1fec20a826f1006 0xdf40f882650ffa)) (q (w 0xc844ff82808103 0x1f44401829d011a 0x1fec12f8497091a 0x2002065c37d03e2) (w 0x1b24065897b163a 0x11fc1ea87470dc6 0x97c330880f1012 0x1b143fa40cb86fa))) (q (q (w 0x108c64b8a6301a2 0x19544d586770986 0x1ff43fd825f0cba 0x2041be81f104ca) (w 0x2040658b531006 0x3446e987f48197 0x130c2118c9714c6 0x1ff43fd825f0cba)) (q (w 0x2041be81f104ca 0x2aa43c684508103 0x198440780cb001e 0x1ff412f865d102a) (w 0x359472b40cb84ca 0x2aa4289893d17a2 0x200c1f68081001e 0xfdc1fe84571002))))) (q (q (q (q (w 0x201c1be80cb07e2 0x198440787ff0fee 0x1fec12f865d102a 0x73c62b408183e2) (w 0x1fe415382ab1bee 0x2041838b970ffa 0x12bc2b788008197 0x7c637089bf1726)) (q (w 0x37dc0ab825f8326 0xab415382ab0fa2 0xa5c330880f0cba 0x97a132c0cb0102) (w 0xa5c330880f0cba 0x3682135c0cb0102 0x38a2135c26b1ae6 0x20240d8cdf70362))) (q (q (w 0x2e04243426f8102 0x20145e88c83140a 0x34407987d106fa 0x9bc1258a4b055e) (w 0x201c13287fb04d6 0x198440787ff0fee 0x9960658081052e 0x1fec3e880890e2d)) (q (w 0x292c15382af01a2 0x31d2135c0cb0102 0xace04082b3036e 0x37dc40089c10325) (w 0x203c32e82ab00a2 0xcb604082970cc2 0xacc158825f1bed 0x1984407865d065a)))) (q (q (q (w 0x9ac0658081052e 0x35bc13287f51c12 0x7c418e425f8196 0x20414b8661101e) (w 0x197412f8a190196 0x286426741f186fa 0xdf4040829716e6 0x130c32e84230196)) (q (w 0x29640c1425f83e2 0x20440482a70556 0x12f412f80f50196 0x7c4261865d0846) (w 0xabc1588df681eb 0x22436d87d10326 0x20414b87171a7e 0x197421184bd01a2))) (q (q (w 0x1fec1be81f10986 0x32c12f87f501ea 0x1ec410a8bd081eb 0x203c1be80cb01ea) (w 0x3d604082970cc2 0x200401e8dd30ff5 0x35cc0d8403d9006 0x1e643d88d6f04d6)) (q (w 0x3dc25b8b53007a 0x18c4330880f1012 0x3d43fa83870102 0x20144b189d2807b) (w 0x35bc62f8df68363 0x1b8c19081930416 0x7c604082970cba 0xb6c40681c51c5d)))))) (q (q (q (q (q (w 0x203c627830507ca 0xe1c32e88150cc2 0x292c0f8876701ea 0xf66b78081007a) (w 0x20c145827f0ff5 0x3cc6aa8229026a 0x27744e489d3100a 0xa5c32e88150db6)) (q (w 0x7c607a83870102 0x7c40c9826f1add 0xf404082970cba 0x292c07981b08327) (w 0x197440a803d0326 0xf607a83870102 0x3445258c4f04dd 0x204065837d007a))) (q (q (w 0x133a01ec0cb1ade 0x197450c8081052e 0xdf401e87fd060e 0x2060bc8ab0807b) (w 0x81c065c5df0ab5 0x377c5a940f5833a 0x6c60058a5c8327 0x15f20f8c19d1a89)) (q (w 0xc820e0c3830382 0x97e37186c91786 0x343201ec03d1025 0x2940ee42659a2e) (w 0x9be65a8d0c84d7 0x165a145c09f1839 0x127c41741f983f2 0x3445a442ab906a)))) (q (q (q (w 0xace10a87c68563 0x1dc4196c00b1859 0xe0e0ed833e86fb 0xe0a1f2c2150f9d) (w 0x12aa1c1c35b0256 0x77460143e99396 0x225a226cced001a 0x29468644518cc2)) (q (w 0x30e4083889688af 0x8fc44a8a190306 0x26b44f38abb1902 0x154183852d08ae) (w 0x41e0cd85390c6e 0x41c293898d1131 0x41e63883070336 0x67c4cf883f1a19))) (q (q (w 0x41e638810710ce 0x219c12183cf1c0d 0x8fc4f3449b933e 0x2d5c0068b5f0306) (w 0x26cc29d8ced1d12 0x15664b38ce68a2b 0x279c2b7c25d03d9 0x285c0068b5f040e)) (q (w 0x33b44d9853b16ae 0x31c4083849b0336 0x8f2083cd0d0946 0x157c2ad800d0c5e) (w 0x34342f2844d133e 0x8f60cf8c31020e 0x8f40cf8b570abd 0x259c0548af4847b))))) (q (q (q (q (w 0x11ec026847c8af3 0x259c054829315a2 0x167c0e98cea8c4b 0x12ac323838710d2) (w 0x1e043bc87310f2a 0x67c14a82290be6 0x134450e851d15ea 0x216420e852d0ff2)) (q (w 0x179411e899f0c4a 0x41c25186371a1a 0x80a0e9cd0d014a 0xc8c105889b1a3e) (w 0x107474987830dc6 0xc1c50c802f1c6e 0x14b40528c31052e 0x263431b8d0d0bca))) (q (q (w 0x74c0cd855914c2 0x1794686823d0a5a 0xc246868013020e 0x20fc296844c820f) (w 0x146a0e9c19b131a 0x149c28a42038336 0x74e0e982031806 0x2bb4043839101cd)) (q (w 0x248c20e862b000a 0x7bc0978867026e 0x3f408d8055060e 0x38443eb883710aa) (w 0x29442c899f01da 0x41c68681d30af2 0x15ba002c4c918e2 0x21e65a82950d42)))) (q (q (q (w 0x343418380a50815 0x3b409a40e7932a 0x34340528d0d01ce 0x115c55140e798e2) (w 0x115c083cd0d026a 0x74e1848d0d0026 0x74c4ca857f1c4d 0x1e744df8b9283df)) (q (w 0x1a7a11ec13700aa 0x2bc191856504aa 0x1ee40b482151616 0x223c41d830900aa) (w 0x32d2191c137060e 0x35e4613889b054e 0x1b8c51a83231ae2 0x16ac5c987470e82))) (q (q (w 0x15411e86470c8a 0x265400288931a1a 0x18dc50c84a3174a 0x7bc44a813701ce) (w 0x1a0a0f7c30703a6 0x7fc043423d8332 0x8f41328168810f 0x7bc44b80e7132a)) (q (w 0x4ca0f7c30703a6 0x1cec4f1846b0106 0x39c5d28e370896 0x224c01783490946) (w 0xc1c4458055000a 0x265468681ef138e 0x2c423640e783a6 0x1cb434a89df020a))))))) (q (q (q (q (q (q (w 0x107420b84ad0e66 0x39c68b89948163 0x3432073cd0d03a6 0x4160738a6d0dda) (w 0x105420e8aa510b1 0x74c5b884ac83a7 0xfe4257873b1392 0x41409b815f0f6a)) (q (w 0x30c404d81b310ce 0x267c5368d0d00aa 0x41607387f909a2 0x29b20e9c59f0b35) (w 0x343409a80e708ae 0x9965888a6c83df 0x61442c87511b49 0x2aec28e83cf13ae))) (q (q (w 0x128c433849b12ba 0x1fe4002886100aa 0x7bc05280d1143a 0x29b431b8d0d133e) (w 0xd24058432381ce 0x321442c40b180aa 0x7bc06883230162 0x134408287d70292)) (q (w 0x18dc68687f9143a 0x267c002886114da 0x3b4132400581ce 0x3434073899f000a) (w 0x5c465d8846800b 0x1e2c73440b182da 0x256c5c085e701cf 0x1d8c2d0830d0b0e)))) (q (q (q (w 0x2cf469886791372 0x39a082c30705ce 0x9fa073c3071702 0x8ac5ba87a1023a) (w 0x34c436486e30532 0x174208ec2e7060e 0x256c08285e71b36 0x1d8c51a830d0b0e)) (q (w 0x111c69886791372 0xecc18382e7167a 0x2c520f7c5a10172 0xa6c1d981ef06da) (w 0x28d44d3878d0ba2 0x111c69886e31372 0x2e418382e7167a 0x2fec6b741ef8b42))) (q (q (w 0x21340f7820b020a 0x244418388fb1162 0x20c15841059136 0x2dd413f87a11066) (w 0x41414c822b023a 0xc1c69886c90dc6 0x24f2082c89b05ce 0x82c0988307026e)) (q (w 0x226c15e80d117f6 0x48a08ec8691066 0x2642158c3070b02 0x7546f9430d8602) (w 0x22021e7c52b0647 0x3434184886704d6 0x2ff2205c3071132 0x139c668441781e2))))) (q (q (q (q (w 0x13141fa86f08937 0x2f5c243851312aa 0x12c2256c655137e 0x1cc406f871700da) (w 0x2fc41ef45158caa 0x130425d83870986 0x1cec6ce84b88983 0x4943888937070e)) (q (w 0x79a260c4c101a2 0x2bdc72d84cf0d26 0x246a2acc4db0caa 0xaec13f456f8cba) (w 0x34c436480890e2e 0x166e1f889548af3 0x26322d5c63f1279 0xa7426745e78016))) (q (q (w 0x18ae1fb8e5a8c4b 0x9c603d82af04e1 0x4a2317c4a51249 0xf82094c41f0122) (w 0x107e58e83f708c6 0x26b2318c25d13cd 0x54473f46478136 0x2cf412a84ce8d2b)) (q (w 0x34f434fcb811462 0x26ac4aa86a186de 0x2a7c24f81ab115e 0x15bc48e8d3f0eda) (w 0x23dc20587cb121e 0xba444c46e79096 0x190c0f28a7b02ea 0x23dc42581ab0b92)))) (q (q (q (w 0x16ac2e942e990ce 0x102c69f876d0f96 0x95418e45ab923a 0x16ac174863d0c4e) (w 0x110469f87950db6 0x346426b86e712aa 0x1f2c20589ab115e 0x2262174c91d11ee)) (q (w 0x133c1268d0914f6 0x102c32789cd0f96 0x16ae5c088670afe 0x173c2ea863f03d2) (w 0x346469e86b705d2 0x1db447b88af1096 0x1f2c20589ab1a7e 0x241a174c91d0dce))) (q (q (w 0x1d34292854918e6 0x1ae42d546b790ce 0x175431f81e90d6e 0xba41b3836f0b9e) (w 0x2a8447b884b123a 0x255469f876d0b76 0x15fc3e5840b1356 0x22620f4c56f0dce)) (q (w 0x219c2058d9f16ea 0x198448d42e98f96 0x7a60f489150b57 0x247431f85d31741) (w 0x82c48d893d0cba 0x1db43e589ab03d2 0x34720f4c40b1a7e 0x2e6c2d0890f079e)))))) (q (q (q (q (q (w 0x23dc45789151782 0x302444c879510ce 0x102c69f86db123a 0x7a4285836b0f96) (w 0x243a1e7c91b0cc2 0xe1c12d82db1a4a 0x130c31f8cd101e2 0xf3c56d851311ca)) (q (w 0xbdc60488111132 0x34fc36d8867123a 0x24f416f865b0ec6 0xf3e2b787cb0816) (w 0xfc41fb83ed1185 0xa6407388988b9f 0x66c1748d1d1102 0x15342c48907121e))) (q (q (w 0xe1c0c28ad1038a 0xd041f58207040a 0x172c2e685cf1186 0x24742d5891507ee) (w 0x212c1e7820b0ade 0x16ec550886711ee 0x196c3b18d3f0db6 0x7a60f483f10816)) (q (w 0x6be0dd81af0ab9 0x14620ddc2df1279 0xba638b84cf0576 0xb6a1e7cb571429) (w 0xe1c0e284bd17d6 0x102e2d08aeb0b0e 0x7722b7cdfd18b5 0x50c4a941dd8152)))) (q (q (q (w 0x179c6b745ab842a 0x10c5b58b588b9b 0x1ade61e81e88b9f 0x120c28887571249) (w 0x1c3c1a48e5d08da 0x27c2373c6550e46 0x13aa376c4c5098e 0xc1c37344eb8c5e)) (q (w 0x3b40998de50106 0x37ac3f287d50262 0x1f82317c1371b86 0x370c09b862f0e52) (w 0x4dc3948dc28c5f 0x2c61e851a8dcf 0x1f5c09880ed0266 0x7a46e181370682))) (q (q (w 0x942334711883a 0xe4449283e30a1e 0xfcc28881a88723 0x1fca0d4c92507ea) (w 0x167c3028649136e 0x12943f58b991aba 0xe440d48387071e 0x1c3c39187310e22)) (q (w 0x1f943ea8c710caa 0x18bc3f484151bd6 0x1b9c3f0841d03d2 0xe4672a8dc28353) (w 0x1ca40998b870fc1 0x195413d87230a1a 0x4dc6e18b7918e2 0x2de40d4839101a2))))) (q (q (q (q (w 0x1fc20d4c1371b86 0xe1c4e987f30cba 0x4cc068800d07de 0x1f7c32a873117fa) (w 0x37ac5bc8c710352 0x6a609b8e191b86 0x37ac0d48b210fc5 0x7a21c8c1371b86)) (q (w 0x10c43844a594e6 0x10c462462f8f6e 0xa144aa40438f9a 0x192655c87cc850b) (w 0x1b9e236841d11cd 0x7a2301c60303d1 0x159c16147118a3e 0x29cc3888ccc8acf))) (q (q (w 0xb4c4888529147a 0x15448481c503aa 0xd741f7838707a6 0x1c4419682088e23) (w 0x151407d432d91fa 0x1c461ae88fd14de 0x18ec3028657123d 0x1d8c2c285ef0b3e)) (q (w 0xb7c2dd865b0efa 0x7a4119851f1436 0x30647138a751106 0x24244888529147a) (w 0xe1c06883d300aa 0x1c4444d835d07de 0x374c441432d865a 0x154068845d00c2)))) (q (q (q (w 0x37cc19688d707a6 0xb6c5448c588c77 0x18ea388ca8b009e 0x7d462c82f91c7a) (w 0x11620fac2051516 0x4dc0058007018a 0x316412e82610c76 0xb5c104811b1516)) (q (w 0x18ea003c71103ea 0x1c10c87cd0286 0x12ba003c711040a 0xfc409b84cb159a) (w 0xfb44738133070e 0x2c007881307de 0x20cc07680f30412 0x1e38880d1000e))) (q (q (w 0x20ca0fac1d50e21 0x24f222cc7cd0286 0x18ee44b894f0276 0x1e8413d879516c9) (w 0x1444e471d9a7e 0x222473988968e5b 0x1752399c89d112a 0xb9c16247499b56)) (q (w 0x37c094475181ca 0x1d5e17c8cc28253 0x69c11982991d49 0x10be21781e88ecf) (w 0x7a2124c5e50491 0x9040f4423f847e 0x184e30981e88483 0x7a22ffc5ff03d1)))))))) (q (q (q (q (q (q (q (w 0x149c0f446018c02 0x18762f2861c8a4f 0x7a2296c5e50a59 0x17ec0f445f78bee) (w 0x91e2f282468bf7 0x7a221ac5e50869 0x10ac0f446978d2e 0x10b621681e88857)) (q (w 0x10da219c5e50865 0x17e40f444378bca 0x90e12181e88bf3 0x2a3a308c61103d1) (w 0x179429547798bca 0x1e6656781e88a57 0x7a23cecacb03d1 0x2aec0f447078e0e))) (q (q (w 0x1ec64a681e88f57 0x7a2274c4e903d1 0x1e4c0f447918f22 0x1ed661781e88f27) (w 0x300a3e5c92103d1 0x16dc0f447d18bca 0x53e0a781e88b6f 0x7a23e9c5e51331)) (q (w 0x98c0f447d594ea 0x1f7e2f28bf884c7 0x7a23f0ca0d03d1 0xb240f447e594e2) (w 0x1fde50081e88593 0x7a23b9c77303d1 0x333c0f44803976e 0x6ce0d981e8900f)))) (q (q (q (w 0x7a2408cb0d03d1 0x2f6c0f448299322 0x20fe5ea81e8906f 0x7a2425ca2d03d1) (w 0xf9c0f44853958a 0x219e5e781e887cf 0x7a2440cb6303d1 0x24d40f44899975a)) (q (w 0x4b62f2812c915f 0x652280c5e50a01 0x6c0f441958bca 0x230e4bb81e88037) (w 0x7a2465cc3503d1 0x2af40f444f189e2 0xe9e2f283a691cb 0x186a2fec5fd03d1))) (q (q (w 0x30fc0f4461b8bca 0x11862f2846091db 0x39d20ecc1d903d1 0x185c0f448f78bca) (w 0x23e62f28bc88c2f 0x7a2026c5e50099 0x1794418468d8d1a 0x241e4fa81e89063)) (q (w 0x7a2487cb1703d1 0x17945324915977a 0x24762f28d949237 0x7a2490ce2503d1) (w 0x27f40f44935953a 0xc3618681e89273 0x30a4a6cc8b03d1 0x179460e40c38bca))))) (q (q (q (q (w 0x11362f2844c92bb 0x7a2145c5e50515 0x64c0f4448f891e 0x179670381e88327) (w 0xc7a0f4c97303d1 0x19ac17182c103be 0x1b8c14d829904ee 0x253c44b42c18cf2)) (q (w 0x31ac0028c6c929f 0x11dc20a827a92e7 0x144c4d5847f0e0a 0x89c0298a4712ef) (w 0x25da4c0c973026e 0x81c0e7898114fa 0x4cc09b80d10412 0x318c2118661014e))) (q (q (w 0x3cc0ee865d12e6 0x4dc289497794ce 0x3c11c847f12e6 0x318c32e842312ee) (w 0x29c0998a6701e6 0x219c30b497383ba 0x81429481cf05a6 0x19342ff461794f6)) (q (w 0x25de16b864d85f6 0x4c09b83090a25 0x29c099847f03ba 0x195a4c0c00f0472) (w 0x1b6459d818303ee 0x7fc4bb82cf0482 0x260426184230c2e 0x63c11c8aa7009a)))) (q (q (q (w 0x3cc631819d001e 0xf20ffc97314ce 0xc4446242cf9b46 0x1cc4473832d1222) (w 0x1d2a196c0d10caa 0x185e35a83170bbe 0x185c18482cf0659 0x25cc0ff8207131a)) (q (w 0x299c0798c630026 0x13455341dd83ba 0xcb62178a4483ff 0xb1a30bc47f0c69) (w 0x36c26882ed0b06 0x304029802081b7 0x442ae837f035e 0xd8435a8133040e))) (q (q (w 0x35aa010c0a7033a 0x35d45e840538cf2 0xdfe11985188183 0x134632d851f0d45) (w 0x160e02a88bd117e 0x21ac6b7800510b5 0xc1c396888c8d47 0x22542b588928d6b)) (q (w 0x20bc4b585d28e5b 0x21ae2008cc68e97 0x2a0a0d4c1570351 0x2c74444497387ee) (w 0x130c2894977912e 0x4f609e879e9303 0x379a3cfc1c51999 0x2c7443f49918666)))))) (q (q (q (q (q (w 0x11fc09e8af6932b 0x2cc459988850ff6 0x1afe62186be827b 0x44c03f826105b1) (w 0x2666224813d01e2 0x26760178cf51695 0x44444183c317b9 0x11244cc82f900fe)) (q (w 0x3c443c8cd1190e 0x5044ce8981027a 0x3c4638847f0fb2 0x12544414981827a) (w 0x10ca4c0c9811333 0x144c2618c870892 0x51c09e8c7108fe 0xa467c49819302))) (q (q (w 0x19940718125133b 0x255428983650dda 0x1cc433b86bf0122 0x1c8c2e081470caa) (w 0x20e443b802f0caa 0x21d440d847f10de 0x46405f805c934f 0x21fc27987b70072)) (q (w 0xfc42618bd90cbe 0x2b6c4aa8513110a 0x124c32a89bf028e 0x4f423f8879134e) (w 0x2fe43a881b18e2 0x1f640a08b331b25 0x11fc4c08875017e 0x1e205fc81b18e2)))) (q (q (q (w 0x2640cb4119963a 0x50409981968283 0x4fc40d4141826e 0x4fe0a087d90026) (w 0x19a0a0c2290c01 0xb9c26741979aea 0x2606436813f110a 0x38d24d7c3a11185)) (q (w 0xb9c4a986cf038a 0x271e2938d1c9383 0x26ac28984011735 0x36424e5cd3f0f2a) (w 0x272c2e9836d035a 0x24f45e88bc10ba2 0x29e21b6cd3f0eda 0x47416149cb8822))) (q (q (w 0x273e0a88812823b 0x1832167c2cf1355 0x19c43c3875d0ad2 0x15a614c829b0d4e) (w 0xe423aec18b04f9 0x2c246d049d782ae 0x4be09b812f01da 0xfdc5e5843f1d1d)) (q (w 0x2f7444149f593c6 0x10bc557887913fb 0x1edc111805e9403 0x21e41fb83f910fe) (w 0x88e500880280bf 0x17f621785fd1105 0x221468683811525 0x1fec068881b0bfa))))) (q (q (q (q (w 0x4fc64384bb14c6 0x11fc217847d0106 0x200a1c0c7d50f96 0x21e42178aaf17ba) (w 0x18bc0b1805c8bfb 0x20c23e8ab30012 0x206c09f8123024a 0x1cec07989371a1a)) (q (w 0x200c346847f0896 0x3c427a83c5079a 0x4fc38385fd01a2 0x1e4426187d5085e) (w 0x20c686812280bb 0x138c3a38cdf1312 0x200c23f805d0896 0x10bc09f80f31036))) (q (q (w 0x34426188790faa 0x17c541405d8446 0x25e419f88710786 0xd74004847f029e) (w 0xe1c1a0880306ae 0x98c02e88c30702 0x13f2004c879027e 0x343443f84db07ee)) (q (w 0x128432e8661110a 0x20c050881b027e 0x21c4294836108fa 0xccc19c839d0742) (w 0x12ec06888c30012 0x298c64387fb1006 0x163451c405d885e 0x149c56f805f80ea)))) (q (q (q (w 0x214203ac4bb01a2 0x20c03a85290bce 0x206c23f8009027e 0x200c02e842f14c6) (w 0x2b7c4c6885080eb 0x2a9c02e80751566 0xe844fe405d885e 0x21e423e83610a52)) (q (w 0x200c4618009085e 0x29c38b881a80eb 0x4fc02e886d060e 0x12ec06880750106) (w 0x18140a0405d885e 0x21b417689b5058a 0x14a203ac885027e 0x2f1c1b08851131a))) (q (q (w 0x206c6868aa709fa 0x24d4068807501e6 0x2f8c4f487890ff6 0xfdc2618009085e) (w 0x1746f887470cf2 0x4fc23f887110f2 0x2424888828013 0x940cb400990fe)) (q (w 0x20c3ec8123024e 0xefc1f38bdd0926 0x21bc41c8877096a 0x1d1c34589890dc6) (w 0x11fc09f88790896 0x343440d805d0986 0x1a0c42840758026 0x3443638aa70f6e))))))) (q (q (q (q (q (q (w 0x206c6868075126a 0x10bc43880090026 0xdd2004c05d0986 0x2402e8879023e) (w 0x1d3c3d240099006 0x120c32a89ab0e1e 0x21bc43b8e5f0902 0x2401784a3027e)) (q (w 0x15fc1fb886d060e 0x4fc58e405d9406 0x118c43f886d060e 0x1d602e8009005e) (w 0x15b419f842d1095 0x149c3d880750b66 0x1741a0834910f6 0x176004802f10f2))) (q (q (w 0x28e423f813f0b35 0xe5a03ac3d300aa 0x1cfc26885850392 0x321c436807510f6) (w 0x128c09e833f0892 0x21e41bc887d0b42 0x1bf432787610986 0xecc269840113e2)) (q (w 0x11fc09f89550a26 0x21bc43b83d300aa 0x1344594858480eb 0x21f402a887b0e7e) (w 0x27c443f86fd0b42 0x21dc1b1840d0cc2 0x14b443e887110de 0x47c03a8078823f)))) (q (q (q (w 0x25541d9887106f2 0x134c43c864f0ec2 0x11fc56d88750a26 0xfdc03c4075827e) (w 0x4fc4aa807500f3 0x208a03acbf708fe 0x1d4441411f883a 0x4fc08c40759662)) (q (w 0xe746df411990e2 0x197444281191286 0x4fc23f899102ce 0x269a08ccc7100ea) (w 0x25541f880750f1e 0x266423f8c71027e 0x11fc4aa83f910e2 0x5843db8c71027e))) (q (q (w 0x2fe05f813d0232 0x1edc1108161191d 0xfc458e83f910fe 0x46623f813f12aa) (w 0x4f408c878f10e1 0xce4199849d10a2 0x4fc4aa83f100ea 0x33e208cc47f18e2)) (q (w 0xd9404889f11cc6 0x1afc18784c501ca 0x282c08c88750b82 0x16ec327895513be) (w 0x21dc23f802f0a26 0xeb409f886f1072 0x21b440d8c7100ea 0x333443e4119817e))))) (q (q (q (q (w 0xb2c258814b0bd6 0x9c01487b710e2 0x2734072803f008a 0x4fc187864f1416) (w 0x12b412b8c12824f 0x214093866f0cca 0x2554187894b098a 0x21bc41c88770a26)) (q (w 0x31c403a847f027e 0x1f6405f886d1036 0x21c2042c119092a 0x46403a87af00f2) (w 0x4fc4aa808510ea 0x4c4418c7108fe 0x1e6649818280eb 0xc540e28abf04f9))) (q (q (w 0x16ec3398a8d1cca 0x216119864f139a 0xb640898261048d 0x26ac7418512817f) (w 0x4fc4ca88708227 0x49e0ea852c8233 0x4f64f382d3142d 0x30e20a0c3f11961)) (q (w 0x14b20b1c183033a 0xb8c2904197931a 0x95e1ca8d128447 0x44a131c95f1359) (w 0x107430a41138846 0xbb66328a6c8597 0xbb466280a515f9 0x336a176ca6d10be)))) (q (q (q (w 0x29b442f82ed014a 0xc8c29681f085db 0xbb6176865d0cbe 0x49e6f981270775) (w 0x24f46ba8099025d 0x4be639820b0636 0x4ba18dcc6705be 0x3114373412f98ce)) (q (w 0x220c28c822915ca 0xbc2dd89df1aea 0xc8c2968c670132 0x338c1c788e686af) (w 0x3b409b8911037a 0x4d409980d101e6 0xd5a0dec64f1416 0x319c01781bd0106))) (q (q (w 0x674103820b0646 0xbb4093831b025e 0x275c0798112825f 0x345838c11026a) (w 0x81c542855f044e 0x14b43df8c67024e 0xbb40978323033a 0x66c0cb844c8227)) (q (w 0x3cc13241138226 0x44e17681130d46 0x286c679863d0be1 0x23c2093c233083a) (w 0xe1c49241978c42 0x9962d084d0837b 0x6a447a848513d5 0x15468b865f0fce)))))) (q (q (q (q (q (w 0x107429d89b319f6 0x27bc29c853f1022 0x5fc183889119ca 0x14480817b0302) (w 0xc1c4488b1311ba 0x5ec4e18b851a1a 0x35bc176c17f0302 0xd5e32e89008637)) (q (w 0x6040bf866118b1 0x914483437582f6 0x2c8440443798302 0xe0609b81511c42) (w 0x6a21cac0ab12b9 0x3444048e211486 0x132438e8a51051a 0xbb445388430a5e))) (q (q (w 0x224459789f305ce 0x23d40c0817b02fe 0x1154710439786ea 0x21e21dfc13702ae) (w 0x92414887e7053a 0x12ec31a8471092a 0xa345ba84c3052e 0xbb429d853f077e)) (q (w 0x6040bf817b13e6 0x23d444887a70db6 0x9261ba8b2f0cc6 0x28c3f381571381) (w 0x286c3d088790452 0xbb4331824901a2 0x5ec59789f305ce 0xdd4448817f0302)))) (q (q (q (w 0x34f2051c39711ba 0x14bc2d0869f1636 0x84c17688a71086 0x22ea124c37511ea) (w 0x23c45b481f30dae 0x302426488dd0492 0x224419d8539051a 0xdd447a86550e1e)) (q (w 0x5fc0bd8b2f13e6 0x1c720f9c2ed0302 0x293c46e84c90f52 0x2cbc4f982e705da) (w 0x55c3f38e21026e 0x27bc0f981511012 0x1e9c36d876d0146 0x5fc0bd8cfb1122))) (q (q (w 0x34dc4ad40a38302 0x27cc4488375072f 0x6040bf817b165e 0x26cc43c82330a72) (w 0x224429d85390636 0x185c1ea431b8146 0x9f41c0886b052e 0x21e40c2823303de)) (q (w 0x14fc29c89b30ab6 0x229c421853b0a5e 0x23f432a89bf0146 0x1b2459e860909a6) (w 0x306c26488dd1a62 0x2244173831b11e2 0x27cc1ba88f505da 0x6040bf817b165e))))) (q (q (q (q (w 0x3882051c2ed1ade 0x33ec0f981371642 0xde44f78d6f1366 0x1db446e8809100e) (w 0x34fc26484db0db6 0x14ec29f85391836 0xb9c1ba88f505da 0x6040bd8b2f13e6)) (q (w 0x7ce051889102fe 0x23c44838229072d 0xdd429c80a303e6 0x6040bd8b2f13e6) (w 0x2022051c89102fe 0x54471087e7021a 0x1a820f9c0a302ae 0x2c745c98b430426))) (q (q (w 0x229c421852f1ce6 0xdd447a8d3f0eda 0x6b4518427d85da 0x34f449e8bd10ba2) (w 0x229c421852f0492 0xbb469f876d1636 0x6b61ba88f50b42 0xbd422183fd0541)) (q (w 0x288428984af0062 0x4ac58d81ad1836 0x14bc2d0827d1176 0x7cc22e88a71086) (w 0x77461989d5137e 0x1b6c0bf818102f6 0x23c469f87950eda 0x28c29e853919ba)))) (q (q (q (w 0xd5c176837511ea 0x6040bd8c588257 0xbb46b7812b02fe 0x2e0472b89548257) (w 0x133c49e825510d6 0xbb445388430a5e 0x134c09589ef11ea 0x5fc0bd89f309ae)) (q (w 0xe0459783750302 0x14e466e88f1167a 0xdd447a82ed0a7a 0x27cc26488dd0146) (w 0x6040bf817b165e 0x23720d6c2ed1ade 0x2cbc4f984c90702 0x7ce0c0817f02f6))) (q (q (w 0x56c01d807f022d 0x5fc0c08d0b082e 0x926078833d0676 0x2f3212ac4051b61) (w 0xdb448388790626 0x30cc64384331022 0xb7c31f81f30492 0x202469886c9035a)) (q (w 0x27cc26484db11ba 0x14fc29c84c3165e 0x229c421852f067a 0x28c1ba88f505da) (w 0x6040bf812b13de 0x21ac20741ad82f6 0x316424080310c6a 0x26ac36d879508fe))))))))) (q (q (q (q (q (q (q (q (w 0x14bc29f8d3f0a26 0xbb445388430a76 0x4ac4f7837511ea 0x6b40bd818102fe) (w 0x4ac59789008257 0xbdc60d81968257 0x14e44048b2f13e6 0x5fc0c0817b0a7a)) (q (w 0x28c1ba88f505da 0x3884095417b835a 0x56420289aa8257 0x5ec0958b1f0f86) (w 0xdd447a80a3035a 0x14441940a385da 0x5ee62184688257 0x2f4a0bfc3e9095d))) (q (q (w 0x29bc75c418188e2 0x6041e9805500c2 0x276c08889e0832f 0x15401d802f02ce) (w 0x276c581403b87a6 0x8fc14782970642 0x82c01d8d790306 0xbc1de82071892)) (q (w 0x154028806101f6 0x4ac20a808307a6 0x113c19c8c470016 0x6040cb84370862) (w 0xcfa01dc09f0146 0x76c2968add085a 0x28c2af8a6f14ae 0xec04f8dc281f7)))) (q (q (q (w 0xf4c02a8eb08077 0xd04041802f082a 0x2d1201dc03b08e6 0x76c52b8433066a) (w 0xabc7144111801a 0x28c74586350a36 0xcd408884111ade 0xf4c02a84330ef2)) (q (w 0x126452b8a6f0016 0xec00681db015a 0x17e416c41118146 0x225414b82df0c6a) (w 0xacc4a98bd11d0e 0x4ae48987c7121a 0x24f46828d911355 0x1e3443f88f30f92))) (q (q (w 0x13346ab8d310dc6 0x193c39187611602 0x20c1e980550caa 0x32641b183f10016) (w 0x3fe07f873482cf 0x24f45a58bc10882 0x128c69f89ab0e2e 0x246410a88ff1166)) (q (w 0x4ac0b388350f9e 0xd8c1bd8c991ade 0x197419f89850662 0x15424c8111085a) (w 0x2b4017808307a6 0x295c1f881db14de 0x341f784b7070e 0x24f2056c0a30076))))) (q (q (q (q (w 0x8542408bc101fe 0x245c3e688fb0c92 0x26fc38b84691602 0x195469f88330e46) (w 0x198c31b8c99005e 0x10b419f833106c6 0x105404183d300aa 0x3452b81db0946)) (q (w 0x1a207fc0a3015a 0x28dc6b78a570bc2 0xf4c02a80ff0866 0x23e444d40ff94ae) (w 0x147c0e285f30466 0x220c488890913ee 0x261421685bb0efa 0xf4c02a80ad01fe))) (q (q (w 0xe1c52b8a6f082a 0xec00683ef096e 0x3400580fb0146 0xfc41c3817e815b) (w 0x3fe0068a5707de 0x209456c83851069 0x213447d8e7a8223 0x12c426380e301be)) (q (w 0x1cc42348b010956 0x44404186550e46 0xbc00683ef070e 0x19741e98055082a) (w 0x2b432e88e7015a 0x252c2e6889c8257 0x59e0418ad9028e 0x2aa44a985cd1119)))) (q (q (q (w 0x1540b388e91c92 0xfbc1c3800b07a6 0xea4088812b001a 0xf4c02a83ef070e) (w 0x10c419c800d082a 0x26141f640ad815a 0x2b421584730223 0x1a5c2ff412b8146)) (q (w 0x5fe05080ac82cf 0x8220c0c4c901fd 0x9140b341978b26 0x65c103857f0102) (w 0x28c2158a3f0662 0x223415889f082cf 0x135c451884111b6 0x110433b8de30992))) (q (q (w 0x26ac32a871712aa 0xf4c02a81671c56 0x2c09581550106 0xcfc1b183f107de) (w 0x28fc215847303b6 0x5fc1de85e7015a 0x3fa095c0a30076 0x223207fc8251912)) (q (w 0x210446d87e3174e 0x378c0c084d71146 0x15438b89ab12aa 0x1542e6808307a6) (w 0x3fc51f83f107a6 0x3fe20a80ad02fe 0x206a0b3c5931aa1 0x226c6ba894b19d2)))))) (q (q (q (q (q (w 0x1b246b780830bce 0x239c1e980551a62 0xec0bf80ff0cba 0x5fc6e140ff8256) (w 0x2b42398a6f01fe 0x2b423983ee81ff 0x93c03786408257 0x25942f98ae9004a)) (q (w 0x21f439f84ed0e2e 0x1df441c886f027e 0x5fe32787610b76 0x37820cbca770b15) (w 0x2434075866f1b0a 0x8cc0cb88ab0f8e 0x17cc29b816f046a 0x1df469f873b12ca))) (q (q (w 0x65e32787610b76 0x6b6103820b0aa9 0x6b43f441f38fd6 0x940cb81f30a3e) (w 0x2840aa84ed0e2e 0x15429687710106 0x1546b7817f07a6 0x128c20a808307a6)) (q (w 0xe7419f8363070e 0x4ac00587710852 0x10bc01d80ff0a5a 0x295a0aac0a3015a) (w 0x2b421481550662 0x10a423981110146 0x2072088c0a3015a 0x162c11981c511f2)))) (q (q (q (w 0x28943be87610be6 0x20b441585bb0c9e 0x2c3b881111036 0x14b40958387096e) (w 0x10541e98055085e 0xee07f80ad0076 0x2b401d84731479 0x197444e403b81fe)) (q (w 0x3fe053803a815b 0x44666a8bfd0eb1 0x311a095c0a50075 0xfc473641558966) (w 0xbc4ed8a5708d2 0x19840bfc4150106 0x1bea0cbc03b014e 0x45a0d6ca9f0eea))) (q (q (w 0x28dc0b4807f0376 0x82c02c80810222 0x146c0988207189e 0xf4c02a83ed1ade) (w 0x3401d800b02aa 0x3fc1d484b7032e 0xce41ce843080ff 0x37540c087e28223)) (q (w 0x1cec4f184690c2a 0x5fc32e8cb10026 0x1fc1d183ed07e2 0x3fc017800d0222) (w 0x4ac01d84150106 0x1fe1f7803b0132 0xd042398eb1005d 0x20c1e9805500fe))))) (q (q (q (q (w 0x149c1d4407f882a 0x2c07d855f086e 0x340ed83ef014e 0x59c29440fb8076) (w 0x3fe1f783d300aa 0xe4411480b303f9 0x4fc1e980550f26 0xec04c812b00fe)) (q (w 0x20c1e9805502f6 0x10c421b802f082a 0x2262059c03b014e 0x12dc09841118452) (w 0xfbc07d80ff0166 0x4dc01d800b001a 0x10140d6403b80fe 0x21b4646888480ff))) (q (q (w 0x2ce40d813f10ea 0x2d4a07dc4350035 0x3ea07fc0a317ba 0xcfa07dc33909ca) (w 0x28c24941178146 0x55605189e88257 0x2be20b3c0a3158d 0x28c4bd417b8146)) (q (w 0x606051818282ff 0x2f8a0c1c0a317b9 0x28c24c41978146 0x6ee05185b6835b) (w 0x15120f9c0a31859 0x28c5c542458146 0x9f605189b08493 0x1f92147c0a306e5)))) (q (q (q (w 0x28c54042a18146 0xb2605182c885db 0xcc218dc0a308dd 0x28c66243318146) (w 0xcf60518cd28677 0x2f7a19fc0a307cd 0x28c6f443578146 0xdce05188ca86db)) (q (w 0x7b21bac0a31a1d 0x28c4c241ed8146 0xdee0518bee86f3 0x15d21c0c0a310e5) (w 0x28c60a43858146 0xd460518350872f 0xdf21dec0a31945 0x28c043437d8146))) (q (q (w 0x7a605181e8810f 0x58a03cc0a300f1 0x2bfc21340a38146 0x3974758843b00e2) (w 0x13b438b80250692 0x24f42238d2680e3 0x58e59e8c1b099e 0x21721dfc0c91931)) (q (w 0xf0e0be82a7067a 0x2c021e2c27917a1 0x37b21e6c8a1012a 0x22c21f3c9750076) (w 0x197c45943e98cc2 0x103e0c183e6881b 0x104663985e11471 0x221a20bc245103d))))))) (q (q (q (q (q (q (w 0x29fa213cd9f16ea 0x3ad2219c3290656 0x64a21ac329064e 0x16d44514193885e) (w 0x3444c683bd110e 0x207a21bc0950246 0xc9c21a84b116e2 0x51c40f44478652)) (q (w 0x10ce6c684328893 0x10d222ace6f05d9 0x200c451846f92c6 0x11c61e98055110e) (w 0x16ec5508abf0a9d 0xf4c02a832b064a 0x179c5d5449183aa 0x28f2238c85508e2))) (q (q (w 0x11c6238835d1006 0x53c0bfc35d02fd 0x7ca0a7c4710a52 0x228a238c8550bce) (w 0x11c4443846f0f46 0x105c1e98055029e 0x1cc40418446829f 0xca419286551d62)) (q (w 0x3aba20bc3d300aa 0xc9c24888ab0f3e 0x221c1e980550656 0x53c45088a3082e) (w 0x3ac220bc8551152 0xca419281350106 0x53c45083d300aa 0x9e409b8744888f)))) (q (q (q (w 0x1b8c041854f0266 0x16ec6988eb11542 0x3bc07987ff110e 0xcac1928417088e) (w 0xf4c02a88a90652 0x22aa20bc14f1142 0x1124459843715d6 0x22b419583270cba)) (q (w 0xf4c02a885507d2 0x153c4588185103e 0x1c844c487550ec6 0x105c40f83cd0e4a) (w 0xcac192814f1142 0x197468e414f9152 0x35b473e8ccc879b 0x159411683cd1156))) (q (q (w 0x1d8c2a485f31162 0x16ec32d8aa10efa 0xcac1938325056e 0x21541948001114a) (w 0xf4c02a83e9115a 0x421988868003 0xf4c02a814f0a56 0xc1c21940019152)) (q (w 0x8b64e28926829f 0x105e19383250cb6 0x22b41838001113e 0x35b2219c88707d2) (w 0x24940c285c7131a 0x27143b185490a9e 0xc942dd865b1542 0x22a442a832b064e))))) (q (q (q (q (w 0x444f83e9115a 0x602000c3090866 0x7544338c4b0d0a 0x1952219c527138e) (w 0x7146f944378612 0xc8c223c8ab199a 0x4184832b064e 0x36342f9432390aa)) (q (w 0x221a237c2290893 0x21520a7c323029e 0x40a785270776 0x53c493889e829f) (w 0xfa44568327064a 0x422384370e1e 0xc2442a832b064e 0x149c21987d48003))) (q (q (w 0xc8e2178950829f 0x1f7445880831499 0x27944ef84851602 0xc9449383f70e16) (w 0x44378329064e 0x21bc12181d91142 0xc1c20b43e98002 0x1444584417910e)) (q (w 0x10de44f800110de 0x24521f4c3e9082e 0xfa44564417885a 0x1f740ab897287d3) (w 0xc94401868d08fe 0x22c445683e9064e 0x111c039889e888f 0x443783e9085e)))) (q (q (q (w 0xfa67138dd680e7 0x1ca223c09b1481 0x81a039c8b10cc2 0x1456c4471843e) (w 0xc9c32f88b30923 0x124e03988a30652 0x329a24ccc410ee5 0xc9c19283f70352)) (q (w 0x124c45680731146 0x146fe449d8fba 0x76432e88b3124e 0x1cc4518327064a) (w 0x44378493115a 0x149c69140059162 0x10d4116872e8943 0x1cc4518327064a))) (q (q (w 0x22b421b8005110e 0x384424e422d8926 0x3443ff89a51142 0x1c2450584b11a26) (w 0xca41938325124e 0x1cc4518005110e 0x207c24988ad086e 0x16000886f045a)) (q (w 0x2a9c007804d08f5 0x1407780ed0fbe 0x2694000886f0152 0x21ba026c00110de) (w 0x532039c00116f2 0x19543ee8723090a 0xf4c039805502b6 0x1344508329064a)))))) (q (q (q (q (q (w 0xca41928dc480e7 0x10d602688a1045b 0x1f7404d846f1499 0xcac21a84851162) (w 0x2284000886f0652 0x1f7221ac005009a 0x21bc42a84851a2e 0x2ff43dd44378002)) (q (w 0x3b421b89e507f2 0x227c21a8307110e 0xc9402688a100e6 0x22aa026c329064e) (w 0x54c0e281d50b16 0x1c8445687bb0ec6 0x27940a6897307f2 0x215467288a1086e))) (q (q (w 0xc941838055110e 0x21bc194832b064e 0x54411680738002 0xca41958448845b) (w 0x10de1148435800a 0x22c43ee809b149a 0x544039822d090a 0x10da116c00110de)) (q (w 0x1343ff815100e6 0x11264f38854886f 0xcac19285dd0a9d 0x11bc22488a888df) (w 0x2a421b8295030a 0x544039822d1142 0x4437804d0ffe 0xab44d68854809b)))) (q (q (q (w 0x20c24288b10fba 0xc944508b01029a 0x1ce000886f0652 0x2282116c2e50c65) (w 0xca41928eb10156 0x4437804d1a1a 0x2a844c944378106 0x10dc21a85bb0452)) (q (w 0x343419583251152 0x10d6000886f009a 0x5ee1d0817b0975 0xcac1938d391999) (w 0x4437804d1a1a 0x1eea21bc855086a 0x353c041822116b2 0x207c0a38d0d135a))) (q (q (w 0x10d4000886f009a 0xa5c213840c8893 0xc9449388ad0892 0x207c0a38d0d064e) (w 0x10dc4558855009a 0x22c40558552864b 0x227c3b883e713f6 0x27143918073064a)) (q (w 0x1dfc3c086e31312 0xcac11485f30f06 0x21540cd80050652 0x16000886f086a) (w 0xc963718d570641 0xc943928c9f00e5 0x34340028cd9052e 0x66c026881f028e))))) (q (q (q (q (w 0x10d442a800110de 0x164cd81808003 0x38c092404d8786 0x6442384073808a) (w 0xca63ab8372864f 0x6cc00284991add 0x20a418682f905fa 0x2f42002c0ed1a1a)) (q (w 0x11e20a1c2150286 0x15242f98341082a 0xa1e1438896861b 0x20c3718aa904c5) (w 0x66c6f88ae70e8e 0x38cc5ff426387ee 0x299a195cb690746 0x13c0c043c381e6))) (q (q (w 0x10360ea8c3b189e 0x11a2213cd870245 0x9411d44358b7a 0x1b1450882831a02) (w 0x8ee00089890d92 0x2b6c2898d591231 0x10de69f873b07aa 0x39e205ec96b0179)) (q (w 0x10dc6588df9080a 0x378221bcd3f0e76 0xba0acc1590812 0x10261a0835b0de6) (w 0x18b40dd865f0d45 0x25343d8847d085e 0x149c5d983610eca 0x255426587048377)))) (q (q (q (w 0x17ec23e44498a26 0x4065d983610202 0x2462237c08304f9 0x37c5bf44718cba) (w 0x1c5c7588483004a 0x420e86bf09da 0xc1c14388648927 0x21b45bc8d0c850f)) (q (w 0xad224cc309060e 0xa5415acc3104ba 0x128c32e86b4893b 0x1ee2258c3071136) (w 0x1cec1ea83f9047a 0xc24436805513c6 0x21b2259c99f060e 0x267c1848307047a))) (q (q (w 0x1a1c38d8168847b 0x10409a800301de 0x20c11e87b90af6 0x12cc0a6846b0842) (w 0x4dc41d811b0612 0x15418388930692 0xc1c44680011a1a 0x12c05781688083)) (q (w 0x1a1c0778047012e 0x19a400181350d02 0x25cc21080830052 0xa1c4f58a071252) (w 0xd24258888d0082 0x21b4686811b00aa 0x126409b883b0612 0x10600083071126)))))))) (q (q (q (q (q (q (w 0x21b468680a912b9 0x11e4cf8309060e 0xc1c436895d133d 0x26c44540978612) (w 0xbc0208d0d012e 0xc24183886d008e 0x1c0c5c8839a8083 0x27b4337832f09a6)) (q (w 0xa403689f51796 0x25cc504873b0e7a 0xfdc50389eb1be2 0x11e00080550692) (w 0x25e68682ad1b75 0x20ec017888b008d 0x1ad42518307113a 0x25c32e830708a2))) (q (q (w 0x224c020830910da 0x10624c8137060e 0x10405489670525 0xc24183886d1a1a) (w 0xc24436899f0332 0x6644cf4041860e 0x11e183830910da 0x11c052849d0525)) (q (w 0xc1c4368d0d0082 0x33f443640418612 0x11e4cf8309060e 0x66c02385270a35) (w 0xc1c4368041133e 0x10468687d10612 0x11e184830710da 0x29453082b513cd)))) (q (q (q (w 0x21b4020819b1a1a 0x11c4cf8309060e 0x6345308d0c8083 0x267c184886d0082) (w 0x1060208c51060e 0x2692023ce051a19 0x2a414981b30a02 0x343204bc0411a1a)) (q (w 0x218a0a6c04113f2 0x216c20e877b1896 0xcf4114814d0d46 0x1540c280a50522) (w 0x25c42c80411a1a 0x2984023852b10c2 0x6cc02040479a1a 0x102023c26f008e))) (q (q (w 0x21a204bc457020e 0x179429484f119d6 0x11c2a08d0d04a6 0x2d2083c0410d46) (w 0x30c43eb80b58292 0x94c491414d808e 0x5a60238c311a1a 0x216c3fc8107029a)) (q (w 0x3b407980d1012e 0x2d204bcd0d0082 0x1f5c42d87f902d2 0x3cc06880471862) (w 0x2d6686804101da 0x202c1c78149182d 0x4f448187e911be 0x30c402a80a5131e))))) (q (q (q (q (w 0x3b407980d1008e 0x376202acd0d0082 0x2d40528055027a 0x11c61880411a1a) (w 0x67c4304055812e 0x90c05287ab18c2 0x3434020809700aa 0x11c6868253005e)) (q (w 0x343418480130cb2 0x12ac28589248083 0x5c46d28844808f 0x3764467405582d6) (w 0x2d60208d6e812f 0x354a083c0410fdd 0x1044aa413d8082 0x1cc69486ec8293))) (q (q (w 0x2554289867707ea 0x53602080010caa 0x142c37683670add 0x2b520b4c0010082) (w 0x344206418d8002 0x1045ad41b38d8a 0x2c1b086b6847b 0x10ec25542538376)) (q (w 0x1044a784ce84df 0x69c6d3860e850f 0x18ec33b822f03be 0x19543d086cf050e) (w 0x225c41788f31092 0x409d894f101e 0x69c69a413b8082 0x1b8c33c89bd063a)))) (q (q (q (w 0xf644aa42878082 0x37e4148c041166e 0x234c3f6808b09da 0x32fa15ac041028e) (w 0x2540c482830cda 0x20ba183c0410002 0x2e8c09d4309828e 0xc76020864e8277)) (q (w 0x2432197c0410c49 0xad4460433d8a3e 0x1d3c4d542b5905e 0x395c0c583f30692) (w 0xa44336866f0d62 0x1c3c38b84ed01c2 0xa4600080410caa 0x33ca228c0410a25))) (q (q (w 0xb9c23844578082 0x1cc01f84068933 0x1bb430c8d290e26 0x101e0008041098a) (w 0xc7a190c0410641 0x104091431f8082 0x49602081248247 0xa0213fc04104fd)) (q (w 0x10414142818082 0x127602084ec8507 0x2b82258c04109dd 0x10456d44b38082) (w 0x138e0208518896b 0x1bfa272c04115cd 0x10469f44ed8082 0x13c6020871e89df)))))) (q (q (q (q (w 0x16ea27ac0411a61 0x10432a45018082 0x144e020865a8a17 0x19a228cc04115ad) (w 0x4001452f8002 0x14e6000866c8007 0x141a29dc0010cdd 0x1cd2283c0410002)) (q (w 0x44f8453d8002 0x151600086f08a7f 0x19922a9c0010d51 0x437a45758002) (w 0x162e02087168af7 0x189a2c6c0011735 0x4284459b8002 0x16ce00087a48a13))) (q (q (w 0xca2dbc00116f5 0x10401840338002 0x8e00080228063 0xeda2ddc00115dd) (w 0x10424f43b78082 0x15ae020856a893f 0x260a2e3c04112c9 0x1044d545cd8082)) (q (w 0x13f602084fc8bbb 0x26da2f0c0011a31 0x427d45fd8082 0x183e0008d3c89f7) (w 0x24f230bc0410f19 0x41ee46198082 0x18860008d2887bb 0x27da2c0c0010b01)))) (w 0x42d746258082 0x13de02084f68b5f 0x313c0011b09 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,220454363217930),(2,6899906535768206827634),(3,1117006519592149162),(4,986406528108871734),(9,12215115830),(12,13893034017),(13,995415378846400626),(16,127008022847647),(17,1842004685469507611),(23,1753174),(24,14020966716625668972576),(25,1824007879146070043),(26,1441184319908610073),(27,13893034160),(29,14161666199),(30,1277980),(32,63),(33,1117005966949474319),(35,856755455849129258633535242310),(38,136901748514988),(39,102816485294234),(40,16711803063),(41,1950152650922614810),(42,1612415116274950179),(46,581898014015761143379503005719),(47,69823103431125712068886550),(48,117661637238967),(50,13960339531),(51,239478555724302879372056975248413221087493977796689930),(52,11812593815),(56,155185874952025959905368638676399080857622),(57,86441553765685858700353547),(58,119309226369078),(59,1139531114798727325),(60,128105185665196),(63,37783101309053011197427729),(64,131953543487632),(66,52894747638532595771514906),(67,6752305564330484818070),(75,1035945572240769113),(81,1085494515870326952),(86,136901680922682),(88,1630431714076123171),(89,623987673120009193258102472726),(90,174),(92,68726725247035),(93,119307683184793),(94,623994323392626708838778929182),(95,544750443698991235197847158899),(96,9150404799259163885600),(97,1666451723256750181),(100,6899870500373311791134),(101,1085494518957351078),(103,534846318737317434148089176200),(108,916146359274931756155043266610),(109,940939013525403961419945697309),(115,2535583484941555220921680679804962),(117,222849156487367541195838472202),(122,132506655146159),(125,8154429270511809306781),(127,136903627784396),(128,8855477605104021061746),(130,9150639005135713214519),(131,287),(132,11806704430571552440352),(133,571983612963129055019895357466),(134,968376734893449369),(135,37782289436121743336136726),(136,1017933376915390515),(137,8523359635189951357043),(138,8117414156033902870561),(139,14228750536),(140,8855364996965287313462),(142,777501304934493963482025934875),(143,6937391256114866212516770131591240),(145,1288047087694594070),(146,1288047087694594062),(147,309519769796358257985093820442),(148,7018560560291902968517783527350291),(149,119311441690777),(150,8670987648570161209459),(151,5030609574688195362243500926296179),(156,10551785325185745502233),(157,72542412077327681185513490),(158,16174686353),(159,12214255649),(160,106394770267000144921288736),(161,508940846511677457),(162,414374600588386321),(164,5906235424),(165,129206509478033),(166,2028466292051599846406918072688663),(167,71032915284528045936205938),(169,132502896590993),(170,139103053766856),(172,4169378525912695701521),(177,2535583484941518327435183064891424),(179,118211191816345),(180,117269752556261899925921871),(185,13578424996245335941165),(186,14905419600110310195234),(189,581898317464849825275187888282),(191,119311441756367),(192,12081004712),(193,136903762043084),(196,11437373169657520209951),(197,161635054714919),(198,2028456387322359838346022978994186),(201,9298276030116714438770),(202,8523413677836462268531),(203,121510733349021),(212,10201292833),(214,136903761952921),(215,127006882013353),(216,15503999127),(217,708172733763010338040922243103),(218,9150666051479267893455),(221,1058472920454709362),(222,1504313881341321286),(223,8597025012095827361942),(224,136355549880457),(229,1342104577746755594),(230,1819512526527094794),(233,1058470170803388525),(235,8670987648569691291822),(236,102816619053134),(237,13893214406),(238,118210050777247),(243,25942769225122153660669548427196984680334556897306),(244,71032472535644281364529266),(246,98967926169768),(247,20771479611373917140677596261791432738),(248,1117024664487215279),(249,14430101654),(250,1117021912754938010),(252,9298240006267967348906),(253,138554573168781),(254,680077632351952946),(255,981904030208155763),(257,1053969318881452207),(267,277328793864097631546246447120),(273,4125806660891960694058131874778857705832775714),(274,3394610784961363705887),(278,1414162721943052317),(283,11289668611578937106450),(284,118761685827751),(285,71946777681973695237277113131657846806),(286,1441281085924638752),(287,100617462112370),(288,102816485367922),(289,102816619585650),(290,14430101663),(291,100067639189619),(292,139103053611165),(297,129208120172658),(298,202317723697169),(299,284753715123569972545816076314),(301,1058449279075868826),(303,130869429986006400537722911),(305,38385170492560083237054996131910770714),(306,37783175123059703584112682),(307,7969808679346279465096),(309,102816619552927),(311,12765561280206480253002),(312,75264635128894884081279129),(317,414381199000584218),(318,127008023109782),(319,1396146674501828630),(320,1396146674501730326),(321,1396146124410372118),(322,711617125005131806),(323,8782565638935489725668479102959648),(324,3408030),(325,837770147750158451),(326,4612194975766976880672),(327,120410416431258),(328,136127403725285994049282505562781470867474),(336,9335038901779036323954),(338,120409073901721),(340,824254947465322528),(341,623994321178661605931961794590),(344,963203791195364248659031220246),(345,1053921485226065969),(346,8855401038961144168560),(348,6491138614733418638985928229855264),(352,589433529093255469902198100119915325505559),(353,1414163272303001642),(354,1414163272303001626),(355,1414163272302936090),(356,1058472920589369458),(357,12618090910408098897945),(359,9150566931045980553248),(360,851283145722814619),(372,18740527172059267785285654),(373,14020088509751536082989),(374,1139531116342493384),(375,589388002770738416113124974973249449615389),(381,1139535512979595432),(385,85216178167850),(387,51509958094007308731010578846201298954),(388,131951999451169),(389,68722698215453),(390,61484056442545548688442607980019204146),(391,3357586677029776121870),(392,12765628834750780792858),(395,127558852731055),(397,119311441748175),(398,416),(399,175925887369248),(400,175925618933792),(401,1040451924875731058),(402,15975668589030887850016),(403,132506654728361),(404,562081301574764766021884788850),(405,9298240006267967594703),(406,8634062633025789968498),(407,32989040082969),(408,132505379938511),(411,14430052505),(413,842273747646120104),(414,8855491060922825105507),(415,986406526230118514),(417,309519770386672096487546535967),(421,59485062437019639940397353020015870024),(422,1468229558850879559),(424,1040451924674601105),(427,986399382491603098),(428,1040418382992457758),(438,76472638732920062094139546),(440,127243279833567804797796360),(441,6936818041063652671602),(442,136901614207129),(443,9150634525731381903510),(444,116562259992721),(445,118211728760977),(446,127008761372879),(447,4243030392569445408790),(448,72844680538322124993282214),(449,8523364152535823220838),(450,130306356666570),(456,10200817688),(458,968376186748395635),(459,132503232192687),(460,12175328513094859710474),(461,12175328519691929477130),(466,121510666289355),(467,8634062632476034154611),(475,68725382709277),(477,127008761307311),(478,129207314800794),(479,842269348189184030),(480,129207784546474),(481,120410953179295),(482,2287643989510386352151),(483,129206643695786),(486,1121525514999652527),(487,1044962119492493487),(490,193519952724000),(494,67797402372312751034125638329254379530),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(498,1134986279256989745),(499,127008090284239),(500,15704998071),(509,1657386792527716369),(515,214020839384263952527466664823296563112776036237107215),(516,8523328116583991533599),(517,7708211984171665776226566818062434),(518,129205167055002),(519,1121523315238363340),(520,132506654990511),(523,1121520566727778418),(524,284756435391235138336973930506),(525,7017998479299053705295269300813850),(527,826978101607127424189832814606),(529,138553096110173),(530,12470404365078758055954),(531,153522700935586343001455280150),(533,118211795902578),(534,120410819158130),(535,120410953375858),(537,1058472918575865970),(538,465522895184273126349768142905644115214346),(539,41875550185336266665605619043667525664),(546,32039412254177977467813903),(547,986388934379675801),(548,72543592885083793757831197),(549,193520221224992),(550,8523413676186657874035),(552,6174736416),(553,13356097706),(554,9335110967620082983114),(555,517964540790104090),(556,136350046224417),(557,73752592536779443454320793),(560,72544293987523164351414387),(563,1558296054712582170),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(567,127008023109655),(568,136905304801392),(579,15052993573043099418649),(580,100953275899617767240359950),(583,968391028141899890),(584,68725584314442),(585,19109721470519122307862614696784027670),(588,1121528256127279163),(589,1139531115805499549),(590,17594266599438),(591,563012083009781840),(592,74962256311735307723989106),(594,1017933926738837618),(597,1558296054712647754),(598,1010189298560023912120798412825),(599,193520221159456),(600,68722698223645),(601,1441220603993653277),(602,68725584363552),(607,986403780672307293),(608,542281208764361198688587210766),(614,199018785882147),(615,34088887451680),(616,4243237584543737692202),(623,12618090908207934595091),(625,30790016974870),(626,3246987262537337356310),(628,9335020892325443477618),(629,871610736320549318882520326214),(630,27506272499040244306853919),(631,413),(632,62128581705807),(633,1585329197147217937),(634,432),(635,68727262109756),(636,871585959134056323021737222176),(637,465561775529117575924051373723523234783266),(638,3394561215127013769238),(639,32438814507037),(640,420),(641,1441184869798633497),(642,8486430102296889712670),(643,1012721393541430119660534218762),(644,3813882065300745560858799776979029577131376671),(645,428),(649,424),(650,3357640721874572009491),(651,10551803340134145040406),(652,481935743771099215),(653,128655344132262),(656,503638508409663170661393010583121042931746),(657,896344759624742151614636867626),(658,194621209395299),(659,129208120270962),(660,15705358563),(661,15436898419),(662,15705333875),(663,218255339962378),(668,222653386473482),(669,224852409729034),(670,307039356319764441765379637276),(671,1747451636638908488),(674,1837523629186318408),(681,1769969634775760968),(682,3691380761),(684,20771215838526501430868587001634070554),(691,52174227238944534428444760434744295434),(692,4126125166682962754164105734556009662746296354),(693,517972787932479526),(695,3948013103325702045758),(698,213857293451274),(700,153523003167104309697983012889),(701,123624987840968476691021842),(702,1117024664621220008),(704,1751932692922097691),(705,70730646877534465519370282),(709,17594266632214),(710,7707625168855826912316079257256008),(712,130305953980587),(717,4317051569790144544820),(725,563012079787958289),(727,37480722275694266527842348),(728,17780290650635751623875466738102665233),(729,55497419007053436558229603100800909382),(730,86441553801713007995387935),(731,309519165997517732022256468002),(733,261232970529128458),(734,247616118444883924500303011850),(735,1135039063399415980),(736,846816880043695580120248672326),(737,1135039063399170220),(739,63779392733266),(742,6174736409),(743,55501070128021961757398629006233034769),(747,13355966618),(748,1040432130981044275),(750,6174670880),(752,1824026575273435208),(754,8338910223695779127410),(755,129205167054999),(756,63145347823026137274167280543772074015),(760,522480784197009458),(762,1121523314097250473),(763,134705409581170),(764,134704335839346),(765,124808731189362),(766,68727262249052),(767,134155586650226),(768,134154512908402),(769,124258908258418),(773,1675403390463148084),(774,112443752373284640605503538),(775,1837537374155546696),(776,136905641074802),(777,136905640812658),(778,1540278906819895321),(779,563012083009585200),(780,4026925088),(781,76473265944736565080514675),(782,1135041810500321395),(783,1135043461982617789),(784,14351814606019314769930),(786,517972787932512298),(787,1837523629790265373),(788,1121524412602171542),(789,4612194968620151078941),(792,8523229028602338467990),(796,409871550515511325),(803,8523224525002308313241),(806,9334903784442890092658),(809,1139532214310420634),(819,10552501410720838311962),(821,14315123789751604543522),(824,15089887040847405711394),(825,3449143),(826,34156139261155254525624352),(827,3514655),(828,3547451),(829,13577312604388730839117),(833,132502896558225),(836,3449113),(837,3547417),(838,1121516718168154226),(840,5821299172063615574813113483239450),(841,3514653),(842,50033148280861),(846,255041945144229759231042174993),(847,67959316865511071794808827680395640864),(850,32040223802813787805122570),(851,14794739135668052885538),(853,963870386419859479),(854,61149518423077930108209971155012288556),(855,10884029392041627942946),(857,3186987),(859,1058472919313989746),(860,3350827),(861,112443752373284640605765714),(862,3186995),(863,4243161012903638188054),(864,138555109883997),(865,12618090910408166268998),(866,10551929453568162258970),(868,3547447),(870,3383611),(871,32989308600346),(872,11437499272096421175334),(873,118211795869846),(874,2842939),(876,136355885244595),(881,3547457),(882,3187015),(884,3219787),(885,911200040096166714914433204272),(886,14315123812294747291714),(887,827043686533867342118183862342),(889,396364600662482975),(891,32438948806682),(893,12987070839973459787793),(898,1080983771161509969),(899,9298276030116244635762),(902,1121523315976626377),(903,3514703),(904,1116995523670524058),(906,3187027),(910,309519769833269760531089547290),(913,3514711),(916,14429716639),(917,10738720921),(918,579425458482892557694504747046),(920,3514715),(921,623994323983012606577692065840),(924,32342566113845914806902846),(927,8634112154473641828406),(929,972886933268275348),(930,1441184320109936669),(932,508963937866727472),(933,111230030553349177867632670),(935,1504253408134668358),(936,11585118278274758623263),(937,10671595673),(938,3481959),(942,767611684168092490685460398120),(943,3383659),(944,3416427),(945,3481963),(946,127008761372847),(947,6368961373795883989433495803322417),(948,13355924648406880313355),(949,309519165923766794971609792538),(951,127558852665510),(958,3449203),(967,120410483581133),(971,623994324019996184319509495980),(972,1017928977057505394),(973,8855491084563197567006),(974,1017933926604423282),(976,32989308665882),(977,129207314866383),(979,3383355),(981,842273746773524594),(982,96723215973969593140379680),(983,120410953343181),(986,1121520566459342962),(990,131955220938833),(1001,9187460451637516640371),(1002,8338914727845095194738),(1007,837770147146154099),(1008,1121520564580032626),(1019,1139547610090455154),(1025,120411020517490),(1027,1099002568590942322),(1036,1117024664487059631),(1044,846779546565165170),(1048,70730646661362233630933022),(1051,842274297670320242),(1055,1121511768487010418),(1061,1017928976990388338),(1065,986407080079573106),(1067,455617245100933824002987909146),(1070,1121499123901980838),(1077,279804675123404140096965189666),(1088,1121520564311597170),(1093,963872585039945786),(1100,1017933376915914866),(1111,1058472919582457970),(1121,990912328974811250),(1124,8043744286519219970071),(1126,4612194984015730008106),(1130,4026990623),(1138,842273747041992818),(1142,1058473471284396146),(1147,7505070978810781986970028349177906),(1148,842273197286178931),(1159,109413957820530),(1165,986405979695562867),(1166,7505085835300621971024521898885170),(1168,8523287577596651708530),(1170,1504246261309063238),(1171,1504264403250921542),(1173,66498631664601462463430801),(1174,13893189833),(1175,136349106446385),(1176,16174759994),(1177,827016490278240978391219650574),(1179,3383583),(1180,8670811988390866919538),(1181,270246216292581401),(1183,10551947470165694996502),(1184,10552654622728702378006),(1186,1022419931562893483),(1187,102816283074587),(1188,1612398074918617126),(1189,409860003831472150),(1193,68723436552224),(1195,193519952723999),(1196,8486484160886587252763),(1197,68723436568618),(1198,837770147750133875),(1200,12322934004626561294410),(1204,8670987648019868377263),(1205,1080950781651853342),(1206,1139531116678127770),(1207,594245071879327059109264850984),(1208,136349643120727),(1211,72543150073154032181395488),(1214,1288059732078305294),(1215,510086307623423279368828608538),(1216,9297996782740024262710),(1219,113813010776223),(1220,3547423),(1221,101167352111254),(1222,129205167055014),(1227,1139531115805270173),(1230,104576326557677773400432651),(1232,127558852591791),(1233,282280554095039643588122443794),(1236,12282306713),(1238,1040432681274695830),(1239,8670960626972464095346),(1241,1044962122311065775),(1244,3473467),(1245,1585335794418778144),(1246,1441184870067208224),(1247,3514721),(1250,3481935),(1252,3383643),(1253,1085481321462358161),(1254,3416379),(1255,16644276257),(1256,109412398870107956041179215),(1257,1558314196654440474),(1258,3506207),(1259,1245217),(1260,1139531116141191322),(1261,136353804386393),(1262,3383607),(1263,3449175),(1270,3416445),(1276,120409073901718),(1279,4161151015),(1282,409869901449396250),(1285,3416411),(1287,118211460325577),(1288,10551929453568162258958),(1289,12987624833858474311712),(1292,138550948626493),(1293,517946946456313882),(1295,1135035759427665981),(1296,4612208498113751253054),(1298,8633787858466026315806),(1300,128657491878055),(1304,15089999657227509891106),(1306,3481969),(1308,15503851727),(1309,120410080493651),(1310,128657491878086),(1314,1053962723422486682),(1316,13893156945),(1317,102816753819802),(1319,120407194837145),(1320,34155844162791870029905949),(1321,1441184320109928477),(1322,3416435),(1323,13960339607),(1325,136349642858551),(1327,13892198475),(1331,14429708442),(1332,9297870661063897899023),(1333,16174932169),(1335,129207314800838),(1339,11745411115),(1347,100954161428869262558674958),(1349,11745444009),(1350,11585073225236054728730),(1354,11585325462549315379253),(1355,14020088508102268911676),(1356,11208482970),(1357,972895730905194646),(1360,3449191),(1363,14430126247),(1364,11140579377),(1365,118761685573782),(1366,118211594494102),(1367,120410617782426),(1371,3984978655114472964138),(1376,1585335794150318160),(1377,12322888959833724805134),(1380,15503843530),(1385,106394770402113085169074208),(1393,247615514129579597174357114890),(1397,13356005721448725102666),(1400,12765628834200219279389),(1401,9298212975317508284491),(1402,127005942538390),(1403,562998336093945885),(1405,1040449725517127830),(1410,1139539913509298381),(1411,87421443293329),(1412,10671562897),(1413,13577312602188029493265),(1415,1932087675817869326),(1420,114852565058359491125714973),(1421,1657386792527913033),(1422,508955141706596384),(1425,120407194837137),(1426,1657386792527921231),(1427,963883580156223566),(1429,129208120205519),(1434,12617969311018801094687),(1435,396364600662540310),(1436,9298140883638609731611),(1438,4612208498113751007292),(1439,103367400792108542871592982),(1440,10671571097),(1441,13577366650333239771215),(1443,1139531114798792861),(1445,66194370617440249982484502),(1446,103366957998188231465033759),(1447,7600896314770914394139),(1448,132503701938349),(1449,14497276114),(1450,136904701657257),(1452,86441110967250403264217105),(1454,13208337187768711716937),(1456,1121523315976364201),(1459,9298240006267967611082),(1462,1504264403250921486),(1463,31737512876698645807292456),(1466,1441220604195176480),(1468,12282232991),(1470,13577366650333239771216),(1472,15089945614031377539106),(1473,118761684885527),(1476,7342856270845887489854323978526750),(1478,13893181585),(1479,11807033183448745869367),(1481,1585329197416046624),(1482,1085494518957662409),(1486,75263602025646816876478609),(1487,61146779970955291979548794257175543842),(1489,8855274911783164182555),(1492,1121530463204868153),(1495,11806956639297510801440),(1497,127008090284182),(1498,1630361895557636173),(1500,31738066224965565326655522),(1501,1121523865060548665),(1503,127008761258150),(1504,1855545174051389472),(1506,119857237147681),(1512,34088618950688),(1515,1585317101915709472),(1523,16644292641),(1526,14429708321),(1529,76473708738656327737770163),(1533,11812593707),(1534,87421711761553),(1535,129207314809039),(1536,1121523865061097589),(1538,127008023118031),(1540,1441220604195110944),(1541,12987624852554332733472),(1542,1080994218401956011),(1543,30225285546889652440727562),(1544,842260552030011537),(1545,23576488605835282576695306),(1549,4612194984015327379516),(1551,109411734719749163661615131),(1552,12482723873),(1553,96768768688167),(1554,282280554205729115229634494482),(1555,837768498281513018),(1556,76170222544830295817306144),(1561,810742502202261534),(1563,100617260753049),(1565,129205167055017),(1568,8375664084311025746090),(1572,102266326851750),(1574,1139539913509036205),(1575,102816082665626),(1577,131955220422673),(1578,138548934844507),(1580,136351522848936),(1581,12322906976431257542726),(1582,12282364079),(1588,11208491167),(1591,131951865233441),(1593,15503589551),(1594,11812593833),(1595,6899893027718170812446),(1596,96218677321873),(1598,120410617364555),(1599,120410617364573),(1603,990912328639144093),(1604,1135026963468754974),(1606,37782289530698984778358806),(1608,1058472916629209118),(1610,128657491878089),(1612,10604380193),(1613,1080977172481056822),(1614,119311374590104),(1615,118209782366383),(1616,13208386729564038815782),(1618,927827290380279867),(1620,11812593703),(1621,9298194954321929101383),(1622,37783101309053563033845792),(1623,74962256293718160435437736),(1624,106394770266968804477763616),(1626,101167352111263),(1627,9298240006267967209642),(1629,13355924648408021327914),(1630,31133086873890274567962641),(1633,124806650757288),(1636,7859263338288086687922),(1638,481939041164967978),(1640,990912328102273181),(1644,1040432681274720431),(1646,1062978719843836079),(1648,8043618185727237677083),(1652,11437499272096421175318),(1654,1040455772025577647),(1655,1139513522210095258),(1659,118761685925911),(1660,12765664862997775466522),(1663,1117021358166696035),(1665,1558361475721682970),(1666,1441182120080048145),(1672,1116992768984735767),(1674,11843327642267988451354),(1677,13577366650333239771184),(1678,1135036313881764015),(1680,16616952421096962606098828193041743903),(1681,9150666051479267631279),(1685,108211921663782136115421222),(1686,247614909629780805311978291224),(1689,129206173704365),(1693,8043600154838469697559),(1697,777516413888008654013172457516),(1699,111829881547431942942285874),(1700,8855274888140710928435),(1701,123323641973908741550309414),(1702,1080977170870444062),(1703,1040432681274704047),(1709,1414190210337841178),(1711,1711436585662898236),(1713,1115127104774112050517557689388554705292091402),(1715,14955417426364607916704153666395979791),(1716,138555109376093),(1720,129204361732241),(1721,102816082665617),(1722,136351656902713),(1723,1288061931101593622),(1726,12765709907790410670106),(1727,1135026962529230864),(1728,1135039057962598461),(1729,12765664863547799822362),(1732,132506654728337),(1733,131953946189936),(1736,309515236398254127625273671714),(1737,76169041660440417046806560),(1740,65288783476248604570755222),(1744,10470162465),(1745,136354072338461),(1748,9150666037726110269472),(1750,123616354661145993307029538),(1751,75263491412736369298186390),(1753,111829881506892948957519927),(1754,1139547059999432732),(1755,1135035763588415581),(1756,708177872841491411418101317646),(1758,128655344132135),(1760,131951596797985),(1761,10604445729),(1763,8855473096552094556231),(1764,1116994968276426779),(1765,1117012566837813275),(1767,1135020366264770638),(1768,1135039057962598493),(1770,1135024764043100249),(1772,1035911484024758359),(1773,9298240005716868702286),(1774,940910601039015841510602686524),(1776,1585329197415661585),(1777,9298140900131283918875),(1783,1657393389933256721),(1784,1585329197147611168),(1785,15503581354),(1786,8043708259925788049435),(1791,131954684067921),(1792,1053959970750283865),(1796,10604478497),(1797,113260301500449),(1798,1139531116342124698),(1799,126454441230369),(1800,824246153520562329),(1801,203417369329699),(1802,562999986569592864),(1803,120410617757789),(1804,10201727009),(1805,8276094658303894024842818558877725),(1806,109412029908202684592807978),(1807,104576031409769848825667615),(1809,16644972668),(1811,128655344197807),(1813,76170370235879774339989534),(1814,940906972121243738287561424925),(1818,11409014833),(1820,69291121041790809157195973726378098714),(1821,7018293144695921571928420030791706),(1823,123616834470147793982201890),(1824,1080950781651591198),(1825,1873559573567758368),(1826,119856431841313),(1827,128652524994593),(1828,119857371365409),(1829,128653464518689),(1830,1193225992035504769351963476334033625973735442),(1831,1040450275608232111),(1832,128653061865505),(1833,102265252167713),(1834,10671570977),(1835,15052993573043837698114),(1836,1585314902959194137),(1837,562993938047434781),(1838,3800425643785434152982),(1839,48383880814624),(1840,8855419042361449373723),(1842,517946396431958042),(1843,846853145309220564801958363154),(1845,3357573164031870754841),(1847,129207314800841),(1849,4612194984014454964272),(1851,911200040096166714917453103134),(1856,792357796324418876072712863776),(1857,8855401038960740999249),(1858,37782289562225833249341471),(1859,508940846780121105),(1860,1040433780786323629),(1862,1135026966689980494),(1863,12618036865563303231567),(1864,100615985537169),(1866,129205972459695),(1868,8486322015906839584791),(1869,1080966170586767418),(1870,55497419007054343473973257905663180870),(1871,86441406101657428185833501),(1872,1010265462141132818458998226976),(1873,64475265903537215234865255472750149664),(1874,6368939089060312379133258705018920),(1875,16644177953),(1876,1116981228944457744),(1877,1612345298024603689),(1878,8634112156672665083962),(1879,1053962173465092266),(1880,391858252256100374),(1883,104576326557677776622018591),(1885,128656753508535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457767 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fa075c00101d5 0x104502462f8082 0x18ee0008d668c67 0x2bda31ec0411441) (w 0x10458e46418082 0x193e0008a508c93 0x42232ac0410f59 0x10413d41098082)) (q (w 0x16c600085b084f7 0x2eba32cc04116b1 0x4243465b8082 0x19960208bd0890f) (w 0x358a334c0011c99 0x19a336c0410002 0x3972033c0410002 0x104690466f8082))) (q (q (w 0x469646818002 0xae602082b88d0b 0x2cf21a1c0410685 0x472b46878082) (w 0x1a860208ccc8d2f 0x396a351c041156d 0x10439c46a98082 0x1b1e0208b4a8d6b)) (q (w 0x3a1236bc041166d 0x460946e78082 0x402082ee8de3 0x1bd6020885685df) (w 0x17c237ec0411851 0x10474045f18082 0x1c2e0208da88dff 0x3a1a389c04112fd)))) (q (q (q (w 0x10426747178082 0x1c6e000886a899f 0x19d20f3c00103cd 0x10418746758082) (w 0x1c7e0008ea0861f 0x1a42390c0011c35 0x10475146918002 0xa36020828c8e5f)) (q (w 0x7ba0a2c0410289 0x10425641ef8002 0x1045c744ad8002 0x1ce60208e348e6b) (w 0x1562155c0410555 0x97a2acc0010082 0x104554425f8082 0x1a76020869c8eaf))) (q (q (w 0x15e2158c0010561 0x10426045798082 0x145602085148983 0x1a52315c0410c55) (w 0x10438e46958082 0x1d660208e728e3b 0x1d22399c0410e65 0x10416047498082)) (q (w 0x1a7e020869e8583 0x159a3b8c0011b21 0x437645678002 0xba602082e88ddb) (w 0x15ba0fec04103f9 0x10420f456f8082 0x173e02085ce883f 0xb3a094c0410251))))) (q (q (q (q (w 0x10406042cf8082 0x99602082648183 0xdfa3b9c0411d61 0x104042437f8082) (w 0x1dd60208976810b 0x306a3bcc0411c29 0x104268477b8082 0x1cb6020872c89a3)) (q (w 0x4623aec0410eb9 0x10409341198082 0x1dfe0208980824f 0x6000804100e1) (w 0xf12038c04102c5 0x10419241638082 0x1ce0208072864b 0x98a0a1c0410285))) (q (q (w 0x10421342638082 0x8ee020823a878b 0x364a213c041086d 0x1040ac44378082) (w 0x1afe02086be82b3 0x124a224c0410891 0x12d423840418082 0x169c0d3821688e3)) (q (w 0x1e060ee80b48927 0x48a002c00511c9 0x1a2c033897d004a 0x296c3a386e31312) (w 0x3fc43f87ed0896 0x20c05580a10986 0x23cc19f84bb155e 0x200c23f842f1092)))) (q (q (q (w 0x40c2254067828e 0x24dc344873b016e 0x22449d81390d36 0xa5205bc147053a) (w 0x245a07fc2430156 0x203c05b87ed0d1a 0x11fc03380d101e2 0x2a9c07f887f1006)) (q (w 0xf0c4174067885e 0x434417406780ce 0x2de6378dc1028e 0x243407fc98d0169) (w 0x238c2388047071e 0x1cc438788c1016e 0x3c48b80670a16 0x11dc1a0841506ba))) (q (q (w 0xf5c092404788f6 0x15d406f85150207 0x1bb4608882f00e6 0x1ef41fa880f0cee) (w 0x524224850b08a2 0x11c23f884911e6 0x230405b806711c6 0x19c369817e80cf)) (q (w 0x251c2674047808e 0x138c11480b70246 0x77441780470106 0x11a033c50b0cee) (w 0xa743f640478142 0x2d443f8067008e 0x77409740479b16 0x2de20a877280cf)))))) (q (q (q (q (q (w 0x1862086c0d50d9d 0xfc42ee412f925e 0x1fd435488348273 0x120c240853c83bb) (w 0x27142ee89570e9e 0xf0e277873b0a26 0x1cea224c3d908d5 0x10bc25d447189de)) (q (w 0x1a2e387850a8d13 0x32ec2c281e30b75 0x146c05a41e3871e 0x7560ea80b48d37) (w 0x133a369c1990169 0x375465e478385be 0x23643f9808d11b2 0x23a23c6c72b0f13))) (q (q (w 0xfe40ad88150d2a 0x8446d686968d2b 0xe2c2678149041a 0x213c47f891309fe) (w 0x1772108c89d07f2 0x12042d984ff8762 0xd2449288ff0906 0x8442bf8e5f11b2)) (q (w 0x128c152889d1432 0x20541a489250d2a 0xfe43c4878d02b6 0x2b0a108c68b11b2) (w 0x25434e42a58d16 0x84646c8211106a 0xfe40258a690549 0xab465a42a591b2)))) (q (q (q (w 0x2d40a4891f1baa 0xfe41088885054a 0xa963a786968423 0x1a2e04984630af6) (w 0x16f61b283b30b79 0x2d234ac1df1849 0x137c31d469d8412 0x142a3c4cb3f0692)) (q (w 0x2ac0f9478d8e46 0x1da61c987688f23 0x1e4e161802b0589 0x1e7e3d082770b15) (w 0x15a23d2cd15063d 0x147c17187550efa 0x186428985010cca 0x2124479890d12a6))) (q (q (w 0x9f613e802e8ad3 0x212a3d4c5750cd5 0x51c40e47ad8a4e 0x1eee0a388348f63) (w 0x360a3dfc9bf09f1 0x1302163c2c70daa 0x20c23c46d587ee 0x1f0e041828288f3)) (q (w 0xbde17b85590c31 0x142a2acc59f09a1 0x21fa3e5c349161e 0xdbc5dc47d19a92) (w 0xc846f882510faf 0x94636d873b063e 0x79a318c6311359 0x177446a86190d26))))) (q (q (q (q (w 0x58a0f3c9d508a2 0x13fc1ef41638c5e 0xf7e285870f07e6 0x94227fc0df0ae9) (w 0x1a4e2ea85d303d6 0x1f661058d4f0169 0x1f76543870507c1 0x162c09284070835)) (q (w 0xd9c2ba86ec880f 0x1cc06f84a9124a 0xfd41fb84068837 0x142c398867707e6) (w 0x12a610c8c98880f 0x99e050801704cd 0x976134825d0c01 0x2d2134c8190169))) (q (q (w 0x61414142018402 0x12a625480b48fc7 0x5d23f2c355022d 0x65c4d745e18bc2) (w 0x27604e8b068fcf 0x16e03183c900b5 0x370a031cbed1931 0x18e5f68063002e)) (q (w 0x81c10481b703d9 0x2d2104c0b503db 0x12a40c043c998ea 0x16c13380cd036e) (w 0x31c03e8337022e 0x38246e180630142 0x16e5f681371932 0x370c02d849517cd)))) (q (q (q (w 0x87405a405b97da 0x1f650c8a1a80c7 0x247a063caad022d 0xc541bf4105820a) (w 0x3224255421d9436 0xe3c3848a0b1c3e 0xec23a426798b6 0xcde61d80b4862b)) (q (w 0x2d21bfc34f022d 0x57439440c98192 0xfd4221859a8e13 0x12d46af871d0062) (w 0x18cc17384c90ef2 0x13bc36d831d13da 0x11ec18d847c8e3b 0x11f60308e268637))) (q (q (w 0x392c7288b091c8d 0x1fae01d81328e53 0x1fbe2c58b8304f5 0xe6a0e6c5390399) (w 0x17721cdc52f0e02 0xd941ea452f87ee 0x135c307869708d6 0x1c0606886c688d7)) (q (w 0x13d43648dbd0505 0x1fe6364827e8feb 0x1a8210fc21f0169 0xa0a015c02b005a) (w 0xedc47447ff8466 0x118c2bd43b7900a 0x313c05a48058122 0x86e10d80b49013))))))) (q (q (q (q (q (q (w 0x2d20e7c1cf0169 0xd2404b481186e6 0x17d62fa80b4812f 0x2066420800111bd) (w 0x2d240fc2e7065d 0x7d405a425b84b6 0x208e17189bc83eb 0x2d2421c19b0169)) (q (w 0x6cc05a41f183e2 0x42608480b490a3 0x142c24e87230891 0x103405a44498292) (w 0xca417e8372881b 0xdce21980b48653 0x10d2219ccd90169 0x1c8c1b280250766))) (q (q (w 0x1b5c2c5849d08a2 0x210446d81490a16 0x20f42de43b38d7e 0x112422881491172) (w 0x11a42c5849d004a 0x10d636b850b0e46 0x196a102c2050169 0x64405a446985ce)) (q (w 0x16f649c80b48323 0x1f6235fc1850501 0x1dc419747d9852e 0x47c37286ec90ab) (w 0x52439186c306ca 0x2d208fc50b08a2 0x1c5429f4365996a 0x10d428286d68dcb)))) (q (q (q (w 0x49401687ca8a0b 0xfd47478419008a 0x26244ef89c50e9e 0x140428984510292) (w 0x1fca36bc34909ea 0x14e43584715896a 0x1074446418b8316 0x111409245398466)) (q (w 0x1cc433b863319f2 0xc4c3b346b18a16 0xabe1578d988627 0xc7a0cac195195d) (w 0x2543ff42238446 0xd243a785088ecf 0x3782284cb9307ee 0x1bb62ba86f10dda))) (q (q (w 0x18cc34b80910a75 0x21c208fc11f0082 0x21dc04a88390dae 0x3a6402047cb812a) (w 0x1ffe415884511be 0xd243b9874f0831 0x231442688fb1726 0x1c3c277873b122e)) (q (w 0x162c01284830a16 0x19244824845893a 0xa945c94857917a 0xfdc23182a5900a) (w 0x2114462884d11f6 0x1c3c277873b122e 0x1f2c28248458a16 0x15d4299853e8a0b))))) (q (q (q (q (w 0x137c1c9851f0a92 0xd244b085090e9e 0x10622a4c0551726 0x1f4448e47cb9782) (w 0x2dd23e8c31d14aa 0x13bc36d89530626 0x227242cc31d139a 0x16d647488850b6a)) (q (w 0xd0e43e834310e9 0x6ce44281b30b69 0xc3a42dcced0169 0x21b4670811f133a) (w 0x2954709850b0e62 0x10208fc41d063a 0x30c709811f012a 0xbc20e831d14aa))) (q (q (w 0x47e3628e3a8083 0x1c242fc1ed1359 0xb9c3bd486185ce 0xa32431c7bb1912) (w 0x219e41a88659912 0x2444435c3f70d69 0x231447389171212 0x3a3c1a484ea90df)) (q (w 0x239c48b890907ee 0xab432344eb918a 0x21ce04a858a8c8f 0x284243ccd4d03b9) (w 0x142c33b88830086 0x21fa443c833005e 0x20e4436887d10c2 0x19643e6489190ee)))) (q (q (q (w 0x142c33b8833118a 0x231402183e0913f 0x52438784631066 0x21c21f0c50b113e) (w 0x231202ec09500ba 0x446244639726 0x1d7244fc84d1212 0x201434b46af8d5e)) (q (w 0x1d32402c70f0ebb 0x217a450c5250a76 0x119a318c19b0c62 0x18c2233c5dd07ae) (w 0x372442fc58b0106 0x229631081689147 0x23ec4418911029a 0x536285867700e6))) (q (q (w 0x19dc09286c108cd 0x282c32f8dc90a16 0x173a233c11b0512 0x119c47345cf88fe) (w 0x3d2233c11b17ce 0x35f444a48a78a4e 0x22ae08d8be69153 0x2a32088c1110ea1)) (q (w 0x22b6441891f05ce 0x1d42085c0830215 0x1a644e6810f0bb2 0x394173810b127e) (w 0x2540dd802e8217 0x217c05a410f8106 0x2d234ccdf50bb3 0x228c05a410b8216)))))) (q (q (q (q (q (w 0x226c237894a9147 0x228c462846f8082 0x231a458c4670a82 0x119c46248b38216) (w 0x2bec04184e49177 0x30141f883310856 0x226c07283e708fe 0x247a458c8bb1162)) (q (w 0x226c017865f0dce 0xb9c26748b19162 0x22c645888e69177 0x272a465c11b1c15) (w 0x232c110c0b50442 0x22c408d8c9908ce 0x2d420d885e88cf 0x142c2ee86770e1e))) (q (q (w 0x217a458c3f70c92 0x19aa465c0b501ca 0xb8401382130c42 0x1a04187894b05c6) (w 0x245c11987a10dee 0x39447d884d1106 0x114109866c8def 0x228c37b889a919f)) (q (w 0x234e47388c508ce 0x245a451c8a311cd 0x1504237446788ce 0x239c45188d307a6) (w 0x9442ea446f9156 0x128405a425187ee 0x223c41d88b08943 0x239c08d86991196)))) (q (q (q (w 0x220c087814c8d33 0x1cec4a58b93109a 0x119c34c889b09de 0x53647388c508de) (w 0x119e041863110d1 0x11be29985350ba1 0x9f21ddc3bb0169 0x252c13ec083012a)) (q (w 0x226c451814d1106 0x348c05a414d91ce 0x18c628e88988ba3 0xeea0a6c1470299) (w 0x177c1e746998a4e 0x66c1928297040e 0x12ba0cdc0b509ea 0x1c7a192c3f309ae))) (q (q (w 0xc9414f8671090e 0xac631082b0853f 0x5244c4870f0b9d 0x221c1e7c4f50a16) (w 0x231a243c3f90236 0x15fc42c45cf90b2 0x21a6441891f11f6 0x21a20bdc17b06ad)) (q (w 0x66e0cd889b0cbe 0x1e9c128c76d04a1 0x245c426854105c6 0x14f406a8d5a90d3) (w 0xdbc22083b90b5e 0x26fc2ea8b931be2 0x1b7c37086cd146a 0x21a432d86750db6))))) (q (q (q (q (w 0x23ec31b857f0946 0x2d236fc91707ee 0x21a610586e198e6 0xa2c05a46df8dbe) (w 0x66c36f814c8517 0xb8426746df9136 0x19e452a83130a42 0x13d4144820f0426)) (q (w 0x220c48b82330d02 0x1b7c08d88fb109a 0x226c0cd857f0a82 0x198a36fc8c50c6e) (w 0x2d20cdc6df0336 0x229c05a4195832a 0x1a5a443c19b0dbf 0x162c39d8023064a))) (q (q (w 0x1282224c44909de 0x233a250c8870336 0x1a0424e88a3841e 0x1b6c4118250914f) (w 0x220c45389169047 0xbc02e88fb109a 0x53444384a10faa 0x231444d819b0a4e)) (q (w 0x66e20880b480bb 0x172208c95d0169 0x17602e82690336 0x172250c42d0f59) (w 0x1f64267405d9156 0x1eb632f8a190c32 0x14be444852f112d 0x46c2ec8b931745)))) (q (q (q (w 0x2d3c65281e68fb3 0x1f6445c883d1002 0x14bc08d87a70e76 0x204a3d6c4c30f5a) (w 0x142c33b88831d3e 0x35445647d9805e 0x55427a86791026 0x226c3ec8b9502ab)) (q (w 0x1eb40a6805d0a5a 0x20c6bb88129003 0x221e285867708f6 0x11fc443835502a9) (w 0x1e9c3ec873b0896 0x5343d688010a5e 0x26cc05a41558986 0x11221aac52d0ada))) (q (q (w 0x2134441891f012a 0x226c462852f91f6 0x14b45ca8355005e 0x1cec605435580ba) (w 0x139c0cb835509de 0x2f9c261814d02aa 0x11cc3ef41558236 0x33b40cc80d10976)) (q (w 0x55405a852d10be 0x1c7a0aac05d029a 0x48428383558d2e 0x1764224832501c2) (w 0x23ec42688c5123e 0x142c33b84ef0e76 0x197c0aa802f08e7 0x8cc11641559136)))))))) (q (q (q (q (q (q (q (w 0x8b644d88831026 0x71c10b804b090d 0x2dd44ad81a70532 0x220c48f82330d02) (w 0x171447d884d1136 0x13bc36d8911118a 0xf3a0aac15500ba 0x197c0aa43cf87f2)) (q (w 0x24dc233851682ab 0x226c172865b0db6 0x174296819488cf 0x1d94017448782aa) (w 0x245c05a88a7012a 0x2134462889b1106 0x2d228bc52d11f6 0x14d4592456d8eca))) (q (q (w 0x121c28b45338a66 0x556455805d02aa 0x1b6c32f8469123d 0xb0a243c89b09de) (w 0xa6c33682e3038e 0x1b14508818901c2 0x19cc33c837d005e 0x140427a82330cee)) (q (w 0x244424388830a16 0x14b447d884d1136 0x256c427437d80ba 0xdf40aa448782de) (w 0x174296819506fb 0x120c1a6846c832b 0x383436386f9082a 0x25436280d10046)))) (q (q (q (w 0x245c441822d020a 0x142c3918677109a 0x65444d84f50cf2 0x15041be81b5005e) (w 0xf4c02e852d029a 0x13020aac8ab02aa 0x23143e6804307f2 0x6546c480b4832b)) (q (w 0x11ca0cac02f085e 0x2f9c0ca889b0cbe 0x6560a681550236 0x12f432d8387183d) (w 0x1cec06886e30ebe 0x6d66f882630e8e 0x17743b08bb50a79 0x6d424184810512))) (q (q (w 0x139c28e8323005e 0x204c3318d230c6e 0x245c05a846707ee 0x53425188c5032a) (w 0x46c5f388fb02aa 0x3aec02e89111136 0x1e7c529419580ba 0x13bc36d80d505ca)) (q (w 0x1e7c068832c836b 0x197c48f82e716ea 0x14ba131c4ef0db6 0x534131802f0cbe) (w 0x226c08d8be702aa 0x17446281951106 0x254429802e84c7 0x1c2c453847f0106))))) (q (q (q (q (w 0x5344628263122e 0x2f9c42688fb02aa 0x654441889b0236 0x130c068868884c7) (w 0x2bec04184510b16 0x5341f3842f08fe 0x19141da859a8647 0x1e5417385dd0172)) (q (w 0xbac338437d89de 0x135c23582eb8b36 0x1b1c241848106fa 0x1c8c068829b0532) (w 0x162c174873b0f2a 0xed604a84ef0a16 0xc8c017865f123e 0x244444d884d11f6))) (q (q (w 0xc8e0a6888300ba 0x17a1fcc1b51105 0xf9c23f8e0d01a2 0x17e2178afb0106) (w 0x1c64241834d1ccd 0x37401186c70df2 0xbc04a86c501a2 0x142c02f86770e46)) (q (w 0x245c1fc8813020a 0x220c13183d30646 0x21345f3889b032a 0x17425185410236) (w 0x2d202fc14d02aa 0x1c042c5410588fa 0x556011858a829b 0x6560aa808f0a75)))) (q (q (q (w 0x432131c689005d 0x82c30c410d85ca 0x3546da84bc8647 0x308c05a434d81a2) (w 0x2d4041895c87f3 0x19dc08d89411106 0x1bdc46244678a16 0x119c139847391ce)) (q (w 0x244358447d8cbe 0x9c17181cc8983 0x220c7328a1b011e 0xc3c260802f0f22) (w 0x2134473894101ca 0xf4c28586770236 0x19fc37483988983 0x12637880490a2a))) (q (q (w 0x3942c088db0cd5 0x2441d884448733 0x11f21d8c4571d6e 0x111644d857f0982) (w 0x160423ec0450249 0x133c170866b0c42 0x229c189820f0426 0xbc1ca88830d02)) (q (w 0x23ec4628509016a 0x245c44d8909109a 0x1c3c33b84ef0e76 0x13d433c850b0e46) (w 0x113c4958c5c8983 0x2ffc1c284e705da 0x204c44182df1cde 0x43473286cf0f9a)))))) (q (q (q (q (q (w 0xd342cf81c504aa 0x75c1d185950b3a 0x245c277876d0982 0x128c2bf852b1136) (w 0x56610a8158821b 0x4320ebc3950169 0x436222865f00be 0x226a176c27308cd)) (q (w 0xbb632f82ed08e6 0x1116176810d1d75 0x7243788d050cd9 0xc3c0478e65038e) (w 0x24444a0888301ca 0x46c47d884d11ce 0x142c33b84ef0db6 0xbb41e984451136))) (q (q (w 0x211401742ed821a 0x242438580b5072a 0x1cda222c65f00be 0x1da45da84dd032a) (w 0x147c5c98441036a 0x245c462870b1106 0x1cec42689091222 0x18dc222889b09de)) (q (w 0x43408d82890ec2 0xbb4251805f0cbe 0x20c0f9802e832b 0x12ec068858b0d8a) (w 0x8cc27385f3082a 0x2444441822d0a3e 0x1df428586771212 0x226c27a86790a02)))) (q (q (q (w 0x17c08681951d76 0x1604335410d85da 0x27b42f48750832b 0x1b6c36e86cd1392) (w 0x82c62e422d85ce 0x21644a980b51106 0x43444d891f11f6 0x43448f42ed8afe)) (q (w 0x71c2d38586888b 0x384158866a838f 0xaa444188ad0532 0x1d840d381c7016a) (w 0x254c26786770cf2 0x142c28f84f50512 0x23ec42689091222 0xbb444d844505ce))) (q (q (w 0x43608d805f021a 0x82c154cc5d0169 0x168458d860e8563 0x8bc33442ed8d3e) (w 0x11162c587a100d6 0x113e1fb841b1725 0x1a5c37882151781 0x389c4418b351422)) (q (w 0x23141d18023016a 0x23ec06e80e112c2 0x19dc2778387109a 0x245c28587230e1e) (w 0x1a2420a802f0cbe 0xd3440984e71c1a 0x3540688909123e 0x119e04a82e8869b))))) (q (q (q (q (w 0x17c6e5834d1135 0x2ac19f434d821a 0xde4507811688e7 0xa4c11f81ec8983) (w 0x2ae0558199193e 0x8fc62c4293816a 0x66461b89a91892 0x162c04587f1016a)) (q (w 0x1a0228bc293005e 0x1884160452f9146 0x162c27a8143007e 0x14bc0f988c4807f) (w 0x2540178e23122e 0x220c2c5830f0106 0x23ec42688e70a2e 0xb0644d834d021a))) (q (q (w 0x7b64c5819903d9 0xa5228bc2970de9 0x2d40cc81ed047e 0xd34086858b0106) (w 0x7b60e287388333 0x230c06383a10a51 0x139c274842f0faa 0x224409802f0fe2)) (q (w 0x20c44181b5012a 0x162c08682c11136 0x31e1a6805f0332 0x2ab429487e70255) (w 0x1fcc21787d510a6 0x2540448815005e 0x31c44e8885036a 0x17c0cc858b0106)))) (q (q (q (w 0x31e160834d021a 0x6666f8847f1005 0x2ffc3db81e906f1 0xd3608682928583) (w 0xde6441879f099d 0xb9c47380e5069a 0x1a521a6c0c71136 0x1e8426781a70122)) (q (w 0xbc4a9858b0d9e 0x3941bc8273069a 0x23ec44d88e705ce 0x133a1a6c0c7021a) (w 0x262c05a44e98a2e 0x12d423f87ee8a2f 0xb41cd45878992 0xe6e56183e3075e))) (q (q (w 0xe6a1d7c0d108e5 0x231444f83490242 0x2424426850b0e1e 0x344251857f077a) (w 0x141c34b43e381ba 0x227c1928e8f0242 0x19dc277873b118a 0x213447d850b0e46)) (q (w 0x1c1c20a81051212 0x128c1f185290f3a 0xebc01780e101a2 0x14d432141058c6e) (w 0x17c08243af8a6e 0x31c44d834d021a 0x77c1d789a2820b 0x69c3ca8091049a))))))) (q (q (q (q (q (q (w 0x133c2c587a10d9e 0xa4c017895309de 0x9cc44d82e7020a 0x18ea082c0c7021a) (w 0x1be271849d00de 0x1e7c06880a1067d 0x93617384cf0012 0x23141de83b51221)) (q (w 0x242444180950002 0x1e541d784a3109a 0x35d4126802f09de 0x41444d82e7099e) (w 0x4341a6805f018e 0x226c173837901a2 0xdfa063c0c7020a 0x20c082c31b091e))) (q (q (w 0x492086cde30246 0x2a6c08b424d8d22 0x3441de431b8256 0x6621bcc6c5069b) (w 0x22ac063437f88e2 0x242459f88e6818f 0x11c62d1867a87c7 0x31a0a9c1530169)) (q (w 0x1974063448f8cc2 0x212447984068a0f 0x14d63828e611182 0x13722f4c52f061d) (w 0x1db231dc73707be 0x225a321c5330f4e 0x19a61fb89190216 0x3a34173822d0cb5)))) (q (q (q (w 0x1c143348889118e 0x19a61098320845b 0x2232085c10b1231 0x378c32d877905ce) (w 0x19ee27785d90db6 0x8cc3a8422d845a 0xfdc33c8889118e 0x326c382853509ea)) (q (w 0x21fc1738a1a8a6b 0x19fe7308919112e 0x1a4644687791139 0x23a442785e91109) (w 0x11dc4e48d028bd3 0x12bc04180750e76 0x13246468a1b005e 0xe6234ac0e50dce))) (q (q (w 0x133c109820f0532 0x210443a8a1b0d02 0x190c2f482e70d2a 0xb9c34a45e98d22) (w 0x1a442f488b7118e 0x141c11685350cfe 0x3a6c444422d891e 0x42c1fb88b28a6b)) (q (w 0x1bba085c7050a6a 0x154c1b3836f16fa 0x42c33d45538dd2 0x42e063848f0cba) (w 0x3941fb871d1231 0x231c746828c8bd3 0x1c1429a85e91182 0x19a614d86688bd3))))) (q (q (q (q (w 0x1d6c0ba81730e5d 0x37c01880330aea 0x22a408784fc82e7 0x27b4039866902e6) (w 0x1b8c4c489c9146a 0x1d1c39d87410e7a 0x225c43684c9095e 0x223c41d889d1112)) (q (w 0x6ec43e41738a82 0x1b9c264876b005e 0x21c443f808305ce 0x39408d80b3110a) (w 0x10541a082668167 0x1fcc24a847708f6 0x20c08780891226 0x6ee3bc811b1296))) (q (q (w 0x6ec0178095114d 0x231c3bc884f11fe 0x5cc05987791232 0x229a059c65d0bd2) (w 0x223447188db1082 0x43c43088e082e7 0x21d446d884102e6 0x22dc474888d11c6)) (q (w 0x123c116865d0166 0xe6a059c10b018e 0x1de4056410b8e1e 0x197446340ad8a6a) (w 0x1454039857482e7 0x17741c7867702d2 0x14d444a850b0292 0x6ee447883b1112)))) (q (q (q (w 0x63429d86970d85 0x131401480910762 0x3adc4a5830f0c66 0x15fc05680e5044a) (w 0x384c28587310e46 0x63620e85010efa 0x1a5c42b83470d85 0xa4048853b0a8a)) (q (w 0x252c1878633098a 0x6ec07282251d6e 0x1df40618e13031a 0x142c28087230e62) (w 0x31c0eb802f083a 0x15ea0c6c48f0166 0xa7c24583dd06ce 0x83c39380e101ba))) (q (q (w 0xc942a984e90426 0x23a4173895316ea 0x110446d88410cba 0x142c38781490bba) (w 0x1b6c2bf85090afe 0x1c3c277876d0e76 0x6ee420850b0e46 0x2eea133c65d11d1)) (q (w 0x127c3438b750ac2 0x99c063439b85ce 0xbc241854884cf 0x23841cd82668763) (w 0x52436d847f0376 0x1c1445b88e309de 0x2cc0c6888d11be 0x31a0c6c48f018e)))))) (q (q (q (q (q (w 0x201432440ad815a 0x213c1fb850b1296 0x131c373891911fe 0x1b9c0b9865d044a) (w 0x31c0568293005e 0x42a056c18d091e 0x13a41a480910242 0xbc40c82e70a16)) (q (w 0x15fc32e80ab11d2 0x210445b80b5111a 0x218447440ab91be 0x236c471888d0cba) (w 0x31c05588e11082 0x2cc247818d015a 0x2b642c88e88157 0x2ce29a865d0d21))) (q (q (w 0x14ba085c587118d 0x221448c88ff109e 0x42c072830f0e3a 0x16d2085c0e50cba) (w 0x1b9c28586770cba 0x42e059810b005e 0x20c464852f0911 0x142c453847f0e1e)) (q (w 0x22dc43a88e30292 0x42c42088db0e0a 0x2ac063848f0166 0x524145888a8157) (w 0x42e247853503ae 0x220405a8e89184d 0x31c101852716c2 0x203a085c10b016a)))) (q (q (q (w 0x130c2738ba3049a 0x63647988490236 0x2bd20ddcb670979 0xad422482ad0106) (w 0x46c42488f31232 0x1482112c0c7005e 0xaec42782510426 0x14cc17382e105c6)) (q (w 0x15fc28382250cb6 0x1b6c247810b0a82 0x14043be84ef0eda 0xd52112c1d70bb2) (w 0x23cc48c83250046 0xee42c4424d9092 0xaf429e89130716 0x14cc240848305ce))) (q (q (w 0x934324865b1726 0x1cec36d84a30cba 0x176406a84ef0eda 0xa243b08225005e) (w 0x2ac063811b03ae 0x1c6a112c48f0216 0x5ca128c4d30c12 0x13bc36d865b05ce)) (q (w 0x42e08580c7044a 0x23b435b800d0c51 0x31c05a8203033e 0x484274410b8216) (w 0x23ac48582e70892 0x5ce2808aa100aa 0xec20cfc6970dad 0x1c3c3918aa1072a))))) (q (q (q (q (w 0x140405a84410e76 0x17740a484ef0a16 0x128c44988970a6a 0x1c3c20f849c8407) (w 0x19740b942258a16 0x67a133c905044a 0x494112802311e6 0xa2e285867707be)) (q (w 0x67c07e83f30785 0x137c08d88f30276 0x4ee28587230692 0xfdc29987210785) (w 0x13bc3b6873b0276 0xebc0cf413b8692 0x14ec09d82e7064a 0xd2426f828b008a))) (q (q (w 0x1c8c27787950e76 0x2a8402a82670a16 0x80c0eb802f0a02 0x2ac25180c7091e) (w 0x10041b8413b8216 0x5434b83470ac6 0xa3410984d70c1e 0x197446389530b56)) (q (w 0x22c2c080230cfa 0x22e445e849d024a 0x19dc280883d1112 0x1bc200ac8c10a16) (w 0x16ac27480e101ba 0x5428388c705ce 0x23040638889107a 0x4ec0eb802f091e)))) (q (q (q (w 0x34427440158216 0x225c48c82e708e6 0x54330865d06fe 0x1a5a045c0c70156) (w 0x4ee3a780910af6 0xd2400082a50c91 0x223c44988970a6a 0x142c38784ef0e76)) (q (w 0x80e2808aa100aa 0x9341c3818d0979 0x894092893301a2 0x1c3c33b84ef0e76) (w 0x1264274418d8a16 0x15448280010242 0x89606385011542 0x5cc1a4813b0001))) (q (q (w 0x19245c985330cba 0x80c0c6822507ee 0x2a84045802f00aa 0x140439d876d0e1e) (w 0x42c25184ef0a16 0x31c05580150cc2 0x2d45fd82868117 0xb9c4a9820b041e)) (q (w 0x123c4608507118e 0x22c45c888909ea 0x162a00ac273002a 0xfcc390406f80de) (w 0x1143c4853b0832 0x1b1424184df0ee6 0x14141a480951422 0x20ec449888910da))))))))) (q (q (q (q (q (q (q (q (w 0x13bc39d811b111e 0x22e28587230cee 0x1e2c14885310c19 0x55406e81a50532) (w 0x25436287670312 0x19cc28586770466 0x244a085c5010efa 0x112209dc8ef10b2)) (q (w 0x25408582e7075e 0x14ea085c4ef0f2a 0x1a5c26f802308fa 0x22142828349064a) (w 0x154085887b10ee 0x19dc277873b0236 0x1404550850b0e46 0x1db4349861882e7))) (q (q (w 0x8c092418d89de 0x89628586770a5e 0x14bc11284410c75 0x1cec32186491726) (w 0xc5a112c1b509de 0x14a133c1170ae2 0x1fec2cc874701aa 0x130c07d83cb1726)) (q (w 0x29dc1e2405390e2 0x3445d980830016 0x99c1d08053097a 0x22141738b530852) (w 0x14b4436807510fe 0x123c05580b50eca 0x14e06380150a0e 0x225c29a88690319)))) (q (q (q (w 0xba207dc5411076 0x11d404185511752 0xe8470b426788ee 0x99c23f81830896) (w 0x17bc2f98605082a 0x1df4277873b0466 0x99e296851d0a02 0x15b413380fb1111)) (q (w 0x14c06380ab091e 0x3ee427822480a7 0x5c442388cd109d 0xc943ae422582da) (w 0x221408c8c9b0892 0x21c443b886d1072 0x142c38784ef0e76 0x1bc71f869684cf))) (q (q (w 0x14d43158325031a 0x223c41d889d112e 0x1be04a84ef0e76 0x1bc3b3816b0215) (w 0x25421a85010ce6 0xa1e38b86f08217 0x2304145c0dd05ce 0x42c444883d118e)) (q (w 0x99c50886c5004a 0x14c017850b0cee 0x5405584a30a82 0x5ea029c507091e) (w 0x8bc1b187a101a2 0xa7c43e82a30916 0x130c10786cb0e4e 0x154c0d3839b0ff6))))) (q (q (q (q (w 0xa344a9832509a6 0x21fc64d82e70c56 0x1d444281190efe 0x21c443b886d1072) (w 0x1db439d86db0946 0x1174285870f09de 0x22458d8684845f 0x3442ca858b0b3e)) (q (w 0x1db45a9817b096e 0x5ee23f845d09de 0xa4622088550d09 0x158c24f817b1129) (w 0x130c220829106c6 0xc943348b930ffa 0x1dd444b85350c56 0x223c41d8893113a))) (q (q (w 0x1174277873b0db6 0x6520bdc52b045e 0x286c14d829903be 0x1a041738b7512b6) (w 0x1b6c42488f31232 0x21620cac23309de 0xa4e27786db0736 0x190c324847f01f6)) (q (w 0x128c0bd819507ee 0x19a417640fb845e 0x230442c828d12a6 0x22e4444883d118e) (w 0x1b6c11780fb117a 0xa2a07dc4ef0eda 0x20f446388c1004a 0x99c0b98a110d8a)))) (q (q (q (w 0x19dc07d802f0116 0x123c28380530a16 0x14e00a80ab018e 0x2abc04480d109c9) (w 0x11fc24a81830fb6 0x2421785351006 0x207c34687ec8117 0x14cc29740fb9232)) (q (w 0x1db407d86d5044a 0x149c32e842f09de 0x230443088be81f7 0x3ec45c883d118e) (w 0x197429386610116 0x5405580090faa 0x99a045c0c700a6 0x5ce01780fb8cba))) (q (q (w 0x14cc297816d090d 0x162c24e806f049a 0x13bc3b6873b012a 0xa3471f846a80df) (w 0x231c46082e912a6 0x1bc45c8889107a 0x142c39d87230cba 0x5cc04a814d09de)) (q (w 0x1504045802f091e 0x31c00a80ab0946 0xbc33080fa80df 0x5ac0c540098012) (w 0x26ec382408b834a 0x1c5469d40fb87aa 0x1f920b9c47f092a 0x5ee23b847b0852)))))) (q (q (q (q (q (w 0x33a406e808b0505 0x62e012808b8466 0x6562048a490291 0xe0a0d2cbc10d2d) (w 0x8be2a083e7091a 0xa0414b800b0199 0x45c5df801f030a 0x7e29383a10592)) (q (w 0x17cc54b8415097d 0x2bac15f82bd070e 0x34443d873f04ca 0x99e22983ee849b) (w 0x1b412c85650f51 0xb142f985ef061a 0x19e4280877d1542 0x1b92145c08309ea))) (q (q (w 0xc1c54b842509ae 0x17cc0e382bd087e 0x8cc28f826501b2 0x14043be86730f2a) (w 0x374070831d0ec2 0x2c6c07288db1082 0x366277876d0b42 0xa7e46f85871215)) (q (w 0x11fc0b986c108a1 0x7242f785370516 0x8cc732851f03c2 0x224280877d1436) (w 0x150c23840898b16 0x378473384dd176a 0x8c37887190e6e 0x1c8c277876d0e76)))) (q (q (q (w 0x35418e87610a16 0x39400080dd01c2 0x5ce1c3862481ab 0x5b401381e10399) (w 0x72650d8e65011e 0x45a0b8c1711141 0xa0a0e6ce6f03d2 0x7a628086731952)) (q (w 0x32846f083690c4d 0x1bc429d80eb0e5a 0x1fd428d8235030a 0x1cec41d888f0946) (w 0xac2808aa109de 0x224c44a849d1d5a 0x80c131428b87a6 0x2e4c22784c3111a))) (q (q (w 0x20ec44788890c92 0x1c3c33b84ef0e76 0x80e06888970a16 0x114092802d16d9) (w 0x4ac18a831a805b 0x1152022c117069e 0x146a095c3a30fd6 0x1242131c0b518d2)) (q (w 0x50452b42a3883a 0x225a0a0c1330e56 0x22343dc889d0df6 0xd242998e9c854b) (w 0x120c24083f71726 0xaee39587ec856b 0x177215ec5350d21 0xba15fcd4d1912))))) (q (q (q (q (w 0x368c162c199056a 0x1db4387857f0c72 0x2e4c1fb889b09de 0x4ca164c50b137e) (w 0x36c40742ed8362 0x2e4c29a87051232 0x26fc39884230bba 0x1e5427a86790a16)) (q (w 0x39bc20940db89de 0x8ba186c3a307d6 0x1014354430f8fa6 0x225c44e87b90ffa) (w 0xa166a68284862b 0x23a218dc7d5005d 0x1a82165c7f30596 0x1df42f9841518fa))) (q (q (w 0x136c50943478a02 0x4c21a7c813123e 0x74405a435581f2 0x6760ce80b483a3) (w 0x2d20c7c18f0169 0x81c05a43639342 0x86610c80b4840f 0x2d21b8ca8b0169)) (q (w 0x31e405a4383928a 0xe564b480b48717 0x2d21d8cc370169 0x327c05a43b998ee) (w 0x1a603480b48787 0x2d21e2cc410169 0x393c05a43cb9ae6 0xc5e18b80b487ab)))) (q (q (q (w 0x2d21eeccdd0169 0x37cc05a43df989a 0xb4616880b487e7 0x2d21c0c3810169) (w 0x3a5405a4397872e 0x104e75780b48813 0x2d2043c0870169 0x347405a4419889a)) (q (w 0x9ae13580b4883f 0x2d207ac0f50169 0x1c4405a44258bce 0x1e00380b48893) (w 0x2d2042c0850169 0x2d4405a407980f2 0x8601080b48897 0x2d2051c0a30169))) (q (q (w 0xefc05a406780ce 0xf361e680b4877f 0x2d20a7c14f0169 0xca405a4327864e) (w 0x113632380b48653 0x2d20d9c1b30169 0xa2c05a44538d06 0x7a60f480b48517)) (q (w 0x2d2133c2670169 0x16c01740b59ae2 0x19bc04c897088ab 0x115409b81330106) (w 0x14746d9852688e3 0x7360a581cc88e7 0x81a23ec0c71065 0x4ac02c8487801e))))))) (q (q (q (q (q (q (w 0xe8c18683eb07de 0x1992186c52b160a 0x13d436486d10c5e 0x12243a98a5a8913) (w 0x122c3a981a88917 0x239c48b864f1026 0xc3444d884d11f6 0x158c2d7430d88fa)) (q (w 0x18643a485d305c6 0x177422084890626 0x242447d857f0e16 0x1db448b88c507ee) (w 0x122e27a86790f4e 0xe2434b80930af5 0x265c47384eb07c6 0x273c4b08349070e))) (q (q (w 0x1c3c391848b08aa 0x1e9c1fb850b0e76 0x23ec46289171212 0x11f4186889b109a) (w 0x2d02186c65f0c6e 0x1a409943e381f2 0x1d1410582151d52 0x122e27786db0cca)) (q (w 0x4bc473815f0255 0x1d4c40982e50c9e 0x23ec426848b14b6 0x55c58483908257) (w 0x226c23e812b1d4e 0x3c3ab412b922e 0x1236172803c8917 0x4dc0ab872b0721)))) (q (q (q (w 0x4cc04c89da8933 0x204c3e68ea90e12 0x7ae0f585ae8133 0x2c2c1fd812f0ac6) (w 0x110404c804b042a 0x1c2c2ee876d0592 0x23141fb857f09de 0x11f41868637122e)) (q (w 0x2424238812b1212 0x197c095847d118a 0x26616f86188097 0x1caa095c0ef0779) (w 0x22ec48f42c9826e 0x56c07c8a66861b 0xbc05388530e56 0x23ec2bf847f10b2))) (q (q (w 0x12641868a5b123e 0x29e23e804b1136 0x114410684030bc1 0x1f3405389530292) (w 0x296c14d8299013a 0x23ec426802f061a 0x1264025891f1136 0x1d4c6b440a788fa)) (q (w 0x23ec2bf885906fa 0xdf62408483123e 0x12d44098a4f11cd 0xa641be83fb8c82) (w 0x1264053830d14b6 0x12c48f889b08fa 0x29e0c2869c8097 0x1bb2186c1c90249))))) (q (q (q (q (w 0xecc446848301be 0x2540688025077a 0x207444b86c51422 0x13bc39d883b111e) (w 0xbc1e984f51312 0x1a5c2d6825486fb 0x30c1d983991cc2 0x5ac1de80230de2)) (q (w 0x1d9c068802501ba 0xf4c3628a11012a 0x2e746194023805e 0x2c1c3ed40dd855e) (w 0x6141408083011a 0x82c10a82070f72 0xe6627a86c90cca 0x100e29b85310bdd))) (q (q (w 0x1c6a238c65d0095 0x52c34884c10872 0x50c17887b90f46 0x223c41d88d50cca) (w 0xff40244143913a 0xef4348888d080a 0x12742c580d1004a 0xf4c41d857f04f2)) (q (w 0x17c42b08c008093 0x11dc1a084150a9a 0x1b24141808308f6 0x11de2808aa109ea) (w 0x130425a84390d09 0x223420083fd0296 0x3441de8691054a 0x12423b82770b16)))) (q (q (q (w 0xa5c14e87db092a 0x14c1be845d0286 0x142c4df888f103a 0x224c0258471113a) (w 0x1c243dc4049912e 0x19943fe802f042a 0x13bc36d84b30732 0xd560af83548287)) (q (w 0xc563a9832b062a 0x18ac395815b0ff9 0xa743ed83151112 0x227444b80490286) (w 0xc32024c52b08e2 0x794170866b0b02 0x262446a866505d2 0x14043be840309ea))) (q (q (w 0x16042c541e58466 0xb8c23b866b04f2 0x1fcc0118619092a 0xa5c14e82990626) (w 0x2464029866903ca 0x216441a884f1216 0x1b2433c877d0806 0x140436d876d1312)) (q (w 0x12c2bf84ef09ea 0x8e024823308e2 0x1fcc30c87531431 0x122442c8313053a) (w 0x8c238857f03cb 0x1df420184f50cf2 0x8e02482330a02 0x2e40e2838703a5)))))) (q (q (q (q (q (w 0x394644895b0922 0x1154724841d024e 0x452024c2330f76 0x167c0fd80b90986) (w 0x714068859703f2 0x1eec173895b1436 0x14ac23887b10466 0x34404240e58046)) (q (w 0x392042c1370262 0x162a011c0230932 0x20d46dc8de30392 0x26243be840310b2) (w 0x39611984f50a02 0x4563d18379005d 0x9ba093c50b0cee 0xfac2c685b7070e))) (q (q (w 0xfc420083fd0062 0x22343bc84b50992 0x223c41d8023024e 0x11c444e850b0e62) (w 0x13bc36d86690f2a 0x6640174127912e 0x222410180b30d8a 0x142c33b89bf024e)) (q (w 0x8c0258897103a 0x262408a8834824f 0xd343cf411589ea 0x20ac4a48a6e8263) (w 0xa6475282750262 0x254c5ba83af034e 0xcac28e811505ce 0x13bc3ca86db0afe)))) (q (q (q (w 0x140455084f50cf2 0x1fcc0a58104822b 0x39ac01780830f9e 0x23a42da858b007e) (w 0x23fc48c8db91bc6 0x9cc2388835109e 0x41627a89890046 0x1e7c01282871cc1)) (q (w 0x1b6c5ba82e7093a 0x2194417413189de 0x5bc13b82310262 0xebc0d382991d4a) (w 0x414173895316ea 0x11c42bf83d3022a 0x13bc3ca86db024e 0x1922082c4f50cf2))) (q (q (w 0x24644638115858a 0x1db439d857f1216 0x128c285870f09de 0x16ac45386f08263) (w 0x38424e8795075e 0x13bc36d8b750f3e 0x5c46a541c985ce 0x3840e4890502aa)) (q (w 0x5bc2808aa10f3e 0x3a94118827704ea 0x69c27a86790532 0xebc36d8b7512a6) (w 0x55617384ef0f2a 0xa340cc846b005d 0x55441788211702 0xa64752816f04ee))))) (q (q (q (q (w 0x254c5ba83af034e 0x1b6c2bf813105ce 0x19e427787950e76 0x556285872309ea) (w 0x5540b8c0ab057d 0x49c0118471020a 0x49e5c0846a820b 0x29bc50c848b0c31)) (q (w 0x454444412b8256 0x1cec2bf8893112e 0x142c38784ef0eda 0x2c243f441158946) (w 0x1d34292854b0f8a 0x8540738b810b92 0xebc2808aa10afe 0x556277879505ce))) (q (q (w 0x2d0401e80d105ed 0x55415d87ed02b6 0xa64752816f04ea 0x254c5ba83af0536) (w 0x4c408a82e7103e 0x8c238857f0256 0x13bc3ca86db020a 0xd5208ac4f50cf2)) (q (w 0xa9414e87db0ea6 0x11c444e88970286 0x454277873b020a 0x1d4c0ae84268257) (w 0x193c017803d0282 0x23fc48c88e9048a 0x506277873b109e 0x71436780d11531)))) (q (q (q (w 0x254c1058205040e 0x11c4095814105ce 0x35fa095c115020a 0x1fcc3848555042a) (w 0x192421187531baa 0x1cec48c88c71726 0x1de446f414189de 0x17243a685250a96)) (q (w 0x2a840738b810b96 0xb9c1d789530a02 0xf8a0aac4ef0f2a 0x9d40aa87ed0ea6) (w 0xa6c14c8ea502de 0x207c4a98b75075e 0x4ac059814105ce 0x1b6c3ca8679022a))) (q (q (w 0x11c42bf84ef09ea 0x2ce08280230096 0xe8c4c381cd1931 0x5c0674105826e) (w 0x2d406e803b0c02 0xb9c0a384f70c0a 0x370c724814b035a 0x38243d887bb1932)) (q (w 0x41409b804b08e2 0x2d613980230166 0x212c1f785930d39 0x4cc3f5800d0016) (w 0x4dc0118273016a 0x16a42d9400b8166 0x13ec28684830172 0x51c1848d4d1582)))))))) (q (q (q (q (q (q (w 0xb9c1d784550692 0x1e5439d857f0946 0x142c391870f09de 0x382c02a8e0f0f76) (w 0x2d622a85011542 0x120c2cc8a950b35 0x2b041c383890b3e 0x13dc4b080b909e2)) (q (w 0x51c1848c891a9a 0x19e4277873b08aa 0xb9c285870f09ea 0x1eec70580b51c92) (w 0x8c2388e0f0f62 0x6a2005c00b0166 0x2a011c8e90592 0x792005c0b30932))) (q (q (w 0x8cc20184f50cf2 0x59a059c5010efa 0x2343fc40b586ba 0xb2c3f98725053a) (w 0x205459c8256811b 0x107404687531432 0x23644e823311d2 0x2e02586610015)) (q (w 0x14043be84030b9d 0x61c338404b8466 0xcbc01a86d105c6 0x13bc36d84ad053a) (w 0x1df420184f50d92 0x205cc2330a02 0x15441a890b012a 0x1fca000c5011542)))) (q (q (q (w 0x140a067c9530aaa 0x20d43f9829d0af2 0x1a3a06ec4ef0db6 0x1e4c04980e90006) (w 0x13d433c84e30f42 0x24e50c832e8007 0x176005805d1065 0xb840d1816b0d5d)) (q (w 0x133c33286d105c6 0x1df420184f50d92 0x88a074c2330a02 0xa6c14c8313109a) (w 0x1df4201885901d2 0x13d428086db0cf2 0x15fc44d82330f4e 0x394a082c00b0a82))) (q (q (w 0x41402e8115810a 0x416077835680bb 0x2c29386df03e1 0x1e8c029405d80ba) (w 0x2c187822c8257 0x14e42e3415580ba 0x576280877d0bde 0x22220b3c65d00b9)) (q (w 0x2c2a0881d0216 0xa6c290416f82ce 0x216417180e9109e 0x5bc11984030586) (w 0x59c00585410afe 0x14043be84f50cf2 0xc945c08696830f 0x1dd44448535031a))))) (q (q (q (q (w 0x20ec4478897113a 0x1b820d1c4ef0e76 0x34450c8bfd044e 0x68c1198e650586) (w 0xcac2518541030e 0x2d540c0824b038a 0x59c0058661196e 0x17427a8679005e)) (q (w 0x6b40d882ae830f 0x4dc24c8dc31c12 0x2d540c0856d030e 0x4b20c3c00b00ba) (w 0x4b600581870ada 0x4ae02d812b1039 0x39942f980d11475 0x61e280877d0466))) (q (q (w 0x1f6c095829d0285 0x2840c38897113a 0x14740b381c50b26 0x14c40e40a180b6) (w 0x18d42a884748257 0x17cc14b8605082a 0x14741198ce90bde 0x14043be84f50d92)) (q (w 0x14d439c818c834f 0x69c41d88971112 0x16c09685410142 0x60c0bd8083081e) (w 0x2a050c00b00ba 0x1ec40b7417b9656 0x2164085883482df 0x2c2a0857f0096)))) (q (q (q (w 0x5bc119840302ce 0x61a085c5010efa 0x61e28e81c50b26 0x249c23280a70505) (w 0x61c2cc83870612 0x8cc2f9810b1c16 0x13d436484a302de 0x14043be850b0e1e)) (q (w 0xe62053c51d02f6 0x150444b81a30532 0xfca085c1670016 0x29c24c810b030e) (w 0xbc096800b02f6 0x59c2e180a1014f 0x42e3d8812a8143 0x28602e86610141))) (q (q (w 0x2c05083a11591 0x18ac08287fc82df 0x225c44e88890256 0x29c02d8167030e) (w 0xccc096859902de 0x2a050c0a10742 0x4b4050858f07e6 0x2232050c05d0cc2)) (q (w 0x392053c89d0546 0x2cc072c1670afe 0x3922059c1670afe 0x2cc1dd8473010a) (w 0x2ce280877d0016 0x181431a855107dd 0x14740d6837502ba 0xe1c30a85950fb6)))))) (q (q (q (q (q (w 0x2cc44680a7083a 0x170c050850b0e46 0x2c207802f02ce 0x33dc0d340a780ba) (w 0x14742f984150306 0x2ce280877d0466 0x2cc017841d0159 0x2c2bf851d0be6)) (q (w 0x14043be840302ce 0x59c3cb805d0466 0x29c0b380a1057a 0x2ce729810a815b) (w 0x115402484731c91 0x14043be84990093 0x2cc0b380a10016 0x13f2053c0a7015a))) (q (q (w 0x5d440e827d0066 0xc7c50c82f50ea6 0xa7414d86e30fb6 0x56410a87470532) (w 0x1ee426482a5080a 0x223c44b889d111a 0x394056c00b1076 0x59c05080a70296)) (q (w 0x108c16383b6820b 0x2ec3a980d11432 0x187431a847f193a 0x82c1138081036e) (w 0x7142a88557040e 0xfbc0a583c70b2a 0xce41c2830f07d6 0x414187802f073e)))) (q (q (q (w 0x2840b3805d015a 0x2ee00580a70296 0x326470c87531b41 0x2ee053814b0176) (w 0xc4c42788231231 0x19e43be840310b2 0x13d4280804b01d2 0xaf4025c23309de)) (q (w 0x59c00585410afe 0x14043be8048820b 0x1e82024c1670016 0xb9c7228bfd01a2) (w 0xf02096c8e9178a 0x11cc011895b038a 0x1154280877d025a 0x41405980490466))) (q (q (w 0x59c00580a70176 0x8e02e86610142 0x840a581550179 0x59c02e800b081e) (w 0x864102402182f6 0x8c0e88167015a 0x5ec072404982f6 0x1f0c09a40a18092)) (q (w 0x1e9436d80d113ba 0xb9c10581851812 0x28404682050d3a 0x1241198021005e) (w 0x8c0b381d102f6 0x1ee2010c05d0cc2 0x1ff410a80ef17fa 0x14d4315812b031a))))) (q (q (w 0x20ec44b889d1112 0x15141b386ee8093 0x15fc02540a18e06 0x59c01085410092) (w 0x198401081050016 0x12a4102402180ba 0x8c610808503a2 0x2c34c80218042)) (w 0x15fc1ac806f0047 0x24c00b0042 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,41875347212660223201518671245464756256),(1,14955579670786459701862723332285382684),(2,842273747042017394),(3,136353334911146),(4,5050862271313015650789901805551647),(5,129208052826167),(9,12215115830),(10,927843790100889631),(12,13893034017),(13,995415378846400626),(15,3456935409583053020034272996305668249305407510),(16,129205099454519),(17,129206509322295),(21,58830448975883),(22,100955857984381888701390859),(23,1753174),(24,14020966716625668972576),(25,1824007879146070043),(26,1441184319908610073),(27,13893034160),(29,14161666199),(30,1277980),(31,18777373827515850492025972285337903119),(32,36225803781362843976263949142540419103),(33,1117005966949474319),(34,968390482010407065),(35,1080982120619196528),(36,1058448177617100832),(38,136901748514988),(39,102816485294234),(40,16711803063),(41,927843785537486879),(42,1612415116274950179),(45,1761313),(46,136355213951031),(47,136354945515551),(48,117661637238967),(49,11879653521),(50,13960339531),(51,74961924054142260065067123),(52,1441943),(55,1040444776102756383),(56,309519468376650186454355689504),(57,10551947481160811274251),(58,119309226369078),(59,1139531114798727325),(60,15637840044),(62,76169189527141825707958298),(63,37783101309053011197427729),(64,131953543487632),(66,716135566630379553),(67,824256050064777366),(68,188588702612368905185677804622401246348244473321087002),(69,6287831734170838832575640127062026),(70,623987673119905591777324359735),(73,9297996768445903142937),(75,69521130518900802700566599),(76,12683968544),(78,118208171548817),(80,67797402372311843970821542283622080588),(81,132506654769320),(85,981897980946939935),(88,1630431714076123171),(90,118211393192089),(91,116004315774998),(92,2332732147574012134629639817789465),(95,544750443698991235197847158899),(96,1116992773346951200),(97,1666451723256750181),(99,16644522015),(100,842260001467932702),(101,1085494518957351078),(103,9297843592732258730016),(106,92798230410168108839805336431123955874374635609047055),(108,318540519436469501580852173003409827553307),(109,5111761497233135994677617039630368),(110,76168156491464247265910816),(115,2535583484941555220921680679804962),(116,4243210536554540228640),(117,27202970916779489044348938),(122,16175128802),(125,106394327545140724812677152),(127,15772115110),(128,8855477605104021061746),(129,86441184830811531334901786),(131,287),(132,175933269409824),(133,927843788423847994),(134,3189349604241559530983359784188592205838155807),(135,8671010108833265868823),(136,6369236230338734443477160709021727),(137,8523359635189951357043),(138,837756949583290401),(139,14228750536),(140,1080977172481114166),(142,777501304934493963482025934875),(143,470998320466051795553780915749505871372314),(145,1288047087694594070),(146,1288047087694594062),(147,3925396681990817110768946057678747694780383254),(148,856757880895007686586643243027),(149,7600896314768162766880),(151,1116971880008876064),(152,5111761502371956320401605725667360),(156,14026506272),(157,76170960229920369300398112),(158,16174686353),(159,12214255649),(160,623994323392716781379740164128),(161,460561754027686100847045304352),(162,50582836731921),(164,5906235424),(166,8080070268882895757334),(167,8671010166568364982386),(169,16174629009),(177,30239187271703),(180,117269752556261899925921871),(184,76171182054774999539236896),(185,914293953456300074),(186,14905419600110310195234),(191,119311441756367),(192,12081004712),(193,136903762043084),(196,11437373169657520209951),(197,6287831734170838832575640127062031),(198,34155917900235715054420000),(199,1384615),(200,15503532199),(201,9298276030116714438770),(202,8523328055558881411103),(203,121510733349021),(204,106393552768328251789140000),(205,16175128783),(206,1892519),(207,67792960517181003908560911346530779167),(210,1020185906974168608247900405792),(215,127006882013353),(216,15503999127),(217,5801393139456613075406372145987615),(218,265742616732360733),(221,76171182131347190535766170),(222,1504313881341321286),(223,8597025012095827361942),(224,136355549880457),(227,13356005718149585920045),(229,1342104577746755594),(231,12550774955),(234,15772115115),(235,118209983733875),(236,102816619053134),(237,13893214406),(238,9297870667658014490654),(241,896300930824261719805153918986),(243,247615815364689620277586534426),(244,96760714641430),(245,37480722275694266527842365),(246,401451),(247,2535581007247792588184224021217314),(248,136355549864162),(249,14430101654),(250,136355213959322),(254,83016886444082),(255,981904030208155763),(256,11812552870),(258,1441962),(259,1441958),(260,12416614566),(264,76170222400688169639215121),(267,277328793864097631546246447120),(269,16174686381),(270,4243016879569996300310),(271,16174686377),(272,16174932113),(274,1135035756541599779),(279,1121523315238363336),(283,11289668611578937106450),(284,118761685827751),(285,8782565635006407006921444039057430),(286,1441281085924638752),(287,100617462112370),(288,102816485367922),(289,102816619585650),(290,14430101663),(291,100067639189619),(292,139103053611165),(294,284383559821217172344920345452291851139774541633863707),(296,2535590913186438310470075401248802),(297,129208120172658),(298,202317723697169),(301,129205234262170),(302,115461137539186),(303,15975272211790069760031),(305,128655344009375),(306,4612203994514123972650),(307,13893189802),(308,136355549864143),(309,12550856863),(312,75264635128894884081279129),(317,50583642456090),(319,1396146674501828630),(320,1396146674501730326),(321,1396146124410372118),(322,8855364983771147534366),(324,3408030),(325,21377026329784037170336142620745346300768711565334),(326,563012082002780192),(327,120410416431258),(328,170157800696901015641406099523307556847648),(329,41376602678799665913016121276578062368),(335,623991301078208245861194129434),(336,9335038901779036323954),(340,1499312),(341,76171181784504590567866398),(344,1499185),(345,1053921485226065969),(346,500954136914040568625366261630482141274144),(348,792375319070627035314632597536),(351,76171182054774997659156510),(352,4766908537164123719782490863747088),(354,4103816289601970293407051025815831484704612384),(357,846827157241300861127171432503),(359,1117012564824948768),(360,103916399624347),(373,37363872916019053794853193094490223560498499354658),(374,127008760922271),(375,8782565635006407011434389515264029),(379,4612136397083970347034),(381,1139535512979595432),(385,85216178167850),(387,51509958094007308731010578846201298954),(388,131951999451169),(389,68722698215453),(392,12765628834750780792858),(395,15571149015),(397,8338914711901907599446),(398,416),(399,175925887369248),(400,175925618933792),(401,11878760480),(402,1585335793613381664),(403,16175128745),(404,8375664074963968802930),(405,9298240006267967594703),(406,8634062633025789968498),(408,132505379938511),(411,15772115113),(413,842273747646120104),(414,8855491060922825105507),(415,986406526230118514),(417,4746623644122356301449358861582367),(419,66194370739048437453832234),(421,59485062437019639940397353020015870024),(423,106394770402106484743864352),(424,1040451924674601105),(427,986399382491603098),(428,1040418382992457758),(433,15571148998),(434,12349530271),(438,76472638732920062094139546),(440,1392809),(441,129208119943282),(442,136901614207129),(443,9150634525731381903510),(445,118211728760977),(447,8080642240884414996512),(448,8892172917275649982630),(449,124807120552107),(453,11409891473),(456,10200817688),(458,1058470171877425339),(459,16174710961),(461,6490987632594705109214010131570720),(466,121510666289355),(467,8634062632476034154611),(471,208915598712892),(472,12282380441),(473,65890700316498841330507798),(474,298108124922635877515483267381532589031455),(476,842272096969170974),(477,15503999183),(479,102814940667934),(481,14429905074),(482,1022419932166848682),(484,1441961),(485,12550774929),(486,136904970092731),(487,968317352741691409),(490,127008090284208),(494,129758144512187),(495,139103993348269),(496,74961001586313288967913504),(498,1134986279256989745),(499,127008090284239),(500,15704998071),(505,1892522),(508,11812552743),(509,9150301217021718364192),(513,203417369485362),(515,19109680905698101652654307808546906138),(516,15772213435),(517,7708211984171665776226566818062434),(518,15772115098),(519,1121523315238363340),(520,102266863534195),(521,128657491878058),(523,1121520566727778418),(524,1040455771018748019),(525,3724613747799608054975243769990684050920300571),(527,138554237534395),(529,138553096110173),(530,15772115095),(533,118211795902578),(534,120410819158130),(535,120410953375858),(537,127005942538418),(538,7600454922966447415318),(539,9297978718315480530976),(546,19109822904841900322993826641530314778),(547,986388934379675801),(548,136351992594586),(549,16174768301),(550,1121523313090486425),(551,3925385819705789055908942782879184890057973787),(552,6174736416),(553,16174596241),(554,704545),(555,517964540790104090),(556,136350046224417),(557,73752592536779443454320793),(560,72544293987523164351414387),(561,12987624833856393936928),(563,3209999211993493667871),(564,11806956639301738651680),(566,1540278906820018198),(567,202317723639856),(572,972895731106496535),(574,16644522142),(579,1630384),(582,10469482555),(583,16174759967),(584,68725584314442),(585,20771459333918190520702607178718265360),(588,1302561),(589,1139531115805499549),(590,17594266599438),(591,563012083009781840),(592,71032915284526946693070962),(594,1017933926738837618),(597,1558296054712647754),(600,68722698223645),(601,1441220603993653277),(602,68725584363552),(614,199018785882147),(615,4026990624),(616,517973337956999210),(630,27506272499040244306853919),(631,413),(633,1585329197147217937),(634,432),(635,68727262109756),(636,871585959134056323021737222176),(639,14351976735605900140554),(640,420),(644,32156849903345165088026223914452236448469449179167),(645,428),(649,424),(650,409868250168680467),(651,12349530262),(652,481935743771099215),(657,896344759624742151614636867626),(659,129208120270962),(660,15705358563),(661,15436898419),(662,15705333875),(665,202317723639887),(666,1080977172749492282),(669,224852409729034),(671,1747451636638908488),(674,1837523629186318408),(684,1067416340786896938),(691,6368924221690545846916723656425482),(692,4868357695575536308212293714706464),(693,517972787932479526),(694,15503999191),(695,481935193277063238),(698,213857293451274),(701,123624987840968476691021842),(702,1117024664621220008),(704,1751932692922097691),(705,70730646877534465519370282),(707,7932662951678455308314),(709,17594266632214),(710,7707625168855826912316079257256008),(712,130305953980587),(725,563012079787958289),(728,2170445636063934488356869393055761),(730,5801393134317497750423480742182943),(733,261232970529128458),(734,1058448729051570290),(735,1135039063399415980),(736,846816880043695580120248672326),(742,6174736409),(744,1117024664487215287),(747,13355966618),(750,6174670880),(752,309515236398254119927551426594),(754,8338910223695779127410),(762,136904701427881),(763,134705409581170),(764,134704335839346),(765,124808731189362),(766,68727262249052),(767,134155586650226),(768,134154512908402),(769,124258908258418),(773,1675403390463148084),(774,112443752373284640605503538),(775,1837537374155546696),(776,136905641074802),(777,136905640812658),(778,1540278906819895321),(779,563012083009585200),(780,4026925088),(781,76473265944736565080514675),(783,1135043461982617789),(784,14351814606019314769930),(786,517972787932512298),(787,1837523629790265373),(789,563012081130143773),(792,981902378457251939),(793,50032946708506),(798,563013732679901276),(800,68725382578205),(804,62128313196576),(806,9334903784442890092658),(809,1139532214310420634),(810,11807033199947459985440),(812,10551893412126692392977),(818,3758489632),(819,10552501410720838311962),(820,1441214006856851488),(822,16616546745664767841152858179516882954),(824,15089887040847405711394),(826,4169450593402606714912),(827,3514655),(828,3547451),(831,623994323392626722030972960799),(834,30226429398166602210934808),(835,563013732679901244),(836,990912328974418034),(837,55497297295264351977437296352259489815),(840,9298140900128331350048),(843,1837523629521952844),(844,129208120107122),(845,15704998054),(846,1392806),(847,8295815047059457006195102043095072),(848,58830449360938),(849,486447589735653418),(850,32040223802813787805122570),(851,14794739135668052885538),(852,68724845707293),(853,963870386419859479),(854,61149518423077930108209971155012288556),(857,3186987),(858,3948067152569081397327),(860,3350827),(861,112443752373284640605765714),(862,3186995),(863,1396207697464320022),(864,138555109883997),(866,10551929453568162258970),(867,8080367507011749019670),(868,3547447),(872,11437499272096421175334),(873,1499303),(876,136355885244595),(880,1892528),(881,3547457),(885,911200040096166714914433204272),(888,2877845207782699163658),(889,396364600662482975),(894,9298122869241979469856),(895,96723363809133163582980128),(898,1080983771161509969),(900,118208171581585),(901,1117024662808363040),(902,1121523315976626377),(903,3514703),(905,62266394973562410019053594),(909,34155844131274918505881634),(913,3514711),(916,15704342561),(917,10738720921),(919,7870515857365382719099762496520224),(920,3514715),(921,76171182126832593576345648),(922,1441288230401441847),(924,1392689),(927,8634112154473641828406),(929,972886933268275348),(932,62129386946608),(933,111230030553349177867632670),(937,10671595673),(938,3481959),(939,1359921),(940,563012083009577008),(943,3383659),(944,3416427),(945,3481963),(947,93695994163116321102151711),(948,13355924648407215857675),(951,127558852665510),(952,37782621630646255477915682),(953,47834259308566),(956,68725584298016),(957,563012083009683516),(958,3449203),(959,1135009372893020214),(960,14429937823),(961,12684034080),(966,343),(967,120410483581133),(968,14430101687),(969,1414163272303001611),(972,1017928977057505394),(973,8855491084563197567006),(975,18136064266755552825303066),(979,3383355),(980,30225064149929771279728650),(981,842273746773524594),(983,120410953343181),(986,1121520566459342962),(989,138549069316129),(990,131955220938833),(991,1062228725184004885356202352672),(997,560804450630305895471009239655048829730826),(1000,4868357730336064831845895062315120),(1002,8338914727845095194738),(1003,31738066301526758991953954),(1006,827016490425869025852934111246),(1008,1121520564580032626),(1009,1396207697397170198),(1015,65289926773522866186215450),(1019,1139547610090455154),(1023,4665494005708967104870681561120800),(1025,120411020517490),(1027,1099002568590942322),(1028,12550774938),(1032,846779545558401138),(1036,4665493985154719288114523450630166),(1039,562982392705581081),(1041,1020096748289049067637189132320),(1044,846779546565165170),(1048,70730646661362233630933022),(1051,842274297670320242),(1055,1121511768487010418),(1057,15503646887),(1064,86446866914381592246091807),(1069,127008761233591),(1070,1121499123901980838),(1072,309519468376650186454288580640),(1073,623987672086680748717123051550),(1075,76170370127768642862186526),(1076,1892401),(1077,4169446102449443758159),(1079,74962256307231160689868887),(1081,391843406298734618),(1084,76171182000705413717426206),(1093,963872585039945786),(1096,594281947880438507037562159136),(1100,1017933376915914866),(1103,5030607096387571513239377558102038),(1106,145657470278598398939005237911994838999050),(1111,1058472919582457970),(1124,8043744286519219970071),(1130,4026990623),(1138,842273747041992818),(1147,7505070978810781986970028349177906),(1148,842273197286178931),(1159,109413957820530),(1165,986405979695562867),(1168,8523287577596651708530),(1171,1504264403250921542),(1174,13893189833),(1176,16174759994),(1193,68723436552224),(1196,8486484160886587252763),(1197,68723436568618),(1205,1080950781651853342),(1206,1139531116678127770),(1207,594245071879327059109264850984),(1220,3547423),(1244,3473467),(1245,1585335794418778144),(1247,3514721),(1250,3481935),(1254,3416379),(1256,109412398870107956041179215),(1257,1558314196654440474),(1259,1245217),(1260,1139531116141191322),(1261,136353804386393),(1263,3449175),(1270,3416445),(1276,120409073901718),(1285,3416411),(1288,10551929453568162258958),(1292,138550948626493),(1293,517946946456313882),(1295,1135035759427665981),(1298,8633787858466026315806),(1300,128657491878055),(1304,15089999657227509891106),(1306,3481969),(1308,15503851727),(1310,128657491878086),(1314,1053962723422486682),(1317,102816753819802),(1319,120407194837145),(1323,13960339607),(1325,136349642858551),(1327,13892198475),(1333,16174932169),(1360,3449191),(1365,118761685573782),(1385,106394770402113085169074208),(1393,247615514129579597174357114890),(1397,13356005721448725102666),(1400,12765628834200219279389),(1401,9298212975317508284491),(1411,87421443293329),(1412,10671562897),(1420,114852565058359491125714973),(1421,1657386792527913033),(1425,120407194837137),(1426,1657386792527921231),(1427,963883580156223566),(1429,129208120205519),(1440,10671571097),(1441,13577366650333239771215),(1443,1139531114798792861),(1446,103366957998188231465033759),(1449,14497276114),(1450,136904701657257),(1454,13208337187768711716937),(1463,31737512876698645807292456),(1466,1441220604195176480),(1468,12282232991),(1472,15089945614031377539106),(1476,7342856270845887489854323978526750),(1478,13893181585),(1481,1585329197416046624),(1487,61146779970955291979548794257175543842),(1497,127008090284182),(1498,1630361895557636173),(1504,1855545174051389472),(1515,1585317101915709472),(1523,16644292641),(1529,76473708738656327737770163),(1534,87421711761553),(1541,12987624852554332733472),(1542,1080994218401956011),(1543,30225285546889652440727562),(1552,12482723873),(1577,131955220422673),(1578,138548934844507),(1581,12322906976431257542726),(1599,120410617364573),(1603,990912328639144093),(1604,1135026963468754974),(1608,1058472916629209118),(1610,128657491878089),(1612,10604380193),(1613,1080977172481056822),(1621,9298194954321929101383),(1622,37783101309053563033845792),(1624,106394770266968804477763616),(1629,13355924648408021327914),(1633,124806650757288),(1636,7859263338288086687922),(1640,990912328102273181),(1652,11437499272096421175318),(1655,1139513522210095258),(1660,12765664862997775466522),(1663,1117021358166696035),(1666,1441182120080048145),(1672,1116992768984735767),(1677,13577366650333239771184),(1685,108211921663782136115421222),(1689,129206173704365),(1697,777516413888008654013172457516),(1699,111829881547431942942285874),(1702,1080977170870444062),(1716,138555109376093),(1722,136351656902713),(1727,1135026962529230864),(1728,1135039057962598461),(1729,12765664863547799822362),(1733,131953946189936),(1744,10470162465),(1750,123616354661145993307029538),(1751,75263491412736369298186390),(1753,111829881506892948957519927),(1755,1135035763588415581),(1756,708177872841491411418101317646),(1761,10604445729),(1763,8855473096552094556231),(1767,1135020366264770638),(1768,1135039057962598493),(1770,1135024764043100249),(1772,1035911484024758359),(1773,9298240005716868702286),(1774,940910601039015841510602686524),(1776,1585329197415661585),(1777,9298140900131283918875),(1783,1657393389933256721),(1784,1585329197147611168),(1791,131954684067921),(1792,1053959970750283865),(1796,10604478497),(1797,113260301500449),(1798,1139531116342124698),(1799,126454441230369),(1800,824246153520562329),(1801,203417369329699),(1806,109412029908202684592807978),(1813,76170370235879774339989534),(1814,940906972121243738287561424925),(1820,69291121041790809157195973726378098714),(1824,1080950781651591198),(1825,1873559573567758368),(1828,119857371365409),(1829,128653464518689),(1834,10671570977),(1836,1585314902959194137),(1840,8855419042361449373723),(1842,517946396431958042),(1851,911200040096166714917453103134),(1857,8855401038960740999249),(1862,1135026966689980494),(1864,100615985537169),(1868,8486322015906839584791),(1875,16644177953),(1876,1116981228944457744),(1877,1612345298024603689),(1878,8634112156672665083962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457767 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c391868b024d 0x6342ee82990e76 0x50c277850b0c92 0x2274447883b0a82) (w 0x12e005805d0cba 0x14d40258253005d 0x12401188971112 0x1f3a025c00b0042)) (q (w 0x854053cdd51612 0x246446388231be2 0x254a056c73b109e 0x53c05680b390d2) (w 0x13bc139865d0a82 0x2b40598140815b 0x2c02e804b0cba 0x8e01180490042))) (q (q (w 0x22bc0dd81c50605 0x149c32e84a1003e 0x9cc0058021026e 0x17401184f50d92) (w 0x7c0888e48803f 0x43c17384f50cf2 0xd6464c8dc30f76 0x16c293865d0afe)) (q (w 0x3084005805d0042 0x2c29382ed0046 0x198401181370042 0xa2c362400b80ba) (w 0x262444b881d012a 0x7e017800b09ea 0x1ebc01d818308e9 0x11f4010c1f306ba)))) (q (q (q (w 0x11f200fc01f0047 0x2c6c2f040498cba 0x1e6c1468609038e 0x20ac5128831106a) (w 0x147c0e3860c8097 0x22c14c87850cda 0x1b140c4858101c2 0x1b244c480951422)) (q (w 0x100c18e876109ea 0x176280877d0466 0x1b6c11286690096 0xc743b084ef0eda) (w 0x14043be82330806 0xae402e404b8276 0x2464417856912b6 0x4ec0258849120a))) (q (q (w 0x13d436484ef0db6 0xbc00f80490466 0xa4a00fc00b0046 0x353441a864908fe) (w 0x124029882f1042 0x7c08582330806 0x7e23e85010efa 0x22743488a5f15d5)) (q (w 0x3ab444a88970cba 0x11f4005831d0ec2 0x3646f14023803e 0x2c11282730112) (w 0x1744ac829e80bb 0x174025802e80bb 0x2c139813b0cfe 0x12e0248023003e))))) (q (q (q (q (w 0x1240258867105d 0x5c2011c01f0046 0x7e00f80230092 0x5ac18380e10439) (w 0x13d436480950ece 0xa011c23308aa 0x205c17381ef0632 0x71c3048023105e)) (q (w 0x17bc6d9831d0ec2 0x147c2f984210806 0x115411985010efa 0x1eec32e8be68047) (w 0x308470480fd0046 0x2c00f8e4b1c1e 0x8e32e889a803f 0xe1c13387390e65))) (q (q (w 0x22741328aeb038a 0x3ab444a88970046 0x2c18e87611126 0x3bc2468a1a8097) (w 0x20c09a805d81a2 0x1b2434d81850506 0x226119800b09ea 0x28f473280d10bad)) (q (w 0x224045c413038a 0x17425d40898016 0x14043be85f3082a 0x130c605405d8466) (w 0x2444484851f00ba 0x12c04484ef0e76 0x17632e800b003e 0x1b410782e10f51)))) (q (q (q (w 0x33a433284cf02d6 0x100c27a86c90da2 0x19a4280877d0466 0x15ba056c4ef0db6) (w 0xa744738685068a 0x37c41fb8769015a 0x100c277873b118a 0x1df42f785f3087e)) (q (w 0x1d845da82330a02 0x21bc484851f063a 0x13bc39d8c0b122e 0x1c243de40ad9222) (w 0x17432e80ac8177 0x12c00f800b0112 0x344077807c80bb 0x1a6c04187e280fb))) (q (q (w 0x1f5a044c00b026a 0x1b2404440ad841e 0x7c03ec07d09ea 0x226025805d0466) (w 0x12c00f800b0115 0x1d4c3f9408b8112 0x231c47480db0172 0x2e6005813b1216)) (q (w 0x286c21180d117f9 0x37bc173828d1afe 0x13bc3b682250172 0x224045813b003e) (w 0x2e6025800b00ba 0x238c06d80bb0ef1 0x2e43e889191182 0x22c09d801f04e6)))))) (q (q (q (q (q (w 0x12c005805d0112 0x241200fc01f022a 0x47450d404b867a 0x17611984f50cf2) (w 0x254508818b0d89 0xb943a988128113 0x17c02e8a5b1066 0x8ba02fc54101d2)) (q (w 0x197402f408b8e1a 0x2f9c05cc01f0046 0x2e461080850cba 0x14b41dd810a810b) (w 0x183a05cc01f0016 0x1bc00f40bb86de 0x39dc0568df0817b 0x205c417882112a6))) (q (q (w 0x7c2a080bd106a 0x2c277876d0e76 0x7b44ad40ad8532 0x22441a80bd92a6) (w 0x14b4056808b005e 0x8cc27a86c91312 0x150407480850016 0x22600f80b900be)) (q (w 0xa743dc8b090fb5 0x13bc3b681431bde 0x225c00588950112 0xf92045c085113a) (w 0x231c3f98823013a 0x2b6296856c813b 0x23203ec23300f9 0x1f6119807d017a)))) (q (q (q (w 0x120c5c086271029 0x37c45c988230ea6 0x23639d88c70fe6 0x7c056807d005d) (w 0x22c044800b010a 0xc2518862803f 0x18240f783190312 0x13d436484550d0e)) (q (w 0x3f4280877d0806 0x256c0b682e71c12 0x1ca418482330f76 0x7c61080850016) (w 0x182a00fc01f022a 0x18f4228807d8886 0x5241b7849e810b 0x1e2c04287710802))) (q (q (w 0x20ec03882f11462 0x13bc36d8669111e 0x2c44a8897113a 0x103a011c023003e) (w 0x8a042c35b03b6 0x1afc34d40239842 0x85432a40898106 0x22e07e87531d52)) (q (w 0xb94097815f0e69 0x9cc131808b1026 0x2c41984ef0db6 0x22e48b8023018e) (w 0x4dc005826317cd 0xf9a045c08b015b 0x197404540b9892a 0x2c0448132817b))))) (q (q (q (q (w 0x10b422d4089826e 0xd4430884e1092e 0xce41bd8d7e81b3 0x36e4086803f0fde) (w 0x1f5424a8de311d2 0x14a400f808b04e6 0x23fc42784f51312 0x8c08d80dd1232)) (q (w 0x35201fc00b017a 0x1b142da814d0902 0xfc0178a11012a 0x13d44c4801f04e6) (w 0x2464427890b1226 0xfe00580bd0046 0x128c3ea8001005d 0x9cc01f80ab118e))) (q (q (w 0x2c29480bd003e 0x1a942b340018236 0x19e4112820f10c2 0xb9c1d7895309ea) (w 0x2dd414d82990f2a 0xc6a01fc4ef0db6 0x21244868e61076a 0xebc3cf80e1007e)) (q (w 0x9cc00082e716ea 0x1b6c2948023003e 0x2c05e84ef0f2a 0x412288348003) (w 0x85418f40d5817a 0x56c0af8a190f9e 0x396421e871a81c3 0x37542e680350c2a)))) (q (q (q (w 0xbc07080cf0fe6 0x8c13180d5006b 0x1c8c277873b0db6 0x23fc427800b0a16) (w 0x2f400088351232 0x1c241f280ce81ab 0x9cc3ea80db0ea6 0x244c2948023003e)) (q (w 0x441a89190016 0x33e05e80d5118e 0x19240678211014d 0x246441a80d5118e) (w 0x29e00080bd1216 0x1d3448182751a55 0x2e0443087930b92 0x19e4112803f01ce))) (q (q (w 0x254c2808aa109ea 0xa643ca82e7075e 0xfe27786db16ea 0xdac1ff844312dd) (w 0x19043548645041a 0x57c4078dd10f92 0xb9c3ca82630ea6 0x2dd414d829912a6)) (q (w 0x207c3f684ef0db6 0x2f4053803f105e 0x4005801f0046 0x120c24082ea8003) (w 0x2e7c30c403f8d2e 0x120c3e78215080a 0x16d40ca829901b2 0x2e440a802f08ce))))))) (q (q (q (q (q (q (w 0x46c03781b501ba 0x22c011801f04e6 0x1db442780010a82 0x1b6c33484f51312) (w 0x1be05e891909de 0x8c13180850069 0x23fc42780010116 0x13bc39d86db1232)) (q (w 0x20d4005850b0e46 0x24a01ac0bd00de 0x13bc427809d0e12 0x1a2c14c8280810b) (w 0x2140178485011a 0x8543e78207030a 0xfdc4118b930416 0x20d401a88c70c92))) (q (q (w 0x1cec364870f00de 0x246427784f50a16 0x2f4011884f11fe 0x201ac0010a82) (w 0x601180350166 0xd63dd87531029 0xc64073822b0005 0x1dec28784c90c2e)) (q (w 0x5440a382250b42 0x13bc3ca82e7075e 0x1cac184400388aa 0x5441c880350006) (w 0x4394813702ae 0x8c00f800b017a 0xe173891e8003 0x20b440b882710c1)))) (q (q (q (w 0x200fc835105e 0xc02e40238cbe 0x198401180c71136 0x24c400040038002) (w 0x176330847c806b 0x8c48f406f8002 0x1f5401f802e810b 0x13dc32288e709ae)) (q (w 0x834353878700fa 0xa6c58483fb0f9a 0x2dd442687350532 0x21417383af12a6) (w 0xc29482731222 0x2c27787950db6 0x4330806f006a 0x2e33080008007))) (q (q (w 0x22452d8b091d4d 0x2c0568002806b 0x239c5278d688007 0x13bc3ca84f70c8a) (w 0x1e1c10686a68017 0x2c584807d0f9a 0x1cd414c829b07f6 0xebc4a98b75109a)) (q (w 0x1e5436d808505ce 0x17c23e802309de 0xd2001c0031136 0x11f427a80030d92) (w 0x1dba000c0010cc2 0x2942084003833a 0x2e000847d0026 0x221443a84c90519))))) (q (q (q (q (w 0x8e000886d10fe 0x1a7201ac0011105 0x2943698037010e 0xde000847d0026) (w 0xcaa01fc0010025 0x1974011405f8cba 0x17e295803700be 0x17c037c051006d)) (q (w 0x1f632e803680bf 0xb9c1268eab0889 0x1f444280230efe 0x21fc43b88391036) (w 0x1e9c3ca873f10fa 0x2a84000886d10f6 0xc743b085010efa 0x17e000801300be))) (q (q (w 0x1f3c10a81a509e5 0x17a042c73b11fe 0x16ac160405f80de 0x21fc436805f0046) (w 0x403e88851036 0x1f4442805f1122 0x37bc3e040238002 0x144011405f91c2)) (q (w 0xdc028803f006e 0xe6c12886868047 0x22141738953051a 0x21f427786db0cba) (w 0x21fc43b88391656 0x10443a408780ea 0x1d440d83e7010e 0xdc1e9800110da)))) (q (q (q (w 0xdc02880230a82 0xde01b8051007e 0x1a6403e88911109 0x1bc0008023006e) (w 0x8c00c813e8047 0x123c40d40198002 0x400980010032 0x3a4407c401380de)) (q (w 0x206a00cc0a5026a 0x8e009800100a6 0x28433886b91a85 0x110426b8213041e) (w 0x254c3bc89c5139a 0x26e414481490bba 0x20bc41a82e707ee 0x5440b88271042))) (q (q (w 0x1242bf80130256 0x2405540378046 0x4c000881b018e 0x271439d82c48013) (w 0x26e42778649146a 0x208440e84a30afe 0x3244415882f0026 0x240098015057e)) (q (w 0x2ea01bc049006e 0x205c32482ab0d3e 0x84c41a83f7104e 0xb9c6568675105e) (w 0x4ac02488350f36 0x20bc41083f7105a 0x8c0098037002a 0x2400980148047)))))) (q (q (q (q (q (w 0x5641980098046 0x207400a865d003d 0x2601180370012 0x186200ac0131189) (w 0x85412a895303d6 0x120c04d8b070f9a 0x19244ed889b0902 0x1cec3b68463002a)) (q (w 0x75c017801309de 0x245c2bf8009006a 0x2200ac03507d2 0x8e0eb801f807e) (w 0x2c9c74684471b9d 0x26c58387ce806b 0xde48587f30422 0xad440587531bb1))) (q (q (w 0xd401b87790d52 0x1cec0a485dd1cb2 0x142c38784ef0eda 0x3a345918dce8083) (w 0x14d43de88c7051a 0x126004801307ee 0x11346ea84691115 0x1b6c02481490082)) (q (w 0xbc004801309de 0x542bf865d0046 0x197401a4051803e 0xd600981490bba) (w 0x2401a865d0091 0xd600a8023003e 0x1d6430782130d3d 0x120c32e8041006e)))) (q (q (q (w 0x19245c985331cb2 0x2a8401a83f700aa 0x13bc280873b0eda 0x14b4011802f0832) (w 0x54004801300a2 0xa5c1b24023803e 0x1b6c32e891916ea 0x5401188970f4e)) (q (w 0x82200ac009003e 0x2941b28295047e 0x5400f80090da6 0x565c488248013) (w 0x409f813716f1 0x8e004847d003f 0xd6156809f0a2d 0x24000813f1b86))) (q (q (w 0x26004801f0046 0x174004401f8cc2 0xde32f80088047 0x10636380830269) (w 0x1cec569404981de 0x2de409f40138026 0x609b80230002 0x8a005c01f0015)) (q (w 0x2a419f401f807e 0x276c024802e807f 0x3bc708800b007e 0x1862005c023003e) (w 0xdc50c801f0562 0x64009400b8016 0x7c277800b006e 0x2433080010046))))) (q (q (q (q (w 0x1a12004c2b70003 0x174c1b481ab16de 0x2bc29984d909aa 0x2c9449386491726) (w 0x23146ba881307ee 0x1db44e2823d122e 0x13bc28986db0e76 0xe1c1d18e090002)) (q (w 0x107c2ce859f00ee 0x40ea852b07ba 0x40ea80068017 0x66415a88d68027) (w 0x245c00988c50c92 0x15fc25180771c12 0x13bc3b6873b03aa 0x660008513138a))) (q (q (w 0x3c41058e090c31 0xb5c16e82df05a2 0x242200fc00103aa 0x2e331800b0032) (w 0x40ea83a304cd 0x174c03187bc8033 0x13bc00f876d0676 0xe8c000820b1b16)) (q (w 0x16741ef859f0402 0x14ac1ee86d3083e 0x7e000800b03aa 0x16f4121864d0cc5) (w 0x754005801f1052 0x14ac1e6400b8002 0x200fc0010016 0x12c40984023881a)))) (q (q (q (w 0x814078820b007a 0x2c32e81d50046 0x2e000801f0032 0x2c70480f10819) (w 0x118432b400b8002 0x139c70689d90db2 0x40788301168e 0x11d401d847a8033)) (q (w 0x186c261845108fe 0x35d426782df05b2 0x27644b6836d008a 0x1894488401f8002) (w 0x7c484891b070e 0x40e289d908c2 0x1a410580c0803f 0xde0f987af016a))) (q (q (w 0x20cc01fc6c51105 0x7c0688037005e 0x7e00584f51312 0x139c706859117e5) (w 0x3c4180849b168e 0x194c25e40378002 0x1a841a383870452 0x147c48440458002)) (q (w 0x15aa022c0450093 0x4942c583db02c6 0x262446288331106 0x242428f86a109ea) (w 0x24440e2804501a2 0xda00fc00b003e 0x2c00f8e090032 0x1e00380008033)))))))) (q (q (q (q (q (q (q (w 0x186417986ad1211 0x110444187390532 0x23143248b9307ee 0x1c01e8109122e) (w 0x1b6c00c80771c12 0x2c277876d0e76 0xa3a00cc6630002 0xe1c44286c501a2)) (q (w 0x7e017862504ca 0x99445e862b1015 0x1aec3108784806f 0x12e406884150b16) (w 0x11043508387097a 0x2e4c016851f0986 0x213c463890b0c92 0x2624277873b110a))) (q (q (w 0x1df428989c509ea 0xde01b80458a02 0xa3a028c8f90001 0x197400c4053870e) (w 0x378431f825480ab 0x1cec15987c70c32 0x36ba02ec4ef0eda 0x65c08b8c870076)) (q (w 0xdd41ce8161171a 0x2540a68e01051e 0x73c0788021005e 0x1be000882d10fa) (w 0x203430c8b190d51 0x244c02e806f143e 0x1762778795121a 0x242c2d080530b11)))) (q (q (q (w 0x1d8c27a8989003e 0x5cc48d40538a26 0x99441a406f920a 0x1bc02980759056) (w 0x40e280f10042 0x34474c858a80df 0x840178053003e 0x7e0e284f51312)) (q (w 0xac39780d30ae9 0x203c6e88d8105ee 0x212447989190096 0x13bc3ca86db003e) (w 0x1d4417401f80de 0x2c02e801f0057 0x7e02a81c50032 0x1ca470782650f75))) (q (q (w 0x2c02a801f0612 0x904000401f838a 0x17617c800080a7 0x2037c1d50001) (w 0x3cc000407581e2 0x21e169800080fb 0x2044c0ed0001 0xb6c000408b85ae)) (q (w 0x24e16c8000811b 0x204dc3010001 0xb54000409d85ba 0x29600482368143) (w 0x2053c0090395 0x73c00040a98486 0x2b616680008157 0x2059c2ff0001))))) (q (q (q (q (w 0x1e6400040b585fa 0x2ee3d580008173 0x205ec3830001 0x242dd40c78fc2) (w 0x34e1ca8000819f 0x206ac0ff0001 0x1dc00040d99012 0x36e525800080ef)) (q (w 0x206ec3b90001 0x2460740e18676 0x39e414800081cb 0x2074c8370001) (w 0x33bc00040ed907e 0x3c61e2800081df 0x2075c00901d5 0x204400040f38796))) (q (q (w 0x3fe00485b081f3 0x2082ccd10001 0x96c000410991ca 0x4366c580008217) (w 0x2087c3dd0001 0x8f40004111866e 0x46e0ec8000822b 0x208ecb470001)) (q (w 0xb44000412785f6 0x4b600482ee8257 0x2097c85d0001 0x243c00041318702) (w 0x32606480008277 0x20a0c9210001 0x6fc00041438812 0x53e20f80008297)))) (q (q (q (w 0x20a8c26b0001 0x18400041558bca 0x55e212800080c3 0x20acc40b0001) (w 0x1124000415b83ea 0x13e027800082bb 0x205fc0bf0001 0x1e04000415f8896)) (q (w 0x19e033800082c3 0x2089c1130001 0xf340004163877e 0x5be1b9800082cf) (w 0x2026c04d0001 0x1400041718652 0x5ee4fc8000800b 0x8ea0c1c49b0001))) (q (q (w 0x214400041878012 0x602380008313 0x6f2004c00903c5 0x20341488105068a) (w 0x197448986a9064a 0x19245c983f70986 0x240c47786690a12 0x2434423882d117e)) (q (w 0x1cec36d84a310fa 0x1c8c28989c509de 0x7c00c800b0a16 0xe1c2618104808f) (w 0x16842c185891726 0x13bc39d8037008a 0x40a01bc5130ec6 0x130c11a85dd01d6)))))) (q (q (q (q (q (w 0x3f403a8105068e 0xe1c27a89890946 0x85a022c6a10726 0x12cc01881450536) (w 0x1144078dd10dfe 0x246402584d10b4e 0x212447988c1120a 0x1e5436d803710fe)) (q (w 0x11c02a802b09de 0x7e00f81c50016 0x9941c381830f75 0x1ca47048e0f0c4a) (w 0x2c0e2801f0612 0xae1b88180803f 0x1160ef81e10c31 0x1ac036873f0be5))) (q (q (w 0x1140674047811e 0x1d40284027804e 0x13c06c802a808b 0x1ae36280d100ab) (w 0x21f43fd84db1c59 0x84017806b110a 0x26242778795008a 0x6400f865d09ea)) (q (w 0xe1c13340458016 0x20b428f8aeb00db 0x114417882b106a 0x7c32e85130ec6) (w 0x22fa022c00b0032 0x23e489880d0c56 0x19740478027006d 0x13d44c4812500ea)))) (q (q (q (w 0x144068858b008e 0x203a013c5010efa 0x2124479891905ee 0xdc0138878806f) (w 0x11402880d100ea 0x2c00c801f0cba 0x1d428f8158803f 0x1ca47048e0f0f76)) (q (w 0x6432e801f0612 0x13bc28987950ec6 0x17e432b40198016 0x139c4ec8e0d181a) (w 0x7e03a809b023a 0x9e403864b0d11 0x1a5c3348dad0259 0x13d404a814d1026))) (q (q (w 0x169444184ef0db6 0x1a842c485310b46 0xbc4968387099a 0x1d8c4ec82a1004e) (w 0xfc01740278a26 0x9c0688087094a 0x7c0e285291222 0x20cc48b84f51312)) (q (w 0x9e331800b0032 0x37fc01d8c7f0bb9 0xe7408b83530022 0x188c0664037851e) (w 0x17fc0b280830d56 0x34404380750b16 0xfc4b581dc807f 0x197420b803700ea))))) (q (q (q (q (w 0x63c0dc8063036e 0x31c0c080210792 0x640058529004e 0x21c19640278156) (w 0x25444f4037894a 0xbc25188831066 0x11603183c8807f 0x640138037007d)) (q (w 0x22fa047c00b0a52 0x22f2066c903056a 0x5642c4854707b6 0x32ac0c380cd0b42) (w 0x291420a87731b8e 0x1b14508843501a2 0x1db439d84a3012a 0x13d44c484ef0f2a))) (q (q (w 0x3362898763138a 0x1c45c984830ee1 0x21c4442887d0232 0x33e41c887710fe) (w 0x1c45c985630ee1 0x20ac41a882d1cee 0x20bc40b88271042 0x1db439d80cf019a)) (q (w 0xdc01781c509de 0x197406381810342 0x9c04785290156 0x1a013c0190016) (w 0x1a047c0270cba 0x3cc3db40cd804e 0x221443e8def0056 0x1ce43a5402b90fe)))) (q (q (q (w 0x33e41a80dd0f36 0x2624067806b0055 0xbc27784f50eda 0x14a406680c70042) (w 0x23c01380190016 0x19741bf88c48043 0x197401f402b8002 0xae01080190056)) (q (w 0x201c0c986231005 0xac00c800b0a52 0x2541fc8282807f 0x82c18f406b8d92) (w 0x1c4416408f85be 0x20bc40b8827106a 0x2214038887c819b 0x1ac41c887710fe))) (q (q (w 0xb7c114808f019a 0x1fea035c08d013a 0x20e443b888505ee 0x1c4362887880e3) (w 0xbc03580d100ea 0x13d44c484ef0db6 0x9c010802b007e 0x1da010c0190016)) (q (w 0x643318e09003e 0x2da00fc00b0042 0x3241a48a45012a 0x32647078e0b00ea) (w 0x2c09f84551c12 0x70a00fc01f0042 0xe1c1ab8577031e 0x168428987630b12))))))) (q (q (q (q (q (q (w 0x1d41ba8063003a 0x38246e18c990612 0x2ac0c0865d0f76 0x760638729038a) (w 0x23405a838b0301 0x747048c9900ea 0x64010801f018e 0x18200cc00b0a52)) (q (w 0x1242f9401d8f22 0x29141e184150452 0x7e280877d074e 0x27c2c589db0509) (w 0x21c1e182950106 0x1b4c488801f01a2 0xec44ed8148803f 0x46c054803707ee))) (q (q (w 0x740868529003e 0x1a72005c0190016 0x64005801f8da6 0x86055804c8017) (w 0x6400f80190016 0x370c01a8be70017 0xf22005c0190016 0x18944844019843e)) (q (w 0xa3c1c380279222 0x2312015c06f038a 0x220c4198909169a 0x640c04035805e) (w 0xde0af809300ba 0x13441e7849311a9 0x2444462891f0616 0xf447d88331212)))) (q (q (q (w 0x7142e281810496 0xc1201fc06f05be 0x197c01b803f02f2 0x1c8c3be8e13006a) (w 0x291420a850b0a02 0x2c0af80930056 0x11e42c5403780de 0xfc40a481dd08fe)) (q (w 0xd7408b83ed0852 0xbdc41a403f8f5e 0xf4024c817104e 0xbc441804d8d8a) (w 0x29ac27a8989007e 0xfe005865f0016 0x492030c65f0015 0x10e09e88330086))) (q (q (w 0x242c48985590bc5 0x1ae0a4864107e2 0x1ac23f848708f5 0x1a403781c506ee) (w 0xbc362804880d7 0x1c4021803d00d6 0x262400580610032 0x34403a803f09ea)) (q (w 0x1e3c08b4037806e 0xd2024c33114d6 0x105421680490f1a 0xdc252800b0c06) (w 0x7a201ac06f0a52 0x7140134037812a 0xd4043802a804f 0x12667f89088057))))) (q (q (q (q (w 0x1054280877d0be6 0x8a4037802b148a 0x3e2015c035010e 0x21c056802b0032) (w 0x10a00cc00b006a 0x81401f850b0cee 0x2c02880d100ea 0xc8c095402b8032)) (q (w 0xd6045809d05be 0xd402983970409 0x6600580190056 0x1bc015c1531931) (w 0xd2405b40358016 0x2541108e0b148a 0x326470780750192 0x115409f80351c12))) (q (q (w 0x2a00cc00b0032 0x1c200cc0190cc2 0xd627a8989009a 0x87c07080990125) (w 0x2f9c154820b0436 0xfe00c800b0cc2 0x21c36980690529 0x10e00c803f040a)) (q (w 0x184277873b069d 0x1d47048043027a 0x2c330803f003a 0x1944087400b8032) (w 0x81a00cc52b0216 0x2c00c803f9452 0x170423f87428087 0xd74123802f04c2)))) (q (q (q (w 0x186414b82df0126 0x1c8c37180c10642 0xd0410584f50a16 0x2c00c8043147a) (w 0x26c12480be8087 0x325402181371c12 0x239a00cc00b0032 0x20cc40988c515e2)) (q (w 0x244428587310136 0x220c01b88328087 0x7fc11c4037805e 0x8a401b8207001e) (w 0x14ac06980430126 0x1a12007c00b0032 0x1d24220836f10de 0x2f041fb86491726))) (q (q (w 0x3040578917118a 0x8a4201800f0416 0x13bc39d80430126 0x6406985010efa) (w 0x3922007c00b0a56 0x1ca47058e0f1c3a 0x144c3b181c5001e 0x2c295801901a6)) (q (w 0x79a007c66300a2 0x26c40984cb01ae 0x6642688fb05be 0x25436284a708d9) (w 0xd743e6802f1bc2 0xd0400c80f9008a 0x28f44c4873b0e46 0x239c27a84ef0a16)))))) (q (q (q (q (q (w 0x1bc48b88331106 0x26c02280f88033 0x6201bce091932 0x3e00780370016) (w 0x1a74059818f0301 0x3e007804f011a 0x113c5c988a50b15 0x1c2c46288e7005a)) (q (w 0x213448b88331106 0x262439d870f11f6 0x13d4277850b1222 0x66037800f0016) (w 0x383c724886b0611 0x6422a87291c16 0x574037800f0016 0x14cc45c400f8cc6))) (q (q (w 0x21d43bc88848033 0x433340379936 0x3444017404390fe 0x20cc2c5808303e6) (w 0x20ba026c00f01a2 0x2f9c02640438086 0x238c70e88c0809b 0x11c0044061920a)) (q (w 0x124473858b005a 0x244448b8833118a 0x1c3c27a898901a2 0x1df428987630a16) (w 0x13429580d30a02 0xba023c00b001e 0x35423f80831556 0x220c385858b0312)))) (q (q (q (w 0x34427a89891066 0x2292035c04d001e 0x239c2c58b93005a 0x20cc441870b118a) (w 0x1c3c0218019109a 0x24444c4873b0eda 0x13427a84ef0a16 0x3c068806b008e)) (q (w 0x2322007cbe70016 0x142c2c5873119f2 0x1f2c4714043805e 0x82c3b9841d1082) (w 0x120c51e803f0682 0x25450883b3004a 0x30c27a898909de 0x13ca023c5010efa))) (q (q (w 0x1bc429d86330d2e 0x2324048883910fe 0x48c36281250052 0x13d44c4802f0086) (w 0x1df406184ef0e76 0x2c420d40298a02 0x26241fb86491726 0x1c3c277873b09ea)) (q (w 0x6428987630a16 0x3a021c4ef0eda 0x714036404d8cba 0x23a428f826515d6) (w 0x1d8c47188df11c2 0x1ae295814f0a26 0x14ac0a7835d1479 0xe3435e853e80db))))) (q (q (q (q (w 0x120c240824f014a 0x10dc6a38aeb0bda 0x21fc43e873f110a 0x1ffc20e804701be) (w 0x1b401780c30052 0x144c3b183d300d6 0x14ac0a785010efa 0xfc403285848053)) (q (w 0x38ac416879b144a 0x144c3b1882b106a 0x2c014852b029e 0x274c0d94029809a) (w 0x99c01788c9070e 0x282c4c4808303e6 0x1bc14484f50b16 0xfc40a183ec808f))) (q (q (w 0x15406880471c56 0x11e026800b00de 0x7cc01d817f16a5 0x11402f40658f6a) (w 0x13bc3b688e311d2 0x11429d808480bf 0x213c36280df01c6 0x13bc01788851232)) (q (w 0x1ae02f84f51312 0x5ac571846f11e5 0x61c1058773075a 0xfac01f83410752) (w 0x1db427a8095147a 0x16842c6403f89de 0x21dc43f887d07fa 0x1b14071803e80db)))) (q (q (q (w 0x13241f8848300da 0x17c0358779096a 0xa2427a89ed1312 0x2ac0c08065005e) (w 0x163201fc529018e 0x11441fe840113da 0x20d4715879b0512 0xfc41788271912)) (q (w 0x2c01480470826 0x22007c04d001e 0x147c01680298a2a 0x242c48988c715e6) (w 0x14ac0a7891911d2 0x142c38784f51312 0x29a01fc5130ec6 0x2c6c0ef853f0d66))) (q (q (w 0x9942d0875909a6 0x23841928b93005a 0x22dc46d88e311be 0x1db439d84f51312) (w 0xb6285870f09de 0x2432023cddb0b05 0x17e02383f700c2 0x181c07285650695)) (q (w 0x17f428f81e104b2 0x22f46ed88bf1bba 0x53c00c804307fa 0x13bc3ca876d0a56) (w 0x13243bc85130eaa 0x24486406181c6 0x38c030804b1182 0x53c22e858701be))))))))) (q (q (q (q (q (q (q (w 0x2628987630a56 0x38c25583d70de1 0x47c20e8a1101be 0x17c0b68009005e) (w 0x1de42648c5306d6 0x1d8c01f80fb005a 0xdc4c4873b0e62 0x13d4277850b0a26)) (q (w 0x2629582bf029e 0x1a1413c83670a9d 0x2f5c22784c50b16 0x242c46386491726) (w 0x13d44c4884f11d2 0x1d54285870f0e76 0x13bc3b680190a26 0xa441b78b5c807f))) (q (q (w 0x210446f83251726 0x144c3aa873b116e 0x6427a86e30cd2 0x8a025c4ef0eda) (w 0x3ec025858701a2 0x1cec08a829d007e 0x147427a84ef0dc6 0xdc000845d029e)) (q (w 0x2c026800f0012 0xbc0838188807f 0x2c01b803f0097 0x38aa01fc00f009a) (w 0x1594148405f9a9a 0xc942d08b431636 0x238447486491726 0x1cec45b884111be)))) (q (q (q (w 0x13bc3b6801908ba 0x14542ba816880cb 0x2bcc32480731726 0x26244278913118e) (w 0x1db400c873b09ea 0x376c2c6406b89de 0xdac1fb806d87fa 0x1ac4dd87790992)) (q (w 0x1cec000801900ca 0x19627787950eda 0x1b2038c819116d 0x1ac02187790992) (w 0x13bc3ca876d0032 0x1324571851880d7 0x230448c890d17ae 0x1c4035884911e6))) (q (q (w 0x284421a80250906 0x19401786c5012a 0x13d427789890e76 0x2402f803f006e) (w 0x26005804d001e 0x26004814702c5 0x34a007c06f00a1 0x3442c340258a56)) (q (w 0x247c02588e702b6 0x2441988830cbe 0xac00486610016 0x22015c00900de) (w 0x297c350403f8cbe 0x12448881c50ef2 0xfc4738007123e 0x1512003c00b0056))))) (q (q (q (q (w 0xe1c33884910876 0xfc42c683eb0b4e 0xc41ff8d0506d6 0x1f3448884b50ef2) (w 0x2134473891f0d82 0x13bc371879511f6 0xfc004822109ea 0x220c003800b0056)) (q (w 0x88464c80090cc2 0x13fc29f40078012 0xc4428c843b07ea 0x12d43bc807317ae) (w 0x247c36088c51222 0x262447388fb109a 0x1cc4277873b09ea 0x2c01f88330a16))) (q (q (w 0xa2018c02b000e 0x242c4898af30a3e 0x262403985130ec6 0x1984018402989ea) (w 0x144437940098012 0x382c35a80c90692 0x1ca47078e491932 0x1c0048455027e)) (q (w 0x74003c00b0056 0x2c29580d30013 0x42400280f6803b 0x1c005806f003a) (w 0x22fc6db8b92803b 0x38740e2801e8057 0x242447388c51222 0x1c00585130ec6)))) (q (q (q (w 0x55200fc009003a 0x14a400f80a90786 0x76003800b003a 0x71416f80d10141) (w 0x67c094857a803f 0x23441fb8bd70692 0x211c48188e1117e 0x1c3c39d84f51312)) (q (w 0x6428587310e46 0x23a2018c4ef0eda 0x2c6c030402d805a 0x231c6ed80470b0e) (w 0xfe277876d08ba 0x147c01f89d10051 0xac01685130ec6 0xa7a014c4ef0e76))) (q (q (w 0xb401488bd0086 0x7c6c14029857e 0x3a3402382291bba 0x15d200fc8b511ee) (w 0x2e4c0b485150162 0x7c324838f00e6 0x1cc43b1877d0032 0x262439d876d0f2a)) (q (w 0x14040148031005a 0x13d4277850b0a26 0x2c086865d057e 0x7429581670012) (w 0x6600e8661000e 0xd2420e838f09d9 0x383c7248e0b02c6 0x2400c84550e52)))))) (q (q (q (q (q (w 0x74005852b02ce 0x1b8c39c831e8013 0xb7c2118b930e8e 0x1bc32e80e7000a) (w 0x66330810d0236 0xb7c2118e391c85 0x424073800501a2 0x1fdc05c84150042)) (q (w 0x2a400580190a52 0x1984086811b07a6 0x16003801d0012 0x2a400283b11b85) (w 0x3a002c0070012 0x9c028400780fa 0x1c03e828f070e 0x1c03e83a7000a))) (q (q (w 0x4ca003c00502c2 0xfb40ab822700b2 0x7dc2ed81430222 0x1bc0878025040a) (w 0x132c22b40098a56 0xf4068802f11ce 0x28f400681350112 0x140b080070012)) (q (w 0xbc32f886e8017 0xb2a007c1610012 0x146424884230ea6 0x10744418911071e) (w 0xbc00788c511ce 0x584004850113be 0x1e00280070016 0x1f40b08b4113b5)))) (q (q (q (w 0x1f40b0802f0082 0x1403e8e55000a 0x34cc1d286568013 0x14c2fb8cc30b72) (w 0x2422005c1270116 0x144c22f87550a9e 0x239c48f84b504f6 0x4440c2800b0846)) (q (w 0x4c069851d01aa 0x8c0688089040a 0x140b0802f00de 0x2262005c009000e) (w 0x3409a8529010e 0x2c2098a3d02c2 0x1e00280070012 0x7f411487830125))) (q (q (w 0x220c5a081351aea 0x132c188400f800a 0x239c48888c51026 0x1cc400780d10112) (w 0x2c00380090a16 0x1e0028499000a 0x1e00381510009 0x12ec261813914ad)) (q (w 0x1403e81350076 0x1403e80228013 0x3e32e80068017 0x1dcc3638097164d) (w 0x5ec20a8083005e 0x240058b41148a 0x26002807d02c2 0x4d4011800d1479))))) (q (q (q (q (w 0x11445fe8c548017 0x32c474187bd0e0a 0x1cec5a086610cba 0xbc003800b09de) (w 0x2e004800502c2 0xfc432e84230bb9 0xfaa009c14307da 0xfc446f88e102e6)) (q (w 0x58401785dd08ae 0x108c44c8413038a 0x14a42098087001e 0x2400381610026) (w 0x14005808901a2 0x1ef45848e82801f 0x197421185dd08a2 0x240b080070cc2))) (q (q (w 0x3c002800b0112 0x17fa002c0050932 0x14c07740078c3e 0x1e05680068013) (w 0x2084412879b0d45 0x3822005c82d106a 0x1140c0400f80ea 0x18c22c40138156)) (q (w 0x9a40024019840e 0x7e3ab8618803b 0x8629681f10009 0x24c16f88690c31) (w 0x64400c4023800a 0x24c704805d0302 0x27401180050156 0x8603780208033)))) (q (q (q (w 0x4041b081af00d1 0x1ef41f0802e8047 0x9a4009802308b2 0x2b4010805301f2) (w 0x80200cc019000a 0x6402a4023833a 0x142b683a68033 0x1dca012c06f0a5a)) (q (w 0x254354849d07b2 0x9e419891f118a 0x247c47380d705ed 0x21c2014c8fb109a) (w 0x1eca015c8850686 0x14b407a402d81fe 0x1bc00280190063 0x66c002403f80a2))) (q (q (w 0x9c44140418032 0x1c1938171007a 0xcb420a842d005e 0x64002865f148a) (w 0xfc049806f0082 0x9e1938180800f 0xa641980290079 0x1c014805d004d)) (q (w 0x64002865f0126 0xc9c07c40078156 0x4a014c005015a 0x1c7048c9900ba) (w 0x6401f80290126 0x13c1cb8022800f 0x1e0028019000e 0x14010806f0061))))))) (q (q (q (q (q (q (w 0x140cd801c8033 0x162c04180108043 0xc5c1b081c11066 0x1400380d1033a) (w 0x220c43988328047 0x1c0688023005e 0xc5c2ef80bc8047 0xd4017402981ea)) (q (w 0x34403a80290063 0x14011865f000e 0x140148022807b 0x2084644802c8053) (w 0x1c4c40b8359104a 0x34407e819d08a6 0x8c32f8021000e 0xbc01e80050032))) (q (q (w 0xa401780350052 0x1c06880230cbe 0x382c3188cba8043 0x1d8c02d87291c92) (w 0x21c0e2801d0a26 0x640108007001e 0x114c64c400780de 0x14010819d000e)) (q (w 0x662ef8362800f 0x1c00ec3f30009 0x210c06a852c800f 0x8600280070ba2) (w 0x210c07480db0411 0x10c400786648047 0x157412e857d066a 0x4ec10487570282)))) (q (q (q (w 0x3a414b83c30046 0x1c42180210152 0x340a5400f800a 0x2ac296855b10b6) (w 0x14003884300de 0x10cc07880ca8043 0x8410081310436 0x14003800f1086)) (q (w 0x4ec00c80688043 0x210c00780210176 0x9fa003c005000e 0x17ac0ba81210536) (w 0x101c26480330a32 0x1a8c62d85a70fba 0x2464471838f0d42 0x2124479890d1182))) (q (q (w 0x1b243b680370dd6 0x13d4277800b0e1e 0x1bc10581c50a16 0x23a468d88e2801f) (w 0x2543b9841d11c2 0x13bc005876d0056 0xbc10585610682 0x1b842ad855f004a)) (q (w 0x19740ce83bb0ada 0x14b40e28005000e 0x15b4018401980de 0x1bc296865d00ea) (w 0x1c002801901a2 0x15841a0800e8033 0xeec370855b0abe 0x604125865d033a))))) (q (q (q (q (w 0x2ac037852d16aa 0x3e00380050032 0x5c03d81b10189 0x38246e18c9906ea) (w 0x2d540c0800f026e 0x1403780ab0a5a 0x1fc3d9400f800e 0x20d4720882d104a)) (q (w 0x3c1f94017905e 0xb7c00f400f800a 0x35fa00cc5fb0126 0x19dc04a8e8d0cb2) (w 0x5c28580370bba 0x6452240178f7a 0x1141b0802f002e 0x2d542fa819106be))) (q (q (w 0x1c32e80ab0302 0x154002800f02de 0x1c2b980028033 0x1d401a401f800a) (w 0x1141b0802f002e 0x2ac0c085f5003e 0x3c0b780070cba 0x7400c80d1000a)) (q (w 0x674009869c802f 0x5c64c8019800a 0x4402b8080802f 0xd7c1038a390076) (w 0x26407c4011833a 0x7410580bc803b 0x5c0638179009e 0x148a00ec00f000e)))) (q (q (q (w 0x26243af8123002a 0xfc42ea87770eda 0x2ecc01c83d10106 0x15842b8862d022e) (w 0x418b842b0036 0x82c1d580070cba 0x97a000c0050dc2 0x2c27a8037052e)) (q (w 0x2e01784311992 0x4316808107a9 0x22c0e2800b062e 0x16fc029805d00ea) (w 0x31c28e865d02fa 0x5bc00e801101a2 0x14003801701da 0x10bc0184001801e))) (q (q (w 0x74068800101ee 0x1c32e801701da 0x1741384001801e 0x184c0008e091b86) (w 0x1c007801700a6 0x822000c0070cc2 0x210c003812f054e 0x6ba000c0050002)) (q (w 0x7c409a80bd001a 0x400280ab0302 0x4d2003c00507e6 0x24331400b8076) (w 0x14003817d00ce 0x2ac1f940078002 0xb3a007c0050013 0x3409981370f7a)))))) (q (q (q (q (w 0x1f40c08019035e 0x9a40f880bd0112 0x14003800f07e6 0x126432a40078002) (w 0x2c2427786db0416 0xfcc0f880bd0102 0x1e0008005000e 0x58400280090225)) (q (w 0x175c2fa40098002 0x400280070302 0x21a4002400d8156 0x5472a8618802b) (w 0x340bc80f905be 0x141f980010012 0xc3de85dc801b 0x3c00980791b42))) (q (q (w 0x1974044807d0846 0x40068005000e 0x9ec38286fc8007 0x10540088b0913ae) (w 0x2f400180ed0102 0x3440b080871132 0x224004807d0846 0x1c32e8001001a)) (q (w 0xe00283f3000a 0x44c0be81770145 0xc0008161000a 0x140558026800f) (w 0x2600283f30006 0x133c6ba8b0909f1 0x2c28589bf05be 0x174029826d0c02)))) (q (w 0x584017817901f2 0x1c32f86610012 0x472a80030002 0x36843df850a800f) (w 0x2240ce819b08a6 0xc32f8661000e 0x40b08005005e 0x102a2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h60 h61 h67 h71 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3949,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1176 u71 71) u95 95),(R u48 Z2028 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4047,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R Z1366 u59 59),(R u48 Z2224 48),Z3385⟩,⟨⟨Z685,Z4152,Z685,Z685⟩,Z1536,(R u63 Z2396 63),Z3665⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2706,Z3840⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3969,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1218,Z2080,(R u128 Z3108 128)⟩,⟨⟨(R u67 Z547 67),Z4081,(R u67 Z547 67),(R u67 Z547 67)⟩,(R u32 Z1411 32),(R Z2275 u112 112),Z3467⟩,⟨Z735,(R (R u32 Z1631 32) u64 64),Z2511,Z3721⟩,⟨Z970,Z1886,Z2755,Z3880⟩⟩,⟨⟨⟨Z304,Z3997,Z304,Z304⟩,Z1268,(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z609,Z4110,Z609,Z609⟩,Z1468,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨(R u48 Z784 48),Z1746,Z2594,Z3761⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z2802,Z3908⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z4028 u23 23),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1322 82),Z2174,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z632,Z4128,Z632,Z632⟩,(R u32 Z1501 32),Z2362,Z3618⟩,⟨Z814,(R u67 Z1792 67),Z2647,Z3803⟩,⟨(R u18 Z1081 18),(R Z1983 u55 55),(R u128 Z2905 128),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3954,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2040,Z2972⟩,⟨⟨Z518,Z4053,Z518,Z518⟩,Z1375,(R u48 Z2241 48),Z3434⟩,⟨⟨Z701,(R Z4156 u60 60),Z701,Z701⟩,(R u63 (R u32 Z1560 32) 63),(R u63 Z2402 63),Z3682⟩,⟨(R (R Z938 u3 3) u23 23),Z1854,(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3974,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2091,Z3112⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,Z1428,Z2285,Z3493⟩,⟨Z750,(R u34 (R u1 Z1668 1) 34),(R (R Z2537 u81 81) u97 97),Z3733⟩,⟨(R u18 Z982 18),(R (R Z1903 u69 69) u97 97),Z2767,Z3884⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u23 23),Z4009,(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,(R (R Z1286 u73 73) u81 81),(R u98 Z2145 98),(R u128 Z3214 128)⟩,⟨⟨Z614,Z4114,Z614,Z614⟩,(R Z1472 u61 61),(R u48 Z2332 48),Z3579⟩,⟨(R u32 Z789 32),Z1763,(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨Z1043,(R u98 Z1944 98),Z2872,Z3914⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z4032 u23 23) u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1329 82),(R Z2193 u59 59),Z3321⟩,⟨⟨Z640,Z4132,Z640,Z640⟩,Z1507,Z2374,Z3633⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1802 34),(R Z2673 u60 60),Z3813⟩,⟨(R u18 Z1089 18),(R (R Z2006 u71 71) u111 111),Z2922,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),Z3958,(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,(R u32 Z1199 32),Z2047,Z2994⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3452⟩,⟨⟨Z719,(R Z4160 u60 60),Z719,Z719⟩,(R u63 Z1572 63),(R u48 Z2453 48),Z3688⟩,⟨Z950,Z1867,Z2736,Z3866⟩⟩,⟨⟨⟨Z249,Z3978,Z249,Z249⟩,Z1247,(R (R Z2112 u73 73) u97 97),(R u128 Z3116 128)⟩,⟨⟨Z569,(R Z4099 u60 60),Z569,Z569⟩,Z1440,(R Z2302 u61 61),Z3505⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),Z2781,Z3896⟩⟩,⟨⟨⟨Z395,(R Z4017 u23 23),Z395,Z395⟩,(R u18 Z1299 18),(R u98 Z2154 98),(R u128 Z3218 128)⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,Z1481,Z2339,Z3593⟩,⟨(R u48 (R u32 Z793 32) 48),Z1778,Z2623,Z3786⟩,⟨Z1053,Z1955,(R (R Z2881 u55 55) u64 64),Z3918⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4038,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1337,Z2200,Z3328⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,(R u32 Z1513 32),(R Z2378 u112 112),Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,Z2681,Z3829⟩,⟨(R u82 Z1108 82),Z2011,(R (R Z2935 u59 59) u61 61),(R Z3938 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),(R Z3963 u23 23),(R u67 Z175 67),(R u67 Z175 67)⟩,Z1211,Z2067,Z3001⟩,⟨⟨(R u67 Z543 67),Z4062,(R u67 Z543 67),(R u67 Z543 67)⟩,(R u32 Z1395 32),Z2269,Z3462⟩,⟨⟨Z723,Z4164,Z723,Z723⟩,(R u32 Z1623 32),(R (R u48 Z2460 48) u64 64),Z3706⟩,⟨(R u67 Z960 67),Z1875,(R (R Z2750 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,Z1259,Z2117,Z3194⟩,⟨⟨Z590,Z4106,Z590,Z590⟩,Z1452,(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨Z778,(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3756⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),Z2788,Z3902⟩⟩,⟨⟨⟨Z399,(R Z4023 u23 23),Z399,Z399⟩,(R u18 Z1306 18),(R u98 Z2163 98),(R u63 Z3246 63)⟩,⟨⟨Z625,Z4123,Z625,Z625⟩,(R (R Z1496 u95 95) u125 125),(R u48 Z2344 48),Z3613⟩,⟨(R u48 (R u32 Z797 32) 48),(R u67 Z1782 67),(R (R Z2641 u119 119) u123 123),Z3794⟩,⟨(R (R Z1072 u69 69) u81 81),Z1965,(R u128 Z2899 128),Z3923⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4043,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1349,(R Z2220 u123 123),Z3339⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4148,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1532,(R u63 (R u48 Z2388 48) 63),Z3651⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2696,Z3833⟩,⟨(R u82 Z1120 82),(R u48 Z2020 48),Z2948,(R Z3943 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3950,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2029 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z512,(R Z4048 u60 60),Z512,Z512⟩,(R Z1367 u59 59),(R u48 Z2228 48),Z3399⟩,⟨⟨Z690,Z4153,Z690,Z690⟩,(R Z1548 u96 96),(R u63 Z2398 63),Z3670⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1841 98),Z2710,Z3841⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3970,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1224,Z2083,(R u128 Z3109 128)⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,(R Z1418 u60 60),Z2276,Z3488⟩,⟨Z747,(R (R u32 Z1632 32) u64 64),Z2512,Z3722⟩,⟨(R u18 Z971 18),Z1892,Z2756,Z3881⟩⟩,⟨⟨⟨Z309,Z4002,Z309,Z309⟩,Z1274,(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z610,Z4111,Z610,Z610⟩,(R Z1469 u61 61),Z2329,Z3561⟩,⟨(R u32 Z785 32),Z1751,Z2597,Z3762⟩,⟨Z1021,(R u98 Z1938 98),Z2805,Z3911⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z4029 u23 23),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1323 82),Z2179,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,(R u32 Z1502 32),Z2363,Z3619⟩,⟨(R (R Z826 u96 96) u112 112),Z1799,Z2653,Z3806⟩,⟨(R u18 Z1083 18),(R Z1984 u55 55),(R Z2908 u119 119),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3955,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1182,Z2041,(R Z2989 u60 60)⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,Z1381,(R Z2247 u60 60),Z3439⟩,⟨⟨Z704,Z4157,Z704,Z704⟩,(R u63 (R u32 Z1563 32) 63),(R u48 Z2446 48),Z3683⟩,⟨(R (R Z940 u3 3) u23 23),Z1855,(R (R Z2726 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3975,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2093,Z3113⟩,⟨⟨(R u67 Z558 67),Z4093,(R u67 Z558 67),(R u67 Z558 67)⟩,Z1429,(R Z2297 u61 61),Z3495⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R (R Z2538 u81 81) u97 97),Z3735⟩,⟨(R u18 Z983 18),(R (R Z1904 u69 69) u97 97),Z2768,Z3885⟩⟩,⟨⟨⟨Z353,Z4011,Z353,Z353⟩,Z1288,(R u98 Z2148 98),(R u128 Z3215 128)⟩,⟨⟨Z615,Z4116,Z615,Z615⟩,(R Z1473 u61 61),(R u48 Z2333 48),Z3582⟩,⟨(R u48 Z790 48),(R Z1768 u3 3),(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨(R Z1044 u23 23),(R u98 Z1948 98),Z2875,Z3915⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4033 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1331 82),(R Z2195 u59 59),Z3323⟩,⟨⟨Z643,Z4141,Z643,Z643⟩,Z1509,Z2375,Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2678,Z3823⟩,⟨(R u18 Z1094 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2932,Z3935⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z3959 u60 60),Z159,Z159⟩,(R u32 Z1200 32),(R Z2063 u112 112),Z2995⟩,⟨⟨Z528,Z4059,Z528,Z528⟩,(R (R Z1392 u95 95) u123 123),Z2258,Z3456⟩,⟨⟨Z720,Z4161,Z720,Z720⟩,(R u32 Z1617 32),(R (R u48 Z2456 48) u64 64),Z3691⟩,⟨(R u67 Z951 67),Z1868,Z2745,Z3868⟩⟩,⟨⟨⟨Z261,(R Z3979 u60 60),Z261,Z261⟩,Z1248,(R (R Z2114 u73 73) u97 97),Z3117⟩,⟨⟨Z584,Z4101,Z584,Z584⟩,(R Z1441 u96 96),Z2307,Z3517⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),Z2782,Z3897⟩⟩,⟨⟨⟨Z396,(R Z4018 u23 23),Z396,Z396⟩,(R u18 Z1302 18),(R u98 Z2157 98),(R u128 Z3219 128)⟩,⟨⟨Z619,Z4120,Z619,Z619⟩,Z1490,(R u48 Z2341 48),Z3594⟩,⟨(R u32 Z794 32),(R u67 Z1779 67),Z2624,Z3787⟩,⟨Z1058,Z1958,(R (R Z2883 u55 55) u64 64),Z3919⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4039,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1341,Z2211,Z3333⟩,⟨⟨Z660,Z4145,Z660,Z660⟩,(R u32 Z1514 32),(R Z2379 u112 112),Z3642⟩,⟨(R u18 Z890 18),(R u98 Z1826 98),Z2682,Z3830⟩,⟨(R u82 Z1109 82),(R u48 Z2013 48),(R (R Z2938 u59 59) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z3964,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1212,Z2070,Z3015⟩,⟨⟨Z544,(R Z4063 u60 60),Z544,Z544⟩,(R u32 Z1399 32),(R Z2270 u112 112),Z3463⟩,⟨⟨Z724,(R Z4165 u60 60),Z724,Z724⟩,(R (R u32 Z1628 32) u64 64),(R (R u48 Z2461 48) u64 64),Z3716⟩,⟨Z961,Z1877,(R Z2751 u125 125),Z3877⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3985,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1260,(R u34 Z2119 34),Z3195⟩,⟨⟨Z598,Z4107,Z598,Z598⟩,Z1453,(R (R Z2325 u111 111) u125 125),Z3546⟩,⟨(R u32 Z780 32),(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3758⟩,⟨(R u82 Z1009 82),Z1929,Z2789,Z3904⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4024 u23 23),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1308 18),Z2166,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z628,Z4125,Z628,Z628⟩,(R (R Z1497 u95 95) u125 125),(R u48 Z2345 48),Z3614⟩,⟨Z804,Z1789,(R (R Z2642 u119 119) u123 123),Z3799⟩,⟨(R (R Z1074 u69 69) u81 81),Z1971,(R u128 Z2900 128),Z3924⟩⟩,⟨⟨⟨Z497,Z4044,Z497,Z497⟩,Z1358,(R (R Z2221 u111 111) u123 123),Z3341⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z4149 u60 60),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1533,(R u63 (R u48 Z2390 48) 63),Z3654⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2697,Z3835⟩,⟨(R u82 Z1121 82),Z2021,Z2958,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3951,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u48 Z2031 48),Z2965⟩,⟨⟨Z513,Z4049,Z513,Z513⟩,Z1369,(R u48 Z2230 48),Z3412⟩,⟨⟨Z694,Z4154,Z694,Z694⟩,(R Z1552 u96 96),(R u63 Z2399 63),Z3671⟩,⟨Z917,Z1850,(R (R Z2721 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3971,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1227,Z2086,(R u128 Z3110 128)⟩,⟨⟨(R u67 Z555 67),Z4087,(R u67 Z555 67),(R u67 Z555 67)⟩,Z1423,Z2281,Z3489⟩,⟨Z748,(R u34 (R u1 Z1663 1) 34),Z2513,Z3724⟩,⟨(R u18 Z972 18),(R (R Z1900 u69 69) u97 97),Z2757,Z3882⟩⟩,⟨⟨⟨Z315,Z4005,Z315,Z315⟩,(R (R Z1282 u73 73) u81 81),(R u34 Z2132 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z612,(R Z4112 u60 60),Z612,Z612⟩,(R Z1470 u61 61),(R u48 Z2330 48),Z3572⟩,⟨(R u48 Z786 48),Z1752,Z2598,Z3763⟩,⟨Z1023,(R u98 Z1942 98),Z2859,Z3912⟩⟩,⟨⟨⟨Z405,(R Z4030 u23 23),Z405,Z405⟩,(R u82 Z1325 82),Z2185,Z3317⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,(R u32 Z1503 32),Z2364,Z3620⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1800 34),Z2654,Z3808⟩,⟨(R u18 Z1087 18),Z1985,Z2912,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3956,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u32 Z1196 32),Z2043,(R Z2991 u60 60)⟩,⟨⟨Z522,Z4055,Z522,Z522⟩,(R Z1388 u95 95),Z2252,Z3445⟩,⟨⟨Z713,Z4158,Z713,Z713⟩,(R u63 Z1566 63),(R u48 Z2448 48),Z3684⟩,⟨Z948,Z1860,Z2732,Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3976,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,Z2096,(R u128 Z3114 128)⟩,⟨⟨(R Z561 u73 73),Z4095,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1430,(R Z2299 u61 61),Z3496⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1720 34),(R (R Z2539 u81 81) u97 97),Z3737⟩,⟨(R u18 Z985 18),Z1905,Z2769,Z3886⟩⟩,⟨⟨⟨Z361,(R Z4013 u60 60),Z361,Z361⟩,(R u18 Z1290 18),(R u98 Z2151 98),(R u128 Z3216 128)⟩,⟨⟨Z616,Z4117,Z616,Z616⟩,Z1478,Z2335,Z3589⟩,⟨(R u32 Z791 32),(R Z1769 u3 3),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R Z1046 u23 23),(R u98 Z1949 98),Z2878,(R Z3916 u60 60)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4034,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),(R Z2196 u59 59),Z3325⟩,⟨⟨Z647,Z4142,Z647,Z647⟩,Z1510,(R Z2376 u112 112),Z3637⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2679,Z3826⟩,⟨(R u82 Z1103 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3960,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u32 Z1202 32),Z2064,Z2997⟩,⟨⟨Z531,Z4060,Z531,Z531⟩,(R (R Z1393 u95 95) u123 123),Z2259,Z3458⟩,⟨⟨Z721,Z4162,Z721,Z721⟩,(R u32 Z1618 32),(R (R u48 Z2458 48) u64 64),Z3697⟩,⟨Z952,Z1872,(R (R Z2747 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z262,Z3980,Z262,Z262⟩,Z1251,(R (R Z2115 u73 73) u97 97),(R Z3121 u123 123)⟩,⟨⟨Z587,Z4103,Z587,Z587⟩,(R Z1446 u96 96),Z2311,Z3521⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3745⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z2783,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z397,(R Z4020 u23 23),Z397,Z397⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3222⟩,⟨⟨Z621,Z4121,Z621,Z621⟩,(R Z1494 u95 95),(R u48 Z2342 48),Z3595⟩,⟨(R u48 Z795 48),Z1780,Z2630,Z3789⟩,⟨Z1064,Z1959,(R (R Z2884 u55 55) u64 64),Z3920⟩⟩,⟨⟨⟨Z460,Z4040,Z460,Z460⟩,Z1343,(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4146,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u32 Z1515 32),(R Z2381 u112 112),Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2690,Z3831⟩,⟨(R u82 Z1113 82),(R u48 Z2016 48),Z2946,Z3940⟩⟩⟩,⟨⟨⟨⟨Z184,Z3965,Z184,Z184⟩,Z1214,Z2076,Z3016⟩,⟨⟨Z545,Z4064,Z545,Z545⟩,(R u32 Z1400 32),(R Z2271 u112 112),Z3464⟩,⟨⟨Z725,Z4166,Z725,Z725⟩,(R (R u32 Z1629 32) u64 64),Z2488,Z3718⟩,⟨(R u67 Z962 67),Z1880,(R (R Z2752 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3993,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1262,(R u34 Z2122 34),Z3196⟩,⟨⟨Z604,Z4108,Z604,Z604⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R u48 Z781 48),(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3759⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),Z2800,Z3906⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4026 u23 23),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1316 82),Z2170,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z630,Z4126,Z630,Z630⟩,(R (R Z1499 u95 95) u125 125),Z2354,Z3615⟩,⟨Z805,(R u67 Z1790 67),(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨Z1076,(R Z1979 u55 55),(R u128 Z2902 128),Z3926⟩⟩,⟨⟨⟨Z498,Z4045,Z498,Z498⟩,(R Z1363 u59 59),(R (R Z2222 u111 111) u123 123),Z3351⟩,⟨⟨Z671,(R Z4150 u60 60),Z671,Z671⟩,Z1534,(R u63 (R u48 Z2392 48) 63),Z3661⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2699,Z3837⟩,⟨Z1126,(R u48 Z2025 48),(R (R Z2959 u123 123) u125 125),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3953,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2034,Z2971⟩,⟨⟨Z516,Z4051,Z516,Z516⟩,Z1370,(R u48 Z2236 48),Z3427⟩,⟨⟨Z695,Z4155,Z695,Z695⟩,(R u63 (R u32 Z1557 32) 63),(R u63 Z2401 63),Z3680⟩,⟨Z926,Z1852,(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3973,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1234 u96 96),Z2089,Z3111⟩,⟨⟨(R u67 Z556 67),Z4088,(R u67 Z556 67),(R u67 Z556 67)⟩,Z1424,Z2283,Z3491⟩,⟨Z749,(R u34 (R u1 Z1666 1) 34),Z2525,Z3726⟩,⟨(R u18 Z981 18),(R (R Z1901 u69 69) u97 97),Z2762,Z3883⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u23 23),Z4007,(R (R Z321 u3 3) u23 23),(R (R Z321 u3 3) u23 23)⟩,(R (R Z1285 u73 73) u81 81),(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z613,Z4113,Z613,Z613⟩,(R Z1471 u61 61),(R u48 Z2331 48),Z3575⟩,⟨(R u48 (R u32 Z787 32) 48),Z1754,Z2610,Z3764⟩,⟨Z1032,(R u98 Z1943 98),Z2871,Z3913⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4031 u23 23),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1328 82),(R Z2191 u59 59),Z3318⟩,⟨⟨Z639,(R Z4131 u60 60),Z639,Z639⟩,(R u32 Z1504 32),Z2365,Z3632⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1801 34),(R Z2671 u60 60),Z3809⟩,⟨(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),Z2921,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3957,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u32 Z1197 32),Z2044,Z2992⟩,⟨⟨Z524,Z4057,Z524,Z524⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3446⟩,⟨⟨Z718,Z4159,Z718,Z718⟩,(R u63 Z1569 63),(R u48 Z2450 48),Z3686⟩,⟨(R u67 Z949 67),Z1866,Z2733,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3977,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,Z2102,(R u128 Z3115 128)⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,Z1436,(R Z2300 u61 61),Z3498⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1723 34),Z2541,Z3738⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),Z2778,Z3895⟩⟩,⟨⟨⟨Z379,Z4015,Z379,Z379⟩,(R u18 Z1297 18),(R u98 Z2152 98),(R u128 Z3217 128)⟩,⟨⟨Z617,Z4118,Z617,Z617⟩,Z1479,Z2337,Z3591⟩,⟨(R u48 Z792 48),Z1777,(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨Z1051,(R u98 Z1950 98),(R (R Z2880 u55 55) u64 64),Z3917⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4036,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1334 82),Z2198,Z3327⟩,⟨⟨Z648,Z4143,Z648,Z648⟩,(R u32 Z1512 32),(R Z2377 u112 112),Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2680,Z3827⟩,⟨(R u82 Z1107 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3961,(R u67 Z172 67),(R u67 Z172 67)⟩,(R Z1205 u23 23),Z2065,Z2998⟩,⟨⟨(R Z533 u3 3),Z4061,(R Z533 u3 3),(R Z533 u3 3)⟩,Z1394,Z2265,Z3460⟩,⟨⟨Z722,(R Z4163 u60 60),Z722,Z722⟩,(R u32 Z1620 32),(R (R u48 Z2459 48) u64 64),Z3703⟩,⟨(R u67 Z953 67),Z1874,(R (R Z2748 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z287,(R Z3981 u23 23),Z287,Z287⟩,Z1256,(R (R Z2116 u73 73) u97 97),Z3177⟩,⟨⟨Z588,Z4104,Z588,Z588⟩,Z1447,Z2320,Z3524⟩,⟨Z777,(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3749⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),Z2787,Z3901⟩⟩,⟨⟨⟨Z398,(R Z4022 u23 23),Z398,Z398⟩,(R u18 Z1305 18),(R u98 Z2161 98),(R Z3228 u125 125)⟩,⟨⟨Z622,(R Z4122 u60 60),Z622,Z622⟩,(R (R Z1495 u95 95) u125 125),(R u48 Z2343 48),Z3596⟩,⟨(R u48 (R u32 Z796 32) 48),(R u67 Z1781 67),Z2636,Z3791⟩,⟨(R (R Z1070 u69 69) u81 81),Z1962,(R u128 Z2896 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z483 u2 2),Z4042,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1344,(R (R Z2219 u111 111) u123 123),Z3337⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4147,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u32 Z1516 32),(R u63 (R u48 Z2385 48) 63),Z3649⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2693,Z3832⟩,⟨(R u82 Z1115 82),(R u48 Z2019 48),Z2947,Z3941⟩⟩⟩,⟨⟨⟨⟨Z185,Z3967,Z185,Z185⟩,Z1215,Z2077,Z3017⟩,⟨⟨(R u67 Z546 67),Z4079,(R u67 Z546 67),(R u67 Z546 67)⟩,(R u32 Z1406 32),(R Z2274 u112 112),Z3465⟩,⟨⟨Z729,(R Z4167 u60 60),Z729,Z729⟩,(R (R u32 Z1630 32) u64 64),Z2499,Z3719⟩,⟨(R u67 Z963 67),Z1881,Z2753,Z3879⟩⟩,⟨⟨⟨Z302,Z3995,Z302,Z302⟩,Z1265,(R u34 Z2125 34),Z3197⟩,⟨⟨Z606,Z4109,Z606,Z606⟩,Z1464,(R Z2327 u125 125),Z3559⟩,⟨(R u32 Z783 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3760⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),Z2801,Z3907⟩⟩,⟨⟨⟨(R Z402 u71 71),(R Z4027 u23 23),(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1319 82),Z2172,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z631,Z4127,Z631,Z631⟩,Z1500,Z2361,Z3617⟩,⟨Z808,(R u67 Z1791 67),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R u18 Z1077 18),(R Z1982 u55 55),(R u128 Z2903 128),Z3928⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4046,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R Z1364 u59 59),Z2223,Z3384⟩,⟨⟨Z681,Z4151,Z681,Z681⟩,Z1535,(R u63 Z2394 63),Z3663⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2700,Z3839⟩,⟨Z1156,(R u48 Z2026 48),(R (R Z2960 u123 123) u125 125),Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
