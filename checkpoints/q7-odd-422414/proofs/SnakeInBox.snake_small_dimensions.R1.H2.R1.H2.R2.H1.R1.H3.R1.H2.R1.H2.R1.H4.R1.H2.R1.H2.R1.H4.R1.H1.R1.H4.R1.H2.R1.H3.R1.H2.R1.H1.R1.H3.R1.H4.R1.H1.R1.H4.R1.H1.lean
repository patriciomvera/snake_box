import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s2545722 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 983064) (lf 155655) (lf 155655)) (lf 1876149) (lf 1679561) (lf 1657386792527921200)) (node (node (lf 17043571204107) (lf 138550143057966) (lf 17043571204107) (lf 17043571204107)) (lf 8707709976289488486540) (lf 5436448785) (lf 1711436585663037532)) (node (lf 116558702747794) (lf 8929061900174174208146) (lf 66526963769369) (lf 3408175)) (node (lf 51131384569877) (lf 138001260109979) (lf 123709823844560) (lf 3342697))) (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 7047028807) (lf 7718199347)) (node (node (lf 96217938911367) (lf 12483076154) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 1080987069898653896) (lf 2048238)) (node (lf 12282159239) (lf 16443187381) (lf 1126020317460381850) (lf 3277117)) (node (lf 1302559) (lf 68723839311925) (lf 16040927459) (lf 3342709))) (node (node (node (lf 1006739467) (lf 11677319203) (lf 1006739467) (lf 1006739467)) (lf 1400875) (lf 630859) (lf 68727597867123)) (node (node (lf 7674566190327676371080) (lf 1876035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783085) (lf 6241820755) (lf 3375377)) (node (lf 32437673615371) (lf 101167352135846) (lf 123709890977997) (lf 3342663)) (node (lf 106113677910173) (lf 106115557073053) (lf 13282160193960214593576) (lf 3383707))) (node (node (node (lf 1155085) (lf 16241279011) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 15906480331) (lf 8121131065)) (node (node (lf 10134659219) (lf 15033368672) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 14832803989) (lf 3440927)) (node (lf 102815008776339) (lf 106115288719529) (lf 8265136760400524181660) (lf 3375457)) (node (lf 417827) (lf 175926222979120) (lf 8389500973) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1876173) (lf 132507057660081)) (node (node (lf 2080514063) (lf 119858981978166) (lf 2080514063) (lf 2080514063)) (lf 1360113478899384334) (lf 7584096337) (lf 139105067245789)) (node (lf 17044108140563) (lf 7852171315) (lf 1794139) (lf 3162419)) (node (lf 103914654638235) (lf 1126003273486385306) (lf 123709555343520) (lf 3506539))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 7047159881) (lf 134706483716275)) (node (node (lf 783713206245908614) (lf 12483231802) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416622121) (lf 12470512450370236071954) (lf 3227907)) (node (lf 10330573028832560988180) (lf 1499191) (lf 68725987057755) (lf 3440961)) (node (lf 157232243326990) (lf 95509714816837451367415836) (lf 16040878279) (lf 3309943))) (node (node (node (lf 5033385995) (lf 12482723875) (lf 5033385995) (lf 5033385995)) (lf 3154468875) (lf 120410282221707) (lf 112434528969722038816768052)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 7852466261) (lf 3211543)) (node (lf 50031738707979) (lf 100617260679318) (lf 121510733455517) (lf 3490127)) (node (lf 123708011454623) (lf 139100905906333) (lf 15638012073) (lf 10939924496))) (node (node (node (lf 112709673787531) (lf 16912769148) (lf 112709673787531) (lf 112709673787531)) (lf 7315365933) (lf 14027432077) (lf 66528306077785)) (node (node (lf 10403111059) (lf 16241279077) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 14564253847) (lf 3178789)) (node (lf 120409073901723) (lf 105565532881064) (lf 9298167940976408625308) (lf 3490145)) (node (lf 1466531) (lf 106115288670369) (lf 132507057627309) (lf 1335320)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 4899528711) (lf 1085498367919390896)) (node (node (lf 3154239495) (lf 131953610063926) (lf 3154239495) (lf 3154239495)) (lf 96218744414351) (lf 62128917192721) (lf 139104664395965)) (node (lf 30238650327047) (lf 4094074901) (lf 1558295504352788506) (lf 3473717)) (node (lf 121508719763613) (lf 35738222026797) (lf 827491) (lf 3342701))) (node (node (node (lf 13355901063) (lf 119857371365406) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 13490512009) (lf 138005018468531)) (node (node (lf 44533509398537) (lf 123158187999296) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446959) (lf 133605361361107) (lf 3350935)) (node (lf 17044376608779) (lf 3691405351) (lf 51133398229021) (lf 3547567)) (node (lf 88521357582479) (lf 139101174472891) (lf 130857454813382) (lf 3187075))) (node (node (node (lf 13624254603) (lf 14630469667) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 1679437) (lf 1103514964915290292)) (node (node (lf 3422724115) (lf 131956025983066) (lf 3422724115) (lf 3422724115)) (lf 132503030849681) (lf 14564368595) (lf 3522841)) (node (lf 87421711769739) (lf 66524279136281) (lf 139103322218709) (lf 3293523)) (node (lf 123708011454609) (lf 9298010295745849426076) (lf 6644391979) (lf 105562780467216))) (node (node (node (lf 95118293082253) (lf 11677491246) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 8707854109071898132620) (lf 16980599003)) (node (node (lf 14161240211) (lf 16912449637) (lf 14161240211) (lf 14161240211)) (lf 133602945179827) (lf 118761350283414) (lf 3326245)) (node (lf 8043492070650799079562) (lf 1414163272303001626) (lf 193520556802136) (lf 3195235)) (node (lf 1384611) (lf 106115489988768) (lf 1135037413527748780) (lf 12885426200)))) (node (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 1630343) (lf 7852679251)) (node (node (lf 87420906365063) (lf 105565599039546) (lf 87420906365063) (lf 87420906365063)) (lf 8781442908838841073806) (lf 132506252353737) (lf 1139548160517701820)) (node (lf 12282159251) (lf 12148170901) (lf 1126020867820241098) (lf 3391803)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 1876195) (lf 3457393))) (node (node (node (lf 9740205152083120300038) (lf 131951999451166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637815465) (lf 15638143177) (lf 1126034063570387122)) (node (node (lf 114909770817679) (lf 12885884992) (lf 114909770817679) (lf 114909770817679)) (lf 35737416572945) (lf 133605361344659) (lf 3547567)) (node (lf 50029725442059) (lf 101717107957927) (lf 68725987057741) (lf 3293509)) (node (lf 87971601793166) (lf 139100906021037) (lf 130857051930790) (lf 3416479))) (node (node (node (lf 11476885643) (lf 1876003) (lf 11476885643) (lf 11476885643)) (lf 783720904639398026) (lf 7315628109) (lf 942135)) (node (node (lf 5570224147) (lf 15033213024) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 14832836821) (lf 3490077)) (node (lf 120407060603027) (lf 66524816023593) (lf 139103322218653) (lf 3473755)) (node (lf 1008911880453079184) (lf 1441187618913452080) (lf 199018181902378) (lf 15369109520))) (node (node (node (lf 918820095555379338) (lf 15369355310) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906250925) (lf 183623408467982) (lf 16846119099)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 133602945163411) (lf 66526963769429) (lf 3326247)) (node (lf 8043618172539877081226) (lf 103916399648923) (lf 123709890961617) (lf 3342691)) (node (lf 1482921) (lf 680003) (lf 1974385) (lf 827416))))) (node (node (node (node (node (lf 548871) (lf 16912449560) (lf 548871) (lf 548871)) (lf 1026919682631073954) (lf 1745097) (lf 1657386792527724592)) (node (node (lf 17043571204103) (lf 102266795671606) (lf 17043571204103) (lf 17043571204103)) (lf 1433647) (lf 6510223433) (lf 1711436585663037500)) (node (lf 116560313360530) (lf 1482805) (lf 15101272277) (lf 3457327)) (node (lf 51131384569869) (lf 846779546229620890) (lf 1013430876934635680) (lf 3359083))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 4899528713) (lf 63228563054643)) (node (node (lf 711647915559436422) (lf 15369453626) (lf 711647915559436422) (lf 711647915559436422)) (lf 35737416622125) (lf 1008921229187940496) (lf 3162371)) (node (lf 819742003734659206) (lf 12685058197) (lf 1810525) (lf 3350935)) (node (lf 1288046537603203086) (lf 35738221912093) (lf 15638225095) (lf 3162487))) (node (node (node (lf 2885787659) (lf 11678277678) (lf 2885787659) (lf 2885787659)) (lf 3154485291) (lf 6107537483) (lf 68727329415253)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 7852433491) (lf 3457297)) (node (lf 50029859659787) (lf 101167352135830) (lf 139103322218715) (lf 3359055)) (node (lf 123705863954589) (lf 139101174472877) (lf 13282196222757233557544) (lf 9663873040))) (node (node (node (lf 9887797121270329483274) (lf 16241680498) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234859) (lf 13758980237) (lf 8121032793)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320616) (lf 9003002018649834406036) (lf 3473695)) (node (lf 120407194820755) (lf 105565532897460) (lf 9298167940976811344028) (lf 3408225)) (node (lf 811043) (lf 1441187618913452080) (lf 110016824881924623227781164) (lf 10469212184)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 11745435815) (lf 1876181) (lf 1085498367919587536)) (node (node (lf 3154255887) (lf 123157516910646) (lf 3154255887) (lf 3154255887)) (lf 1360112928808026126) (lf 6510223377) (lf 139105067180253)) (node (lf 17044108140551) (lf 4094107701) (lf 1558296054712647754) (lf 3277107)) (node (lf 121506840682651) (lf 1126002723126591642) (lf 1859683) (lf 3539307))) (node (node (node (lf 11208351879) (lf 102265185058846) (lf 11208351879) (lf 11208351879)) (lf 89464347826477860678582280) (lf 14027399367) (lf 134706483585203)) (node (node (lf 783713206178758790) (lf 138550948364346) (lf 783713206178758790) (lf 783713206178758790)) (lf 26941189333009) (lf 14698586323) (lf 3260675)) (node (lf 10330573028832560988168) (lf 3825655859) (lf 53332555816989) (lf 3473729)) (node (lf 1288046537603203086) (lf 106115557187765) (lf 16040878247) (lf 3342711))) (node (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (lf 3959775243) (lf 14631403723) (lf 139104664576213)) (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 5973385237) (lf 3277079)) (node (lf 85231410240267290920763402) (lf 1515577) (lf 139103053766861) (lf 3539279)) (node (lf 106113677893777) (lf 7084401006900703232156) (lf 1080992018976014504) (lf 95667175669776))) (node (node (node (lf 95118293049483) (lf 100067235512366) (lf 95118293049483) (lf 95118293049483)) (lf 7315234829) (lf 15906611405) (lf 66527500640313)) (node (node (lf 12013723795) (lf 16242221170) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 14161600663) (lf 3195173)) (node (lf 120409073868947) (lf 1531963) (lf 1843297) (lf 3514795)) (node (lf 1859747) (lf 869298094524989600) (lf 139104127393965) (lf 11677319192)))) (node (node (node (node (lf 89070240874630) (lf 119857237147676) (lf 89070240874630) (lf 89070240874630)) (lf 12282355879) (lf 1468213065706651654) (lf 1085498367650955440)) (node (node (lf 3154370575) (lf 133053121708086) (lf 3154370575) (lf 3154370575)) (lf 131403384971407) (lf 132506252353741) (lf 1139548161054703836)) (node (lf 10256632912558071889926) (lf 93091568025198314593337364) (lf 121510733439179) (lf 3359031)) (node (lf 121508719730829) (lf 35738222026781) (lf 860261) (lf 3285391))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 14564335817) (lf 133605898215603)) (node (node (lf 10035389090457605750796) (lf 15369502784) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 62125695688721) (lf 16309248211) (lf 3416479)) (node (lf 32437673631771) (lf 3691405335) (lf 68725718605853) (lf 3178821)) (node (lf 87421577519247) (lf 103916399665309) (lf 130857454813350) (lf 3219847))) (node (node (node (lf 10403045515) (lf 14631067738) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 6241755211) (lf 1135041811574325428)) (node (node (lf 5570207763) (lf 133055537627226) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 14832804051) (lf 3244315)) (node (lf 102815008792731) (lf 35737953542169) (lf 123709890928797) (lf 3342675)) (node (lf 864779649745649808) (lf 9298023808193998979228) (lf 199018853187658) (lf 9664225296))) (node (node (node (lf 112710479126669) (lf 119858445107246) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 183623811153990) (lf 16980598971)) (node (node (lf 14161436819) (lf 16913309820) (lf 14161436819) (lf 14161436819)) (lf 133603213615283) (lf 14497136790) (lf 3162407)) (node (lf 8043618172539944263826) (lf 1414163272302936090) (lf 193520556802128) (lf 3228003)) (node (lf 1417379) (lf 106115221553312) (lf 1974511) (lf 548888)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 1646665) (lf 7852679219)) (node (node (lf 96216999387271) (lf 12482797626) (lf 96216999387271) (lf 96216999387271)) (lf 1071953480082866318) (lf 123709085524113) (lf 9335178535360133824700)) (node (lf 100615985488007) (lf 16443154611) (lf 990912328639266970) (lf 3473723)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 1908965) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 133051511095326) (lf 110512261177481) (lf 110512261177481)) (lf 12416524425) (lf 14564270217) (lf 1099011914909499570)) (node (node (lf 114910844559503) (lf 138551351017536) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446953) (lf 1089990970819895442) (lf 3383707)) (node (lf 50031738724379) (lf 101717107957911) (lf 53332555702301) (lf 3342661)) (node (lf 87971601760398) (lf 139100906021021) (lf 1908841) (lf 3473789))) (node (node (node (lf 13624369291) (lf 1876131) (lf 13624369291) (lf 13624369291)) (lf 837764100167843978) (lf 7315496973) (lf 205616728391734)) (node (node (lf 3422773267) (lf 15369764960) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 16443449557) (lf 3522845)) (node (lf 102814874558603) (lf 66524816023577) (lf 139103053717661) (lf 3490139)) (node (lf 1008911880453062800) (lf 1441187618913452080) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 918828891648401546) (lf 131953073193006) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 1712209) (lf 1135045111048782010)) (node (node (lf 46731190542357) (lf 16241328242) (lf 46731190542357) (lf 46731190542357)) (lf 133603213598867) (lf 53332287332377) (lf 3375401)) (node (lf 1286173) (lf 138001394393267) (lf 123709890961569) (lf 3178857)) (node (lf 1876137) (lf 811075) (lf 62129722695761) (lf 1875992))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 1876169) (lf 1657386792259289136)) (node (node (lf 1140973575) (lf 105565330604086) (lf 1140973575) (lf 1140973575)) (lf 1360113478899417126) (lf 7583965257) (lf 1711436585662906428)) (node (lf 116560313417877) (lf 3825639475) (lf 15101272265) (lf 3506479)) (node (lf 10478164998020038606868) (lf 1126003273486450858) (lf 123709823844512) (lf 3391851))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 5973352521) (lf 138005152948403)) (node (node (lf 783705509597364358) (lf 131953878499386) (lf 783705509597364358) (lf 783705509597364358)) (lf 26941189365777) (lf 1080978823225868432) (lf 3187075)) (node (lf 13745439023113) (lf 16443220149) (lf 53332555817045) (lf 3375425)) (node (lf 157232243359766) (lf 68723839311917) (lf 15638225063) (lf 3252619))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 3959791659) (lf 745547) (lf 68727597867093)) (node (node (lf 7674638256168252850316) (lf 16241279043) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 5704933397) (lf 3490065)) (node (lf 50031738740763) (lf 828762948696850582) (lf 123709890977949) (lf 3408207)) (node (lf 106113677910161) (lf 139101174472861) (lf 16175145161) (lf 85771570872336))) (node (node (node (lf 86321394720907) (lf 983075) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 14832771277) (lf 8121032761)) (node (node (lf 12013707411) (lf 16107044965) (lf 12013707411) (lf 12013707411)) (lf 8855234388183685070992) (lf 14564352199) (lf 3490079)) (node (lf 102815008776331) (lf 101717040857256) (lf 9298167940976811278492) (lf 3440993)) (node (lf 1368227) (lf 106115557171377) (lf 139104396091597) (lf 10603446296)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 125358554317000) (lf 1085498367919587504)) (node (node (lf 2080497675) (lf 12214640694) (lf 2080497675) (lf 2080497675)) (lf 97318524510351) (lf 7583965201) (lf 139105067180221)) (node (lf 30238650343447) (lf 3825639445) (lf 1558296054712647706) (lf 3309875)) (node (lf 121508719730843) (lf 1548349) (lf 13060808269526108487714) (lf 3244397))) (node (node (node (lf 13355835527) (lf 105563719991326) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 14564270279) (lf 138005018599635)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 16309199059) (lf 3293443)) (node (lf 10330573028832560971784) (lf 3825655847) (lf 68725718605909) (lf 3506497)) (node (lf 88521357615255) (lf 106115557187757) (lf 15235342503) (lf 3424633))) (node (node (node (lf 10403029131) (lf 12886237248) (lf 10403029131) (lf 10403029131)) (lf 90067113590792198824411146) (lf 13691871370) (lf 139104664576181)) (node (node (lf 1543675923) (lf 14630559834) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 6241820693) (lf 3375385)) (node (lf 85232590957988797898440714) (lf 35737953558553) (lf 121510733389981) (lf 3162451)) (node (lf 123705863938193) (lf 9298023808194401697948) (lf 7315677227) (lf 100065222246416))) (node (node (node (lf 112710479093899) (lf 102266258800686) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 14832738445) (lf 13872496542763149099064)) (node (node (lf 14161207443) (lf 983141) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 14497235142) (lf 3260709)) (node (lf 120409073868939) (lf 33539064422427) (lf 53332555800657) (lf 3539297)) (node (lf 434217) (lf 106115490054320) (lf 1135039063399366860) (lf 12214255640)))) (node (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 11745419399) (lf 1646791) (lf 1085497268139327664)) (node (node (lf 87420906365067) (lf 12214796342) (lf 87420906365067) (lf 87420906365067)) (lf 792729753094504590) (lf 123709085556881) (lf 1139548161054703804)) (node (lf 100615985488019) (lf 12416622771) (lf 121510733439131) (lf 3211577)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 893029) (lf 3375473))) (node (node (node (lf 13745036271623) (lf 10604027934) (lf 13745036271623) (lf 13745036271623)) (lf 12416589993) (lf 15638077641) (lf 1126034063570518226)) (node (node (lf 10035389090457605750792) (lf 131954281152576) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35737416605713) (lf 14698569875) (lf 3482023)) (node (lf 50029859676187) (lf 3691307031) (lf 68725987057749) (lf 3195205)) (node (lf 720663361889681550) (lf 139100906021045) (lf 127558517047462) (lf 3375485))) (node (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 7315529805) (lf 991347)) (node (node (lf 1812127763) (lf 14630715482) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 16443416787) (lf 3277083)) (node (lf 120407194837147) (lf 66524816023605) (lf 139103322218701) (lf 3359067)) (node (lf 1008894837821505680) (lf 1581121) (lf 199018853187626) (lf 119856431841296))) (node (node (node (lf 112711552868493) (lf 123156980039726) (lf 112711552868493) (lf 112711552868493)) (lf 12685025453) (lf 183623811153934) (lf 16846315739)) (node (node (lf 7748434236364146507923) (lf 133057014022256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619585683) (lf 14094483606) (lf 3211559)) (node (lf 8043618172539944263818) (lf 1414162721943142426) (lf 193520556769360) (lf 3260771)) (node (lf 1482915) (lf 581699) (lf 16175194287) (lf 14630469656)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 5436416071) (lf 64329148424243)) (node (node (lf 96217938927759) (lf 119859250413626) (lf 96217938927759) (lf 96217938927759)) (lf 1071953480082833550) (lf 132505178546321) (lf 1139544861982818492)) (node (lf 10671546503) (lf 12685090997) (lf 1126020867820241050) (lf 3506491)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 1941733) (lf 3506545))) (node (node (node (lf 109962438189190) (lf 10604183582) (lf 109962438189190) (lf 109962438189190)) (lf 15637881001) (lf 8560262142083443769480) (lf 1126033512673722546)) (node (node (lf 97317584773257) (lf 14630469699) (lf 97317584773257) (lf 97317584773257)) (lf 62125695639569) (lf 1744981) (lf 3178761)) (node (lf 32437673615379) (lf 101717107859607) (lf 68725987057693) (lf 3211591)) (node (lf 87421510402190) (lf 106115557138589) (lf 66528037642313) (lf 3506557))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 14027432139) (lf 8121131113)) (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 14564368533) (lf 3359007)) (node (lf 120407060603019) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3539291)) (node (lf 319523) (lf 175926223011896) (lf 8389533805) (lf 133050571571216))) (node (node (node (lf 918828892453732493) (lf 133052584837166) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 6510223437) (lf 2072701)) (node (node (lf 99516339626131) (lf 138554706460786) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 66526963769417) (lf 3326251)) (node (lf 33537051025421) (lf 138001394393259) (lf 123709890896033) (lf 3211625)) (node (lf 1482925) (lf 696393) (lf 62129722499121) (lf 16107044888))))) (node (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (lf 10846928731713944436742) (lf 1745101) (lf 132507057856689)) (node (node (lf 25840603766799) (lf 12214362166) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417102) (lf 5436416017) (lf 1711436585126035516)) (node (lf 1237015) (lf 4094074931) (lf 123159866671304) (lf 3522863)) (node (lf 10478164998020038606860) (lf 1126003273486450842) (lf 123709823778976) (lf 3457387))) (node (node (node (lf 13355786375) (lf 95668115193886) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 7047094345) (lf 134706483716307)) (node (node (lf 783713206245908618) (lf 133053390143546) (lf 783713206245908618) (lf 783713206245908618)) (lf 62125695688749) (lf 1728595) (lf 3195139)) (node (lf 48929945346057) (lf 9002857885867424759956) (lf 53332555817037) (lf 3408193)) (node (lf 157232243359758) (lf 68723839311901) (lf 15637995687) (lf 3277175))) (node (node (node (lf 2885902347) (lf 12215148598) (lf 2885902347) (lf 2885902347)) (lf 3959808043) (lf 614411) (lf 68727597867061)) (node (node (lf 7674638256168252850312) (lf 983107) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 6241853525) (lf 3522833)) (node (lf 50031738707987) (lf 101167352037526) (lf 139103053766869) (lf 3457359)) (node (lf 123705863954577) (lf 139100905971869) (lf 16175145129) (lf 86871082516496))) (node (node (node (lf 95117487743115) (lf 1335416) (lf 95117487743115) (lf 95117487743115)) (lf 3288702989) (lf 15906513101) (lf 8120901689)) (node (node (lf 14161191059) (lf 16108003440) (lf 14161191059) (lf 14161191059)) (lf 8855301943827363070096) (lf 14564352151) (lf 3522847)) (node (lf 120407194820747) (lf 105565532897448) (lf 9298154428528259072156) (lf 3473761)) (node (lf 1400995) (lf 106115557171361) (lf 139104396091565) (lf 286744)))) (node (node (node (node (lf 1335435) (lf 105563585773596) (lf 1335435) (lf 1335435)) (lf 12282306727) (lf 1630279) (lf 8892402629997261095088)) (node (node (lf 2080497671) (lf 15369420854) (lf 2080497671) (lf 2080497671)) (lf 97318524477583) (lf 62128917192777) (lf 139104664527037)) (node (lf 30238650327059) (lf 7852204085) (lf 1558296054712582170) (lf 3326259)) (node (lf 103914654638229) (lf 35738222026805) (lf 133056209641634) (lf 3260781))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 15638012103) (lf 138005018599603)) (node (node (lf 44531361898509) (lf 119859653066816) (lf 44531361898509) (lf 44531361898509)) (lf 35737416622097) (lf 14295916691) (lf 3326211)) (node (lf 1269787) (lf 3825655831) (lf 51133398294557) (lf 3522881)) (node (lf 88521357615247) (lf 106115557187741) (lf 16040648871) (lf 3449251))) (node (node (node (lf 11476770955) (lf 1335363) (lf 11476770955) (lf 11476770955)) (lf 102816082665643) (lf 14631395466) (lf 1135041812513980596)) (node (node (lf 1812111379) (lf 15369715802) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 7852433429) (lf 3424537)) (node (lf 87421711769747) (lf 66524816023607) (lf 139103053766813) (lf 3277139)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 7315480619) (lf 102264245534736))) (node (node (node (lf 112711552835723) (lf 105564793733166) (lf 112711552835723) (lf 112711552835723)) (lf 12684992683) (lf 15906480269) (lf 16980599027)) (node (node (lf 12013756563) (lf 1876088) (lf 12013756563) (lf 12013756563)) (lf 100617462112403) (lf 14497235094) (lf 3309861)) (node (lf 6862900449933387776138) (lf 1414163272303001642) (lf 1585320401323098192) (lf 3162467)) (node (lf 10773348927599370633250) (lf 106115490054304) (lf 1080994217999302828) (lf 12482723864)))) (node (node (node (node (lf 1006706695) (lf 10469810204) (lf 1006706695) (lf 1006706695)) (lf 12282290311) (lf 13490512007) (lf 1990771)) (node (node (lf 96216999387275) (lf 138550679928886) (lf 96216999387275) (lf 96216999387275)) (lf 1071953480082866342) (lf 132505178579089) (lf 1139548161054572732)) (node (lf 10671546515) (lf 12685058227) (lf 138003407855819) (lf 3359035)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 958565) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 15369224222) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 14027399305) (lf 1126034063570518194)) (node (node (lf 97317584773263) (lf 133053792796736) (lf 97317584773263) (lf 97317584773263)) (lf 62126769446957) (lf 16309182611) (lf 3514795)) (node (lf 50029725442067) (lf 11437233557518980268054) (lf 53332555767837) (lf 3260741)) (node (lf 87971601793174) (lf 103916399599773) (lf 130857454583974) (lf 3391869))) (node (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (lf 837765199746654370) (lf 5436448781) (lf 991287)) (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 14295916693) (lf 3391773)) (node (lf 102814874558611) (lf 35737953443865) (lf 123709890863261) (lf 3391835)) (node (lf 1008911880453079196) (lf 35738222010417) (lf 199018852991018) (lf 123154966773776))) (node (node (node (lf 112711552966797) (lf 11677769774) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 183623811121166) (lf 16846315707)) (node (node (lf 1220629) (lf 16107110512) (lf 1220629) (lf 1220629)) (lf 133603213631667) (lf 1777753) (lf 3309863)) (node (lf 8043618171440365453450) (lf 103916399648939) (lf 1585320401323098192) (lf 3309923)) (node (lf 1417385) (lf 614467) (lf 1958063) (lf 15033171992)))) (node (node (node (node (lf 2617434119) (lf 10469965852) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 5973286983) (lf 7718330419)) (node (node (lf 96217938911371) (lf 123157785346106) (lf 96217938911371) (lf 96217938911371)) (lf 1071952929991475342) (lf 132506252353681) (lf 2056431)) (node (lf 12282224791) (lf 12416622741) (lf 1126020867820175514) (lf 3522875)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 2007269) (lf 3539313))) (node (node (node (lf 1138699) (lf 138549069316126) (lf 1138699) (lf 1138699)) (lf 8560118009301034123400) (lf 1663051) (lf 2007157)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 5973385299) (lf 3244301)) (node (lf 50029859659795) (lf 100617327796375) (lf 123709890978005) (lf 3293511)) (node (lf 88521357631633) (lf 139101174472885) (lf 66528037642281) (lf 3539325))) (node (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 14832738507) (lf 8121131097)) (node (node (lf 5570453523) (lf 133055940280416) (lf 5570453523) (lf 5570453523)) (lf 132504104607889) (lf 16443482325) (lf 3408159)) (node (lf 120409073885339) (lf 106115288719541) (lf 9298167940976811344076) (lf 3318163)) (node (lf 352291) (lf 175926223011888) (lf 7584194637) (lf 9664659472))) (node (node (node (lf 1171471) (lf 11677925422) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 7583965261) (lf 68726792364093)) (node (node (lf 98966516703378) (lf 16912449656) (lf 98966516703378) (lf 98966516703378)) (lf 8929043885775664726162) (lf 53332287234073) (lf 3359023)) (node (lf 51129237069837) (lf 102816351084699) (lf 123709622460577) (lf 3309929)) (node (lf 1876141) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 16241279000))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d2480c4b309d9 0x21ba481c7d70566 0x1f42482c2b3057e 0x241e48287cb0562) (w 0x1032484c48908e5 0x103c276490b8866 0x243e3e086dc921b 0x244e0d289118e4a)) (q (w 0xf7a48ac7c10e49 0x14043fe49179222 0x69248cc8f711ba 0x20f4454891b828a) (w 0x1ae4397491d91aa 0xf8435b872c8e5f 0x1ebc3d6491f8dca 0x227a490c7290f5b))) (q (q (w 0x10cc2834923828a 0x249e3e086fe924b 0x6a4494c90f0ec1 0x1c5e3e087169257) (w 0x245437f492d8ec2 0x24c61a58342925f 0x1462499c2330b95 0x117448549358966)) (q (w 0x24e63e08794926f 0x69c373c6b90dcd 0x1dac362493b828a 0x24f649387948d8b) (w 0x206a49fc2b107c1 0x1b8a4a0c8d10a56 0x206a4a1c7030f36 0x5140d349458726)))) (q (q (q (w 0x25261078890928f 0x20ac4a5c247050d 0x19ac302494d904e 0x1d843ca83e10aea) (w 0xbec009466b8e4a 0x71c0dd494f83d2 0x1c263d8870892a3 0x254e0f782eb0dd2)) (q (w 0xf6a4aac11f0379 0xc843294957872a 0x191c1cc868292b3 0x184c233860c92b7) (w 0x16fc300495d8d3e 0x9401e495f855a 0x10ac21984f292c3 0x1a842d784f292c7))) (q (q (w 0x259e4a181a692cb 0xbf24b4c10d0351 0x9cc34a496b862a 0x1c5c392496d84de) (w 0x25c60e481ba92df 0x22bc45885431175 0x1ad4381828892e7 0x25de0d486e312eb)) (q (w 0x16142c384d1126d 0x16ca4bcc51f0a3a 0x24440d4497b8426 0x1ee43b1497d87be) (w 0x27c009497f8f6e 0x260e43588471303 0x260643489811101 0x1cb44c2c76b0ed1))))) (q (q (q (q (w 0xf7c4c4c573130f 0x1d1e3cd87469317 0x16224c6c2db07e5 0x1dac3a4498f8932) (w 0x15ca4c8c7050e93 0x1ee439349939252 0x57400949958f6e 0x1f043aa499782b2)) (q (w 0x1c724cdc7611333 0x1ee438c499d8d6e 0x1d6a4d0c6df133f 0x265c44e499d933a) (w 0x214c00949979096 0x57c0ab815b10a7 0x26643da4997932e 0x269643480129347))) (q (q (w 0x4a426c84d0025 0x212c009485790ae 0xffc358873a9097 0x154420649a78de2) (w 0x9e41f849a98aaa 0xa5a4d5c3c30d32 0xf7a4d6c2cf0426 0x1ad438149af930e)) (q (w 0x25d64ba872a8e07 0x16742cf83cb0d29 0xa224d8c1ff0402 0x5ca37fc6bb0dfe) (w 0x4a0b9c175001a 0x216e206817590b6 0xdc2389c7c10e25 0x167c34949b385d2)))) (q (q (q (w 0x146449b89b58b3a 0x26de33885430b0e 0x1e7a36ec9390db9 0x4a4dcc6050d72) (w 0x1ae43834847908e 0xa6a4dec2891377 0x84c1a449bf84a2 0x270e2fb86a09383)) (q (w 0x1eda4e2c54b0819 0x1adc37247b78f72 0x1c543d986ea8d6f 0xb0410146e583de) (w 0x272639983fe938f 0x272e2ce859f0d29 0x21a647988690405 0x273641486571079))) (q (q (w 0x1ac60f786b10de1 0xc361ff830d0e76 0x271a378c09f0371 0x9b41c249c7858e) (w 0x18da4e7c3ad07da 0x274e2cc89d18b3e 0x1d824eac0550715 0x276614489d7924e)) (q (w 0xd224edc4b509dd 0x6f24eec1e503d2 0x27860b289df813e 0x278e45c8655116d) (w 0x279644286571171 0x222c4f3c65711c1 0x27ae33886a093d3 0x6da4f6c97507bd)))))) (q (q (q (q (q (w 0x27c608a89ef82c6 0x1d844f9c7c10e85 0x26a24fbc47713eb 0x1ee43ab49f98932) (w 0x225c4fc889093f7 0x1d1c37149f9911e 0xfc24ffc47713fb 0x280e1e18a0185aa)) (q (w 0x28160f281e90681 0x17a503c3170681 0x5ce22f854102e6 0x28141098a07138d) (w 0x84c2fb85b6938f 0x281e109829e940b 0x28261ca83931041 0x282e40e8393114d))) (q (q (w 0x283640483a71101 0xd72507c91f0351 0x4a372c8ed0dca 0x277400948439086) (w 0x28463a3847693bb 0x284e40a81351195 0x28562cc859f0c69 0x285e2ae83c90339)) (q (w 0x189618d86250601 0x28661d582ed0709 0x286e21984390c25 0x232a50ec6b50f31) (w 0x287e40a88e30a66 0xdca3e0c7c10f05 0x288e1ce8a21848e 0xd8e1b381f906c5)))) (q (q (q (w 0xd9e0fb81fd06c9 0xf82512c2af07c1 0x15405f4a2792ea 0x117c2264a29809e) (w 0xf72515c51d0a42 0xc741e84a2d932a 0x28c62ce85f0945f 0x28ce18a831d070d)) (q (w 0xdc251ac1c1036d 0x28e61ee8a3792de 0x1ba451dc7b10d45 0x92451ec1ef000a) (w 0xa8430842438486 0x2906123828a947f 0x290e143892f07bd 0x1a8e35286a30009))) (q (q (w 0x1e5a352c7830bad 0x1aec35247838f6e 0x2916136825a8d4b 0x1c64523c7b90e01) (w 0xd341a788009493 0x29364b783dc9497 0x21fa527c96f06e5 0x1472528c8a9048e)) (q (w 0x1ae438f4a5382d2 0x1c7e2ed86868d73 0x1ed252ac39d1025 0x14f43404a578e2e) (w 0x1d0e49c874294b3 0x1ad63cc86b50e55 0x1fda3ccc60307c2 0x151c4e24939869a))))) (q (q (q (q (w 0x6da4e2c5190a8f 0x136c3284a5b81da 0x297e0b5851c94bb 0x1c6c530c79b0f0d) (w 0x1a64192869294c7 0x299e116829a94cb 0xdca534c2470bad 0x29ae2eb8a6394c6)) (q (w 0x17ba536c7b90f09 0x1c641b946098c12 0x1a62359c6b3071a 0x24f414347198bb6) (w 0x1e165238784927b 0x1d32523c4df0d31 0x29be399874d8f62 0x322538c1c9036d))) (q (q (w 0xabc3ed4a738876 0xa0c1588a7590f6 0x29d64838a7494ef 0xd0a53cc5dd0d0d) (w 0xd4445c4a7b85d2 0x19d4259852094fb 0x2a062ee860294ff 0x203a541c5410819)) (q (w 0xcc27a4a85873a 0x13642064a87805e 0x11944b184ef1513 0x2a3626d840c9517) (w 0x2a3e26d843b0819 0x2a4628185050819 0x161a549c2750795 0x176c51f4a958386)))) (q (q (q (w 0x2a5e0fb8368947f 0x2a0a54cc4d30819 0x1c0c1434a9b8a7e 0x26e43834a9d8e36) (w 0x1fa63f480128e0f 0x26e61f9831d07e1 0x2a7e0fc81fd05ca 0x1aee35d87b50d0d)) (q (w 0xffc0028a3b0e65 0x3e401b80350e67 0xd6094812b01f6 0x25ac17e831707dd) (w 0x1a441928652806f 0x13bc269858481f3 0x7c60f8801281f7 0xfc41f7823506c9))) (q (q (w 0x28ee24c840c92d7 0xd22550c0950371 0x11942c24aa385ee 0xbdc1c54aa58b12) (w 0xe22554c69f154f 0x2ab634f8aab875a 0xfba4d3c9a703dd 0x1612557c3f304ea)) (q (w 0x1a4a558c5870866 0x71c0dc4ab389b6 0x26bc2b84ab5812a 0x158c2038564956f) (w 0x159624885748ac7 0x13ba55cc76b0f39 0x137c31a4abb8966 0x2afe258851d157b))))))) (q (q (q (q (q (q (w 0x2b0627a842d09dd 0x2b0e232846d0185 0x15c2562c2cd0535 0x2b260d28ac79252) (w 0x2b2e28c812f0a46 0x2b36259867514fe 0x2b3e290845f0a39 0x2b46077837902dd)) (q (w 0x2b4e33b82f70c79 0x1b7a56ac2ef0685 0x26840d34ad78f72 0x161a56cc39506e2) (w 0x16da56dc1d1092a 0xdca56ec4350856 0x16c2264adf9342 0xf72570c51d0a32))) (q (q (w 0x18ac3284ae3874e 0x7342524ae58636 0x101c20185810b0a 0x17c623585f095cf) (w 0x1aee28586bb0ea9 0x2ba627584e909c5 0x15ba575c2db0c19 0x1224576c47513ea)) (q (w 0x2bc62ee85d295df 0x10c601384310079 0x2b5c3ab4af38476 0x514287891b0eaf) (w 0x28ee2498a3a95af 0x2bd622281350a1d 0x184c30582790be1 0x1e1c3cd875895ef)))) (q (q (q (w 0x2be62ec850b0f0f 0x17a42064afb888a 0x2bfe494857495fb 0x4cc0d24b01834e) (w 0x2c1633b86a09607 0xf2583c66f0d25 0x8e06480c50046 0xa7a584c5290a1d)) (q (w 0x266c2b84a6794ce 0x1da2586c50d1617 0xaec30047699572 0x2c3e17b86369573) (w 0x6e255cc5bf1571 0x27d42394b1182aa 0x27f40d44b138aea 0x2bfc0d24b1588ea))) (q (q (w 0x2c5e24485fe95ff 0x2c6610785c70b65 0x15c258dc4830ae9 0xf141f74b1d8a02) (w 0x2c861dd8808963f 0xffa591c5010fd5 0x2654343473b8e76 0x2c9e1ca83dd164b)) (q (w 0x692594c5331011 0x1cbc5714b2b9252 0x2022597c76d165b 0xc42774b31873a) (w 0x2cbc2b84b3389da 0x2cd61ce8370965f 0xe341ce838510d9 0x2ce649481a6966f))))) (q (q (q (q (w 0x2cee0198031068d 0x209a59ec4890c05 0x15ca59fc8090386 0x119c2c04b419336) (w 0xd6c3f54b4388d6 0x2d1e11a8346968b 0x16ca5a4c3610681 0x19743404b4b841e)) (q (w 0x17fc3c18680969b 0x16c449985b8969f 0x2d4633086829267 0x15ca5a9c0350f95) (w 0x5141ba4b558ec2 0x724506886e96af 0x16042c4855716b3 0x16140e18b5896b7))) (q (q (w 0x1f2a5accb5b08ca 0x12342c38b5b839a 0x2244134b5d88f6 0x2d860a2850e96bf) (w 0x13ba5b1c50709d9 0x1ce41ff4b658a0e 0x2d9e2c586348e73 0x18d431e831b0ca5)) (q (w 0x2dae0e48aa496d3 0x15ca5b6c35b07b9 0x2dc623a8b6f93ea 0x21b25b9c48b0112) (w 0x2c860a281351642 0xffa5bac5071665 0x27dc2ba4a6f94de 0x1d6e3b5875a96ef)))) (q (q (q (w 0x1d525bcc16d0a41 0x2d144374755922a 0x2dee2a88b06922b 0x148c29486931101) (w 0x2dfe11e83ec96fb 0x1a125c0c9a9160d 0x14c0dd4b8394ae 0x7443e54b85836e)) (q (w 0x2240d34b8790de 0x2e2e20784769713 0x69a5c6c34d07c1 0x25825c7c08913fe) (w 0x7a418042318462 0x8660f282188603 0x163a328c59f0ca1 0x7a417f458f83d6))) (q (q (w 0x95e0f3825685ff 0x96212dc1e704b5 0x167c327425983ce 0xbf60f482fc8c9f) (w 0x194a4acc59f12b1 0x16742f746538b3e 0x172e2cd85ca8bdf 0x18922f6c59d0bd9)) (q (w 0xf5453a462583d2 0x29d62cf8a8e92c3 0x291252ec59f14b9 0x167c5724a4583ce) (w 0x3e626f80f8951f 0x104a2e0c5930b81 0x164c2e1441387ea 0x19262cb86488b87)))))) (q (q (q (q (q (w 0x178a175c1e105d5 0xfe425445e38b2a 0x9360ef824c8953 0x1632103c1dd040d) (w 0x1dc50b458d83c6 0x18262ce8608942f 0x2afa01bc1e9006d 0x7844a94abf8cea)) (q (w 0x271e1f289c692a7 0x2b9a372c8650dc9 0x155c0b94ae58aa6 0x90e0ef824282e7) (w 0x12356c6ad0009 0x1a9c00246af8d5e 0x1aa635480048d4f 0x7ba002c6ab0009))) (q (q (w 0x1bac0f746ab8dd2 0x1bae37681ee8dd3 0x8aa0f7c6ef03dd 0x1c44189422b8df6) (w 0x1bb639a83fe8627 0x196a1ffc73707fd 0x1ea432d46ef8f4e 0x1c463d5865a8df7)) (q (w 0x1b5a32dc7a30cb5 0x1ebc36746d78f72 0x1b0e3cd86c28d9f 0x1b1a36cc76b0db1) (w 0x1cc436846c78e62 0x1b6e39886da8da3 0x1bca398c7b10edd 0x1ec432d46f38f62)))) (q (q (q (w 0x1cd63d987708cb7 0x1ba2353c7b30d4d 0x1ecc37646e98f66 0x1cde3d287728ddb) (w 0x1dd2354c7a50d51 0x1e4c3c7476b8f26 0x163c980048edf 0xffa375c7930dd5)) (q (w 0x1d7c39f43ff8f26 0x1d463af87508e7f 0x1ce2356c75f0d59 0x1c8c37c47398ebe) (w 0x1bf639186fc8df3 0x1aba387c7230e1d 0x79400946af8e46 0x7d60fa801283cb))) (q (q (w 0x4a0f5c1eb0025 0x7a400941e783ce 0x7ce0f9801283d3 0x4a391c84f0025) (w 0x218c009475f904a 0x1dce42f80128ee3 0x4a3bac8070025 0x1f24009478f90ce)) (q (w 0x2e00582028027 0x80a007c00f0405 0xfec2c640118022 0x16642c742038b22) (w 0x163e26a8a8e8b1b 0x182207cc59f01f1 0x11b40b9460988ce 0x3cc20c81e882e7))))) (q (q (q (q (w 0x1e6e4fd87448f27 0x21aa3d1c13b1669 0x19bc35047a5823e 0x3c00581e88f4f) (w 0x1eae1c983dc8f53 0x18423d7c5cf0d0d 0x2cc434247b188d6 0x9623d9c5230aae)) (q (w 0x9bc12c47b980b2 0x3c43e4c38b070e 0xdb42eb4807801a 0xf7c35a8602904b) (w 0x217e1028346909f 0x18f2431c4d31579 0x69a433c63709aa 0x2af623c8a8f93fa))) (q (q (w 0x2b9e03f812f0371 0x17cc3504b318a1e 0x1a825c8c87b166b 0x218c5c9c4ed0b52) (w 0x2e4a5cac4d909a6 0x2e4e43c840d0a06 0x182c30982791461 0x21b448d8826972f)) (q (w 0x195c43582f7023e 0x41c239874b0dce 0x111427684ef081e 0x11ec43f8ae110e6) (w 0x219c5ca84db0b02 0x21e42068b930c6a 0x2e563ab85109727 0x2e6634b827d0bdd)))) (q (q (q (w 0x12b45c94b7b96f6 0x1ac25c9c879081a 0x2bc3e54b9b874a 0x2b5c0c38827038e) (w 0x11cc23c847b0b12 0x13b4277840f020e 0x1d743ac86db0e8e 0x20241ce813b0a1e)) (q (w 0x148c26c855309a6 0x143a057c44510da 0x14cc09d86871346 0xcf41f94b9d873a) (w 0x16ec15081bb0b6e 0x17fc301840f00fe 0x1d243cb847308ea 0x209a3cbc78914da))) (q (q (w 0x1b9c48d86570f4a 0x103c08384730e96 0x21fc25684ed09de 0xfc23d2c58108f6) (w 0x140c3d24b9f8782 0x21e42068445015e 0x19dc436866f1102 0x2be5c9867510e6)) (q (w 0x2d9a3d2c53315e9 0x2d9e28885d3094e 0x1eec2468a1d0c05 0x71c34387cb120e) (w 0x2a9433e8b6b16b2 0x2a940e18b2916b3 0x103c2c589329653 0x27cc3e084730ba6)))))))) (q (q (q (q (q (q (q (w 0x125448386030f2a 0xe9c5c34b9388f6 0x1ed40d386870112 0x2bd43ae89990dce) (w 0x17745ac8827026a 0x155c4048523154a 0x73c4824b599722 0x1e543d286031012)) (q (w 0x11d43a289f313f6 0x177459488270112 0x125424987cb10f6 0x2a945ac858108f6) (w 0x12343cc4905888a 0x1fac3e5890706b6 0x2ba3ccc86f039a 0xbdc59b4905920a))) (q (q (w 0x2ca6343824110d6 0xd4455a86d116a5 0x2bc443588430f16 0xa4083811f022e) (w 0x2da40dc81b70b16 0x143c253812f0272 0x21c443b88790a16 0x19f422884071082)) (q (w 0x162c31e413990fe 0x384191810286a3 0x3860db81970336 0x2cde10186af0ef1) (w 0x2bc4047808d0212 0x1b9c53081a7034a 0x4d457a875d0eb2 0x21aa5a9c4450a66)))) (q (q (q (w 0x195c09782411552 0x1b9c53681a70bae 0x22423a874b0e8a 0x12540e6858696b3) (w 0x24ec3a54b878aae 0x2245ac847510da 0x155c5ae8b870f96 0x21fc3f58b531012)) (q (w 0x177430b884110e2 0x24ee350844510f6 0x213a5a9c05504b1 0x1f2c48383a7091a) (w 0x2d660e481c710de 0x1ed42eb86571651 0x4e43ac899914c2 0x21b45ac887f0fd6))) (q (q (w 0x177427b8533173a 0x24ec413844510f6 0x144209cc0af120a 0x1fc25384750f36) (w 0x106408e81bb09ea 0x4bc0a8814f1086 0x70c2c3846901c2 0x4e4404855716ba)) (q (w 0x2bc203893b104e 0xf7a09cc44510f6 0x2cd409c49058542 0x4400588428273) (w 0x129c31c493b801e 0xe142f587b89653 0x2d662aa8699070e 0x224547ca8f08e9))))) (q (q (q (q (w 0x13ca5d0cb2116bb 0x195c207886b023e 0xf7c39289f308e6 0x209c5b5886f120e) (w 0x2dae1c687cb1742 0x2945d1c00902ed 0x47c0dd81b7170a 0xec41e28ba1104e)) (q (w 0x6ea5d2c7cb0a12 0x47c23a8ba780fe 0x2e84392882713e6 0x2e94437890707be) (w 0x2dac2bf865710d6 0x1a6443d838d088a 0x125423384930f96 0x220443f855508f6))) (q (q (w 0x2a3a5b5c0af0272 0x2e445d0c089091a 0x1f2c40481351723 0x72456d81cf104e) (w 0x2e962aa8587088a 0x42426085bd0e65 0x1444336808d0032 0x1eb40d381a50a1e)) (q (w 0x1c94394890f1332 0x18fc1c68b2107ba 0x21dc43c8b810d32 0x1554228884110e2) (w 0xd6c05781391102 0x26643e08b669643 0xe3434783dd0e4a 0xbdc5ac4b678bb6)))) (q (q (q (w 0xba4253835096b3 0x1f041b885110ba6 0xf7439287171332 0x21ac5ac886d0726) (w 0x202409a8b670cae 0x111459085db0f32 0x21bc1ad858709ee 0x16043f5887f174a)) (q (w 0x2204057855516d6 0x14421a8c87b0272 0x6f42538b21825e 0x11d4207807f09ea) (w 0x21ac08f848d08e6 0x1c944f989990cae 0x71c3e5890707c2 0x111443d8351104e))) (q (q (w 0x2e94437835b0b0e 0x15545b587eb10fe 0xd4609c8881015e 0x16ec1ee89210cd9) (w 0x1a64305863f071a 0xd442f985e51702 0x1fac5d2886f06b6 0x21fc5b5858109ee)) (q (w 0x4e4440855510f2 0x8141154139815e 0x35c092834912a6 0x1fac01a8185020e) (w 0x1f2c32b866110d6 0xb7c12582e90c8e 0xdc43d985bb0542 0x1ed457b861106e6)))))) (q (q (q (q (q (w 0x21ec36886db0d72 0x17842ee875d1332 0x21e42228b9d0a1e 0x185c420887110ee) (w 0x148c43f869f08a2 0xe7409d846508d6 0x19dc43685571012 0x2a9427b866f1102)) (q (w 0x255a01ac139015e 0x18443d982a10cc2 0x266443d872f0f6a 0x2e7428785dd0eba) (w 0x11ac291887f088a 0x155c404813b08ca 0x8ae3738b88824b 0x111428783518eba))) (q (q (w 0x74441387cb0f67 0x49443780350392 0x148c2ab88090276 0x19bc440869f015e) (w 0xd609c867710da 0x162c052802d1265 0x6ec0708af102a2 0x4962ee8797023e)) (q (w 0x49441381451741 0x202432b81cf10d6 0x17742228b93173a 0x11a424987cb10f6) (w 0x101c43c847b092a 0x19bc440869f015e 0x21fc09c867710da 0xfa453d4125806a)))) (q (q (q (w 0x1ae4435861106e2 0x1d74083810d10f6 0x143c56b85db0bba 0x514299839d173a) (w 0x7240e788271012 0x1404181a68f2f 0x70c3a787cb104e 0x37c40484a9170e)) (q (w 0x1444125852d0a66 0x21c41b983710a1e 0x4ec59f452d9082 0x1c5c4cc852d028a) (w 0xd6c1ee8725121e 0x1fac3cb886f072a 0xd40928587088a 0x1a7c057861710fe))) (q (q (w 0x19dc436866f1102 0x4541a140358272 0xba4498412585f2 0x14b62ee8b9c8273) (w 0x1a623cbca6d0ba5 0x117449a49218762 0xd443985410cea 0x10fc5c84931815e)) (q (w 0x12cc5678519025e 0x2b6c0e487cb104e 0x29ee2a085870cea 0x1e643c58b2d1011) (w 0x2cb643785dd15e2 0x13d408c81211085 0x21ec2f9860b0b46 0x162c32b886b165a))))) (q (q (q (q (w 0x21fc43c888116d2 0x103c2fd8472965b 0x41c2c584f50ba6 0x209c56881a50c7a) (w 0x106442145fb825e 0x2cfe0d6816309ea 0x17ec43d85f30c15 0x1eb433685bb167e)) (q (w 0x1ca448789f30f82 0xe340c483dd0e4a 0x2cb45c086990c7e 0xd6c21f844908c2) (w 0x12cc3f58acf0a32 0x160427b8a7b10de 0x19d420388790b0e 0x2bc01a88730a82))) (q (q (w 0x13d201ac93110fe 0x106427a40af896e 0xa841c683f08bf7 0x29ee20784729263) (w 0x1432596c72f07b9 0x195443f4b3f9346 0xd45b3c87d16b3 0x1e5e3cb874496d7)) (q (w 0x2e062ee84450d75 0x18425c8c7570a19 0xa843438b938bb6 0x4ec59f8684974b) (w 0x1d1c23c4b3f873a 0x1efc39783e29753 0x1e8c30e850c87c7 0x24441ee461d8d0a)))) (q (q (q (w 0xf825d6c1a51757 0x41c2794baf968a 0x2ece01581e49763 0x210a5dac0990375) (w 0x2ede2778b3301d2 0x1474074805b1085 0x2ee62778b330a32 0x2cfa5a2cb4507b9)) (q (w 0x9d41724b3f8a66 0xfc25ddc3f307de 0x17fa5dec2d5075a 0x2e0c3d14bbf8bba) (w 0x186629986210c32 0x147a310cb990d25 0x2f0621f8b99825e 0x18725e1c4a709dd))) (q (q (w 0x181230ec5330276 0x16ca5e2c3e10d6a 0x14cc2864bc7867a 0xd841724bc9826a) (w 0x21bc4838bae9797 0xc943284baf839e 0x2ebe0e68bae979b 0x40a5e7c2a107e1)) (q (w 0x13d2071c19b01c6 0x2f3434c4bd1805a 0xff42544bcd8d26 0x1abc3a087530826) (w 0x143c00e804501ba 0x13b25e9c9090a16 0x142c5eac40f094e 0x2f66482860c97af))))))) (q (q (q (q (q (q (w 0x2f6e2e982630bc5 0x1cb45eec9850ae9 0x21e449d4bd997b2 0x182c23d8bd89277) (w 0xf24437893b0b8e 0x1a64326838d078a 0x148c2f985e516fa 0x2cb25ecc52b1012)) (q (w 0x21bc3f5878b06b6 0xe341e2858b0ba6 0x2df434b86350bb6 0x2f64206864b095a) (w 0x21e4291852b1012 0x26645eb847297bf 0x29bc2544be193e6 0x2f8e222850a94df))) (q (q (w 0x24245f2c01d0825 0x16ca5f3c48908ea 0x23c3994be9840a 0x2fb64c2856e97d7) (w 0x2fbe00e86af0e81 0x2fc62ad855d0819 0x141a5f9c72f0e95 0x80c3cb4bf5880e)) (q (w 0x1ce439e877717ce 0x136455947978dda 0x2f5c4844ab3979a 0x13b407684ba97af) (w 0x17142d84be789e6 0x21fa5fbc4150be6 0xb7c1f84bf99646 0x184421a860c97f7)))) (q (q (q (w 0x106410b85b897fb 0x11d45f2847297ff 0x11145e98aee97cb 0x15bc3b089f31332) (w 0x2d6442088710912 0xb7c3094bd397f2 0x1a042f288809803 0x21e425e84c3081a)) (q (w 0x37459b4c038bb6 0x142c2e98045003a 0x1f0423984750a1e 0x15bc3b089f31332) (w 0x26142b84b37888a 0x300c603c7bd180b 0x143c28580dd14de 0x2c2e585887110ee))) (q (q (w 0x10042e287a7172d 0x11ec241847d1616 0x210443885db166e 0x21ec22285f317f2) (w 0x2c2e5ac887d17a6 0x1cf425483fd17c9 0x37400286a70e9e 0x143c2858045003a)) (q (w 0x27cc4cc847308ea 0x19b259bc56f0ec2 0x18442dd82df122a 0x1eb42f9887f0c16) (w 0x29bc26185710eca 0x21dc287850b01ba 0xf82601c44510e2 0x300a604c86f122a))))) (q (q (q (q (w 0x1f2c2b887611332 0x11ec241847d0916 0x21ec2228b0b166e 0x21044388bf917a6) (w 0x12b431a484196b2 0x162c5fb8bde9617 0x19bc2ed84450ba6 0x16da59bc5291102)) (q (w 0x2c2a5e9c415041e 0x3022585c66f0c96 0x171430982a105be 0x122c3e58bdf0be6) (w 0x14a4440866f08f6 0x2cdc3c5872f088a 0x2d6443e884117f2 0x1e244c2857510fe))) (q (q (w 0x21fc4208bf9166e 0x2f4a59bcb5910fa 0x192c49d840d0b8e 0x1a645be83c9078e) (w 0x21e45ec85f3166e 0x19bc29588090a46 0x21f442085291102 0x195c4358bf916b2)) (q (w 0x193431b4b3790fe 0x17fc5ee879c96fb 0x11143cb85bd0f3b 0x2d6443888770bb6) (w 0x2fe442085250a4e 0x2cdc43d848910fe 0x1db43978b448b7b 0xe341e2857510de)))) (q (q (q (w 0x2204291887f0d32 0x16f429588090a52 0x2fe459b887b0912 0x210429488810cde) (w 0x11322decb5910fa 0xef4007479788c2 0x72c16f83f29083 0x2cde09085fa90ef)) (q (w 0x136c5a2c42d0a0d 0x2d6608c863909ea 0x2edc59b884301de 0x12cc28c851d00b6) (w 0x1954435887d0cea 0x148c2b5887f0cae 0x2ee25dbc5bd10e6 0x1e025dcc6750966))) (q (q (w 0x10542764bd38d62 0x2f7e603868497b3 0x15c25fcc6751669 0x1db2601c3dd130e) (w 0x21f2596c395165a 0x17fa603c65517f2 0x28743db85dd169a 0x12242b787670ec6)) (q (w 0x21fc5db8c0710f6 0x2d8a5a6c5bd10e6 0x1004203843f14f6 0x2a9a53dcae10a32) (w 0x2b34097886d00ba 0x209c42181a51606 0x13d4083811f0232 0x151c2a784151012)))))) (q (q (q (q (q (w 0x1d8437389f314f6 0x21ec244856f0eda 0x2cdc5a6888117f2 0x21ac43e86750966) (w 0x21fc43c86570caa 0x2edc2de88730ad6 0xd222dec87f1646 0x10fc23a4843842e)) (q (w 0x16e421785b290db 0x41c37381a490f3 0x2a9e5548b0494f7 0xe1a554c3b10711) (w 0xe4c55b4acd82be 0x2d3619286529647 0xbfa5dbc41909e5 0x301e1c58389062e))) (q (q (w 0x6925fac40117e9 0x56c1c44c099326 0x303607783429817 0x201a607ca3b0b0d) (w 0x28345b6480781e6 0x2a02506c86f0fd6 0xd423d849b120e 0x28365d78a0c9823)) (q (w 0x2ebe60785030b09 0x303e2c0849916d5 0x304e201842b17cd 0x3056201841517cd) (w 0x241c48a872f07c1 0x21bc608849b0f3e 0x2245ad4915806a 0x209c5e481a91012)))) (q (q (q (w 0x13cc2538107023e 0x195c435841509da 0x2834392890f1332 0x21cc43d89150b06) (w 0x220443f8bb9181e 0x21d45b380350a0a 0x24542c445838b7a 0x220443f898f10f6)) (q (w 0x21d45b380350a0a 0x12cc5ec49158b7a 0x17cc2e28b96941b 0x2d9c01a8b5b8802) (w 0x21d42c189150afa 0x17743cc4b978b7a 0x2e5c43d8a0d0ace 0x100c2828583122a))) (q (q (w 0x21fc5b380350802 0x160e2de88751102 0x1d1c08f8b5f08e9 0x142c32b875910d6) (w 0x129c2598873088a 0x10ac4b187cb09da 0x1624291847b0936 0xd4282887f0b0a)) (q (w 0x1e662de887516ce 0x129c36f89fb1791 0x10ac09a84ed1712 0x14145dc858110e6) (w 0x28342b3487b806a 0x202441387cb10f6 0x1e640e781c903a2 0xd420084030a0a))))) (q (q (q (q (w 0x21d4440858316ce 0xbdc1a045838b7a 0x24562228ba090f7 0xd42828bb916cd) (w 0x28362de887516ce 0x2c525afc9fd08e9 0x209c58ac089088a 0x126c083811f0f96)) (q (w 0x10542c084f308f6 0xd443f865710d6 0x21cc2de887516ce 0x21d401a8505141a) (w 0x6923e5cb670b7a 0x47c41381351722 0x13b427984a7020e 0x21fc32b886b082a))) (q (q (w 0x15ec2918b67006a 0x21cc2ac88090f32 0x16f443a87cb0a86 0x1ac43d045838b06) (w 0x1e662a4840c8b7b 0x4745db47cb8a9a 0x209e20b84f29013 0x21d623a87430c05)) (q (w 0x15cc4bfc97f0d0d 0x862506c53d073a 0x2d9e2d985b10066 0xd241a383150601) (w 0x2e5e08d82171723 0x6f4279807f1715 0x303e0908bb69773 0x242a5f5c08d17d5)))) (q (q (q (w 0x6a2485c4d908ca 0xf7205ac0b5024e 0x56428e4127872a 0x305e1ca83de9823) (w 0xbc117833d0431 0x16c260cc4f30b6a 0xbd41a44c1b8b76 0x1a6260fc119183b)) (q (w 0x267428643c98792 0x2f5e4cc8bd69843 0x1842611c395156d 0x28b43424c2588f6) (w 0x309e25c863c945b 0x2f5a614c27d0d2d 0x4340d24bd793e6 0x11ac23085189857))) (q (q (w 0x30be13b819e985b 0x2efa618c2f7070d 0x179c34a4c338912 0x30de1d683ec986b) (w 0x2d6a61cc74b08ed 0x1cc43554c3b9476 0x30fe0038122987b 0xe1a30ec39d0c39)) (q (w 0x1da43014c4181d6 0x31163e5851e9887 0x1a6a623c1450355 0x129c27a469b8b1e) (w 0x312e20185609893 0xade15b82bb0d61 0x254a15dc12f034d 0x72c1f74c4d860a))))))))) (q (q (q (q (q (q (q (q (w 0x314622f8a88989f 0x1922629c6e71235 0x46427745bd8b7a 0x5ac2904c55896e) (w 0x12dc2774c578972 0x316e18b82fc98b3 0xe2a62ec1c107e1 0xa45db4c5f85f6)) (q (w 0x318e12585d898c3 0x304633a84b91821 0x24ca632c4d10975 0x2f32633c5b10872) (w 0x28f2634c4070bca 0x101c2f74c6b8496 0x31be3b4860498db 0xe1a638c4910aca))) (q (q (w 0x4540db4c73929e 0x31de548858898eb 0x1a824cec99d06e5 0x19cc3504c798cea) (w 0x31f6174834098f7 0x1e2263fc10d15ad 0x9e434a4c818e92 0x321615083ec9907)) (q (w 0x310e2488c430ac9 0x1ea637cc6f0ae9 0x1344283407b88c6 0x322609d850c990f) (w 0x322e01780ed03c9 0x6f2646c2150539 0x14a46114c8f823a 0xf7433086849847)))) (q (q (q (w 0x115c265830c9923 0x61c0c2822304ce 0xc360a7884684cf 0x2252265c53d165d) (w 0x27dc2b74b2f86b6 0x325621c85069927 0x79a64bc39307bd 0x262460b4c9980b2)) (q (w 0xe9c44b49898a52 0x32761ce86869937 0x2a02186c1510619 0x17043364c9f8d6a) (w 0x14041ad8c028b83 0x328e49782869943 0x329609e81410d5d 0xd54653c3a107b9))) (q (q (w 0xf7418786849953 0xaa4355430f8742 0x293c60b4cab8546 0x50c3564cad872a) (w 0x154c2064caf827e 0x19dc59a4cb18aae 0x115622a85e29967 0xf7265ac52b1645)) (q (w 0x7ba65bc38f06a6 0x202a65cc2a30552 0x326e2ab85551936 0x2c3265dc15f0711) (w 0x162c60d4cbd8a56 0x136c26886349837 0x330604d829c997f 0x2622661c2d10535))))) (q (q (q (q (w 0xb1414d4cc5855e 0x33262d1860a998f 0xa7a541c4d91505 0x297a522c29d148a) (w 0xb4414e4a5f8cf2 0x33360e181b89997 0x142a667c5230ae1 0x334e2b88cd19336)) (q (w 0x11d266ac2f30709 0xb4c5cf49f593ea 0x336617d838699af 0xfba0ccc1570331) (w 0x3f40cc4cdb877a 0x211c4a78c2681fb 0x19a633486808333 0x309e0dd802d09e5))) (q (q (w 0x15c266ec2750c21 0xacc1434cdf8ec2 0x338e09d8a2299c3 0x1942672c135034d) (w 0x19c44e24ce789aa 0x288c52b8a78938b 0x151c28e4a57873a 0x19d431e4ce98ce2)) (q (w 0x13b464584f299d7 0x3ac01481e89917 0x298e53185d899db 0xa1a5bcc67916f1) (w 0x91c49e4cef9376 0x293c1ef493d9502 0x33ce18b83d299e3 0x31942794cf584ea)))) (q (q (q (w 0x33e607581e899ef 0x18f431a831b05f9 0xa7c02c8a4499f7 0x27be08b89ee99fb) (w 0x18f267fc4b30c79 0x340625986350636 0x18f2681c2611479 0x34162598d0105fa)) (q (w 0x327e15f8c9f182d 0xd1a683c44d0a35 0x79414f4d098426 0x45c4294d0b83ce) (w 0x24e44454d0d823a 0x2926524836e9273 0x6da3c2c7850bad 0x10e42db4d0f822e))) (q (q (w 0x344e08b87e89a23 0x103268ac1670371 0x19d46824d17882a 0x346667b84f49a0b) (w 0x15de54087690aed 0x1a5c34a846b0ac1 0x347615987ce9a37 0xa125c6c2b11719)) (q (w 0xb5461b4d1f925e 0x10e421784f29a43 0x1aa435f80629a47 0x1afe1ce881a80c7) (w 0x3496139827f00bd 0x349e015802d0b71 0x13ca694c6790711 0xe345214d2b882a)))))) (q (q (q (q (q (w 0x34be07984ee9a5b 0x34c625784d909dd 0x147a699c2af182d 0x34d633881550a9e) (w 0x1a5469bc2790bdd 0x81463e4d3987da 0x26ec35c828506de 0xd0408d8cf898fb)) (q (w 0x12c46744d3b868e 0x17ac34c4d3d881a 0x3506140800e9a7f 0x350e35386f5040d) (w 0x1f1a6a2c1510371 0x18126a3c08b0126 0x12243ce4d49891a 0x12244fa85748f3b))) (q (q (w 0x352e1588a0e93eb 0x206a6a6c153036d 0x353e45288390266 0x20b26a8c48908e9) (w 0x19cc4904d538126 0x3c00587709243 0xb040054d5591d6 0x9bc12d4d57858e)) (q (w 0x2c4254d59852e 0xa6a6adc8a3001e 0x1e6c23a4d5d8bee 0xa5a6b0c50f1abf) (w 0x3c00581e703ca 0xa5c0298bb29ac7 0x446ad4bb38536 0x358e0088d629ab7)))) (q (q (q (w 0x359628a84d30975 0x20dc005800f0ebd 0x2a043a184749acf 0x12346b5c4451ad3) (w 0x20dc0088d669adb 0x14cc1f18a789acf 0x4442643e3874e 0x35be459800b001e)) (q (w 0x35c62fa82c51765 0x35ce31b886712b1 0xa5a6bac0a11099 0x119c5184d778bea) (w 0x35d2518c60d0c26 0x2840f34d75813e 0x35dc2fa829d04a2 0x5944264d79858a))) (q (q (w 0x11145b84d7b82c2 0xc741c24d7d8916 0x8d411782969aff 0x360e20785b89b03) (w 0x17ba523ca470ca1 0x1a5412c846b0bea 0x25b634f896d0d2e 0x9cc2f785f504b1)) (q (w 0x1a7c20384df0d32 0x3bc1a44d8592da 0x362633c851e9b0f 0xc546bf4d8b8a46) (w 0x8d411782949aff 0x291e523864e852b 0x3636294852b1041 0x1f8a6c7c4b302ed))))) (q (q (q (q (w 0x1fd26c8c81f0a02 0x184a6c9c8d50a02 0x146c33d4d959476 0x27cc23a4d97889a) (w 0x1ac43bc82029b33 0x367622284729b37 0x343a6cfc44508e9 0x11a40cf4da1829e)) (q (w 0x343a6d1c5570b0e 0xcc67b4d0f82c2 0x2840de4da5950e 0x12d45154da7823a) (w 0x103c5d487589b53 0x47c4ee4ba98a16 0x36b610883489b57 0x2a426d7c48b0ae9))) (q (q (w 0x2644ee4db188c2 0x2cda6d9c11f012a 0x5a44ee802d19ee 0x5a46944db582ca) (w 0x36de01681bc9a53 0x2940de4db989e6 0x36da6deccf91b77 0x12ec5b24db7823a)) (q (w 0x33625b2c401080e 0x14f446b4cd98cee 0x1a5a6c6cd8d1026 0x13642b04dbf89b2) (w 0x6e402a83889b83 0x19dc68c4dc382ca 0x161455285669a33 0x6e467683869b8b)))) (q (q (q (w 0x1edc38f4ced9b86 0x371e1d583ee8e3f 0x36026e4c46b0bdd 0x2ca26e5c69f06fa) (w 0x296c5154b298c7e 0x100c2b34a5b801a 0x363450f4dcd8802 0x36366e48696943f)) (q (w 0x14046214dc98d2a 0x13bc59981229887 0x32366938c8c9b9f 0x374624a849b0819) (w 0x374e014802f0539 0x375616582c51acd 0x128a6ebc5010fc9 0x1641c34dd9880e))) (q (q (w 0x377624485729bb7 0x377e14e805504b5 0x8d411781f71b02 0x32ee1dd8cba9bc3) (w 0x30ea6f1c3b107d9 0x4ec6104c3b8806 0x37962f986109843 0x184a6f3c05b02dd)) (q (w 0x28ec2c04de98be6 0x37b6222850e9bd7 0x37126f7c49d0819 0x14726f8c58509be) (w 0x1a5a6f9c15f0cf2 0x10e42e543c7878e 0x7b41754df5847a 0x1ab437b870d040e))))))) (q (q (q (q (q (q (w 0xdbc1b9801b01b6 0x249c38b8285050e 0x7b612383db0e4a 0x1c5c143804506e5) (w 0xf6c0f68725124e 0x91c2ea41ed848e 0x1c3629488308bab 0xf3a6fbc4b70c79)) (q (w 0x322a1e6c3cd03fa 0x172a1e7c0070066 0xd841f94df9886a 0x4546c38c749bf7) (w 0x18ac07983009b0f 0x59c0f24dfd8636 0x17dc5034dff82c6 0x380608c875e940f))) (q (q (w 0xa5a701c00f03c9 0x3ac1804e0580aa 0x1a72703c3470682 0x101c2a88e098bde) (w 0xf041de8d669c17 0x3816702829c9c1b 0x383e16d82d51acd 0xd02708c49f1a8d)) (q (w 0xa72709ce0706f6 0x2772119c2390466 0x47c4aa816502c2 0x1bb400182069c2b) (w 0x170c3bd877d0de6 0x2242001c5930442 0x15144bc477d8912 0x28ec6e882e492f3)))) (q (q (q (w 0xba431f83269c2f 0x6141b8868501ee 0xe7436b899f0f6e 0x386e24485749c33) (w 0x2a0a4c5c3931315 0xf2c34c4a838a0a 0x1822039c46f00e6 0x3c46b2460984f2)) (q (w 0x1ee028807a9acb 0x33fa2f8c59d0be1 0x19d462b4cff8cea 0x317e33b8c5e98af) (w 0x1ea207ec3b301f9 0x19cc65d47a98022 0x36b60908dac9977 0x2da2609c4331825))) (q (q (w 0xfe45374b69942a 0x2e5e0048b9694df 0x66252dc16314b5 0x17d435041998cee) (w 0x2dee3378b7a9c3b 0x2a2039c07500e5 0x340203ac0a7000e 0x19cc55440a78cea)) (q (w 0x2aa633c8d188153 0xf8a30cc39d0c31 0x11b403943e3857e 0x340613985ee80e7) (w 0x356a68cc367186d 0x194c31b4d5b9146 0xa45e84e1f90ce 0x38861d38a2c97a3))))) (q (q (q (q (w 0xfb25d1c0071745 0x1f82711c35f077e 0x9cc12d4e258916 0xfb2713c2971c0a) (w 0xd7c6b14e2986be 0x11145ce4e2b86c2 0x2b5608a8ad49c5b 0x24ee1b0835f1275)) (q (w 0x38be2cd859d0c19 0xd1a718c3170685 0x1edc53c4e338052 0x38de0a78c749c6b) (w 0x45471cc2f90691 0x7ca6bacd751c77 0xbc417c8d6f04a2 0x38fe02c8bb29c7b))) (q (q (w 0x39062d988790b95 0x123441981d10f8d 0x2b540084e438912 0x4546068c7495ab) (w 0x39166ff8954981b 0x170a58fc1c1163d 0x16ac31b4bd397a6 0x392624687d69c8f)) (q (w 0xd024a8c09d12a1 0x446854e4b8426 0xb041638d57001e 0x3c008878e9aaf) (w 0x393e4778e4d8016 0x1762728c4450a21 0x19bc5be4e53888a 0x395626a84ee96fb)))) (q (q (q (w 0x28a72bc0e902e1 0x396614e8e050052 0x68c5afc44516bd 0x28643dc83868347) (w 0x248250cc3ab03fa 0x19dc1c24e5b8a86 0x397e17b8d729cbb 0x21ea3c3c7870bb1)) (q (w 0x291c61a4e61841e 0x155c5484c358bce 0x23ac32088f29cc7 0x19046aa4e6591de) (w 0x3c008878f134a 0xa02732ce650016 0x7aa03cc5ed00f2 0x1664005800f0022))) (q (q (w 0x39a617687a89ccf 0x1f72735c01103c9 0x14cc46a4e6d891a 0x19e43504e6f903e) (w 0x1c8637587209ce3 0x2cca739c4b30c69 0x42c3574e758966 0x19e40af851e9cef)) (q (w 0x29e43c18a809cf3 0x39ee2fa8cc28f07 0xe2c1c483b71cd1 0xb4c16c8e689cfb) (w 0x397617b8e5c9cff 0x3a061d781570705 0xbdc43d802f0685 0x3a160e582e49d07)))))) (q (q (q (q (q (w 0x1d7a743c6730d29 0x291c7434e8980a6 0x163c6b286969d17 0x13d42168a889d1b) (w 0x1341404a8989de 0x38066d68e009d1f 0x36363398d8d1d0d 0x19cc7458c6d0ca1)) (q (w 0x10642db4c6d9b1a 0x30b42f74e918bee 0x38ce0158e329d27 0x3a2274ac211053d) (w 0x9e47454e898052 0xacc3e34e9798da 0x3a6e08c83429d33 0xd0c1a3820f1cd1))) (q (q (w 0xeac1078d669d3b 0x2ca43424e9f875a 0x11ec23b4b298a1a 0xd8474f83409d43) (w 0x3a7e1d683ab1ace 0x20f2751c121068d 0x3a9e41d8ea58caa 0x3a7e4e68e9f05ee)) (q (w 0x3422754c64703dd 0x36047334eab823e 0x17dc12c4ead9afe 0x29fa758c2731d5f) (w 0x344a759c05900ba 0x25d41ed4d13823a 0x3c00887e89d6b 0x3ade3fd800b0ff6)))) (q (q (q (w 0x3ae6008800b03cd 0x3aee1b08e671c3d 0x2bb6045844515d9 0x251c75ec1331025) (w 0x1e144a54ebf834e 0x19cc1c24785848e 0x3b0e123836e9d83 0x2bb2535c24714d5)) (q (w 0x227c44e87cf0a56 0x11144654aed901a 0x3af60a28ebc9d8b 0x2d9a763c44515ad) (w 0xec47604ec98be6 0x2a6654c8b329d97 0x220a766c5f50b05 0x19543c74ecf848e))) (q (q (w 0x440058ed18ee2 0xb542cf8321001e 0x1a7c575860d0d3a 0xd7c7644ed38cde) (w 0x3b2276ac58d1c9a 0x19546aa4ed78b1a 0x3b5c1af8ed98022 0x14ac4294ed59daa)) (q (w 0x44005877510ae 0x2c42b4ed7801e 0x3b5276dc00f0022 0x3b762ce8235059e) (w 0x163476a822f0b65 0x23ec32c88949dab 0x195432b88929dbf 0x19543ff4edf9dbe))))) (q (q (q (q (w 0x3b8e32a88e09dc3 0x38ac76f4ee591be 0x38ae2ce869f1daa 0x3b5609d81451009) (w 0x234c773c65511a9 0x3bae09a880c9dd3 0x3b4c2f38edd1c55 0x1a343064e2b8cde)) (q (w 0x3b4e34f83e50d1b 0x251a76ec9fb15e9 0x1f7a776c2871286 0x3bb404387d91db2) (w 0x19bc3388e0f1dd2 0x356c12382df0542 0x4a76cc2d50ce6 0x2f1c0dd4013801e))) (q (q (w 0x236c76d4bc780fe 0x275e4eb82869db7 0x148c2808bc70ade 0x22c6b04bc788f6) (w 0x20643ec84450276 0x12642ac89a9119e 0x3b647278bc71db6 0x24ec6ad8eb7048e)) (q (w 0x1634338867306be 0xa8457585230cde 0xb5416782df07d2 0x1a2c305847b0c1a) (w 0x2d9c34f8ed31c56 0x1a2c575860d059e 0x163434f8ed31c56 0x1a341f6468b8cde)))) (q (q (q (w 0x237a346c68b0d3e 0xefc1f7493b8caa 0x2f1e0088d5495d7 0x11d254eca9d06e5) (w 0x22a24c8c2871322 0x38ae4538d558caa 0xa12769c0871dd9 0x91c38d870317d2)) (q (w 0xba408f834297d3 0x2fa61238be906ea 0x4ec40f86551039 0x163434f8ec917d2) (w 0x160c16d82a10cde 0x1a2c58f868d059e 0x15ac2458aec8d17 0x1a2c7154aed8f9e))) (q (q (w 0x19c477486730cde 0x91c769468b8cde 0x3b663ee883b17d3 0x19543ef8be91079) (w 0x38ac16f82a11db2 0xb3c2c1868b1dd2 0x19cc338866f0d1a 0x1a362f985b28d17)) (q (w 0x12cc5678a890a39 0x10bc21c89009ddf 0x10ac2198900885f 0x218c2d189008867) (w 0x29fc217840d18a2 0x12cc33a851d159e 0x3bce049892a9de3 0x24c23c4ef59bba)))))))) (q (q (q (q (q (q (q (w 0x3be60e283f09def 0x6da77dc4db12b1 0xac41ef4efd8052 0x3c061a683dc9dff) (w 0x25da781c2210b85 0x24c6234f058126 0xabc0438a0e9e0f 0x192438787a09e13)) (q (w 0x3502324c30905d6 0x22d2387c0550096 0x37c23d0ca77120e 0x255a344c5850d12) (w 0x8d41714907964a 0x35062ee85d4964b 0x314060823705c5 0xeb41298e5c8183))) (q (q (w 0xb8e17b8638846f 0x330a6f8c0eb09dd 0xb4c1f84cc3813a 0x2a5e0fe8a969e17) (w 0x1b32786c99d0a1d 0x148c0cd46cd921e 0x3c4604381a69e1f 0x7240dc4f13828a)) (q (w 0x3c5e29a87389e2b 0x6da5cdc3a11735 0x14d439d4ced99da 0x13f458d4f198a72) (w 0x3c5e29c8f169637 0x366a524ca490509 0x1032320c6410c8e 0x6c1034abf957e)))) (q (q (q (w 0x15d200dc285050e 0x123e24785ff0852 0x2a02334c6690add 0xf7c3958a1d0912) (w 0x132626485709b37 0x15d278dc1070349 0x12e452f4f1d89ee 0x3c8604e81b89e3f)) (q (w 0x104a12dca9704b5 0x3c963578f238e82 0x2a82793c4310185 0x197c3424aa182a2) (w 0x1ef43338c049e53 0x300a795c685145a 0x300e79586610cbe 0x3cae14b8e0504b5))) (q (q (w 0x1f041b98bc10bb1 0x7046764bc18e2e 0x1a8a796c3af02a6 0x151428f41418282) (w 0x1a1c51f83de9e5f 0x3cc61508956947f 0x3cce1ee875516c1 0x352279ac49f0c25)) (q (w 0x173c2874f37857e 0x9045624f398d0e 0x1edc4fd8b289e77 0x3cf603f829c9653) (w 0xdcc79fc9a10355 0x3d0e08886a29e83 0x33400c84250e65 0x1a1422b8041099e))))) (q (q (q (q (w 0x69c0d285710ae6 0x26143da8187030a 0x1c7438b86d90d6e 0xe74099853d06e2) (w 0x115e3ab8af48083 0x1c9478044cf9712 0x14ac64446d9921e 0x3d1626e819e8e67)) (q (w 0xdc2635c24518d5 0x1a727a3c3dd0656 0xdba7a4c5870c12 0x29aa198c2850662) (w 0x176c2ea4f4b888a 0x249c38b83309e9b 0xcac1968a488663 0xe54198872512ae))) (q (q (w 0x286c235840c8657 0x80c2ea43318c22 0x50609e81409437 0x1a12524c10f1e85) (w 0x17942064f438a52 0x301660287889e9f 0x161a7a8c2a10511 0xcc27a9c1c7093e)) (q (w 0x24c7a0433189b2 0x3d5e4d485849eab 0xa1a7acc58d0b69 0x5145944f5b9286) (w 0x11147864f5d8a52 0x3d8678b8cb89ebf 0x26ce0a289b31eb9 0x1edc7aecf3906e5)))) (q (q (q (w 0x2d827b1c7171332 0xffc3774f65888a 0x3da60858ca49ecf 0x366e1ca82b11b35) (w 0x313224bc4971bdd 0x31361b9836f01b6 0xd047028dd319f1 0x2d2a6f7c2131a12)) (q (w 0xbc45be4b4b847a 0x3db622289909ed7 0x12762e2849d0c25 0x17627b7c6650c01) (w 0xc741a04f7194da 0x19743004f73862e 0x3dde04989469eeb 0x381a534c44514d1))) (q (q (w 0x24c7764f798412 0x2a761238a9c9ef7 0x2b1e2948ac71e25 0x116c021826b00c5) (w 0xdcc34381090216 0x1ae43db8b03030e 0x1db43b186e70db6 0xa1a021c133073a)) (q (w 0x14a446a40638116 0x24ac2ba418791fe 0x116e12a8c0a84d7 0xe1c1c5826f07a5) (w 0x1aa4369814c8db7 0x6a44a1828a9817 0xea639083a89287 0x1032390c04f0339)))))) (q (q (q (q (q (w 0x12243ed4f7d88a2 0x4bc5954f7f8916 0x2b2609a8ac89657 0x20a27c0c2350539) (w 0x24c6a54f838126 0x292c59787ec9a97 0x292c53e87f0965f 0x3e1604981a894fb)) (q (w 0x3e1e16482090539 0x23ba7c4cee11001 0x3c75c4f8b8caa 0x167c2ce8e869d73) (w 0x4400781709f1b 0xd541d181ee9f1f 0xac449f83df06b2 0xb5c16e87a886b3))) (q (q (w 0xb766578cb885af 0x2f1a1d1c52b1591 0x22c5214ac991d6 0xd3c3e64bc7855e) (w 0xf7c1ee82af0fbe 0x1e5e02e8796869f 0xd0259ec2b11679 0x22c3e84f9183ca)) (q (w 0x2cf43b48ddc9f27 0x24c2228abc8ed3 0x3e5e2228b089f2b 0x3e663f085290fa9) (w 0x2342386c70d107d 0x24fa7cdc81b026a 0xaea7cecddd130e 0x115a15dc3890dce)))) (q (q (q (w 0x234404981a70a56 0x3e7e40d88391f36 0x14ac7d0c45719c9 0x14ec29b873a9f47) (w 0x3e9629185728a77 0x3e9e12082050515 0x33127d4c6e719c9 0x103c7504cc58916)) (q (w 0x3eae1078e069d43 0xf84102834b068d 0x195c40f4fad8512 0x28743004faf9016) (w 0x1c00481709f63 0x2c008801282e3 0x3ece29e881c8027 0x3ed640f83a711fd))) (q (q (w 0x3ede003800902f1 0x3e427dcc1451105 0xcbc7824f9183d2 0xcd437f4fbb865a) (w 0x1b2408946ff8e4a 0x267c3928f468d93 0x2af27a3c6df121e 0x32e27dec3f507ee)) (q (w 0x1b4c0a54fbf8606 0x142a06ec0dd0d52 0x85c0f5414b8eaa 0x162c7b887008d53) (w 0x23da369c205050a 0x443ba4f719bba 0x1a627e0c00f0016 0x443b94fc38a9e))))) (q (q (q (q (w 0x269a7e2c00f0016 0x269e4668851117a 0x2d82508c40f1421 0x8146c14fc78f36) (w 0x2d5e1238b569b07 0x2d827e4c52b101d 0x18323c3c2470f0e 0x4ec1b94fcb84fa)) (q (w 0x3f366ad8fc1048e 0x30d27e7c26d1d71 0x24c1454fd18786 0x3f5609981a69fa7) (w 0x2e827d4cfa90eb9 0x3f327ebc445026a 0x3afa7e6c38d0786 0x3f6644e88310126))) (q (q (w 0x22227edc2471151 0x3f7e46a8fdd8cae 0x3f861e183bf1c9d 0x3f8e0fe83bf1b91) (w 0x69c74cce991071 0x3f964dd86e70512 0x23fc40f8ce311a9 0x4cc5114fe79152)) (q (w 0x23fc40f883d1fd3 0x33947ec4feb9152 0x3fbe12388a49fdb 0x1f3c3f0893d0fb5) (w 0x22ac4a3883e9fe3 0x225c32b88fe9fe7 0x3924045893c9feb 0x3ea43d24ff78fae)))) (q (q (q (w 0x6a44d0836e9f53 0x7e40fe82e49ff3 0x195476c88a69ff7 0x3ff6049882a9db3) (w 0x20ac41f893d1071 0x347668e88a49fff 0x203238fc71f0c21 0x400675f8fed9fda)) (q (w 0x400e44186571151 0xacc3e781330f89 0x1ed453c50059a9e 0x40265f487dea00f) (w 0x378a805c3ad1e15 0xb541f6500d85b6 0x3442628648a01f 0x1e8c5e4861d0d0a))) (q (q (w 0x267c4fd87b7030a 0x21c67286df0dae 0x3ddc3f240d1873a 0x23da0c2c7f50fde) (w 0x192644884c58cae 0xb4c16c835f1c9d 0x214a5e4c3f107de 0x4046008800f0016)) (q (w 0xe8e46a83a3103d 0xfbc1f682df03a9 0x3f164738fc4a027 0x24c24481331601) (w 0x40563f187fd0fde 0x1db437384451fb1 0x3e7c24489f50aea 0x20ea80bc0931f3f))))))) (q (q (q (q (q (q (w 0x3ddc3ea50198caa 0x7746a1501b8f9e 0xacc30282890b7e 0x22947bb88d08b7f) (w 0x23540a288a89a87 0x40464679010a03b 0x3ddc80fc5011151 0x393a0c2cd93030a)) (q (w 0x14043e150218a02 0x15c42b9848b0fbe 0x1b9c36380b4a047 0x40961698ef8816b) (w 0x3e347348eb91d95 0x4e3ec8012a04f 0x23fa812c3c32049 0x37b2814c8030a02))) (q (q (w 0x40ae3b089991daa 0x3fb64158ffd1fd9 0x14243b6902b0dce 0x407e80f87eea057) (w 0x3892816c53d103d 0x40be2ba85710a52 0x40c647c853d1035 0x40ce3b686e71eed)) (q (w 0x40d681185292051 0x40de16982df1f89 0x40ba816d02d11fd 0x1954469502fa06a) (w 0x40e632a8ac8a06b 0xb6481dc1cb07e5 0x22a46578ea8a07b 0x251c08588491136)))) (q (q (q (w 0x32be2cb81a9034e 0x3aa6410809319c9 0x15c42b984891231 0xd844c6503f8ad6) (w 0x410604587d4931b 0x1f5482082b30511 0x54c1c4504191a2 0x381e7b98e06a087)) (q (w 0x41160d387571bd9 0x6540cd84e10205 0x66e0838ef4832b 0x2e7a823c8ef0f51) (w 0x72c5574b9f8396 0xf041de9010a093 0x351c7bf826aa097 0x313e1e28c4ea09b))) (q (q (w 0x7527d5c1f91f55 0xfb416982791f86 0x7f47e84fc387de 0x3b0450c8eb89fa3) (w 0x3e343398fd11cd2 0x3a4c34c4fd18762 0xb646fe81d50a9e 0x7dc1f783ed1b92)) (q (w 0x694494903e9d27 0x24a628c812f0a46 0x13d2827c5ab0c79 0x414e1a390518b5e) (w 0x1482827d04f0681 0x13642b449299252 0x15ac27b904d0396 0x10542d48abea0ab))))) (q (q (q (q (w 0x16c57090551202 0x33e455789290892 0x41c82782f10f52 0x12cc59b8a1520a6) (w 0x2da255fc67518f2 0x2fe455f5055997e 0x256426d8900957f 0x19d46b986390b52)) (q (w 0x32fc28350578966 0x13d427784150b52 0x12cc82b90598676 0x416e33a856b18f2) (w 0x256420384df15c1 0x416e82d8abea0bb 0x148c82fcef3207d 0x24a467c805b0a3a))) (q (q (w 0x2cdc829904f020e 0x12cc1b0867518f2 0x24f282dd05b17f2 0x21c24890618566) (w 0xfb416c81d4a0c7 0x7dc0fc83d107de 0x3fb448d8fd8a0cb 0x672833c76d0dce)) (q (w 0x41a61e083ed04ee 0xb4c061827b07d9 0x41a683481d4a0d7 0x1ea4557906b0abe) (w 0x141c4928401080a 0xd1c019802509e6 0x967db81211c66 0x21a46ad852915ad)))) (q (q (q (w 0x419c81f4fb7a022 0x350a833c56b143e 0x364a6a1d01b0566 0x243c3b08575205e) (w 0x72c6a38f7f034e 0x67e0ce819f025e 0x3ede80884451f6d 0x40bc7cc8d931b5d)) (q (w 0x2c747f3506da046 0x1b7c487899f0ec2 0x2c327f3c56b143e 0x6147f68fd9028a) (w 0x41be2b58a1f1fce 0xc947148e8507dd 0x16ac70f863703fa 0x2c32742c5f30682))) (q (q (w 0x41c629481450a02 0x40444348d5b208e 0x62c22f805ea08f 0x67c03a826d0abe) (w 0xf0403581cb07da 0x940f49047155e 0x15ac74282f10206 0x129c83784ad096e)) (q (w 0x1a842f9905b0506 0x1fc1698ac2804b 0x1b9c0c281a9209a 0x40fc200876d007a) (w 0x1ac0cf85230abe 0xd24083812103e6 0x35cc75d85ab0782 0xd7c08185f30ad6)))))) (q (q (q (q (q (w 0x356c8388e4e9587 0x235a742d01110d2 0x2e2c2da4ff39fe6 0x67c2af84010b96) (w 0x3dfc6a383c10ad6 0x411e836876113e6 0x1e4c838cd230b69 0x7fc03b806b081a)) (q (w 0xb4c0e5802280ef 0x157c2328401208e 0x3a141e08077033e 0x2b0c31983390676) (w 0x17cc012835f0206 0x12b425b86a10ad6 0x9682d84a720de 0xa843b680b51fe1))) (q (q (w 0x351c7bf906d209a 0x2abc1e081cb07da 0x41c17887a920ce 0x285482d9053209e) (w 0x1de35085f3004a 0x2d61af87a91d75 0x16a432984db09d9 0xd7c82c8d730c72)) (q (w 0x94350856b00ee 0x351c495906c804b 0xf041de8fb680ef 0x72c78282a107d6) (w 0xd04083820500ee 0x3dfc23b43eb8686 0x16b427a47939a8e 0x25dc1e08c849257)))) (q (q (q (w 0xa0c5dd8d4703aa 0x2b0e2d384f4955f 0xfac7f380932001 0x24c7f381a887d7) (w 0xcfc03b8e4110ee 0x3f2c1f64c85820e 0x67a7f8c69f05aa 0x3f620cfc3c100d6)) (q (w 0x40fc7eccfed2066 0x3fc40cf8a1f1fce 0x102c26e84d90f52 0x277420a85a70a0e) (w 0x32141a384f509de 0xbe43178631166e 0x416c2b583eb05e2 0x16e21f5c0250d3e))) (q (q (w 0x2572642c33d09d6 0x141c20684f30b4e 0x25760ff8bf705aa 0x1e4c16981cb0191) (w 0x24cc11889f3081e 0x119481f84010ec2 0x25740cf85230abe 0xd2410b81e500d6)) (q (w 0x3a1408181ff190a 0x12dc256862d20de 0x1a7c82d856b094e 0x67e1f5835f004a) (w 0x24c0d48b9f1fcd 0x24ce03b8fb705a6 0x141c5cfc4db0c75 0x13d427784150b5a))))) (q (q (q (q (w 0x41c2b5819f0692 0x416c1f5835f1266 0x351c59c906c833f 0xfc40ce81cb025e) (w 0x15c259cc3c100d6 0x2ce450f8fe71fb2 0x137426c87a905aa 0x141c2cd89dd09ee)) (q (w 0x21e42d98b3709de 0x18bc31883391c82 0x24cc083819f05f2 0x416c2b583eb06be) (w 0x1da012c0250d3e 0xd1c0839065207a 0x67e1b0856b041e 0xfae16c903b20c9))) (q (q (w 0x26ec3738d430511 0x24ce6a3906d0eda 0x9682d819f0049 0x67e455814511ad) (w 0x140448c90630fbd 0x184259cd01f2052 0xef47014d4388c2 0x3a1682481cb07de)) (q (w 0x157a7dbc2b30aed 0x1ac0ce4fd988ca 0x72c66b406b8782 0x2bcc21d84f299af) (w 0x83c5a44af3807a 0x3fb62e38a309fcf 0x21c3ea81450f9d 0x3aea81dc1a9034a)))) (q (q (q (w 0x4840f54ebb86be 0x8dc1c380e9207b 0x286470f8e67075a 0x416617b8677208f) (w 0xd0c55185ab1cbd 0x416482dc2f70cee 0x46481e5059960a 0xbdc7f39058a07b)) (q (w 0x38a2012c283004a 0x2eec17281d5077a 0x24c4a1506583fa 0x295a833c84b048e) (w 0x2b2a837c53d0266 0x23ea565cacf0892 0x14046c98d910c3a 0x1d842b8901f2052))) (q (q (w 0x243c4cf89fb0f6e 0x24c50f81a90dbe 0x41ce2b5807710ee 0x335c83ad0391c9d) (w 0x7541e08840a0ef 0xa8471783ed07e6 0x23f2420cd4712ee 0x19542b88fb39f66)) (q (w 0x267c3b08feb0a02 0x21dc7c286df121e 0x15ac08c90671082 0x8142f98025020e) (w 0x2abc8104841805e 0x15ac1419065209a 0x195424488f4955f 0x267c3b08feb0aea)))))))))) (q (q (q (q (q (q (w 0x40867c286df121e 0x419e477865511d5 0x1b7c280899f1fd5 0x3a1483ccf852042) (w 0x41c08c8aaf20ce 0x21040178205004a 0x2bf430848418682 0x3dc16a847b15d2)) (q (w 0x41c09490750aea 0x15b423b40f78c9e 0x166c2dc840f01ee 0x148c34685f317ee) (w 0x1b3c3a387612046 0x6a437086e3121e 0x942c681071a8e 0x210419e835f0696))) (q (q (w 0x2abe32a87de8adb 0x6a4043907b8fba 0x15c429180f6a0fb 0x1b8448786cf0ec2) (w 0x3faa07bc1071f0a 0x335c0d4907f9342 0x3dc2808e4d0126 0x17cc43c85b90b36)) (q (w 0x15b42c681070d1a 0xcf41af834b004a 0x15ac59c40f79082 0x2ce6083904d0adb) (w 0x40b2810d0772041 0x23bc7268ef519ae 0x15ac81085011232 0x21041af80f71672)))) (q (q (q (w 0x40c207bc107004a 0x146a420c5750912 0x13ac0ae8479087e 0x17cc2dc81e9081e) (w 0x1d84811852301d6 0x6a4371890f0e8e 0x41c8398d470242 0x942c6833f0676)) (q (w 0x39360ae851a9673 0x40863b686e720f9 0x15ac80982df1671 0xcfc7b98e290676) (w 0x2ce601280eb0602 0x2ce483281cb20f1 0xcfc1808f7307de 0x41c07b80eb0676))) (q (q (w 0x3de012856b0506 0x1f7259cc0f309e9 0x32bc7a150738916 0xa941f6838d2096) (w 0x406c14482a10556 0x1b9c3db90011fe6 0x41b43b687631376 0x1b420642a59a8e)) (q (w 0x80410b8bf703ea 0x67403d851b0956 0x69c811812f0a46 0xa2438286b7130a) (w 0xc6471490130542 0x15ac0fe831705de 0x16341a382050686 0x102c3d4407b9a8e))))) (q (q (q (q (w 0x2fdc2d385071fe2 0x3bc51584f509de 0x1ec180800d096a 0x8141a1856b054a) (w 0x942c680f7068e 0x414c2d3860c80f7 0xf44079827d09ea 0x21dc1f683170602)) (q (w 0xd0c1a3807b05be 0x2cd203dc02501ee 0x141c26c84071b2e 0x3cc27a84ef085a) (w 0x2e441a4800d01de 0x13d42d3861284fb 0x257420384ab0946 0x17cc2b5907505aa))) (q (q (w 0x2072152c58d17ee 0x195445388fd141a 0x15d43b686b91fd6 0x3004306847b0bb6) (w 0x13d427785a709ee 0x41d44ae8cd70956 0xb7c2f9858d0ad6 0x9f459a867b054a)) (q (w 0x3dc03d856b06be 0x27dc836407b804a 0x207a152cd471efe 0x219447688ff0082) (w 0x41aa020c8a9118e 0x102c20387a90942 0x13bc21884150a0e 0x3407980ab09ea)))) (q (q (q (w 0x23d218cc3430602 0x24c14444318caa 0x2614420857093ef 0x72c15089f70e0a) (w 0xd0c18b83ef07da 0x15ac141835f20ca 0x386c218902c9083 0x10c40f49f78ae2)) (q (w 0x231c43288ff205a 0x24c4fa4c019152 0x3cc34f8a2a995f 0x2e441a48e41001a) (w 0x16fc32a87dc9b2f 0x3fbc0238a5107ea 0x365c102828b0f26 0x27cc50e81a7025e))) (q (q (w 0x1d843b389bb0dce 0x15d4084810b0eda 0x15b46a38f7f209a 0x1ec141858d0652) (w 0x1022b6c02501ee 0x210417785011d0a 0x81410b83190402 0x15ac1a1834705d2)) (q (w 0x9407b807b0506 0xd240778d968b7f 0x14f402147939722 0x229c43088fd103a) (w 0x10e6008655118a 0x40fc4fb85012059 0xd7c83a8cd70086 0x1ec01280ad0b7e)))))) (w 0x87 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(13,91284746309640615218200616),(17,62871522110316105037914252),(18,5111768917316736658007214266769433),(26,1094498417932353582),(27,7121280982050149761170),(32,76169189527144577037123615),(33,343036697254685605380818804688346432135193),(49,1360113478899417105),(53,66498041301226114029617291),(57,626473225306158197038409457805),(58,95668115996815),(59,623987672086820354807208075286),(60,41875550150666088433361839619449159818),(61,343044672764644614275694449763117019947033),(83,133605831172277),(84,1139516821147566234),(87,133603951558803),(90,5111786263590519763154935995531432),(96,4868293345967603203088656224075916),(104,170161123746613011926532778396934891323409),(110,1683603422718953213516427619811334),(112,66498742218955219549765772),(113,544757697290793403921059717260),(123,343036697254685605380818831709944196358169),(124,16443482301),(125,1013428677709660310),(126,8117409665079062012051),(146,1094475876803010707),(147,1441220604597854264),(156,100615380738099),(160,117570471193471488694116358),(165,1445706064028385354),(184,981871590655615111),(185,557139818393957665187208216715),(186,125903880405126),(194,708167595791306932025685303327),(195,1135026960918650973),(202,56826155070416369027793036),(204,601707171482019217629267410998),(205,5571425670350665801759),(207,9298140900131283918875),(209,3357667726429503275022),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,18942837739919233370488918268981927970),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,23757471843),(259,1324087979945549830),(268,819750800968704134),(277,238046348001297),(280,13423141001),(281,1071984816164249742),(283,8965986917367544127627),(289,247607957051772772851671777286),(294,10994520702001000833034),(299,102266259734699),(300,95669055742090),(301,864793395453059210),(307,25942769225122153660684405521167855167062856146970),(309,3579064711049407283214),(318,623994928704257895725626867862),(330,833262149740863630),(338,623994323392500600349477355567),(347,123616834470152191827386402),(349,130875444192100008629362702),(363,8892357563211104788625),(366,136128068075627420567365118791552516448262),(369,9224471048768611377335),(373,11289920813158069854226),(382,837769598330101906),(383,1089971177462849682),(384,1089973376486105234),(390,6715331001493094449206),(391,14020966716625669070901),(393,128150416794022560659816468),(396,181107823894354349851858495637991660173285950026293382),(405,37781330205429361757511722),(408,72846562308902719162286256),(423,11806735941475494232111),(424,190767348006929),(428,8194885798074592952549515871928349),(433,12886417590),(435,12416630957),(465,65892213093633574905831446),(468,2515266397298923014271456770277404),(483,9335178535359059763357),(484,9335178530961013186717),(486,1135012671898730652),(487,14496882823),(497,37783101236981124045185041),(501,623989486767011060931932438673),(511,14794739153262386675778),(521,179225227747334),(535,133606300934345),(536,133057014079600),(537,133605361328329),(554,13429788193594314203180),(555,1292583676697370653),(557,9224218816400803995787),(583,13578388967448719925321),(587,1085492868750647441),(590,1085498365570318481),(596,1522279351851835410),(610,16107044919),(612,1585331396774953045),(613,4612122915974116999197),(615,3394610754173024813073),(662,4612194975218026373149),(669,123314123386407213708361757),(675,1139536064883155144),(689,1135030266232520860),(690,1585329197751664657),(694,2810192014439679637561704155705697303154384921),(699,37783101264017567364284464),(705,1425454),(710,1982691),(711,16443400371),(734,2434178864865468816020628893401122),(736,7627077364375599745621268613234728),(737,1621361843598065704),(741,131957033337000),(746,1630362445313171503),(753,13429788193594314162220),(758,138554573168844),(759,131957301805228),(760,138554371711148),(765,14094090375),(772,15906513073),(780,4612203982417885093917),(782,940939013525403965817992208413),(784,9335178535360402260172),(786,1130538209128112274),(800,309521584144376938896866738210),(804,16107618416),(807,138554908754100),(808,134706416484532),(809,138554908508340),(813,213863065600054),(820,7708187196958688130282974519984208),(821,124523824041332732282282032),(836,75869135098843875815719068),(837,1139548710609158337),(838,132506722255014),(845,76473782525632622575976627),(849,14351864145614343323654),(850,227056399499306),(851,14499438098204019736582),(852,1022417731935420554),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,1878104952422088730),(858,3023169),(859,3514655),(860,3547451),(861,37782916774058281973399612),(863,8855139785649448001595),(865,3481873),(866,3514641),(867,3547409),(868,14462490561363849658374),(870,2351385),(871,3449113),(872,3547417),(873,8375573951287059144746),(875,3416349),(876,1292568831210217497),(877,623997344747949569275357003930),(878,3023135),(882,36269877760486248263516184),(883,3547423),(884,14499591230488700059682),(885,14794739135668052885538),(886,14499591248083033849922),(887,219910379552822),(888,788217906391629963),(889,3186983),(892,3350823),(893,222109402808374),(894,3350827),(895,11843057419692470886414),(897,3481903),(899,1364652816480206896),(900,3186995),(902,9298140884736309698590),(903,584376614251204040031361687691),(904,224308426063926),(905,3383607),(907,3383611),(908,1139548159443697773),(911,1032514839326225955247297888316),(912,66497856824778177679360139),(913,80273610948675),(919,3547457),(920,3187043),(921,12765583798204147130397),(922,3219811),(923,3252579),(924,14942313105852063088706),(925,15052993570294320398402),(927,3318087),(929,3023183),(931,3481935),(932,3514703),(934,3187027),(936,3318099),(938,2842945),(939,2842911),(941,3514715),(943,711649014735487006),(948,4169450602750603173935),(949,3285347),(951,3285357),(952,1089951383434608754),(953,1080944184179867760),(954,702641815480746012),(958,1080963972637270070),(961,4612194975768184848432),(962,3984830018732503195662),(963,29622077191336229318549535),(967,80273610948728),(969,4908937403614950545028166825853078),(971,15906463915),(972,8412710713539419504797),(973,2842959),(974,508966138500882520),(976,8855301942176215605295),(977,11585118278274758623261),(978,1558314196654088221),(979,16980533486),(980,1026919683100868776),(981,1441187618846343197),(982,3449209),(983,14020088496555249074219),(984,8892402621749313249456),(985,414381195577737233),(987,3416445),(988,95669055742107),(992,3383659),(996,9224214307853307166858),(997,1026942225773822109),(1012,80273610948632),(1027,1126015917870137491),(1028,14496817287),(1042,13355929138811495735323),(1043,118760745910407),(1057,100617260548231),(1059,819735405792378934),(1061,837749804301860922),(1062,864771402066083904),(1063,4169450593402942357552),(1065,981864992377716826),(1067,1008886590141939808),(1069,7822338331537795268742),(1071,101167351906343),(1073,1126033512673812693),(1075,1126033512673747122),(1076,1135006073687965820),(1078,183632065593358),(1082,4169450593403546238990),(1083,1085473625417687185),(1084,130857051955366),(1085,1094477526137757862),(1152,133605361385670),(1153,8264925050529462878257),(1154,175933739245628),(1155,309517654212968340240143417392),(1156,1504264404458881094),(1157,125359158403281),(1158,14497235015),(1159,3383583),(1160,2629919),(1161,176473696845846),(1162,508956787752517649),(1163,157784281153584),(1164,131956428636249),(1165,1288079525166702614),(1166,10552519497145815859222),(1167,157784281120816),(1168,1139540462862344379),(1169,8264979067335235330075),(1170,123159866671313),(1171,3383599),(1172,619042563272486786463760113686),(1173,124808663982230),(1174,2892091),(1175,2629935),(1176,106113609998385),(1177,41875550185327804406229248819809533983),(1178,1126033512271143114),(1179,1026940026280878283),(1180,1008906378532102201),(1181,133055940337760),(1182,37783101187438229072502798),(1183,1441214007528063023),(1184,8855419025868775497821),(1185,1734183115005848895502),(1186,8855139778499468304443),(1187,1288079525166702606),(1188,1080956830509563958),(1189,1360119526280519694),(1190,91280762353413122446049294),(1191,1094477525801844870),(1192,1013406134097330321),(1193,282280554095039643588122443794),(1194,100615985512590),(1195,11806479192865622130736),(1196,138554908508345),(1197,14020088512500382261301),(1198,5091481565928078734144067186516118),(1199,13577348635934796931113),(1200,1080959577744744497),(1201,14027399318),(1202,137453450354838),(1203,166578092195854),(1204,1288059732078305294),(1205,869298094390804640),(1206,9335151511010368905354),(1207,2629947),(1208,1013416029701980302),(1209,8154325639884241059904),(1210,1445681871819423758),(1211,1771099121151404851214),(1212,75566276454642258394980506),(1213,1071984269831102639),(1214,2398346971950243561486),(1215,1589839395187032124),(1216,76168193357941247314985006),(1217,55011991514685236757053486),(1218,3514721),(1219,2892097),(1220,37782510941179012280967216),(1221,29319845686888028321480733),(1222,1085473625350676640),(1223,1085491219751575712),(1224,2951812344557387202574),(1225,157786428899408),(1226,3121473),(1227,707150362641645626),(1228,3383643),(1229,2892123),(1230,1562782060006162458),(1231,3416379),(1232,2580767),(1233,3121499),(1234,1134987379708313724),(1235,539769061058762446553242501160),(1236,1139536065151606984),(1237,9335178522163108225184),(1238,8892402606354472493226),(1239,194068164870192),(1240,9335178527110843547804),(1241,69292378575947752997978706248991203359),(1242,139105000005852),(1243,76472860111866094232944800),(1244,106115020226720),(1245,3547439),(1246,1950085030084919310),(1247,8781442908839042203787),(1248,100617260753046),(1249,2048175),(1250,9335079442422691348680),(1251,8412584596255769239727),(1252,14315123807345938333762),(1253,139105000005820),(1254,12215107614),(1255,9224241334399545000109),(1256,1126033512875180210),(1257,137455262802098),(1258,9224214307851964899467),(1259,1589797059895312398),(1260,1589797059895279630),(1261,120411019985043),(1262,824241204979908742),(1263,788217356300238987),(1264,842269348257251467),(1265,16241918016),(1266,12886392896),(1267,15033172023),(1268,15033876576),(1269,16980492507),(1270,2398346971951317434382),(1271,120407261962387),(1272,986388934446801043),(1273,3383631),(1274,508960090112999438),(1275,106394770375103578676928600),(1276,68010231755555856700014646),(1277,3416411),(1278,2744607),(1279,157785287868430),(1280,1085473625686253728),(1281,1139543209829310624),(1282,127556637876399),(1283,100617059385486),(1284,1134992872366907451),(1285,8929061886975671803965),(1286,4612172460518827057181),(1287,2398328957551734079502),(1288,233659576221710),(1289,8265123215508995563547),(1290,137455262802130),(1291,9334975834338937225364),(1292,75564985011400523086446766),(1293,13357037046313215549487),(1294,3481969),(1295,1135030266030686301),(1296,1414163272302977050),(1297,11585118260681767100442),(1298,1441187618644942865),(1299,2398328957552807952398),(1300,6494024117452704669832),(1301,1126020317459988618),(1302,4612208486566060326968),(1303,9298010295746184970396),(1304,9298244511517264707756),(1305,1126002723596443802),(1306,869282149794267286),(1307,1445688469694595098),(1308,2398346977999235465242),(1309,1085492869623087313),(1310,2028404384168011861222355525255174),(1311,7708108003859339623253832595152956),(1312,1360119526213337102),(1313,2398346971951317467150),(1314,8781487944834846146698),(1315,9224475551820227772596),(1316,117570471175457090184601610),(1317,4362543159),(1318,173177443942456),(1319,1445688469694529562),(1320,102266259308587),(1321,9224362949183414952095),(1322,8043483046404751335483),(1323,37783101241481424533692442),(1324,14020088509751603503133),(1325,1126020314104586387),(1326,134706416525492),(1327,990912328639144083),(1328,3481963),(1329,3615895137808806133786),(1330,1139548160517701813),(1331,1071952929991499918),(1332,1630362444843409455),(1333,3984830019282997207066),(1334,3416427),(1335,34458075586179676921987090),(1336,1013416029702013078),(1337,65591900464948588764602508),(1338,134704738697353),(1339,1080943079768596527),(1340,1711436585461579836),(1341,238054401105946),(1342,12885368887),(1343,133605361270938),(1344,1657393389933035568),(1345,1026944424931451097),(1346,7084252354570109820987),(1347,14094229639),(1348,1026942225169875094),(1349,1026942225169916054),(1350,1103507267595632840),(1351,360328654200455182),(1352,125359426838732),(1353,7084401006900703273116),(1354,1013430876397363357),(1355,12886417581),(1356,8412710711890152063111),(1357,1026944424931451080),(1358,2213875027614594449422),(1359,8855306449626147848336),(1360,720663362090967179),(1361,1094477526070509718),(1362,123709555318944),(1363,1094477526070542490),(1364,1130512370671730834),(1365,9224241334398806737050),(1366,8818412964777196601498),(1367,9664618512),(1368,123709823721632),(1369,9335178534260622196953),(1370,1013397337668722827),(1371,3579082729848245289008),(1372,13577348635934797078569),(1373,133605361385622),(1374,333304857412976654),(1375,343045005599003541662941004356762525360159),(1376,14094508182),(1377,128107198865558),(1378,8781519470032506200206),(1379,309514329630174494103362068497),(1380,1089970077414260850),(1381,5071144682126293923439151650430998),(1382,9224358428539813773469),(1383,1126020317460406426),(1384,6973675491067398676618),(1385,1094498968359362743),(1386,68915560944106289157628051),(1387,3394610777814538117142),(1388,37781330205426611837419534),(1389,1013430876196315281),(1390,130855911104678),(1391,1292566082363932698),(1392,1126020867820241100),(1393,1441220604597829661),(1394,1080987620124303517),(1395,87971600752655),(1396,9003002016999626956948),(1397,1139516820946329760),(1398,539798077935070602788583456815),(1399,4169401060405654667278),(1400,1630371792168960074),(1401,833258300107726982),(1402,1558296054712229917),(1403,76171219038349435975999696),(1404,3615976219646072799274),(1405,441403347124764714),(1406,8892398121998244970669),(1407,3579064711049407315990),(1408,3579064711049407315982),(1409,1288061931101593622),(1410,16309403835),(1411,1139544862452711644),(1412,12765709902292852490266),(1413,139104530219221),(1414,3579082731499056414746),(1415,9224471048769685119159),(1416,986376289995956366),(1417,436897547735875654),(1418,409871548636381201),(1419,1657386792527921249),(1420,1085498367248097449),(1421,193522167455817),(1422,1585333595798208537),(1423,1139516820946149533),(1424,1558330689328922698),(1425,29319845722916825340444701),(1426,8855301948225745174700),(1427,4612172457769041354808),(1428,8458383848191200402402953375744026),(1429,194074204430358),(1430,1589839392301080632),(1431,12214345785),(1432,104577987070891935062900751),(1433,14497235079),(1434,2048241),(1435,14094360711),(1436,108863664865427),(1437,109413756493959),(1438,13577312604388260847663),(1439,4612208486017445355549),(1440,190771777732688),(1441,130307229155533),(1442,123159866671303),(1443,824256049930616982),(1444,869295345343209638),(1445,1071980968544755881),(1446,138554908508349),(1447,37783212016548400826384464),(1448,14020088512500382269497),(1449,95669055742095),(1450,226505905635408),(1451,11584965138294637977631),(1452,619043470151350467773947330707),(1453,138554640040137),(1454,360328654200455185),(1455,157786026147854),(1456,12765561280205473407007),(1457,1008922878858035398),(1458,8929233057852479946898),(1459,8781695138456325701800),(1460,9298285046662287753426),(1461,123708481323054),(1462,1441218405574606873),(1463,184174707966032),(1464,436899746759131150),(1465,436899746356125713),(1466,1008922878858035335),(1467,436897547735842830),(1468,986403780672577675),(1469,626471413319597518921848758476),(1470,1139544311555596466),(1471,1049444828667314345),(1472,4612194975768923226172),(1473,1418702609883824188),(1474,87971601760395),(1475,123708816728209),(1476,157232243359761),(1477,183631797157902),(1478,11806425149669825175577),(1479,360326455177199633),(1480,8929061901822569136274),(1481,1085498366040080493),(1482,1292583126337929242),(1483,1089973376687267975),(1484,1126020867820175387),(1485,123617277192009961460531234),(1486,4612172457219889520669),(1487,8966135552649935339698),(1488,508947441903681553),(1489,981886983818403975),(1490,940907276419107786865001332785),(1491,87971601760271),(1492,7342218522535402225678),(1493,157784281153592),(1494,2398346976348290105366),(1495,1085492869623152800),(1496,14497136663),(1497,8781442908838840983698),(1498,720663361621205127),(1499,14496743559),(1500,12323397906179002908752),(1501,72542670448848202592682128),(1502,1085473625619144864),(1503,1657393389933232208),(1504,1022614038431003756020789370922),(1505,14496743507),(1506,4169432579004432842800),(1507,292766964282376209),(1508,7121289989797885124728),(1509,594269556353898501132059508880),(1510,9335178534260622196948),(1511,106115489857585),(1512,14094033031),(1513,297137347420929252496962289698),(1514,14496194631),(1515,124829560377610395196285002),(1516,14497235145),(1517,901329760961728951386278281259),(1518,235851754438736),(1519,4612208489316651565116),(1520,15237983432987244101706),(1521,190221686366290),(1522,1504381501306388552),(1523,1089990971088339142),(1524,3357573160184586690577),(1525,2028448957264014187361745860968463),(1526,1932097572630626384),(1527,98832305488410670100766730),(1528,1139536064882999453),(1529,2744641),(1530,15034163405),(1531,16175087817),(1532,16309428443),(1533,1085473625686147217),(1534,1085498367919333552),(1535,130857051807879),(1537,4612231007314788229180),(1538,199567870754904),(1539,75566792792319196128297106),(1540,3579082725447916797974),(1541,1825580289944514897476308764278790),(1542,828762947488833683),(1543,14497013895),(1544,1094495670428213395),(1545,133055538405577),(1546,133055538462921),(1547,1441220604597854256),(1548,8560307182477562552494),(1549,130855172120675),(1550,842273746773524627),(1551,102816619479187),(1552,11621863147636018077725),(1553,37782510941183410327478320),(1554,1085498367919128657),(1555,972865491113787527),(1556,9335178535360200933549),(1557,1288059732078313497),(1558,1126030213669077197),(1559,66497856851808571939332244),(1560,9224466514930870706330),(1561,1657393389933232225),(1562,76473782552665763668721837),(1563,869297544769175725),(1564,237499880882190),(1565,1135039612551176393),(1566,13097638680886774136866),(1567,819742003734659211),(1568,9224218816399394660499),(1569,36574175493945280184918033),(1570,75566276427611317466275994),(1571,10551947470165627813902),(1572,13288783955),(1573,8265136760399987286172),(1574,52174511276858908223245567086349860904),(1575,1139516820946133137),(1576,1026942225639629000),(1577,1950108670390165526),(1578,133605159788691),(1579,1094495119531794579),(1580,133605159518355),(1581,851282596369686674),(1582,869298093987979421),(1583,1094477525197996179),(1584,14496686215),(1585,1630356946144419851),(1586,1089990971155439762),(1587,8855509137451392901318),(1588,9335178534260957741261),(1589,2028404386283927206967234424619014),(1590,76473487395724247935910060),(1591,4169432588351825379376),(1592,4169432588351825117201),(1593,75566829690313690879967366),(1594,824246703410593939),(1595,1026944424058912928),(1596,16309403867),(1597,16980492475),(1598,1072111691360620170398830813226),(1599,27808651491856697866313753),(1600,2974031),(1601,9335178535356912246957),(1602,8781668108612425670807),(1603,123159866663112),(1604,12765561280206010277917),(1605,118760544723082),(1606,1071980967940710535),(1607,87421510336647),(1608,114859759342613425759461436),(1609,3579082729849252003854),(1610,128108138799316),(1611,1441187618846277661),(1612,94018647244934),(1613,68010231737541454230691894),(1614,14020088505352482938909),(1615,4612194969170108440593),(1616,4464548965583463874585),(1617,1445681871819456526),(1618,123615100291544634567647238),(1619,1441220604597829685),(1620,1441220608355999797),(1621,117269494144196338226946082),(1622,4611978784841981575194),(1623,4169401058205691666463),(1624,1026944424931295389),(1625,16309428411),(1626,29319808829428677921341469),(1627,1441187618846318617),(1628,122105197422654854925770786),(1629,1139531114798727325),(1630,3579078226249758515226),(1631,1126033512673779925),(1632,8781442908838572466311),(1633,8892402596457995296913),(1634,37782510941170765541007377),(1635,8892402596458196713614),(1636,8892402629996925550791),(1637,8892402596457726746766),(1638,1013397337870123150),(1639,193528878342232),(1640,1589821252104241226),(1641,3579082731499056414794),(1642,9224466514930870689962),(1643,106114483200145),(1644,1094478076094660755),(1645,869295895300276381),(1646,8892402629995650326701),(1647,226505905635416),(1648,11142342353119804006414),(1649,11585118278274758598685),(1650,1288079523287638030),(1651,134706416476340),(1652,9335079442422691332250),(1653,1094498968963530930),(1654,9224218816399797379226),(1655,1950085030084952078),(1656,2398346977998698528794),(1657,9298023808193931870364),(1658,9298023808193931911324),(1659,8929206032405955264658),(1660,98416425255046),(1661,75566829861463123251609746),(1662,8781487944834846253198),(1663,133605831172274),(1664,131957301805227),(1665,16616688737389691836617105506075492358),(1666,8966135553747634798738),(1667,8117553796213009236106),(1668,101167352111254),(1669,8781438389294415822982),(1670,981872140075745370),(1671,102815075917971),(1672,1071976021816295590),(1673,87421308977176),(1674,986376289995833483),(1675,125358554316999),(1676,869297544634957997),(1677,626473226745148367570164220060),(1678,8855274904080005603375),(1679,1445681871819456550),(1680,1085473625619234989),(1681,15638012054),(1682,8744666513181148037259),(1683,130857051480199),(1684,986391685037899935),(1685,14497161366),(1686,6973162020229423120398),(1687,118759269515411),(1688,121510330286227),(1689,11806479192865622056977),(1690,1139531115805270173),(1691,131957301805233),(1692,626473226745220417466345685176),(1693,828762947891486858),(1694,76473524235186243397812378),(1695,9335178522163913654445),(1696,13356005721448120803375),(1697,8892402614602286325936),(1698,720663362090942603),(1699,86871082655759),(1700,1657386792259026961),(1701,4169256925423617695766),(1702,842261101920100502),(1703,8855274911783164182555),(1704,1504264404458881038),(1705,864777994169081871),(1706,12483190842),(1707,71939498851661743459262606),(1708,71938059974096597565096074),(1709,837768498281513018),(1710,96768768688270),(1711,190770636734478),(1712,3394610781114079592462),(1713,71939498793112749145948328),(1714,133055739748507),(1715,810742502202261534),(1716,4612194969170712330254),(1717,4612194975218428936206),(1718,4612194975216281198606),(1719,864790096045736000),(1720,8892118868581959295122),(1721,9298285046662287532210),(1722,601696894284332867983982583872),(1723,1085464278964977830),(1724,8892118868581690892434),(1725,7084391984856363483200),(1726,436899747496861710),(1727,1126002723596443818),(1728,1071958427885191337),(1729,130857050890279),(1730,9335128978718580891786),(1731,824250002012627091),(1732,990912328102273178),(1733,986399381619163229),(1734,9335151511560124850348),(1735,73450028905343130795131018),(1736,85768417255452),(1737,119853277724761),(1738,72846562326920966499369136),(1740,227054520451086),(1741,4612194978515957276719),(1742,183624549400646),(1743,183624549400590),(1744,87971601817747),(1745,8301958174457740894356),(1746,8929206008213478195335),(1747,96217939001479),(1748,1126020313701834890),(1749,824246152782233734),(1750,100617260753031),(1751,193520556769297),(1752,1067478471113646283),(1753,824246152782291087),(1754,599219503048415525505760116879),(1755,109412078534791),(1756,972864941022429319),(1757,52594139911488624389079174),(1758,54105850610849319304118406),(1759,9335178535358858698940),(1760,8265136760400859725980),(1761,9224218816399797379211),(1762,76170628652458287555674268),(1763,869297544769216672),(1764,9335178535360401997996),(1765,9261116808148521705641),(1766,1135028616763613340),(1767,972892980448051346),(1768,1026944424327389329),(1769,1071953480082710663),(1770,8892141388779454971934),(1771,711635268088307742),(1772,1008923428546740368),(1773,9224218816401005437067),(1774,193521630584924),(1775,71937949248595609076981926),(1776,1071958978312134825),(1777,1139516821147680944),(1778,132506990543024),(1779,7490215850328657715346),(1780,132506722107568),(1781,8892357587952868196564),(1782,190221686366234),(1783,1071957878666297519),(1784,118761350127763),(1785,990912328639144093),(1786,131957033476281),(1787,1126033512673460371),(1788,131957033410728),(1789,869295345208991904),(1790,134704335896755),(1791,986380138286637190),(1792,55314924076476331686182942),(1793,68915413320611904489668742),(1794,1071953480082833547),(1795,8929075414271926919334),(1796,76473561182718136101077164),(1797,76473561182720885484126380),(1798,7121294485151041167390),(1799,8892199937224012447774),(1800,8892344068353730928655),(1801,75869024256231153060970662),(1802,842273746303697030),(1803,564568667813847565138505597096),(1804,8458230325794783856397525666996250),(1805,193521630584920),(1806,16779190447),(1807,9298285046662287491250),(1808,4612208486566060294173),(1809,1139516820879220912),(1810,1134986279256858705),(1811,8781717634463827353766),(1812,869298094457921712),(1813,16241868858),(1814,563009333156601885),(1815,132507124932784),(1816,851281496925184150),(1817,101167351849095),(1818,1878069771674288188),(1819,824246703410618515),(1820,1094475325906272403),(1821,1094475325906346131),(1822,4929100957977402469016370397888576),(1823,8781442908837834277003),(1824,1080994767620604070),(1825,7121168378860896133150),(1826,8080498154836484800646),(1827,9224471048770557460647),(1828,1008885488952279121),(1829,101167352135855),(1830,8117553796212875042955),(1831,98967590600824),(1832,190221619183642),(1833,199018182041642),(1834,134704671662230),(1835,8043492070650799120522),(1836,71937580309205586516566160),(1837,9335115474518849102011),(1838,1094478076094898346),(1839,76171551102257459598139575),(1840,1094477526137757865),(1841,1026944424931434653),(1842,9298248983227028275317),(1843,124806650757288),(1844,8412557571359201657000),(1845,68915413320611904489603206),(1846,1089950282312196177),(1847,981870489063325789),(1848,15973703867),(1849,1126034063570518235),(1850,133605361385607),(1851,1012654900665982928595003260938),(1852,990912328102273181),(1853,1085463728873414798),(1854,619038935314314707081465405594),(1855,68915893003520062491336849),(1856,7121285483450149871763),(1857,1094477526137757831),(1858,4624867290104531573915252033724550),(1859,1139544861982556347),(1860,5829869268257387700254),(1861,76473782552663014889709748),(1862,76473782552649270994296987),(1863,71333560125763489681858699),(1864,127555094233223),(1865,2821384589862428441442500711993134167478313118),(1866,8781474434036232470663),(1867,626473226671433432375011737777),(1868,8855148803289835233310),(1869,101167352135827),(1870,8412557571909225906326),(1871,869298644481982494),(1872,183632469221390),(1873,101167352037511),(1874,10604142622),(1875,16241639454),(1876,86447493964088853303517215),(1877,101167352111263),(1878,619041959104621292196482875562),(1879,131403183644810),(1880,131407545720970),(1881,133605361016971),(1882,19647258430254539801411598),(1883,98967590600728),(1884,1026919682631098536),(1885,623997346629544489140610285740),(1886,981870484633411611),(1887,10552519480646496935950),(1888,1139514072368562346),(1889,1414163272303001647),(1890,123159932829771),(1891,414381197456826390),(1892,8892375602898583011496),(1893,1139516821147631786),(1894,16175194158),(1895,837769589873303595),(1896,133050705985670),(1897,27505239328232134907518993),(1898,711654509138894875),(1899,564568365803622983227350941789),(1900,599219199894555845472920404015),(1901,1008905284121591904),(1902,1878051628255535133),(1903,1982646),(1904,16241336344),(1905,15033327712),(1906,16242180192),(1907,14630674522),(1908,16242131034),(1909,6862891406993494630427),(1910,27505239328232134907518990),(1911,9224466536923250507926),(1912,1094502817858281626),(1913,194066956673046),(1914,4169401060402902851606),(1915,1504242962169978911),(1916,869298093987979409),(1917,138554908549305),(1918,720663361889624199),(1919,1441214007528095791),(1920,1441187618913443865),(1921,1621361843598065703),(1922,216198623187427350),(1923,10551947470166701629462),(1924,2398328957001978265617),(1925,869298093786661009),(1926,27808651491857247890653210),(1927,6936696433977169379421),(1928,1288055334031802385),(1929,10551947470166701629457),(1930,1013416029702013070),(1931,122408351372412926619615298),(1932,123315045737123898500644930),(1933,157240296464410),(1934,193528609906768),(1935,1094495670428459155),(1936,788217906391629969),(1937,224305204486150),(1938,21763284487978060213207046),(1939,62871485216827956612153484),(1940,14020088512499308765244),(1941,71938170654565987691913382),(1942,1126006022265364637),(1943,9224385467181014687898),(1944,11806713413031996907576),(1945,227808473021317093269264859167),(1946,8892402627797767815313),(1947,1657386792259166225),(1948,940939006552386073971858432026),(1949,8781519470030828453931),(1950,1071953480082833423),(1951,1418650926796947470),(1952,18136064199188363872485390),(1953,14020088509750865256508),(1954,66498926925102680015872140),(1955,10588723865274370416666),(1956,76473561115164140616687776),(1957,3984906580476662505498),(1958,1630433363813163055),(1959,9335137999114659856584),(1960,1360184397399375886),(1961,1085491220019667089),(1962,18136064221712409658867734),(1963,9335079445721628868768),(1964,133056477839526),(1965,1292559484488859662),(1966,7708172398800109184398200809152538),(1967,3394610770117956812826),(1968,170157800778040553344717729201773397532706),(1969,1032566818966982759353070084122),(1970,1558296054712459295),(1971,297140067504077441804152619062),(1972,1012654901588333646378166329367),(1973,1139544311555612853),(1974,3357667735776761561102),(1975,13577348635934797013040),(1976,1585399018283606108),(1977,103916131229862),(1978,13577348638134156230704),(1979,1288079525166833695),(1980,73146875104243433854066857),(1981,3357573160184586780703),(1982,125358554284109),(1983,131951059804241),(1984,8781483441235420299406),(1985,819741997224288271),(1986,157233317142550),(1987,8781474434036165386382),(1988,1982488),(1989,1876083),(1990,139103590383803),(1991,564566551012904980684949651611),(1992,828762946549137542),(1993,864770297587687439),(1994,409866052152057882),(1995,1558314197057232922),(1996,9298140877039728304144),(1997,8855419025868774957083),(1998,4169401060404111015983),(1999,4868318102954409813369619258662926),(2000,414381195577761806),(2001,436899193714614286),(2002,193528878342224),(2003,1360181106917629966),(2004,562999983280988174),(2005,1089973376754573481),(2006,792372905794208187097280798734),(2007,12215091228),(2008,1914091971288039472),(2009,9298248970028995846237),(2010,1134992876057927741),(2011,309519165554831911848218320913),(2012,6863008500583537827867),(2013,256735418551492639),(2014,36835720118286),(2015,122108185952827929656680482),(2016,8412526040113757782044),(2017,5132068667451441749017717229592734),(2018,1080962878159519856),(2019,12359732910583863271455),(2020,7084252339178893434944),(2021,8892402627795351896237),(2022,427436694312932699690832079605617425866799),(2023,1026919682966642856),(2024,626470808782689045236732510376),(2025,1360112928808026143),(2026,1288061931101593614),(2027,508956787752542225),(2028,9298167940976811344081),(2029,102262634831915),(2030,119858982232154),(2031,14631223386),(2032,1139516821281767544),(2033,9335178535360402038965),(2034,1072128615400135867292757213198),(2035,106115154460841),(2036,11585118260681767116829),(2037,94909974836517942407921711),(2038,9298244511513506578601),(2039,1080966172666880043),(2040,9261351020068693541037),(2041,86447494243346119557873678),(2042,16912924796),(2043,554640663541551467770895794223),(2044,18136064235223208540946446),(2045,1080963428250927248),(2046,837756396002205711),(2047,5111761487559958072888569368920078),(2049,12483739706),(2050,4868238866329340970683740094455835),(2051,1855551773537435708),(2052,43525757134564345487155231),(2053,869297544030847121),(2054,9335137974922652352681),(2055,1085473625686343853),(2056,981883686357368922),(2057,72846045642424524180013212),(2058,594267439663415660751104499736),(2059,4868318102954409813369619258662943),(2060,133051511152670),(2062,981886981401468955),(2063,102261091672122),(2064,13024491266316758671382),(2065,193523710959708),(2066,1139516820207952017),(2067,626455997486016870419141066920),(2068,138546787393625),(2069,106694566481440953827287087),(2070,1134992876058189917),(2071,1585405616963985499),(2072,9298239962829606887517),(2073,1589820700200656927),(2074,133055537684570),(2075,7121253957702868148336),(2076,1089970077414260857),(2077,86446239720610822038478870),(2078,124806851911818),(2079,193530153410652),(2080,91282754799923772919242790),(2081,9224218816400468467869),(2082,414381195577737230),(2083,41875753071322959577473668837700599959),(2084,869295894763380881),(2085,8043649714780571410522),(2086,594258976739956500577852317718),(2087,75566829920009918273216690),(2088,131405733748886),(2089,1076475772011995286),(2090,9298285046662287794386),(2091,9298253519265402921138),(2092,76171292622639005550624936),(2093,9298253519263255421078),(2094,9298285047761329602745),(2095,8854874055125128962070),(2096,37783101187438229005148174),(2097,37783101263999422670561297),(2099,1982693),(2100,37222846489990919943957541051497087120),(2102,1585405621930426465),(2103,37783101263999422670561309),(2104,1017924029993238678),(2105,1089950282312065105),(2106,133052987965608),(2107,8929093425370827563153),(2109,16241524752),(2111,86749725554119195478655023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545722,get4 s2545722 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545722 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c5c88b390691 0x15b449982a5040a 0x1ec01280f70086 0x1ee12388aa8087) (w 0x1d043e5841b0825 0x4cc652851f103e 0x11dc08588d5025e 0x27cc0d48f77034e)) (q (w 0x10fc3b687610dce 0x24c2448caf0aea 0x3de43288ef118e 0x2772152c65511f9) (w 0x16fe5c8856d842e 0x3de45480f711ed 0x3eaa420c2471fa5 0x94021893386c2))) (q (q (w 0x41c2078c488087 0x26640d484790a16 0x1db43b086e713e6 0x14a422280930ae2) (w 0x40e259cc8d511fe 0xb7c61b83ed0756 0x2ba457e82809803 0x158c07f825300ce)) (q (w 0x16e41d68cd703e6 0xd7c19e864f20ea 0x46416f8e2f1802 0x41c03b8bf70242) (w 0x942c68b390be6 0x10c59a86790ad6 0x1db415089bc80ef 0x8146a3906d07da)))) (q (q (q (w 0xd0c1a38c0106f6 0x367a07fcb350cf2 0x27cc32a88d320e6 0x193e6a3906d0ec2) (w 0x20744dec0931f45 0x193c66b865511a6 0x1dc07f835f20ea 0x2cd401286791672)) (q (w 0x122413540778086 0xbb450c40ff8126 0x2866779857084d7 0x2ba67348e7f186d) (w 0x2ba41a089cf1c05 0x3bd447a4afd84d6 0x19e459c8a1f0caa 0x2ba41a08e8515fa))) (q (q (w 0x2bf62b5828320ce 0x1a7c1c38b2b13ed 0x41d472083ad19ae 0x2bf41af833d0676) (w 0x41c82681210232 0x94021858d00ee 0x2cae7a883ec95fb 0x7543b683af1376)) (q (w 0x351c7bf8bbb0aea 0x2ba2600c56b0506 0xd1c1028c0120ce 0x37d42da4ae98686) (w 0x94c4ee8419176e 0xe1c1c482f50672 0x19e43278b3884a7 0x1b9c0d3812f04a6))))) (q (q (q (q (w 0x351c7bf85750eda 0x3ba2327c3ad0b1a 0x3e6c50f8aef088a 0x69c09782530cf2) (w 0x27dc3b686e70126 0x41d41d6864f19ae 0x163457e8ae906be 0x1dc01280430ad6)) (q (w 0x193e2cd85b080ef 0x2cd2218c43111ed 0xfb40fc820f1c26 0x10c24fbc36105b6) (w 0x195447b4ae98912 0x41c07f843095fb 0x7ec0fb8e9d1673 0x10c03b89f706c2))) (q (q (w 0x40848364077804a 0x348474e8877020e 0x3662600cb350cf2 0x1f7c624c7610916) (w 0xd7c83a8cd720da 0x11147d18d911802 0x19e46c988ef0126 0x1dc0218501166a)) (q (w 0x21b428f4c01804a 0x364c4cb87470cf2 0x148c294902d0dc6 0x40a41b58ef50352) (w 0x2772436c4890126 0x302c6c9803f096a 0x69c81f853d0a52 0x1d2c4f986e70ec2)))) (q (q (q (w 0x13bc279840f08ee 0x21b408381090216 0x23dc60780930912 0xdac81488c710ca) (w 0x1dc28084f70086 0x944fb4c019802 0x48443640259802 0x7dc74e88f7020e)) (q (w 0x3004012836103f6 0x9602180770a02 0x1e9a021c3c3201d 0x14540b840778be6) (w 0x3b4c3ef45158316 0xfb462782a110db 0x22a452888d50746 0x3ba21d1c2831fc2))) (q (q (w 0xfb462782a11db2 0x3006338856b2026 0x365e007800b1cd5 0xe8c60083bf1c26) (w 0x166c33889f70086 0x2bfa1d1cb350d16 0x5142f382d5184a 0x30064548e4f11aa)) (q (w 0x24c22281451579 0x1954453865511a6 0x16e42078c01184b 0x41c1d1835f067a) (w 0x1dc4fb85f30b1a 0x1a721d1cb350ce2 0xc6c809860717e2 0xd0c3d483bf1c52)))))) (q (q (q (q (q (w 0x1a2c2e2859b0086 0x40cc2ba4c01966a 0x179c16a861108f6 0x36664548e4f11aa) (w 0x13d456484d112b9 0x103c32a85b909e6 0x36642f9858d184a 0x19c41d18c0106be)) (q (w 0x15ac59a85f313ee 0x181c34543a380ee 0x38a418d86970d3a 0xe8c0124607877e) (w 0x3f441b0900c8747 0xa0c03b83a31803 0xa8480443a3804a 0x309680983ed189e))) (q (q (w 0x1b8c20787471b39 0x41c642891b09da 0x13cc2078f94990b 0xb54308847b190a) (w 0x30941af8e4f0bce 0x19c47f08d93028a 0x13dc59a85f313ee 0x407c03b858d0ad6)) (q (w 0x32162f98c7a984b 0x941d18501184a 0x147402d8cf88747 0x41c259904f1252) (w 0x12244a04c258242 0x15d42918c251b33 0x3e1448787610ae2 0x19bc083904d189e)))) (q (q (q (w 0x11146574c258f4e 0x34e41e187a89c27 0x37f42838401080a 0x16ac27990531616) (w 0xd1c178820f0b5e 0x1e9c2b58c250686 0x10cc0614c258cde 0x16c02b8d3d14ea)) (q (w 0x13b431c82d300ce 0x40f473389291596 0x33fc25985990b52 0x24a6083866f0f4e) (w 0x1d842b88d990ae9 0x399c66b8f85121e 0x16ec60c4acba09a 0x18fc27384eb0cda))) (q (q (w 0xa0c56586970c7a 0x1b843d6834b0cde 0x243c3b085710a46 0x3b5a565c1071f0a) (w 0x26d456583c50786 0x243c3b085710a46 0xcec82689291f0a 0xd7c337856b020e)) (q (w 0x141a494cc2506c2 0x13d421685a91616 0x4bc7f249b589de 0x15d40358acb8eda) (w 0x15ac7bf81d51a8e 0x30c03f8f9e80d7 0x1ae0358c1999ae 0x26ac34c83e904fe))))) (q (q (q (q (w 0x367c82049ab8786 0x3dfc6a389bb13e6 0x15c466b876d0ec2 0x3c4d585230ac2) (w 0x141c492859f0802 0x7944b28af30c6e 0xd2410282170b56 0x40c25983610cde)) (q (w 0x26d425b835f095a 0x405a4d5c56b0f4e 0x41c269ccdc9078a 0x1a54235840d082a) (w 0x34e40ff83c30d2e 0x26ac19c86331bfa 0x24a44da84ad0966 0xe8c2b58c2501ee))) (q (q (w 0xce601287a70cde 0x3722494c3c31f85 0x2d1427a49ab9906 0x11045f24b4589de) (w 0x1b8c4e4873f0e8e 0x320e0d4865b0df6 0x320c0838965068d 0x231c47680930912)) (q (w 0x185c2b583291232 0x272269cc66f09ee 0x1a8c25684151efa 0x42408589b509e6) (w 0x7cc641803f020e 0x303c62a80930912 0x231c43288ed1c9e 0xd7c1b0891911de)))) (q (q (q (w 0x185c2b583291a72 0x13fc27d84f70f4e 0xe8c01283390a02 0xce41d18b388673) (w 0x17bc269869c9673 0x2d9425d81fd077e 0x17be0798dfd0602 0x320e0fe83bf1c11)) (q (w 0xc6407790691775 0x136464183010f52 0x102c20384db09ba 0xd0c7d584ef168a) (w 0x38a218cc347042e 0xc0433883bf1356 0xc640798dfd0bde 0xce42b582830686))) (q (q (w 0xc661d180251672 0x136e2728df50b61 0x9fc13c806b07e1 0x134c00783c30d3a) (w 0x12ec250840b09ae 0x1ae2b585bf16ca 0x135e8088e131f89 0x39c2068a17202d)) (q (w 0x7fc03584af01e2 0x136c60a8ce709ae 0x2bcc10289eb06be 0xd842c68e41042e) (w 0x15d4565819c80d7 0x30647bf81d51a8e 0x1a7413f827907e2 0x101c26e84d90942))))))) (q (q (q (q (q (q (w 0x13d45a2842d14ba 0x135c1e1806b09de 0x3904102821715e6 0xd7c2c6856b13d6) (w 0x17442ea406b86c2 0x1f0465788a70516 0x10c432a807f1376 0x15c4692876d0ec2)) (q (w 0x148c6b285130bb6 0x3c1e186970d2a 0x8144b28507080a 0x12ac5c885bf0ca2) (w 0x1e4a073c56b096a 0x163407384f50b5e 0x51445340e78d3e 0x148c7748655161a))) (q (q (w 0xd244b28a5d0d2e 0xf0c2b584a70bde 0x2d1452e8dbe895f 0x135c1e184af09de) (w 0x1ac34f80f701ce 0x15ac18c835f06c2 0x2ce401283390746 0x6a47b481a680d7)) (q (w 0x1c1422086b70e76 0xfb4150894b1322 0x23b452880930912 0x407c7f088c710ca) (w 0xa0c2b58fab1232 0x39e28084ff09f6 0x24c6c98b5f0309 0x17ac26a8ae081ef)))) (q (q (q (w 0x19c434b86990ca2 0xc6620a8bb0830b 0x61429185471dea 0x3f84477848901ee) (w 0xd7c1b08e4f1232 0x140427b856b01ce 0xce41d1802500d6 0x297472a865080d7)) (q (w 0x7944038b4481cf 0x6940838aa3042e 0x148c2b8876d0dce 0xa0c7588d851242) (w 0x16409787a70ad6 0x397433982f7070e 0x303c3c743398762 0xce427b850118aa))) (q (q (w 0x19cc17b838700b2 0x79a19cc3b11cba 0x110649083f10a2a 0xce6012833900d5) (w 0x3a340738a890d2d 0x9cc76080a90676 0x31b47458de30bd6 0x9ac1d88f8d1d2e)) (q (w 0x135614184af8ce6 0xce4012806b0746 0x11e42078b62804b 0x1ab42548091097a) (w 0x80c5fb87770ea2 0x5240a384a70b16 0x1f046f6850b0bb2 0x15c43b089f31332))))) (q (q (q (q (w 0x19d4418870d088a 0x208c417856b166a 0x9441582470c2e 0x1ae012883d2032) (w 0x257c10182a71879 0x17746a08a8112b6 0x28743db883d0caa 0x1d843b387630f82)) (q (w 0x1ac41c84890aea 0x20ac41f88351046 0x140441e406b804a 0x3fb2035c02500d6) (w 0x2532048c1f705b6 0xce61418e991a8e 0x3b0c6b3838d1d25 0x12cc82782e905e2))) (q (q (w 0x17cc337882b1252 0x14ac81543a38f4e 0x20141d184d79062 0x26ec35c8339189e) (w 0x14042b585750eda 0x17cc41c8489107a 0xe8e012806b0f4e 0x19c2c58f4d0501)) (q (w 0x4643af8cff1d66 0x12cc4da8b370676 0x335c169880509ae 0x1d844dd87c10672) (w 0x20ac2b585750eda 0x20e4244883d0a02 0x359c1e187a70be6 0xe8c1af802506c2)))) (q (q (q (w 0x9441e901900d6 0xd0c0748c9880cf 0x3a0c74f8387070a 0x19c753867705ee) (w 0x40f482d406b804a 0x19dc11b8b051cbe 0xd7c6b386551076 0x1ac033883d06c2)) (q (w 0x40f44da4339804a 0x37b44188cff0966 0x148c2b887611332 0xe1c758812f1242) (w 0x15ac17b82371cba 0x40643398c7b0762 0x3c422043a3907a 0x2b4c1c3826d04e6))) (q (q (w 0x19cc17b82371cba 0x14041d144418762 0xd7c1b0883d1ace 0x94033833900d6) (w 0xe740438a9c804b 0x22946a7881b0fb6 0x2b1c3fa406791f2 0x2cd416f86750f86)) (q (w 0x1f0c0e587e280d7 0x1ac3fe906320de 0xdca035c3ef07da 0x14a40a28571125a) (w 0xce455f87f48673 0x200c123806b071a 0x3fe219cc0250fde 0x1ac3e1838d010e)))))) (q (q (q (q (q (w 0x1fbc40183eb048e 0xba41a381070ad6 0x9419c820f0682 0xce613c82e480d7) (w 0x1ac1d1c0251f11 0x72c66d8eb680d7 0x41bc3e187e32092 0x1fbc40187fd20c6)) (q (w 0x136e0ac878e89af 0xa8436f86b307d9 0x5141238be91e26 0x21dc4de8d908a27) (w 0x1fbc3fa85130f86 0x1ac59a80250cea 0x235409980d080d7 0x23fc45487df103e))) (q (q (w 0x1ae03583a281a3 0x200c3fe90630f85 0xfac26b43a38fde 0x9403583a30ad6) (w 0x29ba035c0250fca 0x2c24286844301be 0x1b7c4cf89fb16ae 0x51478984f909fa)) (q (w 0x1fd21f5c529158e 0x335c3e183eb17f2 0x200c40087e50ff2 0xd841af8eb70fde) (w 0xfae30b802500d6 0x3adc3f28cd70745 0x1ac1f5836106be 0x944008ee1004a)))) (q (q (q (w 0x1ed4794857080d7 0x288c38e8717130a 0x1f8c099839d0a7a 0x1fbc401880100d6) (w 0x3b82035c0250fca 0x1ac012880100ee 0x198c383894a8747 0xfb415087ef184a)) (q (w 0x1f0c24887e5010e 0x20041d187fd189e 0x3e2403583c5004a 0x153c49a43eb804a) (w 0x2fa44c887f5087e 0x1ffc3378087048e 0x1f0c15984910caa 0xd844008eb719ae))) (q (q (w 0xe8c3fe83eb06be 0x1ac01287e50fde 0x1b8c508890080d7 0x24c24481a701ee) (w 0x1f8c099901509ee 0x1ff43f787e500d6 0x200477080250746 0xacc638406b804a)) (q (w 0x2c0c48d881281ef 0xfae01288008747 0x19543ff8e6120b1 0x941f5806b0506) (w 0x135e24584768887 0xfac14190591dc1 0x94035844306c2 0x83c11c85b287d7))))) (q (q (q (q (w 0x144e4b382868887 0x3ae228ac8191f81 0x39742d58b7d139e 0x19cc3d382f710f6) (w 0x2a22e8c3b11f1a 0xce413689210316 0x378c2e88c0105ca 0x17461d883ef03aa)) (q (w 0x21ec03584d507d5 0xa0c2e8822d05b6 0x1ac1f58de30ad6 0xb641358eb689ab) (w 0xa0c6f184d505a6 0xfac0358673004a 0x1746159851289ab 0x16ac291819b1545))) (q (q (w 0x17cc13987fd1242 0xec43d38e5d0882 0xd8475b88011dc2 0x941f584d506be) (w 0x9601287e500d6 0x18c43d4840b1689 0x1ae08f834305e2 0xd1c7f886311585)) (q (w 0x2cd408f806b0686 0x15ac01285f30122 0x66e08f81b680d7 0x3eca1f5c1c102aa) (w 0x2caa26ad02d0caa 0x1db418089bb062e 0xa0c0529023001a 0x6f426a831780fe)))) (q (q (q (w 0xd0c1a382051bfe 0x19ec1f58b97023e 0x1ae0358b35004a 0xfae34f862f0885) (w 0x2eec107811f068d 0x940e0828300d6 0x17be2ee8c428bd7 0x1f1440d808b20c1)) (q (w 0x1afa383cf7f0a7a 0x1afe1238c7d1502 0x1f6c2f082ab12a5 0x1a1c2cb830901b6) (w 0x1a14761837314f2 0x1afc15083ed071a 0x185c19482470e0e 0x3eda06dc6b91efe))) (q (q (w 0x1f3c40688a50a7a 0x338206dcf7f01b6 0x1f8403d88f90116 0x26ec50e87b701b6) (w 0x15d43b687670ec6 0x124440d40db9efe 0x29e446842ab8f8a 0x13bc31889648613)) (q (w 0x13dc08f8343068e 0x17ac035802501b6 0x1c1e2ee8a0c81b7 0x1f1440d82b30d7d) (w 0x22a415985ee8d7f 0x17be3f787cf114a 0xaac35f48359156 0xaac1ce8a788557)))))))) (q (q (q (q (q (q (q (w 0x1d9c3b18a1d0f6e 0x10c426a85710eda 0xa9447f42ab8bde 0xc5c72242ab8556) (w 0xd1c10289650cf6 0x364429e811f0686 0x2e5c15584f72052 0x1ac06d85eb004a)) (q (w 0x36e61087a280d7 0x34ea155c0951a29 0x2ed218bcf91042e 0x47c0dd45eb8236) (w 0x71460685ef9b66 0x36aa035c06b004a 0x1afe01281c11c6e 0x24660e081510335))) (q (q (w 0x2cd42f9862f1a4d 0xf0461783f09253 0x1004202855f0016 0x2f4425685070206) (w 0xd841af856b09e6 0xb40db81551c6e 0x1afc0e0811b0376 0x1afe012806b1232)) (q (w 0x2e7a48cc11f0049 0x24b627a8b450b5a 0xbe425b8c550692 0x24d648c856b13ba) (w 0x235a4adca691025 0x1f044ad8c9d14d2 0x257e3b187b70ec2 0x128c2d2840712b9)))) (q (q (q (w 0x176c3088bfd0c1a 0x169650f85f312be 0x18c425184071689 0x176c1a4861117fa) (w 0x17cc1f4895f0b4a 0x169659a8675143e 0x19d450f857115da 0x3c35f856b166a)) (q (w 0x17cc717835f06c2 0x246449a806b07d2 0x41b42d2901e92cf 0x19d4717800f12ce) (w 0xd7c2b58b350be6 0x1ac1f486bf06c2 0x3bba2d2c9351232 0x19d42598167142a))) (q (q (w 0xd242d58d7292cf 0x40446718818937b 0x3a3a4e7c00f10d2 0x7fc387895500b2) (w 0x257c35c85db139e 0x259c50f906d0eda 0xd7c012856b106a 0xfa41f386bf06c2)) (q (w 0x169449a891900d6 0x2cd43188b368b4b 0x169408d82170692 0x18cc2da470f804a) (w 0x106459b8df5106b 0x85c1a4870f181e 0x942d2811b00d6 0xb547e583f08b4b))))) (q (q (q (q (w 0x1c3e02980a485ab 0x1c3c0048d8f166d 0x47c0db81bb00a6 0x169435f80250506) (w 0x1afe2598bd08b4b 0x5d41b081f30169 0x31421b803c816b 0x24b46c340bf817e)) (q (w 0x17bc17c84b718aa 0x16940e2856b023e 0x187446a4175804a 0x23fc40f88fb086f) (w 0x15c05245a59152 0x101c2558a890a36 0x257425a8e028c3b 0x37fc0de861d168a))) (q (q (w 0x2cd45cb858d04fa 0x17cc717867b023e 0xd7c2b58283166a 0x5d403583e906c2) (w 0x8143c9461d804a 0x22c3b689bb0512 0x135483d90230566 0x47c1b0858d0862)) (q (w 0x1ac0ba81c10c3a 0x22c4ec44d5804a 0x229c1ce881c8f27 0x197415286550d0a) (w 0x1ae44cc87b70b4a 0x1db43b0876301ee 0x287c2b8843120f6 0x1d8483640f78ad6)))) (q (q (q (w 0x13bc2538c891332 0x13dc6c8901f1b26 0x47c26a8a1f01ee 0x940e0856b0c3a) (w 0xf0450040f782ea 0x16fc0a881b689ab 0x6ea2d2ce37023e 0x187608f81b70e1e)) (q (w 0x12c0ca83c120e9 0x38dc76881510372 0x24b65cb861c9233 0x3dc0ba80250506) (w 0x17bc4f7867a81ef 0x940e28175166a 0x17ac48c493581ee 0x2ba46494919838a))) (q (q (w 0x13d4277840f09ee 0x27bc03f8a1f01e2 0x47c2f781b70376 0x3dc0e289351232) (w 0x1ac1af836102ea 0x1f7a035c0250ad6 0x22c3ee40f78116 0xd241c081bc82eb)) (q (w 0x2d121c0c2171a4e 0x3a7417a840b0976 0x2cd433c8d210686 0x2aa420784d69233) (w 0x24d670a807f023e 0xbd460e8fa70705 0x1fc08f907b126a 0x27cc03580251c2a)))))) (q (q (q (q (q (w 0x15c43b687611376 0x41ec4f984d6926b 0x13cc207906d0ec2 0x24641f3893509ee) (w 0xe0470a807f035e 0x163433c8a1f023e 0x32cc0e08b350be6 0x135e2b5806b004a)) (q (w 0xb8a48cc6751ce5 0xa0c3d042e38cee 0x24d60d98e888f43 0x2c624aec59b1de1) (w 0xb6481b495f8be6 0x27662028c3a939f 0x25ea4f7c677161d 0x17d4661497b8bee))) (q (q (w 0x12762f9849c9403 0x3ab2506c1bf1541 0x47c7004a118bee 0x2a862fb8dee942f) (w 0x397a55fc55116f5 0xc747184ac38cee 0x2b2e2c98bd2958f 0x3a2a569c1fd1869)) (q (w 0x78c3204ae98ce6 0x19068028e9883c7 0xe02579c6731d2d 0x70458843818d3e) (w 0x24d60748934961f 0x2afa58cc6751ddd 0x165c0f14abf8c96 0x241e1ca890683c7)))) (q (q (q (w 0x135a198ce2f0661 0x41d226bc025038a 0x5944ee4b2b86be 0x47c68781b70702) (w 0x2cd42c684d70703 0x135e012806b1966 0x376259cc48b08e9 0x36d40dd4b7b8806)) (q (w 0x2ab25cfcd0f036e 0x29625e9cc3704da 0x21a473285150bba 0x4540f34a599f8a) (w 0x3c18b4c018236 0x2aac1078a58862f 0x2aa252cc3470382 0x27cc3db8a591716))) (q (q (w 0x1fc17687610ec6 0x38cc0f28f7f00aa 0x47c1a3834305ea 0x41b252cc1c512aa) (w 0x15c52c903f1b16 0x7144aa8e3303ca 0x47c1a182f5068e 0x5a46d28e1494b3)) (q (w 0x2964555c11f035e 0x47c1a3834305ea 0xe241298b5294b3 0x41d25c5c955023e) (w 0x277402580550502 0x2d9455485ed1b6e 0xa064aa811f0ad6 0xa0c004800d0149))))) (q (q (q (q (w 0x17b433c82808bdb 0xd7c1b089551716 0x41d2140c2830b1a 0x2d941a4837f00f2) (w 0x5a40b281611556 0x70408f856b0502 0xfa41af8361038a 0x1ac0128a5907ce)) (q (w 0xb467b407989ae 0x1e45cf428197a2 0x1e6012811f00d6 0xe1c10b81610169) (w 0xd0c75d83ad046e 0x1e433b82f71546 0x1ae012806b023e 0x34da03cc2731d71))) (q (q (w 0x26ac3288a47080e 0x4ec65e40b59ff6 0x2b4c34f8610846f 0x2b5418b437f8bce) (w 0xefc7fd8e28862f 0x135e159894a877f 0x370c2f6c26d04b1 0x19bc1d88e5d07e2)) (q (w 0xb6616c8dfa948f 0x2a2252cc35f15d5 0xfb42358b8b1aca 0x2d4574858d0d2e) (w 0x3e341df811f01ce 0x15b205ac6730762 0x39741c3805902c2 0x19cc05a82f71546)))) (q (q (q (w 0x2d60e2811f0762 0xc0400680ef1b79 0xacc3c985648603 0xd24102843120f6) (w 0xefc08f8b970602 0x9403580b5038a 0x266c81f446b8506 0x364c29587330acb)) (q (w 0xc041a489650ce2 0x407c27784a7172e 0x47c23584f71b22 0x2d40e283bf0382) (w 0x11ae141802500d6 0x410428384051f99 0x81410789651a36 0xefc1a183470c56))) (q (q (w 0x12b4259866f0506 0x1c622b6c7a7136a 0x1ccc200895b0ac2 0x8144b290410a0e) (w 0xf9c68d858f0692 0x1ae44cc87c10ada 0x15d43b687611376 0x12cc2568f7f15da)) (q (w 0x70408f89b5094e 0x15ac01280b5038a 0x11ac3d3866f0506 0x1d84811456d80d6) (w 0x1ccc29589990e33 0x13bc25384b31b26 0x15b427b8d91203e 0x1ac14180b508d6))))))) (q (q (q (q (q (q (w 0x940e281c1023e 0x2d946e084f288d7 0x2b5418b86070b4e 0x47c1a18043068e) (w 0x1e9c4fb89eb0382 0x2cd4345859b0be6 0x13cc64384f48087 0xd7c18083490b4e)) (q (w 0x1a2c5cb8d230086 0x32142f98b350f4e 0x1ac2b5828308d6 0x10e01281c5023e) (w 0xfc413c8db31795 0xec45748d0f07de 0x102c008427994b2 0x3c481282d9168a))) (q (q (w 0x9e45cb85bf0e1e 0x6dc0dd805314b2 0x38cc4ee4279823e 0x6dc0dd8053181a) (w 0xce41f84301823e 0x5dc31583c50d2a 0x2f4401584b30692 0x6ec0298db313ba)) (q (w 0xc041b0811f036e 0x12dc4da43178cde 0x9e43d38a47062e 0x166c0084279823e) (w 0x296459a85bf0d16 0x47c0db81bb00a6 0x1dc501830106c2 0x10c13cc279190a)))) (q (q (q (w 0xa0c2b5802500d6 0x146417c8de6804b 0x2882021c63d0a3a 0xce61c686df133e) (w 0x2082235c35f1b8d 0x14cc406456d8276 0x14fc51d4607913a 0x1e4e17a8e808d2b)) (q (w 0x28862a98f450b09 0x2074523c08719c9 0x2aae41d87dd11a6 0x393a56ac1451539) (w 0x393a574c3ad0756 0x207c575ccd7077a 0x161452e8f4895db 0x2e2e0ba894a96cb))) (q (q (w 0x31e25cfc48d1279 0x144a5e5c6751c8e 0x4ec52b4c198266 0x162453980229843) (w 0xfc4136902694e7 0x309652c83b11cba 0x30be10985f71c81 0x160a61ac6dd1501)) (q (w 0x2a842c14c37985e 0x30f61af83ee9877 0x30bc2cc8e67138e 0x160a160c2c1058e) (w 0x14a42b849c78bee 0xfc47028d589887 0x313e16082130bee 0x31c66008e391af1))))) (q (q (q (q (w 0xa746e989290691 0x24a616785f30426 0x7140e4890311b9 0x68e09a81a298fb) (w 0x23825d8c40f1761 0x47c4b840418082 0x25c603f8087107a 0x3e12641c4a50b11)) (q (w 0x32f63738c93820e 0x368a661c1f91ef1 0x38e548855701c6 0x5da670c12f1631) (w 0x24ea5c2c1b7170a 0x30d40d44ce7804a 0x41ec41d82b3091a 0x40e267bcd470caa))) (q (q (w 0x140c25d816d17a6 0x1a7c135896520a6 0xd1c10b89dd041e 0x2aaa135c34305ea) (w 0xa2438286b70caa 0x19e41bd83ed0542 0xd1c102826b0d42 0x351c67b81070686)) (q (w 0x160c67381c903a2 0x4bc5c4426b854a 0x19e43cf82530dce 0x3f5c24688d31502) (w 0x2074564883b0566 0x33dc083865520f6 0x9449d81c903a2 0xf9c1b0835f0b1a)))) (q (q (q (w 0x10c41358583054a 0xd842218aa084a7 0x16341298c2f0bee 0x9ae1598b9e84a7) (w 0x351c32a907b114e 0x7240e8837b854a 0x94c2c180251276 0x25962c68c2e87cf)) (q (w 0x10c4129893307ce 0x416c7f3904684a7 0x2c1417b86770bee 0x2e7e7fb889e87cf) (w 0x33de4718bd391ba 0x34560e481c518fa 0x346e25986750a31 0x29ac2918a1f087e))) (q (q (w 0xe7409985dd14ae 0x348640a889f1066 0x3a643e3848d1ffd 0x32f48294d239a8e) (w 0x227454084b30f3e 0x34743e78fd7091a 0x267c7f44cbd901a 0x256a69bcebf0dbe)) (q (w 0x1b7c5368d370bba 0x4cc1b84d379d7e 0x135c3e24d39873a 0x1b8c4cf87031a72) (w 0x41c1748f850dbe 0x34dc2599053209e 0x1a846a38d23197a 0x20c42998c2089af)))))) (q (q (q (q (q (w 0x1a0265ec82b100a 0x1b8c3db8a1d1eea 0x17740438ce50dbe 0x34743e78607113a) (w 0x351c69b4d3b901a 0x19d469eccbd1a76 0x345469081d109ae 0x94c1f38583004a)) (q (w 0x1f6c35b8f1089af 0x237451181d10e3a 0x229440d8d4f1072 0x9468a84d71a83) (w 0x135e12983e70b06 0x1f8415980870a25 0x356641f813303a2 0x22ac410807b11c6))) (q (q (w 0x9468a84d711f2 0x135e12983e70b06 0x7240e28c7d17a5 0xcec6708b8897a7) (w 0x34ec3cf90570dce 0x228c350848d1502 0x34ea670c7cf1a3a 0x160c6918ce10cea)) (q (w 0x18d42d484f499c3 0x345682b905d0676 0x1a846a38d370966 0x256c3208a229a6f) (w 0x1c0c6a385dd1296 0x1b7c371899f14da 0x34dc33a8d471d7e 0x34840e88d2319c2)))) (q (q (q (w 0x160c0128bd309ae 0x2f4c6a0825307ce 0x94c1f38583004a 0x238c0e48d5889af) (w 0x23e4455882100f6 0xf9c2c1802509ae 0xb1c72044d784a6 0x84c1a08aa10c5e)) (q (w 0x40f41a4495b8bee 0xfa46178e050c5e 0x84c2fb895b06c2 0x94e12984d71386) (w 0x320a26bc0251dc9 0x16d420a84e9154a 0x7ec10782391d3a 0xfbc1f982751776))) (q (q (w 0x2f4c16c903897a7 0xeac1f9827509ae 0x160c2c6825307de 0x338632a88a69907) (w 0x41c2c18f052031 0x381c1e88205158e 0xfcc15082751906 0x320e129830107de)) (q (w 0x1c3c59b8c65176d 0x6dc0dd85ef02d2 0xaea387c11f1a1e 0x2a04469879f0cf2) (w 0x41ec40e848d1fae 0x9b480c8d470caa 0xaee15083e505ca 0xaec1f883ad20e9))))) (q (q (q (q (w 0xd841af8431054a 0x94c3878c830b06 0xaec80590748577 0x320c1b0835f04a6) (w 0x13d42d786a08577 0x361c0b180f10cf6 0x47c0db861d0bde 0xdec2184d37972e)) (q (w 0x4cc0498a9c86f7 0xb4c28a8d5b073a 0x2a4407d45158542 0x234a07dc4951ba2) (w 0x148432a881d0346 0x1fc055805700a6 0x16d405f869f09d6 0x41c19e81211c82))) (q (q (w 0x29cc23d8df901f6 0xfc4517827b03fe 0x160c1b0835f0a2a 0x40641528d370b1a) (w 0x94c49d8d3706f6 0xaec2c180251906 0xdee65e88388577 0x320e4718d2111b9)) (q (w 0xdea65ec69f1c8d 0x4cc7aa4d219e0a 0x22ac410807b107e 0x2f2c10281071a42) (w 0xbc47b983250686 0xe34150827507a2 0x160c18083ef07e6 0x246c78bd087a3)))) (q (q (q (w 0x3bec31d4bcb80a6 0x315417c84f50b5a 0x2f2c4ee84b71b0e 0x47c0db81bb00a6) (w 0xdec69e80669797 0xfc419c8ebe80cf 0xce61508d1d0c82 0x19e6a3837b00ce)) (q (w 0x20fc3f08fd711ad 0x19e03388f91042 0x31e425986751a29 0x20340d1889c8c83) (w 0x27fc75e81aa9a2b 0x12b4276840f1a2a 0x2fc03f8dd11522 0x125407d81070242))) (q (q (w 0x9ec0ff8a7308f6 0xdec28a83f1145e 0x94641836106be 0x1acc36f40bf8b06) (w 0x4cc1698ea907e2 0x1ec434883f11ae 0x19c05f88ab1042 0xd7c1b08bcb0c82)) (q (w 0xaec1f3858307a2 0x9bc517406784a6 0xfcc1f8829706fa 0x84c4e185f70582) (w 0x160a033c25300ce 0x9ee0e7825399ce 0x12ec59b86550ee1 0x57c0ad893b1442))))))))) (q (q (q (q (q (q (q (q (w 0x9dc1368793032a 0xfc41b0835f05ca 0x9ec1f78583004a 0xd7c1b09077075e) (w 0xf9c1d7827b07de 0x240c7fb419580ce 0x72c44f88e311ba 0x160c0128067039e)) (q (w 0x3bb481a427b832a 0xaee6a38ce1048e 0xaec32a82b30fb9 0x229c83087dc8577) (w 0x15142c3847b0caa 0x351c012893b0576 0x406421882a50b06 0x65413d80670b4a))) (q (q (w 0x383461e8d66854b 0xfbc1de90388577 0x9ec49982c19656 0x19c1528cd7032a) (w 0x37d441a8348854b 0x2f445db82170832 0x6dc0a881bb13ba 0xdee08f83011c6e)) (q (w 0x2da21becd231071 0x16d427484eb15ca 0x4bc61a81aa8977 0x1b42c3819708f6) (w 0x140c54881030aae 0x12ec2d4863309da 0x235a036c107173e 0x12ee455807b1dda)))) (q (q (q (w 0x22947f78eed11a1 0x33da036c4bb00da 0x12cc0ae851d0a8a 0x3e446a3837d00da) (w 0xbe41f581210d42 0x83c5a48239068e 0x2eec1de82a103f6 0x160c1bd83ef07e6)) (q (w 0x1f3c6b6889c80db 0x2a44695840c87d7 0x12dc19d81031b46 0x14564ac86351ae6) (w 0x139c2c4847b1279 0x26f231ac33b0c72 0x16a431a84f50c66 0x7fc51089590a2a))) (q (q (w 0xd7c1f282e504ee 0x1a841b0837b1a8e 0xe3456a904a87cb 0x18d65ec840c8a2b) (w 0x40c3168da31522 0x1a7c19e81191c82 0x13cc5528d168d67 0x7fc51086b301c6)) (q (w 0xfc4172827707ca 0xd7c5cf83eb0a2a 0xd841be86411a8e 0x160c1bd802500da) (w 0x17740a28f4a81c7 0xacc1f887d5071a 0x190407182a11a3a 0xdec012806d06fa))))) (q (q (q (q (w 0xacc25d40e38b06 0x19046a380e30fc2 0xdec012806d06fa 0xa845f440e38b06) (w 0x1f6c46883c107e2 0xdf407188a51f8a 0x1b41af83610c82 0x1b61bd8583004a)) (q (w 0x10fc33a85451731 0x24c3c28515153a 0x356c4348edb0bba 0xe341de82a1139e) (w 0x38e66b83ef07e6 0x111453589310f09 0x40442ee8093028a 0x19046ad8fc510d2))) (q (q (w 0x335c15d80e306be 0xa941bd806d05b2 0x6542c1802504f6 0xb1c550406780ce) (w 0x38e4b2806d86c2 0x381481e419580ce 0x256c1a48c4f07d2 0x65413dc62f07ce)) (q (w 0x270c2fb806d185e 0x1e0a033c0670426 0x2e24059817f02fa 0x2a043cf86e70d8e) (w 0x351c3ef82b3091a 0x7240e8881f107a 0x2ab4720417d839e 0xa245c48205025e)))) (q (q (q (w 0xfc44dd86e704da 0x2a047278ae90f3e 0xacc246835f06c2 0x23dc0be87df17a6) (w 0x2ba20cac87f0126 0x20f40ca8bc905b2 0x23dc2c6817d0e1e 0x2944289419590fe)) (q (w 0x1f7c09982b312e2 0x7240e8881f107a 0x65445488f7039e 0x23fc43f802511c2) (w 0x3ec2c342a580ce 0x295c7a08523020e 0x2f241c68aed0266 0x20f4049826b0fbe))) (q (q (w 0x23dc4778d3714a2 0x654454893310fe 0x9447082a511fe 0x9aa07dc06710fe) (w 0xdec5e5419592e2 0x190405f42a58602 0x1f7c0e882a507a2 0x23fc47b88a9032a)) (q (w 0x19c43f802511c2 0xb6457580fb07ce 0x6543ef81d11792 0x238407d83e71152) (w 0x23dc47f887f004a 0x1634720406780ce 0x9ec0718066817f 0x270c2fb806d1c82)))))) (q (q (q (q (q (w 0x2f0a033c0670426 0x9447140e389ee 0xd7c66d40fb9102 0x20747f488a6832b) (w 0x2ba461e8e4e84f7 0x24ea172c98d177a 0x3b721bdc0250392 0x234c1bec6df0a66)) (q (w 0x23f440e883b1556 0xdec49d81d10caa 0x19c0128b350cf2 0x1d042438412877b) (w 0xf460e7893a8783 0xef62c18025077a 0x9ea1bdc37b0b05 0x4cc0d386df133e))) (q (q (w 0x23f440e88a71076 0x7441f2cd470caa 0xef42c1837b04a6 0xdee2c1802507a2) (w 0x207c33c8fa911a9 0x4cc83f81a6877b 0x351c1de88a907a3 0x7240e8881f107a)) (q (w 0x21fc01288e1039e 0x19c59a837b11fe 0x2cd42c6838086f7 0x11ac81c43819a6e) (w 0xf941dec9f7177a 0x184413f8a2e87cb 0x127424f83f30046 0x9fe2f98bfb05be)))) (q (q (q (w 0x27dc1de825307ca 0x94e033837b0702 0x16242c382df0661 0xef62f98e111a8e) (w 0x27dc12984d50581 0x1032129c06706f6 0xb0629f854113b2 0xb94194827f01a1)) (q (w 0x23bc5d782c10a46 0x346033802511c2 0x34426a81951c9d 0xe042c18253107a) (w 0x34603389f706f6 0x22744068a470f9d 0xb964318b6884a7 0x4ec1bdcec51e19))) (q (q (w 0x232c50f8247073a 0x70444f80fb102a 0xe062c180250392 0x284c123839d06f5) (w 0x20cc40a88cb143e 0x160c012889f01f6 0x3d7a1bdc38101f7 0x91c1ce8ed50a66)) (q (w 0x20ac402883f1062 0x20341be825287cb 0x81a129c8ab113a 0x1ba44a986f50002) (w 0x16542ea400183c2 0xc1c10e80010b22 0x2d5c1b9828b04ca 0x204a1bec2471296))))) (q (q (q (q (w 0x3af41be88d71446 0x1b8c4cf8a6d0e06 0xf941298ebf0dbe 0xdec0e882539a8e) (w 0xe042c186170652 0x29b4381837c86f7 0xfa636f86e3133e 0x1f5c0a280871e26)) (q (w 0x72c44f88331196 0xca41c0837b039e 0xdee2c180250c2e 0x13544ee8e671a4d) (w 0xd7c5e5814f00a6 0x47c18081b70376 0x94a1c0c5f30122 0x185c19480fb04fe))) (q (q (w 0x31e41bd85830122 0x5141f440fb8be6 0x80c33f878684a7 0x1c2c150876b0f0a) (w 0xe3418382eb07e2 0x91c5ab837301ae 0x360c23c427f828a 0x1c6c38187470516)) (q (w 0x94c0d5844504fe 0x404412383bd028a 0xaec4348e671db6 0x3ec26a81951ab6) (w 0x160c012837b0702 0x17cc1f3809118f2 0x19c19480d10c2e 0x3ee1b08cc281a3)))) (q (q (q (w 0x28c08f81c904f9 0x28a13ec58d1a4e 0x2e413e892918e2 0x93c1378de507e2) (w 0x2a841af8d6300f2 0x35dc14e8e0500da 0xb3c2fa8e2f0426 0x612033c06701a2)) (q (w 0x150c021406d8a86 0x4cc4b885128087 0x160c528881f0fbe 0x19bc259804280f3) (w 0x1be03784708087 0x23dc3ef82b300f1 0x9041b740798b06 0x6166ef829681a3))) (q (q (w 0x377413ec99b1bd9 0x20c213fc13b0a56 0x235215dced51d7a 0x20f440f87df1fae) (w 0xdee09d8dec860f 0x13d21f4c4af00cd 0x11042d4903d0c4e 0x16412c896d016a)) (q (w 0xfa417b8e5d070e 0x19c1d8867318f6 0xfa6045894a816b 0x26421f5c4d70b05) (w 0x12cc220c08b1d8a 0x31f44da87d71c92 0x11ae46e811f038a 0x12be04982531eed))))))) (q (q (q (q (q (q (w 0xdcc1ba83970001 0xa9c0e588150266 0x1c0c14382ad1206 0x250c36f86e3133e) (w 0x12cc4da81070352 0x20cc04984af1196 0xfac30b87a708d6 0x237444f88d9048e)) (q (w 0xca405a8583004a 0xd8461242a780ce 0xec41f883ef15e6 0xf0c76d436194b2) (w 0xa8448183f105b2 0x12cc4da439794b2 0x12bc0d488cb020e 0x1c1435b80930c2e))) (q (q (w 0x1e9c04983971296 0x238413c883319ce 0x160c01288dd113e 0x19c19482a706c2) (w 0xf0c036889c84f3 0x20343e78d5b1fae 0x3062036c8a51056 0x195483d881d0566)) (q (w 0x91c75380790862 0x1b403cc5831a8e 0x7441df81cf1266 0x2d413c81c900ce) (w 0x4bc21f8ba0854f 0x12cc2a1851d0a32 0x20343e78fd7113a 0xe5e33788a51056)))) (q (q (q (w 0x20c425985430a31 0x3a644c8843f088a 0x351c33788391c86 0x1f521dfc1c903a2) (w 0x13d21f5cebd0ba2 0x14642d4805b207a 0x12cc2a180430a3a 0xfac46840438cde)) (q (w 0x73c12383bf095e 0x7240e88d470c2e 0xa9c3d383970086 0x73c0e880b50b06) (w 0x9e403383290392 0x24b48129074816b 0xa9e499806714b2 0x2d94169855900d9))) (q (q (w 0x1b66ad83c307e2 0x15641e28b6507e1 0xefe1e18f0a85a7 0x1b4169907500f2) (w 0x296413c8933054e 0x1b603380b506c2 0xc5c25b90511b0d 0x119c5484079823e)) (q (w 0xf142c285870d32 0xefc6ad42a78ab2 0x228c153839705b2 0x3db2153c66f14b2) (w 0x1f1c74c8831091a 0x144a169cd471072 0x91c16983391d7a 0x1e415380431a8e))))) (q (q (q (q (w 0x2d41b085830f4e 0xb4e033806d04f2 0x161c1f886090d31 0x3afa18bc559078a) (w 0x359c808809304a6 0x10c16982d9077e 0x19bc03c82a7062e 0x160c03686170f4e)) (q (w 0x9e405a8a5906c2 0x30ba021c0670652 0x1e9c63d858d01f6 0x10e03380430bee) (w 0x160c01287a71dc9 0x1b603380430be6 0x41d42dc8ea106fd 0xa2c711838d040a))) (q (q (w 0x1c0c3a382a106e6 0x1b7c3718513133e 0x91c7538ebf1d7a 0x7446a38e2b0be6) (w 0x27ac03681c9039e 0x160c3d3858d13ee 0x19c02185f318f6 0x3b6c4d48bae80db)) (q (w 0x940368a591406 0x17cc3d389f70b06 0x2cd434585c50b36 0x2d12036c04300ce) (w 0xd240e480f316f6 0x7cc05c81190146 0xf0c501837f005a 0x358c2dc8e05053a)))) (q (q (q (w 0x1b416782131c46 0x1a2c4fb858d0b36 0x10c2f98b350f4e 0xbd474d404380ce) (w 0x1e61278eb880db 0x2d6205ac2091c09 0x2e625b8c5505f2 0x31d207dc11913b5)) (q (w 0x2b0c7c84279837e 0x3cc5c842a783d6 0x28343b940f38692 0xb6628087f085a7) (w 0x3e3c104829510f5 0xed41dc816d00a6 0x19cc12a8e5d0716 0x904696433985ee))) (q (q (w 0x79a1b0c38b070e 0xdfe1c4838705ea 0x24fa1cbcd1f07bd 0x31bc3b686650e5e) (w 0x24fa1dfc2b10aea 0x199c30283c38d6a 0x13ba1f5c2b10cc6 0x58c6d5446b89ee)) (q (w 0x135e2958ddc8977 0x1d4c25484bd1689 0x251c00c80d90d5e 0x1db425386e71236) (w 0x5142b58571161a 0xf8433286048a2b 0x174625686388b23 0x3e440f881f506d1)))))) (q (q (q (q (q (w 0x18267e488ae8bab 0xdfa320c54f0a39 0x22ba1bfc6730776 0x1b9c48e467f9ca2) (w 0x14542b881070eda 0x235445488c710ca 0x12e46754515907a 0x1e6c6ce468b85f2)) (q (w 0x18ec3378efa8d67 0x5943c746c78c7a 0x25c73d470b82c2 0x1e16157894a8e1f) (w 0x14a43c3c3951805 0x2d616580b48f27 0xa5a3c2c7850f85 0x8262fa82cb0412))) (q (q (w 0x3d823cdc5f513d5 0x59c25d48359952 0x3bc078863c8977 0x190633886409103) (w 0x24764cf83951365 0xdc2494c1191631 0x1cb438e83dd0272 0x24b61238cac8273)) (q (w 0x3b0a499c1c30375 0x293c64b493b85d2 0x73c18b493d848e 0xa7c11a8078862f) (w 0x19c46344079853a 0xa06004828092b7 0xe2a4b2c62d1669 0x192c2e8496d84aa)))) (q (q (q (w 0x25c61508e048ba3 0x26366ab89bf001d 0x14624cdc2f91bed 0xa6c4b049b38892) (w 0x6740e949bd8542 0x166c2ce860a937f 0x276e2f88610939f 0x27de224816d0a3d)) (q (w 0x25d2501c6b906e5 0x319a4bac93f0562 0x40f4057464f8c9e 0x297a509c58d03d6) (w 0x26cc5704a2f896a 0x291e15886009367 0x385417b816513a9 0x18c42d3834893ab))) (q (q (w 0x3eaa52cc4ef09e6 0x17bc30e4a5f9696 0x2ab610285b49557 0x17ea352c2410d49) (w 0x23bc2064ae9820e 0x123464f4aeb8a0a 0x225c3e6888315db 0x22c1354af39122)) (q (w 0x21fc45488f71657 0x2a7243fc8ff0fbe 0x21ac441808b0726 0x2ed25a4c80b0f9a) (w 0x12c45704b59823a 0x3162258c675080e 0x7c47204b65822e 0xafc3c14b9983ca))))) (q (q (q (q (w 0x2ed61d38a78973f 0x2eee07c895907dd 0x22aa5decd171201 0x2f0e40688a5176a) (w 0x2f264dc836507e5 0x2f4e26984df0c75 0x2f660b081650ee5 0x10325f4c11d184d)) (q (w 0x1ad41ed4bfb91ce 0x309654d84b09833 0x23fc4548a511959 0xa8414f8c278cae) (w 0x30d657b86110b4e 0x3f7a4dec69f1379 0xf8439289990a1a 0xca453e8c35137a))) (q (q (w 0x2d2261ac69f0a46 0x29642d382a1053e 0x19bc34f8af70c22 0x410261ec4f30cee) (w 0x1c9449389990a1a 0x160c1a5820507c2 0x26f450383430692 0x148c61a8c3d15e6)) (q (w 0x18c425384f30cee 0x13bc26985670812 0x281c2c149bd8cde 0x3c3412389e5186b) (w 0x203c45d839d088a 0x148c4de8899115e 0x1645a186770cde 0x12dc26981770ace)))) (q (q (q (w 0x7240d781ad09de 0x19bc2c481c3038e 0x34c20d7c12f0cee 0x26f66e28177022e) (w 0xe544b087831f89 0x7cc4d284990936 0x212c0f88d0b03ea 0x11ec08e81b310b6)) (q (w 0x313e016885a987b 0x30f44b184f30376 0x148c4de8553029e 0x202a61ec4650afa) (w 0x27e444488830f46 0x1c943898717066e 0x81419382e907c2 0x35c4533829f001e))) (q (q (w 0xf340298059001a 0xcde2fc83d502a2 0x4bc19b8c271691 0x3c3219bc49f02a2) (w 0x1f3c2228247072a 0x160c15787d50fc2 0xcdc389c2a10536 0x1640978523093e)) (q (w 0x2cbc1ea836300a6 0x1e8e1238582866f 0xba45e985ad053e 0x2f0c504837106e6) (w 0x1c9439387170f6e 0x19bc34f852307c2 0xac432449f98cee 0xa8414d858314cf)))))))) (q (q (q (q (q (w 0x2cbc19b89f91693 0x1384083811f09da 0x1a240dd840b09a6 0x54402c80531b8a) (w 0x19dc337869f187a 0xcde0d7857d025e 0x7d4426836507dd 0x6ec08f811d03e2)) (q (w 0x258c62784f283e3 0x53c0c681f1126a 0x15f40d089bd0aa6 0xb3c4f241f188ca) (w 0xd9602c800d1766 0x2a72344c0f71539 0x1a2432b87cd0116 0x3ebc1ce8ff48d13))) (q (q (w 0x127c4dec689126b 0x1ace3598dec93f3 0x2445e44a9d913a 0x160c4fc89e50542) (w 0x5442be812f06ca 0xd9653e88848123 0x22ec45a839d0f05 0x2ecc15082cd101e)) (q (w 0x23dc52b881e93f3 0x295c4484bb391fe 0x235a5e4c8971016 0x195c5e44c279bda) (w 0x27e42c18bb39766 0x103c54e8091094a 0x6ec269811f09da 0x1640298dcd1b8a)))) (q (q (q (w 0xcdc0f8800d02a2 0x19dc337869f0a46 0x11942be847b025e 0x1c4c4964091835e) (w 0x21344d2813b0b06 0x212c0f387751a16 0x6c408b811d1a1a 0x211c32b878e835f)) (q (w 0x6f425b802d03e3 0x1a7c0d784ef09e6 0x27720d7c6770cde 0xcde08f8c551b72) (w 0xcdc0e381c9035d 0x33e40f58bd2835f 0x371408b811d066f 0x148c0d7866f036e))) (q (q (w 0x2b7442d41af8122 0x6dc08b811d03ca 0x70c2a985570b12 0x6be048869f035e) (w 0xa841f08241149d 0x11b422f861100be 0x27e6504857d1686 0xba41508a3707c1)) (q (w 0x168c2d38bd31c0a 0x27e42b384d309da 0x15f434f89cf15ee 0x95a4fcc66f1412) (w 0x1c4c308805d1a4a 0x27e42c186890542 0x19bc34f85231412 0x19dc801857d0cee))))) (q (q (q (q (w 0x15b62b688d693f3 0xc9c02f82e901a1 0x404236845f01a3 0x342080c00d0ace) (w 0x101c270844b00fa 0x8cc162800f0202 0x40622f844a81a3 0xb8413b826d00bd)) (q (w 0x176c308823901a2 0x1c9c38b87b70d0e 0x28b41ee863f0e4a 0x4042918a090ada) (w 0x27e480189cf15ee 0xf342be869f165e 0x3461b186770cde 0x1f42c182770535))) (q (q (w 0x17c389846d0d12 0x40429183730482 0x4ec7d7407d9412 0x1c9438b807d1fbe) (w 0x229203eca0907ba 0x1f3c455880d07c6 0x2cbc068807d113a 0x1a7c08f81b113ca)) (q (w 0x72455a86770cde 0x1c94493894a80fb 0x400c50483d901a3 0xa843088a768467) (w 0x9de4f28b2f0466 0x22644578c89101d 0x249c4fd872507c2 0x8143d082890e02)))) (q (w 0xd0c1a48af70696 0x10245a1827714b2 0x18c403f80350ace 0x6f44ef84a709a6) (w 0x1a7c291807d09de 0x19bc6e68ab50cee 0x3ec1c90afa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282280554095039643588122443815),(1,36271648783038509220282407),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(13,91284746309640615218200616),(17,62871522110316105037914252),(18,106115153797167),(26,1094498417932353582),(27,7121280982050149761170),(32,76170591614821960536965151),(33,1581239),(49,1360113478899417105),(51,16913014967),(53,1135013221251162159),(54,102816686727315),(55,71334740861516989502693515),(57,626473225306158197038409457805),(58,95668115996815),(59,16980533489),(60,589328374371474593181169139854),(61,1135009369000632363),(62,341683876253083580350284430074682451116171),(72,621519350266832735269935112347),(83,133605831172277),(84,1139516821147566234),(87,133603951558803),(90,8892402600856377434251),(92,1126033512539283603),(95,1090003067192279206),(96,4868293345967603203088656224075916),(104,1445687919200559118),(109,37782326473739374294351901),(110,1683603422718953213516427619811334),(112,66498742218955219549765772),(113,10067058771),(115,134706416222358),(121,8929174493463661822102),(123,79172890648591),(124,16443482301),(125,120411020255379),(126,8117409665079062012051),(127,4169401058203879596054),(128,14832845003),(146,1094475876803010707),(147,1441220604597854264),(156,129361814882671981649944602),(160,117570471193471488694116358),(165,1445706064028385354),(184,981871590655615111),(185,557139818393957665187208216715),(186,1089950282311655439),(190,68009198521683610501521455),(194,8781487945385206186150),(195,1135026960918650973),(202,869295345544462493),(204,601707171482019217629267410998),(205,100616052662426),(207,9298140900131283918875),(209,3357667726429704601614),(215,621519350266832735269935112330),(241,4612231018310374096936),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,18942837739919233370488918268981927970),(247,14905419600110310195234),(248,100065357152390),(249,95117554827398),(250,99515601338502),(257,23757471843),(259,1324087979945549830),(260,1085468127255675049),(268,819750800968704134),(277,238046348001297),(280,13423141001),(281,5111627788826715577678359953793038),(283,3579078226249758760989),(289,247607957051772772851671777286),(294,10994520702001000833034),(297,710612040293240458206698004494),(299,102266259734699),(300,95669055742090),(301,864793395453059210),(307,25942769225122153660684405521167855167062856146970),(309,4612194957624028045326),(316,6752224489640446550161),(317,777499491546196923390670266399),(318,194069977063450),(319,508960090314203165),(320,1089990966658588807),(330,833262149740863630),(338,76171292834307638281109663),(339,76171292595615206279823494),(341,986376289995858059),(347,123616834470152191827386402),(349,981871590654828571),(352,9298244506019237175515),(361,72541415948638605697663088),(362,8892402627795620307104),(363,8892357563211104788625),(364,864757655418904640),(366,136128068075627420567365118791552516448262),(369,1099011913835569335),(370,9298285046662287827154),(373,11289920813158069854226),(382,837769598330101906),(383,1089971177462849682),(384,101167351988383),(387,8043492070650060669041),(388,114856808282398596600119356),(390,6715331001493094449206),(391,14020966716625669070901),(393,128150416794022560659816468),(395,1139548159779283101),(396,14497161239),(405,37781330205429361757511722),(408,8892402621749917253808),(411,73450397961819045542051974),(412,5132051337498636936644635561001099),(423,11806735941475494232111),(424,190767348006929),(428,8194885798074592952549515871928349),(432,619026543492491601684044570638),(434,105565330604089),(435,12416630957),(445,1558296054712459293),(446,492781045625923431179978795976795195916302),(447,76471457997153916479946886),(448,623995230935573187794472009887),(459,2398346971951317467174),(465,10552519480646496935958),(468,2515266397298923014271456770277404),(478,72846082535897276690587663),(479,36574175444400738629328943),(480,1837513182952955910),(481,1661890389269217327),(483,9335178535359059763357),(484,9335178530961013186717),(487,14496882823),(488,41874454786647334155798229902417960974),(497,37783101236981124045185041),(498,76170370253894177949868062),(499,1135040709713682615),(500,1360119526280519697),(501,4464621021529241034799),(511,14794739153262386675778),(521,179225227747334),(535,133606300934345),(536,16242311280),(537,133605361328329),(539,7708172398803540427430645098569757),(544,554663027599154536958686216209),(545,1071980968410489001),(554,13429788193594314203180),(555,1292583676697370653),(557,9224218816400803995787),(565,14094090329),(583,13578388967448719925321),(587,1085492868750647441),(590,132504641470609),(596,1522279351851835410),(599,4206267508811085766687),(600,133605428519125),(605,986388934379659398),(610,16107044919),(612,1585331396774953045),(613,4612122915974116999197),(615,3394610754173024813073),(618,1085473624679514269),(619,1585329197751689245),(621,8080381054647694049400),(649,1771099123350428139534),(650,4422025855047675920701995956764682),(662,4612194975218026373149),(669,123314123386407213708361757),(675,1139536064883155144),(689,1135030266232520860),(690,190781374341212),(694,9298140883638609731611),(699,37783101264017567364284464),(705,1425454),(710,1982691),(711,16443400371),(712,111232981865750740874043440),(722,8929061901822166556829),(734,2434178864865468816020628893401122),(735,8929061901821495361674),(736,7627077364375599745621268613234728),(737,1621361843598065704),(741,131957033337000),(744,1139548160987406514),(746,864791743568101510),(753,13429788193594314162220),(757,824246703410520199),(758,97318457401482),(759,824246703410528401),(760,138554371711148),(765,14094090375),(771,8043618171438351753274),(772,8043645193034236928064),(780,4612203982417885093917),(782,6752292045284460068998),(784,9335178535360402260172),(786,1130538209128112274),(794,1026939476525072588),(800,1139531116342124698),(804,16107618416),(807,1080994767621005510),(808,134706416484532),(809,138554908508340),(813,213863065600054),(820,7708187196958688130282974519984208),(821,124523824041332732282282032),(831,12766128789284396204058),(837,1094498968963309715),(838,132506722255014),(842,8892357587952935330001),(845,76473782525632622575976627),(849,14351864145614343323654),(850,227060627636298),(851,14499438098204019736582),(852,1022417731935420554),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,414381198866432026),(858,3023169),(859,3514655),(860,3547451),(861,37782916774058281973399612),(863,133605360787591),(865,3481873),(866,3514641),(867,8966135552649733808306),(868,14462490561363849658374),(870,2351385),(871,3449113),(872,3547417),(873,8375573951287059144746),(875,3416349),(876,1292568831210217497),(877,623997344747949569275357003930),(878,3023135),(882,36269877760486248263516184),(883,3547423),(884,14499591230488700059682),(885,14794739135668052885538),(886,14499591248083033849922),(887,219910379552822),(888,788217906391629963),(889,3186983),(892,3350823),(893,222109402808374),(894,3350827),(895,11843057419692470886414),(897,3481903),(899,4612194978516963909661),(900,3186995),(901,842260551895662712),(902,9298140884736309698590),(903,1085463728873414795),(904,224308426063926),(907,3383611),(908,226509059792988),(911,1032514839326225955247297888316),(912,66497856824778177679360139),(913,80273610948675),(919,3547457),(920,3187043),(921,12765583798204147130397),(922,3219811),(923,3252579),(924,14942313105852063088706),(925,15052993570294320398402),(927,3318087),(929,3023183),(931,3481935),(932,3514703),(934,3187027),(936,3318099),(938,2842945),(939,2842911),(941,3514715),(943,711649014735487006),(948,4169450602750603173935),(949,3285347),(951,3285357),(952,1089951383434608754),(953,1080944184179867760),(954,702641815480746012),(958,1080963972637270070),(961,4612194975768184848432),(962,91279212335964145567596558),(963,4612231007314788229179),(967,80273610948728),(969,4612231007314721120315),(971,15906463915),(972,8412710713539419504797),(973,139104395944111),(974,508966138500882520),(976,1080969473349263407),(977,11677425707),(978,1558314196654088221),(979,16980533486),(980,1026919683100868776),(981,1441187618846343197),(982,3449209),(983,14020088496555249074219),(984,8892402621749313249456),(985,414381195577737233),(987,3416445),(988,95669055742107),(992,3383659),(996,9224214307853307166858),(997,1026942225773822109),(1012,80273610948632),(1027,1126015917870137491),(1028,14496817287),(1042,13355929138811495735323),(1043,118760745910407),(1050,3568289393054962089273142158938163622671933474),(1056,1360119526213337119),(1057,100617260548231),(1059,819735405792378934),(1061,837749804301860922),(1062,864771402066083904),(1063,4169450593402942357552),(1065,981864992377716826),(1067,1008886590141939808),(1069,7822338331537795268742),(1071,101167351906343),(1073,1126033512673812693),(1075,1126033512673747122),(1076,1135006073687965820),(1078,356563002446351118230775742495),(1082,4169450593403546238990),(1083,1085473625417687185),(1084,130857051955366),(1085,1094477526137757862),(1087,9298239979326442438776),(1088,1126033512673271955),(1152,133605361385670),(1153,8264925050529462878257),(1154,175933739245628),(1155,37782916774043986778587184),(1156,1504264404458881094),(1157,125359158403281),(1158,14497235015),(1159,3383583),(1160,2629919),(1161,176473696845846),(1162,508956787752517649),(1163,157784281153584),(1164,134156727894235),(1165,1288079525166702614),(1166,8458383848189244921429799096246303),(1167,157784281120816),(1168,1139540462862344379),(1169,8264979067335235330075),(1170,123159866671313),(1171,3383599),(1172,8966144560946687983763),(1173,124808663982230),(1174,4611978784841981616154),(1175,2629935),(1176,106113609998385),(1177,1013397337870090382),(1178,1135007172124975163),(1179,1026940026280878283),(1180,1008906378532102201),(1181,1414228693312036911),(1182,19647258443765338683449370),(1183,1441214007528063023),(1184,8855419025868775497821),(1185,1734183115005848895502),(1186,8855139778499468304443),(1187,1288079525166702606),(1188,1080956830509563958),(1189,1360119526280519694),(1190,91280762353413122446049294),(1191,1094477525801844870),(1192,1013406134097330321),(1193,282280554095039643588122443794),(1194,100615985512590),(1195,11806479192865622130736),(1196,138554908508345),(1197,9335142504912773669069),(1198,133606300934298),(1199,132506319249577),(1200,1080959577744744497),(1201,14027399318),(1202,133606837870803),(1203,1094495116645810315),(1204,1288059732078305294),(1205,869298094390804640),(1206,9224214307853374275723),(1207,2629947),(1208,1071952929722818609),(1209,8154325639884241059904),(1210,4169256925423617753102),(1211,1771099121151404851214),(1212,75566276454642258394980506),(1213,127558516924591),(1214,2398346971950243561486),(1215,1589839395187032124),(1216,76168193357941247314985006),(1217,55011991514685236757053486),(1218,3514721),(1219,2892097),(1220,37782510941179012280967216),(1221,29319845686888028321480733),(1222,589328374592813001318297878667),(1223,1085491219751575712),(1224,2951812344557387202574),(1225,157786428899408),(1226,3121473),(1227,707150362641645626),(1228,3383643),(1229,1126033512673501331),(1230,1562782060006162458),(1231,3416379),(1232,2580767),(1233,3121499),(1234,1134987379708313724),(1235,539769061058762446553242501160),(1236,1139536065151606984),(1237,9335178535360401998001),(1238,8892402606354472493226),(1239,194068164870192),(1240,9335178527110843547804),(1241,1126020867820241035),(1242,9335147007413157773462),(1243,76472860111866094232944800),(1244,106115020226720),(1245,3547439),(1246,623976791680656825959143825434),(1247,4462605538603907164426675686604940),(1248,100617260753046),(1249,2048175),(1250,9335079442422691348680),(1251,1957934),(1252,14315123807345938333762),(1253,139105000005820),(1254,12215107614),(1255,132507124932816),(1256,1126033512875180210),(1257,137455262802098),(1258,75566829685807892564893830),(1259,1589797059895312398),(1260,138554640179401),(1261,76171219038343387319500972),(1262,824241204979908742),(1263,788217356300238987),(1264,842269348257251467),(1265,16241918016),(1266,12886392896),(1267,15033172023),(1268,15033876576),(1269,16980492507),(1270,2398346971951317434382),(1271,1099011914909311159),(1272,986388934446801043),(1273,3383631),(1274,508960090112999438),(1275,9224362949183079407755),(1277,3416411),(1278,2744607),(1279,157785287868430),(1280,1085463728873529489),(1281,1950091627960025114),(1282,127556637876399),(1283,100617059385486),(1284,1134992872366907451),(1285,8929061886975671803965),(1286,87421711687819),(1287,2398328957551734079502),(1288,75566239389998634444882090),(1289,1022425979346305158),(1290,137455262802130),(1291,6752310067928769839134),(1292,3579082729847037091862),(1293,13357037046313215549487),(1294,3481969),(1295,1135030266030686301),(1296,8301994203254759858316),(1297,11585118260681767100442),(1298,1441187618644942865),(1299,2398328957552807952398),(1300,6494024117452704669832),(1301,1126020317459988618),(1302,4612208486566060326968),(1303,120960977428627),(1304,9298244511517264707756),(1305,1126002723596443802),(1306,869282149794267286),(1308,2398346977999235465242),(1309,1085492869623087313),(1310,2028404384168011861222355525255174),(1311,7708108003859339623253832595152956),(1312,1360119526213337102),(1313,2398346971951317467150),(1314,8781487944834846146698),(1315,13577312604388730609711),(1316,117570471175457090184601610),(1317,4362543159),(1318,173177443942456),(1319,1445688469694529562),(1320,102266259308587),(1321,9224362949183414952095),(1322,8043483046404751335483),(1323,37783101241481424533692442),(1324,9261360027819247591574),(1325,1126020314104586387),(1326,134706416525492),(1327,8929296112644034846889),(1328,3481963),(1329,3615895137808806133786),(1330,1139548160517701813),(1331,1080963970489524271),(1332,1630362444843409455),(1333,3984830019282997207066),(1334,3416427),(1335,34458075586179676921987090),(1336,1013416029702013078),(1337,68009751991583458383241356),(1338,134704738697353),(1340,1711436585461579836),(1341,238054401105946),(1342,12885368887),(1343,133605361270938),(1344,1657393389933035568),(1345,1026944424931451097),(1346,7084252354570109820987),(1347,14094229639),(1348,1026942225169875094),(1349,1026942225169916054),(1350,1103507267595632840),(1351,360328654200455182),(1352,125359426838732),(1353,7084401006900703273116),(1354,1013430876397363357),(1355,12886417581),(1356,8412710711890152063111),(1357,1026944424931451080),(1358,65893319772167860855980058),(1359,8855306449626147848336),(1360,101167352119471),(1361,1094477526070509718),(1362,123709555318944),(1363,1094477526070542490),(1364,1130512370671730834),(1365,6752292045284460085382),(1366,127558517047335),(1367,9664618512),(1368,123709823721632),(1369,9335178534260622196953),(1370,1013397337668722827),(1371,3579082729848245289008),(1372,13577348635934797078569),(1373,133605361385622),(1374,333304857412976654),(1375,9335147007962980720844),(1376,14094508182),(1377,9298253512116429856951),(1378,8781519470032506200206),(1379,103916131229846),(1380,1089970077414260850),(1381,36271648728982117673140258),(1382,9224358428539813773469),(1383,1126020317460406426),(1384,6973675491067398676618),(1385,9335178534260957479085),(1386,27505276271260428319055886),(1387,3394610777814538117142),(1388,37781330205426611837419534),(1389,1013430876196315281),(1391,1292566082363932698),(1392,1126020867820241100),(1393,1441220604597829661),(1394,1080987620124303517),(1395,87971600752655),(1396,14093967383),(1397,1013429227398725752),(1398,563012080190840849),(1399,4169401060405654667278),(1400,1630371792168960074),(1401,76171181910646614504513590),(1402,1558296054712229917),(1403,76171219038349435975999696),(1404,3615976219646072799274),(1405,441403347124764714),(1406,16107069552),(1407,3579064711049407315990),(1408,3579064711049407315982),(1409,1288061931101593622),(1410,16309403835),(1411,1139544862452711644),(1412,12765709902292852490266),(1413,139104530219221),(1414,3579082731499056414746),(1415,986394431937814670),(1416,986376289995956366),(1417,436897547735875654),(1418,409871548636381201),(1419,1657386792527921249),(1420,1094500068474699926),(1421,193522167455817),(1422,1585333595798208537),(1423,1139516820946149533),(1424,1558330689328922698),(1425,29319845722916825340444701),(1426,8855301948225745174700),(1427,4612172457769041354808),(1428,8458383848191200402402953375744026),(1429,563012079788089361),(1430,1589839392301080632),(1431,12214345785),(1432,104577987070891935062900751),(1433,14497235079),(1434,2048241),(1435,14094360711),(1436,1504255606821888014),(1437,109413756493959),(1438,13577312604388260847663),(1439,4612208486017445355549),(1440,190771777732688),(1441,130307229155533),(1442,123159531110550),(1443,824256049930616982),(1444,72544330646805436428722225),(1445,1071980968544755881),(1446,138554908508349),(1447,37783212016548400826384464),(1448,14020088512500382269497),(1449,95669055742095),(1450,226505905635408),(1451,11584965138294637977631),(1452,87971601719431),(1453,138554640040137),(1454,360328654200455185),(1455,157786026147854),(1456,12765561280205473407007),(1457,1008922878858035398),(1458,133605159592083),(1459,8781695138456325701800),(1460,9298285046662287753426),(1461,123708481323054),(1462,1441218405574606873),(1463,184174707966032),(1464,436899746759131150),(1465,436899746356125713),(1466,1008922878858035335),(1467,436897547735842830),(1468,986403780672577675),(1469,123159598211216),(1470,1139544311555596466),(1471,1049444828667314345),(1472,4612194975768923226172),(1473,1418702609883824188),(1474,65893320078456071998587026),(1475,123708816728209),(1476,157232243359761),(1477,91282828253617200577249327),(1478,11806425149669825175577),(1479,360326455177199633),(1480,8929061901822569136274),(1481,1085498366040080493),(1482,1292583126337929242),(1483,1089973376687267975),(1484,8855509136346511917190),(1485,123617277192009961460531234),(1486,4612172457219889520669),(1487,37783101241492970613997585),(1488,508947441903681553),(1489,981886983818403975),(1490,940907276419107786865001332785),(1491,87971601760271),(1492,7342218522535402225678),(1493,157784281153592),(1494,2398346976348290105366),(1495,1085492869623152800),(1496,14496096279),(1497,623994322064325991253282250778),(1498,14020088508101262057501),(1499,14496743559),(1500,12323397906179002908752),(1501,9298262516568583315616),(1502,8966144560948903051468),(1503,1657393389933232208),(1504,1022614038431003756020789370922),(1505,940910601038799641240698101818),(1506,4169432579004432842800),(1507,292766964282376209),(1509,623995228906395309238591414428),(1510,9335178534260622196948),(1511,106115489857585),(1512,14094033031),(1513,1094498969097773234),(1514,14496194631),(1515,124829560377610395196285002),(1516,8855279415932480438384),(1517,901329760961728951386278281259),(1518,235851754438736),(1519,4612208489316651565116),(1520,15237983432987244101706),(1521,190221686366290),(1522,1504381501306388552),(1523,1089990971088339142),(1524,118757994520711),(1525,2028448957264014187361745860968463),(1526,1932097572630626384),(1527,98832305488410670100766730),(1528,1139536064882999453),(1529,2744641),(1530,15034163405),(1531,16175087817),(1532,16309428443),(1533,1080980472493310064),(1534,1085498367919333552),(1535,130857051807879),(1536,824252750724522122),(1537,4612231007314788229180),(1538,199567870754904),(1539,75566792792319196128297106),(1540,3579082725447916797974),(1541,1825580289944514897476308764278790),(1542,828762947488833683),(1543,14497013895),(1544,1094495670428213395),(1545,133055538405577),(1546,133055538462921),(1547,1441220604597854256),(1548,1661864000654606384),(1549,130855172120675),(1550,842273746773524627),(1551,102816619479187),(1552,37783101241499017525190685),(1553,37782510941183410327478320),(1554,8966144564247639269576),(1555,12766281925968196763674),(1556,9335178535360200933549),(1557,1288059732078313497),(1558,1126030213669077197),(1559,1080988167665213608),(1560,9224466514930870706330),(1561,1657393389933232225),(1562,100616723611694),(1563,1080988167665156142),(1564,237499880882190),(1565,101167352119342),(1567,819742003734659211),(1568,9224218816399394660499),(1569,1585335794821455960),(1570,75566276427611317466275994),(1571,10551947470165627813902),(1572,1589823999741927438),(1573,8265136760399987286172),(1574,52174511276858908223245567086349860904),(1576,1026942225639629000),(1577,1950108670390165526),(1578,133605159788691),(1579,1094495119531794579),(1581,851282596369686674),(1582,869298093987979421),(1583,1094477525197996179),(1584,14496686215),(1585,1630356946144419851),(1586,1089990971155439762),(1589,2028404386283927206967234424619014),(1590,76473487395724247935910060),(1591,4169432588351825379376),(1593,75566829690313690879967366),(1595,1026944424058912928),(1596,16309403867),(1597,16980492475),(1599,27808651491856697866313753),(1600,2974031),(1602,16980517051),(1603,123159866663112),(1604,12765561280206010277917),(1605,118760544723082),(1606,1071980967940710535),(1607,87421510336647),(1608,114859759342613425759461436),(1609,157240296595487),(1610,128108138799316),(1611,1441187618846277661),(1612,94018647244934),(1613,68010231737541454230691894),(1614,14020088505352482938909),(1615,4612194969170108440593),(1616,4464548965583463874585),(1617,1445681871819456526),(1618,123615100291544634567647238),(1619,1441220604597829685),(1620,1441220608355999797),(1621,117269494144196338226946082),(1622,4611978784841981575194),(1623,4169401058205691666463),(1624,1026944424931295389),(1625,16309428411),(1626,29319808829428677921341469),(1627,1441187618846318617),(1628,122105197422654854925770786),(1629,1139531114798727325),(1630,1099011915781652647),(1631,1126033512673779925),(1632,8781442908838572466311),(1633,8929061902373466005673),(1634,37782510941170765541007377),(1635,8892402596458196713614),(1636,8892402629996925550791),(1637,8892402596457726746766),(1638,1013397337870123150),(1639,193528878342232),(1640,1589821252104241226),(1641,3579082731499056414794),(1642,9224466514930870689962),(1643,106114483200145),(1644,1094478076094660755),(1646,8892402629995650326701),(1647,226505905635416),(1649,11585118278274758598685),(1650,1288079523287638030),(1652,9335079442422691332250),(1654,9224218816399797379226),(1655,1950085030084952078),(1656,2398346977998698528794),(1657,9298023808193931870364),(1658,9298023808193931911324),(1660,98416425255046),(1661,75566829861463123251609746),(1662,8781487944834846253198),(1663,133605831172274),(1664,131957301805227),(1665,16616688737389691836617105506075492358),(1666,8966135553747634798738),(1667,8117553796213009236106),(1668,101167352111254),(1671,102815075917971),(1672,1071976021816295590),(1673,87421308977176),(1676,869297544634957997),(1677,133605428519114),(1683,130857051480199),(1684,986391685037899935),(1685,14497161366),(1687,118759269515411),(1689,11806479192865622056977),(1690,1139531115805270173),(1692,11585118260681968443421),(1695,9335178522163913654445),(1697,8892402614602286325936),(1698,720663362090942603),(1699,86871082655759),(1700,1657386792259026961),(1701,4169256925423617695766),(1702,842261101920100502),(1703,8855274911783164182555),(1704,1504264404458881038),(1705,864777994169081871),(1706,12483190842),(1710,96768768688270),(1711,190770636734478),(1712,3394610781114079592462),(1713,71939498793112749145948328),(1715,810742502202261534),(1716,4612194969170712330254),(1717,4612194975218428936206),(1719,864790096045736000),(1721,9298285046662287532210),(1722,601696894284332867983982583872),(1723,1085464278964977830),(1725,7084391984856363483200),(1726,436899747496861710),(1727,1126002723596443818),(1728,1071958427885191337),(1731,824250002012627091),(1732,990912328102273178),(1734,9335151511560124850348),(1737,119853277724761),(1738,72846562326920966499369136),(1739,1026919682631073959),(1741,4612194978515957276719),(1742,183624549400646),(1743,183624549400590),(1744,87971601817747),(1747,96217939001479),(1748,1126020313701834890),(1749,824246152782233734),(1750,100617260753031),(1751,193520556769297),(1752,1067478471113646283),(1753,824246152782291087),(1755,109412078534791),(1757,52594139911488624389079174),(1761,9224218816399797379211),(1762,76170628652458287555674268),(1764,9335178535360401997996),(1765,9261116808148521705641),(1766,1135028616763613340),(1767,972892980448051346),(1768,1026944424327389329),(1769,1071953480082710663),(1770,8892141388779454971934),(1771,711635268088307742),(1773,9224218816401005437067),(1774,193521630584924),(1776,1071958978312134825),(1778,132506990543024),(1779,7490215850328657715346),(1780,132506722107568),(1781,8892357587952868196564),(1782,190221686366234),(1784,118761350127763),(1785,990912328639144093),(1786,131957033476281),(1794,1071953480082833547),(1797,76473561182720885484126380),(1799,8892199937224012447774),(1800,8892344068353730928655),(1802,842273746303697030),(1803,564568667813847565138505597096),(1804,8458230325794783856397525666996250),(1805,193521630584920),(1806,16779190447),(1807,9298285046662287491250),(1808,4612208486566060294173),(1810,1134986279256858705),(1811,8781717634463827353766),(1814,563009333156601885),(1815,132507124932784),(1817,101167351849095),(1818,1878069771674288188),(1819,824246703410618515),(1821,1094475325906346131),(1822,4929100957977402469016370397888576),(1823,8781442908837834277003),(1824,1080994767620604070),(1828,1008885488952279121),(1829,101167352135855),(1830,8117553796212875042955),(1831,98967590600824),(1832,190221619183642),(1833,199018182041642),(1835,8043492070650799120522),(1836,71937580309205586516566160),(1837,9335115474518849102011),(1838,1094478076094898346),(1840,1094477526137757865),(1841,1026944424931434653),(1843,124806650757288),(1844,8412557571359201657000),(1846,1089950282312196177),(1847,981870489063325789),(1848,15973703867),(1850,133605361385607),(1851,1012654900665982928595003260938),(1852,990912328102273181),(1853,1085463728873414798),(1854,619038935314314707081465405594),(1857,1094477526137757831),(1859,1139544861982556347),(1864,127555094233223),(1866,8781474434036232470663),(1870,8412557571909225906326),(1873,101167352037511),(1874,10604142622),(1876,86447493964088853303517215),(1877,101167352111263),(1879,131403183644810),(1881,133605361016971),(1882,19647258430254539801411598),(1883,98967590600728),(1884,1026919682631098536),(1886,981870484633411611),(1887,10552519480646496935950),(1889,1414163272303001647),(1890,123159932829771),(1891,414381197456826390),(1892,8892375602898583011496),(1893,1139516821147631786),(1894,16175194158),(1895,837769589873303595),(1897,27505239328232134907518993),(1898,711654509138894875),(1903,1982646),(1905,15033327712),(1907,14630674522),(1909,6862891406993494630427),(1910,27505239328232134907518990),(1914,4169401060402902851606),(1915,1504242962169978911),(1916,869298093987979409),(1918,720663361889624199),(1919,1441214007528095791),(1920,1441187618913443865),(1921,1621361843598065703),(1922,216198623187427350),(1923,10551947470166701629462),(1924,2398328957001978265617),(1926,27808651491857247890653210),(1927,6936696433977169379421),(1930,1013416029702013070),(1931,122408351372412926619615298),(1932,123315045737123898500644930),(1933,157240296464410),(1934,193528609906768),(1935,1094495670428459155),(1936,788217906391629969),(1937,224305204486150),(1938,21763284487978060213207046),(1939,62871485216827956612153484),(1941,71938170654565987691913382),(1942,1126006022265364637),(1943,9224385467181014687898),(1944,11806713413031996907576),(1945,227808473021317093269264859167),(1946,8892402627797767815313),(1947,1657386792259166225),(1948,940939006552386073971858432026),(1949,8781519470030828453931),(1950,1071953480082833423),(1951,1418650926796947470),(1952,18136064199188363872485390),(1953,14020088509750865256508),(1955,10588723865274370416666),(1959,9335137999114659856584),(1961,1085491220019667089),(1963,9335079445721628868768),(1964,133056477839526),(1965,1292559484488859662),(1966,7708172398800109184398200809152538),(1967,3394610770117956812826),(1969,1032566818966982759353070084122),(1970,1558296054712459295),(1971,297140067504077441804152619062),(1973,1139544311555612853),(1974,3357667735776761561102),(1975,13577348635934797013040),(1976,1585399018283606108),(1977,103916131229862),(1979,1288079525166833695),(1981,3357573160184586780703),(1983,131951059804241),(1984,8781483441235420299406),(1985,819741997224288271),(1986,157233317142550),(1987,8781474434036165386382),(1988,1982488),(1989,1876083),(1992,828762946549137542),(1993,864770297587687439),(1995,1558314197057232922),(1996,9298140877039728304144),(1997,8855419025868774957083),(1998,4169401060404111015983),(2000,414381195577761806),(2002,193528878342224),(2004,562999983280988174),(2006,792372905794208187097280798734),(2007,12215091228),(2008,1914091971288039472),(2010,1134992876057927741),(2012,6863008500583537827867),(2013,256735418551492639),(2014,36835720118286),(2015,122108185952827929656680482),(2018,1080962878159519856),(2019,12359732910583863271455),(2023,1026919682966642856),(2026,1288061931101593614),(2027,508956787752542225),(2028,9298167940976811344081),(2029,102262634831915),(2030,119858982232154),(2031,14631223386),(2033,9335178535360402038965),(2037,94909974836517942407921711),(2038,9298244511513506578601),(2039,1080966172666880043),(2041,86447494243346119557873678),(2042,16912924796),(2046,837756396002205711),(2049,12483739706),(2051,1855551773537435708),(2056,981883686357368922),(2062,981886981401468955),(2063,102261091672122),(2065,193523710959708),(2070,1134992876058189917),(2071,1585405616963985499),(2072,9298239962829606887517),(2077,86446239720610822038478870),(2078,124806851911818),(2079,193530153410652),(2081,9224218816400468467869),(2082,414381195577737230),(2090,9298285046662287794386),(2095,8854874055125128962070),(2102,1585405621930426465),(2105,1089950282312065105),(2109,16241524752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545722 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f213bca4d06e5 0x1f7a03ec1af0122 0x8ca193c7cd0cae 0xd8e1938b2f055e) (w 0x11dc3a589bb1295 0x28c4150900308f6 0xdc5e985a305aa 0x13b4207836313ca)) (q (w 0x47c03f84d3006a 0x6e46e286f1094a 0x1f42c48aa5036e 0x19dc337869f1b9a) (w 0x2440d78ab5001a 0x1114123899080fb 0x233c45182a105ab 0xd8e23d8a3b1c5e))) (q (q (w 0x309c1e6c50d0611 0x16c21ecc7b713f6 0x10d421584ed0c5a 0xd8c22fc4a50897) (w 0x1624378807f0b06 0x70c2a98d450aae 0x2440d78ab500fa 0x322a03ec6770d3e)) (q (w 0xa844de40918b4e 0x3e44ac8ebd07da 0x33e431d83e517a6 0x19bc01884eb0b46) (w 0x18b42dc41af8cee 0x74a1b1c69f09da 0x273c57b8583035e 0x6be337857d0d3e)))) (q (q (q (w 0x28b41198093107d 0xb7c4f28b2f1412 0x19dc2c18523035e 0x168c275863b0c7e) (w 0x15f434f89cf15ee 0xa84018866f19f2 0x159c5a186112006 0xc467c85a317a6)) (q (w 0x273c57b809106c6 0x1f42be866f0d3e 0x2edc0f841af8cee 0x18420f8c4ef096e) (w 0x28c05b82339c4e 0x7c401881af148a 0x24433b807d06c6 0x19bc34f89cf15ee))) (q (q (w 0x28b47fa40918afa 0x3eba05bcb2f1412 0xe8c75e86df1c32 0x24543f041af939a) (w 0x20fc46b88f90ada 0x2dc4f281d1035e 0x18fc07c89590ca6 0x41c67c863b17a6)) (q (w 0x79425b85ad09de 0x148c5228c8b079e 0x19dc03e866f0d3e 0x3af45d940b78122) (w 0x148c05b8583139a 0x2de048807d0cde 0x165c3a782230dd5 0x12a460b830f04be))))) (q (q (q (q (w 0x6be1ee86850986 0xdcc06f81e1184e 0x1edc1ec872506e2 0x1b7c487899f13f6) (w 0x28244e68ebd1d7e 0x19bc33b90030c2e 0x74463080a283c3 0x2dc03f81e113ca)) (q (w 0x1f433b85232006 0x177471640918122 0x203c45788bb016f 0x37b440941e1916a) (w 0x267c4fd8373073a 0x79675e83a30dbe 0x20c440280b71071 0x77c06f81ae816f))) (q (q (w 0x28241b983d906e2 0x243c39287b7133e 0x3af475f81af8dbe 0x1d5c7f941f1816e) (w 0x1fba12fc56d184e 0xd8e3ae86e71856 0xfb612081730acd 0x2cbc6e7827709a6)) (q (w 0x19bc50489cd1d7a 0x95a13bc00d0cee 0x5cc308826d059e 0x373c26985671686) (w 0x279212bc00d0afa 0x19bc34f825704ee 0x1c9451f42578cee 0x3afc36f890f0f6e)))) (q (q (q (w 0x19bc34f8a09139a 0xb3c2d38e0484ef 0x744091807509e6 0x1d600680070d3e) (w 0x1d44f2827704bd 0x19dc291825700fe 0x19bc34f89cf15ee 0x19dc03e90030afa)) (q (w 0xf6439340758122 0x2cbc6e783dd094e 0x2dc75e866f1412 0xf642868a5484af) (w 0x1ed41e6425f93f6 0xdcc38e87170eb6 0xe7404487c484ef 0x97c36f8ebf04ee))) (q (q (w 0x134c2b381730482 0x27940e88dcf094e 0x19dc337852304ae 0x5ce05b8ebd001a) (w 0x1b7c12f84a71b9d 0x3af40b9807f1d7e 0x343378523016e 0x9da0b9c66f1fea)) (q (w 0x95e25384d307da 0x20343d2813506c5 0x20ac441889d1156 0x19bc048807502e6) (w 0x214a03ac07d0cee 0x41c090875f1d8e 0x18c41e783488123 0x315404884ef13ba)))))) (q (q (q (q (q (w 0x1ed4648882c8123 0x1d744cc80430e5e 0x20f476a8ded073a 0x28fa0b9c831100a) (w 0x1c9436f87b71412 0x26b40e9425f921e 0x79412087a30e1e 0x1a7c52c810702e6)) (q (w 0x3b1c46b42778122 0x9dc0838363907e 0x1a7c4e78af714b2 0x1f403a857d0cde) (w 0x95c27742778a46 0x1fc0d783a3020e 0x185c2918a0903e2 0x2dc75e86770cde))) (q (q (w 0x95c02181e084af 0x24629180910cde 0x13bc2c186311381 0x2b5c37381071d52) (w 0x15b461384450eba 0x9dc048883f11ae 0x1d4337807d0a46 0x20ac78d8a588123)) (q (w 0x19bc34f8af70cee 0x95e33b88a30afa 0x95c5e180431131 0x1d744cc86e70f6a) (w 0x2274406813515ea 0x148c03a80911056 0x1d6337807d0cee 0x38441f289ff2075)))) (q (q (q (w 0x127c23d86770cde 0x29142d68bd28123 0x19dc34f8cf90146 0x95c0068dce84af) (w 0x102c54c80910b06 0x127c2778107154a 0x134c276840f1b9a 0x1d42c4866f1b8a)) (q (w 0x2b142c1425780fa 0x78423b807f0126 0x1b8c0d782410e8e 0x2dc75e83a303ca) (w 0x103c08381af86c6 0x148c30b869f0cde 0x2a9403e8257094a 0x13b4277858908f6))) (q (q (w 0x1d46e28dcd09a6 0x4d454e42578cde 0x9de415889d101a 0xb3c60b8d9d115d) (w 0xa5c3a387250542 0x1b8c48782410426 0x2441d181e50b06 0x11ec13b869f02e6)) (q (w 0x2e3c3f040918cee 0x127c048883f0ada 0x19dc23d82770cde 0x2440d784a48123) (w 0x103c083827704ae 0x11ec26984ed09de 0x1d42c48aa51b8a 0x1a7c30b85231b9a))))) (q (q (q (q (w 0x1d603e86770cde 0x273c048c9d91961 0x19bc34f81738afa 0x195c47741af80ea) (w 0x28ec12bc88f03cb 0x1d42a981af0b12 0x1f1c576882c835f 0x3b1c46742779072)) (q (w 0xf367638fde86c7 0x73413b8523020e 0x1f40d78075039e 0x223c08687fa879f) (w 0x2bcc52583dc87db 0x105465844a5872a 0x13cc29183cd07da 0x73c0e68277079e))) (q (q (w 0xf360d7807d00ea 0x112a1e7c1450a19 0x95c65844e18d3e 0x1d41e6858909c2) (w 0x7345d087e0879b 0x165e04487e089c3 0x162423d8dd108ea 0x143c3ac874709c2)) (q (w 0x235c47c8445028a 0xf34270c8f3107e 0x154c3378523035e 0x2420d7c07d00ea) (w 0x6bc80140919146 0x1d5c1e741af8cee 0x2246b043cd9236 0x20dc3ec8145088a)))) (q (q (q (w 0x11ec51d849f119e 0x18c40b985888c63 0x29e20b9c5530a46 0x2e243ed87d1072a) (w 0x1d744cc86e70f6a 0x41c27784a7079e 0x22ba344c1451d8e 0x1a243ea88d115da)) (q (w 0x148c0e781cd04ee 0x19bc03e807502e6 0x10c13b46898d3e 0x9de2a988371ba2) (w 0x401a22fc69f08bd 0x37b44598999072a 0x233c47381450086 0x162413b845f1ba2))) (q (q (w 0x155c2a985230d12 0x1f403a8173035e 0x5cc270869f0cde 0x1f4337869f0a46) (w 0x35a20b9c0750aa6 0x1f3c15f8089091a 0x6be0e781cd1132 0x22940d7844b0b11)) (q (w 0x22ac65884450122 0x5cc451882b113a 0x19bc34f807d00ea 0x41b44f440758cee) (w 0x1f660b872d130a 0xf74150871f0e4d 0x27941ca8b2f00fa 0x2461ca8ca080fb))))))) (q (q (q (q (q (q (w 0x1f40b9c11f14b1 0x273c57b866f0d3e 0x7040df869f0a46 0x1f633780750ac6) (w 0x1f40d7cb7b1fb1 0x19bc03a8563037e 0x1cbc798861080fb 0x142c35d875d0bb6)) (q (w 0x11e213bc3950d3e 0x112e4f989991662 0x1c943da8ba512ad 0x112a22fc3950d3e) (w 0x9dc22f84a7121a 0x27947ef8445165e 0x1f4291827782e6 0x19bc34f89cf15ee))) (q (q (w 0x2f4c5dd863a88bf 0x13bc2d18117006e 0x5cc33b866f09da 0x138632b87cc806f) (w 0x26ec4a5808b01ee 0x3f7c222850b0eba 0x5cc01b84a70c77 0xa8416785830a46)) (q (w 0x117c26a85f10c22 0x2bdc03e80750ac6 0xde337869f139e 0x5ce26a82df13b5) (w 0x9da195c2470655 0x273c57b803702e6 0x1d42b1869f0a46 0xcda01bc07d0cde)))) (q (q (q (w 0x134c50684ef022e 0xdc232855f16f6 0x1d42b1807d17d2 0x11145f040378cde) (w 0x1d842b988e280fb 0x238c2918e2500fa 0x2d944d2427791ae 0x9dc0df8a0d17d2)) (q (w 0x19bc03a8563006e 0x1d7411587de806f 0x27340a28b610f26 0x3f7c22289e913ca) (w 0x1d401b81d88457 0x3b1463f883283b3 0x273213bc88b0fee 0x1d844cc844516c2))) (q (q (w 0x9de7ef82772046 0xdc29181d90086 0x148c11541d980ea 0x20f404887e48457) (w 0x22ba048c833105a 0xcde46588d50f0e 0x41c048845f9d8e 0x283c457468994b2)) (q (w 0x1a2411546eb9062 0x273c57b80370a46 0x19bc34f8075035e 0x40441238eec8457) (w 0xb6e16d82a11c1e 0x351c16d819504ed 0x17c430882cf0b06 0x148c0ec822b09aa))))) (q (q (q (q (w 0x1d40d780370ac6 0x2ce20cac66f0d3e 0x1f8422280891f8e 0x654471883f11ae) (w 0xdc03a866f0a46 0x22540868ec6832b 0xe546018fdf1002 0x148c04889e513d2)) (q (w 0x1aca0d7c075006e 0x148c04841d9828a 0x2964083845e8457 0x1a7c4e78af70a46) (w 0xdc0d7822b0cde 0x76419b41af80ea 0x134c276840f0122 0x6bc23d84650abe))) (q (q (w 0xdc03a866f0a46 0x11945e9885a8123 0x399c0078bfd0f52 0x8f40b980110016) (w 0x38bc4dc85f11462 0xb7c66b88770396 0x1ec20b9c66f0d3e 0x160c23d855f05a2)) (q (w 0x13bc7bb857309a6 0x266408386e70ec2 0x11145b08ad70eba 0x244471883f11ae) (w 0x148c01b819502e6 0x19bc03a85630d3e 0x1f5c7248c9e806f 0x2d52048c8b111ba)))) (q (q (q (w 0x2447bf819580fa 0x22bc7bf8c9e835f 0x6bc46587d511a2 0x377403e8760835f) (w 0x1dcc42b822b8912 0x6fc5068be910a6 0x39245cf41af835e 0x22c446e87d7072a)) (q (w 0x1f603e900684ef 0x158c2918b65035d 0x6be03a866f006e 0xe545b089a314f1) (w 0x23744658ec51066 0x49c45a42db9162 0x2d843ae832f0e5e 0x122441c88911d8e))) (q (q (w 0xcde7ef8445032a 0x41c22fc75b0271 0x3b1c5b083950be3 0x122441c88b5028a) (w 0x25fa344c445032a 0x3774359c5dd072a 0x1a24387c8d1115e 0x1f219bc2db066e)) (q (w 0x6bc19b407d8912 0x6be03a80370a46 0x238c46b822b11f1 0x1d429181af066f) (w 0x9aa0d7c0370cde 0x35143eb858300fe 0x215c0a88a0d0de2 0xb4c7bf426b91ba)))))) (q (q (q (q (q (w 0x10c7ef42d38912 0xb4c389c1950d13 0x2d940e08be904d6 0x1fc79d858285a7) (w 0x1f5c4a38f770bae 0x1d645d086e714c2 0x17745b081450eba 0x23744658ec51066)) (q (w 0x11b416680c48e3f 0x3ddc2af807f0b06 0x13bc37384d3128e 0x3b1c5b081070eba) (w 0x12247bf88390396 0x148c0ca844508f6 0x122438947578ac6 0x1c7c291875711a2))) (q (q (w 0x158c34f852305a6 0x24c453c42d38cde 0x1e543da86030e27 0xb4c19b47578bba) (w 0x1d42918037035e 0x2fa442540378cde 0x6520d7c1bf141a 0x2d940d742d38916)) (q (w 0x1eb433641af8cee 0x15c428a876506b6 0x4fc53784fb0986 0x228430b8ded0a16) (w 0x16ec241847d088a 0x20ac0ca847b15ee 0x158c16987cf035e 0x148c03a889f113a)))) (q (q (q (w 0x1fbc337869f1146 0x15c209fc677006e 0x4fc4cc8761203e 0x148c44f884b007e) (w 0x4fe03a80370cee 0x2ccc253901f19a5 0x65633b8523088a 0x6be33b8c552005)) (q (w 0x22640d78195027d 0x19dc03a889f113a 0xb4c3e7413f806e 0x158c291813f02e6) (w 0xdc03a889f113a 0x229209fc6770cde 0x227c44e813f0456 0x19dc2918075006e))) (q (q (w 0x26643db8f38806f 0x4fe5e5830080eb 0x1c9409d89991bd9 0x3fd40cacc171f5e) (w 0x32c4150813f13ca 0x14142bd89cf0662 0x19bc34f85230af2 0x1f5a0d7c0370cee)) (q (w 0x36742258487037e 0x29bc3a780050822 0x5240a384c30952 0x1edc6f6850b0d0a) (w 0x1c9439389f31332 0xe5419882a1182e 0x2154458845108ca 0x157c47188d9117e))))) (q (q (q (q (w 0x148c22281af0ac6 0xdc26c869f0c2e 0x4fc44441af8cde 0x15ec46a8cb10cae) (w 0x6bc46588cf0a0a 0x6be33780370cee 0x2e242c182d10fa1 0x305c407882d19c6)) (q (w 0x22ea169ced50542 0x1ae41698821192e 0x37b43ae872f0dce 0x1f52169c2a11daa) (w 0x24b45c4858305a2 0x235c4578ebd04be 0x32c416982a11062 0x15e428289cf0662))) (q (q (w 0x1cbc60b425f8a46 0x2d84198875d0542 0x22c4762883308ca 0x97c2af88e31196) (w 0x136434f8523035e 0x37b20d7c66f006e 0x47c4cc81b7025e 0xb4e60b81950e4a)) (q (w 0x1bc408b811d0ee9 0xcde097813b036e 0x1cbc252811f0271 0xcdc6f6875d0eb6) (w 0xcde169839512c2 0x8ec2c1830114cd 0x29cc06280c9013a 0x11b416982a1066e)))) (q (q (q (w 0x316291856703c2 0x2c9a169c995024d 0x22cc3fd85dd06b6 0x155c6588bfb15d6) (w 0x15e426c8523018a 0x37b2062c57b0a0a 0x15b41ee83378eaa 0x200c6588a0906b6)) (q (w 0x31447988bb11fe 0x3272062c5050a46 0x17741ad881305a6 0x22bc46a87f51962) (w 0xb4e46788d711a2 0x19bc2828523018a 0x24e2062c0370cee 0x1cbc093834b0602))) (q (q (w 0x6fc1ca8a790f7e 0x238c04888b111ba 0x19bc29180c50ac6 0x2d240ca4091835e) (w 0x41c3ad82410272 0x3b1c5b08f0d00fe 0x2dc76a839503e2 0x117a062c44503c2)) (q (w 0x2d8408383ed072a 0x20dc1b188b3028a 0x111429180c51962 0x28241ad8f32818b) (w 0x23fc401883f1962 0x111406288f31176 0x141429182d30a46 0xdc337869f0c2e)))))))) (q (q (q (q (q (q (q (w 0x31416d88e2818b 0x19bc29181af0122 0x3f7c1bd8fae8123 0x157c2008506818b) (w 0x1ed453c8648832b 0x195c44741af9332 0x111476a8f0c83e3 0x4ec1ce8f0c85a7)) (q (w 0x3f7c208c44506f7 0x33bc3ae444b9f5e 0x15b43f08ded0116 0xe04123844b11ae) (w 0xa8416f82cf0b06 0x15ec4e783311962 0x1a7c29185790a0a 0x65401b86770cde))) (q (q (w 0x24401b84d90cde 0x112e49a81ae8703 0x3fd2062c043018a 0x316062845f8086) (w 0x32c4575804303e1 0x148c28280c50aae 0xb3477c40c589b2 0x29e47248583071a)) (q (w 0x29843da875714d2 0x7c62ee87591332 0x6dc08b811d04d5 0x7040f88ded025e) (w 0x158c47188cb11ba 0x19bc2918381018a 0x144a062c091006e 0xef41f28ebd0f46)))) (q (q (q (w 0x32c415082cf0b06 0x14142bd89cf0662 0x19dc337869f0af2 0x7c60628091006e) (w 0x2d840a283510fad 0x232c762883302e6 0x19bc29181f10ac6 0x3f7a0b9c0c50122)) (q (w 0x10c75e844b1bda 0x10c44b41f1816e 0x200c41f8ec7021a 0xfb20f8c1f111ae) (w 0x32c441b83630086 0x7c6291850503e2 0x5cc0f8871f11c5 0xdc337869f0a46))) (q (q (w 0x652048c0c50122 0x24401b84d90ad6 0x12242bb40918cde 0x16f2062cc23116a) (w 0x217447284c30bc2 0x29e47a186870446 0x5ce1ca830f024e 0x22d453c85dd1049)) (q (w 0x111428580c502e6 0x26643b6872f1bda 0x1d8c3db87610f82 0xe5418440c58ae2) (w 0x2fb43de4173915e 0x7c646881730912 0x3145b087931059 0x15c43b08999088a))))) (q (q (q (q (w 0x22c4c840c583e2 0x65626c819483e3 0x9ae4688f651071 0x266422288251bd9) (w 0x1c4c540430f8f82 0x1d9c3b18a1d0f6e 0xd8e32b888286a3 0x22a42bd866f027e)) (q (w 0x19dc45185051962 0xef626c85068703 0xe042af84010702 0x19bc048803709b2) (w 0x1e943aa83e08703 0x22a43f7880d06b6 0xa8464a88a31962 0x1a7c57b83310872))) (q (q (w 0xdc451890b09b2 0x19bc4558899113a 0x19dc1c080911056 0x2f0c4d187a487cb) (w 0xa6a1f6c8ab101a 0x1fc3b082a10d4a 0x2bbc6ee85770b06 0x398c44f84890ed2)) (q (w 0xf9445285dd07da 0x148c44c83811056 0x228c01b84f70d3e 0x2274222866f1156) (w 0xd8a01bc6770122 0xdc33b88a90086 0x24659a80378122 0x91c1bd8bc70f89)))) (q (q (q (w 0x10421c0c395088a 0xe545e343e5848e 0x91c16943ed848e 0x2225c39505a7) (w 0x6ac145821d066a 0x20145ab80931296 0x26ec37386b9102e 0x1d741bd83990736)) (q (w 0x11146f6824705a6 0x244a000c6171daa 0x1a8210ecf01021a 0x100c2af42d3806e) (w 0x91c5e3437b8802 0x130e6248572894b 0x3d7a28ac48b0116 0xb64669456b94a2))) (q (q (w 0x279408f84ef094e 0x22bc22288b91162 0x15e61a581268aef 0x16f61b8896f024d) (w 0x178624589931711 0x84c6078e050ba9 0x3b1c2f88dec8cdb 0xf3a2f8c14513d2)) (q (w 0xb92352c145133a 0x2bb43ef46f18b16 0x27943248af30cae 0xe042c1471386d6) (w 0xa940e181e11386 0xdac01b85230e26 0x4ec0d78dec8703 0x285431a4713872a)))))) (q (q (q (q (q (w 0x18d42538b808c6b 0x3ebc2a985570e3f 0x279432483950e26 0xe0604883808e27) (w 0xa92389c5230e25 0x1c4c1b58381038e 0x1c7a1c0c0370122 0x20b42a98557072a)) (q (w 0x148c1c080b71072 0x160a05bc091006e 0x112e22583819386 0x24c61a471f8a46) (w 0x13cc08381ab00fe 0x18dc2cc8cb1082a 0xdc434282e90c7e 0x90436f86b90f6a))) (q (q (w 0x1a941ec875d1332 0x155c31a84a7079e 0x148c1ca871f0aa6 0x5140d08091006e) (w 0x160c10d8c2e879f 0x1a041cd858b03c6 0x1ed45c085d314d2 0x1d644cc84a714c2)) (q (w 0x11142ee8ded0c6a 0x22d445c85530aae 0x51438983cf03c2 0x24401b8523016e) (w 0x1fd41ad8126816f 0x5cc46a87bf0e5e 0x24429180b7115e 0x27a403e8648816f)))) (q (q (q (w 0x21fc3c9827680fb 0xdac15289c3037e 0x9de1ca852300fa 0xf3e32f8663169d) (w 0x20e441e85dd0912 0x300c3b18f7087b3 0xb6c06283d9123a 0x158c30b839504ee)) (q (w 0x31213bc523006e 0x12242ee8577079e 0x9dc45888b51172 0x232a062c6170a46) (w 0x148c05b80c50e1e 0x2f3c54040b78122 0x1aec3ac838d143a 0x1624253847b0a16))) (q (q (w 0x154c2ab81cf0c6a 0x17742228b9d1f5e 0xdc29180430c92 0x2b2a062c0b70122) (w 0x10a4113866910ca 0x1ed42b785ff1502 0x177418787610f2a 0x19241cc839b0912)) (q (w 0x314021807d13d2 0x1a2405b80910a46 0x126c2c4407d816e 0x8042cc8e1e816f) (w 0x206c7f78410818b 0x103c60d422786d6 0x28746ce85d31866 0x1ed43dd89f30f82))))) (q (q (q (q (w 0x111453c85dd0912 0x29e44d18dec84ef 0xc3e50187be85b7 0x20e21ccc10d1de9) (w 0x24c2c1439b8bba 0x41c0d5883e879f 0x281c1a4807f1302 0x3fd4607821318aa)) (q (w 0x1ec1b8858305d2 0x3c3437386b90482 0x282461384450eba 0x235c1b585230ada) (w 0xf3441f41ab80fa 0x13cc7fa8107023e 0x32c431a8415094e 0x148c0d585530aae))) (q (q (w 0x1f446b88f3006e 0xf665a08b608357 0x148c0d5822b11c5 0x1f447c88bb11ae) (w 0x1f422f41ab8122 0x1774483407d8356 0xa9411382b1165e 0x270c2c18b3503c2)) (q (w 0x1f401b857b0a46 0x17cc12f41ab86d6 0x97c22581e084bf 0x1f401b85230356) (w 0x1edc59a81728357 0x204c1ad8ae30e4e 0x6ac46a87f5115e 0x239a0b9c0370a46)))) (q (q (q (w 0xe545c085b10be6 0x285445984a709ca 0x398c2cc859b119e 0x1f401b852302e6) (w 0x89c6108fae82e7 0x160c000813f166a 0x148c344836b1386 0xdc0b9807d0af6)) (q (w 0x12dc02182fc8003 0x80450a80c5027f 0x3147318000818b 0x1f41b5803702e6) (w 0x3160ca807c8003 0x38dc2f740018002 0x25540c581ba82e7 0x10c4f44195823e))) (q (q (w 0x7862ee8a688357 0x2bc2113c48911a1 0x2664613425f888a 0x28241ad83dd0e4a) (w 0x22ea152c56d0a46 0x23fc40182a508be 0x4479807d1cc6 0xe4c5e34001818a)) (q (w 0x1e8408f863a80fb 0x1054253858309e6 0x3160e386351386 0x129c1c087a10c75) (w 0x10ac4b184ed023e 0x26c406285891ba2 0x1554291809106d6 0x15644d889a90aa2))))))) (q (q (q (q (q (q (w 0x316000803706d6 0x171420a80bd0879 0x263c31881d3093a 0x26c44d485510a46) (w 0x401b836b0ab2 0xe4c77f40bd818a 0x201441688390e5e 0x3b5428683cd0eba)) (q (w 0x23441ad8d4a854b 0x23543fa88af1062 0x41c4e18583054a 0x18d420a84a709e6) (w 0x155429180c5017a 0x15644d889a90aa2 0x2f6000803706d6 0x16640fd859b16cd))) (q (q (w 0x3ebc13f89e8818b 0xe4c09c42a58c92 0x1d8481f88b1102a 0x4bc28689990eb6) (w 0x129c0ed809512aa 0x13bc4e18aab0baa 0x20245b282a5023e 0x4ec1c98f0c879b)) (q (w 0xe4c65087f48897 0x235445788131196 0x2f401b8523079a 0x8ac4f443cd8122) (w 0xd6c3fd422b8c92 0x236c47788b31f3a 0x160c20a8bf117f6 0x8ac08f89c309e6)))) (q (q (q (w 0x117e2ae855b0a46 0x1054279811f1fbd 0xdc22f88cf17e2 0x41e68091017a) (w 0x20cc1c985f0879b 0x40fa22fc8b1102a 0x9f676a845f04fa 0x261408381391fbd)) (q (w 0x3af42448ddd1812 0x232c41888d10726 0x24413e88af1026 0x9f61e680bd0a46) (w 0x13bc67d80eb0c79 0x2fc418c8ec688bf 0xc6629188db1066 0x129c18c856517c5))) (q (q (w 0x42ae855b0c6a 0x2f418cc523006e 0x9f6048827d079a 0xac42c185f70cd9) (w 0x287462a85910542 0x1db43b38fdf0e5e 0x232c46884891bba 0x24413e88d5115e)) (q (w 0x312a05ec523017a 0xd54355427d8802 0x15960908826879b 0x166450a813f0c6d) (w 0x3f7a09fc9a90402 0x10c291856d8456 0x2f4048836b027e 0x2bea2bbc0370002))))) (q (q (q (q (w 0x160c2d8cfdf048e 0x129c31b85f70b16 0x10ac08f84ed05fa 0x7243d38589170a) (w 0x10ae7f1836b16ca 0x2ccc31c80eb0245 0x162c2d845f189de 0x129c25b82fd0c6e)) (q (w 0xdac4e185830be2 0x9f421580431fc6 0x429180910aee 0xc6217ec037017a) (w 0x15641e289ab18ba 0x405e809105fa 0x2f40218fdf006e 0xc661528fde85fb))) (q (q (w 0xbf42cf89a90086 0x10ae00080bd0122 0x7245c2811f12d5 0xdac5b2842b04fa) (w 0xbf432680f9017a 0x17f423a45778002 0x91c5348093050e 0x192422289c30b06)) (q (w 0x26ec3a38a61139a 0x3b54286875d0eb2 0x100431a84a71fbe 0x2442bb842b0086) (w 0x192c05e80370a46 0x25aa215c00105fa 0xf3c6a845778382 0x273432484451386)))) (q (q (q (w 0x2f8c3ac87470356 0x189c2bb8bf71fbe 0x2f42918635094e 0x193407c864b006e) (w 0x10ac5f8855d0ab2 0x10c17e859f0002 0x167c20640bd817a 0x4fe2a88555027e)) (q (w 0x2f9205bc1d1016d 0x5240a38d5117de 0x208c6f684451b3a 0xbf62448be307f2) (w 0x141a215c5051351 0x10ac2bbc4d904fa 0xdc00080bd1362 0x1b4c2db45b186d6))) (q (q (w 0x10e42168bf70542 0x3144858bf10662 0x160c2f98247088a 0x17c64d8842a818b) (w 0x26422fec9451169 0x65403f8db31c92 0x17fc25788328bff 0x28142c182b1048e)) (q (w 0x3b144f486570172 0x10b447080370c2e 0x22c446e8bf10872 0x156404880bd11b6) (w 0x17622ffc0010b62 0x1cd4353820303be 0x7439e8149028e 0x24245f28ded07ea)))))) (q (q (q (q (q (w 0x1d844f989990f82 0x11142448aef0ade 0xdb44eb401d8c92 0x3dfc586856f156e) (w 0x1fc6d984a70f42 0x148c08f81951512 0x3ddc17e826a828f 0x1d8437389f31332)) (q (w 0x148c0a385710eda 0x1fc0ca8d52828f 0x51c45a844515de 0x7405c8a050b06) (w 0x101420d8439085a 0xdc30b85230a0e 0x24405e84d909ee 0x42d8855d0ab2))) (q (q (w 0x28147ef41478bfe 0x1fd41ad8f9d0b06 0x23445f88439085a 0x233c46a88af1196) (w 0x2442d88559028e 0x51e05e80010a46 0x4fa0a4cb2f07c1 0x51c2bb813f8a0a)) (q (w 0xdc1b58001017a 0xdc09f81aa832b 0x40a380bd06d6 0x387402180c4827f) (w 0x51c0008195017a 0x185c00e40c5806e 0x2fc420d80c50086 0x148c0ca83c51396)))) (q (q (q (w 0x51c05e84f7006e 0x51a000c13f0002 0x133a000c0010d12 0x162c12f401d826a) (w 0x1ed425387c116d2 0x22941d38bc31702 0x2f6455880d1132 0x3fd43248bb51f5d)) (q (w 0x2cbc1ee87270f6e 0x195c7da40c593ca 0x148c06289e51936 0x2b8c5948726818b) (w 0x1ff441c8f9b06b6 0xd8209fc8f71036 0x1a1c097839b0126 0xf7c39387b71652))) (q (q (w 0x3aa209fc13f0562 0x51e410883f08ae 0x203c416813505b5 0x4fe0a3813f116a) (w 0x4fc1c68ddb1cb9 0x303c17b82a713aa 0xd42b380c518aa 0x148c00080bd1386)) (q (w 0x6566e68563006e 0x343c555811f1085 0x96454b806c84d7 0xe1c0b8805903ce) (w 0x9ac09f838d1cba 0xd42b380c505ee 0x148c00080bd1386 0x6542bd8dcd006e))))) (q (q (q (q (w 0xb4a05ec5630122 0x218c28184ed0b52 0x158c01b80bd09a6 0xa841a58aa0817b) (w 0xd41ef83dd1fbe 0x1cbc2b18dcd1dfe 0x204c1d383090f7e 0x234429188af11ae)) (q (w 0xd8a05ec0bd0122 0x2f400088a900ce 0x13b42d482e4818b 0x5f47eb84e0827f) (w 0x51c3248faf139a 0xd429181c903a2 0x37342b180371386 0x134c281813e806b))) (q (q (w 0x29e41c68dc2828f 0x1f0408e87b503d6 0x162c2d48af109ea 0x35fa0becd0f16d2) (w 0x25ac1f785d70482 0x1d640cac38d14c2 0x5f4253850b1702 0x3fd432485dd088a)) (q (w 0xf9c01a81470a46 0x51e2b180370d42 0x2bd43ac8195035d 0x3ebc4e685dd088a) (w 0xd40a38ff50c92 0x24401b852307ce 0x3f7a01ac0bd018a 0xd605e803500ce)))) (q (q (q (w 0x7c2033c1351855 0x1f4422280bd891a 0x24fa062c7a1116a 0x27544ee41478296) (w 0x265477f414b823e 0x656222851482fb 0x6be179824f0f51 0x3fb2169cdf11b9d)) (q (w 0x31ca172c5f303ee 0x21406e42f388b6 0x11d42858ded008a 0x15cc3b089f31332) (w 0x1f1c042c4450916 0x2dca06ec82f1046 0x37419382fd888a 0x6bc1c340dd93d2))) (q (q (w 0x95450841af8712 0x46456182a7152e 0x84c6d6834910f6 0x85466042a785ee) (w 0xa9e1538fde8613 0xbdc1b0812f0f65 0x1f5c41980dd055e 0x1f421b0cd471162)) (q (w 0x129c5d44363832a 0x2a8a1b6c4ef09e6 0x79a1f3c2170242 0x3974618805902ae) (w 0x115c1c68c0288af 0x227446a8fdf07ce 0x1a0455c81e2899f 0x287453087b504be))))))))) (q (q (q (q (q (q (q (q (w 0x142c1d287591332 0x78e2ee84451702 0x154c2ab8e630c69 0x1ed43348c3289c3) (w 0x1e243e089850f2a 0x97a2abc4890bba 0x138444f85570de2 0x229445481e3094e)) (q (w 0x148c45188ab1132 0x1d64530825e8ac7 0x3fd4222850b0c92 0x159e25385230b16) (w 0x22cc47381e311dd 0x1c941ed80c483c7 0x1e846a38287124e 0xd2c592823b1452))) (q (q (w 0xe2c00782411cc2 0xecc1db81910b06 0x284c22b815b071a 0x13cc2b383e7023e) (w 0x32c427084150c66 0x3164e185991cc6 0x2794143892f0291 0xe243d08d470482)) (q (w 0x6440c581c3039a 0x351c1208f6c89c3 0x3ad22b3cced0712 0x17c03f89e5165e) (w 0x159c1c6819306ee 0x56c10c81f91c3e 0x16d41028c8b005e 0x11ec6e884350f42)))) (q (q (q (w 0x270c2c184e10b12 0x105427980c50aa6 0x3fd40f18e631962 0x3145b484a70a46) (w 0x3e422b41938aa6 0x64c0f1c3e713de 0x9b401140c5818a 0x62c75780dd03ee)) (q (w 0xe1c1c2815b02a6 0x372011c17b0a46 0xe2c5a981b90182 0x8c0c683b70322) (w 0x18cc2af846508da 0x148c350813f09a6 0x3141bd89c302f6 0xd404881010ac6))) (q (q (w 0x27d2011c0370002 0xef401140c1888a 0x4042b180c506f6 0xdc00080350122) (w 0xd8452183628047 0x28a42c187a11a8e 0x9ac592823b0482 0x284c43d8aa71cce)) (q (w 0x6341d983b70322 0x115c2d485ab071a 0x8c17b83e7160a 0x3144e1817b0a46) (w 0xd404881010ac6 0x8aa011c0370002 0x218c0f180dd8a0e 0x158c062837b0046))))) (q (q (q (q (w 0xd400080370a46 0x16e2011c0910202 0x3162fb8419042a 0x253c0ab81e70709) (w 0x4fe22d82f30203 0x373c169800d0f91 0x5f60be8a78831b 0xf82080c15b0201)) (q (w 0x26bc1b14193865a 0x4347c241e38ae6 0x9ae0498d9e8433 0x3f7a179c5651fb9) (w 0xec21e436188ae 0x11ec24685c90faa 0xecc1db87832022 0xac41798361071a))) (q (q (w 0x32c420a82a710e6 0x235c46785231cc6 0xee46a88d1115e 0x148c01d84cf1195) (w 0x8c457889d11ae 0x24401a8001006e 0x16241b38e168047 0x95c11a85531cc6)) (q (w 0x400c1d783f107de 0xee0e780431386 0x1bf4425803f0499 0x2da40628779096e) (w 0x162c101826110c6 0x9dc2ab8af10bae 0x22a444f84450bba 0x185c29188ab114a)))) (q (q (q (w 0x2dfa126c5f70506 0x8542db85cb058e 0x9341d7813f0832 0x400a09fc03b0bee) (w 0x1ae44f858300d6 0xe1c31983bd0319 0x218c06e418d875e 0x3cb40808523031a)) (q (w 0x4fc03583af08ae 0x4048803b06f6 0x37601a8023006e 0xdec1de85230455) (w 0x4fc000806b07ce 0x8c01a803b06f6 0x37401b80010122 0x79a011c0230d12))) (q (q (w 0x137c171403584aa 0xd347ce403b89a6 0x376000900280d7 0x4112080cf9d0701) (w 0x3e84407413f8126 0x1d743978148831b 0x1114158824d8a16 0x195c46a88b911ee)) (q (w 0x7942158635094e 0x2442a885550a46 0xdc01189c30b06 0x18d4253824c83cb) (w 0x2244222842b0562 0x794444888f110a 0xdc29189c30b06 0x24401185510aaa)))))) (q (q (q (q (q (w 0x126c0e385888123 0x22415f8a0e83cb 0x98665980dc849b 0x148c7ef83bd0455) (w 0x246130809104fa 0xa12115c9c310d5 0x18d44938439155a 0x52431586290e4a)) (q (w 0x90468089611d0e 0x33b41c48387037e 0x160c20a83bb02a6 0x3eec7ce42619386) (w 0x195c47b883d0562 0x148c659826113ce 0x2fc42ac855b0aba 0x8c04883bb1396))) (q (q (w 0xdc06e89c30b06 0x12241f58cae854f 0x32cc13088911052 0x222444a888b088a) (w 0x15744e18583054e 0x272c5f885590ab6 0x24401b80dd0776 0x3462048c9e50046)) (q (w 0x9861d88dc91356 0x98432585070ad9 0x272c29189a9166a 0x8c06e80910762) (w 0x2a7c4b542a7806e 0xe1a179c1c9058f 0x984091862b02e2 0x13cc25b82f30762)))) (q (q (q (w 0x10544e18b350c6a 0x100454880b70806 0xa9c13e83b11396 0x8c04880dd006e) (w 0x10e454385b4816f 0x18ac4da82d30246 0x62c66c83870c52 0xec4130864d12d6)) (q (w 0x2cd420a85590f4e 0xec44e58bf11e5a 0x8c01b8091016e 0x3f5c419409181ba) (w 0x232c40a88dd0fae 0x2adc0f188ae816f 0x51a06ec7a11efe 0x270c31a8583094e))) (q (q (w 0x226422287ef06b6 0x17c459a88a51152 0x51e29185550aa2 0x136420784a716c5) (w 0x26645eb89090a16 0x22946ee876113e6 0x227c2228523166a 0x8c01b814704fa)) (q (w 0x4020a3c001113a 0x2cd445287ef06b6 0x156444f88991152 0x401b8523028e) (w 0x159464c40018046 0x26a42158c311cba 0x266c4f7859f01f2 0x11146af850a8203))))) (q (q (q (q (w 0x37446a387a10dd6 0x399c11d843d08f6 0xd2c54b8d8d076a 0x189c43d8583020e) (w 0x31540a584f3094e 0x105431a85ab0b42 0x17cc4d4842b07ce 0x155408085990bee)) (q (w 0xec01180370a46 0x4060008091160a 0x9640a3ca971d05 0x30c402c8e5c82e3) (w 0x3740f18d928317 0x32405b8f7f0f42 0x21ec11a823b03ae 0xed41dc8cbd001e))) (q (q (w 0x160c0c5838d0d22 0x270c1f3814b0baa 0x2c1417b80230a46 0x158423684650812) (w 0x40808cb30076 0x40405c80370122 0x5c201dc091006e 0x115c72e818b1b5a)) (q (w 0x417b803b0776 0x10c0488023006e 0x196447d40018122 0x398c60a40238cae) (w 0x4640f340379962 0x20f201dc3491b5a 0xba451c40418082 0x84c68483490696)))) (q (q (q (w 0x2de0148e948123 0x2e60d2891b1dd5 0x2e2a064c0890351 0x17dc47a887d0566) (w 0x283a06ec0ad0be6 0x3eec158893f0dfe 0x28e2080c0930562 0x23f20b8c333065e)) (q (w 0x2ec423b41d78ce6 0x22415f897c83c7 0xa9e33989c284fb 0x6dc07880530ee1) (w 0x151401b42d38376 0x1cea179c8eb006f 0x3121b0c4fb09fe 0x6fc58843638b1a))) (q (q (w 0x14f4294881d11a6 0xdde294819486cf 0xef64a38911024d 0xfbe1a582a11875) (w 0xfc615082b31875 0xf7c77f83ef07b9 0x10d62c6897a87df 0x34ba21ec1070191)) (q (w 0xa5c3b8803b0232 0x116e01188931c0a 0x84c43e81750511 0x11960118893040a) (w 0xa1c236c5cf08e9 0x27cc50e860302ea 0x39b4392872b124e 0x1a32267c7dd057e))))))) (q (q (q (q (q (q (w 0x10d42c144e18b1a 0x8f427088f5099e 0x47c1a38043116e 0x27b221ac0231126) (w 0x119443e81c7174e 0x10c45b82050426 0x11960118893023e 0x15460e38d870bdd)) (q (w 0xd1c18a843506d1 0x249c23283490aa2 0x1ffc1ad83e10e4a 0x224c02188b7023e) (w 0x358a21ac8fb0046 0x138454b83150b8e 0x17cc1098eab0692 0xafc15788f50b06))) (q (q (w 0x47c02188b711d6 0x119615080231126 0x16bc2d38d9511e9 0x13bc27a82b10a06) (w 0x25442a882d310fa 0x11943ee81c70bd6 0x10c45b88eb0542 0x11960118893023e)) (q (w 0x17bc71b8d0f1415 0x84c30e44e1838e 0xa022a8c0091b0e 0x15443b885bf02d2) (w 0x47c0dd81b700a6 0x22dc232843509c2 0xa0601188930086 0x21f459a84cf11e9)))) (q (q (q (w 0x23f41f082a70ce6 0x282c3ff83a706b6 0x138414081c3103a 0x22dc47d8465086a) (w 0xa0601188930086 0x2a5c734821b040d 0x1ab41a383490dee 0xa241438047040a)) (q (w 0x42c4878927034e 0x3c2439281070212 0xa9e04382af07c2 0x39a421ac58d1695) (w 0x17dc6848349152e 0x1fc50744658426 0x381412a82a1140e 0x41c09081190ee2))) (q (q (w 0x160c2fb821308ca 0x23ac3ff835b054e 0x22dc47d8861118a 0x20ec01188930086) (w 0x3caa153d07b0502 0xa842c18aa10426 0x1c9406e83e1144a 0x229c371890f0e06)) (q (w 0x10c45b87ff06b6 0x37647d80231126 0x341b480a31f01 0xd245c883150012) (w 0x11962fb82131a12 0x21c15780d11449 0xa0441d846510fa 0x22dc3ff835b114e))))) (q (q (q (q (w 0x23ec01188930086 0xa9c06e843d20f6 0x346140883b20f6 0xa841588f3511e9) (w 0x16bc2d38093144e 0xd6c140883b01a2 0x81447d8043116e 0x8c449821310fa)) (q (w 0x2aa438b827a81bb 0x2ac571800d0e4a 0x179440e80c311fa 0x2cd46f28b8708de) (w 0x20ec15082b111ea 0x10c45b835b0502 0x84c43e821711f6 0x374454880231126))) (q (q (w 0x8c447580d10a06 0x1ffc06e84f30a0a 0x3740498a2681bb 0x1ffc1ad82811076) (w 0x81447d8043116e 0x8c449821310fa 0x1341c18a0a81bb 0xe3406380c3039a)) (q (w 0xe0c0e68a0a818f 0x31c025805314e6 0x127c1ee8231071a 0x90447a8725093a) (w 0x250c15082b1121e 0x1dc40498a270352 0x3740838119067e 0x84c10b820f10fa)))) (q (q (q (w 0xa0441d80d1040a 0x10c45b87ff06b6 0x31e47d80231126 0xf7457181d71415) (w 0x19e445340dd903a 0x69c672813311a6 0x207406e8725121e 0x22dc1ad82811076)) (q (w 0x23ec01188930086 0x7341798bae81bb 0x3444758b3501ba 0xbcc2c341d78ffe) (w 0x34aa118c0d1039a 0x41c4698a9b0a0a 0x20ec47581a919ca 0x24fc1c0427b8502))) (q (q (w 0x224c02188b706b6 0x104a153c8fb0046 0x11d423c82f3890a 0x1abc28f8741087e) (w 0x354098810b11a6 0x6a4672827b025e 0x1c9448789f3034e 0x8c440e80dd054e)) (q (w 0x20ec3ff8861118a 0x3760eb88f50502 0x27cc098c1e30351 0x17dc22d4231921e) (w 0x8c4392893f0b06 0x374405d850318c2 0x75c47a80dd08f6 0x20ec06888eb00fe)))))) (q (q (q (q (q (w 0x22dc3ff835b0502 0x23ec01188930086 0x17dc14e40bb818e 0xf8449f82a10b06) (w 0x374428182310e4a 0x75c06e88f508f6 0xa0441d80d111d6 0x10c45b87ff06b6)) (q (w 0x31c47d80231126 0xb4405f40dd8176 0x160c2fb8f87053a 0x31c05d80dd0126) (w 0xa0441d80231126 0xac445b40bb81a2 0x237c0118893004a 0x12fc53740258176))) (q (q (w 0x23ec28087fe818f 0x11da068c0bb11be 0x17a403740dd8126 0x224c02188b680df) (w 0x4643b841d78046 0x9ee4fe8d508463 0x1aba118c1210461 0x17d466342818212)) (q (w 0xcfe0af8e7c854f 0x283a209c2351985 0x41c41d87ff06b6 0x23ec0eb8d091d56) (w 0xa5c1508a0700fe 0x8c44982130bee 0x47c507883a88b7 0x75c0118893020e)))) (q (q (q (w 0x1cb43318bdc88cb 0x1f7424883e1178a 0x2b2416282c311ea 0x11941a48235062a) (w 0x1fc150845b0696 0x2ec46f8a07052e 0x84c2fb88fb03ae 0x23f222dc0231126)) (q (w 0xe54237c19d17e2 0x39407788791416 0x229c5c8858d06de 0x23ac127827104de) (w 0x116c12085f703ae 0x224c109834905d2 0x10d4564436f8046 0x17dc392871706de))) (q (q (w 0x84c1a38349062a 0x10d21b7c0231126 0x224c10983470bee 0x21e423744358046) (w 0x163409380e501de 0x9c44538b911416 0xe3421a8ac9049e 0x75c475836f07ba)) (q (w 0xc541a5845b0bee 0x224c10983470692 0xb443ee40e58046 0xd6c5078c2f0112) (w 0x1ffc209858d0542 0x47c12a8e051076 0x116c07281070462 0x224c47d85f70426))))) (q (q (q (q (w 0x6a2072c1d70046 0x47c41d42319eb6 0x1ffa1b7c0231126 0x87c142441386ae) (w 0x394049887c886b 0x13ec7b3445b86de 0x114c28084ff08df 0x114e23a85750ae6)) (q (w 0x32e2237c50108dd 0x2db423281290622 0x75c43086fb06b6 0x1b8436780e510fa) (w 0x120c23e846f0e4a 0x1d1c487876108a6 0xdbc08381a90dc6 0x2ec46f87ff08b6))) (q (q (w 0x119647488c50046 0x1334094835b11f5 0x11bc2b884650e72 0x23a4229848308fa) (w 0x75c05d88df118a 0x1b8436780230ffe 0x243c3b086e30e8e 0xdbc083845b0352)) (q (w 0x7c10f8d0286df 0xa2414380d5008e 0x1b9c4dd81a9034e 0xf7c04984538616) (w 0x218446288e907c2 0x1cbc072887d03ae 0x2ec46f85750eda 0x4b4211803888b7)))) (q (q (q (w 0x44c1a983dd0622 0x1435e8cab0d96 0x35401080490d46 0x3e1406e8475034e) (w 0x116c15782a90126 0x1cbc37386d113e6 0x23a42ba876d0ec2 0x237c0118861118a)) (q (w 0x39443e81d70176 0x149460285d68073 0x1e4439d844508aa 0x11f424186af1816) (w 0xfc56982588227 0x904145801f0226 0x229c47e86730712 0x23a41c783a1073e))) (q (q (w 0x2ec46f8861118a 0xa8c04980390bf2 0x3544dd812f03ae 0x39443e86e71f0a) (w 0x81c1454113871a 0x26ec04986ad008e 0x1bcc3738f8501aa 0x4b408587fe825b)) (q (w 0xf740898cb91956 0x8c43088c511d2 0x1b9c7c281d70552 0x300a089c0e510fa) (w 0x12747a7412d9e32 0x17cc09688fd0c22 0x237c46288e911d6 0xa2a096c1d70176)))))))) (q (q (q (q (w 0x42c356804710be 0x1c5425e812d06ba 0x32e435886e90e72 0x224c43088c511d2) (w 0xaa4150836f0046 0x354072887d0546 0x4b60eb83d70696 0x44c09683530ffd)) (q (w 0x75c4dd86e71f0a 0x21f4049907308f6 0xe423e848301ca 0x3efa089c0bb11be) (w 0x171c25e8ac90e72 0x184c2f385e5081a 0x23f4096c611093a 0x15c447d85f3106a))) (q (q (w 0x23a447581130eda 0x21f40eb8861118a 0x120c839847b01ca 0x2ec46f803908fa) (w 0x23ac09641138542 0x75c43088c511d2 0x17cc15080e510fa 0xd5432385c0825b)) (q (w 0x3c6478b86b10efe 0x23a447d812d11fa 0x2ec46f8861118a 0x21f415182a90bf2) (w 0xf5e2b881d701ca 0x1ca439687ad130a 0x120c839847b0226 0x2ec46f803908fa)))) (q (q (w 0x1eb43b083d68227 0x44c0d386e1121e 0x21f4049907308f6 0xe423e848301ca) (w 0xea2089c0bb11be 0x1ac43bc853b1436 0xc2c33e80bb11be 0xf841ef84530f16)) (w 0x2184072887d03ae 0x1d4c8e9118a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16309264602),(1,36271648783038509220282407),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(13,91284746309640615218200616),(14,414381195577761809),(17,1982519),(18,1089933789570146351),(26,842269349062525062),(27,1089996469250531485),(28,1089933787892678687),(29,6752310067930112245898),(32,76170591614823062465085490),(33,1581239),(49,1360113478899417105),(51,10551947467966604615705),(53,34155733486830477375823897),(54,102816686727315),(55,72845898136035275971076235),(57,626473225306158197038409457805),(58,1032566818966982759353069953050),(59,16980533489),(60,589328374371474593181169139854),(61,1135009369000632363),(62,2398342467801598631953),(66,1967621540026938168771480297635857),(72,55314813283370765346365466),(83,133605831172277),(84,1139516821147566234),(87,133603951558803),(90,8892402600856377434251),(91,8781474434036232544391),(92,10552375365460568563734),(93,16242188402),(94,4169297453422217609233),(95,1090003067192279206),(96,508960090314440718),(98,15168036999),(99,34458075608697675058839570),(100,157232243326993),(104,16241279065),(109,37782326473739374294351901),(110,1504246260704862239),(112,66498742218955219549765772),(113,10067058771),(114,16241778802),(115,134706416222358),(121,8929174493463661822102),(123,79172890648591),(124,16443482301),(125,120411020255379),(126,8117409665079062012051),(127,4169401058203879596054),(128,508942495712141343),(137,8929309561863688036383),(146,1094475876803010707),(147,1441220604597854264),(150,5132048865548341871712399933374513),(152,12323713189484033204238),(156,129361814882671981649944602),(159,414381196651520026),(160,117570471193471488694116358),(163,8965982413767916757127),(164,175934074789936),(165,75566829685807892564951174),(184,2398346977999168159767),(185,824246703410618513),(186,1089950282311655439),(190,4612194975767178215471),(194,8781487945385206186150),(195,1135026960918650973),(197,9224466514930870706315),(198,58034195140034395558371342),(201,1441187618577842215),(202,436899747497107473),(204,601707171482019217629267410998),(205,100616052662426),(207,9298140900131283918875),(209,3357667726429704601614),(213,15033966688),(215,619043470298793803329509327002),(235,16241279040),(236,3394610781113811427359),(240,13356005721447651041327),(241,1504321028166443022),(242,1013428676904345745),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,18942837739919233370488918268981927970),(247,14905419600110310195234),(248,2951812344557387202577),(249,95117554827398),(250,99515601338502),(257,23757471843),(259,1324087979945549830),(260,1085468127255675049),(268,1288059733152096281),(270,2398346975798534291481),(275,1080983763846643793),(277,137451167727662),(280,1771099123350428106766),(281,72846562218811482409656486),(283,3579078226249758760989),(289,247607957051772772851671777286),(294,4169256925422543880209),(297,710612040293240458206698004494),(299,1876150),(300,95669055742090),(301,864793395453059210),(303,1630371792168960091),(304,76473782561672413503250614),(307,25942769225122153660684405521167855167062856146970),(309,1504252308689903647),(315,71935698462048953664495676),(316,6752224489640446550161),(317,1292595221972467726),(318,4169256927621567135761),(319,508960090314203165),(320,1012654900665982928595003195398),(330,833262149740863630),(338,8855446061763143622715),(339,1085463729074946190),(341,986376289995858059),(347,123616834470152191827386402),(349,981871590654828571),(352,9298244506019237175515),(355,72542670466866999551328400),(361,73147797333347532121620594),(362,3357667741824142663694),(363,8892357563211104788625),(364,864757655418904640),(365,4612194975768923045914),(366,136128068075627420567365118791552516448262),(369,1099011913835569335),(370,138554639777961),(373,11289920813158069854226),(377,1468235606366150662),(382,436899747496976401),(383,1089971177462849682),(384,101167351988383),(387,8043492070650060669041),(388,1071953480082661511),(390,6715331001493094449206),(391,1715904447336759322),(393,128150416794022560659816468),(395,1139548159779283101),(396,8855446081556098285627),(403,12214992912),(405,4611978784842451386415),(408,8892402621749917253808),(411,176477791019034),(412,5132051337498636936644635561001099),(415,619038936494924349344346079389),(423,11806735941475494232111),(424,106694824744848143994814544),(428,8194885798074592952549515871928349),(432,123314123386405014953541657),(433,16241778823),(434,105565330604089),(435,599211039165649095810855215197),(438,7969669030370274263054),(439,16241582194),(443,563003285842550801),(445,1135030266232520905),(446,492781045625923431179978795976795195916302),(447,76471457997153916479946886),(448,2048046),(459,2398346971951317467174),(460,34155733486824979280683033),(461,1080950780377014302),(465,10552519480646496935958),(468,3568463637731683026982419971990475445266276366),(478,37782289463144991978414094),(479,36574175444400738629328943),(480,1837513182952955910),(481,1661890389269217327),(483,9335178535359059763357),(484,9335178530961013186717),(486,960678044181140015910979174434),(487,11677196303),(488,41874454786647334155798229902417960974),(492,29319845736435871566487583),(497,37783101236981124045185041),(498,4612100399624844861469),(499,133603213631623),(500,1360119526280519697),(501,4464621021529241034799),(502,562985691509022737),(503,1441252493656334396),(504,828762944333815825),(511,14794739153262386675778),(520,4612100399624844820509),(521,1089933786348986409),(533,1139536065151607001),(535,133606300934345),(536,16242311280),(537,133605361328329),(538,11142090152090762821673),(539,7708172398803540427430645098569757),(542,157240296464401),(544,554663027599154536958686216209),(545,1071980968410489001),(549,27808651491859996669722653),(553,71946493676245460195525294270208794638),(555,75566829690313692826280070),(559,75566829861466423397138614),(565,14094090329),(566,1504262204294520846),(583,13578388967448719925321),(587,1085492868750647441),(590,132504641470609),(594,292766965087723537),(596,1522279351851835410),(599,4206267508811085766687),(600,133605428519125),(605,986388934379659398),(609,3579082725450802405390),(610,16107044919),(612,1585331396774953045),(613,4612122915974116999197),(618,1085473624679514269),(619,1585329197751689245),(621,8080381054647694049400),(649,1771099123350428139534),(650,436899746356256785),(662,4612194975218026373149),(669,123314123386407213708361757),(675,1139536064883155144),(693,460566287314947657519390482458),(700,1441253593973268539),(705,1425454),(710,1982691),(711,16443400371),(712,111232981865750740874043440),(715,1134986279256317967),(722,8929061901822166556829),(734,37781330209935160945033242),(737,1621361843598065704),(744,1139548160987406514),(746,864791743568101510),(752,436899743470403601),(753,13429788193594314162220),(757,824246703410520199),(758,97318457401482),(759,824246703410528401),(765,14094090375),(766,8855301932278463569979),(771,8043618171438351753274),(772,8043645193034236928064),(780,4612203982417885093917),(784,9335178535360402260172),(786,1130538209128112274),(800,1139531116342124698),(804,16107618416),(807,1080994767621005510),(808,134706416484532),(809,138554908508340),(813,213863065600054),(821,124523824041332732282282032),(831,12766128789284396204058),(837,1094498968963309715),(842,8892357587952935330001),(845,76473782525632622575976627),(849,14351864145614343323654),(851,14499438098204019736582),(852,1022417731935420554),(853,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,13023964328120946270267),(858,3023169),(859,3514655),(860,3547451),(863,133605360787591),(865,3481873),(866,3514641),(867,8966135552649733808306),(868,14462490561363849658374),(870,2351385),(871,3449113),(872,3547417),(875,3416349),(876,1292568831210217497),(877,623997344747949569275357003930),(878,3023135),(882,36269877760486248263516184),(883,3547423),(884,14499591230488700059682),(886,14499591248083033849922),(887,219910379552822),(889,3186983),(892,3350823),(893,222109402808374),(897,3481903),(899,4612194978516963909661),(900,3186995),(901,842260551895662712),(902,9298140884736309698590),(904,224308426063926),(907,3383611),(908,226509059792988),(912,66497856824778177679360139),(913,80273610948675),(919,3547457),(920,3187043),(921,12765583798204147130397),(923,3252579),(924,14942313105852063088706),(925,15052993570294320398402),(927,3318087),(929,3023183),(931,3481935),(932,3514703),(934,3187027),(936,3318099),(938,2842945),(941,3514715),(943,711649014735487006),(949,3285347),(951,3285357),(953,1080944184179867760),(958,1080963972637270070),(962,91279212335964145567596558),(967,80273610948728),(969,4612231007314721120315),(971,15906463915),(972,8412710713539419504797),(973,139104395944111),(974,508966138500882520),(976,1080969473349263407),(978,1558314196654088221),(979,16980533486),(980,1026919683100868776),(981,1441187618846343197),(983,14020088496555249074219),(987,3416445),(988,95669055742107),(992,3383659),(996,9224214307853307166858),(997,1026942225773822109),(1012,80273610948632),(1027,1126015917870137491),(1028,14496817287),(1056,1360119526213337119),(1059,819735405792378934),(1062,864771402066083904),(1063,4169450593402942357552),(1065,981864992377716826),(1073,1126033512673812693),(1075,1126033512673747122),(1076,1135006073687965820),(1078,356563002446351118230775742495),(1082,4169450593403546238990),(1085,1094477526137757862),(1088,1126033512673271955),(1152,133605361385670),(1153,8264925050529462878257),(1154,175933739245628),(1156,1504264404458881094),(1157,125359158403281),(1159,3383583),(1160,2629919),(1163,157784281153584),(1164,134156727894235),(1165,1288079525166702614),(1167,157784281120816),(1168,1139540462862344379),(1169,8264979067335235330075),(1170,123159866671313),(1171,3383599),(1172,8966144560946687983763),(1173,124808663982230),(1177,1013397337870090382),(1178,1135007172124975163),(1179,1026940026280878283),(1181,1414228693312036911),(1182,19647258443765338683449370),(1183,1441214007528063023),(1184,8855419025868775497821),(1185,1734183115005848895502),(1187,1288079525166702606),(1188,1080956830509563958),(1189,1360119526280519694),(1190,91280762353413122446049294),(1192,1013406134097330321),(1193,282280554095039643588122443794),(1194,100615985512590),(1196,138554908508345),(1197,9335142504912773669069),(1198,133606300934298),(1199,132506319249577),(1200,1080959577744744497),(1202,133606837870803),(1203,1094495116645810315),(1204,1288059732078305294),(1205,869298094390804640),(1206,9224214307853374275723),(1208,1071952929722818609),(1209,8154325639884241059904),(1210,4169256925423617753102),(1211,1771099121151404851214),(1212,75566276454642258394980506),(1213,127558516924591),(1214,2398346971950243561486),(1217,55011991514685236757053486),(1218,3514721),(1219,2892097),(1220,37782510941179012280967216),(1221,29319845686888028321480733),(1222,589328374592813001318297878667),(1223,1085491219751575712),(1224,2951812344557387202574),(1225,157786428899408),(1227,707150362641645626),(1228,3383643),(1229,1126033512673501331),(1231,3416379),(1232,2580767),(1234,1134987379708313724),(1235,539769061058762446553242501160),(1236,1139536065151606984),(1241,1126020867820241035),(1243,76472860111866094232944800),(1244,106115020226720),(1245,3547439),(1247,4462605538603907164426675686604940),(1248,100617260753046),(1249,2048175),(1250,9335079442422691348680),(1251,1957934),(1252,14315123807345938333762),(1253,139105000005820),(1254,12215107614),(1256,1126033512875180210),(1257,137455262802098),(1258,75566829685807892564893830),(1260,138554640179401),(1262,824241204979908742),(1263,788217356300238987),(1264,842269348257251467),(1265,16241918016),(1266,12886392896),(1268,15033876576),(1269,16980492507),(1270,2398346971951317434382),(1271,1099011914909311159),(1272,986388934446801043),(1273,3383631),(1275,9224362949183079407755),(1277,3416411),(1278,2744607),(1280,1085463728873529489),(1282,127556637876399),(1283,100617059385486),(1284,1134992872366907451),(1286,87421711687819),(1287,2398328957551734079502),(1288,75566239389998634444882090),(1291,6752310067928769839134),(1292,3579082729847037091862),(1294,3481969),(1295,1135030266030686301),(1296,8301994203254759858316),(1297,11585118260681767100442),(1298,1441187618644942865),(1299,2398328957552807952398),(1301,1126020317459988618),(1303,120960977428627),(1305,1126002723596443802),(1306,869282149794267286),(1309,1085492869623087313),(1310,2028404384168011861222355525255174),(1312,1360119526213337102),(1313,2398346971951317467150),(1314,8781487944834846146698),(1315,13577312604388730609711),(1316,117570471175457090184601610),(1317,4362543159),(1319,1445688469694529562),(1320,102266259308587),(1321,9224362949183414952095),(1323,37783101241481424533692442),(1325,1126020314104586387),(1326,134706416525492),(1327,8929296112644034846889),(1328,3481963),(1329,3615895137808806133786),(1330,1139548160517701813),(1332,1630362444843409455),(1333,3984830019282997207066),(1334,3416427),(1335,34458075586179676921987090),(1336,1013416029702013078),(1338,134704738697353),(1341,238054401105946),(1342,12885368887),(1343,133605361270938),(1344,1657393389933035568),(1345,1026944424931451097),(1346,7084252354570109820987),(1347,14094229639),(1348,1026942225169875094),(1349,1026942225169916054),(1350,1103507267595632840),(1351,360328654200455182),(1352,125359426838732),(1353,7084401006900703273116),(1354,1013430876397363357),(1355,12886417581),(1357,1026944424931451080),(1360,101167352119471),(1361,1094477526070509718),(1363,1094477526070542490),(1364,1130512370671730834),(1365,6752292045284460085382),(1367,9664618512),(1368,123709823721632),(1369,9335178534260622196953),(1370,1013397337668722827),(1371,3579082729848245289008),(1373,133605361385622),(1374,333304857412976654),(1375,9335147007962980720844),(1376,14094508182),(1377,9298253512116429856951),(1379,103916131229846),(1381,36271648728982117673140258),(1382,9224358428539813773469),(1383,1126020317460406426),(1384,6973675491067398676618),(1386,27505276271260428319055886),(1388,37781330205426611837419534),(1389,1013430876196315281),(1391,1292566082363932698),(1392,1126020867820241100),(1393,1441220604597829661),(1394,1080987620124303517),(1395,87971600752655),(1396,14093967383),(1397,1013429227398725752),(1400,1630371792168960074),(1402,1558296054712229917),(1404,3615976219646072799274),(1406,16107069552),(1407,3579064711049407315990),(1408,3579064711049407315982),(1409,1288061931101593622),(1410,16309403835),(1411,1139544862452711644),(1412,12765709902292852490266),(1413,139104530219221),(1415,986394431937814670),(1416,986376289995956366),(1417,436897547735875654),(1418,409871548636381201),(1419,1657386792527921249),(1420,1094500068474699926),(1421,193522167455817),(1422,1585333595798208537),(1423,1139516820946149533),(1424,1558330689328922698),(1425,29319845722916825340444701),(1427,4612172457769041354808),(1429,563012079788089361),(1430,1589839392301080632),(1431,12214345785),(1433,14497235079),(1434,2048241),(1435,14094360711),(1436,1504255606821888014),(1437,109413756493959),(1438,13577312604388260847663),(1439,4612208486017445355549),(1440,190771777732688),(1441,130307229155533),(1442,123159531110550),(1443,824256049930616982),(1446,138554908508349),(1448,14020088512500382269497),(1449,95669055742095),(1451,11584965138294637977631),(1452,87971601719431),(1453,138554640040137),(1454,360328654200455185),(1455,157786026147854),(1456,12765561280205473407007),(1458,133605159592083),(1460,9298285046662287753426),(1461,123708481323054),(1463,184174707966032),(1464,436899746759131150),(1466,1008922878858035335),(1467,436897547735842830),(1468,986403780672577675),(1470,1139544311555596466),(1473,1418702609883824188),(1475,123708816728209),(1476,157232243359761),(1478,11806425149669825175577),(1479,360326455177199633),(1480,8929061901822569136274),(1481,1085498366040080493),(1482,1292583126337929242),(1483,1089973376687267975),(1484,8855509136346511917190),(1485,123617277192009961460531234),(1486,4612172457219889520669),(1488,508947441903681553),(1489,981886983818403975),(1493,157784281153592),(1494,2398346976348290105366),(1495,1085492869623152800),(1498,14020088508101262057501),(1500,12323397906179002908752),(1502,8966144560948903051468),(1503,1657393389933232208),(1504,1022614038431003756020789370922),(1506,4169432579004432842800),(1507,292766964282376209),(1510,9335178534260622196948),(1512,14094033031),(1514,14496194631),(1516,8855279415932480438384),(1517,901329760961728951386278281259),(1519,4612208489316651565116),(1522,1504381501306388552),(1523,1089990971088339142),(1525,2028448957264014187361745860968463),(1529,2744641),(1530,15034163405),(1531,16175087817),(1532,16309428443),(1535,130857051807879),(1536,824252750724522122),(1537,4612231007314788229180),(1539,75566792792319196128297106),(1540,3579082725447916797974),(1542,828762947488833683),(1543,14497013895),(1544,1094495670428213395),(1545,133055538405577),(1546,133055538462921),(1547,1441220604597854256),(1548,1661864000654606384),(1550,842273746773524627),(1551,102816619479187),(1554,8966144564247639269576),(1556,9335178535360200933549),(1557,1288059732078313497),(1558,1126030213669077197),(1559,1080988167665213608),(1560,9224466514930870706330),(1561,1657393389933232225),(1562,100616723611694),(1563,1080988167665156142),(1564,237499880882190),(1565,101167352119342),(1567,819742003734659211),(1568,9224218816399394660499),(1569,1585335794821455960),(1570,75566276427611317466275994),(1571,10551947470165627813902),(1574,52174511276858908223245567086349860904),(1576,1026942225639629000),(1577,1950108670390165526),(1578,133605159788691),(1579,1094495119531794579),(1581,851282596369686674),(1583,1094477525197996179),(1584,14496686215),(1585,1630356946144419851),(1586,1089990971155439762),(1589,2028404386283927206967234424619014),(1590,76473487395724247935910060),(1591,4169432588351825379376),(1595,1026944424058912928),(1596,16309403867),(1597,16980492475),(1600,2974031),(1602,16980517051),(1603,123159866663112),(1604,12765561280206010277917),(1605,118760544723082),(1606,1071980967940710535),(1607,87421510336647),(1609,157240296595487),(1611,1441187618846277661),(1615,4612194969170108440593),(1616,4464548965583463874585),(1617,1445681871819456526),(1618,123615100291544634567647238),(1619,1441220604597829685),(1620,1441220608355999797),(1621,117269494144196338226946082),(1622,4611978784841981575194),(1623,4169401058205691666463),(1624,1026944424931295389),(1625,16309428411),(1626,29319808829428677921341469),(1627,1441187618846318617),(1628,122105197422654854925770786),(1629,1139531114798727325),(1630,1099011915781652647),(1631,1126033512673779925),(1634,37782510941170765541007377),(1636,8892402629996925550791),(1637,8892402596457726746766),(1638,1013397337870123150),(1639,193528878342232),(1640,1589821252104241226),(1642,9224466514930870689962),(1644,1094478076094660755),(1646,8892402629995650326701),(1647,226505905635416),(1650,1288079523287638030),(1652,9335079442422691332250),(1656,2398346977998698528794),(1657,9298023808193931870364),(1658,9298023808193931911324),(1660,98416425255046),(1661,75566829861463123251609746),(1662,8781487944834846253198),(1663,133605831172274),(1664,131957301805227),(1666,8966135553747634798738),(1667,8117553796213009236106),(1668,101167352111254),(1671,102815075917971),(1672,1071976021816295590),(1673,87421308977176),(1677,133605428519114),(1683,130857051480199),(1684,986391685037899935),(1689,11806479192865622056977),(1690,1139531115805270173),(1692,11585118260681968443421),(1695,9335178522163913654445),(1697,8892402614602286325936),(1698,720663362090942603),(1699,86871082655759),(1700,1657386792259026961),(1702,842261101920100502),(1703,8855274911783164182555),(1704,1504264404458881038),(1705,864777994169081871),(1706,12483190842),(1710,96768768688270),(1713,71939498793112749145948328),(1715,810742502202261534),(1717,4612194975218428936206),(1719,864790096045736000),(1721,9298285046662287532210),(1722,601696894284332867983982583872),(1723,1085464278964977830),(1725,7084391984856363483200),(1726,436899747496861710),(1727,1126002723596443818),(1728,1071958427885191337),(1731,824250002012627091),(1732,990912328102273178),(1737,119853277724761),(1739,1026919682631073959),(1741,4612194978515957276719),(1742,183624549400646),(1743,183624549400590),(1744,87971601817747),(1747,96217939001479),(1748,1126020313701834890),(1749,824246152782233734),(1750,100617260753031),(1751,193520556769297),(1752,1067478471113646283),(1753,824246152782291087),(1755,109412078534791),(1757,52594139911488624389079174),(1765,9261116808148521705641),(1767,972892980448051346),(1768,1026944424327389329),(1769,1071953480082710663),(1770,8892141388779454971934),(1771,711635268088307742),(1774,193521630584924),(1776,1071958978312134825),(1779,7490215850328657715346),(1780,132506722107568),(1781,8892357587952868196564),(1782,190221686366234),(1785,990912328639144093),(1786,131957033476281),(1794,1071953480082833547),(1797,76473561182720885484126380),(1802,842273746303697030),(1805,193521630584920),(1806,16779190447),(1807,9298285046662287491250),(1808,4612208486566060294173),(1810,1134986279256858705),(1815,132507124932784),(1817,101167351849095),(1818,1878069771674288188),(1821,1094475325906346131),(1822,4929100957977402469016370397888576),(1823,8781442908837834277003),(1824,1080994767620604070),(1828,1008885488952279121),(1829,101167352135855),(1830,8117553796212875042955),(1831,98967590600824),(1832,190221619183642),(1833,199018182041642),(1835,8043492070650799120522),(1836,71937580309205586516566160),(1837,9335115474518849102011),(1838,1094478076094898346),(1841,1026944424931434653),(1843,124806650757288),(1844,8412557571359201657000),(1847,981870489063325789),(1848,15973703867),(1850,133605361385607),(1851,1012654900665982928595003260938),(1852,990912328102273181),(1853,1085463728873414798),(1854,619038935314314707081465405594),(1857,1094477526137757831),(1864,127555094233223),(1870,8412557571909225906326),(1873,101167352037511),(1874,10604142622),(1877,101167352111263),(1879,131403183644810),(1881,133605361016971),(1883,98967590600728),(1884,1026919682631098536),(1886,981870484633411611),(1887,10552519480646496935950),(1889,1414163272303001647),(1891,414381197456826390),(1892,8892375602898583011496),(1893,1139516821147631786),(1894,16175194158),(1895,837769589873303595),(1897,27505239328232134907518993),(1898,711654509138894875),(1903,1982646),(1905,15033327712),(1907,14630674522),(1915,1504242962169978911),(1918,720663361889624199),(1919,1441214007528095791),(1921,1621361843598065703),(1922,216198623187427350),(1923,10551947470166701629462),(1924,2398328957001978265617),(1926,27808651491857247890653210),(1927,6936696433977169379421),(1930,1013416029702013070),(1931,122408351372412926619615298),(1932,123315045737123898500644930),(1934,193528609906768),(1935,1094495670428459155),(1936,788217906391629969),(1937,224305204486150),(1938,21763284487978060213207046),(1939,62871485216827956612153484),(1941,71938170654565987691913382),(1942,1126006022265364637),(1943,9224385467181014687898),(1947,1657386792259166225),(1948,940939006552386073971858432026),(1950,1071953480082833423),(1951,1418650926796947470),(1952,18136064199188363872485390),(1955,10588723865274370416666),(1961,1085491220019667089),(1963,9335079445721628868768),(1964,133056477839526),(1966,7708172398800109184398200809152538),(1969,1032566818966982759353070084122),(1973,1139544311555612853),(1974,3357667735776761561102),(1975,13577348635934797013040),(1977,103916131229862),(1979,1288079525166833695),(1981,3357573160184586780703),(1983,131951059804241),(1985,819741997224288271),(1986,157233317142550),(1988,1982488),(1989,1876083),(1992,828762946549137542),(1993,864770297587687439),(1995,1558314197057232922),(1996,9298140877039728304144),(1997,8855419025868774957083),(1998,4169401060404111015983),(2002,193528878342224),(2004,562999983280988174),(2006,792372905794208187097280798734),(2007,12215091228),(2008,1914091971288039472),(2012,6863008500583537827867),(2013,256735418551492639),(2014,36835720118286),(2018,1080962878159519856),(2023,1026919682966642856),(2026,1288061931101593614),(2027,508956787752542225),(2029,102262634831915),(2031,14631223386),(2033,9335178535360402038965),(2037,94909974836517942407921711),(2039,1080966172666880043),(2042,16912924796),(2046,837756396002205711),(2049,12483739706),(2062,981886981401468955),(2063,102261091672122),(2065,193523710959708),(2070,1134992876058189917),(2071,1585405616963985499),(2072,9298239962829606887517),(2078,124806851911818),(2079,193530153410652),(2081,9224218816400468467869),(2082,414381195577737230),(2090,9298285046662287794386),(2095,8854874055125128962070),(2105,1089950282312065105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545722 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229a1ebc41303ad 0xf5c1d483911d3a 0x23ac1f083df0696 0xdbc0eb80231126) (w 0xea6072887d0126 0x1cec29d85250299 0x11c00286af0daa 0xa1c4a580d5003e)) (q (w 0x249c7c281a70512 0x179c1d48725121e 0x237c43088c511d2 0x39443e80930176) (w 0x11c35740058bb6 0xa2414380d5003e 0x243c4938f85034e 0x104c5cd40478126))) (q (q (w 0x1c941f083df029b 0x1447e8f19008e 0x75c43088c511d2 0x11f424180e510fa) (w 0x44c05d88df0072 0x2184474814c800b 0x5360eb83e107be 0xd0c16b82ef0c49)) (q (w 0x1a7434f86730c22 0x53478c43a98d32 0xd2c1c683a911fa 0x23a447583e107be) (w 0x237c0118893118a 0x148c1b781d70176 0x234c3388bcc829b 0x3c6425e852511fa)))) (q (q (q (w 0x53439280470e76 0x23144748523000a 0x21f4839847b10c2 0xe423e848301ca) (w 0x1608980bb11be 0x1db4397845307c1 0x44c0028571156e 0x218446288e90126)) (q (w 0x21f40eb80bb11be 0x179c66e400581ca 0x344002883a8073 0x20740df9072800b) (w 0x229c22282371626 0x103c253867311a6 0x13bc59a89eb05a6 0x2ec46f880909e6))) (q (q (w 0x142f980d106de 0xd9c28688d28227 0x1fc0ba812f0976 0x27cc4cc84771772) (w 0x2ec46f85750ec2 0x8c44980e510fa 0x202408988fd01a2 0x13cc27784a7081e)) (q (w 0x132a0a6c36f000a 0x6fc3ff881d06b6 0x13bc169814d20e6 0x2ec46f88fb1012) (w 0x344002836f03ae 0x7b2089c11311fa 0x1ffc3ee835b055e 0x12ec40e81b7037e))))) (q (q (q (q (w 0x1e4c60188d30a7a 0x237c43088c5072a 0x39443e81d70176 0x8c4498b9706de) (w 0x53645388fb000a 0x6fc83981751ed9 0x237c65a881d0b4a 0x8c44981d70176)) (q (w 0x229c072887d048e 0x120c23e812c82eb 0x103c2228b1308f6 0xdbc05d88df09ea) (w 0x234c0ba82af0fba 0x53447e85f313d6 0x39443e800501a2 0x16345fb8c8703ae))) (q (q (w 0x6da068c1130176 0x23ea089c153037e 0x237c1d3853d1806 0x212096c1d70176) (w 0x1f7473888d30a52 0x23f4096881d0226 0x2314068836b190a 0xdbc05d88df10c2)) (q (w 0x162f980050342 0x1aaa042c3eb077d 0x8a413480d18cb6 0xf841ef86030616) (w 0x1db43b3872f143a 0x21844748c6f0aea 0x75c05d88df0046 0x21f400288f5004a)))) (q (q (q (w 0x8a4565402581ca 0x237c24480248227 0x9600288f50176 0xefa096c205144d) (w 0x2ec46f80250912 0x21f400288f503ae 0x12241f5402581ca 0x21f40eb80bb11be)) (q (w 0x9400288f501ca 0x114c1ef400591f6 0x692012c72f07c2 0x2ee0848129019e) (w 0x33e39789bb1f59 0x38fa072c09f054d 0x24c55e414d801a 0x5d62448b7682a7))) (q (q (w 0x36220ebc1c31a99 0x14a4285423782d2 0xbd4074838a84d3 0x5ac0768a2a854f) (w 0x122c26140ed8cf2 0xd9e10985b885a7 0x1a5a1b7ccf51ab9 0x19c457043a9863a)) (q (w 0xd965978364877f 0xf5e0e38dd10b0d 0xfae2ac81cd0b09 0x3d5a209c0e91099) (w 0x37b20f2c1c703ca 0x70c2c244238a46 0x4bc54744538ab2 0x19c428c8ce9087e)))))) (q (q (q (q (q (w 0x10fc0978abc88ab 0x116e338851919d2 0x11e21e4c5e70791 0x2e544a3446593fa) (w 0x11ec23a446f828a 0x1b8c29187470b02 0x12f622281a7208a 0x2e61d180b91139)) (q (w 0x180a1d1c2b11789 0xee469f44bf857e 0x13362078f588987 0xe22267c6771861) (w 0xcb414243af875e 0xcb639789bb07c2 0x3eec5078335144d 0x14cc0be43358126))) (q (q (w 0x4bc0d7417d874e 0xf7c197838d034a 0x19dc39786e707c2 0x24fc0498ca2835f) (w 0x243c0d344e18562 0x13fe2948ddc89f7 0x143a29dc4910ae5 0x2ac420645518a56)) (q (w 0x154e0e88adb0962 0xe1e1c387b90709 0x2aca2abc1331e81 0x1b34094455b8856) (w 0x12a406c80d3034a 0x154609d855081a7 0x5c13283111479 0xf8405d8129044a)))) (q (q (q (w 0xf3200bc1a90256 0xf7c1ee82b50572 0x14646f3851c8177 0x55c0ad8772844b) (w 0x360413a8fc484cb 0x10c2188c31d052e 0xf721e6c2131546 0x14c1c54017802e)) (q (w 0x95470282950d3e 0xe345d54295846a 0x17dc01d8d808863 0xf3419e833b052a) (w 0x25c17342959f8a 0x157612a8e05053e 0x7d412a80530705 0xcec19e8029183e))) (q (q (w 0x35fa0fac31d079a 0x7e412a855d0d3e 0x35fc34f829e8abb 0xd7c0fa855d0076) (w 0xf3419d833d052a 0x9940298e5683eb 0xc4405b83830366 0x239c34f867900f2)) (q (w 0x7f41e6833b067a 0x2a5a03cc1f5049e 0x93c03c8385075a 0x1e61e6833b03ea) (w 0x1dca05bc21310f5 0xf340fac1190242 0xc4608f83cc852b 0x1f6c22284650191))))) (q (q (q (q (w 0x1fc04b840f11a2 0x17dc50385b91ce2 0x9541e681070b1a 0x21ec1888839052a) (w 0x229203cc21300f2 0xa1214ac8d1028a 0x4cc79f42858562 0xe3c15b43119a72)) (q (w 0xd7e2538510867b 0x27aa1d6c6b51679 0x201c51543cd8bee 0x3102232c00d02d6) (w 0xeb477f455d81d2 0x128657284a0875b 0x410a2afd01f1c35 0x21c4bb45618776))) (q (q (w 0xafc48b8b888ac7 0xcc648583308acb 0x35dc2b3c2c50f51 0x2a02176c2ed0412) (w 0x9c412c456d8562 0x19cc26142718186 0x95417644c38aaa 0x15be0ad8e7c85db)) (q (w 0x15de47c82b11175 0x3bda2bdc70d1065 0x23722c4cf8513fa 0xbf22d2cf7f1c92) (w 0xf9440a42fd8a52 0x287c44f88cb11c6 0x16be0e385ee87cb 0x11da0a9c1530b05)))) (q (q (q (w 0x109c08945b1891a 0x28cc75c44278c02 0x10fc57845bf845e 0xa9c137855c8b83) (w 0x16fc73389d08b97 0xbdc33b8aa704de 0x79a137c31d045e 0x157633b8e5d0aba)) (q (w 0x19dc15385cb1d5d 0x9bc26742a7801a 0x9be17b83430692 0xd2413785ab1101) (w 0xa9e17b8677054e 0x174310858f0715 0x150c28e851f13ee 0x12ac67445bf82da))) (q (q (w 0x12cc49545cb8806 0xeec56645e999fe 0x17c62818aea8bdf 0x62a05ac5f50169) (w 0x19e4529418b8cee 0x158633985608bff 0x174230ec407157d 0x152c4ad45d18cde)) (q (w 0x9e60a782788c4b 0x2a52184c5f70611 0x944072462b8ab2 0x9460c5855c81cb) (w 0x115a2aec00713a9 0x14cc20844578cee 0x3b600680ec8823 0xcc219fc679067d))))))) (q (q (q (q (q (q (w 0x102c2e543319c5e 0x52e33b814a8817 0x982232c67908c9 0x17d411942618ce6) (w 0x128620184a08467 0x157222ac54708a9 0x101c250455d8cee 0x9de2948276880f)) (q (w 0x69a1bec14506f9 0x128604382af122e 0x20022e5c4f71c35 0x5b44b64631843a) (w 0x9ee13d81a88c6b 0x3cf231dc41903d5 0x58c31d46478542 0x12cc4b38b1909ea))) (q (q (w 0x202420c864e8c77 0x156c6d8851e8cb7 0x16122adc6710a86 0x4ec40a4669839e) (w 0x3f540998ade8cdb 0x14443118e528d03 0x207c3d288d48c47 0x39bc00e468991fe)) (q (w 0x23fc40f87df11aa 0x14c42978738803b 0x23ac0008b068d1b 0x108a348c59f0b3a) (w 0x11ec380858713f6 0x3c3a211c2d51296 0x1a96288850b025e 0x1f6a2cbc597107d)))) (q (q (q (w 0x19d44e146b58116 0x1af624487068d77 0x7ca365c0931065 0x6320f9c1210232) (w 0x63645788b10c12 0x1b364198b1d1079 0x20fc46b84af1155 0x1fbc1ad88a88da7)) (q (w 0x1bae32b87ec8dab 0x51472846f19002 0x1bfe61486928dfb 0x1c3675e8adf1d7d) (w 0x18f625b82fb0c79 0x5e2116c22d168d 0x15c227417980a6 0x2400680a2889f))) (q (q (w 0x1c4e6cf88888e1f 0x2cf238fc44511ad 0x2d7236ecf770dba 0x20cc46e87d71c92) (w 0x3fd4294813e8e53 0x1114394413f9fbe 0x11142e947299196 0x320423a47359fbe)) (q (w 0x314c3c545d38ba6 0x1d965288e528eaf 0x923b3c4af0b05 0x24c08581a705ba) (w 0x1db41d086e71f0a 0x407c2948c431806 0x212444d88a10fde 0x3047ef42dd913a))))) (q (q (q (q (w 0x20e2060c9e90c92 0xf844f243a18126 0x1cd23b4c76d0e5e 0x1dc62b987610f82) (w 0x1d5657187550f49 0x282440683a71155 0xf1e32683c68eeb 0x12e02581790339)) (q (w 0x38720bcc2cb0acd 0x6fc2f5419d8c5e 0x193615885828acf 0x3c623c1c4891169) (w 0x1e1e2b885750906 0x1e463f2835b1079 0x1e4e1a58343023e 0x99a3d1c11f0fc9))) (q (q (w 0x96472e4267884a 0x57c4bc44258316 0x1eb6021896a8f53 0x1cbc50e8f6f07b5) (w 0x1a1a3d8c7bf0f76 0x127c203430f861e 0x2ac454644079ba2 0x101a1f5c55907d6)) (q (w 0x101e5c38c771522 0x150429f85051779 0x1ece41b80011536 0x22444058fd70f99) (w 0x1ef60008ede8f73 0x1f6609a8ed51019 0x1f762ac88191351 0x1f6675e87d91139)))) (q (q (q (w 0xf1602183c512d5 0x18823ffcfb91111 0x188620084030ca2 0x12fa328cc190c05) (w 0x130c57044bf891a 0x1a6413983850b1e 0x163e33986ff0772 0x68a403c2b10c05)) (q (w 0x20f446a881f0126 0x17dc5b580050caa 0x41c0d681f30ade 0x11ec2c780e70d42) (w 0x297431085810b0a 0x1bfc0ff81f703fa 0x1a6413983890bce 0x2a5a073c3b90ce6))) (q (q (w 0x2a4460a41f38086 0x130c0ff89a904e7 0x79a073c0e70a86 0x39740c582a7028e) (w 0x10c1dc80e7160a 0x51e19083a881cf 0xf742b982670ae1 0x1b5c392876107be)) (q (w 0x99e1c986df121e 0x1f7a1d4ca7f0001 0xc9a2b7c81f037e 0x198457143278086) (w 0x1ed434287d10fbe 0x37b43ae89990e5e 0x1f441d385330276 0x5fc0594327864e)))))) (q (q (q (q (q (w 0x124436289850a76 0xbe407489c082ff 0xe4c52787aa8a77 0x22e453e83dc8b1f) (w 0x18865c183728bcf 0x22e236bccb11529 0x9bc4f146ff8caa 0xeac66a4817823e)) (q (w 0x206608f89e48757 0x20760aa8efd1621 0x92412c1450a21 0x9c2413c2af010e) (w 0x21c41c42718bda 0x244448d45ed8fb6 0x2a5c1a24835824e 0x20ee82a8b32906f))) (q (q (w 0x16ce2d9823d1c81 0x210e49f89871c35 0x1c5432a810b06b9 0x7bc37489530d5a) (w 0x22520f7c0d7060a 0x22341ca86a30176 0x2b6205dc887108a 0x223412581ef0112)) (q (w 0xad415c8887108a 0x2ec08487ec856b 0x1c940d380810106 0xdcc38e87170d6e) (w 0x1b22040c395056a 0x35c0f786a706ae 0x1c5c0d383710106 0x1c941258245121e)))) (q (q (q (w 0xe5404083df195a 0x2064438845111a 0x20e392890f1711 0xe54041808107b9) (w 0x20e30b8ede8103 0x211c10a8bd10531 0x222433a84b31366 0x1a142e785230a22)) (q (w 0x37c44a86610d06 0x20c00282eb0196 0x1aac44887090bea 0xc1415082b9057e) (w 0x305c1ee8241048a 0x1edc392837306e2 0x1b7c487899f13f6 0x22344228081034a))) (q (q (w 0x2061ca84a10b06 0x2047a381710349 0x45c3c74081872a 0x5a468240bb823a) (w 0x37e58c863b02c6 0x33ec48c80f90711 0x5c625986750a3a 0x15a403580a91031)) (q (w 0x24042f884d913d2 0x32cc2d4858311ee 0x6e40c88c791386 0x148c56788010712) (w 0x19d429080570a3a 0x59c75981710966 0x23bc06f81170176 0xca432c80050cae))))) (q (q (q (q (w 0x7be4e18a508323 0x10fc3b087c10bb2 0x45c75981710b16 0x19d40b385210322) (w 0x23bc06f80bb0966 0x195c1948659000a 0x91663c80048323 0x17c44f442998cb2)) (q (w 0x17cc2d4903f1202 0x148c56781910532 0x5c425986750a3a 0x45c05d81671d66) (w 0x1432b88ef01be 0x22a206fc3290cb2 0x22040de41918ad6 0x32cc0024299822e))) (q (q (w 0x141a15cc659056b 0x12b415c81770386 0x106432d84f517ee 0x1400380091012) (w 0x1e3a0bbc0df0cb2 0x179a175c151029e 0x1f7c0e288b90726 0x1cbc3b085730916)) (q (w 0x14ac2a8875d1332 0x37c7ef8657088a 0xcdc3d543058652 0x3fd445c83651cde) (w 0xc144f487a70392 0x1c2c45482eb1f5e 0x6f409781bb02ee 0x3f7c32b8659000a)))) (q (q (q (w 0x1d720bbc32901be 0x144445c87a1065a 0xa9425381c9038e 0x144548a5119f6) (w 0x3f7c32b84450cb2 0xa962c1832901be 0x71c45c87a10291 0x1d8470d89e90392)) (q (w 0x14443ae89990e5e 0x106427b84f5094e 0x6f409781bb1012 0xca406f8fdf088a) (w 0xa921aec65711ee 0x160c1ae870b05d6 0x1a7c2fb85f30532 0x6ec0de812f02ee))) (q (q (w 0x5de32b8659000a 0x27a407b87471671 0x70c0df87590ade 0x1114152851102f6) (w 0x17cc06f8fdf0cae 0x33ec25385f70b06 0xca432c80050d3e 0x15bc15980bc8533)) (q (w 0x294447b82990276 0x22a42fb85f30b06 0x37c7ef8657088a 0x2cb481740bd8652) (w 0xd944f487a71fea 0x7040e181bf1172 0x3f7c32c8005103e 0x2f432b88a901be)))))))) (q (q (q (q (q (q (q (w 0x2b8a14cc329022e 0x22e41b28e6f066e 0x27a43d38f151fea 0xa640bd813b060a) (w 0x3f7c32c8005017a 0x6b4194811701be 0x2f632b88a902ee 0x6b632c8005160a)) (q (w 0x71c4f4852b00d5 0x3f7c32b87df0ade 0x367a035c32901be 0x1ac14cc48d0116) (w 0x3f7c5c6872513e6 0x1452035c32901be 0x27a43ef8faf0a56 0x27940e481c51e5a))) (q (q (w 0x17cc2c188f700d6 0x2f433b81ad0bee 0x11144008659000a 0xca406f8fdf0cae) (w 0x33ec34f864e817b 0xc620d6c4e709d2 0x1400081ad0b0a 0x195c45483290cb2)) (q (w 0x26645008718835b 0x287c49a85510322 0x17cc5d787a713d2 0x1c2c02c88a9035a) (w 0x35140dc8faf025e 0x2ec0008445017a 0x140bb811d022e 0x37c7ef88ef0cb2)))) (q (q (q (w 0x27a205ec6570652 0x2ebc50089990e32 0x24d400081911bda 0xbac02c88a91cde) (w 0x4bc08e80bb0e16 0x3f7c47781b90376 0x1e9c7fa865701be 0xca432c80050be6)) (q (w 0xd94596902282ef 0x207c0e081bf1172 0x3fd432b8329060a 0x17cc3d3818702ee) (w 0x37c1948659000a 0xae445441ad8cae 0x3d8a0d6c657035a 0x22a439287270276))) (q (q (w 0x39bc6598ae3074e 0x70c45c83651f5e 0x6b44f482a58392 0x17cc3d38ff502ee) (w 0x37c7ef8659000a 0x160a0bbc6570652 0x19bc035c9c300d6 0x3ebc3ef83e31fea)) (q (w 0x71c45c880106ca 0x196400281c90386 0x23dc19480df1fbe 0x20020d6c65702ee) (w 0x22e40bb88f700d6 0x6542c1406b8cae 0x1f7c7d789c30a56 0x19bc03581c50382))))) (q (q (q (q (w 0x37c7ef8659000a 0xca40d689e90cae 0xca424887708573 0x19dc45443058bba) (w 0x22e40358365164e 0x177418287df038a 0x27a415c8ff5030e 0x19640028329035a)) (q (w 0x23dc05e858b01be 0x1e9a035c65702ee 0x3fd452881ad8bee 0x1432b8af11ca6) (w 0xae622283290cb2 0x1f7c07b82b30845 0x18744e183d70b06 0x37b47378ff50cde))) (q (q (w 0xc6415c87890eb6 0xbac38588a90002 0x6e40dd812f023a 0x162c0bb88f700d6) (w 0x23bc32c8005017a 0x195c19480df1fbe 0xe341a788b880d7 0x22a434c872f1242)) (q (w 0x367c16a85db0e96 0x1f7c24682b30ba6 0x42c1844507ae 0x3f7c477861d1386) (w 0x1fc32b832901be 0x1964002866f00d6 0x135c7d740bd8bf2 0x1d8472982410ac2)))) (q (q (q (w 0x35443a289f314da 0x1fc06f8fdf088a 0xca405e89e900d6 0x29b40f78e5282ef) (w 0x27a40bb8d510e8a 0x1ac222807f017a 0xca406f8fdf0cae 0x2f632c80050cde)) (q (w 0x3041eb89c30149 0x23bc3c78b6509ee 0x195c035800100fe 0x2c2c2fc866f01be) (w 0x1419480bd0b16 0x17344c840c18cb2 0x160c24682b310ea 0x25404f81778fbe))) (q (q (w 0x2640bb41ef80fe 0x162c0f780c1018a 0x1ac222807f017a 0xca406f8fdf0cae) (w 0x2f403b8648817b 0x2f61948659000a 0x1ac693896517a1 0x3062f98659000a)) (q (w 0x2eba0bbc18705a5 0x23bc0bb89e9054a 0x1ac222800100fe 0x3f7c32b8659000a) (w 0xca405e8ff501be 0x11e44f98cde82ef 0x12dc27b84f5081e 0x2ec3c7818706da)))))) (q (q (q (q (q (w 0x1f7c7a9809513d2 0x403f80c102ee 0x1964002806b088a 0x2f406f8fdf0cae) (w 0x19dc31e40c18652 0x2bc40f0858b1152 0x103c23c874514da 0x2ec3c784b709ea)) (q (w 0x27404c80950b06 0x14035844500fe 0x3fd406f8fdf0cb2 0x30447b8329017a) (w 0x4bc51a409d8cae 0x12a428585111cde 0x170c3c783fd0196 0x1d443bd8bbf0142))) (q (q (w 0x27ec3ca89e50b06 0xacc3bb87310176 0x1d144f982bd057e 0x367c43a820303de) (w 0x2743ef848d0ba6 0x3fd406088f70bba 0x1ac03f8445017a 0x195c41e80df1fbe)) (q (w 0x202035c6590652 0x19d47fa8fdf028a 0x196400283290cde 0x148c2b889e88177) (w 0x3f7c567851d1522 0x1cb40978145130a 0x23bc1948c170102 0x37e05d84f70cae)))) (q (q (q (w 0x22e406f80771fe9 0xca416882cf0fbe 0x195c41e8659000a 0x21b206fc2a10182) (w 0x3f7c19589e505be 0x2cd433786751fea 0xdac194858314a2 0x1415080c1107a)) (q (w 0x37a0bbc6570cb2 0x1964002817712ca 0x78603b800481bf 0x10543cc41ef8cb2) (w 0x12cc4808acf0a3a 0x4cc0a2881f1fbe 0x22e405d8081025e 0x20f416882cf0fbe))) (q (q (w 0x196400288ef0182 0x7bc7fa80df0cae 0x3b4c7ef40bb8652 0xdea15cc7cb054b) (w 0x100420189d9177a 0x196400283290572 0x1c044cf8feb11de 0x195c41e80871296)) (q (w 0xa9215cc36b0182 0x176421f82b91a36 0x21c4a5870114da 0xcac4f282df0fbe) (w 0x3fd405d858314a2 0xca42c580df03de 0x20f41b58659000a 0x2ee15080c10cae))))) (q (q (q (q (w 0x1dc7a383951fe9 0x29c7ef81451712 0xb3c3ef8e4f1172 0x5dc16882cb058a) (w 0x196400283290176 0x2ee0608657107a 0x2eba06fc3951e8d 0x7417e89e9039e)) (q (w 0x1f7c5c480df13ca 0x20f47ef814511de 0xca47fa80c10cae 0x72c20389e8803b) (w 0x3fd447786891612 0xca47ef8657088a 0xa6c120837482ef 0x251c48d807f0666))) (q (q (w 0x5dc3ae86e70d72 0x3f7c0a280bb0be6 0x30432b883d0652 0xccc19785bc82ef) (w 0x22e41ca80df1236 0x3f7c0a2801d02ee 0x3fd40608657107a 0x143d3801d8652)) (q (w 0x27a206fc5f30cb2 0x393a09fc1cf027e 0x207c09f89b909aa 0xdac1728a510822) (w 0x160c7ef81450176 0x3fd432b80c1107a 0xe54318413f8652 0x1dc7fa813f1172)))) (q (q (q (w 0x51432c800501be 0x195c41e83291fbe 0x220428e40df8182 0x37c33a84b31a0a) (w 0xdac32c80050652 0x24dc616860e81bf 0x13d42588ae10b46 0x14742f980e91576)) (q (w 0x4fe33a84b30a32 0x2b8449b8c2d0c21 0x39d433a85190962 0x12cc4d9813f0f1e) (w 0x195c47785f30cea 0x2bfa09fc659000a 0x195c27b8801021a 0x1a5c0758c5a82ef))) (q (q (w 0x7640c3864b0ba2 0x5dc27684ef081e 0x1f7c24b849f13d2 0x23bc1b5847b16ba) (w 0x14222883d028a 0x4fc7ef86570cb2 0xca406080bb01be 0x72e05d8de882ef)) (q (w 0x37c09f891b1fbd 0x195c41e83290176 0x2e4c39a41d98182 0x41c0ec86df14da) (w 0x5dc0e585a309ea 0x37c09f858b0be6 0x1d920bbc3290176 0x195c2c5836b003a))))))) (q (q (q (q (q (q (w 0x2ec06f813f1fbe 0x19bc36f8a6d0652 0x7632c800502ee 0x6920bbc10d1001) (w 0x4fc7ef8145003a 0x20f405d80df02ee 0x7632b83290182 0x1f7c39a84971725)) (q (w 0x11bc3ac808914c2 0x20f42f984450dfa 0x3f7c32b858b11de 0x30405d80df027e) (w 0xca400e84ad094e 0xcc200ec659000a 0x37e00e80bb0be6 0x240422f85a30c25))) (q (q (w 0x2ec2f9836b01be 0x7400084b30cea 0x2ee32c80050652 0x3ebc06fc1331811) (w 0x2a2c3e589e9020e 0x2ec23d84330d2a 0x12cc29180c1107a 0x195c477801d0002)) (q (w 0x7632c80050652 0x1a8205dc10d1235 0x168c2d084f50c5a 0x4fe0d0806a8183) (w 0x1f843ea83270f89 0x7662fb83668397 0x11da0f7c1c71e41 0xa3e03f828f099a)))) (q (q (q (w 0x3522152c1c11b41 0x19dc4e142b98e86 0x1ac44a42bd9dbe 0xb7e1dd8e5c85a7) (w 0x382a175c1cd080d 0x37441f58a2100e2 0x1c62ac8587170e 0x39e2182c2a10661)) (q (w 0x148c5b843198a9e 0xc9e290851d087e 0x10fc3b08fa50a31 0x4bc0d38a8f121e) (w 0x17d46654327864e 0xcbe4d08fd48657 0xd82198c3151381 0x84c60e42818502))) (q (q (w 0xcde04483bc8667 0x374213ac2751421 0x148c4778e6f0962 0x1cbc5718661069f) (w 0x17743418bbf0f3e 0xd3a1aecbb5074e 0x2ed4341835d0cba 0x1a221a7c3a70bba)) (q (w 0x71c2be87910962 0x21aec8ef1ba2 0xd742c283679536 0x266424d867d15c6) (w 0x1994571435d91de 0x1cbc50e8bbf06ba 0xd3c3df87b50f76 0xf741f78b2e869f))))) (q (q (q (q (w 0x148c5da87bf0e5e 0xd3e1d3834f0b02 0xd760218d7b102d 0xa5c72582750709) (w 0x104a13ac5f70426 0x16ec147437b80a6 0x84c01d428f9a92 0x323411e8e3c877b)) (q (w 0x84c0218aa1052e 0x37d427843e38bee 0xc541b443eb8b46 0x96e021825a87fb) (w 0x16c2203c04313c5 0x3ea440742b98572 0xea445d88af0096 0x3dcc18f87a712ba))) (q (q (w 0x15c1628aa7001e 0x1c3c0518e0500aa 0xa41bd88b3105a 0x10c6ba44138086) (w 0x5e40ce83e28847 0x8f420989c1062a 0x101c21185f71166 0x676021886f0426)) (q (w 0x138c0258deb0319 0x13a427583a914fe 0x3dcc190831f1382 0xb14553800f05e2) (w 0x381402a805700a6 0x281401680a3016a 0x20b42fb88b3033a 0x84c20384230e1e)))) (q (q (q (w 0x5e202ac04310de 0x2d67258aa105e2 0x101c43788b300aa 0x18cc1f540558086) (w 0x323401689c1140a 0x84c702884d1ba6 0x10c203886f0bee 0x367c48088ae831b)) (q (w 0xae43ca840f13e6 0x12342dd8df51a92 0x22ea0cec7d1116a 0x27cc3ca8a810f4e) (w 0x674502840f0b62 0x21bc20385f70542 0x1f4402a88b5091a 0x108c387818d0086))) (q (q (w 0x1544378213080e 0x150c28f418d8086 0x22bc33a8f2e833b 0xc4443a880f088a) (w 0x22d40d688bb0bba 0x29fc45741ad9132 0x22c413d84450573 0x41c1bd8057035a)) (q (w 0x38cc7c883f105d2 0x6347258d0910f6 0x1c3c02a88b5091a 0x21bc1098423105a) (w 0x15602187d1080e 0x1d145368e530571 0x16402e840f0b62 0x28147258b3b19f2)))))) (q (q (q (q (q (w 0x8b411c82350b16 0x101c45a82e70886 0x281c13682410fa2 0x17dc1098055053a) (w 0x20b20c6c04310de 0x1db437389550352 0x10c24585010aea 0xea44df8bae835b)) (q (w 0x22c402188b312aa 0x164027805d035a 0x22e418f8f730fa2 0x41c45980b50fe2) (w 0xb2c6b782f11382 0xa74503826d031a 0x101c2fb821300aa 0xbc401d804310de))) (q (q (w 0x9b40c682cb1ade 0x84c02a8a07053a 0x10c203886f0bee 0x47c044882c80ab) (w 0xa74021822d031b 0x6b62fb821300fe 0x35bc178818d1381 0x281c14e826d035a)) (q (w 0x84c3e8805500fe 0x101c021886f0bee 0x22bc3ab8e5280ab 0x226450382411d66) (w 0x40f4128882d012e 0x41c7b98dad023e 0x84c2d9858b1382 0x35bc20382f11c96)))) (q (q (q (w 0xb442fb82c30592 0x63602a804310de 0xc2442682f90075 0x1540c682971c0a) (w 0x21bc10985f7080e 0x2d7c7c240558086 0x3acc4168d53115e 0x10c061847b023e)) (q (w 0x13e0278055020e 0x1e842f987a705c9 0x47c4168d530462 0x13c0218055020e) (w 0xa0c120825916a6 0x13e02a823b03ee 0x226433a837d115d 0x10c19482e30c72))) (q (q (w 0x367a0c6c0550c2e 0x22bc2f988b5091a 0x6b627584b30b6e 0xf4c5d08c851169) (w 0x2a9c097815b088a 0xca412988991cba 0x7dc0fc86170086 0x1e8211cc055010e)) (q (w 0x94444c894b166a 0x22bc33a89b301f2 0x1d1c0d6818d0472 0x1b8c4cf8a6d0e06) (w 0x1f4404381a90dbe 0x20b402a820f020e 0x6360038043023e 0x203c24e878301bd))))) (q (q (q (q (w 0x19f42a7854712e6 0x137c12886531132 0x26cc31c852301f2 0x22cc28486750966) (w 0x1c021882d020e 0x3e61298c4681bf 0x30c407847b0345 0x2a9c029815b009a)) (q (w 0x15419480f91132 0x22bc021882d0c2e 0x354c426818d01be 0x13c08f81210232) (w 0x15419d823d0476 0x13602181f9020e 0x22ec407839d0aad 0x13e45985470f96))) (q (q (w 0x1004201843b1779 0x19d425989b3009e 0x8fc12380f9115e 0x185c08388b30652) (w 0x20b4107887b1132 0x48408c884d00aa 0x295c45d404f8086 0x203c11289c50a46)) (q (w 0x12cc097815d00b6 0x2264459867512ba 0x3e445740df909a 0x171c2e488b501be) (w 0xca40908119009e 0x226430b810700aa 0x20b4107804d10f6 0x10c02a8d530086)))) (q (q (q (w 0x4ec407404d823e 0x3e4c3d0894a809f 0x3e6021826081bf 0x1baa0c6c6550009) (w 0x6b640081a38086 0x1a64397838d07bd 0x21d423a85db0e96 0x8e6158848d0116)) (q (w 0x1a3411ec72506b1 0x2a3c822890f090a 0x1f94049813519ca 0x1f0c5c383d70fc6) (w 0x1fcc3f384450472 0x8e63f887fb0ff2 0x1d0439f80470479 0xbcc22d423d8562))) (q (q (w 0x8f40c684b308aa 0x1fcc3f387e50126 0x1f8c3f887fb0ff2 0x344c58c855a847b) (w 0x5465d823d02d2 0x11942df87e904b2 0x26a426182390fea 0x1ff43f588010a06)) (q (w 0x270c35085f3035a 0x8e628287fb1522 0xb8c65e84e71545 0xa9c3f4818b169a) (w 0x195400283e705ee 0x1a8411c86570fda 0x63211cc8010a06 0x8e640082390cee))))))))) (q (q (q (q (q (q (q (q (w 0x162c1ca824714c5 0x2da43f887eb025e 0x270c21f84491456 0x19d468d84b30086) (w 0x195432b80050fda 0x20042818a910cfa 0x1fec54d82390fde 0x7dc793423d8a0a)) (q (w 0x2a4c27a80ab03a6 0x3a425d81890796 0x26dc34c8a650fd2 0x118c2308b371456) (w 0x12cc4e1844908ba 0x195c00287ed1a36 0x20042818a910caa 0x14143fd8a9b0472))) (q (q (w 0x8f440183d50ce2 0x2ac0d187f08157 0x19bc0c640ab9002 0x22c3e141899002) (w 0x1fec23d8dd11322 0xe4c09d893c8347 0x7de3fd86d70fc6 0x68c0fb8f7b0fc9)) (q (w 0x270c3f582470562 0x111411c87ef0a06 0x1fc428280ab0fea 0x3ada0d1c189035a) (w 0x299430580390b8e 0x17cc51d85e50d32 0x26a40c481a30ffa 0x140c3fd8a910a0a)))) (q (q (q (w 0x62617587c28073 0x91c2088bc70fc6 0xe040d1c3950ff6 0x2ac3fa82390fde) (w 0x3ea20fbc0391006 0x1f8c3f287eb0116 0x73c0e489c30f86 0x2a440fb87f115b6)) (q (w 0x200c05587f50ff6 0x2247d441f78072 0x7243e187e30fca 0x241211ecadb039e) (w 0x176c3ae86110e5e 0x14cc5ce813b0a1e 0xd2c05a423f872a 0x6240a28081066e))) (q (q (w 0x8fc3f186d70fca 0x8f43f881a30b06 0x14145d781f70cf6 0x111411c87ef1522) (w 0xe440180ab0fea 0x1fec2818a3b0be6 0x624000818c8313 0x19420c4c0ab1002)) (q (w 0xe5415f87b116a2 0x123432b87ed00aa 0x1f8c17587c31656 0x6243fe85dd173a) (w 0x1fd422280391006 0x1fec11c87ef0156 0x1cbc1f740399002 0x2ae33086830f7e))))) (q (q (q (q (w 0x1a0c395865d1f61 0x68e1bc86988313 0x2f9a0fbc9010001 0x13b426981f70582) (w 0x47c441f78b02 0x16040fb84151536 0x392a0fbc0390ff6 0x3243d1423985d2)) (q (w 0x195c3a587ed0dce 0x1fec61287f51b3a 0x13bc276840f020e 0x1f0c7c484ad1002) (w 0x11ec24f8a3b0932 0x1dc01c87fb03ee 0x303c3f440779f12 0x1fb408f89e10666))) (q (q (w 0x19dc01141f78072 0x1fa20fbc1f71386 0xe40b0823d9012 0x98663080a484a7) (w 0x94c0de80090149 0x9b60fb8d13015a 0x6f41368c610fd1 0x94e689803904a6)) (q (w 0x71c5ac8d0f0fd1 0x1612129c2530f86 0x1fb432c80050752 0x6e40db8057023e) (w 0x9b612981650072 0xae60d0806b0fd9 0xb06067874b1771 0x1fc0d8848d0572)))) (q (q (q (w 0x6c60b287f10562 0x1cac0c9c1930511 0x2cc36086c3124e 0x1fb43f882b1091a) (w 0x1ff402f80610116 0x26ec0c9405f80ee 0x22c23a874b0e5e 0xac402f843f091a)) (q (w 0x1fb403b87fd0fe2 0x22c6cf87f480bf 0x143a58a7f091a 0x1fb41588659065a) (w 0x385402f824100ba 0x2ad43e1826d0362 0x1fac129800702ca 0x1dc3fe803903ee))) (q (q (w 0x14fc5de405f8fe2 0x173c42740618002 0x3224291858108f6 0x1c9467889990a22) (w 0x1f8c15f8c970726 0x5443e184a70fea 0x16bc277812f02ce 0x1fc415c811f12aa)) (q (w 0x1ff4006805f0fde 0xb020c9c03900ee 0x29fc01141b1823e 0x8c16a87f48047) (w 0x258424681b10fda 0x27c02987c30fd6 0x64c03f8057012a 0x1fc403b87fd0072)))))) (q (q (q (q (q (w 0x292011c05f0fde 0xe463081b7038e 0x64e14180231a26 0x325c39289f31771) (w 0x1f0c0e1848d0fc6 0x64c2c181ef036e 0x1fc403b87fd0072 0x8c689805f0fde)) (q (w 0x1ff415f81bd00bf 0x8c68987f100ee 0x6d4158805e8327 0x1f0c4a881c70fd6) (w 0x1fc403b87fd0326 0x8f202fc0231a26 0x8c68984ef01e2 0x1bc2011c05f0072))) (q (q (w 0x1774300405f981e 0x1cac7028a1d0542 0x31541f782130fd2 0x1ff43f883950de2) (w 0x200a0c9c5bb0bee 0x1dc02f81930f4e 0x17dc01c87ef1f12 0x17dc3d38f888363)) (q (w 0x10fc68d87f483df 0x162c3e08af104be 0x1bc41f7897b0e4a 0x6c40f78803072a) (w 0x1ff47c487ef0fe2 0x10541b341b180ee 0x1fec0c986f1140a 0x1fbc7c4807700be)))) (q (q (q (w 0x202fc1b10072 0x17c40181938a86 0x1e1202fcf890362 0x1e7c2c88725124e) (w 0x37443e18d47104e 0x20040c9858108f6 0x1fe43f987e70c3a 0x1f943f78f890ff6)) (q (w 0x1fac15880390046 0x1dc3fe87f100be 0x1fd40838aba8327 0x1c944878f771f0a) (w 0xac40c98803182e 0x1f943f8805f0fd6 0x1ff47c487ef0046 0x1b7a02fc03900ee))) (q (q (w 0x1ff20c9c1a51c6a 0x1fd4291807705b6 0x41c0c941b19006 0x6c454d841509e6) (w 0x1dc3fe80390ff6 0x200c29180230fca 0xbdc31a87e88327 0x6c673a867718aa)) (q (w 0x160c0d880ed1b9d 0x103c083843f0b12 0x24042598abb14fe 0x1f943f181350fea) (w 0xe4097805f0046 0x7be2a280008363 0x64e0c98f890362 0x64c1d381ef0fc5))))) (q (q (q (q (w 0x1f8c01b88030fe2 0x1fec4018193074e 0x155413941938fe2 0x64c2a187fb1352) (w 0x64e0c985430002 0xb7c34c8b431a01 0x17446e881d30776 0x1dc3fd86f105ee)) (q (w 0x160402f86730046 0x3e240c980390b0a 0xbac1a787e28363 0x1fc403b87fd0ff6) (w 0x160423d81b11006 0x1fd20f7c0390326 0x21d421f84451cf2 0x1f0c0e982bf0112))) (q (q (w 0x1dc3fe85dd03de 0x17c01187e50fe2 0x160423d85851006 0x3e2401c81930362) (w 0xf7c3d881888047 0x2240f180c88073 0x1de0d6802280bf 0x62629285271391)) (q (w 0x1f320c9ccff0009 0x2243ef41ad8112 0x22240ca886a8363 0x11020cac7cd1116) (w 0x16943eb88dd1206 0x10c16341e38b06 0x7de33b800483df 0x147211ec10d00ed)))) (q (q (q (w 0xec41c342538a86 0x1e9c002426d8ce6 0x19dc1d5898c84e7 0x3b7c3d386888573) (w 0xb040d7875c8583 0xa8410582b91172 0x53414f88951dbe 0x14c47785f7140e)) (q (w 0x59441e815b02da 0x2aa454b8a10829b 0xb469381211c66 0x281c1098c1f0f1e) (w 0xaf40a685f70086 0x18cc01484f4829b 0x8540628419053e 0x19dc62f838b0f1e))) (q (q (w 0x56e2fb814d1dbe 0x84c60f83630f1d 0x56e0a6815b154e 0x84c2fb822d017d) (w 0x28743a3828e817f 0x2fc08381a90dc6 0x23bc17688f7091a 0x1f7c150807f0426)) (q (w 0x2fe04f883d012e 0x392c7b98dcb06d1 0xa5c05f83830716 0x10c5538a070426) (w 0xaf42fb815b029a 0xbd408a89c0817f 0xb4c04f80a10f1e 0x5ac6d4414d8342))))))) (q (q (q (q (q (q (w 0x1e3a0adc679001a 0x2de204dc09b012e 0x1afc25980a300ae 0x79c1468c8c8147) (w 0x163405f82550526 0x56c04d80a3035f 0x3042db40a3829a 0xa440168029018a)) (q (w 0x6bc12a829303ce 0x534056870f017e 0x2b660f8ede8053 0x11e4083840f015d) (w 0x1e2437387490352 0x18f42c58e530f16 0x90414880ad0cee 0xa43ef809b017e))) (q (q (w 0x1fc05188d5088a 0xdc2014c14d107a 0xdca04dc145072a 0x264c06440a3872a) (w 0x375c41e40ad8916 0x2fe2598004815f 0x12060c6750009 0x18dc00240c585e2)) (q (w 0x56e31c8004829b 0x120d7c6170b19 0x18cc00241e78c52 0x85631780048417) (w 0xbfa116c6270009 0x19bc002428d8c2e 0xa463258004851f 0x12149c4b90009)))) (q (q (q (w 0xbdc00242b9896e 0xb0617d8004857b 0x12161c2f90009 0x2da400242c594fe) (w 0xb265828004858f 0x12165cb070009 0x187400242d39546 0xb9630b8bcc85bf)) (q (w 0x12173cb0b0009 0x218c0024125824a 0xbc6433800485db 0x2e5a179c9010009) (w 0x185c60942f78c2e 0xbee62a800485f3 0x1217fcc570009 0x30440024309997e))) (q (q (w 0xcb668280048623 0x2e42053c0a70009 0x66400243338c2e 0xcee66c80048333) (w 0x121a7cd730009 0x387c00243639586 0xde673a800486cf 0x121bdc9190009)) (q (w 0x27bc002437d9d06 0xeae43d80048703 0x31b21e9cb7d0009 0xb8c00243d58c2e) (w 0xf8e759800485c7 0x121f5c95d0009 0x10bc00243f19632 0x101e7b580048807))))) (q (q (q (q (w 0x12209cf1f0009 0x32f4002442392ce 0x10ce4cd8004885f 0x1221dc68b0009) (w 0x1b1c00244418ba2 0x117e30b862488ab 0x12079c61701e5 0x24a400243398672)) (q (w 0x126e30b8a5e8933 0x1224ec55d0009 0x400244ad9102 0xf9e1f380048003) (w 0x12258c4b10009 0x62c00244b39a36 0x115e22b80048317 0x120a5c14b0009))) (q (q (w 0x185c7ac44b7977a 0x130e55380048973 0x12266c5530009 0x133c00240b7816e) (w 0x134e35d8004899f 0x1226bc6170ab5 0x944002426f84de 0x137e30b8c0684a3)) (q (w 0x12271c61718c9 0xa9c00244f18bd2 0x154e4e98004854f 0x122abc7b30009) (w 0xf1c00243a98752 0x10962128004878f 0x122adc63d0009 0x2aec002455d97f2)))) (q (q (q (w 0x14ee29d80048ac3 0x122b5c83b0009 0x38ec002417182e2 0x15f635f80048adf) (w 0x1201bc617006d 0x13400240b5816a 0x63630b818c809b 0x2292002c0610009)) (q (w 0x3bc0de40618bfa 0x1114311458d8692 0xcec01a83888b23 0x7dc4e145a183ee) (w 0x16f605f8a2a8b47 0x13740c783230209 0xcec15c84ef01ea 0x3d608b8d0f0582))) (q (q (w 0x3d72082cdab108d 0x63e09d8533073a 0x1c820a8c15113bd 0x1044407405980b2) (w 0xcee25386fc8647 0x1376702825b052d 0x16fe3388ee7051d 0x2c4a213c4270c05)) (q (w 0x7241b245c78912 0x103423480e08b93 0x2fc22e8ae081c3 0x283442345cd8966) (w 0x211a152cb59054a 0x56a2e7c0950132 0x223c36b45d181de 0x1796174815a8ba7)))))) (q (q (q (q (q (w 0x49a2f3c88f05d5 0x48a2f4c88506ca 0x6cc07045f18e1e 0x2f442f881c30ba6) (w 0xc3466640e1911e 0x12cc38941b3823a 0x184409584610162 0x1b3c3a385f70926)) (q (w 0x1b8c2c188910542 0x3c241268a0f0dc2 0x6cc41481ad0192 0x179c3e6888506ca) (w 0x2a4404184f70fda 0x2c6083888f1cc6 0x222458a81b31051 0x161c23d89370966))) (q (q (w 0x41c07080b1039e 0x20c2f387cd09ea 0x140c282888f1cc6 0x38604582d48163) (w 0x1a940cb83b30205 0x11bc4fd812f1106 0x367c2228745151e 0x2a4423d857f08d2)) (q (w 0x40e281888f1cc6 0xafc6cf8bf30291 0x11e2095c891091a 0x1d2c0238d9f0782) (w 0x3c2441387250216 0x270c43582af144a 0x1114237888303ee 0xd944438845111a)))) (q (q (q (w 0x40c2c381cf110a 0x1fb42f387cd035a 0xae4253888f1cc6 0x20c05880bf1112) (w 0x29c44fd8b208207 0x367c4428745088a 0x2ebc23d807f0256 0x20a40e185d31266)) (q (w 0x2fc27388890206 0x179c3e680b1094e 0x14144478e630106 0xd941c683dc8163) (w 0xc340db4103910a 0x9041d7412b8386 0x80c41385d9110a 0x7dc4e1877910d6))) (q (q (w 0x50c08588830d5e 0x3244a3812f01aa 0x29b40958829157a 0x11e43a587450dce) (w 0x1f344438845111a 0x103c04187ed0bce 0x111405884e90832 0x70c18681b48193)) (q (w 0x4ae03f80891052 0x30418889b3108d 0x398c04180c91112 0x13a409584e5111e) (w 0x179c3e680b10832 0x3262a287bc8163 0x4ae05881c30b0a 0x17e48789f300bd))))) (q (q (q (q (w 0x6b20cbc5450001 0x4ac41489470bce 0x179c3e641b39106 0x2fc28e812f1712) (w 0x1514060812b1052 0x6ce0d988890106 0x6cc48787250bd1 0x2c433441b39106)) (q (w 0x6ce0d98083032e 0x173444481450979 0x6b444180b10b02 0x156409588290bce) (w 0x6cc44b8083051e 0x2c43de85848367 0x6cc0fb888f0f52 0x17c39241b58106))) (q (q (w 0x1604435847b144a 0xd9406481f71386 0x6cc09588290162 0x22142f387cd0106) (w 0x400a02fc1b5039e 0x1f7434e40b1803a 0x13e02788ae8193 0x2352095c66d1195)) (q (w 0x34420d9c81f0276 0x3ac1f841b5885a 0x3041968193095a 0x1f3416b80c281d7) (w 0x223c244848b1122 0x30b40d18ace836f 0x2fc54882c70a82 0x68e06083090326)))) (q (q (q (w 0xc2428384030b69 0x66401782f30346 0x3ac060851d02da 0xbe05f84f5111e) (w 0x30417680bf058d 0x1db453d8a88861b 0x222c18685710a96 0x20a41bc84f70346)) (q (w 0x2fc0b681690332 0xc36291888f01d6 0xfac54380310b69 0xc605f888f07e2) (w 0xc442383e302e1 0x223c07581930582 0xc4097830c8063 0x118c0db8b128063))) (q (q (w 0x68c49b840d1116 0x105c01384f70612 0x103c0cc857d06f2 0x1474017843f02da) (w 0x29c07580310966 0x2fc060888f0326 0x2bc415a8890805f 0x248408186988063)) (q (w 0x29b43928031112e 0x41c0d286df121e 0x162c616841909ea 0x4bc259843f005e) (w 0x17fc41480c10a3a 0x3045704031817e 0xc601880bf0207 0x40a0b8c0bf0bf5)))))))) (q (q (q (q (q (q (w 0x474112805f17ea 0x241bc803102e2 0x21aa018c0bf0182 0x16a403f8f83148a) (w 0x13d420784f1157a 0x58c07480ef1052 0x16c01888470826 0x12cc28e843f025e)) (q (w 0xc601780bf0182 0x2f7c1b8863f0bc9 0x16e44b8883073a 0x7ac4148ae91811) (w 0x16c17f816d02d2 0x314440583a9025e 0x2fc06087cb0a8e 0x1ae42448523005e))) (q (q (w 0x2a0c4458e1b0eda 0x16e27b888f0062 0x2a1c74880ff10d5 0x5b40b481eb1052) (w 0x22141ac886a8207 0x2f94054873f1386 0xb142de843f07c6 0x5ec2b480ed0206)) (q (w 0xbc0608845111a 0x1db4397848909b2 0x222c70d876113e6 0x100c20d84f71506) (w 0x10045448107112a 0x223c05f803100b6 0x225c2e082c48153 0x2a4405854f02be)))) (q (q (q (w 0x1d843e0802f0b16 0x13dc541888b1c36 0x8aa054c88f0062 0x162c06085d9048e) (w 0x386c3b087c1005e 0xc427b8a831116 0x22440548883111e 0x4740b381048153)) (q (w 0x4bc0748c091052 0x41c054843f0752 0x122402d84011512 0x222c29180bf1122) (w 0x157444780311506 0xbcc2d482448063 0x2382017c02f0062 0x2a1445d4031830e))) (q (q (w 0x19541c0405b8eea 0x2a6477859f0b32 0xe541c980c911e5 0x16742cf8405071a) (w 0x185424f80128193 0x7ec10082a1055e 0x4e2ce859b03fe 0x47178f5305c1)) (q (w 0x23bc32a897b0be6 0x166c0ff81fb0b32 0x177405581ec8207 0x23bc32a869110d2) (w 0x32419488c110b2 0x8040fd8d6f1146 0x40c47380a903fe 0x16642cd897b0b06))))) (q (q (q (q (w 0x40c4738c2f0c9a 0x8040fd8d6f0b32 0x4c47340ab83fe 0x32456a40138562) (w 0x19541c088a30126 0x233c2cf859911de 0x16644bd85830026 0x2ac6b38d6f0b36)) (q (w 0x95c10081ff03f6 0x167c32a837a8027 0x4e47785990026 0x3b22055c5451be5) (w 0x7ec2cd85991c3a 0x16647c581f70702 0xb4425140c98b3e 0x10142fa860b1c5e))) (q (q (w 0x4c2ce859b0812 0x3044c488ce8207 0x35bc00988db1f16 0x8040ff81fb10d2) (w 0x1c5c3928c16820b 0xe542a982e91d86 0x7fc10081fb1ade 0xa840828f8b0b06)) (q (w 0x166c3058e2f08f6 0x21a406488a30b3a 0x40c10081ff03f6 0x153c34840c98be6) (w 0x40e16589cb0796 0x8041b58f8b051e 0x3242ce81ff0b3e 0x41464288a2820b)))) (q (q (q (w 0x80408140c98192 0xa3c2ce81ff0b3e 0x25ec12b41039f16 0x160a082c59b0b32) (w 0x40c43481051b36 0x8040fd8d6f1146 0x239c00988db03fe 0x4e12b80a90192)) (q (w 0x4e009804304ad 0x283a054ccd10ae5 0x1dd444c40c98542 0x21444a405b80b6) (w 0x41600982ea8207 0x151a0b8c0130819 0x4c548417b8026 0x6660098a3a830f))) (q (q (w 0x3a008c0130021 0x4c005400f8026 0x68e0098bae8017 0x27120dbc0130f95) (w 0x4c6e841fb8026 0x8060098d6283ff 0x2a22115c0131cd1 0x4c1f842578026)) (q (w 0xb860098c448583 0x10aa175c0130931 0x4c16b42ff8026 0xc2600984b685af) (w 0x398a186c0131535 0x4c658432d8026 0xe06009849686b3 0x7921d4c01308b5)))))) (q (q (q (q (w 0x4c1eb41e58026 0xcfe009833e875f 0x13321d9c01318ed 0x4c7e743c18026) (w 0xfae0098d9687af 0x5e21f8c01309ad 0x4c36b41798026 0x1c600980708807)) (q (w 0xda002c0130009 0x4c19c40378026 0x2d600980b48673 0x2a0a075c01301d5) (w 0x378410040138026 0xf72100c9b907e6 0x195446343f39736 0xfe41fb8824880b))) (q (q (w 0xfe41fb82688813 0x103632b88c684d3 0x22fc484848916dd 0xfdc1fa85230a86) (w 0x105e14789c28827 0x12ec41780931f79 0x3040c38acf025e 0x10344438871017e)) (q (w 0x1c8c18689b28837 0x106c17980fb082a 0x221c05f8b3709a6 0x33c220dc0c1081a) (w 0x3c7417d442b8726 0x232420989b30e46 0x29b424480c115e2 0x2cdc4f987610e8a)))) (q (q (w 0xfdc20d88bf1212 0x221c1fd88c307ea 0x21c2209c0bf081a 0x2af4049845b9cf6) (w 0x4bc02985e10fa6 0x20bc20983f707ea 0x116a029c41b117e 0x15c05687d30b12)) (q (w 0x14c16082c5020e 0x22fc1fb83f5105e 0x14e1f184130836 0x26ca056c11f0845) (w 0x221c05680530a46 0x14e05f80c1081a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14832844914),(1,36271648783038509220282407),(2,1013431426690416754),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,123709890978009),(11,29233222134314316329596799643072931737703702249482),(13,91284746309640615218200616),(14,16173719607),(17,15101067288),(18,8782530966338704686193726175043598),(20,102816082419832),(23,120408737988662),(24,1135030266030391389),(26,842269349062525062),(27,123709890470003),(28,37783396483989135304392752),(29,6752310067930112245898),(32,76170591614823062465085490),(33,1581239),(35,124836680609126723541549087),(37,36558191914900458220800452084559372427),(38,6752301057430980018240),(39,8043645193032022056987),(41,120405852307523),(42,12281446446),(44,8117414163180929843339),(45,1135012671697158205),(47,123707273224246),(48,8855301948774091194429),(49,1360113478899417105),(51,10551947467966604615705),(53,450590),(54,102816686727315),(55,72845898136035275971076235),(56,76473413541193956875018385),(57,626473225306158197038409457805),(58,1032566818966982759353069953050),(59,1843224),(60,1080966727188471920),(61,1135009369000632363),(62,2398342467801598631953),(64,55010736771250468289724433),(65,1491059),(66,4464621025927287545903),(72,55314813283370765346365466),(77,94905288935630121780789279),(78,10671497271),(81,11585118263981107396634),(83,124259512262770),(84,3579082731498653745226),(85,1013430326775996573),(87,86867928883230),(88,132503634886711),(90,1085468677548400754),(91,842274297670393970),(92,10552519497145680912406),(93,10551947470167238500377),(94,16979845175),(95,14698569842),(96,16846119026),(98,100617462112370),(99,34458075608697675058839570),(100,6530440166857366487054),(103,130872972157190267312922638),(104,297140067503942320619312709666),(105,6855736722962689128352630461120537),(109,37782326473739374294351901),(110,1504246260704862239),(111,91282754682830180862877743),(112,3357667741824142663697),(113,10067058771),(114,1085463729074856075),(115,1139534413333717165),(117,1017933924792713330),(118,120409073836179),(121,7785363769252576936051),(122,842260551828660338),(123,79172890648591),(124,1139544862251032763),(125,120411020255379),(126,8117409665079062012051),(127,4169401058203879596054),(128,508942495712141343),(129,55010294193519434490363951),(130,15100780689),(137,36271648728984866989113378),(146,828762947421626482),(147,1441220604597854264),(149,8265123215508995792923),(150,6161505285384316510222),(152,12323713189484033204238),(156,129361814882671981649944602),(159,1302583),(160,117570471193471488694116358),(163,1139548159443673269),(164,175934074789936),(165,6899906529720154505330),(166,1126034062429274226),(168,788217356501565579),(169,783667021790568474),(173,1126034061355532402),(184,14228750536),(185,824246703410618513),(186,508960090112966670),(187,65974388908055),(188,1085466478256726191),(189,139103053766856),(190,4612194975217422295069),(191,1062186709440144928164131512334),(194,8781487945385206186150),(195,15101272268),(196,117269494288334069109948482),(197,846779546564911218),(198,991347),(199,114860719424487787185266717),(200,56221470619500446474534938),(201,124259512238194),(202,67707889498586170505527350),(203,123709890470002),(204,132506252378321),(205,100616052662426),(206,9335178524913632362650),(207,9298140900131283918875),(209,132506252443808),(213,15033966688),(214,819734300642762767),(215,1859699),(216,79172890517519),(217,981870488727281691),(218,130856447975590),(219,121510733349021),(229,9298140883639951908880),(235,1013412731167154326),(236,124258102993071),(240,16980516978),(241,72543814300103158304342058),(242,1139534415279677585),(243,134705409581170),(244,98416089710726),(245,124804368777350),(246,18942837739919233370488918268981927970),(247,8855306453474438545552),(248,2951812344557387202577),(249,12416639149),(250,1080964526017429616),(251,16845856882),(253,1139531116342493384),(255,123709286916241),(256,71938207548049187241558176),(257,23757471843),(259,1324087979945549830),(260,1085468127255675049),(261,124808731189362),(266,138003944464498),(268,1288059733152096281),(270,2398346975798534291481),(274,619036518643388704525888225426),(275,1080983763846643793),(277,842273747646120104),(278,134705409843314),(280,1771099123350428106766),(281,8892267494516890919078),(283,990912328102273183),(284,101167352111155),(286,123698749366295),(287,4888650036807507129029536399187997),(289,247607957051772772851671777286),(290,15973703794),(294,4169256925422543880209),(296,6936818045460558168178),(297,9335178524913632428186),(299,121510129402006),(300,95669055742090),(301,837771247798804618),(303,1630371792168960091),(304,972873186688491658),(306,8855279414832968810608),(307,47688082829932397457944366957449158682),(308,1558314197057232963),(309,1504252308689903647),(310,9334921798841399623852),(311,842273745968218226),(312,62870562857093628412641416),(313,16980492402),(314,75566239389997535134605482),(315,8781213191168085155900),(316,824246153520504977),(317,4169401050506224386062),(318,4169256927621567135761),(319,508960090314203165),(320,136129065463146919049809389030130734678022),(322,11142342363015744405542),(326,819754100241612915),(327,16980598898),(328,139104664330354),(329,120410684416114),(330,8855419042361449373723),(332,1504264404056006673),(338,58337386131912050047328310),(339,1076463127560872050),(341,986376289995858059),(346,16174768242),(347,123616834470152191827386402),(348,14161174642),(349,981871590654828571),(350,102816619585650),(352,120406859235442),(353,100617327632498),(354,120410080493682),(355,9298285037315499376754),(356,15973441650),(357,1139544861982818418),(361,842273746773524594),(362,3357667741824142663694),(363,1085466478256726161),(364,864757655418904640),(365,4612194975768923045914),(366,4422025845074074725790664551161887),(367,1139542662221308018),(368,9224358436237267411098),(369,1098993770350174322),(370,9335178530961013506163),(371,139103389261938),(373,986388934044049522),(374,1126024166489366642),(376,1126024165952209010),(377,120411020378226),(379,837770146676269171),(380,119860794826867),(381,118759537926258),(382,563003285842419729),(383,139103322218713),(384,101167351988383),(386,1085498366912831537),(387,8043492070650060669041),(388,986407079878688882),(390,123709890977992),(391,37782916774041237999403034),(392,990912325082046578),(393,128150416794022560659816468),(395,1139548159779283101),(396,1139531115805499549),(401,58034195288653183261827114),(403,75565944345627861633458190),(405,1085463728604979342),(406,123709890961565),(407,1418666320295337998),(408,833266548525621398),(409,6863013045421294633075),(410,292764215570456607),(411,37782289463144991978414097),(412,626454183912765950797248815218),(413,1558361475654311967),(414,1012669107979486760398422941730),(415,8080516178031825715357),(423,9298285037313687175282),(424,106694824744848143994814544),(428,123709890822301),(430,842273746303631424),(431,1558361475654434842),(432,123314123386405014953541657),(433,9298176929482153582706),(434,12886392889),(435,9298285037313351630962),(438,7969669030370274263054),(439,623979815212848661163731550350),(443,563003285842550801),(444,120411019862130),(445,134155586986098),(446,842274297670066290),(447,76471457997153916479946886),(448,132505379938449),(451,9224218816401005461676),(459,2398346971951317467174),(460,34155733486824979280683033),(461,1080950780377014302),(464,1080950779504091151),(465,4169432579004432842799),(468,626464158879100993865957761038),(469,842274297670320242),(470,4169450602748791193647),(471,1013430876665798801),(473,123709018439840),(478,824256600089125002),(479,1139531666702352588),(480,8302025745496796176498),(481,1661890389269217327),(482,1139516820677722269),(483,9335178522162302787698),(484,9335178533709792256157),(486,16980336815),(487,11677196303),(488,41874454786647334155798229902417960974),(489,1139534962686836850),(490,76473413374560222248796275),(491,98967926169768),(492,29319845736435871566487583),(497,120407999996018),(498,76170591758953643703533615),(499,102816619225202),(500,1360119526280519697),(501,98967590600871),(502,562985691509022737),(503,1441252493656334396),(504,9335065931624278605939),(505,1012731670813146649329471389730),(510,105565532872872),(511,14794739153262386675778),(513,1013424278790725789),(514,942147),(515,1139534962821079154),(516,1558295503346032671),(517,139102919499930),(518,548919),(520,562999985160142877),(521,131956093108291),(523,16979976306),(525,123709755899971),(530,6936818045462101983346),(531,7464223873909382364845528995692578),(533,2398342468351354445850),(535,1099009712664666226),(536,157792602693688),(537,1126024163938689138),(538,11142090152090762821673),(539,7708172398803540427430645098569757),(541,1017933924591100018),(542,157240296464401),(544,139102516559986),(545,1071980968410489001),(549,27808651491859996669722653),(551,14631395471),(553,1139534415279677597),(554,8338905717896994242674),(555,6936818045460960821362),(559,1139543211574403187),(562,120409074024595),(565,14094090329),(566,1504262204294520846),(567,3357676757270472679438),(583,13578388967448719925321),(589,8781668094868395991155),(590,842273746303672434),(592,2398346971400487780369),(594,292766965087723537),(596,1522279351851835410),(599,4206267508811085766687),(600,120960977641586),(601,120960977551474),(604,127556637737075),(605,986388934379659398),(606,8302007660718669905934),(607,1657386792527601681),(609,842273747041992818),(610,16107044919),(612,1585331396774953045),(613,4612122915974116999197),(615,846779546565034098),(617,14698274930),(618,1085473624679514269),(621,8080381054647694049400),(622,71937949289132404038295718),(623,75564763627946491797192819),(624,4169256925423617785887),(625,981904029939548275),(632,986386186137419890),(637,227051231723534),(639,1585335795895246939),(649,1771099123350428139534),(650,436899746356256785),(662,4612194975218026373149),(669,824254949479309426),(680,12765583798203610259485),(683,1013431422797365278),(685,1126024164207124594),(686,16175030386),(687,1585369330999894074),(688,120411019985010),(689,1771099121151404851217),(690,4169256927621567168529),(691,824246153520488583),(693,9298285037315364544626),(694,13577366650331427512367),(695,824250001945419890),(699,9298239982621621100591),(700,1441253593973268539),(701,9298167939323516395550),(702,120406120915058),(705,1425454),(708,333304858486759446),(710,6752256015937081335950),(711,2398342472749400956954),(712,109420552339986935670194202),(715,1134993977180651535),(720,6936818041062712983666),(721,12550791282),(722,131956428898385),(727,1013410532143808657),(728,1504264402646474766),(729,1080994767620743334),(734,1126020313701761138),(735,16980598874),(736,1630414673927872610),(737,1621361843598065704),(739,508960090112999494),(740,1013409982522318905),(741,193528610037857),(743,6715330995445109481526),(744,9224471030622978203762),(746,864791743568101510),(752,436899743470403601),(753,13429788193594314162220),(757,824246703410520199),(758,8855148803294063091727),(759,9335178521612949799069),(765,14094090375),(767,990912328639144095),(771,8043618171438351753274),(772,8043645193034236928064),(780,4612203982417885093917),(784,37783211921946417352228890),(789,1139534414742806685),(792,4427511344655111544858),(794,9224358427989453955211),(800,1139531116342124698),(803,1071952929722081295),(804,16107618416),(809,138554908508340),(821,124523824041332732282282032),(831,12766128789284396204058),(832,2213875024314985848846),(838,122407429003680743806222365),(845,76473782525632622575976627),(849,14351864145614343323654),(851,14499438098204019736582),(852,1022417731935420554),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,13023964328120946270267),(858,1080943082922696719),(859,3514655),(860,3547451),(862,563012082338324509),(866,3514641),(868,14462490561363849658374),(869,1008893184392421391),(870,12987516721075648184345),(871,3449113),(872,3547417),(873,623987673119901088177629610031),(874,102258943934521),(876,1292568831210217497),(877,623997344747949569275357003930),(878,279807093454703750718750580767),(882,36269877760486248263516184),(883,3547423),(886,14499591248083033849922),(887,219910379552822),(889,3186983),(892,3350823),(893,222109402808374),(894,1558295504352665631),(895,12885844032),(897,3481903),(899,4612194978516963909661),(902,65892212823396703455666190),(903,86871284777103),(904,224308426063926),(907,3383611),(911,138553095848011),(913,80273610948675),(916,72543814300094362211319834),(919,3547457),(920,3187043),(921,12765583798204147130397),(923,3252579),(924,14942313105852063088706),(925,15052993570294320398402),(931,3481935),(934,3187027),(936,3318099),(938,4612095881731364872221),(941,3514715),(943,711649014735487006),(947,6419980398040183128095),(948,1589876233792323632),(949,3285347),(951,3285357),(953,1080944184179867760),(958,1080963972637270070),(961,1080969470195408960),(963,123323420671525002857349186),(967,80273610948728),(968,86865781137438),(969,824256592706215966),(971,15906463915),(973,139104395944111),(974,508966138500882520),(976,1080969473349263407),(978,1558314196654088221),(981,1441187618846343197),(982,106115490021536),(983,14020088496555249074219),(987,3416445),(988,72542264494361293573505055),(990,14832844982),(992,3383659),(996,9224214307853307166858),(1004,8043618172539943247899),(1023,8043618185727237677083),(1027,13577312604387119996975),(1038,986376289995956359),(1043,1072086299601892661338254336017),(1050,37782289463144991978414102),(1051,7084373980904422686870),(1056,1360119526213337119),(1057,4169401058205087760431),(1059,819735405792378934),(1062,864771402066083904),(1065,981864992377716826),(1076,1135006073687965820),(1156,1504264404458881094),(1159,3383583),(1165,1288079525166702614),(1167,157784281120816),(1168,1139540462862344379),(1169,8264979067335235330075),(1170,123159866671313),(1171,3383599),(1177,1013397337870090382),(1181,1414228693312036911),(1183,1441214007528063023),(1184,8855419025868775497821),(1185,1734183115005848895502),(1187,1288079525166702606),(1188,1080956830509563958),(1189,1360119526280519694),(1190,91280762353413122446049294),(1192,1013406134097330321),(1194,100615985512590),(1196,138554908508345),(1199,132506319249577),(1200,1080959577744744497),(1204,1288059732078305294),(1208,1071952929722818609),(1210,4169256925423617753102),(1214,2398346971950243561486),(1217,55011991514685236757053486),(1218,3514721),(1221,29319845686888028321480733),(1223,1085491219751575712),(1224,2951812344557387202574),(1227,707150362641645626),(1228,3383643),(1231,3416379),(1234,1134987379708313724),(1235,539769061058762446553242501160),(1241,1126020867820241035),(1245,3547439),(1248,100617260753046),(1249,2048175),(1251,1957934),(1252,14315123807345938333762),(1254,12215107614),(1260,138554640179401),(1262,824241204979908742),(1266,12886392896),(1268,15033876576),(1269,16980492507),(1270,2398346971951317434382),(1272,986388934446801043),(1273,3383631),(1277,3416411),(1283,100617059385486),(1286,87421711687819),(1287,2398328957551734079502),(1291,6752310067928769839134),(1292,3579082729847037091862),(1294,3481969),(1295,1135030266030686301),(1297,11585118260681767100442),(1298,1441187618644942865),(1299,2398328957552807952398),(1303,120960977428627),(1312,1360119526213337102),(1313,2398346971951317467150),(1314,8781487944834846146698),(1315,13577312604388730609711),(1316,117570471175457090184601610),(1317,4362543159),(1320,102266259308587),(1325,1126020314104586387),(1328,3481963),(1330,1139548160517701813),(1332,1630362444843409455),(1333,3984830019282997207066),(1334,3416427),(1335,34458075586179676921987090),(1338,134704738697353),(1347,14094229639),(1351,360328654200455182),(1355,12886417581),(1360,101167352119471),(1364,1130512370671730834),(1365,6752292045284460085382),(1367,9664618512),(1374,333304857412976654),(1376,14094508182),(1379,103916131229846),(1383,1126020317460406426),(1384,6973675491067398676618),(1389,1013430876196315281),(1392,1126020867820241100),(1395,87971600752655),(1400,1630371792168960074),(1402,1558296054712229917),(1404,3615976219646072799274),(1406,16107069552),(1407,3579064711049407315990),(1408,3579064711049407315982),(1409,1288061931101593622),(1412,12765709902292852490266),(1415,986394431937814670),(1417,436897547735875654),(1419,1657386792527921249),(1421,193522167455817),(1423,1139516820946149533),(1425,29319845722916825340444701),(1429,563012079788089361),(1431,12214345785),(1434,2048241),(1435,14094360711),(1437,109413756493959),(1438,13577312604388260847663),(1439,4612208486017445355549),(1440,190771777732688),(1442,123159531110550),(1446,138554908508349),(1451,11584965138294637977631),(1452,87971601719431),(1453,138554640040137),(1454,360328654200455185),(1456,12765561280205473407007),(1466,1008922878858035335),(1476,157232243359761),(1479,360326455177199633),(1484,8855509136346511917190),(1485,123617277192009961460531234),(1486,4612172457219889520669),(1488,508947441903681553),(1489,981886983818403975),(1494,2398346976348290105366),(1500,12323397906179002908752),(1504,1022614038431003756020789370922),(1506,4169432579004432842800),(1507,292766964282376209),(1514,14496194631),(1516,8855279415932480438384),(1517,901329760961728951386278281259),(1522,1504381501306388552),(1525,2028448957264014187361745860968463),(1530,15034163405),(1531,16175087817),(1535,130857051807879),(1536,824252750724522122),(1537,4612231007314788229180),(1540,3579082725447916797974),(1542,828762947488833683),(1543,14497013895),(1547,1441220604597854256),(1550,842273746773524627),(1551,102816619479187),(1557,1288059732078313497),(1558,1126030213669077197),(1559,1080988167665213608),(1561,1657393389933232225),(1562,100616723611694),(1563,1080988167665156142),(1564,237499880882190),(1565,101167352119342),(1567,819742003734659211),(1569,1585335794821455960),(1574,52174511276858908223245567086349860904),(1584,14496686215),(1585,1630356946144419851),(1589,2028404386283927206967234424619014),(1597,16980492475),(1602,16980517051),(1605,118760544723082),(1607,87421510336647),(1609,157240296595487),(1611,1441187618846277661),(1615,4612194969170108440593),(1616,4464548965583463874585),(1618,123615100291544634567647238),(1619,1441220604597829685),(1620,1441220608355999797),(1621,117269494144196338226946082),(1623,4169401058205691666463),(1627,1441187618846318617),(1628,122105197422654854925770786),(1629,1139531114798727325),(1634,37782510941170765541007377),(1636,8892402629996925550791),(1639,193528878342232),(1647,226505905635416),(1650,1288079523287638030),(1656,2398346977998698528794),(1657,9298023808193931870364),(1662,8781487944834846253198),(1667,8117553796213009236106),(1668,101167352111254),(1671,102815075917971),(1684,986391685037899935),(1689,11806479192865622056977),(1690,1139531115805270173),(1697,8892402614602286325936),(1699,86871082655759),(1700,1657386792259026961),(1703,8855274911783164182555),(1705,864777994169081871),(1706,12483190842),(1715,810742502202261534),(1717,4612194975218428936206),(1719,864790096045736000),(1723,1085464278964977830),(1726,436899747496861710),(1731,824250002012627091),(1737,119853277724761),(1741,4612194978515957276719),(1742,183624549400646),(1743,183624549400590),(1744,87971601817747),(1747,96217939001479),(1749,824246152782233734),(1751,193520556769297),(1753,824246152782291087),(1755,109412078534791),(1757,52594139911488624389079174),(1767,972892980448051346),(1770,8892141388779454971934),(1774,193521630584924),(1776,1071958978312134825),(1782,190221686366234),(1786,131957033476281),(1794,1071953480082833547),(1802,842273746303697030),(1805,193521630584920),(1806,16779190447),(1808,4612208486566060294173),(1810,1134986279256858705),(1830,8117553796212875042955),(1833,199018182041642),(1836,71937580309205586516566160),(1837,9335115474518849102011),(1843,124806650757288),(1848,15973703867),(1851,1012654900665982928595003260938),(1873,101167352037511),(1874,10604142622),(1877,101167352111263),(1889,1414163272303001647),(1891,414381197456826390),(1893,1139516821147631786),(1894,16175194158),(1895,837769589873303595),(1905,15033327712),(1907,14630674522),(1915,1504242962169978911),(1919,1441214007528095791),(1921,1621361843598065703),(1922,216198623187427350),(1923,10551947470166701629462),(1924,2398328957001978265617),(1926,27808651491857247890653210),(1931,122408351372412926619615298),(1932,123315045737123898500644930),(1937,224305204486150),(1938,21763284487978060213207046),(1939,62871485216827956612153484),(1941,71938170654565987691913382),(1942,1126006022265364637),(1947,1657386792259166225),(1948,940939006552386073971858432026),(1961,1085491220019667089),(1977,103916131229862),(1979,1288079525166833695),(1985,819741997224288271),(1986,157233317142550),(1993,864770297587687439),(1995,1558314197057232922),(1996,9298140877039728304144),(1997,8855419025868774957083),(1998,4169401060404111015983),(2004,562999983280988174),(2007,12215091228),(2026,1288061931101593614),(2029,102262634831915),(2031,14631223386),(2033,9335178535360402038965),(2039,1080966172666880043),(2042,16912924796),(2046,837756396002205711),(2049,12483739706),(2062,981886981401468955),(2063,102261091672122),(2070,1134992876058189917),(2072,9298239962829606887517),(2078,124806851911818),(2082,414381195577737230),(2095,8854874055125128962070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2545722 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc2068b37110d 0x30b422e8cc8815b 0x10ec2f9844d09ea 0x12cc05687230232) (w 0x104c060840d110e 0x2c8a056c053017e 0x13dc44d8811060a 0xbac0b581590be6)) (q (w 0x221c02188ad05f6 0x104c20d88bf081a 0x15340b743058a46 0x48416082d304ae) (w 0x10344438723150e 0xc140568053017e 0x1cc1df4053815a 0x232423d80c302f6))) (q (q (w 0x76c2658b1305ae 0xd240dd834b062a 0x9c0168b3b1022 0x55427b842d0066) (w 0x158427a84bb02d2 0x2fc029811f0582 0x10c45683f707ea 0x22fc060840d110e)) (q (w 0x2a2013c4130836 0x1c8a019c3f907ee 0xf24008800b001e 0x2324408828f078e) (w 0xcc29185290a56 0x9c45e8199117e 0x399c173400b88f6 0x204414783c70792)))) (q (q (q (w 0x148c294852b1192 0x22f40198027117a 0x9c0004011804e 0xfdc1fa84728067) (w 0x20bc0e1881080a7 0x27ec28884090276 0xcc2c280530e8a 0x4445f82c91136)) (q (w 0x22f41fc83f70016 0xce23d85f3004e 0x130c43882471135 0x176409782410412) (w 0x1d144fd8a6d0a22 0xfec1fb83f51b3a 0x22f4206888707f2 0x11ec0198053804e))) (q (q (w 0x1ce2948c028067 0x22b41ca8027117a 0x2a620688870086 0x27641ac823f1021) (w 0x232405488bf0b02 0xfdc15a889b03c2 0x10344438043115a 0x231c2f98027117a)) (q (w 0x102444d40338066 0x276420182c9105e 0x1e2445f88110eb6 0x2be42ec85290a66) (w 0x17cc1fc83fb07ee 0x2a601388bd1192 0x2a2056cde106d1 0x385441741558482))))) (q (q (q (q (w 0xf9c23c8ef700fe 0x4bc28887590e8e 0x2a4123889b0986 0xfd40aa8e1d10e2) (w 0x103444383f907ee 0x2a20aac027117a 0x7dc44d8871048e 0x100c41740a982aa)) (q (w 0x63c20488bf1022 0x1c5c4cc87b704d2 0xa841ed87250e4e 0x84c05a82330696) (w 0x2d6c44d83950152 0x10c456815503ee 0x22f4464840d110e 0x140c45f40a9804e))) (q (q (w 0x2c23d80330022 0x2a423d80530152 0x2984578400b83c2 0x9bc09785110eb2) (w 0x230c1fc83fb07ee 0x232420688870016 0x281a008c027117a 0x1f4c4388097006a)) (q (w 0x20bc1c6827d0b12 0x46408f82510e46 0xfd400881070242 0x221c02188ad07ee) (w 0x4600588c3081a 0xeec19c858910e1 0x47c1288723105e 0xfdc1fa81210232)))) (q (q (q (w 0x41c008840d110e 0xb4c2d582728067 0xfac1dc818a806b 0xd42ad84070e46) (w 0x8bc00881f7042e 0xcc16982bd0686 0x28a008c40d110e 0x105c50388c90482)) (q (w 0x1ae40a28043115a 0x1d1c77b88710eba 0x9c45e84090eb2 0xfdc1fa80111136) (w 0x325a019c40d110e 0x1f4c3ae82bf0e5e 0x70c0e385111022 0x47c4aa81bb025e))) (q (q (w 0x10c45683f907ee 0x4444d800b1186 0x10344438027117a 0x255201ac033105e) (w 0x1d144fd8511025e 0xfdc1fa88bf1212 0x230c01388bd07f2 0x221c019882f0016)) (q (w 0x66a019c035081a 0x4ec408812f0386 0x102441783f90a22 0x1fc23c874513f6) (w 0x22f41fb83f50066 0x221c008889b004e 0x14044634011881a 0x4445f87f30b8e)))))) (q (q (q (q (q (w 0xfdc1fa800b1186 0xf8432381a88017 0x2a008c72f0dce 0x50c0d3400b880a) (w 0x42473b4027811a 0x6bc0fb40338016 0x159c506884c806b 0x1a6445d405384f2)) (q (w 0x20b2051c2470646 0x17e478380df0b5e 0x97425485e301b2 0x1cdc1e587510f1a) (w 0x80c53284330eee 0x22c4729867f0b16 0x1c0c53086b70eb6 0x1c7422c86090a5e))) (q (q (w 0xdcc5358f0d0e36 0x203c1b580a3071a 0x111414789e5009e 0x142412383231176) (w 0x37a051c5090002 0xa4441683af166a 0x129c291815b1eee 0x19fc28782e91162)) (q (w 0x1ae43ad83750aa2 0x1e2c3c489bb0dce 0xa3c05185db14d2 0x1424027880f088a) (w 0x13e12383231176 0x8421080491e49 0x3fc0ba8b0101aa 0x2c2448093195e)))) (q (q (q (w 0x12648f81a68043 0x5c2051c6d90431 0x5a464740a98956 0x3fe04c81bc81bf) (w 0x5ca0a1c6cd0fc9 0x9e46dd4155837e 0x4540a7800d0012 0x5be56d8186829f)) (q (w 0xd220b9c1050fc1 0x19220c7c34707fa 0x5b43b9419987ce 0x27042c1419b82d6) (w 0xdcc1118c6a83b7 0x1ae43d583df196e 0x54a104c00b0e5e 0x40c40fd843f1382))) (q (q (w 0x184104876d0ae2 0x42c4488043116a 0x239442e80cb021a 0x3c407780e9025e) (w 0x56440d816b114a 0xea20a9c1631072 0x148c818853717d6 0x120c23e87610ae2)) (q (w 0x54c0d28aff121e 0x13bc560840f09ee 0x239442e80cb09ea 0x206c07880e9025e) (w 0x2c0b1883902b2 0xe840ed889082a7 0x229440d8fd51856 0x3fbc2ec41fb9072))))) (q (q (q (q (w 0x12cc2c58583087e 0x192406084330a76 0x237418688f70caa 0x29b40788ac102a6) (w 0x3bc0b181fb0dbe 0x1ff40ac812f02d6 0x2bf417580e981d2 0x2b3c22640ef9122)) (q (w 0x19640608293058a 0x3a6074800d01de 0xf7c1ee82231899 0x15ba077c72f0d72) (w 0x25042b840f18426 0x58e32c889082a7 0x3c2096c34b0259 0x4fc448814f15fa))) (q (q (w 0x7ee1e9836882d7 0x23740a980e30e65 0x7b20a9c81b11a2 0xd6c078858312c2) (w 0xca442e88f715fa 0x10c45a836b00c2 0x826005816b0ffa 0xf7439289271481)) (q (w 0x160c03f834b040a 0x25440dd8c0d1b0e 0x26140a98209038e 0x22d403081390eb6) (w 0x4ec1b58043022a 0x3a4468816b1036 0x2bf407a41158c92 0x3d608a88a502c2)))) (q (q (q (w 0x367a08ac2a70591 0x1d1c0cb858708f6 0x1f6c0448b890dc6 0x234408a8295020a) (w 0x224407a883901d2 0xcdc4684115898a 0x4e607a883901d2 0x160c4b080870091)) (q (w 0xd6c09c88f9082e 0x22943ed87fd11ee 0x3a407a8839052a 0x4540e681cf116a) (w 0x9045e38582810f 0x133c2618079071a 0x73c45a808702ae 0x192408a81cd0fb6))) (q (q (w 0x1f6c2508582810f 0x340fa81050122 0x10c45a80f51072 0x20e44528295072a) (w 0x10c45a80e901ea 0x3f607e8368822b 0x7344b085ed144d 0x83c01b834b01fa)) (q (w 0x160c60f806d040a 0x21c07a811500f2 0xdfa07ec043116a 0x456006800902ae) (w 0x160c4b085ed0091 0xbbc05641399072 0xd2c09c89c10bee 0x20e414a8043116a))))))) (q (q (q (q (q (q (w 0x340fa80e901ea 0x4e41ad88f682a7 0x10c45a81531a12 0x3a407a8839052a) (w 0x45400681f50ffa 0x58c08280fd11f2 0x15542c34087810e 0x2f6c72940fd8766)) (q (w 0x9c0194115888a 0x4543c586e7034a 0x1d4c3b5876f0406 0x14bc29884a90e9e) (w 0x32c3d28af50a22 0x20e47cd881b10ba 0x111407a80870ffa 0x32e07488d115fa))) (q (q (w 0x24c08382c303b5 0x19c67281a51122 0x2344065875d0dce 0x3a441c8f9b1036) (w 0x3d404387fd15fa 0x21e005824280cf 0x1aba065c00b0d59 0x2c1ff41158016)) (q (w 0x54e00587388273 0x1cea0abc00b1391 0x2c37641638016 0x65e00586a282d7) (w 0x32920ddc00b0d4d 0x2c0f641cf8016 0x7b60058f1683b7 0x29220fac00b1e31)))) (q (q (q (w 0x2c0a042098016 0x9600580248283 0x11a10cc00b06c1 0x2c00b40478016) (w 0x90e005868c802f 0x99a12ec00b0f0d 0x2c41342678016 0x626005818884d3)) (q (w 0x3e12005c00b0501 0x41c09082510862 0x1c9409784fa84fb 0xa0613e83dd04de) (w 0xb02149c0430c91 0x1140d242958336 0x1b9c368801712d2 0x15c4525876d0e5e))) (q (q (w 0x48429188910ffa 0x2394160851d020e 0xde427b80bf10ba 0x4a40c08570802f) (w 0x1b8448786cf0ec2 0xd34086821d1856 0xaf40908348808b 0x206c02287fc8253)) (q (w 0x7dc00b812f02be 0x13dc46e8293116a 0x2a1c094889106f2 0x37c41c4017817e) (w 0x23da00bc57d002e 0x34a43fe838d1942 0x148c46e8293116a 0xf8c0fb80bf0a3a))))) (q (q (q (q (w 0x5c0cd80e90ee6 0x1dcc1f184c30246 0x3a400b819b052a 0x18d41b785a0802f) (w 0x16241f180570b06 0x13b41bc840f0ee6 0x1474129843f0026 0x2ac07481f70a42)) (q (w 0x11614980bf002e 0x1140cd81210c91 0x4c0024045820e 0x4745ec85ff159e) (w 0x2fc0fb80451072 0x17ec14a4005802e 0xda2002c0bf000a 0x62c1a18949158e))) (q (q (w 0x192432b82bd0692 0x6643b988f70526 0x411441c401780ce 0x9945ec83a11282) (w 0x1e41378583025e 0x1446881990c92 0x342002c01711ba 0x88c151835306b6)) (q (w 0xe841c6897d0502 0x9442c187fd1072 0xca403c8121023e 0x22d400281070c92) (w 0x1642e88e50526 0x156a00bc1a10fb1 0xca4058404583ee 0x2ae33885ee80f3)))) (q (q (q (w 0x1752029c04300a5 0x3402540b18086 0x1f1c157894c8097 0x1f32068c583105a) (w 0x22144418897193e 0x2fc28e40df9122 0x11407541298182 0x3ae1058b36808b)) (q (w 0x52a031c2af00c5 0x21a41178c1f07ce 0x27020a5c425063a 0x60613a82551802) (w 0x7dc0c08a970295 0x52e1b182bd0086 0x7dc13a82550779 0x9f41694181857a))) (q (q (w 0x109418e8869045e 0x20fc0f981810b06 0xd2c02188bb0296 0x606455814b86c6) (w 0x1c941ef8b350aed 0xd0c08381a5121e 0xedc36d812f0302 0x22ec15e81f703fa)) (q (w 0xe341b585830086 0xc9421782c88317 0xaf41d5820f10d2 0x62e1b5818b0302) (w 0xaf41be82510685 0x2dc0c5814b0333 0x15da05bc36b0302 0x9542c18397056a)))))) (q (q (q (q (q (w 0xe340b2838b0482 0xdf40cc8205134a 0x20fc0a581250756 0x22ec15e81f7016e) (w 0x54c3bf40b78086 0xb4411941258b86 0x1b4c2c1414b8426 0x2dc194849f0296)) (q (w 0x1d3406988028297 0x2d40ab84f70696 0x12042c184c1097a 0x1b4c822846f090e) (w 0x52c3f0859716ba 0x22ac19488f10e3e 0x20fc05b819f11ae 0x54e76185828297))) (q (q (w 0x318a0c0c10712f9 0x1224193418b888e 0xc2c21481128337 0x1d841ef83e11c36) (w 0xcc468441f38e4a 0x8ce0d78bf6843b 0x94645781451131 0x23c129c1bb0d91)) (q (w 0x99601389471236 0x56a13ac0430105 0xf120adc321062a 0x51e58f828f028e) (w 0x5ba03bc0770fed 0x161213ec1e505fe 0x1124170416f82de 0xa4e15c85d08503)))) (q (q (q (w 0xa560f581e906cd 0xb2627984e309e9 0xb5216bcf990fad 0x8d41eb42e7891a) (w 0x138a14ec29d053e 0xa7e34982cb0ce2 0x56625a81590a35 0x361c60685ad08a9)) (q (w 0x417c83588597 0x61a174c1870b0a 0xba41d942eb892a 0x55404e884685d3) (w 0x28340df8b591b42 0x12d408b84ee813b 0x88e1118434837f 0x160a127c24f0b05))) (q (q (w 0xf7a177c6e71f0a 0x13440b842f98722 0xc1606586f685ff 0x30ba18ac9231195) (w 0x774145431d8936 0xa7468441df83be 0x202c35e8890853b 0x87414e43219106)) (q (w 0xa3c70e429d8426 0x1fc19581b08647 0x11142078abc864b 0x84c19281af03b2) (w 0x2d5a19bc1450663 0x22a40a28a510b22 0x267c4fd8a6d0b06 0xce62c18f770dbe))))) (q (q (q (q (w 0x20c46a88a9066e 0xb4426e43378caa 0x84c05a82fd0f9e 0xc540a287ff033e) (w 0xcaa1a3c0790be6 0x17843e7904500fe 0x400c45582130a52 0x1cc4f44361913e)) (q (w 0x279444a8ff5072a 0x12415084dc80e7 0xb5c76343638696 0x22414e832b020e) (w 0x15405a836300fe 0xd1c1b080730426 0xcdc2f982830646 0xcdc0f042d780f2))) (q (q (w 0x67c16e88a88647 0x67e18a8251028a 0x227a03bc35b00ed 0x27ec36984af1f2e) (w 0xc8c0cf81a70dbe 0x1e416b85830126 0x7a20cfc3370342 0x87416181791c0a)) (q (w 0x23c0d481071382 0x5610985f3002a 0x65c1b880d71759 0x80c0c58015039e) (w 0x2c6c0ab81f50e62 0x243c38b87c1130a 0xd2c1ee87250e5a 0x23544668851016a)))) (q (q (q (w 0x14e429a889d072a 0x5041b9401591ae 0x1c5c7c28a41003e 0x32a4392890f124e) (w 0x1db458d8157134e 0x290c15482a301de 0x542c18093048e 0xe5460185350a72)) (q (w 0x1e47ef81e111ae 0x235444e88cd10a2 0xcdc0cf88cb115e 0x20c32a8330802b) (w 0x35540a286550672 0x25f44b8878e811f 0xc9408381210232 0x5062f982130122))) (q (q (w 0x61404481070191 0xda454b87cf043a 0xd2c1098899020a 0x2032044c5f31bc2) (w 0x2d41a580890eaa 0x107479140899132 0x42c77b8d9f008e 0xabc784874b0e4a)) (q (w 0x1b543e78269144a 0x3ea440681050fde 0x22ac04485830126 0x2264801844503c2) (w 0x5404788a11092 0x2260838090808f 0x52c1a58395106a 0x5140d08055016a)))))))) (q (q (q (q (q (q (q (w 0x127c11f40c98506 0x17c22287cd1f5e 0x3244f28ff50102 0x1d9c0a285f303c2) (w 0x540478079008e 0x84c79580b4808f 0x22405c40818be6 0x10f410e408f802e)) (q (w 0x23c08283690faa 0x37840938725121e 0xe542f980b50696 0x19547ef81e111ae) (w 0x22bc44e801511aa 0x4143ea40b9808e 0x24c123870d178e 0x235c1ca80b90b06))) (q (q (w 0x1954457889d03c2 0x56023801511aa 0x8e2023c70f0665 0x267c41a809b0696) (w 0xe54044891b0dbe 0x96c6bb4089828a 0x17cc10980b51c0a 0x16c5d6409b85a2)) (q (w 0x6bc18e40b9802e 0xa1c13181f28193 0x1b7450e87030c0a 0x243c43284890562) (w 0x3ddc32a8afd0dc6 0x3240a5c5830126 0x3242fb814a8193 0x546aa8ee71dc6)))) (q (q (q (w 0x108408940c98106 0xe441c78a1d1e6e 0x2e3c2b286e30092 0x1f7c4a382bf091a) (w 0x12643281450362 0x243c7bb808f0b05 0x207c1c983ef0e4a 0x195447b8049020a)) (q (w 0x20c06480151aaa 0x734038408f9dce 0x23e04786fe80e3 0x17dc684821d0159) (w 0x23e2064c583015b 0x12bc2c18089082e 0x234447b86490cae 0x44e0478015114a))) (q (q (w 0x157c008c0110ed9 0x8544e1414b8daa 0x55e68489c10b66 0x52a0bcc2130bee) (w 0x17dc1098179020e 0x227c24480850b06 0x7cc302414b9152 0xadc38841798912)) (q (w 0xfbc1c8838f02f2 0x1b8c4878a1d0e4a 0xa720c2c3291236 0x160c03f818b8bee) (w 0xca422284af151e 0x6140838197828a 0x23b443288e10912 0x84c26e8aa0830b))))) (q (q (q (q (w 0x19ac2c182a10bee 0x246c4878489010a 0x160c03b893e833f 0xe54471828f1386) (w 0x243c392819f07de 0x1de0a581851236 0x7a20c2c489032d 0x16cc16180eb012e)) (q (w 0x84c68489c1053a 0x1ca425785830bee 0x68403b8107030a 0x1de0a581450652) (w 0x1d1c37e8bd51b39 0x1b7c37184f713f6 0x5144f4891b15fe 0x107c70d40eba006))) (q (q (w 0x26643a387611b3a 0x1d4c25486fd0eb2 0x23410481150312 0x11141ec8a8f0a4a) (w 0x22540758111021e 0x27a424488ed10ca 0x58a046d003028a 0x13f43358bad067a)) (q (w 0x243c29285270cce 0x51448d8c0915fe 0x2c6c06c80c681d7 0x27ec3b086fd1c36) (w 0xc4a063c6df121e 0xadc484838f0e8e 0x58c20780d7019a 0x13f42798bc504ca)))) (q (q (q (w 0x198c32f86670a02 0x3ac083865709ee 0x12241ec85270a4a 0x266419d84f4819b) (w 0x386c2e38761081e 0xf6429380c7019a 0x21140758107088a 0x12240468657111a)) (q (w 0x1de03b89e92006 0x364c1ad80111c35 0x84c2fb88d50fea 0x4408381568023) (w 0x2142c185f70426 0x23544658fdf044e 0x44c047801500ee 0x1de08280168023))) (q (q (w 0x9343e781050171 0x4408984170daa 0x1b54507408d811e 0x2342c18ffd0562) (w 0xd7a046c1130342 0x103c3e784f500ee 0x1d7423a8ef7091a 0x3ff415880250e96)) (q (w 0x23408380ad0b06 0x6844508849088a 0x16a03bc0110226 0x1c7c1f78ba102e6) (w 0x440898089082e 0x1d9c03b8145011e 0xca4047890f0e4a 0x41c0c5408980ee)))))) (q (q (q (q (q (w 0x251c48d858300fe 0x1de03b80891eee 0x177470282a10071 0x48446b8853072a) (w 0x84c05684170232 0x22646a889d0bee 0x235c6a480710fa9 0xe341ca80170cca)) (q (w 0x290c28984e10f3e 0xac40498247004a 0x227446a80890b06 0x44c03b8851119a) (w 0x5e0478011002a 0x4141b287ab103d 0x2002038c90f0e4a 0x225402480710176))) (q (q (w 0x5145978bac8093 0x130406940778726 0x26643a986fd16c2 0x13dc392824b022a) (w 0x1eac2c781090216 0x7fc1b287ed0b02 0x21140a2844505be 0x225a044c05f1016)) (q (w 0x202c03b80890a5a 0x12432b805f0f9a 0x400c22281451742 0x4400b8fdf0f7a) (w 0x4604780150226 0x1fc083818b14a1 0x12bc02a401586e6 0x279444c88af0652)))) (q (q (q (w 0x62a008c011011e 0x15ca00bc213008e 0x972023c47d0a72 0xd4c35880498432) (w 0x32e44f64077808e 0x2261ab8353040e 0x2614023800b04b9 0x1bd404481270e5a)) (q (w 0x42c01981bb0196 0x1dc372400b872a 0x2a842bc88fe8113 0x5e2046c2d10f36) (w 0x12d43c7408f8f2a 0x1c9417c808e815b 0x6bc5fb817a811f 0x50452886208173))) (q (q (w 0x207c02081330c36 0x1060d0865511fe 0x446aa80b900b6 0x7641e740b98a46) (w 0x105409982671faa 0x23b443288e1103e 0x1c1c47f40bb8caa 0x238440f848902f6)) (q (w 0x355432a8afd0176 0x4429181af0172 0x7642c140b98106 0x238447f84151b36) (w 0x35540d7865515fa 0x153c0db82330106 0x4205cc0110172 0x2fdc0b840bb8956))))) (q (q (q (q (w 0x4422f83bf0176 0x40b447040bb835e 0x2ec02d86550082 0x2a2020c0b91aaa) (w 0x6bc22f83bf17ee 0xb4404b8f268177 0x196032895f03b2 0x57428e82810151)) (q (w 0x1dc00f8252812f 0x1b9c09388411f0a 0x1efc09e872f1376 0x18442ed8687061e) (w 0x290c15082a90546 0x1942c18a510126 0x303c557878f007e 0x13dc23d848b01f6))) (q (q (w 0xca42f985710ae6 0x23fc1ca886511da 0x1960d780bb0caa 0xa8430d8aa102a5) (w 0x49c60b86850696 0x1d8c39786b90f6e 0x23fc1ca80650eda 0x3ca032c0bb0caa)) (q (w 0x41c00b40c789d6 0x1cbc373808d0352 0x146c21f84790e96 0x4bc2078325018e) (w 0x6840a081d90426 0x2cdc26d851c811b 0x49a04bc097015a 0x27cc392876100ee)))) (q (q (q (w 0xf4061847b08ea 0x15c028843f1002 0xf643288ed1c9a 0x56407d8bf50899) (w 0x2c0d440518f1e 0x2c043b6813d0dce 0x120c40082190aea 0xc0c65c86b103da)) (q (w 0x5c41c0806f001e 0xfc01e84ab0a2e 0xa8c5ff809700a2 0x290c55782a10552) (w 0x160c5288093178e 0xe540328539011a 0x23b443288e111fe 0x2ec19485f30caa))) (q (q (w 0x1046aa81af12be 0x6bc5fb80110172 0x117c0548ae08017 0x2c041400f8ce2) (w 0x3f5400a8b028017 0xfbc392890f0e2e 0x5645481330726 0xa1a01ec5f70639)) (q (w 0x24c158808f124e 0x22a447088f714a2 0x195401fc58310ca 0x2e00581af007a) (w 0x1062c98595162d 0x972005c00b0105 0x11c58d816309f2 0x2e00586fe80a3))))))) (q (q (q (q (q (q (w 0x1f7c0d8848b064d 0x1a14264813880cb 0x1efc37786fb03da 0x11f415180ef0eda) (w 0x24c1938a430906 0x19404d858314a2 0x2fc0f088ff072a 0x238445488ed0182)) (q (w 0x196008800b0652 0x4403284d3007d 0x1e444a403f8016 0xe4c3184065807e) (w 0x2254454881f0266 0x1e3c2008b7480df 0x12c41888ae11366 0x23fa04bc0bf0182))) (q (q (w 0x148c2a78ddd0d66 0x2384454806f012e 0x2c008806511ee 0x14f4601403f807e) (w 0x78440688ab00b6 0x19644f803f0016 0x15c450382ef0ed9 0x148c1f18057203e)) (q (w 0xb0409485bd020e 0x2fc59b8997058a 0x2c03280c10a12 0x2912032c89f0022) (w 0x17dc1098a0707c6 0xc9c03f8ffd0b06 0x122406081a1017e 0x2c44f8065114a)))) (q (q (q (w 0x350c57040658022 0x199c2b885230966 0xa84392876107ba 0xc9c4be890f08f6) (w 0x38742c180931f0a 0x17cc01f81e100b6 0x4400580c1017e 0x1d8466784b280df)) (q (w 0x69c55e890f087e 0x16c04885830126 0x4bc235806503c2 0x41c27a840f0582) (w 0x2c00880bf00de 0x37840ad836880df 0x2fc2f980c1016a 0x26cc0f582c68123))) (q (q (w 0x25e06084b10622 0xc2408384f71431 0x6dc2a4854d1582 0x2cdc0f080970a46) (w 0x2442c180a9817e 0x1be005801100de 0x160c365832f1445 0x68440a81331c3a)) (q (w 0x41c1028942815b 0x171420a8ac10b6e 0x160c0db86cb048e 0x238c0568091012e) (w 0x2fc59b806f03c2 0x2c00880c10342 0x160a037c5f300ca 0x148c13340918136))))) (q (q (q (q (w 0x206c6a782251faa 0x122442e88e501d2 0x26e0d08093064e 0x26cc0f481eb0325) (w 0x2fc060854f0622 0x2fc59b809b015b 0x4426985830182 0x2b04083905e8173)) (q (w 0x26c04b8523036e 0x134c2c180bf166e 0x2c00880c10172 0xb0204dc06f00ca) (w 0x8c42898107025e 0x68436582470562 0x2ee26985828173 0x1bc04d88dd0172))) (q (q (w 0x196005801100ca 0x44037c657005d 0xfe032803f0016 0x203a032c079005d) (w 0x784054805b0d02 0x91c45880110016 0x1540d08d531132 0x2fc193409b807e)) (q (w 0x2c060809b0f06 0x6846a988b10022 0xfc4f2803f00aa 0x7341e8881e8017) (w 0x29440498bc7155e 0x23fc1ca808d0b06 0x2fdc186800f0346 0x195445481af0342)))) (q (q (q (w 0x176c33882e4801f 0x4bc21388ff0816 0x1e7c1c88395071e 0xdc0128a430a26) (w 0x207c04982b109c2 0xf400a858314a2 0x2194454800f11ee 0x440d7865511da)) (q (w 0x20da007c6ff0016 0x2b441e5811909e2 0x2b45328699044a 0x2b8459b89b3185a) (w 0x150c06080bf0252 0x44007800b002b 0x4c18440378342 0xd12009c53f0a82))) (q (q (w 0xb0c14984f112b2 0x25c1638225207a 0x4c25881291366 0xfe06080bf166e) (w 0x44007800b006e 0x5401f400f8342 0xde0078082802b 0x69201fc0110aba)) (q (w 0x2e843ef8071047a 0x12cc094843f025e 0x1bc324802f0026 0xdc007800b2006) (w 0x3c4f2803f0022 0x3e295844a8017 0x4647b819b11c1 0x1d8428680e31885)))))) (q (q (q (q (q (w 0x14a436f890f13f6 0x26ec0ef8024806f 0x1db43738130804b 0x5ba01fc76113e6) (w 0x2e843ef807183a2 0x19247ef8445203a 0x10c00080790cae 0x1ef4038408d84ea)) (q (w 0xa3c44b8fa9035a 0x202c25785831386 0x234444888300be 0x1f7a038c04304ea) (w 0x4bc21f83c11742 0x2fc009851d0a32 0x10c03c806f0c92 0xbc03882750182))) (q (q (w 0x1c6021807104ea 0x2cfc299861b01b5 0x270c1358582811b 0x1b8c0188747051e) (w 0x10c7ef81a51812 0x40740bb81ab0912 0x10c03c86570c92 0x9cc7fa407980e2)) (q (w 0x3b1c2c185290bee 0x22244458043095e 0xdd204dc0431106 0x144120811501ae) (w 0xb3435c87610536 0x1d744cc807f0032 0x2c2482280270f9a 0x225c294803705fa)))) (q (q (q (w 0x11142c185f704e6 0x26c0838895095e 0x1ffc44480711116 0x1e44228883111a) (w 0x134c00cc2750086 0x7405f8010804f 0x160c049806f2006 0x3040388043004e)) (q (w 0xba008c0190cb2 0x10c00c801104ea 0x6620784b88023 0x35242d882050b76) (w 0x1ee4444401d8512 0x1461678200804f 0x3eba038c01100d5 0x4444827f028e))) (q (q (w 0x444148883005e 0x1e6021888b1122 0x260c2e78b2b0f99 0x30452d8b0f103a) (w 0xd446ee409b8086 0xc8404d88890a52 0x22443be8079112e 0x44414888b1106)) (q (w 0x26e0f080798086 0x135415280510329 0x2a602180111052 0x18342d384f71915) (w 0x14414b80e51886 0x176c2c18761059e 0x2e7412082471332 0x2a440584110aa2))))) (q (q (q (q (w 0x4441488830be6 0x222c4448529088a 0x26c44b855d0086 0x10c038827500f2) (w 0x22a421b88fe80a3 0xcb44c7835880f3 0x7ac5cc409b8346 0x2b610885828153)) (q (w 0x292050c0a10b05 0xa0c12c40a58506 0x30612a85828173 0x160a063c2130b05) (w 0x37542c1409f813e 0x33670285828197 0x160a069ceab0b05 0xa0c55540d7942e))) (q (q (w 0x36e14187c881b3 0xe1a01dc03b0b05 0xa0c23240e38506 0x3a61e6858281cb) (w 0x1092075c5a30b05 0xa0c0c840ef8506 0x426141827081f7 0x160a087c28303dd)) (q (w 0xa0c0f141119b4e 0xa601485828227 0x9b205ac0b50b05 0xa0c13041158506) (w 0x4ce0a885828263 0x160a09cccfd0b05 0xa0c0a7413d882e 0x3c607885828283)))) (q (q (q (w 0x160a068c28301a1 0x2042c14145843a 0x5e00b85828103 0x160a0a3ce590b05) (w 0xf42c1414b8316 0x37740c18372807b 0x1b144c2817f0166 0x252c3808705133e)) (q (w 0x3b3c04588910566 0x19c435080e90be6 0x122c44181c11016 0x20a402881c50f9a) (w 0x10c038888b0022 0xc84041855c8167 0x1440e080b3112e 0x1c444580111052))) (q (q (w 0x2d046f640b38086 0x2cc444813b0a56 0x71440587cd0916 0x20a444580510382) (w 0x4402180711106 0x2ce00081a280a3 0x3a609d853305b5 0x10c017414f9112)) (q (w 0x11ec15981f082a3 0x111413e80fd0f9a 0x4f476781511112 0x225432a88910392) (w 0x1c402180111052 0x5440a7415380a2 0x19540a98897073a 0x17c40588831122))))))))) (q (q (q (q (q (q (q (q (w 0x10c038889500a2 0x195412280b2829f 0x72444a814f0be6 0x10c00880711052) (w 0x1864046401180a2 0x66102801880a3 0x3f2038c0110015 0x2360e381e505d6)) (q (w 0x3f62ee83a5084d 0x12fc045848d08d9 0x2c035414f80c6 0xacc1f441518022) (w 0x1f3424880de82a7 0x37e0a888910022 0x55e008800b1d49 0x46c07f85671745))) (q (q (w 0x2224139807281ff 0x3f618580fc80e7 0x544008800b1051 0xa2400c847682b3) (w 0x56e05f819a8033 0x576008800b1059 0xf2010c0210f39 0x5660ac803d835e)) (q (w 0x5640b1c0851079 0x2c41c88330912 0x4f40acc01102ba 0x9dc05d883082bb) (w 0x271c0ae883f072a 0x44416882b02b2 0x56603888391066 0x20e4419848902c5)))) (q (q (q (w 0x440ac8071105a 0x4402a888480e3 0x103c0ba405582a2 0x13bc27a80f509ee) (w 0x52c079833300fe 0x1c4041811f018e 0x37c04e832081e7 0x37e0388151112e)) (q (w 0x2f02079c0f31dc5 0x16fc76185230c3e 0x9fc1c9898b1112 0x18c3e6809d1016) (w 0x249c38b8ecf01be 0x1c44228883011e 0x3cc3be80850562 0x5444488011110a))) (q (q (w 0x1fc2c6833280c7 0x3f6c1428287040a 0x2194158808f124e 0x4432a86ff1152) (w 0x18c038811f01e6 0x2762e58bb880c7 0x33a079c0cf1871 0x47c03f8db30f42)) (q (w 0x3b8c0318afc82b3 0x18c09e80de80c7 0x28404f89dc81bf 0x47c078809f8296) (w 0x1c403180df0297 0xb0459b84ba81bf 0x13c457815d817e 0x26ec0a987d100a6))))) (q (q (q (q (w 0x47c16c8e1b0eda 0x4444c88851172 0x1df4081415382a2 0x88c11083a28207) (w 0x1be4493801b050a 0x21943888fdb011e 0xac424480851152 0x18c038815102a6)) (q (w 0x47c0ae401b81be 0x1e847c982d4810b 0x6f2047c04f00a6 0x23c44c4095812a) (w 0x23e0a88011110a 0xb5204fc11f013d 0x5542d287a10d6a 0x3fbc222800f1036))) (q (q (w 0x544448808511a2 0x18c4528011116a 0x6e06f80710036 0x1c204ac1670129) (w 0x54400d888b0296 0x4ac21540df80c6 0x91c0898155102a 0x44e46e82b1010a)) (q (w 0x81438b893b0681 0x76c1cb87250696 0x4ae12382b11dfe 0x227c458811301bd) (w 0x1c4031801b1116 0x7ea00dc1510022 0x4446d54063845e 0xaac2f580b080e3)))) (q (q (q (w 0x22ba06fc1c713e2 0x14c06f804f809e 0x33c3a5847480a7 0xac43e7848d0116) (w 0xe541cd80388223 0x2a4066883f0542 0x46409080c704e6 0x20ac41686550192)) (q (w 0x54441e88291072 0x2a64e380110016 0xe4c44480e9112d 0x20c40580bb027a) (w 0x44442888300be 0xf40a540c982a2 0xf6054801b0192 0xf44488067013d))) (q (q (w 0xf600d81510152 0x1e44402839303b5 0x1f1a04fc823020a 0x20c404f8d4705ce) (w 0x20b432a80150562 0x20f441488391056 0x44005801b02a2 0x4ec678409f807a)) (q (w 0xbc1c988891d9e 0x17c04182b11016 0x54400888851106 0x21404788ae8153) (w 0x1bfc02987d1091a 0x27c05480111132 0x207a029c01b007a 0x1e606f815500f2)))))) (q (q (q (q (q (w 0x1e455780f70039 0x27cc4cc87b7143a 0x1c9c39589270e2e 0x2a447f8c170e4a) (w 0x7632a88a90562 0x10fc46a8d35103d 0x2f1c4c882d50726 0x3f6c55780f7091a)) (q (w 0x1954454801d011a 0xb2c27a401d8562 0x16bc16182fb0572 0x111408881c700f3) (w 0x2a4042811f113a 0x71c08f8078811f 0x14c00e80a900f3 0x32600d803d013e))) (q (q (w 0x2cdc14f822d0b69 0xb401584671bea 0x114c31580d90602 0x5040e1893305d2) (w 0x3360428001023e 0xac409581dd072d 0x123407040e9848e 0x3a41c987c51026)) (q (w 0x16d2074c2b102a2 0x2cdc6fa83490416 0xc04630802d0056 0x5040e1893301b2) (w 0x6c042811f01d2 0x14c00e808f0192 0x27c01e801b0152 0xe5406688f8803b)))) (q (q (q (w 0x1ad47f78a4300c2 0x19c57e85af0f42 0x7444888b5114a 0x544008803d013e) (w 0x3b3c03e401b8036 0x220c02f87cd1016 0x760a88011110a 0xf613c8a0d0161)) (q (w 0x148c2bd80bf012d 0x20f441f83951806 0x2c419882d1056 0x195404840538022) (w 0x17cc139805280c3 0x26c41e80538caa 0x19e008800b0036 0x85c5fa81b505fd))) (q (q (w 0x19c03ecc0f166e 0x20a400d85f30136 0x19e008800b02a2 0x73441e80530035) (w 0x1f4008800b00ce 0x6c03381cd0be6 0x4400581511052 0x51c00b827280a7)) (q (w 0xf8409382a1107e 0x17cc008882d1056 0x54441480c70036 0x19e0578dae802f) (w 0x35c02c804b1869 0x5140628f73063e 0x2044ec80cb06b2 0x55c05a813d0176))))) (q (q (q (q (w 0x1cb44c280671066 0x6c0638791002e 0x20a402987c7105a 0x5e008800b02a2) (w 0x2894392892701a1 0x1f1c00b8d470f22 0x44005882d00a6 0x12e030801a802f)) (q (w 0x19c41980150165 0x12c0e987c70caa 0x544414883d0036 0x1e443d5872d130a) (w 0x5c402882b105a 0x50a025c0110016 0xaec09480150a46 0x26141238373025e))) (q (q (w 0x1c9439686550e2e 0xe4c02587910f56 0x20a441e8017100a 0x2c416882b02a2) (w 0x11c024400b8022 0x34c0a28368802b 0x20c0d7895f023e 0x5e00d800b0022)) (q (w 0x341a023c0110dfd 0x6fc25a8bf504ae 0x47c25d80950162 0x2c04182f70016) (w 0x12e7ed8bc68093 0x22a447f87df072a 0x17cc4f580470caa 0x12600b80490036)))) (q (q (q (w 0x207c1c9852b01f5 0x195445488d50366 0x12400b804700a7 0x2c04182f7007a) (w 0x122c07940599dc6 0x3ca030c08b055e 0x122c0a082c9081e 0x14c07b811f055e)) (q (w 0x5c0238655155e 0x16400580830092 0x37c00540479dc6 0x23402888fe8093) (w 0xf445488d5103e 0x71c04185eb0caa 0x11c04180490016 0x207c1c9804a8093))) (q (q (w 0x1f3c36a8a248097 0x6c0e1809a80a3 0x12c02380538016 0x195445488b90fbe) (w 0x5e0248011002e 0xf600580ff0079 0x1c405080ad0271 0x6c76681330162)) (q (w 0x382023c00b023e 0x1940394049855e 0x5c0a880111106 0x912025c01b0be6) (w 0x16600d85f3002e 0x2c00b80f1008d 0x14a46be40478096 0x22bc45d87d11f26))))))) (q (q (q (q (q (q (w 0x5c13980111162 0x16401e801b0be6 0x142033c0470096 0x1f3a028c72f1a66) (w 0x1c644e88ab06ee 0x235c3f08e250091 0x1ce2528f988093 0x300c46a8cc50fbd)) (q (w 0x1c4024839500e6 0x238c1f687d68093 0x11c0338049113e 0x17cc00b8273007a) (w 0xf602c804b0036 0x2c023c0170295 0x4402788988093 0x300c455404f802e))) (q (q (w 0x1ec00740679152 0x3e41088d70e3e 0x300c46a81b301f5 0x13c1f28067001e) (w 0xf402d8a1f0092 0x44025827300b2 0x3e00d85f3002e 0xf600b80650035)) (q (w 0x1c9c29980750821 0x4f41ee88970e4a 0x3d4c0d1801d0b92 0xf4444813b0f7a) (w 0x220c02f880b0726 0x6c0a88011110a 0x7600780170016 0x15402781c30165)))) (q (q (q (w 0x17cc00b800f048a 0x3a01ec00b0036 0x11c00e404980a6 0x121c53740478016) (w 0x367c285813708a2 0x1d743df8f39030e 0x2f1c322836d0e96 0x3884222808b00a2)) (q (w 0x22ac30387cf0daa 0x2284454889d101a 0x9cc024805b007a 0x47c03c80470022) (w 0x17cc00b801d048a 0x12e007800b0036 0x12c1238bc70395 0xf4007824500f2))) (q (q (w 0x5c139804900b6 0x2c00e801b0be6 0x31ec005c0470022 0x19043cb869a801f) (w 0xeec18c80ab0a9e 0x46005867902be 0x2a00bc3b50015 0x5a4005401b82da)) (q (w 0xf60b2800a803b 0x2a023c1610015 0xe240054049870a 0x13e339800a8097) (w 0x2a028c3830015 0x7dc00540538cf2 0x16615e800a80ab 0x2a02dc24f0015))))) (q (q (q (q (w 0xec400540658182 0x1c617a800a80cf 0x2a039c2d30015 0x24840054075856a) (w 0x1ee554800a80f3 0x2a03eccbb0015 0x343c0054081983a 0x23e115800a810b)) (q (w 0x2a048c3ab0015 0xb8c005409587aa 0x26e765800a812f 0x2a036c06d0015) (w 0x3e4005409f87ce 0x2a622b800a8143 0x2a055cf2d0015 0x321400540ad81b6))) (q (q (w 0x2ce60f800a8163 0x2a05ace710015 0xcfc00540bb81da 0x31611b800a8183) (w 0x2a064c0e30015 0x28bc00540cb81ca 0x346075800a819b 0x2a069c26f0015)) (q (w 0xa9c00540d789be 0x36e073800a81b3 0x2a06fc0ef0015 0x127400540e19cb6) (w 0x3961ae800a81c7 0x2a014c0290015 0x75c00540e7822a 0xd601a800a81d3)))) (q (q (q (w 0x2a05bc0b70015 0x6640054005800a 0x29c2b582948017 0x11602980bf008a) (w 0x11432982ed1365 0x29c1bd80bf00a6 0x29e2958dec808b 0x1540248b4d0299)) (q (w 0x1954014404985e2 0x3ae04180d08053 0x1be0378fa91111 0x30ea076c52919bd) (w 0x271c61b85b30886 0xd435040ef818e 0xd607589c701de 0x6bc4af808f0075))) (q (q (w 0xd4063805b00ca 0xa461a403581d6 0xa606880eb006a 0xd64448fa91015) (w 0x13c073831b1fc5 0x14c28f403b83fa 0x249c4f9801880b7 0x24fc1d187250b76)) (q (w 0x21c14540198562 0x21e06a830480cb 0x1f2063c03f09fd 0x10c37f40118022) (w 0x204096806c80fb 0xe7c1ee40818232 0x324c06740d186aa 0x10a409240e78dce)))))) (q (q (q (q (q (w 0x181426385df0452 0x642ba8573100e 0x94244876d0f3e 0x24c32a88ed11c2) (w 0xa4041807d0562 0x3f44ba401995fa 0xd22012c2b113da 0xfac15880930302)) (q (w 0x3241c680171ade 0x10c02780db011e 0x190c5cd8682811f 0x3c0c11080030f02) (w 0x94523848508fe 0x20a001c5dd0ada 0x21c0d3402580fa 0x92400f890f040e))) (q (q (w 0x290c4f6897d0e4a 0x86c04a838d07be 0xca406d808f03f2 0xac432a88650126) (w 0x7c00188fe803f 0x1e7c3df886511da 0xca404980e70caa 0xa404180250562)) (q (w 0xe7528afd0032 0xa8c154807707e5 0x663928761002a 0xcc10382490515) (w 0x19200fc10b0df2 0xaa465586f3040e 0xcc1a98ca68067 0x7c00a876d0e5e)))) (q (q (q (w 0x3e1406a810b0552 0x24c00c890f034e 0x22200ac019124e 0x7e18583a5043e) (w 0xce19480151001 0x23b443280430dfe 0x195405888ff11c2 0x19601480830006)) (q (w 0x3c144be801f141d 0x6a4487876100ca 0x1bfc01480930652 0x238447688650086) (w 0xc058865511fe 0x13dc076401f8106 0x111477b836d13e6 0x1743c740658126))) (q (q (w 0xc4066805b0182 0xc64708523205a 0x23b443280330051 0x290a019c8ff11c2) (w 0xb8440f83a70f5e 0x3bdc46a843f00a6 0x13dc279840f00ca 0x23fc47080310ae2)) (q (w 0x39c3df876d0e96 0xdc46a40318126 0xc4097801b034e 0x41c01980810f1e) (w 0x257c5fb8bff003e 0x1bfc47088ff035e 0x2c42f980430caa 0xa404980830006))))) (q (q (q (q (w 0x41c1028562803f 0x3bdc207807b0b72 0x9a4157874b0102 0x3ea440f81050fbe) (w 0x23b447f88d5088a 0x6bc012865510ca 0x24c00f8b35016a 0xc05885f30052)) (q (w 0x2392001cea50106 0x7e2c98595148e 0x966d584190591 0x35c14681fd0171) (w 0xac407a4031815a 0x1fc08f80cf02b2 0xc08f80248067 0x7601e801d008e))) (q (q (w 0x1db447084890139 0x255401986550e96 0x1bfc0018029023e 0x20a012cafd0106) (w 0xc0128037803a 0xf60298b34804b 0x47402dcdb70591 0xc4029c0530012)) (q (w 0x2400380030052 0xf601e80248063 0x103c7718061155d 0x39408f82c91b66) (w 0xfac563805080bb 0x1b454b895f0172 0x17400680710166 0xc014811f12aa)))) (q (q (q (w 0x94041803d035e 0x2408d805a804b 0xc041803d004a 0xf605c804a804b) (w 0x12e40580a71111 0x20c001801d0049 0x2640dc401d84ea 0x14605281bc804b)) (q (w 0x142027c04f0339 0x340428117038e 0x2bf414c88d4801b 0xcc3a5818d155e) (w 0x36cc072804f0162 0x3408f89dd00ae 0x177425f404f92aa 0x63447f87df11ee))) (q (q (w 0x63a019c0330f3e 0xe9c4f6820512be 0x2abc47f881f055e 0x36cc02780330caa) (w 0x39400680e900fe 0x20c0d7811f12aa 0x360148003003a 0x71c01240318062)) (q (w 0x2a5c679803c804b 0xb24751834907e2 0x2400380530262 0xac01680e9004a) (w 0x34018811b037a 0x9d400e80030052 0x27cc50e814e800f 0xdc003400d924e)))))))) (q (q (q (q (q (w 0x2bc42140038006 0x4bc06940079066 0xa47c281a7020e 0x7601480930006) (w 0x103c27b82f3115d 0xa406e85751b3e 0x40c4f440258006 0xc00280290202)) (q (w 0xae4f2800303c2 0x219400c890f12d1 0x195c19a88ed1002 0x1da462140198126) (w 0x225400a88890a02 0x211444687ed005e 0xd944f48ff50032 0x30fa00ac0290006))) (q (q (w 0x15416085bd0176 0xac00a89e48033 0x141e18b3c802b 0xae00180290736) (w 0x1200ac0151399 0xa4080802d83c2 0x34465c40318006 0x1c9412188950292)) (q (w 0x2af4822890f083a 0x111409a8ce5151e 0xbc02f88891016 0x24c0188845111a) (w 0x544f280290006 0xe9c0828fae8063 0x28c7848ff50fbe 0xa411e834d0cae)))) (q (q (q (w 0xbc02f80348067 0xa40498033112e 0x8c01889e50006 0x1e0a00ac9cd002a) (w 0xa404980250162 0x243c3b086e30e8e 0x8e00a88b1003a 0xa241a582050121)) (q (w 0xc01482b1127e 0xc4001802c8063 0x243c38187250046 0xa400e80930dc6) (w 0x2c441c4023802a 0x1640148793000e 0x8c4168003002a 0x9459a8782800f))) (q (q (w 0xa404980551162 0x1d8437187470006 0x8e00a801d121e 0x12012c00300e9) (w 0x243c392803100ea 0x24c00e86e30e06 0x5401180030052 0xd2c1c6800a8047)) (q (w 0xe6c002802b075a 0x20cc03a80030052 0x8c4168003016e 0x132003c015000e) (w 0x83c0398091046a 0x36c06f80171ade 0x7aa005c0030052 0x2fc0c980cb1366))))) (q (q (q (q (w 0xc02a80290026 0x162c12080488047 0x1542ee825f0bae 0x2cd445a402b888a) (w 0x27c01188af0056 0x16402a800b016e 0x1b7c53680070006 0x2e4168015003a)) (q (w 0x243c38187250061 0xa400e80930dc6 0x1a3c2278470803b 0x139c03480970186) (w 0x8d40ff8581030e 0x1cc04887c70476 0x20c410789f30532 0x1d7c6b385570e4a))) (q (q (w 0x27c00b893f0046 0x110406c80df0f26 0x7402c827301b6 0xa40018025000a) (w 0x27c0548804802f 0x20f401c838d074e 0x7400b80b70bba 0x94002800b0562)) (q (w 0x1c00a80030052 0x1aa40fd834e800f 0x1cc1a18009041a 0x154071811f01ca) (w 0x1c00189e500b2 0x3142228d928013 0x5ac39e8be5087e 0x148c22c84c70852)))) (q (q (w 0x3e7459e8e1b178a 0x1c944f982b10912 0x287400f872d130a 0x1c4f4893f0e56) (w 0x141b280290012 0xba005c0250006 0x1c0d0800300d6 0x1cac00687cc802b)) (w 0x23449f80bd0e4a 0x1c0148003000a 0x361b2800b0012 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,14832844914),(1,115),(2,16107061360),(3,1573022),(4,1572928),(5,15033958582),(6,139104328614070),(7,2072814),(8,16980336797),(9,123709890977906),(10,14698414262),(12,986388384556728434),(13,14698111115),(16,34156139337730740969553951),(18,241),(19,72543592777034791599390751),(20,46),(23,120408737988662),(29,1139542660073562159),(31,1589889421086547982),(32,202317723639905),(33,1581239),(34,1135031365609635954),(35,10671579283),(37,104580126996822461574987802),(42,2056306),(44,12282388594),(47,123707273224246),(49,76472896883739457244946546),(51,16980123837),(53,450590),(55,450647957696366883109117075470),(57,100616455241842),(58,1974386),(60,139104060408001),(77,139101174382762),(80,139104597442753),(85,137451906785437),(86,1125997773713391663),(95,14698569842),(99,534827880072548295773492862990),(101,14698045487),(112,1139540463198101697),(113,100615985389682),(130,15100780689),(132,62870452059533946307805231),(135,8855306453473498890287),(159,1302583),(173,75565943913291094639763470),(183,1013430875390738577),(190,4612194975217422295069),(213,15033966688),(243,134705409581170),(246,14942425704640249831496),(286,123698749366295),(317,4169401050506224386062),(328,139104664330354),(332,1504264404056006673),(387,8043492070650060669041),(395,1139548159779283101),(423,9298285037313687175282),(460,34155733486824979280683033),(479,1139531666702352588),(583,13578388967448719925321),(639,1585335795895246939),(650,436899746356256785),(702,120406120915058),(736,1630414673927872610),(737,1621361843598065704),(804,16107618416),(852,1022417731935420554),(931,3481935),(958,1080963972637270070),(982,106115490021536),(1159,3383583),(1170,123159866671313),(1228,3383643),(1254,12215107614),(1273,3383631),(1294,3481969),(1334,3416427),(1338,134704738697353),(1347,14094229639),(1395,87971600752655),(1442,123159531110550),(1530,15034163405),(1558,1126030213669077197),(1561,1657393389933232225),(1717,4612194975218428936206),(1743,183624549400590),(1767,972892980448051346),(1985,819741997224288271),(1986,157233317142550),(2004,562999983280988174),(2007,12215091228),(2031,14631223386),(2042,16912924796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2545722 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3fd402f817d1015 0x19240d0806b1fbe 0x240038029001a 0x2601280150016) (w 0xd0c02386a900c5 0x38c08f80ad00e6 0x16400380550052 0xd3a005c0030012)) (q (w 0x1cc1a180470d52 0xa4071811f015a 0x2c001805900aa 0x26a003c009000e) (w 0x2a1c08485b503ce 0x29d421c81230afa 0x2fd4283892509d2 0x6c6e781d5168a))) (q (q (w 0x640658011017e 0xa401d87ad0086 0x17cc03380a10522 0x260018007001e) (w 0x1114400810d04f5 0x273432b8fdf0126 0x82005c0430356 0x1fb444a888b0a02)) (q (w 0x176c0058829108a 0x14004800100f2 0x3c02180290be6 0xefa004c0070006) (w 0x38405f8543185a 0x9c414400b80aa 0x1eb40e883070cae 0xa42f9803b000a)))) (q (q (q (w 0x15418b800f00ce 0xc003800b0086 0xab42e140098012 0x123c0f686030efe) (w 0xe6402084891866 0x243c3b086e3143a 0x2e2ee810d1f0a 0xfc27f815b0fe9)) (q (w 0xc02a802109ee 0x122401480930fce 0x13dc0638888801b 0xa42448021005e) (w 0x2a007c8450006 0x10c0d58ff50cae 0x1fdc2ee800c8017 0x1d4002800b1006))) (q (q (w 0x2401480070006 0x162c2e085188017 0x1540228013017e 0x4143ef400d8006) (w 0x23547d482991f5e 0x147fa8657001a 0x29b4049800300ea 0x3e1437187470dbe)) (q (w 0x1c021823d0052 0x202a002c0090016 0x3c445805f00de 0x225444b88910bba) (w 0x2402180051f06 0xc00380750052 0x160038043139a 0x7145734009827e))))) (q (q (w 0x26643e68d9f0096 0x11143b0851513e6 0xa403a877d0ae6 0x222c01788890a56) (w 0xc02a80ab1016 0x2400380050086 0x19c6b588968017 0x43c23d82b30116)) (q (w 0x40b785870f9a 0x724014802f1112 0xc00580751122 0x240038043000a) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h39 h53 h59 h76 h95 h97 h107 h111 h115 h117 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2545722 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3938 u76 76) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z914 82),(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z302,Z4033,Z302,Z302⟩,Z1126,(R u39 Z2015 39),(R (R Z3198 u61 61) u64 64)⟩,⟨(R (R Z507 u66 66) u76 76),Z1286,Z2242,Z3538⟩,⟨Z690,Z1492,(R (R Z2482 u111 111) u128 128),Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3960,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),(R u34 Z1802 34),(R u59 Z2928 59)⟩,⟨⟨Z343,Z4057,Z343,Z343⟩,Z1182,(R Z2058 u103 103),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R u107 Z558 107),(R u82 Z1329 82),(R Z2328 u111 111),Z3602⟩,⟨Z724,Z1513,(R u115 Z2621 115),Z3849⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3981,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1023,(R u53 (R u39 Z1855 39) 53),Z2966⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,Z1210,(R u34 Z2122 34),Z3392⟩,⟨Z632,(R (R Z1389 u95 95) u123 123),Z2357,Z3651⟩,⟨Z806,Z1540,(R Z2670 u51 51),Z3881⟩⟩,⟨⟨⟨Z247,Z4011,Z247,Z247⟩,(R u18 Z1081 18),(R u98 Z1937 98),(R u59 Z3075 59)⟩,⟨⟨(R u65 Z434 65),(R Z4139 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,(R u98 Z2161 98),Z3463⟩,⟨Z656,Z1425,Z2377,Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u53 Z2762 53),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u98 Z1740 98),Z2901⟩,⟨⟨(R u39 Z309 39),Z4040,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1154 u31 31) u55 55),(R u39 Z2019 39),Z3209⟩,⟨Z513,(R u18 Z1297 18),Z2276,Z3553⟩,⟨Z700,(R Z1497 u95 95),(R (R Z2486 u111 111) u128 128),Z3808⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u34 Z1813 34),Z2947⟩,⟨⟨(R Z351 u103 103),(R Z4063 u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1187,(R Z2088 u43 43),Z3321⟩,⟨(R Z588 u16 16),Z1341,Z2332,Z3616⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1525,(R u115 Z2632 115),Z3856⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3985,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u53 Z1039 53),Z1887,Z2989⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,Z1214,(R u34 Z2131 34),Z3424⟩,⟨Z638,(R (R Z1393 u95 95) u123 123),Z2362,Z3686⟩,⟨Z813,Z1546,(R u115 Z2683 115),Z3899⟩⟩,⟨⟨⟨Z277,Z4016,Z277,Z277⟩,(R u18 Z1094 18),(R u98 Z1944 98),Z3085⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u107 Z2205 107),Z3488⟩,⟨Z660,(R (R Z1446 u76 76) u124 124),Z2381,Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),Z1649,Z2795,(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R u39 Z1753 39),(R Z2909 u128 128)⟩,⟨⟨(R u39 Z319 39),Z4046,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1167,Z2031,Z3222⟩,⟨Z529,(R u18 Z1305 18),(R (R Z2302 u47 47) u61 61),Z3568⟩,⟨Z713,Z1502,(R u34 (R u18 Z2551 18) 34),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),(R u98 Z1829 98),Z2957⟩,⟨⟨Z372,Z4070,Z372,Z372⟩,Z1191,Z2096,Z3328⟩,⟨Z620,(R u59 Z1356 59),Z2338,Z3620⟩,⟨Z755,Z1530,(R (R u115 Z2641 115) u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3997,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,Z1905,(R Z3015 u124 124)⟩,⟨⟨(R u1 Z414 1),Z4129,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1218,(R u98 Z2145 98),Z3439⟩,⟨Z646,Z1404,Z2367,Z3704⟩,⟨Z823,Z1551,(R u53 Z2719 53),Z3903⟩⟩,⟨⟨⟨Z287,Z4020,Z287,Z287⟩,(R u82 Z1108 82),Z1955,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1265,(R (R u107 Z2220 107) u123 123),Z3496⟩,⟨Z666,(R (R Z1470 u31 31) u61 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3767⟩,⟨(R u82 Z901 82),(R (R Z1656 u95 95) u128 128),(R Z2804 u117 117),(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u115 (R u107 Z1792 107) 115),(R u59 Z2915 59)⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,Z1178,Z2054,(R Z3227 u128 128)⟩,⟨(R u107 Z554 107),(R u82 Z1322 82),(R Z2323 u111 111),Z3591⟩,⟨Z720,Z1507,(R u98 (R u82 Z2577 82) 98),Z3829⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3977,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1009 82),(R u98 Z1839 98),(R Z2961 u123 123)⟩,⟨⟨Z388,(R Z4077 u124 124),Z388,Z388⟩,Z1199,Z2109,Z3339⟩,⟨Z627,Z1369,Z2343,Z3639⟩,⟨(R (R Z774 u95 95) u111 111),Z1535,(R (R u115 Z2646 115) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4002,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1072 u117 117),(R u34 Z1922 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,(R u98 Z2154 98),Z3456⟩,⟨Z651,Z1412,Z2371,Z3738⟩,⟨(R Z828 u76 76),(R (R Z1627 u16 16) u31 31),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4027,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1115 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 Z3166 127)⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,Z1277,Z2235,Z3506⟩,⟨Z670,Z1479,Z2472,Z3774⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2859,(R Z3932 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3939 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z305,Z4034,Z305,Z305⟩,Z1129,(R u39 Z2016 39),(R (R Z3199 u61 61) u64 64)⟩,⟨(R (R Z509 u66 66) u76 76),Z1288,(R u107 Z2250 107),Z3540⟩,⟨Z691,(R Z1494 u95 95),(R Z2483 u111 111),Z3801⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3961,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R u34 Z1803 34),Z2932⟩,⟨⟨(R Z348 u103 103),Z4058,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1184,(R Z2059 u103 103),Z3317⟩,⟨(R Z559 u76 76),(R u82 Z1331 82),Z2329,Z3613⟩,⟨(R (R Z746 u16 16) u47 47),Z1514,(R u115 Z2623 115),Z3850⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3982,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u53 Z1027 53),(R u53 Z1860 53),Z2971⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,Z1211,(R u34 Z2125 34),Z3395⟩,⟨Z633,(R (R Z1390 u95 95) u123 123),Z2358,Z3680⟩,⟨Z807,Z1541,(R Z2671 u51 51),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4012,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1083 18),(R u98 Z1938 98),(R u59 Z3079 59)⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,Z2166,Z3464⟩,⟨Z657,(R (R Z1443 u76 76) u124 124),Z2378,Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1632 u16 16) u64 64),Z2779,(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z950 115),(R u98 Z1742 98),(R Z2906 u128 128)⟩,⟨⟨(R u39 Z310 39),Z4041,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1155 u31 31) u55 55),(R u39 Z2020 39),Z3211⟩,⟨Z517,(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨Z701,(R Z1499 u95 95),Z2488,Z3809⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,(R u98 Z1826 98),Z2948⟩,⟨⟨(R Z352 u103 103),Z4064,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1188,(R u107 Z2091 107),Z3323⟩,⟨(R Z590 u16 16),(R u59 Z1345 59),Z2333,Z3617⟩,⟨(R (R Z750 u31 31) u47 47),Z1527,(R u115 Z2633 115),Z3857⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3986,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u53 Z1043 53),(R (R (R Z1899 u97 97) u103 103) u117 117),Z2997⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,Z1215,(R u34 Z2132 34),Z3427⟩,⟨Z639,Z1394,Z2363,Z3688⟩,⟨Z817,Z1547,(R Z2699 u124 124),Z3900⟩⟩,⟨⟨⟨Z281,Z4017,Z281,Z281⟩,(R u18 Z1095 18),(R u98 Z1948 98),Z3091⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,(R u107 Z2211 107),Z3489⟩,⟨Z663,Z1447,Z2435,Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1653 u95 95),Z2799,(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3951,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u115 Z961 115),(R (R Z1770 u43 43) u51 51),(R Z2910 u128 128)⟩,⟨⟨(R u39 Z320 39),Z4047,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1171,Z2051,(R Z3224 u128 128)⟩,⟨(R Z536 u43 43),Z1311,Z2307,Z3572⟩,⟨Z717,Z1503,(R u34 (R u18 Z2557 18) 34),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),(R u98 Z1836 98),Z2958⟩,⟨⟨(R Z377 u16 16),Z4072,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1192,(R u107 Z2102 107),Z3331⟩,⟨Z621,(R u59 Z1357 59),Z2339,Z3632⟩,⟨Z761,Z1532,(R (R u115 Z2642 115) u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,(R u34 Z1910 34),(R Z3017 u124 124)⟩,⟨⟨(R u1 Z415 1),Z4130,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1222,(R u98 Z2148 98),Z3445⟩,⟨Z647,Z1406,Z2368,Z3706⟩,⟨(R Z824 u76 76),Z1552,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z288,Z4024,Z288,Z288⟩,(R u82 Z1109 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3154 127)⟩,⟨⟨(R u65 Z452 65),Z4152,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1268,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3498⟩,⟨Z667,(R (R Z1471 u31 31) u61 61),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3769⟩,⟨(R u82 Z902 82),(R (R Z1657 u95 95) u128 128),(R u127 (R u115 Z2837 115) 127),(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,Z1799,(R u59 Z2916 59)⟩,⟨⟨Z332,Z4051,Z332,Z332⟩,(R Z1179 u95 95),Z2055,Z3228⟩,⟨Z555,(R u82 Z1323 82),(R Z2324 u111 111),Z3594⟩,⟨Z721,Z1509,(R u98 (R u82 Z2583 82) 98),Z3830⟩⟩,⟨⟨⟨Z186,Z3978,Z186,Z186⟩,(R u82 Z1010 82),(R u98 Z1840 98),(R Z2962 u123 123)⟩,⟨⟨Z389,Z4078,Z389,Z389⟩,Z1200,(R Z2115 u97 97),Z3341⟩,⟨Z628,Z1370,Z2344,Z3641⟩,⟨(R (R Z775 u95 95) u111 111),Z1536,Z2647,Z3877⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4004,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1074 u117 117),(R u34 Z1924 34),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨(R u1 Z423 1),Z4134,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1226,(R u98 Z2157 98),Z3458⟩,⟨Z652,Z1413,Z2374,Z3739⟩,⟨(R Z829 u76 76),(R (R Z1628 u31 31) u64 64),Z2753,Z3914⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4030,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),Z2011,(R Z3175 u117 117)⟩,⟨⟨Z472,(R Z4165 u124 124),Z472,Z472⟩,Z1280,Z2236,Z3508⟩,⟨Z671,Z1480,Z2474,Z3793⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),Z2871,(R Z3933 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u98 Z1737 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u39 Z307 39),Z4035,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1151 u31 31) u55 55),(R u39 Z2017 39),(R (R Z3200 u61 61) u64 64)⟩,⟨(R (R Z511 u66 66) u76 76),(R u18 Z1290 18),(R u107 Z2254 107),Z3542⟩,⟨(R Z694 u16 16),(R Z1495 u95 95),(R (R Z2484 u111 111) u128 128),Z3803⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R u34 Z1810 34),Z2945⟩,⟨⟨(R Z349 u103 103),Z4061,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1185,(R Z2060 u103 103),Z3318⟩,⟨Z567,(R u82 Z1332 82),Z2330,Z3614⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1515,(R u115 Z2624 115),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u53 Z1032 53),(R u53 (R u39 Z1866 39) 53),Z2977⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,Z1212,(R u34 Z2126 34),Z3397⟩,⟨Z634,(R Z1391 u123 123),Z2359,Z3682⟩,⟨Z811,Z1542,(R u115 Z2679 115),Z3896⟩⟩,⟨⟨⟨Z275,(R Z4013 u124 124),Z275,Z275⟩,(R u18 Z1087 18),(R u98 Z1942 98),(R u59 Z3080 59)⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1231,(R u107 Z2198 107),Z3465⟩,⟨Z658,(R (R Z1444 u76 76) u124 124),Z2379,Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),Z1643,Z2793,(R Z3919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2907 u128 128)⟩,⟨⟨(R u39 Z315 39),Z4042,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1158,(R u39 Z2021 39),Z3212⟩,⟨Z518,(R u18 Z1302 18),(R (R Z2299 u47 47) u61 61),Z3560⟩,⟨Z707,Z1500,(R Z2512 u51 51),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3966,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R u98 Z1827 98),Z2955⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,Z1189,(R u107 Z2093 107),Z3325⟩,⟨(R Z591 u16 16),(R u59 Z1350 59),Z2335,Z3618⟩,⟨Z751,Z1528,(R u115 Z2636 115),Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3988,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1044,(R (R (R Z1901 u97 97) u103 103) u117 117),Z2998⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u34 Z2135 34),Z3432⟩,⟨Z643,Z1400,Z2364,Z3697⟩,⟨Z818,Z1549,(R u53 Z2707 53),Z3901⟩⟩,⟨⟨⟨Z282,Z4018,Z282,Z282⟩,(R u82 Z1103 82),(R u98 Z1949 98),(R Z3097 u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4149 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3493⟩,⟨Z664,Z1455,Z2446,Z3764⟩,⟨(R u18 Z891 18),(R (R Z1654 u95 95) u128 128),(R Z2800 u117 117),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R u115 Z962 115),(R u115 (R u107 Z1780 107) 115),(R Z2911 u128 128)⟩,⟨⟨Z328,(R Z4048 u124 124),Z328,Z328⟩,(R Z1176 u95 95),Z2052,(R Z3225 u128 128)⟩,⟨Z550,(R u82 Z1316 82),Z2309,Z3582⟩,⟨Z718,Z1504,(R u34 (R u18 Z2560 18) 34),Z3826⟩⟩,⟨⟨⟨Z146,Z3973,Z146,Z146⟩,(R u82 Z1007 82),(R u98 Z1837 98),(R Z2959 u123 123)⟩,⟨⟨(R Z378 u16 16),Z4075,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1196,(R u107 Z2103 107),Z3335⟩,⟨Z622,(R u59 Z1361 59),Z2341,Z3633⟩,⟨(R Z772 u111 111),Z1533,(R (R u115 Z2644 115) u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3999,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1063,(R u34 Z1917 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u1 Z417 1),(R Z4131 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,(R u98 Z2151 98),Z3446⟩,⟨Z648,Z1407,Z2369,Z3733⟩,⟨(R Z825 u76 76),Z1606,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z289,Z4025,Z289,Z289⟩,(R u82 Z1113 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u127 Z3162 127)⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,Z1273,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3500⟩,⟨Z668,(R (R Z1473 u31 31) u61 61),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3771⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),(R u127 Z2841 127),(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R u34 Z1800 34),Z2922⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,(R Z1180 u95 95),Z2056,(R Z3229 u128 128)⟩,⟨(R u107 Z556 107),(R u82 Z1325 82),(R Z2325 u111 111),Z3595⟩,⟨Z722,Z1510,(R u98 (R u82 Z2586 82) 98),Z3831⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z3979 u124 124),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1011 82),Z1850,(R Z2964 u123 123)⟩,⟨⟨Z396,Z4083,Z396,Z396⟩,Z1201,Z2117,Z3351⟩,⟨Z630,Z1375,Z2345,Z3644⟩,⟨(R (R Z776 u95 95) u111 111),Z1538,Z2664,Z3878⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R u98 Z1932 98),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,(R u98 Z2158 98),Z3460⟩,⟨Z653,Z1418,Z2375,Z3741⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u53 Z2755 53),Z3915⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4031,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1120 82),(R u39 Z2013 39),Z3177⟩,⟨⟨Z491,Z4166,Z491,Z491⟩,Z1282,Z2240,Z3525⟩,⟨Z679,Z1482,Z2476,Z3794⟩,⟨(R u82 Z910 82),(R u34 Z1720 34),Z2875,(R Z3936 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3942,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u51 51),(R u98 Z1739 98),Z2898⟩,⟨⟨Z308,Z4036,Z308,Z308⟩,(R (R Z1153 u31 31) u55 55),(R u39 Z2018 39),(R (R Z3201 u61 61) u64 64)⟩,⟨Z512,(R u18 Z1293 18),(R (R Z2275 u76 76) u124 124),Z3543⟩,⟨(R Z695 u16 16),(R Z1496 u95 95),(R (R Z2485 u111 111) u128 128),Z3806⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u34 Z1811 34),Z2946⟩,⟨⟨(R Z350 u103 103),Z4062,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1186,Z2064,Z3319⟩,⟨Z574,Z1337,Z2331,Z3615⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1516,(R u115 Z2630 115),Z3855⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3984,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u53 Z1038 53),(R u53 (R u39 Z1868 39) 53),Z2978⟩,⟨⟨Z404,(R Z4099 u124 124),Z404,Z404⟩,Z1213,(R u34 Z2128 34),Z3399⟩,⟨Z637,(R (R Z1392 u95 95) u123 123),Z2361,Z3684⟩,⟨Z812,Z1545,(R u115 Z2680 115),Z3897⟩⟩,⟨⟨⟨Z276,(R Z4014 u124 124),Z276,Z276⟩,(R u18 Z1088 18),(R u98 Z1943 98),(R u59 Z3081 59)⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1234,(R u107 Z2200 107),Z3467⟩,⟨Z659,(R (R Z1445 u76 76) u124 124),Z2380,Z3761⟩,⟨(R u82 (R u65 Z862 65) 82),Z1644,Z2794,(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3946,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u115 Z952 115),Z1746,Z2908⟩,⟨⟨(R u39 Z318 39),Z4043,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1161,Z2028,Z3221⟩,⟨Z524,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3561⟩,⟨Z709,Z1501,(R (R Z2539 u97 97) u117 117),Z3814⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R u98 Z1828 98),Z2956⟩,⟨⟨Z357,Z4069,Z357,Z357⟩,Z1190,(R u107 Z2094 107),Z3327⟩,⟨Z618,(R u59 Z1351 59),Z2336,Z3619⟩,⟨Z752,Z1529,(R u115 Z2639 115),Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3991,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1051,(R (R (R Z1904 u97 97) u103 103) u117 117),(R Z3013 u124 124)⟩,⟨⟨(R u1 Z411 1),Z4126,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,(R u34 Z2137 34),Z3434⟩,⟨Z645,Z1401,Z2365,Z3703⟩,⟨Z819,Z1550,(R u53 Z2710 53),Z3902⟩⟩,⟨⟨⟨Z283,Z4019,Z283,Z283⟩,(R u82 Z1107 82),(R u98 Z1950 98),(R u127 Z3151 127)⟩,⟨⟨(R u65 Z449 65),(R Z4150 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1264,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3495⟩,⟨Z665,(R (R Z1469 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1655 u95 95) u128 128),(R Z2802 u117 117),(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3953,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u115 Z963 115),(R u107 Z1781 107),Z2912⟩,⟨⟨Z329,Z4049,Z329,Z329⟩,(R Z1177 u95 95),Z2053,(R Z3226 u128 128)⟩,⟨(R u107 Z551 107),(R u82 Z1319 82),Z2319,Z3589⟩,⟨Z719,Z1506,(R u34 (R u18 Z2561 18) 34),Z3827⟩⟩,⟨⟨⟨Z159,Z3974,Z159,Z159⟩,(R u82 Z1008 82),(R u98 Z1838 98),(R Z2960 u123 123)⟩,⟨⟨Z387,Z4076,Z387,Z387⟩,Z1197,(R u107 Z2106 107),Z3337⟩,⟨Z625,(R Z1362 u31 31),Z2342,Z3637⟩,⟨(R (R Z773 u95 95) u111 111),Z1534,(R (R u115 Z2645 115) u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1071 u117 117),(R u34 Z1918 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,(R u98 Z2152 98),Z3452⟩,⟨Z650,Z1411,Z2370,Z3735⟩,⟨(R Z826 u76 76),Z1617,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨Z293,Z4026,Z293,Z293⟩,(R u82 Z1114 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 Z3163 127)⟩,⟨⟨Z459,(R Z4163 u124 124),Z459,Z459⟩,Z1274,Z2223,Z3505⟩,⟨Z669,Z1478,(R (R Z2461 u16 16) u64 64),Z3773⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),(R u127 (R u115 Z2850 115) 127),(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3959 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u34 Z1801 34),(R u59 Z2927 59)⟩,⟨⟨Z340,Z4056,Z340,Z340⟩,(R Z1181 u95 95),Z2057,(R u127 Z3254 127)⟩,⟨(R u107 Z557 107),(R u82 Z1328 82),(R Z2326 u111 111),Z3596⟩,⟨Z723,Z1512,(R u98 (R u82 Z2587 82) 98),Z3832⟩⟩,⟨⟨⟨Z194,Z3980,Z194,Z194⟩,Z1021,Z1852,Z2965⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,Z1202,(R u34 Z2119 34),Z3375⟩,⟨Z631,Z1381,Z2356,Z3649⟩,⟨Z805,Z1539,Z2665,Z3879⟩⟩,⟨⟨⟨Z244,Z4010,Z244,Z244⟩,(R u18 Z1077 18),(R u98 Z1936 98),(R u59 Z3074 59)⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1228,(R u98 Z2160 98),Z3462⟩,⟨Z654,Z1421,Z2376,Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u53 Z2756 53),(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z300,(R Z4032 u124 124),Z300,Z300⟩,(R u82 Z1121 82),(R u39 Z2014 39),Z3197⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z4167 u124 124),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1285,Z2241,Z3536⟩,⟨Z680,Z1490,Z2479,Z3799⟩,⟨(R u82 Z912 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),(R Z3937 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
