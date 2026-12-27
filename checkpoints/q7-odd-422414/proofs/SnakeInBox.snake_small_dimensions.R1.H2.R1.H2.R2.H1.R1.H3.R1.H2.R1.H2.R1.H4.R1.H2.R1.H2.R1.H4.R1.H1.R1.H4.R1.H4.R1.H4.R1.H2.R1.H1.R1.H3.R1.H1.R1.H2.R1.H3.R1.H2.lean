import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 96768768688294) (lf 16443449557) (lf 3473729)) (node (lf 47830433718291) (lf 11437260579666835849238) (lf 1135028616763703452) (lf 3219847)) (node (lf 18144022454287) (lf 516143) (lf 129758144512202) (lf 119857371365406)) (node (lf 15503581351) (lf 129207314784459) (lf 139104664395965) (lf 16107814990))) (node (node (lf 1812062219) (lf 132503030849681) (lf 118761685827734) (lf 3342673)) (node (lf 14429708439) (lf 8120639543) (lf 1859683) (lf 113259361976336)) (node (lf 2214846493) (lf 680003) (lf 16175145137) (lf 16241279011)) (node (lf 15637749897) (lf 15906611405) (lf 3449251) (lf 136354072559706))) (node (node (lf 43433863536651) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3375457)) (node (lf 50029859659795) (lf 33539064487979) (lf 1892455) (lf 102264782405656)) (node (lf 88521357598865) (lf 12027664488512367419458) (lf 133605831098546) (lf 102266795671606)) (node (lf 128654538801323) (lf 647185) (lf 3178789) (lf 133056342933606))) (node (node (lf 792721505079378056) (lf 12416622771) (lf 1810525) (lf 3244397)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 132506789404873) (lf 113260167282716)) (node (lf 1876149) (lf 860233) (lf 1693419988130267224) (lf 128655343566906)) (node (lf 15906250925) (lf 133605361361107) (lf 3211569) (lf 15906250925)))) (node (node (node (lf 1630345) (lf 96218677297294) (lf 9003002018649834406036) (lf 3178821)) (node (lf 30238650327059) (lf 100617327796375) (lf 778319) (lf 3408255)) (node (lf 86441664369572614550765582) (lf 4228309023) (lf 1941613) (lf 128653464518686)) (node (lf 3825541159) (lf 128657491853515) (lf 2072825) (lf 14362124374))) (node (node (lf 5033385995) (lf 1080961229026328720) (lf 5973401673) (lf 3359063)) (node (lf 84628054252200188107210760) (lf 8120639541) (lf 133606435250403) (lf 15369109520)) (node (lf 2214846481) (lf 11953940565911115726914) (lf 63228563054643) (lf 102266258800686)) (node (lf 58827831877675) (lf 1695823) (lf 3383707) (lf 15704342629))) (node (node (lf 13892722831) (lf 133603213615283) (lf 1794139) (lf 3539297)) (node (lf 50031738707987) (lf 11584834534455804051498) (lf 127558852821190) (lf 119856968712216)) (node (lf 88521290481808) (lf 13893181639) (lf 13724904574675183108148) (lf 12214640694)) (node (lf 4094009387) (lf 63227757764691) (lf 3309861) (lf 136355146301546))) (node (node (lf 3422740499) (lf 12685090997) (lf 6241820701) (lf 3482023)) (node (lf 121506572230805) (lf 4094124061) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 56628540153895) (lf 14564270217) (lf 16712114393) (lf 14630469699)) (node (lf 1433647) (lf 133055538430163) (lf 3359031) (lf 1433647)))) (node (node (node (lf 1368215) (lf 3288719377) (lf 12617996333166656897094) (lf 3162439)) (node (lf 10256777044238889312274) (lf 828762948696850582) (lf 6376087583) (lf 3539327)) (node (lf 720663361889681550) (lf 4094042145) (lf 139104127639757) (lf 16912728094)) (node (lf 7046897705) (lf 7315497035) (lf 3162371) (lf 136353804124246))) (node (node (lf 112161730035853) (lf 32439284441139) (lf 8120901717) (lf 3359067)) (node (lf 7969822186296669536392) (lf 101717107974297) (lf 827491) (lf 133050571571216)) (node (lf 2214830105) (lf 1745101) (lf 1666395090623021106) (lf 11677769774)) (node (lf 58827831861259) (lf 113813078204559) (lf 3522841) (lf 16241279077))) (node (node (lf 13892837519) (lf 133053390684339) (lf 12765570287955624935450) (lf 3424615)) (node (lf 120409073885339) (lf 103916399648939) (lf 127558852591782) (lf 16107372568)) (node (lf 417827) (lf 127008023109831) (lf 136905641320629) (lf 136351656640566)) (node (lf 7315267629) (lf 50033618214931) (lf 3309863) (lf 2064624))) (node (node (lf 5570453523) (lf 9002857885867424759956) (lf 121510733455517) (lf 3277173)) (node (lf 121506572181645) (lf 103916399665309) (lf 1630362445917470794) (lf 16912711708)) (node (lf 100617059377319) (lf 50033081294923) (lf 16712016057) (lf 16643981379)) (node (lf 25841409253391) (lf 7852466261) (lf 3522871) (lf 25841409253391)))) (node (node (node (lf 10268844169) (lf 97318524526737) (lf 119311441748119) (lf 3342667)) (node (lf 12282175639) (lf 3825655861) (lf 6241853473) (lf 95667175669776)) (node (lf 87421510402190) (lf 1441185969645944864) (lf 8855504637150434525356) (lf 14630469667)) (node (lf 12416589993) (lf 7315628109) (lf 3285391) (lf 126458467762266))) (node (node (lf 43432789811215) (lf 32439284424723) (lf 8120901657) (lf 3490139)) (node (lf 32437673631771) (lf 136901614297241) (lf 1876195) (lf 86871619387416)) (node (lf 270361) (lf 1630279) (lf 133605898215603) (lf 16107552814)) (node (lf 129204361732267) (lf 13893157006) (lf 3440927) (lf 2064485))) (node (node (lf 6493974569610265067656) (lf 4094107701) (lf 990912328639266970) (lf 3342697)) (node (lf 119859250954395) (lf 103366643826858) (lf 66527500754985) (lf 86871887822876)) (node (lf 1482921) (lf 598087) (lf 9150688575524852891828) (lf 119859250413626)) (node (lf 11611234445) (lf 102158438002440724053245970) (lf 3440943) (lf 11611234445))) (node (node (lf 116560313417877) (lf 31339772698647) (lf 139103053717661) (lf 3375481)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 130307900334283) (lf 102265185058846)) (node (lf 127005875314855) (lf 99739700883462732043010058) (lf 16980549853) (lf 13825253454)) (node (lf 11142112669538808283150) (lf 14832804051) (lf 3277117) (lf 11142112669538808283150))))) (node (node (node (node (lf 1171593) (lf 792729753094504590) (lf 14564368533) (lf 3506497)) (node (lf 30238650343447) (lf 11437260579116744491030) (lf 1135028616763637916) (lf 3416479)) (node (lf 17044242358287) (lf 516127) (lf 129758144512170) (lf 10604027934)) (node (lf 15503646887) (lf 129207314800843) (lf 1139544861982818492) (lf 136353267253326))) (node (node (lf 2885804043) (lf 132503030833297) (lf 118211594469526) (lf 3162451)) (node (lf 118209782210711) (lf 66524279136297) (lf 63229100089443) (lf 117657408552976)) (node (lf 18144022437905) (lf 811075) (lf 132506990739632) (lf 16643981347)) (node (lf 1400875) (lf 14832738445) (lf 3482023) (lf 16913219674))) (node (node (lf 43433863667727) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3440993)) (node (lf 32437673615371) (lf 33539064487963) (lf 1612345848116297798) (lf 10201096216)) (node (lf 88521223381137) (lf 12027736546106405347394) (lf 2007157) (lf 113261912113206)) (node (lf 128655344107691) (lf 1513252360850833424) (lf 3195173) (lf 136354877866086))) (node (node (lf 792721505079361672) (lf 12685058227) (lf 6241869909) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 132506789404841) (lf 119857237147676)) (node (lf 125356406571176) (lf 14564270279) (lf 1693419988130267192) (lf 16107651130)) (node (lf 12684992653) (lf 133605361377491) (lf 3162419) (lf 12684992653)))) (node (node (node (lf 1237135) (lf 1450033) (lf 1761367) (lf 3227973)) (node (lf 47830836371475) (lf 828762948696850582) (lf 778271) (lf 3441023)) (node (lf 86441664369572064459407374) (lf 4228243487) (lf 1639370194458083372) (lf 16107421726)) (node (lf 3825606697) (lf 1679437) (lf 2072817) (lf 15369683030))) (node (node (lf 95118293082253) (lf 1080961229026295952) (lf 8120901719) (lf 3424599)) (node (lf 119309428072601) (lf 3825541145) (lf 128658297356515) (lf 126453501706256)) (node (lf 2214846481) (lf 1679561) (lf 1666395641519816786) (lf 113261375242286)) (node (lf 32438747488267) (lf 5302214671) (lf 3211543) (lf 15705350250))) (node (node (lf 96217938927759) (lf 133603213631667) (lf 51133398278171) (lf 3162467)) (node (lf 50031738707979) (lf 11584834534455804051482) (lf 127558852821158) (lf 10201374744)) (node (lf 88521156264080) (lf 127008023060679) (lf 13724918087123332661300) (lf 126456051843126)) (node (lf 7315234859) (lf 63228026200147) (lf 3326245) (lf 16913350762))) (node (node (lf 5570224147) (lf 12416622741) (lf 6241755165) (lf 3359091)) (node (lf 103914386186381) (lf 4094074909) (lf 9150666052578913616040) (lf 128653330300956)) (node (lf 56628540203047) (lf 15638012041) (lf 16712114361) (lf 15704342595)) (node (lf 26941189349415) (lf 5973385299) (lf 3408183) (lf 26941189349415)))) (node (node (node (lf 1630359) (lf 3288702993) (lf 12617996333166656897046) (lf 3211591)) (node (lf 10671562903) (lf 101167352037526) (lf 6376054815) (lf 83572547584016)) (node (lf 87971601793174) (lf 3825606689) (lf 139104127639725) (lf 11677319203)) (node (lf 11879653543) (lf 761933) (lf 3187075) (lf 16913186902))) (node (node (lf 1171471) (lf 63225610018867) (lf 5973385241) (lf 3391835)) (node (lf 7969822190145161576584) (lf 136901614297269) (lf 860261) (lf 136349106503696)) (node (lf 2214830097) (lf 1876173) (lf 134706483716307) (lf 15369355310)) (node (lf 90068884478223274941366282) (lf 13893189830) (lf 3490077) (lf 16242221170))) (node (node (lf 13892968591) (lf 3825639475) (lf 12765570287405265141786) (lf 3457383)) (node (lf 120409073901723) (lf 103916399648923) (lf 127008761233574) (lf 133051108442136)) (node (lf 811043) (lf 14430101703) (lf 139104664576213) (lf 16912924726)) (node (lf 7315365933) (lf 63227757748243) (lf 3244331) (lf 136355683172466))) (node (node (lf 99516339658901) (lf 1499191) (lf 139103053766861) (lf 3309941)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 1630362445917470762) (lf 10603487262)) (node (lf 11745435815) (lf 58829979639883) (lf 16711884985) (lf 2064451)) (node (lf 11142112670088899674150) (lf 5973385237) (lf 3359035) (lf 11142112670088899674150)))) (node (node (node (lf 11342651529) (lf 132503030849709) (lf 118211661586583) (lf 3457359)) (node (lf 14429659287) (lf 66524279136309) (lf 761889) (lf 100065222246416)) (node (lf 1318945) (lf 1441185969377509408) (lf 9298226494919463764140) (lf 15435874339)) (node (lf 15637815465) (lf 14832738507) (lf 3293443) (lf 128657491050586))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 136903762043093) (lf 3539291)) (node (lf 50029859676187) (lf 1116994424628740264) (lf 1908965) (lf 10200834072)) (node (lf 270353) (lf 47834058006599) (lf 134156727894226) (lf 133052584837166)) (node (lf 129205167038635) (lf 113813011087502) (lf 3473695) (lf 2064613))) (node (node (lf 720655664502898824) (lf 3825639445) (lf 120960977617050) (lf 3391851)) (node (lf 119859250970779) (lf 103366643826842) (lf 13282128667113555558440) (lf 95667980976156)) (node (lf 1876137) (lf 5973286983) (lf 9298262528114529304756) (lf 12483076154)) (node (lf 15906218155) (lf 102158438020455122562727954) (lf 3457327) (lf 15906218155))) (node (node (lf 1237015) (lf 30239992635415) (lf 139103053652125) (lf 3424633)) (node (lf 8117414155484147122316) (lf 1135011022429913260) (lf 130307900334251) (lf 10603749406)) (node (lf 15503532199) (lf 99740291179273090748661770) (lf 16980549821) (lf 15369617486)) (node (lf 97318524510375) (lf 16443416787) (lf 3350935) (lf 97318524510375))))) (node (node (node (node (lf 1237129) (lf 96768768688270) (lf 16443482325) (lf 3522881)) (node (lf 47830836387863) (lf 101717107957927) (lf 778331) (lf 3359103)) (node (lf 86441664369572614550798358) (lf 4228341791) (lf 129758144315562) (lf 15369224222)) (node (lf 1384489) (lf 119860593524939) (lf 778303) (lf 16913121358))) (node (node (lf 5033287691) (lf 132503030800529) (lf 1777753) (lf 3277139)) (node (lf 14429905047) (lf 66524279136281) (lf 106993846205060452603936802) (lf 119856431841296)) (node (lf 2214846489) (lf 696393) (lf 1990771) (lf 2064419)) (node (lf 32438747504683) (lf 15906480269) (lf 3514795) (lf 15435874405))) (node (node (lf 10671497359) (lf 102816619602099) (lf 1117012018962530504) (lf 3490145)) (node (lf 50029859659787) (lf 33539064422427) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 88521290514584) (lf 12027736550504451858498) (lf 66528306159701) (lf 117659958689846)) (node (lf 1417261) (lf 1728595) (lf 3227941) (lf 16913317990))) (node (node (lf 1812111379) (lf 12148170901) (lf 6241869901) (lf 3342701)) (node (lf 103914654638235) (lf 4094124085) (lf 136904835915945) (lf 10469810204)) (node (lf 1368103) (lf 15638012103) (lf 1693419988130136120) (lf 136351925076026)) (node (lf 15906349229) (lf 119861130461395) (lf 3277107) (lf 15906349229)))) (node (node (node (lf 1368207) (lf 3288719405) (lf 48934106587207) (lf 3293509)) (node (lf 47832446984211) (lf 101167352135846) (lf 6376087639) (lf 3473791)) (node (lf 88521357582479) (lf 4094107697) (lf 132507057873101) (lf 133051511095326)) (node (lf 3288670217) (lf 630859) (lf 2040049) (lf 126458199326806))) (node (node (lf 112710479126669) (lf 1080961228892078224) (lf 5973401625) (lf 3490135)) (node (lf 6789122479188201341064) (lf 8120639529) (lf 133056343867619) (lf 128652524994576)) (node (lf 270367) (lf 1745097) (lf 1666395641519816754) (lf 117659421818926)) (node (lf 58827831894059) (lf 5302181903) (lf 3424537) (lf 1966181))) (node (node (lf 113810124972175) (lf 102266796671155) (lf 12765570287955625001034) (lf 3309923)) (node (lf 102815008792731) (lf 11584834534455803985946) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 319523) (lf 14430052551) (lf 139104933028083) (lf 128655075131446)) (node (lf 4094042157) (lf 63227623530515) (lf 3162407) (lf 16242311282))) (node (node (lf 3422773267) (lf 16443187381) (lf 12839352759550854397980) (lf 3391859)) (node (lf 121506572230797) (lf 4094009373) (lf 1925227) (lf 16107405340)) (node (lf 10847144907794660253730) (lf 1044953874296258696) (lf 136905641107641) (lf 1966147)) (node (lf 26941189349391) (lf 6241820755) (lf 3424567) (lf 26941189349391)))) (node (node (node (lf 1630375) (lf 3288670225) (lf 12617996333166656798742) (lf 3342663)) (node (lf 100615985504407) (lf 100617260679318) (lf 6375989279) (lf 85771570872336)) (node (lf 87971601793166) (lf 1441185969646010416) (lf 130307900154029) (lf 12482723875)) (node (lf 12416524455) (lf 893005) (lf 3195139) (lf 14630559834))) (node (node (lf 17043571204107) (lf 63225878454323) (lf 8120901705) (lf 3440987)) (node (lf 1269787) (lf 101717107875993) (lf 893029) (lf 16912613392)) (node (lf 270365) (lf 1876181) (lf 134706483716275) (lf 126455514972206)) (node (lf 90068884532266470469812234) (lf 113813011087502) (lf 3359007) (lf 16643981413))) (node (node (lf 113811198828687) (lf 4094074931) (lf 120410684874907) (lf 3211625)) (node (lf 102265185861787) (lf 103916399583387) (lf 1908841) (lf 136349643374616)) (node (lf 10773348927599370633250) (lf 15503843527) (lf 139104664576181) (lf 113262180548666)) (node (lf 11879686315) (lf 63228026183699) (lf 3309867) (lf 16913416306))) (node (node (lf 117108525703317) (lf 31339772796967) (lf 121510733389981) (lf 3342709)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 1630362445917274154) (lf 95668115193886)) (node (lf 127005338443943) (lf 50033081278475) (lf 136904835801273) (lf 117661569302606)) (node (lf 11142112670088899674126) (lf 7852499029) (lf 3391803) (lf 11142112670088899674126)))) (node (node (node (lf 92919001391241) (lf 97318524493969) (lf 118761685926086) (lf 3490127)) (node (lf 118209782161559) (lf 3825655849) (lf 729121) (lf 102264245534736)) (node (lf 18144022470681) (lf 581699) (lf 9298240007367613317292) (lf 15704342563)) (node (lf 12416524425) (lf 15906480331) (lf 3326211) (lf 16107913306))) (node (node (lf 25840603750411) (lf 63225610002451) (lf 119311441764505) (lf 3244381)) (node (lf 50031738724379) (lf 1116994424494424216) (lf 1941733) (lf 95667712540696)) (node (lf 88521357631641) (lf 56630687899719) (lf 134156727894194) (lf 136351119769646)) (node (lf 129205167055019) (lf 647245) (lf 3490079) (lf 128658296356966))) (node (node (lf 792713258540826760) (lf 4094074901) (lf 120960977551514) (lf 3457387)) (node (lf 1286173) (lf 103366643761306) (lf 13282196222757233557544) (lf 100066027552796)) (node (lf 1482925) (lf 7047028807) (lf 9298276040562678857908) (lf 15369453626)) (node (lf 12685025453) (lf 120410953392339) (lf 3506479) (lf 12685025453))) (node (node (lf 17044108140563) (lf 11437260579666835947558) (lf 1135028616763703500) (lf 3449251)) (node (lf 8117414157133615890572) (lf 516155) (lf 130307900137643) (lf 113260301500446)) (node (lf 12282355879) (lf 120410416455883) (lf 16980484317) (lf 126457662455886)) (node (lf 97318524510351) (lf 14295916693) (lf 3375425) (lf 97318524510351))))) (node (node (node (node (lf 1368201) (lf 96768768655502) (lf 14832803989) (lf 3547567)) (node (lf 47832447000599) (lf 101717107957911) (lf 778327) (lf 3383707)) (node (lf 86441664369572614550798350) (lf 4228309039) (lf 129207784521898) (lf 126454441230366)) (node (lf 3288670247) (lf 128656686547147) (lf 25636356158) (lf 119861129461846))) (node (node (lf 2885902347) (lf 1080961229026328744) (lf 5973401685) (lf 3342675)) (node (lf 84628054252200188107210772) (lf 3825639449) (lf 106994141370980030466244642) (lf 9664503824)) (node (lf 2214846489) (lf 827477) (lf 64329148424243) (lf 100067235512366)) (node (lf 58827026571307) (lf 1062970472097464460) (lf 3547567) (lf 15436914790))) (node (node (lf 11745239183) (lf 133602945179827) (lf 1117012018828214424) (lf 3514795)) (node (lf 50031738740763) (lf 32439015923739) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 88521290514576) (lf 118211393167559) (lf 66528306159669) (lf 119858981978166)) (node (lf 3288703019) (lf 50033618231379) (lf 3260709) (lf 16108044394))) (node (node (lf 1812127763) (lf 16443154611) (lf 6241869853) (lf 3285391)) (node (lf 121506840682651) (lf 4094124077) (lf 8855486620552901755048) (lf 15369207836)) (node (lf 30239724216359) (lf 15638143177) (lf 1693419987324829752) (lf 16912957498)) (node (lf 15906218125) (lf 133055269994707) (lf 3309875) (lf 15906218125)))) (node (node (node (lf 1630351) (lf 3288719401) (lf 48934106587159) (lf 3342661)) (node (lf 47832447049751) (lf 101167352135830) (lf 6376087631) (lf 3506559)) (node (lf 720663361889681550) (lf 4094107681) (lf 132507057873069) (lf 136350046027806)) (node (lf 7046832169) (lf 6241755211) (lf 16913465584) (lf 16107880534))) (node (node (lf 112161729937549) (lf 1466419) (lf 66526426882073) (lf 3539287)) (node (lf 7969714099905612644488) (lf 8120639513) (lf 133056612303075) (lf 16107307024)) (node (lf 2214830105) (lf 1876169) (lf 1666395641519685682) (lf 119858445107246)) (node (lf 58827026554891) (lf 12322848423038629232654) (lf 3490073) (lf 1966309))) (node (node (lf 11745353871) (lf 133053122248883) (lf 12765570287955625000986) (lf 3342691)) (node (lf 120407194837147) (lf 11584834533905444192282) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 352291) (lf 15503794375) (lf 136905641320661) (lf 16107618358)) (node (lf 3288702989) (lf 63228026216531) (lf 3211559) (lf 16644964472))) (node (node (lf 5570256915) (lf 16443220149) (lf 139103053766869) (lf 3424627)) (node (lf 121508719763613) (lf 11658617006051033448476) (lf 58830516477995) (lf 136349911810076)) (node (lf 10847144912192706764834) (lf 1663051) (lf 16712016089) (lf 16241279043)) (node (lf 26941189316623) (lf 7852433491) (lf 3506487) (lf 26941189316623)))) (node (node (node (lf 891803995751956616) (lf 11215841098488869093392) (lf 12617996332616565440534) (lf 3244363)) (node (lf 118208171548823) (lf 1515577) (lf 761945) (lf 86871082516496)) (node (lf 87971601760398) (lf 1441185969646010400) (lf 9298240007368016167116) (lf 13825064995)) (node (lf 15637749927) (lf 630797) (lf 3260675) (lf 15369715802))) (node (node (lf 25840603766799) (lf 63225475784723) (lf 5973286937) (lf 3473755)) (node (lf 17044376608779) (lf 136901614297257) (lf 958565) (lf 85772107743256)) (node (lf 2214797329) (lf 125358554317000) (lf 134706483585203) (lf 128654538260526)) (node (lf 102816082665643) (lf 13893189774) (lf 3408159) (lf 16644874360))) (node (node (lf 1187857) (lf 7852171315) (lf 120960977617098) (lf 3309929)) (node (lf 119857371906203) (lf 102816351084699) (lf 66527500755017) (lf 16912678936)) (node (lf 1417385) (lf 15503909063) (lf 134706483601589) (lf 117660227125306)) (node (lf 12684992683) (lf 102157552558725185994768402) (lf 3359023) (lf 16913465464))) (node (node (lf 116560313385109) (lf 31339772796951) (lf 139103053766813) (lf 3252619)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 1630361895557480490) (lf 100066161770526)) (node (lf 12282306727) (lf 58829979607051) (lf 1121530463204868280) (lf 119860592590926)) (node (lf 11142112670088899641358) (lf 14564368595) (lf 3522875) (lf 11142112670088899641358)))) (node (node (node (lf 110511187435657) (lf 132503030849705) (lf 118761685926038) (lf 3244369)) (node (lf 12282224791) (lf 3825655833) (lf 1585318752055656480) (lf 9664225296)) (node (lf 2214846493) (lf 614467) (lf 132507057856689) (lf 1966115)) (node (lf 15637881001) (lf 13758980237) (lf 3350935) (lf 133055537627226))) (node (node (lf 43432789794827) (lf 92484965266054652776169490) (lf 136903762043081) (lf 3318163)) (node (lf 32437673615379) (lf 1531963) (lf 2007269) (lf 100065759117336)) (node (lf 88521357631633) (lf 56630687948871) (lf 134156727763122) (lf 16912859182)) (node (lf 102266259734699) (lf 647241) (lf 3522847) (lf 16108011622))) (node (node (lf 792721505079378060) (lf 7852236853) (lf 120410617757850) (lf 3178861)) (node (lf 51131384569877) (lf 846779546229620890) (lf 136905372803303) (lf 102265050841116)) (node (lf 1876141) (lf 729161) (lf 2039929) (lf 126456320278586)) (node (lf 11879686285) (lf 133605092925651) (lf 3522863) (lf 11879686285))) (node (node (lf 30238247673875) (lf 11437260579666835947542) (lf 995415378645057692) (lf 3187075)) (node (lf 1302559) (lf 516151) (lf 129207851638955) (lf 117658348077086)) (node (lf 127005875364007) (lf 129206509478091) (lf 16980484285) (lf 128656685744206)) (node (lf 792729753094504590) (lf 14832836821) (lf 3440961) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10823ecc3e30839 0x1a1c2da47db8136 0x4143eec5fd0b6b 0x176633e85d88fbf) (w 0x1b423f0c6870bf9 0x4123f1c7cf0872 0x4b43f2c303018e 0x1e843878765090a)) (q (w 0x18162d386048fcf 0x1fa6328867d0b71 0x16f418d85a50c05 0x1fb605a82da8fd7) (w 0x17fc33dc67d0cf5 0x1fc600583b88fdf 0x10943f9c3530842 0x1fde25484c88feb))) (q (q (w 0xcda3fcc00b0841 0x1a1c2eb47fb8882 0xc0417f87268ffb 0x200634785868fff) (w 0x20162de88038b4a 0x1a142c348078212 0x19e4405c5a91013 0x203e3438678901b)) (q (w 0x161c32086870d09 0x17ce34385f29023 0x554306863f0b91 0x159240ac3291027) (w 0x168c329480d901a 0xee240bc4c70ca7 0x206e2698819801a 0xeca407c80f0bd1)))) (q (q (q (w 0x65c275481d86a2 0x20861f18456903f 0x208e1d9800f076d 0x2022412c349066d) (w 0x16fa404c5a905fa 0x1241dc45bf8b4e 0x20a60de8208904f 0x5ac0f9482b82fa)) (q (w 0x20be125828e905b 0x20aa418c17d0525 0x2d416e482b80a6 0x20d612582d89067) (w 0x20de3ce84670dd9 0x20e62ed86690b75 0xee241dc2e90dd9 0x20fe019883d8672))) (q (q (w 0x210617e82ff0e81 0x7d2421c0c7020d 0xbf43944845835a 0x60426848478602) (w 0x178e33f85e29093 0x212e0aa82410b82 0x9f2426c0a30231 0x9b42ae484f8542)) (q (w 0x214e41c810690a3 0x41c3f6c2e30fd9 0x168c2fe85bb062e 0x16a62eb85db0b52) (w 0xc2409380830211 0x21562f985fc8baf 0x2ba42bc17f0995 0x2b242cc0970882))))) (q (q (q (q (w 0x191c322485b856a 0x186a42ec6030c8b 0x191c30e461b8cd2 0x16862d085ec8c3b) (w 0x1904318c6870c61 0x218634185f490bf 0x1172345c68b0b0d 0x1fea431c47306fa)) (q (w 0x168c2ed47fb887a 0x180630081f70b47 0x13c22f4c6870bd1 0x17ba432c4b1096a) (w 0x16f414088678b4a 0x18ae33e862a90d3 0x18a2435c4150b72 0x16842dc46298d0e))) (q (q (w 0x176c334868c90db 0x21be0fb85db8b0e 0xa522efc5a70bbd 0x11cc19b487182fe) (w 0x1d14215875090e7 0x16962d285bc90eb 0x171c12185990bc9 0x16f63c581628b33)) (q (w 0x58a3c5c6090651 0x167c2e548778f76 0x96c409459f82aa 0xbfc37b425b8652) (w 0x204e25f853c8b97 0x46242ec85d0631 0x6f4100487981a6 0x21f60de850490f7)))) (q (q (q (w 0x14f243fc0550231 0x180418c454d8a9a 0x220634186328c03 0x16ea441c3510771) (w 0x138c26848858c36 0x17642f6488782ea 0x17b60bf82088bb3 0x1a12444c2e90de1)) (q (w 0x1a162c383190fc2 0x1bd618183010de9 0x1f8618187eb0211 0x3d2445c4a30e11) (w 0x12fc29d40f588ea 0x20e4084488d8972 0x1a3a447c30b03ee 0x10ac39e468f8c8e))) (q (q (w 0x13841b648918e5a 0x22561aa83b89127 0x19ba44bc2110635 0x1a1c335466f8cfa) (w 0x1a1e1a983b88cd7 0xd4c44cc0530771 0x25c09e81129137 0x55c0ae82ba913b)) (q (w 0x19b434185ea913f 0xdb60cf836c9143 0x146a451c6790acd 0x4c1dc451b897a) (w 0x98413482da914b 0x22a633f8590914f 0x22ae0aa80010b82 0x1592456c1a7035e)))))) (q (q (q (q (q (w 0x10e42b248af8a8a 0x19b6341866c9163 0x1f22459c1ad03f1 0x164400048b58542) (w 0x541dc45918b26 0x22de45281188b27 0x22e6140880f0acd 0x82245dc1d50385)) (q (w 0xa8436a48bd8b26 0x6b439e48bf853e 0x12243c248c18eca 0x169e2d385f69187) (w 0x131a2fbc2a51161 0x12e425648b182d6 0x23160288116895b 0xeda463c3830775))) (q (q (w 0xa8418d48c98706 0x233600a82069197 0x21ca467c1bd0409 0x21ce22b846f88de) (w 0x812468c6690cb9 0xb2a469c1d703ba 0x1a0c32d48d58476 0x235e2d382c88cb7)) (q (w 0x188a46cc04d0295 0x1592311c6090cfe 0x135426648db8a86 0x237610886ae899b) (w 0xd1c21048df8e72 0x194633e8650868f 0x44470c0150845 0x23961ff833691c7)))) (q (q (q (w 0xed2473c055076d 0x1082474c00d002a 0xd8c20f48eb802a 0x23be0ae822c91db) (w 0xaf2478c3530845 0x55c11448f382ae 0x22a430442298456 0x22aa115c3290002)) (q (w 0x14f2304c2310472 0x92c14a48a98942 0x23de12582e091eb 0x127a255c4b90955) (w 0xcc4241485d90ba 0xf8c20f44818902 0x11cc1c0845c8907 0x23ee3fd87da91f3))) (q (q (w 0x116c47ec4050a75 0x23b421148ff87c2 0x16662cc815491db 0x116a480c3a300b9) (w 0x412481c45f0736 0x1502482c493010a 0x1a0c2db49078496 0x242e408849e9213)) (q (w 0x1134486c8810d11 0xdd4115490f8b0e 0x14dc2ac491186e2 0x34c16d491384ce) (w 0x18ce4848632922b 0x24261e883c70455 0x245e1b980bb08a1 0x113432e86690c6d))))) (q (q (q (q (w 0x41231bc37309ee 0xe1232ec3050172 0x108a334c33707ba 0x217c24f491986a2) (w 0x186248ec44f1237 0x41bd859d0bf6 0x247e288850086f7 0x134490c141022d)) (q (w 0x2496125853c9247 0x18b2491c0971245 0xf0434c486790ce 0x249e436827e8d33) (w 0xc24047886b0209 0x183c1df832890d7 0x24ae21c849e9253 0x1a3e2c3868f0c59))) (q (q (w 0x20143f2492d882a 0x1a263448586900b 0x119c39f82f90db5 0x5dc15a8292925f) (w 0x183e30783289263 0x132a499c0190159 0x24de2648935802a 0x161a401c8030c71)) (q (w 0x46c089468d8d1a 0x18b6323862c9273 0x24b604783091259 0x161c16785a70d21) (w 0x17c630385f09277 0x24f62c3827f0d22 0x107a49fc087054a 0x242a4a0c41d0026)))) (q (q (q (w 0x4c08c49438272 0xa34008828e928b 0x25260478104928f 0x19ca4a5c045022d) (w 0xca42a4860d0c7e 0x25360cc82928ce7 0x132a4a7c0130529 0x182c194495182f2)) (q (w 0x254e1aa84d28c17 0x207e264881f09a5 0x17d62fa86830d11 0x15b41474683859a) (w 0x255e06382ce92ab 0x139a4acc37f1045 0x31c22844e7832e 0x1836306832892b7))) (q (q (w 0x15724aec38108ad 0x257e29d854104ce 0x1cfa4b0c0a11295 0xca24b1c7390b16) (w 0x191c31c43298c46 0x18e6047827e8c47 0x242a204c0750811 0x162c39c4965825a)) (q (w 0x25a61c2850092cf 0xb2a4b5c00d022d 0x1fbc18b45f58bea 0x25b61c188228fdf) (w 0x25be37a80d3108d 0x113a4b8c3ff1281 0xeea486c587121a 0xe4083497389fe))))))) (q (q (q (q (q (q (w 0x156625f855892eb 0x21422adc4bf0ab5 0x12fc2ae4851897e 0x146625e85188abb) (w 0x1472275c4bb09d5 0x12f428b451d897a 0x13a625d84e88a2f 0x6ca489c4bf1225)) (q (w 0x12cc26d41b3829e 0x152625b854889b7 0xde21a2c31d0689 0x53c0da4379863e) (w 0x137625984dc836b 0x90a2a5c4b70a95 0x544120424382a2 0x8fe0a8823e8483))) (q (q (w 0xf6a285c4b50a15 0xc841eb43db8642 0xf6619083d887af 0x5b20b7c14d02dd) (w 0xc741a1416d829a 0xc7618e83408687 0x129a1a0c1530949 0x122c2eb44a582a6)) (q (w 0x175e24887e4894f 0x213a3f2c0991261 0xc244a4484f85fe 0x212e0a8884a9263) (w 0x22b21bdc31f06f5 0xc7c48848ad829e 0x242619089089223 0x16a2242c4851239)))) (q (q (q (w 0x166c00045a98606 0x16762ce80008b37 0x22cac5950001 0x17040aa40018b2e) (w 0x17062e181548b2f 0x5522e1c5c502a9 0x17240aa45c58b8e 0x161e348858682ab)) (q (w 0x16ba2d6c67d0b59 0x191c2d945af8c8e 0x16c630385b08b67 0x18422e3c67f0c95) (w 0x19fc2e645c98cfe 0x165634085948b9b 0x170a2e0c6810b81 0x19dc30545c38cee))) (q (q (w 0x633380008c0f 0x166a2e2c6670b89 0x18fc306459b8c7e 0x16762fd859c8c17) (w 0x12921a0c3230681 0x12c41a044a58646 0x129625884a48683 0x244a257c4b9095d)) (q (w 0x124c49845fb87f6 0x1846249892c8c1b 0x205231fc2e9062d 0x702323c4d709b2) (w 0x192e17082db03ae 0x179a333c80b0bf9 0x14434346778b36 0x19fe1be88228cfb))))) (q (q (q (q (w 0x1502340c3f911f9 0x41a348c53d07f6 0xb6a442c3af110a 0x22c2ce48fd819a) (w 0xdbc1db49138212 0x24b60288894923b 0x189a498c6670635 0x8bc45449498b3a)) (q (w 0x25de1ab84229153 0x25e640085a50209 0xc5a1eac3d51221 0x199c18b49118c0a) (w 0x25f6043841292f7 0x19562e0865509b5 0x45a4bfc0a1022d 0x229408b4981813e))) (q (q (w 0x261603d81169307 0x18562ce86150685 0x18d24c3c3c5083d 0x3c21149898cde) (w 0x13c40e5850a9317 0x1cce3998162931b 0x243a194c32907b1 0x25c20f43d986e6)) (q (w 0x11e423d8336921f 0x154c1ef8408931f 0x19962cf86648813 0x10724c8c139062d) (w 0x13842644993878a 0xac414749958696 0xd5c0c184d2932f 0x1f6e1ab87da9333)))) (q (q (q (w 0x14024cdc4a912bd 0xf7c29d499d8952 0x274210499f8aa6 0x268e1a584d09343) (w 0xe1a4d2c5550a79 0x11408a49a7873a 0x181c31e846c9353 0x14ac03883d688db)) (q (w 0xe04280463d8a5a 0xe7c02d49ab8a1a 0x26be0528976935b 0xe3e1cc838f09e1) (w 0x19621ccc3e31281 0x99c2ac49b18b3e 0x26ce1a784d28ab3 0xbdc0e049b58306))) (q (q (w 0x160416d49b785c2 0x21444a345818a7e 0x26ee06882da9373 0x25a2137c26f0ab9) (w 0x2676254899d0736 0x93a4dec3570841 0x26fe17082dd04c6 0x10424e0c5fd0635)) (q (w 0xd3421049c3867e 0x271e1b7845c938b 0xa324e4c38708b9 0xbdc39949cb8496) (w 0x11d42388336939b 0x170c2e981b288e3 0x273e05089bc8ba7 0x27461a680a10841)))))) (q (q (q (q (q (w 0x9424d4c13f1351 0x274e14a829304c2 0xcda4eac09f0306 0x6fa4ebc43f0876) (w 0x276628085070a2a 0x115a4edc0a51379 0xe0448f49dd87ce 0x277e12782d8923f)) (q (w 0x2786345866f0a55 0xf5200ec01d0165 0xf3c4e143d58796 0x255429e468f8d1e) (w 0x92c0dd82d892ab 0x278e04181049387 0x27961d0839d08ad 0x14fa4f3c24b05b5))) (q (q (w 0x27324f4c5510492 0x92c4a349cd84d2 0x27b62e3859693d7 0x13221bfc37f0765) (w 0xdf440e43b386a2 0x27761be89dc93df 0x17824f8c1db037d 0x25f210bc2170b82)) (q (w 0x1241db45e1885a 0x277619889dc92fb 0x2de08380b71225 0x27ce00980090161) (w 0x10424fac47108b9 0xe0c40e49f78686 0x27e62fd8582903b 0x11fa40dc3511035)))) (q (q (q (w 0x5a426249fb865a 0x23c08449fd89b2 0x28061a483b893ff 0xee2501c0510231) (w 0xe6c4724a058066 0x282626a84d0940f 0x14ea505c0491129 0xcc4222454f8a9e)) (q (w 0x23c2eb4a0d8656 0x283e11785308baf 0x1342508c18312a5 0x28560c18a1386aa) (w 0x1a1a50bc3f707d1 0xd9c40f4a198092 0x1245004a1b8992 0x287e1e78412943b))) (q (q (w 0x45a510c3cf0821 0x66c2754a23812a 0xe7c0174a2586ce 0x28a605e844e944f) (w 0x207a515c42d0e59 0x604255481f8952 0x462516c1bd040e 0xd4c2104a2f8142)) (q (w 0x28ce2c587529463 0xfcc12d4a358e9e 0x3840c581cf072e 0x24c08b40e181c6) (w 0x1a6c37b86bf008a 0x46c09d812d0272 0x73e2c5874e81c7 0xb8212dc2af0ea1))))) (q (q (q (q (w 0x441034397837a 0x2fc061859c87e7 0x8341078596946f 0xe561ca850a9473) (w 0x28ee17282a7062d 0x28f6106820f02a9 0x98e16e826305c1 0x121251fc0d105b9)) (q (w 0xfdc29d4a4188ce 0x11c1034a438802 0x291e0de82dc948b 0xf92521c4a91485) (w 0x941bd4a4987ee 0x81c45d820886f7 0x292e0ba84ca9177 0x1132526c0550771))) (q (q (w 0xe12527c49f10be 0x29462838503073a 0xcda529c3031001 0x12a4521893706ce) (w 0x9242a8853c9487 0x295600784208aa3 0x5d41004a57822e 0xa4c2b9842094b3)) (q (w 0x296e0b282088ae7 0xed252ec58b0e15 0x148a52fc3530092 0x11bc22d4a6189aa) (w 0x170e2e1861694c7 0x108230bca5d0e21 0x59445c4a658022 0x22e626484d309aa)))) (q (q (q (w 0x1082533c48b0c2d 0x99c1264a69942e 0x1502535c5410a76 0x99c2a04a6d87c6) (w 0x22aa537c3e30a76 0x9342a04a718392 0xa4a539c3e314de 0x1543434a7582fe)) (q (w 0x23c41fb842094ef 0x1444c04a7986a6 0x29ee05081129303 0x27c628389f10a01) (w 0x134a53ec36709a1 0xd2c19b4a7f86a2 0x2a0e1e285309503 0x7ca542c66d0a5d))) (q (q (w 0x8ec13e4a878bbe 0x12ec1d987a69513 0xd942104a8b8972 0x12243c04a8d86ce) (w 0x2a3e2c587848913 0x1226244858b1185 0x79428e48c38d0e 0x2a4600689d283cb)) (q (w 0x2a4e006800f09a5 0x299c46180510911 0x230e00984d28913 0x4624dbc9b705b5) (w 0x27c1494a67813e 0x2a5e1fc83e6952b 0x1e3a54cc2871405 0x1e4a54dc489090e)))))))) (q (q (q (q (q (q (q (w 0x12242438a9d8b16 0x137c26544899536 0x2a6e00483b889bf 0x82454fc2d70529) (w 0x140c1ce85069543 0xec0218696873b 0x1bf401b86a09547 0x10c4034aa39546)) (q (w 0x2a9e0478412954b 0x1d5437e80b90dc1 0x1c2c05c86ec9553 0x143c2814aab8ec6) (w 0x1efc19f83ae955b 0x79416e4aaf8f02 0x161a0f2c39d0a06 0x1d740b148d791ae))) (q (q (w 0x2ace02781169563 0x10ac2424ab58126 0x8140068200956f 0x2aee1e0869c9573) (w 0x6dc55c4abd8eaa 0x2b063828163157f 0x1bd22e5c3030b95 0x1be415a82b11582)) (q (w 0x1c2a560c5cb05fa 0x2b0637a8ac10436 0xac4560870502c5 0xa52560c5cb056a) (w 0x2142561c17d0132 0x2b02428c53d0d22 0x13c1034ac18606 0x2b1e0558116958b)))) (q (q (q (w 0x12a42694ac9921e 0x2b3625484ca9597 0x802567c26905b1 0x252a568c199032a) (w 0xce42694ad38282 0x236e33d88da95ab 0x277a55bc3cf156d 0xfe41f249df85ee)) (q (w 0x8240dc88ba95af 0x2b6e1e0878095b3 0x6e456ec5130a05 0x2b7e02781188373) (w 0x234e0db88d305b9 0x1a62570cadf1581 0x14439581130282 0x2b8657083011582))) (q (q (w 0x462571c6990e55 0x2b040498ac115c2 0x2b3e1308ace95c3 0x1bc2572c2ff1469) (w 0x5f41044ae788ce 0x2b040278ae515d3 0x1440228ae295d7 0x2bac1808ac115db)) (q (w 0x1a66569869895df 0x14fa564c0951591 0x1cec321824b11b6 0x1cb444883cf093e) (w 0xa5c2c283c51592 0x1cbc23382b90e7a 0x1b6c572813512de 0x2b845608847019a))))) (q (q (q (q (w 0x28c439548db8602 0x121434c84251122 0x2bbc233813511b6 0x211c39780cd0db6) (w 0x2d41808aeb12de 0x2b9404a82b915c2 0x4d455b46999582 0x1b9c3cb87b308ce)) (q (w 0x5f40b188f50f6e 0x3341808733012a 0xbf42de8ab101a6 0x224424245bd816a) (w 0x2d446d8467026a 0x33436d80d30e5e 0x1a642de81b70602 0x2b9415882b9056a))) (q (q (w 0x6dc5768ac115c2 0xad434c85bd0602 0x2b8457282b10572 0x5f456246e79582) (w 0x16f40ea86e7108e 0x2b9415882b9056a 0x16f634c8ac115c2 0x540068ac714c9)) (q (w 0x1b9e04a82d7052a 0x4f456483e301b1 0x2b0c55a804f04a2 0x16f437388470562) (w 0x2b045708ae50d32 0x1a6621c8a408b7b 0x1b9e3d084390d91 0x1cbc36d86990d79)))) (q (q (q (w 0x2a3427446998e7a 0x5f413082948e7b 0x1ede2de8847057a 0x6640ca8ac5108d) (w 0x1ede05187b711b7 0x14ea4b7c2fd1561 0x25ba558c41f0ada 0x211c0be804f15b2)) (q (w 0x210446d87b70566 0x238c00a8a688f6f 0x25be0be8aa091b7 0x13c050811915ca) (w 0x240c1c34ab78f6e 0x28456f438788be 0x2b0e0be82949583 0x1cca562c0cd1581))) (q (q (w 0x24bc24247338602 0x46c21283010e5e 0x5408b83c50842 0x2d4069800d11c6) (w 0x1edc14282e105b2 0xa1655b87ff0146 0x2b8a242c3f714a9 0x46402280510602)) (q (w 0x1edc051829505a6 0x262a497cab70ffe 0xf5252ac00f14d2 0x19043188451077e) (w 0x1b6c5208467093e 0x1c4c397873b0e56 0x109418085850e62 0x1cda389c41f11e2)))))) (q (q (q (q (q (w 0x19bc29884a30a0e 0x1b6c233844f0c6a 0xc0439a872f0e76 0x29e433489db095a) (w 0xcb419a833107ee 0x33438983c507d2 0x213408d80b501a6 0x1edc47a8585022e)) (q (w 0x28c1428295045e 0x12122c2cab70ffe 0x34c16e44858146 0x262c24283e88c6b) (w 0x23d449785850c6a 0x1ffc05187b7050a 0x238c14a4285956e 0x108c007884d05ae))) (q (q (w 0x11c407d44858146 0x52c21f815f03b2 0x10fe2de82bd0e66 0x3ec23b83010e7d) (w 0x52c223832b005e 0x1dc21f8157056e 0xa5449783e904c2 0x108400683f711ea)) (q (w 0x44c08c8045001e 0x1ffc14284850146 0xbe2de87b7156e 0x46c2de83010d31) (w 0x1ccc0dd84aa81f7 0xfa407d82b312aa 0x34210811707ee 0xa540c18195002a)))) (q (q (q (w 0x2d406980cd05ae 0xa1424283c5005e 0x2adc3db87ff0146 0x3ee0078118805f) (w 0x3ea142c24f05b5 0xf0435640fb8142 0x1ddc1e086a4887f 0xa164538284890b)) (q (w 0x1d0a2c2cae70f45 0x128c3a54699867e 0xdd41b889088d4b 0x1c4e17982d886e3) (w 0x45a398c1bd14a1 0x2b6c35747338022 0x1cde17f87468e6b 0x81a3dbc2ff0ea5))) (q (q (w 0x5cc522492f8302 0xfce00583f294a3 0x250a51fc2f9147d 0x1a5a534c48905fe) (w 0xdcc2284ab78782 0x2b26068845a958f 0x67c570c36709d5 0x6b427945758aea)) (q (w 0xd9c1b187f695c7 0x2bb627284ca95d7 0x1522577c5710525 0xa7c4984af18cea) (w 0x205c3464af38272 0x10bc35f48178946 0x10b436a4af58ea2 0x10e43634af78856))))) (q (q (q (q (w 0x1f2a57ccaf70f22 0x10b43ba4afb86e6 0x9441464afd8d8a 0x2c061e086fc95ff) (w 0x2ca581c42b0dfd 0x81a582c01b0136 0xeda583c19b032e 0x278a584c32b0712)) (q (w 0x2c089411d823a 0x4ec34b49e3822a 0x1cc2234b0b825a 0x10645244b0d8806) (w 0x139e25d84e68833 0x2a9a4adc49112b5 0x123450f4a498926 0x2a9e0498ad2943f))) (q (q (w 0x245a569c0a51585 0x10f42044917891e 0x25d624a89748813 0x28ea421c4911085) (w 0x124c4ff4a3b85fa 0x294e2458a5293ff 0xca24afc88d12bd 0x123c34743298642)) (q (w 0x2c3e005898a8d1f 0x191a31bc48f0c6d 0xbfc57946478966 0x244e249891295e7) (w 0x1782204c4790811 0xc144214487890e 0x12362468a20860b 0xf622f0c30913fd)))) (q (q (q (w 0x76c28c43d9891e 0x1a442ae853c9087 0x28860be89d293ff 0x116a520c3cf1481) (w 0x12a449a4b1188c2 0x128c26249358fee 0x2c56322849e9627 0x1e1458bc3c10d69)) (q (w 0x1a541e086e09633 0xcc0b282069637 0x2c7e25e8968963b 0x2c863c2833f0f89) (w 0x13aa591c00b0525 0x1e0a592c4cb1366 0x6fc2814b278782 0x2cae0be8a949653))) (q (q (w 0x1472596c0531149 0xa2a28ec503073a 0x13da597c17d013e 0xbc1474b3186e6) (w 0xe961d280309667 0xa3a580cb010d2d 0x92c4284b35813a 0x14ae1e7852a966f)) (q (w 0x58a59cc4b902c5 0xfec2ad4b3b848a 0x17e62e285f88ab7 0x1d1259ec0d705b9) (w 0x7f41db4af595ea 0x2d060de8ab8967f 0x11725a1c0531179 0x8841024b4581a2))))))) (q (q (q (q (q (q (w 0x2d260238208968f 0xa4a5a5cb3b128d 0x2cec1474b4d8026 0x8225a7c01102ee) (w 0xd8c4724b5180a6 0x1342472c41f0846 0x2d562558b5386ae 0x2c8a266c3390999)) (q (w 0x7842814b23801a 0x5fc146451d8a3a 0x2c461e28b1096af 0xa3c14981791675) (w 0x2d6e19f86fc96b3 0x2ce25aec23b04fd 0x2ce25afcacf15a2 0x1b8a5b0c2b3056e))) (q (q (w 0x1b1a5b1c0c70172 0x2a225b2c08f0106 0x31c36c4a8985fa 0x2143a240bd817a) (w 0x161a3a2cb650d7e 0x239422d4a87950e 0x2212472c3e31206 0x23c1404885892a)) (q (w 0x7cc0118a7096cb 0xbf42fa402383ee 0x13142a188a88beb 0x16843288563109e) (w 0x9244d248a98cf6 0x2b760dd8adc96cf 0x15ae59b856b1249 0x14124bec38312f9)))) (q (q (q (w 0x49418b4b698702 0x2d3c1494b6b853e 0x8e611c828296db 0x185a447c043111d) (w 0xc2c30b4b6f8606 0x1d340b587bc96e3 0x89a3dec1f7108a 0xa844984b738332)) (q (w 0x2dd6125853e9263 0x23ca5bbc04b168d 0x5cc10348f382ba 0x2dee01b86fe96f3) (w 0x251a5bec4891015 0x26424a3c24b10a2 0x2641494991855e 0x2e0606689e296ff))) (q (q (w 0x2d2a4b5c96b0525 0x23341dc4b4b8fca 0x5f410048cd8092 0x2e1604f82949707) (w 0x60c5bf4b8782fe 0x5fc4618a749713 0x254e0c089529717 0x7ca5c6c3f314e9)) (q (w 0x67c5c64b8f82de 0x215c0bf8b250336 0x132c5838b249723 0x2e5601988c89727) (w 0x2e3a5cbc9b3066d 0x4525c7c5970b9a 0x23442794b998096 0x2e7602988ba9737))))) (q (q (q (q (w 0x14c5cfc17d040d 0x2a7654e878e9743 0x299a5c1c21f1705 0x30c2c84ba3809e) (w 0x2bb60ba8aec974b 0x25ee245812d12f5 0xf92286c50d16d1 0x81a348c5410d22)) (q (w 0x5940ff4b698066 0x80e0d1820283ff 0x80a5d3c329089d 0xfbc2a54ba98066) (w 0x2eae2e685968a97 0x27c246ac2fd11a9 0xd7426e4bad8706 0x2e925d7c4c5098e))) (q (q (w 0x2ec62cb8ba5817e 0x235a5d9c0890b21 0xc5246bc2fd035a 0x152c2984bb58bfa) (w 0x19d41a0854b8a5a 0x171e2cb859f0b8e 0x5541a085470a59 0xf42cd464d8c9a)) (q (w 0x12a42a98b96976f 0x2ee63a286fe972f 0x2eee0ea81e10a09 0x17a5dec1ad0591) (w 0x128c2984bbf8056 0x25460cf89509783 0x2e5a5e1c2471349 0xfc42a445118a22)))) (q (q (q (w 0x142a1f8c5630ace 0x196c27b46658cca 0x2eba5cbc4a30d12 0x2edc51e4bc58cb2) (w 0x2f2615086dc978f 0x232a121c6770485 0x20e40fc46778422 0x14c10348398212)) (q (w 0x2f3610389629797 0x82c019816503de 0x5440368242979f 0x2f4610a831a8487) (w 0x249e04789270c19 0xbbe12a85f905dd 0x22c228ac5150a09 0xa642cb45f9867e))) (q (q (w 0x2d260de8b4897a7 0x134228ac1bb0a29 0x8641024bd589ca 0x96c35f4bd7836e) (w 0x21c35c425b917e 0x1af25ecc40b0e8a 0x10c0844bdb8602 0x8740b8820697bb)) (q (w 0x188c207844e97bf 0x21be0b5886e881f 0x2f86111822502c5 0x242c400840f12f1) (w 0x18b42258412881f 0x112e400890b12f2 0x224227ec4fd134d 0x183a448c40b0602)))))) (q (q (q (q (q (w 0x213a235c46b08d2 0x16422ecc1f90bb2 0xeac228844d00de 0x31c20749a78082) (w 0x2f8e489860e881f 0x158257fc17915fd 0xa4a2b0c4b70966 0x7dc18d8165052e)) (q (w 0x1e1c047874697cb 0x2efe1118bbe8f0f 0x1a24440838d08a1 0xac02d4be788ca) (w 0x177658a85dc97d3 0x2b258ac0c70e81 0x187c1e14beb80e6 0x23043e4461f8c0e))) (q (q (w 0x2fb617b89c29183 0x24200ec2b50039 0x91c59a40918b56 0x17340b745ab8562) (w 0x8ec2fa4bef9472 0x8bc03d893c97e3 0x4d409d869497e7 0x2fde0c184aa97eb)) (q (w 0xf5622883d5089d 0x2fe6150842b0acd 0x43a5fdc33f098d 0x1bba087c093008a) (w 0xa843c14bc99792 0xc043004bfd8e86 0x8ec1e785308c03 0x1c643b4881497ff)))) (q (q (q (w 0x1db440a47698f2a 0x166a40ac71f0f5a 0x8aa064c0c90196 0x6b44ab4c018792) (w 0x300e233891692af 0xdde062837708a5 0x1b7a602c1d502c5 0x2c4a601c7611806)) (q (w 0x10fc3bf4c0782d6 0x1d8c0d687c6887f 0x1d9c18287109813 0x3036090865c9817) (w 0x1ae2607c1390da1 0x112a608c12d0272 0x58a225c42d010a 0xcfc3df4c138f5e))) (q (q (w 0x1b1421c8782982b 0x1b5c21c87d6982f 0x1b5c21687928873 0x306e3f1849e9833) (w 0x1bb260ec42d0d99 0x1da098c6d10262 0x1de07980f9080e 0xa4a079c00b11e9)) (q (w 0x10c554440791c2 0x1e8a470c109020a 0x31c3d14c0b9816 0x286c2104c1f8ece) (w 0x23865b888e09843 0x2a2e1a88a8b1841 0x30863b381ad0f95 0x2a2a611c0111649))))) (q (q (q (q (w 0x56457f4a8b8982 0x309625d84c895ff 0x7d2451c80b1145 0x10b43c7485390a6) (w 0xee439a442d8da2 0x25ae04f896a984f 0x252a54ac1831529 0x28c08b494b813e)) (q (w 0xf8c5874c29808a 0x79e0f383a49857 0x2f621d2c0a31665 0xbf41654b3384e6) (w 0xb3617e82cc8597 0xb22167c2fd059d 0xbf442242c985fa 0x122e2458c0c908b))) (q (q (w 0x4721bbc49106ed 0x1254447411d8612 0x223e17f8b6a8923 0x144244bc301112d) (w 0xc244934511897e 0x21ae249886a924f 0x21ba33bc3010ced 0x12d4332486f860e)) (q (w 0x24ee17e893a8ccb 0x24c23dec2fd0f79 0x544304493185fe 0x176618385d88c13) (w 0x1a0a24ac4951549 0x124c05b468385fa 0x124e24789a6816f 0x2d924d3c4a90a75)))) (q (q (q (w 0xbf45ae4aa58612 0x18e6184863896bb 0x2ef2563c48f158d 0xbf44ab4b6585fa) (w 0x25ee181897a92af 0xf5224ac30b0929 0xcc44e443d5891e 0xf9e1c383e707f2)) (q (w 0x123e05180d311b5 0x7020edc1db02c5 0x2d6c38348db83aa 0x21ee0b8887a9393) (w 0x1d5a5adc17f1649 0x10ac3c947578856 0x2dae0178b2a8f27 0x308a5dec4a30f95))) (q (q (w 0xecc53f8a8b032e 0x303605c82ca97b3 0x5ba4c3c425130d 0x17060a885c10b9e) (w 0x170425884b515c5 0x7e40e68255030e 0x6b44228957059a 0x16ec430865b0b46)) (q (w 0x1e3a2dbc0c70b6e 0x1d922e0c7cf0856 0x119c3d047578eae 0x30b60db81629847) (w 0x1b02617c02b00c5 0xc0439c46c18272 0x248602589209863 0x30ce09a812d0db1))))))))) (q (q (q (q (q (q (q (q (w 0x116a61ac12d0df9 0x4b43834c3788ee 0x242c4c3844e9873 0x25e403d88010c46) (w 0x30ee1728240930f 0x199e1808667112d 0x14c244bc58b0e21 0x1f5261ec15102a6)) (q (w 0xf3c5e04c3f8b16 0x2f461568bd09783 0x1a4a425c1c71095 0x2cc2620c13b0272) (w 0x1a0423e4c438946 0x311e2748522988b 0x1f5a624c12d0e09 0xf4c6004c4b8b16))) (q (q (w 0x2e760be8b9c9803 0x81c10481991859 0xa445ac8250989b 0x13ac2ba815902ae) (w 0xfa447842518976 0xff4057457594f2 0x286e6128a1a94f3 0x26ca4a8c95115fd)) (q (w 0x1ec4bb4aff94ca 0x2cce5998bb892ef 0x24825acc16b109d 0x33c4f14bb9812e) (w 0x1d3c5ac87be984b 0x22de02888b696b3 0x16c03081df0061 0x1ce65ac8738989f)))) (q (q (q (w 0x1e23ecca810fb1 0x1e605780b304d6 0x1f2c3c28ac70f45 0x1fe600787f89503) (w 0x1a56094811f0d29 0x1c0437e83d90e11 0x314e3fc884c98a3 0x1ab24c3c0c7130d)) (q (w 0x4b43854c558276 0x3166096870098af 0xca262dc12d0e11 0x49435b4c5d8182) (w 0x318609c86ce98bf 0x1b0409d8aa70d39 0x223c04187de8d3b 0x12e458f47df8912))) (q (q (w 0xcac196847c911f 0x318e1e283d8963f 0x25fa632c13d1569 0x46c4f1497f8096) (w 0x2d44d48b1893c7 0xf143448881089e 0x120417e84611282 0x2b1a4d4c4890f46)) (q (w 0x176c0fc46338c66 0x31122edc48902d6 0x31164ce84a90742 0x2a02633c3ab12b5) (w 0x319c60548039006 0x161c34485bf1102 0x1c443d182bf05fa 0x1e14230812d0912))))) (q (q (q (q (w 0x1f1a4d4c9a90e22 0x39c52b4c6786e6 0xa8c0b4828094af 0x28c52b8c5298d3) (w 0x314e08f8c5e94af 0x122462fc9430da1 0x2b414a889e98d7 0x13c001800d037e)) (q (w 0x45c074898b0a72 0x4f428085050226 0x16343ce40ad812e 0x12ac631895e837f) (w 0x2d44014c6d8f96 0x122409e80970226 0x4b448d895a9007 0xbf4401491b8912))) (q (q (w 0x1f2c1b9891b0e22 0x1c42401c7a30f0a 0x200c485812d015a 0xafc17e8461088e) (w 0x2c7c5038481084a 0xffc23e83a10f76 0x1f42056c4891352 0x23ea056c0ad0b1a)) (q (w 0x24ac3674803869a 0x20041ec86450f92 0x24ae230891b8912 0x122436486e71285) (w 0x24ac1ec8c608dcf 0x2b2373c4610dce 0xf643e3492b8b16 0x281e11082069353)))) (q (q (q (w 0x12a41d0899f08fd 0x162c3764c6f933a 0xf1434488811452 0x122417e84611282) (w 0x27ee19589fa98e3 0x31c4639c58b0f39 0x93429e4c71815a 0x263c0b084b9097e)) (q (w 0x2dcc0314c7594ae 0x25fc05980f1113e 0x25c00f8c2910b2 0x162c60d8735027a) (w 0x122423088010c8a 0x31c415f82fd18ea 0xbf44c340f1815a 0x21662c5870b0912))) (q (q (w 0x31ca4bfc2a90b2d 0x3c4056846110b2 0x216605289c481e3 0x20043118a290dd9) (w 0x1b8a4c3c48905fa 0x25041e28987026a 0x2b407884610b16 0x263c63a8c48930f)) (q (w 0x3c44c382bf13a2 0x3c42c58c57015a 0x3c60568589015a 0x261e3a18a690d89) (w 0x1dec4468c630f55 0x223609a86ec8ef7 0x11844e2c4891216 0x3c4495842505fa)))))) (q (q (q (q (q (w 0x242c3fd8c0e93a3 0x29a624484250ef6 0x317e244842518bd 0x118462f87af0ff5) (w 0x11ec49580f105fa 0xf62056c0ad13a2 0x92c4dc40f1908e 0x4bc36c492b924a)) (q (w 0x1c2a4dccc530d72 0x23d24e8c6ed023e 0x10c2ed48eb91d6 0xffc2c6844698a7) (w 0x120409e89cf163e 0x30b61248c2c87ff 0x261a62fc3f31379 0x221c43b4987982e))) (q (q (w 0xb6c1ab81b70492 0x20c24a4c1785ba 0xf0435a81430dae 0x279c3a98c170e7e) (w 0xffc3c287670e22 0x2b408d80ef01ce 0x2b43b343ff8902 0xb7461682da982f)) (q (w 0x29160c08a44985b 0x2a041ec843118b9 0x1ee43e587110fae 0x1a241de83bf1102) (w 0x11842e585251216 0x8845224a818912 0x1ab262ecb19148b 0x12241e081070c66)))) (q (q (q (w 0x10d41de83288c67 0x242c24a83eb00d6 0x1f2c38887d707b2 0x118420587b90f0a) (w 0x2e0437a89630a4a 0x317424083ff182e 0x29447a43298912 0x16341944c5d8306)) (q (w 0x1a7437c43298f46 0xffc5c0469d825a 0x4b438843ff8902 0x2b434e83ff18c7) (w 0x109452b43298652 0xf64527884116de 0x11843aa876106e6 0x87c5bc43ff8912))) (q (q (w 0x2e040778c2d009e 0x102c5404841819a 0xccc1ff88410f0a 0xf14056848108fa) (w 0xca4255868112be 0xf1424083ff128e 0x12ac34080ad12be 0x4b462843ff8652)) (q (w 0x21044a385cb149f 0x11f419983ff0d3a 0xf1424080ad08c2 0xca4255868112be) (w 0x1d54078876087ff 0x227448d898681e3 0x12ac066892b0ffe 0x1bd463687848d3b))))) (q (q (q (q (w 0x12ac4af83c50d3a 0x227437389868d3b 0x1a7452783c508c2 0x1a24440844f016a) (w 0xffc078892b0ffe 0x2b4230895f078a 0xca425586810902 0x10644aa40f18912)) (q (w 0x3c62c680f08653 0x1e8a1ffc0cd1139 0x10662c780f181e2 0x15c427282711671) (w 0xd5c42480e9036e 0x14cc29c82db05b2 0x6042728b5481d3 0x3a417882f502c6))) (q (q (w 0x3a63b189410972 0x15bc34ec3571091 0x18dc3e340e981d2 0x18ce3198ab68c6f) (w 0x134a373c17517a9 0x3a4420c3570302 0x120420c80f1015a 0x122463383ae81d3)) (q (w 0x2c2c5518632913b 0x118405a80e700b6 0x16fc5ee870a8c67 0x1dc08d849f0c92) (w 0x144b187810c66 0x108c3ff807b0142 0xe8c1ab8c5d161e 0x2504212844313ae)))) (q (q (q (w 0x3a43b184b913d2 0x2b407884810832 0x2ada25cc48908c2 0x2c2c55185bf020e) (w 0x39c227805b0c76 0xb6c2448461016a 0x26f43fc80050f02 0x163ff8963139e)) (q (w 0x18c43208c11093d 0x122405a80cd089e 0xb7c0d186368c63 0x109422187810c62) (w 0x11f41d18c5d000a 0x12e41e283f90a72 0x106407484a10ec6 0x118405680f10902))) (q (q (w 0xb7e56387c6800b 0x13941ab817b09a1 0x1417882f51672 0x106407880ad0ec6) (w 0x299426940058902 0x20c5ee44b986ae 0x12243a7870b0da2 0x127c32485bf0c63)) (q (w 0x127c42f82de8c67 0x1e0405a80cd1822 0x7d216fc489084a 0x4640d180330bba) (w 0x4fc05082dd11ba 0x46c31984890236 0x258c3c082df00ee 0xe8c2308c5d0ffe))))))) (q (q (q (q (q (q (w 0x122422184250aa2 0x92c194890685bf 0x13940bd84ce8653 0xb7c17a835702c6) (w 0xccc3b185510972 0x3a4002868108fa 0x3c424080ad0832 0x26a2002c0f10f3a)) (q (w 0x33451740e98b96 0x10942e58c6a85bf 0xf1407444b98886 0x1e0456284b91282) (w 0x3c420c80ad0ec6 0x26a2074c4610902 0x133e4a084b9878a 0x133c2b484b90a75))) (q (q (w 0x1e0407487ff0956 0x3c4002841908c2 0x12e605288ea81d3 0x10643b180e90652) (w 0x1425580ad01e2 0x14078879c800b 0x3a61fc8970800b 0x21f2078c20b1571)) (q (w 0x11f2194c3a10736 0x305c002832901d2 0x133e15088a88833 0xc5c105805f1615) (w 0x2c1412d44e5862a 0x3bc59c84e5052e 0xb6c16f82e305e2 0x14e422780b50ff2)))) (q (q (q (w 0x22042308941078a 0x122440585fd0d12 0x24c40b58c38889f 0x1354291820b150e) (w 0x139624482a11146 0x1d4c27289650e1d 0x113c212844707fe 0x113e24480e908c2)) (q (w 0x7e42ec822f0b51 0x14040d1844e89cb 0xe8c1cd85150a0a 0x1204074847d0742) (w 0x1ffc4b18b1f182e 0x163c0028c450832 0x5dc2d58b388747 0x29447588f5088e))) (q (q (w 0x11f4495839b0a2a 0x10660028b1f01d2 0xfe61fc840516e9 0xe8e60b84190745) (w 0xe8c056858d0ec5 0xb740778a7a880b 0x5ac3a740ef819a 0xcc0fc844f8f7e)) (q (w 0x258c07781a305be 0x1ffc24485870bbe 0x1d3c629870a81df 0x258c3c080ef0f7e) (w 0x163428281a30ffe 0xe8c24084050652 0x3a423e839b0742 0x20ba077c005188a))))) (q (q (q (q (w 0x101428a8b61014a 0x11f41d0839b0a02 0x3bc00283a301d2 0xb7c22387f881df) (w 0x13921d1c0e907fe 0xe8c3808c590086 0x141439781a302d6 0x11f41d0839b0652)) (q (w 0x2c7c622879901d2 0x1424087370542 0x1d1c05687590eee 0x1624480ef0f42) (w 0x1600280ef037d 0x1d6400281bf0831 0x1d8a002c0ef015a 0x2b400280ef8b16))) (q (q (w 0x6fe074847e815b 0x2f721d0c77b0f2d 0x2e9a1d1c48910d2 0xd7c21888810112) (w 0x242c344897917ce 0x162c00244058912 0x306c212890e8833 0xf144058641138a)) (q (w 0x11843e3848907b2 0x16045f9811288fb 0x1a244408ac7016a 0x122423083d9078a) (w 0x120409a86ea8903 0x1e74150847d0236 0x2b43c080050f9e 0x2ec202447d8832)))) (q (q (q (w 0x1ddc3c186e10dfa 0x245c37644058ef2 0x122434488810e16 0x30cc202879d0f8e) (w 0x1184205841908fa 0x101600281cf0a4a 0x10403484310455 0x213c14084d7093e)) (q (w 0x17a4267864503ee 0x17f42ff86030ffa 0x1224150816b0636 0x101657284048833) (w 0x1a5a23ecc6f0009 0x2052099c6d90266 0x127c1df82eb0862 0x12242ff8643062e))) (q (q (w 0x243fc89008903 0x10944e244d78842 0x1684140807b09ae 0x2374107820d0902) (w 0xa840b584190416 0x1c7c3b686ed0f7e 0xe2c23087cf0f5a 0xc6a20cc74f0f02)) (q (w 0x223420c40f181e2 0x11fc19489630b16 0x1014002847d01d2 0xca40df40e9815a) (w 0x2b420280e90ffe 0xf64534899281d3 0x306a0dfc79d0f8e 0x200c24484611022)))))) (q (q (q (q (q (w 0x20c40186d08653 0x1efc385816b0746 0x10163e7874f0542 0x1e0220cc12d0e1d) (w 0xe844c7834b037e 0x15f44ce847b08c2 0x6fe07480050b16 0xe842c58329131d)) (q (w 0x1184074800508f6 0x43429c898a8653 0x3345c082df05b6 0x21f44b18781080a) (w 0x223c4b48385131e 0xbe423d81bf0652 0x15f42c580e9015a 0xf14527410d800a))) (q (q (w 0xb7e23084ab0a76 0x223c4c788031821 0x46c5c081bf05be 0x2b423d8579021a) (w 0x21f2086c00501d2 0x6fe23d857d070a 0x4343ff8ac50b95 0x2432074c0ad01d2)) (q (w 0x1624074410d8912 0x317425540e9800a 0x140568579124a 0x111c25c42df81d2) (w 0x2cd415a81628653 0x11fc19983290b56 0x2fb41fc824b13f6 0x3a405682df000a)))) (q (q (q (w 0x2374429870a8653 0x3402c8b0b1546 0x258c47a8b73000e 0x2944f581a30dea) (w 0x2d406680e701da 0xbe40df89e7106a 0x2b45f6858b0652 0x122400280e905be)) (q (w 0x4ca002c0050b12 0x122408240ad8d2a 0x3a6244810881cf 0x127a076c4890821) (w 0x122408341058912 0x426244810a820f 0x1132085c48908a1 0x122420a41338912))) (q (q (w 0xb7e2448416837f 0x114a194c4890825 0x12241d743a18912 0xfe62448806875f) (w 0x242a202c4890fc1 0x122442e44118912 0x1056244865c8827 0x24fa20bc4891279)) (q (w 0x122440644478912 0x11462448586889b 0x1a22229c4890d15 0x1224400447b8912) (w 0x11fe244868c88fb 0x25e2240c4891275 0x1224404449f8912 0x135e24489f68973))))) (q (q (q (q (w 0x28a2272c489155d 0x122440b45158912 0x15e624489e08ad3 0x2bca2bec4891285) (w 0x122408e45818912 0x161e24485f4823b 0x235a2d4c4891261 0x122434245ab8912)) (q (w 0x17662448b968b97 0x103a2eec489150d 0x1224437440f8912 0x180e2448be68beb) (w 0x306a319c4890d05 0x122422546378912 0x18ee2448bf08897 0x20e2321c48910a5))) (q (q (w 0x1224451465d8912 0x1a0e24488e08d03 0x2012333c4890ccd 0x12245ee46858912) (w 0x1a260058ae88913 0x1bda345c62d037d 0x2d32346c7451666 0x1b661dc8695802a)) (q (w 0xcfc16f46eb9646 0x1a8e5bd86a28deb 0x295239bc03901d1 0x10dc30747458016) (w 0x29451844338866 0x107c133855a886f 0x41a133c589051e 0x1bc115455b8172)))) (q (q (q (w 0x6240f9477b87da 0x9c0c48a7083e7 0x41c0fb81f500ce 0x9642df85df01d2) (w 0x1f8609f81128f2f 0x7cc5c747fd819a 0xc6c3cb831883e7 0x19407347978c0a)) (q (w 0x2f92032c07d014e 0x15da03ec6050bbe 0x139c149426784ce 0xae4210826706ca) (w 0xb9418a42678886 0x6ac2cd81550532 0x7dc0fa8167034a 0xc5617f86050bbe))) (q (q (w 0x11f21b2c58b0f99 0x15de08484e78b4a 0x15623ffcb7d1769 0x12022acc5830b12) (w 0x23640894801835a 0xb5c1f348058232 0x14c44c483a0900f 0x202e16882949013)) (q (w 0xa4a406c17f09a5 0x123e05089eb091e 0x1232408c3cf0219 0xf3c1d048178c5a) (w 0x20e625187c8905f 0x1721cdc39b0709 0x2cfc0e041e783ce 0xb721c4c1d50712)))))))) (q (q (q (q (q (q (q (w 0x8ec3b1485385ee 0x217e32f850a90bb 0x72e0e981cb0599 0x298c1b780b51109) (w 0x2df44e0486988ae 0x21f601b810690df 0x1ef43af85f50e81 0x221604f89d28f7b)) (q (w 0x1f7a447c21b157d 0x6f407847df824a 0x22a617c82d89147 0xb7a46bc1251209) (w 0x2a1423d48d98c5a 0x53c0a984f691c3 0x241e05d811c91d7 0x216a485c91108a1))) (q (q (w 0x39a00dc01b0132 0x1fac08347dd8fba 0x5640ae82268fd7 0x2436468847e90b7) (w 0x2d422ccc2550b31 0x63c32a490f8302 0x9d613a8bae8cab 0x1d341e783730741)) (q (w 0x8aa488c7470e86 0x256c03583eb004a 0x41c31186030a2a 0x2e424f847d0b4a) (w 0xde2115c41106be 0x10a4307438d871a 0x1a2c23e4515884e 0x22aa48bc33f0d17)))) (q (q (q (w 0x29c0c681cd04ba 0x196054831b00ca 0xc5c109821512fd 0x242407640a98632) (w 0x35606a845a831b 0x3fc5b7811f0c7d 0x2b440ee8c12823f 0x5f410ac2690402)) (q (w 0x976418817d1016 0x1f1c1b984a31011 0x20a43c087bf016a 0x13c5a885ed0232) (w 0x18d43ce83cf045e 0x1f345b5878f04ba 0x5f414a817d11ea 0xa5416b8ade84bb))) (q (q (w 0x9760be8b6f04ba 0x17f42da883312e9 0x80410a820b0636 0x14c3c0829704ba) (w 0x1abc027870b0252 0x9140be8c4d008e 0x199210ac7af1062 0x13dc296825f0722)) (q (w 0x84c251831709e6 0x1efc337860511a2 0x114c228847f10de 0x12bc59d8a93030a) (w 0x68c0de81b70f8e 0x1abc3858129042a 0x1c7c6268047009e 0x8bc12e87cd0f5e))))) (q (q (q (q (w 0x23d44188297048a 0xad4609418582fa 0x61414a42138562 0x19418b418582fa) (w 0x16bc2d285fd00cb 0x11f45be849f0042 0x1c2c5b7812507f2 0x8563d6871f0eda)) (q (w 0x85212ec7dd062d 0x1b443c7842f055e 0x1f3c03d8099014a 0x1f420c2c185013e) (w 0x6160c282158b12 0x11f22d7cb6f08f5 0x243427b46358c5a 0x6fc3c3870089ef))) (q (q (w 0xa843b2463f891a 0x1e7406387628f0f 0x202611d84808fbb 0x552405c86716b9) (w 0x2ec4083415585ca 0x16fc14c829d05ce 0x20ce228886f0b96 0x2ecc16582e50b2d)) (q (w 0x2e945e948678206 0x1824433849f082e 0xfc433c4510b4e 0xc6c41982e7053a) (w 0x20ce5be85fd0632 0x62c13e82c1062d 0xc2430b48ab830e 0x246e23b8b44921b)))) (q (q (q (w 0x2b242ac83fb0b05 0x309a1fdc2f908ee 0x20c20245598692 0x64c4144405853e) (w 0x23f2495c1bd040a 0x10c1d748fd85f2 0x12fc25e85829263 0x24ee10d8162897f)) (q (w 0x24f61228b830402 0x18ac2088b110651 0xee457e493f88a6 0x127c24a80b5127e) (w 0x163454e8c110e16 0x2641438b2300f6 0x27c5b88013014a 0x1a2459688069287))) (q (q (w 0x92c4a189631052 0x2941438b230512 0x1e8c60c8a1e850f 0x2dbc229862b0faa) (w 0x26403d8589153a 0x27c1258287014a 0xa261cf8030850f 0x1a2602e81d90381)) (q (w 0x201e5ed83011455 0x2a724a1c30108f9 0x6f4281495586a2 0x1bc42ad87108a07) (w 0x139c182495b8ece 0x16fc073870a92bf 0x654453816292cb 0x3fc486857692d3)))))) (q (q (q (q (q (w 0x243604381be8aef 0x2d40668a410db5 0xb6a4b8c2fd0e52 0x25c439749799532) (w 0x1cb409c897901a6 0x16f401786bd100e 0x2242017c2fd0e52 0x123c39689710b12)) (q (w 0x33439786db026a 0x123e17e872901a6 0x123c448c05114cd 0xbe395873b005e) (w 0x20124bcc0951405 0x1ca417c8979013e 0x201c4b8480585fa 0x1cbc1d285bd0e5a))) (q (q (w 0x201406982d3091e 0xbc17c86db026a 0x1cec39582fd0e52 0x123e448872a805f) (w 0x12ac4e689731069 0xa3c0c1801502ee 0x1a4404f805111ea 0x92c1d2848f01a6)) (q (w 0x1cac17e8729005e 0xbfc30b87270e7e 0x27c30b402f8602 0x9840b143a595ca) (w 0x81c56c82950332 0x1d7402a8b2b02fa 0xb5c597448f85fa 0x52c0be8b510b7a)))) (q (q (q (w 0x21fc08b848f019a 0x185c02a8ae5074a 0xe0c06c414b805e 0x5f41048a9f0386) (w 0x864473805510fe 0x27c02a8117027e 0x185c02a814b173e 0x1d520a5cae5005e)) (q (w 0xbc57282fd12de 0x13c30b81190296 0x2b9404f802f0c2e 0x3fc5b7402f8c2e) (w 0x5440c402f805e 0x70e14382928297 0x23d2143c3c501d9 0x1fc41d2c0150026))) (q (q (w 0x123c0a58294891f 0x16f6547848f8496 0x1e02079c00d01e5 0x204a2dec5bd091e) (w 0x75c4b486db9672 0x9a40ca824b11ee 0x92c147829513ce 0x1ca623989dc8e4f)) (q (w 0x277a395c2d51571 0x514031472d82ba 0x210c39685188e5f 0x1cb621581048a33) (w 0x298a0e1c1c30519 0x2e8a146c32d07ba 0xadc0e1473b81a6 0x640a2475d82ee))))) (q (q (q (q (w 0x76a3f8c05f00ba 0x1b6c0b141db897a 0x1b6e17c89ba897b 0x1222402c1bb1559) (w 0xc1c41644898616 0x204e18188d6900f 0x1f7a2adc2fd0ab5 0xcac40147df85fe)) (q (w 0x101609284048657 0x190a146c3350519 0xc2c32e43358616 0x190e07f86828617) (w 0x174a32ec2fd0d09 0x12cc32a45d3829e 0x145e28c85168cab 0x112a207c2fd081d))) (q (q (w 0x2dbc3184127824e 0xc2618483a28897 0x18fa1d1c3210ef5 0xc8460045198816) (w 0x18c618089648643 0x1e5a2dbc2fd0b6d 0xc0403e43038606 0x8ae17e822a80fb)) (q (w 0x176a195c32f0655 0x274133432f860e 0x9461b3825084cf 0x2de21b3c60d1539) (w 0x24c56f45db80a6 0x1a0e03d83288c7f 0xbce17b82f31671 0x1bda17bc3551131)))) (q (q (q (w 0x83432a46858542 0x1bd604786f48ef7 0x18e417580210485 0x17c418b85e10c1a) (w 0x2a923cbc6050b7e 0x82c5b44803979e 0x20b601986869033 0x1d4a46bc0331105)) (q (w 0x17de3eb86d70bee 0x2962114c05b0451 0x1d524b4ca4b0336 0x25c637e8777018e) (w 0x1e8a4a6c1931299 0x94c121497395f6 0x261e342870e92f3 0x1f3a3c3c7870e81))) (q (q (w 0x8aa4c4c74f0542 0x191423e422b88ce 0x6644e546378c6e 0x1e020b8c17110f6) (w 0x264e385887b8086 0x24ea444c8890ecd 0xcfc076493b843e 0x26a609f894a933b)) (q (w 0x117e22e8a9708bd 0x141a4ddc033065d 0x20a20edc50103b6 0x8ec3ea4501802a) (w 0x30543c042cf859e 0x1d2c04787069383 0x105604784148e97 0x3b452486990e95))))))) (q (q (q (q (q (q (w 0x1a6607689c90652 0xb2401381c70ba5 0xd7c07045d38596 0xd7e0e0883481c3) (w 0x109421583991539 0x46c00380608e97 0x27160238207008e 0x27164e282210e15)) (q (w 0x105a4e4c1810411 0x232c3e449cb80f6 0x9ac05748cb8e9a 0x2f436f426b8166) (w 0x2ee5b187590176 0x1a6a05ec2e90dc1 0x23c2d2874312ea 0x18ca36fc49f08fa))) (q (q (w 0x2c543a349cd835a 0x1f1c5e087be8e8f 0x273e3c787cd0f3a 0x2e220efc1df0451) (w 0x76441a42298572 0x4ec35949dd83c6 0x2c6c233848493bf 0x10419749e18822)) (q (w 0x23411c49f78356 0x6440c484c48473 0xf7c21e841e93f7 0xd2c5758afe887b) (w 0x4d435b4a298952 0x1d84251875e8d6f 0x1a96352874c9457 0x201a45ec0551179)))) (q (q (q (w 0x196426e4a31835a 0x292e30e83ae9483 0x41a527c5d50369 0x2cec14a4a5589ce) (w 0x1abc094870a94af 0x299e15c8b7e94c7 0x1326264856f1435 0x314232810317c5)) (q (w 0x4cc16f84990852 0x4ce1e7848d0742 0x286e08d89811821 0x229c06880ad10dd) (w 0x81c1058297189a 0xb5c009828a94d3 0xea42de845f0776 0xa2e0be8b5100a6))) (q (q (w 0x2d440db8b2d16d9 0x1cec0178a6902fa 0x29a61d4805302fa 0xdbc43782970515) (w 0x1eac38285d90252 0xbc35487b30f4e 0x82c5a881a30e76 0x2844029817d040e)) (q (w 0xea42de882b095e 0x170c1bc428b94d2 0x74e25a839103a6 0x128c0f982ed0dd1) (w 0x6240e984f30962 0x7d42ee8025029a 0x11fc46884510bbe 0xe320c4c259005e))))) (q (q (q (q (w 0x14c41e9859d0c32 0x13bc0d782d9045e 0x19b40c4814f0346 0x172c171886f08f6) (w 0xc0a0c4c31f005e 0x1c3435881d3806e 0x6243d8872106f3 0x2b40178451063e)) (q (w 0xc7e3b783788313 0x22b416c83d3141d 0x128c2ec89fb0346 0x11ec336847f0ca6) (w 0xde40e9870686f3 0xb8c437825908a2 0x11fc46888eb0b96 0xe3443e86fa871b))) (q (q (w 0x1a7c1bc86aa871b 0x2a74228831f071a 0x172c171886f04b2 0x219423f88d111d6) (w 0x34c54e80ad0312 0x234422480b501a2 0xc7a0c4c02f08fe 0x12d419181f306f2)) (q (w 0x13d427b81c50d46 0xb740d181c103ea 0x21bc2e5825905c6 0x11442ef896304e6) (w 0x2c2c23f88d111d6 0x62422f889106de 0x28444a185a504e6 0xbc1458963095e)))) (q (q (q (w 0x13120c4c3a90b7a 0x13c40f5850914c2 0x128c411836f0bb2 0x237410886b10d56) (w 0x234432981890416 0x258c2578a1108fe 0xea42de802f0516 0x70610881d28313)) (q (w 0x7020e9c0d31121 0x1c7435687090252 0x11440c4876b0f52 0xbc145896303a6) (w 0x2ba0c4c96d0752 0x2f8438541f387ee 0x27143258061048a 0x304409680d10032))) (q (q (w 0x74c08d8c491866 0x9660c4897d0092 0x1a22145c0491535 0xb8c10382dd11b6) (w 0xa5c437890b0416 0x5400480130526 0xea4024802f0772 0x9640c4897d01a2)) (q (w 0x82c0f38522863f 0x1f9414b84e910de 0x5400981450526 0x163433f83b9189e) (w 0x1240e9802f143a 0x16f414584af1422 0xa5c34a41458752 0x62402483b903cf)))))) (q (q (q (q (q (w 0xc7c0a287d08517 0x2f1a0a2c97d04b2 0x1bb4045810705d6 0x1eb438f870b0f1e) (w 0x258c05a86310eda 0xc40ec8b5105ba 0x242c10582e30fe2 0x1240e98c3310de)) (q (w 0x16940a287290516 0x16f4017845108fa 0x210c1fd41d38752 0x25f40e986db147e) (w 0xea42de81450e52 0x6240a581450b16 0x6262b881c2828b 0x1e543d8852b0f11))) (q (q (w 0x1e8a0e9c4b70962 0x9144a74259905e 0x14c0be8c4d0772 0x46c4c08b0a848b) (w 0xc7e33386b48517 0x1eec12289630516 0x298a191c2970b16 0x2374437811b1302)) (q (w 0x8b21bcc3a9005e 0x91410381b702b6 0x916029817d16a2 0xc8c122837912c5) (w 0x20ba122c6eb052e 0x141c16e836f016a 0x1abc01b870a8647 0xe3600588a486f3)))) (q (q (q (w 0xa4c14a819f1675 0x237c43743f78976 0x1c3c4d486ee87f7 0x187a093c12708ce) (w 0x104419e839308c6 0x18b450d8af9091a 0x1b3436186d31286 0xbc36486c70d96)) (q (w 0x51412280570752 0x18d441e848c88bf 0x191a25ac3a9005e 0x119423181cd04be) (w 0x242c437844d0d02 0x1c843b787c10822 0xabc1d4802f096a 0x83c2a38768896b))) (q (q (w 0xfd41b08393039a 0x242c437844d0d02 0x2a7225dc79f0822 0x286c57c84bb096a) (w 0x91402483a9005e 0x12d622f82af028a 0x1e443d081270821 0x117c50d8af9096a)) (q (w 0xea40178963048a 0x4ca093c48f028a 0x18b4311848d084e 0x1c8c3878a530b4a) (w 0x1ed43b887d30f42 0x123461f41338f22 0x4cc4a1862d0856 0xbc1dc833906de))))) (q (q (q (q (w 0x2a9c02488230752 0x12ea213c145048a 0x109c62c842b03ce 0xce4411836f0266) (w 0x91455380490772 0x2a741d4802f028a 0x4ce093848f12c6 0x5c50684031049)) (q (w 0x56c0c9801b003a 0x26403081df044e 0x2d2a0efc0490032 0x1814105831b052e) (w 0x46c1d4802f08a2 0x49c122813303be 0x7560ea8b3c83cf 0x754113815b03cd))) (q (q (w 0x51410585cb05c6 0x46c55383a9005e 0x91409981df0286 0xa2441141d5824e) (w 0x78c0ec82dc83cf 0x35c0ea805d03ce 0x2a9c0a281df0286 0x91402480190266)) (q (w 0x9140248895024e 0x2cb41998a56824f 0x2f7c5a48b510712 0x1245eb817d040e) (w 0x49c12281450267 0x7560a581c2824f 0x49a0ecc1270572 0x6ec19141d583aa)))) (q (q (q (w 0x1e3c3ce82e303bf 0x8bc48589cf0f9a 0x19b44a18623095a 0x92c1d4802f08f6) (w 0x286c0a2858d12c6 0xacc0b1829703b2 0x78e093875d03aa 0x2040b28b8512c9)) (q (w 0x196411f8baf00da 0x128c51c859f0bc6 0x9cc4e787c704aa 0x11fc32984511216) (w 0x11ec33681d3041e 0x1c7c3c787cd0f7e 0x1e3c3ce81df10de 0x188c17186d10f9a))) (q (q (w 0x16f425689431216 0x58c0e281e30b1a 0xafc0ea82970566 0x258c3ae855f028a) (w 0x76450d83a9005e 0x62450a406d824e 0x1b6093806d0306 0x57c0c4c58910ed)) (q (w 0x1b40b081270eba 0x1b60a282450266 0x5f40368ad90311 0x2224209412780a6) (w 0xed2099c42d0b0a 0x36c0998077144e 0x16240a488c705f6 0x87c5ef8b2b0d2a)))))))))) (q (q (q (q (q (q (w 0xea401781270332 0x82c03688bb15b2 0x286c029817d040e 0x1dc15986d880ef) (w 0x1de0be8a6700a6 0x299a093c1c108a1 0x2e9440941338296 0x28ec4d48a390e16)) (q (w 0x1eb438f87631076 0x169430286d10eda 0x11441fd890b10de 0x1bac14b89631286) (w 0xbc03b8133153a 0x241203bc06d0752 0x51636b8711183e 0xd4c343800d0ae5))) (q (q (w 0x1de2c68077014a 0x1de03b81331435 0xd4c47d89ad14bd 0x252c62480190092) (w 0xac45f541338236 0x1d41a484448293 0x5dc00d801d002e 0x31240a48be902c6)) (q (w 0x6409989811866 0x1dc08d828b0092 0xff40f9401b8132 0x4ce05288f0803b) (w 0x1a4200dc01b1435 0x86c100414b8496 0x1ada0c4c17d036e 0x70609c8bf5154e)))) (q (q (q (w 0x132a0e2c15911dd 0x2a4c10381d58a42 0x162c37841d98302 0x78e00888c283bf) (w 0x79e54981811725 0x67e265819f1649 0x13aa0efc1df0dd9 0x17820d0c36b0342)) (q (w 0x16fc2f8831b1006 0x18bc52441f38c0a 0x2a8408c422783e6 0x27c122c04f02fa) (w 0xa2e14b8b228513 0xee217dc0991441 0xf7c4a0432392aa 0x9144ea43338876))) (q (q (w 0x2dba1b5c80d0026 0x9846024389813e 0xed65958295129a 0x2dbc1c4804f12dd) (w 0xf7e5b7804f0232 0xff6025817d140d 0x2aea1dac1fb0769 0x1c721fec02f07fa)) (q (w 0x100e0a781531662 0x1c3c0d1804b0409 0xbf408d85ca840b 0x1acc102820b1732) (w 0x1c3c3b282c5016a 0x4ec2e542059182 0x81455c820b05fa 0x1d9416288c10346))))) (q (q (q (q (w 0x6f428e8b40840b 0x10442318928884f 0x21ba219c3bd0866 0xe82155c20f0556) (w 0x188c060849f00d6 0xa7c48543a188fa 0x111615282808877 0xa3a22fc42f1219)) (q (w 0x984438448f8572 0x12ee1b08654896b 0x28921b2c3650fa9 0x64c26844eb8ade) (w 0x7745af41938336 0x242c161841689df 0xb8c2c142c3893e 0x2d5c27782d889e3))) (q (q (w 0x1cda277c17f0402 0x91c49d41238246 0x250a27acb57171a 0xf34298451d8b4a) (w 0x19842c88607046e 0x63c28586650cbe 0x17741ae802503a2 0x11442ef8b1303f2)) (q (w 0x11ec336847f0ca6 0x8de25184f70722 0xd92122c0a30489 0x127448b43cd9596) (w 0x18cc18885dc8a57 0x118c232878a8abf 0x124c1b883ae8ae3 0xefc1de849b0f16)))) (q (q (q (w 0xcfc1e389430c46 0x1ec17e852a86e3 0x12c06681170d82 0x310460886b71732) (w 0x18741b843c78236 0x1aec1e386bd1286 0x25821b8c6cb0d86 0x30441b886c70236)) (q (w 0x258460843719882 0x18ca1e3c11b1882 0x6ac06583150622 0x2e0436040cb8082) (w 0x1b2c36186bb0196 0x22ea065cc110236 0x33408b80111596 0x32c35e8b990096))) (q (q (w 0xce419d83bd1212 0x304408d86cb0d76 0x32e1e7836507a2 0xebc24d80210215) (w 0x12740c6433b86ea 0x32c19d83bf077a 0x11f430e862d0c46 0x1aec35f8ae508a2)) (q (w 0x1b3462086b70d96 0x32e1e386c706e2 0x11f4316849d0651 0x258408986c700f6) (w 0x304408d894b15ca 0x45c34186c6831b 0x434316849912c2 0x30444a58ae508fa)))))) (q (q (q (q (w 0x63405a80450236 0x30444a580cb1822 0x260a065c11b1882 0x304406586c5009a) (w 0x1b22065c11b1882 0x1adc08d80cb184a 0x29b41b240cb9822 0xcee5218398831b)) (q (w 0xe635980390f05 0xdc636880870e9d 0xf3c364842f0f41 0x7da1bac1bf05be) (w 0x16840b38aa50316 0xebe2dd85a30b72 0x14a41e8c54106c9 0x1aca249c3c50942))) (q (q (w 0x12660298b27008e 0x1d8c41d89d10b95 0x14a61d5810a8937 0x1e14295c04314a9) (w 0x1a5c09286928a83 0x4dc09486b88b77 0xbc459c41298b76 0x266c2ab89a6826f)) (q (w 0x8ec14c85d28aaf 0xf8c1b2418b8316 0x91e123836487c7 0xd92124c24906c9) (w 0x14f41b245558aaa 0x14ee29d83648a7b 0xd9229fc53f06c9 0x149425744a98952)))) (q (q (w 0x14d629a8364895f 0xd9229cc53906c9 0x149412745338a66 0xfa629283e8849f) (w 0xd922a9c55306c9 0x14dc1b243e187c2 0x92e12583648a6f 0xd92256c5250959)) (w 0x23d41b245bb91fe 0xb87 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(2,1094496220117393614),(13,13893034017),(14,7859263322892843270280),(17,3367548648892281095422663763606074239930875922),(23,639039),(28,9150512881256066441231),(50,239478555724302879372056975248413221087493977796689930),(54,117661637238967),(59,16711803063),(60,65289816399338940839149704),(62,130872972157180921396854798),(72,14462634693044667080722),(84,7870367244415686439280907911430161),(86,86871888756769),(91,67962582269071984779177599206112337934),(93,8043618172539943247899),(94,927827290380279867),(100,14942272563558670942235),(101,10200817688),(106,8117553796211801309340),(112,3166841946426044110890936057734487742502641690),(113,12214255649),(115,10551816850933027127318),(116,10551816850933027094542),(118,1540279456911474758),(119,16980066362),(120,11806704430571552440352),(121,133603213631631),(122,66196252509633430609363084),(125,118210855952538),(130,193520221224992),(131,10551816850933027127310),(132,10551816850382935736334),(133,1558296054712582170),(134,414381199000584218),(135,720663361889706129),(142,10551785325185745502233),(143,1441184320109928477),(145,86441110967249853105750033),(147,247607957420707649377523720209),(148,86871620321313),(152,131951865561121),(153,118211594543287),(155,8375673092609590755485),(162,5801393134317497642352482848325664),(164,55315034689386229911437448),(165,8966135553199758074039),(170,122105197404644304371384354),(182,1324114368627277863),(183,1324114369164148775),(184,8966176068551893704873),(194,131953946189999),(196,1085470326815842477),(197,52174531574135881641439197620817240110),(198,1017933926738837618),(201,127006882013353),(207,9150666051479267647654),(208,136355549880457),(217,10994736874783114616842),(218,10994736881380184383498),(220,1139539913509036205),(223,1540279456911376406),(224,10671587361),(225,1121499123901980838),(226,131953543487632),(229,1414190210337841178),(231,16980033590),(233,1666464917665529957),(234,1085494518957351078),(236,132506655146159),(237,1058470170803470504),(239,1277980),(241,15503999127),(242,76171182131347188388020378),(243,1117024664487215279),(249,130869429986006400537722911),(255,792729753094307879),(257,792729752825872427),(258,74962034730069009176444955),(265,1080965627676819609),(266,2040048),(267,247603725700719154157431570448),(275,217903744076348828622075985951),(276,136904701304985),(277,247615513354708236595070492701),(283,1282441229808002139230268479771888431241936930),(284,93694961032858202682998803),(287,11289668611578937106450),(288,11289920813158069854226),(289,34456821090472030252523530),(290,968376736504209567),(291,100617462112370),(292,102816485367922),(293,102816619585650),(295,100067639189619),(296,5030636817228774789258891844960406),(300,104581381537526519750541338),(301,136351656902713),(302,18740564065534770753519638),(305,102816485294234),(307,75264561576132710384459929),(309,7969808679346279465096),(311,1135043461982617789),(314,7302553858654304744000000899833896),(322,8929070911222122463386),(323,1540347076943732806),(324,102816619552927),(325,12282093625),(326,1139531116678127770),(341,279249018171949081),(353,18740527172059267785285654),(356,1414163272303001642),(357,1414163272303001626),(358,1414163272302936090),(359,94909975088665088936460314),(367,1540278906820018198),(375,247606446115877198397983440924),(377,1139535512979595432),(379,15503843503),(381,1089973376687399065),(385,8782530966338077492384473463119886),(386,10551947470165694996494),(388,195611453197918226425913270294),(389,14206428078128464511811598),(394,71946493676244855658828510660783128590),(398,1468220762757857351),(399,1134986274693046304),(400,284756435391235138336973930506),(401,127007485706326),(404,1540279456911474710),(405,14430052505),(407,463901001343385614),(409,136905506873557),(410,14508844018487257410519054),(413,73450914551760238799413452),(416,194620672491619),(417,1468229558850879559),(418,1468229559387750471),(419,972895730905194646),(431,73450877464594764998754476),(434,1982578),(435,10552501410720838311962),(437,8929264587446441861279),(438,7969898772231695442056),(440,1080963976328306711),(442,846825948315481241548315213846),(443,12765628834200420605963),(444,1080950781651574799),(445,32039412254177977467813903),(447,129206509478086),(451,1053962723422486682),(452,12282159167),(454,1695895),(455,1630361895557636173),(458,24428519468),(459,1058448728716075162),(460,133605361385687),(461,121510666289355),(462,129207784546474),(464,3357640721874572009491),(465,247616118444883924500303011850),(466,133604018970807),(471,710603878974028884937411911694),(473,1044962122311327951),(474,68915524023598193443070102),(483,14429650977),(486,1058472919313989746),(488,124258908258418),(490,7017998479299053705295269300813850),(491,12470404365078758055954),(492,3948017612972844769342),(493,12470512453668838203410),(495,842273747377504319),(496,120410819158130),(497,120410953375858),(499,8929278094399113904282),(500,119860996235379),(504,113652751966364216383176756),(505,11812593815),(507,8597025012095827361942),(508,279240771163570190),(509,8855220860884745650208),(510,72844643644831777476304954),(511,968376734893449369),(513,1630431714076123171),(514,247724369865023502),(515,968389380955103382),(516,9335146994218279608473),(519,3394610784961363705887),(520,50583440965664),(521,3394597260418653487136),(522,86441406101657428185833501),(523,279253966913945622),(524,136350046027809),(531,9298240006267967332527),(534,131955757875289),(537,1010189298560023912120798412825),(539,118761685901495),(540,138555109343321),(541,279256165937053721),(542,1094492921246458006),(543,128656686055530),(546,93696215411453014768295958),(547,4464503913093844582425),(549,708174244735740890132368449568),(550,544999332492329016),(551,1080990366620311591),(552,3539006),(553,3440702),(559,12618117929805699014681),(565,15052993575241854238749),(566,247616118703174372530829410332),(567,1139536064883155144),(568,1026942225773822109),(573,3407934),(574,3506238),(575,3473470),(576,32438948806682),(577,1094495120471548054),(578,119860593033306),(579,1540278906819895321),(580,10551893420373096783894),(581,1288061931101593622),(582,12618090910408166268998),(583,1121496924475826326),(584,23878056036510077672480790),(585,97863179329587),(586,355810211233259542),(588,136351187067000),(589,8855274911783163772976),(591,279240771163602966),(594,194621209395299),(595,1288059732078305294),(596,129208120270962),(597,15705358563),(598,15436898419),(599,15705333875),(602,8523229028602338467990),(604,3383355),(605,3874275651231588646946),(606,1094473677444317352),(607,139103590645948),(612,1080990919330308294),(614,1040455769877454919),(615,127248408177052279909048358),(619,846849518089030855946956030024),(621,1621353597059530792),(622,1621361843598065704),(623,1121528813870399654),(626,100954161410918086504693774),(627,2351166),(628,1117020816129196200),(629,131957033476273),(631,69823841746828046554751146),(632,1139544861982818365),(634,73451135912689120964960431),(635,481939041164967978),(638,130305953980587),(640,1058455326389821582),(641,1062978719843836079),(645,200118431744044),(646,1085496717511073962),(648,76473598089726430331855014),(650,15052993573043837698114),(651,73148867591322213893497014),(652,846816880043695580120248672326),(653,1135037413930401964),(654,2351151),(660,12765561280205808680975),(661,2914864812663677116442),(665,134705409843314),(666,134705409581170),(667,134704335839346),(668,124808731189362),(669,134155586912370),(670,134155586650226),(671,134154512908402),(672,76169926973529023909715994),(676,1675403390463148084),(677,112443752355270242096021554),(678,1139547611231699122),(679,1121529913046376658),(680,1121529913046163637),(681,139104664330354),(682,139104664068210),(683,623996742166823858302160093365),(684,1080977723512455310),(685,10551803340134145040398),(686,1135043461982617780),(687,18740527131519724716040218),(688,206716307021912),(692,4243233078742872473638),(693,9298253512116429856951),(696,14315123812294747291714),(697,9187446931491174793366),(698,1089990971021189270),(699,247715023680618510),(700,522480785270915134),(702,50583440965657),(704,3691380761),(706,138553096110173),(707,32989308665882),(712,1751936541212688394),(713,13892903054),(714,1769950939722170378),(715,14315123789751604543522),(716,2312442301262406305528384630046738),(717,1823994135250616330),(718,1842008533760098314),(719,15089887040847405711394),(720,3449143),(721,3481903),(722,3514655),(723,3547451),(724,66524144861216),(725,481918149437308975),(726,3449113),(727,3408030),(728,3547417),(729,3514653),(730,3383583),(731,5821316506247402456388216608251918),(733,1017933926604423282),(734,133603213631566),(735,3547423),(736,136355549724761),(737,842273746773524594),(738,14794739135668052885538),(739,503637843795665278203456558679590902759458),(740,3187015),(741,34088887386144),(742,3186983),(747,86441553801713007995387935),(748,4243233078743140909098),(749,113811266068649),(750,279249568330498086),(751,3547439),(752,10551929453568162258958),(756,3383607),(758,1040432130981970062),(760,3547447),(761,3383611),(762,463901001410535438),(763,13873086586887337082996),(764,108202661326189092844003375),(765,136355885244595),(768,2213825487468333629454),(769,50032946954266),(770,3547457),(772,247607957310063223078939590666),(773,14942313105852063088706),(774,10551929453568162258970),(775,15052993570294320398402),(776,396364600662482975),(778,252563344724350999822212415498),(779,1294366),(781,3481935),(782,3514703),(785,3514715),(788,3383639),(789,3449175),(790,3514711),(793,32989308600346),(794,2809918),(795,9150666008039564754976),(796,11437373169657520209951),(797,517946946456313882),(798,916177787583101432530488442964),(799,96217939001497),(801,708163969013839053447290413078),(802,3514721),(803,2454431560583041301546289728946210),(806,549957784193497929607120731413282958934050),(808,3449191),(809,3481959),(810,31738066224962816346259490),(813,3416427),(814,409860003831472150),(818,4021732510230617849890),(819,30789479956497),(820,68916704768358342830153928),(821,3383667),(822,3416435),(823,3449203),(825,289712427268365160154757873716),(827,11806461172968749006865),(829,3449209),(830,14430101663),(831,14698537165),(832,544992735422562360),(834,819742001720664094),(835,14430101646),(837,396364600662540310),(838,963870386419859479),(839,34760417753075723381891134),(840,1094498968896454834),(842,13356171447),(844,846820507706706249576388157522),(846,127558852731055),(850,8634112154473641828406),(864,102264782405665),(877,1139531114798792861),(879,510086307623423279368828608538),(883,1121523314097250473),(890,103366957998188231465033759),(905,1139513522210095274),(915,1094477526070411414),(917,851283145722814619),(918,1585333595462623264),(919,53198565936816090390823048),(920,8670987648019868377263),(921,91819959640206),(922,16107815056),(924,93700606493217123155779634),(926,9150634525731381903510),(930,133055538454671),(931,8043618185727237677083),(933,133605360607321),(939,1117010367815032890),(942,136901748514985),(957,31738066224962816346284066),(963,1116994974383554617),(965,14315123807345938333762),(969,138552827387993),(971,589388002770738416113124974973249449615389),(987,16912924735),(990,747786514375157185341655736334),(1004,601708682971479263127449272524),(1005,127008090284185),(1006,1080983769818849307),(1007,270246216292581401),(1008,716158662750683281),(1009,136355549216857),(1010,12282306713),(1011,86447346669393529881427990),(1012,2941215),(1013,18740416455553384058142734),(1014,102816283074587),(1015,1697891148406128672),(1016,6493965568458525622412),(1017,14497276111),(1018,14430101593),(1019,1094503917638443206),(1020,14497276047),(1021,1026940026482163865),(1022,842260552030011537),(1023,34088887451696),(1024,481917599077490714),(1026,1085496717980688557),(1027,11142297321521979711530),(1028,517946396431958042),(1029,12654984380961251581974),(1030,1040455772025577647),(1031,3088695),(1032,4243165518152533000218),(1034,72538648572195291275821096),(1035,15827824379233628250182),(1036,96218407903247),(1037,127008761372879),(1038,1058472920723677391),(1039,614091710584585833374241325254),(1040,1094495670428688586),(1041,1695946),(1043,13893157009),(1044,1058448728514674830),(1046,14430101519),(1047,12765664862997775466522),(1048,101167352111254),(1049,16616952421096962606098828193041743903),(1050,1094478076094898346),(1051,131956026343517),(1052,9150638968851158327395),(1053,131951864815675),(1054,13892698183),(1055,13892116495),(1056,127008761372847),(1057,1080994218401956011),(1058,11142315338119512449038),(1059,12483674175),(1060,127558852591791),(1061,2312442299146564760276648040136722),(1062,968374535870169230),(1063,1396182408629731366),(1064,9298276039463032791218),(1065,1139513521673158810),(1066,2629947),(1067,1044962122311065775),(1068,118761685852343),(1069,131953543487662),(1070,1080966172868272179),(1071,213312571277356),(1072,3416379),(1073,1139531116141191322),(1075,1115127104774112050517557689388554705292091402),(1076,2821354641690967975066598885550830732257255438),(1077,26599578080272879938953242),(1078,2547999),(1079,34088618950688),(1080,1040432131183337622),(1081,9335079442422691348680),(1082,1117010367546597430),(1083,138550546104488),(1084,986391133402873998),(1085,1080977163420950543),(1086,86440483710397902728937489),(1087,932341340804694166),(1088,3416411),(1089,127008023109774),(1090,1089973376687325343),(1091,1085494517078286505),(1092,138550948626493),(1093,8633787858466026315806),(1094,16107405345),(1095,132503701938349),(1097,8892371093802672767112),(1099,16174530590),(1100,13893157039),(1101,14430101679),(1102,100954161428869262558674958),(1103,136351858475181),(1104,3039543),(1105,96722736381154319212675104),(1107,102816753819802),(1108,1139513522008703133),(1109,6491138614733418638985928229855264),(1110,264949393987766175309473579026),(1111,13872496542212319518776),(1112,13208332681418425950255),(1113,91277847263391892178780174),(1114,1117021357562339383),(1115,13892837530),(1116,4685796227187585439156907138277398),(1117,1053944579131490446),(1118,113811198918815),(1119,136349642858551),(1122,113810192195734),(1124,129207314800782),(1125,792356587177355422850800287776),(1126,113811266068625),(1127,1058448728581857422),(1128,3481963),(1129,842269349196808334),(1130,11585073225236054728730),(1131,127008023109647),(1132,1932092074401251350),(1134,131951059410991),(1136,522480784197009458),(1137,14430126247),(1138,8966144560948835467414),(1139,113813010899103),(1140,13893189799),(1142,118211594494102),(1144,118211594543254),(1145,136351858401432),(1147,1094477526070542490),(1148,1139539913039519898),(1150,1139513522008613021),(1152,8154384215269987958920),(1153,120410617782426),(1155,10551947467966604615705),(1157,34088887451680),(1159,127007485976746),(1160,7018293144695921571928420030791706),(1161,67962582269071984779177599206112215050),(1162,986391685037965471),(1163,3800425643785434152982),(1164,1040449725517127830),(1165,1139531115805499549),(1166,13892698187),(1167,1139539913509396685),(1168,788217356233130129),(1169,968387730009694353),(1170,1099011914909311159),(1171,26296202859679909463449626),(1173,1058448728514699406),(1174,15503843487),(1175,127005405601934),(1176,12322780866295170981919),(1177,6789122479188201341073),(1178,133606435258599),(1179,15571149026),(1180,87421510402081),(1181,1085492866602901679),(1182,596756014607177867081553363110),(1183,66194370617440249982484502),(1184,14497276114),(1185,3506223),(1186,109412078534798),(1187,9298276039463032807607),(1188,1526756559844163594),(1189,100616052662417),(1192,8929264587446643253417),(1193,127008761307311),(1195,94904624852840169098043423),(1196,15772278989),(1197,708177871660773688807451262990),(1198,1058466873409683661),(1199,3357586677029776121870),(1200,118208238706833),(1201,1425454),(1203,16979968046),(1204,1040455770481967273),(1205,101167351988383),(1206,15772377295),(1208,8043708259925788049435),(1209,1135035763588194379),(1210,86441110967250403264249873),(1211,127008023134231),(1212,34456821090474779031592970),(1213,4026990623),(1215,117270269065076169429549090),(1216,113811735707807),(1218,87971601694743),(1219,1116992773749678110),(1220,136355549462585),(1221,118211594076303),(1222,110025605509579661912916011),(1223,1139536064882999453),(1224,1441218405373280281),(1225,1080977170870165519),(1226,1085494518957662409),(1227,824258249557745814),(1228,127008761372855),(1230,12618036865563303231567),(1231,1139544311555875029),(1232,972895730301067417),(1233,1044962121573015718),(1234,1139544311555596466),(1235,1099011915513651410),(1236,100615985537169),(1237,1085496717980950733),(1238,7564079388915934544008),(1239,127008023134391),(1240,13318999609771288756258),(1241,127008761258150),(1242,127008761258167),(1243,9335106446426121814170),(1244,86871888822305),(1245,644071375254183978),(1246,127008090284182),(1247,1089973926376063130),(1248,1080990368231252039),(1249,8966176069101918019757),(1250,788216805939486750),(1251,120960977158219),(1252,127005338452110),(1253,680077632351952946),(1254,481918149437284378),(1256,131951999811617),(1257,1089973376687325334),(1258,1089998115900416159),(1259,1121521666105204940),(1260,8670987640872774353070),(1261,127008090284215),(1262,1094477526070567053),(1263,136349106503713),(1264,65894057930196370969837600),(1265,10671570977),(1266,130306826453197),(1267,1094478076094898330),(1268,1121529911972421813),(1269,133603213639863),(1270,13097638680886774136866),(1271,1040451924875927757),(1272,1058470170803519662),(1273,972886933268275348),(1274,8412701696994047139994),(1275,3800385095994014294027),(1276,76473708738656327737770163),(1277,1612345298024603689),(1278,13208413748962376736809),(1279,9298276039463032750258),(1280,13893181582),(1281,113810125045910),(1282,13893156879),(1283,1085463728604979342),(1284,127006881923177),(1285,15503843473),(1286,136354006221005),(1288,127008761307319),(1289,127558852665510),(1291,133055538471123),(1292,14430101649),(1295,12618090910408166268950),(1296,1089973376687399062),(1297,824246703410585742),(1298,1117024664621359281),(1300,1094503917571203273),(1301,8634112156672665083962),(1302,8375664079363223412878),(1303,118208171557006),(1304,91277847448039477437923375),(1305,16174727222),(1306,1490998),(1307,15089733922307694649371),(1308,14315123789751940145186),(1309,1441184319908610073),(1310,14905419600110645796898),(1311,1139531114798727325),(1312,1837534625711849512),(1313,8966176092744169758924),(1314,132506654728337),(1315,1058449279075868826),(1317,1932087675817869326),(1318,113812742463647),(1319,14905446625006609326090),(1320,96768768680081),(1321,3506207),(1324,1040428282691272873),(1325,96218677100583),(1326,16979836958),(1327,118211393175697),(1329,131951999713313),(1330,118761685827751),(1333,1094498968359354550),(1335,1094498968963571893),(1337,8966135553749580988598),(1338,1040432681274695830),(1339,118211392954527),(1340,65289853522512868277403784),(1342,1040450824424702118),(1343,1040455773166624934),(1345,1666447868322136114),(1348,11437499272096421175334),(1349,74962256293718162583183510),(1350,128107534688406),(1351,16174923854),(1352,1089973376687194255),(1353,15503999119),(1354,127005942538399),(1358,1753174),(1361,927828394320977935),(1362,11437373169657520111647),(1363,10671562897),(1364,7600896314770914394139),(1365,1080966175754780699),(1368,75264598406562216347639958),(1369,96218006151318),(1370,96218006151321),(1372,11812593834),(1374,113262181089338),(1376,118209245339802),(1377,100617260753046),(1378,968376735967207581),(1379,12765628834750780792858),(1382,1094503917638443174),(1383,102816753819818),(1385,118209782366383),(1386,127008760971335),(1387,121510666354899),(1388,837765749569536142),(1389,16107814929),(1390,1139539913509134509),(1392,1117024664621359272),(1393,13355929156955920621615),(1394,1491007),(1395,138548934844507),(1398,1121523315976298665),(1399,1121524412602171542),(1400,1837532977048485940),(1402,9150548930945954291766),(1403,136349643120727),(1404,136353804386393),(1406,963883580156223566),(1408,113260302041118),(1409,963857189796782110),(1411,128104850071694),(1412,1053962173465305230),(1413,10604380193),(1414,9150562451642387767445),(1415,14430126223),(1417,13208386729564038815782),(1419,16912613455),(1420,16913121424),(1422,96768767614991),(1424,1135033563759697991),(1426,9150666051479267508390),(1428,8707921672960638042284),(1430,13892968599),(1432,13355924648408021327914),(1435,76171477315281164759933111),(1436,124806650757288),(1437,8412557571359201657000),(1441,13892968618),(1443,1085463728873414798),(1447,8412557571909225906343),(1448,113811198918822),(1449,127558852731046),(1451,1040432681274720431),(1452,93700606493217119598428207),(1453,74962256293718160435437736),(1454,11437499272096421175318),(1455,8375664084311025746090),(1458,11585037196439035723823),(1459,1139544311555645621),(1462,8412557571909225906326),(1463,1294399),(1466,1099011913835569335),(1467,1085463728873529489),(1470,3383358),(1472,102815075917981),(1475,1040432131183337631),(1476,127005942538393),(1477,1040455771086053551),(1478,1040432681274704047),(1480,9150666051479267631279),(1482,129207314800655),(1484,788217906391629969),(1485,1914089222441812010),(1486,1053956124741918895),(1488,113811735838895),(1490,14351864159359312584731),(1492,792729752825061391),(1493,10884029392041627942946),(1494,8670987648569691291822),(1495,108816532174561988472799270),(1497,117570471175457090184601610),(1499,122406174417886809864421391),(1500,968370137823649937),(1501,129206173704365),(1502,1135035756676178019),(1503,8892109854235006476430),(1505,1139544311555612853),(1506,123323642009937538569273382),(1507,2028404384168196360188290884845583),(1508,1116992773615460380),(1509,113811266068646),(1510,96768164479022),(1511,3288653839),(1512,11806461176816637050897),(1515,842269349196734606),(1516,9150666051479267893455),(1526,9335147005211651268781),(1527,2069053383902744706180982057000994),(1530,10470162465),(1531,128658095661223),(1532,1693419987324821559),(1533,13208332681419566997542),(1534,1117005969499996217),(1535,111829881506892948957519927),(1537,856725236208822013031818412063),(1538,1026919682966642856),(1539,108203104088588605979025455),(1540,1080992565912002603),(1541,86447494243346119557120014),(1542,11584825526706189361181),(1543,16107372577),(1544,10604445729),(1545,131953476337832),(1550,1035911484024758359),(1551,1135026965347295259),(1552,1135035761440448555),(1553,1117012562409136157),(1554,120407261962397),(1555,131954684067982),(1556,968374535937319057),(1557,133605361377423),(1558,73450656103665879947215002),(1559,6494033124652764766344),(1560,16107552831),(1561,10604478497),(1562,113260301500449),(1563,1139531116342124698),(1564,126454441230369),(1565,92487031332919954129707026),(1566,203417369329699),(1568,10201727009),(1569,109412029908202684592807978),(1571,74962293209726506155507880),(1573,16644972664),(1578,128652524994593),(1579,16107421729),(1580,119857371365409),(1581,128653464518689),(1582,1094501717473976503),(1583,1040450275608232111),(1584,128653061865505),(1585,16912728097),(1586,96217939026073),(1588,93696215596104448922165270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd922e9c99f06c9 0x10241b245e38fee 0x181e29289d48813 0xd9230cc9eb06c9) (w 0x29cc1b2461f903e 0x192e53783648c63 0xd92330c52513a5 0x149454845518aa2)) (q (w 0x1a2652183648d07 0xa12349cab106c9 0x21441b242858a4a 0x15362a683648d2f) (w 0xd9234fcb3706c9 0x24d41b246a393fe 0xe661cc83648d53 0xd92356c92506c9))) (q (q (w 0x26941b246b1906a 0x1ae65ba83648d6f 0xd9235dc9e906c9 0x270c1b246bd94d6) (w 0x120e24183648d7f 0xd92361c8e506c9 0x15ac1b246c596ce 0x1b1e5e183648ad7)) (q (w 0xd92348c69106c9 0x269c1b245118a22 0x1b2e29287448d93 0x9422bac5250ae9) (w 0x251c1b242518a4a 0x1b4e29289508d9b 0xd92002c00506c9 0x20841b246d998ba)))) (q (q (q (w 0x1bee61683648dd7 0xd92382cbed06c9 0x133c1b2470d8fb2 0x1c862928884899f) (w 0xf9a394c8f706c9 0x149413343e78a4a 0x1cde566836484cf 0x145a39dc9e706c9)) (q (w 0x16f41b245178a4a 0x12f625e83648b7b 0x26fa393c72706c9 0x149450b47458a4a) (w 0x3ce07983648ed3 0xd921d2c3a506c9 0xd7c1b2454f8a9e 0xb3e29282ce86bf))) (q (q (w 0xd923a5c74b06c9 0x5c41b2476b93ba 0x1dbe514836482e3 0x28820e9c52503a5) (w 0x14941b547718a4a 0xbee29282fa86d7 0xd9221ec43d06c9 0x52c1b243338666)) (q (w 0x149661583648297 0xd9227ac4f506c9 0x155c1b2433b8676 0x155e41d876286cb) (w 0x43207ac14301e9 0x10943ce841f078a 0x2d43db811b0822 0x16142c680a1022e))))) (q (q (q (q (w 0x9140278589158a 0x12f23c4cac101a6 0x12ac0db82d70d8a 0x14f225ec8cf1572) (w 0xb642bdc2f30af6 0x46c17f84108f23 0x45c2128245146a 0x54532804f0142)) (q (w 0x58c0f085828f3f 0xb4c12485fb097e 0x161425e81fb0f22 0x238c3b4879f08c2) (w 0x60400a817314ca 0x13c56080d3158a 0x16a461141738f12 0x2b1c3c141e183be))) (q (q (w 0x188c3d0889b0f92 0x7ee05a847d0b52 0x7ea169c5211449 0x20a410582ff03c2) (w 0x28d43c48173040e 0x46c56080d3158a 0x91402780a1022e 0x7861df83d482e7)) (q (w 0x1a020fdc3e3070d 0x96c43742458542 0x12f65dc873487ab 0x12fe23f84a31735) (w 0x23823c4c42b0f41 0x169c11a8b6504be 0x19c42a5423588a2 0x1e7e11d84168f23)))) (q (q (q (w 0x7823d3c23b1001 0x209a0f0c47d0c46 0x18d450f47ab86a2 0x1ec6012882e8c6b) (w 0x15c42c880c5020e 0x18d4045841106b2 0x1ece23e86230b4a 0x14fa134c2690575)) (q (w 0xe0437547b7845e 0x1f0625484268f77 0x152a102c2050591 0x167c338865904ea) (w 0x9d614c829d0b8a 0x152e15087ef0ac5 0x30ba2b1c16d04f9 0xd8c53e42238446))) (q (q (w 0x19c609c80ca86c7 0x2fd2374c1350dd1 0x44c06687cd954e 0x150c3db41138236) (w 0xf241fa85788f6f 0xd8419e84c28793 0x135e1e784d68987 0x9f23e9cb0702c5)) (q (w 0x202418781a314b6 0x218422985a111aa 0x93a3eac23b08f6 0x3de16d80f704ca) (w 0x1042183c3070ea5 0x18d43d147d9885a 0x6f425747ef810e 0x200e41484ae8fef)))))) (q (q (q (q (q (w 0x27222e3c2e70b8d 0xabc3334813809e 0x1f603d807c903f 0x105a3ecc5850fb1) (w 0xf3c243482186e2 0x20960de8812890f 0x162c41284af03cd 0xc5a413c9670b12)) (q (w 0x236423e48298542 0x243c3fb89529057 0x96c04981128fef 0x24bc10587ff0b96) (w 0x1a2a089cae505c6 0x2b541ba483595aa 0x2bd420b822f122a 0x114c315825b106a))) (q (q (w 0x12bc5728093153a 0xdcc3d04375904a 0x232c2d482590f0a 0x2d4069811b1222) (w 0x11ec4408119022e 0xdd212cc4510c0a 0x2b9454e825900f6 0x604103820b104a)) (q (w 0x209c02787f70226 0x19c406987d88227 0x4c49087fd0232 0x81c26f84d3045a) (w 0x6042578aed15ca 0x13c4138113104a 0x5fc401836a845b 0x209c39f804f045a)))) (q (q (q (w 0x96603d8938845b 0x5840af815b10ed 0x2943b8415b8b16 0x586052857482bf) (w 0xfe20adc15b0f5d 0xbe1d4802f140a 0xcba1b5c7930fad 0xfa40024375835a)) (q (w 0xfa61b58566800b 0x134e0ad89d71281 0x1619884750009 0xc1c36b87ef0ea5) (w 0xcde0ad83368663 0x11ba23ac15b0ff5 0x56c334446f82b6 0x58e0ad816289bf))) (q (q (w 0x11c2334c15b13ad 0x56c30f447182b6 0x1dc60ad898e8c3f 0x1a223d7c15b10e5) (w 0x56c59d468982b6 0x1fbe0ad8b4e8fb3 0x1b0a3fbc15b16d9 0x56c4fa46c382b6)) (q (w 0x1bee0ad86fa8ff7 0x21a2386c15b0e19 0x56c602480382b6 0x209e0ad893c904b) (w 0xed241ac15b1275 0x56c19d43b582b6 0xd960ad83648677 0x1f4a27ac15b09e9))))) (q (q (q (q (w 0x21c222415b82b6 0x1bc4a483da888b 0xcfc48b882b07d6 0x1be1fc849f0042) (w 0x57415987ef0385 0x70e13c886e82bb 0x1dca1edc5251105 0x26ac19d43eb8b16)) (q (w 0xfac3b6433b8952 0x2b744b4816287d7 0x12a43e081bd0d8a 0x1dce1f189ae8edb) (w 0x81a3e0c0d30e4d 0x2d7c34f47d3843e 0x21462548b908fdf 0x3032432c13f1731))) (q (q (w 0x137c22d486985d2 0x206407444df8702 0x206630285bf0636 0x21ce0ae875d02c5) (w 0x221601f80c5020d 0x1bea3e9c1750fa5 0x2246583815b05e2 0x160a09bc1370df5)) (q (w 0x58a200c40108f2 0x4a448544798562 0xad40cc819d00b2 0x3cc30c8163052e) (w 0x39407582f105ea 0x3345b786b105c6 0x3960c2876280b3 0x159c2b285470ca9)))) (q (q (q (w 0x1fec1c0833681d7 0x26bc0c1836307ba 0x34c517419d93b6 0x2256022811886c7) (w 0x98c0b148a58142 0x23060de892b11a6 0x30a2461c0a11405 0xe8c19448c7827e)) (q (w 0x2a9401089788747 0x17c430685e10506 0x6fa465c3eb0b7e 0x20843a748d3875a) (w 0x4ec2d448218602 0x23663e7874f0d5e 0xfac23284630ce5 0xd443088a9c8ce7))) (q (q (w 0x83c33248db8672 0x9542cf48df83a2 0x105c48582ab041a 0x4e414f85810866) (w 0x9143a948e187d6 0x178c26a83070fae 0x15bc30f858b0e7e 0x10942f183cd0306)) (q (w 0x26f41ab88410ede 0x119c3ce42458952 0x14e421143078822 0x15be4de83570992) (w 0x187e18089891215 0x1061f580410b21 0x68c16082d90ec5 0x28e402081f90edf))))))) (q (q (q (q (q (q (w 0x16a4117806904aa 0x1f3c4c4828104fa 0x1eb438f874f089e 0x168c22985a10f02) (w 0x10630f82e308fe 0x1dbe11782e30edd 0x21e43ce88370215 0x4fc08b410b8aae)) (q (w 0x164401280210216 0x1efc026876f065e 0x1a423d888107f6 0x113c4c4828100f6) (w 0x168439c82551472 0x16a43d6861f08a6 0x1c7c3e7874f03d2 0x9c083402587d6))) (q (q (w 0x1c2c5d98bb703f2 0x95451c8a3d004a 0x169439c828100d2 0x187c2d485a10b46) (w 0x113c229847f08fa 0x1d3c38f87ad03d2 0x961f589890f9e 0x1d3c2f087ab1539)) (q (w 0x165a085c47d0b4a 0xa0413e8bb304aa 0x83c08581ef007a 0x16a42d0820d11ba) (w 0x1c7c3d684530c3e 0x944c487cf0e9e 0x12a45fb410b87d6 0x1ce604c814b0b86)))) (q (q (q (w 0x114443781ef1195 0x1dbe047830107f2 0x10a401080c10c29 0x18d41fc849f1056) (w 0x30c230ac3eb079e 0x1d02072c2fd01ca 0x2dbc17e82ff07fa 0xbfc3a080e5108e)) (q (w 0xbf61c483df05fa 0x39217fc24b1585 0xbf4180873f0b16 0x155436440e595ca) (w 0x150c29e42fd86ca 0x2fec38d4301845e 0x1e321b2c14d02a6 0x2ecc2b84389983a))) (q (q (w 0x10442d283bf110a 0xf7e07283eb08fa 0x39413f886d01cd 0x394096822687fb) (w 0x58c3ec8712844f 0x1b2654689a28aab 0x91400883570799 0x1b44092844a848b)) (q (w 0x39a225c7810e16 0x2f5c44880b5024a 0x1bb4268844b12c6 0xd5c09189070d5e) (w 0x1c2c36886d90e9e 0xee427380e50f02 0x2c04d80a10022 0x3941ab879d00f6))))) (q (q (q (q (w 0x20dc0d188a88023 0xdcc3e883d909ee 0x132425080e50f3a 0x26f412287c70ade) (w 0xd5c0088423078a 0x1abc095810a8247 0x2374202412b81ca 0x1c2c09584430da2)) (q (w 0xcc029805112c6 0x48c3c088831432 0x1b643a78011137a 0x1fcc2218bd88023) (w 0x60c05285728247 0x155c485412b86ae 0x7b42ad440581ca 0x11f424d86330b4a))) (q (q (w 0x155c37687630e16 0x1a2a225c0e513a2 0xfe421680e5075a 0x4b43c786d1010a) (w 0xec445d408581ca 0x17721d6c80d02fe 0x11fc2d188b3178e 0x11ea1d8c0e507d6)) (q (w 0x39421d447b81ca 0x126e25187c68877 0x139e38580850f01 0x10422adc0e516f9) (w 0x394408441181ca 0x20dc09881048adf 0x1adc15e4131885a 0x5ac222454d8a9a)))) (q (q (q (w 0x394226457381ca 0x1ade2128610889b 0xfac072812712c5 0x1f7411d83fc8e27) (w 0x2634598473f8ec6 0x95c339478d86e6 0x19ec3208565020a 0x249c2dc85b506b2)) (q (w 0x4b412bc60d10d6 0x1f3c3a787ad1312 0x3940fb46738b82 0x7d607281f483ef) (w 0xc6a0fcc0e503f1 0x39418c431b81ca 0x39e07280e68633 0x41a074c0e501d1))) (q (q (w 0x394084410781ca 0x9fe072827e8213 0xc5a140c0e50501 0x39413e431781ca) (w 0xa0e072828284fb 0x22b21fcc0e507f1 0x39420947ab87d6 0x105e07284168827)) (q (w 0x1142223c0e5088d 0x394229445181ca 0x11f6072847c88a7 0xf6223fc0e508fd) (w 0xfac00043d981ca 0x166e1f5859a8003 0x244a2cec3eb0b39 0x11b2408c0e507d6)))))) (q (q (q (q (q (w 0xfac305446d87d6 0x1e2e1f5878a8c17 0x1642307c3eb0c1d 0xfac2ca459187d6) (w 0x127e072849e8b2b 0x1a3a420c0e512e9 0xfac51b468f81ca 0x191e1f58646908f)) (q (w 0x15a2435c0e51171 0x3942bc456981ca 0x15f6072857c8af3 0x8e07283eb0045) (w 0x172a436c0e51321 0xfac5db45cb81ca 0x22a61f58bb29123 0x2e92304c3eb0c11))) (q (q (w 0x3942ec48ad87d6 0x177607285dc8bb3 0x180a235c3eb08d5 0xfac121460381ca) (w 0xfac07280b68487 0x3261f580c8816f 0x3c2340c0e50d01 0x39408640f181ca)) (q (w 0x22e60728c68821b 0x200a181c3eb0605 0x394437480381ca 0xc561f5831490df) (w 0x219e07283eb10cd 0x19607283eb00c9 0x2a2465c0e517a1 0x39448b40a981ca)))) (q (q (q (w 0xfac072883291cb 0x22ae07288aa9067 0x13da28ac3eb0a29 0x39445144f781ca) (w 0x8ae1f5822a9147 0x1a2a475c0e5127d 0x3944ad468b81ca 0xfac072879691df)) (q (w 0x23d607289e08f2f 0x18da36fc0e50dbd 0x394485463781ca 0x3861f580e091ef) (w 0x257a11cc0e50471 0x3940a248fb81ca 0xaae07282aa828b 0x49e07283eb024d))) (q (q (w 0x21f21fdc0e507f5 0x394219487d81ca 0x3940f9443387d6 0xe8607283a083e7) (w 0x157a2a0c0e50a81 0x39411b455f81ca 0x394295423787d6 0x15c61f585708a57)) (q (w 0x272a161c0e50585 0x3941d748ff81ca 0xf5607283d4875f 0x20a22a5c0e50a95) (w 0x394415482981ca 0x1e7e072879e9057 0x1f5231ac0e50c69 0x3940f047d581ca))))) (q (q (q (q (w 0x12fe07284be83c3 0x8d2459c0e51165 0x3943ff423581ca 0x158e07285628fff) (w 0x1ece1f580e50f65 0x11121e4c0e50791 0x394037444581ca 0x3940e1406f87d6)) (q (w 0xfae07288188387 0x97240cc0e51109 0x3943f5425d81ca 0x221607288e08fd7) (w 0x102183c0e5060d 0x394012404181ca 0x42e072810a804b 0xa02072c0e50c29))) (q (q (w 0x258c22784510be2 0x16439446158e9e 0x238603d849480b3 0x194253802101cd) (w 0x192430285bf0b62 0x1d3c3688105117e 0x29404d846109a6 0x1b0c22d890300f6)) (q (w 0x10941f1871f0f5a 0x412032c12d0732 0x16b432080a701be 0x1f7c08e85b90b6a) (w 0x29e096829f0106 0x37e12580a50529 0x86410e864b1825 0x264c3f884ab12c6)))) (q (q (q (w 0x1abc401839f0702 0x1f441e084730f5e 0x108c3c0833906ae 0xcac04d847511e2) (w 0x34437680a70da2 0x3fc0968065016a 0x1d3c1cc84250a4a 0x1961f188e301be)) (q (w 0x149403283630e15 0x258c105820680cb 0x1f3c02085a9014f 0x4b41ff870a81bf) (w 0x258a08ec88d181e 0x85406f42199326 0x1fe41d280150e9e 0x19421083530022))) (q (q (w 0xeac08340df823a 0x20642c880c10742 0x16942b887fd0e16 0x104439a83bf0dda) (w 0x1c7c3d6830708fa 0x1943ce80df084a 0x258a06fc781023a 0x4401283079136)) (q (w 0x85406f83a90b7a 0xe34008c065023a 0x11343db8416804b 0xd8e3f688f681bf) (w 0x105c117811d01ce 0x5cc385801100f6 0x421cfc47d0b4a 0xa7c36843ab8136)))))))) (q (q (q (q (q (q (q (w 0xe7e3a7839f0756 0x125436880970e15 0x1c7c3d6811d110a 0x4403d80650f3a) (w 0x1e041cf89630e9e 0x4941fc4065804a 0x258c368870b1326 0x1940c2809d0146)) (q (w 0x46008807b004a 0x8aa012c0ff0175 0x5cc08940658242 0x27616281f4812f) (w 0x177c08380bb8632 0x250c22885a50c0a 0x4761e2882a8227 0x1952090c62d08f9))) (q (q (w 0x21bc1df825f039a 0x4b4226868112f6 0x1d4c150872503eb 0xb161f1845a8457) (w 0x258a1cfc0191359 0x194c23f43ab9176 0x2d429543ff9626 0x1d9c2de88e10e4e)) (q (w 0x134e1818450894f 0x1cec06886d90e71 0x21dc0dd81d70956 0xae415882b50d46) (w 0x30cc36b80590c32 0x49612580ff024a 0x6f40ebc4a712c5 0x16f22d6c767159e)))) (q (q (q (w 0xcc46789630086 0x17f42da85b1820e 0x1afc17181dd062e 0x65414b85ad10ee) (w 0x1d9c39380b50b86 0x16e617188f68b5b 0x15f2324c2970d7e 0x21dc15886d70872)) (q (w 0x1f0406685850c92 0x170c0ca85ad0e22 0xd7a2bec7670e4e 0x16b614b835f8b72) (w 0x23cc04a8bf70b85 0x12ac1258b870b5a 0x6dc27745ad8d3e 0x1a7c255824b03ae))) (q (q (w 0x13be3b385ad0e22 0x21c403d83eb08a1 0xd7c255824b02fe 0xa5c2d6871109de) (w 0x1caa1afc7670d3e 0xb641cb87ef03ba 0x92c2538963037a 0x15f21cbc35f0ece)) (q (w 0xd7c1cb8711013e 0x84401d860086bf 0x1c0b2805d0d6a 0x1e1446785c312c6) (w 0x1e03b80f3013e 0x16d400385b10e21 0x77405a83170bfa 0x6ec35f872905c6))))) (q (q (q (q (w 0xafc0eb40078ed6 0x97403d82fe8077 0xb6439482e3016a 0xacc15b8877036e) (w 0xafc30c829706be 0x108201dc03b0496 0xe94356814b0ada 0x21dc00385c317ee)) (q (w 0xafc1af82b70566 0x1c4404f87c1052e 0x1c9a003c6190076 0x1c0928711013e) (w 0x33409a86f08077 0x1c09287110076 0x1594293827e800f 0x11c503403b8542))) (q (q (w 0xa4c0cc816280bb 0x4841944125840e 0x75e555844a826b 0x1c2c03f8c650da1) (w 0xb942cb88a90b22 0x1c7c3d687630aae 0xb2401382ca84bb 0x161c13b849e8567)) (q (w 0x194c337827484ef 0x114c43784a305ce 0x1f1c2d485cb08fe 0x1cfa15bc71f0f5a) (w 0xc8a17fc29f0106 0x1f743b1823b124e 0x6c4455886686bf 0x202447d85fd0be2)))) (q (q (q (w 0xadc1cbc4b908a2 0x1f1c38f87ad0f7e 0x1e041cb88328897 0x1c7c3d6844b0246) (w 0x23da091c4af0f8e 0x1b443ce812305ce 0x1f744938a9d05fe 0x1af2091c7630476)) (q (w 0x4b437c42ff8952 0x2d7418782c8872f 0x114c22885a10b4e 0x17c4228444b8476) (w 0x8de11b84be894f 0x12fa277c22f07a1 0xef428a45098a12 0xcfc525847c8a4f))) (q (q (w 0x1b444e0845e8aaf 0x15f642e874e8adb 0x20a225ac4b514e9 0x15c22d6c8d510aa) (w 0x169440c83bf1152 0x3822d8c7250f72 0x10444bd85cb0b66 0xd8c08340e194a6)) (q (w 0x16940e18bcf04f2 0x95418b41c388fa 0x1e7211fc23f054e 0x16442b842a7913a) (w 0x2462ca809086c7 0x22a41ef84310f15 0x16ce23e85a51032 0xb941738187042d)))))) (q (q (q (q (q (w 0x180641485a9109e 0x192604d801904d5 0x98613682610a7d 0x182217bc2f712c5) (w 0xb2c31981a50356 0x184a165c4510b4e 0x26c49946138b2a 0x1e453c841e8c97)) (q (w 0x1a7e1a5833680f3 0x120a351c4710f75 0x279423a46ad88ea 0x1ad235ec48307c6) (w 0x162c39a46d98276 0x1b6602880450db2 0x1be621087690845 0x28408d86d9022d))) (q (q (w 0x2c2c1cf84748db3 0x1b6408d86eb1822 0x30421cfc5250732 0xe641cf84710882) (w 0x11c21cfc6d91866 0x1b646088c330656 0x1ef425689d88883 0x2c3c33084d108aa)) (q (w 0x258c007800d0066 0xe7c22885df0136 0x16c105804701a2 0x30cc23a802d00c6) (w 0x2c2c60880190236 0x147c512439f8db2 0x2c3c22a83a7073e 0x16c03184430882)))) (q (q (q (w 0x46c6198475005a 0x1b645858c110032 0x58c1128c56873f 0x3d407c807303ba) (w 0x11d40168063073e 0x6461984410236 0x3d636c8c111616 0x3e40cc81dd02c5)) (q (w 0xd341b640f980c6 0xb4015833702c6 0xd363fc805a8057 0x2bc05980750056) (w 0x26c00c80f50c92 0x46c6088c331616 0x641a640f58db2 0x304436c8b0b0236))) (q (q (w 0x1d4015434d8db2 0x6432480b3015e 0xd341e3809b1616 0x1e2015c6d90236) (w 0x26e4056809b0032 0xae36c811b0056 0x82c01985f51871 0x1b64585804712c6)) (q (w 0x192c13480fc80eb 0x8940b180730292 0x18c221809b0446 0x11d4016811b0032) (w 0x1b640158b0b1866 0xa4c06d80f880e7 0x134403a80e301e6 0x34221809b05a6))))) (q (q (q (q (w 0x216c07a86cb001e 0x124587800500e6 0x6402d804700c6 0x30cc23a802d0236) (w 0x304436c802b1616 0x66441240058db2 0xcda006c2070412 0x2ddc4b1402b91da)) (q (w 0x18ec187879e8093 0x18e110896280b7 0xf92039c13f12c1 0x76002811b003a) (w 0x316c6308aa718a9 0x19741de85b280eb 0x2b605a88ea80f3 0x13da057c0c1093d))) (q (q (w 0x258a060c0270052 0x6dc4b140db8436 0x3e60c4896281eb 0x258a07ec33f0711) (w 0x1b9c4b141899256 0x6de11784928333 0x258a10dc80b143d 0x3c44b141e783ce)) (q (w 0xfe431688d281e3 0x23044b1422388fa 0x4dc17a86fa84d3 0x18ac01d8328826f) (w 0x258a01dc67b0b42 0x1ecc40b42d38eda 0xe4c1d142f594a6 0x104431683590042)))) (q (q (q (w 0x11f4345849f07f2 0xca631a87190f2a 0x258a1a6c3e10a9d 0x594140436d9146) (w 0x135c2e485708713 0x1044316848d06b2 0x1a3c380439f88fa 0xe8e37f87070dfa)) (q (w 0x155a1bbc3770b21 0xc8401f81070052 0x18ac1c983bf133a 0x114422984110b7e) (w 0xe9e2cd85d08643 0x180c417837b020d 0xdee23e86230b4a 0x15da0c5c30d0315))) (q (q (w 0x173c2ca803f0186 0x2d7414182a302da 0x5b622885f10476 0xc621e3c6d316b5) (w 0x203c54443e58b8e 0xc82220c4d50ace 0xd942e087bf0f5a 0xbd2249c4530ca2)) (q (w 0x167226bc42b0e4a 0x39430185150116 0x22c1bb439f873e 0x1c8c1e7840f0ae2) (w 0x1e243f3870f0f92 0x2a74214842b0eae 0x1c7c17a879c86ef 0x258c46e8302881f))))))) (q (q (q (q (q (q (w 0x175c3b3442988a2 0x7e228fc7a30ea6 0x23ea2a7c14f029a 0x1d043a3839f0f62) (w 0x19b461e847d0c46 0x3922b3c3cf08f6 0x74c61e8567011e 0x2a741e7847b0cda)) (q (w 0x159e306891081cb 0x29d218cc20b0631 0xa8412b4577801a 0x21bc45a874c84af) (w 0x23c24f45c789ee 0x175e0478a348b93 0x1c8c3e1806f0f05 0x180e5d5856280df))) (q (q (w 0x1926252859d0c9d 0x15da2b0c5610f69 0x1ec019817f096a 0x11f42d2849f020e) (w 0x15de2c58766896b 0x1e8a325c4b5018e 0x192e325868b8b16 0x1d943a083bf0b65)) (q (w 0xf7a369c3bd0eb6 0x125e3da8751092e 0x197c258878d0f51 0x1b9e11d86008db3) (w 0x127c29485b10ea5 0x307c23e85a5020e 0x3fc2d788810b16 0xf0430045b18c96)))) (q (q (q (w 0x1bf62c58c628c97 0x1514172854b02dd 0x183c51c85cf09b6 0x16742c885950cb2) (w 0x166c326454b841e 0x7622cac1f9058e 0xe842c845cf8952 0x1d243a6878b06e6)) (q (w 0x1bfe23e85a51032 0x1bfc03c88a90db1 0x14a424b8463077e 0x127c40c8403077a) (w 0x125e23e85a5020e 0x16c44b180431815 0x3fc2c5847d0b4a 0x14a634580ff0dfa))) (q (q (w 0xbd22d8c2ad10dd 0x20ba36cca9d0eae 0xcc4418a9d123a 0x3fc2d788fb1102) (w 0x6c443346fd818e 0x202454482e7030e 0x2ff447d85ad0b52 0x25c43c1877f0e86)) (q (w 0x3fc3bc87170eaa 0x258a0d8c4510be2 0x25c437fc4b50a82 0x1d9a380c52901fe) (w 0x1bf62c587010dfa 0x1c063b388d711f5 0x162c37e878501ca 0x552072c5290982))))) (q (q (q (q (w 0x166c05488cb05ce 0x22442f340a98b22 0x90612a81558482 0x197412a806902a9) (w 0x162c294878482ab 0x1bf62548a1084ab 0x2732182c5b70609 0x1c9440083a10482)) (q (w 0xcc1db836f018e 0x1f2c2608273060a 0x1bf42bb8b9d12c6 0x906072858b04aa) (w 0x1d4a1a8c3511131 0x1f5c3dc836b04ae 0x162c3804257818e 0x95c2bb425584aa))) (q (q (w 0x162c0728255153a 0x22b451c40e58482 0x396072868a8483 0xecc21281650881) (w 0x3aa12ac7f314fe 0x3fc61a425786c2 0x11065058b0a8767 0x39429483b301fe)) (q (w 0x14a611088cc81cb 0x12d22dbc07b10e1 0x14ac4b1468b818e 0x1a2e3c080c70d16) (w 0x1c0629584b512c5 0x3943b1868b0f39 0x1ce645485968d17 0x1e603c843507bd)))) (q (q (q (w 0x1c7c3d689890e7e 0x1e0407287cf0e9e 0x1e74072868b0ec6 0x3943b143df81ca) (w 0x220c1cf8a9c886b 0xe7e4b18033007a 0x1a2e21287f30ead 0xe7a27fc4ff0bd9)) (q (w 0xea426088fb096a 0x39438f87ad018e 0x1e721cfc43507be 0x23ea1cfc39f01ca) (w 0x1d8c4c4835f0066 0xe7c1ef80e50e9e 0xd7e09680e50f3a 0x1d3c1cfc0790cb9))) (q (q (w 0x1c7c3b187810e02 0x1f743e7879d0f5a 0x55418243df81ca 0x2e744b18801139a) (w 0x1c7c3ee86fd0f8e 0x39413984c10ec6 0x3943ce83df06be 0x42c1a8896282ab)) (q (w 0xc143398a9c860b 0x5541ef835f01ca 0x3943ce8435018e 0x556250869081cb) (w 0x392182c20b0405 0x5fc33040e5825a 0x148434a884886a3 0xfac0198297040e)))))) (q (q (q (q (q (w 0x5fc1a8807b07f2 0x152c2ca420788a2 0x177c2a780c3017e 0x14ac106820f08a2) (w 0x1a9c1a8c3bf077a 0x44c10886a10d66 0x2af410389631546 0x130407f85af0cda)) (q (w 0x5fc02e420789da 0x1e143dc83508423 0x11442ef86050176 0xd7e021878486a3) (w 0x162c37f835186a2 0x15dc625821112c6 0x3fc10385af0cda 0x1d4a103c4ed0982))) (q (q (w 0x166c2ea42118b52 0x158a0d9c1b307bf 0xfae2e8864d1142 0x162c3c2858b162d) (w 0x16bc3368350886b 0x1fea1a8c0ff0a56 0x2ea416744df89be 0x11c426f80b50fd6)) (q (w 0x1ec54e86f10d92 0x2d7431c886902ca 0x17f42f485f3109e 0x137e150823b0636) (w 0x85c0c384a71511 0xa8402b82e705ca 0xfaa2cac7b90e4a 0xb240c381c70b36)))) (q (q (q (w 0x17f42f485f3109e 0x30c05f85951052 0xa8411d84ed0982 0x6ca1f5c7b90e4a) (w 0x218408382cf007e 0x2a242f785eb0b4a 0xb940448217030e 0xfac2d683fd05ce)) (q (w 0x13b439287b909be 0x8ec4b1822100ae 0x13b41a887530542 0x10d42bb858b0fae) (w 0x1e1426080e5040e 0x15e3b1803f8b16 0x10c4b184ff078d 0x44c4b141b38066))) (q (q (w 0x6cc0ce808505f6 0x2d4555847708ba 0xfc07280ff00ae 0xabc5c486d08367) (w 0x16d42fe831b052e 0x5fc330807b01ce 0xfc0d9852b12c6 0x28f42a385788367)) (q (w 0x193c17d834112c6 0x674423859b010a 0x2fc5558c37078a 0x13b426080b50186) (w 0x2163d6871f01fe 0x258c0bf83f30cc1 0x6cc10580850a56 0x1f3c02b803f01ca))))) (q (q (q (q (w 0x1c7c4194085807e 0x19b423d419d8f5a 0x211c32783410a62 0x2d45558c37078a) (w 0x6ce38f84ed01fe 0x2b841e08a510d5d 0x6041ab89bd09a2 0xff44b18a9d00f6)) (q (w 0x82c0d9852b124e 0x15f43a78989033a 0xfc04284c101ca 0x15e01f878100ae) (w 0xfe02b803f0b1d 0xcda02bc5770ec5 0x12a44d585bb136a 0x21405a8700810b))) (q (q (w 0x7d4456897e810b 0x19e42ef85610a9e 0x156c228820f041a 0x10ac021852b0226) (w 0xfc04280e4833b 0x127c4238526810b 0x1ed439181b38446 0x81c2158222840f)) (q (w 0xcec54e80850bae 0x21602b803f01ca 0x2a72103c5d30e19 0x247c3448207033a) (w 0x258c07284a90982 0xfc3e7858f10a2 0x89a103c08500ae 0x1d3c4c482ff078a)))) (q (q (q (w 0x12a43188a9d0856 0x21410387cf01ca 0x173c4b1403f807e 0xfc5478780810b) (w 0xfc4b680e4807f 0xee047803a807f 0xb0a103c52b0f01 0x2fc0b642218542)) (q (w 0xfe096803e82db 0x88e19b834f1125 0x104423789950ead 0x89e23084af0ece) (w 0x258c3c2804311dd 0x16941058297171a 0x3fc23e85cb11ee 0x1c02167c58b1112))) (q (q (w 0x38217dc0ff1556 0x1c5c3708aa9017a 0x1d8c07f82fb0ef2 0x1bba070c461059e) (w 0x10443968875082a 0x12e423e86410b4a 0x23543a942cf953a 0x23dc2d38bc90172)) (q (w 0xbee237888908a2 0x12bc11382cf132a 0x3840728461007e 0x1b840b686dc844f) (w 0x127c3218c3d0dde 0x107403d83c50916 0x19bc23e85a50842 0xd2c17d416d88a6))))))))) (q (q (q (q (q (q (q (q (w 0x1904082842502da 0x89c3b184b9059e 0x118407284c101c2 0x416396876481c3) (w 0x1e0c3e480431165 0x19042ef81050e5a 0x5944b1855b08a2 0x13844d98a9d10ae)) (q (w 0x6ca082c4af132a 0x1ed43918751011e 0x156c32087850e5a 0x26540828a9d0ece) (w 0x258a082c03f095e 0x1cb43e7416d901a 0x1f42113ca9d0367 0x38423b8471020a))) (q (q (w 0x386096846101ca 0x2d422d841b0cc1 0x12bc25a880d02fa 0x61c1d3816e820b) (w 0x30c05f88450a9e 0xd4438080431166 0x11442ef82730982 0x4144b142cf8f0a)) (q (w 0x3842c587d7059e 0x2e2a070c03f01ca 0xb3c1f48963052e 0x38449b84d50fae) (w 0x12bc2c5855b0cf2 0x21a2070c03f0aee 0x1d943a886ef0476 0x1c943dc86e6820b)))) (q (q (q (w 0xc9c31e42cf8ea6 0x152c31284b70962 0xef406180bf0002 0x10c459852b0a9e) (w 0x17f41df83c1059e 0x114c33785a10ab6 0x84420584510bbe 0x1e143e587d70ece)) (q (w 0x39422484c10b16 0xb3a17dc03f01c2 0x156c2fe819d0782 0x1f5c3b384530b42) (w 0xbec54e858b0f0a 0x22ca070c4c101c2 0x2fc3d687c70a96 0x44c2a783bd0186))) (q (q (w 0x13040218701077e 0x1d8c3c084510bbe 0x12bc1e389630f9e 0x158a167c0e1007e) (w 0x165c2e688ad0a56 0x2a2417382e5030e 0x26242be85a91052 0x1e0438f87ad0e9e)) (q (w 0x114c2d0855b0bfa 0x38416787cf0ec6 0x2842070c12d0982 0xbee01f82cf895e) (w 0x219c17381a90591 0x178431c80c3053a 0x169c40d8a9d0c1a 0x114411d85a50b42))))) (q (q (q (q (w 0xbec3a8847d08a6 0x1ed439187650f92 0x5ba17dc03f095e 0x172c44880230ba2) (w 0xa1c22c40238226 0x12d41d68339016a 0xa1e23e862d101a 0xaa40118bef0761)) (q (w 0x11b2011c1ad055a 0x1c9401142ad86c2 0xfc16780e085ff 0x7342a384ba864f) (w 0x16a4414844d0d02 0x1c5434587410f0e 0xa8412a433b8982 0xec5194255946a))) (q (q (w 0x95454e84530856 0x1814193833b095e 0x38401f82fb08a2 0x10ac01d874e84ab) (w 0x2a7419387cf08a6 0xfc257825517b2 0x1104070403b81c2 0x11d201dc03b01fe)) (q (w 0x312c3e740e193de 0xf8c052891884ab 0xba413b811e85f7 0x9de2ad85fd0172) (w 0xc9e01d877301c9 0x10d219dca4512c5 0x6743c2434f948a 0x13041a789630b16)))) (q (q (q (w 0x9541938a9d00ae 0x23ac29c85b6864f 0x12d423080b508b6 0x2a74215834f8822) (w 0x1e021a8cb910ee6 0x258c3b98a9d033a 0xec07284c106a2 0x4b4193805704aa)) (q (w 0xc9e32a8680833b 0x1e1439283bf084a 0x73403d82e50906 0xa8410882c312f6) (w 0xd46260858b146a 0x1e12110c08f0441 0x10ac0ce84c10456 0xd442c58255153a))) (q (q (w 0x95401d80e50aee 0x1b0c54e422b833a 0xe9e115876286a3 0xa841f189770585) (w 0x8843a743ad946a 0x3941d383ad153a 0x8ac0ce82550076 0x2b424f419d825a)) (q (w 0x258c17f87ca815b 0x9cc260829709ea 0xab2110c4510bbe 0x1134340811f07ea) (w 0x2b4045858b0442 0x17f433c83930ac2 0x10ac224855b0822 0xbec54e803f0aee)))))) (q (q (q (q (q (w 0xec12a819d01ca 0x11841a78286823f 0x12ec34042218822 0x177c011886f0457) (w 0x25ec17282e708a2 0x258c3e3871f0046 0x22c2b087630442 0x114405686790bbe)) (q (w 0xbec54e842b0ab6 0x9cc072803f0982 0x47c12a803b033a 0x37a011c19d0036) (w 0x1094150891900f6 0x37e3f98a3507c6 0x10ac056808f0ea5 0xec2c580df153a))) (q (q (w 0x8c0ce825501ca 0x2b2011c0230e9e 0x8c04780ad8856 0x9540ce83db153a) (w 0x67422080e50076 0x153c120402381fe 0x3a201dc1070176 0x2ee23e85a506be)) (q (w 0x37e3ac8c030ea9 0xf41ac8c3d06c5 0x18b447d848d079e 0x1044229866f08fa) (w 0x47e10585ca81cb 0x53c37186e5073d 0x23544048277017a 0x9cc01280df020a)))) (q (q (q (w 0x11442d3847d0c46 0x105c0e382ee804b 0x16a44148c4313fa 0x1e1c3af8a2b0da6) (w 0x1c543aa87650ec2 0x17f413987590eb6 0x196c22986510ab6 0x37401180ff0b5e)) (q (w 0x31c24b4025804a 0x1e8205ec47d0c46 0x2f438c87950c96 0x16842ad85fd04e6) (w 0x1dda06ec23b08a6 0x10c1ba40df8362 0x2f406e87990f36 0x9cc01280df04e6))) (q (q (w 0x8c07f85af0cb6 0x2f61018962804b 0x23ec4ab88090066 0x11442d3823b018e) (w 0x37e0ff896281bb 0x41638a875b0db1 0x103a0cec7dd040d 0x6c654e81d30856)) (q (w 0x1d3a0ffc4530cde 0x6744b181ff02be 0x2022101c58b0f9e 0x5943ee81071752) (w 0x1f3c2d4884f0416 0x9cc11d804112c6 0x11f42d2858b0406 0x80e01184530b42))))) (q (q (q (q (w 0x2a72103c08b06f5 0xcc10382218d0e 0x1e843f380c711f6 0x11f42d280ff0e46) (w 0x5840d842078752 0x165a0d8c4530cde 0x31e06388ad0f2a 0x202401981ef0179)) (q (w 0x5340c380c7020e 0x82c17282e702ca 0x8ec2d48829109e 0x17f410381b10e9e) (w 0x168423e85a50ab6 0x13b42c5820308a6 0x124c54e40bd81de 0x6c651d8090818f))) (q (q (w 0x14ac01d80c3017e 0x57c4b184951326 0x12e42fe80ff04e6 0x11442ef847d0b4a) (w 0x102c3d6871f0f02 0x2104061825c8407 0x2a2430082e702d2 0x15f44b188290586)) (q (w 0x80c020874f1312 0x1c7c3d687bf018e 0x169425c85fd0f02 0x8c22985a108fa) (w 0x31e077858b0f9e 0x258a05ec0bd12da 0x1f3c0ff815f033a 0x943a7415f8b16)))) (q (q (q (w 0x960af80bd0b16 0x1e72082c1050eb1 0xca4045810501ca 0x258c54e81d306ee) (w 0x188c2d28b9d02c2 0x3fc229866f08fa 0x96012858b017a 0x944c481230e9d)) (q (w 0x1992012c58b017a 0x8d40e588df0b62 0x115c22e83c5016a 0x13dc279836f0722) (w 0x75c60484a308ee 0x169c38f87bf0f8e 0x1f3c2d7865b08a2 0x3fc5ce89630ec6))) (q (q (w 0xcc11040e58046 0x18e40298220820b 0x26242be874f12c6 0x39422985a10216) (w 0x942c580bd018e 0x2c5a05ec767004b 0x6c2063c17d00ba 0x30c05f803b0aae)) (q (w 0x2ec295804306de 0x1c94063896313e2 0x11f42d284ad0f72 0x11443e282730bbe) (w 0x2fe3c2855b0bfa 0x85c2cb88ad1081 0xb94173818702d6 0x1c9411d8829109e))))))) (q (q (q (q (q (q (w 0x8443e287530f72 0x2f405f87850fae 0x11f42d2855b0bfa 0x8c01284530b42) (w 0x302c26b8104817b 0x169407f87a30f72 0x943eb896d08fa 0x2f601287d1017a)) (q (w 0x2fe5ce80c70f09 0x44c32f820d0a15 0x31e2958043115a 0xdbc06388230f09) (w 0x308457184f70722 0x128c39280bf12c6 0x16bc32d87c50f96 0x189c1eb40bf81fe))) (q (q (w 0x2241f7859f01ba 0x14b417282e702ca 0x82c20b86390a62 0xa844148a8913fa) (w 0x2fc3a982110476 0x18142f886510cde 0x1f2c22884a308a6 0x1f143eb87b90e4a)) (q (w 0x8c01280bd0ece 0x2fe5ce8962817b 0x9601280bd0fa1 0x2f60d481d109e5) (w 0x198a063c2af0da1 0x162c3ee40dd8c16 0xee43c140e5983e 0x44e2c587ce820b)))) (q (q (q (w 0xb14230874b0821 0x2e7438983c28247 0x3b43c2833d0706 0x1d4c1e28621133a) (w 0x23c22d845d1022 0x23ac23083930206 0x48c54e836b0e5a 0x16942ad8641016a)) (q (w 0x1ee43e2847d0c5a 0x954061858b0e4a 0x8c01280e500ae 0xf8c61b86ec8187) (w 0x258c41889888247 0x113414b82a90076 0x3b41ac846d07ea 0x1ec081845b078a))) (q (q (w 0x158447584610726 0x48c54e842b0e5a 0x19042fe80b90892 0x18b42d2855b0cf2) (w 0x95422885df08fa 0x9407280b500ae 0xee06187d10186 0x2e603d808f06a1)) (q (w 0x2b4c14982470019 0x2a2061c0a502fa 0x5f40064035806a 0xc14240400d9062) (w 0x2b4c14b822f10de 0xa52054c83102fa 0x360be800d048e 0x127c03d887b12c6))))) (q (q (q (q (w 0x11f42d281070066 0x39601d858b004a 0x1eb43ce80790e9d 0x39424f87810e3e) (w 0xec02b82550b16 0x13e4278858680f3 0x154c29f853b045e 0xd240768337078a)) (q (w 0x256441183b90672 0x2a74215872d08c2 0x18b42ad86410d0e 0x20b408340e588fa) (w 0x1f1a091c47d0b4a 0x48c348822f1002 0x3942558b9d12c6 0x11f42d281070066))) (q (q (w 0x15c12a858b00f2 0x39601d8023004a 0x1e20afc247132d 0x1d3a03cc03b0246) (w 0x1e4091ca9d0c1a 0x11f42d2803b0b16 0x1a1c2a0407981ca 0x127c03d80a912c6)) (q (w 0x52411288768153 0x50c00c8bbf00c2 0x51404580350d6a 0x19437880a9153a) (w 0xcc39287b901fe 0x156c2fe87a311f6 0x127c03d847d0b4a 0x95403c80570fa2)))) (q (q (q (w 0x7c19b40658076 0x50c02f8061005a 0xd436b86b5087a 0x20c1058a9d0de2) (w 0x84428f82770112 0x169403d80650ea6 0x11f424f80330bfa 0x1c943d188fb0ab6)) (q (w 0x9412a80790f72 0x30ea00fc0570076 0x224440089cd0bce 0x30c43d8962805b) (w 0x11f42d281070066 0x86201ac3e30266 0x41c03d8033001a 0x3fc2c5847d0b4a))) (q (q (w 0xb43e3405f893e 0x2e545ce89630e3e 0xd454e808b00be 0x11f424f85a5020e) (w 0xa42016c2730b16 0x200411780150d2e 0x23241dc84ab0f96 0x344b180430f0a)) (q (w 0x169403d81070066 0x15c016847d093e 0x7c01d80250046 0xac1c084aa801b) (w 0x10241f186310dd6 0x1bbc54e86d508ee 0x1d4413b808f0106 0x1004015402d80f6)))))) (q (q (q (q (q (w 0xb8c06a838109f2 0x20a4255846f0f5e 0x28d4318848311da 0xb42c5812307c6) (w 0x9400f80ff01de 0x169403d855b0bfa 0x8c006849f08fa 0x1a8c23a402d8076)) (q (w 0x18c424188ed0956 0x1bc454e86d707c6 0x1d4c13b808f0106 0x127c03d802d0ece) (w 0xec0128023001a 0x11c4b1400d803e 0x965d08962803f 0xb645c859904fd))) (q (q (w 0xd623a8347066d 0x1634006c12d0019 0x2d4a01dc00d042a 0x12bc4cc40478306) (w 0xf340098aee80af 0xc8202fc1830e6e 0x163410a40618a2a 0x24c423789c680cb)) (q (w 0x1a7a03cc3390696 0x22e20f842107ba 0x1a02017c8db005d 0x22a054c1651412) (w 0x2834344408b88ea 0x276080809c8187 0x35625984b10989 0x1922072c36f0bb1)))) (q (q (q (w 0x2c7414140ff82a6 0x40622985a107f2 0x182091c3ed0821 0x184c18e40619022) (w 0x1eaa0a1c08f0112 0x1684141823d0466 0x94c121414588a6 0x840b582830502)) (q (w 0x71c2cd8a4e8043 0x40c19785f5004e 0xe3401a41498112 0x39c01080e8806b) (w 0x1ab2010c5bf0be2 0x1ccc45d40e78a1a 0x12f431b40e980aa 0x27dc11c80fe82a7))) (q (q (w 0x239c5d640ff8bf2 0x239c4b141698706 0x6a61a08530833b 0x6c636b84870f45) (w 0x14f20e5c7f515f1 0x6f44b141d1849a 0x5f60be8962837b 0x258a029c05312c5)) (q (w 0x21244b141818302 0x13e027896283af 0x258a0ffc20112c5 0x8244b14201843e) (w 0x5fe0bf89628407 0x258a025c04b12c5 0x7f44b1405580aa 0x5d60ba896283fb))))) (q (q (q (q (w 0x258a103c21d12c5 0x28b44b14209910e 0x87653b89628433 0x26da10fca4d12c5) (w 0x29644b1422183d2 0x8d655a8962844b 0x258a11ccab912c5 0x1cc44b1424195b2)) (q (w 0x91e56989628487 0x258a126c87f12c5 0xfcc4b14253968e 0x976596896284ab) (w 0x2ca213bcb5f12c5 0x2d444b1427f83d2 0xa4637d8962850f 0x258a149cc5f12c5))) (q (q (w 0x2e644b142ad8d3a 0xb1652389628587 0x258a0c2c18512c5 0x6e44b142ef8a06) (w 0xbee39589628373 0x258a17fcb5712c5 0x18fc4b14305904e 0xc862ed8962863b)) (q (w 0x258a19ec9c512c5 0x29444b14341906a 0xd262808962868f 0xfea0b8c17112c5) (w 0x22f44b1434b83d2 0xd461da8962869f 0x258a1b1c42712c5 0x7644b142898512)))) (q (q (q (w 0xdd65e5896283b3 0x258a1bbc49912c5 0x1f544b1437b9686 0x56e0ad89628703) (w 0x258a1cfc88f12c5 0x5cc4b143a79026 0x25e04b896282e7 0x258a1d6c7d312c5)) (q (w 0x21944b14137826e 0xed60f486148763 0x258a0f4c1e90851 0x1744b14125824a) (w 0xf0e559896280bb 0x258a0a9c15312c5 0x3a44b141018202 0xf1e294896281d3))) (q (q (w 0x12a21ebc0051539 0x2a21edc4a117fe 0x3438540a98672 0x34388858b07bb) (w 0x5a6256816887d7 0x5940b580551799 0x1efc2f8820b109e 0xfb611d84510b52)) (q (w 0x45c00a813f184d 0xc6c1058255179a 0xfb43b143f38bfa 0x20bc3ce43ed87d6) (w 0x20240d1850706de 0x188c03d8939016a 0xa84256847d082e 0x1d8c1fdc23b07ae)))))))) (q (q (q (q (q (q (q (w 0x5a61f5816907da 0x2a244378165014d 0x1f3a053c4510be2 0x12c39a416982d2) (w 0x9cc02080a707db 0x46c1e140a78542 0x1ba406789388787 0x1ec05383c302d6)) (q (w 0x17c442782a1082e 0x29a1e1c23b08a2 0xfac3b183c307f6 0x29e2c587cf02d2) (w 0x5a608d82350d81 0xf0e2ad83f30809 0xfce1f580550542 0xfee08d82350ce1))) (q (q (w 0x26121f9c3eb07e6 0xed402683fd827e 0xa84139834b080a 0x10261f983eb0803) (w 0x43c29f80cf0039 0x2d6403d822f0032 0x150c44683b50d5e 0x46c228844d0be2)) (q (w 0x32c1eb842b0276 0x102415082730272 0x1f3c05383eb07e6 0x43e02783c2803b) (w 0x32a1e1c3eb0542 0xfec1e143f3846a 0x1021e1c7cf07d6 0x10261e1801d04e6)))) (q (q (q (w 0x1efc22780ff0f01 0x114422985f10ca2 0x10241eb82730ec6 0x13b4053801d0786) (w 0x10f401a401d8b16 0x2f3400a821e806b 0xfac02a85a90416 0x193c25288b0814f)) (q (w 0xee42cf8a890672 0x83c2f8865105ca 0x114c47b804d041a 0x5ac35a85a908a2) (w 0x1c943dc87c50cce 0x13b405382a10ece 0x2c62026c01d07d6 0x136410b40a780e6))) (q (q (w 0x29c54e83c117f2 0x73433c888905ca 0x1f142d4855b11ee 0xa8439287b90f0a) (w 0xfac00e804d0ece 0x5ac304884e814f 0x1e143dc87c513ee 0x1144106820f0be2)) (q (w 0x743b380a70b52 0x26ec088404d809a 0xb2a053c0b5058e 0x1ec053855f0582) (w 0x17c426c884f0502 0x1f140b584510d02 0xa8408d87670f72 0x1ec05382ca81ff))))) (q (q (q (q (w 0x17c40b5884f0502 0xa843ff820f08a2 0x10ac00e80fe814f 0xfac02683fb07ae) (w 0x44608d8234809b 0x1f5a10bc13d0469 0x9f200ec01d009a 0x162400e404d8602)) (q (w 0x12dc258852c8583 0xb0616087d0858f 0xe0201dc03b0e15 0x13c08a42cb816a) (w 0x193c1e981a88603 0x6a62cf85970b22 0x7600e858d0581 0xb061c680d91405))) (q (q (w 0x180a0a0c1410469 0xb9c1728187029a 0x17c447b886f1512 0x114c33782c708a2) (w 0x1c8c1f241878476 0xa8414e82990316 0x169c33782c7030e 0x12e422884530bfa)) (q (w 0x13b43b1818b8476 0x1c2a1c0c01d0982 0xfca1e1c01d007e 0x8ec1eb811b088e) (w 0x12c16582c287a7 0x5a408d83d313be 0x225a025c3810786 0xb2e025801d007e)))) (q (q (q (w 0x13b40c585770095 0x31020c5c01d0982 0x740c581110676 0x2362025c2cb0096) (w 0x1cc202411191ba 0xfc38582730222 0x62e02582a1003a 0xf6c5fc81650999)) (q (w 0x19ac33d884f01da 0x17f42ff85e90c52 0x3240d588088597 0xc6c1728a3d0b36) (w 0x86c04682cb1052 0x326150823b079e 0x2a74612813d1041 0x1704064879d080a))) (q (q (w 0x1c7c3d6818b153a 0x12c38582730542 0x1d8c11d801d007e 0x7c418a40c98f9e) (w 0x2d42c388090622 0x2a24163814d1272 0x17c4337807b011a 0xf5c2288453082e)) (q (w 0xa843b1808d8476 0x7401f804b0e16 0x6940d4414d8192 0x169c33782c90566) (w 0x114c187829d0532 0x1ed411d808d08a2 0xf5c0a687650e46 0x1304276870b0192)))))) (q (q (q (q (q (w 0x326025801d007e 0x1cc1b5825707d1 0x222438887250d6a 0x162c4148677041a) (w 0x12c26082a10b52 0x15dc25c86790bfa 0x324625801d007e 0x62e2c580c8829b)) (q (w 0x1f5c150808d112d 0x7401f85770316 0x12e0a680c90096 0x79a046c08d0e21) (w 0x12c00e84a90b16 0x83417283268193 0x16a447b871f0b82 0xd84340414d8542))) (q (q (w 0x536150814d0b82 0x324122858b0982 0x44c077801d0096 0x12a404281e681df) (w 0x1c9425d8bf8810b 0x23dc106876705ca 0x156c15085a90cf2 0x2141228a9d0982)) (q (w 0x1f5c077801d0096 0x17c4026408581de 0x1cda026c451089a 0x134340816509aa) (w 0x68449b404d8952 0x6540b140ef8952 0x24c059826b113e 0x21408d803f0c2e)))) (q (q (q (w 0x74025858b01de 0x14440e8403f84e6 0x2c940ac815704fe 0x324254858b007e) (w 0x32c139801d0096 0x21400280c30272 0x13201fc01d0096 0x21415083d70856)) (q (w 0xfc3eb801d0096 0x101403986ae803b 0x1f442c4801c807f 0xe5a00ec01d0b1a) (w 0xf3c3d1404b82d2 0x21655386d0809b 0x202405a80130499 0x1541a781a30772))) (q (q (w 0x32e0a982268193 0x151c1df80bd1029 0x1f3c15b878113fa 0x156c32080cb071e) (w 0xfbc23d865b0ca2 0x1efc251852d0a62 0x1f1c11d84530cde 0xec00e80c90b12)) (q (w 0x16a05ec7d10ec6 0x45c08a80b500f6 0x3a41f6805b8236 0xec05e811b0096) (w 0x126c3df40bd803a 0x32e00687108193 0x17f441482050c75 0x7422885a70ab6))))) (q (q (q (q (w 0x8f43c840e98476 0x1f1a089c7ab0b8a 0xc345444115803a 0x8ec2d5816b1462) (w 0x177c3b181150f7e 0x2f605e84510be2 0x261c17482170ddd 0x9cc01180e9117e)) (q (w 0x162426081870542 0x1c2a08ac0bd0ec6 0x8e2c480bd0046 0x12c011804f00b5) (w 0x1f42025c7d1022a 0x1cc46e40238046 0x1bb43e785a9029a 0x1304139861f05d2))) (q (q (w 0x8c02580bd0b12 0x1c2a011c7d10ec6 0x2d4188809d04b2 0x30243d385ab0896) (w 0x177c3b1823b0f8e 0x8c00e804b08a2 0x1ec1c483aa8047 0xefc46588148097)) (q (w 0x1e0423284630d5e 0x8740a980730f3a 0x1c2c25580230c62 0x7341398989080a) (w 0x1f3c41482e50b52 0x3400e855b0bfa 0xfd432340238ec6 0x2fe4226805b8726)))) (q (q (q (w 0x8c54e85c10e5a 0x16a441481cd05ca 0x1c7c3df87cf1312 0x19042fe876304e6) (w 0x102011c55b0cf2 0x8c38587cf0802 0x303a011c00d04e6 0x46c006870b046a)) (q (w 0xc44518409d8046 0x1eb43df87cf014e 0x46c03a809d0e16 0x1d8c22885df0046) (w 0x43a011c01d001a 0x3438582731312 0x199c01f814c813b 0x1f3c4c4870b013a))) (q (q (w 0x1304006876304e6 0x2a9c35740238046 0x8c3858c0f0276 0x45a011c589001a) (w 0x46c00e804f0096 0x8e01187d0807f 0x1372025c0a908bd 0x162c011409d9362)) (q (w 0x32a054c767014f 0x8c2c680bd814e 0x1a0402d84108197 0xb9410b84390bee) (w 0xa8441482e71112 0x9cc39287c50fae 0x29c2ad86790bfa 0x8c2c680cb0152))))))) (q (q (q (q (w 0x1ad41fe888880b7 0x19dc41480330502 0x1f5c0b5832f0542 0x32c22885f10f8a) (w 0x156c2fe87cb035a 0x16c054801d014e 0x277a02dc0230b1a 0xfc15088bf0282)) (q (w 0x11442f88c63007f 0x3fa065c05b014e 0x1405387d706d6 0x16c05380cb18c6) (w 0x8aa02dc0230b1a 0x222417282170872 0xa84414821105ce 0x130413987250fae))) (q (q (w 0x29c2ad85fd00b6 0x1f82065c0a9017a 0x19dc5ae86b500f6 0x222405a87d70542) (w 0x17c400680e90f4e 0x156c2fe87cb08a2 0x2f4065801d014e 0x12ec1f840e98152)) (q (w 0xb94107859f0cea 0x84439287b905ce 0x130413982a11052 0x156c33c85fd00b6) (w 0x2a407487d7014e 0xfa065c0cb014e 0x2f422880cb0be2 0x1a040c785dc807f)))) (q (q (w 0x111205ec2a302ce 0x11442f882a50096 0x2bc2025c47d0c5a 0x8343bd859f064a) (w 0x3a62d587ff0462 0x19d426d83250a91 0xb9c172859f0cb2 0x2fe42b280bd01d2)) (q (w 0x19e439287b906d6 0x2340d682a10ab6 0x16c26082a10152 0xf5c00280a7001a) (w 0x32c00e8075007e 0x8c2c680a70fae 0x3b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217930),(2,1761313),(3,138551015956594),(6,16644522015),(8,131955825270898),(13,13893034017),(14,1523767),(15,9731956782),(16,8782565639842110285384908540207126),(18,113811735838766),(21,968390482211733654),(22,28317943573556630297682133257446462495304586543122),(23,69823103431138356519755798),(26,7933032308978427805810),(28,9150512881256066441231),(29,16107651230),(32,74962256289203565623631904),(35,127558852731063),(36,1085460979356147758),(37,8522940745993075220505),(38,1135026960583024723),(39,10671480878),(41,13892706350),(42,113810124955694),(43,1053969320827609203),(44,842273747042017394),(46,132502292406318),(47,1121525515335164018),(48,3189163110394501643049403820638840879067545610),(49,132503030603822),(50,249),(54,117661637238967),(55,41210733333608800110643659473311490070),(57,118208171581585),(58,15704342561),(59,16711803063),(60,55500400845644456337817044060641550367),(62,130872971697813208642543630),(66,131952066830360),(69,8523382168583398432918),(72,25993897523210070901538826),(75,74961924054142259192291374),(78,297137347420929252496962289698),(86,8080218887670598983702),(87,409845160357314579),(91,1012721393541430119660534341646),(92,8080367521303252688919),(93,9298086780513523326998),(95,1053956124741918766),(96,58830448975883),(97,9150643533480527052914),(99,131951596871737),(100,1080992568865349731),(106,196819494412326),(109,132503030833198),(110,1643868845209387080),(111,792727002435403815),(112,8523382169683648700569),(113,12214255649),(114,914293953456300074),(115,596758131408097923638817374322),(117,62476170258210127769589112657001414690),(118,1540279456911474758),(119,9150666053678626054258),(120,1441245343005392928),(121,102816619290738),(122,102815948431406),(123,544750443698991235197847158899),(124,1085470326815825966),(125,118210855952538),(126,69521130518900802700566599),(128,53194765430097064021450774),(130,1117001568769474638),(131,1288047087694594062),(132,1288046537603203086),(133,74962256185607570994757663),(134,50583642456090),(135,8855274912326208569376),(136,1117024661198209071),(137,33798563564536711057407633580128481276075356520482),(142,116004315774998),(143,11878760480),(144,343),(145,48384216555552),(146,55314997849946225621712942),(147,3689560502618242146321),(148,86871620321313),(149,136904701567159),(152,12987588811663223259288),(153,118211594543287),(154,48384350765078),(155,68613440102104832433602606),(161,193140409412957761349448032266),(162,2332742053813524014039424399884310),(164,2150190451166623591223145204506647),(165,8338910223695779127410),(170,981902378457251939),(173,1049437680767713326),(174,136901748514997),(175,824258247879999602),(176,981902930159788147),(177,12081004712),(182,1040455772025577518),(183,1324114369164148775),(184,8670811988390463815726),(185,118210050646062),(186,127004935774254),(190,12282290222),(191,127005875298350),(192,15503515694),(194,131953946189870),(196,1058448728111824942),(198,1017933926738837618),(201,127006882013353),(204,1121523314097201198),(206,113813010767918),(207,9150666051479267647654),(208,136355549880457),(216,103372455717932233420103735),(217,12987624852546682282016),(218,10994736881380184383498),(219,6644457523),(220,1139539913509019694),(222,129205167022126),(223,1540279456911376406),(224,10671587361),(225,56523849355593576647745559),(226,131953543487632),(229,136353334624345),(231,16980033590),(233,1666451723256750181),(234,1085494518957351078),(235,127558852591662),(236,132506655146030),(237,1058470170803470504),(239,1277980),(240,34760307077116529482154010),(241,15503999127),(242,76171182131347188388020378),(243,1117024664487215150),(244,594254743876049161220111196174),(249,15975272211790069760031),(250,36573769575493770959667231),(251,1360113478899384334),(252,1360112928808026126),(253,8634062633025789968498),(254,97318255845422),(255,96768433111086),(256,132503030800430),(257,93469629595694),(259,97318121644078),(260,1085494517078237230),(265,1080965627676819609),(266,2040048),(267,87421711753262),(268,8375664079362954739758),(271,113812742332462),(272,9335106446426121650223),(273,8892371093803411013768),(274,1040428282355720238),(276,136904701304985),(278,69823362131476081516896302),(283,2332742054721878693805620354924578),(284,11812552750),(287,792374110107909430037184716818),(288,837764649587949614),(289,8670987648019868377134),(290,129208120172658),(291,118209782366254),(292,102816485367922),(293,102816619585650),(294,932332544376094766),(295,100067639189619),(296,5030631863352923613366808732680307),(297,1085460978416599086),(298,11812397102),(301,136351656902713),(302,13892771886),(304,115461137539186),(305,102816485294234),(307,75264487744112170787610739),(308,1058448727105191982),(311,1135043461982617789),(314,503677388429974210691872597977407865323554),(315,8375664084310824402990),(318,1396146674501828646),(320,1396146674501730326),(321,1396146124410372118),(322,6936818046562150334579),(323,113810863341614),(324,102816619421742),(325,12282093625),(326,1139531116678127770),(328,6936818037214422122542),(329,1040450275608231982),(339,100954161428939081547038734),(341,25841274978329),(342,127558852730926),(352,981898530703794332),(353,720663361889640494),(354,1058449279075696686),(355,203417369485362),(358,1414163272302936090),(359,1053969320290738291),(361,8855495628299160141870),(367,1540278906820018198),(375,1062978719843835950),(377,1139535512979595432),(378,284756435538831614969550995487),(379,15503843374),(381,851283145722650670),(382,9150643533480057020530),(383,1040432681274720302),(384,87971601793070),(385,1072086298937728802744458010638),(386,72844680538322124657705006),(387,14430101550),(388,195611453197918226425913270294),(389,14206428078128464511811598),(395,175925887434784),(396,175933739204640),(397,175925618933792),(398,87421510426670),(399,1134986274693046304),(400,113811266019374),(401,127007485706326),(404,65890700316498841330507798),(405,14430052505),(407,463901001343385614),(408,623987672972300109040642089007),(409,136903627808882),(410,14508844018487257410519054),(411,14228750536),(414,711648458804830238),(416,132503232192558),(417,1468229558850879559),(418,1468229559387750471),(419,96768365830190),(420,1058455326389551150),(421,1080943079164600352),(422,1121520566727778418),(423,113810863284270),(424,6752305562130656182318),(431,1135020358949396495),(433,9298240006267967332398),(434,1612415116274950179),(435,10552501410720838311962),(437,138555109851225),(438,11806974655894640771104),(440,1080963976328306711),(442,113811265994798),(443,136349039394862),(444,1080950781651574799),(445,13892927534),(447,129206509478086),(451,1053962723422486682),(454,1695895),(458,24428519468),(460,120411020517490),(461,121510666289355),(462,129207784546474),(463,132503701921838),(464,409868250168680467),(465,569518312424578215683681878046),(466,109413957820530),(467,127005002817582),(470,1085494515131858990),(471,86743637538542289527496718),(472,716158662750642222),(473,113254932422687),(474,8855473083354196598806),(483,132505043869742),(484,517967839459205205),(486,1058472919313989746),(488,124258908258418),(490,1116992773346951200),(491,704545),(492,481935743771099215),(494,136355549495454),(495,164379270201354),(496,120410819158130),(497,120410953375858),(499,8634062632476034154611),(501,16644522142),(507,8597025012095827361942),(508,17594266599438),(509,10670686241),(511,517972787999858726),(513,1630431714076123171),(515,968389380955103382),(520,6174736416),(521,414379548256632864),(524,136350046027809),(534,131955757875289),(537,15052993574142812094489),(538,16174923920),(539,118761685901495),(540,138555109343321),(541,32989040082969),(542,968391028141899890),(543,128656686055530),(547,544983387359035417),(550,66528238829624),(551,1080990366620311591),(552,432),(553,420),(565,1837523629790265373),(570,119311441690777),(572,833266547921584281),(574,428),(575,424),(577,986407080079573106),(578,119860593033306),(580,10551893420373096783894),(583,1121496924475826326),(584,23878056036510077672480790),(586,355810211233259542),(591,17594266632214),(594,194621209395299),(595,311),(596,129208120270962),(597,15705358563),(598,15436898419),(599,15705333875),(604,3383355),(607,517973337956999210),(609,1612345298024849481),(612,1080990919330308294),(615,127243907139973097386860582),(617,30224916589484681816432654),(626,100954161410918086504693774),(627,1080981572138811544),(628,1117020816129196200),(629,131957033476273),(631,124258907734067),(635,58830449360938),(638,130305953980587),(644,1067416340786896938),(651,72544293987523164351414387),(652,846816880043695580120248672326),(653,1135037413930401964),(654,2351151),(658,120410952818802),(661,355810211233259546),(665,134705409843314),(666,134705409581170),(667,134704335839346),(671,134154512908402),(672,9298086780513523327002),(678,76472896852210410891444338),(679,166029410197518),(680,1121520564580032626),(682,9334894775044209459368),(684,1080977723512455310),(685,413),(686,1135043461982617780),(688,206724829847640),(691,470998320466051795553780915749505871372314),(692,517972787932479526),(693,9298176929482153582706),(694,846823530906807084782120001591),(695,517964540790104090),(696,1747451637243011144),(697,93696215596118192817561625),(698,981902930159517811),(699,16174759994),(701,9334903784442890092658),(704,3691380761),(706,138553096110173),(707,32989308665882),(712,213857293451274),(713,13892903054),(715,14315123789751604543522),(716,2312442301262406305528384630046738),(717,222653386473482),(718,224852409729034),(720,3449143),(721,3481903),(722,3514655),(723,3547451),(724,66524144861216),(729,164713282785576419195440857789105092943895),(732,12684034080),(734,102816619053134),(735,3547423),(736,136355549724761),(737,842273746773524594),(739,614088988361052308435596820512),(740,391843406298734618),(741,4026925088),(742,3186983),(748,517972787932512298),(751,3547439),(752,10551929453568162258958),(753,1058473471284658290),(760,3547447),(762,463901001410535438),(765,136355885244595),(770,3547457),(771,1040433780786192499),(773,1824012830304206920),(774,10551929453568162258970),(775,1837523629186318408),(776,396364600662482975),(777,179772432990218),(779,1294366),(780,102816686727282),(781,3481935),(782,3514703),(783,9150666024530091565088),(785,3514715),(789,3449175),(790,3514711),(793,32989308600346),(794,517963990832963606),(802,3514721),(803,299613227610234533879222730786),(806,549957784193497929607120731413282958934050),(808,3449191),(809,3481959),(816,837770147146154099),(818,4021732510230617849890),(820,136903762043084),(823,3449203),(824,1245217),(827,11806461172968749006865),(830,14430101663),(831,14698537165),(832,66527433523256),(833,837770146072354931),(834,819742001720664094),(835,14430101646),(838,963870386419859479),(839,4243215057748501389391),(840,1017933376915914866),(841,75263971167721363864731762),(844,846820507706706249576388157522),(850,8634112154473641828406),(852,129208187412594),(856,846779546565165170),(859,977328952593276959),(860,1098993770350174322),(861,1121511768487010418),(862,8744743097464490475634),(863,8670816494190054449266),(865,986406526230118514),(866,1139534963089514610),(867,1139534962821079154),(869,119861197004915),(870,9298276030114566692978),(877,1139531114798792861),(879,62266394973562410019053594),(890,103366957998188231465033759),(892,981902929555538035),(898,9335110950026084720754),(912,837770147146227827),(915,842273745968218226),(916,842273747041992818),(918,1585333595462623264),(919,53198565936816090390823048),(922,16107815056),(923,1058473471284396146),(924,2028377149487147582856308617043978),(926,9150634525731381903510),(930,842273197286178931),(942,136901748514985),(948,119861331779699),(951,282276625233717865230715060255),(952,139103053611165),(964,1117012560395837527),(965,1747451636638908488),(969,138552827387993),(971,8782565635006407011434389515264029),(981,32342455257719094366240786),(998,87421644644385),(1004,842273747646120104),(1005,127008090284185),(1009,136355549216857),(1010,12282306713),(1012,2941215),(1016,6493965568458525622412),(1017,14497276111),(1019,842274297670369430),(1024,481917599077490714),(1026,1085496717980688557),(1027,11142297321521979711530),(1034,72538648572195291275821096),(1036,10551947481160811274251),(1037,127008761372879),(1038,1058472920723677391),(1039,544961395582771217),(1040,72542264476315556633788463),(1041,1695946),(1044,1441218405239021600),(1045,47834259308566),(1051,131956026343517),(1052,9150638968851158327395),(1053,131951864815675),(1054,13892698183),(1055,13892116495),(1057,1080994218401956011),(1061,2312442299146564760276648040136722),(1062,968374535870169230),(1063,1396182408629731366),(1065,1139513521673158810),(1066,2629947),(1068,118761685852343),(1071,213312571277356),(1073,1139531116141191322),(1077,571996609764109550677930729494),(1078,175929981108249),(1079,3758489632),(1081,136901748514988),(1082,1117010367546597430),(1083,138550546104488),(1084,986391133402873998),(1085,1080977163420950543),(1086,10551749296938616569873),(1089,127008023109774),(1090,247615513834305575259969101846),(1092,138550948626493),(1093,8633787858466026315806),(1096,14942074387581001416719),(1098,87421510402193),(1099,16174530590),(1106,118208171557009),(1107,102816753819802),(1108,14351814606019314769930),(1111,13872496542212319518776),(1112,13208332681418425950255),(1114,1117021357562339383),(1115,13892837530),(1121,118211392823450),(1122,113810192195734),(1123,968374535870193809),(1124,129207314800782),(1128,3481963),(1134,131951059410991),(1137,14430126247),(1138,463919145969901590),(1140,13893189799),(1141,8080367507011749019670),(1146,8043708243432174190624),(1147,4026990624),(1148,1139539913039519898),(1150,1139513522008613021),(1151,83016886444082),(1152,8154384215269987958920),(1162,986391685037965471),(1164,1040449725517127830),(1165,1139531115805499549),(1167,1139539913509396685),(1169,968387730009694353),(1174,15503843487),(1176,12322780866295170981919),(1184,14497276114),(1185,3506223),(1186,109412078534798),(1189,100616052662417),(1198,1058466873409683661),(1205,101167351988383),(1206,15772377295),(1209,1135035763588194379),(1216,113811735707807),(1219,1116992773749678110),(1220,136355549462585),(1221,118211594076303),(1225,1080977170870165519),(1230,12618036865563303231567),(1232,972895730301067417),(1236,100615985537169),(1237,1085496717980950733),(1248,1080990368231252039),(1254,481918149437284378),(1261,127008090284215),(1265,10671570977),(1270,13097638680886774136866),(1273,972886933268275348),(1276,76473708738656327737770163),(1277,1612345298024603689),(1278,13208413748962376736809),(1280,13893181582),(1281,113810125045910),(1282,13893156879),(1285,15503843473),(1289,127558852665510),(1292,14430101649),(1297,824246703410585742),(1306,1490998),(1308,14315123789751940145186),(1309,1441184319908610073),(1310,14905419600110645796898),(1311,1139531114798727325),(1312,1837534625711849512),(1326,16979836958),(1327,118211393175697),(1329,131951999713313),(1330,118761685827751),(1345,1666447868322136114),(1349,74962256293718162583183510),(1351,16174923854),(1353,15503999119),(1354,127005942538399),(1358,1753174),(1362,11437373169657520111647),(1363,10671562897),(1379,12765628834750780792858),(1387,121510666354899),(1389,16107814929),(1390,1139539913509134509),(1395,138548934844507),(1403,136349643120727),(1404,136353804386393),(1406,963883580156223566),(1408,113260302041118),(1409,963857189796782110),(1412,1053962173465305230),(1413,10604380193),(1414,9150562451642387767445),(1415,14430126223),(1420,16913121424),(1424,1135033563759697991),(1432,13355924648408021327914),(1436,124806650757288),(1472,102815075917981),(1495,108816532174561988472799270),(1501,129206173704365),(1502,1135035756676178019),(1506,123323642009937538569273382),(1510,96768164479022),(1530,10470162465),(1531,128658095661223),(1534,1117005969499996217),(1539,108203104088588605979025455),(1540,1080992565912002603),(1544,10604445729),(1552,1135035761440448555),(1561,10604478497),(1562,113260301500449),(1563,1139531116342124698),(1564,126454441230369),(1566,203417369329699),(1568,10201727009),(1569,109412029908202684592807978),(1571,74962293209726506155507880),(1573,16644972664),(1579,16107421729),(1580,119857371365409),(1585,16912728097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a011c1811425 0x714092403f803a 0x4fc0be80250482 0x93406c8055022e) (w 0x25b4385803f013e 0x2fc01f405b801a 0xd44143405b80b6 0x9604f817d004a)) (q (w 0xfa046c01d1469 0x225c02dc05b00ee 0x9402d858d001a 0x6c0714025811a) (w 0xd2c06387ce8037 0x232406c89a9027a 0xf7404f8a03022e 0xf74028808d004a))) (q (q (w 0x46c4c083dc80b7 0x23a202dc08d00b6 0x584099872108aa 0xe52053c09f1406) (w 0x12fc1e484c301ba 0xb3417387bf0192 0x15841c98763035a 0x29c54e842b0e5a)) (q (w 0x11f4322805b0f8e 0x11442d3855b0cf2 0x2d401284530ca2 0xf7401f809f1406) (w 0x1b1c15e40a78f9e 0x1bb43e88177027a 0x8bc1748295051e 0x12ac3b18801139a)))) (q (q (q (w 0x231405a809f0f8e 0xf74053809f1406 0x16e01f805b004a 0x16c08d89810e15) (w 0x225c02dc00d007e 0x15dc02d400d801a 0x1ad440f86d6814f 0xb044d4813d0fae)) (q (w 0x2314012896d0b16 0x23402d800d013e 0x2f62c5805a8153 0x308440085d909dd) (w 0xf1405e87cb0f8a 0x18b4255842b01da 0xce4411836f08fa 0x280c05a8a9d0772))) (q (q (w 0x29c04f80250152 0x23400680510d0e 0x7400d805b1896 0x3449683ea801b) (w 0x1dc01f858d001b 0xabc042400d801a 0x343e7810f0e6a 0x10b4472401b8076)) (q (w 0x6a012c07b012a 0x21b4368401b842a 0x1cd44d48aa71076 0xfc3e784b90bfa) (w 0x146006803b0ec6 0x172c234820d1029 0xe2c41d86ed077e 0x109433480cf0822))))) (q (q (q (q (w 0xaac51d84210df2 0x1b4400a884d0bfa 0x6c13386830972 0x198400687810ec6) (w 0xec01f80510146 0x16e01f803b0c0e 0x2d44ce81b70b0d 0x2254263842d1076)) (q (w 0x19840b28aa71352 0x270456d86af004a 0x18b43c087630f7e 0x2a7422986511286) (w 0xfc02d8607001a 0xc5a01fc01b0076 0x1184209405b90aa 0x33c255895d1112))) (q (q (w 0x101c349802b084a 0x16241f184830d86 0x2572042c3330146 0x82c46e80091202) (w 0x214211898b0056 0xec051801b07c6 0xfc199801d0e9e 0x3439a402b80a2)) (q (w 0x11406c884c810b 0x1d3c01d8085118e 0x12ac3494045803a 0x1141f1802b080e) (w 0x743a7803f0146 0x212a015c0510076 0x18cc2c385cb0102 0x20ec1558a3b11ca)))) (q (q (q (w 0x26a4368842d016a 0x1eb401f8aa7112a 0x1e043df80250ec6 0x181401d801d0e9e) (w 0x6c56d86af08a2 0x96006802b153a 0x2d441d805b0599 0x2a5444a89a9052e)) (q (w 0x1d8c01f805f1812 0x6c01d801d0e9e 0x27c042802500a2 0x6e01d801d0e9e) (w 0x252a012c04f1799 0xae44b5402b8236 0x38c08d802b1882 0x6c028803b003a))) (q (q (w 0x760be805c8037 0xae00d858d07d5 0x462006c00d1631 0xee475807b009e) (w 0x26a4444886d0dad 0x6c2c5855b0bfa 0x6c2c587d7154e 0x23400d858b001a)) (q (w 0x182c51e400d8056 0x1f2c59085688057 0x1634006403f8f8a 0xa2c18f400d8036) (w 0x11657c88ea8037 0xdb2028c2bf0019 0x6f451f8c331312 0x16e006855b0bfa)))))) (q (q (q (q (q (w 0x3441058c330b95 0xb6417082e305f6 0x163a02fc00d037a 0x81c39a405b80b6) (w 0x3402f87d90103 0x141c0dc81ff0706 0x6f4256817d06c6 0x163a02fc00d00b6)) (q (w 0x1ac40b8824b0af6 0x340de805b00be 0xbac332405b842a 0x20a417684f70722) (w 0x1f1c06489fd097e 0x1c7c3df87cf0dda 0x194c2ad85fd0e9e 0x145c2c1405f88fe))) (q (q (w 0x11dc61b88630bf6 0x3406882f90db6 0x68c02d805f010b 0x30dc27e89f8811b) (w 0xbe448d86db08ee 0x17c053c00d01a2 0x2360d1805b011a 0x2346198085014d)) (q (w 0x2624078408580b6 0x17f40428a3f1866 0x2162c7800d0ab6 0x212046c7450019) (w 0x32042c7d10b12 0xbc400640a98492 0x2fe0dd800c817b 0x32063c1bd0019)))) (q (q (q (w 0x34c00640cb81a2 0x34616b800c819f 0x32066c0cd0019 0xb7400640d385b2) (w 0x37616d800c81b3 0x32074c2f90019 0x1440da40ed85c2 0x3fe125800c81e3)) (q (w 0x3207ac0f50019 0xb54006410f85a2 0x45e2e1800c822b 0x32092c6190019) (w 0x79400641398432 0x4f62a8800c8277 0x3209fc2210019 0x90c0064141850a))) (q (q (w 0x54e51f800c829b 0x320abc8a70019 0x1ae400641678fb2 0x5c635d800c82d3) (w 0x320c3c7f70019 0x1b14006418b8d7e 0x6a62b5800c834b 0x320d5c2770019)) (q (w 0xa4400641ad8d9a 0x6de5c0800c836b 0x320dcc7290019 0x61400641bb858a) (w 0x6f6177800c830b 0x320c4c1890019 0x16f400641d186da 0x7c636d800c83cb))))) (q (q (q (q (w 0x32102c2f30019 0x1d74006421195ba 0x86e17d800c8433 0x3210ec0510f2d) (w 0x1c9c0064221860a 0x8ae47e800c844f 0x32118c8050019 0x3cc0064235922a)) (q (w 0x8ee1d2800c81e7 0x32120c3490019 0xa24006424387ee 0x52e0a5800c8493) (w 0x32036c06d0019 0x98c00640f981f2 0x95e382800c8497 0x3207bc0f70019))) (q (q (w 0x5cc0064259873e 0x25e04b800c82e7 0x32116c22d0019 0xb4c006415d82ba) (w 0x99e439800c84c7 0x3209bc1370019 0x21e4006405980b2 0x9a6134800c84d7)) (q (w 0x3213bc0510edd 0x1554006427f90a6 0x1e003800c850b 0x8fa008c0110019) (w 0x70c006423f80a2 0xb6028802c801b 0x16620a4c0510291 0x14401041c380a2)))) (q (q (q (w 0x1ac35285308043 0x160a028c08900d2 0x218c61b88430a6e 0x32c07481f108ee) (w 0x1bb410e8a9c80d3 0x1a43a780111312 0x16c042870b08a2 0x156419b40698b1e)) (q (w 0x81c1a683b706fa 0x4f40b180530642 0x21402d84ab00d2 0x3440fd406981ea) (w 0x2b4037406b831a 0x11243a7870b011e 0x81c1a3406f953a 0xf144e0882a83e3))) (q (q (w 0x23c30680b5070e 0x1d3c38584510b7e 0x1a4255806b153a 0xdec02dc08500b6) (w 0x442c4806e80d3 0x37a034c069010a 0x214008406f8066 0x37e306870a810b)) (q (w 0x23c2f0806f0505 0xc62037c5f10b7e 0x1bc3a7420785c6 0x3b411782070e16) (w 0x37c3a9406f81b2 0x17f454e806f016a 0x21422885bf0ab6 0x16e62b805b00d2))))))) (q (q (q (q (q (q (w 0x16a034c30700d9 0x804190405b830a 0x1f0c37a878280df 0x1a6443a842b0e1e) (w 0x20a43eb4085953a 0x1d4c2ad85fd05c6 0x16c06fc0dd0b16 0x8763068710840f)) (q (w 0xc1c54e82898ea6 0x16c2c584510b7e 0xa462c5805a8517 0x41a14ec1f11631) (w 0xc6c2d489870072 0x148a01cc20b00c6 0x1cf43e287cb0a12 0x18e12a80c70346))) (q (q (w 0xe4031821d1539 0x16c148829d0ea6 0x11442df855b0bfa 0x18e10380b50516) (w 0x14c500867f066d 0x2160908084840f 0xf441e283e1040e 0x31c2558063031a)) (q (w 0x406047810080c7 0x2c44c386b70d49 0x241ea831b0b8e 0x148c1dc820b0672) (w 0x68c2ad85fd04ba 0x1a1c54e8053018e 0x56427482650282 0x28042c5851b06de)))) (q (q (q (w 0xdf4063824f021e 0x18c0688053076e 0x1f0a004c05b04b2 0x2ef43e240b19072) (w 0x114c33785310b16 0x16c0048387078a 0x18c068822f018e 0x1ac1e280848013)) (q (w 0x240da806f070e 0x12ac03180d1021e 0x1d4a004c05b018e 0x17f42d2858b0072) (w 0x8e4145855b08fa 0x2402d808d016a 0xb8c08f821a8073 0x8e2031c0d301da))) (q (q (w 0xe403180a90682 0x94a004c05b0012 0x31c01ccb0b003e 0xcfc08e406380b6) (w 0x23c1e38c35070e 0x2c2c61c80cb067a 0xf5c07180631866 0x16a004c05b0012)) (q (w 0xa22004c0090b1a 0x22031c4510b7e 0x17458c406b80d2 0x1ac2c5817d00df) (w 0x6f2004c00900b6 0x16e25681bb0afe 0x14e029859306e9 0x99428c842513e5))))) (q (q (q (q (w 0x3741a9824f153a 0xc6c2e5829705c6 0x11f4316860507aa 0xee419c820b08a2) (w 0x1ae004805303fa 0x30cc074877101ed 0x7f4584806b0236 0xdec004805b00a6)) (q (w 0x17e074805e80b7 0x2a743a781010e15 0x29943b488e280d7 0x1b2c5e68015802a) (w 0x374117806b010b 0x12b40a681a300be 0xc6a02fc00900b6 0x181402f820b1312))) (q (q (w 0x310c62c405f88a2 0x17c03a8c351872 0x53423f88d10346 0x16e00484ad00b6) (w 0x30cc02fc989062d 0x16c06c82e301d2 0x16e2c784510c0a 0x2a72035c22f01b9)) (q (w 0x1d3c4c4801103e6 0x6d207bc4510e16 0x30cc58580e903e2 0x16e2c7805b01ee) (w 0x14e2d4820b00a5 0xce42b440e98e9e 0x1f2424f83b9001a 0x1c3c1bb87c30ea2)))) (q (q (q (w 0x16c06880b501d2 0x441b3400d818e 0x2d4074c70b0e9e 0x3402d84510b7e) (w 0x184441f8108801b 0x1064385842b011e 0x16fc00683d701c6 0xdec02d80b508a2)) (q (w 0x1e746218780801b 0x68c06387c70f7e 0x34004847f11a2 0xcc00a820281ef) (w 0x16fc2b38107153a 0x5623e862308a2 0x82c00a85a90ded 0x3dc05a87cf0472))) (q (q (w 0x16c00684ad029a 0x16fc074400d8012 0x16c05a800d08a2 0x363e8858918ae) (w 0x53200ac0c70119 0x18140e8405b895a 0x1d4c3eb84510542 0x1634006858b01d3)) (q (w 0x340638039001a 0x3de2c5800c8073 0x1d4c07b80530fad 0x2c2c006858d01ee) (w 0x2a72029c00d078e 0x16a410581f3010a 0x1d4c3eb84510542 0x40600480f70e22)))))) (q (q (q (q (q (w 0xefc1d085b30059 0x1f2c3c28373077a 0x17c439287b90f8a 0x16a441481cd08a2) (w 0x1f5c22886050542 0x40430b87530f46 0xe4029800901ee 0x1842006c00d0b1a)) (q (w 0x30d419e833f093a 0xf5c0718c391616 0x1a4006c053001a 0x24256814d005b) (w 0x6e402c80d68073 0x3400480c70072 0x14e21582f48073 0xf6202cc7170eea))) (q (q (w 0x164430785710796 0x20641df83a10b3a 0x1641b98403077a 0x16fc0e9843f090a) (w 0x19bc23f88d108a2 0x8040b3405988a6 0x1a607c8247010a 0x1a402c8b030745)) (q (w 0x5f41014059803a 0x1e0c3e48c430346 0x23441bb87c30f42 0x2c2c02c406988fe) (w 0x240c28069003a 0x760168039001a 0x7407f82470295 0x3400480390956)))) (q (q (q (w 0x16340c2800c8013 0x33c00a40098012 0x561c6824c801b 0xf9c00ec009019e) (w 0x240b9800d019e 0x154120821e801b 0x15ba01cc05b005b 0x1e8a02ac79d08ce)) (q (w 0x1662c585850ade 0x77c05a8a9d00aa 0x4c1268055819a 0x240b9800d043e) (w 0x1efc347878080b7 0x162c3e7842b0f3a 0x6c2034c173153a 0x1f2c1ec8585042e))) (q (q (w 0x1e143d183cf0ea6 0x114c3158a9d00d2 0x3402d81730072 0x13c134400d8012) (w 0x5cc18e8af88073 0x5cc54e803b019e 0xc0201dc009019e 0x33c01d805b8236)) (q (w 0xb4004403b8012 0x2eec1cd858280d3 0x2a429a8b390a26 0x624074820501a6) (w 0x8e4034814d009e 0xec0068009018e 0x12ac068869080d3 0x5cc009824d010b))))) (q (q (q (q (w 0xec034834f043e 0x372069c009001a 0x96c47f822f0b72 0x3a6027831d0232) (w 0x15b207bc009039e 0x10ac47a8049154e 0x2b1a024c47d0c5a 0x1f243c186ef08ce)) (q (w 0x33404280490f42 0x188c0e780f7016a 0x340b98a9d08fa 0x2403480d30076) (w 0x1260748008801b 0x16145538af90821 0x28d402480cd1632 0x5cc069803b001a))) (q (q (w 0x3600483fb0012 0x3600682490011 0xe600480cf0071 0x20ac47580fd15f9) (w 0x9ac1e2807b153a 0xe4027831d070e 0x240678173003a 0xe62c4800c803b)) (q (w 0x1e7420883b115cd 0x16342c4842d0e6a 0x5cc0068015063a 0x67200ac01d0012) (w 0x15bc3cc879b01ca 0xd3c0d18173153a 0x34401c85850d22 0x5cc01684ab069e)))) (q (q (q (w 0x5406680b5003a 0x2a9c216402d8012 0x16242c284110e6a 0x740b9800d0b1a) (w 0xb40048015019a 0x8e2004c00907f6 0x32c619400d83ba 0x3d40f88162802b)) (q (w 0xf3c047882a803b 0x2a7428c878910ea 0x20f4016c47d0c5a 0xee17b80088073) (w 0x12625781e70011 0x17a034c0111539 0x37417184510c0a 0x2f400e8a62810b))) (q (q (w 0x3b406e80851866 0x1260638048810b 0x2a417b801d0e69 0x32e04280090092) (w 0x6040ff40d3811a 0x32c00680d881cb 0x5d41438080801b 0x2a40068163044a)) (q (w 0x32c00480d3010a 0x20625781d8801b 0x2340638009001a 0xeb40078208810b) (w 0x32e06f800c811b 0x24087808d0369 0x2c2c05e801c81a7 0x34c06e80cb1866)))))))) (q (q (q (q (q (q (q (w 0x392042c00d010a 0x34042824b0682 0x31c040400d8012 0x5a024c0090092) (w 0x169403d81070066 0x684385847d093e 0x2d40c082ad06ae 0x1c2a00bc009001a)) (q (w 0x5c54e874f0b92 0x4e200bc00d016a 0x76429282ad0a42 0x2040318a9c8103) (w 0x5c2c5800d016a 0x1a02031c0090092 0x2c3c2998271052e 0x4e42128b0d06ee))) (q (q (w 0x135427085210526 0x76404682ad02c6 0x34068811501ea 0x35c0048049002e) (w 0x2c02031c063001a 0x2d40c0805d0dbe 0x2400b803b001a 0x2cc202ec063153a)) (q (w 0x1d462c8c3502aa 0xec23f88d1000a 0x3400a80d10346 0x36063804900ba) (w 0x3c00ac52103ad 0xee11c81810406 0x134415d84eb0165 0xc09481c50326)))) (q (q (q (w 0x80c00f800b001e 0x5c08d82390302 0x22001c00d0012 0xe00680030076) (w 0x4c121400b830a 0x3d425784cb02da 0x24001817f018e 0xbfc0d581d4801b)) (q (w 0x340ff822101b6 0x24001800b02fe 0x8ec00a8254801b 0x5fc005800d022e) (w 0x854001c0090006 0x7c00e82028017 0x2a006c0090302 0x64a001c0030b1a))) (q (q (w 0x79c08c81390026 0x2407a8163009e 0xc00483a70006 0x17f402d805e8017) (w 0x25c0da82e30ab6 0xc004800b02b2 0x2407a83a68017 0x3439a400f8006)) (q (w 0x1b3a006c00905ee 0x1e74437812f1662 0x714553825b0f02 0x82c23f88d1001a) (w 0x79c0d181390942 0x77c1d3804f05ee 0x33c066809704c6 0x2e00180090016))))) (q (q (q (q (w 0xc0b9800f0459 0x13c4a2400d8012 0x2400581630332 0x92009c0f50006) (w 0xc004820b0302 0x46c1618bf4802b 0x4dc17180150b96 0x4c0ac813d036a)) (q (w 0xe9c001800d0016 0x1cd2009c0030012 0x3c00e815b0046 0x3e001804f0012) (w 0x5c41e2810d0f39 0x33c2c280b5001e 0xc00980cd001a 0x241d3800b0b12))) (q (q (w 0xbdc037400b8006 0x24005858b0302 0x2a92001c0030492 0x26385844f1312) (w 0x2e385810b0081 0x2c1eb800901c5 0x2600184530b42 0x2e1fc8149020d)) (q (w 0x9f2004c5890011 0x1f42006c2330532 0x8f444840098012 0x1f243d48a3d109e) (w 0xeec38b400f8e3a 0xce4259836f046e 0x128c2b483ff09ee 0x201c0198043001e)))) (q (q (q (w 0x3423f85a3065e 0x1eaa007c4530b42 0x14410783ff0966 0x16941fc85f50016) (w 0x1684006866f08fa 0x9d2009c14f08a6 0x16a40e487b50162 0x4c0f6886f0b96)) (q (w 0x11fc329800f029e 0x14b2007c4530cde 0x2442a385e5047e 0x22000c7ab0002) (w 0x164442f40138b16 0x5625f84f70722 0xa0401e88a91471 0xa842d4800b001a))) (q (q (w 0x16943eb87250f72 0x5ac22985a108fa 0x28e445482808017 0x1de438b800d0b52) (w 0x10c22985a117fa 0x2c0014017807a 0x4c3e284ed0026 0x1684035884e803b)) (q (w 0x5ac47b845305c6 0x74383870f0d0a 0x7600987530006 0x7e119829b04f9) (w 0x6bc0d387390289 0x128c2b489fd046e 0x194c39287b90f96 0x16840b5801f08fe)))))) (q (q (q (q (q (w 0x16745e2401f88a6 0xcbc028818f035e 0x114c33783f90bea 0x11fc329816b098a) (w 0xcc02181048047 0x1f2445880230672 0x194c00f87230162 0xc3e2801f88fe)) (q (w 0x4c00e87530e22 0x63c0d3809c8027 0x290200ec5f5065e 0x7dc1ae818f0b3a) (w 0x4a011c56907fe 0x17d2009c0090b1a 0x232401c40258626 0x9401980430766))) (q (q (w 0x114c2d08281000a 0xc0b583d7011e 0x24009858d01c6 0x2eba01cc0131872) (w 0x22d425182a113f6 0x9444886570b1a 0xa041418151047a 0xf5c071808f02d6)) (q (w 0x114c2d0847f0ca6 0x2401c8c390006 0x2600488970026 0x3c2009c35d0285) (w 0x2a012c02707be 0x1f1400184ed0b1a 0x8f42cd400b8e22 0x2e0058752804f)))) (q (q (q (w 0x127c03d896d0ae9 0x250c2d2860d153a 0x41c4c98003016a 0x250c2d28009016a) (w 0x2c38580030016 0x42a005c00b0e9e 0x2c2c580398b12 0x169408389930006)) (q (w 0x2d4001858b08fa 0x2c52e800b0012 0x22c400984c48017 0x11fc329871f0192) (w 0x2864355401382d6 0x21f4295803b8efa 0x2d423e85a50006 0x1242c6801e8093))) (q (q (w 0x11f42d2860d153a 0x24001800b016a 0xf454e80490026 0x14ac24f81070c1a) (w 0x11f42d28009016a 0x4e38880030016 0x3a00fc2370ad1 0x2a7401d816b0b12)) (q (w 0x2d4306887d0a56 0x3e00184510b7e 0x16a443781910225 0x1944603866f03da) (w 0x3400f81a708a6 0xee22885f102d6 0x28f400e8027109d 0x177c006803b03ee))))) (q (q (q (q (w 0x7c0d784510be2 0x114c3288c0706ba 0x1c24445816b0ad2 0x3c38386f30e06) (w 0x2c00180090026 0x243a981cf0013 0x21ec01c80028013 0x1834191400b8006)) (q (w 0x16a2007c4510b7e 0x10c3c1801703de 0x5e0f782808027 0x28f2005c58b0015) (w 0x6bc2cd800d0f5a 0x2242f881f903ee 0x11442ef854f07f2 0x1e4153400d8006))) (q (q (w 0x1f3a00ec0030672 0x135421284430d02 0x1b4400e84d10842 0x340b282790f02) (w 0x20c03d847d0c3a 0x11442df8107016a 0xfe40478a9d1036 0x2c2c587c7095e)) (q (w 0x73c2c5870b0012 0x1e7447c808a8017 0x1b441de83bf0b66 0x2a7405a87ad0f9e) (w 0x20c047852b0a9e 0xfe43c085df00f6 0x24005800308a2 0x2974009858b14ba)))) (q (q (q (w 0x42a005c5890006 0x2c52e80030b16 0x23c1fc400b8b12 0x17c400b400d953a) (w 0x2e00581ce803f 0x71c01240278fa2 0x1f6a012c1f703f2 0x13041df80eb084a)) (q (w 0xd1201cc0830dae 0x24c440c83590c26 0xe201dc9730f46 0xc15085a9041a) (w 0x153c3eb855b0cf2 0xfe422885df0006 0x1263d581f88073 0x178454e858d0071))) (q (q (w 0x4c3c2847d0b4a 0x2c00480270b1a 0x2c38840138006 0x9ec01240138026) (w 0x246425083c50a62 0x41c38f8a9d1036 0x19bc03d8089011e 0x114c1fc85a50bbe)) (q (w 0x13b4001847d08a2 0x12bc40d800c804b 0x220c009400d804a 0xde2012c0330012) (w 0x4c001800d1416 0x30f4309400d8012 0xd6c20680af0686 0x19bc194802d0f12))))))) (q (q (q (q (q (q (w 0x15d2013ca9d08a6 0x1ec0478a9d103a 0xb6004801307f2 0xce454e804d05bd) (w 0x40c50288c9004a 0x4c23e800f0c5a 0xb401980090016 0x9650586b2801f)) (q (w 0x2a74047836b005d 0xdc0568024805b 0x206c54e808f07f2 0xbe2c68003095e) (w 0x2a7404783a9004d 0x13041fc802f007a 0x2a74047800d0b1a 0x4c00784af1036))) (q (q (w 0x2c38880030012 0x11a004c00b0ea6 0x60c05289db04a2 0x3605381528017) (w 0x3e2c4800b1539 0x2dc0d983bf08d5 0x3c3d689930f02 0x11f42d286450e3e)) (q (w 0x162400681df0006 0x1624005400f8012 0x14c3ce400b8012 0x19bc38f81d30f9e) (w 0x3c0058a9d08a6 0x8a4273400b8b12 0x24005858f0256 0x114403e84948017)))) (q (q (q (w 0x2fc0b1400f8086 0xa54076815702f2 0x2c3854013851e 0xe1422a89408017) (w 0x2fc09d839d0cd2 0x8640ae826703b6 0x2400584ad0b12 0xda4195872e804f)) (q (w 0x23e419b803110b2 0x242017c00d051a 0x19c062859d0866 0xbc05f827e8073) (w 0x82c05a80390f3a 0xfe4269852b03d2 0x1eb438f89930f02 0x102c001800904e6))) (q (q (w 0x182013c7d1004e 0x13941de81070052 0x264c3c0878f0f7e 0x169430e871f0f5a) (w 0x9c005800308fa 0x1324210400b8e16 0x1ec30e84af003a 0x11f429580b507f2)) (q (w 0x1e7200ec7810006 0x743c7805307ce 0x2d43e7871f0f5a 0x7600187810a56) (w 0x1e2c1548431115d 0x32406085910b2e 0x83c03383bf003a 0xfe42958679041a))))) (q (q (q (q (w 0x1f3c2ad84d3077a 0x264c3c087c70b12 0x2c00187ad0e3e 0x8a005c70b0fa2) (w 0x128c060801503d6 0x11442ef854f00ce 0x17340b78048803b 0x2a011c20f1472)) (q (w 0x48c29740278b1a 0x193430585450862 0xb1c3eb83bd077e 0x4c11784530cde) (w 0x2d4106820f0a9e 0x14ac00785df00f6 0x10c2608451092a 0xa6001858b09da))) (q (q (w 0xaa4011402f80ae 0x1f5c3e5879303ea 0x11442ef854f0f72 0x19c007802f0086) (w 0x9cc01484950a56 0x2c2c584c1004e 0x162c3c280030012 0x1514015400f8016)) (q (w 0x1f9421c40238a8e 0x55c011844d10ee 0x153c2698187052e 0x1ec05a85df077e) (w 0x12542958451077a 0x162c3dc8c4b0462 0x2a3c25680030086 0x3c013800b0012)))) (q (q (q (w 0xc0c106801c8047 0x12543da87c90f86 0x177c021854f0a56 0xfc000401d88a2) (w 0x83c060801503d6 0x1f2c18184a3041a 0x742c587c50f72 0x1254295854f00ce)) (q (w 0x177c30282730086 0xc229866f08a2 0x2c0048023151e 0x2a000c027001e) (w 0x600087110b16 0x2a0a005c00900ee 0x4c48c84a1045e 0x41c05a806d1516))) (q (q (w 0xfe42d2866f00f6 0x24005847d08a6 0x220c036400f8002 0x4004800f0066) (w 0x3e0048001059e 0x4e036896d02c1 0x1f441178455027d 0x1abc064853114be)) (q (w 0xf142128561024e 0x1b4099843702c2 0x19e4337871f0026 0xc007855b08a6) (w 0x2e00580090002 0x162c50c801b0d0d 0x24000800b0006 0x6000800900da)))))) (q (q (q (q (q (w 0x600088970e16 0x4b4000400998ae 0x1cd2000c009112e 0x15bc3ce4009912a) (w 0x278c000400b906e 0x4e06681c0801f 0x83445285c101d5 0xefc33b831b0d5e)) (q (w 0x26243e7874f0982 0x1e0430286790e3e 0xc228855b0082 0x8d200ac2150002) (w 0x2084171879d045e 0x2bdc12d86350c3e 0x230c03d8093153a 0x400180151406))) (q (q (w 0x20dc0f04015842a 0x1c7c3c087ad0f3a 0x104449187e28037 0x2c41b834b153a) (w 0x33c066801b1312 0x40018015016a 0x280c004400b842a 0x260058001013e)) (q (w 0x33406780b50035 0x1b200ac0010012 0x24067801502c2 0x3a004c0010016) (w 0x4004800b8026 0x1042007c58d0013 0x2c6403985850872 0x562c580088027)))) (q (q (q (w 0x6e00088a50869 0x2254553807b0089 0x2c6200ecb19153a 0x5400e4023954e) (w 0x3c00480010036 0x28407d86f88037 0x2a7457c8330803b 0x6c00e858b0046)) (q (w 0x240008003001e 0x225400a8b18801f 0x3e0078001013e 0x3e00788b70001) (w 0x16342c580230025 0x4004800f019e 0x5402c8a9c802b 0x33c06680b50012))) (q (q (w 0x2004c001001e 0x152004c0090cfa 0x24000800f019e 0x2400580008013) (w 0x1ec05a82268003 0x7940018489020e 0x79400180430002 0x138c35440098002)) (q (w 0x12a411882fd02c6 0x3e24a80028017 0x114200ac0010021 0x6a4092401b8042) (w 0x5200ec0010952 0x162c3c040238b16 0x3044011868d001e 0x1d4c04186d6801f))))) (q (q (q (q (w 0x30443c28003092a 0x2972007c617001e 0x304423e85a50012 0x16940048711001e) (w 0x3e608800f08fa 0x912004c51d0011 0x27c11340238002 0x1e72013c001019e)) (q (w 0x33c4754029910a 0x1eb438f83710052 0x2be43c0874f0da2 0x85400a8a9d0ce2) (w 0x70a014c00f0006 0x9f403f815101aa 0x8343e2816b0502 0xa7c2c082ab0876))) (q (q (w 0x17c400280010006 0xae229865108a2 0x1b5a017c58d0051 0x162c011802b8056) (w 0x33c0fd4033946a 0xe400280128073 0xbc01980010b16 0x1f12002c00f0052)) (q (w 0xfd412f83650c8e 0x1cb410687850726 0x23dc437844d0d02 0x19442ad86410fae) (w 0x1b5a009c00308a6 0x162c00987d70096 0x2a7457c8671146a 0xa4017825b000a)))) (q (q (q (w 0x4e1b883b4800b 0x9e0028027001d 0x98427d8ad70b05 0xaf4142820504da) (w 0x27c08b828f02ee 0x95c2c480150296 0x400280ff001e 0x6542a64029804e)) (q (w 0x28c08b828f17ee 0x400280ff001e 0x156c3208130805f 0x3c1158029005e) (w 0x9c000800501fe 0x4003400f8fa2 0x16002800f0b16 0xf34054819702c5))) (q (q (w 0x3e1aa86910bc6 0x1144437801f07f1 0x129c2b9401f8006 0x72c02587ce804f) (w 0x1942c58015153a 0x141d481e5146a 0xa62c586d10002 0xa40018a0b063d)) (q (w 0x41d481e504b6 0x1a2014c00500ca 0x96c001858b0026 0xea40f2802900ca) (w 0xac009c001000a 0x1c40e1402b8052 0x111c3d2871b026a 0xc0138087085e))))))))) (q (q (q (q (q (q (w 0xac54e86d70002 0x23dc437820d041e 0x794032825b0fae 0x4c00080050752) (w 0x4c3a980290006 0x400283a903ca 0x843be40058ce2 0xc0008451092a)) (q (w 0x400d80028027 0x17843f488b08037 0x1c2c4c989c10f7e 0x71c14c89ec8043) (w 0xc2c2488309094a 0x8404785e1075e 0x1c7c3c0844f0f5a 0xc000870b1326))) (q (q (w 0x9e00083988043 0xa654e808f0025 0x66c05987f1028d 0x2a4c0bd8737033e) (w 0x694018816303c6 0x3bc0618211123e 0x1400084a90046 0x2572006c58f001a)) (q (w 0xf8c013847508e6 0x2a72013c0050002 0x34013874f0042 0x25b427682150b1e) (w 0x23c24a8782801b 0xce431781be8043 0xa84215886b03e6 0x16340018021011e)))) (q (q (q (w 0x2a7430b80010952 0x88a010c00d0046 0x1a6c005801907c2 0x26ac01087430782) (w 0x425480230186 0x2e006858d000a 0x148c105835f0669 0x14fc2ae815909d2)) (q (w 0x39c05a81a301a2 0xcac361843d0d7a 0x1400083e30136 0x66001858d0b16) (w 0x162c00c80290ea5 0x162c388800d0016 0x123a005c96d001a 0x407f80050132))) (q (q (w 0x4943f28478801b 0x4006858f04ae 0xcb46234019800a 0x77422a816904de) (w 0x2fc287818b0a0a 0x6b415882271672 0x7409280990fca 0x2c00c858b0b1a)) (q (w 0x2a72005c0050002 0x1d3c00cc98904ee 0xc000870b0022 0x84c0924011842a) (w 0x4412b80050002 0x342c7401d8002 0x162c006c011003a 0x762c6800c8023))))) (q (q (q (q (w 0x8c54e808f0175 0x443a980110006 0x8440d800e8043 0x2c00084a90462) (w 0x5440e1400b801a 0x5ac267884f0966 0x83410787c5001f 0x16a447b85a10112)) (q (w 0x1f5c15084530026 0x443a980010006 0xdfa009c01d0016 0x7c03d803506a6) (w 0x400287d70542 0x4c00e80110ea6 0x23c00d87c48027 0x2c0098a9d0ea6))) (q (q (w 0x2e00887110022 0x2c003c58b000d 0x315a005c001001a 0x318c005800d8b16) (w 0x5400c400b8016 0x1d3c03280010006 0x5c2d440118b16 0x12541fc878317fa)) (q (w 0x1502009c4530b42 0x400980b9016a 0x56008800300ca 0x1400a80e10fe5) (w 0x660098002802b 0x6401282a104ed 0x2a7404783f9006e 0x1940008003002a)))) (q (q (q (w 0xea00ac0110ea6 0x168c2a780890c36 0x102c1af878508fe 0xc4a185a50026) (w 0x4400a84c100ca 0x19dc35a400b8016 0x562ad85fd0fae 0x194001800b1432)) (q (w 0xb4009400b8022 0xc0058a9d011e 0x443a9801100ca 0x4e00b83f88017) (w 0x1684000800f0005 0x83c00980890f8a 0xa842d48829041a 0x16842ad85fd0fae))) (q (q (w 0x2c001801108a6 0x185c008875300ca 0x2600180090017 0x2400080070e15) (w 0x318c00680078016 0x2a9c0024007800e 0xc10a8111000e 0xc55380148013)) (q (w 0x162c2c68a35000a 0x1f32001c0070012 0x14001811b036e 0x16e40c54003800e) (w 0x2ac4d0814b0956 0x2a9c0c18a2317ea 0xad40b180f30476 0x57c06780cd052e)))))) (q (w 0x25408b8227051e 0x4003800301fe 0xa 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h48 h55 h56 h59 h61 h62 h67 h95 h96 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3617⟩,⟨Z516,(R Z1366 u59 59),(R Z2378 u112 112),Z3868⟩,⟨Z726,(R u63 (R u32 Z1562 32) 63),(R (R Z2747 u119 119) u125 125),Z3971⟩,⟨(R u67 Z962 67),Z1886,Z3222,(R Z4110 u56 56)⟩⟩,⟨⟨(R u1 Z205 1),Z1218,(R (R Z2221 u111 111) u123 123),Z3696⟩,⟨(R u67 Z556 67),(R u32 Z1401 32),Z2488,Z3906⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1668 1) 34),(R u128 Z2903 128),Z4011⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z3333,Z4131⟩⟩,⟨⟨Z316,Z1259,Z2258,Z3758⟩,⟨Z631,Z1452,Z2594,Z3924⟩,⟨Z808,(R Z1768 u3 3),(R (R Z2964 u123 123) u125 125),Z4034⟩,⟨(R (R Z1072 u69 69) u81 81),(R u48 (R u40 Z2020 40) 48),Z3488,Z4155⟩⟩,⟨⟨(R Z404 u104 104),(R u82 Z1316 82),Z2329,Z3813⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),Z2679,Z3949⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1811 34) 40),(R (R Z3092 u59 59) u64 64),Z4060⟩,⟨(R u82 Z1115 82),Z2096,Z3546,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1181 u95 95) u119 119),Z2166,Z3632⟩,⟨Z524,Z1381,(R u63 (R u48 Z2390 48) 63),Z3882⟩,⟨Z749,(R u63 Z1572 63),Z2753,Z3976⟩,⟨(R u18 Z972 18),(R (R Z1903 u69 69) u97 97),(R u128 (R u127 Z3291 127) 128),Z4116⟩⟩,⟨⟨(R u1 Z212 1),(R Z1232 u96 96),(R u48 Z2228 48),Z3716⟩,⟨Z590,(R u32 Z1407 32),Z2525,Z3911⟩,⟨(R u32 Z785 32),(R u34 (R Z1729 u2 2) 34),Z2932,Z4018⟩,⟨Z1032,Z1958,Z3341,Z4143⟩⟩,⟨⟨(R u67 Z333 67),Z1268,Z2276,Z3764⟩,⟨Z637,(R Z1469 u61 61),(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨(R (R Z828 u96 96) u112 112),(R u67 Z1779 67),(R Z2990 u62 62),Z4042⟩,⟨(R u18 Z1081 18),Z2067,Z3495,Z4160⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1325 82),(R u48 Z2342 48),Z3830⟩,⟨Z704,(R u32 Z1503 32),Z2697,Z3955⟩,⟨Z926,(R u98 Z1840 98),(R u128 Z3109 128),Z4083⟩,⟨Z1129,(R (R Z2115 u73 73) u97 97),Z3572,Z1129⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u32 Z1190 32),(R Z2191 u59 59),Z3642⟩,⟨(R Z536 u3 3),(R Z1391 u123 123),(R u63 Z2398 63),Z3886⟩,⟨(R Z772 u111 111),(R u32 Z1620 32),Z2787,(R Z3980 u62 62)⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z3317,Z4122⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1236,(R u48 Z2235 48),Z3733⟩,⟨Z615,Z1423,(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨(R u48 Z790 48),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z4026⟩,⟨Z1043,Z1997,Z3439,Z4147⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1286 u73 73) u81 81),(R Z2300 u61 61),Z3787⟩,⟨Z654,Z1478,(R (R Z2645 u119 119) u123 123),(R Z3936 u56 56)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,Z2995,Z4048⟩,⟨(R u18 Z1089 18),Z2077,Z3505,(R (R Z4164 u56 56) u62 62)⟩⟩,⟨⟨(R u1 Z426 1),Z1337,Z2362,Z3847⟩,⟨Z715,Z1532,(R (R Z2721 u55 55) u61 61),(R Z3960 u62 62)⟩,⟨Z948,Z1854,(R u128 Z3115 128),Z4099⟩,⟨Z1141,(R u34 Z2131 34),Z3579,Z1141⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1211,Z2200,Z3670⟩,⟨(R u67 Z546 67),(R u32 Z1395 32),(R u48 Z2448 48),Z3900⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u32 Z1630 32) u64 64),Z2802,Z3997⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z3324,Z4127⟩⟩,⟨⟨Z309,Z1247,(R u48 Z2242 48),Z3739⟩,⟨Z621,Z1430,(R u98 (R u82 Z2577 82) 98),Z3919⟩,⟨(R u48 (R u32 Z796 32) 48),Z1746,Z2958,(R Z4030 u56 56)⟩,⟨Z1053,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3463,(R Z4151 u62 62)⟩⟩,⟨⟨Z400,(R u18 Z1299 18),(R Z2324 u111 111),Z3800⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1495 u95 95) u125 125),Z2656,Z3940⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1800 34) 40),Z3015,Z4055⟩,⟨(R u82 Z1108 82),Z2088,Z3539,(R u82 Z1108 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1349,Z2374,Z3858⟩,⟨Z721,Z1536,Z2732,Z3965⟩,⟨Z952,Z1874,(R u128 Z3215 128),Z4106⟩,⟨(R Z1155 u55 55),(R u98 Z2148 98),Z3602,(R Z1155 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z1178 u119 119),(R u98 Z2158 98),Z3618⟩,⟨Z518,(R Z1367 u59 59),(R Z2379 u112 112),Z3875⟩,⟨Z735,(R u63 (R u32 Z1563 32) 63),(R (R Z2748 u119 119) u125 125),Z3973⟩,⟨(R u67 Z963 67),Z1892,(R Z3228 u125 125),Z4112⟩⟩,⟨⟨(R u1 Z206 1),Z1224,(R (R Z2222 u111 111) u123 123),Z3697⟩,⟨Z557,Z1403,Z2499,Z3907⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R (R Z2908 u104 104) u119 119),Z4013⟩,⟨Z1023,(R u98 Z1949 98),Z3335,(R Z4132 u62 62)⟩⟩,⟨⟨Z320,Z1260,Z2259,Z3760⟩,⟨Z632,Z1453,(R (R Z2615 u55 55) u59 59),Z3926⟩,⟨Z814,(R Z1769 u3 3),Z2965,Z4038⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R u40 Z2034 40) u56 56),Z3489,Z4156⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1319 82),(R u48 Z2330 48),Z3816⟩,⟨Z695,Z1500,Z2680,Z3951⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),(R Z4061 u56 56)⟩,⟨(R u82 Z1119 82),Z2102,Z3553,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1182,Z2170,Z3635⟩,⟨Z525,(R Z1388 u95 95),(R u63 (R u48 Z2392 48) 63),Z3883⟩,⟨Z750,(R u63 Z1573 63),(R (R Z2779 u56 56) u62 62),(R Z3977 u56 56)⟩,⟨(R u18 Z981 18),Z1905,(R u128 (R u127 Z3292 127) 128),Z4117⟩⟩,⟨⟨Z287,(R Z1233 u96 96),(R u48 Z2229 48),Z3719⟩,⟨Z610,(R u32 Z1411 32),(R (R Z2537 u81 81) u97 97),Z3912⟩,⟨(R u48 Z786 48),(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z4022⟩,⟨Z1037,(R u40 Z1962 40),Z3424,Z4144⟩⟩,⟨⟨Z334,Z1274,Z2283,Z3765⟩,⟨Z638,(R Z1470 u61 61),(R (R Z2642 u119 119) u123 123),Z3932⟩,⟨(R (R Z829 u96 96) u112 112),Z1780,(R Z2991 u62 62),Z4044⟩,⟨(R u18 Z1083 18),Z2070,Z3496,(R Z4161 u62 62)⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1328 82),(R u48 Z2344 48),Z3833⟩,⟨Z705,(R u32 Z1512 32),Z2699,Z3956⟩,⟨Z935,(R u98 Z1841 98),(R u128 Z3110 128),Z4093⟩,⟨Z1130,(R u34 Z2119 34),Z3574,Z1130⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u32 Z1196 32),(R Z2193 u59 59),Z3644⟩,⟨(R u67 Z543 67),(R (R Z1392 u95 95) u123 123),(R u63 Z2401 63),Z3895⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1623 32),Z2788,Z3981⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1916 34) 40),Z3318,(R Z4123 u62 62)⟩⟩,⟨⟨Z300,Z1239,(R u48 Z2236 48),Z3735⟩,⟨Z616,Z1424,(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨(R u32 Z791 32),(R u98 Z1740 98),Z2946,Z4027⟩,⟨Z1046,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3456,Z4148⟩⟩,⟨⟨(R u67 Z345 67),(R u18 Z1290 18),(R Z2302 u61 61),Z3789⟩,⟨Z660,Z1479,(R (R Z2646 u119 119) u123 123),Z3937⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1790 67),Z2997,(R Z4049 u62 62)⟩,⟨(R u18 Z1094 18),Z2080,Z3521,Z4165⟩⟩,⟨⟨Z497,Z1341,Z2363,Z3848⟩,⟨Z718,Z1533,(R (R Z2722 u55 55) u61 61),Z3961⟩,⟨(R u67 Z949 67),Z1866,(R u128 Z3116 128),(R Z4101 u62 62)⟩,⟨(R Z1151 u55 55),(R u34 Z2132 34),Z3589,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1212,Z2211,Z3684⟩,⟨(R u67 Z547 67),Z1398,(R u48 (R u40 Z2450 40) 48),Z3901⟩,⟨Z777,(R (R u32 Z1631 32) u64 64),Z2804,Z4005⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z3325,Z4128⟩⟩,⟨⟨Z310,Z1248,Z2252,Z3741⟩,⟨Z622,(R Z1442 u96 96),(R u98 (R u82 Z2583 82) 98),Z3920⟩,⟨(R u48 (R u32 Z797 32) 48),Z1751,(R (R Z2959 u123 123) u125 125),Z4031⟩,⟨Z1058,(R (R Z2010 u111 111) u119 119),Z3464,(R Z4152 u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1302 18),(R (R Z2325 u111 111) u125 125),Z3803⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1496 u95 95) u125 125),(R Z2670 u56 56),Z3943⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),Z3016,Z4057⟩,⟨(R u82 Z1109 82),Z2089,Z3540,(R u82 Z1109 82)⟩⟩,⟨⟨Z512,Z1355,Z2375,Z3860⟩,⟨Z722,(R Z1548 u96 96),Z2733,Z3967⟩,⟨(R u67 Z953 67),Z1875,(R u128 Z3216 128),Z4107⟩,⟨Z1156,(R u98 Z2151 98),Z3613,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3619⟩,⟨Z519,Z1369,(R u63 (R u48 Z2385 48) 63),Z3880⟩,⟨Z747,(R u63 Z1569 63),(R (R Z2750 u119 119) u125 125),Z3974⟩,⟨Z970,(R (R Z1900 u69 69) u97 97),(R u63 Z3246 63),(R Z4113 u62 62)⟩⟩,⟨⟨(R u1 Z207 1),Z1227,Z2223,Z3703⟩,⟨(R u67 Z558 67),Z1404,Z2511,Z3908⟩,⟨(R u32 Z783 32),(R u34 Z1720 34),Z2912,(R Z4015 u62 62)⟩,⟨Z1025,(R u98 Z1950 98),Z3337,Z4141⟩⟩,⟨⟨(R u67 Z331 67),Z1262,(R Z2270 u112 112),Z3762⟩,⟨Z633,Z1455,(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1770 u3 3),Z2968,Z4039⟩,⟨Z1076,Z2064,Z3491,(R Z4157 u62 62)⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1322 82),(R u48 Z2331 48),Z3817⟩,⟨Z700,(R u32 Z1501 32),Z2682,Z3953⟩,⟨Z917,(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),Z4063⟩,⟨(R u82 Z1120 82),(R (R Z2112 u73 73) u97 97),Z3559,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u32 Z1184 32),Z2172,Z3639⟩,⟨Z528,(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3884⟩,⟨Z755,(R u32 Z1617 32),Z2782,Z3978⟩,⟨(R u18 Z982 18),(R u40 (R u34 Z1906 34) 40),(R u128 (R u127 Z3295 127) 128),Z4118⟩⟩,⟨⟨Z288,(R Z1234 u96 96),(R u48 Z2230 48),Z3722⟩,⟨Z612,(R u32 Z1412 32),(R (R Z2538 u81 81) u97 97),Z3913⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z4023⟩,⟨Z1038,(R u40 Z1965 40),Z3434,(R Z4145 u56 56)⟩⟩,⟨⟨Z335,(R (R Z1282 u73 73) u81 81),(R Z2297 u61 61),Z3773⟩,⟨Z647,(R Z1471 u61 61),(R Z2643 u119 119),Z3934⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1781 67),Z2992,Z4045⟩,⟨(R u18 Z1087 18),Z2074,Z3498,(R Z4162 u56 56)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1329 82),(R Z2354 u62 62),Z3835⟩,⟨Z706,(R u32 Z1514 32),Z2700,(R Z3957 u56 56)⟩,⟨(R Z940 u3 3),(R Z1850 u104 104),Z3113,(R Z4095 u56 56)⟩,⟨Z1132,(R u34 Z2122 34),Z3575,Z1132⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u32 Z1199 32),(R Z2195 u59 59),Z3651⟩,⟨Z544,(R (R Z1393 u95 95) u123 123),(R u63 Z2402 63),Z3896⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u32 Z1628 32) u64 64),Z2789,Z3985⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1917 34) 40),Z3319,Z4125⟩⟩,⟨⟨Z302,Z1242,(R u48 Z2240 48),Z3737⟩,⟨Z618,Z1428,(R u34 (R u18 Z2560 18) 34),(R Z3917 u62 62)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1742 98),Z2947,Z4028⟩,⟨Z1048,(R (R Z2006 u104 104) u111 111),Z3460,Z4149⟩⟩,⟨⟨Z346,(R u18 Z1293 18),Z2320,Z3794⟩,⟨(R (R Z665 u69 69) u73 73),Z1481,Z2647,Z3938⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1791 67),Z2998,Z4053⟩,⟨(R u82 Z1103 82),Z2083,Z3524,(R Z4166 u62 62)⟩⟩,⟨⟨Z498,Z1343,Z2364,Z3849⟩,⟨Z719,Z1534,(R (R Z2724 u55 55) u61 61),Z3963⟩,⟨Z950,Z1867,Z3117,Z4103⟩,⟨(R Z1153 u55 55),(R u34 Z2134 34),Z3591,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨Z184,Z1214,(R (R Z2217 u111 111) u123 123),Z3686⟩,⟨Z548,(R u32 Z1399 32),(R u48 (R u40 Z2453 40) 48),Z3902⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z2805,Z4007⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z3327,(R Z4129 u56 56)⟩⟩,⟨⟨Z314,Z1251,Z2253,Z3745⟩,⟨Z628,(R Z1446 u96 96),(R u98 (R u82 Z2586 82) 98),Z3922⟩,⟨Z804,Z1754,(R (R Z2960 u123 123) u125 125),Z4032⟩,⟨Z1064,(R u48 (R u40 Z2013 40) 48),Z3465,Z4153⟩⟩,⟨⟨(R Z402 u104 104),(R u18 Z1305 18),(R (R Z2326 u111 111) u125 125),Z3806⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),(R Z2673 u56 56),Z3944⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z3017,Z4058⟩,⟨(R u82 Z1113 82),Z2091,Z3542,(R u82 Z1113 82)⟩⟩,⟨⟨Z513,(R Z1363 u59 59),(R Z2376 u112 112),Z3861⟩,⟨Z723,(R u63 (R u32 Z1557 32) 63),Z2736,Z3969⟩,⟨(R u67 Z960 67),Z1880,(R u128 Z3217 128),Z4108⟩,⟨Z1158,(R u98 Z2152 98),Z3614,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3620⟩,⟨Z522,Z1370,(R u63 (R u48 Z2388 48) 63),Z3881⟩,⟨Z748,(R u63 Z1571 63),(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨(R u18 Z971 18),(R (R Z1901 u69 69) u97 97),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4114⟩⟩,⟨⟨(R u1 Z211 1),(R Z1230 u96 96),(R u48 Z2224 48),Z3706⟩,⟨Z588,(R u32 Z1406 32),Z2513,Z3910⟩,⟨(R u48 Z784 48),(R u34 Z1726 34),Z2922,Z4017⟩,⟨Z1027,(R Z1955 u104 104),Z3339,Z4142⟩⟩,⟨⟨(R u67 Z332 67),Z1265,(R Z2275 u112 112),Z3763⟩,⟨Z634,Z1464,(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨(R (R Z827 u96 96) u112 112),Z1777,Z2969,Z4040⟩,⟨(R u18 Z1077 18),Z2065,Z3493,(R Z4158 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1323 82),(R u48 Z2333 48),Z3823⟩,⟨Z701,(R u32 Z1502 32),Z2696,Z3954⟩,⟨Z922,(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),(R Z4064 u62 62)⟩,⟨(R u82 Z1121 82),(R (R Z2114 u73 73) u97 97),Z3560,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u32 Z1187 32),Z2174,Z3641⟩,⟨Z531,(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3885⟩,⟨(R Z771 u95 95),(R u32 Z1618 32),Z2783,Z3979⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R Z4120 u56 56)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1235,Z2233,Z3724⟩,⟨Z613,(R u32 Z1413 32),(R (R Z2539 u81 81) u97 97),(R Z3914 u56 56)⟩,⟨(R u32 Z789 32),(R u98 Z1737 98),(R (R Z2935 u59 59) u61 61),Z4024⟩,⟨Z1039,(R Z1984 u55 55),Z3437,(R Z4146 u56 56)⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1285 u73 73) u81 81),(R Z2299 u61 61),Z3774⟩,⟨Z648,(R Z1473 u61 61),(R Z2644 u123 123),Z3935⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1782 67),Z2994,(R Z4046 u56 56)⟩,⟨(R u18 Z1088 18),Z2076,Z3500,(R Z4163 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1332 82),Z2361,Z3837⟩,⟨Z713,(R Z1525 u62 62),Z2719,Z3959⟩,⟨(R Z941 u3 3),Z1852,(R u128 Z3114 128),Z4097⟩,⟨Z1135,(R u34 Z2125 34),Z3578,Z1135⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1205 u56 56),(R Z2196 u59 59),Z3665⟩,⟨Z545,Z1394,(R u48 (R u40 Z2446 40) 48),Z3897⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u32 Z1629 32) u64 64),Z2800,Z3993⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1918 34) 40),Z3323,Z4126⟩⟩,⟨⟨Z308,Z1245,(R u48 Z2241 48),Z3738⟩,⟨Z620,Z1429,(R u34 (R u18 Z2561 18) 34),Z3918⟩,⟨(R u32 Z794 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2948,Z4029⟩,⟨Z1051,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3462,Z4150⟩⟩,⟨⟨Z353,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3799⟩,⟨(R (R Z666 u69 69) u73 73),Z1490,Z2655,(R Z3939 u62 62)⟩,⟨(R u82 Z906 82),(R u67 Z1792 67),Z3001,Z4054⟩,⟨(R u82 Z1107 82),Z2086,Z3536,(R Z4167 u62 62)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1344,Z2365,Z3854⟩,⟨Z720,Z1535,(R (R Z2726 u55 55) u61 61),Z3964⟩,⟨(R u67 Z951 67),Z1872,(R Z3121 u123 123),Z4104⟩,⟨(R Z1154 u55 55),(R u98 Z2145 98),Z3596,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨Z185,Z1215,(R (R Z2219 u111 111) u123 123),Z3691⟩,⟨(R u67 Z555 67),(R u32 Z1400 32),(R (R u48 Z2458 48) u64 64),Z3904⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1666 1) 34),Z2898,(R Z4009 u56 56)⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),Z3328,Z4130⟩⟩,⟨⟨Z315,Z1256,Z2257,Z3756⟩,⟨Z630,Z1447,(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨Z805,Z1763,(R (R Z2961 u123 123) u125 125),(R Z4033 u62 62)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u48 (R u40 Z2016 40) 48),Z3467,(R Z4154 u56 56)⟩⟩,⟨⟨(R Z403 u104 104),(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3810⟩,⟨Z690,(R Z1498 u125 125),Z2678,Z3945⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1810 34) 40),Z3071,Z4059⟩,⟨(R u82 Z1114 82),Z2093,Z3543,(R u82 Z1114 82)⟩⟩,⟨⟨Z515,(R Z1364 u59 59),(R Z2377 u112 112),Z3866⟩,⟨Z724,(R u63 (R u32 Z1560 32) 63),Z2745,Z3970⟩,⟨Z961,Z1881,(R u128 Z3218 128),Z4109⟩,⟨(R Z1176 u95 95),(R u98 Z2154 98),Z3616,(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
