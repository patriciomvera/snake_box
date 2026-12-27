import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 132506252353743) (lf 1117027414004367540)) (node (node (lf 5301723147) (lf 136353267253326) (lf 5301723147) (lf 5301723147)) (lf 4094107701) (lf 1117015867118911640) (lf 3440927)) (node (lf 87421443301511) (lf 8389107741) (lf 12987084341976450695200) (lf 3391835)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 1062978719843958954) (lf 10604380190))) (node (node (node (lf 4765048839) (lf 15704809578) (lf 4765048839) (lf 4765048839)) (lf 7181131819) (lf 63227623530515) (lf 14020102025498824769596)) (node (node (lf 927828394254614662) (lf 138553498501216) (lf 927828394254614662) (lf 927828394254614662)) (lf 30239992635415) (lf 120960977617050) (lf 3408175)) (node (lf 12416393367) (lf 4094107681) (lf 133056343859362) (lf 3359079)) (node (lf 10671579287) (lf 1053955576194228362) (lf 132507057627309) (lf 85772107743256))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 352295) (lf 7852433491) (lf 8658034785)) (node (node (lf 3422773267) (lf 16242311282) (lf 3422773267) (lf 3422773267)) (lf 8120639513) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 50029859659787) (lf 1630279) (lf 127008828350631) (lf 3178861)) (node (lf 88521357631633) (lf 15906513101) (lf 1666395641519816754) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 133602945179827) (lf 1843413) (lf 3547567)) (node (lf 99516339658901) (lf 12685107371) (lf 139103053652125) (lf 3293509)) (node (lf 120409073901723) (lf 5436416071) (lf 136905372803241) (lf 3539321)) (node (lf 1368227) (lf 113813078204559) (lf 68727597867093) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 548899) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 123709085556881) (lf 1693423836756607080)) (node (node (lf 5301854223) (lf 126458467762266) (lf 5301854223) (lf 5301854223)) (lf 12416622771) (lf 51133398212635) (lf 3178789)) (node (lf 12282175639) (lf 103916399599773) (lf 15101305041) (lf 3539291)) (node (lf 8117414157133615890572) (lf 120410416455883) (lf 1941613) (lf 12483428410))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 14698586323) (lf 139104127525053)) (node (node (lf 720655664502898824) (lf 16241279077) (lf 720655664502898824) (lf 720655664502898824)) (lf 1396146124410372118) (lf 53332555817045) (lf 3162419)) (node (lf 10805780617) (lf 581699) (lf 893029) (lf 3506535)) (node (lf 1318945) (lf 5436448843) (lf 1135039063399170220) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 138550679928886) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 16443416787) (lf 3187075)) (node (node (lf 12013707411) (lf 138554706460786) (lf 12013707411) (lf 12013707411)) (lf 136901614297257) (lf 123709890977949) (lf 3522875)) (node (lf 85232590831888008332066826) (lf 12027736542807803314182) (lf 127558852591782) (lf 3285391)) (node (lf 123705863954577) (lf 15906480269) (lf 134706483585203) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 15704342595) (lf 86321394720907) (lf 86321394720907)) (lf 133603213631667) (lf 2040033) (lf 3277079)) (node (lf 17044108140563) (lf 12550824107) (lf 9298167940976811278492) (lf 3342667)) (node (lf 8043618171440365453450) (lf 1646791) (lf 1117024664621220008) (lf 3391869)) (node (lf 160535408967714) (lf 114363102445710) (lf 112434676543674628493180980) (lf 102265185058846)))) (node (node (node (node (lf 89070240874630) (lf 14630469667) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 132505178546321) (lf 16712114409)) (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 16443187381) (lf 12765570287955624935450) (lf 3309861)) (node (lf 12282224791) (lf 139100905906333) (lf 123709823778976) (lf 3408225)) (node (lf 17044242358287) (lf 120410282221707) (lf 139104396091627) (lf 15033565280))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 837764100167843978) (lf 133604958691475) (lf 139104060407996)) (node (node (lf 936836693155233928) (lf 16108011622) (lf 936836693155233928) (lf 936836693155233928)) (lf 828762948696850582) (lf 68725718605909) (lf 3359031)) (node (lf 17044376608787) (lf 598083) (lf 57731273482279) (lf 3309929)) (node (lf 2214846489) (lf 6241787981) (lf 16175169744) (lf 119856968712216))) (node (node (node (lf 9597722763) (lf 123157785346106) (lf 9597722763) (lf 9597722763)) (lf 63225475784723) (lf 16443482325) (lf 3285391)) (node (lf 14161207443) (lf 33539064487979) (lf 121510733389981) (lf 3408193)) (node (lf 120407194837147) (lf 15503794375) (lf 1621353597059760200) (lf 3424627)) (node (lf 123705863905425) (lf 44535523139599) (lf 134156727763122) (lf 119857237147676))) (node (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 8929061901273753084066) (lf 2039961) (lf 3162395)) (node (lf 30238247673863) (lf 1548349) (lf 6510338127) (lf 3539279)) (node (lf 85837127663781805736280084) (lf 15638077641) (lf 1630362445917470762) (lf 3383707)) (node (lf 1417385) (lf 53331750412361) (lf 136905641320629) (lf 123155906297886)))) (node (node (node (node (lf 2617368583) (lf 1335397) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 8855446076609906966672) (lf 68727329366109)) (node (node (lf 711647915559436422) (lf 128657893703776) (lf 711647915559436422) (lf 711647915559436422)) (lf 1499191) (lf 121510733373595) (lf 3309863)) (node (lf 10330428900450345598996) (lf 1532063) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 88521357615247) (lf 129206509461643) (lf 139104127639725) (lf 1966224))) (node (node (node (lf 92918464454791) (lf 119858981978166) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 133605361344659) (lf 25636634718)) (node (node (lf 1812111379) (lf 16108044394) (lf 1812111379) (lf 1812111379)) (lf 8120639543) (lf 68725987057741) (lf 3506487)) (node (lf 50031738724379) (lf 1679561) (lf 1612345848116068390) (lf 3441003)) (node (lf 53328528777241) (lf 14832738507) (lf 64329148555347) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 16107651130) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 1728663) (lf 3416479)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 139103322218701) (lf 3547567)) (node (lf 120407060603019) (lf 127007486173319) (lf 132506789404841) (lf 3252619)) (node (lf 319523) (lf 12322848423588720623630) (lf 68727597867123) (lf 128653330300956))) (node (node (node (lf 918828892453707914) (lf 126457662455886) (lf 918828892453707914) (lf 918828892453707914)) (lf 1482805) (lf 16711950537) (lf 3490077)) (node (lf 10256632912558071889926) (lf 68723570860085) (lf 6375989279) (lf 3277139)) (node (lf 103914386186381) (lf 15638012041) (lf 130307900137643) (lf 3506559)) (node (lf 1368103) (lf 114912858316945) (lf 139104933028053) (lf 16107421726))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12215148598) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10847144912192639614982) (lf 123709085573265) (lf 1135041812513849524)) (node (node (lf 2080497671) (lf 138552290541646) (lf 2080497671) (lf 2080497671)) (lf 7852204085) (lf 1794139) (lf 3473695)) (node (lf 100615985504407) (lf 11658900734477227950108) (lf 106390194929471084095471648) (lf 3440987)) (node (lf 8117414157133615939732) (lf 58829174300683) (lf 129758144315562) (lf 1179683))) (node (node (node (lf 9597689991) (lf 1966115) (lf 9597689991) (lf 9597689991)) (lf 7181000715) (lf 63228026183699) (lf 14020102025498287898684)) (node (node (lf 79724190736521) (lf 15435874405) (lf 79724190736521) (lf 79724190736521)) (lf 1396146674501828646) (lf 120960977551514) (lf 3440943)) (node (lf 101715094446217) (lf 499745) (lf 133056612294818) (lf 3408231)) (node (lf 10671579279) (lf 1053962173263995018) (lf 139104127393965) (lf 86871619387416))) (node (node (node (lf 900812294652559497) (lf 16107618358) (lf 900812294652559497) (lf 900812294652559497)) (lf 352271) (lf 7852499029) (lf 1056889)) (node (node (lf 5570256915) (lf 16644964472) (lf 5570256915) (lf 5570256915)) (lf 11511308765289750364184) (lf 123709890978005) (lf 3440955)) (node (lf 50031738740763) (lf 56630151028807) (lf 127558852821190) (lf 3244397)) (node (lf 123705863954589) (lf 14027432077) (lf 1666395641519685682) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 102816485367955) (lf 2040021) (lf 3383707)) (node (lf 117108525703317) (lf 12685107355) (lf 9298167940976811344076) (lf 3342661)) (node (lf 120409073868947) (lf 7047028807) (lf 132506789159081) (lf 3187075)) (node (lf 1400995) (lf 114363102478534) (lf 68727597867061) (lf 10603487262)))) (node (node (node (node (lf 1204363) (lf 1335363) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 132505178579089) (lf 13872528070710125199416)) (node (node (lf 87420906365067) (lf 128657491050586) (lf 87420906365067) (lf 87420906365067)) (lf 12685058227) (lf 50033349713947) (lf 3195173)) (node (lf 10671546515) (lf 139100906021037) (lf 15101304993) (lf 3244381)) (node (lf 1302559) (lf 129206509478091) (lf 68726792478797) (lf 1179715))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 16309199059) (lf 139104597410012)) (node (node (lf 7674566190327676371080) (lf 16643981413) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388631) (lf 53332555817037) (lf 3277107)) (node (lf 12416393353) (lf 614467) (lf 958565) (lf 3539303)) (node (lf 18144022470681) (lf 6241755211) (lf 132506990739664) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 32439284441139) (lf 1810645) (lf 3195139)) (node (node (lf 14161191059) (lf 138555109113976) (lf 14161191059) (lf 14161191059)) (lf 833265998702641304) (lf 139103053766869) (lf 3277117)) (node (lf 85232590957988797898440714) (lf 13893181639) (lf 127008761233574) (lf 3482023)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 133605898215603) (lf 102265050841116))) (node (node (node (lf 95117487743115) (lf 1966147) (lf 95117487743115) (lf 95117487743115)) (lf 133602945163411) (lf 1843353) (lf 3424537)) (node (lf 30238247673875) (lf 12550824091) (lf 9298154428528259072156) (lf 3359055)) (node (lf 8043618172539877081226) (lf 15638012103) (lf 1925227) (lf 3416479)) (node (lf 1384611) (lf 113813011087502) (lf 112434676557187076642734132) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 14631067738) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 132506252353681) (lf 16712016057)) (node (node (lf 113810124972175) (lf 138553095848026) (lf 113810124972175) (lf 113810124972175)) (lf 12685058197) (lf 12765570287405265141786) (lf 3326245)) (node (lf 12282159239) (lf 851282596235411612) (lf 1859683) (lf 3440993)) (node (lf 10551960966121102983190) (lf 129206375243915) (lf 132507057873101) (lf 1179749))) (node (node (node (lf 13356032135) (lf 102266795671606) (lf 13356032135) (lf 13356032135)) (lf 1053944578930204834) (lf 16309248211) (lf 1139544861982818492)) (node (node (lf 936836693155217544) (lf 133056342933606) (lf 936836693155217544) (lf 936836693155217544)) (lf 1515577) (lf 68725718605853) (lf 3408183)) (node (lf 17044376608779) (lf 827469) (lf 56631493189671) (lf 3342697)) (node (lf 53328528793625) (lf 7315628109) (lf 16175136976) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 32439284424723) (lf 14832803989) (lf 3293443)) (node (lf 12013756563) (lf 33539064487963) (lf 139103053766813) (lf 3440961)) (node (lf 102814874558611) (lf 13490512007) (lf 1621361843598295112) (lf 3277173)) (node (lf 1008894837821505688) (lf 52232104534087) (lf 1099011914909499570) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 119860592590926) (lf 112710479126669) (lf 112710479126669)) (lf 8929043885775664726162) (lf 16711950549) (lf 3244315)) (node (lf 30238650327059) (lf 4094124085) (lf 6510338079) (lf 3178833)) (node (lf 85837127663781805736280076) (lf 14027399305) (lf 1630362445917274154) (lf 3408255)) (node (lf 1482921) (lf 1513254010252525640) (lf 139104664576213) (lf 10604027934)))) (node (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 1044936279962468488) (lf 8855446076609906933904) (lf 68727329366077)) (node (node (lf 927820697673220230) (lf 16107962464) (lf 927820697673220230) (lf 927820697673220230)) (lf 31339772796967) (lf 120410684874907) (lf 3162411)) (node (lf 10330428900450345598984) (lf 1499295) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 10805829787) (lf 129207314768011) (lf 130307900154029) (lf 16241524850))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 1089990970819895442) (lf 8658067577)) (node (node (lf 1812127763) (lf 133056611369066) (lf 1812127763) (lf 1812127763)) (lf 66524279136281) (lf 53332555702301) (lf 3522871)) (node (lf 32437673615379) (lf 1745097) (lf 1612345298024710182) (lf 3457387)) (node (lf 6509830173) (lf 15906480331) (lf 64329148424243) (lf 16107372568))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 92484965266054652776169490) (lf 1630359) (lf 3449251)) (node (lf 46732801187861) (lf 1414163272302936090) (lf 123709890863261) (lf 3178821)) (node (lf 120409073885339) (lf 15503777927) (lf 136904835915977) (lf 3375481)) (node (lf 352291) (lf 12322848423588720590862) (lf 66528306159701) (lf 16107405340))) (node (node (node (lf 1171471) (lf 128656685744206) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 15101141145) (lf 3522845)) (node (lf 87421443301523) (lf 68723570860061) (lf 1843297) (lf 3293523)) (node (lf 121508719730843) (lf 1663051) (lf 129207851638955) (lf 3539327)) (node (lf 3691307015) (lf 123709085573321) (lf 139104933028021) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12482723875) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 132505178595473) (lf 1135043461982617780)) (node (node (lf 43432789794823) (lf 123159932829786) (lf 43432789794823) (lf 43432789794823)) (lf 4094074901) (lf 51133398278219) (lf 3490079)) (node (lf 10671562903) (lf 103916399665309) (lf 12987084341976450596896) (lf 3473755)) (node (lf 8117414157133615939724) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 1335440))) (node (node (node (lf 11208302727) (lf 1966243) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 12470404363979179180050) (lf 139104664527069)) (node (node (lf 114908697059469) (lf 15704342629) (lf 114908697059469) (lf 114908697059469)) (lf 1396146674501828630) (lf 120410617757850) (lf 3457327)) (node (lf 10268876937) (lf 466977) (lf 827491) (lf 3424615)) (node (lf 10671546511) (lf 1053962173398212746) (lf 1080994218401956012) (lf 10200834072))) (node (node (node (lf 1138699) (lf 133053121708086) (lf 1138699) (lf 1138699)) (lf 319503) (lf 1745107) (lf 1056865)) (node (node (lf 5570453523) (lf 16913399932) (lf 5570453523) (lf 5570453523)) (lf 136901614297269) (lf 123709890977997) (lf 3473723)) (node (lf 50031738707987) (lf 56630151012359) (lf 127558852821158) (lf 3309933)) (node (lf 88521357598865) (lf 15906611405) (lf 1666395090623021106) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213615283) (lf 1745049) (lf 3178765)) (node (lf 954862087250813074) (lf 103916399648939) (lf 8265136760400524181660) (lf 3211591)) (node (lf 120409073868939) (lf 7047094345) (lf 1080992019110232232) (lf 3219847)) (node (lf 1466531) (lf 936862535504150670) (lf 66528305913909) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 13825064995) (lf 1335435) (lf 1335435)) (lf 819747502366670982) (lf 132506252353737) (lf 1693423836756607032)) (node (node (lf 113809185431691) (lf 16107913306) (lf 113809185431691) (lf 113809185431691)) (lf 16443154611) (lf 12765570287955625001034) (lf 3227941)) (node (lf 12282159251) (lf 139100906021021) (lf 123709890896033) (lf 3318163)) (node (lf 18144022454295) (lf 113813212455051) (lf 1639370194860933196) (lf 13825605710))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 14295916691) (lf 139104597409980)) (node (node (lf 936828446616682632) (lf 16912449637) (lf 936828446616682632) (lf 936828446616682632)) (lf 100617327796375) (lf 68725987057755) (lf 3309875)) (node (lf 6789122479188201341064) (lf 680003) (lf 1892455) (lf 3178857)) (node (lf 2214846493) (lf 7315497035) (lf 16175169768) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 2007253) (lf 3227907)) (node (lf 10403111059) (lf 1116994424494424216) (lf 121510733455517) (lf 3350935)) (node (lf 87421711769747) (lf 127007486189767) (lf 1908841) (lf 3359091)) (node (lf 123705863938201) (lf 1695823) (lf 134156727894226) (lf 10469531676))) (node (node (node (lf 112709673787531) (lf 16241279043) (lf 112709673787531) (lf 112709673787531)) (lf 133603213598867) (lf 2040009) (lf 3490073)) (node (lf 17044108140551) (lf 12550758555) (lf 9298167940976408625308) (lf 3457359)) (node (lf 1286173) (lf 13490512009) (lf 59930564976683) (lf 3539325)) (node (lf 1417379) (lf 1712209) (lf 139104933028083) (lf 113260301500446)))) (node (node (node (node (lf 1006706695) (lf 15033172003) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 8855446076609906966728) (lf 136905574121656)) (node (node (lf 113810124955787) (lf 15033213024) (lf 113810124955787) (lf 113810124955787)) (lf 16443220149) (lf 121510733439179) (lf 3162407)) (node (lf 6715326495144419672198) (lf 1135011022429913260) (lf 63229100089443) (lf 3490145)) (node (lf 10551960966121102983182) (lf 129207314800843) (lf 132507057873069) (lf 15436218470))) (node (node (node (lf 7305658333200028598407) (lf 12214362166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992683) (lf 14698569875) (lf 1139544861982818492)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 3825655861) (lf 68725987057749) (lf 3424567)) (node (lf 32437673631771) (lf 827477) (lf 1612345848116297798) (lf 3359083)) (node (lf 6509830175) (lf 7315496973) (lf 132506990739664) (lf 10201374744))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 63225878470707) (lf 16443416725) (lf 3326211)) (node (lf 14161240211) (lf 32439015923739) (lf 139103322218709) (lf 3506497)) (node (lf 120407060603027) (lf 15503843527) (lf 136905372803303) (lf 3309941)) (node (lf 1008894837821472912) (lf 43435743043599) (lf 133605831098546) (lf 10469810204))) (node (node (node (lf 112711552868493) (lf 123159127523406) (lf 112711552868493) (lf 112711552868493)) (lf 8929061900174174208146) (lf 15101239449) (lf 3293467)) (node (lf 30238650327047) (lf 4094124061) (lf 6376087631) (lf 3260753)) (node (lf 85837127663781805736230924) (lf 1908937) (lf 1630361895557480490) (lf 3441023)) (node (lf 1482925) (lf 123709085573325) (lf 139104664576181) (lf 126454441230366)))) (node (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 1728595) (lf 14020102025498824900700)) (node (node (lf 927828394321764490) (lf 133055940280416) (lf 927828394321764490) (lf 927828394321764490)) (lf 31339772796951) (lf 120960977617098) (lf 3309867)) (node (lf 84122774184073) (lf 12483739806) (lf 133606435250403) (lf 3309923)) (node (lf 10805829783) (lf 1053962173398221003) (lf 139104396091597) (lf 16644178040))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 1744981) (lf 8658067553)) (node (node (lf 3422740499) (lf 136355146301546) (lf 3422740499) (lf 3422740499)) (lf 3825639449) (lf 68725987057693) (lf 3211577)) (node (lf 50029859659795) (lf 1745101) (lf 128108608643271) (lf 3506539)) (node (lf 6509830169) (lf 13758980237) (lf 63228563054643) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 14161600663) (lf 3482023)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 139103322218653) (lf 3227973)) (node (lf 120407194820755) (lf 1035941177416278150) (lf 136904835915945) (lf 3424633)) (node (lf 417827) (lf 12322848423038629232654) (lf 66528306159669) (lf 133051376877596))) (node (node (node (lf 2080497675) (lf 16107814990) (lf 2080497675) (lf 2080497675)) (lf 4094074931) (lf 16711950489) (lf 3359007)) (node (lf 100615582834835) (lf 4094074909) (lf 53332555735073) (lf 3342675)) (node (lf 121508719730829) (lf 50033081294923) (lf 129758144512202) (lf 10201727000)) (node (lf 6912663591) (lf 132505178595529) (lf 139104664330421) (lf 136350046027806))))) (node (node (node (node (node (lf 1204359) (lf 12483584058) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 132506252353741) (lf 2039929)) (node (node (lf 5301723143) (lf 14630559834) (lf 5301723143) (lf 5301723143)) (lf 7852236853) (lf 51133398278171) (lf 3522847)) (node (lf 10268893319) (lf 139100906021045) (lf 12987084341976316379168) (lf 3490139)) (node (lf 8117414155484147122316) (lf 99740291233316286277107722) (lf 129207784521898) (lf 12214992950))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 10994736881380117200906) (lf 12470512450370236071954) (lf 139104664395965)) (node (node (lf 114908697059465) (lf 1966181) (lf 114908697059465) (lf 114908697059465)) (lf 1396146674501730326) (lf 1810525) (lf 3522863)) (node (lf 12416393365) (lf 1441222253529727008) (lf 860261) (lf 3457383)) (node (lf 720663361889681550) (lf 1679437) (lf 1135037413930401964) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 166029074677774) (lf 14832804051) (lf 3162371)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 101717107875993) (lf 139103322218715) (lf 3506491)) (node (lf 50031738707979) (lf 12027628456416746422278) (lf 1044962122311188646) (lf 3342701)) (node (lf 123705863954585) (lf 14832738445) (lf 134706483716307) (lf 10940022812))) (node (node (node (lf 147339658502154) (lf 15435874371) (lf 147339658502154) (lf 147339658502154)) (lf 133602810945683) (lf 1843401) (lf 3211543)) (node (lf 1237015) (lf 103916399648923) (lf 9298167940976811344028) (lf 3293515)) (node (lf 6862900449933387776138) (lf 14027399367) (lf 1117020816129196200) (lf 3375485)) (node (lf 1859747) (lf 114363102478478) (lf 112434528969722038816768052) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 123709085524113) (lf 1693423836756508728)) (node (node (lf 87420906365063) (lf 133055537627226) (lf 87420906365063) (lf 87420906365063)) (lf 12685090997) (lf 12765570287955625000986) (lf 3260709)) (node (lf 10671546503) (lf 139100905971869) (lf 15101206689) (lf 3375457)) (node (lf 18144022421519) (lf 129207314784459) (lf 1639378441399468108) (lf 14630912090))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 133605361361107) (lf 139104597278908)) (node (node (lf 936836693155233932) (lf 128658296356966) (lf 936836693155233932) (lf 936836693155233932)) (lf 12282290327) (lf 53332555816989) (lf 3326259)) (node (lf 1269787) (lf 811075) (lf 57731273482311) (lf 3211625)) (node (lf 53328528793629) (lf 5167996941) (lf 132506990739664) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 1745045) (lf 3260675)) (node (lf 12013723795) (lf 1531963) (lf 139103053766861) (lf 3375425)) (node (lf 87421711769739) (lf 113812943986823) (lf 66527500755017) (lf 3391859)) (node (lf 123705863938193) (lf 44535523139655) (lf 134156727894194) (lf 113260167282716))) (node (node (node (lf 112710479093899) (lf 16643981379) (lf 112710479093899) (lf 112710479093899)) (lf 6863008549520194945170) (lf 1646745) (lf 3522841)) (node (lf 30238650343447) (lf 846779546229620890) (lf 6510338139) (lf 3490127)) (node (lf 51131384569877) (lf 1712329) (lf 1630362445917470794) (lf 3359103)) (node (lf 1482915) (lf 53331750412365) (lf 136905641320661) (lf 119857371365406)))) (node (node (node (node (lf 1543626759) (lf 15033720928) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 8265082710607389065360) (lf 2072701)) (node (node (lf 113810124955783) (lf 126458870415456) (lf 113810124955783) (lf 113810124955783)) (lf 16443154581) (lf 121510733439131) (lf 3211559)) (node (lf 1253401) (lf 1532087) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 10551960966121102950414) (lf 120410416439435) (lf 139104127639757) (lf 15704653930))) (node (node (node (lf 84122371432583) (lf 113261912113206) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 16309182611) (lf 1056863)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 3825655833) (lf 53332555767837) (lf 3473719)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3391851)) (node (lf 2214830105) (lf 14027432139) (lf 1990771) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 63225610002451) (lf 1728711) (lf 3350935)) (node (lf 14161436819) (lf 1414163272303001642) (lf 123709890928797) (lf 3522881)) (node (lf 102814874558603) (lf 13893165191) (lf 132506789404873) (lf 3342709)) (node (lf 1335331) (lf 12322848423588720623686) (lf 2007157) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 13825253454) (lf 112711552966797) (lf 112711552966797)) (lf 8929061901273685835922) (lf 16711852185) (lf 3391773)) (node (lf 10256524826167014998022) (lf 8389107771) (lf 6376087583) (lf 3162451)) (node (lf 103914654638235) (lf 1646729) (lf 130307900334283) (lf 3473791)) (node (lf 98967590600866) (lf 132505178595533) (lf 134706483601589) (lf 128653464518686)))) (node (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 3959775243) (lf 63228026200147) (lf 14020102025498824900668)) (node (node (lf 927828394321764486) (lf 136354475212896) (lf 927828394321764486) (lf 927828394321764486)) (lf 31339772698647) (lf 990912328639266970) (lf 3359023)) (node (lf 10268893321) (lf 499769) (lf 128658297348258) (lf 3342691)) (node (lf 10805829775) (lf 981897982156300426) (lf 139104396091565) (lf 16912613500))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 1062952877763674252) (lf 6241820755) (lf 1056893)) (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 8120639541) (lf 68725718491165) (lf 3359035)) (node (lf 32437673615371) (lf 14228750536) (lf 128108608643239) (lf 3539307)) (node (lf 88521357631641) (lf 14832771277) (lf 1666395641519816786) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 92487031319405306755432466) (lf 14094483606) (lf 3514795)) (node (lf 117108525670547) (lf 12685107379) (lf 139103053717661) (lf 3260741)) (node (lf 120407194820747) (lf 1646665) (lf 136905372803273) (lf 3449251)) (node (lf 811043) (lf 114912858300615) (lf 68727329415221) (lf 136349911810076))) (node (node (node (lf 43432789794827) (lf 133054732320846) (lf 43432789794827) (lf 43432789794827)) (lf 7852171315) (lf 16711753881) (lf 3408159)) (node (lf 10268893331) (lf 8389107765) (lf 12987084341976450695248) (lf 3359067)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 129758144512170) (lf 10470162460)) (node (lf 6912532487) (lf 114912858284177) (lf 1135043461982863540) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2336194832f0a69 0x233e0ec81df0a6d 0xf9a468c36f067d 0x1c82469c3eb06ce) (w 0x1dc433e47218ee2 0x64c46bc6cf11ab 0x236e0a1819291b3 0xf9a46ec05b0131)) (q (w 0x198436b48df87f2 0x23863af875c8daf 0x50c42848e38da6 0x239e28e854291cb) (w 0x1a7a474c46f067d 0x1d7c389469f8ee2 0x13cc28247138eba 0x2354387475d836a))) (q (q (w 0x198c3b7863891d7 0x23be3b8875a91db 0x1c3c3b7c7710edd 0x23ce28288f18c72) (w 0x1a4235fc7710d7d 0xcdc0f486e10e1a 0x23de32e872691eb 0x1dbc3ad48f98a76)) (q (w 0x1ac247dc6390edf 0xe5424e48ef91de 0x23fe109856891fb 0x2342480c4330939) (w 0x240e1f488d1876e 0x24161fc83ff067d 0x1a1a483c0d30ba9 0x12bc3ed49098cc2)))) (q (q (q (w 0x1de431c490b911a 0x18e4330877a8ef3 0x1d2c34146878d0e 0xbd43ed490d8d4a) (w 0x24460a18194921f 0x240c1f54913836a 0x13bc27987ee9207 0x221427b87f0922b)) (q (w 0x6d43c84917922a 0x79413680109233 0x24761aa88889237 0x1a24354c7630d51) (w 0xa8a48fc1e904ba 0xa4430249218572 0x16cc1e085ac8523 0x24961fb833e9247))) (q (q (w 0x65a493c36706ba 0x9ba494c1b301de 0x8dc31642898512 0x1afc367492b846a) (w 0x24be2c885aa925b 0x2342498c5910b05 0x12842888933888a 0x17b42e849358946)) (q (w 0x1da43b58710926f 0x24ee33187669273 0x1b5438ac7170e29 0x1bb63a586ec927b) (w 0x1ad2377c7170ddd 0x24ec33e46b58cb6 0x1da43b586d08cfb 0x5540ac80109277))))) (q (q (q (q (w 0x1bfe3b886fe927f 0x197c36349418e1e 0x1b063b586c09287 0x250c38349458cfe) (w 0x251e32288509287 0x22124a4c63f1141 0x24fc427494b8c8a 0x204c008493f900e)) (q (w 0x56c0a981571027 0x20c4008493f927e 0x253640b80109063 0x53c403c8070021) (w 0xd541f1494f829a 0x1dd63ba863892a3 0x254e26c84d5067d 0x255626783890945))) (q (q (w 0x21ca4abc46511d1 0x1a924acc813012a 0x25443a495b8cba 0xfd419f495d929a) (w 0x2284277889292bf 0x258e3b886b092c3 0x18324b2c8ef054d 0x258c367496791c6)) (q (w 0xb624b5c2a712d3 0x197c35c496d8492 0x25be34282a70d73 0x131c28888d10939) (w 0x25ce35a868092e3 0x1ae634286b90551 0x1dda401c8030021 0x1a9631c86a50e96)))) (q (q (q (w 0xcfa353c6610d4d 0x1dac3b44975899e 0x197e32f868492ef 0x1a1641d82b9113d) (w 0x7a435e87650d15 0x97c32886aa8d7b 0x1b6c19b46518d1e 0x7a432b869292f3)) (q (w 0x1a4e06884a08caf 0x173a4bdc6c10d65 0x14742bf497d8bda 0x1c3c3b886ea92ff) (w 0x260620689528dd7 0x1ffa4c1c76b0e01 0x155446249858c76 0x10044624987916e))) (q (q (w 0x1bb434149899106 0x18f431d889e9317 0x263e2ce85b0931b 0x26463228643113d) (w 0xfa41f1805d0131 0x264e1cb849c8133 0x265617b82f50fc1 0x265e3ee82f510b5)) (q (w 0x26663fe84f71121 0x266e3fe84f91101 0xb0e45586bd0585 0x1fd235ec80f0021) (w 0x1fda407c89709e6 0x267e3fd899d8a2a 0x22744d0c5151131 0x1f924d1c99f09e6)))))) (q (q (q (q (q (w 0x60240bc81709e6 0x78410749a589a2 0x269e10985b2841f 0x16c42d683710acd) (w 0x1fd409a87d69353 0x1a1c0cb49ab90aa 0x26be1ba85b2935b 0x160c29149b186de)) (q (w 0x12cc44249b380c2 0x160a4dac7d31142 0x16a24dbc2350476 0x1dc439a49b98782) (w 0x26ee1ac83e88e6b 0x26f617d822105b5 0x2a24dfc75f0ea1 0x1d324e0c05500b6))) (q (q (w 0x24c3c7474d8ee2 0x13c427788730ee3 0x188449d83269387 0x1d3c3b586b29277) (w 0x271e1ab83ea938b 0xfa2283c7130a0d 0x24b416c49c987da 0x13d444249cb864e)) (q (w 0x1d8c32349cd90ea 0x7a40018689139f 0x18324e9c22313a3 0x17643fe49d58bb6) (w 0x1d3e3b5874e93af 0xa924ecc74d0eb5 0x91a4e2c5c1138a 0xae445e49db8442)))) (q (q (q (w 0x275e4eb87fe93bb 0x191e32486470005 0x92433186b10549 0xc41f446498eb6) (w 0x1ac62ec85c28cc7 0x183a4efc15d1299 0x1a824f0c2a711de 0xae43df49e38ed6)) (q (w 0x88442e49e5856e 0x2274278887e93cf 0x20ec278883693d3 0x227c278888093d7) (w 0x220c27888a093db 0x27c60b084a093df 0x273427784f110e5 0x27ce1fe833e939b))) (q (q (w 0x188a330c6610d91 0xbec31046c98b12 0x18324fac637097a 0x141e28389f78576) (w 0x14824fcc1fd0a75 0x1afc3b3452183ce 0x197632e86b693f7 0x27f602f80610b0d)) (q (w 0x25324ffc39507d5 0x1742c34a01821e 0x16442bf4a0380b6 0x13c427987ec940b) (w 0x21d427c87f0940f 0x245c1ca8a07940e 0x282e2eb862a9413 0x272e31b82f51395))))) (q (q (q (q (w 0x28362eb82f10c5d 0x18aa4bdc97b0545 0x9544e54a0f8b22 0x1e8c27987b29397) (w 0x20ec27987e69423 0x285612a85c49427 0x12744bac4cb12e9 0x58c21a84a4942f)) (q (w 0x205e40b80109433 0xa9250dc44d0c01 0x1a224b4c32712d2 0x28760f486f70ec6) (w 0x282e2df85891415 0x1fda50fc1630941 0x1cea510c89909e6 0x28963628a238e96))) (q (q (w 0x289e31882950c55 0x14ec151865d0e4d 0x1c9e12a82d88cbb 0xb6a514c2210ae5) (w 0x28ae2b98a25944a 0x1acc516c76b0e6d 0x13c435e4a2f8aea 0xff41f44a31929a)) (q (w 0xbc42c486309467 0x1d443af8738946b 0xb5a3a8c5bf0ade 0x155c2d54a378cc2) (w 0x278e4f187369473 0x25c4ae84ef12b1 0xa8a4acc9cd079a 0x13bc428495d83fa)))) (q (q (q (w 0x13bc4444a3b909e 0x11443184a3d912e 0x225c2788878947f 0x1b6c3b186f69483) (w 0x290e2eb860c8def 0x1292522c5d91105 0x15343074a47872a 0xd2c230833e9493)) (q (w 0x111419f4a4b88be 0x293e2338a4b149b 0x1c942ba83d30a75 0x1a8c32c865b0e6e) (w 0x145411082470d42 0x196621984a487a7 0xfaa32dc75f0e49 0x131425146a186aa))) (q (q (w 0x1c9602c83e68d47 0x127239bc4c5067d 0x25943054a51898a 0xbc019845e94a7) (w 0x295e225833e94ab 0xf8a52cc3bf06de 0x119c19f4a5b8696 0x297e1b4835c94bb)) (q (w 0xfa2530c3b90941 0x113419f4a6386de 0x29762308a5c94cb 0x1442533c35708bd) (w 0x112c2504a698386 0xcfa536c33f14d7 0xda419f4a6f88f2 0x27664ec860c94e3))))))) (q (q (q (q (q (q (w 0xb32539c38914b9 0x111c19f42cd83e2 0x29de2628a5c94eb 0x1cda53cc4570939) (w 0x67c1f347378986 0x29f6505856e94f7 0x257a53fca230ae5 0x10041f143fb87f6)) (q (w 0x1e9e3d3801092bf 0xcdc00189cf0db5 0x92c12989d08db7 0x2a0614a8604939f) (w 0x7ac0084a838c4e 0x2a16206833e83d7 0x1442543c5130b9d 0x11343154a8986de))) (q (q (w 0x21ec27888989517 0x139c19e84e8951b 0x69c03083ea89cf 0x10cc25044e9812a) (w 0x133c1c784a2951f 0x2a4e22885cc9523 0x128254ac39507c5 0xda422f4a978992)) (q (w 0x194632881e89533 0x129254dc8eb0a01 0xb9c0b34a6194c2 0x9a42ea4a9d81a6) (w 0x2a863b5867e953f 0x1dbe31c876f0c19 0x23c42804aa38bb2 0x2a9e4c18772954b)))) (q (q (q (w 0x12b4554c639091a 0x1b6a555c4ef0c7a 0x17321c0c37d0702 0x8ec3154aad8a3a) (w 0x127403083a0955f 0x25cc0cb4ab18942 0xc041934ab3854a 0x259c1934ab58c7e)) (q (w 0xb542e249678c86 0x175c3044ab78aea 0xdb40204ab98a9a 0x15542d9436d804e) (w 0x1c0655087009577 0x2a8623d8475067d 0x183c55ec54d0b65 0x11cc5374abf8582))) (q (q (w 0x2a162038a8494df 0x2b061bf81370921 0x123439d874b0e09 0x1412382c37f0aea) (w 0x10a41cf473b91d6 0x8c020474b867e 0x117a011c0b3015e 0x12b42484ac386aa)) (q (w 0x1c960308724958b 0x2b1e24789410a01 0xe1432a86cd0dd1 0x165c2be43858006) (w 0xfa2564c38b0dd3 0x9a42e74acb8126 0x141437583d684d3 0x1cee39d8192959b))))) (q (q (q (q (w 0x2b3e10385590a89 0x236a568c3f10a09 0x1c442804ad38d0e 0x2b5e3b9863895ab) (w 0x2a9256cc4bd1549 0x1dac3b94adb895a 0x18743b4c6390ed2 0x1b8e37183368ee7)) (q (w 0x1de2343c6870325 0x18e256ec7070e2e 0x8bc48d47778eee 0x2b86330877a95bf) (w 0x1272571c63905ba 0x1b5c55a4ae58896 0x1b6435d4ae78e32 0x18e4152877b0d77))) (q (q (w 0x2bae0de8aa495d3 0x2bb61f3802d07c5 0x299c1ab802907d5 0x2bc617d82d895df) (w 0xf8a579c40115d9 0x81c2a24af588ae 0x9842e74af78aba 0x115c2a14af98be2)) (q (w 0x1b7636e833695f7 0x152a57ec3590a95 0x18aa47fc54311fe 0x50c16e4aff8bda) (w 0x29461c78a509603 0x1202581c1430921 0xcda582c45f0212 0xa3430246e18dc2)))) (q (q (q (w 0x183a583c5cd0baa 0x1c4c30448fb91f6 0x2c2e2a985349613 0xcda586c3f70b61) (w 0x1c5c38346f78dee 0x2c3e0b284a48e0f 0x18aa570cae10c71 0x2b9c2804b118996)) (q (w 0x15f4031839e95cf 0x2b8416c4b138afe 0x2c5626a862a95c3 0x2a9c2474b178be6) (w 0x112c2884aa78c72 0xb9411a82309633 0x2c762aa85aa9637 0x147a58fc2c112cd))) (q (q (w 0x79413a451f83ce 0x8360f0820c84eb 0x9ca291c1e70a45 0x78c118427383ca) (w 0x8ce0f182328463 0x9c213bc1e504ed 0x794137427183ca 0xa260f2828884df)) (q (w 0x2a0a4acc959122d 0x79458d4a8388a2 0x154629385509637 0x1d722f4c52b0bd1) (w 0xca41a4475d8c8a 0xe1e19583868693 0x154a113c1db044d 0x14ac2f545538a4e)))))) (q (q (q (q (q (w 0x179e29585e68bd7 0x97212fc1dd04bd 0x77412d425d83ba 0x163e294858e84b7) (w 0x10922c6c5290b19 0xcb42134425865a 0x80e0ec8202884f 0x14621a3c329068d)) (q (w 0x77c28b451983be 0x146e0ef851a8a2f 0x27da494c4f31251 0x13dc46d49f78c82) (w 0x2b162778ac491b7 0x247a489c4f31225 0x20ac161491f83ba 0xe1619583848587))) (q (q (w 0x141a4d9c1e71365 0x270c48a45078c82 0x270e0ed89d2922b 0x2b321c0c32b0701) (w 0x13bc56d49d389e2 0x1cee279873a959b 0xa563c4ef158d 0x195400146538ca6)) (q (w 0x192e32580028cab 0xa326c64d0005 0x1a240f440038c9e 0x1a2634581e88c9f) (w 0x7a2345c68d03d1 0x1a440f4468d8d1e 0xcde36f833683d3 0x19da31cc77b0c71)))) (q (q (q (w 0x1d7c33546778ed6 0x19b638b866c8cd7 0x19ba33cc7170cf1 0x1b6433d466f8db2) (w 0x1a3e3b1871a8cf7 0x1a52338c7630ce1 0x1d8c34d46918ec6 0x192e3b2864a8d2b)) (q (w 0x1932344c7650d11 0x1d64345464d8eb2 0x1a6e3ac86dc8d17 0xa36cc7490de9) (w 0x1d2434640038e92 0xcde3a483368d1b 0x1b9a33ac70d0ce9 0x1c3437d46dd8e1a))) (q (q (w 0x194e38686528dbf 0x1aba370c70d0dc1 0x1b3432a46af8d9a 0x7860f080108cab) (w 0x420f7c1ef0021 0x75c00841e783ce 0x78e0f1801083af 0x420f2c1e50021)) (q (w 0x202c00841ed83da 0x1b9e40c80108d9b 0x4237ac7e50021 0x20a400846fb903a) (w 0x1c5e41280108e1b 0x4238dc7c70021 0x20840084749905a 0x463c280108eb3))))) (q (q (q (q (w 0x7da004c00903ed 0x3c0fb400d801a 0x7de1978518801f 0x146a28bc32f0a2d) (w 0x14940fb4519865e 0x145e292851683ef 0x26ca28cc5250a31 0x18f4566451b80be)) (q (w 0x1d8e105826e8ebf 0x169c0f885670b65 0x2bc23b5c5b10ecb 0x240f2477b8272) (w 0xbd41934785801a 0x1f961e285b08f8f 0x1b3a405c54f11e9 0x194c356481991da))) (q (q (w 0x208635d82a4903b 0x1752412c4471525 0x652414c5cf0892 0xe8a416c3dd1316) (w 0xfa41f189b380ba 0x18bc11d85a49527 0x2b0256dcb15159b 0x144c2ea4af18966)) (q (w 0x2c860e78510962b 0x188a591c4db0812 0x10742e84b258602 0x2c52594c249164f) (w 0x2a1a58ac249083a 0x27ec16d4a878492 0x2cae1dd863093f7 0x117a596c3b70939)))) (q (q (q (w 0xd6c22f4b2f886e 0x2cce21183809663 0xc9a59ac7690c41 0x16ec3104b379032) (w 0x2cee186862e9673 0x161c59ec2370b51 0x16fa5a0c57d167f 0x1b843a24b438bae)) (q (w 0x1cbc2a84b458b1a 0xe542514b478d12 0x2d2e1d683849693 0x2d3616082f712cd) (w 0x2b362fc8acd0c55 0x2d025a7c5f90c55 0x12cc2474b51872a 0xa543004b53826e))) (q (q (w 0x1c0e4df8702852b 0x6240c280c701c9 0x2d5e016845e96ab 0xa5631582950c61) (w 0x109a5acc58f0add 0xdfc55446f78dee 0x137c270833e9553 0x2d7632b874696b7)) (q (w 0xa54545c44b1515 0x2d860de832696bf 0x150a5b1c7430b19 0x17025b2c3510aae) (w 0xd442a14b678a26 0x1be42134b698a3a 0x2dae28e8b64884f 0xdc62d883710b59)))))))) (q (q (q (q (q (q (q (w 0x2db61ad820b0a95 0x69a5b7c51d160d 0x14742be4b71820a 0x183c14185e896e7) (w 0x2dd621585cc8bd3 0x81c2a44b77889a 0x2dee2f98b7496f3 0x18222f4c5e90c11)) (q (w 0xa7412d4b7d8aa2 0x1a6c38584c096ff 0x16fc06284248983 0xe3c2be470b8b82) (w 0xef40554b818b26 0x2cc60898b309707 0x15ba5c2cb65067d 0x1cca5c3c3b30756))) (q (q (w 0x18942d54b898cae 0x24e649c85008c4b 0xabc2a44b8b8c42 0xabe1a885571532) (w 0x19625c6c2350461 0xe6c2514b8f82b2 0x86e01d821a9723 0x2e4e2a5836b0a89)) (q (w 0x2c4a5cac2e30c61 0x2e5e28e8b730772 0x24ba5ccc2e70c61 0x2e761b78b9b86ea) (w 0x14425cfc0dd01b1 0x4bc4b64ba1950a 0x2e825d1c4a10ba2 0x155c2d94ba588c2)))) (q (q (q (w 0x2ea61bd84a2974f 0x2eae1e0833d0529 0xa525d6c46712a5 0x28341934baf8b3a) (w 0x195c3ab4a0d8ede 0x1344266833e9763 0x161c1e28b3c9767 0x175c30a4b3d8afa)) (q (w 0x25dc19386210566 0x140c38c87110dae 0x2ed62aa8abb07da 0x15ba478c8f10a05) (w 0xcc10646198c32 0x2ee62ce862a976f 0x128c20e837b14f9 0x2edc2a14a7d8942))) (q (q (w 0x129c5524bb78a8a 0x164c20585aa9777 0x2efe2c9857c977b 0xcfa5e0c55f067d) (w 0x8c25e1c46d08c6 0x15f42c3859b00be 0x11fc23b833e8b37 0x11fe2c985aa88ef)) (q (w 0xc9a5e2c597067d 0x5542504bc785ee 0xf3c30c870a9793 0x92415846199616) (w 0x17ec16286149797 0x1ba61c786e8979b 0x2f3e2fd83070c5d 0x2e5654885971729))))) (q (q (q (q (w 0x2f463ba89bf0b7d 0x18c25e9c54d0a71 0x2a144974bd58622 0x2cce20f8b3297af) (w 0x11fa5ecc3ed0b65 0x10e42ea447f950a 0x2ed617b8bb497b7 0x12725eec0ef0325)) (q (w 0x2bfa5efc3c50776 0x2f7c5e14be1899e 0xefc19f4be38866 0x2f0c5f18be097cb) (w 0x2f8e03880a897c3 0x2bfa5f3c59f0c59 0xcfa5f4c33f0b3a 0xd542a14beb8b26))) (q (q (w 0x2fbe22288fc97db 0x8c25f8c38b067d 0x15e42d84bf3846e 0x9fc2f54bf585de) (w 0x23f25fbc5bf0b8a 0xcfa5fcc4510892 0x2d3c19f4acd959a 0x2ecc2514b4f92ea)) (q (w 0x177c12685c097f7 0xcfc2cb829497fb 0x300602d83e697ff 0x2fba601c3990b0e) (w 0xe2c5df4bef8896 0x30162ec8620977f 0x14021efc3df0939 0xcec27247138e26)))) (q (q (q (w 0x302613d891e980f 0x832605c37b07cd 0xee452b4c0d8056 0x2ec65d885e6981f) (w 0x1732608c39907cd 0x1292609c42b0bde 0x237a60ac43902c6 0xeec2d548df8716)) (q (w 0xfdc2aa8951182f 0x306e1c583e29833 0x16ca4f9c3f713e5 0xff452d4c1d8abe) (w 0x2e74545833e983f 0x26cc1f44c218b22 0x2a4a4d9c35512a2 0xeec3b24c238696))) (q (q (w 0xee453a47658b62 0x3096355825a94eb 0x14d2613c2490b9d 0x30a61f48341157a) (w 0x30ae22f83e1093d 0x2bf2616c2250ae9 0x82c2a44afd8416 0x2f2621c8bc8985f)) (q (w 0x30c610583590a91 0x2b0a619c4450875 0x23fa61ac0d5019a 0x141261bc54306ea) (w 0xcf45d74b099612 0x30e61e0833e975f 0xb262ae82c90c29 0x69a61dc34f07d1)))))) (q (q (q (q (q (w 0x2c8c52e4c3d829a 0x31062ec8966987f 0x2ffa4a1c94305b5 0x2e745494bff92a6) (w 0x2f0a621c33906d2 0x29643154c458b3a 0x31262398a84988f 0x312e288847912a5)) (q (w 0x2a12626c59d14b9 0x198416d4c4f88c2 0xcfc1e285aa98a3 0xcfc2228ab098a7) (w 0x315e30885aa98ab 0x180a62cc59d0c56 0x4e42474603889a 0x317628e88fe98b7))) (q (q (w 0x2b9a62fc14d1005 0xf842524ae7897a 0x31860ae843508be 0x1ea2631c2c1108d) (w 0x126c1f54c65820a 0x240a633ca6706ae 0x299c1ab8c69888a 0x317e0a78c5e98d7)) (q (w 0x31b6046840507cd 0x31be09d813f0ca9 0x31c615f82ff064d 0xbfc19382830c41) (w 0x4f40a086528507 0x136c26b833e98e7 0xbcc15e832698eb 0x31e6205898e98ef)))) (q (q (q (w 0x31ee007800d1005 0x31ea63ec3bb14b9 0x144c2a14c7b8012 0x320623083fa98ff) (w 0x18ba641c51d16ed 0x14f42d54c858516 0x32265c08b3c990f 0x322e25180d50939)) (q (w 0x2972646c5930b61 0xedc1d14c8f8b26 0x14044a0848c9923 0x15fc1dd839e9283) (w 0x32565918aa09927 0x62264bc6450ef1 0x8a64cc185018e 0x326e059821906f2))) (q (q (w 0x2cfe5b9851d167d 0x2f6a64ec375067d 0x173a64fc8031236 0x26f2650c2650be2) (w 0x13dc0ca4ca38272 0x11c43d94ca5826e 0x32a615b8685194f 0x160c310821d13f5)) (q (w 0x272a4fdc51f0bae 0x2a2a655c12f0372 0x288c2b789030b12 0xa944e286b713ae) (w 0xd5c53380e70052 0x32ac3e18155102e 0x126c1cb837b04aa 0x28445e187fd0576))))) (q (q (q (q (w 0x245c503838912ae 0x2824510851509e6 0x12f44e48506938b 0x6e43fe87ff13ae) (w 0x27260fe82a68a0f 0x15bc39f8cab8d76 0xa42838b5f0b12 0x205c1ab8a6701ce)) (q (w 0x1fa40ad8a1f0f86 0xdec2db8515138a 0x288424d8499072e 0x2f0c3fe82bb1412) (w 0x281c1c489571422 0x2082283c4f3122e 0x27dc533876101ce 0x92406985d7102e))) (q (q (w 0x141c3fd85d50b9a 0xe5c504852d0a3e 0x2f0c3fe82bb0936 0x281c1c489571422) (w 0x1742283c4f3122e 0x1534226860f0c92 0x152c2a489030a46 0x39c40b8a550052)) (q (w 0x1fd45618c3506aa 0x1ff450882bb0a0e 0xe5c24d8bc312ae 0x281c31b8a090712) (w 0x1e02283c4f3122e 0x85402146498122 0x29641ef412b8256 0x10a457243df88be)))) (q (q (q (w 0x284a410c917067e 0x33428388170226 0x20841cb8a590942 0x10a43f88a0707be) (w 0xfe41ff8917067e 0x33440b43df940e 0x2341f34507893e 0xf92410c3df140e)) (q (w 0x245a4e2c3570122 0x15342d74ae5894a 0x175447b89a30a6a 0x15ac4de851f0d8a) (w 0x1d9c4fa45af901e 0x174416d85d70d7e 0x166c2c18521043a 0xcfc1e285af1442))) (q (q (w 0x1f0c17d849d0896 0x58c06981550fd2 0x285c3ff8ae5025e 0x1fe41f183410696) (w 0x25443f88917086a 0x205a4fac3df140e 0x281c4e289f51042 0x2441f4482187be)) (q (w 0x74c05749c586ae 0x18bc2d8823b00f2 0x5545e1844d0eca 0x119450483550932) (w 0xe241f4834b067e 0xe5c1ef89c5102e 0x27d650389171042 0x29b2504c9750941))))))) (q (q (q (q (q (q (w 0xd2c4fa8ae58712 0x271440b843507d2 0x281c410839707be 0x26bc57249f5922e) (w 0x27d41f0845f019a 0xf7c4e28817086a 0x281c48b8821072e 0x434089881687bf)) (q (w 0xf7e1ef87f887c3 0x245c5038aef0a0d 0xf7e1ef87808a0f 0xfac52c8059093d) (w 0x141a410c39707c6 0x2964392450794b2 0x2b961fe83e293eb 0x32b647e8a591529))) (q (q (w 0x152c2a681f913c1 0x1d6c52449e18a86 0xa9452a89630a92 0x174412480cf03ca) (w 0x227c15d89e10a46 0x119422684631422 0x284c0738cad0c6e 0x13cc1aa882107c2)) (q (w 0x281c561891707be 0x18340fc896493c3 0xdd444f85490576 0xe242eb833f1786) (w 0x39c31b86590ba2 0x33c61a83e11426 0xa440b80ff1422 0xd5441089e11206)))) (q (q (q (w 0x2b0c48b83df09e6 0x141c4a84965940e 0x150c1ba833f0712 0x20844f089650a46) (w 0x281c1aa8ac3195a 0x141c1f14965922e 0x281c48b882108be 0x183c65587608a0f)) (q (w 0x227c40786370a9a 0x203a4f0c3df09e6 0xaec07389651392 0xf845098bc3113e) (w 0x255c508845f1042 0x245c50385070712 0x2282524c3df09e6 0x18342c485d91516))) (q (q (w 0x258c511875b0ade 0xf7c27986370d6e 0xaec1bd8a211492 0xf845098bc3113e) (w 0x255c508845f1042 0x268c44e85070712 0x245c1ef84f3195a 0x29264b2880f140e)) (q (w 0x15bc2c485ab1135 0x23444e486b71446 0x203c4d189e11492 0x39c6568a2112ca) (w 0x2f0c44f82bb06f6 0x117c41083e11426 0x141c1c489571422 0xf7c2798917140e))))) (q (q (q (q (w 0x33c01481e487c3 0xf845bb85d51206 0x32b422f851f1042 0xf864b28917140e) (w 0x17542e882fb13f5 0x205c0b180d310a2 0xefc5d987250fa6 0x127409788a1094e)) (q (w 0xe245308bdf142e 0x25941ef84f30c6e 0x281c1f0834b06ae 0x2fbc48b4507922e) (w 0xf841a58507067e 0x147c5bb4821940e 0x2594283833f1042 0x141e50383e10696))) (q (q (w 0x88417a8a250ae9 0x214409781550fa6 0x127450f84a106f6 0xf7c27989170896) (w 0x203c28389a31442 0xf841ab881712ca 0xbec3e94821940e 0x272625384cd0c42)) (q (w 0x4d424f84cd0fa5 0x93c50e49e1825e 0x19843a682d90e16 0x1f4c3b6876705f6) (w 0x120c31b84cd1392 0x13cc40a8895122e 0x264c2ec843d07be 0x21444f08463113e)))) (q (q (q (w 0xe5c50b88a1161e 0x203c48b89a31042 0x281c1f0834b12ca 0xf7c2798507113a) (w 0x10f6503891717de 0x203e1c48c8911f9 0x288445083410b5d 0x141c2908a17101e)) (q (w 0x1f4c0978bdf12ca 0x58c42880d31766 0x12741df8725102e 0xcfc1c484a506ae) (w 0x13cc1f0834b087a 0x226c48b8a0707be 0x15c21f0c3df09e6 0x27143c8443d8482))) (q (q (w 0x10d41cb881711a2 0xf7c2798429140e 0x2492283c91707c2 0x141c2d7c3e3183e) (w 0x13cc50384571136 0x245c1f0842907be 0xf861db841687bf 0x25d43e982fb13dd)) (q (w 0x25a2283c9cd1766 0xbd4407c637056e 0x208606781e4902f 0x1294251844717c9) (w 0x1734146826e922f 0x10dc48349258baa 0x259664883e8920f 0xc9a499c93307d1)))))) (q (q (q (q (q (w 0x18dc17a82b712d6 0x25ae52f845e92d3 0x10cc2ea49a3886a 0x92412a889d1393) (w 0x173414685d493c3 0x9bc2ea49fb8866 0x28c2503c43313f6 0x27341ef815f02ba)) (q (w 0x284e5308a6c9423 0x2876087810b1025 0x150c2a582130419 0x11143b889028a87) (w 0x27341aa83df1586 0x94c0fd86529443 0x31dc15282a703d2 0x15d439f86d70d76))) (q (q (w 0xdec1cc888b0442 0xfac28981bd056e 0x6942a187b1008a 0x39c0878105143a) (w 0xc6441c884f1442 0xf7c31b83550636 0x20444438885139a 0x10143c74a2190c6)) (q (w 0x117a524c88d144b 0x29241f44a6d98d2 0x31a623887b097cb 0xf9a3b8c77117c9) (w 0x249c5f2c5b10776 0x159c10c80b09913 0x223452485b30f1e 0x32ae1de80ae9923)))) (q (q (q (w 0x2f0c524878f07ce 0x1dc41a589151922 0x288444289cd07be 0x24560de87b08ee3) (w 0x28862a685b31135 0x2e7a524cca91075 0x24c3c84c91886e 0x1dc427789cd1953)) (q (w 0x8f403c4cad87be 0x16c41f380af0776 0x53444d8791080a 0x2c0858cad034e) (w 0x1dc427783df139a 0x2714392894c80f3 0x32b644d8791080a 0x69a657c44514cd))) (q (q (w 0x1e44ac83df195a 0x116c4e6877109de 0x32c62028790995b 0x32b41f48cb39136) (w 0x1dc4277807912b2 0x57c4ef4079939a 0x256618d83de8ee3 0xf7a4efc5130ae9)) (q (w 0x9544074ca99952 0x26542e881b7113a 0x28245d984510fa6 0x33c06887b30942) (w 0x21444a6833f01f6 0xd641a68389072e 0xfa41f3831901ce 0x1e41ef8ca9034e))))) (q (q (q (q (w 0x256441d81fd112e 0x25c4dd40d19966 0x32cc06887711953 0x1e41ef81fd112e) (w 0x14e2068c9591076 0xb6c36288f71442 0xe541a088990442 0x4bc0688aed07d2)) (q (w 0x21440a887d305ea 0x25c4dd889702c2 0x32cc1ef80790ee2 0x3ec1cb894c81a3) (w 0xf7c0d383e70202 0x8641f4836d00f2 0x1e442d980930162 0x3441ef8cb31136))) (q (q (w 0xdb654c8a1281a3 0x22c4a686c5886a 0x25661ef81a5011e 0x27a420e85131429) (w 0x288632c84a50b0e 0x1e42656c46f1765 0x27ba4acc07912b2 0xb5c44d82f70b22)) (q (w 0xe6c2be8a21043a 0x150c52085151132 0x1b043a785c50a26 0x27a412a82a50d66) (w 0x214420e843308ba 0x42c51880e70632 0x4143d982b7021e 0x27be1ef831b13d6)))) (q (q (q (w 0x225c510c3510a85 0x15d416b85150a0e 0x1adc3598a230d82 0x27a42918255054a) (w 0x2a34110831b13d6 0x141e1ef831910a2 0xa9c15281fb139d 0x144c2ba873f0d76)) (q (w 0x2a341108507140e 0x1294250837b0736 0x28c415b804513de 0x43c082810b0f66) (w 0x1e44ac81a701ce 0x27ac40a889510ca 0xc6442880d10636 0x87c329450787be))) (q (q (w 0x92c33082db03d2 0x14ec32e872b04a6 0x25ec16c465d83fa 0x7f432e851313c2) (w 0xd041ad8a491482 0x205444a886508be 0x152a395c01313d6 0x7e40fe889706b6)) (q (w 0x256452482a292b3 0x1ad44df85c50a26 0x27a412a82d90d86 0xbd4395841d0866) (w 0x54450881a10fa6 0x27ac4288507025e 0x1e41ef831b0632 0x2fcc2be40d181a2))))))))) (q (q (q (q (q (q (q (q (w 0x68c1ef45078b0e 0x1cae1ba85488d87 0x13c41ef808f0f19 0x11c43d7495981a2) (w 0x22c3c6497b93da 0x25641b684350d7a 0x344278807907be 0x1b0e1ef81a50d86)) (q (w 0x152a4acc10b0f4d 0x6941ef49e186aa 0x27be238874893db 0x25404b80930021) (w 0x1e463086c307be 0x1b0e4f683df0d86 0xadc15c89ef0f4d 0x27b40dd89ca93db))) (q (q (w 0x1c6c0f38a070e1a 0x29024f6c803100e 0x144c1a0835b0cba 0x27a42198a0708be) (w 0xbd44f580131396 0xadc15c897a8cbb 0x21343e781bb0cba 0x21dc430880d13d6)) (q (w 0x34427889ed18ce 0x54409783190636 0x1b0c03c81a702be 0xd9c48b465d87be) (w 0x57c4bdc3eb07ce 0x145451749cb872e 0xadc110870d054e 0x79c18c8807140e)))) (q (q (q (w 0x1bec3ac880303fa 0xfac2a5837b072a 0x27b64e581e103ce 0x6f44b48bb30e35) (w 0xc640d088070942 0xd2c22e86fb03fa 0x256407389ed06aa 0x272c0888803020a)) (q (w 0x2ac3c64969821e 0x15c225833f06ee 0x12942508a6114b2 0x13c40878a110d7a) (w 0x1e406886c312d2 0x6124e5c65d07be 0x1e34034888309a6 0x203c3e782f105ee))) (q (q (w 0xd4419f480f902e 0x27a421989ca902f 0x21340de880f04aa 0x28444f587af0632) (w 0x41408789690d7a 0xf7c32e80e70222 0x1b0c06884f100f2 0x57408581a681a3)) (q (w 0x1e41ef86c301a2 0x3461aa854280f3 0x274232ec3950b0d 0xf1427246c383fe) (w 0x16fa407c62f0c5a 0x66c1ef49698a2a 0x6741ef49cb80f2 0xe5c4bd49ed80f2))))) (q (q (q (q (w 0x28460ce807893df 0xa8a517c74f0b85 0x13bc41c4a3184aa 0x24cc5614a419076) (w 0x240a499c3550d42 0x2232546c44508ae 0x16c25f9c89b09de 0x322419f4c618776)) (q (w 0x117c4998c6b17e6 0x223a5f9ca8d1532 0x144c2e9889d09de 0xa8c29d824904aa) (w 0x174e0fe89630e42 0xbc417b862f12c1 0x27942e986cf064e 0x112c2328463089a))) (q (q (w 0x2a3422f834117e6 0x290403c81a90c6e 0x28f418c8a3b0636 0x27422e9c3df1266) (w 0x15d24b0c32f0a4a 0xd542a44a3b86f6 0x1e40ce85d2947b 0x2a341b6419d87be)) (q (w 0x6764e5819d13da 0x26bc2e9c7e5067d 0x27b612082d69397 0x1b3c4b186bf0546) (w 0x258e15b82f5064e 0x7140e087b30fa6 0x18dc42882550f22 0xc6c4f583190352)))) (q (q (q (w 0x66c1b6843313d2 0x29064e683df00f2 0x7043d789630f9d 0x9540d4878d038a) (w 0x18dc52084f1109a 0x27a418d89eb0632 0x1e40cd836d0866 0x6760ce89cd07be)) (q (w 0x6724b1c15d0d89 0x297a0cec3df1422 0x152a4e6c45f005a 0x284a016c02b005a) (w 0x308a4f4c45f06a2 0x17124f5c33906de 0x26c419f4a118e9e 0xf7c0cf819c9427))) (q (q (w 0x134c251407980f2 0x7f444b419d82a2 0xd3e1a78a3287bf 0x28ce19f842f1411) (w 0xff42d9836b07d1 0x29062aa854486d7 0x297e12582f905ad 0x222a546c9b117d5)) (q (w 0x14542e04bf38a2a 0xa2464e86149847 0x1614172826e98cf 0x18ac31683b90516) (w 0x173406b8bc30b2e 0x16a2172c5ed0b9e 0x185416581f10b66 0x11dc19f88d106ea)))))) (q (q (q (q (q (w 0xba4650857f0b0e 0x173406b82e518ce 0x161a165cb770b9e 0x150a2c2c57f0776) (w 0x8c2633c00508ae 0x35c174826f03ea 0xce42c9856518ce 0x1614174826f03e6)) (q (w 0xe4c118456581ae 0x7d430a85650afa 0x1614174826f0512 0x173c2e680d70596) (w 0x1e3404487808513 0x159623480788597 0x20ea633c0891359 0xe3c35143df87be))) (q (q (w 0x322621985cc8d47 0x21343f681350f9d 0x1fe409a87da996b 0x4d43e94cb790b2) (w 0x32ee25e85009973 0x18e265ec5950afd 0x32fe17b8a37946e 0x330600680090e19)) (q (w 0x330e0068009100d 0x330a662c5b11085 0x111c21d4cc3801e 0x3437a4447892e) (w 0xa4224bc00f0012 0x169a663c5cf1052 0x169e2d685b30782 0x152a389c7130c19)))) (q (q (q (w 0x14742a24cc98a3a 0x28fe51f86009997 0x333625384350941 0x1f822ffca3f0bfd) (w 0x159a51fc4ad095e 0x12bc3e5456786ea 0x16442d64ccf90a2 0x195c38f81f699a3)) (q (w 0x335621b896a99a7 0x335e2528a610741 0xcfa095c3770255 0x12f44494cd9885a) (w 0x21fa51fca3f0fa2 0x202c45b4a45948a 0x149c2ec85dd105e 0x1e7c2ec879a99b7))) (q (q (w 0x337e2f6862c99bb 0x1692670c515107d 0x175c5934ce3878a 0xce419d84ea964f) (w 0x26d651f89b499cb 0x18ba51fcce51511 0xcfa671c62d19c6 0x1392207c409081e)) (q (w 0x2d6c1df895312ea 0x5642514ce588a2 0x106a674c39b19cf 0x105a20cc4190672) (w 0x24437a441b867a 0x2f45bf4ceb811a 0x2a145d34b7f84f6 0x18c2676c33b174f))))) (q (q (q (q (w 0x16b2672c62d19ca 0x167c2d84cef8aaa 0x33ce208878099e3 0x6ec67ac4af1549) (w 0x1840b34cf78c8a 0x16b42a68b0899f3 0x132c31585d70ffa 0x191467b87ef169e)) (q (w 0x1e43f8833f0376 0x1f0c3c084130816 0xfb46798ce50622 0xc1c31644cb8b3e) (w 0x26fc2e24b098bf6 0x1e43228aea969f 0x31142da4aeb89f6 0x31143154cf38ac2))) (q (q (w 0x33ee62285ac99ef 0xcfa67ec61119ed 0x29642258cff931e 0x2f0a67ec55f19fa) (w 0x33f467d4d0198b2 0x33f61bf87ee99f7 0xcfa681c37f0921 0x56c2504d058822)) (q (w 0x3426187862e9a0f 0x18aa685c3bb1785 0xdd42b44d0d899e 0x15c2687c613042e) (w 0x12b43f74d118442 0x2da61ba8b689a27 0x81c137800b0a0d 0x1f0c17881869a2b)))) (q (q (q (w 0x156468a85449a2f 0x2cfc11b8adf092e 0x345628e8b730b0e 0x34660f88569176d) (w 0x2c1a68dc0630461 0x2e5c1cf8631067a 0x33c68d823513d2 0xd5428e80d701a6)) (q (w 0x1bd268ec0630af2 0x18c68e8d1f86b6 0x34741ad891a9a3b 0x10dc37a4d1d80c6) (w 0x34742ea8d2186b6 0x27a268ec51d00c6 0x10bc68f80d3019e 0xd4419f88290736))) (q (q (w 0x27a628e8d1d0b0a 0x187430f84b31a2d 0x115431d88ed0ece 0x2dec2e687ff0bae) (w 0x13d402b80610856 0x20944f487ef073e 0x16142c48351067e 0x1fb428e8d1d0afe)) (q (w 0x345222ac7fd06aa 0x10ac5bd85cd0bee 0x27a628e833d1052 0x165c68ac457160d) (w 0x2dcc00289e9067e 0x2c1a68bc51d08aa 0xd6c69089e9178a 0x345c22a8b730a3a))))))) (q (q (q (q (q (q (w 0x27a6056878088ab 0x8c222ac35108a9 0x15742a2803315be 0x2f1622a851d092e) (w 0x2edc019826b0de9 0x2f140f886110a8a 0x17c42f7833f0b0a 0xd4428e85d508aa)) (q (w 0x34842e64bc59a42 0x25fa5e2c51d178a 0x2bdc24b85991256 0x17b417285cf04c2) (w 0x342c2c3492b8a3a 0x2f141168d0b8afe 0x2bdc24b851d08aa 0x345e28e845504c2))) (q (q (w 0x9bc56f858514e1 0x1428e85ef0be2 0x345c22a8bc50016 0x115428e8d170512) (w 0x26e410889e894e3 0x26e611b8055092e 0x29c44148585102d 0x280c4dc49e98a3a)) (q (w 0x15742a2806316e6 0x2f144f4822d092e 0x29c42e785f11256 0x2dcc546851d08aa) (w 0x29c441489e900c6 0xcfa22ac51d178a 0x2cfa495c5930aae 0x17d449585690672)))) (q (q (q (w 0x173c41485f11373 0x2dcc2a1849704c2 0x84c0028063045a 0x1154473851d0a96) (w 0x29c6650823093d3 0x9962e782650461 0x29c413285f71371 0x84c11b8579092e)) (q (w 0x1154473851d0a96 0x1aa432749b993d2 0x2cfe18b823095bf 0xa8c5e2c0bd0ca1) (w 0x182c3b086bb054e 0xb3c3f987e30572 0x239c2a685b70462 0x18ec2eb827903f2))) (q (q (w 0x2cfc3f387fd0ffe 0x7d453882650bea 0x147422a854b13d2 0x1d863b186f484cb) (w 0x1844302476381ae 0x27a43b185cf1052 0x99424b86170456 0x239c28e854b0426)) (q (w 0x9ac2a1476388aa 0x1d862a58761000e 0x16c2538c4370ba9 0x1d8c3ff87f90996) (w 0x125c11587610baa 0x84c4f489b904ca 0x1154473851d0a96 0x125c2fb8b7484cb))))) (q (q (q (q (w 0x84c3fc8cbd1256 0x15fc22a88e70a96 0x5aa132c51d04ca 0xe541f3445580c2) (w 0x228432088ca8997 0x19144a44761931a 0x145447c87768ec7 0x25261bf88be91f3)) (q (w 0xcf426a85a50c69 0x10743838c5a8b4b 0x26e619c8aa0931b 0x27a620084130595) (w 0x2a3259fc2650ff5 0x2a362d38615089a 0x2f725bac5610b4d 0xc6c3f44bdd8356))) (q (q (w 0x24643c04d17862e 0x347603989569233 0x24d268fc5970c61 0xf042c149358992) (w 0x11ac3d44d21876e 0x349604488369a47 0x29922fec5fd067d 0x2964672862f0782)) (q (w 0x4044014d2786de 0xc4c318410181f6 0x1442694c3c900e6 0x3542234d2b8392) (w 0x33ae0498cea888f 0x2c42080c1030201 0x13dc58141038be6 0x1e1600787849607)))) (q (q (q (w 0x2b02588c63b1809 0x13dc5a94ac189ea 0x2bc627a8af096a7 0x310a488c4f71221) (w 0x18ec6384c0586de 0x31c62798c969887 0x2d824b0c1df12c1 0xcb437b4b618c8a)) (q (w 0x2dd60f88b748def 0x1c12551c63b1545 0x18fc49d470589ea 0xa0e31f82829277) (w 0x202a361c1d90d85 0x176c66d480b8a4e 0x1d603a8d28992f 0x27a55fc643157d))) (q (q (w 0x2aa204ec09d000a 0x18fc65f409f89ea 0x2e562678b949553 0x2ed203ac3c700e9) (w 0x12641d14bb58c8a 0x18142e7449980c2 0xa45ab4cbf9052 0x14003816696af)) (q (w 0x336e25384a082cf 0x25ea694c5150a6d 0xedc1cf4d2d872a 0x34c62a685a69a5f) (w 0x34ce2a28b930ad1 0x14422dcc5b90a69 0x346c2be4d35981e 0x4243d14d1b8afe)))))) (q (q (q (q (q (w 0x15fc2c285a89a6f 0x3400787488b53 0xdfc2ba4d398012 0x34f606681149a77) (w 0x2f9a1bcc3790081 0x29725f3c59f0bfe 0x3c0f34d3f89b6 0x7826a0c009001a)) (q (w 0x17644604d43801e 0x1a343654d45918a 0x351e2ec88468d97 0x4c609981310ca9) (w 0x2c3a6a4c0ed0ca9 0x19c0ba4b0f8736 0x5d62ff862c80cf 0x17fe22f836914ad))) (q (q (w 0x2c4266dc41d19b5 0x18823b4c63b0ed2 0x1d9c593c48f164e 0x352e3bc88ed0e0e) (w 0x1fda6a6ccdb0b85 0xf72132c7fb04ca 0x19626a7c7790dde 0x1eea6a8c05f00c6)) (q (w 0x29741e28d538b62 0x29dc03c4d558a12 0x35566aa80789aaf 0x1e9a6acc10f12b1) (w 0x356e004800d001e 0x1d62557caaf0c5d 0x3576007800d0012 0x357e007800903c5)))) (q (q (q (w 0x3c00680090d79 0x21e40fe88369ac3 0x359609a87d09ac7 0x2eda6b3c1951222) (w 0x17b430a4d698aaa 0x28ae1108a2a9ad7 0x22126b6c5151111 0x35926b7c87506fe)) (q (w 0x8844204d658286 0x19044784d719066 0x21443208aa49ae7 0x244a64d7580f2) (w 0x23ca6bbc00d001e 0x50c3e14d798c82 0x13dc3f64d7b8272 0x3bc3db4d7d89ea))) (q (q (w 0x2437d4d7f83fa 0x33026c0c00d001e 0x7f445a4cc1801e 0x10142d94d83908e) (w 0x361e219836c9b0b 0x128432c8375181d 0x13e44164d898866 0x362e09a8bdc905b)) (q (w 0x248429b85d7150d 0x238435a865b0c16 0xadc0d88326950f 0x363e04488749b1b) (w 0x9742f386af0ead 0x190c46145e784fe 0x364e005826e9b23 0x1242166c1f50599))))) (q (q (q (q (w 0x8f405749439286 0x16363a2858c9b2b 0x1b826cbc6d716c1 0xb045b04d99896a) (w 0x367617f86569b37 0x1b8a37bc5e10ded 0x309a6cfc4b9096a 0x12e46cc4c278bae)) (q (w 0x17642f18cd29b33 0x2d260ad8b4899a7 0x26ea6d0c439143d 0x1ec60549bb8122) (w 0x369651185709b47 0x2bb26d3c3951915 0xe5c1f34da9872a 0x4fc3234dab811a))) (q (q (w 0x18562aa86149b5b 0xf9a345c68b16c5 0x104c2d845798af2 0x3146628863896c7) (w 0x13ce27981b5166d 0x164c6d7c38b0b05 0x36ce20985b29b63 0x36d62c9838f0b05)) (q (w 0x15b6311856d0921 0x2c9e4bb8983164d 0x33426dbc0f50c8d 0xdc45ad4db98ab2) (w 0x2b026ddc59f0c62 0xdc44ba4dbd8e02 0x17ae22085ea9b7f 0x622239c4731741)))) (q (q (q (w 0x11d42074dc1889e 0x17b43174dc38a22 0x371e25788f09b8b 0x154a6e4c3ed1639) (w 0xd045e94dcb87e2 0x14ec1b1855297a7 0x6441544dcd8a6e 0x4ec6d64dcf848e)) (q (w 0x36da6e8c64f1b5b 0x88451b4db781e6 0x144426d8a6e946f 0x193c34785169ba7) (w 0x17042f585c49bab 0x1a3c3ab85170bd7 0x17026ebc64f0cae 0x1c740f485170bba))) (q (q (w 0x20c03e86529bb3 0x37762f9862e9bb7 0x14426efc5910b61 0x2c826f0c1c90826) (w 0x112c4e54b218826 0x378e20085b29397 0x37962568143164d 0x161c501805f12f5)) (q (w 0x50c4b68de492f7 0x16cc2d08bc092db 0x102c68245a18b62 0xb5a682c5a11783) (w 0x3046044de58442 0x2ba6f3c2db05ae 0xbc431a4de980e2 0x104451c4635894e)))))))) (q (q (q (q (q (q (q (w 0x37b66f383269bd7 0x163a5aecb5d0b1d 0x10442d94def875a 0x1d1c2c74df18aae) (w 0x1ccc6e64df3875a 0x16c26fbc6571beb 0x2244884beb97d6 0x37ee6ed81e89bf3)) (q (w 0x2f6a2b1c563067d 0xdfc5144bdb84d6 0x368e6d185729453 0x16b20e8c1d11b85) (w 0x17643f04a8d951a 0xae43e44dc38fba 0x97e40e825e9bfb 0x207646584ad1121))) (q (q (w 0x52a6ffc5591b09 0x91a0a5c64d0ce6 0x210a326c197121a 0x97a339cc7b0ac2) (w 0xc0a12fc1dd0182 0x1b2e13e83038d96 0x18820c3c055030d 0xc043e74e01895a)) (q (w 0x381615a864e9c07 0x381e03f80850295 0x2cd2704c23b19dd 0x15842d94b35895a) (w 0x34943f34e0b880a 0x279463187a89a4b 0x3836044819698c7 0x36ba6afc00d1abd)))) (q (q (q (w 0x2fc42be4daf8b2e 0x230c2c888bc9c1f 0x1e7415c87869c23 0x2f6270ac3271c27) (w 0x12b43c74e178a9a 0x344c3ff4e198f3e 0x1f6c18088c49a27 0x1f6c09b888c9c37)) (q (w 0x387e32387409c3b 0x1b8a6decdbd1949 0x329225bc4bb096e 0x92457044bb9212) (w 0x21cc09c87ce994b 0x197c12189109c43 0x50c17b877918a2 0x14ac29386089c47))) (q (q (w 0x1b1c12182da9c4b 0x1f9c15c8b369c4f 0xea42484e298ffa 0x12ac56b88f11306) (w 0x38ae03881848753 0x2ca716ce1b064d 0x1c0b54e2f87da 0x1d7c4244e31800a)) (q (w 0x38d60a188329c67 0x602715c3111c55 0x60a71bc4cd01c6 0x1af271cc0e1061e) (w 0x22f271dc15902aa 0x21ac4e849e793ce 0x199c07c4e3d914e 0xca4195882c8ccf))))) (q (q (q (q (w 0x193c34882029c7f 0x388e31f8e228d23 0x2b82720c0690155 0x6ec3bf4e4384aa) (w 0x391e289853a9c8b 0x123a724c3f109fd 0x194a599c4911666 0x29640c04e4b8092)) (q (w 0x37f66fe87de9c9b 0x393e41b82b91101 0x394663d82b91a71 0x394e188830f1985) (w 0x34004800f0e2d 0x395e0dd87ce9cab 0x221c408886311e9 0x229c43588f49cb3))) (q (q (w 0x1ec0574e5b9046 0x22fc256888a9cbb 0xc5411c81809cbf 0x5140a386528473) (w 0x19541d486e29cc3 0x1f4041818f0322 0x2c061108b00831f 0x1f2c560c4af1581)) (q (w 0x7f46944e6390ae 0x399e09a81949ccb 0x2b040d784bb0e11 0x2b061068d328977) (w 0x232c3ef8ca31121 0x26f2651c85d117a 0x232c3ef87fd026a 0x88445c4e6990ba)))) (q (q (q (w 0x24443ff4e6b90b2 0x2243f44e6d90be 0x6f43dd4e6f909a 0x6d40de87a29ce3) (w 0x39d66fc87a29ce7 0x39de3d787b10f56 0x3c00680091025 0x21646fc888c9cf3)) (q (w 0x1f3c25e88829cf7 0x231425e87da9cfb 0x61422980e49cff 0xe54283445382fe) (w 0x3a0e2c88d1a9d03 0xa42742cb77160d 0x2fe43024e8797f2 0x3a2e1dc80649d13))) (q (q (w 0x117a736ce6d1125 0x50c44945418a82 0x31844a84e8d90be 0x1202748c9b31d1f) (w 0x44c0f34e93867a 0x39a445e4e95821a 0x3a5e0ac849e9cd3 0x3a664628aa31181)) (q (w 0x22fa74dc355186d 0x65274ec85f0442 0x197c3538247009a 0x3a7e03e87790c72) (w 0x161a74cce991185 0x246a14ea1845e 0x153447d4d43801a 0x39bc0a188729d47)))))) (q (q (q (q (q (w 0x3a960cb81930112 0x3a9e22f83690901 0x213a754c3551205 0xd045824ccf999e) (w 0x1f2c09b884e9d57 0x2e3e1cd8b8e9d5b 0x161a53ec51514f9 0x35d442e4eaf83c6)) (q (w 0x3ace0af8d869d63 0x2a405783730081 0xdce1dc84988083 0x35621bcc21906f1) (w 0xc347294499820a 0x2b462788ad09ab3 0x2b6a724c6411c91 0x7d45f34adb89aa))) (q (q (w 0x2d162948b4497cf 0x1a2a669c1df19a5 0x14a45ae468b8a52 0x13ce32284f296bb) (w 0x2cd24e7c1dd139d 0x18f45734b358c7a 0x319e27c8c6695cf 0x2a926a7c4f51a9d)) (q (w 0x13bc4b64e538c7a 0x33d62778cf492db 0x3922568c64115a1 0x18f470044f189e2) (w 0x340e27a8d029c03 0x334a56dc5f315b5 0x13bc59a4cd38a56 0x2b9e0dd8ae689df)))) (q (q (q (w 0x2cca59ac3111b75 0x18f44b64b3389ea 0x36ee0d78cf492db 0x2d5a20dc33b0835) (w 0x8dc6af4e499866 0x18bc5d785fc846f 0x14bc3044eb592ea 0x16f62de85748a5f)) (q (w 0x370275bc1390fc1 0x6ac3f04dc189ae 0x6ac3ed4eb98ffe 0x11d45d041ab8ff2) (w 0x1f5c09c88889d77 0x3afe26385109d7b 0x370a612c0031849 0x370e311861f097a))) (q (q (w 0x217c4288ad90f95 0x6ae0d587ba9d83 0x1bfc16c8b2918b5 0x294452e4b298d7e) (w 0x4d416c4ec38866 0x10262048a5c9d8b 0x217c3f08e670ffd 0x1a5c00082029ccf)) (q (w 0x60ee8689123e 0x429285291a21 0x2c0416d824704fa 0x28b44ad80018442) (w 0x50c33f86830d82 0x3b2625788909d8f 0x3b1e0448ec71bf1 0x3a9a2d4c1e30b51))))) (q (q (q (q (w 0x9ac08685d1089a 0x8441074ecb886e 0x3b360de87aa8423 0x3a2415881f3041d) (w 0x11442e84e879d0e 0x3a262ff84ed0556 0x3b3e5528d9903d1 0x3b460da831b0ff1)) (q (w 0x3514304854f1d9e 0x208c43588c51162 0x1d6c74c8e25057e 0xacc1584e9991da) (w 0x12b449c8e009da7 0x3b560ac8bfa9273 0x1c5c1af8e6b0736 0x22345e48ecf1bce))) (q (q (w 0x310c19384a70fb6 0x16dc5528ad90ebe 0xbdc453886b1046 0x18e433088ed0d9e) (w 0x231414c8ed110b2 0xcfa1afce99062e 0x222274cc34b12aa 0x3b5e42a87f515a6)) (q (w 0x4b276cc08d1821 0x2b276dc0dd0396 0x2f471e4edd8422 0x39ac58082db04fa) (w 0x18e433088231172 0x1d7271ec8590286 0x1e6471e8ed907da 0x244c76fc87d0106)))) (q (q (q (w 0x21644468e7b15a6 0x197c476870f008a 0x14cc1ee4ee18ef2 0x21f42ba8089048e) (w 0xe6c1cb88b91cd6 0x90c6284ee386f6 0x3b963ed819505ea 0x3b8c25184d3196e)) (q (w 0x28b418d87f91dc2 0x2b5c32f86ef0d4e 0xd7c42c87790c72 0x3b7a770c8b1062e) (w 0x1fe434381951cf6 0x4bc022888d0636 0x1de432f88ed0e1e 0x56477287f89dbf))) (q (q (w 0x1de432f8edf02be 0xc5c770812f10b2 0x17a41b085b89dbf 0x63c2a78d790c12) (w 0xe1458184930952 0xea471e87550ad6 0x50c041807d1bb6 0x1fe473d8ad31226)) (q (w 0x21ac411888d0636 0x1d6c05a8859114e 0x1de4383865f11da 0x2a920c7c7750cb6) (w 0x1c5c30b818f199a 0x5740a6890a831f 0x23ec16080f88b73 0x1bcc33483f30a9e))))))) (q (q (q (q (q (q (w 0x20c03e86470006 0x1fe434381950112 0x2a9432f83b10b72 0x21ac41187791af2) (w 0x1c5c0c7812f016a 0xc5c1af82991dbe 0x34da07cced11162 0x17420c7c0e70d0e)) (q (w 0x72c0bf435f8856 0x6ec0da87c28b73 0x1bce0da87ec8bd3 0x1fd23aac4d30941) (w 0x6d437a4ccd836a 0x38f62f481531a6f 0xb0463b880b11f5 0x2aa73dc8ed0d9e))) (q (q (w 0x5c7254ed1807a 0x3e44614e4b83d2 0x7740ef85c481f3 0x30060318c009dbf) (w 0x12ac4648871192d 0x2a943af88fb0ede 0x18242a78ece992f 0x1dd447085d91886)) (q (w 0x3442767c8ed0d9e 0x22dc15f851516ba 0x232464b8e5f105e 0x1d7c56b8a2d10be) (w 0x1e8a770caa50956 0x2afc0c787ab0286 0x1dd447081110212 0x1e8a771cd7907da)))) (q (q (q (w 0x255c3d54ee592ae 0x88451d83e69dcf 0x255c3dc8e770a2a 0x3b94773891100f6) (w 0x197c5d7831b157e 0x28b43ba88e10ef2 0xfb455284a715ae 0x28ee07c8ee11af2)) (q (w 0x39de07381111dad 0x2ebc55f89570f6d 0x3b9e4ab87bc9daf 0x21b44138baf1cf6) (w 0x3b8476b8a3b10b6 0x129c25484ab07da 0x238407c8aa51af2 0x25aa51dc3170eea))) (q (q (w 0xfb46018ee31866 0x3e4290800b1af2 0x1e8a76bc3171476 0x1fa43f187eb1cf6) (w 0x2b4c55f87aa9dc7 0x39c0848e771dc6 0x12ac254877511c2 0x39de6bc83ed154a)) (q (w 0x2012771c75f0f3d 0x3ba60ed81dd15c6 0x3bae45f8b010ffd 0x2afc3d5846f19fd) (w 0x3b741584eed90be 0x924034807b198e 0x3bac3f08ee31cda 0x19843bc865f0a3e))))) (q (q (q (q (w 0x2a94257875f0c72 0x33fa775cd7907da 0x3bb477589af935e 0x1d7c6bc8e7707da) (w 0x3bae3ba88e101f2 0x3baa776c9eb19fd 0x3b5c28f831b16ee 0xfb46ef4ed7862e)) (q (w 0x3e43af8d7910be 0x3b646fc88829ddf 0x1de432f8ee30ffe 0x3bc618d8d7907da) (w 0x1d7c18b8ed71dde 0x283c55c892e9de7 0x35e447084a707da 0x3bcc55cc775154a))) (q (q (w 0x29c276bced701f2 0x147c4038a7184d6 0x1bd46fc86bc9de7 0x20c421b8b069deb) (w 0x2a6421b8ef49def 0x39dc77b8cff13d6 0xfb4779831b16ee 0x3b5c07c85050ebe)) (q (w 0x23b43878a3b0a3e 0x39de18b87790cbe 0x3a0c502823517cd 0x6041de89569de7) (w 0x3742838ee30396 0x20bc4388e7b0f82 0x26d441888b710be 0x1d7c25384a90956)))) (q (q (q (w 0x3bd629084fb154a 0x3bde2ec82f71271 0x3b5c2908ef31de9 0x3bd607c8e77062e) (w 0x7bc0f28a05197d 0x2c3277cc1e703c6 0x25ac586c9570b26 0x10dc0868ecb9d96)) (q (w 0x13ec73b8ef51df2 0xf8a73bced701f2 0x20c276bca9318c2 0x3bd6403870d1dee) (w 0x3bde19e83f719fd 0x162447983ed0b61 0x2b5c51682210ae2 0x224c779888b0a2a))) (q (q (w 0x221c408884f1d9e 0x222407c852110c6 0xc5c73b8efb911e 0x39641b085389dfb) (w 0x90440888631016 0x310c25a83271bce 0x23b4367888705ee 0x18e433087750cb6)) (q (w 0x396655288f30762 0x283647686cf1419 0x2ae428f8b7b135d 0x23cc1f68e591126) (w 0x213c44485b70532 0x39dc77e8ab981f2 0x85c1584e59862e 0x164466889a90426)))))) (q (q (q (q (q (w 0x281411a8e829cef 0x276616089d89d07 0x75c3668ecf0e19 0x2e2a77ec6e70df6) (w 0x18a46df4eff8bb2 0x10a464e85b29b7f 0x3e472c8391193b 0x20c2780c8f307da)) (q (w 0x3c0421a8efd9dfa 0x2a9425384a10946 0x29f43dc4f019cb2 0x83a781c7b70f7a) (w 0xa346424f05934e 0xac406b8275051b 0xb0478181091e0a 0xfb42508a0d0566))) (q (q (w 0x396455288f3094e 0x2b5c5168775137e 0x3e478085211de6 0x2eec72c8a8f062e) (w 0x204c3af8830951f 0x223c7678892990b 0x3b8471288631112 0xc5c77488ed0eb6)) (q (w 0x204a72cca8f025e 0x12f43b44ecf9dea 0x1c6c38688310602 0x3b860ad816302ca) (w 0x88474e8ad90fb1 0x13ec760899518a2 0x3c0609781591deb 0x3c0477e81551de9)))) (q (q (q (w 0x2a3c72c8ee1025e 0x14844fe8a8e9cb3 0x3c141584ee19cb2 0x23cc1f68c970566) (w 0x3b3c07c80cd01a6 0x3bec54783171dc2 0x376c7334c97862e 0x1a2c6e188710ffe)) (q (w 0x2b84193827b03d2 0x197c1d88e25132a 0x3b04367875b0ece 0x23b43bc8aa511e6) (w 0x5542b584fb1dd2 0x4bc77e80b502ba 0xc5c64b852113fa 0x3bea64bca8f1cb2))) (q (q (w 0x148477983171476 0x28ee18b80f9192e 0x283455f818f1da5 0x1c9418d81e503c2) (w 0x370e476875b025e 0x2ebc6e18c9d1561 0x18bc1478312993b 0x167c75382b1089a)) (q (w 0x5545af89571e0a 0x327406980cd01aa 0x23cc25383ed175e 0xc5c27d8a8f154a) (w 0x3bcc07c8c971476 0x3e42908c97062e 0x62409182b09477 0x9240e58edd0156))))) (q (q (q (q (w 0x3b8c3e0818f05e2 0x53c73d82db15c6 0x21c474e84a70952 0x14c02c885f116e) (w 0x2a9477a866107da 0x23cc1d48c850ebe 0x48e0978ee90c72 0x2dec18d8eeb02d5)) (q (w 0x2a3c18b8ab90246 0x2a3c483851f1476 0x1272091c51f1476 0x27240f280611776) (w 0x147c09189070866 0x3bc2091ca8f1476 0x164455c8eef0ebe 0x3be4030805f0b06))) (q (q (w 0x28ec09180f9062e 0x354765418f951e 0x2a3c27d818f019a 0x63e51d812301f2) (w 0x164c2198e890939 0x17c0ac85830b22 0x2a3c27d8ef900c2 0x63c51d812301f2)) (q (w 0x39dc743896a9573 0x34c06680d50ba2 0x48c54780f91572 0x1df2091c18f1476) (w 0xbdc277418f837a 0x1fec3ff87e913ae 0x16c251dc1b50fde 0xdfc3f68a8f880a)))) (q (q (q (w 0x344411085890aea 0x1fbc4cf87f70fd2 0x3bcc0da8ad7145a 0x246466683171476) (w 0x48c07c84fb0636 0x55c71e499f8a42 0x31b44b54a3b8bd2 0x2b14247837b083a)) (q (w 0x101476c4ab9895a 0xbdc48f8a369777 0xd14723857c98db 0x12341c0837b03fe) (w 0x25ac3f6841d09e2 0x162463687f71776 0x188c0a285e30bc2 0x1ffc17b8ab909de))) (q (q (w 0x1d9c38785b71a26 0x260c3ba865b11da 0x1f8c3f987ef15ae 0x2ae62028eec8703) (w 0x18ac1eb85d70a5d 0x15d42c484a709fa 0x10741bf8a29013e 0x88455c896b0fda)) (q (w 0x28b4476875b0fee 0x1fbc3bb86ed15ae 0x2f045cd8cfe8a5f 0xe04232852f1573) (w 0x34dc08481b50fd2 0x246473980f90532 0x48c18d8ccd09f6 0x9ac07e8c909737)))))))))) (q (q (q (q (q (w 0x39cc2f483171736 0x2e6e4cf81230636 0xe0423289310a5d 0x17c08481b50fd2) (w 0x3e414c8d3708aa 0x333427d89191ce6 0x17421c0c1231476 0x1156159860d0bae)) (q (w 0x115415882110259 0x34c06680c701aa 0x39cc476875b0702 0x6a44cf8b9b0636) (w 0x6ec38d40c78246 0xe061c88bfa8423 0x17a469b846f12ae 0x48c063831b1ce6))) (q (q (w 0x3bcc53e87f688ab 0x127a297c7fb09a6 0x255c253896b0712 0x1ffc17b8769086a) (w 0x2b5c4df8a2d0a5e 0x6d43fd87e90eea 0x148422a80fd062e 0x33342f48e7301f2)) (q (w 0x115609180c70636 0x134c1cd851f160d 0x38dc21984a1094a 0x246473981a900d2) (w 0x2e7a297c5e909f6 0x34dc21c826b01fa 0x17a473984550a5e 0x115609180c70636)))) (q (q (q (w 0x11540ac81551a6d 0x48c063831b0bd2 0x48e41284e2818f 0x36aa22ac40507d1) (w 0xbdc4b6452f880a 0x4346c349318d82 0x28ee18d8166933f 0x29f61ca89171529)) (q (w 0x35f43f784f910e5 0x28ea5cfc31b1737 0x2f7c318897102ee 0x297439b860519ae) (w 0x299c54f846108ce 0x1e421989fb1912 0x5de0898565000a 0x1e24b8c38915d9))) (q (q (w 0xfd44b849fb94ba 0x21f24b8c07913f6 0x21e251dc7f909f2 0x1e62636c7f509f2) (w 0x25c451d4c858812 0xe244fd49718636 0x2bce03c8af31923 0x305e03c8407182d)) (q (w 0x1e5c3c483d30f19 0x59c0e782cb0f36 0x2e846368c170946 0xf4e03c833d098a) (w 0x305e3d184f90f5d 0x10c15881f304e9 0x44c00380350256 0x8142b383d2806b))))) (q (q (q (q (w 0x73c04e803503f2 0x2f7c251845702ce 0xce418b85b10eca 0x5dc5d78ba1080e) (w 0xcf423585650a3e 0x2bcc03c89fb098a 0x152a01ac31b12e2 0x2cc41ad84330a46)) (q (w 0x27ea01ac0350416 0x10e03c843314a2 0x27ec351838f0b35 0xd4021852100f2) (w 0xc5c13a412b862e 0x15a468781f30562 0x81654285b082ef 0x10a423381771256))) (q (q (w 0x82c598835b0a92 0x44c01a80430256 0xd62b2800700f2 0x4ae44484f70fe9) (w 0x5de44984f70ffd 0xf4e3fc84f71119 0x10ec5334565806a 0x392221dc007195e)) (q (w 0xc6c2b24567800e 0x223427a887c8acb 0x25c61ab8ed68d47 0x2e7a27ac4f50f1d) (w 0x1e44fd840712e2 0x29724b8c565006a 0x2e6c1ab84011836 0x25c403c80350636)))) (w 0x343c15840358aca 0x15964f085cb0a92 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787853464871448049600101040142),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,80274013634694),(17,62871522074282909435568268),(22,127008760782983),(26,12282028127),(32,50780788066544879878111366),(33,133606435151967),(51,5760867891106229390697611940495370),(58,9334975841487306236045),(60,1835103),(76,7674777888648294695046),(78,113260302041231),(79,4722848418613416312911),(99,614087779472288341232139903070),(104,1040455772629549190),(124,614090803521052000414520320094),(128,716156463526002742),(129,1139544312226996437),(145,76171292771278136769462476),(149,1035947771666677855),(152,123615100178952994481725446),(165,1825580289944514897476308764278790),(179,837756402579759239),(186,9335169527061367193780),(187,1135026963469008991),(195,66497856824778177679360139),(199,83572548182049),(206,1139531115805270173),(213,1080950782457741345),(232,123709823328401),(235,80273610948643),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,222108060123170),(245,92918531571846),(246,95117554827398),(247,99515601338502),(251,194621209362531),(257,1324114369164140550),(258,132506990682324),(262,100066833784966),(263,126455112851590),(264,5756041752418271895585),(269,8560118005452541993105),(275,1342130966965346314),(280,102266125508746),(281,128655344107691),(283,130304208887976),(284,5111711970866114490478215791067284),(301,11289668611578937106450),(302,11289920813158069854226),(303,282270278373146871828672757766),(306,1040418382992457758),(308,1099011914909311159),(311,837769598330101906),(312,1089973376620331187),(313,1089971177462849682),(314,1089973376486105234),(315,1089973376620322962),(321,14020966716625668972576),(324,9187577560622870315190),(326,139102986346675),(328,1135043461982617785),(330,9335169527061367455956),(343,1085494517883805879),(353,9150125523854927757336),(356,1121530463137489065),(357,113260302041103),(358,136351858401432),(370,9335174031210683580598),(385,37480390031619712922959900),(411,14794739153262386675778),(419,1468216364308684806),(420,1468229558448218118),(423,1085481323139809415),(431,134156727787698),(437,132505044328590),(438,120410617364630),(440,16175169737),(441,128657693171867),(444,128103306305670),(448,8080597252170094690443),(450,262466865186225991416331452422),(451,12175328519691929477130),(468,38689205319406831163146266),(489,131956026359903),(495,1035951071812124711),(496,8265082710607321956496),(509,123709286916303),(516,15101206673),(519,123709286916241),(524,1080987069898670224),(525,1008923428546789520),(530,1522266157712302098),(531,1801502528748806162),(541,1089990970483851399),(542,1630362445917470759),(547,133055739748507),(553,465519862336850895076083253388),(554,1085481322938507406),(569,1121528813467697312),(571,16711778457),(575,8892389116998885998797),(587,810742502202261534),(588,87421308977176),(603,123314123386407213708361757),(605,32342344752912628957028366),(608,2515266406971510306941989988876316),(613,1058466322915647630),(627,1135030266232520860),(628,7637843847213575487627),(631,563013731606028348),(632,12987052816778924777545),(633,53330340937759),(634,119856431882319),(643,1058470170803519626),(651,194620672491619),(652,194621209395299),(653,1090000867430719627),(655,15705358563),(656,16242229475),(657,16242262243),(663,1085487920612253835),(672,1040456322586566806),(673,1040455772025569414),(680,197919140266056),(681,197920146923592),(689,1085495617529675945),(690,4929219814729464436649060711317654),(691,133055537864839),(694,517286689427102108695301729244003095109658),(700,8744815151213861757070),(706,129207784546474),(710,222108664545356),(711,200119438647372),(717,8670987640872774353051),(720,1121528812595183789),(722,626471413208890032881357258924),(723,1135039612953886892),(724,623994324019996159026714984582),(727,1085484072322023622),(732,56825306493165181198278796),(734,109412029908191688335450154),(745,1085489020459942088),(755,36272091640008663909163026),(756,86871888371745),(757,921139219441970303187357696050),(766,1139545409590984885),(767,121510129402006),(769,138554908754100),(778,1121530463808970936),(780,1247046469598402444111371694857564723497525701960879218163743306932296),(786,9335156015712461103312),(794,1139544861981777981),(796,28992077918),(803,14351864145614343323654),(804,932331993881960478),(805,14499438098204019736582),(806,28411306458600357314609166),(807,213311967100962),(808,34458075469069042502090770),(809,14942159955973048975366),(810,15089733908562725388294),(811,224856839192610),(812,133605361270938),(813,3449191),(814,1058470171944542378),(815,3514655),(816,3547451),(817,936862532081139847),(819,14462490561363849658374),(821,3449113),(822,3514649),(823,3547417),(824,3186971),(825,9187527987488173162550),(826,3318043),(827,3416349),(828,3514653),(829,3547421),(830,3121439),(834,1117015865104793657),(835,4722789838828884672534),(836,216060746170402),(837,490950638600355874),(838,220458792681506),(839,3187043),(840,30831297992210755663183878),(841,990912324880752787),(842,3186987),(845,14647165200672710262850),(847,3383599),(848,127007486197902),(849,131956026753119),(850,20335034462),(851,3547439),(852,3186995),(855,3350835),(856,13651153631026661179442),(858,3449143),(860,1292563332980850710),(861,3547447),(862,927821796849270862),(863,3383611),(864,3416379),(865,31133529501157608485175306),(866,120406859235475),(868,14020592919508079575100),(869,37480390031619712855851036),(870,80273610948675),(875,3547457),(876,3285329),(877,2028448957264014187361744988487686),(878,3318091),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(883,80273610948709),(884,1139539913509396685),(885,2892111),(886,3481935),(887,3514703),(889,927828391167115297),(890,711649014735487006),(891,2535600817311252396802238707204114),(893,1035908187906162790),(895,3383643),(896,2842911),(897,3039579),(898,32342381650910976496230442),(899,3514715),(901,111838108835827811588194388),(902,1089951383434608754),(905,316949224343182218854402555936),(906,3514721),(907,131951194357894),(909,702641815480746012),(912,3383655),(914,114363102093451),(915,11585073225236054728730),(917,127007083511974),(922,3383659),(923,123709890977992),(925,38689205256323997699883030),(932,1116972981198831736),(933,7785453852792479875210),(934,3383667),(935,3416435),(936,35063092006408789468790858),(938,1139531116342124698),(940,1053922586415644778),(942,193520556703775),(943,68725987041312),(944,138555109933185),(945,16913268865),(946,623996742093032377856596467912),(948,4612231017210527318076),(949,623996742093032377856596476104),(951,576527280542302264),(952,8265127720761850642528),(953,4722929496601989464156),(954,28186771550),(955,28455207006),(956,28723642462),(957,11585118278274758623261),(962,98968060395688),(979,684627416971264024),(995,11806492700365767835677),(1010,132505983910093),(1025,819735405792378934),(1027,837749804301860922),(1029,299613227610234533880162320418),(1031,76473561110659443088392348),(1033,981864992377716826),(1035,127007821758663),(1036,21542994014),(1038,9298276025712023183453),(1040,98416425255046),(1042,133605831188693),(1044,133605831123122),(1046,23879015370781403396653070),(1048,1134987379708313724),(1126,196819561537603),(1127,196819561537571),(1128,14228791499),(1129,113813011112078),(1130,3383583),(1131,2629919),(1132,11843233051280771596310),(1133,10551947470165694996502),(1134,770202407363797126),(1135,1058459725644046478),(1136,3449209),(1137,3088705),(1138,8264979067335235330075),(1139,1094503917638443206),(1140,14228750489),(1141,2892063),(1142,27717009502),(1143,3088695),(1144,4722803383716721328160),(1145,576514084926259232),(1146,30226244885683271100694562),(1147,3481959),(1148,38689869460746878073749542),(1149,576527279736995896),(1150,1058466873409683663),(1151,9150666051479267770566),(1152,133605428519114),(1153,116562125701262),(1154,116562259992721),(1155,133605830647955),(1156,3547423),(1157,1080983767806124125),(1158,2482463),(1159,131951864815675),(1160,10551947470165694996494),(1161,10551974509357457203214),(1162,981868288160776225),(1163,986403230916870298),(1164,123155906691105),(1165,1094477525801844870),(1166,981898531575742554),(1167,4206308038458818846738),(1168,1396182408629731366),(1169,16175136973),(1170,8966135548799832473746),(1171,8892366588004559020166),(1172,10551974489564368805902),(1173,8892398125847945208020),(1174,2629947),(1175,1139543212648366288),(1176,126039482375448200147853343),(1177,127007485771918),(1178,1013430323420307610),(1179,1139547611231568050),(1180,316950433269001833483510186016),(1181,4612208486565724749856),(1182,2892097),(1183,707150362641645626),(1184,316941969976585272188058812448),(1185,232760536037143348928926007322),(1186,2580767),(1187,123157785616442),(1188,9298212923638247186507),(1189,123159933100122),(1190,1008886590141939808),(1191,6862904954082770862138),(1192,127007553347786),(1193,139103322218696),(1194,1139531116141191322),(1195,1671321),(1196,5866749245605387747352),(1197,3481903),(1198,1396172513092231218),(1199,1085491219147604166),(1200,445884951620042758),(1201,120407194779795),(1202,70730204160228680669446282),(1203,544999330613231648),(1204,13651113095330943262802),(1205,1035943376841785478),(1206,8458542304514273450104985848602655),(1207,1292563883072208918),(1209,2547999),(1210,139103053766856),(1211,3416445),(1212,14315123807345938333762),(1213,8670987648569691422859),(1214,1139547611231699122),(1215,1094504467595583658),(1216,1139543211977187537),(1217,3416411),(1218,1134993976173994014),(1219,1135044010932404326),(1220,1135030815182258254),(1221,2744607),(1222,129665079103057033033113629),(1223,139104395854029),(1224,16644833409),(1225,990912328639307915),(1226,138548934582331),(1227,1089973374874959933),(1228,1117012564959494239),(1229,1117005967889727583),(1230,8633787858466026315806),(1231,1094495118256455827),(1232,8634085096041432768608),(1233,8486488675484553076870),(1234,66196252509633430609363084),(1235,132505111175335),(1236,1117025214578606248),(1237,8486340030308973068315),(1238,4722789838828884639758),(1239,139104395886800),(1240,1974473),(1241,8634116677870720508108),(1242,1135030266030686301),(1243,129206173802669),(1244,15101141145),(1245,1040445877024596103),(1246,11585118287070851473434),(1247,3449203),(1248,770203506942501000),(1249,32342455320772237928316934),(1250,114363102011527),(1251,113813010628743),(1252,133605831172274),(1253,16175046864),(1254,1035943376841785487),(1255,30225580726326077035724806),(1256,30225580694789332557447174),(1257,38689205256349839109177376),(1258,13872528070710057934904),(1259,9298275992726473170974),(1260,1670905838619754521),(1261,1360145915297710094),(1262,1117021357562339383),(1263,1630427866859126826),(1264,127008761307302),(1265,2973999),(1266,136349642858551),(1267,1117021362931564587),(1268,1085491219281461263),(1269,128657491878089),(1270,1414163272303001639),(1271,986402128183541899),(1272,990912328639144095),(1273,132505379938511),(1274,121509927673995),(1275,13872496542762679066649),(1276,1612345298024710199),(1277,1671263),(1278,129207784136843),(1279,1058466322848465038),(1280,8264857500385557954656),(1281,129207784038539),(1282,1139543212648317098),(1283,8966135553747634798738),(1284,1139531116342476954),(1285,111834973357709642949214290),(1286,76472675234545006568472608),(1287,1139544862318485724),(1288,1878064273109434418),(1289,16174973132),(1290,13651108582383788974135),(1291,1139531116342493384),(1292,120410080764051),(1293,136355885498548),(1294,981872140075745370),(1295,990912328639144083),(1296,1040455772226896006),(1297,3481963),(1298,1085487370991165530),(1299,139104060407989),(1300,13355929156955451023419),(1301,3984978645767349035034),(1302,3416427),(1303,1878064824006098994),(1304,11437499272096421175334),(1305,9335146996416699236506),(1306,139102985756733),(1307,4722848419710847377458),(1308,1085497268072218825),(1309,131955221053535),(1310,127558852665510),(1311,9298172442926029996188),(1312,1121528813870399654),(1313,1693488158656634936),(1314,9298248997517256466510),(1315,1058466323049865370),(1316,123157516910649),(1317,1013425378772484246),(1318,14161641672),(1319,123708951330966),(1320,1058469622188753101),(1321,316949224343213723158590046230),(1322,14094229639),(1323,14832730312),(1324,1810641),(1325,114363102478537),(1326,1843404),(1327,11585118260682304167978),(1328,120410617782426),(1329,113812943978638),(1330,16443343048),(1331,115462613680263),(1332,1013430876397363357),(1333,120410819149978),(1334,113812742258830),(1335,16711950540),(1336,133605830877331),(1337,123709756661963),(1338,121510196502728),(1339,15101305051),(1340,120960977551559),(1341,936862535503847583),(1342,8670956116774760267930),(1343,1914089222441615402),(1344,1135043461982617789),(1345,136355885326525),(1346,132506252378321),(1347,8539496120686536751460354921783334),(1348,123709823721632),(1349,16980476117),(1350,9298280541963551178924),(1351,132506990534801),(1352,1139539913039519898),(1353,8634058125577939419334),(1354,1058466322915647686),(1355,1013430326775750810),(1356,14094508182),(1357,10589007612394208985120),(1358,6973675491067398676618),(1359,1094498968359362743),(1360,15101165721),(1361,563016481593081912),(1362,576514084926357536),(1363,4722789871818260496410),(1364,563001634427650090),(1365,563003285842837578),(1366,1099011915513651410),(1367,139104597278893),(1368,8634067138824709456076),(1369,232749654376493142173167042574),(1370,1441220603993653277),(1371,7505387856700126030729720984199195),(1372,1139543212648202385),(1373,136905372786896),(1374,16174940265),(1375,1693485965002088473),(1376,74962256293718160368271494),(1377,127007687565462),(1378,12765709902292852490266),(1379,38689205310399632243949594),(1380,1139539913509298381),(1381,936862535235395729),(1382,76473745650166570851860680),(1383,1085494518957400233),(1384,12987052816778052313120),(1385,38689094625413994817773590),(1386,15348267583411273302048),(1387,27918336094),(1388,4722929486155688968221),(1389,76473524289237686672859340),(1390,23287824478),(1391,168781746176034),(1392,4722789854223926706202),(1393,4722789853673566847002),(1394,1085481323207401670),(1395,563003286043951133),(1396,4722789852024635015190),(1397,6510313497),(1398,114363102478471),(1399,115462614106247),(1400,104576695564619044209549341),(1402,116012437070026),(1403,1121523315976364201),(1404,1121529913046130869),(1405,127558852821203),(1406,1040455772629557383),(1407,1139547611231781084),(1408,11585037213481465954335),(1409,12765561280205473407007),(1410,74961665912330613857763511),(1411,9298276039463033012434),(1412,1139547610761617589),(1413,891425031574011810672575840326),(1414,132506923425945),(1415,1058466323049701515),(1416,14020088512500852293692),(1417,8707921672962785788108),(1418,133597307232307),(1419,1139544312227045589),(1420,123709354016928),(1421,103915862712458),(1422,1121528814205984976),(1423,544999330613035033),(1424,1085491220019650705),(1425,123708816728209),(1426,14020102025498287898653),(1427,69290938346567771454956415572857290778),(1428,68626344792006845190309010120823250970),(1429,1139531665762771132),(1430,990912328639324365),(1431,133603951558803),(1432,127007687368839),(1433,57491443542417847953778846112267059206),(1434,139104395567261),(1435,576512433376919584),(1436,940873120095320660024565923891),(1437,1139544860908806301),(1438,9298240006267967611082),(1439,1058472916629209118),(1440,9298240006267967471818),(1441,1666466560019808338),(1442,4021867635813772755010),(1443,3874275677621411282978),(1444,8670960626971927077021),(1445,269902967976462551764787347462),(1446,4612231017757933830169),(1447,1896078671618916402),(1448,76171182131347190535807180),(1449,12765709898993713274909),(1450,544757697290793403921059741836),(1451,14094033031),(1452,110025605586145804856950858),(1453,139103053611165),(1454,558506282278354978),(1455,1139547061408858332),(1456,1441205211099496473),(1457,132506990682257),(1458,132506655146185),(1459,1666456664482406450),(1460,133606435250377),(1461,1094507216374653129),(1462,127008761110663),(1463,76171477315286115515269330),(1464,720663361889706126),(1465,1094504467595583690),(1466,1135044011470176425),(1467,16309305557),(1468,1044962120432017577),(1469,139104530219221),(1470,113652309276035493841911880),(1471,1378133375638200343),(1472,1085496717980950733),(1473,62871706699349633019265160),(1474,1085494518957637836),(1475,1630361895557636173),(1476,198468560125986),(1477,316950433269001833483577294880),(1478,103916332474506),(1479,1094503916765421707),(1480,1058466873409224843),(1481,127008761258150),(1482,1139539913039519931),(1483,73450951463264434129682638),(1484,9335115471767922434203),(1485,119860593147999),(1486,139104396075209),(1488,1085491220020101280),(1489,777500098112323837167787278395),(1490,132506252443808),(1491,1085494518890528969),(1492,120960977158219),(1493,9335169527060293624013),(1494,16980386013),(1495,9335169527061703000269),(1496,36272091640017462015459362),(1497,121510733349021),(1498,5050916748228279694519476251222048),(1499,1044962122311057576),(1500,1139544862318362829),(1501,1085496716705276043),(1502,1085496718383489169),(1503,1085496717980852429),(1504,132505379938449),(1505,2040012),(1506,34458075469069042502090775),(1507,11806492736649853075488),(1508,1094495670428213395),(1509,828762947891413043),(1510,1139547610493149365),(1511,1139547609687875765),(1512,4722888963654916227154),(1513,1612416773058781222),(1514,1139540462862180509),(1515,9335137998015416770772),(1516,16175136849),(1517,1094498968963309715),(1518,86441664338046867269173273),(1519,130306826453197),(1520,139104933011675),(1521,6383294111765278867592),(1522,1085481873298792590),(1523,9335169527061702738093),(1524,76473745663681218024734920),(1525,1085496717041336520),(1526,127558852821199),(1527,129207314849999),(1528,1058462474557808840),(1529,8634058074443668545626),(1530,596758131002215520719565373594),(1531,921139219441970303187357958226),(1532,1103511116020621519),(1533,986399382491603098),(1534,13651153627726985224245),(1535,76473708765686172778922184),(1536,114363102224523),(1537,1058470171206344843),(1538,1139543211507310793),(1539,8265136760399987286172),(1540,4206308040108220506130),(1541,114363101986891),(1542,100066833784975),(1543,14832722120),(1544,1058460275534053515),(1545,136905506963669),(1546,1094495119531794579),(1547,927828394858242072),(1548,1121528813870244045),(1549,1058460275534569670),(1550,136905372598473),(1551,132505044336841),(1552,139104396075212),(1553,13651113095330943262770),(1554,1338782651207984607975840436797446),(1555,133605830336563),(1556,108207753123015370616922210),(1557,66499000698578620929720463),(1558,13355924648406880313355),(1559,1044962120432017543),(1560,1044962121035997319),(1561,133055538421906),(1562,127007485812883),(1563,1117024664487215302),(1564,130306356682952),(1565,936862535436583047),(1566,5903674262249538740366),(1567,15100780689),(1568,4612231017208245321760),(1569,1441220608355901472),(1570,139104932995309),(1571,139104597410001),(1572,136905372737745),(1573,1139547610023592096),(1574,139104396091617),(1575,16175079633),(1576,4722789854223926640666),(1577,8892375600151817486536),(1578,8634067138824441004232),(1579,1121531013564825808),(1580,9335174030110165172429),(1581,104575551798932480008347677),(1582,74962367014719950362837190),(1583,6715331001493094449206),(1584,132505111470283),(1585,136351656902713),(1586,819742553489719320),(1587,576504185160458262),(1588,136903828127768),(1589,113809520967815),(1590,1035941174596911199),(1591,123615100291544634567647238),(1592,28723388447),(1593,122407096840658888262115334),(1594,123709890822301),(1595,11806492700365566509081),(1596,139104395829393),(1597,819754099772031030),(1598,15906644171),(1599,127558852591715),(1600,15101206735),(1601,133606435250389),(1602,16107970769),(1603,8892393620048891740359),(1604,134156727894235),(1605,120960977551507),(1606,132506923434189),(1607,132507057873121),(1608,120410416439391),(1609,71032730812578762820239498),(1610,123705595469969),(1612,8117414157133615882380),(1613,8597119575042276073612),(1615,601707171482019217629267410998),(1616,1121529913046163637),(1617,777502516148493557006649753720),(1618,6604510890821396422682),(1619,136904230830104),(1620,1040445877024710791),(1621,7674768884197953249422),(1622,121510732996761),(1623,117111881121927),(1624,1085490669526048864),(1625,123159329759328),(1626,7600896314770914394139),(1627,1080966175754780699),(1628,8264843959344266731547),(1629,106390195055573523063111709),(1630,1085496717980573866),(1631,9298276039463032750258),(1632,1089970077414260850),(1633,837768498281513018),(1634,129756332212278),(1635,9298276039463032791218),(1636,1094503917571063974),(1637,1094503917638443174),(1638,1035914782559707169),(1639,8265123232005697019962),(1640,139104396075240),(1641,563016481727365219),(1642,8966153560996902494342),(1643,8634062630277010899082),(1644,116012168577171),(1645,120406858768467),(1646,1135040156668993653),(1647,1139547611231781052),(1648,8486321992267675230262),(1649,9335151511563211866284),(1650,1139540462124204220),(1651,990912328102027403),(1652,1058466873409249419),(1653,932325396946477086),(1654,132506655137993),(1655,136905372827879),(1656,139104395853997),(1657,1139547611097333929),(1658,576514084724539421),(1659,1139547611298930908),(1660,7490215850328657715346),(1661,16980582641),(1662,8043492043707663343646),(1663,1139543211104665800),(1664,1139547611097432272),(1665,12765628834750780792858),(1666,1121528812594897041),(1667,990912328639144093),(1668,1139544860908757149),(1669,136904970092714),(1670,1139544861982810317),(1671,16108036281),(1672,1630362445917470779),(1673,9298140884736309698590),(1674,9298276039463033012423),(1675,12281397278),(1676,74962256293718161576345773),(1677,1062978719843827884),(1678,86321931624589),(1679,1139539913106628796),(1680,129206643695786),(1681,123707272380440),(1682,927841589400092687),(1683,16980254908),(1684,13208386729564038815782),(1685,1013430876397363345),(1686,1058466322848104590),(1687,981899631557959818),(1688,1135039612953395305),(1689,9150666051479267508390),(1690,1013424278992388256),(1691,5829828728713110102049),(1692,1116991675178483832),(1693,13355924648408021327914),(1694,6715326496793754263686),(1695,15101304989),(1696,124806650757288),(1697,98967590600871),(1698,1135040163111444597),(1699,9150404784419448447030),(1700,1012654900665982928595003260938),(1701,4929066279031579845472555744329754),(1702,111833718681875605451677746),(1703,4722776353871411855374),(1704,133605361016971),(1705,129756331966488),(1706,121506236194840),(1707,14832853087),(1708,1139514620849135674),(1709,810742502202212376),(1710,1053941280395296874),(1711,98967590625448),(1712,927840490828922958),(1713,1035941176207327271),(1714,981870484633411611),(1715,708167594684214036332414230542),(1716,9187564043226314096808),(1717,1139547611231748280),(1718,8486484121854260568154),(1719,8265123242997524987979),(1720,1053944579600334891),(1721,4464548966684787605536),(1722,8264979081079198007328),(1723,1008905284121591904),(1724,544988887534665760),(1725,711654509138894875),(1727,8486186851288941322263),(1728,1035926881885814886),(1729,1117019163639873575),(1730,132506722099345),(1731,133605360877718),(1732,133606300934298),(1733,86441664356074460052430873),(1734,11806492700915456532505),(1735,1008919572671356943),(1736,16644964481),(1737,837769598330101899),(1738,8744693534779314937998),(1739,1950111968992362521),(1740,122408351372412926619615298),(1741,1441218407722090521),(1742,1842040973782655010),(1743,123315045737123898500644930),(1744,1094495670428459155),(1745,109415461452963107158966287),(1746,1914089222441812010),(1747,1058466873409659027),(1748,1058466322915647623),(1750,117570471193471488694116358),(1751,1139539912234213546),(1752,1085496716705767594),(1753,132506722246801),(1754,1085496717511073962),(1755,117570471175457090184601610),(1756,1139543212648358057),(1757,576514084724531229),(1758,264946977058585738679398146062),(1759,1139543211708735677),(1760,8301994203254759858316),(1762,1139547611231649980),(1763,38689205319406831364472861),(1764,1121528814205984849),(1765,13282196222757032304719),(1766,13283268087715086483494),(1767,767614100285683726121861111835),(1768,247607957310049702933336121350),(1769,1121520016233332893),(1770,3911169165770642325538),(1771,61479310120983581885907998329176211490),(1772,8195009592078595304595242908794914),(1773,14942159955973921456143),(1774,1139544311153205436),(1775,139104396075216),(1776,1085491220019667089),(1777,132506722246863),(1778,1414189110893436978),(1779,777460802746696892727100358698),(1780,7674624745370176069774),(1781,1085497268072161425),(1782,53175488824959289673200832312542314528),(1783,200119438647371),(1784,132506654941329),(1785,224308694458443),(1786,15054155518791203438630),(1787,886401339703400408729478545442),(1788,10551947481162623221791),(1789,30225580694789333429927951),(1790,1116992773615460380),(1791,1085494517682217105),(1792,14020088509750865256508),(1793,927827293534535741),(1794,1747451634826797090),(1795,14955417426364607916704153666395979791),(1796,1121528813870096557),(1797,1121528812259319953),(1798,10551960991959693385750),(1799,8707921672962383143112),(1800,1139547061072363626),(1801,136351656837177),(1802,96723215973965199523151904),(1803,16174096465),(1804,1135026962529263709),(1805,138554572505149),(1806,1080983767805583387),(1807,13466420430076284846086),(1808,8043708243427744768027),(1809,4612109406824099479583),(1810,206716776947813),(1811,1927573629823041551),(1812,614073271440088721703009779742),(1813,76472675437228434505547921),(1814,96723363809133164656787488),(1815,720655664368648273),(1816,981886983952621703),(1817,9297978721614216740896),(1818,6863008500583537827867),(1820,76472675473257231524511897),(1821,8080601732130087682126),(1823,2914887322415409610766),(1824,62870046285209169762017416),(1825,38689869402176441069002778),(1826,85771571437601),(1829,247607957051754753504219119631),(1830,7711459685072970612876),(1831,1117005969499996217),(1832,9150404814659709632569),(1833,563003286044246048),(1834,131953476337832),(1835,927827291655487521),(1837,1080910095158149172),(1838,936836693155217423),(1839,9298212975316300472413),(1840,122407096840672632358789126),(1841,7018293135022669957784852675117087),(1842,13208386729564038815799),(1844,777502516148493539412584661112),(1845,131957100331051),(1846,708177872841491411418101317646),(1847,927843788423381007),(1848,131951596675105),(1849,86871619936289),(1850,708149460649332364503163338776),(1852,981883686357368922),(1854,9298086840441269624910),(1855,1135039057962475613),(1856,8670987648569691291786),(1857,9335137998015013822650),(1858,1135043461848514770),(1861,66800715464475091397607563),(1862,9298140900131283918875),(1863,1085494517749637325),(1864,8892384612849033019599),(1865,1117015866649149592),(1866,124806851911818),(1867,8117553796212875042955),(1868,9335038906177552965786),(1869,1117024664487215311),(1870,1135035761441079339),(1871,4722789842127486705675),(1872,1058470170803527819),(1873,1049409090042445880),(1874,5801308950768048777618012655312918),(1875,9150593983438795243670),(1876,127007821783182),(1877,74961665912330613857640519),(1878,8043618171433854951451),(1879,8670987639219748421766),(1880,9150593969137224466464),(1881,1094495116645810315),(1882,626472622208528145703354466485),(1883,9297861642867312123931),(1884,9297870667660967288857),(1885,1085491220019675289),(1886,8486484144393913065499),(1887,1139534415481405600),(1889,133606435201243),(1890,11584825526706189361181),(1891,2312459644815663563120083932020767),(1892,9150566911255912357917),(1894,837753100084658209),(1896,62871558931738411075223692),(1898,986399382491603083),(1899,8892384605701536342214),(1900,1058460275534078091),(1901,55616380669045303061651592),(1903,203417369329699),(1906,112160789479448),(1907,133054598103064),(1910,76473450475230997104951503),(1913,76473708765689471985008826),(1915,1139543210769096904),(1916,74962367019223544285446278),(1919,2596457950851484390714305753350176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172e21982ab0ba9 0x292c0f284c51325 0x2f6c01a80790b96 0x1af22e5c4330baa) (w 0x25aa4b8c6f509f2 0xd42ea85cb0556 0x13e444145cb8866 0x17cc1af4af38ffe)) (q (w 0x2e7e02e83e886bf 0x11a42308459160d 0x32762348b06992f 0x35f63d884f70f45) (w 0x292a6d5c4f7109d 0x370e1fa83fb0856 0x292a71bc0350e2d 0x292e1c4846719b2))) (q (q (w 0x292c64584c513f5 0x38dc086843512d6 0x1fda525c03500f2 0xf4a66cc88b09ee) (w 0xfec3924a4b9496 0x264c251842900f2 0xcfa71bca4b072e 0xe5c03c83fb14b6)) (q (w 0x38dc26184c51496 0xe4424e44c380f2 0x296e27c887e9497 0x38de3fb84f910f5) (w 0x28ea52dca5b0ff5 0x13dc3fd44c38986 0x130c1e94e3d911e 0x119c67f44c38636)))) (q (q (q (w 0x39262008e4788c2 0x29e44af4e5980f2 0x142c3b2895f80f2 0x1e4200846908ce) (w 0x142c4af4a799cb2 0x130c53c839500f2 0x29e653b851092bf 0x130c03c840112be)) (q (w 0x399e72c84c292bf 0x345e18b8dab1a2d 0x6a464e8c411c79 0x147c76b851108ae) (w 0x16c41608593078a 0x118452e89991afa 0x1e4200846908d6 0xf143b54dab82ee))) (q (q (w 0x1dae76b834b0b62 0x5dc68b82f71b55 0xc6c261895f1cce 0x268e08689a292bf) (w 0x345e1c881650945 0x2f7c20e89d912d1 0x172c52d85d90c6e 0x2bcc2c9851f1c6e)) (q (w 0x297460b8cff0b62 0x266c235846108ce 0x31b403c84c308d2 0x313c18d895f1736) (w 0x3042261c0790986 0x3a5459745cb812a 0x23fa4afc52303ce 0xe2460d895f1d22))))) (q (q (q (q (w 0x174234846714ba 0x1e44a8835507d2 0x287a47fc4c3006a 0x25c668b8971086a) (w 0x18c42eb82f1163d 0x1fa24eccbdf0c56 0x28ea50fc84d09f2 0x292c5584b1f91fe)) (q (w 0x2c7e18d8b1e9497 0x287a27ac4f50f19 0x2bcc2ec8317169a 0x11a44cd8a5b175e) (w 0x305c52e8ba50352 0xc6c03c8b1f08d6 0x14f44af4b2f91fe 0x27645258b070b66))) (q (q (w 0x305c597843314a2 0x6a4235846114ba 0x1e42348ba51336 0xc6c5cd8b1f0986) (w 0x2e6c53b803511fe 0xd603c88ff0636 0x130e3c684f90f01 0x23fe2348bab14b9)) (q (w 0x1e4230840f0985 0xd4640803512bf 0x20da01ac31b00f2 0x13e601a87e709f2) (w 0x176428881a91699 0x266c2358c1715e6 0x2b24ecc07908d2 0x152c26183c9004a)))) (q (q (q (w 0x25c41ad802d0b62 0x296c5d789d9143e 0x148c03c846914ba 0x2e0461b40259476) (w 0x1d6c3a685bf0a26 0x107422b85d90c1a 0x945ff8a5115e6 0x119c2308a5b0c6e)) (q (w 0x11ac60b82bb14ba 0x13e403c84691336 0x10743b2849c804b 0x18343ad874d12d2) (w 0x18dc5d78af30bb2 0x305c15d8a5d08ce 0x1e4234899b08d6 0x31b452d8e3709f2))) (q (q (w 0x28ea261c0251476 0x9429084c31702 0x2ac2012c07914ba 0x257c01244c3965a) (w 0x324457a849c804b 0x115c47e44f9804a 0xfd44fd474d952a 0x1e401284f912bf)) (q (w 0x1f9c27b8838804b 0xd044fc44f7806a 0x3a440958ed70a2a 0xaec306875b0e42) (w 0x1e431b846b1afa 0x26642ec84f71736 0xf4c0128cd91c7a 0x10041e9412b804a)))))) (q (q (q (q (q (w 0x945cd80790256 0x13de1c58a5c8257 0x254227ccc8f0b61 0x13e41e9463789ee) (w 0x5dc09580790e43 0x2e6c03c895f004a 0x4ae03c8469004a 0x5de2918e911d35)) (q (w 0x4ac5cd8e5907a5 0x16c451d4025804a 0x942198ab117be 0x10cc24e807914e6) (w 0x29cc261412b804a 0x1e4219849d0256 0x10c012412b804a 0x115c64e40438256))) (q (q (w 0x3a3c28f8e591dae 0x4ae03c8a5d08c2 0x10c0128b9b07a6 0x10c5cd80791902) (w 0x257c02180790e42 0x9603c80431736 0xee44d940439aae 0x1c863b584c392a2)) (q (w 0xf4c3b5c7e514b9 0x1424021802500f2 0x66c012c02500f2 0x940e4879c8087) (w 0x3184251419b80f2 0x1e452e85110086 0xf4e0e487988087 0x259a4afc079004a)))) (q (q (q (w 0x70c0d48d451c36 0x257a4b3c079004a 0x10e03c85110086 0x13d24afc1fd1241) (w 0x9428881c90086 0x3b0c5ff404380f2 0x16c4351496988c2 0x1e46ab8a5d078a)) (q (w 0x93449040438086 0xcf42178ab092e3 0x142e28580789333 0x32fa4cdc1b70efd) (w 0xf9404b81e503de 0x2c1c21b845709d2 0x1e44a8851f192e 0x2540d344e9804a))) (q (q (w 0x13a41dc8a5c93b3 0x10c03c850b1632 0x10a274c07912a6 0x257c458412b8256) (w 0x4ac3cc450b9086 0x13a401285110392 0x386c49d412b80f2 0x1d9453d44e999ba)) (q (w 0x5dc4b380250086 0xd403c81c718c6 0x5de0958043004a 0x259e0128093015d) (w 0xf1c4b3899b09d1 0x23146aa84a709d6 0x1c8463a803518c6 0x5dc58c851108d6))))) (q (q (q (q (w 0xd6095804300f2 0x1c84461412b8336 0x1e401a812b0a22 0xf4c28840358086) (w 0x254c72c8079004a 0xd601a804300f2 0x67c288876b0f31 0x1e427b83e70126)) (q (w 0xd601a80250086 0xf92095c1ed0b51 0x127425184570332 0x29cc39b8511004a) (w 0x9601a804300f2 0x4aa01ace2105b5 0x57c5c8404383ce 0x9423380788257))) (q (q (w 0x1f244de8832804b 0x2dd46b441779082 0x1e423480248333 0x1e420984f4804b) (w 0x920cdc6a3004a 0x66e03c819b1902 0x67e03c850f0049 0x1e420687371749)) (q (w 0x9403c8c85004a 0x1cda012c19f0336 0xe3c52e407986de 0x67e2c88b128337) (w 0x1df21e9c3c10af9 0x3adc44944e99336 0x13de56e8d0289eb 0x21ea2d4c0251c51)))) (q (q (q (w 0x1dfa351c88b1bf2 0x27c3fb4721835a 0x123a3b5c7ef0fda 0x21d24b3c0250286) (w 0x6d444c46f38de6 0x27ee0da87ee9337 0x1f4250fc99b0fed 0x250a51dc7ef035a)) (q (w 0x6c43d04a5b8442 0x4e417d894294f7 0x1ee256ec37f004a 0x11045d84af3837a) (w 0xa0c7008823114e 0x1b5c1bf848d05ee 0x25dc38786ff0e32 0x2bd601285010e22))) (q (q (w 0x352a58fc0251549 0x4e4596c025194a 0x1b3c2eb8b28965f 0x18fc17d8bc71276) (w 0x3bc46c493b804a 0x138a46cc0251b1a 0x12325a6c3390676 0x8846f28575162a)) (q (w 0x1cd437f86bf06fe 0x63c3c846bf804a 0x2c563808d02831f 0x940fe86a5048d) (w 0x2dd64fd88848d4b 0x2e5c28e83c50245 0x2e461df87e48247 0x9443a84f71131))))))) (q (q (q (q (q (q (w 0x2e6e5c884e289ef 0x1882302c2790c09 0x2cba5d5c2d9184e 0x1b044b64b2f85f6) (w 0x24ea5d8c67f12db 0x1f6c16081b70272 0x11a423588c30f76 0x29ee0d68a7a9277)) (q (w 0x2f1a49dc5b11275 0x1f4416081b71032 0xf1449d88910f62 0x142422584a709d6) (w 0x94234863f08d6 0x272c43e48199a7e 0x206422584e3077e 0x112c40c8b9a9277))) (q (q (w 0x230c6698574982f 0x188445c837f0442 0x2b5c17b8a2d12ee 0x305c012852d0ec6) (w 0x206409184a71276 0x305e4e5888c9277 0x112c27183bf1276 0x39c457a493b9032)) (q (w 0x223444d88b90b6e 0x181c2388abb10fa 0xefc25381231276 0x20643b1844b09c6) (w 0x2bd62d8887c9277 0x1d8c2d8809f1171 0x22c04781e4984f 0x4bc2eb81a70b9e)))) (q (q (q (w 0x27ec3c78bab0c42 0x2a9436089770352 0x309c44282f715ae 0x107422c843715ea) (w 0x943b1851f160e 0x2e4421b804295eb 0x69c4e6808b011e 0x129c596812f0f1a)) (q (w 0x6fc08282f70ec6 0x1bcc4988ad4965b 0x129c43a8b2d0fda 0x2d12498c0250ec6) (w 0x1c542f0862309e2 0x1de4277886b12ee 0x226c012856b15ae 0x16c446182f70ec6))) (q (q (w 0xefc1d38931094e 0x24c62258481078a 0x2bd449885b11119 0xefc5a684e7094e) (w 0x206422584e3078a 0x272c44d49319276 0x1d7c4e58e709277 0xefc498893b08e2)) (q (w 0x305c225881909c6 0x206422584e3077e 0x1eec0d987f89033 0x1fc2498c025154a) (w 0x290a49dc8851bf2 0x1b3c3698b2911c2 0x190c16081b7064e 0x1f8444984a7132a))))) (q (q (q (q (w 0x232c3e0802509ea 0x2064234846b1a7e 0x29642d888c489eb 0x206422584e3078a) (w 0x9447644f589ea 0x9455288849033 0x2b5657988989487 0x17a43e981ad0fe1)) (q (w 0x2bce19c8c068bd3 0x16c257ac1bb0fa1 0x29644e54b2d99ca 0x1cd639a8d109757) (w 0x9455281bb0fb5 0x3644253889b180f 0x13d45d68bab182f 0x13745d5889a984f))) (q (q (w 0x39c261bc4f5184e 0x313e0128aa512ae 0x946c88e711549 0x2eac2538c3712ae) (w 0x309e27a8c2709c2 0x1f4c6b7813914b5 0x296e01284691132 0x11a42258b9109c9)) (q (w 0x1afc01a4c37984e 0x88438c870f0cc2 0x19147388500806b 0xd445c46bf804a) (w 0x296c2388c370d7e 0x17b4225880f05e2 0x129c27a8c2708d2 0x296e09c8b28806b)))) (q (q (q (w 0xd4594cc371119 0x309c23684f516b6 0x17444c686c6806b 0x35dc10e828b05b6) (w 0x24bc2b08583136e 0x9409c82f10bda 0x263623487d31136 0x1c3c3ed802514b5)) (q (w 0x17b44c68ddf0d7e 0x2ca435fc2f108e2 0x13941df83c50772 0xd42f6844b101e) (w 0x309c23484a709ea 0x13d4613846d16b6 0x18fc32188ca806b 0x112c5c884ea89eb))) (q (q (w 0x26360128b3689d7 0x13d418b8c631c36 0x296e275803510b2 0x2ca63d181b70f85) (w 0x2ca259bca7b0632 0x2cdc52d4a7b94f6 0x13ae01a84eb10b2 0x13aa52dce031105)) (q (w 0x1f82275c4e708d6 0x11ac53d4b29835a 0x309e31f8892966f 0x30de3ca81fd0f0d) (w 0x139e273846909d5 0x2d342258abb0901 0x2d363af885e89d7 0x33b463a4c6d90a2)))))) (q (q (q (q (q (w 0x9458a81949903 0x139c6408c6c962b 0xa0c4e84c85806a 0x1b3c06180f50282) (w 0x27c6338b1512ee 0x20ec0448ad711da 0x205443a88990fe2 0x2a94012889510ca)) (q (w 0x9454d4b15804a 0x1d8c18c8b149537 0x129c2738c851902 0x323c55288a0991f) (w 0x139c6408763094e 0x32166428317004a 0x11c427183bf09d5 0x320452144eb8896))) (q (q (w 0x139c2538c85184e 0x296475185b29487 0x1fa418d88330572 0x1d8c42e8851036a) (w 0x112c3024c85804a 0x9240fd85d104be 0x6340a08ae9054e 0x107468183190fe2)) (q (w 0x1dd404f89830d6a 0x226441d868515ae 0x16dc253886510ea 0x946408c850ec6) (w 0x181618c86f2831b 0x255c3b783a70ded 0x1c3c68184f10186 0x2b5c476809f1306)))) (q (q (q (w 0x1ff43f987e70572 0x39cc0da87ff0fee 0x63418c84f1804a 0x18143b185b7094e) (w 0x290c01a8c81190a 0x290c642831709ce 0x63601a84e71902 0x213c442831913f5)) (q (w 0x290c64084eb031a 0x215a0c6c4e7006a 0x2262275c84d013e 0x27c4cd4605813e) (w 0x23b669f84e68def 0x266e27a8b151105 0x13d44cd8b1f0c09 0xc6428f8b07083a))) (q (q (w 0x1bdc3b54a43862e 0x23b452183190de6 0x13d4583841d09d6 0x147c4128035094e) (w 0x9472944eb831a 0x11c476646f790a2 0x214442f84a70dee 0x1bde275803508d2)) (q (w 0x2a9443a476b8632 0x2572521c0250ec6 0x1ad45248b158492 0x181420e87750baa) (w 0x9428f88971076 0x1d8c5218aa50c0b 0x7542294a43804a 0x11a42538a4288a7))))) (q (q (q (q (w 0x39ca521c18d09d6 0x290c379860508e2 0x13ac2348763094e 0x1bdc18b876b031a) (w 0x32fc13c865089d7 0x24841538249017a 0x1dd415c81fd0d6a 0x16dc44883171072)) (q (w 0x22244278811110e 0x52a302c025184e 0x319c0ca80f301ea 0x1fbc4fd80891d3e) (w 0x7f43bc865f0632 0x213c408886302da 0xc5c41c414b804a 0x181423488850296))) (q (q (w 0x21cc4278889184e 0xd40c6851f09d6 0x1bcc4cd414b89ce 0x226c2788aa4831b) (w 0x16dc2538319031a 0x52c42c8d3f09ea 0xc5c012803509ce 0x63601a814b10b2)) (q (w 0x941ee837f1171 0x1eec0778e0c89cf 0x13ae01288430ff2 0x39cc28087191212) (w 0x11c43b183191136 0x216418b802510fa 0xd4253818d08d2 0x52e0a5888d0296)))) (q (q (q (w 0x35d20c6c44b1735 0x2162278c8511d9a 0x18161df83c50b62 0xd4476844b09c6) (w 0x1dae15c8a868def 0x1fd20c6c8ed0319 0x22c24cdc1fd1afe 0x4c12f495d92ba)) (q (w 0x123c021832b009e 0x174420e8437091a 0x942db85d704fe 0x230c15c876f12ba) (w 0x210c2c1822f05d2 0x1ad456b8983094e 0xee401287610eea 0xd422584e3078a))) (q (q (w 0x6340a581230dee 0x48e37b831711da 0xd4302414b88d2 0x6360a5844b09c6) (w 0xba645881fd1085 0xc6423889311135 0x48c5cd8763094e 0x48e0a5844b031a)) (q (w 0x112c2718b911119 0x2eb4091c8ed0246 0x21440dd8eb08297 0x1bde2708956831b) (w 0x2174278818d0f96 0xadc6cb418d894e 0x203c3d5871905e2 0x129c22584710a02)))))))) (q (q (q (q (q (q (q (w 0x9442887cb0376 0x13c62f689471066 0x13c43b0c4e11785 0xd40a58123031a) (w 0x13c60128774831b 0x38323bac2490ba9 0x632476c02512de 0x2da419f49318632)) (q (w 0x13945c88c1692bb 0x21d24b7c14b0896 0x6ec44d49fb9cae 0x313c44d4a438fb6) (w 0x264427084a71362 0x48c4b78b5b09ba 0x227c0da87fc92df 0x20ec0da87e6950f))) (q (q (w 0x2a9e0128aa6954b 0x2cb25cdccfd0fed 0x15842da4c178b22 0x147c4be8785184f) (w 0x2cc3cc4c4f963a 0x157410acd6b042a 0xc1c72a455d83a6 0xb7c4be4c818616)) (q (w 0x313c640855d0a3e 0xc2c1df83c71262 0x203c2728629060e 0x11a42f6818d0896) (w 0x25bc238812312de 0x85464d87988abb 0x11c449881d3184e 0xc2c1df83c71a82)))) (q (q (q (w 0x203c2728629060e 0x17b40c6814b0896 0x48c4b7855d05ca 0x636091896f0ec2) (w 0x52c225860509c9 0x48c4b78761006a 0x1e02091c18d062e 0x2914440414b8e42)) (q (w 0x8560128712831b 0x65a0c9c0250325 0x942824197804a 0x1406012850085cb) (w 0x12420cac0250329 0x942474491804a 0x1236012848c891f 0x13fa281c0250a05))) (q (q (w 0x9424944ff804a 0xf6601283d88927 0xf5a1edc02507b5 0x941ee43d7804a) (w 0x141601289ac87bb 0x2a8a2aec0251565 0x945744605804a 0x1c4e012876e8c53)) (q (w 0x2b5a31cc0250c71 0x943bc4721804a 0x1dde01287768edf 0x1a1a3bcc02515c5) (w 0x945da4687804a 0x23ce01288f29263 0x316a4b7c0251551 0x9447c49ad804a))))) (q (q (q (q (w 0x29160128bd091f3 0x2f72478c02511e1 0x943b94aa3804a 0x2aa60128d668ee7) (w 0x2b823b4c0250ed1 0x944a14ab3804a 0x2b5e0128d8a9287 0x35ca570c0251af1)) (q (w 0x942b64ae3804a 0x28de0128a368adb 0x371a574c025164d 0x945734b27804a) (w 0xea601283a895cf 0x388a5dac02518a1 0x947214bd1804a 0x1936012864c97bb))) (q (q (w 0x23ea613c0251975 0x9475248fb804a 0x2b660128ad8989f 0x31a628c0251dfd) (w 0x9449c40c7804a 0x2e2e0128b8a9273 0x2b4a07cc02501f1 0x947064ad3804a)) (q (w 0x28360128a0c98b7 0x180a012c0251281 0x180e67786150b3e 0x18fc57887070edd) (w 0x16562ca85b09283 0x1cda4a1c1391285 0x36f43e54af188f2 0x3206427884d10ae)))) (q (q (q (w 0x2f0a642c38912a1 0x602647c95107f2 0xc6c4224c9180d2 0x32766d988c0992f) (w 0xf6a652c08d07d1 0x12ac2814cbb8112 0x4d40ca4cd987de 0x367c027865499bb)) (q (w 0xb9267ec50307b2 0x1b6a6a2c8d50e1e 0x2b0a061c43f0186 0x167c66046db886a) (w 0x1564163821a9a97 0x1bac281421b840e 0x46405c8192858f 0x85c66040b981d2))) (q (q (w 0x2941878edb0b66 0x3740c081830146 0x85e4d88b3516b6 0x28c18a828f1db5) (w 0x3740c0818300e2 0xa3c5c88a56851f 0x69c46089b1042e 0x1f743cd8319029a)) (q (w 0x6a40de87bd0376 0x1c3210bc1b50ff6 0x1c3a147c08f0116 0xfb427f86eb9032) (w 0x2cd668e80aa94af 0x295e256864514ae 0x2c469381790151 0x223c01b8a571192)))))) (q (q (q (q (q (w 0x69c0a781510e1a 0x1f743cd8217051e 0x1fec0de87bd0376 0x1ef408281a9036a) (w 0x85e0da81bd0ff6 0x18e252bca590165 0x11ec4a94d559212 0x104c3f28aa09aaf)) (q (w 0x1e6c10b889d1182 0x2a864bb87208fcb 0x1cc0c081250165 0x85c0e8889c9acf) (w 0x1b5c31c47e58fca 0x1f963f2879a9ad7 0x35ce20989cb1bc1 0x22740d887fb1182))) (q (q (w 0x1f943de879b042e 0x1a40a78180842f 0x15a60f985688fcb 0xbc43de82b7064d) (w 0xc6c64c8d67108a 0xa3e10b828f029a 0x325a6bac2210ef1 0x2ba64bc7bd056e)) (q (w 0x1e6c0e08073051e 0xfb41678327132e 0x1b3c10b8b1f094e 0x2f0c2388c971032) (w 0x265e044882c851f 0x283264bc33d14b9 0x191422581bd0582 0xcf47738c97113a)))) (q (q (q (w 0x325c5e188c6992f 0x29644a84c97867a 0xdbc1b48a949af3 0x171438184929afb) (w 0xcf42038cfe8e07 0x158c5eb4d8b8672 0x365e67d87fc8ac7 0x124a6d5c5151179)) (q (w 0x387c2c747018e02 0x1d8c23484f49b67 0x1d8e1dc839e89eb 0x1bc637889090329) (w 0x226a6bbc6451aed 0x27cc4c74dbd8c8a 0x36f423184f51786 0xc2c6bb4dc788d2))) (q (q (w 0x35de27a8b090c5a 0x371c4c88e491b21 0x15846bb4dc789ea 0x35de32288968ac3) (w 0x2162701c6451131 0x191444e4e0d84aa 0x388e60289529c3f 0x21d26c8c4691b21)) (q (w 0x34ea714cdc70c8a 0x14d43918a2d0442 0x124a71bc5151c52 0x1d143238e610846) (w 0x76c112858f0e82 0x1c8c3838a2d1a76 0x1c0a391c37f0e52 0x36ca381c42304b2))))) (q (q (q (q (w 0x18d46814729844a 0x1984383863585b6 0x1ca469d873f0e7a 0x1d161bf86170e06) (w 0x1c144df84430b7d 0x25e469d841f0e72 0x51c0a286470e52 0xd1439188cf0e8a)) (q (w 0x14a471b83290686 0x145471484f50c2e 0x2fdc22187508e0b 0x15bc39c89bf090e) (w 0x1c8e3228894890f 0x51e0a382250c69 0x12320a2c1450e05 0x1b8c20f8493090e))) (q (q (w 0x51c0a286550eae 0x14dc29a80210686 0x196c38388cd119e 0x1cfc39c873d0cc2) (w 0x153430887050ade 0x2f0c1d3859d0b56 0x36f427a86170a2a 0xdfc39189910c0e)) (q (w 0xd45dc40219c52 0x8470f85ed1786 0x26446e384f51296 0x316462a40219b7a) (w 0x380c010846d12ea 0x36f44c88dc709ea 0x1afc29040219aee 0x25d4316857d1296)))) (q (q (q (w 0x184425384e10772 0x30842c8892f18b2 0x264427a8021173a 0x18442b040219b7a) (w 0x31146de89910b56 0x264427a8021128e 0x311458e40219b7a 0x36f44c884f50042)) (q (w 0xd62318bc08043 0x5160108dbd1322 0xf0431586110b59 0x371c27a8145082e) (w 0xdbc52c8dbd1322 0x51623080218042 0x51e0a28a850041 0x33fa20fc4d9175d))) (q (q (w 0x13d41ba8145028e 0x13d462681470b56 0x103c28841458042 0x5146c841478392) (w 0xc6c42140218042 0x121e04d81a6828b 0x12362ce85911561 0xf6227aca850b55)) (q (w 0x4bc41645358de2 0x158624e8a0906f6 0x244231ac59f17a9 0xb6a35fc1430e02) (w 0x1f1c3e946f1928a 0x3392381c02110a2 0xedc58947058b22 0x8d431847238afa))))))) (q (q (q (q (q (q (w 0x1ce62cf8a051722 0x236239ec4a70a05 0x12cc59747458362 0x20b62598ae88ea3) (w 0x15d246cca2f0e41 0x2a8a4a3c1db03be 0x29fc3bb494b826e 0x26e463a8eba9323)) (q (w 0x29fe2568500945f 0x3932574c8d70325 0x15642d94b2f814a 0x1cc20580b297ab) (w 0x313606e818097ef 0x1dda62acccf1901 0x9141534c819446 0x355e6ab81d0999f))) (q (q (w 0x1242328c27d0ca1 0x17ec6714d77895e 0x13545d34ce383ea 0x7345174ba792a6) (w 0x28be14d8dcc839b 0x26425a4cbb31691 0xbac250499186fe 0x26143fe4d918b92)) (q (w 0x36ce5508622930b 0xb6a6dec3b907c5 0x197c34381951c96 0x371e39086c10ede) (w 0x2afa701cbad16bd 0x12f44784e1f8eb6 0x4e46bb4e298c7a 0x272e4e585109aef)))) (q (q (q (w 0x46400a828513a1 0x560cb811b0172 0x1dca05cc2f71b65 0xda4607411b8bb2) (w 0x25a2142c3e707d2 0x33e4250477388ce 0x6b43e34969893a 0x5600a832693a3)) (q (w 0x33e608681130e2d 0x15d26d9c0210e41 0xae442e4c819902 0x1f4458187ca9c6f) (w 0x119419f4e3d8f86 0x22340a188589c87 0x395e25380b89ca7 0x26a272cc3b30d15))) (q (q (w 0x1de24d4c1f10b3e 0x15bc4344e6184aa 0x23ea733c32b065e 0x71418e4e778042) (w 0x361405680af06f2 0x2f4464b88c89cf7 0x39ec18d87fb1d0f 0xe3402b888f067e)) (q (w 0xd5c1f382170a5e 0x39ee1f4885b0696 0x15cc744c5890b61 0x3a1c19f4e8f8442) (w 0x22ec7408bbf111e 0x1fec6d98a2d1d1e 0xf9c1bd82170636 0xd5442d85210696))))) (q (q (q (q (w 0x2af429c4e8787d2 0x84278865b1d1f 0xd04743884503fa 0x39ec1f483551166) (w 0x2f045f548b39182 0x35ae6b587c697d7 0x32741f68ae11139 0x23ec2a6879b0b66)) (q (w 0x211415c8021042e 0x231a64ec8c10636 0x35aa624cc9d1892 0x70c3de87dd056e) (w 0x211410b8c4b038e 0x8418c885b0636 0x35ae6248c9d118e 0x1e6c2c48e571a55))) (q (q (w 0x31246b588c90b62 0x3126010831910b6 0x216c10b828f11e5 0x312444e80210632) (w 0x15fa147cc9d118e 0x23022bfc631046a 0x1014459428f851e 0x355448848b39182)) (q (w 0x85c459807b1893 0x8442d828f0ff6 0x148429e8d849167 0x14bc2028e81152a) (w 0x193c1798dec993b 0x91c0ca801d1b5a 0x206436782210a0a 0x18e433089090d4e)))) (q (q (q (w 0x16245474d2b8042 0xf9c1bd85731ad7 0x1c845168d2b00f6 0x223c64e88bb0442) (w 0x101418e82991166 0x85c41388a910da 0x8442d828f0ff6 0xa6469548b39182)) (q (w 0xb64179864e993b 0x3812695c1911b6e 0x34ac34386291b5a 0x8431c8661139e) (w 0x37b60fc89e09a57 0x1e6a6aacd550329 0x1d2c25048b39166 0x2fec19e8ce90e97))) (q (q (w 0x1f744d88beb1766 0x223c09781350f36 0x18e44848df9032a 0xa3c3fd82170112) (w 0x26c643f88c10042 0x2fae0448c9d0639 0x318625183b718c1 0x21fc4d88beb1175)) (q (w 0x209c454886d1166 0x216c14787fb042e 0x26c61a68ae49167 0x27cc4ba8bf9141d) (w 0xe544bd4ae587fa 0x2424073819292f7 0x2e0e1db8b8297d7 0x2b4a349c0cd0d25)))))) (q (q (q (q (q (w 0xce44ab4bf981de 0x377c5ce8704993b 0x2f044f9809c9caf 0x39ee0a9817e813b) (w 0x11d623a847b17fd 0x1fc2743c08907b9 0x3a7e73987b30362 0x29ba4d0c9a1112d)) (q (w 0x308c3ec4a6f9646 0x3a8e010876e9847 0x3a1a752cd130fe1 0x32424c5cc5b1316) (w 0x6a42f4891902ae 0x1403580409d63 0x23ae475819680d7 0x217c3f08cdd0ffd))) (q (q (w 0xb142f886149d6f 0x17c603d88ea858b 0xfa2475c0d303c5 0x224a760c3eb076e) (w 0xb642488e3d05f6 0x2aa433f86c11306 0x388c2884e3d9aca 0x3802711c4011d7e)) (q (w 0x25dc16c89670b76 0x50c33f86c11306 0x16ba2ddc4ad1222 0x117a4b3c9f3173e) (w 0x2e7e1aa8437021a 0x1c32700c4cf175d 0x2822765c16302ca 0x147a19dc33b0852)))) (q (q (q (w 0x15064e484330a82 0x3b3e2f9842f0ba1 0x17a204ccca50131 0xcf423f4ed38eaa) (w 0x3b5e2f685cc88ff 0x2b6a115c22b1979 0x18f46134adb867a 0x268e00389a2984f)) (q (w 0x29a25e3c63f178d 0x7043f24cbd89ba 0x29fe31e8a7e8fcb 0x24e2063c641018d) (w 0x264c52549398c7a 0x2b762598adc9497 0x313a035c1f100d5 0x18f45c54c4f8316))) (q (q (w 0x3b7620084f89717 0x2d1a10ac6410429 0x11f423a4b478a4e 0x266002809888eb) (w 0x314256cc63d15b1 0x16743184c518c76 0x30e19680c29dc3 0x2b0a6b3c1cb1acd)) (q (w 0x76c39445658aca 0x301e0108c068e53 0x1daa771c645163d 0x6ec67a476b8c86) (w 0x190e3218a0c9dcf 0xf9a31ec63d19f9 0x31a506c4030126 0x7d430140c78c0e))))) (q (q (q (q (w 0x46e31d811a8c07 0x1dca05cc63f0171 0xd542b2463f88d2 0x142628488fe8acb) (w 0x3b9a320c6411b75 0x50c00047738c8a 0xc2c1838d408003 0x18bc1e28cde91ff)) (q (w 0x36ee15c87e699fb 0x2712773c5270a6d 0x189c2504ee9920a 0xb475442e385c6) (w 0x30e41f3462781a2 0x31f425148d391a6 0x1f4a61cc4c71c06 0x30845584c7d8272))) (q (q (w 0x3afc5d08407088a 0x3afe1db839c9c07 0x3bae02c805d122d 0x244a766cecd10a1) (w 0x16c2489c2f71762 0x20e2391c5930e46 0x60a5d8c7b101de 0xb0442e42398472)) (q (w 0xaec3894eef8f56 0x21cc0a1884c9de3 0x364c1184ef58fda 0x2aa475681949b27) (w 0x10dc13685d49553 0x5ae02c816a9d5b 0x17a24a4c9491125 0x1ff277dc1a9030a)))) (q (q (q (w 0x38dc4194efd9b76 0x210c15c88c29c6f 0x67e391819e9dff 0x3c066e2823b15fd) (w 0x2244781c2b9178d 0x35166a281949e0b 0x1fc2783c0ff1db5 0x12b44414d8f9b1e)) (q (w 0x3c2e044887c9e13 0x843754f0d8ff2 0x3c3e07f80d88dd7 0x26543e5830110bd) (w 0x34262fa8d08932b 0x2d1a784cf0910e5 0x1cc0c24f119016 0x15f411b85869e27))) (q (q (w 0x100c69a8a0c9e2b 0xe5c76a4a3f947e 0xbdc12a88c89a6b 0x160a76ac2db05ba) (w 0x29646294b8d971a 0x39c42804c538896 0x391672287909e2f 0x17d41468a4d0ba1)) (q (w 0x3504414833e851b 0x367a146c28d0f0a 0x20a628082e507e2 0x29363d182c10ff9) (w 0x3b865ad8ee1067d 0x15c278cc30d14f5 0x37473d4f1b99a6 0x13745448a649cf7))))))))) (q (q (q (q (q (q (q (q (w 0x2e7c28f85d49513 0x1e8a78ec26b086e 0x33ac3c04f1f88d6 0x2616234898499d7) (w 0x36ca675cf1d19d5 0xc043b44f2192ee 0x1f0c3ff84a71e47 0x1fec4a987fd18ea)) (q (w 0x1cdc0914f2588d2 0x2c642e94f259e4a 0x2c922e9cf250802 0x31d43e187ff094e) (w 0x254c2d88589130a 0x254c4c28aa10a1a 0xf62286c7f90ba6 0x35ec3e545d386fe))) (q (q (w 0x26166b2884f026e 0x1f3a550c59f1471 0x8845da4b1985ea 0x164458b8562964b) (w 0x34c06481808ac7 0x38d441c427584ea 0x1fe40d687da9acb 0x10743ba8ab29af7)) (q (w 0x1c1c09c89ad05ea 0x11fc52e47758ede 0x1e746ab889e88ff 0x26b60db81bb0f7e) (w 0x2ed271ac6590245 0x3352792c13905ea 0x2043524cd5800e 0x16642bf4f27843e)))) (q (q (q (w 0x33bc1e08aba8aff 0x3cae5f789f29e53 0x2d82796c51d120d 0x37725b0c7bf13ca) (w 0x1cd43674ddd89be 0xee44a881228e6b 0x3cbe2ce8631099e 0x832798c9b30245)) (q (w 0x3cc42198a55055e 0x269c6a085f50c5e 0x155c5b28aa10a92 0x3cbc19f8c2106a2) (w 0x2e0439149a79a4e 0x1e840dd87b29543 0x6f40db87d29e5f 0x145442a4f319e5e))) (q (q (w 0x33844204f3390ae 0x3cd67008c2099c3 0x35f65f78d7d067d 0x306a79bc0210c71) (w 0x31d45344f3987ee 0x3cee399855294d3 0x2d5a79ec69d044d 0x11ec39b4f3f8866)) (q (w 0x3d0e32f8ea29e83 0x6c47a2c1cd0ef9 0x2576641895c9e8f 0x1272382c705125d) (w 0x10cc20b83e1077e 0xa4c0c2441786de 0x3d26005806901ca 0x1f5a7a5c1430925))))) (q (q (q (q (w 0x33f27a6c8b70602 0xee45764cfd8bda 0x15546184f4f877e 0x10bc2f785d09ea3) (w 0xa41558ec1067e 0x24cc618855b06b2 0x7d413a42ab9e7e 0x34841e182b10462)) (q (w 0xcfc687847103aa 0x2ecc47e842908d2 0x24404b802902ce 0x27fc53e8317152a) (w 0x82c00282ab0a46 0x3d442ad8afd06b2 0x159421d42759862 0x2bf410580051d2a))) (q (q (w 0xd6618d8e9e8557 0x9d67a882750555 0x2222155c0290cc5 0x33aa217c7f517a2) (w 0x9244da87891c7a 0x38c407282b10302 0x2bfc18b8af90c26 0xd64619851f0b56)) (q (w 0xe2460d83bb077a 0x25c01581d506f6 0x11c42368a7500f6 0x31ac4e28aed1786) (w 0x44c1ab8a67195e 0x7562348275000e 0x75413ac3f71785 0x44c63541d58f32)))) (q (q (q (w 0x7560ea809106b3 0x1dc11f83c50309 0x8fe0898a6680ef 0xe661cc8c010b05) (w 0x1922b2cb370bd1 0x1c941c6806d1802 0x10743584663811a 0x53c04581a68d63)) (q (w 0x29d6049893293ff 0x29f62a1845d1249 0x2f0a49ec93d178d 0x35045204a959e52) (w 0xbc6354a419a86 0x2cde4f080d1181a 0x303a606cec1067d 0xd541f184c316d2))) (q (q (w 0x30c652c84c38246 0x36c4657c5950461 0x42c5614ceb87ee 0x25c04a81e7086e) (w 0x7044ff4d0f9d52 0x30361aa8c0c93ff 0x174429e80cf08bd 0x36c63088d438b9a)) (q (w 0x76c0ef8d3b103d 0x370403885a49c63 0x1444591840f1512 0xaf44c645a589ba) (w 0x22a441386571b3a 0x370663b8dd09513 0x37464dc87371d75 0x3a02578caf108e5)))))) (q (q (q (q (q (w 0x302c2b9497b92f6 0x14145118da29817 0xd947884da38eee 0x1c4c47d82870886) (w 0x140417283b1131a 0x8443688270dd6 0x1bae3de82c1037a 0x2f0a47dcaeb0f79)) (q (w 0x3b2c21a8e3d94c2 0x101429789c50e1a 0x3aee14787fa9d03 0x20a2765c2cf1165) (w 0x84454886d1512 0x3a0443f4a89837a 0x1dbc38a88c71512 0x352c5474a898042))) (q (q (w 0x167c3184d4b9c16 0x33cc6604e818616 0x2a244648bcf1d02 0xfb4765885b118e) (w 0x129c0de802111e6 0x1bae37587bd11f6 0x211642283171165 0x2642375c6eb1181)) (q (w 0x352c151887f0482 0xc0c463827904fa 0x13c44c688e113ee 0x164445d86390d76) (w 0x2cec31885d70b12 0x22a441382cf061a 0x232425787dd094e 0x6f415b88c1095a)))) (q (q (q (w 0xfc447948b38042 0x263417981e90dc2 0x302a463c2b7037a 0x1ddc3fd8a230126) (w 0x162445d822117f2 0x23042028a8f1bbe 0x216c463887f0042 0x12a425588c91166)) (q (w 0x22a44368827095a 0x223c5758021037a 0x1bae42286eb0f7a 0x23cc25483f10dc5) (w 0x1dbc38a8cd9163e 0x1bae375879a9167 0x2062463c2b71089 0x27de36788fb8042))) (q (q (w 0x85c0e787dd156a 0x22742098ddf1192 0x104c4e5879b0dd6 0x2304375889d0f36) (w 0x2632463c7bd118e 0x191c32782bd05fa 0x3b461f87dd0266 0x224633819501d2)) (q (w 0xa3c3fd879b1212 0x18e4413886d1152 0x1bac44e82170042 0x90c6d14a898f7a) (w 0x3bc4224aeb8a0a 0x2304547858915d6 0x1e6c544887f0806 0x231c45d828f0ff6))))) (q (q (q (q (w 0x1ef4375889d042e 0x100e235828f8042 0x124a375c4a7163d 0x1c1c09e8687017e) (w 0x1a41d147bd8ede 0x16c40e5859d015e 0x12bc46487dd1bbe 0xf9c44e8483095a)) (q (w 0x1fee1478403080a 0xe24147834b1c85 0x211620283e907ce 0xe8c182826317e9) (w 0x1cc034870d1982 0x2c405780370076 0x4dc3ee81cb1bd2 0x2c0c248885b025e))) (q (q (w 0xdec422888f0ff6 0x1dbc383828f07ce 0x98e46084050042 0x23244aa8c971425) (w 0x14042578c27111e 0x100c10b8021113a 0x13cc1598eda8ff7 0x60c0c082f10146)) (q (w 0x1fec3ee81cb01ba 0x39c0978501094e 0x23428281950e1a 0xa3c131807b0122) (w 0x23042018217113a 0x843b787150cbe 0x4bc6b3895684c7 0xa3c32f8089032a)))) (q (q (q (w 0x98c43f88f307da 0x1c5444e8501094e 0x100c10b80210ede 0x36c17e8066851f) (w 0x1b8c25b81e90cca 0xfbc09886530c8e 0x3a1c1ec8361003e 0x19e09980bb0112)) (q (w 0x19c1bd86eb0945 0xa3c3ee8137111e 0x2246338195025e 0x197c377826310fe) (w 0x21b4413876f0cf2 0x85c44e80211152 0xb1c1ec40678806 0x1294250837b094e))) (q (q (w 0x1c3c39e849c81b7 0x65429a88d506f6 0x1e6a06dc0db025e 0xa92033cebb00ce) (w 0x1aec077868705a6 0x251466e41318c72 0x98e6df8a0e842f 0x2632147c48507ad)) (q (w 0x2d1a163cd9d0572 0xfd460d43d786ca 0x2634169862887eb 0xc52201c0210d0e) (w 0xdec55b44f39c12 0x1d54269841d0946 0x94421085c48a6b 0x1d043a186470d36))))))) (q (q (q (q (q (q (w 0x12c00d858f16ba 0x1a9c694824706c6 0x1d3c3bb88f70c72 0x145464083ad0e42) (w 0x1ebc72487ba84a3 0x29741dd8d528843 0x199623087af07f6 0xf8c23484611a29)) (q (w 0x1ebc1fd84210cca 0x202a210c51f08c2 0x1d9c304861f0502 0x291440c843f0eb6) (w 0x176431d86050236 0x3bdc2d887c10b12 0x1efc1d387ad0f4a 0x19c3dd87b70a2a))) (q (q (w 0x297423484670842 0x1ee423087af07f6 0x25441c48e908503 0x1ebc23083fb0502) (w 0x1eea140c7bb14ba 0xa063d782811dba 0x29743dd8a851919 0x3c64321442188c2)) (q (w 0x1f042eb89530c5e 0x18ba31dc6050e26 0x1c4c32185d71e32 0xc5c63189530ccb) (w 0x11a43df83190042 0xbac2e8467988ce 0x1a6e68b843319ae 0x1bae3d08c3f0ef9)))) (q (q (q (w 0x1f0418c87a31282 0xa0421087b90cf2 0x1ec439b869a8cf3 0x19c38985d70cf2) (w 0xc640108c630c76 0x1efc52e8467062e 0xa0421083cd08d2 0x19e62198ba28c77)) (q (w 0x15343dd858909e9 0x19a27ac6090c3e 0x13d42eb85d90cf2 0x1eac23487bf08c2) (w 0x18e433084670e6e 0x18ec40c87670eb6 0x13d631d87ab05ee 0x11a461c84331411))) (q (q (w 0x16743dd467988ce 0x297459282f10c62 0x108431d87ab0f72 0x19e409784670e6e) (w 0x13d601084f50f82 0x190c631831b1ce9 0x8431c89090f7e 0x1444207877c8cf3)) (q (w 0x118423486790352 0x13d43d8863b0f56 0x103e23389530502 0xa041108add0dd5) (w 0x2632140c4210f72 0xa043d5442198c6 0x1f0427a87b10c76 0x12241ec4281881e))))) (q (q (q (q (w 0x10860108420881f 0x28a203cc0790245 0x332403344898b12 0x18ee1918bb489eb) (w 0x19e625484ab12f1 0x19a147c28f09fd 0xfc427e89251666 0xd0429d828f0a26)) (q (w 0x1ea4097845f03fa 0x23c18d8319034e 0x1ed43d28007021e 0x191a147c41d0352) (w 0xa9c1548e05018a 0x1ea407381fd1e4e 0xc6418d896b1d9a 0x10743da87ad0f4a))) (q (q (w 0x18e435d852d079a 0xa3c3d986451ce6 0x3a8c38a87070dde 0x63c739877711ee) (w 0x1f02147c7b30c8a 0x3c5c6ef85830d92 0xfb4191821d0f72 0x91c1bd837f090a)) (q (w 0x7fc1a283dd07b6 0x1a9c3b3828f010e 0x18e440c86ef0e2a 0xa3e3d986451d46) (w 0x3d22242cf490fc9 0x1a6e0a787e5089e 0x1b2634d8a59015d 0x63c797808b00d2)))) (q (q (q (w 0x1bae3d98e730352 0xf74191848b1565 0x122e12a8ea30dde 0xdfc3dc851d0a0d) (w 0x3a8c37783dd06f6 0x69c03d848b00ce 0xd041ad87a7029a 0x1ea4375849908be)) (q (w 0x191418c831b1d9a 0x6a43d98e731e5e 0xa3e14787b7083a 0x1ee404f84fd0ba5) (w 0x122e32287bb1cae 0x122a2e9ccfd00cd 0x69c03d876f0dde 0x39cc32281a912b2))) (q (q (w 0x23c24c81a68917 0x122e73981a90916 0x11b412a89e50c51 0x6140918b5b00ce) (w 0x122c4ff806901ce 0x39cc18d87a90c8a 0x122e1e684830352 0x1ee431885910f75)) (q (w 0x1c1c253849306fe 0x4bc322876f154e 0x2994315448b8916 0x28a43dc46eb86e2) (w 0x31e437585890b22 0x19143bb8a230f76 0xdbc01f80b28dd7 0x356c3758b5b02fa)))))) (q (q (q (q (q (w 0x122c0d48311061e 0x3cbc14783191d9a 0xfe0c787b31ce6 0x160c10e8a5f0d15) (w 0xdec1be87b90b12 0x2aac04f80b90cc2 0x12b432287a50c72 0xfc3e083191d9a)) (q (w 0x39cc18d87a9051e 0x1cc057403f8f66 0x2b2a0bec3f90173 0xa3e482833f0696) (w 0x1a424c8c3d0f4d 0xdf604989c5015e 0x1ebc1be84050f75 0x63c7398f2f007e))) (q (q (w 0x28c201fc7b30352 0x1e9a1bec25513da 0xdb40d38435011e 0x9544b743f98932) (w 0x134c033821d0f82 0x33a45c7839b00ca 0x1eec1bc85a68917 0x169e002806b0152)) (q (w 0x169c269833b0909 0xfe404580690916 0x1ec40a883191d9a 0x3cbc18d87a9007e) (w 0x1ecc0d4818f1ce6 0x122e2688bc287f3 0x19a2d3c9c900cd 0xa043d9463992da)))) (q (q (q (w 0x1fb46a288748c8b 0x1ff457087f08dd7 0x1c8606b84a08e1b 0x135e26b8a851ba5) (w 0x380a39ecbad1749 0xa023a1ce23098e 0x1674596476f81de 0x131c250479b8672)) (q (w 0x1f9620089ca8fbb 0x19a3fdc40107cd 0xdc467245d58baa 0x2e5c03348278b62) (w 0x216e20989ca908b 0x2bfa436c93700cd 0x3354033487f8246 0x2a9c3b38b38911f))) (q (q (w 0x206601088191566 0x14364dc850d03a1 0x227601080891aa9 0x220c4398bd11099) (w 0x1df245dc89d1153 0x2ab2460c7810362 0x3a5a2fbcb6f0bee 0x19a463c3971766)) (q (w 0x10cc03348c992fe 0x98613080668867 0x19a133c26700cd 0x173c03345f58bea) (w 0x17362e680668b9f 0x19a2e8c5d100cd 0x16dc300451d8a3a 0x246e48d80668c03))))) (q (q (q (q (w 0x19a291c5b70a45 0x16dc13945c78b8e 0xb9601082e484e7 0x19a280c0210a01) (w 0x17cc03345ed8bda 0x1836010860c8be7 0x1822307c0210c1d 0x8430546098042)) (q (w 0x10ae21580668c17 0x19a218c43100cd 0x10dc03344398872 0x17262e48066886f) (w 0x188a30ec0210c39 0x8430f46238042 0x140e01085028c3f 0x188227fc02109fd))) (q (q (w 0x16dc13b46218042 0x9c62db827084ef 0x19a2f7c5ef00cd 0x9ac033426d84da) (w 0xc9e010832684d7 0x146a282c0210a09 0x1964033451b8b6e 0x14862db85208cb3)) (q (w 0x275249bc5b71435 0x2a7c03349458042 0x2566583806692ab 0x18a24b6c02113a5) (w 0x2bfc03346298042 0x1cee010873a92ff 0x2b1a4dccb1700cd 0x2b6c03349c98042)))) (q (q (q (w 0x27565b7806693a7 0x19a14ac5b70529 0x2dac03349ed96f6 0x239e47380669437) (w 0x2df2389c0210e25 0x842784a298042 0x1dde010877689e3 0x1de204fc021013d)) (q (w 0x209403347798042 0x40e0818066904b 0x19a343c0210d0d 0x2dcc0334a659826) (w 0x2a7e5f080669513 0x2ffa553cc1500cd 0x16dc5af4ab78b6e 0x2b2e2db8bae958f))) (q (q (w 0x19a56dcc5d00cd 0x320c0334add96ee 0x2bfe0108c7695d7 0x19a583cbc900cd) (w 0xa240334a07940e 0x23ce01088f28513 0x19a58bcca100cd 0x327c0334a339466)) (q (w 0x111e2db8446963f 0x291247cc02111f1 0x331c0334a458042 0x25f64be8066965b) (w 0x19a599ccbf00cd 0x844784b399912 0x2d7e2db8be691e3 0x19a134c26900cd)))))))) (q (q (q (q (q (q (q (w 0x16dc0ba4b6b99be 0x2496492806682eb 0x2aca5b7cd5100cd 0x846c64ab38042) (w 0x2dde6c4806696e7 0x353a5bdcd8700cd 0x842b64b7d8042 0x28de0108a368adb)) (q (w 0x19a5cbcdc500cd 0x845934af995f2 0x2e8e6d08066964f 0x38922d4c0210b51) (w 0x846334baf8042 0xea601083a89793 0x2f725dac0211769 0x2ab40334bdd8042))) (q (q (w 0x2f862db8eb4955b 0x19a5f3cec300cd 0x8407c4bf59d66 0x29c6538806681f3) (w 0x19a5edcbdb00cd 0x16dc779435f86be 0x2b4e0108ad297f3 0x159a5ffc5b71c01)) (q (w 0x3be403345678b6e 0x10ee2db843a9817 0x1422609cdc300cd 0x8401245098b6e) (w 0x267e4cf8066804b 0x1d12483c90700cd 0x48c03347458042 0x1a9601086a48247)))) (q (q (q (w 0x19a4ccc99900cd 0x1dac03349019202 0x19c01087508ed7 0x6362db818c8ea3) (w 0x107a301c5b70c05 0x8466c441f8b6e 0x309e76b8066982b 0x27425f4cbe900cd)) (q (w 0x8473049d18042 0x31760108dc69873 0x38523e3c0210f8d 0x8400a4c678042) (w 0x31de6658066802b 0x3202529c02114a5 0x36440334c818042 0x264601089909907))) (q (q (w 0x19a644c02119e9 0x8441642c5858a 0x16dc619482d80ce 0x15062a080669867) (w 0x236223ac5b708e9 0x3b3c03348d98042 0x325e0108e2c991b 0x19a5cfcb9f00cd)) (q (w 0x158c0334c9f9e02 0x328671a80668ac7 0x3c9265fcd0900cd 0x844c64cc18042) (w 0x331e0108d74931b 0x3b52664c0211de1 0x846244ccb8b6e 0x20a601088289893))))) (q (q (q (q (w 0x19a5c7cb8f00cd 0x3ab40334cd59e3a 0xa36146806699b3 0x19a54dc0211535) (w 0x19a3bac0210eea 0x30c403349139226 0x269e4d380669863 0x19a66fcddd00cd)) (q (w 0x130c0334b6996d2 0x2c960108b248987 0x19a672cf2d00cd 0x25740334cf39a86) (w 0x33d6687806692bb 0x22ca27bc02109ed 0x29f403348b38042 0x105e20b806694fb))) (q (q (w 0x19a67ec0211b81 0x16dc79a4d099d0a 0x343e6d880668b6f 0x19a098c0210261) (w 0x8406d4d159e7e 0x1ef601087bc81b7 0x942163c021058d 0x8433242518042)) (q (w 0x1e603c80668ccb 0x1baa31dc0210c75 0x21fc03340218042 0x19e2fb80668dd7) (w 0x21620e8cf4103a1 0x72c4d245f7921e 0x2696764889e90ff 0x335a68bc5151a75)))) (q (q (q (w 0xadc4c64cd78866 0xbec2b682da9a87 0x61a17dc1390966 0x16742fe418780be) (w 0x36922b6c6310c5e 0x21ec2fec7770a2a 0x35b42b84d4590f2 0x352e3bb8a231322)) (q (w 0x213a6a7c2f70c3d 0x2be26a8c84d1322 0x21526a9c2c50a3e 0x23626aac85711f2) (w 0x19841278de5050e 0x6f401f42879e6e 0x35b612a86289ab7 0x1eec4218d75856e))) (q (q (w 0x362612a8cc69b0f 0x1ea441d81b91dc5 0x21226c6c47108d2 0x129c6c64d9195b2) (w 0x129c7714d8d8f92 0x368e5d6883b1b43 0x36960d783190fcd 0x368e5d6883b1b46)) (q (w 0x211c6d18f231091 0x36363e484a71b1a 0x2b64631846b1075 0x368e42387c90c0a) (w 0x210a6d8c59d1085 0x23cc1f68dc18b6a 0x20ec6d8862b0c22 0x20e26d8cbc308d2)))))) (q (q (q (q (q (w 0x36346d84dc39912 0x1ea4234883b0372 0x6e46c887c908e2 0x11c43d484691076) (w 0x387c3d441b98f92 0xfb44218bff12ae 0x212441c88fb11e6 0x1f2477184bd095e)) (q (w 0x1f246d281b9108e 0x368c3218848897b 0x11ac14081b718c6 0x36343e484bd1076) (w 0x20e20dcc1b9108e 0x20cc660884317fe 0x17f415e8b5c897b 0x1674677883f131a))) (q (q (w 0xe9c41982f51002 0x35c40dd84bd1082 0x11c43d488431092 0x35c442487c9097a) (w 0x11a425e4d8d8372 0x1f246b88d8d1076 0x2ada25ec8490372 0x2ade19e833908d2)) (q (w 0x3b8c42184a71595 0x348449788429597 0x18ac18982350c22 0x2b2c2cb8a270c62) (w 0x6ec6d087c90376 0x1f2425e8ab71076 0x263225ec8490372 0x255c41d8c630376)))) (q (q (q (w 0x1f2417a8a5d1786 0x2b620dcc1b91066 0x6e425e87c90376 0xa040db8da2956f) (w 0x2adc41d846908d6 0x6e63e481b9097a 0x1e1a25ec3391d25 0x71c6314ab79aae)) (q (w 0x363661f87869597 0x318c3024d918372 0x4940554da3908e 0x3644771883a9b4b) (w 0x364441d81b5094e 0x177447a4db18fce 0xfb466248f58bb6 0x364441d88f3198b))) (q (q (w 0x118461084149b8b 0x10cc1db8ab1067e 0x20ea6e3c90106de 0x374e3d481bd175a) (w 0x2ade0dd8ab71075 0x1bdc3e44ddd9ba6 0x2a926e9cdd31bba 0x31344014ddd9aae)) (q (w 0x294045808f18be 0x349a700c0a9014b 0x1a408081a702f2 0x29605880a51c02) (w 0x200c06e8d1d0301 0x294045808f18be 0x38ac71c8c7a814b 0x29401b803b18be))))) (q (q (q (q (w 0x4066e981a91bba 0x4060808ab70f91 0x6f441d8de11085 0x5e608087a91ba6) (w 0x1ea40bc81b10fcd 0x348a080c7870202 0x1f240dd883b036e 0x5e40d48b3482f3)) (q (w 0x2a41e18956956f 0x200a55bc1a9156e 0x200a59ac08b011e 0x4b401481791e0e) (w 0x3282096cab70352 0x17402c81811b62 0x4b40458069011a 0x4b655b81790352))) (q (q (w 0x37459a846b1549 0x4b60bc8ab7025a 0x6042618093111d 0x2cd40a68b2f10fe) (w 0x1cc3028aa50152 0x11ac2388957108e 0x5e408088490352 0x4b409381210566)) (q (w 0x35406985d08243 0x200c1c883ca824f 0x38c06e823b067e 0x12b40c081851072) (w 0x40442481a9094e 0x48c0c0412d82f2 0x41459a8b7b01ba 0x6a41788769154a)))) (q (q (q (w 0x4060bc81011092 0xcfc401805b00ed 0x6a40bf80e301ba 0x24c080405b82f2) (w 0x4b402d8077954a 0x1da02dc8471076 0x3842dc8181094e 0x5e40d4805b18f6)) (q (w 0x317c552405b908e 0xdc01e817900b6 0x48405180a70076 0x16e0bc8c9508e2) (w 0x2dc203bcc9502f1 0x5e40d48aa518be 0x1dc02d8121006e 0x6a4288405b8f0e))) (q (q (w 0x28e12485d080ef 0x29e3c38c3f02f1 0x1ea405381bd1075 0xbdc4c6405b80b6) (w 0x4061c78900814f 0x4860978f430329 0xb5a096c4ad11e1 0x36fc5b5417993ce)) (q (w 0xdc2261c59f193e 0x240243fc9750b3e 0x27cc5e08a8507c2 0x40c43f837119e2) (w 0x29642da487f8b3e 0x2a962cf89750abe 0x2aba208c4110b69 0x167c2d68aa50c22))))))) (q (q (q (q (q (q (w 0x6ec3a18850954b 0x1f2c71b898d0352 0x279c15c837c8e87 0x95433082d70d76) (w 0x2d7c18582f11e6e 0xa643a1887f154a 0x2d7c188830b05e2 0x2a942db887f154a)) (q (w 0x26b43ef474390fe 0x7d4185817490ff 0x102c4ab8f30935b 0x102e2cf8e450b62) (w 0x2a960d4873d0622 0x48c2f989f30b61 0x167c5af86310c5a 0x2142552c743154a))) (q (q (w 0x312a557c7cb0376 0x26060d484731302 0x18d2208c55f0821 0x10462cf841116b6) (w 0x63c31a84e108ed 0x2604552840b0822 0x7c46b4440b954a 0x157e3b0863488ef)) (q (w 0x1d862af831116bd 0x48a2afc55f1351 0x18c24c0c79d151e 0x157c188859f1862) (w 0x1dda2afc7610e86 0xbd44c6476191ee 0x17aa552c7cf109a 0x195c3a98733145e)))) (q (q (q (w 0x209a346c2b50d1a 0x2014346898d05e2 0x102c2cf861710a6 0x1d4e27889bf0cb6) (w 0x7f477381fd1bed 0x77412684f10cb6 0xc2c31685d70b82 0x13c44df859f0ea6)) (q (w 0x28be39c8c208ea7 0xc2e185859f104d 0x28bc30387531e66 0xbc44c647538a42) (w 0x167c5af89ad1c6e 0x2cd623887b6956f 0x2adc3a9830b10a9 0x2f72185c40b0532))) (q (q (w 0x3af43eb875385ea 0x28145f9868c956f 0x4e40ed821d110e 0x1f1c39382d70572) (w 0x1484205861705ea 0x3cdc33086d704aa 0x2adc27889bf0cb6 0x2dc63a1855f0616)) (q (w 0x308a5f9c5150fb1 0x167c31685d7145e 0xae45f9868c945f 0xbc411a898d140a) (w 0x2dc43e287d5145e 0x13c432d89bf156e 0x185c290830b04aa 0xc2e3a1855f0816))))) (q (q (q (q (w 0x28be4c68cef1bf9 0x2d7c2eb8b6708ed 0x1c0a55bc59f0c5a 0x129c4788b678d0a) (w 0x175c19f862b09aa 0x144c29185c11a42 0x13c44df8f370dae 0xae44c644d587da)) (q (w 0xdc426a8a0513ce 0x382411a8cf105ae 0xb3c12a8ab705e2 0x157c205859f0532) (w 0x26fc79b86610616 0x1034579437189e2 0x382429187050c62 0x167c23b8555163a))) (q (q (w 0x2e9c2818850881b 0x182c2eb862b094e 0x1b4c36a88e10e2a 0x153442e8e37064e) (w 0x31f444244778b5a 0x1b4e09c889089ab 0x1c1630588e3064d 0x33c41f6837108ed)) (q (w 0x10344d68b5f05e2 0x102c18587430abe 0x1c12185c2990b3e 0x1b4c3ef43718572) (w 0xdc44d28a2e881b 0x102c3a1829911e2 0xfb42d6854d0abe 0x11de2cf89a90b62)))) (q (q (q (w 0x153423b8371113d 0x102e205859f0b5a 0x327c23bca5919e1 0x18aa205c30b0816) (w 0x102c2eb859f08ee 0x167c4dc82048817 0x1c4a102c30b0816 0x11ec4f2440b8bae)) (q (w 0x1d0c389898088ef 0x2dac318862d0bae 0xc2c2cf820505e2 0xc2c5b5895308ee) (w 0x167c10282f10c62 0x139477b812288ef 0x11dc579862d08a2 0xbc42af86310e86))) (q (q (w 0x816185859f040a 0x4de0d681371139 0x20cc41c8c490fcd 0x11de2378e9e8617) (w 0x138426f88e91d3d 0x205c2a1447b8bd2 0xda4395455f800a 0x1c161bb80aa8da7)) (q (w 0xdf2395c10b1401 0x1aec33087438646 0x16a40bc2b71e6e 0xc6476688170636) (w 0x205e26e8e9f07f2 0x205e40b8bad1e61 0x210a471c7dd1da5 0x2dea474c975173a)))))) (q (q (q (q (w 0x281c2d38907019e 0x20ec63182149303 0x255c5e18a5d108e 0x147c59c85d700b6) (w 0x10cc25084a714c2 0x2f7c5cc8a60934b 0x11a452e8959098a 0x131656e85a70866)) (q (w 0x26042d38c831671 0x26b62198e3c9353 0x9c3c381d30155 0x654073807b08be) (w 0x23543f3805b0326 0x11c4280870f02c2 0x13b458f83bf078e 0x26b4097815b02ca))) (q (q (w 0x2604219805b12b2 0xf1e41284a709f6 0x133c38c8beb0bfd 0x131441d83c70a02) (w 0x10cc02d81610fce 0x26920b0c4a71302 0x2954018854711d2 0x26b44ac8b7b16ee)) (q (w 0x2692018c433104a 0xc44018b0f0abe 0x169c136843314c2 0x582018c8251302) (w 0xc64d48031025e 0x15dc41d8cc512d9 0xd6c41b851f17ce 0x16c22f8a670682)))) (q (q (w 0x24041bd80310866 0x43c34387e682c3 0x4bc0b080e700b6 0x37020b0c4330942) (w 0x2f7c1c4835d0a7a 0xda422688d1067e 0x334069845f0ba2 0x128403081611006)) (w 0xc601884331202 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,492781045625923436017268661065435742199822),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,80274013634694),(10,3568508561317665513105349144517811958295216138),(16,554659403109091974702814150670),(17,62871522074282909435568268),(18,3579082731498653696032),(22,127008760782983),(24,990912326759497782),(26,136905372606609),(31,1008889885521879064),(32,50780788066544879878111366),(33,9298240006262598221958),(45,12214255649),(51,76171477279255118063509618),(53,6383294109016499798155),(58,9334975841487306236045),(59,123709823778849),(60,1013431426220671090),(76,936862535235387531),(78,1085484072455880847),(79,481935743771099215),(81,134154512384051),(82,42041297947469305047510936610424291382),(83,68723436617760),(92,7674768860558251925646),(97,2028471242300489109506482273075206),(99,1035928528602734689),(104,1040455772629549190),(109,542281209391555010140188172302),(124,9150666050926625734753),(128,1058466873409642610),(129,1139540462795399282),(141,563016481593196636),(144,85214298890254),(145,121510666289266),(147,134150821666930),(149,1058466873409265803),(150,563003285842821152),(152,18438295717155610491609113),(155,50033080918045),(162,16107429942),(163,1013430876665798801),(165,86871888756769),(179,837756402579759239),(181,8043618172539877081231),(186,9335169523759611019379),(187,777497073694674804765800972314),(188,777501306705948881646967545906),(190,7637875372410832822414),(195,8117414163180929843339),(198,9298276019114752237646),(199,123155504037921),(201,1288047087694594070),(202,1288047087694594062),(203,1288047087694561294),(204,76171514199766513923932342),(205,129207717552331),(206,1139531115805270173),(207,9335137998015014060238),(213,1080950782457741345),(220,100066028052534),(230,132506251927705),(232,123709756219537),(234,136903090692231),(235,80273610948643),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,222108060123170),(245,92918531571846),(246,95117554827398),(247,99515601338502),(251,194621209362531),(257,1324114369164140550),(258,139104395567159),(262,100066833784966),(263,126455112851590),(264,5756041752418271895585),(266,4464634536726974890016),(267,11621714496409299034126),(269,8892371075658583056529),(275,1342130966965346314),(277,1085496717980688557),(280,102266125508746),(281,128655344107691),(283,130304208887976),(284,623988277582909994478114914452),(287,115462613950599),(296,168799163856272483143475468785030770507810),(301,11289668611578937106450),(302,11289920813158069854226),(303,282270278373146871828672757766),(304,100617462112370),(305,9335151512113035043005),(306,1040418382992457758),(307,99517816004722),(308,1099002566443196530),(309,100617327632498),(311,837769598330101906),(312,837769598330101875),(313,819754100241612915),(314,136905372606671),(315,837769598262722675),(320,15100739608),(321,14020966716625668972576),(322,121509995208846),(323,517972786523103285),(324,9187577556224219463794),(326,76472675576862014193336434),(327,954876934147530897),(328,1135043461982617785),(330,9335169523761758765171),(341,114363102060679),(343,1085494517883805879),(353,9150125523854927757336),(354,9187564043223428407410),(355,123617277286604794686095392),(356,1121530463137489065),(357,113260302041103),(358,136351858401432),(369,9335156003616356540603),(370,193520556703776),(372,131956831862823),(381,940939013525403961419945697309),(385,37480390031619712922959900),(389,65893320177534707198853134),(403,175925887434784),(411,14794739153262386675778),(413,139102919499930),(419,1468216364308684806),(420,1468229558448218118),(423,1085481323139809415),(428,113811735560327),(431,139102516559986),(437,132505044328590),(438,120410617364630),(440,4464634540573118095392),(441,128657693171867),(444,128103306305670),(446,94912114339021036592758839),(448,8080597252170094690443),(450,262466865186225991416331452422),(451,12175328519691929477130),(460,1062978718636040331),(468,436899196801646618),(489,1058470171273437386),(491,472934041403162658),(492,1504246261309063182),(493,1504246261309030414),(494,1504245711217672206),(495,1035951071812124711),(496,8265082710607321956496),(506,1058469621383405766),(508,123155503128600),(509,123709286916303),(513,2176968032515577339926),(516,15101206673),(517,16442662968),(518,9150566931048664883227),(519,100948737442090797922213902),(520,9335174030107010637969),(523,8265127748253063970930),(524,1080987069898670224),(525,1008923428546789520),(527,9335169526510873321587),(528,1116992773347049504),(530,1522266157712302098),(531,1801502528748806162),(533,14295916658),(535,69521278119894782356971552),(536,117112149532786),(537,14698569842),(539,14161174642),(540,120410684416114),(541,981898528287678579),(542,1630362445917470759),(547,121510196109427),(553,37222197420689303460929253647274082444),(554,1085481322938507406),(569,1121528813467697312),(570,1139539913441747059),(571,123158792486945),(573,1139533865859399713),(575,132506923630817),(578,4462655047742924050855373231497355),(579,510079659085119510680716787846),(580,13356510121307381817403),(581,136904030511261),(582,76473450488742895968469198),(583,1558296054712647706),(584,1558296054712582170),(585,1558295504352788506),(587,810742502202261534),(588,87421308977176),(603,123314123386407213708361757),(605,32342344752912628957028366),(606,136354475909272),(608,2515266406971510306941989988876316),(609,9335174030110097776754),(610,1017937225542230130),(613,1058466322915647630),(618,8265123215508995792923),(619,9187564039927443488925),(627,100954161428869262558674958),(628,85772108693537),(629,86447051359343370377486368),(631,563013731606028348),(632,420),(633,76171514199764861837590708),(634,1058472919313989746),(635,70730425516595134570651674),(636,132506923573456),(639,193520556802128),(640,193520556802080),(641,1585320401323032608),(642,17594266599438),(643,1058470170803519626),(644,139103322120307),(645,11438062316066542919730),(646,1013396787845799966),(651,194620672491619),(652,194621209395299),(653,1062974317032202355),(654,129208120270962),(655,15705358563),(656,15436898419),(657,15705333875),(663,1085487920612253835),(666,503678055741790088286143465109240276279323),(672,8634062612682207576178),(673,1040455772025569414),(680,197919140266056),(681,197920146923592),(686,16926990841650492131688462),(688,42041298039091981039655947453574930446),(689,76473450479738444485828722),(690,10604478497),(691,119856365101171),(692,1117024664621220021),(694,9335137989766931775669),(700,8744815151213861757070),(703,1139539913509404845),(706,129207784546474),(710,222108664545356),(711,200119438647372),(714,132506923434157),(717,8670987640872774353051),(720,1121528812595183789),(722,626470204061668936626499461265),(723,124259512238194),(724,9150404802557564420126),(727,1085484072322023622),(731,9335169526511544524915),(732,56825306493165181198278796),(733,2535585955985303143781221217329166),(734,109412029908191688335450154),(739,134705409843314),(740,134704335839346),(741,1058460275534192779),(742,134155586912370),(743,134155586650226),(744,134154512908402),(745,1139547608681250930),(746,124258908258418),(755,36272091640008663909163026),(756,123155906789409),(757,921139219441970303187357696050),(758,139104933027954),(759,136905641074802),(760,1589849285690908694),(761,139104664330354),(762,139104664068210),(763,131953878859837),(766,517973337956999210),(767,121510129402006),(768,1117027411990839411),(769,9187564043223495450739),(770,68727597850680),(772,206716307144808),(773,1693419988130267192),(774,206716307144760),(775,206716307046456),(778,1121530463808970936),(780,1247046469598402444111371694857564723497525701960879218163743306932296),(782,1711436585663037532),(783,1711436585663037500),(784,1711436585662906428),(785,1711436585126035516),(786,9335156015712461103312),(787,1040455772965298358),(788,30790016974870),(794,1139543211641249949),(795,1058472921126273231),(796,1032479775902164654429017956383),(797,32438411862042),(798,2158003661430264906565246617357488003359393888857611157510),(799,139103993340123),(800,544988887332937757),(801,1139531660124422176),(802,10201333784),(803,14351864145614343323654),(804,932331993881960478),(805,14499438098204019736582),(806,1549697656571709014030),(807,213311967100962),(808,34458075482583139919085586),(809,14942159955973048975366),(810,15089733908562725388294),(811,224856839192610),(812,120410080493682),(813,3449191),(814,1058470171944542378),(815,3514655),(816,3547451),(817,936862535705043083),(818,76472675500277729441292344),(819,14462490561363849658374),(821,3449113),(822,3514649),(823,3547417),(824,3186971),(825,9187527987488173162550),(826,3318043),(827,3416349),(828,117269494288334069109948482),(829,3547421),(830,3121439),(834,1117015865104793657),(835,17594266632214),(836,216060746170402),(837,490950638600355874),(838,503677388511116232133760281814015020556322),(839,3187043),(840,30831297992210755663183878),(841,120960977133715),(842,3186987),(845,66496823753066854281781387),(847,3383599),(848,127007486197902),(849,708172432675393188987698151455),(850,56628540162062),(851,3547439),(852,3186995),(855,3350835),(856,13651540942794041221170),(858,3449143),(860,1292563332980850710),(861,3547447),(862,927821796849270862),(863,27506087995559712257204238),(864,3416379),(865,31133529501157608485175306),(866,120406859235475),(868,396188873165613635489697464459),(869,37480390031619712855851036),(870,80273610948675),(873,15503794342),(875,3547457),(876,3285329),(877,1040451924338589843),(878,3318091),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(883,80273610948709),(884,1139539913509396685),(885,9335174027361251868786),(886,3481935),(887,3514703),(888,1292566082363932698),(889,1008919576832491553),(890,711649014735487006),(891,139103053258905),(893,1035908187906162790),(895,3383643),(896,1292583126337929242),(897,96722330548270654896406560),(898,7674750846158937112716),(899,3514715),(901,111838108835827811588194388),(902,9150593953743256158238),(905,8121122872),(906,3514721),(907,131951194357894),(909,702641815480746012),(912,990912326558498963),(913,8892389113699881304269),(914,114363102093451),(915,11585073225236054728730),(916,2515288694122941222529935329083398),(917,1008893737839968352),(922,1445714861195280443),(923,123709890977992),(924,9335137998015013953709),(925,3579028655864109285398),(926,139104395993248),(929,94912114339020486635610145),(930,270246216292581401),(932,1116972981198831736),(933,544759813575168626209101922442),(934,1058466873409667279),(935,3416435),(936,563012631691485213),(937,517946396431851546),(938,1139531116342124698),(940,1053922586415644778),(942,193520556703775),(943,68725987041312),(944,359),(945,995415378242396298),(946,623996742093032377856596467912),(948,563016481593065532),(949,127243907139973097386860582),(951,1013393482733314071),(952,8265127720761850642528),(953,6510305309),(954,8338441782257879834653),(955,424),(956,32438948806682),(957,11585118278274758623261),(962,98968060395688),(973,139104395829436),(979,684627416971264024),(990,409868250168680467),(995,1441184320109936669),(1006,1139534415481421978),(1010,132506252337312),(1021,1085491219147604110),(1025,819735405792378934),(1027,837749804301860922),(1029,299613227610234533880162320418),(1031,76473561110659443088392348),(1033,981864992377716826),(1035,1139532211961094177),(1036,37783175028475312430604314),(1038,9298276025712023183453),(1040,98416425255046),(1043,139104396083388),(1044,1010265462141132823406800551968),(1046,1032495794575179479080858001434),(1048,1134987379708313724),(1058,71335294367430789385797746),(1069,132506251952273),(1078,1139547609016713330),(1087,1139547055636545569),(1095,1035941174060408946),(1102,43432857034778),(1108,76170370343981558425452575),(1113,123314123386406114666496032),(1117,76170370343981555338436634),(1120,86871620321313),(1123,8080619774019407945867),(1124,1062978720179241074),(1126,196819561537603),(1127,196819561537571),(1129,1067469673812541582),(1130,3383583),(1131,2629919),(1132,63779392602162),(1133,10551947470165694996502),(1134,770202407363797126),(1135,1058459725644046478),(1136,3449209),(1137,9335038905074752634913),(1138,8264979067335235330075),(1139,1058473471284658290),(1141,806238351946498182),(1142,23878351220444054044270614),(1143,3088695),(1144,53332488618016),(1145,6510215200),(1146,299616854830487293131156373538),(1147,3481959),(1148,517972787932479526),(1149,413),(1150,1058466873409683663),(1151,1139535512979595432),(1152,120960977551474),(1153,116562125701262),(1154,116562259992721),(1155,124255217016946),(1156,3547423),(1157,1080983767806124125),(1158,2482463),(1159,131951864815675),(1160,10551947470165694996494),(1161,37783138157505163081015310),(1162,981868288160776225),(1163,986403230916870298),(1164,123155906691105),(1165,842271545871089778),(1166,981898531575742554),(1167,4206308038458818846738),(1168,1396182408629731366),(1169,16175136973),(1170,8338874179505261527154),(1171,8892366588004559020166),(1172,10551974489564368805902),(1173,8892398125847945208020),(1174,2629947),(1175,1139543212648366288),(1176,616566985867709923647262515232),(1177,127007485771918),(1178,1013430323420307610),(1179,136355884990579),(1180,4612208489316584226848),(1181,708169410360627974136431861792),(1182,1589839391898402848),(1183,707150362641645626),(1184,4612167953620597465117),(1185,27808651491857247890653213),(1186,1693419988063002680),(1187,199018785882147),(1188,9298212975317508284491),(1189,10551947467966604615705),(1190,1008886590141939808),(1191,6862904954082770862138),(1192,127007553347786),(1193,139103322218696),(1194,1017928977057505394),(1195,1671321),(1196,9298276030116244635762),(1197,3481903),(1198,129208120082546),(1199,1396182411850997810),(1200,445884951620042758),(1201,120407194779795),(1202,70730204160228680669446282),(1203,1085484072321990795),(1204,66499000698567076326113426),(1205,1035943376841785478),(1206,3579028681705518579744),(1207,68723436568618),(1208,11437526324480443850790),(1209,2547999),(1210,139103053766856),(1211,3416445),(1212,14315123807345938333762),(1213,1058470171944542394),(1214,1139547610090455154),(1215,1139547610761887858),(1216,1017933924792713330),(1217,3416411),(1218,8043618172539943247899),(1219,1135044010932404326),(1220,1135030815182258254),(1221,2914918868503589281814),(1222,4026990624),(1223,139104395854029),(1224,486447589735653418),(1225,990912328639307915),(1226,138550948626493),(1227,2914918868503589281818),(1228,8634067138824910782578),(1229,8486213926214093299735),(1230,8633787858466026315806),(1231,986388934044049522),(1232,8634112177563386011744),(1233,1035948324644380819),(1235,9335137995815051034738),(1237,8486340030308973068315),(1238,136903895761010),(1239,139104395886800),(1240,1085494517682487497),(1241,8634116677870720508108),(1242,1135030266030686301),(1243,129206173802669),(1244,1139540463198052466),(1245,1040445877024596103),(1246,11585118287070851473434),(1247,3449203),(1248,770203506942501000),(1249,32342455320772237928316934),(1250,114363102011527),(1251,113813010628743),(1252,3579082731498653351962),(1253,132506252345504),(1254,1035943376841785487),(1255,30225580726326077035724806),(1256,1441184320109928477),(1257,9335133493865563725938),(1258,76171477279255118197964914),(1259,9298275992726473170974),(1260,7637672709877644050571),(1261,1360145915297710094),(1262,1117021357562339383),(1263,1630427866859126826),(1264,127008761307302),(1265,2973999),(1266,136349642858551),(1267,1117021362931564587),(1268,1085491219281461263),(1269,128657491878089),(1270,139103389261938),(1271,986402128183541899),(1272,990912328639144095),(1273,132505379938511),(1274,121509927673995),(1275,321),(1276,1612345298024710199),(1277,1008919576698273825),(1278,129207784136843),(1279,716158662482206859),(1281,129207784038539),(1282,1139543212648317098),(1284,1139531116342476954),(1285,111834973357709642949214290),(1286,1013423729169129617),(1287,1139544862318485724),(1288,1878064273109434418),(1289,16174973132),(1290,13651108582383788974135),(1291,1139531116342493384),(1292,120410080764051),(1293,1085496718316347506),(1294,981872140075745370),(1295,1053965468711075873),(1296,1040455772226896006),(1297,3481963),(1298,1085487370991165530),(1299,139104060407989),(1300,13873572905823675138120),(1301,3984978645767349035034),(1302,3416427),(1304,11437499272096421175334),(1305,9335038901779036323954),(1306,139102985756733),(1307,58827899101234),(1308,1085497268072218825),(1309,981871590655082529),(1310,127558852665510),(1311,623989789920897730672067838097),(1312,9187564043223227007144),(1313,131956428996641),(1314,63779392733266),(1315,1058466323049865370),(1316,123157516910649),(1317,1053963273782313099),(1318,1116979579207491614),(1319,123708951330966),(1320,1058469622188753101),(1321,36574286156372784414244886),(1323,995383488311033992),(1324,1810641),(1325,1135020366264647741),(1326,1843404),(1327,11585118260682304167978),(1328,120410617782426),(1329,113812943978638),(1330,136904366006386),(1331,115462613680263),(1332,1013424278790725789),(1333,120410819149978),(1334,113812742258830),(1335,136904298438801),(1336,124257096065138),(1337,123709756661963),(1338,1040445324047597713),(1339,15101305051),(1340,123709756670112),(1341,86871888822305),(1342,571996609321662447126827810930),(1343,1585335794821455904),(1344,1135043461982617789),(1345,136355885326525),(1346,132506252378321),(1347,1117015863494377505),(1348,1062978720179503218),(1349,16980476117),(1350,9298280541963551178924),(1351,132506990534801),(1352,1139539913039519898),(1353,8634058125577939419334),(1354,16712081639),(1355,1013430326775750810),(1356,14094508182),(1357,157786428899360),(1358,6973675491067398676618),(1359,139104932814962),(1360,1085496717980844237),(1361,10551785325185745502233),(1362,7600896313666168094752),(1363,986399381619105906),(1364,86446239720617418101612558),(1365,563003285842837578),(1366,1099007517198532722),(1367,1008908581581832225),(1368,8634067138824709456076),(1369,32989308665882),(1370,1441220603993653277),(1372,1139543212648202385),(1373,136905372786896),(1374,16174940265),(1375,1693485965002088473),(1376,74962256293718160368271494),(1377,127007687565462),(1378,12765709902292852490266),(1379,1139547061006073971),(1380,1139539913509298381),(1381,9150598470542459920441),(1382,76473745650166570851860680),(1383,1085494518957400233),(1384,12987052816778052313120),(1385,409860003831472150),(1386,1053965468308422689),(1387,10551803352778528759833),(1388,68725986557981),(1389,74962256311735308865028210),(1390,15168348274),(1391,168781746176034),(1392,66526963695648),(1393,544988887400448032),(1394,9335137998014544224463),(1395,68725986754589),(1396,1445673074652561430),(1397,129208120156274),(1398,114363102478471),(1399,115462614106247),(1400,1121528813467689120),(1402,981870487184031777),(1403,1121523315976364201),(1404,1121520564311597170),(1405,127558852821203),(1406,1040455772629557383),(1407,1441184319908610073),(1408,11585037213481465954335),(1409,12765561280205473407007),(1410,74961665912330613857763511),(1411,990912325082046578),(1412,1139547610761617589),(1413,891425031574011810672575840326),(1414,132506923425945),(1415,1058466323049701515),(1416,14020088512500852293692),(1417,8707921672962785788108),(1418,1396214297688211511),(1419,1121520564580032626),(1420,927827290380279867),(1421,103915862712458),(1424,1085491220019650705),(1425,123708816728209),(1426,58827899101210),(1427,436899197002973213),(1428,1134992876326101023),(1429,1139531665762771132),(1430,9298276030114432434290),(1431,63172277740117775260721295),(1432,127007687368839),(1433,9298276030114096889970),(1434,136904633532440),(1435,1040455772629549224),(1436,134155586986098),(1437,1139544860908806301),(1438,9298240006267967611082),(1439,1058472916629209118),(1440,9298240006267967471818),(1441,1666466560019808338),(1442,4021867635813772755010),(1443,472934040799182882),(1444,8670956116774760177821),(1445,269902967976462551764787347462),(1446,9297996736012726255648),(1447,1896078671618916402),(1448,76171182131347190535807180),(1449,12765709898993713274909),(1450,544757697290793403921059741836),(1451,14094033031),(1452,110025605586145804856950858),(1453,139103053611165),(1454,558506282278354978),(1455,9335169526508390031475),(1456,96723215838844014482128951),(1457,132506990682257),(1458,132506655146185),(1459,792356586808438597562869219360),(1460,129208120057970),(1461,1139547610761625714),(1462,127008761110663),(1463,120407999996018),(1465,1441184869798633497),(1466,1008926173902356513),(1467,128107802738802),(1468,1044962120432017577),(1469,120406859235442),(1470,409871001766641678),(1471,1378133375638200343),(1472,1085496717980950733),(1473,7564079388915934544008),(1474,1085494518957637836),(1475,1630361895557636173),(1476,198468560125986),(1477,4612208489316651335712),(1478,8707921659766699933834),(1479,1058466319492538482),(1480,16175046861),(1481,127008761258150),(1482,1139539913039519931),(1483,1139547609687883890),(1485,8634058098081557733406),(1486,139104396075209),(1487,1040445325658185842),(1488,1085491220020101280),(1489,990912327095312498),(1490,132506252443808),(1492,120960977158219),(1493,1974493),(1495,25233924197),(1496,8043600154838469697559),(1497,121510733349021),(1498,32989308600346),(1499,1044962122311057576),(1500,1139544862318362829),(1501,1085496716705276043),(1502,1085496718383489169),(1503,1085496717980852429),(1504,132505379938449),(1505,2040012),(1506,34458075469069042502090775),(1507,1441220604195176480),(1508,43432857034774),(1509,828762947891413043),(1510,1139547610493149365),(1511,1139547609687875765),(1512,562999985160060959),(1513,1612416773058781222),(1514,132506654998697),(1515,9335137998015416770772),(1516,16175136849),(1517,1017933924591100018),(1518,517946946456313882),(1519,130306826453197),(1520,626472622171535567917967384691),(1521,6383294111765278867592),(1522,1085481873298792590),(1523,129207717552242),(1524,76473745654662473360932978),(1526,127558852821199),(1527,129207314849999),(1528,1058462474557808840),(1530,986375739636015218),(1531,8892253969423082332296),(1532,76473708761182573218447475),(1533,986399382491603098),(1534,13651153627726985224245),(1535,9335169526510470668403),(1536,114363102224523),(1537,1058470171206344843),(1538,1139543211507310793),(1539,131951865110620),(1540,4206308040108220506130),(1541,74962293205176722878677106),(1542,1040448076048302222),(1543,14832722120),(1544,1058460275534053515),(1545,1013424829016227954),(1546,12986944727088460570656),(1547,1139543212648104124),(1548,1121528813870244045),(1549,1058460275534569670),(1550,136905372598473),(1551,132505044336841),(1552,139104396075212),(1554,1338782651207984607975840436797446),(1555,1139547610090717298),(1556,108207753123015370616922210),(1557,66499000698578620929720463),(1558,13355924648406880313355),(1559,1044962120432017543),(1560,127008425853042),(1561,119860928594035),(1562,127007485812883),(1563,126456052187175),(1564,517946396431958042),(1565,936862535436583047),(1566,5903674262249538740366),(1567,15100780689),(1568,4612231017208245321760),(1569,1441220608355901472),(1570,139104932995309),(1571,139104597410001),(1572,409860003831472142),(1574,66496823744058005826723980),(1575,86446239810705903323439126),(1576,37783396492990289057120288),(1577,132506722214088),(1578,38884462676264130927638662805811617806),(1579,1121531013564825808),(1580,9335174030110165172429),(1581,1288072926284996630),(1582,16616688734915927710245041187701604370),(1583,6715331001493094449206),(1584,1085488471173865626),(1585,136351656902713),(1586,819742553489719320),(1587,11807033199946923212832),(1588,136903828127768),(1589,113809520967815),(1590,9298167921726833770528),(1591,123615100291544634567647238),(1592,28723388447),(1593,122407096840658888262115334),(1594,123709890822301),(1595,1058473471284396146),(1596,139104395829393),(1597,819754099772031030),(1599,127558852591715),(1600,58830449360938),(1602,1040451924406165709),(1603,8892393620048891740359),(1604,53332421115933),(1605,120960977551507),(1606,1139531116543623282),(1607,1121523314701451409),(1608,66496823744058005491163275),(1609,71032730812578762820239498),(1610,123705595469969),(1611,11807051246232075173920),(1612,8117414157133615882380),(1613,8597119575042276073612),(1614,1646745),(1616,995408780903792754),(1617,777502516148493557006649753720),(1618,936862535235281035),(1619,136904230830104),(1620,1040445877024710791),(1621,7674768884197953249422),(1622,121510732996761),(1623,8892389103802128883850),(1624,1085490669526048864),(1625,123159329759328),(1626,7600896314770914394139),(1627,1080966175754780699),(1628,8264843959344266731547),(1629,1504246261309030431),(1630,1139534414742806685),(1631,1139531664151781490),(1632,50031738830877),(1633,837768498281513018),(1635,58827831918618),(1636,66528238559257),(1637,94909974516707936260407322),(1638,1035914782559707169),(1639,1396146674501599247),(1640,139104396075240),(1641,563016481727365219),(1642,1053956124540297330),(1643,8634062628074497851506),(1644,124257364500594),(1645,120406858768467),(1646,10551803340134145040398),(1647,1139527816330846322),(1648,8634112154473641828406),(1649,9335174029561348718773),(1650,1058472916428152946),(1651,990912328102027403),(1652,1058466873409249419),(1653,8892389103253648261258),(1654,132506655137993),(1655,136905372827879),(1657,9003060573691125588082),(1658,8523418195731351330930),(1659,1139547611298930908),(1660,131953677492362),(1661,16980582641),(1662,53171148235782918179226918447921438726),(1663,1139543211104665800),(1664,1139547611097432272),(1665,12765628834750780792858),(1666,1121528812594897041),(1667,990912328639144093),(1668,1135043460707532914),(1669,136904970092714),(1670,1139544861982810317),(1671,9187528014428221104242),(1672,1630362445917470779),(1673,9298140884736309698590),(1674,120406120915058),(1675,109412029908202684592807978),(1676,74962256293718161576345773),(1677,1062978719843827884),(1678,86321931624589),(1679,1139539913106628796),(1682,927841589400092687),(1683,16980254908),(1684,13208386729564038815782),(1685,16616688732438838041762871605100363782),(1686,1058466322848104590),(1687,981899631557959818),(1688,1135039612953395305),(1689,9150666051479267508390),(1690,986402131270672523),(1691,5829828728713110102049),(1692,1116991675178483832),(1693,13355924648408021327914),(1694,6715326496793754263686),(1695,15101304989),(1696,124806650757288),(1697,32989040082969),(1698,70730646877534465519370282),(1699,9150404784419448447030),(1700,1012654900665982928595003260938),(1701,69521277926230652866912298),(1702,111833718681875605451677746),(1703,1711436585663037499),(1704,65894058065284569856688170),(1705,9187564044872695849074),(1706,70730646787462470421659686),(1707,139103321661585),(1708,1139514620849135674),(1709,1008889885925007393),(1710,1053941280395296874),(1711,98967590625448),(1712,927840490828922958),(1713,1035941176207327271),(1714,8043618185727237677083),(1715,66498594847663513392062609),(1717,132505043869805),(1718,517946396499173398),(1719,8265123242997524987979),(1720,1053944579600334891),(1721,132506251944081),(1722,517946396431818774),(1723,12765583798203610259485),(1724,127008425763018),(1725,131951999811617),(1726,129207314800844),(1727,8486186851288941322263),(1728,1035926881885814886),(1729,1117019163639873575),(1730,132506722099345),(1731,8855256894083367919638),(1732,517972784979566618),(1733,139104395993293),(1734,123707273224246),(1735,1008919576832638991),(1736,123707272880182),(1737,6863008549520195027115),(1738,8744693534779314937998),(1739,1139543207480066078),(1740,122408351372412926619615298),(1741,1441218407722090521),(1742,1842040973782655010),(1743,123315045737123898500644930),(1744,14831853600),(1745,9150404799263392292918),(1746,62870046267196970477142156),(1747,1058466873409659027),(1748,1058466322915647623),(1749,9150638968851158327395),(1750,117570471193471488694116358),(1751,1139539912234213546),(1753,416),(1754,1085496717511073962),(1755,117570471175457090184601610),(1756,1139543212648358057),(1757,819742001720664094),(1758,995409880751382726),(1761,8043600124599484022813),(1762,1062949575335526432),(1763,9335043413625605308530),(1764,1121528814205984849),(1765,13282196222757032304719),(1766,13283268087715086483494),(1767,767614100285683726121861111835),(1768,1085491219952566425),(1770,3911169165770642325538),(1771,61479310120983581885907998329176211490),(1772,8195009592078595304595242908794914),(1773,14942159955973921456143),(1775,139104396075216),(1776,1085491220019667089),(1777,132506722246863),(1778,1414189110893436978),(1779,777460802746696892727100358698),(1780,7674624745370176069774),(1781,1085497268072161425),(1782,127008761307175),(1783,200119438647371),(1784,132506654941329),(1785,224308694458443),(1786,15054155518791203438630),(1787,886401339703400408729478545442),(1788,10551947481162623221791),(1789,30225580694789333429927951),(1790,1116992773615460380),(1791,1085494517682217105),(1794,1747451634826797090),(1795,14955417426364607916704153666395979791),(1797,1121528812259319953),(1798,1080966172868272179),(1799,8707921672962383143112),(1800,1139547061072363626),(1801,136351656837177),(1803,16174096465),(1804,1135026962529263709),(1805,138554572505149),(1806,1080983767805583387),(1807,1855615551587426329),(1808,8043708243427744768027),(1811,1927573629823041551),(1812,563003285104230429),(1815,720655664368648273),(1816,1630431714076123171),(1817,9297978721614216740896),(1819,1116994974383554617),(1821,8080601732130087682126),(1823,2914887322415409610766),(1824,62870046285209169762017416),(1826,123155772473377),(1827,139104395993296),(1829,247607957051754753504219119631),(1830,7711459685072970612876),(1831,1117005969499996217),(1832,9150404814659709632569),(1833,1080983769818849307),(1834,131953476337832),(1835,139104396075196),(1836,490950639741206562),(1837,1080910095158149172),(1838,936836693155217423),(1839,9298212975316300472413),(1841,7018293135022669957784852675117087),(1842,13208386729564038815799),(1843,199027308986435),(1844,777502516148493539412584661112),(1845,131957100331051),(1846,708177872841491411418101317646),(1847,927843788423381007),(1848,131951596675105),(1851,8121024568),(1852,981883686357368922),(1853,56826413324833400894414988),(1854,9298086840441269624910),(1855,1135039057962475613),(1857,9335137998015013822650),(1859,1504245711217672223),(1860,16174940269),(1861,66800715464475091397607563),(1862,9298140900131283918875),(1863,13208954238642357321766),(1864,8892384612849033019599),(1866,124806851911818),(1868,9335038906177552965786),(1869,1117024664487215311),(1870,1135035761441079339),(1871,123155906756641),(1872,1058470170803527819),(1873,428),(1874,9298167939323516395550),(1875,9150593983438795243670),(1876,127007821783182),(1877,74961665912330613857640519),(1879,8670987639219748421766),(1880,67707963308071667656384545),(1883,708177871660773688811612012558),(1884,9297870667660967288857),(1887,1053962173599563979),(1888,113813212414094),(1890,11584825526706189361181),(1891,2312459644815663563120083932020767),(1894,1008908581313396769),(1896,62871558931738411075223692),(1900,1058460275534078091),(1902,132506923573455),(1903,203417369329699),(1904,9335137985368885264541),(1905,6510313504),(1906,112160789479448),(1908,116562125267079),(1909,986403230782185611),(1910,76473450475230997104951503),(1911,1116994972370288697),(1914,8043708259925788049435),(1915,1139543210769096904),(1917,67707963312575267686416417),(1918,1116992773749678110),(1919,136355549462585),(1921,11806479223651947700256),(1922,792356586586802898517040226336),(1924,9298140911124588765262),(1925,131955220013071),(1926,131955221053455),(1927,7748434236364347834515),(1929,66498484090639526938230929),(1930,1058470170803470504),(1933,896306371839117322563598729258),(1935,123705661571096),(1936,381),(1940,136905372786893),(1941,1085496717511106767),(1944,123155772538913),(1945,8634112156672665083962),(1947,432),(1948,1085496716705767622),(1949,224308425990216),(1950,1819512527466618890),(1953,287),(1954,1085491215791685656),(1955,8892344039765488967711),(1957,12765556771658043711519),(1958,1135033560404377661),(1959,121509928083591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b8a051c5d70145 0x29dc41d84a700b6 0x55440140318062 0x2bb422b88c7093e) (w 0x13441c483f70b5e 0x5860dc8339067a 0x211c6a38abd0c11 0x58427888e11786)) (q (w 0x9b63988a2882c3 0xd7630483650dc2 0x23cc1d884b511c2 0x211c6a38ee309e2) (w 0x20d441e852d0332 0x185c6c8883b00b6 0x23ca1b4c5231086 0x210c0b083c787da))) (q (q (w 0x5866c8883b00b6 0x20f425a8d4706b9 0xec46c8883b106a 0xd9447a435d908e) (w 0x255c6318e770e26 0x23cc5e184ab108e 0x200441e88391dc6 0x364441d805b106a)) (q (w 0x39dc1b284c08957 0x20f46d18c63128a 0x23840dc816d106a 0x3b8c47983b109e2) (w 0x211c02d8d911076 0x2f0c255848312ae 0x210c2ce8dc48957 0x130642484ab00b6)))) (q (q (q (w 0x1be4385851506b9 0x23843048365066e 0xe9c41e88f3108e 0x12d427889bf106a) (w 0x20ec3af8d471dc6 0xd766c884ab00b6 0xd744208b811085 0xcdc37c870b0a26)) (q (w 0x23844df860906ca 0x13c44798839096a 0x211c6a3875f1dc6 0x20ec02d8835107a) (w 0x130425583a71b22 0x2e041b48ce086bb 0x1d7c41c84ab0a26 0x16c2608d911076))) (q (q (w 0x186441f45479086 0xd74303884106d2 0x28b427889bf0cb6 0x366439885471b66) (w 0x20dc1f883370df2 0x23cc3af883902c2 0x16c77184b5107a 0xe9c2608d911076)) (q (w 0xf2a0b0c8350956 0x1cc0b0838f0b26 0x129c1f688430f0e 0x1d7c77188f31072) (w 0x364441d81b900b6 0x15220b0c4c10956 0xa2c13841b98a9a 0xcde4df84f084e3))))) (q (q (q (q (w 0x36ca1aec6bb1e6d 0x207444f43699306 0x130615c83268957 0x151e0ae815f100d) (w 0x341a2afc6ed0eed 0x44c21d46198992 0x234669b894c904b 0xf92470c919011a)) (q (w 0x1c02474c08d120a 0x602380c8db0286 0x324246dc05700c2 0x386428148f58396) (w 0x261424749458f22 0x1c1c24949a5936a 0x17a2500cea31353 0x2d3a46dc1a911b6))) (q (q (w 0x201c28a84f104aa 0xcfa503c7590df6 0x23a41c680571da2 0x281a1c6c905011a) (w 0x200c18c85cf0a86 0x88435248e983ce 0x116c23289029453 0x1bc745818488b7)) (q (w 0x28be1ae82a69207 0x2e8252acbbf1541 0x2a8619e833918ea 0x2e5c5b583c51785) (w 0x2af66ce8326956f 0x3202579c3171069 0xcbc1958b1d8442 0x30645e14b1f9096)))) (q (q (q (w 0x399c2c48cee969f 0x2dae2b58db3145a 0xae42d6854d1ced 0x399c2c48b6b10de) (w 0x2dae2b58db3145a 0x395a541ca830ba1 0x2e662608b7185e2 0x2e9e28e8bbf12b9)) (q (w 0xd541ca8bef0b5d 0xcb41978a14975b 0x2fae2af8e86942b 0x2fce196832b1e95) (w 0x2fae195832917d5 0x21a45f58bad10c1 0x12b40124c2396d6 0x297443888651d3e))) (q (q (w 0xcb41958c2112ae 0x2dac43483551e72 0x9661188630316 0x94438cbeb10c1) (w 0x2b7452a833e804b 0x2dac434851d1436 0x308460c8ac69437 0xcdc50a4b6b8b22)) (q (w 0xc6442543379436 0x9601287eb066e 0x7f419bc7610a75 0x94433832f0652) (w 0x39c5bd402590d6 0x147456e8626942b 0xda61b48bf29437 0xcfa1fac3f514b9)))))) (q (q (q (q (q (w 0x159471f4c198776 0x1fac43081550112 0x4bc18d83890d9a 0x294453089011496) (w 0x20d42198a5d14ee 0x20d42198b31004a 0xc6c3f54a51804a 0x10cc4aa8b1e9847)) (q (w 0x147c4348025106a 0x19624aaca5117ce 0x10cc1cb899313ea 0xca409789969327) (w 0x21943f581b50656 0x39c4c549f592aa 0x1fac0da89f516f6 0x2554432832b0652))) (q (q (w 0x2fd24c5c99310c2 0x9441a898b0222 0xfb42bb85b08223 0x2f0c610896d1a12) (w 0xca41ca838f10c2 0x6d443584330656 0x24044aa88650fd6 0xef4056878a8653)) (q (w 0x117c1d08027076e 0x20d468a8113047e 0x10cc4808111004a 0xedc64343bd8652) (w 0x268c1d0845f17be 0x1b3466a810d17b6 0x20d44808329077a 0x444219886b004a)))) (q (q (q (w 0x4445d5886a8223 0x44601288350636 0x33da194c02515e5 0xda43f543bd8bda) (w 0x20d4194884b0636 0x4460888863004a 0xca6012831b1069 0xcbc1b4ca111b65)) (q (w 0x3b12366c111065a 0x25ec431495585ea 0x2fac5f9886910c2 0x260c18b884b163e) (w 0x1fac08885211b66 0x25b601288350652 0x262e073807b1265 0xcb419587010d7e))) (q (q (w 0x219419487eb036a 0x1014435432b92da 0x1c0603d84cb0f16 0x13341a685af10d5) (w 0x1f3409784a317f6 0x197c3808cdd032a 0xca43f581b518e2 0x218c1ca896d10ca)) (q (w 0x1d2a195c84b0656 0xcac43845af871e 0x20d418b83290fd6 0xc5c58f4329804a) (w 0xca4012883510d2 0xcae5f58c228653 0x291473b827f168d 0x21bc3d682c10d9a))))) (q (q (q (q (w 0x2024197846908d6 0xca40888331065a 0x100431b41118a5a 0x162423f8e6684ff) (w 0x21ac19484010b56 0x28b432d88cd0a9a 0x4444338db309e2 0x9419588348223)) (q (w 0x16c2012c11110c2 0xcfc56d84071256 0x11a44738aeb16d2 0x14742c2895c8223) (w 0xcae2cb895c8653 0x2fc2196c4570221 0x2c6c2ea432f869a 0xcbc422832d0c62))) (q (q (w 0xcac4dc8a8900c6 0xca619481110a3a 0x44422b846913a9 0x9845db41118652) (w 0x9ba194c51d03e6 0x31dc1948f15040e 0x2bac08842078a3a 0x1fc0a081948223)) (q (w 0x940748d488653 0xcb609183bc8657 0x2642197cbc10b61 0x165c5e143318b12) (w 0x113426f8632880f 0x64c46b832689bf 0x18342ee8b468b57 0xf4c6d446338c1e)))) (q (q (q (w 0xcfa1e9cb51072a 0x1b4c2148bfb071e 0x29aa31bcb310416 0x10a419f46cd8852) (w 0x125624a85fe8da7 0x1c0619f8429142d 0x27123a5c3950cb1 0x112c753478b880a)) (q (w 0x1f3636985fe8f5b 0x34436dc10d0db5 0x9f432b47eb800e 0xadc4598629131a) (w 0x1e7a404c025037a 0x3ae40d988a1187e 0x6dc3e348358ffe 0x1474374895c908b))) (q (q (w 0x1a1473b889e9097 0x14743918ada90c3 0x1c8c30882888e47 0x13d422f820b0866) (w 0x2bac4ae8ea911ce 0x14741ad802d16d2 0x1a14321889e8417 0x3b8c257888c8513)) (q (w 0xce439c8d188d0b 0x78c66c8a711a36 0x2a241c583930dd6 0x212c4ae85850b2e) (w 0x2752375c20b0a3a 0x147421b872395ba 0x230c78188588e73 0x81a431c8c51086))))))) (q (q (q (q (q (q (w 0x2b022b4c26f0ad2 0xeec2b48b3303e6 0x1ce428e895d0672 0x10c1dd8ea10416) (w 0x1ce44ae851d0b26 0x2b43cc45698416 0x2ccc00682070432 0x2aa2103c51d1406)) (q (w 0x21f40448247121a 0x2a0414b8efb030e 0x98469985cf03f2 0xc6c59f820703e6) (w 0x15465085930ad2 0x8bc54483c11806 0x78c02f8063045a 0x87419e820b0e72))) (q (q (w 0x44428e895d0b0a 0x2bdc57c800c80ab 0x115c49240638a3a 0x8b411780630a86) (w 0x25742c2820b0016 0x18e37580550a3a 0x99c10681f11b25 0x29c468785d518ee)) (q (w 0x18c0f1843719b2 0x25742c2820b00aa 0x169a02ac6eb0a3a 0x1545b78b7b11d6) (w 0x1474105895d0b0a 0x18e77f898c80ab 0x9404380810c8d 0x22740268db68223)))) (q (q (q (w 0xc643fc4187804a 0xb4442c818703e7 0x9f43278111048e 0x3bfc15382a3017a) (w 0x229c411884305d2 0x256c27886b510fa 0x2162103c0630eee 0x866168820d8632)) (q (w 0x1c5a116c3190bed 0x7040d3814d18d6 0x5c3238045045a 0x22c404982190d4a) (w 0xa9c07380bd0f32 0x9f432782e91dfe 0x18c27886b50a16 0x208c4618843114e))) (q (q (w 0x1340ca4219804a 0x1fe46db8ddb048e 0x9f432781e90432 0x197c28582a7017a) (w 0x3a8c03186b512b6 0x229c17484f10eee 0x3bfc46188431046 0x148c21b4219804a)) (q (w 0x24448287171836 0xd542228957011a 0x2b0c74d87bb1266 0x210c28280e701de) (w 0x36dc13e864e845b 0x91403e82a70546 0x18c35a8799045a 0x210c41188a709e2))))) (q (q (q (q (w 0x8b601282191dfe 0x30f2130c0e71265 0x195c45942678382 0x11c43dd4297804a) (w 0x153e2a786088a17 0x2ab22b4c51f1301 0x1c0a033c0670bea 0x36dc33c45f58582)) (q (w 0x3b8c32f83f10652 0xfc60128ea311e6 0xa9615289730325 0x48c27283bf0cc5) (w 0x19e64828ed889cb 0x82c017835b09e9 0x82e4b286a0805f 0x1f6c61f8e9f09d5))) (q (q (w 0xc5c421894b0f32 0x3d0c43e87f90f76 0xa4083810f0416 0xbc1ad8005111a) (w 0x2cec2e3854a8053 0x2aac462809f1216 0xd6c014845f083a 0xbc45c888d06fe)) (q (w 0x39da105c3cd0246 0x230c3dd82bb0372 0x82c44d846908d6 0x6e61ad83171086) (w 0x1aec15380ef03e5 0x230c3dd8f370576 0x82e421846908d6 0x18c42e4823705dd)))) (q (q (q (w 0xc3465f8b3b025e 0x27c383890b0926 0x226c55588c51d46 0x6e40fc82090416) (w 0xa422f841d062e 0x22e4446837f06b6 0x6e61e68123005e 0x6e443e8ee90f31)) (q (w 0xd6c014845f0856 0x6d41f885048053 0x229c41187f91e1a 0x223418c83cd1086) (w 0x157c65d41b99136 0x65433e86228413 0x23143fc8d7b1c36 0xed61da868a8417))) (q (q (w 0x82c275c1730506 0x25dc33b8e1b1046 0x1b3c3ed88c50cfe 0x82e3fc819511aa) (w 0x13d60b181650e2d 0xeb402586530b19 0x124431180bf002e 0x1bfc4bb819316a6)) (q (w 0x12cc36786d111aa 0x2fc5a5455f804a 0x16362598b530922 0x1bfc33d876709d5) (w 0x13ae259858d0e12 0x124405b83af0709 0x19ec37f817302e2 0x13ac311876d0ece)))))) (q (q (q (q (q (w 0xed431140b78966 0x19dc4bb81730506 0x1f405b81930cfe 0x82c2af80890106) (w 0x208c4628e1b0966 0x22343ed87f90ad6 0x5c61bd8996816f 0x33720b9c5f71319)) (q (w 0x2ed432f83858486 0x1f6c42c87f91d46 0x4bc1d7cd7b0bee 0xed60aa815d02c6) (w 0x197c1278e4b19b9 0x3a8c3438ab3176a 0x21643fc88a71046 0x946bd85f70fb6))) (q (q (w 0x23f41df84ca8967 0x169c447851f1afa 0x33606a80d3019a 0x6bc44d81d10f31) (w 0x34e3ed87f90356 0xdb2275c3b5133d 0x379c193455f99f2 0x8522c6c6d70cc2)) (q (w 0x230c44d82bb0366 0xcfc253846d14ee 0x1eec2e885d708a2 0x42c07f80cf0ff2) (w 0xed42508a6116f6 0x33e27588430872 0xdb20d9c1b503e5 0x1c0058821076a)))) (q (q (q (w 0x20841b640d781ae 0x6d430c889a88a3 0x226a275c7f901a6 0xfee1f683fb0a06) (w 0x33c52385230fd5 0x32dc25945c9876a 0x14547358c808967 0xed452388b91162)) (q (w 0xdec18b85c9019e 0x226a2e4c3b5094a 0x37ec4ed462381f2 0x19de012877712b6) (w 0x172233dccb70415 0x25bc46245c9886a 0xed421a87550cfb 0x210c12a8a370bee))) (q (q (w 0x22e40678e6b0b92 0x21641da8435148e 0x1b465d984a08b93 0x1fe22ffc0ff0bfd) (w 0x210c178831916e6 0x255c3dd88fb0d9e 0xed42e48a61062e 0x114417746eb886a)) (q (w 0x1454640821d0dd6 0x12941bd80d11162 0x22e429185c9062e 0x2c0038435148e) (w 0x2f22228c0cf076a 0x10d41b684eb01ce 0x21f41da83190ff2 0x145445c445188a2))))) (q (q (q (q (w 0xed4005855e89d7 0x11b4368455f886a 0x18a43ed82bb1186 0x1fe43dd80ef15ae) (w 0x210c12a8ea30cbe 0x3c3c06e84b28b93 0xed405a855f0b92 0x35c067845110b2)) (q (w 0xc943a140d7886a 0x23142698182864b 0x2f1c17880dd037e 0x23ec367898d02e6) (w 0xed406b845110b2 0x6fc2388efe837f 0x1b0442c8299064a 0x114427886b51b66))) (q (q (w 0x35e06b8145019e 0x157c6c380e70d89 0x114442c83b501ae 0x24c3cc40cf819e) (w 0x71404981a681af 0x6fe0e28798828b 0x359a0e2c6850fb5 0x255c5978ee3094e)) (q (w 0x71606781c501ba 0x3744ab8b2f1acd 0x7141928a430246 0x1b0435a846b1136) (w 0x216404d8db309e2 0x1c0df8319034e 0x210c07d80cf0016 0x6fc0a28798837f)))) (q (q (q (w 0x226a07dc31b01f6 0x534067890b08d6 0x301c44d41bf81f6 0x3ec0a681bf08d6) (w 0x6fe085805481f7 0x21143cc82670fb5 0x23ec36782b701ae 0x3ec3dd831b1086)) (q (w 0x99c3cc40d78216 0x6dc0b941c58216 0x210c15b82cf0fb6 0xed607d87bb0636) (w 0x39c414bcaff052d 0x23ec3678c3f1136 0x1c1da81c50136 0x1eec45388230016))) (q (q (w 0x21f4067888d01f6 0x216206bc20d01ae 0x1e6207dc2f7062e 0x136428841c5987e) (w 0x1dbc343420d94ba 0xdfc5ac43b59086 0x387418b83ae88a3 0x35c0e280cf0ff2)) (q (w 0x387423581ab076a 0x35c0e280cf0ff2 0x21f476388b88357 0x33c4468b9f00aa) (w 0x35c3fc81b50532 0x216429681ab1136 0x226c003831701f2 0x231207cc0fd0356)))))))) (q (q (q (q (q (q (q (w 0x11c407c40fb81f6 0x19842f382d881f3 0x24e44e487190882 0x231407d84ad14fe) (w 0x181c18b885910da 0xa64067888d016a 0x35c3fc81b504d6 0x3ee21b81ab1136)) (q (w 0x3a9c1af875f1189 0x223421b810d01f6 0x1fe40da826b019e 0x3e40d5889b01ae) (w 0x3ee771889a81f3 0x270a07ec4371e1d 0x9400141c5804a 0xed601286528007))) (q (q (w 0x1b82259c0250ca9 0x944bc45c9804a 0x194e01286e28bcf 0x192a323c0250c8d) (w 0x94639464b804a 0x1a160128c6e8cab 0x202a361c0250d85 0x945a246c5804a)) (q (w 0x1b860128d988da3 0x376a371c0251b3d 0x946db46eb804a 0x1c2601289ce8dff) (w 0x12da3a1c0251b59 0x9412f44b7804a 0x1db60128e0684bf 0x18f2394c0250e51)))) (q (q (q (w 0x9462e463d804a 0x202e0128d2a8fd7 0x20a200ac0250029 0x944594829804a) (w 0x219e0128cfc90cb 0x942434c0251849 0xadc2854025804a 0xc9c18b884304a3)) (q (w 0x242c28087190dae 0x2e5a435c2f1061a 0x120c462886b1b42 0xba4517486b8ebe) (w 0x13d45bd486f9086 0x24a4023819290e3 0x1b5c484866f002a 0x1eec28089e50e32))) (q (q (w 0x41c2538bc31086 0x128453080e70226 0x10cc41188a716f6 0x5bc280466f836a) (w 0x2354335870f0232 0x3bc3a28aa30d02 0x158208cc1b5056e 0xd0446284cf1e1a)) (q (w 0x299c22f8ae710fa 0x11c408389571dfe 0x1f6c08c87bb193a 0x6d4337812f02b6) (w 0xc5c421889b0316 0x45208cc1f30866 0x298418b831912ae 0x10cc08c84f510e2))))) (q (q (q (q (w 0x29dc2504119819e 0x1a1a0b7c4330232 0x1f6c0d6816f025e 0x39c21981190c32) (w 0x1fe453b89f082df 0x5be08c843302de 0xd6c0d6cbe70a3d 0x5bc438845f098a)) (q (w 0x210a08cc4330232 0x175c13485cf162a 0x147c27887130d6a 0x7ca0b7c8b10582) (w 0x2da134c7bb0362 0x1b1205bc7f91c3a 0x39dc38985e30bc2 0x22c418c8665118a))) (q (q (w 0x29741d3882300aa 0x1eec23488c30582 0x5bc46144c588d6 0xc5c077884282df) (w 0x19b432f86d7002a 0x208c4538ea31e6e 0xa438b81f3008a 0xb040d5811902de)) (q (w 0x9a43dd84691186 0x136c05b401588d6 0x54262831909b2 0x4642358a5d04d2) (w 0xa60d9889a802b 0x5408c83170371 0x8b43fc40b790fa 0x3a6c561842b19ea)))) (q (q (q (w 0x21ac05b83170432 0xa444d8119111a 0x142c77f4015802a 0x54073886f056e) (w 0x8b205bc3171086 0x41423587f90052 0x5be18b801508e2 0x28f466486111185)) (q (w 0xa9c2e881f90bae 0x13c431486b50492 0x39c0b787bb056e 0xc5c421801508b2) (w 0x28c31440b7816e 0x39c22c80a38e26 0x6e423488c31dfe 0x2dc43e80150232))) (q (q (w 0x261200ac3171086 0x13ec6ad40b78316 0x5be26b84728233 0x7a20d5c1af1911) (w 0x11ac31141af8506 0x3d1c0a541b388e2 0x2e443e641b99232 0x6e40cb80e70946)) (q (w 0x254751865f0f02 0x307c297807b00b2 0x17d43d94095872e 0x2f0c23282e5113e) (w 0x3a8c79b87150dae 0xfdc21488c71c8a 0x1fec1f383ed13e6 0x2541cb8c1f0a5e)))))) (q (q (q (q (q (w 0x4bc1d78095862e 0x2343cc41b982be 0x4d45da408d812a 0x6e404689ee812b) (w 0xd2c1b783e2811b 0xc5c04683971a6a 0x25d41a58a62811b 0x215c78188bc8373)) (q (w 0x3baa0f9c8bf1082 0x27bc1cb83e306de 0x8661cb84a508ae 0xe5c2c18bef11a5) (w 0x9a610c805900be 0x1fc43e18e290ffd 0x30dc47c879487c7 0xfac1a089810f2e))) (q (q (w 0x16404683970a5e 0x9a428f821902ca 0x594134856888e7 0x18c2262c08d0432) (w 0x21242c482f10372 0x5dc4198d1105b6 0x4bc67088411ae2 0x3cdc330805902b2)) (q (w 0x8640b28db3145a 0x21620bbc269011a 0x90c61c41b99b12 0x6540bb81b910ae) (w 0x4bc2628ea30cbe 0x8640b2826908e6 0x1fa46c4898082ef 0x6e628f87e70fee)))) (q (q (q (w 0x5da262c2570551 0x9a423981b901a6 0x5940ac812f011a 0x164350821902be) (w 0x3aba046c3970432 0x2340f3808d1b4e 0x22b43f540d39916 0x10cc2504177905e)) (q (w 0x20d423587c08373 0x8640da88a08433 0x1c643ae42198ffe 0xe5e20e86be84d3) (w 0x34a2239c35b185d 0xe6467544d78ec2 0x14421ccc3f70b26 0xf344c484d9850a))) (q (q (w 0x71e0e38dd089b7 0x13d64498c490ffd 0xc5c4498c4910bd 0x1ffc23587c10362) (w 0x1ef46048ab28a5f 0xdec0e78995131a 0x14bc03d87fb09b6 0x224c42f8299115a)) (q (w 0x1f040d883171d1a 0x2ca226dc7ff08d6 0x217c04484f5187e 0x136c44183170ffe) (w 0xeba26dc31b0f3e 0xe0c61643af996e 0x15c4298860e8707 0xbdc179831f16ba))))) (q (q (q (q (w 0x1c4a27ac7771446 0x1b0c2f382bf0bca 0x28dc59280c10c8e 0xb5c02682d88a5f) (w 0x226c64a87ba85af 0x35ec3cc81b50362 0xa7434345e18ff2 0x89440545e39566)) (q (w 0x17d6323864e8bcb 0x1ffa30cc1b50fd1 0x350478a4623836a 0x9601285fc8ccb) (w 0x1e8a335ce0d1085 0x180c546466d88e2 0x3bc15246038aaa 0x130215dc2550576))) (q (q (w 0x1402337c727125a 0x2d6c2b646818e2a 0x129c321456d861e 0x21409e84b28d43) (w 0x219419585050d0e 0x197c1948801107a 0xeac47846bf9d46 0x3a8c37783ef07b2)) (q (w 0x1d162918b648757 0xaf43aec27d064d 0x139c446476184b6 0x103e2078ae289cf) (w 0x2f22333c64b0ccd 0x14ac32747cd81de 0x95410f85c10c8e 0x87c384480b83b6)))) (q (q (q (w 0x3cdc33082d9176a 0x1b9632586e48e13 0x206241acdb512ad 0x2c9444c486b8286) (w 0x22ce6ea85c090e3 0x40222dc45b1265 0x345409141019766 0x794599409b8136)) (q (w 0x1c243c448c783ce 0x1d6c5d780130646 0xc8e3ce805b11f6 0xae473b854d1245) (w 0x255c02d879d0f32 0x233604784710636 0xc8a46bcc3308bd 0x4bc18c831b08e2))) (q (q (w 0x6a408788cd034e 0x2c41e180a88647 0xdc4ab81a90153 0x1e7a191c8cd0646) (w 0x318c3ce85090c0a 0x3cc423481470a22 0x6a40d3844702a2 0x39dc3ce4447888a)) (q (w 0x1524234854d18c6 0x111c047802b031e 0xd6c46b845f0646 0xae18d8007021e) (w 0x30fc223cba50f31 0xc6400381690352 0x68c6358123000a 0xac1ad845f0866))))))) (q (q (q (q (q (q (w 0x35bc50048cd821e 0xfe456a81bd110a 0x68c63588cd11cf 0x15420e8323025e) (w 0x43c1ad845f0866 0x111c0c748cd8056 0x69c04780970136 0x140d4802b119a)) (q (w 0x111a015c323021e 0x63c0d484670e6e 0x26e2b38323011e 0x1cde7668d8915a9) (w 0x30fc2048a7902d1 0x1e22466c007000a 0x1cdc46687971b12 0xc6418d805b0646))) (q (q (w 0x43c04d81a7025e 0xd4c53447378352 0x140a888d71a5e 0x63c274810f000e) (w 0x141c63581a70646 0xac29080050e6e 0x6a4087809b0632 0x34bc05c839e91d7)) (q (w 0x233479881511217 0x31ac39b850711d6 0x148404d81a70632 0xc8c08780050352) (w 0x14485409b8056 0x23341918f3102a2 0x23c6358319034e 0x2c239bc1a9021e)))) (q (q (q (w 0x3cc405c833f06ee 0x69c1918319119a 0x117c222808f0352 0x7d45aa40b9821e) (w 0x239c2c18231046a 0xdbc20a80730782 0x107422280b91782 0x48c097800508be)) (q (w 0xc644668f3102a2 0x6a463581a70646 0x1cdc04d810f011e 0x6a405484148173) (w 0x1de412082a28153 0x318c22685d10492 0x3cdc35d842b08c6 0x2ac5e080a88463))) (q (q (w 0xd4c118833f00e6 0x3cc476680b9004e 0x16c63588cd025e 0x23c18d8319034e) (w 0x26c191810f0352 0x304c03c84468153 0xc8c0c7809b021e 0x48a03cc0a90352)) (q (w 0x26c52e85111e9e 0x1e419180a9031e 0x147c4ac40b98352 0x2f9c23484610463) (w 0x1e410680b90866 0xac04d80a9031e 0x2eca015c1a90646 0x333444b407988ee))))) (q (q (q (q (w 0x2a630c88508137 0x1cc0d480370165 0x11ac48c85e912ae 0x30fc46040b98056) (w 0x3a7c191ca7b046b 0x2e601580b906a7 0x230420ac46b1231 0x3a7c61f8a7a888f)) (q (w 0x11ac015832288ef 0x11945e085e08c33 0x186439bce9f1232 0x127a015c02b0172) (w 0x234205cc43502aa 0x17a401580b919ce 0x86203cc5e900f2 0x17a421a815511c6))) (q (q (w 0x86631188a08173 0x234424fc39112ad 0x1e474f802b0172 0x127e24f8e9e8173) (w 0x32b40c1828b0471 0x234406e84351e1e 0x3a7c01581a9093e 0x234211cc6170bd2)) (q (w 0x2e411c815902aa 0x1e601585e900f2 0x2e603c823508d6 0x2e453d81d10295) (w 0x42c4b1407980f2 0x29dc0a384e88173 0x41454b84610297 0x11ac140423586da)))) (q (q (q (w 0x54438d81b70473 0x2e4015823502be 0x1c6c3a9805a846b 0x57c0a8831b0a8e) (w 0x10cc05c802b025e 0x11ac0a5449f846a 0x8d4214849f126a 0x2e04474414b8352)) (q (w 0xf741a0871712ae 0x281a11ac31b03ce 0xdec5fd85071726 0x236437785d7046a) (w 0x1ec20e81e11d46 0x5140d3836d0d7a 0x441fc849904aa 0x6f44c0805b04ee))) (q (q (w 0x25340f388070636 0x52c0d480b90056 0x11bc5fd41bd80f2 0x6a408281a700ba) (w 0x27fc0738d74846b 0x1c1213bc3f9031e 0x9dc0dc8bb306de 0xc6c045806900b6)) (q (w 0x6f411a818f1d9a 0x6f603c814b0352 0x69c04582111299 0x6f47988e45020a) (w 0x52c0d480b90056 0x8443b841bd80f2 0x52c0de815f02a2 0x1e601580790172)))))) (q (q (q (q (q (w 0x2e61ed8bd909cd 0x6ec6fe80a30fbd 0xc33480f700b6 0x14f405c80870102) (w 0x2d467289071c62 0x1bbc1a08af501aa 0x3de3bb8a231d46 0x175c30082791165)) (q (w 0x265443f880f175e 0x36245ee81db05e2 0x26fc07b8c3904aa 0x14b447d84f10eb6) (w 0x1e401589fb12d6 0x16c0978117155e 0x35422f8f3108ca 0x2b1c4ca8bdc81ef))) (q (q (w 0x147c14283bb120e 0x29d448283e711be 0x119419f847101ee 0x68c18d805b1532) (w 0x4147228aaf0316 0x5a406a812f1e62 0x102c09340d580f2 0x11c4524889f17ba)) (q (w 0xbd4097831b00b6 0x1e40b480d50fa6 0x223a06acf31155e 0x2c945ee889900aa) (w 0x25343e984d505ea 0x3de79881050056 0xdfc27e87750fb1 0x2e41ee83db0a7a)))) (q (q (q (w 0x223c22f81bf0682 0xc9205ccaf5086e 0x2e40a5c6610d76 0x8447518f370dde) (w 0x16c4fd807b01ee 0x35418d8145034e 0x2abc03c802b0352 0x2e679881051c8a)) (q (w 0x144c40584230b89 0x1f6451889fd03f6 0x26fc0dd82f30642 0x30e479b84f10d76) (w 0x4bc6c4825517ba 0x2c943b987d881ab 0x57e31882f101ef 0x160c0af899501ed))) (q (q (w 0x2bc1b7833f0782 0x2bd406a846509ca 0xc6c02d8aaf00f2 0x17c0298061025e) (w 0x391405c808b034e 0x3560d48f31020a 0xcfc1e0858310e1 0x18409780af06de)) (q (w 0x22c0d3805f00a6 0x3cc40828e450172 0x3543e982f50352 0x17e7988465155e) (w 0x2e639582671299 0xadc6b681230d35 0x27fc0738105007e 0x2214428831b00b6))))) (q (q (q (q (w 0x9c40df40d58352 0x112c4e6818301b2 0x2e40a6842d01be 0xac06a872b129a) (w 0x3b6206ac1a90636 0x35404980b91966 0x35602f80790056 0x35b423180a3113d)) (q (w 0x41422c803f056e 0x24c05c89ff01ce 0x214418d805b0056 0xfe02f8079110a) (w 0x414032806b0465 0x53c4ff808b00d2 0xbc41248a3680d7 0x37c225818301b2))) (q (q (w 0x1cac4a6814d085a 0x226401f839d00d6 0xac0d4885101aa 0xfe19e805f00f2) (w 0x1194035c1191229 0x287201fc03f00f2 0x1d6205cc1050232 0x18ec147822111be)) (q (w 0x69c133812f129e 0x24c01581a913fe 0x2414331828e81ab 0x3de03c80d50172) (w 0x2ba0afc14f0909 0x48c40b84e3077e 0x2e4045806902be 0x1aa05cc1a9020a)))) (q (q (q (w 0x534626416980f2 0xf2c11083308347 0x1af42c283a50eb2 0x204c0f381e3100e) (w 0x1e401581a90346 0x6ee03989ff01ee 0x95417b8a370eb1 0x78c40388310b02)) (q (w 0x52c79b41bd83ce 0x213c04f88568297 0x10745c6814b109a 0x3742dc82711e1e) (w 0x13841e281bd029a 0x6ec25387630246 0xc6c02d802b02d2 0xfc07b80b913fe))) (q (q (w 0x27e02f807300f2 0x5a64ff802b0e2d 0x2f040b481a300d5 0x6a4039809f077e) (w 0x1e401f80f70172 0x52c21b406b80be 0xc6c02d833f1532 0x5a654c833e813f)) (q (w 0x27c40989570231 0x4664ff80790056 0x2e408c89571d99 0x17c03c803f01ee) (w 0x27c428406b80d6 0xac4ff894d007e 0x226a04fc05f00d6 0xa4c064886d09e6))))))))) (q (q (q (q (q (q (q (q (w 0x68c64c8181097a 0x52c0918437111e 0x25340a6809f00e6 0x1e401589ff01aa) (w 0x214401f831b00b6 0x27e0d4805f00d6 0xa3a05ccd6d0245 0x57c15b80b902fa)) (q (w 0x41439581a507f2 0x1ac428809f01ce 0x6a418d805b007e 0x276201fc05f00f2) (w 0x2e44509406b829e 0x27e0c784650f32 0xac0d4814d090d 0x63c082802b0022))) (q (q (w 0x32615c86048173 0x8ec18a859d0f31 0x1440c081850526 0x27c0c78105034e) (w 0x6a401f80b9029e 0x384c38940d580be 0xef45dc879d0bae 0x3541e584190636)) (q (w 0x53c0d3805100ba 0x2e40c781050352 0x3de01f805f013e 0x11c44308e1909fd) (w 0x15340c788fb0e1e 0x10641f6831b0b5a 0x14402e80d50796 0x4140d4814f034e)))) (q (q (q (w 0x17c04f80b9031e 0x24da08cc03f00f2 0x4645dc80f708e2 0x17406a83cb0832) (w 0x1440c081850526 0x27c0c78105034e 0x6a401f80b9029e 0xfc0c7895700be)) (q (w 0xf0c2d8879880a3 0x255c00881a30792 0x41404f805100d6 0x6a402f803f031e) (w 0x2a843cc403f8056 0xfc0d4846b09d2 0x1da2028c03f14ba 0x48c288405f85ee))) (q (q (w 0x1da43f0406b8352 0x34fc4ca81b70fbe 0x6a41068077094e 0x11ac140806b08d2) (w 0x6a46558a5c80d7 0x10240358093141a 0xfe028803f00f2 0x2302028cc3f0aca)) (q (w 0x14601f805108d6 0x1ae188830f0019 0x1de01f80510e6d 0x10ac04fc5ef0ba1) (w 0x9f417b8b5c8173 0x8845808b250bfa 0x36cc3608a1f19aa 0xe640d940d58286))))) (q (q (q (q (w 0x31c40a87f101aa 0xe9c03c8b750152 0x1dc223866311a2 0xac2378465067e) (w 0xfc235809b150e 0x874289858481ab 0x1ec1a086a50a76 0x13c432d88df1836)) (q (w 0x39744ed40f783fa 0x16c0fe80f7143e 0x6a479b86a701aa 0xcfc039809b0152) (w 0x1dc223846f08ca 0x11dc01f846b0bd2 0xd4a06ac03f088e 0x17646a740f7807e))) (q (q (w 0x287c1108d168233 0x15342da85e08297 0x16242ec80770c12 0x86454387670232) (w 0x14405488fb0eb6 0x195c329414f807e 0x2dd40a580a882bf 0x165c14a414b8de6)) (q (w 0x11bc4ab8b5b0296 0x36cc516814f08ca 0x1e402885e90136 0x14607b80d5007e) (w 0x178204dc0ff111d 0x52e1c983cb0b26 0xdfc249812f1acd 0x1c1c4ab814b143e)))) (q (q (q (w 0x107448c80691d46 0x2dd4091807712d6 0x26c46886f300f2 0x159401580d501ee) (w 0x2ca0a5c03f00a2 0x2aa08ec069023a 0x4740c0816b023e 0x246446880690296)) (q (w 0x159403b802b0352 0x26c03c8123007e 0x11ac06a80f700a2 0x11c474f405181ee) (w 0x146028803f08d2 0x48c238805f150d 0x2a410c83b91af2 0x1e463a8b5b067e))) (q (q (w 0x129c0288465007e 0x6a405080ae81ab 0x1cc0c08c350056 0x6a4237833f01aa) (w 0x11940058077007e 0xfc20a80dd00a2 0x3692050c03f0aca 0x6a477d818902d6)) (q (w 0x48a06ac9190bd2 0x2d6c6bc821900be 0x1dc06a84a7181e 0x1e4054846f00a2) (w 0x23440348471150e 0x24642f4802b0142 0x86206ac03f08d6 0x17a42538b5b1622)))))) (q (q (q (q (q (w 0x17a46d989771ace 0x48c6b340f79232 0x1dc470816b01ee 0x1194237833f00f2) (w 0xac0508471150e 0xfc23589190bd2 0x28aa08ec0d505e2 0x4bc1e5837f0b12)) (q (w 0x15447a88db143e 0x17a40348b750246 0x4620a5c6f31232 0xf2a08cc5891e42) (w 0x24642f4806911b6 0x53c0bd80f6829f 0x1ac10c814b0232 0x2ac01d811f024a))) (q (q (w 0x354178811d181a 0x234419f8a8700d2 0x11c42f489190152 0x284235846508de) (w 0xfc03c802b0352 0xfc1a9805100ee 0xdbc02e8e40807f 0x17fc5d988d1007a)) (q (w 0x10cc0dc865914c2 0x3a7c01581a902b6 0x14601f89190bd2 0x19e403481230309) (w 0x1ae01f81a902ae 0x246c0a980dd01f9 0x3a7c01f802b11a2 0x255c74f40778bd2)))) (q (q (q (w 0x160c1e080b280f3 0x1a40d480790726 0xc14006803b045e 0x14403b806b0612) (w 0x246474f803f0bd2 0xfa035ce9f08ca 0x2f0405940798052 0x38c006803b00f2)) (q (w 0x3bec7588309060a 0x6a403288e10246 0x2c0288e9f0056 0x1dc034803f02ae) (w 0x5fa005c9190bd2 0x2702032c0e1060a 0x194114800d0076 0x1dc0ab891900d2))) (q (q (w 0x6a401f8e9f0bd2 0x24140718e4c80f3 0x28601d80ab1d7e 0x38c1c6834b067d) (w 0x6140bf89030246 0x174050800d0612 0x1ac03280790016 0x14403b815700d2)) (q (w 0x17a474f803f0352 0x9cc177400b9232 0x55c114831700a3 0x1c41848e7b11a2) (w 0xfc01581a903ea 0x2c48c85e91d3e 0x255c5fb80288017 0x2c006803b0352))))) (q (q (q (q (w 0x17a401f89191d3e 0x3a7c2f4815700ca 0x295a014c1a9007e 0x1940c0800f0076) (w 0xa4468815301ba 0x3a7c01f802b0352 0x347400589190bd2 0x2e74f85e91232)) (q (w 0x8e400581170645 0x2e01f83190016 0x2602007c1ef118d 0x202415b8a1d1ada) (w 0xa5a014c0e70932 0x3942015c8fb0d9e 0x8844c8403b88e2 0x28143ac82f316ba))) (q (q (w 0xec4c68bc71062 0x2c38b802b0f4e 0x75c37381e303ce 0x7bc47d86cf0d7a) (w 0xea401fc1ed03d6 0x2c09781511026 0xee01d87a680bb 0x16cc1ba8c1917f5)) (q (w 0xdb42148bc1065e 0xeac01f87171026 0xa402e81a700f6 0x200c0e0800b0d7a) (w 0x75c37381e7100e 0xadc01d40298636 0x1e6c147403b9006 0x1c5c178883115ba)))) (q (q (q (w 0xec4c68bc71462 0x23ec79b86cf0d76 0x7bc0f581ed03fa 0x79c01480d10df6) (w 0x2c401894d100e 0x392014c3190636 0x2f8c0c48037089e 0x704005832705e2)) (q (w 0x244fb8071011e 0x1a94088864e8077 0xbdc1688883115a 0x94c12581dd131a) (w 0x2c45e08206807f 0x14b44c682f1172e 0x32fc1af803b0072 0xa8c0918249007e))) (q (q (w 0x54418d800b1462 0x23c0e0810f034e 0x1c2201cc35d03fa 0x14dc292803b863e) (w 0xfe278865b03fa 0xea02ec4710f71 0x4bc009803f0a4e 0x43c0d38c6b0072)) (q (w 0xe6014808f0382 0x1ea401b86f70149 0x20f43af88490056 0x20e441d88371002) (w 0x31ac18d800b0072 0x70408781a702a2 0x21f201cc029011e 0x2c9478482f1134e))))))) (q (q (q (q (q (q (w 0x2201dcd6f06fe 0xfb445c8de917aa 0x226472f88f3197e 0x2c24784930076) (w 0x48c7518707025e 0x7040d3815118d6 0x117c20e842b011e 0x224a004c10f06b6)) (q (w 0x223417882f7134e 0x10ac004888b164a 0x4bc1ad88d708be 0x70408781a702a2) (w 0x48c51a4009811e 0x8844c88b25116e 0x2224457875f1b12 0x2c004889710f2))) (q (q (w 0x7040d3812f02a2 0xee087808f18d6 0x18c45cb8591040d 0x2c091870905e2) (w 0x324c283403f8026 0xfc61c8521043a 0x228c444875f116e 0x15201fc00b112e)) (q (w 0xec01f835b11ae 0x4bc0a880390636 0x23c63581c1034e 0xee18c8029021e) (w 0x20fc004816100a9 0x43c01c831b0076 0x165c4bf40098052 0x3a8c1bf89a88073)))) (q (q (q (w 0x117c017841d10ae 0x213c087835b11ae 0x21645e089ae8077 0x117c222875f10be) (w 0x144c19b403f8016 0xfc1a08457124a 0xec42a81fd109e 0x4bc0a88c6b109a)) (q (w 0x23c0e0810f034e 0xe7a01fc31b1066 0x9c6aa85071706 0xfc46b85210682) (w 0x213401d885503fa 0x544004883310a2 0x43c63581a7025e 0xc6c0e08029011e))) (q (q (w 0xf140c040098632 0x16cc1ba833f00e6 0x35c014cbc1065e 0x25ac01dc42d0196) (w 0x24c0a681c1000e 0xea01fc10b04ce 0xee004814d0382 0x37c7538bc11575)) (q (w 0x33cc2d9406581ba 0x112c226818304e2 0x19406c8b2f0052 0x99c18c831b0382) (w 0xec06b810b029a 0x1b22004c009007e 0x414034808b0382 0xe8a014c00913fe))))) (q (q (q (q (w 0x299a01dc0610936 0xfc4569403f820e 0x23cc70b8e7680cb 0x2c9c1e78d7680d3) (w 0x1c617884c080d7 0x1de2e487310aa1 0x23e203cc13d0d0d 0x320200cc0190036)) (q (w 0x7a200dc04d009e 0xbdc6a1408b8caa 0x2863508ee2811f 0x3102052c90918b5) (w 0x24f453f40ab85ee 0x32e28e819e8167 0x1a6206ac75f0f81 0x239444240d9876a))) (q (q (w 0x183c4778a3081bb 0x157c38b40df8a9a 0x76c0ec824681c3 0x39617b85a881c7) (w 0x2ecc281803d1c5d 0x1ffa07bc1cb094e 0xb4c12f40e581ca 0x310c32740fd84fa)) (q (w 0x23c41e88490820b 0x62c2f4889c8217 0xb04422410f816e 0x22642578a9a822f) (w 0x1b0462a80010fb2 0x1a0c4ad867f145a 0x60c585e91552 0x2b3c1bd80671e29)))) (q (q (q (w 0x269453e8491083a 0xbc0658739136a 0x14b4000851d00aa 0x2aa433f8983016e) (w 0x2632000c18b0bd2 0x36e469c4119932a 0x47672b830f0622 0x50c71b806910b9)) (q (w 0xfc4419411f81ba 0xfc4423412590a6 0x1144452414b9156 0x22820a6c7410a4a) (w 0x2df20a7c83b1e06 0xdfc13c81c5003e 0x167c42b8cc31aa2 0x16c46ef8bd50b12))) (q (q (w 0x39b20a8c853079a 0x103c1f681510ebe 0x244406e813d10ba 0xf340c5889d189e) (w 0x22475186ef0cbe 0xdc410141518016 0x1a5c2a885db05e6 0x192c39986530c9e)) (q (w 0x55e00e84b30c8e 0xed41c3801f1d0d 0x91c16a8dd90dba 0x4ec0ab89db02d7) (w 0xeac44e8c4f027e 0x2dd4427889115a2 0x38c0a88887110a 0x1bbc38a86a70112)))))) (q (q (q (q (q (w 0x3a8c79b874f0cbe 0xf34296818b1b66 0x5f648988ca82f7 0x191a092c12510a1) (w 0x21042f3837f0f7a 0x3a8c32f8329107a 0x19437f814c82ff 0x52c2548ad102fe)) (q (w 0x38c438a8c150216 0x65404286870652 0x3b82085cea30cbe 0x366c3d8414b99be) (w 0x337c23286d705e2 0x1674688833f0e7e 0x144c1a885ad0b12 0x39e42ac8acf16f2))) (q (q (w 0x32c65f86351116 0x1a2065c3cd0246 0x32c41c814d8572 0x62c5ba8891109e) (w 0x43c0bd8151110a 0x43e37081e88197 0x1b5c7718ad11886 0x5ee7518f370e2a)) (q (w 0x2dd444880cb1126 0x5444088887110a 0x30fc3c440cb8316 0x5fe777860482a3) (w 0x22720c0cd570edd 0xbdc39341858286 0x391a0c4c8471196 0x68e5d2818f8a1e)))) (q (q (q (w 0x197c04481511551 0x109a0a8c0cb1d46 0x6a621f81a58006 0x3a8c32f8df902a1) (w 0x73c4e541518016 0x6de3c781b38826 0x28ec0d881cd0f61 0x6dc55441b18316)) (q (w 0x6c4751865f0112 0x3102065c0cb02a2 0x54644887b10582 0x15b45ad8937141d) (w 0x6c644086410f9e 0x37ac0d88b6310e9 0x62c4268c490596 0x37fc6ac41b18b22))) (q (q (w 0x19043e58e570f12 0x31220dbc85110ba 0x6dc0ddcad31316 0x6f620f8c20836f) (w 0x6c606581b1036e 0x93c0dbc6eb03d1 0x31243308b0104b2 0x2034426887b1e6e)) (q (w 0x3a420ebc0cb10ee 0x75c3c481e3880a 0x6c40eb81bb0362 0x75e2008e908363) (w 0x7b64408b99106d 0x2dac5ce8c0f1af1 0x30e407a85e48423 0x21ec41b8ad31892))))) (q (q (q (q (w 0x21dc406884d1dea 0x32c45442198316 0x8ce38a8e268453 0x6c411481bb18d9) (w 0x6c4114827f046b 0x92c0eb82348497 0x220a0d8c1b10452 0x213444088371e06)) (q (w 0x38dc302885e8453 0x15b449b423590ba 0x2d94125cb5b0c5e 0x255c4f98c1a84cf) (w 0x389a138c7c108ca 0x1f3c58c84af0d02 0x3bd442681b10002 0x606588750316))) (q (q (w 0x8417282f10465 0x8643a83ed1a4e 0x32fc0108bd51ac1 0x62c77a80010c6a) (w 0x213409181a30532 0x1ab2000c0cb0362 0x337c4d340218dd6 0x393c552898d05e2)) (q (w 0x606581b10002 0x289a0d1c55916f1 0x8ec54542338b3a 0xfdc4f98d27051a) (w 0x9de0f089e084e7 0x30c45d382731d21 0x68e1aa81a3180a 0x68a139cdbd1525)))) (q (q (q (w 0x62c18e80010362 0x21345e888828003 0x201a000c0010196 0x1e24202878b194a) (w 0x6c40008355173e 0x1ec1cb8b04851b 0xfa419c833d06f6 0xa3e1aa89b312a2)) (q (w 0x2b0c073873b1965 0xa3c1f689f30856 0x2e9c0eb428f8286 0x6c40008ba7051e) (w 0x62c18e4001851a 0x1e3a000c0010363 0x276a0f1c21103c6 0x152c1f481f900f6))) (q (q (w 0x40f18872851b 0x443981a30196 0x27460d41a38196 0x54422d895708ca) (w 0x213c17b818b06aa 0x1d0c00e8196813b 0x7a432786770dd6 0x2c9412c824f1212)) (q (w 0x2744458a371e6e 0x224c17b88871022 0x1e2c3c7409d909e 0x2e7c51280991026) (w 0x3cda0a8c18b06aa 0x2740a841e38b1a 0x406588730346 0x2fb40fc80de8003)))))))) (q (q (q (q (q (q (w 0x40d8409d93c2 0x61443e40018016 0x4065c859111a 0x54637f864e81bf) (w 0x37a0d1c00110b1 0x223206fc1a30376 0xfd2000c0df0002 0x2c00040df86aa)) (q (w 0x68e44e887c8003 0x4fc09d815702d5 0x38c2828ea30dde 0xeac44e8f370d4e) (w 0x1e743c9816b95a2 0x1e2416587910f1a 0x23ec6d9870f0e9e 0x15ac241852d0316))) (q (q (w 0x12e4281428f8002 0x195c414429387de 0xaf40f44295857a 0x1b5438a8828852f) (w 0xcac1da8297178e 0xa54161429781da 0x98c2248a08857b 0x2ffc72b8b9d067e)) (q (w 0x1a2c370811a84c7 0x98c42f8c4303d2 0x2b440978e6f0756 0x213442e8851113a) (w 0x15ac0c58853100a 0x23ec3878f370dae 0x93c6a6828284c7 0x2f1c14b82c30bbe)))) (q (q (q (w 0x1f7c08e8bc91196 0x4bc09a813f0276 0x20ac440889f113a 0x3cdc36b82991156) (w 0x36cc3a788fb0ece 0xc261218bb485cb 0xbc4250812f032a 0xcfc50786310892)) (q (w 0x2ffc2c88deb12ea 0x5aa190cf371212 0x23ec3878883115a 0x187c25c868a82d7) (w 0x176462187690647 0x1b5c071816b05ee 0x23ec3b38f370d4e 0x220c3a1810482d7))) (q (q (w 0x2240418877101a 0x1da472c861e820b 0x228417b85d91886 0x414071816b064b) (w 0x1d9c79b86a70dae 0xbdc184416b91f6 0x5ac44e81951106 0x1d3c13182e50642)) (q (w 0xa3c79b8db31212 0x15ac00084830a5a 0xed434e42638362 0x36cc3a7816a851f) (w 0x16bc5fd416b913a 0x98c42c42e599d2 0x33a431b87168613 0x62c0978cb709a6))))) (q (q (q (q (w 0x22741318001019e 0x1c7c28b83688643 0x107438b80130d0a 0x32dc3aa84d319d2) (w 0x208c2b5818b025e 0x347c4ab432b819e 0xbc448787bb09a6 0x210c195866f0576)) (q (w 0x14b446180010cd6 0x21f418482630642 0x5ac46142bb84c6 0x42b584830a5a) (w 0x21f415d830904c6 0x212c000426384c6 0x147421987228577 0x98e13180010576))) (q (q (w 0x208463b89fd16ed 0x15401785a7055a 0xaee00082ad8a3a 0xc262c88ae50b61) (w 0xc861318bad0001 0x35e2195cd7901a5 0xfb45704331872a 0x226c198874d066f)) (q (w 0x413183211186 0x4bc6d084a284c7 0x146c6574321913a 0x24ac5428b811b6a) (w 0x11fc2308a5d0946 0x98c0cd88c314ee 0x1da442f43318002 0x129c26484c7132a)))) (q (q (q (w 0x128c097889c86b7 0x21adc84d06b6 0x2274441435d94ee 0x11ac14082c10156) (w 0xd74251812f0c7e 0x4131833106b6 0x2ae00082630336 0x2ac28e89810576)) (q (w 0x2ae13180df0002 0x2aa0cdc2f71621 0x2d944ba40ab8016 0x22475b42638a46) (w 0x198473487691106 0x62c7518f370cbe 0x413182bb932a 0x2272131c4a70156))) (q (q (w 0x21d2198c18b196e 0x129c13183311dc6 0x3ec055874484c7 0x129c00082631766) (w 0x134c02f88a081f7 0x2a454385e9036a 0x40c584a701f6 0x2e14214800080bf)) (q (w 0x148c0008bff1562 0x2d9436940a98156 0x3ee2918bff1562 0x9b20dacee310a1) (w 0x214c29681b50dc2 0x23ec3ad85d910a2 0x31c438a8ad110ba 0x213442e885110be)))))) (q (q (w 0xe0436941b581f6 0x199a131c1590942 0xa545e3426d803a 0xd6e367870f0663) (w 0x2f244ed829704d9 0x227409f813b0112 0x220444f88bd1196 0x1a9c14c88ab1056)) (q (w 0x364101426d9e6e 0x4fc09d80e3003a 0x22740448bc913b6 0x1a9c14c852d02d6) (w 0xd99e6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019715812147231),(1,1805962143481282566),(4,1008893738242678922),(5,33),(6,98967590600843),(7,9298275986130812846194),(8,80274013634694),(10,16107659378),(12,517972787932028935),(13,58830448975883),(16,1382623779380936719),(17,62871522074282909435568268),(18,2515303549404408924402198767779874),(20,123155973906577),(21,247617327665864947960887115801),(22,127008760782983),(23,129208119517298),(24,120408737988662),(26,136905372606609),(28,9335174026811630264434),(29,1053958324973297819),(31,115462613704839),(32,50780788066544879878111366),(33,9298240006262598221958),(40,465521978768795551508016021619),(42,129208119640178),(45,12214255649),(46,136904902000664),(47,614088083216768114986513752095),(49,1117024661197520928),(50,2028481148238765653707132259008543),(51,9150643533480057020530),(52,1085434037159788576),(53,856683826994272049810003722269),(56,1441255792728006688),(58,9334975841487306236045),(59,3874275677622216785992),(60,409845160357314579),(69,30226503031993018907582470),(70,14698537099),(71,562982392705581081),(74,270248416054075421),(76,936862535235387531),(77,1035941174261735538),(78,571996610096150958848310968375),(79,1121513419297931378),(80,1139477232688234528),(81,7748177509188844838934),(82,1950102071508459542),(83,68723436617760),(84,5132063720829662184323646332231711),(85,1117021915707818015),(89,4612122917622981787680),(91,981886983817388059),(92,136903493304434),(97,2028471242300489109506482273075206),(99,1035928528602734689),(100,68727597850679),(101,8855419053361531715615),(102,8486488647446805201010),(103,16107921555),(104,1040455772629549190),(105,8670960626971927199878),(106,9297843613625395445784),(107,16107430035),(108,2810208353144455974452365973553918825139011615),(109,542281209391555010140188172302),(110,8265123232001669980187),(111,129208120254671),(112,1080984319374213254),(113,20267163662),(114,76171477040524195503800350),(123,7139955416177233717981496956690464),(124,1080964525748797466),(125,5132063720829772914335383287349363),(126,4206132396422405898246),(128,8670956115675248304242),(129,1139540462795399282),(130,6490995057212478455270882060492815),(133,33070332911130015918315105878572698774638919147546),(135,37782621648672199597785122),(136,1751943688038268943),(139,1441218405171699737),(140,1135009371148189728),(141,563016481593196636),(142,76473708761182573553754232),(143,41210956484709903032618051183141183515),(144,85214298890254),(145,121510666289266),(146,37222156860801603929126895871936684055),(147,134150821666930),(149,1058466873409265803),(150,563003285842821152),(152,18438295717155610491609113),(155,50033080918045),(162,7637668203529170501777),(163,1013430876665798801),(165,9335137978771009937522),(166,1085434037159780384),(167,792357795734240164254402961440),(168,30225174866419711819833354),(171,11053888564015691425077620468964590510436822171658),(175,3689727158896883564578),(176,12214755382),(179,837756402579759239),(180,116562327077014),(183,1121528813467205789),(184,7489733916781694935066),(185,1080966175619743776),(186,9335169523759611019379),(187,5111474247386027965367792544464914),(188,777501306705948881646967545906),(189,37783396425436293773934624),(190,5111781274651687378437933902323726),(191,74960263689518299743150138),(192,9335065890931475734551),(194,409871000759697439),(195,963141228878298764383592112151),(196,777502516148259315945191202842),(198,9298276019114752237646),(199,139104395993249),(201,1288047087694594070),(202,1288047087694594062),(203,1288047087694561294),(204,76171514199766513923932342),(205,14020088512500852293691),(206,1139531115805270173),(207,9335137998015014060238),(209,1080977162414317594),(210,34457485285838776661262342),(212,34457817327232103433191430),(213,53332421107741),(214,1035952723966255218),(215,1000370411501929863999379488800),(216,12483739679),(217,132506251927697),(218,22655962936968099612426872240252233394441121169439),(219,3689583020616311783439),(220,120960977158258),(221,8523328057208417288223),(222,9335169526511544574067),(223,1058472916696588402),(226,3948053620326769246214),(227,1085491219952558233),(230,132506251927705),(232,123709756219537),(234,136903090692231),(235,8892384612849502863567),(240,91819019944070),(241,34458075478080090248921120),(242,98416089710726),(243,124804368777350),(244,222108060123170),(245,92918531571846),(246,6490997545790706143291930548224032),(247,99515601338502),(249,792357796619918102712984354848),(251,194621209362531),(258,139104395567159),(259,9150666050928169631776),(260,43985767284767),(261,5111761479097403665727648868548622),(262,139103322112160),(263,126455112851590),(264,9335137998015349514355),(266,4464634536726974890016),(267,11621714496409299034126),(268,38884340952089903297910337349481660447),(269,8892371075658583056529),(275,1342130966965346314),(276,792357796619792001923417751584),(277,1085496717980688557),(278,9150666038282174070815),(280,76171477274750968814780530),(281,1139543211641512117),(282,9298276008123998036026),(283,130304208887976),(284,1843224),(287,115462613950599),(293,76473708761163329214586995),(296,136905304252471),(301,11289668611578937106450),(302,11289920813158069854226),(303,34456525915544701768908806),(304,127007485706263),(305,990912327967809675),(306,1040418382992457758),(307,626472622171589625407146795123),(308,237501021814815),(309,100617327632498),(310,41875712484230201443074232278524887071),(311,837769598330101906),(312,76171219024824891184480280),(313,8634071641874446803142),(314,136905372606671),(315,8523413689378851078278),(319,1085496718316544207),(320,15100739608),(321,14020966716625668972576),(322,121509995208846),(323,517972786523103285),(324,76473708684613130262413344),(326,747785607533317614725862613051),(327,1346594981489491974),(328,1135043461982617785),(329,12987070831176561827872),(330,7139717695721933848829895180025881),(331,1393932703973424227069362868678490577539579914),(338,16926990841650492131721238),(341,114363102060679),(342,1058472920723415154),(343,1085494517883805879),(349,41875712484224760538894603562353164319),(350,3925268735820996814775118021213551178637656096),(353,9150125523854927757336),(354,9187564043223428407410),(355,123617277286604794686095392),(356,1121530463137489065),(357,113260302041103),(358,136351858401432),(363,1414163272303001611),(369,9335156003616356540603),(370,71032509456153477731557530),(372,131956831862823),(381,940939013525403961419945697309),(385,37480390031619712922959900),(388,1139543212648259791),(389,65893320177534707198853134),(400,8080583684741128257567),(401,7707625169460216021636847933751330),(402,517282371951379714931315624690387777765408),(403,175925887434784),(404,10551947481160811274251),(405,8671010166567828275334),(406,9335174030110030938226),(407,132506990575761),(408,58492522495124703488162775334985662489),(411,114907086069792),(413,139102919499930),(419,1468216364308684806),(420,1468229558448218118),(423,1085481323139809415),(425,10604445729),(428,113811735560327),(429,8356662271941034074267829768814617),(431,139102516559986),(437,132505044328590),(441,128657693171867),(444,128103306305670),(446,94912114339021036592758839),(449,13355924648407215857675),(450,10551803346181526118429),(460,1085496716705767610),(468,436899196801646618),(469,436892599731879950),(471,131953878876316),(474,1823976541990764550),(483,14026547232),(489,76171182131347190535807111),(491,472934041403162658),(492,1504246261309063182),(493,1504246261309030414),(495,1035951071812124711),(496,8265082710607321956496),(497,76170591488721168286089246),(504,2028481148238765635681188743208983),(509,106394327518120781818855456),(513,2176968032515577339926),(515,139104932962539),(516,15101206673),(518,9150566931048664883227),(520,9335174030107010637969),(523,8265127748253063970930),(525,1008923428546789520),(528,1116992773347049504),(530,1522266157712302098),(533,14295916658),(535,69521278119894782356971552),(536,117112149532786),(537,14698569842),(539,14161174642),(540,120410684416114),(541,981898528287678579),(542,1630362445917470759),(552,901329760961706433389148102732),(553,37222197420689303460929253647274082444),(554,1085481322938507406),(557,127007485796494),(569,127558852468871),(570,1139539913441747059),(573,1139533865859399713),(580,13356510121307381817403),(581,136904030511261),(582,76473450488742895968469198),(584,1558296054712582170),(585,1558295504352788506),(586,995415927863992470),(587,810742502202261534),(597,9298276029017134923869),(601,1841990940500246534),(603,15052993577442286829597),(605,32342344752912628957028366),(606,136354475909272),(608,1441218405239021600),(609,9335174030110097776754),(610,11437499269896189689875),(613,1058466322915647630),(619,517972787999858726),(620,1013424279260496014),(621,76171218979794941218095218),(623,1139540462392541341),(627,100954161428939081547038734),(629,1080992561147732067),(631,563013731606028348),(632,420),(634,62476170238403388929706536199776428066),(635,70730425516595134570651674),(636,132506923573456),(640,193520556802080),(641,1585320401323032608),(642,17594266599438),(643,1058470170803519626),(644,139103322120307),(645,16712073240),(646,1013396787845799966),(651,194620672491619),(652,194621209395299),(654,129208120270962),(655,15705358563),(656,15436898419),(657,15705333875),(663,1349340742479983736605079160512005069875527686),(666,503678055741790088286143465109240276279323),(672,8634062612682207576178),(673,1040455772025569414),(679,1693419988130259017),(681,197920146923592),(686,16926990841650492131688462),(688,42041298039091981039655947453574930446),(689,76473450479738444485828722),(691,119856365101171),(692,8634112174819372351602),(694,1139543210299138205),(700,8744815151213861757070),(703,1139539913509404845),(706,129207784546474),(710,1072090532096617398152890499104),(711,200119438647372),(714,132506923434157),(717,8670987640872774353051),(720,1121528812595183789),(722,626470204061668936626499461265),(723,124259512238194),(724,9150404802557564420126),(725,2213861508018545573910),(731,9335169526511544524915),(733,2535585955985303143781221217329166),(734,109412029908191688335450154),(739,134705409843314),(741,1058460275534192779),(742,134155586912370),(743,134155586650226),(744,134154512908402),(745,1139547608681250930),(746,124258908258418),(753,18136064266755552825303066),(757,921139219441970303187357696050),(758,139104933027954),(760,1589849285690908694),(761,139104664330354),(762,3689583020615439302662),(763,131953878859837),(766,517973337956999210),(769,9298280541963484070003),(770,68727597850680),(772,206716307144808),(773,1693419988130267192),(774,206716307144760),(778,1121530463808970936),(782,1711436585663037532),(783,1711436585663037500),(784,1711436585662906428),(786,9335156015712461103312),(787,1040455772965298358),(788,30790016974870),(793,113643491673811017206792226),(794,1139543211641249949),(796,1032479775902164654429017956383),(798,263428181326936634102202956220395304184451595774312454),(801,1139531660124422176),(802,10201333784),(803,1751918947952836614),(804,932331993881960478),(806,1549697656571709014030),(807,213311967100962),(808,34458075482583139919085586),(810,14942272545964605792262),(811,224856839192610),(812,120410080493682),(813,3449191),(814,1058470171944542378),(815,3514655),(816,3547451),(817,936862535705043083),(818,1058456975187476648),(819,16321753051493542756696070),(821,1080966177365057587),(822,136899801104408),(824,3186971),(825,9187527987488173162550),(826,3318043),(827,264949393729511753329133477906),(829,5111761487559958415194029906198542),(830,1135039051452530730),(834,15089702383366206349318),(835,17594266632214),(836,216060746170402),(837,490950638600355874),(838,503677388511116232133760281814015020556322),(839,3187043),(840,30831297992210755663183878),(841,120960977133715),(842,3186987),(847,3383599),(849,708172432675393188987698151455),(850,56628540162062),(851,3547439),(852,3186995),(855,3350835),(856,13651540942794041221170),(858,3449143),(860,1292563332980850710),(861,3547447),(863,450639494108667310295430193177),(864,3416379),(865,3800479667736824397834),(866,36573880323514957748928546),(869,37480390031619712855851036),(870,14698586266),(872,490950639137423432),(875,3547457),(876,3285329),(877,1040451924338860179),(879,3318099),(880,14942425704640249831496),(881,15053106169082507141192),(882,1472695771055865862),(884,1139539913509396685),(885,1823976542863245327),(886,3481935),(887,3514703),(888,1292566082363932698),(890,711649014735487006),(893,1035908187906162790),(895,14351814606019314769930),(896,1139531115939840200),(897,96722330548270654896406560),(899,3514715),(901,111838108835827811588194388),(902,9150593953743256158238),(905,8121122872),(906,3514721),(907,131951194357894),(912,990912326558498963),(914,114363102093451),(915,11585073225236054728730),(916,307042076919304344603996602374),(922,1445714861195280443),(925,3579028655864109285398),(926,139104395993248),(929,14351832620417824284678),(932,1116972981198831736),(933,1058466322848104562),(935,3416435),(936,563012631691485213),(938,1139531116342124698),(940,1053922586415644778),(942,1441182670641324064),(943,68725987041312),(944,792374110107909430037184716818),(946,623996742093032377856596467912),(948,563016481593065532),(949,127243907139973097386860582),(950,1825612476385536330874805383479311),(951,1013393482733314071),(955,424),(956,32438948806682),(957,11585118278274758623261),(962,98968060395688),(965,132505043869831),(973,139104395829436),(982,9150593988386597568662),(990,409868250168680467),(995,1441184320109936669),(998,355814609279770649),(1006,1139534415481421978),(1010,132506252337312),(1013,2028389531003455741867140741021714),(1021,1085491219147604110),(1025,819735405792378934),(1027,837749804301860922),(1033,981864992377716826),(1036,37783175028475312430604314),(1038,9298276025712023183453),(1040,98416425255046),(1042,981898530502271091),(1043,139104396083388),(1044,123323420671525002857275424),(1046,1032495794575179479080858001434),(1048,1134987379708313724),(1050,1085496717510787225),(1069,132506251952273),(1073,96723363845208145057464352),(1074,15052993577442152669216),(1075,6490618679009301973763125131026438),(1076,143617366974359995321851920390),(1077,37783175028475312430604319),(1078,1139547609016713330),(1079,1080990366620385302),(1102,43432857034778),(1117,76170370343981555338436634),(1124,1062978720179241074),(1127,196819561537571),(1129,1067469673812541582),(1130,3383583),(1132,63779392602162),(1134,770202407363797126),(1135,1058459725644046478),(1142,23878351220444054044270614),(1144,53332488618016),(1145,6510215200),(1147,3481959),(1148,517972787932479526),(1149,413),(1150,1058466873409683663),(1151,1139535512979595432),(1152,120960977551474),(1154,116562259992721),(1156,3547423),(1160,10551947470165694996494),(1163,986403230916870298),(1164,123155906691105),(1165,842271545871089778),(1166,981898531575742554),(1167,4206308038458818846738),(1168,1396182408629731366),(1171,8892366588004559020166),(1175,1139543212648366288),(1176,616566985867709923647262515232),(1177,127007485771918),(1181,708169410360627974136431861792),(1183,707150362641645626),(1184,4612167953620597465117),(1185,27808651491857247890653213),(1186,106394770294026689950908448),(1187,199018785882147),(1188,9298212975317508284491),(1192,127007553347786),(1193,139103322218696),(1194,1414162721943052317),(1195,1671321),(1196,9298276030116244635762),(1197,3481903),(1199,1396182411850997810),(1200,445884951620042758),(1203,1085484072321990795),(1204,66499000698567076326113426),(1205,1035943376841785478),(1207,68723436568618),(1208,11437526324480443850790),(1210,139103053766856),(1211,3416445),(1213,1058470171944542394),(1214,1139547610090455154),(1215,1139547610761887858),(1216,1017933924792713330),(1219,1135044010932404326),(1222,4026990624),(1223,139104395854029),(1226,138550948626493),(1228,8634067138824910782578),(1229,8486213926214093299735),(1230,8633787858466026315806),(1231,986388934044049522),(1232,8634112177563386011744),(1235,9335137995815051034738),(1237,8486340030308973068315),(1238,136903895761010),(1240,1085494517682487497),(1241,8634116677870720508108),(1243,129206173802669),(1244,1139540463198052466),(1245,1040445877024596103),(1246,11585118287070851473434),(1247,3449203),(1251,113813010628743),(1253,132506252345504),(1256,1441184320109928477),(1257,9335133493865563725938),(1259,9298275992726473170974),(1261,1360145915297710094),(1262,1117021357562339383),(1263,1630427866859126826),(1264,127008761307302),(1265,2973999),(1266,136349642858551),(1267,1117021362931564587),(1268,1085491219281461263),(1269,128657491878089),(1270,139103389261938),(1273,132505379938511),(1275,321),(1276,1612345298024710199),(1278,129207784136843),(1282,1139543212648317098),(1284,1139531116342476954),(1285,111834973357709642949214290),(1287,1139544862318485724),(1290,120406858940439),(1291,1139531116342493384),(1292,120410080764051),(1293,1058472919918100594),(1296,1040455772226896006),(1297,3481963),(1299,139104060407989),(1300,481941788937347086),(1302,3416427),(1304,11437499272096421175334),(1305,9335038901779036323954),(1307,58827899101234),(1308,1085497268072218825),(1311,623989789920897730672067838097),(1312,9187564043223227007144),(1314,63779392733266),(1315,1058466323049865370),(1316,123157516910649),(1317,1053963273782313099),(1318,1116979579207491614),(1319,123708951330966),(1321,36574286156372784414244886),(1322,132506923581645),(1324,1810641),(1325,1135020366264647741),(1326,1843404),(1327,11585118260682304167978),(1328,120410617782426),(1330,136904366006386),(1332,1013424278790725789),(1334,113812742258830),(1335,136904298438801),(1337,123709756661963),(1339,15101305051),(1342,571996609321662447126827810930),(1343,1585335794821455904),(1345,9150580471538992431218),(1346,132506252378321),(1347,1117015863494377505),(1351,132506990534801),(1352,1139539913039519898),(1354,16712081639),(1356,14094508182),(1357,157786428899360),(1358,6973675491067398676618),(1359,139104932814962),(1363,986399381619105906),(1364,86446239720617418101612558),(1366,1099007517198532722),(1368,8634067138824709456076),(1369,32989308665882),(1370,1441220603993653277),(1371,139104932561010),(1372,1139543212648202385),(1373,136905372786896),(1374,123624471534807939987816480),(1375,1693485965002088473),(1377,127007687565462),(1378,12765709902292852490266),(1379,1139547061006073971),(1380,1139539913509298381),(1381,9150598470542459920441),(1382,76473745650166570851860680),(1384,12987052816778052313120),(1385,409860003831472150),(1388,68725986557981),(1390,15168348274),(1391,168781746176034),(1392,66526963695648),(1395,68725986754589),(1396,1445673074652561430),(1398,114363102478471),(1399,115462614106247),(1400,1121528813467689120),(1403,1121523315976364201),(1404,1121520564311597170),(1405,127558852821203),(1406,1040455772629557383),(1407,1441184319908610073),(1408,11585037213481465954335),(1409,12765561280205473407007),(1410,74961665912330613857763511),(1411,990912325082046578),(1412,1139547610761617589),(1413,891425031574011810672575840326),(1414,132506923425945),(1415,1058466323049701515),(1416,14020088512500852293692),(1417,8707921672962785788108),(1419,1121520564580032626),(1420,927827290380279867),(1422,58830449360955),(1424,1085491220019650705),(1425,123708816728209),(1426,58827899101210),(1429,1139531665762771132),(1430,9298276030114432434290),(1432,127007687368839),(1434,136904633532440),(1435,1040455772629549224),(1436,134155586986098),(1438,9298240006267967611082),(1439,1058472916629209118),(1440,9298240006267967471818),(1441,1666466560019808338),(1443,472934040799182882),(1444,8670956116774760177821),(1446,9297996736012726255648),(1447,136905372786895),(1451,14094033031),(1453,139103053611165),(1454,558506282278354978),(1455,9335169526508390031475),(1456,96723215838844014482128951),(1458,132506655146185),(1459,792356586808438597562869219360),(1462,127008761110663),(1464,139104396075069),(1465,1441184869798633497),(1469,120406859235442),(1471,1378133375638200343),(1472,1085496717980950733),(1475,1630361895557636173),(1476,198468560125986),(1477,4612208489316651335712),(1478,8707921659766699933834),(1479,1058466319492538482),(1480,16175046861),(1482,1139539913039519931),(1484,96723400707168341942788128),(1485,8634058098081557733406),(1486,139104396075209),(1488,1085491220020101280),(1489,990912327095312498),(1490,132506252443808),(1492,120960977158219),(1493,1974493),(1494,1085496718316495055),(1496,8043600154838469697559),(1497,121510733349021),(1498,32989308600346),(1500,1139544862318362829),(1501,1085496716705276043),(1502,1085496718383489169),(1503,1085496717980852429),(1504,132505379938449),(1505,2040012),(1506,34458075469069042502090775),(1507,1441220604195176480),(1508,43432857034774),(1509,828762947891413043),(1510,1139547610493149365),(1511,1139547609687875765),(1512,562999985160060959),(1513,1612416773058781222),(1515,9335137998015416770772),(1517,1017933924591100018),(1518,517946946456313882),(1519,130306826453197),(1520,626472622171535567917967384691),(1522,1085481873298792590),(1523,129207717552242),(1524,76473745654662473360932978),(1526,127558852821199),(1528,1058462474557808840),(1531,8892253969423082332296),(1532,76473708761182573218447475),(1534,13651153627726985224245),(1535,9335169526510470668403),(1536,114363102224523),(1538,1139543211507310793),(1539,131951865110620),(1541,74962293205176722878677106),(1542,1040448076048302222),(1543,14832722120),(1544,1058460275534053515),(1545,1013424829016227954),(1546,12986944727088460570656),(1547,1139543212648104124),(1549,1058460275534569670),(1550,136905372598473),(1551,132505044336841),(1552,139104396075212),(1555,1139547610090717298),(1556,108207753123015370616922210),(1557,66499000698578620929720463),(1560,127008425853042),(1562,127007485812883),(1563,126456052187175),(1564,517946396431958042),(1565,936862535436583047),(1567,15100780689),(1569,1441220608355901472),(1570,139104932995309),(1571,139104597410001),(1572,409860003831472142),(1576,37783396492990289057120288),(1577,132506722214088),(1579,1121531013564825808),(1580,9335174030110165172429),(1581,1288072926284996630),(1583,6715331001493094449206),(1584,1085488471173865626),(1585,136351656902713),(1586,819742553489719320),(1587,11807033199946923212832),(1588,136903828127768),(1595,1058473471284396146),(1596,139104395829393),(1597,819754099772031030),(1599,127558852591715),(1600,58830449360938),(1602,1040451924406165709),(1604,53332421115933),(1606,1139531116543623282),(1607,1121523314701451409),(1611,11807051246232075173920),(1613,8597119575042276073612),(1617,777502516148493557006649753720),(1619,136904230830104),(1620,1040445877024710791),(1624,1085490669526048864),(1626,7600896314770914394139),(1627,1080966175754780699),(1628,8264843959344266731547),(1630,1139534414742806685),(1631,1139531664151781490),(1632,50031738830877),(1635,58827831918618),(1637,94909974516707936260407322),(1639,1396146674501599247),(1640,139104396075240),(1641,563016481727365219),(1642,1053956124540297330),(1643,8634062628074497851506),(1644,124257364500594),(1645,120406858768467),(1646,10551803340134145040398),(1647,1139527816330846322),(1648,8634112154473641828406),(1649,9335174029561348718773),(1652,1058466873409249419),(1654,132506655137993),(1655,136905372827879),(1658,8523418195731351330930),(1660,131953677492362),(1661,16980582641),(1663,1139543211104665800),(1664,1139547611097432272),(1665,12765628834750780792858),(1666,1121528812594897041),(1667,990912328639144093),(1668,1135043460707532914),(1669,136904970092714),(1670,1139544861982810317),(1672,1630362445917470779),(1673,9298140884736309698590),(1674,120406120915058),(1677,1062978719843827884),(1682,927841589400092687),(1683,16980254908),(1686,1058466322848104590),(1688,1135039612953395305),(1692,1116991675178483832),(1693,13355924648408021327914),(1694,6715326496793754263686),(1695,15101304989),(1697,32989040082969),(1698,70730646877534465519370282),(1699,9150404784419448447030),(1701,69521277926230652866912298),(1705,9187564044872695849074),(1707,139103321661585),(1710,1053941280395296874),(1711,98967590625448),(1712,927840490828922958),(1713,1035941176207327271),(1714,8043618185727237677083),(1717,132505043869805),(1719,8265123242997524987979),(1720,1053944579600334891),(1721,132506251944081),(1727,8486186851288941322263),(1728,1035926881885814886),(1729,1117019163639873575),(1730,132506722099345),(1732,517972784979566618),(1733,139104395993293),(1734,123707273224246),(1735,1008919576832638991),(1738,8744693534779314937998),(1739,1139543207480066078),(1742,1842040973782655010),(1744,14831853600),(1748,1058466322915647623),(1749,9150638968851158327395),(1751,1139539912234213546),(1753,416),(1754,1085496717511073962),(1756,1139543212648358057),(1757,819742001720664094),(1761,8043600124599484022813),(1763,9335043413625605308530),(1764,1121528814205984849),(1765,13282196222757032304719),(1766,13283268087715086483494),(1767,767614100285683726121861111835),(1771,61479310120983581885907998329176211490),(1772,8195009592078595304595242908794914),(1775,139104396075216),(1776,1085491220019667089),(1777,132506722246863),(1778,1414189110893436978),(1779,777460802746696892727100358698),(1781,1085497268072161425),(1782,127008761307175),(1783,200119438647371),(1784,132506654941329),(1785,224308694458443),(1786,15054155518791203438630),(1787,886401339703400408729478545442),(1788,10551947481162623221791),(1790,1116992773615460380),(1794,1747451634826797090),(1797,1121528812259319953),(1799,8707921672962383143112),(1800,1139547061072363626),(1804,1135026962529263709),(1807,1855615551587426329),(1808,8043708243427744768027),(1817,9297978721614216740896),(1819,1116994974383554617),(1821,8080601732130087682126),(1827,139104395993296),(1831,1117005969499996217),(1833,1080983769818849307),(1834,131953476337832),(1835,139104396075196),(1837,1080910095158149172),(1841,7018293135022669957784852675117087),(1842,13208386729564038815799),(1845,131957100331051),(1846,708177872841491411418101317646),(1847,927843788423381007),(1851,8121024568),(1852,981883686357368922),(1854,9298086840441269624910),(1855,1135039057962475613),(1857,9335137998015013822650),(1859,1504245711217672223),(1860,16174940269),(1862,9298140900131283918875),(1863,13208954238642357321766),(1864,8892384612849033019599),(1866,124806851911818),(1868,9335038906177552965786),(1869,1117024664487215311),(1870,1135035761441079339),(1871,123155906756641),(1872,1058470170803527819),(1873,428),(1874,9298167939323516395550),(1876,127007821783182),(1877,74961665912330613857640519),(1883,708177871660773688811612012558),(1888,113813212414094),(1902,132506923573455),(1903,203417369329699),(1904,9335137985368885264541),(1905,6510313504),(1906,112160789479448),(1910,76473450475230997104951503),(1911,1116994972370288697),(1914,8043708259925788049435),(1915,1139543210769096904),(1918,1116992773749678110),(1919,136355549462585),(1921,11806479223651947700256),(1922,792356586586802898517040226336),(1924,9298140911124588765262),(1925,131955220013071),(1926,131955221053455),(1929,66498484090639526938230929),(1930,1058470170803470504),(1933,896306371839117322563598729258),(1935,123705661571096),(1940,136905372786893),(1941,1085496717511106767),(1945,8634112156672665083962),(1947,432),(1949,224308425990216),(1950,1819512527466618890),(1954,1085491215791685656),(1958,1135033560404377661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc0b5c01d0a09 0x193c12c81050e86 0xbdc621896f176a 0x203443d88830442) (w 0x23ec36780d910ee 0x17c07d848304da 0x17c0da80ab0002 0x255206cc0010156)) (q (w 0x217442387df04aa 0x95417b8a36836b 0x7cc42e88471196 0x36405588fb0d9e) (w 0x149419a870a8407 0xc0ab86f90a56 0xeac00e813f0276 0x2f244ed889d01c6))) (q (q (w 0x23ec3878ad10112 0x3cdc35384f1137e 0x7cc1018235029e 0x120c29680fb0452) (w 0x23ec367805f0002 0x276a02fc0ab01b2 0x4ec45388b902ae 0x2b4407183ab027e)) (q (w 0x14b4044889d1792 0x23ec3878f370d4e 0x230c42c889b10fa 0x1b4202fc05f0156) (w 0x2c02f40d9896a 0x2bf436d874880bf 0x2ac000808d0a46 0x2fb42ac8b3681f7)))) (q (q (q (w 0x3ee055852301f6 0x1de304836500ed 0x2344f086db03c1 0x1a4433b414f95fa) (w 0x148c0a74157857e 0x2ac02f81e18002 0x39dc2ee83d68407 0x214471b88f30e26)) (q (w 0x272136c52d100a 0x80c13681610572 0x17c055852301f6 0x17c05585231d36) (w 0x16f4663405f8016 0x282450b812f06f6 0x158204ec41d0442 0x25d404489991d56))) (q (q (w 0x78a07dc433055e 0x3ec46582f713ce 0x220414c885d1156 0x62c543800100be) (w 0x2b0a101c8c30156 0x234219814f1d2a 0x1ec4f189da829f 0xdec1f481f90aea)) (q (w 0x155c4d883fd0a92 0x53c101426d869a 0x2742101c05f0002 0x1b3c09a82f50bc6) (w 0x371c2d842af91f6 0x10cc269834d891a 0x335c02b80f686bb 0x2d8409786590372))))) (q (q (q (q (w 0x232c17b8bc70bc6 0x1c3c367879d06ba 0x415787df11f6 0x21740c58a8700be) (w 0x2ac1018847113e 0x4bc0dc40579186 0x39c7718687094e 0x15c00084331586)) (q (w 0x17c0c58a87113e 0x1f2c56c885e80af 0x213402f800101f6 0x1c6207bc0ab10a2) (w 0x129c052c501014a 0x24fc5bd81b901ce 0x213424184331662 0x2144000805f01ee))) (q (q (w 0x79c4ac40f790b2 0x80e4cc8b071496 0x2ecc54c80e70149 0x2cc407d8203094e) (w 0x4243d040a58866 0x4bc09a82c116f6 0x3ec4ca889d131a 0x15c02f80ab0002)) (q (w 0x2c64592435d81ee 0xd7443d8cb506cb 0xd7607b80ab0316 0x6e438784a70a01) (w 0x29471d836991f6 0x10cc59880ab06ba 0x26f2052c05f0002 0x1f4c09a8d8f042e)))) (q (q (q (w 0x7e432642178316 0xd4454c854901ce 0x2ecc6c782210aae 0x3ec45082170406) (w 0x2cc4052889910ea 0x4055818b0866 0x2a6a052c0f700be 0x1f6c4b48cdd094e)) (q (w 0x3ee0c58089019e 0x79c2d3421790fa 0x134c5838a4b03ca 0x2cc410b835d8866) (w 0xdb605580010866 0x1c644848c5b10f9 0x2ecc54c80e70a02 0x2cc410b8203094e))) (q (q (w 0x4055836d0866 0x226c05280f700be 0x2960d8800b014a 0x29207bc5130b9d) (w 0xdb6000805f029e 0xae456180e70145 0x3b82051c0310866 0xbd431787c90be6)) (q (w 0xfb4155437185e2 0x4bc61a873b03ce 0x28c05242ab81ce 0x402f805706da) (w 0xed40768bc880af 0x7343df8aff03d2 0x4d409f813b0fbe 0x20ac42e8881113a)))))) (q (q (q (q (q (w 0x17e47d86cf1156 0x15c00084c70151 0x129c26482ba814b 0x2a600080ab00ae) (w 0xa045d2850f157d 0x2a447d875b08d6 0x17e02b805f014a 0x11ac32182c10501)) (q (w 0x1d0c32740a5898e 0xa060ca80e30153 0x15c02f80a51185 0x41434340a58002) (w 0x197c47d86cf032e 0x744ed41059d46 0x229c45c8bc702ae 0x654071813b118a))) (q (q (w 0x216405281051e16 0x197c353805f1186 0x23ec7518f370d9e 0x17e05582990a5a) (w 0x4342a082cd0561 0x11ac4b48a9d0626 0x2f7c1ae8a270c62 0x6e45588b311496)) (q (w 0x15c05584c70866 0x2960c5800100be 0x49c2a082910561 0x25644b48e9504d6) (w 0x26640dc8a4b0406 0x2942198b3114ee 0x402f80570156 0x78202bc00b0316)))) (q (q (q (w 0x15c0a780570156 0x2972000c1b10002 0x29cc480405797fe 0x2142052ca7700bf) (w 0x436427884d1cc6 0xd920a7c4f71109 0x6ac3ec4157913a 0x1d020d5c88b1132)) (q (w 0x11443de80130c8e 0x30541bf8329018e 0x214442b88331e66 0x213c402884d10ba) (w 0x3a8c32f88fb0e1e 0x3a8c32f86a283c3 0x16246a58d448407 0x23cc1f682210b62))) (q (q (w 0x15bc04287288523 0x2e1c6248d3b0f7a 0x3746b78875029e 0x80c14889a1110a) (w 0x28b4290819f0c2e 0x28b40f080011b66 0x4290819f1b66 0xbd404a40858c2e)) (q (w 0x53e2908bf8812b 0xe8419041e18002 0x214441980c7000a 0x14ba101c84d10ba) (w 0x276c56884f503fe 0x1f643ef87d50442 0x4d409f83ab01c6 0x62c44e80891356))))) (q (q (q (q (w 0x23ec3ad870f0002 0x55a148cf370d4e 0x55e0c5887b196a 0x55c44e82911971) (w 0x2ffc0f0820302af 0x193a148c001010a 0x191c45588bd050e 0x3a1c002801f018e)) (q (w 0x4ec251837b0742 0x2f2444e812f027e 0x26fc76f8ea30dde 0x282c2fe42bb89e2) (w 0x21ec43c82210a2a 0x107427889bf0576 0x7fc14042bb9562 0x225c6c7828713b6))) (q (q (w 0x107415d8899112a 0x62c14884d31562 0x3cdc3538ea30cbe 0x2145ff81e10406) (w 0xb543f542918002 0x18ac17885890bfa 0x96412785d70c5e 0x2ac420e85c50b7e)) (q (w 0x2104670815709a6 0xa4441f883d1002 0x78427889bf0406 0x216000808517fe) (w 0x21740abc9f71731 0x14842db819e8407 0x1f5403242918002 0xabc58c81db0fa2)))) (q (q (q (w 0x4345b387271872 0x23ec3678299016e 0x3cdc3308ea30e0e 0x13043658628821b) (w 0x213442e8e37024a 0xa644278853100a 0x4340b688fb0d9e 0x1c1c0a1810a821b)) (q (w 0x864439410b9d46 0x222c0448a28824b 0x24ec14c810b1112 0x197c14c810d024a) (w 0x62c6d98a2d1d46 0x38dc050410b8002 0xa6442e8851021b 0xe0c07985f4824b))) (q (q (w 0x145420182f30402 0x1f546fe84c11242 0x6d43eb87d90f8a 0x1ad447d86cf0532) (w 0x95479b866109e2 0x145445a41b5855e 0xbc44c684c113ba 0x17142e185d70c5e)) (q (w 0x23ec3678ab1083a 0x1f3a100c4f1137e 0xabc10084d3036a 0x42c5ff812504aa) (w 0x2141488db3145a 0x250a042c6170002 0x3082085c4af05ea 0x2140008521177e))))))) (q (q (q (q (q (q (w 0x31c3c58788824b 0x38dc03441b590ba 0x21744288085036a 0x307c38042018002) (w 0x1ca2148c37b0433 0x5c640856f0f7a 0xf9a15dcad31892 0x28b415d837b078e)) (q (w 0x14546d983a900f6 0x22d445e81431892 0x271a166c0011122 0x141a78ef70746) (w 0x244488878e85ab 0x3a8c32f82d500f6 0x185c00082cd018e 0xc861008125010a))) (q (q (w 0x15bc58183b30575 0xdec65883e6869f 0x1c1c03d8a2d069e 0x22647518c491b66) (w 0xf9a1a7c9a1110a 0x28b415d837b066e 0xc2c03d8db30752 0x20e46b2884119c2)) (q (w 0x62c1a782cd0642 0x49404286170002 0x95458042bb8402 0xb32185cf370cc2) (w 0x4940428617029a 0x22620a6c2010576 0xaec0a680dd1b12 0x32020a6c201024a)))) (q (q (q (w 0x145414888bd13ce 0x2ffc00088b5117a 0x31c3c587968577 0x387c33342cd9082) (w 0x65c0b080c70026 0x27cc74c83e900f6 0x4bc09f813b0676 0x251c751865f11f6)) (q (w 0xcde1ac80c68643 0x255408b82590ccd 0x1f242698ac6869f 0x15bc1128589069e) (w 0x1ec19b8ce11902 0xc843438195002e 0x3a8c32f88fb0d9e 0xb344a38f370cc2))) (q (q (w 0x282112cbff0522 0x28b411282918572 0x53415d80011b66 0x89604281250402) (w 0x86610c837b1639 0x4bc09a85350fa5 0x268410c88988577 0x8040a68bff044a)) (q (w 0x2160008085024a 0x214065412590b2 0x80641280c6829b 0x50c3a188870c9d) (w 0x86412281948433 0x100c17981d9003a 0x95415c84c11242 0x1b3c46182011086))))) (q (q (q (q (w 0x1ad4751865f11f6 0x53444d800109e2 0x199a00ec125010a 0xa0409f813b15fe) (w 0x2f24786889d029b 0x62c14c80c70026 0x3a8c32f88fb0d9e 0x208c43e8f370d4e)) (q (w 0x8060008207114e 0x49609280851186 0x492112c52112f5 0x400e852112f6) (w 0x2d72092c0851136 0xeb424e841d050e 0x134c640857106f6 0x22e41d78e6b0a2a))) (q (q (w 0x28b430b88231162 0x40c588591b66 0x7600e8085024a 0x217c042c75f109d) (w 0x22443af88ca824b 0xb36345861e850f 0x176414982f71886 0x1b3c0c288111126)) (q (w 0xc8647d87670e1e 0xc84784819b1105 0x23ec3b38125050e 0x21446fc88748337) (w 0xa1e751865f110a 0x1ac20cdc01d0336 0x4bc05d84a104b6 0x141c24a8bc9113a)))) (q (q (q (w 0xa6406380050226 0xb1c41943218a42 0x20a462186af0642 0x201442e885f109a) (w 0x23ec38786cf10a6 0x400e84f1137e 0xa0c66d88d88643 0xa5416185df049e)) (q (w 0x22045e3889d025e 0x1b3c455882b1196 0xa6447d87670e1e 0x2274044814c8507) (w 0x197c456882f020a 0x4c14c86a71d46 0x23ec3678f37018e 0x188406c861e820b))) (q (q (w 0x4142ec829305ee 0x1d9c387856b15a2 0xc8c31040d991f6 0x220c0c682f71886) (w 0x15ac14180d9101a 0x36647d87670d9e 0x25bc5e481870c9d 0x211c5e38255056a)) (q (w 0x1b3c455882b1196 0x9544af410591f6 0x1a2a0a6c8b71092 0xbdc621861f1002) (w 0x5342ec8f030526 0xc8406c8229020a 0x23ec3b3870f0d9e 0x2e0400e84f10d6a)))))) (q (q (q (q (q (w 0x4290856b0336 0x2054192889e81b3 0x1d9c06c810590a2 0x15ac00e88fb0d9e) (w 0x224440e886a81b3 0x232c17b897b1196 0x894427414d90ba 0x5420c3c85f0ebe)) (q (w 0x130466582f30092 0x2b4c03d83371092 0x3a34456882f1cda 0x23ec367818b1126) (w 0x3cdc3308ea30cbe 0x12e4408868a831b 0x310c771861f09de 0x1b3c0c685d905ee))) (q (q (w 0x61c4bd88fb0ece 0x42b58521029a 0x23ec3678767020a 0x36606c856b003a) (w 0x802082cbd11119 0x230c29080c707a6 0x442c88c5020a 0x18a0a6c01d01b2)) (q (w 0x2164462814d05ee 0x36444d80d9003a 0x23c42c583f281b3 0x1b6437088290236) (w 0x46e35586ad0d5e 0x46c12d82990469 0x310c2a785c1018a 0x1b5c38a875b137e)))) (q (q (q (w 0x3a8c52288fb09e2 0x21547998f370bb2 0x214c42e885710be 0x1d0c3a0858e8237) (w 0x1014576414d913a 0xeb41bd814d1106 0x3a746888c810f3e 0x145441780c70026)) (q (w 0x36cc51688b7117e 0xc2c37e8424829b 0xbcc07984410cae 0x130431485c50b82) (w 0x53442482550572 0x145427886d7137e 0x22b441788bf1e6e 0x36408d88b71196))) (q (q (w 0x19da0a6c001003a 0x4ec12781878d86 0x22ac5928a37027e 0x22d40c6c8bd1056) (w 0x36408d814d05ee 0xb320cdc001003a 0x26343b384b9057e 0x207c17b88fb1dc6)) (q (w 0x4ec0ee85f48403 0x8045928a37027e 0x1d9c15f861f0a52 0x31c00988fb131a) (w 0x153c0af420185ee 0xafc41f883d1002 0x1d6c25c84b50572 0xbdc47d8ee3131a))))) (q (q (q (q (w 0x66c2ec82010bb2 0x7406c811b029a 0x153c72d411b8002 0x3b8c25c84b51162) (w 0x231446185d91886 0x46c47d86cf0eb6 0x57a08dc01d0002 0x310c2a78b87087e)) (q (w 0x1b3c3ad8a2d0ed2 0x23ec6d982f7148a 0x227c44b88a10bb2 0x22644288815112a) (w 0x7406c811b1342 0x37bc640401d8002 0x1d5c2f582d10ae2 0x26fc17986570e8e))) (q (q (w 0x22ac0c680d989e2 0x22d445e85151056 0x28b442e88cb037a 0x46e000801d1b66) (w 0x5c0a6c04b0769 0xb4434381951902 0x1d5c2f5825905a6 0x197c179865703d2)) (q (w 0x57e27889bf1d46 0x1eda08dc11b1185 0x1e7a0cdc7d7039a 0x2520d9c9950366) (w 0x7343f08eb70486 0x6cc4c682c10f82 0x217c0c58ea30cbe 0x8961c58a4e8403)))) (q (q (q (w 0x7408d81e10401 0x39bc02b8aa883c3 0x9042fe40578316 0x2a3c2a6858909ae) (w 0x30fc02b42019bc6 0x3a8c32f87890402 0x78400e885510ae 0x37cc64040578002)) (q (w 0x145411086571a22 0x1f5c3e287d50403 0x1e4c10042838fb2 0x2c843cb87950f06) (w 0xbd4179828309ba 0x36cc51681e1003a 0x252100c0570002 0x197c1418095870a))) (q (q (w 0xa0e4c682bf1d46 0xa0c26e8b211e89 0x15c100898d0582 0x740008db3145a) (w 0x5da02bc1e10236 0x1f8409a895504b2 0xafc16087c1039a 0x3cdc33081b3131a)) (q (w 0x46c00e805710be 0x5de16087ba80af 0x137432141e188ea 0x7860f085f70403) (w 0x256751865f0129 0x5de4c6846b02ed 0x7402b811b03c2 0x8e6160823883c3)))))))) (q (q (q (q (q (q (q (w 0x9663cc81cf0b49 0x7840bb82f10bee 0x231402b811b003a 0x2c843ce405780ae) (w 0x1f7c5e888910992 0x15a08dc85d012a 0x12fc345417782fe 0x26543e587690c3e)) (q (w 0x185c4028177039a 0x46c62185d90ece 0x23ec367801d0ad6 0x1534467417780ae) (w 0xecc0cd85ad0d16 0x187c04a82c10b12 0x5dc17b8bc70ed2 0x196c08d85d91886))) (q (q (w 0x23ec27886cf0ece 0x15ac00e80570002 0x217417b818c8237 0x46c02b8001116a) (w 0xae456f825a82ef 0x314302880510a6 0x1b3c4df8c430b82 0x3ccc47d84f1148a)) (q (w 0x8e44c6417f8bb2 0x46c0bb817f05ee 0x7602b8001003a 0x263415f88230d15) (w 0x1d9c30f87690766 0x230c2ec82f711f6 0x153c21f8e5a8237 0x46c4588515148a)))) (q (q (q (w 0x1d9c15f861f0766 0x23ec4c687690eb6 0x230c42c82f70bb2 0x7602b8001003a) (w 0x2acc05e824f0fd5 0xe7c5c640578d0e 0x46e63c8e57151e 0x21920bbcd8b0ac5)) (q (w 0x31c009818d8966 0x2014429884d023e 0x213c09e814110ba 0x43208fc4fb0002) (w 0x442e811f036a 0x190a086ce8d1ca6 0x137442e81cd1dde 0x2dc08688511ca6))) (q (q (w 0x46c3c7410d9d1a 0x2e646b280c7000a 0x46e47d86cf0b22 0x22414082f30b19) (w 0xa6406380130442 0xa446b2411f8d4e 0x197c79b8887023e 0x50c08d888b1d46)) (q (w 0xb54048878e823f 0x862048c891018e 0x130420182f301ea 0x1b3c0a188110572) (w 0x24477a419b91f6 0x35940c5811b023e 0x22340a188910336 0x1e3a048c1431d1a))))) (q (q (q (q (w 0x50c04880dd187e 0x7400080b7021a 0x140425381b88123 0x46e5cc8568821b) (w 0x1f7208fc01d06d1 0x7408f88510866 0x27cc1f4411f90be 0x1c3c097810c8337)) (q (w 0x46c018410d91f6 0x1f743aa87d28237 0x4bc00e810d0866 0x13240dc41b5826a) (w 0x6d43f0810d1142 0x244097811f026a 0x44c0634091803a 0x171c741410d96f6))) (q (q (w 0x6d62c88a0f0c62 0x1ef424881a90925 0x1e2420283e706f6 0x20140c58e6f00fa) (w 0x65400b807b0e0e 0x21643438ea30cbe 0x6a6048801d109e 0x30820f0c89d1101)) (q (w 0x27cc77642398732 0x8e4140c51f13da 0x232c46181e10507 0x786048801d0002) (w 0x2c145c68005124d 0x16c419f8a85076e 0x283c3188b9d0be6 0x160918591036a)))) (q (q (q (w 0x1f417980bd030d 0x20340ca8b25198e 0x197c43c887b10ee 0x147518687113a) (w 0x1edc6ab8794800b 0xa0c0024187912e 0x16000801d0362 0x6d604881a90346)) (q (w 0x210c44d81810f31 0x65403d83368303 0x7840da8ea30cbe 0x3042141c0910002) (w 0x3e444d87171826 0x1e6207cc07b06b2 0x119c19f83af1646 0x3e428f89ed1136))) (q (q (w 0x197c0ca828301ce 0x40c58ea30d0e 0x2440d48005003a 0x1411640f9836a) (w 0x24407c81b50352 0x228419b88ba800b 0x224c624807b09b6 0x2440d481e1118a)) (q (w 0x3e60028001003a 0x1944508ba51189 0x20bc45688830246 0xf419f40659126) (w 0x241405780b100e6 0x1e7c23281cb00ca 0xabc07787e10f82 0x1a1c03d80f91092)))))) (q (q (q (q (q (w 0x7400288931892 0x33fa002c1a90122 0x39ba01ec5f31876 0x8fc40340658316) (w 0x2be0468433019a 0x197c0ca807b00ca 0x244000811f1d46 0xd32032c01d000a)) (q (w 0x39c2198a9912ea 0x7942d340f98d0e 0x2f6c0468433047e 0x173401e81e4823f) (w 0x147c08f403d8baa 0x3e607c83090353 0x68c11f81e7023d 0x2a640668a1700c2))) (q (q (w 0x1a1c073843316f6 0x3a8c32f819500f6 0x2cb415840f981f2 0x331c41882490066) (w 0xfa428f88bf17b6 0x1e7c04684050996 0x65403d80891106 0x8fc06688308067)) (q (w 0x3c2c046843316f6 0x39c0ca807b0066 0x3e475186870cbe 0x24400e800100ca) (w 0x46c42c4033800a 0x19600e800110ba 0x24040b4838f0a3d 0x134c23284331302)))) (q (q (q (w 0xabc07787df0f7e 0x5a207cc0e7108e 0x25a41c7857709be 0x147c4ba8a1705e2) (w 0x2dec54c80cd0982 0x3e421980311302 0x74002818b00ca 0x1ec07388fb0d9e)) (q (w 0x1a1c751865f032a 0x19604880010066 0x2a6428f810112ad 0x1f843e084331302) (w 0x217c42482af01de 0xcc34380e700ca 0x14048801d0002 0xce20b8dde800b))) (q (q (w 0x1965d2850f09f1 0x19444f808902f9 0xf3409188910c2e 0x7442e80051186) (w 0x18e43888a7e80cb 0xbdc76e8891113e 0x19444088c310ba 0x12ca032c005003a)) (q (w 0x24606388290026 0x2164066cb210f11 0x4f4387809101ba 0x201442788fb0282) (w 0xf3409180b710a6 0x1ec423580dc81f3 0x263438782c10122 0x4ec408888711f6))))) (q (q (q (q (w 0x3e417b8143027e 0xcdc76e80dc8123 0x40611283e681f3 0x1d7c06e8edd1ca5) (w 0x62c0488ef5109e 0x31c00986668237 0x3b7403d80dd032e 0xb04729829901f2)) (q (w 0x2044751898d0cbe 0xbdc0a1813f0276 0x62c0488ef50236 0x14032889d0123) (w 0x40207cc001003a 0x21440ca8c1300f6 0x1a1c3af865f01ce 0x244427884d1d46))) (q (q (w 0x9ec443891e8203 0x2acc4c68bd1017a 0xbdc04882990d0e 0x1400080f90202) (w 0x372048c01d00ca 0x1eaa07cc84f0ebe 0x2e940e6850f1c3e 0x3c0c07c8d3f1ca6)) (q (w 0x23ec36780b71aca 0x244032889d01f3 0x4b44284101800a 0xe2c1f383ed1826) (w 0x3bc3d58465067e 0x29b41a5884f1066 0x124333411b81ce 0x2ed41608801017a)))) (q (q (q (w 0xbdc5e38f031566 0x5c08082290236 0x3e4343819500f6 0x23ec75186cf0cbe) (w 0x7400286170122 0x334729404980ca 0x2dc3af80dd1a7e 0x12c40d24065909e)) (q (w 0xdfc68187bd0926 0x65400b870700fe 0x1fe3438ea30cbe 0x2164048c7650ff5) (w 0x1d7c42884671826 0x39c03d807f109a 0x197c0328687032a 0x201442788571d46))) (q (q (w 0x12400286170002 0x4c2fa4065803a 0x1ec423580dd018e 0x221c4c682bf0582) (w 0x4fc09d88911022 0x652009c2f70286 0x9ec010c25d0042 0x2acc32f81dd017a)) (q (w 0x4c751898d0d0e 0x14000806505ee 0x242009c01d0532 0x3c12048c40106d6) (w 0xbdc5928d650286 0x23ec36781f300ca 0x4c02480050c2e 0x3bbc26481188027))))))) (q (q (q (q (q (q (w 0x2dec086810910a2 0x185c097885d0372 0x400e8013000a 0x2dec0578e6e8093) (w 0x310c0db406580f6 0x192057c8fb0d9e 0x124343819501ce 0x4c00e8ea30cbe)) (q (w 0x8c2024c0010316 0x1f7c3a484cd0736 0x1914160898c80cb 0x4240898065021a) (w 0x267c5bd86590372 0x187a032c12f0866 0x192066c52b0a52 0x7430b8001026a))) (q (q (w 0x1402482f70026 0xb6413d82bc80cb 0x19fc46a86c10e1e 0x22ac17b81930b56) (w 0x5c448040f99056 0x117c0b38bb30682 0x39c5bd896b1532 0x62c14c83cd01f2)) (q (w 0x175c5c540f98866 0x1d2c47e8127094e 0x47c11f851f0e92 0xbdc07c8881011a) (w 0x6b42d340f98866 0x40636082d90492 0x29dc044805f1101 0x227c080867f032a)))) (q (q (q (w 0x247a02fc2f701f2 0x1d9c15f80bd019a 0x23ec4c686871566 0x19417b829900be) (w 0x1400e80010092 0x3043b640498026 0x13b40b686290a0a 0x39c41988050c2e)) (q (w 0x1d2c3668a77109a 0x2dec0dc8a610a3e 0x1400084331302 0x38dc00e80130906) (w 0x17e343812f0092 0x2b9c48084d10f95 0x11ac4ab8851071e 0x147c02f80ef0f56))) (q (q (w 0x1400e80011302 0x12471b88330026 0x41c07f874880bf 0x37f40978b8f16f6) (w 0xabc78185e30a3e 0xbdc4c680311302 0x263463188fb0d9e 0x4c024805f05ee)) (q (w 0x6000801d000a 0x283a002c34b17e1 0x141f440138be6 0x2c000400587ce) (w 0x762c98bc28003 0xdbc20d8f29067d 0x2f02024c0011576 0x16444978c470bf2))))) (q (q (q (q (w 0xd601a800080bf 0x2032ca950001 0xd602480351576 0x32a024cbcb05b1) (w 0x6144414035806a 0x3e623887c08197 0x191c080c3451d0d 0x305419484510e82)) (q (w 0x1c3c32f86ef145a 0x3a8c1bf8db30f7a 0x2134799885711f6 0x15a084c80510aa) (w 0x36cc28a8a2d01b2 0x21dc406887b021b 0x2274000860710f2 0x185c0cf81090286))) (q (q (w 0x32c5a641098a42 0xbdc25688188197 0x4245a681430196 0x4261968b4c8197) (w 0x4240a1832d1175 0x32e00080350196 0x344412783ab16b9 0x3cdc33080891bca)) (q (w 0x67c445851501b2 0x204442786071126 0x22242908873110e 0x204414a8c6881b3) (w 0x1c3c4398109910e 0x23ec367884f178e 0x46d98a2d01b2 0x16c206cc0cb006a)))) (q (q (q (w 0x4ec361401d803a 0x2f043c74113827e 0x46e2318119803a 0x276c0ff86851051) (w 0x1b3c46a869f032a 0x163438c8109178e 0x222414c80890442 0xbdc43988871022)) (q (w 0x222c427832d1126 0x401a80d90236 0x61442c40358196 0xd4446803510fa) (w 0xe601c8bc2806b 0xa1a065cbc10039 0x290201ac1b1006a 0xb142f684c30592))) (q (q (w 0x426032885881b3 0x46e5e382b30c05 0x2f0c30885971a19 0xe3c03a83ca823f) (w 0x11b45e189750b2e 0x49e5e683ed0f32 0x4bc2368a91067d 0x9a42148909032a)) (q (w 0xd4044812701b6 0x401a811f0002 0x1b40e98c9a823f 0x25d45b6871704c6) (w 0x11c41f68799019e 0x156c4ba8acd0a46 0x1e62036c0010316 0x74c02c80530082)))))) (q (q (q (q (q (w 0x1c5c1c882630946 0x2b3457b8b6d0316 0xd421a800112ea 0x11c42ad806d01b6) (w 0x47c29180350112 0x8a020c00100ca 0x168c318831103a6 0x1e6472a8acd00ea)) (q (w 0x2bec06d402387da 0x2f3423689750046 0x47c2918af70082 0xd40c584710112) (w 0x19ea011c0650002 0x82a020c4a71766 0x122029ccb71cfe 0x65433f86c10c26))) (q (q (w 0x98c1728cf9025e 0x15ac0c5804100a6 0x14b44c382f70ab6 0x128a020c53f0112) (w 0xe6c4fe8049967a 0x33c0208b6d0086 0x122c67440418002 0x33c38b808900a6)) (q (w 0x4239856b0316 0x8c03281090082 0x2db40704041806a 0x166074829680a7) (w 0x16462d88d506b5 0x231402987bb008a 0x11c42918823114e 0xd400080230082)))) (q (q (q (w 0x19443e80650212 0x2f7c6e480da8047 0x1062198bc30112 0x4219848b042d) (w 0x11452580e0808b 0xab42198b310082 0xd408480230002 0x6e45988e3a8083)) (q (w 0x24c42538e7d0866 0x10443e80d91106 0xd400081090046 0x1065c08bc28047) (w 0x3a0c72b40458a42 0x166378819480a7 0x22740978b9118c1 0x42368463067e))) (q (q (w 0x3b4433406d806a 0x2f2407188a70f76 0x1a9c2388089113a 0x447d8f370d9e) (w 0x2f0a036c06d10b2 0x93c089407598f2 0x21ec51b80cf93b6 0x1d4441804505ee)) (q (w 0x3a8c32f884d032a 0x21e43c68f370d4e 0x2d0a022c00110ee 0x25d45dc8515013a) (w 0x14c2368bc310f6 0x93c0544075909a 0xbdc121896f176a 0x11404180751106))))) (q (q (q (q (w 0x213443b88790a42 0x28b427889bf101a 0x21f401a80011b66 0x315a022c02300da) (w 0x129c4808ab10776 0x65446a870f0a02 0x147c59c89ad025e 0x36c42c83ed003a)) (q (w 0x72036c0890866 0xbdc74e407587da 0x175412482d905ba 0x10cc54f80750a3e) (w 0x24041bd8e86813b 0x2f0c22f84d10682 0x27407d815919f2 0x19fc34186c10dda))) (q (q (w 0x36c4d6812f032a 0x1b603680890866 0x204ecc1d1765 0xd4022802300da) (w 0x88400e887a80db 0x213433f86c105b6 0x9c03980ac8153 0x25ac22f816902ce)) (q (w 0x64c0ca80e700f6 0x4bc3c68bc10152 0x2a7c44182f7135a 0x10cc231884d0316) (w 0x114036800110fa 0x226a011c0350046 0xaea013c02300ca 0x14c44e88991342)))) (q (q (q (w 0x13c44df852110a2 0x363c0678de4808b 0xcfc5c0889900ae 0x228423682f708c6) (w 0x225440a818b008a 0x1a9c428852110ea 0x226c44b8f370cc2 0x9c6d98a2d006a)) (q (w 0x2262013c0010046 0x1b0416d8221003a 0x6543c8867f1782 0x363c23189ad025e) (w 0x2a7c45082f70316 0x21440008035004e 0x76011889b0046 0x6c2011c96f116d))) (q (q (w 0x1ba45e14027803a 0x2314047850a808b 0x3a1c4ba8ba880af 0x9da032c34106a2) (w 0x118c606406d83ce 0x14042f88ea880e7 0xaac0dc84a70896 0x10cc56180e7011a)) (q (w 0x3fc083806c8153 0x25f421b826e80db 0x1d7c44640cf984e 0x1704220842481b3) (w 0x1d7c45b40db8b8a 0x358c15440ed9112 0xbe451b40fb9792 0x9f401040ff849e))))))))) (q (q (q (q (q (q (q (q (w 0x2c94343865f017a 0x2f0a010cea3198e 0x3c2477141098732 0x3cc37283468227) (w 0x9340e2411f81ea 0x1414154808304ae 0x97a093c4f10d6a 0x20c15482a704f6)) (q (w 0x3cf209ac04703fa 0x644352804d076a 0x65a09dc0f301ea 0x242435d8193026a) (w 0xe241df8900826b 0xdbc51c413d990a 0x32042c4837b142e 0x10cc289851f1a22))) (q (q (w 0x36cc51682211302 0x1ce2368072827f 0x1e7c3bf82fb0f1d 0x59e0918ba482b3) (w 0x53c0b8c0010ff1 0x16441978918829f 0x1b3c5cc847b0026 0x1ff40b8814f11f6)) (q (w 0x2c4c640138002 0x3bf400987ff05ee 0x4e00082990fd2 0x53e3cc802902e5) (w 0x230c00580130572 0x40c55c803282fb 0x55c0be40338b22 0x14dc2a68cd08207)))) (q (q (q (w 0x22d46c184f10cb6 0x14c28982990206 0x27e2081c00b02fa 0x28c41a0871f0a32) (w 0x196c17983e90cae 0x263420280930d76 0x7f43cf8f3709e2 0x217c41788ad116e)) (q (w 0x244ca41858572 0x29c3c4898d1776 0x40c009856b030a 0x1e22004c2b902fa) (w 0xb1c414417d8052 0x217c42688fb0e1e 0x1e7a0c2c80510a6 0x265417b81938052))) (q (q (w 0x4c0c2898d0347 0x2600482b90206 0x2442880a71141 0x2600581030572) (w 0x220429c8dcb07b5 0x39c4b08145003e 0xb5c09780bb0486 0x9545ee896f0552)) (q (w 0x1a243978dcd0a32 0x319c15a8e050d1e 0x22ac4158299131a 0x1aec47d86cf05ee) (w 0x3a8c3778f370cc2 0x2d8400584f10cb6 0xbdc6c188fb0d9e 0x217444f88cb116a))))) (q (q (q (q (w 0xa6400981030012 0x55c3fc40098ad6 0xa6400087e901ca 0xae410040138016) (w 0x29c15c8172814f 0x2447d86cf1732 0x40e6b98788814f 0x40c5e38d730f3d)) (q (w 0x23ec36788630572 0x29c00980090532 0x104c3ca40138016 0x4c46140a79396) (w 0x26e42a68bd6830b 0x14c28985210a6e 0x69645a856b1c22 0x2f1c6338acb10b5))) (q (q (w 0x232c00581ad85ee 0x13c4367865b034a 0x217414c8d8311f6 0x61400980010ffa) (w 0x2b245e140098012 0x240c2c5210027 0x26342808a48834b 0xe42538ab705e2)) (q (w 0xa640d288fb0e1e 0x11401a41b58012 0x6d43fc80090a42 0xe454f8122806b) (w 0x240da8035008b 0xa6418e40358016 0x1404b8716836b 0x129c06b83fb0b96)))) (q (q (q (w 0xd40d2803908c6 0x1600488fb0e1e 0xd629585250b81 0x216417482511461) (w 0x11479b86bb0532 0x11a40058009000a 0xadc07c40058012 0xf4c59e80d2812f)) (q (w 0x4bc0a240d3872a 0x2164002805681af 0x36446240058012 0x3e60e48a3e81b3) (w 0x28c2002c00b0009 0x1aec45b81fd012e 0x2b640a440979e6e 0x4240024145910a))) (q (q (w 0x1c5453f41098012 0x2f0c00441498d8e 0x69600285211702 0x1f0415b813116e5) (w 0x4c647d86cf0ffe 0x74e450808f194d 0x2ec33a875f0289 0x9045ee81e90552)) (q (w 0xbdc15a81db043e 0x25c01a8bc712de 0x23ec367812504aa 0x13c44df8f370d76) (w 0x74c42840978316 0x240da81a5012e 0x2c002852100a6 0x2f0c0d08a6080a7)))))) (q (q (q (q (q (w 0x144c4fc834108be 0x13c432d89810866 0x2cd204bc299063a 0x25c42a88b7011e) (w 0x217c03a812c812f 0x29545e14125909e 0x1ac0c987e0825b 0x224c096851313f2)) (q (w 0x3a8c3838883116e 0x1ae02284f10cb6 0x494035875f0231 0x11404b8463063a) (w 0x42402980050532 0xa43c840058012 0x214445087510fa6 0x11404b8005110a))) (q (q (w 0x24029831d0212 0x24234800b0532 0x260ae8d2c800b 0x1fe2029c30f092d) (w 0x14055806b829e 0x32f204bc8c30572 0x5cc36788630a12 0x1fe414c82b911f6)) (q (w 0x230c04b80050156 0x1aec330837c812f 0x2c04b410985ee 0xa641018234812f) (w 0x26540c987fe8233 0x1b3c5cc84c11e06 0x14055811911f6 0x1f1c15a8dd6824b)))) (q (q (q (w 0x15ac30b811d0fbe 0xd447d86cf0a5a 0x20ac12a84f1137e 0xa441a840c806b) (w 0x25bc3ce8b61043a 0xd4465818905ee 0x198409287fd113e 0x95447d8f370d9e)) (q (w 0x1405582990232 0x40c3f44035812e 0xd404b80050156 0x130478181b28233) (w 0x6f4465411d9732 0x1b3c08e87fd035a 0xa6401a811911f6 0x2c04b80050156))) (q (q (w 0x1540df8a7c806b 0x2cfc04bc51d005e 0xd414c80050156 0x1ca055cbc3006b) (w 0x4ac5c6411980f6 0x165c267838f0c62 0x1e6208ec1b50156 0xee42bf41258052)) (q (w 0x101c68d857d1626 0x47608e80350026 0x2f0c2cb8da10c55 0x2d6c189412b8bf6) (w 0x17042eb862b0c5a 0xce42cb885904aa 0x13c44df812b1786 0x26da095c513006a))))) (q (q (q (q (w 0x175c315862d181e 0x216419c82550b82 0x4ac4df85991786 0x474289803509e2) (w 0x23cc3c8411d9136 0x1554497805f07da 0x2c0028035023a 0x12202fc03508d2)) (q (w 0x2ac5c0838f0b36 0x1074252404980be 0x95461c85c5025e 0x8742bd84f1137e) (w 0x1242c188590a26 0x171208ec0ab071e 0x107427889bf0cd6 0x144c14c811d17be))) (q (q (w 0x2ac79480ab0092 0x226a024c005006a 0x124005805f01b2 0x2ac5a780348157) (w 0xac3e040d9800a 0x224c23888ad105e 0xd442f88a11106 0xae06c804900be)) (q (w 0x3663f88bd11109 0x46a08ec08510a1 0xac08e88fb0d9e 0x12402f8035000a) (w 0xd4234800b0156 0xac14c8a1a8057 0x15ac1328027000a 0xac04b80050056)))) (q (q (q (w 0xd42348299000a 0x13ac45840058016 0x724204820c8057 0x1b3c2608178806b) (w 0x1479b866111f6 0xc7c518404984aa 0x17e12a8a3703fa 0x8e12a82210046)) (q (w 0x28dc17a81250fb5 0x1f6a04bc2551172 0x28dc17882f504b2 0x6d400280971172) (w 0x19f204bc85904aa 0x95404b88b90442 0x338a04bc00510b2 0xa644be80cf0516))) (q (q (w 0x189a055c097000a 0x46e5e1833d19ea 0x1aa092c4430d89 0x2c00082991dfe) (w 0x4ae14c81b080d7 0x25c14c811b0639 0x1403580ab0a3e 0x6742538c068237)) (q (w 0x1624446837b12fe 0x21f46888d3b1902 0x28b445c889b1cd6 0x4ac08d87f91b66) (w 0x2ac289809710b2 0x4c2055c00500d6 0x15c42c411b88e2 0x2c03580ab00af))))))) (q (q (q (q (q (q (w 0x2ae0b8846900d7 0xbd43cc8c3f0fb5 0x1ac42c829900c6 0x254c0a387988257) (w 0x25c05589d308f2 0x1ae002812b00d6 0x2c03580570255 0x1ae05087fc80af)) (q (w 0x215418181fd12e1 0x30da04bc80510a6 0xa6404b8a310052 0xae44c681b50c2e) (w 0x99c0b68f370d76 0xae402b898d05e2 0x3b8a04bc0050a46 0x1a438140ab896e))) (q (q (w 0x23ec36782b9012e 0x2604140409780ae 0x1428f80570532 0x1224318412b812e) (w 0x48c3cb878d0f1e 0x1414c80291302 0x1428f812b036a 0x5f41788db3145a)) (q (w 0xae44c681b5012e 0xd9c63f8d108257 0x155c6f885b30f2e 0x4ac4138ee10b12) (w 0x6d40028cdf02fa 0x26341788db3145a 0x25e04b82b900ae 0x1c0a095c11113b5)))) (q (q (q (w 0x23ec36780970142 0xa642b440978572 0x51e014879c8263 0x1f7c660813f1121) (w 0xa6445a805f028e 0x279c45e885d036a 0x1404b8f370d76 0x51c0da413f80ae)) (q (w 0x37c40a54147812e 0x52e4c6879d05e2 0x193c129829b0255 0xad479b86a7146e) (w 0x4bc63c8a328257 0x319c59288911be2 0x1f7c17a8cc10092 0x23ec367813f028e))) (q (q (w 0x25c42e88bd13ce 0x25e02b80050532 0x28dc688824901ed 0x18bc31582f10b12) (w 0x25e005809681ef 0x25c0da80350f11 0x80401a877e827f 0xae40da813f0f8e)) (q (w 0xd604b88fb0d9e 0x724058837712a5 0x1e7403d8de10826 0x21740da8d8313b6) (w 0x25c45e8f370d4e 0x2c602b8299000a 0x70c5d0844f0305 0xbd409787df09ba))))) (q (q (q (q (w 0x6d40248d8905e2 0x22f442e8057012e 0x279209fc005006a 0x27920a3c14b039a) (w 0xbd43e38c671aae 0x2c409f81470fbe 0xd442e88fb0d9e 0x2c02b8299012e)) (q (w 0x25e1268302806b 0x3b8c1f684a71a01 0x4fe42880b191e6 0x25f4067828b156d) (w 0x51e5c48552819f 0x1aec4c680970545 0x311467740979e6e 0x53e54f832c8297))) (q (q (w 0xd601a8cfb00ad 0x3cdc35d805f00b9 0xbfc6fb405f856e 0x196c47d86cf064e) (w 0xad46fb416d89e2 0x215442f81fd02da 0x196c40288531e66 0x5b6002803509e2)) (q (w 0x17e457805f0211 0x5b2084c1c302dd 0x1401a885f02fe 0x22fc02f81f282db) (w 0x1b3c14c816d0046 0xd479b86bb11f6 0x212011c00b000a 0x8c28f82991302)))) (q (q (q (w 0x214401a885f000a 0x216014899480bf 0x5b642e84c10f12 0xa8c15382ff1789) (w 0x1aec47d86cf064e 0xd04747416f9e6e 0x38da0b9c9f30336 0xadc3d5805f08fa)) (q (w 0x215442f81fd02de 0x8c14c880510a6 0x4072405f806a 0x46a072c0350532) (w 0x46e02f80e5006a 0x8e00280230261 0x71c3ef82fb1121 0xa640f987bf039a))) (q (q (w 0x4c601a8057000a 0x276c2f180830431 0x7f43f7888b1022 0x8c06c842f0ebe) (w 0xad417b8f370d4e 0x23ec367811b178e 0x39206cc05f000a 0x36606c805f08d2)) (q (w 0x21626080850f3d 0x23ec36780d91196 0xa4651411b806a 0x46c17b8f0318ce) (w 0x23ec36782990046 0x1401a8f370cc2 0x1f8208dc0d900be 0x8c4498cc10052)))))) (q (q (q (q (q (w 0x1401a8e9d0f3e 0x1eca0bcc0d900be 0x11c0a284710ebe 0xa6c32789db0ce2) (w 0x2c9451b81dd04a6 0x33479b86a700ba 0xad4047876705ee 0x11e47d86cf178e)) (q (w 0x17644c875f1115 0x46c0bc8023008d 0x3640c5805f000a 0x193c0888882808f) (w 0x1ec17982530122 0x7f435284c11242 0x20bc45688b71196 0x23c098411b8442))) (q (q (w 0xa640f9811b1e06 0x23ec3b386cf00ae 0x1c1c79b86610d76 0x17c00280351d46) (w 0x1f8208dc04701b2 0x8c08488931982 0x1401a80571d3a 0x46c02380d900be)) (q (w 0x2bc40e4877c8047 0x1ee2098c057038e 0x3e4710414588fa 0x774095810902b2) (w 0x4c40a28b25146e 0xbdc066808f178e 0x364023811b0046 0x1d9c367805700be)))) (q (q (q (w 0x1c1c79b866111f6 0x2c00280351d46 0x407287e88047 0x23ec367816c808f) (w 0x12202fc047006a 0x17c02380350346 0x1b3c78180848093 0x3202042c03511f6)) (q (w 0x24c0fb83e706f6 0x193c114868f080a 0x2f1c52f8c670256 0x22ac465882b05ee) (w 0x17c1108049010a 0x3cdc33080230a5a 0x15c47d86cf03e6 0x11c14c8005006a))) (q (q (w 0x11c0818056800b 0x104c5344049800a 0x232c26089950f3e 0x146768049035a) (w 0x1b3c0118299008e 0x2c01a805711f6 0x8c54a8056800b 0x2940eb4005800a)) (q (w 0xd600288428047 0x30aa023c00502c1 0x217a024c4351b42 0x1f1c3e44057823a) (w 0x10c404f405f9596 0x23e20084d8810b 0x25ec046800903cd 0xd418d81708013))))) (q (q (q (q (w 0x461f8780813f 0x1f0c08b8f1e819b 0x1b3c3f487fd019a 0x1ff2066c00111f6) (w 0x1fc400287e7066e 0x31c3248001019a 0x1f9c3fe80cd0fe2 0x1e1a06cc001000a)) (q (w 0x1462f81a70382 0x3e66ef884881cb 0x27c570875f07da 0x3640048839108e) (w 0x6b407c4009800a 0x27c004883b0802 0x23ec367883301b2 0x35c3d44009800a))) (q (q (w 0xbd408b8b2518ce 0x211c41980e50f92 0x35e47d86cf000a 0x2b841f68e1f18c9) (w 0x23a072c8fb108e 0x39441d8d8d00be 0x27c004884101ae 0x23ec367883301b2)) (q (w 0x24c3c34009800a 0x2600280d90012 0x14004878b0f0d 0x2c06c831b013e) (w 0x344c17b8c508013 0x2cfc1088bad0ffe 0x1ff43f487f90fe2 0x1fe202fc0010012)))) (q (q (q (w 0x17c000800904fe 0xa341bd89de80bf 0xfb4110835512a2 0x36cc57086a7145a) (w 0x1fa402f87f71e6e 0x17e00087fd0012 0x402f80cd0fe1 0x58450d405f8016)) (q (w 0x17c18d8009000a 0x24e18d805e811f 0x200c21c815d0941 0x175c03b40cd811a) (w 0x1d7c254884901ee 0xec465480cd1072 0x129c3ad8a2d07da 0x3b8c47d8db311e6))) (q (q (w 0x17c41e88330a5a 0x240238005108e 0x23c002883b1082 0x272a004c05f0636) (w 0x210c4c684011596 0x20cc6c687c905ea 0x24c004805f000a 0x237c5e140098016)) (q (w 0x1484009800880bf 0x1ec02f879e80ef 0x3a8c082865f1cda 0x14844bd800900bf) (w 0x1de42c80770ff2 0x165c2e98c011719 0x2f0c6d7838b077e 0x2201cc0090072)))))))) (q (q (q (q (q (w 0x1dc01c408f9786 0x75404680e08073 0x17c3fc40778012 0xe418e80770012) (w 0x323c46e403990b2 0x2f0c039838b1b5e 0x2418e81d500bf 0xe5419540938072)) (q (w 0xe4004831d03aa 0xbdc08c85ba819b 0x2444d88c5111a 0x216406680930072) (w 0xe2c5e140938ff2 0x147457b8af91e2a 0x2418e80390126 0xe6005800908d2))) (q (q (w 0xc7400481d501c1 0x57c16d4093811a 0x39ac45c802b1ca6 0x36cc3608823114e) (w 0x216401c80090c0e 0x41442c40cd8126 0x24e04987f9019a 0x9247358e530ef1)) (q (w 0x1dc42c851f12fa 0x8445c40cd8012 0x216408280cd1d1a 0xc7400280771046) (w 0x863fc80930072 0x216403b81bb1119 0x21b2010c31d0042 0x173a01cc26b0872)))) (q (q (q (w 0x23401c81e703ca 0x1fe201cc5ed03aa 0x2f0a010c00b0042 0x8403bc521177e) (w 0x4fc01040938012 0x133c62c40cd8012 0x240108bc307ee 0x2f0c1198d5c81af)) (q (w 0x6ac705841116b6 0x8406b8c050f2e 0x8206cc0930012 0x432058c0090162) (w 0x225440a889701ba 0x185c30380d90162 0x2c606b80cd0012 0x654073812f0091))) (q (q (w 0x1014614807b0a0a 0x214479988070f12 0x8418e81d510aa 0x196c751865f011a) (w 0x126049800909e2 0x55434987210561 0x382c3ec820f013a 0x1e5c04a82b3080a)) (q (w 0x75445f8759178e 0x1b3c0468021063a 0x17f204ac00911f6 0x88437d80111ad6) (w 0x88474485fc8023 0x1bac0b58742813b 0x7a433b864f164a 0x206c45180ff05ee))))) (w 0x4405a809d116e 0x754024809504ea 0x24c0048021063a 0x8c08d0162))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(2,1523767),(4,16644694202),(5,33),(6,98967590600843),(7,9298275986130812846194),(8,4665508872173810461574885500256287),(9,1139547610694828239),(10,16107659378),(12,517972787932028935),(13,58830448975883),(14,8265069188811980013599),(16,131955288391838),(17,8892384612849502773362),(18,2515303549404408924402198767779874),(19,1008919578711162911),(20,123155973906577),(21,1080992568865349731),(22,127008760782983),(23,129208119517298),(24,120408737988662),(25,76473450479737895736950898),(26,16107651254),(28,9335174018014664646770),(29,1053958324973297819),(30,42041723987024818570454581914920632434),(31,115462613704839),(32,1121528814138835163),(33,9298240006262598221958),(34,1139547610694664306),(35,12483739763),(40,465521978768795551508016021619),(41,76471531734596662999621662),(42,129208119640178),(43,9298167939325395157024),(44,18136064199188913963876366),(45,12214255649),(46,8634085152667758051360),(47,76473745627646922574774406),(49,1117024661197520928),(50,827020419324106808711864508447),(51,9150643533480057020530),(52,1085434037159788576),(53,76473708387307926434611230),(54,1040445323644952714),(56,1441255792728006688),(57,136904701501582),(58,136905372819537),(59,9187564045425605992563),(60,409845160357314579),(63,2535583483127539207611893380538394),(66,1121513417150193778),(69,30226503031993018907582470),(70,14698537099),(71,13893206202),(72,623996742093032377857737351310),(73,8671005656369721491571),(75,20605366659376155319851285599079366684),(76,936862535235387531),(77,1035941174261735538),(79,16644964538),(80,1139477232688234528),(81,8523382164183875264626),(82,123709756661874),(83,1085493969134288998),(84,571996912770715029295381872671),(85,15052993577440877215773),(87,309521583516890365980823404559),(88,5132019149849427580407257537708063),(89,4612122917622981787680),(91,981886983817388059),(92,136903493304434),(97,2028471242300489109506482273075206),(99,1035928528602734689),(100,68727597850679),(101,1121528814138720401),(103,9335174021861546049650),(104,1040455772629549190),(105,9298240006267967594703),(106,9297843613625395445784),(109,111838108831314865574789138),(111,129208120254671),(113,20267163662),(118,9298194960917522554912),(125,6288116491816483679071803713773590),(126,4206132396422405898246),(128,12322888955435275247623),(133,3579078218551633723421),(134,168799994745464306337806002147338567802906),(135,37782621648672199597785122),(136,1751943688038268943),(137,9298140911124588642336),(143,193140409412957761349448032266),(144,85214298890254),(145,121510666289266),(146,299616854461565931801964609570),(147,2332742053813523996022276574404630),(150,136905372819682),(154,1072090532207288853195393327126),(155,50033080918045),(157,262474420308425724203454652439),(158,1040451924339040370),(163,4427691510631579942946),(164,1418702608608747552),(165,139104932995303),(166,14942200488369695350790),(167,1139547611097317490),(168,30225174866419711819833354),(171,9335137998007966294048),(176,12214755382),(179,8892344073304755404914),(180,116562327077014),(183,2535583481010701434606181339643936),(185,108207753141029769126404134),(186,9335169523759611019379),(187,9335137998014946549874),(189,37783396425436293773934624),(192,9335133465269602869271),(194,9335174026812301369459),(195,1139537156407820312),(198,2028481148238765541104496117104646),(199,139104395993249),(202,1288047087694594062),(203,1288047087694561294),(204,76171514199766513923932342),(207,9335137998015014060238),(212,8634112174820781645938),(215,1000370411501929863999379488800),(219,3689583020616311783439),(220,120960977158258),(226,3948053620326769246214),(227,1085491219952558233),(230,132506251927705),(232,123709756219537),(234,136903090692231),(241,34458075478080090248921120),(244,222108060123170),(245,92918531571846),(246,6490997545790706143291930548224032),(247,99515601338502),(258,139104395567159),(259,9150666050928169631776),(260,43985767284767),(264,9335137998015349514355),(266,4464634536726974890016),(269,8892371075658583056529),(275,1342130966965346314),(277,1085496717980688557),(278,9150666038282174070815),(283,130304208887976),(284,1139543212648161466),(293,76473708761163329214586995),(301,11289668611578937106450),(304,127007485706263),(306,1040418382992457758),(310,596756922039493366207522234410),(312,76171219024824891184480280),(313,8634071641874446803142),(314,136905372606671),(320,76473450475237594577363058),(322,121509995208846),(324,76473708684613130262413344),(327,1346594981489491974),(328,1139477232688226336),(330,7139717695721933848829895180025881),(338,16926990841650492131721238),(357,113260302041103),(369,9335156003616356540603),(372,131956831862823),(385,37480390031619712922959900),(403,175925887434784),(404,10551947481160811274251),(408,58492522495124703488162775334985662489),(413,139102919499930),(420,1468229558448218118),(425,10604445729),(430,9335106464016898244722),(431,139102516559986),(440,5132046383321107766703052821061686),(441,128657693171867),(444,128103306305670),(460,1085496716705767610),(471,131953878876316),(474,1823976541990764550),(492,1504246261309063182),(495,1035951071812124711),(496,8265082710607321956496),(497,76170591488721168286089246),(504,2028481148238765635681188743208983),(515,139104932962539),(528,1116992773347049504),(533,14295916658),(535,69521278119894782356971552),(537,14698569842),(539,14161174642),(540,120410684416114),(541,981898528287678579),(542,1630362445917470759),(552,901329760961706433389148102732),(553,37222197420689303460929253647274082444),(554,1085481322938507406),(557,127007485796494),(584,1558296054712582170),(587,810742502202261534),(597,9298276029017134923869),(601,1841990940500246534),(605,32342344752912628957028366),(606,136354475909272),(608,1441218405239021600),(610,11437499269896189689875),(613,1058466322915647630),(619,517972787999858726),(627,100954161428939081547038734),(632,420),(641,1585320401323032608),(642,17594266599438),(645,16712073240),(646,1013396787845799966),(651,194620672491619),(654,129208120270962),(655,15705358563),(656,15436898419),(657,15705333875),(673,1040455772025569414),(679,1693419988130259017),(686,16926990841650492131688462),(691,119856365101171),(694,1139543210299138205),(700,8744815151213861757070),(706,129207784546474),(714,132506923434157),(720,1121528812595183789),(723,124259512238194),(724,9150404802557564420126),(744,134154512908402),(746,124258908258418),(758,139104933027954),(761,139104664330354),(762,3689583020615439302662),(766,517973337956999210),(770,68727597850680),(773,1693419988130267192),(774,206716307144760),(778,1121530463808970936),(782,1711436585663037532),(783,1711436585663037500),(786,9335156015712461103312),(788,30790016974870),(793,113643491673811017206792226),(794,1139543211641249949),(798,263428181326936634102202956220395304184451595774312454),(802,10201333784),(807,213311967100962),(808,34458075482583139919085586),(810,14942272545964605792262),(811,224856839192610),(812,120410080493682),(813,3449191),(814,1058470171944542378),(815,3514655),(817,936862535705043083),(818,1058456975187476648),(819,16321753051493542756696070),(822,136899801104408),(825,9187527987488173162550),(835,17594266632214),(838,503677388511116232133760281814015020556322),(839,3187043),(842,3186987),(850,56628540162062),(851,3547439),(852,3186995),(858,3449143),(860,1292563332980850710),(861,3547447),(863,450639494108667310295430193177),(865,3800479667736824397834),(875,3547457),(879,3318099),(881,15053106169082507141192),(882,1472695771055865862),(885,1823976542863245327),(886,3481935),(887,3514703),(890,711649014735487006),(893,1035908187906162790),(895,14351814606019314769930),(899,3514715),(901,111838108835827811588194388),(902,9150593953743256158238),(905,8121122872),(906,3514721),(914,114363102093451),(922,1445714861195280443),(926,139104395993248),(935,3416435),(940,1053922586415644778),(942,1441182670641324064),(943,68725987041312),(944,792374110107909430037184716818),(948,563016481593065532),(949,127243907139973097386860582),(951,1013393482733314071),(955,424),(957,11585118278274758623261),(962,98968060395688),(965,132505043869831),(973,139104395829436),(982,9150593988386597568662),(990,409868250168680467),(998,355814609279770649),(1010,132506252337312),(1025,819735405792378934),(1027,837749804301860922),(1033,981864992377716826),(1040,98416425255046),(1043,139104396083388),(1044,123323420671525002857275424),(1046,1032495794575179479080858001434),(1048,1134987379708313724),(1076,143617366974359995321851920390),(1079,1080990366620385302),(1102,43432857034778),(1124,1062978720179241074),(1129,1067469673812541582),(1130,3383583),(1132,63779392602162),(1135,1058459725644046478),(1142,23878351220444054044270614),(1147,3481959),(1148,517972787932479526),(1149,413),(1150,1058466873409683663),(1151,1139535512979595432),(1152,120960977551474),(1156,3547423),(1163,986403230916870298),(1165,842271545871089778),(1166,981898531575742554),(1168,1396182408629731366),(1177,127007485771918),(1184,4612167953620597465117),(1186,106394770294026689950908448),(1188,9298212975317508284491),(1192,127007553347786),(1195,1671321),(1197,3481903),(1200,445884951620042758),(1203,1085484072321990795),(1205,1035943376841785478),(1208,11437526324480443850790),(1210,139103053766856),(1211,3416445),(1215,1139547610761887858),(1222,4026990624),(1223,139104395854029),(1229,8486213926214093299735),(1230,8633787858466026315806),(1235,9335137995815051034738),(1241,8634116677870720508108),(1245,1040445877024596103),(1247,3449203),(1259,9298275992726473170974),(1262,1117021357562339383),(1264,127008761307302),(1266,136349642858551),(1268,1085491219281461263),(1269,128657491878089),(1270,139103389261938),(1273,132505379938511),(1276,1612345298024710199),(1278,129207784136843),(1282,1139543212648317098),(1287,1139544862318485724),(1290,120406858940439),(1291,1139531116342493384),(1292,120410080764051),(1293,1058472919918100594),(1296,1040455772226896006),(1297,3481963),(1302,3416427),(1314,63779392733266),(1315,1058466323049865370),(1318,1116979579207491614),(1321,36574286156372784414244886),(1322,132506923581645),(1324,1810641),(1325,1135020366264647741),(1326,1843404),(1328,120410617782426),(1330,136904366006386),(1334,113812742258830),(1335,136904298438801),(1337,123709756661963),(1345,9150580471538992431218),(1351,132506990534801),(1352,1139539913039519898),(1354,16712081639),(1356,14094508182),(1363,986399381619105906),(1366,1099007517198532722),(1370,1441220603993653277),(1374,123624471534807939987816480),(1377,127007687565462),(1378,12765709902292852490266),(1381,9150598470542459920441),(1384,12987052816778052313120),(1388,68725986557981),(1390,15168348274),(1396,1445673074652561430),(1399,115462614106247),(1412,1139547610761617589),(1413,891425031574011810672575840326),(1414,132506923425945),(1415,1058466323049701515),(1416,14020088512500852293692),(1419,1121520564580032626),(1424,1085491220019650705),(1429,1139531665762771132),(1434,136904633532440),(1435,1040455772629549224),(1436,134155586986098),(1439,1058472916629209118),(1440,9298240006267967471818),(1443,472934040799182882),(1444,8670956116774760177821),(1447,136905372786895),(1451,14094033031),(1453,139103053611165),(1454,558506282278354978),(1455,9335169526508390031475),(1458,132506655146185),(1464,139104396075069),(1469,120406859235442),(1471,1378133375638200343),(1472,1085496717980950733),(1482,1139539913039519931),(1484,96723400707168341942788128),(1485,8634058098081557733406),(1486,139104396075209),(1489,990912327095312498),(1493,1974493),(1494,1085496718316495055),(1496,8043600154838469697559),(1497,121510733349021),(1501,1085496716705276043),(1502,1085496718383489169),(1503,1085496717980852429),(1504,132505379938449),(1505,2040012),(1508,43432857034774),(1511,1139547609687875765),(1512,562999985160060959),(1513,1612416773058781222),(1520,626472622171535567917967384691),(1522,1085481873298792590),(1523,129207717552242),(1524,76473745654662473360932978),(1526,127558852821199),(1531,8892253969423082332296),(1534,13651153627726985224245),(1538,1139543211507310793),(1541,74962293205176722878677106),(1547,1139543212648104124),(1549,1058460275534569670),(1552,139104396075212),(1555,1139547610090717298),(1556,108207753123015370616922210),(1560,127008425853042),(1563,126456052187175),(1567,15100780689),(1569,1441220608355901472),(1577,132506722214088),(1581,1288072926284996630),(1585,136351656902713),(1595,1058473471284396146),(1597,819754099772031030),(1600,58830449360938),(1604,53332421115933),(1606,1139531116543623282),(1611,11807051246232075173920),(1631,1139531664151781490),(1639,1396146674501599247),(1641,563016481727365219),(1642,1053956124540297330),(1644,124257364500594),(1648,8634112154473641828406),(1661,16980582641),(1666,1121528812594897041),(1667,990912328639144093),(1668,1135043460707532914),(1669,136904970092714),(1674,120406120915058),(1682,927841589400092687),(1683,16980254908),(1686,1058466322848104590),(1688,1135039612953395305),(1692,1116991675178483832),(1694,6715326496793754263686),(1697,32989040082969),(1699,9150404784419448447030),(1705,9187564044872695849074),(1707,139103321661585),(1710,1053941280395296874),(1711,98967590625448),(1712,927840490828922958),(1713,1035941176207327271),(1717,132505043869805),(1720,1053944579600334891),(1727,8486186851288941322263),(1728,1035926881885814886),(1729,1117019163639873575),(1730,132506722099345),(1734,123707273224246),(1738,8744693534779314937998),(1739,1139543207480066078),(1742,1842040973782655010),(1748,1058466322915647623),(1749,9150638968851158327395),(1753,416),(1754,1085496717511073962),(1756,1139543212648358057),(1757,819742001720664094),(1761,8043600124599484022813),(1767,767614100285683726121861111835),(1771,61479310120983581885907998329176211490),(1772,8195009592078595304595242908794914),(1775,139104396075216),(1777,132506722246863),(1778,1414189110893436978),(1779,777460802746696892727100358698),(1781,1085497268072161425),(1782,127008761307175),(1784,132506654941329),(1786,15054155518791203438630),(1787,886401339703400408729478545442),(1797,1121528812259319953),(1799,8707921672962383143112),(1804,1135026962529263709),(1817,9297978721614216740896),(1827,139104395993296),(1831,1117005969499996217),(1835,139104396075196),(1842,13208386729564038815799),(1851,8121024568),(1852,981883686357368922),(1859,1504245711217672223),(1862,9298140900131283918875),(1864,8892384612849033019599),(1869,1117024664487215311),(1871,123155906756641),(1872,1058470170803527819),(1873,428),(1874,9298167939323516395550),(1888,113813212414094),(1905,6510313504),(1906,112160789479448),(1918,1116992773749678110),(1924,9298140911124588765262),(1925,131955220013071),(1926,131955221053455),(1929,66498484090639526938230929),(1933,896306371839117322563598729258),(1941,1085496717511106767),(1947,432),(1949,224308425990216),(1958,1135033560404377661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22da024c05d117d 0x20bc4568e8d021a 0x1e3a02ec0090c0e 0x10bc5e885fd1ad6) (w 0x15c024822100ba 0x2c404980110042 0x460108009169e 0x9ca024c2390041)) (q (w 0x2b7422b8be913e6 0x3014024851f184e 0x84004831d0072 0x1261cc808e8073) (w 0x198c3c440578042 0x33544038bc307ee 0x2402b801103aa 0x1e7a02ec31d0042))) (q (q (w 0x39e2047c8310cc6 0x24e1fb833d0b42 0x2563ac86630f2d 0x88402c807b17c9) (w 0x16617b83f7012a 0x7c4238831508a5 0x204c049806f0cc6 0x1640978143016e)) (q (w 0x33545e183f7011e 0x15c0d48d5300ba 0x2418e81d50072 0x845a780110042) (w 0x9d42d840118012 0x2401085fd0b12 0x15c3fb82210fea 0x1e0202cc0110fd2)))) (q (q (q (w 0x2f0c4f986f50cc6 0x379412480b919aa 0x6a417b87ef0292 0x1fdc02c80390ffe) (w 0x8418e81d500ae 0x443f887e90012 0x11a40108009169e 0xbdc0f140118012)) (q (w 0x4600580108043 0xe6008831b0069 0x1cd202bc31b0021 0x25fc1b883270b12) (w 0x155430a8c530566 0x33c289851f04da 0x20cc00481610bda 0x2600288411ae2))) (q (q (w 0x20e405981491bcd 0xbdc41e81610062 0x1246b880091092 0xe400288331076) (w 0x7243c3400980ae 0x2400880050fca 0x2c008831b0072 0x1401387e68013)) (q (w 0x743fc40118012 0x11a008c0110012 0xc6c008401d8636 0x1f0a008c0051086) (w 0x29bc3cc4039987e 0xd404f831b075e 0x2c42008c00b0022 0xd662182f7021e))))) (q (q (q (q (w 0xde01b8bf712ad 0x440e687f1018e 0x1400087e70ffa 0x125c5b2856c808f) (w 0x86c72b8b5f0a46 0x400880050fce 0x12418880528093 0x1d9c56880350ffe)) (q (w 0x3a8c47d87150d9e 0x1fcc3f187e90ffa 0x7343f880090fda 0x43f380470436) (w 0x1ffa01ac011000a 0x1fcc3f480050042 0x18d424b40218002 0x841ae8123197e))) (q (q (w 0xd41328b3f0442 0x11c10d87e90012 0x4400280010fce 0x492010c011006e) (w 0x1c4c73b82f307de 0x1ff44c6870d1dc6 0x30fc01ac7f10fc6 0x243f687e90fea)) (q (w 0xde0008021149a 0x2d6c59080690fe1 0x263417b87ff1be2 0xdc023ca4d0ffa) (w 0x8400080110fd2 0x1fa401a87f48043 0x73c52680090fda 0xd601081cb0002)))) (q (q (q (w 0x72c01a80470021 0x1e0400087e90042 0x2b4405540218002 0x1e0432b850d0fe2) (w 0x3a8c4c68715057e 0xbd43f987e30ffa 0x2400087ed0fd2 0x1f0c17a898d149a)) (q (w 0x2c00087e90042 0x11a400480268003 0x33ec00840218002 0x1c5436783310ffe) (w 0x1f8c3f48ea311f6 0x19b400487ed0fe6 0x843f880010042 0x6005800108d2))) (q (q (w 0x2010c2bf16b9 0x2b64441401d803a 0x1e1a013c8750f9e 0xa600080050052) (w 0x1f2401880051b85 0x1400e883b0052 0x440e38420806b 0x36343e482f50002)) (q (w 0xde0028833006a 0xdc4c68acb02cd 0xd46c687c905ea 0x4400480051066) (w 0x418d801d0002 0x1400e8030806b 0xd60058034806f 0x20b438880750a05)))))) (q (q (q (q (q (w 0x21240a4877b0492 0xd40088009029e 0x12bc02d82f5003a 0xdc41c81391076) (w 0x1401487c91066 0xdfc6b8810a8023 0xdc41c80111082 0x20cc41d80290f92)) (q (w 0x11a40028009106e 0x6000831b006a 0x540004005859e 0x4618380008013) (w 0x200ac3050001 0x246c000401d845e 0xd60b280008053 0x201bc1630001))) (q (q (w 0xb9c000404782b6 0x14e0a980008093 0x202bc2ef0001 0x141134059861a) (w 0x176002825a80b7 0x2037c3170001 0xbac00040758632 0x24e1768000811f)) (q (w 0x204ac2df0001 0x2e54000409d85c2 0x2ae5538000813f 0x2058cbcf0001) (w 0x145bf40b3962e 0x2e65848000816f 0x2063cd070001 0x2e8c00040cd961e)))) (q (q (q (w 0x35e0028302819f 0x206ccea10001 0xb8c00040dd9692 0x39647f800081c3) (w 0x207bc22b0001 0x1443440f999b2 0x40e50c800081ff 0x1d82000c0510001)) (q (w 0x1409d4051800a 0x4260028650820b 0x25a085c0050269 0x140b74097800a) (w 0x2fc67085c4800b 0x342205ec0f3017a 0x2cac50b40bf8866 0x43654c816912ea))) (q (q (w 0x33844248d470b7d 0x45e6d588b4821f 0x46602c8c890fbd 0x46e07786bf106d) (w 0x1bfc08f872d1615 0x49628a8c28823b 0x36ec3ff8ab50f85 0x350c3d7412b8ffa)) (q (w 0xd437d413194b6 0x12cc4144035806e 0x20e44a087c8806f 0x1f9c4208849106e) (w 0x10e454180ce826b 0xa8c4cd8628819f 0x81a09cc4f10d6a 0x4fe3fc813b845a))))) (q (q (q (q (w 0x41628281050329 0x4fa0a1c24900ad 0x4c78641458016 0x1484751865f020a) (w 0x210c3fc8823028a 0x712009c56b1162 0x263405e80f505fa 0x94346809710de)) (q (w 0x1ddc47c874f11ee 0x4c01588b91b66 0x1fe442188b105d2 0x181c30b8823114e) (w 0xad41514013828a 0x1ef40db4097849a 0x237c4468b4106f6 0x41403d8f0d01a6))) (q (q (w 0x1fe441187990ad6 0xac6fb40d3914e 0x1ad404b80d30293 0x1ddc278865f11ee) (w 0x210c45882e91d46 0x14840098823114e 0x4e00581450c0e 0x28142c8809d02e9)) (q (w 0x61a0a2c0130a42 0x91428280ef0142 0x54e6c181fd0572 0x7a449082570dd5) (w 0x55640f88bd114a 0xdec01283eb1019 0x135c64083410a4e 0x2240aa851511f2)))) (q (q (q (w 0x1ad404b86a500f6 0x149c0e2415589e2 0x41405e80f509ae 0x26fc751865f0a0a) (w 0x76c27886b5012e 0x5560aa81598486 0x3d40e286eb048d 0x2484153825703d2)) (q (w 0x228c45a88af0572 0x54c04b81551036 0x1ad43bb895b0c2e 0x84193415389e2) (w 0x16241d6817505e2 0x1b3c30b85fd1902 0x1442e0402191f6 0xc33385dd0d56))) (q (q (w 0x141405e801f038a 0x26fc47d86cf0486 0x2104111880109e2 0x338441e82410a76) (w 0x8441f877711ee 0x20fc67088471082 0x50a028c1531002 0x8415182f1043a)) (q (w 0x36ec2d4899d03fa 0x1fd43f387fd0fee 0x13c435a80510fc6 0x29546104021828a) (w 0x3574705887a80a3 0x2a3c3c141438f2e 0x149c0128589101a 0x50c73288f90bfa))))))) (q (q (q (q (q (q (w 0x5640fe86a50112 0x50e3bb88f703fa 0x382c43c87cd1669 0x8140a18d810f2a) (w 0x365c0a1c1610c2e 0x1484010860700a2 0x1f40a840218026 0xae40828097054e)) (q (w 0x197c465882f115a 0x7f427886b51d46 0x197c071810480a3 0x4163bb895b1d46) (w 0x357c3c2807100ad 0x149c0ef80ae80e3 0x29b41a085390a76 0x1ddc47b80e701e6))) (q (q (w 0x318a0a2c07b03fa 0x514153415392ae 0x15ac0828bbf02a6 0x51627886b503fa) (w 0x25c32786ff054d 0x1ad47278877101a 0x54e03e808909e2 0x7f42908013028a)) (q (w 0x15ac082802100a2 0x1ef44b0853a828b 0xf9c1f4837b0682 0x25c69684051122) (w 0x1f40a288810f3a 0x41403d80830112 0x23dc009856b03fa 0x51627886b50eee)))) (q (q (q (w 0x56645a80c9116d 0x18320a2c021028a 0x1fb20adc2b90eb6 0x8743528d850222) (w 0x92412b815d80ae 0x193c30589210a9a 0xbc417f875b0d6a 0x263447d84f10f02)) (q (w 0x1ff43ff8dbb03fa 0x1f8c3f987f513ae 0x5160098021028a 0x20e47438a471c9d) (w 0x14cc32a804f0c16 0x20040ff86c30a62 0x16a0afc847107a 0x57c0b1c247009a))) (q (q (w 0x17446c85c1083a 0x7a432786950d52 0x15ac28281950176 0x1bbc32f883d1002) (w 0x256c47d875b1d46 0x17627889bf0eee 0x20e41f3837b0f79 0x2bc0afcd2d080a)) (q (w 0x310c02e807b1a4a 0x351c47d86cf0f0e 0x20fc3f38849108e 0x4c0a28801107a) (w 0x54409341458042 0x22fc47c80250446 0x7f44b8882f115a 0x7a2093c4f10d6a))))) (q (q (q (q (w 0x88c73283b50a4e 0x1a9408280bd01ea 0x23dc4ad850501c6 0x7f44b889bf0eee) (w 0x37d20b2c4f10d6a 0x2f407a82230966 0x13c44df85050d4a 0x59e3bb88f703fa)) (q (w 0x91a0b5c29f0c09 0x5ac4b8816d838a 0x2bc293860a82d7 0x23ec3ad80bd0572) (w 0x5942ec84f1137e 0xae415382a303ba 0x7f427886b5024e 0x22422a8880824f))) (q (q (w 0x59c3ce834100f6 0x20ac08b88bd13f2 0x45e3bb88f7024e 0x22dc093c5d902b5) (w 0x59647d8117116a 0x320400c804b0be9 0xfb438640198d4a 0xd143f68de30b66)) (q (w 0x153412b8019038a 0x39944fc85c112e2 0x1ff43fb899d03fa 0x1f8c3f987f513ae) (w 0x1ad43bb88f702ca 0x30a025c4f1137e 0x9f43b4861f0766 0x23e2061c0c501fe)))) (q (q (q (w 0x6c06181ff003e 0x3a8c32f8505032a 0x13c44df85c10ece 0x30e47d875b0a9e) (w 0x20ec13e86e30ed1 0x349404880ff0966 0x30c03d808300fa 0x21042e0854f018a)) (q (w 0x212467088471a8e 0x20f441f87e7021e 0x1d6c4df804b1002 0x4c0a288fb09e2) (w 0x10144a240c58042 0x3fe1f483ed13d2 0x2cd20a2c07b1a5a 0x1e520b2c50501de))) (q (q (w 0x5be04488791c16 0x1484009812d0189 0x41428a8166825b 0x59e3bb895b01c6) (w 0x23dc0b9833d1785 0x5c603d81fd0eee 0x30413d81c50031 0x47434382a70552)) (q (w 0x145473288f906c6 0x5c443d8877101a 0x59c041808900fa 0x1ddc47b860703fa) (w 0x59400cc4f10d6a 0x1c09483788183 0x8f46ca8001015a 0x16cc2d8823b046e)))))) (q (q (q (q (q (w 0x21e43ca8d81080a 0x30403d808902de 0x2ff40a340018032 0x267473289f906c6) (w 0x1fcc3fa87f70ffe 0x23dc4df80010fc6 0x84096877709e2 0x600980c50c0e)) (q (w 0x20ec1a1801f0c79 0x16cc1f684130412 0x197c28281950176 0x1e1c75187150dde) (w 0x20dc6928801107a 0x31ec33987871c16 0x1d72003c7e701ee 0x1b0c2ef85c1016e))) (q (q (w 0x26fc47d86cf107a 0x7fc00186ab09e2 0x12cc79d40ad9002 0x23e426b801f06c6) (w 0x2f400d80ad016f 0x20043038505032a 0x26fc751865f1092 0x2104670883f09e2)) (q (w 0x1e1c2028124815b 0x2b4060c07b1a4a 0x1ddc47b80071082 0x441f87e71092) (w 0x4c2908021018a 0x101c05c40018016 0x34a003c0010276 0x1c4588ea30cbe)))) (q (q (q (w 0x1fe400082790a42 0xd8c08f400782c2 0x208c45381488027 0x9e40fe813f0c0e) (w 0x210c458877711ee 0x36a003c001000e 0x65407982a10caa 0x1b7c0fd82450a0a)) (q (w 0x13c44df8ea30cbe 0x1bac37f84c48043 0x1ad4010824700fa 0x145c3bb84f112b6) (w 0x9e40f4864f0d1e 0x228c40d856b0002 0x87468540218fea 0x16a010c5210042))) (q (q (w 0x562026c04d051e 0x4472b40218042 0x1c0008021015b 0x36145e981448043) (w 0x1de03b80068173 0x1bac37f825701f5 0x203443b81e90c9e 0x1ad4000827900ee)) (q (w 0x41403e808909e2 0x131203bc56b0042 0x5140a940c581e6 0x3144b0853b0682) (w 0x414041807d00ee 0x15ac003800104f2 0x23dc751871503fa 0x8427886b50eee))))) (q (q (q (q (w 0x34e2908d0a80ef 0x36e54784050af1 0x95c15480eb0cd9 0x1ec06d87ed0222) (w 0x1e04069821d0d4a 0x1c00082790c9e 0x8427886b503fa 0x34e03b87f30fc6)) (q (w 0x95c3c0854d02b9 0x54305864f0492 0x3bf409589d71242 0x1f8c3f980d30ffa) (w 0x1c000827900ee 0x23ec3ad86cf03fa 0x2b401084f10d6a 0x20e200ac0070002))) (q (q (w 0x14840ff86550082 0x6540b1883f1002 0x256c751865f0ad6 0x91405c40218eee) (w 0x1e1c34a80211a4a 0x413c81e90c9e 0x1f9c41e8801000e 0x1ddc47b8ea30e2a)) (q (w 0x1baa010c015107e 0x1ec692878702be 0x846a3805d03d2 0x1c00082791092) (w 0x20fc3f3883d1002 0x1c00080ad002a 0x91406286ea802b 0x12c0f481650043)))) (q (q (q (w 0x1ad4003800104f2 0x1fd4451881b09e2 0xa140584041802a 0x4cc06b84c080bb) (w 0x6540b286ff116a 0x7a432780210a0a 0x228c3fa80410c2e 0x197c00082791036)) (q (w 0x1ad447d86cf1d46 0x34c429b402189e2 0x59c041807d12c2 0x23dc13c81f5018a) (w 0x7f427886b50eee 0x1fcc4ce8df68083 0x12c30380410fc6 0x23dc003800104f2))) (q (q (w 0x840fe80150eee 0x12e5d580b08083 0x9412b801f0389 0x3bf447c8921054e) (w 0x1f8c3f987f71b2e 0x10430b804b02aa 0x413c802103fa 0x5427886b5000e)) (q (w 0x1ddc47b80c08043 0x1b0c05b40419082 0x20f440082790c0e 0x43c6a380c28097) (w 0x2f400d804b108e 0x21240208505032a 0x13c44df8ea30cbe 0x1f9c41f883d1002)))))))) (q (q (q (q (q (q (q (w 0x14ea020c84119c2 0x6c1da86c3003e 0x197c2828195017a 0x26fc3bb88f71d46) (w 0x9429d401b89e2 0x7a400d82450486 0x338442080410c2e 0x200441e883f0fce)) (q (w 0x543bb88f70042 0x2c0008279000e 0x6da003c1210003 0x1e543c586fb016a) (w 0x14844fe8279000e 0x227443c88a31036 0x22d2003c001025e 0x3604090816f0192))) (q (q (w 0x148407b88b7000e 0x2bc3ce40078002 0x161200ac7830f26 0x54200dcbc30126) (w 0xd044fc81df0a4a 0x25c00a840507d2 0x7f45df8bc300a2 0x15ac082807d00f6)) (q (w 0x13c435a877711ee 0x220200ac68701e6 0x1ebc40680af08e2 0x3cc00a888310ee) (w 0x1c082868701de 0x15ac000812f113a 0x297475240078a42 0x19741bd87ef0922)))) (q (q (q (w 0x2efc000812f0b0e 0x36c3c040158a42 0x5410e86a500f6 0x2f0c09540158fea) (w 0x16142c3839f008e 0x44fe86a5043a 0x5447d86cf0a42 0x1c3fa8ea30e0e)) (q (w 0x6e290801a8043 0x7a415182570769 0x204043801b1dfa 0x25c00a87ed0042) (w 0x3a8c27887070d6a 0x1f8c3f987f503fa 0x20ea003c001000e 0x20e41bd8ac514ba))) (q (q (w 0x65403d84cb07ce 0x197c3838bbf080a 0x227475188370f0e 0x148400387e71092) (w 0x383a003c001025e 0x2f0c231838b11a6 0x65403d822d08da 0x3c340978ea30cbe)) (q (w 0x40978521032a 0x1fe40038ea30cbe 0x24c5024007800e 0x61411640158a42) (w 0x3c340008007002a 0x54751865f032a 0x6e0038001025e 0x1b3c3fc8b991b2d))))) (q (q (q (q (w 0x6e003801b11f6 0x400380151085 0x4c29b40078036 0x23dc411802b13f2) (w 0x23e200ac1fd0eee 0x21ec4068e650026 0x6e07688968027 0x1edc3c5846b006a)) (q (w 0x227443c88b10f2a 0x86097868701de 0x1c0108019022d 0x1f401080150002) (w 0x4bc44e8687032a 0x1c751865f0002 0x170412b81c48033 0x2ff435281470bb2))) (q (q (w 0x23e41b184f1137e 0x1ddc47b8e6503fa 0xe8c06383e28043 0x100403083730076) (w 0x7c153402b87da 0x1ad40a380211b76 0x26fc5fe87f30fc6 0x7f447c836309e2)) (q (w 0x863bb88f71cca 0xfac760802b07d1 0xf5412185748057 0x8403d802b0fda) (w 0x1ddc3ff899d1446 0x7f43fb88f90682 0x400c87f90fea 0x14c3eb4019800e)))) (q (q (q (w 0x247437d8491095e 0xfa4392803506f6 0x22c4202878b07ce 0x4bc43c8795030e) (w 0x9601288f88043 0x10140aa805d0285 0xae0fe86170f2e 0xfa408f84050f05)) (q (w 0x399447c834106c6 0x7f43bb88f70056 0x4e0fe80128057 0x84009802b0029) (w 0x654077807b00fa 0x24240978687113a 0x196c75187071e6e 0x7c1da401389e2))) (q (q (w 0xae449082a704ae 0x1aec04b81e9028e 0xd8c01282231e6e 0x23e4278865b1cca) (w 0x1f8c3f987f703fa 0x6430b80130fea 0x60b080070002 0x1a1c073893310f9)) (q (w 0x3a6a003c08900f6 0x4785801380e6 0x7a200ac07b0a46 0xa9c04b82b91156) (w 0x3cdc35d86eb1bda 0x660c885230296 0x1aec00c8ded0189 0x1a1a00cc5231e6e)))))) (q (q (q (q (q (w 0x7646e7401f84c2 0x7c00c81db03ba 0x3cdc35d86a700f6 0x7e12281528033) (w 0x400a814b0032 0x6601680d0802b 0x229c0f440138026 0x91c11183b5012e)) (q (w 0x141407a80f30d76 0x8679b86a701c6 0x961a0806509cd 0x15342388e771185) (w 0x21f43dd80250a92 0x1bbc01081f9053e 0x65409780ef1d46 0x14140098f371212))) (q (q (w 0x34e2010c8b90a46 0x13c4b0827900e2 0x209c2c485710ae6 0x1514193855905e2) (w 0x8140fc829f0482 0x11443854025825e 0xcd443b87410df2 0xc4b0852b0666)) (q (w 0x25c11181c50dfe 0x52c30b8025048e 0x23ec36785230042 0x28b427889bf0d76) (w 0x38c07a80f31b66 0x3cdc48481950d4e 0x1a444c40038a0a 0x277445e87971aae)))) (q (q (q (w 0x6449940258f72 0x39c07780250006 0x84291814b0a0a 0x1fe4001c001002a) (w 0x2e6c5f08496802b 0x9042a285730ab2 0x16243fb852303f2 0x3c47724019904e)) (q (w 0x91c1518257038a 0x92c3e182fd0032 0x3cdc35d86a70fe6 0x8143fb8db3145a) (w 0x16a477e82f10f36 0xc3c0814b1be2 0xa9a010c0150002 0x3cdc35d80210032))) (q (q (w 0xbc477e8db3145a 0x1e040a58df10b52 0x540008003040a 0x10144dd80d08033) (w 0x543c080190fda 0x5600185230002 0x7a412b814d0ae5 0x25c1518589002e)) (q (w 0x9141218827054e 0x52c77e85a905e2 0x1aec3f987e30002 0x1fdc6d98a2d1e6e) (w 0xc3fc80150006 0x55c6cb400382c2 0x7b200ac7f90006 0x65c5e488d50d9e))))) (q (q (q (q (w 0x665b8898c802f 0x26fc41588ab1bad 0x13c415c82b5053a 0x14b42b586170032) (w 0xc00a8001002e 0x446dc8d60802f 0x2241658deb182e 0x81400a8001002e)) (q (w 0x40a580030b22 0x223454889568023 0x229c3dd818107e2 0x3bc44e80e3025e) (w 0x3cdc282887d0d4e 0x5e00180150022 0x6628280ef0a15 0x460088f0d002d))) (q (q (w 0x2f0c02f809f0acd 0x44000800300e6 0xc108822c802f 0x5c00880150002) (w 0x4635d8cce8007 0x58200ac9e51e6e 0x145c5fe40038006 0x5e32a871d03d2)) (q (w 0x23ec46281271185 0x1fe400180190043 0xae0268246804b 0x107412382a10b89) (w 0x36d45308513043a 0x26fc79b86a71702 0x18143df402d89e2 0xb44ab87c113ca)))) (q (q (q (w 0x35c1268dd8805b 0x232c09b86550982 0x224201ac8ad1126 0x5e09388ab002e) (w 0xb400b80351105 0x26fc0ca80e3025e 0x3d432f86d70d4e 0x3cdc47d84f101de)) (q (w 0x15ac29685051d46 0x940018001152a 0x9454a8000802f 0xb606487fc804b) (w 0xc00b87ff004a 0x15545de8bc2802f 0x5c78682cb0002 0x5e00b801f004b))) (q (q (w 0x5c3ff80250059 0x3c3400c40178006 0x18ca00cc0030042 0x2282010c52d15a2) (w 0x3bc3e0802103a2 0xd8437283488043 0x224c74383d90652 0x843cf40259292)) (q (w 0x1d6c75187150572 0x14b4465802511f6 0x3cdc35380e30dde 0x197c28280f501e6) (w 0x2ecc78940219d46 0x2ad417887df0396 0xd679b86d7131a 0xee15a829f02d9))))))) (q (q (q (q (q (q (w 0x1954448803512ad 0xec4c682ff03d2 0x22f445587bf0f3a 0x3d407780f301c6) (w 0x3a8c32f8195025e 0x49c79b86a70a0a 0x3b8c44f403591f6 0xd401040418956)) (q (w 0x862918b650332 0x21ec441816b1101 0x3cc07a802110ee 0x3cdc35d86a70a0a) (w 0x66400f85230332 0x148c00180010032 0x7e3fc8019802e 0x400f81990059))) (q (q (w 0xc3ff80170a46 0x148c00940178032 0x1714150802a8033 0x4c5618513083a) (w 0x3cc07a81951046 0x197c35389bf01ce 0x3a8c79b84f10a0a 0x52009c0190ad6)) (q (w 0x400b807308b6 0x1c0c8801580f6 0x1e00080170026 0x29144ab85d90f7d) (w 0x3444f985131836 0x10ec138841d088a 0x2eb41aa8b4f1586 0x1c28280e701de)))) (q (q (q (w 0x1e0008003002e 0x5c00082610029 0x2cda003c00700f6 0x4e4f08bed0426) (w 0x5c00380158a46 0x663fc80078002 0x640008bad002d 0x1ff477e8214803f)) (q (w 0x2d3c3f88ea513ae 0x5c001800101be 0x5400f8019000e 0x195a000c001002e) (w 0xe79b86d71886 0x22a000c00102c1 0x367441440079886 0x2ec0a0818c802b))) (q (q (w 0x60378000802f 0x1c5414a80151319 0xa5455e40159d46 0x16c12340199052) (w 0x38c32786c30d2a 0x15ec02b401f8d4e 0x600580008043 0xae64b82b70f75)) (q (w 0x2016c3950205 0xd6022800180ea 0x208407c80cf0041 0x19645bd80cd022a) (w 0x2882010c0010866 0xcfc10380010a3a 0x18bc31885f30b2e 0x3e408a40458002))))) (q (q (q (q (w 0x18a025c51d00aa 0x4091804505e2 0x84022ce9f006a 0xbc1034021806a) (w 0x3a7c01a8021009b 0x10cc02240218002 0x40258d3d12d6 0xd4000804d0042)) (q (w 0x2f041f040219d3e 0x2746ef8b9d0b06 0x48c50786310be6 0xce00085910066) (w 0x8201ac02f0095 0x39431840218066 0x242c88177033e 0x840008be70246))) (q (q (w 0xadc41b402180de 0x401a40458f5e 0x12e0008008806b 0x1363d182b70fcd) (w 0x1edc4518019116d 0x1b3c47683df03fa 0x13e62d88d50e1e 0x20ec3d480191091)) (q (w 0x38c0278019907a 0x23544ad86cf0e1e 0x13e0448c5b0d06 0x3bc028c1050f6d) (w 0xc435f8bb080a7 0x4029883b0f52 0x1e1a027c04f0112 0x15ac02740538196)))) (q (q (q (w 0x15e0858f36809f 0x1ebc41b887901de 0x13e000804f00b7 0x1ffc3f987e30029) (w 0x1e8c3f687f1002b 0x24c6da404f809e 0x1762198b7b02d2 0x1ea2028c2b700a1)) (q (w 0x2ec4028883b0d7e 0x15ac5e480e700ba 0x118c02680890002 0x12c0278c63008a) (w 0x13601080351d3e 0x21246c68ab50f91 0x3d340e780a6809f 0x23b417481fd186e))) (q (q (w 0x23543678327009e 0x4dc41c405198b6 0x17e6c680310f92 0x14600080510ede) (w 0x20dc43c876f00ad 0x134010800100a2 0x7f40024051806a 0x1f9c3fa87ff00c3)) (q (w 0x402887e30fe6 0x318a010c0350042 0x2c026802108d2 0x53c004402180de) (w 0x17cc4d340358002 0x39c5bd8c310c5e 0x22745e482f1025e 0xd4631804b131a)))))) (q (q (q (q (q (w 0x284440404d8002 0x21d4022887d029e 0x13674f8001009a 0x1ecc3da80370f81) (w 0x2ec407780f50282 0x39c0718b7b0032 0x1b5c353812f0176 0x3cdc44e8bc90e2a)) (q (w 0x6600080891d46 0x3bc00282450a09 0x20343d788371106 0x2a54631801910ee) (w 0x13474f80010012 0x4e413e81c48033 0x1edc3dc898d0d4a 0x3cc07780f50f6a))) (q (q (w 0x22401080191792 0xd674f803518c6 0xc441c811b0a09 0x22401a87a91076) (w 0x402d8e9f0002 0x1201ac0191d3e 0x1ee479b86a70076 0x35fc3da87a50f82)) (q (w 0x2f2407980ef01ea 0x20e201bc0890002 0x1ea441d80310d7e 0x1201bc001006e) (w 0x20dc6b18883008a 0xd401b8877101a 0x6474f80210002 0xadc67d806a8033)))) (q (q (q (w 0x400487a30fce 0x5400c87f11d3e 0x1e8c3f887ed1d3e 0x1dbc5e440158032) (w 0xd6000805f0033 0x1e3400484131c8d 0xd600a8001006a 0xde0188d8d0269)) (q (w 0x643c68c3f0261 0x540108001006e 0x1cf200cc00b006a 0xe2010c7f9031e) (w 0x1ffc6a187810602 0x2c3f387a30042 0x1d403780150032 0x228415b8004802b))) (q (q (w 0x22543d9883b07be 0xd7a00cc001102a 0x27cc60b8021812a 0xd60008ddf07fa) (w 0x227a01bc0150096 0x1bc00980a90146 0x1fc201cc001169e 0xee5a7803900d6)) (q (w 0x44f980211a4d 0x12f401d89b28043 0x1bc5a78c63006e 0xee00a804b0042) (w 0xec539898f0745 0xd5401089510132 0xee0258015006e 0x169c01e8b570051))))) (q (q (q (q (w 0x27cc140808d0866 0xec28f89ed01f2 0xdc00a80010096 0x2d3c025403786a6) (w 0x10cc577403b802a 0xac0978ae8807b 0x10c6d480dd122e 0x23400083950156)) (q (w 0xac1ff87988057 0xe5405580431b52 0xae00a808d0002 0xe54055803d0085) (w 0x540468001006e 0xf9452c89008087 0x2f0c1ab8d150712 0x23400085a70052))) (q (q (w 0x5402180458a3e 0x7ac33240438076 0x16540558da903de 0x404683951e56) (w 0xec00a8043008a 0x11602b87b68087 0x13607780d50c89 0x18a4041807d01f9)) (q (w 0xadc6a185050d0e 0x11600080450002 0x1bc022804d1761 0x29946828c7a808b) (w 0x14a028c0010166 0x2eec4018029010a 0x1e2c70580510a3e 0x403780450f0e)))) (q (q (q (w 0xec0258043006e 0xadc0304043802a 0x1e8c3f387f50ffe 0xdc02187e30fe6) (w 0xee000806f0076 0x5405280390095 0x1ec07f40398002 0x10ac01184808087)) (q (w 0x14140738ac313d6 0x23ec38780090086 0x40378a1b06aa 0x5401d80370072) (w 0x186c669843c8047 0x36cc0ad8a2d000a 0x1ff43ff85a911f6 0x1f8c3f987e704ca))) (q (q (w 0x318c01b852d0046 0x8e000806f0076 0xac01cc03d1815 0x2340188395005a) (w 0xae00a800100de 0x4679b80110a09 0x21242828079015d 0x200441e8839108e)) (q (w 0x318c01b802b0022 0x23f2008c06f0076 0xc4219876f0f5a 0x7a015c0e700de) (w 0x242417f81950282 0x3a40578f37131a 0x1ea441f88471092 0x2ec40268801107a))))))))) (q (q (q (q (q (q (w 0xdc2b580110056 0x1bc01d802318c6 0x20e2008c001002a 0xa9c00c801f9c66) (w 0x141403d82450122 0x1bc79b86bb045a 0x1ed43d281088057 0x407780f30272)) (q (w 0x13c3af8018805b 0xac5d8802d1092 0x2fc47d898d0d9e 0x318c01b80110a3e) (w 0x54037803b0046 0x1f8c00240118002 0x163f380010fe6 0x563fa87ff03fa))) (q (q (w 0x318c01180110fce 0x2c01b806f0076 0x42c43c401180ea 0x660008f371792) (w 0x169c01780cd0051 0x8e000851d0866 0x172015c4710021 0x334605810708ca)) (q (w 0x4400084330136 0x8e025802b0046 0xe54055808d0071 0xac02580230002) (w 0x7e00f883a8047 0x12c01a80330095 0x220c784861c805b 0x1bb44bb8e8710ea)))) (q (q (q (w 0x7e415486b70d66 0x9242c4855918ee 0x23241bd85d7001a 0x36455680670baa) (w 0x302c1a0845d003a 0xbc07c80e70a86 0x428e80f700aa 0xac016804b0046)) (q (w 0x4c0168023003e 0x20a2006c0010a3a 0x225c45b88790006 0x422001c8a31036) (w 0x1dac490852703ba 0x3cc001801383fa 0x644c687150d6a 0x10415c8ea309e2))) (q (q (w 0x5ec42440038002 0x20f441d8847106e 0xb401180031002 0x42001c02b001a) (w 0xe001804b161a 0x1f9c77e8b3f0029 0x4016802b0006 0x11ac008400380de)) (q (w 0x360a001c003001b 0x2c00140158572 0x25419d89a68007 0x269a00ec001011e) (w 0x7464685d101c2 0x7602580010866 0x2f242828e4f199d 0x269a011c4f10d6a))))) (q (q (q (q (w 0x119414888910232 0xac14480010022 0x4025801d1862 0x860108e90805b) (w 0x1f2402c8465134d 0x8469288370976 0xc42080010022 0xb441d801d1072)) (q (w 0x2274013401d8096 0x8c50a812f008e 0x8600e802b0002 0x4010813d12ad) (w 0x8600080310022 0x946218b471ced 0x23ec38786cf15a2 0xae407a80f30dda))) (q (q (w 0x963bb895b01c6 0x220c43b8655035d 0x65401288731e12 0x256c47d86cf01c6) (w 0x44a012c0f50eee 0x1fa012c0250112 0x22644428875000e 0x9444a88151142)) (q (w 0x197c01180f50082 0x23ec75189770d9e 0x4296802b1b66 0x1e001801d0042) (w 0x1e2c3c88e191dc5 0x1b45618437001e 0x1c1aa846512ce 0x12c000802b0022)))) (q (q (q (w 0x8400f801d0042 0x1ae462d4007803a 0x2854024810c801f 0x542ae401d81ce) (w 0x6e2007c089001e 0x4bc2a68bc10c4a 0x15741528a530596 0x3c7278d631102)) (q (w 0x92459c85d713da 0xc28f80010b4e 0x169c4f68433003a 0x81c001851f0002) (w 0xa2007c0070056 0x169c007808d007e 0x147c00880010866 0x40188003000e))) (q (q (w 0xc28f8001017e 0x2202007c02b000e 0x22ac415889107e2 0x42426040118522) (w 0x20541ef889f1242 0x640798011112a 0x13c435a88fb0d9e 0xa0400440118002)) (q (w 0xc00080110013 0x46007802b000e 0x14141bf8101002d 0x20046928837032a) (w 0x243bb86ed107a 0x20fc41c88410002 0x4441d8ea30cbe 0x2600780070006)))))) (q (q (q (w 0x4a008cccf0a09 0x3cc00d86b50002 0x10415c84c10022 0x13c435a88fb0d9e) (w 0xac003800f0012 0x60078009003e 0x1e3fe8efd0141 0x28b40ad861b1e35)) (q (w 0x36cc47d81fd0482 0x1f9c3ff80050b52 0xc3fb87fd1dfa 0xac00087f1000e) (w 0x1d4006800b00de 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h107 h108 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,Z937,Z2045,(R Z3015 u114 114)⟩,⟨⟨(R u23 Z316 23),Z4112,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u18 Z1299 18),(R u108 Z2275 108),Z3463⟩,⟨Z543,(R u32 Z1516 32),(R Z2458 u44 44),Z3735⟩,⟨Z719,Z1867,(R Z2749 u119 119),(R Z3897 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z1038 23),Z2074,(R Z3200 u61 61)⟩,⟨⟨(R Z352 u87 87),Z4140,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1355,(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨(R u108 Z601 108),(R u32 Z1618 32),(R (R Z2538 u97 97) u114 114),Z3784⟩,⟨(R u95 Z762 95),(R Z1901 u97 97),Z2795,Z3918⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u24 (R u23 Z1130 23) 24),(R u34 Z2125 34),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z423 1),(R Z4162 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1413 32),Z2354,Z3591⟩,⟨Z633,Z1746,Z2636,Z3810⟩,⟨Z805,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1265,(R u108 (R u107 Z2250 107) 108),Z3339⟩,⟨Z497,(R u95 Z1475 95),Z2375,Z3639⟩,⟨Z660,(R u34 Z1800 34),Z2691,Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,Z2977,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,Z2052,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R u23 Z320 23),Z4127,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u82 Z1316 82),Z2285,Z3488⟩,⟨(R u107 Z548 107),Z1534,(R u108 Z2472 108),Z3741⟩,⟨Z723,Z1880,Z2753,(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,(R u107 Z2091 107),Z3223⟩,⟨⟨(R Z400 u88 88),Z4147,(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3553⟩,⟨(R u108 Z609 108),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨Z777,(R u34 Z1906 34),(R Z2805 u114 114),Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4049,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,(R u98 Z2151 98),Z3318⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1429,Z2359,Z3596⟩,⟨Z640,(R Z1770 u43 43),(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨Z812,(R u98 Z1950 98),Z2948,Z3944⟩⟩,⟨⟨⟨Z275,Z4093,Z275,Z275⟩,Z1274,(R u108 (R u107 Z2255 107) 108),Z3427⟩,⟨Z513,(R u95 Z1484 95),Z2379,Z3670⟩,⟨Z669,(R u108 (R u98 Z1827 98) 108),(R Z2699 u114 114),Z3874⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z2009 u111 111) u119 119),Z2990,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3997,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),Z2056,(R u108 Z3111 108)⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3495⟩,⟨(R u107 Z557 107),Z1546,(R (R Z2485 u111 111) u128 128),Z3759⟩,⟨Z735,Z1887,Z2781,(R Z3909 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1070 u87 87),Z2100,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z404 u88 88),(R Z4154 u56 56),(R Z404 u88 88),(R Z404 u88 88)⟩,(R Z1391 u123 123),Z2335,Z3572⟩,⟨Z619,(R u34 Z1714 34),Z2598,Z3799⟩,⟨(R u32 Z783 32),(R u34 Z1916 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1245,(R u98 Z2160 98),Z3324⟩,⟨(R u65 Z447 65),Z1452,Z2364,Z3615⟩,⟨Z648,(R u107 Z1780 107),(R (R Z2670 u20 20) u56 56),Z3837⟩,⟨Z821,Z1962,(R (R Z2961 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨Z287,Z4101,Z287,Z287⟩,Z1283,(R u108 (R u107 Z2259 107) 108),Z3441⟩,⟨Z520,Z1500,(R u63 Z2390 63),Z3688⟩,⟨Z694,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u82 Z906 82),Z2016,Z2995,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z2061,Z3194⟩,⟨⟨(R Z347 u87 87),Z4136,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1341,Z2311,Z3505⟩,⟨(R Z588 u44 44),(R u127 (R u95 Z1595 95) 127),Z2512,Z3764⟩,⟨Z752,Z1894,Z2788,(R (R Z3914 u8 8) u56 56)⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,(R u82 Z1119 82),Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z411 1),(R Z4158 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1401 32),Z2343,Z3578⟩,⟨Z628,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨Z790,(R u98 Z1936 98),Z2920,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4061 u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,(R u108 (R u107 Z2200 107) 108),Z3331⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),Z2369,Z3620⟩,⟨Z653,Z1791,Z2680,Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u55 55),Z2966,Z3956⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4108,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1288,(R u108 Z2266 108),Z3456⟩,⟨(R Z536 u43 43),Z1507,(R u63 Z2402 63),Z3703⟩,⟨Z705,(R u98 Z1841 98),Z2736,Z3885⟩,⟨Z917,Z2041,Z3003,(R Z3977 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3984,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z941 u20 20),Z2046,(R Z3016 u114 114)⟩,⟨⟨(R u23 Z317 23),Z4113,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1303 18),Z2276,Z3464⟩,⟨Z544,(R Z1525 u22 22),Z2459,Z3737⟩,⟨Z720,Z1868,(R (R Z2750 u119 119) u125 125),(R Z3898 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4009 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1039 23),Z2083,(R Z3201 u61 61)⟩,⟨⟨Z380,Z4141,Z380,Z380⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨Z605,(R u32 (R u24 Z1620 24) 32),(R (R Z2539 u97 97) u114 114),Z3786⟩,⟨(R u95 Z764 95),(R Z1903 u97 97),Z2799,Z3919⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4046 u56 56),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u24 (R u23 Z1132 23) 24),(R u34 Z2134 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u1 Z424 1),(R Z4163 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1418 u20 20),Z2356,Z3593⟩,⟨Z634,Z1752,(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨Z807,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1267,(R u108 (R u107 Z2252 107) 108),Z3341⟩,⟨Z498,(R u95 Z1476 95),Z2376,Z3641⟩,⟨Z663,(R u34 Z1802 34),Z2692,Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),Z2978,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3991,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z2053,(R Z3093 u59 59)⟩,⟨⟨Z328,Z4128,Z328,Z328⟩,(R u82 Z1319 82),Z2294,Z3489⟩,⟨(R u107 Z551 107),Z1535,(R u108 Z2474 108),Z3745⟩,⟨Z724,Z1881,Z2761,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,(R u107 Z2093 107),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R u95 Z1379 95),Z2331,Z3559⟩,⟨(R u108 Z611 108),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨Z778,(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1236,(R u108 (R u98 Z2154 98) 108),Z3319⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1441 u96 96),Z2361,Z3602⟩,⟨Z643,(R u107 Z1777 107),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨Z814,Z1955,Z2958,Z3945⟩⟩,⟨⟨⟨Z276,(R Z4095 u56 56),Z276,Z276⟩,Z1277,(R u108 (R u107 Z2256 107) 108),Z3434⟩,⟨Z515,(R u95 Z1485 95),Z2380,Z3680⟩,⟨Z670,(R u98 Z1828 98),Z2700,Z3875⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),Z2991,Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u82 Z1000 82),Z2057,(R u108 Z3117 108)⟩,⟨⟨Z335,Z4132,Z335,Z335⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3496⟩,⟨(R u107 Z558 107),(R Z1547 u96 96),Z2488,Z3760⟩,⟨(R Z747 u31 31),Z1888,Z2782,(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1071 u87 87),(R u107 Z2102 107),(R Z3228 u125 125)⟩,⟨⟨(R Z405 u88 88),Z4155,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1394,Z2339,Z3574⟩,⟨Z620,(R u34 Z1724 34),Z2610,Z3800⟩,⟨Z784,(R u34 Z1922 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1247,(R u98 Z2161 98),Z3325⟩,⟨(R u65 Z449 65),Z1453,Z2365,Z3616⟩,⟨Z650,(R u107 Z1781 107),(R (R Z2673 u20 20) u56 56),Z3847⟩,⟨(R Z826 u96 96),Z1969,(R Z2963 u125 125),Z3952⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,Z1285,(R u108 Z2261 108),Z3445⟩,⟨Z524,(R u32 Z1501 32),(R u63 Z2392 63),Z3689⟩,⟨Z695,(R u98 Z1838 98),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R u82 Z907 82),(R (R Z2034 u8 8) u56 56),Z2997,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1021 u88 88),Z2062,Z3195⟩,⟨⟨(R Z349 u87 87),(R Z4137 u56 56),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1343,Z2320,Z3517⟩,⟨(R Z590 u44 44),(R u127 (R u95 Z1598 95) 127),Z2513,Z3765⟩,⟨(R u95 Z753 95),Z1898,Z2789,(R Z3915 u8 8)⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R u82 Z1120 82),(R Z2115 u97 97),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1404,Z2344,Z3579⟩,⟨Z630,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R u32 Z793 32),(R u98 Z1937 98),Z2922,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1256,(R u108 (R u107 Z2205 107) 108),Z3333⟩,⟨Z478,(R (R Z1471 u31 31) u61 61),Z2370,Z3632⟩,⟨Z654,(R u107 Z1792 107),Z2681,Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u55 55),Z2968,(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z300,Z4109,Z300,Z300⟩,(R u18 Z1290 18),(R u108 Z2267 108),Z3458⟩,⟨Z539,Z1510,Z2435,Z3704⟩,⟨Z707,Z1852,Z2745,Z3886⟩,⟨(R u23 Z934 23),Z2042,Z3004,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3985,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,Z2047,(R Z3017 u114 114)⟩,⟨⟨Z318,Z4124,Z318,Z318⟩,(R u18 Z1305 18),Z2281,Z3465⟩,⟨(R u107 Z545 107),Z1532,(R Z2460 u44 44),Z3738⟩,⟨Z721,Z1875,(R Z2751 u125 125),(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4010 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R Z2086 u43 43),Z3220⟩,⟨⟨Z383,Z4143,Z383,Z383⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨(R u108 Z606 108),(R u32 (R u24 Z1623 24) 32),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u95 Z767 95),(R Z1904 u97 97),(R Z2802 u114 114),Z3920⟩⟩,⟨⟨⟨Z194,Z4047,Z194,Z194⟩,(R u24 (R u23 Z1135 23) 24),(R u108 (R u98 Z2145 98) 108),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u1 Z426 1),(R Z4164 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1424,Z2357,Z3594⟩,⟨Z637,Z1765,(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨Z808,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨Z244,Z4085,Z244,Z244⟩,Z1268,(R u108 (R u107 Z2253 107) 108),Z3372⟩,⟨(R Z509 u66 66),Z1478,Z2377,Z3644⟩,⟨Z664,(R u34 Z1811 34),(R Z2696 u114 114),Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2006 u111 111),Z2981,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z964 u87 87),Z2054,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z330,(R Z4129 u56 56),Z330,Z330⟩,(R u82 Z1323 82),(R Z2297 u61 61),Z3491⟩,⟨(R u107 Z554 107),Z1536,Z2476,Z3756⟩,⟨Z725,Z1882,(R (R Z2776 u22 22) u56 56),(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,(R u107 Z2094 107),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z402 u88 88),Z4151,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1381,Z2332,Z3560⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z2594,Z3793⟩,⟨(R u32 Z780 32),(R u34 Z1911 34),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,(R u108 (R u98 Z2157 98) 108),Z3321⟩,⟨(R u65 Z443 65),(R Z1446 u96 96),Z2362,Z3613⟩,⟨Z645,Z1778,Z2647,Z3833⟩,⟨Z816,Z1958,(R (R Z2959 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨Z277,Z4097,Z277,Z277⟩,Z1280,(R u108 (R u107 Z2257 107) 108),Z3437⟩,⟨Z517,(R u95 Z1487 95),Z2381,Z3684⟩,⟨Z671,(R u98 Z1829 98),Z2710,Z3879⟩,⟨(R u82 Z902 82),Z2011,Z2992,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3999,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),Z2058,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z341,Z4133,Z341,Z341⟩,(R u82 Z1332 82),Z2307,Z3498⟩,⟨Z559,(R Z1548 u96 96),Z2499,Z3762⟩,⟨(R Z748 u31 31),Z1892,Z2783,(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,(R u82 Z1107 82),(R u107 Z2103 107),(R Z3229 u128 128)⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R u32 Z1395 32),Z2341,Z3575⟩,⟨Z621,(R u34 Z1726 34),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u32 Z787 32),(R u34 Z1924 34),(R (R Z2911 u88 88) u128 128),Z3932⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1248,(R u98 Z2163 98),Z3327⟩,⟨(R u65 Z450 65),Z1464,Z2367,Z3618⟩,⟨Z651,(R u107 Z1789 107),Z2678,Z3848⟩,⟨(R Z828 u96 96),Z1971,(R (R Z2964 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z289,Z4105,Z289,Z289⟩,Z1286,(R u108 Z2262 108),Z3447⟩,⟨Z529,(R u32 Z1503 32),(R u63 Z2396 63),Z3692⟩,⟨Z697,(R u108 (R u98 Z1839 98) 108),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R u82 Z910 82),Z2039,Z2998,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2064,(R Z3198 u61 61)⟩,⟨⟨(R Z350 u87 87),Z4138,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1344,(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨Z593,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2525,Z3773⟩,⟨(R u95 Z756 95),(R Z1899 u97 97),Z2793,(R Z3916 u8 8)⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R u82 Z1121 82),Z2117,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z420 1),Z4160,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1406 32),Z2345,Z3582⟩,⟨Z631,(R u98 Z1739 98),Z2623,Z3808⟩,⟨(R u32 Z796 32),(R u98 Z1938 98),Z2932,Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,(R u107 Z2211 107),Z3335⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),Z2371,Z3635⟩,⟨Z657,(R Z1795 u97 97),Z2682,Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u55 55),Z2969,Z3958⟩⟩,⟨⟨⟨(R u23 Z314 23),(R Z4110 u56 56),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u18 Z1293 18),(R u108 Z2268 108),Z3460⟩,⟨Z541,(R u32 Z1512 32),Z2450,Z3706⟩,⟨Z717,Z1854,(R (R Z2747 u119 119) u125 125),(R Z3895 u8 8)⟩,⟨(R u23 Z935 23),Z2043,Z3010,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2051,Z3071⟩,⟨⟨(R u23 Z319 23),Z4125,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u18 Z1306 18),Z2283,Z3467⟩,⟨(R u107 Z547 107),Z1533,(R Z2461 u44 44),Z3739⟩,⟨Z722,Z1877,(R (R Z2752 u119 119) u125 125),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1048 u22 22),(R Z2088 u43 43),Z3222⟩,⟨⟨Z386,(R Z4145 u56 56),Z386,Z386⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3543⟩,⟨(R u108 Z607 108),(R u32 (R Z1629 u31 31) 32),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R Z772 u111 111),Z1905,(R Z2804 u114 114),Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2148 98),Z3317⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1428,Z2358,Z3595⟩,⟨Z638,(R Z1768 u43 43),(R Z2644 u123 123),Z3817⟩,⟨Z810,(R u98 Z1949 98),Z2946,Z3942⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z4091,(R (R (R Z270 u2 2) u8 8) u22 22),(R (R (R Z270 u2 2) u8 8) u22 22)⟩,Z1271,(R u108 (R u107 Z2254 107) 108),Z3424⟩,⟨Z512,Z1479,Z2378,Z3668⟩,⟨Z665,(R u98 Z1826 98),(R Z2697 u114 114),Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),Z2989,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u87 87),Z2055,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z331,Z4130,Z331,Z331⟩,(R u82 Z1325 82),(R Z2299 u61 61),Z3493⟩,⟨(R u107 Z556 107),Z1545,(R u108 Z2479 108),Z3758⟩,⟨Z729,Z1886,(R (R Z2779 u22 22) u56 56),(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,Z2096,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z403 u88 88),Z4153,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u95 Z1384 95),Z2333,Z3561⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z2597,Z3794⟩,⟨Z781,(R u34 Z1912 34),(R (R Z2908 u88 88) u119 119),Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4055,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,(R u108 (R u98 Z2158 98) 108),Z3323⟩,⟨(R u65 Z446 65),Z1447,Z2363,Z3614⟩,⟨Z646,Z1779,Z2655,Z3835⟩,⟨Z818,Z1959,(R (R Z2960 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨Z282,Z4099,Z282,Z282⟩,Z1282,(R u108 (R u107 Z2258 107) 108),Z3439⟩,⟨Z518,(R Z1498 u125 125),(R u63 Z2385 63),Z3686⟩,⟨Z690,(R u108 (R u98 Z1836 98) 108),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u82 Z903 82),Z2013,Z2994,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4000,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),Z2059,Z3177⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,(R u82 Z1334 82),Z2309,Z3500⟩,⟨Z565,(R u127 (R u95 Z1592 95) 127),Z2511,Z3763⟩,⟨(R Z749 u31 31),Z1893,Z2787,(R Z3913 u8 8)⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,(R u82 Z1109 82),(R u107 Z2106 107),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1400 32),Z2342,Z3577⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u32 Z789 32),(R u98 Z1932 98),Z2912,Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1251,(R u108 (R u107 Z2198 107) 108),Z3328⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),Z2368,Z3619⟩,⟨Z652,(R u107 Z1790 107),Z2679,Z3849⟩,⟨Z830,(R Z1979 u55 55),Z2965,Z3955⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,Z1287,(R u108 Z2265 108),Z3452⟩,⟨(R Z534 u43 43),(R u32 Z1504 32),(R u63 Z2398 63),Z3697⟩,⟨Z700,(R u108 (R u98 Z1840 98) 108),Z2732,Z3884⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2040,Z3001,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1037 23),Z2070,(R Z3199 u61 61)⟩,⟨⟨(R Z351 u87 87),Z4139,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1349,(R Z2324 u111 111),Z3536⟩,⟨(R u108 Z600 108),(R u32 (R u24 Z1617 24) 32),(R (R Z2537 u97 97) u114 114),Z3774⟩,⟨(R u95 Z758 95),(R Z1900 u97 97),Z2794,(R Z3917 u8 8)⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,(R Z1126 u88 88),(R u34 Z2122 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u1 Z421 1),Z4161,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1407 32),Z2349,Z3589⟩,⟨Z632,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2624,Z3809⟩,⟨Z804,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1260,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3337⟩,⟨Z492,(R u95 Z1474 95),Z2374,Z3637⟩,⟨Z659,Z1799,Z2690,Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,Z2972,Z3959⟩⟩,⟨⟨⟨Z315,Z4111,Z315,Z315⟩,(R u18 Z1297 18),(R u108 Z2269 108),Z3462⟩,⟨(R u107 Z542 107),(R u32 Z1513 32),(R Z2456 u44 44),Z3733⟩,⟨Z718,Z1866,(R (R Z2748 u119 119) u125 125),(R Z3896 u8 8)⟩,⟨(R u23 Z936 23),Z2044,(R Z3013 u114 114),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
