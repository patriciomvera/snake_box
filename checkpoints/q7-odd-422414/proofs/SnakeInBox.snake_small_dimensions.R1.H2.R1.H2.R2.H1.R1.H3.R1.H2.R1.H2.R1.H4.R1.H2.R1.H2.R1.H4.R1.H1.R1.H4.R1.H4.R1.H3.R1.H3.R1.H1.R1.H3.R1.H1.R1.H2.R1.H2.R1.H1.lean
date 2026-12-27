import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 4353710854812276670486) (lf 130307900334251) (lf 17314168838)) (node (lf 14429659287) (lf 4228243487) (lf 545000433883349048) (lf 14429659287)) (node (lf 2214830105) (lf 114363102478478) (lf 83572547584016) (lf 2214830105)) (node (lf 61026184060943) (lf 977398781112287384) (lf 136351656640566) (lf 61026184060943))) (node (node (lf 43433863553039) (lf 8120639529) (lf 7584211051) (lf 43433863553039)) (node (lf 7969822190145161576584) (lf 118211393167559) (lf 8255332411) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 63228026216531) (lf 113259898847256) (lf 56628540203047)) (node (lf 3288719401) (lf 6241869901) (lf 133054732320846) (lf 3288719401))) (node (node (lf 114908697059465) (lf 4501284810151336230954) (lf 16174948529) (lf 114908697059465)) (node (lf 12550660251) (lf 14564270217) (lf 909375) (lf 12550660251)) (node (lf 15637815465) (lf 14832804051) (lf 131951865233436) (lf 15637815465)) (node (lf 1466419) (lf 194620672491619) (lf 1917034) (lf 1466419))) (node (node (lf 1728691) (lf 499771) (lf 136905641320629) (lf 1728691)) (node (lf 3468267126628559306766) (lf 15906480331) (lf 3326251) (lf 3468267126628559306766)) (node (lf 128655344107691) (lf 118211661586583) (lf 117659421818926) (lf 128655344107691)) (node (lf 4094107701) (lf 127558852591782) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 92919001391241) (lf 101167352135846) (lf 129758144512170) (lf 92919001391241)) (node (lf 12282224791) (lf 34088887451680) (lf 16712114361) (lf 12282224791)) (node (lf 88521357631633) (lf 62127843434513) (lf 102264245534736) (lf 88521357631633)) (node (lf 4058562945784431820814) (lf 4501428942933745877066) (lf 1523770) (lf 4058562945784431820814))) (node (node (lf 43433863667727) (lf 101717107875993) (lf 7449960551) (lf 43433863667727)) (node (lf 50029859676187) (lf 117661570236615) (lf 67077994807388) (lf 50029859676187)) (node (lf 127005875314855) (lf 14430150867) (lf 126454038577176) (lf 127005875314855)) (node (lf 7583703085) (lf 121510666338508) (lf 126458199326806) (lf 7583703085))) (node (node (lf 7674638256168252850316) (lf 103916399648939) (lf 64329148424243) (lf 7674638256168252850316)) (node (lf 121506840682651) (lf 50033081278475) (lf 2031856) (lf 121506840682651)) (node (lf 1400875) (lf 14564368533) (lf 102265185058846) (lf 1400875)) (node (lf 1378164162030895155) (lf 16242229475) (lf 128658296356966) (lf 1378164162030895155))) (node (node (lf 99516339658901) (lf 103916399665309) (lf 8121147507) (lf 99516339658901)) (node (lf 88521357615247) (lf 15906611405) (lf 3350935) (lf 88521357615247)) (node (lf 11879686315) (lf 118211594469526) (lf 131953073193006) (lf 11879686315)) (node (lf 12685090997) (lf 136905372803303) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 2885902347) (lf 100617260679318) (lf 1941613) (lf 2885902347)) (node (lf 1253401) (lf 1679561) (lf 136904835801273) (lf 1253401)) (node (lf 88521156264080) (lf 114912858284177) (lf 1179664) (lf 88521156264080)) (node (lf 96218744414351) (lf 121510733439179) (lf 133053390143546) (lf 96218744414351))) (node (node (lf 113811198828687) (lf 1116994424628740264) (lf 7449927727) (lf 113811198828687)) (node (lf 50031738740763) (lf 14027399367) (lf 1007735) (lf 50031738740763)) (node (lf 126456052383911) (lf 133605361377491) (lf 86871887822876) (lf 126456052383911)) (node (lf 97318524526737) (lf 6376087639) (lf 136353804124246) (lf 97318524526737))) (node (node (lf 1269909) (lf 103366643826858) (lf 4501537041969656250418) (lf 1269909)) (node (lf 121508719763613) (lf 129207314784459) (lf 3293443) (lf 121508719763613)) (node (lf 10994520702001000833034) (lf 47834326425623) (lf 1294366) (lf 10994520702001000833034)) (node (lf 12550840499) (lf 4353927054535982366758) (lf 131957099724906) (lf 12550840499))) (node (node (lf 30238650343447) (lf 516155) (lf 7986896999) (lf 30238650343447)) (node (lf 87971601793166) (lf 4058707078566841499718) (lf 3293523) (lf 87971601793166)) (node (lf 12684992653) (lf 66526426882073) (lf 113261912113206) (lf 12684992653)) (node (lf 16443220149) (lf 136904835915945) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1171471) (lf 3825655833) (lf 132507057873069) (lf 1171471)) (node (lf 6789122479188201341064) (lf 1630279) (lf 1007707) (lf 6789122479188201341064)) (node (lf 1482925) (lf 1080978823360118984) (lf 85772107743256) (lf 1482925)) (node (lf 96768768655502) (lf 120960977551514) (lf 1687630) (lf 96768768655502))) (node (node (lf 113261375897743) (lf 1531963) (lf 16175177961) (lf 113261375897743)) (node (lf 120407194837147) (lf 14564335817) (lf 974959) (lf 120407194837147)) (node (lf 12416524455) (lf 1089990970954121427) (lf 117658213859356) (lf 12416524455)) (node (lf 132503030849681) (lf 6376054815) (lf 131956025983066) (lf 132503030849681))) (node (node (lf 1466519) (lf 1548349) (lf 133605831098546) (lf 1466519)) (node (lf 8117414157133615939732) (lf 128657491853515) (lf 3227941) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 4353854988144777674774) (lf 133051511095326) (lf 129205167038635)) (node (lf 133603213631667) (lf 128108608413863) (lf 136355683172466) (lf 133603213631667))) (node (node (lf 47832447049751) (lf 4228341815) (lf 7986798647) (lf 47832447049751)) (node (lf 2214846493) (lf 114912858300615) (lf 3342691) (lf 2214846493)) (node (lf 26941189349415) (lf 119311441666201) (lf 126456051843126) (lf 26941189349415)) (node (lf 65424767508503) (lf 4501501009324950700106) (lf 65424767508503) (lf 65424767508503))))) (node (node (node (node (lf 1543626759) (lf 101717107957927) (lf 130307900137643) (lf 1543626759)) (node (lf 100615985504407) (lf 4094107697) (lf 545000433883217976) (lf 100615985504407)) (node (lf 2214830097) (lf 114363102445710) (lf 85771570872336) (lf 2214830097)) (node (lf 61026049777679) (lf 1117012018828214424) (lf 113262180548666) (lf 61026049777679))) (node (node (lf 25840603750411) (lf 8120639513) (lf 7584211047) (lf 25840603750411)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 8255266907) (lf 7969822190145161560200)) (node (lf 10847144912192706764806) (lf 1522279351986061395) (lf 117657945423896) (lf 10847144912192706764806)) (node (lf 3288719377) (lf 6241869853) (lf 136353267253326) (lf 3288719377))) (node (node (lf 114910844690577) (lf 4501284810151336230938) (lf 1085497268139327664) (lf 114910844690577)) (node (lf 14698143899) (lf 15638012041) (lf 778303) (lf 14698143899)) (node (lf 15637881001) (lf 16443416787) (lf 136349911810076) (lf 15637881001)) (node (lf 32439284441139) (lf 194621209362531) (lf 1966192) (lf 32439284441139))) (node (node (lf 945853788618670228) (lf 4094124061) (lf 134706483601589) (lf 945853788618670228)) (node (lf 3468267126628559273998) (lf 14832771277) (lf 3211569) (lf 3468267126628559273998)) (node (lf 1417261) (lf 118761685926086) (lf 1425454) (lf 1417261)) (node (lf 12416622771) (lf 127008761233574) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 110511187435657) (lf 101167352135830) (lf 1062978719843958954) (lf 110511187435657)) (node (lf 14429708439) (lf 34088887386144) (lf 16712016089) (lf 14429708439)) (node (lf 88521357598865) (lf 132505178595533) (lf 113259361976336) (lf 88521357598865)) (node (lf 4058562945234340462606) (lf 4501428942933745877018) (lf 126456320278586) (lf 4058562945234340462606))) (node (node (lf 96217938927759) (lf 136901614297257) (lf 7449960527) (lf 96217938927759)) (node (lf 50031738724379) (lf 126457663258823) (lf 67077994807356) (lf 50031738724379)) (node (lf 127005875364007) (lf 133605361361107) (lf 128653061865496) (lf 127005875364007)) (node (lf 7583703081) (lf 121510666338460) (lf 128657222615126) (lf 7583703081))) (node (node (lf 7674638256168252850312) (lf 103916399583387) (lf 4501537042520553046098) (lf 7674638256168252850312)) (node (lf 121508719730843) (lf 58829979607051) (lf 3162371) (lf 121508719730843)) (node (lf 32438747504683) (lf 16443482325) (lf 113260301500446) (lf 32438747504683)) (node (lf 102816619602099) (lf 16242262243) (lf 131956831289446) (lf 102816619602099))) (node (node (lf 117108525703317) (lf 103916399599773) (lf 8121147495) (lf 117108525703317)) (node (lf 88521357582479) (lf 8707854109071898132620) (lf 3178821) (lf 88521357582479)) (node (lf 12684992683) (lf 1777753) (lf 133052584837166) (lf 12684992683)) (node (lf 12416622741) (lf 132506789404873) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 95118293082253) (lf 1515577) (lf 7584194667) (lf 95118293082253)) (node (lf 119307817394327) (lf 1745097) (lf 1121530463204868280) (lf 119307817394327)) (node (lf 160532187676712) (lf 132505178595473) (lf 126453501706256) (lf 160532187676712)) (node (lf 792729753094504590) (lf 120960977617098) (lf 136351925076026) (lf 792729753094504590))) (node (node (lf 95668115996815) (lf 1116994424628740248) (lf 7449731119) (lf 95668115996815)) (node (lf 50031738707979) (lf 14564270279) (lf 1007727) (lf 50031738707979)) (node (lf 3825541159) (lf 14698602707) (lf 100066027552796) (lf 3825541159)) (node (lf 132503030849709) (lf 6376087631) (lf 1785946) (lf 132503030849709))) (node (node (lf 1466517) (lf 103366643826842) (lf 134156727894226) (lf 1466517)) (node (lf 121508719730829) (lf 129207314800843) (lf 3326211) (lf 121508719730829)) (node (lf 10994736874783114616842) (lf 65426781003799) (lf 126454441230366) (lf 10994736874783114616842)) (node (lf 133603213615283) (lf 4353927053985891008550) (lf 133056611369066) (lf 133603213615283))) (node (node (lf 47830836387863) (lf 516151) (lf 7986896983) (lf 47830836387863)) (node (lf 87971601760398) (lf 4058707078566841499662) (lf 3342675) (lf 87971601760398)) (node (lf 15906349229) (lf 136903762043093) (lf 117659958689846) (lf 15906349229)) (node (lf 9002857885867424759956) (lf 1117024664621220008) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 17043571204103) (lf 8120639543) (lf 130307900154029) (lf 17043571204103)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 1007675) (lf 7969714099905612644488)) (node (lf 12081004712) (lf 941365585509941392) (lf 86871619387416) (lf 12081004712)) (node (lf 96218677297294) (lf 120410617757850) (lf 126457662455886) (lf 96218677297294))) (node (node (lf 1187857) (lf 33539064422427) (lf 16175177937) (lf 1187857)) (node (lf 12550643867) (lf 15638077641) (lf 974943) (lf 12550643867)) (node (lf 11342766217) (lf 5973385299) (lf 1277980) (lf 11342766217)) (node (lf 132503030833297) (lf 6375989279) (lf 133055537627226) (lf 132503030833297))) (node (node (lf 1728663) (lf 4094124085) (lf 2007157) (lf 1728663)) (node (lf 8117414157133615890572) (lf 128657491869899) (lf 3309861) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 4353854987594686316566) (lf 136350046027806) (lf 129205167055019)) (node (lf 16308953267) (lf 127008828350631) (lf 16308953267) (lf 16308953267))) (node (node (lf 47832446984199) (lf 4228341791) (lf 7986667575) (lf 47832446984199)) (node (lf 18144022437905) (lf 114912858300559) (lf 3252619) (lf 18144022437905)) (node (lf 26941189349391) (lf 136903762043033) (lf 128655075131446) (lf 26941189349391)) (node (lf 4353710855362368127014) (lf 4501501009324950700074) (lf 4353710855362368127014) (lf 4353710855362368127014))))) (node (node (node (node (lf 2617368583) (lf 101717107859607) (lf 129207851638955) (lf 2617368583)) (node (lf 118208171548823) (lf 4094107681) (lf 545000433077911608) (lf 118208171548823)) (node (lf 2214797329) (lf 113813011087502) (lf 86871082516496) (lf 2214797329)) (node (lf 4058562945784431853606) (lf 1794139) (lf 117660227125306) (lf 4058562945784431853606))) (node (node (lf 25840603750407) (lf 101717107974297) (lf 7584211023) (lf 25840603750407)) (node (lf 1269787) (lf 127008023060679) (lf 8255266875) (lf 1269787)) (node (lf 100617059377319) (lf 1522279352254496851) (lf 119856968712216) (lf 100617059377319)) (node (lf 7583703087) (lf 121510733455517) (lf 119861129461846) (lf 7583703087))) (node (node (lf 6493974569610265067656) (lf 4501284810151336165402) (lf 1990771) (lf 6493974569610265067656)) (node (lf 120409073901723) (lf 1663051) (lf 549504033107984446) (lf 120409073901723)) (node (lf 15637749897) (lf 14832836821) (lf 95668115193886) (lf 15637749897)) (node (lf 63225878470707) (lf 133606435250403) (lf 1982578) (lf 63225878470707))) (node (node (lf 10537345173) (lf 499757) (lf 134706416484532) (lf 10537345173)) (node (lf 3468267126078467915790) (lf 15906513101) (lf 3162419) (lf 3468267126078467915790)) (node (lf 3288703019) (lf 118761685926038) (lf 126455514972206) (lf 3288703019)) (node (lf 12685058227) (lf 1908841) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 109962438246537) (lf 828762948696850582) (lf 129758144315562) (lf 109962438246537)) (node (lf 14429905047) (lf 34088618950688) (lf 16712016057) (lf 14429905047)) (node (lf 88521223381137) (lf 114912858316945) (lf 117657408552976) (lf 88521223381137)) (node (lf 97318524510351) (lf 4501428942933745811482) (lf 128655343566906) (lf 97318524510351))) (node (node (lf 113810124972175) (lf 136901614297241) (lf 7449960495) (lf 113810124972175)) (node (lf 32437673615371) (lf 126458200129735) (lf 67077994676284) (lf 32437673615371)) (node (lf 100067236446375) (lf 14698586323) (lf 131951596797976) (lf 100067236446375)) (node (lf 7583703057) (lf 121510666272924) (lf 131955757547606) (lf 7583703057))) (node (node (lf 7674638256168252833928) (lf 102816351084699) (lf 4501537042520553046066) (lf 7674638256168252833928)) (node (lf 103914654638229) (lf 120410416455883) (lf 3187075) (lf 103914654638229)) (node (lf 32438747488267) (lf 1761367) (lf 117658348077086) (lf 32438747488267)) (node (lf 12282405043) (lf 1892455) (lf 133056342933606) (lf 12282405043))) (node (node (lf 954862087519273109) (lf 103916332548268) (lf 8121147479) (lf 954862087519273109)) (node (lf 720663361889681550) (lf 1695823) (lf 3293509) (lf 720663361889681550)) (node (lf 15906218155) (lf 66526426882133) (lf 136351119769646) (lf 15906218155)) (node (lf 16443187381) (lf 132506789404841) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 112710479126669) (lf 3825655861) (lf 7584194637) (lf 112710479126669)) (node (lf 119307817394325) (lf 1745101) (lf 1007731) (lf 119307817394325)) (node (lf 1417385) (lf 132505178579089) (lf 128652524994576) (lf 1417385)) (node (lf 96768768688294) (lf 990912328639266970) (lf 117661569302606) (lf 96768768688294))) (node (node (lf 113260302041231) (lf 1116994424628641944) (lf 1974385) (lf 113260302041231)) (node (lf 10671595675) (lf 15638012103) (lf 1007711) (lf 10671595675)) (node (lf 3825606697) (lf 16309215443) (lf 102265050841116) (lf 3825606697)) (node (lf 97318524493969) (lf 6376087583) (lf 126458467762266) (lf 97318524493969))) (node (node (lf 1728661) (lf 103366643761306) (lf 134156727894194) (lf 1728661)) (node (lf 6936696433977169445004) (lf 119860593524939) (lf 3178789) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 4353854988144777773126) (lf 128653464518686) (lf 102816082665643)) (node (lf 16308936883) (lf 128108608643271) (lf 136355146301546) (lf 16308936883))) (node (node (lf 47832447000599) (lf 516143) (lf 7986896951) (lf 47832447000599)) (node (lf 87421510402190) (lf 4058707078566841466894) (lf 3318163) (lf 87421510402190)) (node (lf 8707709976289488486540) (lf 119311441764505) (lf 119858981978166) (lf 8707709976289488486540)) (node (lf 1499191) (lf 1925227) (lf 1499191) (lf 1499191)))) (node (node (node (lf 25840603766799) (lf 66524279136281) (lf 130307833036972) (lf 25840603766799)) (node (lf 7969822190145161576596) (lf 47834057990151) (lf 8255332459) (lf 7969822190145161576596)) (node (lf 1368103) (lf 1080978823225868432) (lf 100065759117336) (lf 1368103)) (node (lf 1450033) (lf 1810525) (lf 128656685744206) (lf 1450033))) (node (node (lf 79724190736521) (lf 67624059232299) (lf 16175145169) (lf 79724190736521)) (node (lf 14698127515) (lf 14027399305) (lf 974911) (lf 14698127515)) (node (lf 15637749927) (lf 6241820755) (lf 126454307012636) (lf 15637749927)) (node (lf 132503030800529) (lf 1859683) (lf 136354072559706) (lf 132503030800529))) (node (node (lf 1466523) (lf 4094124077) (lf 8121131123) (lf 1466523)) (node (lf 1302559) (lf 14027432139) (lf 3162407) (lf 1302559)) (node (lf 102266259734699) (lf 119311441748167) (lf 100067235512366) (lf 102266259734699)) (node (lf 16308986035) (lf 127558852821190) (lf 16308986035) (lf 16308986035))) (node (node (lf 10671562903) (lf 4228309039) (lf 2039929) (lf 10671562903)) (node (lf 2214846489) (lf 113813078204559) (lf 3187075) (lf 2214846489)) (node (lf 61026184060971) (lf 136903762026649) (lf 131953610063926) (lf 61026184060971)) (node (lf 4353710855362368126998) (lf 4501501009324950503466) (lf 4353710855362368126998) (lf 4353710855362368126998))))) (node (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 129758144512202) (lf 2617434119)) (node (lf 118209782161559) (lf 34088887451696) (lf 16712114393) (lf 118209782161559)) (node (lf 88521357631641) (lf 1712209) (lf 100065222246416) (lf 88521357631641)) (node (lf 4058562945784431853582) (lf 51133398278171) (lf 119859250413626) (lf 4058562945784431853582))) (node (node (lf 43432789794823) (lf 136901614297269) (lf 7584210991) (lf 43432789794823)) (node (lf 32437673631771) (lf 127008023109831) (lf 8255135803) (lf 32437673631771)) (node (lf 127005338443943) (lf 133605092925651) (lf 1245208) (lf 127005338443943)) (node (lf 3288702993) (lf 121510733389981) (lf 1753174) (lf 3288702993))) (node (node (lf 7674638247921714299016) (lf 4501284809600976371738) (lf 65428794531891) (lf 7674638247921714299016)) (node (lf 14698373275) (lf 58829979639883) (lf 2040049) (lf 14698373275)) (node (lf 8560118009301034123400) (lf 16443449557) (lf 100066161770526) (lf 8560118009301034123400)) (node (lf 1378164161762459699) (lf 15705358563) (lf 2031736) (lf 1378164161762459699))) (node (node (lf 14295441557) (lf 499741) (lf 136355885252788) (lf 14295441557)) (node (lf 88521357615255) (lf 14027432077) (lf 3309875) (lf 88521357615255)) (node (lf 4094009387) (lf 118761685827734) (lf 128654538260526) (lf 4094009387)) (node (lf 16443154611) (lf 66528037642343) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1812062219) (lf 101167352037526) (lf 129207784521898) (lf 1812062219)) (node (lf 118209782210711) (lf 178126521466952) (lf 16711884985) (lf 118209782210711)) (node (lf 88521290514576) (lf 132505178595529) (lf 119856431841296) (lf 88521290514576)) (node (lf 97318524477583) (lf 4501428942383386017818) (lf 131953878499386) (lf 97318524477583))) (node (node (lf 113811198713999) (lf 136901614280857) (lf 7449927759) (lf 113811198713999)) (node (lf 50029859659787) (lf 5973286983) (lf 67077457805372) (lf 50029859659787)) (node (lf 126455515512999) (lf 16309199059) (lf 136349643374616) (lf 126455515512999)) (node (lf 91882494582086001678942224) (lf 121510263619740) (lf 133055269191766) (lf 91882494582086001678942224))) (node (node (lf 1237141) (lf 846779546229620890) (lf 4501537042520552914994) (lf 1237141)) (node (lf 103914654638221) (lf 129206509478091) (lf 3195139) (lf 103914654638221)) (node (lf 58827831894059) (lf 52232641470487) (lf 119857371365406) (lf 58827831894059)) (node (lf 133602945179827) (lf 4353927054535982596134) (lf 136354877866086) (lf 133602945179827))) (node (node (lf 1237015) (lf 103915929829532) (lf 8121147447) (lf 1237015)) (node (lf 87971601793174) (lf 61028197556239) (lf 3211591) (lf 87971601793174)) (node (lf 12685025453) (lf 66526426882121) (lf 102266795671606) (lf 12685025453)) (node (lf 12685058197) (lf 136904835915977) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 94568470151309) (lf 3825655849) (lf 132507057873101) (lf 94568470151309)) (node (lf 119309428072601) (lf 14228750536) (lf 1007723) (lf 119309428072601)) (node (lf 1482921) (lf 132505178546321) (lf 136349106503696) (lf 1482921)) (node (lf 96768768688270) (lf 120960977617050) (lf 119860592590926) (lf 96768768688270))) (node (node (lf 113261375783055) (lf 1116994424494424216) (lf 62129856946225) (lf 113261375783055)) (node (lf 102815008792731) (lf 13490512009) (lf 1007679) (lf 102815008792731)) (node (lf 11879653543) (lf 16309248211) (lf 113260167282716) (lf 11879653543)) (node (lf 132503030849705) (lf 6376054863) (lf 128657491050586) (lf 132503030849705))) (node (node (lf 1269911) (lf 102816283967642) (lf 134156727763122) (lf 1269911)) (node (lf 8117288054694580748428) (lf 128656686547147) (lf 3195173) (lf 8117288054694580748428)) (node (lf 129204361732267) (lf 4353854988144777773078) (lf 131951999451166) (lf 129204361732267)) (node (lf 12550856883) (lf 128108608643239) (lf 136355548954736) (lf 12550856883))) (node (node (lf 47830836371463) (lf 516127) (lf 7986798679) (lf 47830836371463)) (node (lf 1318945) (lf 4058707078016750108686) (lf 3309923) (lf 1318945)) (node (lf 1433647) (lf 136903762043081) (lf 1490998) (lf 1433647)) (node (lf 65424767508519) (lf 59930565173323) (lf 65424767508519) (lf 65424767508519)))) (node (node (node (lf 43432789811215) (lf 8120639541) (lf 131957301805228) (lf 43432789811215)) (node (lf 7969822186296669536392) (lf 12027736546106405347334) (lf 8255332443) (lf 7969822186296669536392)) (node (lf 30239724199943) (lf 1728595) (lf 102264782405656) (lf 30239724199943)) (node (lf 3288719405) (lf 6241869909) (lf 131955220676686) (lf 3288719405))) (node (node (lf 88520417992841) (lf 32439015923739) (lf 16175145137) (lf 88520417992841)) (node (lf 120409073885339) (lf 15638143177) (lf 909407) (lf 120409073885339)) (node (lf 12416589993) (lf 14564368595) (lf 128653330300956) (lf 12416589993)) (node (lf 1080961228892078224) (lf 63229100089443) (lf 1884262) (lf 1080961228892078224))) (node (node (lf 1728667) (lf 4094124061) (lf 136905641320661) (lf 1728667)) (node (lf 3468267126628559306774) (lf 14832738507) (lf 3244331) (lf 3468267126628559306774)) (node (lf 128654538801323) (lf 119311441649815) (lf 102266258800686) (lf 128654538801323)) (node (lf 3825639475) (lf 127558852821158) (lf 3825639475) (lf 3825639475))) (node (node (lf 12282175639) (lf 4228309023) (lf 545000433883349080) (lf 12282175639)) (node (lf 2214846481) (lf 114363102478534) (lf 3219847) (lf 2214846481)) (node (lf 26941189316623) (lf 1117012018962530504) (lf 133053121708086) (lf 26941189316623)) (node (lf 4353710855362368028694) (lf 4501501008774590709802) (lf 4353710855362368028694) (lf 4353710855362368028694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x176e21184250b35 0xc022eec2b9052d 0x15922efc3050562 0x15a22b2c5cb084e) (w 0x15962b284230862 0x171a2f0c1a30519 0x37a2f1c5bf07ce 0x94a2f2c2770162)) (q (w 0xc3418045e780ae 0x16222f5c02f0bd3 0xf141ee45ed8162 0x17c61bc82968bdf) (w 0x17ce1f3846b08fd 0x17d613a82730ab9 0x38a2fbc2230519 0x4e410545f984ee))) (q (q (w 0x9cc10d81fa8bf7 0x17fe16983928bfb 0xe4a300c13d07e5 0xb742ee46038662) (w 0xa5a303c3030c0b 0x82a304c30d0622 0x842305c07f03b6 0x18360ed845907b6)) (q (w 0x66a307c05d08b1 0x764105461182b6 0x18560ec82508c27 0x3c230bc1a50519) (w 0x94a30cc0f300ae 0x120a30dc1dd0182 0x1bc105461d8426 0xf4c08e82108c3f)))) (q (q (q (w 0x11fe1f2847e8c43 0x188e25184a50b0d 0x189613882730add 0x189e235846d0b51) (w 0x18a621084290b95 0x189c2e784770b61 0x18ae06183968c4f 0x18b62d383b10b65)) (q (w 0x1602317c0b101c1 0x15ca318c46d08f6 0x18c631885b108de 0x15e2303c6070609) (w 0x173a319c46b08de 0x18ce319858108f2 0x4a41f081430411 0x16cc1da85508c6b))) (q (q (w 0x18e607f85108c6f 0x157e13a82710abd 0x71c26a84fd09c9 0x23c07a44e58226) (w 0x18f613082868c77 0x61231fc1ed08cd 0xae41b34641834a 0xf9c24246438562)) (q (w 0xaac18582968c8b 0x4ac1ef46478562 0x192e01880f08c93 0x161a326c2710515) (w 0xa9c17f464f8932 0x17c61ba85f08ca3 0x158a329c3b70b4d 0x195e2cc86558062))))) (q (q (q (q (w 0x19662d1846f0ae1 0x196e2a3847b0a99 0x171a32ec12b0421 0x19862bb865f8436) (w 0x198e2d3846d0b8d 0x12b2332c031032d 0x13ac1474667892a 0x1614236859289d7)) (q (w 0x1534236855a8b0b 0x151c237855a8cd3 0x155c212854a8cd7 0x95402e82508cdb) (w 0x151a338c1550cdf 0x1f4077467384e6 0x154233bc0c10ceb 0xccc1b246798772))) (q (q (w 0x19f60ad840c8cf7 0x3d233fc2730aed 0x11bc2e346818062 0x3ba342c5770d07) (w 0xf1420446878116 0x1a2e06180ee8d13 0xc0a346c3c508b1 0xfb41f0468f8542)) (q (w 0x129c2db4691824e 0x1552311c6230b1a 0x66a349c5570842 0x10ac2aa46958256) (w 0x125426246978a96 0x1a6e133853e8d33 0x151613b82750a89 0x155233cc6790b4d)))) (q (q (q (w 0x170234ec559077e 0x1a862e2869f877e 0x102a351c2810311 0x102e16781570836) (w 0xdd4352c32906c9 0x10a421185d08d4f 0x11dc23885ae8d53 0x1ab60eb820a8d57)) (q (w 0x10b42b446af80fe 0x10842b345698ba2 0x17022b3c569084e 0x1ac62b18569885a) (w 0x1ace29d83a30b65 0x1ad60b581730819 0xc7614982950639 0x8ca35bc2670511))) (q (q (w 0x120a119c235022e 0x714121423586e2 0x162405382630d73 0x15d409085b48d77) (w 0x78c0f482528d7b 0x1b060e282008d7f 0x16ca361c14f0315 0x132a362c5990766)) (q (w 0x44c00084d509fa 0x1b2622e855a8d8f 0x12d4227834f03f9 0xb04006434f8986) (w 0x12fc0d181868d97 0x98c33346cd8986 0x133426580008d9f 0x133615882ac8997)))))) (q (q (q (q (q (w 0x113a368c413095d 0x71412046d388ba 0x8740ff46d58b8a 0xc1426683008daf) (w 0x1b660b48160899b 0xa2a36dc341075d 0x7040fe46dd833a 0x1b8612c82888dbf)) (q (w 0xa32371c11d03fd 0x86c29746e5833a 0xefc1ff46e78432 0x164c0a7856c8dd3) (w 0x1bae10e84828adb 0x91a376c30f052d 0x1bbe26184b5038a 0x14ea378c1210315))) (q (q (w 0x162405a86b30d9e 0xd3a379c6370182 0xb4c2cc434f88ba 0x62237ac6530c5a) (w 0x86c14646f78242 0x16641dd85508df3 0x1bf631b82d30df7 0x65a37fc25f0511)) (q (w 0x7140fd470182b6 0x1c0e00c818683f7 0x1662382c0c30735 0xccc1cd47078ca6) (w 0x12fc3784709818e 0x16c077470b8986 0x1c3e06383968e1b 0x17142c4814f0ddd)))) (q (q (q (w 0x5ac0b781968e23 0x1c5609b81968e27 0x162238bc4bf07a5 0x1d429347198182) (w 0x1c76169839a8e37 0x1202242c3e50909 0x17c1cc471f88b6 0x1b2391c3930e43)) (q (w 0x1c9603181eb0692 0xda41b282b30555 0x1ca615083668e4f 0x8da395c05f06d1) (w 0xcc41cd472d83da 0x17ee2fd812e8e5f 0xa5a398c2a70609 0x190c1b28733868a))) (q (q (w 0xc4180464385c6 0x1cde02b83648e6b 0x30c07a4739872e 0x18aa39ec08b0e77) (w 0x4640df473f85be 0x1d0e22e844a8e83 0x113a3a2c2df072d 0x12ec1e84747838a)) (q (w 0x12d425743d1897e 0x1d2e09683de8e93 0x8423a6c0310609 0x70c363474f8bf6) (w 0x1d460f884668387 0x95a3a9c1d90421 0x116c256475583b2 0xa323acc4570eaf))))) (q (q (q (q (w 0xe8c257475b8986 0x1d7e15982a88ebb 0xeae1d582950759 0x114a1d6c33106c9) (w 0xcac1cb87618696 0x1d8e12f864c8657 0x141a3b2c2d305fd 0x1d141cd4767803a)) (q (w 0xee403980de8e8b 0x1dae0ec84588ed3 0x82a3b6c3db0791 0x984121476f839a) (w 0x11a4262477184f6 0xaec15883e08ee7 0x1dd606282528577 0x125c210841307f1))) (q (q (w 0x1de6058838c8eef 0x128c16380a90719 0x1df616383fe8ef7 0x1dfe0f381f104a1) (w 0x1e0613d80a701bd 0x66a3c1c2a706d1 0x11ac26247158e2a 0x1e1e08580f28f0b)) (q (w 0x3c23c4c1d908a9 0x1b7c22b478b8172 0x9fc03c80de8dbf 0x4a41f683de8f1b) (w 0x1e4609b812e8f1f 0xd923c9c49b0989 0x1641b24795811a 0x1e6624c84c48f2f)))) (q (q (q (w 0x1e6e13180ab0485 0x1baa3b8c0b10ee1 0xaac1b1479d86e2 0x1e8622d84a88f3f) (w 0x8223d1c2ad05fd 0x98412047a5825e 0x2c41c547a784e2 0x1eae14d83548f53)) (q (w 0xf723d6c05b0415 0x18041f147af8552 0x2c4123460187ba 0x11840e78456848f) (w 0xa3e276828e8f63 0x114c22c81e708cd 0x13b6253877883cf 0x101a3bcc05901dd))) (q (q (w 0xa9c1b147b385aa 0x1ede11182888f6b 0x19e23dcc2190519 0x20435347bb8cae) (w 0x17961da85e48d4f 0xd3a31ec2710c79 0x11e438b434f88da 0x9e613c82008e2f)) (q (w 0xe223dec27f03f9 0x11ec26247bf8932 0x134626880008f83 0x2269c4d30001) (w 0x13540894001899e 0x135626b8112899f 0x44a26bc4d90225 0x13f426e411389b6))))))) (q (q (q (q (q (q (w 0x627f800089b3 0x135a26ac4ff09a9 0x13d427844d789f6 0x134627a84d089b7) (w 0x1382147c4f5051d 0x13a426944dd89d2 0x138632987ba89a7 0x1e32274c46f0bf9)) (q (w 0xed427644f18772 0xdbc1b6828e89db 0xdb621484c4851f 0xe2227ac4a30989) (w 0x16c3a744fb858e 0x13fe0b5815e89fb 0x17c2fec25704a6 0x1e3623c84c48ca7))) (q (q (w 0x139a3ddc2610c99 0xb343d144e789a2 0x1f0e05484f08f47 0x11623b0c3410ec1) (w 0x1ef21a1c4550686 0xb1c3bb47bd80f2 0x13d621584f48f8b 0x1dda3e3c2d905fd)) (q (w 0x98c3ae47c9877a 0x1dee1d1877a8ebb 0x115a269c4d309e5 0x11bc26244f3863e) (w 0x1f3607e87688f97 0x76c3e7c0890415 0x1f4e03c80e28fa3 0x22c3eac33506d1)))) (q (q (q (w 0xfdc25447d7854e 0x12b21fbc3890896 0x127c1d187d984ce 0x22407747db88ba) (w 0x1f7e0b6841e8fbb 0xa323f0c1c10c3d 0x88c32247e3820a 0x1eae19087aa8c8b)) (q (w 0x17ca3f2c32d072d 0x127426245f388ba 0x1dce24a87728fcf 0x27a3f4c4210989) (w 0x128426247eb801a 0x10ac16382f08fdb 0x1b3e1d186ce85e3 0x1fbe05483a30715))) (q (q (w 0x13ea27ec06109f9 0x2141b244fb863e 0x1fce02d83628fe3 0xfac1ee47f586ce) (w 0x1fe61e287f7854a 0xf0c19184db09ed 0x136e112820a8647 0x101a3fdc3c503cd)) (q (w 0x2f41cb47fd878a 0x105c16884068fff 0x1ce619887389003 0x1162401c009028d) (w 0xad41ef480583ba 0xb7c3d9480787c6 0x1c3a404c3c50ffa 0x77412b480b8666))))) (q (q (q (q (w 0x82a407c405101b 0x184329481180ba 0x204e0ec82088ca7 0xa2240ac2c705e5) (w 0xe9414b48178426 0xba43ef4819874e 0x54a3efc407081e 0x18120a9c4d709be)) (q (w 0x105c20344d7867e 0xddc1b98296882f 0x206e1f783dc89bf 0x1ebe1ee82b30f5d) (w 0x17761a282e30bb9 0x84240ec3330ffd 0x7c4232481f83ae 0x1eae23887aa9043))) (q (q (w 0x76c411c33708b1 0x209e1718296904b 0x82a414c1d904a5 0x74c22b482b80ae) (w 0x203c22c482d88c2 0x114c0308454901f 0x1e960ec87a4905f 0x20c6016810901e1)) (q (w 0xf72419c7df0e45 0xc841aa4835854e 0x20e619f85fe906f 0x57241dc2cf052d) (w 0x1354271416d82da 0x12741b641af835e 0x135615387f486db 0x94a271c2d31065)))) (q (q (q (w 0xa843fa483383e2 0x20e61a28838907b 0x17fa20bc2cf082d 0x18a390c2d30e42) (w 0x1174333406780ce 0x20fe0ef84e48ccf 0x1e52420c2df0e65 0x117c2294795866a)) (q (w 0xcdc063839a9087 0x17a616785e8908b 0x1bb2423c2cf05fd 0xcd41b246ed8616) (w 0xa4414a837e9093 0x213603c85e49097 0xe5a427c1c108a1 0x1ed2428c0bd066e))) (q (q (w 0x15c3c1485380b6 0xafc300485580be 0xa8c40d460187ba 0x215e17282969037) (w 0x94a42cc32106ad 0x20c079485b83ba 0xf3e1de83ce90bb 0x19d242fc02d01e5)) (q (w 0x218e0838861816a 0x2032432c149030d 0x88c2c0486782b6 0x21ae0ad825690d3) (w 0x15ba436c3c5081d 0x125c368486f8936 0x21c60d2828a8da3 0x21ce0cf81a1099d)))))) (q (q (q (q (q (w 0x17aa3f6c4710fd9 0x79412b4875859e 0xcfc229487784aa 0x6e40cb4879868e) (w 0x21f60ad825490f7 0x21e243fc1a30f75 0x6cc0cb4881878a 0x30c03e80f49107)) (q (w 0x1c54098819a910b 0x1db6222876c910f 0x22262ff88010fbd 0x1b660cc86d90335) (w 0xf7a445c1b90331 0xc4181488d824e 0x224616e82d8911f 0x224e20482e105a9))) (q (q (w 0x4f40984895881e 0x1ebc15f8296912f 0x208a3d7c3c51102 0x118422a482383ba) (w 0x12f4241489983a6 0x227609381949137 0x2162432c86504ad 0xb1c1c6485988e6)) (q (w 0x2a41da80e0913f 0x228e15182969143 0x149a452c0570735 0x229e10c866106f6) (w 0x22a625a84c30485 0x22a40e287590b89 0xb34391839d04c6 0xccc02e80a5096a)))) (q (q (q (w 0x2f429d86790df6 0x1d6631b80c70b12 0x5242b1811d0335 0x1a8437787110e2e) (w 0x170422b82fd0b8a 0xd1441c83470e46 0x2942c48759052e 0x16fc1b2805d018e)) (q (w 0xda4150829910aa 0x1bec31b833300ae 0xe52377c5770cf2 0x53c1fd439580ae) (w 0x1c461a2839687f7 0x23433c4717852e 0x17741ca86368eb3 0xd92454c2ff072b))) (q (q (w 0xc3c17f48a5914a 0x19e419986369157 0x1d942ee8362915b 0x5241ff48af8bfe) (w 0x1b8e37183e29163 0x87437186df0795 0xd1c1b985270b8e 0x22bc25d84c306ea)) (q (w 0x1ed43ac857700de 0x19e43c18637054e 0x1bac2e346df8df6 0x115c166845b09be) (w 0x15dc1b584bb0e5e 0x149c02c88550eb2 0x1e0c31b87b50102 0x1942371c6fb0cf2))))) (q (q (q (q (w 0xafc14b82cd072a 0x1b7c37183cb07ba 0xa9c3c187b5115e 0xe5631b86fb0cf2) (w 0x19e41b188a906d1 0x12ec24246df8df6 0x1622371c5c706d6 0x130c0fe81c50e1e)) (q (w 0x171c10e806f0976 0xda43ac857709be 0x1b7c16685f10a4e 0xd8c1a286370df6) (w 0x170a375c5c50cf2 0x63420e84430be6 0x1624129825702d6 0x7f409081c50ac6))) (q (q (w 0x181402b805903fe 0x171437186eb0c0e 0xe542df84bb0986 0x874037836b115e) (w 0x1d642bb84df0b8e 0xb342f8852706d2 0xd8c31b86fb0dbe 0x16422c418d8cf2)) (q (w 0x22bc1b483c7031a 0xe5431b86fb0cf2 0x115c1318756831b 0x14ec063805d0b12) (w 0x1d141c9839d1032 0x63415084b5059a 0x87631b86790df6 0x1bf441c87370e5d)))) (q (q (q (w 0xa8410e82970c6e 0xd8e33c86fb031a 0xe4e43c87970685 0x87414b8363078e) (w 0x1bec0c682a1072a 0x1c441b2421d8cf2 0x1aea1b1c05900ba 0x15442e284b50986)) (q (w 0xb1445882570aee 0x14ec02b87590736 0x12fc1a283a506ca 0x87435085c1096a) (w 0x18dc1b183950b7e 0x12fc31045f38cf2 0x15c37786058976 0x18dc1b185f3072e))) (q (q (w 0x16fc10e86a10532 0xd8e33c818d072a 0xd8c37e88391149 0xd8e37d86790c6e) (w 0x18122f9c2cd1111 0x17cc35086058532 0xe542df821d0792 0xe6c02b86ef00ba)) (q (w 0xa841b18297059a 0x19e431b86fb031a 0x213c108418d915a 0xd8e0a786cc843b) (w 0xc436283330e09 0xe560c6817709c2 0xda4159873f0e2d 0xccc061808b06ca)))))))) (q (q (q (q (q (q (q (w 0xc4362817709c2 0x1c1a1cac395031a 0x1d8a270c6c50e7a 0x17ce07b8199033a) (w 0x13860c6839509c1 0x181e26182190511 0x5bc31bc1e504dd 0x149c07b86068cf3)) (q (w 0x162406280f500fa 0x15da350c18d072a 0x31407a86a10112 0x1a860c68589072a) (w 0x2142bb86070a4d 0x181e07b818d011e 0x181c35dc71901e9 0x6341ca86a10c5a))) (q (q (w 0x22c35d818c8c0f 0x94a350c18d072a 0x1b7e07a86cd80b2 0x964350862d018a) (w 0x16241ca818d0c0e 0x63438c80f08c0f 0x1b8e045818c8d43 0x181e1ca86070d41)) (q (w 0xe6c1cc8341104d 0xc72375c2b10d43 0xc7618180430882 0x1b52220c6c10b89) (w 0xd2c29d845704c6 0x65c0a483971032 0x12d42618293063a 0x15c078805b00b2)))) (q (q (q (w 0x138430380890aee 0x58218ec18d072a 0x1b644438131022a 0x104c13087488d83) (w 0xc3c2e18397073a 0x16c181831d052e 0x1bd42e082cd00ae 0xe5427086070116)) (q (w 0xcac220430f831a 0xc3c15183db052e 0xb3436c811d0d82 0x1bc25d84c30dea) (w 0x15c04485770116 0x63427086070472 0x15c02d839b072a 0xc3e1ca818d0e76))) (q (q (w 0x3d41e383350c1d 0xe54187862d031a 0x17c3028368863b 0xc742e283bf00ba) (w 0x8e442a85bf0d82 0x17040c680f50c0e 0xe54270830f0c5a 0x11064488302863b)) (q (w 0x19142e346058e9a 0x6e443a85c309be 0xdac04b85270222 0x16fc443820b06ca) (w 0x215405a805d00be 0xc3c31684e10976 0x65c18e80f301ea 0xd9a307c395031a))))) (q (q (q (q (w 0x170a26bc30309ae 0x44425d83130c8a 0x1a9c1b985270b8e 0x178c1e8464586d6) (w 0x170c43a811106f6 0x3cc3228647052e 0x16fc05a811d063a 0xa8414c836510aa)) (q (w 0x63407a805f06d2 0xc3c31684e1072a 0x171422e86f287a3 0x101426f84590b8e) (w 0xd941e88301059e 0x3d4307805d00be 0x1384187862d063a 0x14ea18ec18d072a))) (q (q (w 0x3cc18e80b50be6 0x181c1ca818d01ea 0x634187862d0116 0x1b1439e818c861f) (w 0xe56045868a863b 0x11621e8c3330e4d 0x59c36344e18662 0x178e04b838282cf)) (q (w 0x1c5a2f9c1ad0f75 0xda41b287450566 0x183e061818c8c0f 0x1d1438b46458d8a) (w 0x1a2e095820e8c8f 0x4b2360c08901e9 0x4b61ee83e3027a 0x1702363c08b01e5)))) (q (q (q (w 0x40c3b146d5829e 0x2d4288853b0346 0x3cc077802d0e32 0x18b4362818d0116) (w 0x15da377c30f0ac6 0x4143ad46f3914e 0xffa37dc2190346 0x1f740c646fd858a)) (q (w 0x1c46377818d0186 0x1f429382190fc5 0x1c442bb84c301de 0x63401685110346) (w 0x634078830f0ac6 0x1c4430786ee8e23 0x1c1c32286868c1f 0x101a307c18d0c1e))) (q (q (w 0xf8a0b6c40f02da 0xa641e94645854e 0x31437f85888ddf 0xc0237fc18d0986) (w 0x4b2375c3050dd6 0x6942b14711854e 0x7143cd4717861e 0xef41e947378b8a)) (q (w 0x130c39b845907a7 0xa6425a84bb097e 0x183c0c680e706d2 0xc3c2b181210b66) (w 0x1d3c2df853b0aee 0x183c0c680e7061e 0x1c6405a805d00be 0x39e0c680c310aa)))))) (q (q (q (q (q (w 0x1ee225ac6fb0a21 0x1b8c07a44bb834a 0x158a073c0e7031a 0x135c3c146e3861e) (w 0xd9a26bc2a70e62 0x1eea15ac2bf056a 0x42c29346fb833a 0x1cde0d182230a22)) (q (w 0xf42073c0e70639 0x39c307818d01d6 0x5cc20f431d8d8a 0xd94152864687a3) (w 0xdac23f464786d2 0x1d260d281868e7f 0x1b1418e83330c8d 0x63407380eb01d2))) (q (q (w 0xcd41e540e98c1e 0x1b160d186e2863b 0x6425f84c30ded 0xb428886c50dc6) (w 0x1bde0c680e701d2 0xf241b482fd02d9 0x1d3c0eb81db00c2 0xc3c2df86f70aee)) (q (w 0x634074860f01d6 0x10f4264475981ce 0xad42458297108e 0x1e0c26a83e1067e) (w 0x6340758759054e 0xad607380e90c1e 0xa9c3c1831d07c5 0x75c1b18588863b)))) (q (q (q (w 0x16fc37b85770e9e 0x144415a85c1063a 0x3ac00c830f0dc6 0x39c074802d0c1e) (w 0xd141b242b5831a 0x1b14288431d8652 0x3a40c680e7005a 0x6425f84c30312)) (q (w 0x39c37182b5023a 0x30c02d80f481cf 0x1c1c37a86ea81d3 0xff215ac0e70c5a) (w 0x1c5c3264363858a 0x1b16130860f01ee 0x83c37bc0590411 0x6415a815e8eb3))) (q (q (w 0x95c0a4816b030e 0x12fc26181d704a6 0x31438b86e3061e 0x18b43628589031a) (w 0x4b42df475b81ce 0xb4c17e83cb0e16 0x77403081490736 0x1b8c187825304aa)) (q (w 0x18b43628589018a 0x1c1c00c875b0aee 0x1702385c0e7031a 0xe5c169839d0da2) (w 0x162406280610736 0x634383862d0d8a 0x2194385825901ce 0x1b8c25f84c30032))))) (q (q (q (q (w 0x16240c680c50e2e 0x1c2e073862d0d8a 0x16406284ff04ad 0x1c2c07a82b5061e) (w 0x6343628589018a 0x3d436680e70c5a 0x1b142c480c50e16 0x170c073862d031a)) (q (w 0xc3e09085be856b 0x12d629384b50dc5 0x12d408486b70a75 0x63430780f70986) (w 0xad426386610aee 0x18b4442818c896b 0x22425a44ff81ce 0x12d60c680f509fe))) (q (q (w 0x3dc26185f70a4d 0x68c26385c70c1e 0x63425a802d0a22 0x1b8c0738707056a) (w 0x15dc330834e89ff 0x20340e081d70b8a 0x52426385c704ae 0x68c00c84bf030e)) (q (w 0x63425a802d0a22 0x130c0738707056a 0xba436d434f8dc6 0x1bd420683990736) (w 0xd3c2c4814f0b82 0x13fc08381870292 0x6401685110346 0x63425f84c3096a)))) (q (q (q (w 0x1c1c31686e30c1e 0x1cdc3dd434f81ce 0x1b8c30780f70dfe 0x2e429d80c50b12) (w 0xd3c0c680e70c5a 0xd3e15a84c70b8e 0x148a25ac05b08ad 0x16c407b810b0f6e)) (q (w 0x99c29c44bf898e 0x148a25fc109097e 0x99c29c81070bee 0x68c26385b101ee) (w 0x63430784bf0a1a 0x39c15a834f0986 0x14340d1828b0dc6 0x634261834f097e))) (q (q (w 0xad4371860f01ee 0x1d436b40e781ce 0x1024170840e831b 0xd3e01480e2856b) (w 0x17e2187c30f0aed 0x69435144bf80e2 0x13fe133853a8987 0x1692286c4190811)) (q (w 0x9522fbc57508f6 0xf4615a840907a2 0x19d2307c0c504ad 0x1174367462d8186) (w 0x19ce13b86728ceb 0x1b42362c16f0ce1 0x55408d46d78746 0x11541a1863e8db7))))))) (q (q (q (q (q (q (w 0x1bd61d187568dc7 0x65237fc2770aa1 0x30407a41318262 0x4ba385c07d0e0f) (w 0x5ac12947178062 0x80c118473784ae 0xaa23adc13903c6 0x1743ee4763900e)) (q (w 0xf141f147b58422 0x209e1e283de8fc7 0x652432c1e904a1 0xb5a43cc13f0272) (w 0x22161cd87450062 0x75c444c2710b11 0x194a452c2111123 0x46a453c25702b2))) (q (q (w 0x8a4112855f0e6e 0x1c2a39bc8a50406 0x1cdc2c482570322 0x9c437f88a50406) (w 0x55438982548e6f 0x9cc39b8576914b 0x219239bc6ff00fa 0x9c438c486583c6)) (q (w 0x1cde37f87371153 0x22b6393812b006d 0x1a1a38bc7830e2d 0xcd439348af816a) (w 0x1a1e06086869163 0x844459c19104ad 0x1c941b248b583ae 0xe6c3a282d68e4b)))) (q (q (q (w 0x22d4139850685af 0x30404580f50056 0x221439e48b59112 0x1cf60ad80c50666) (w 0x75c1b2848f0465 0x222404587370e4a 0x1afc1378252910b 0x2224442806102aa)) (q (w 0x3d2442c8890182 0x207c33f48b78116 0x2dc45b80eb0322 0x22243438889110a) (w 0x2216139857481d7 0xec33f88ad103d 0x30407a8031116a 0x95a01dc08b1112))) (q (q (w 0x3ac060803b00c2 0x31412a403b9112 0x1c5c08488ac81d7 0x207c39280f50272) (w 0x23c060868703ae 0x1c9635f811a8e2f 0x4e42fa81d7114e 0x1c5c04780c1103e)) (q (w 0x1cdc444803b0bea 0x1c5e01b80f48077 0x15522d0c45d0b41 0x15c02c886b0da2) (w 0x22b60e8824e914f 0x94a3bcc77904a5 0x56c44a48b58176 0x22de0ad840e912b))))) (q (q (q (q (w 0x46a279c45b09e5 0x1c3416b48b990f2 0xe6c03082528e1b 0x1b2444d48bb818e) (w 0x216c02f84568d93 0x115c37a854e9137 0x9ac02f8531018e 0x764128825704b2)) (q (w 0x14360ab850c8deb 0x21e218dc2950635 0x26a0b0c11502c2 0xecc40a48bd8016) (w 0x22fe1908450902b 0xfca460c317052d 0x12462488143057e 0x17ba461c30b108d))) (q (q (w 0xf7a462c2bf0566 0x1b8c10548c787e2 0x232e14a82d49193 0xc02466c1770259) (w 0x126c2a448cf85a6 0x234e1b8852691a3 0x2243da48d58b8e 0x235646a85a68f6b)) (q (w 0x66246bc3c708b1 0x177a09ec141027a 0x1ab216cc29105b2 0xe5c35948d98112) (w 0x18e42a848db873a 0x2376172840c8c73 0x98e13180a70485 0xe0614882950701)))) (q (q (q (w 0x216246fc34b1041 0x55c44148598762 0x1fbe1da87ee9107 0x1dea3cdc4990f35) (w 0xed4317477b8766 0x1eae1d987aa8c5f 0x1f4a41bc473106d 0x12941fd43b98772)) (q (w 0x1d7624d875c87f7 0x1d2225dc2730975 0x11ec3ce474984ea 0x1c36061870c8f3b) (w 0xe3a3d1c2910f45 0x9d40c347d38762 0x1ee613987b891c3 0x1312471c2750c2d))) (q (q (w 0x12643f748e58776 0x9ee13d862e8fdf 0x20f21d8c3b1106d 0x9fc1dc437786ee) (w 0x18be0ee889a8773 0x13d21fdc42d07f5 0xc430244f58766 0x1fa624b87e88c0b)) (q (w 0x1f9a1b6c47106d9 0x119c22a47e788e6 0xaa42f744678686 0x20f616986ea906f) (w 0x82a44dc3d9112d 0x2d43ee48e783ca 0x2240ed821091d3 0xb6616c82ac91d7)))))) (q (q (q (q (q (w 0xb143e946058c0a 0x201c1f948ed8602 0x20443ee48ef87be 0xac30c48f18112) (w 0x23d604480f291e7 0x102247bc08301dd 0xe74333415d82ba 0x1444184859891f3)) (q (w 0x1f4e19087d28613 0xad620482b5083d 0x20423b1c76307c5 0x22434088fb8112) (w 0x1b0606186c091fb 0x65247fc03b0415 0xb8420e490182ae 0x2416043820a9207))) (q (q (w 0xf1a483c1d90dc5 0x76440984670252 0x1e9409b88129213 0x24360e5811a9217) (w 0x114a487c15b0cdd 0x9ac48649118662 0x93a489c25704aa 0x89c10449158176)) (q (w 0x155a48bc11b121a 0x15c1274919898e 0x6540b781d7103e 0x8d42ad491b82aa) (w 0x1afc22d811b0456 0x16c02b854d08ae 0x12f40ec8753011a 0x15242a281550ce6)))) (q (q (q (w 0x1cdc28d821304e2 0x96447c8396846b 0xdc442c854f04a6 0x16c02b806f0a9a) (w 0x146c0eb881f011a 0x152433985590e6e 0x24762ad823504e2 0x1b262ad82130d91)) (q (w 0x46c1e381ed08a9 0x76411a81250256 0x15140aa815b0ce6 0x1b2211ac2710a92) (w 0x554092811b044e 0x151413885490ce6 0xdac3778366923f 0x8142a9869d123e))) (q (q (w 0x130425e811d0256 0x1514138854902b6 0x2474377c673088a 0x245e1158916923f) (w 0x55433986ef123e 0x1bbe13885490a8a 0x247413889170a91 0x9c42a481550ce6)) (q (w 0xdc436449178a8a 0x49408d82270ab6 0x15240aa8673122e 0x1cdc28d854504e2) (w 0x1cca364c6ef0a9a 0x1bbe1b283690566 0x152436b80c70a9d 0x14c412c825704e2))))) (q (q (q (q (w 0x554138854904d6 0x1b5e13885490a8a 0x12dc20486f50791 0x5bc0ca812b02e6) (w 0x1bd6138854902aa 0x1bd42aa86d71231 0x5540b781950406 0x15240f4811b046e)) (q (w 0x1b5e2a2873704e2 0x55412882031235 0x1b5c2a282710a92 0x1cde02b82108deb) (w 0x241c364c6c90ab1 0x9c42a4815b078e 0x4ac39b49178a8a 0x94412989170e6f))) (q (q (w 0x245e2a282710a92 0x245a1b8c37110b1 0x1bd4486811b044e 0x1b5e13885490dae) (w 0x4e40ca82350d91 0x19cc36b8545027e 0x1b2602b8256846b 0x9c42a481d70416)) (q (w 0x20aa36bc673046a 0x8d41388549049a 0x153a37ac6d70ce6 0x94a415c2c50736) (w 0x1524339891783ae 0xffa37ac6f504e2 0x130425b83711056 0x56c2aa86d70292)))) (q (q (q (w 0x1bd412585590a8a 0xdc636b82710a92 0x131c2ab88db114d 0x92c12c83710ab6) (w 0x1abc28d815b0d3a 0x9a4105806f00b6 0x92410481250236 0x15140aa8673046a)) (q (w 0x9c42a486f50dae 0xffe046820a86e3 0x154c260c12b0411 0x9241ff854d06e2) (w 0x151433982350dea 0xdc613885490dae 0x82c095805b11ad 0x56c1b881d91026))) (q (q (w 0x8d413885490a8a 0x12b211ac6d70ce6 0x1a2a1b8c38b09e6 0x219445c44ad811e) (w 0x89c115811a89e7 0x1a7641987888ab3 0x115a357c45d0fb1 0x4842b846d78ca6)) (q (w 0x9c412246f58b36 0x10c421685c89057 0x53c21683fc9067 0xb1c2d948a7894a) (w 0x128435c48b98b32 0x1eae3d585b28d73 0x148a48dc2c709d9 0x7f2291c07900e2))))))))) (q (q (q (q (q (q (q (q (w 0x7ea48ec1c508ea 0x15ca0fdc27108ea 0x1ce291851d00e6 0x181a07dc0fb0a21) (w 0x16422b45238662 0x1e4e13887928c0f 0x90a48fc07903fd 0x10143b5424384e2)) (q (w 0x31c422833704ae 0x241c24487889243 0x248e0ac8614920f 0x632492c3470c7d) (w 0xcdc40749278242 0x17040ee80c7108a 0x125424b85b30b8a 0x203e24d85890932))) (q (q (w 0xa22494c3130885 0x24b610c892b81fa 0x24be0ed84b50415 0x166225ac0590969) (w 0xa435149318052 0x742fc46a38866 0x1d1e19087469267 0x131249ac2710989)) (q (w 0x10b42ce493781ce 0x76422b49398866 0xa6c21782f49277 0x96c10f8286927b) (w 0x6413d493f897a 0x1de605b87789283 0x102415a81730cdd 0x16c3b5494382b6)))) (q (q (q (w 0x251e02d8612928b 0x251a3c9c0e70f25 0x1a2a4a3c76b120e 0x252609586f78dee) (w 0x6140c380050245 0x48e1f6888c800b 0x252e05d81d104a5 0x1236095848d0eb1)) (q (w 0x4ac47781430ded 0x96433746f78c92 0x133c26c8004929b 0x13660ec8920800b) (w 0x24da490c02f119d 0x84c471494f884e 0x254e2f3861292a3 0x2556095802f0db1))) (q (q (w 0x3c237ec1490df9 0xf143b149578056 0x256e044881e92b3 0x219411b495d8256) (w 0x2243a9487990f2 0x25860c8870692bf 0x231a056c0ad0995 0x258e1e288c7824e)) (q (w 0x259613082710511 0x25924b3c0ff0be5 0x640cc49698436 0x126c138826292d7) (w 0x1ae613886b884c7 0x205a4b6c1a50f75 0x229a4b7c26104e2 0x902453c413058e))))) (q (q (q (q (w 0xa40c5497184e2 0x1536039854c92e7 0x10324bac2610ccd 0xc54460497782ae) (w 0x9c441f8240862b 0x20fe0a486948483 0x1fb2460c0130091 0x9c41b647ed84e2)) (q (w 0x16be23485ae92f3 0x8224bdc4a51269 0x9ea104c1e503d2 0x4943ac497d8052) (w 0x260601088e092ff 0x131215ec2bd0135 0x1aa42e4498384e6 0x86c14446298c52))) (q (q (w 0x125c24c85b68d53 0x261e10d8532930b 0x17622ddc4950b75 0x7224c4c46d08e6) (w 0x9ac08d41c989ce 0x84c372498b84d2 0x95c0b5826e8dcb 0x10b43f3498d84a6)) (q (w 0xdc624c8370931f 0x16ea20dc41b0819 0x12542e945bb8932 0x2404f45d3892e) (w 0x1ef623d87bc9323 0x16e220dc1590835 0x10842cf49938842 0x10c42cd49958856)))) (q (q (q (w 0x125c2e049978866 0x266e1f883e09333 0x267623d84770af1 0x5544cfc1b1032d) (w 0x1b9c434851c9343 0x1cc03a851a8dcf 0x4940cc4869869a 0x13bc14f49a3836a)) (q (w 0x13be10d8616853f 0x15f24d2c0190315 0x128c2ce49a78772 0x68c4c049a98b2e) (w 0x26ae27a85c09303 0x26b621984270b3d 0x68c28b821b0a0d 0x158a4d7c28b0512))) (q (q (w 0x99c2a049b184ea 0x151c354855a9367 0x165c0558536936b 0x9140bd827a936f) (w 0x129c05882610f76 0x474109820e82f7 0x26e60c4828d048b 0x26ee2d280790ae9)) (q (w 0x23820c2c1330309 0x4a440949bd8292 0x23060dd88c0937f 0x185e14486171365) (w 0x27062b283c50acd 0x15ba4e1c49b0b1d 0x5406b49c58162 0x15b62b685d4938f)))))) (q (q (q (q (q (w 0x5ea0fbc1f70d45 0x1f84121417b84ee 0x56420c81748d47 0x16bc2d841758026) (w 0x125c2e845af9312 0x1f8624c85b88b63 0x167a4c4c2690235 0x150a4e4c59d0826)) (q (w 0x86c2d14987930e 0x11e42b949cb8ae2 0x17322b9c99d0b52 0x16a635585a908e6) (w 0x1aae2ad846b0aa5 0xdf61be806b0139 0x4ba45fc1c5117d 0x5c406b412f8276))) (q (q (w 0x2cc268417184da 0x26764d585b28167 0xe3a123c14f048d 0xb2e25180af0596) (w 0x151a0b4c1690235 0x11c42bc49ab88ea 0x18cc26249cd88ea 0x273e24d858c898b)) (q (w 0x17421bfc33f06fd 0x15524e8c58f029e 0x11c42e449d3892e 0x193e24d864e93ab) (w 0x275e24d84950b21 0x16d24ecc4990a1d 0x11b42d149db8932 0x147423c852893bb)))) (q (q (q (w 0x227e251889e93bf 0x16d24eec9dd0b29 0x16924f0c5a508ee 0x12ba2d2c5bd08da) (w 0x125c4e749c99392 0x278e169816c939f 0xd9a4f2c1db07fd 0xa541c149e78c02)) (q (w 0x11a423585cc93d3 0x27ae23885d88b9b 0x150a4f6c4690a2d 0x279a131c59304c6) (w 0x180442949e7854e 0x13f41b24853854e 0x17344f585ce93df 0x2340eb874e8b9b))) (q (q (w 0x27ae23885ca8e9f 0xd9a356c08d0d59 0x53c41549f1854e 0x160c253859693e7) (w 0xda4159838293eb 0xd7c3af49f786ca 0x1dbe03f876e86bf 0x22d2131c1c104c5)) (q (w 0x11dc29c48b583b2 0x30c3ee45398a7a 0x145c01085a293f3 0x23fe04788fe93f7) (w 0x21a24a5c2691295 0x9c43cd486983ea 0xede1db893c8f37 0xb2a178c3b305e1))))) (q (q (q (q (w 0x1642f342cb876a 0x179e23d891e876b 0x24b234ec1cb0d39 0x9d42f0491f84e6) (w 0x5d60dd81748bc3 0x632473c1e911cd 0x127c3a3418d88de 0x24b613882868e8f)) (q (w 0x260236bc1dd0dad 0x3fc499493d8866 0x13be13e84ee9267 0x91a45fc49f117d) (w 0x9d414342478946 0x1be613986f89303 0x24221a7c3bb069d 0xecc17b43bb822e))) (q (q (w 0x1ba621486e89213 0x114a4dac2351369 0x9fc2f349fd878a 0x2476138891c8bcf) (w 0x227a0bac26b02e9 0x11ec3a343b38766 0x227e23d88be8e8f 0xd3a123c271048d)) (q (w 0x1274374434f8502 0xc6e149831a8dd3 0x170245fc0a51055 0x1eac2cc49ff8826) (w 0xfde24a83f68f57 0x199a010c021076d 0x171c2e283b78d66 0x19d633a853a9403)))) (q (q (q (w 0x176c2e5842f0b3d 0x16fc21785988bb7 0x12bc1ce87229407 0x145600e8514940b) (w 0x279a47fc1d711fd 0x1bc1a7485390a6 0x281e215859a93cf 0x28262c784230b15)) (q (w 0x282e2e184230b7d 0x254a055c0ab0765 0x234309495383b2 0x283611188e28c27) (w 0x11e02580cf008d 0x33e0ec85fb0ea5 0x19da2fdc1090fb9 0xac3c34a0f8216))) (q (q (w 0x284603082108f0f 0x2642509c02b0221 0x26f412b49918452 0x1940868098937b) (w 0x285e046881e942b 0x56c50cc1d704ad 0x27436580989437 0x28762b6882a8d97)) (q (w 0x175250fc4990b79 0x41c47b4a21892e 0x289647f86fe9447 0x289e0db81250329) (w 0x160a3d6c0610f59 0x27a514c58b085e 0x18fa04fc2b3056e 0x76c3e884570696))))))) (q (q (q (q (q (q (w 0x281e50385c8856f 0x1672515c6ed05fd 0x281e5038429085e 0x116204fc09f0559) (w 0xea2516c05d00be 0x2c1564a2f8ec2 0x21ee017887a855b 0x1d92518c3130605)) (q (w 0x18d2350c2d30d42 0x3f42904a3383b2 0x76c19a8458946b 0xb861708722946f) (w 0x1c8a3eac08d0fa9 0x7143694a3985a2 0x1536434854c8da7 0xf1c3b0833503cd))) (q (q (w 0x1406081850090d3 0x140a51dc3350f3d 0x212251ec101020a 0x140428c48498116) (w 0x146619b862a8a03 0x140251fc2610da1 0x10942e84501947a 0x39c3d44a3d932a)) (q (w 0x168c235859a8f53 0x15dc3e585c69483 0x22e427685508f97 0x3ec2a844ed8b82) (w 0x28fc2e040fb8a4e 0x13b42d94a3f8b86 0x39c138879889db 0x24f60a7893c9487)))) (q (q (q (w 0x291614882930751 0x41629381050a21 0x1664523c42b0b81 0xf141748a2e9493) (w 0x11ac52148099012 0x246e48d85c0945f 0x292e2cc83b30b81 0x1672517ca2f0b7d)) (q (w 0x24d24cac995147a 0x2124276493581ce 0x15c2276c39d1012 0x15ea51ec59b08f2) (w 0x15422e4c5c908f2 0xe743cf831f0f52 0x193c4248a4509da 0x11e42be44ed8472))) (q (q (w 0x11e428347a98b96 0x13b627685b2949b 0x1664431891b0aa1 0xe0c40483ab073a) (w 0x16cc2768a45068a 0x246e4ff85c28707 0xe0c4ffc4c7147d 0x171a1c1c39d1012)) (q (w 0xe0c2d98a03145e 0x27fe1ce89ff0707 0x6a44b282190481 0x52413087bb0356) (w 0xdec2938445081a 0x84c47886f28353 0x23cc2b181a5125a 0x170c0d480f7020a))))) (q (q (q (q (w 0x193c1bd8261098e 0xba416f838313fe 0x8e427683450752 0x259410989e48353) (w 0x98407e891f0aee 0x6a41bd85510a4e 0xe2a0d4c4ed0706 0x2ac29d41ab81ce)) (q (w 0x14ec07c85508157 0xe0e40b868a81f3 0x26a06fc0e701bd 0x16621c5c0650102) (w 0x2ae2e085b30156 0x114a276c4790aed 0xf1c2e48a3d09f6 0x9d4438445381ce))) (q (q (w 0x12fe01484be89f7 0x16220e9c1d30db5 0x32406881a910b6 0x6a42c440c98756) (w 0x170434284f48b93 0x94a36dc6730b32 0x1b6a0e9c25503a6 0x32606485c90d0e)) (q (w 0x4ac36dc08d0421 0x131c2e480c903b2 0x21c607387ca8193 0x382064c0c90b65) (w 0x7742fe40e181ce 0x1f2a496c0b711e7 0x57a3e5c0e71272 0x1f2c2b149ff8026)))) (q (q (q (w 0x3242e4892d0a8a 0x95a2a2c9850756 0x22d4065826b02be 0x3241d5854503b2) (w 0x32643484c70b92 0x3221c4c0e70711 0x13b42df40c9898e 0x151605d885a89db)) (q (w 0xeca3e5c0c90991 0x13e426e81510022 0x9943bb83fd0786 0x163c16386d10826) (w 0xf344ca85830b1a 0x9644e4415182ee 0xe7422281510a8a 0x17043e285c284cb))) (q (q (w 0x266a132c265077a 0x231c08d43b3824e 0x99444c854504d6 0x6a4222839d02a2) (w 0xeac3e580c9130a 0x9962a2858882a3 0x162413280cb11e5 0x154425f852684cb)) (q (w 0x149c07e80e70aee 0x54413243c38aa2 0x5462d983ab0352 0x15c2132c0a501c1) (w 0x39c4ca8a3d1306 0x1514068868687fb 0x1e844c28452897f 0x261427a87a90826)))))) (q (q (q (q (q (w 0xff425f85c10ce6 0x3240a881a90b12 0x3261ce83ab130a 0x54406483c7146d) (w 0x2dc40640c98b66 0xff64a6828882a3 0xeac2a280cb1019 0x19f2065c0c902b6)) (q (w 0x1e7a229c2e905be 0x17221a0c341068a 0x265c26240cb8196 0x17d42b1849901ce) (w 0x12fe06488090196 0x12fc06488090e9d 0x1e32065c5c90196 0x28a42c5856f0c4a))) (q (q (w 0x32440481a90c9e 0x3441da41a981ce 0x12fe05b80f101ea 0x13162e581210af9) (w 0x12fa26ec5f5126d 0x6940a881490e06 0x17d426e87a90ac6 0x28ec1bd85990786)) (q (w 0x131c24c8563132e 0x32c1d581a908a6 0x32440483410752 0x15643094151948a) (w 0xea416f85c90836 0x202452280cb0682 0x3262d981510192 0x3d2065c02901c1)))) (q (q (q (w 0x168a0a8c0ef1426 0x11d42ec41a98b42 0x11a42c0434188de 0x17521a0c3410afe) (w 0x38a1d4c5a30856 0x39c1aa40e381ce 0x39607380e486ab 0xd621c6c0e70719)) (q (w 0x39c1ad435981ce 0xd5e073835686b7 0xbca1c7c0e7071d 0x39c17a42f381ce) (w 0xbde07382f685eb 0x1a621e1c0e70bf1 0x39c3df441b81ce 0x12fe073877288a7))) (q (q (w 0x1f0226ec0e70f01 0x39c3f644f981ce 0x168607387e88aff 0x1f9a1b6c0e706d9) (w 0x39c4bd45c981ce 0x176607387988b97 0xdc22fac0e712f1 0x39c4c7437181ce)) (q (w 0x184e07389328bf3 0xfda312c0e70f09 0x15342a340e781ce 0x118408d407380e6) (w 0x6642b143f7905e 0x19ce14d835a8a9b 0x65234cc29b06b1 0xb3432846d1912e))))) (q (q (q (q (w 0x1dce26f84d48e07 0x238a3bbc0710785 0xa323c0c1a503ee 0x25242b14785897a) (w 0xa243ccc2130f1b 0x55c1e5479f89f6 0x1e860d881950ec6 0xffa3dfc12b103d)) (q (w 0x23435241cd839a 0x114e16284528d4b 0x24523e0c06f0785 0x4cc0b347c583ae) (w 0x6240c38011000e 0x1e0f080e301c2 0xa2a099c3330f05 0x200a003c28d000e))) (q (q (w 0x59e09483ed0452 0x120f0c4fd0e4d 0x2d45114005830a 0x13f6138894e830b) (w 0x1f2e04d85dd0099 0xa06140802901c9 0x24da3f3c05701e5 0x9d449b47e9884a)) (q (w 0x1d92401c4270fdb 0x1b2215cc2b90566 0x110418246c983ae 0xdc61d183709013) (w 0x221a1d1c26b0f89 0x122422b47c582b6 0x21a6094881e905f 0xf8a443c22b0415)))) (q (q (q (w 0x10fc47748978256 0xf42477c3df027a 0x24da48ac4090832 0xb1c1c7449f893e) (w 0x220e441811a925b 0x1ef2499c30705e1 0x1b9c48e47bd838a 0x25e602e80f4929b)) (q (w 0x17024bdc01d01c1 0xb743d949838852 0x128449b498f880e 0x3f43dc499b84e2) (w 0x27764ee89369393 0x267a1fec15b07f9 0xd4c06f499f82ae 0x3941a882f686a7))) (q (q (w 0xd4624c88e485ef 0x20b2472c06501ad 0x7dc3c2482d80be 0x1e160d289c883ef) (w 0xc0418182cd1145 0x108449b49c98c12 0x28a621689369427 0x28a2517c15f04a1)) (q (w 0x30401a4a29892e 0x1644354a37832e 0x98424d84ae9477 0xc0c1598840947f) (w 0x8a408d42b38602 0x9644954a45844a 0x16c1e3876a949f 0x29460ad88130256)))))))) (q (q (q (q (q (q (q (w 0xec41ac89bb0a9d 0x295610d859294a7 0x295e37f8693126d 0x29662dc80b10b1d) (w 0x296e37f80890cfd 0x296e52d880f126d 0x10a42b1886b0b81 0x127437e4a5d8862)) (q (w 0x227224ec3bf0852 0x1e41ad46fd836e 0xd8e209836294bf 0x19320c3c4b3030d) (w 0x61e0148187047a 0x61a11ec27f0469 0xb5a0c3c271034a 0x22f213fc0c70ca6))) (q (q (w 0x4dc308410d821a 0x2252209c15b032e 0x6d4017889d0792 0x1cca45ec41302b6) (w 0xb0604c809d0582 0x26f2399c0bb01a9 0x69425984b704ca 0x26f6112811a84cb)) (q (w 0x82a530c0f701e5 0x1532531c2250396 0x46a532c19d034a 0x289c0ca8a678366) (w 0x3f42a841cb8396 0x1a7c2df4a698a4e 0x29ae23985c48d3f 0x169a46ec2dd11b9)))) (q (q (q (w 0xc242e14a6d94d6 0x3dc02286388613 0x29be21385c2808b 0x1022281c2670a05) (w 0x26742cc440982b6 0x1acc0558588933b 0x2a41a987ee8157 0x9644a9853486a7)) (q (w 0x69427d82130f76 0x254e26385410c2e 0xd3432d879f1231 0x156a32dc26706a6) (w 0x196e236865b06a6 0x11dc32d83530aa5 0x22d453543538dfe 0x246611589be8cb7))) (q (q (w 0x22d232dc26b0cb5 0x254c2b149bf84d6 0x1bfc32d898d0e6e 0x29ac0ec811906a6) (w 0xd344df85388cb7 0x26fc2a1495394d6 0xd4c23689530cb6 0x196e23d857714d6)) (q (w 0x6624a9c47b0aed 0xf1c09588130dca 0x18fc44383f68dcb 0x1dac1a1805b0f5a) (w 0x14e23b5c1d90f12 0x1b941e2886b0176 0x1b9653581d9069a 0x182402d845f1275))))) (q (q (q (q (w 0x166c09d88b5008e 0x1e94105890b0a26 0x156400e80291026 0xf1431385390aa6) (w 0x29ac0ec8477069a 0x131c2a140478032 0x46c0d282690a82 0x14e612c81290516)) (q (w 0x1e9653581d90bf9 0x1ec240bc8171025 0x46c2a188e700b6 0x1e9440b81290176) (w 0x11c51783c704b2 0x11b400c86e50ac6 0x14c2023ca6b03b2 0x82c05d806f01c6))) (q (q (w 0x150a372ca6b03b2 0x11b437285590176 0x1566535876b008e 0x154a372c1390e49) (w 0x1bc2b180e30a72 0x205c372820b14a2 0x1564414875504b2 0x254c0ec876b008e)) (q (w 0x11dc53586ff0cb6 0x1d8a023c35308da 0x11c2c443538256 0x2c425e8768808f) (w 0x8b430f85e48a73 0x15cc31385390a52 0x90c0e08477069a 0x154c13080b10962)))) (q (q (q (w 0x8f407244b188ee 0x1f9c325423d81ba 0x22a434045398062 0x19fc4d882350112) (w 0x9c406085828ab3 0x8d407a8559046a 0x160c45989b08c3f 0x75c108855904e2)) (q (w 0x15642c1861f0182 0x22433f823504e2 0x1bfa2acc2350cfe 0x27822acc55901ba) (w 0xb7418144b18962 0x1b5441542dd860a 0x137603784dc8c3f 0xc0a32dc6a301bd))) (q (q (w 0xf143b546a3805e 0x1c9615387d48dab 0x17c35987571275 0x21ac1358259018e) (w 0xf1c09c811b0ce2 0x84410580cf14c6 0x1fc26381d91192 0x1f623abc527101e)) (q (w 0x1da622d853b0d66 0x17f436b80bb018e 0x23241e285c1092e 0x149c3ab807f0cba) (w 0x1cb236bc4c703b2 0x82c067893b0252 0x76402b805f0422 0x11ac2188a5a8eaf)))))) (q (q (q (q (q (w 0x5ac36a85bf019e 0x1d5c3aa882911e6 0x1542067c5c70ac6 0x197404483b5149e) (w 0x1b562e3822303b2 0x1d5e02b8a5d14b5 0x82c1e3815b10f1 0x16fc23587571192)) (q (w 0x2440ec80cf0daa 0x24636b84c70b8e 0x12d449786e50421 0x20a43aa816b03b2) (w 0x242067c93b00be 0xf3c48340918ab2 0x167c2d18a4107ce 0xf3e2cd80910bb6))) (q (q (w 0x4741e78489019d 0x24ec1e28652879f 0x197424483e78f12 0x1b5610281d9079e) (w 0x8140ec865d07cd 0x18341b489dc87cf 0x109c13f86531352 0x15640ec865d0ac6)) (q (w 0x1a22329c0910b3e 0x194c0ac892302e6 0x1b541f381ed0236 0xf3e1028139079e) (w 0xf9e364816b0769 0x2243058a350a95 0x29442b181a50516 0x167c2ac82590d92)))) (q (q (q (w 0x2440ec83cf0416 0x7641e7820b076a 0x224495854a879f 0x14841da82590ab2) (w 0x1b240b5811b0452 0x204c10983b503d2 0x1b921e7c3cf0ea6 0x1322329c75502d6)) (q (w 0x82c06786d58912 0x269426646d783b2 0x158c0af89c1080a 0x204c528811d0252) (w 0x46c3648149011a 0x251406781f107ce 0x33c36a86d7076a 0x2460488559079e))) (q (q (w 0x82c10886531051 0x2944105415f83b2 0xf9e3e68554879f 0x28bc1e781ed019d) (w 0x33e08c85d30c2a 0x7c44c283371275 0x17f2067c5d3019e 0x31c3aa41198496)) (q (w 0x4664c285d30232 0x174c5168737078d 0x24ac29546538232 0x22410982290aaa) (w 0x1d540aa8a510236 0x96408c865302be 0x46606785d3096e 0x14ac04483e70b55))))) (q (q (q (q (w 0x49411487530db6 0x12dc0aa83cf0236 0x20a40528615019e 0x242067c5d30232) (w 0x4740a484b312e6 0x158c30a83b50ea6 0x174c08c84b7019e 0x33c0608554819f)) (q (w 0x125c2e981191052 0x6944e840cf939e 0xf3e112876e8233 0x59a1f3c0b50bf5) (w 0xba41704167837a 0x12de07e877685c3 0x1bc22d5c2750c81 0x11cc24f45fb8862))) (q (q (w 0x19062398358893f 0x1812329c4770d31 0x9d44d746058062 0x1b261a68a528d33) (w 0xd4230bc2750c2d 0x9c41c143518856 0x1e13b80068707 0x16aa13bc2751371)) (q (w 0x9f42fd45ab884e 0x78604681e08bf7 0x2452364c4730d91 0x11cc1a846d582b6) (w 0x1b5e24b857a86a3 0x151a378c1730839 0x6744b547538436 0x1dae06185228eaf)))) (q (q (q (w 0x177e2ef88570601 0x33e06781d90c45 0x7662c48a430b65 0x162a3b7c49b0b11) (w 0x1eca258c4770962 0x12642ba4789883e 0x149403885748f4b 0x5c60b880d88f63)) (q (w 0x22723d9c46f126d 0x15223e6c88d0282 0x2c42c147d58f76 0x24b22a5c54b0b2e) (w 0x293428947d98162 0x201619a88048fcf 0x15ba0e4c1df0391 0x98448f41df94aa))) (q (q (w 0x155c0d68504902f 0x28523eac7d50a0b 0x17c41c548578102 0x22ce498855090f3) (w 0x22d62ab80290b3d 0x18a464c4990b65 0x99c29a490b8102 0x126435e453584c2)) (q (w 0x245624c854e8d7b 0x17ea48fc1b714cd 0x3dc47449238032 0x11440e0865c9257) (w 0x114622283bd0792 0x24e34080930c95 0x24b609381b7028d 0x40e29d81030a21))))))) (q (q (q (q (q (q (w 0x25c4008816502a5 0x88c2ad40118486 0x82c482808f0a36 0x8d449b41538426) (w 0x1cca0b2c69313a6 0x1c9446b423580ca 0x1632399c1db066a 0x6aa46bc58f0842)) (q (w 0xec37f492f8152 0x2840f5809a8077 0x7ae12f85368137 0x35a07fc0ff0a1d) (w 0x15d2029c05d00a6 0xbdc1c74537938a 0xa437f84a3058e 0x1cbe39780c88947))) (q (q (w 0x28b239bc1db0e6d 0xdd41b24931878a 0xc9c1c94375864e 0x406080853a8727) (w 0x5ce0f481730235 0x20e641c82b9052d 0x12fa4a2c07d0f0d 0xcac0f349538866)) (q (w 0x25ae37381fe83cf 0x18021e9c43107a5 0xa5a300c3dd0916 0x1ffa440c881118a) (w 0xe3a3ffc32d1032 0x2424b9c3210162 0x7400349a585da 0x3fc2a749a98346)))) (q (q (q (w 0x33e06785ba81ff 0x83c10881431219 0x2436167816c841f 0x169a4d7c8030b85) (w 0x126429244b18962 0x26fe0638a189373 0x1712434c8690791 0x26963b789a5092a)) (q (w 0x270602d80570e39 0x1e524e2c0dd01f1 0x21f23cac9e5091e 0x260231bc86b0c6e) (w 0x45c3a04981834a 0x28b419b81e68e83 0x3dc07780f883cf 0xb0c0a283f293a3))) (q (q (w 0xb0e04486fe828b 0x183619a860d06d1 0x12ba4e9c6bf1319 0x22c3b54437886e) (w 0x27f24eec5c50ed7 0x131c34149e1890e 0x28660fc896493cb 0xc0a517c2dd052d)) (q (w 0xdec3f849419282 0x290623c85be946b 0x5e16d801705d5 0x29364f0835d0c01) (w 0xcc4061808b0c8d 0x1c444538598949f 0x17044f285c30ac6 0x17145208a4f0b66))))) (q (q (q (q (w 0x7d423d85a708ea 0xac08486c6914f 0x1b1c2f985108d8f 0x229c48d875d0a76) (w 0x11d42e28a4f0b66 0x169c4f285c31482 0x1f242e145f388f6 0x17043eb88b913ca)) (q (w 0x171452085f30ed6 0x17ce23d85a708ea 0x169c2f983c51499 0x279423a85c508f6) (w 0x28ba2f9c6831482 0x17cc42446c7854e 0x11ec2d384750b8a 0x4ac47583ca8be7))) (q (q (w 0x1b14279475d8dfe 0x16443ac815b032a 0x9c4095875d078a 0x30447946c58cfe) (w 0x1b142af856b078a 0x15aa362c2750dfe 0x15ae13a855f128e 0x1d762ac82ed0ec5)) (q (w 0xec256476b8256 0x1f2609587630077 0x1bfc33f86c50ad6 0x1f222b5c55905da) (w 0x274a362c55905da 0x1d743e4c2030182 0x236437f86c50abe 0x23fc37f86c50abe)))) (q (q (q (w 0x1d7637f86c50abe 0x1bfa427c84f0415 0x213c10e855f0f92 0xc841de84bd0932) (w 0x1d742af8a250ac2 0x1bfc044856b04ea 0x169c1908450843b 0x1bfc04484bd0932)) (q (w 0x1bfc3ae821d0076 0x87613985770ad6 0x257c2afc3cb0d89 0x158609580b71436) (w 0x157e09588eb0abd 0x11422b5c3c50ed5 0x164436283210112 0x15842d3855f0ad6))) (q (q (w 0x26c425e82710076 0x19fc10e86ff0932 0x6441d1811a8077 0x207c46a8887044e) (w 0x17143d581d711b2 0xbb40af80f50b4e 0x288c1c288ff0ab2 0x22437f8889016e)) (q (w 0x258412b421d8dfe 0x87401d85be88a3 0x64407a403b8cfe 0x95c4c686bf040e) (w 0xec06086ff03ae 0x9cc2bb82c30dfe 0xee4d882710b12 0x15dc293818d0b8d)))))) (q (q (q (q (q (w 0x37c00d80ac831b 0xb5a00dc27101c6 0x1c742dd420780c2 0x7ca10ec0610ba6) (w 0x82a0f9c069045e 0x78c32e422f845a 0x66444d83028587 0x157e15188aa897b)) (q (w 0x4de0a0813707c1 0x1304128816f09e5 0x266a1f0c12b032a 0x12243964561884a) (w 0x9844f9448988ae 0x16460e084c08ad7 0x113a362c475126d 0x71433386b9070e))) (q (q (w 0xe1e24d846f08ba 0x25c2227c7e30b89 0x5e60e281fb02f2 0x171224dc411147d) (w 0x220439c44e189c2 0x145c00f85a28ccf 0x1ce606f85508e5b 0x16fc28880210b31)) (q (w 0x632010c3090ac6 0x1d42be418d861e 0x1c6c2bb475d8a5a 0x1dae19085a68e37) (w 0x6aa22cc4590b89 0x47413c41ab8ed6 0x19061b5864084f3 0x46a1a3c3470ea1)))) (q (q (q (w 0x56c43b8413114a 0x1f2640685c48f57 0x216a3f1c8b10b89 0x28b422a83430ea2) (w 0x50c051480d83ba 0x158a0a1c14507e6 0x125c295414590d6 0x16e44b3858687e7)) (q (w 0x1ae224bc54f0a1e 0xc843a1450f84c2 0xe8420a84a88e87 0x2bc164838e882b) (w 0x1fec23189fc8593 0x71410a801088c7 0x6cc4804011826a 0x1a2634485c48953))) (q (q (w 0x1712427c1a90905 0x73c2e243318662 0x7560ea85c4839f 0x1712230c4610b89) (w 0x115c2e2445588aa 0xf161e285c488af 0x1712232c44508c9 0x11141e541dd83ba)) (q (w 0xc9e19385c48797 0xce2197c32f0b89 0xcdc2e24339888a 0xcd619a85c4866f) (w 0x171222fc45f0b89 0x186c2e241db83b6 0xf2622283c88c37 0x1712195c32b0b89))))) (q (q (q (q (w 0x1fe42e247fb8ff6 0x17be2f785c48ff3 0x17123e8c7d10b89 0xd0c2e247618ec2) (w 0x1ff63fe85c48687 0x1712422c8450b89 0x22642e2485190a2 0x208622288209133)) (q (w 0x237a411c8230b89 0x1ebc2e2489b888a 0x216e42d85c48f5f 0x1712317c62f0b89) (w 0x1b8c2e248a7918a 0x119e23385c48dc7 0x171241bc8370b89 0x18542e248ab9222))) (q (q (w 0x204e40985c48c2b 0x17121ddc3bb0b89 0x1a742e248b19276 0xeb61d685c48d3b) (w 0x1712291c5230b89 0x13642e248b9920e 0x12d625a85c489b3 0x1712436c86d0b89)) (q (w 0x258c2e2460b8c16 0x16be22285ae918b 0x17322d4c4450b51 0x111450045cd888a) (w 0x240622289d691bf 0x171215bc2b70b89 0x28b42e24825904a 0xd062228340920f)))) (q (q (q (w 0x1712064c0c90b89 0x180c2e245458a8a 0x74e0e985c48c07 0x1712424c8490b89) (w 0x11140d448f391e6 0x146628c85c48353 0x17123aac7550b89 0xfdc2e2482f905e)) (q (w 0x1e8622287a087ef 0x22f2416c82d0b89 0x1a342e248bd888a 0x209e41385c48d1b) (w 0x1712414c8290b89 0x24642e240918122 0xdc61b885c49223 0x16ea0afc15f0b89))) (q (q (w 0x11142e945bb888a 0x1c9639285c48ba7 0x29b2421c8430b89 0x28cc2e24919888a) (w 0x1cbe39785c49277 0x1712399c7330b89 0x24c42e24805900a 0x183630685c49263)) (q (w 0x1712440c8810b89 0x181c2e247d78fae 0x21a622288688c0f 0x1712433c8670b89) (w 0xdd42e243938726 0x1cde39b85c486eb 0x17123cac7950b89 0x79c2e24947928e)))))))))) (q (q (q (q (q (q (w 0x257e4f085c483cf 0x872475c8eb0b89 0x25642e2421d888a 0x122624485c492b3) (w 0x1712333c6670b89 0x118c2e2480d901a 0x1116222884e88c7 0x1dbc2c484711269)) (q (w 0x23643e885bf1406 0x171604480310d16 0x9c604482710d75 0x1aee04489790421) (w 0x267c2d387330fc5 0x24dc088847708e2 0x22407980f5016a 0x89c08d85bf04e2))) (q (q (w 0x49407a88fb045a 0x9c604486bb0256 0x75c060886b1331 0x9c6138884f8ede) (w 0x170c2e082271105 0x280c211842911fa 0x1aec09585bf024a 0x1f8c2d3427184e2)) (q (w 0x1aee2df847708e2 0x1c640aa83a302a1 0xd920a8c0890b12 0x18423985a7091e) (w 0x1aec095865d11d6 0x9c42e280310112 0x4ac25485c28747 0x24d450184251492)))) (q (q (q (w 0x89c08d81510746 0x195c2e2822d0456 0x5dc42782710062 0xb405a810282a3) (w 0x9c607b80f301de 0xe8e2e1842503b1 0x16ca2e2c03b1109 0x281c49b46579496)) (q (w 0x1c6613989368d77 0xeba01dc03b0ae9 0x202c0688745063a 0x1db436e8194863b) (w 0x9cc18e889506d2 0x96434380f70d02 0x30412b80610cde 0x28d4295484f8116))) (q (q (w 0xa2410d82190baa 0x95c12c8061109e 0x3dc06082730cde 0x48c503484f8d0e) (w 0x74408d8719132a 0x554060808b0d02 0x2216427815b0796 0x18c0f780cd04dd)) (q (w 0x1a1c442825311b3 0x213c060808b02aa 0x262c1d58016910b 0x48c14b8439087a) (w 0x265450387f707be 0xca403082530e32 0x1cf40c883cb110a 0x1a04427815502b6))))) (q (q (q (q (w 0x30404580f50056 0xcd40aa88d8802f 0x5c3e481dd10b6 0x5e060808b0d0e) (w 0xd2406681ef00d9 0x1b61b28063012a 0x2564ca83e9140d 0x16842cf88150b71)) (q (w 0xf7c35d40cd8612 0x1841e582570322 0xd261fa8273066a 0x4421d5c06d04a5) (w 0x171a1f4c37b1316 0x64433783e909d2 0xf2c1ef888d023a 0xd941d581c103ba))) (q (q (w 0x1a1c34083490e4e 0x3d400b83f50056 0x1aa21a4c0c10116 0x131c06643e984e6) (w 0x9641f485c7012a 0x9cc199806104a6 0x6434380f70d02 0x22c07a83f50056)) (q (w 0x10ac22240958182 0x122c2e3821b126e 0x1a04139836506d6 0x7741d540cd8182) (w 0x5c1a48095019a 0x5e060808b0d0e 0x77442d833500d9 0x11d4036c08b0d0e)))) (q (q (q (w 0x93a00bc0c1002e 0x207c10981910dc2 0x15dc35688ff03ae 0x22c34380f501ee) (w 0xc7200bc0c1002e 0x21ac43e85bb00c2 0x22c343899910ce 0x163200bc0170182)) (q (w 0x24da04ac5830856 0x16ec49b40cd8682 0xc762168562849f 0xd26037865d1375) (w 0x15f21d5c9930b6d 0x24da222c57b0842 0xa444f445b788e6 0x1b862db85a68d77))) (q (q (w 0x662127c473049d 0x1c6609381b50056 0x8c20b7c16f04d9 0x17c22b423183d2) (w 0x1bc4f8807284db 0x250c1e285788e7b 0x109c22284230aba 0xf144a1455d8afa)) (q (w 0x12f44818442902b 0x12f601783130602 0x4c608a81550261 0x148a080c1010a4d) (w 0x1386270890700b2 0xce209ec13d0235 0x10942c74339867e 0xe8e1d18598909f)))))) (q (q (q (q (q (w 0x21ae2bb847b1339 0xea442c995049d 0x11743ce403b84fa 0x236646a885884fb) (w 0x1d442c84bf0b79 0x14844a9852e91f7 0x168c0d4879c91ff 0x1d1a3cec8fb0866)) (q (w 0x18441e548fb88ba 0x24d603782769207 0x1b7a442c8850b4d 0x1b7e060866f0322) (w 0xa2c34d8a131365 0x6fc41885d308e6 0x3dc0ce82ed0ab2 0x5040608539087e))) (q (q (w 0xf2c018819907be 0x1c2c037896a887f 0xc42c080c101ea 0x1a6e23982ed0ab2) (w 0x1afc0f886410925 0x49c36f898b131a 0x3d403780590182 0xf6414c80310182)) (q (w 0x10fe21f811d0d36 0x10dc21087b90a55 0xe7412c8a5b0b86 0x3d407b8577087a) (w 0x744074870f0eea 0x2024060870b0a72 0x10fc1ee888f027a 0x11cc01885d30796)))) (q (q (q (w 0x46c060887681d3 0x3a409ec15b0826 0x23bc0cc40e98062 0x15da21ec3cb0062) (w 0x156421e811d03fe 0x1c2c373847305da 0x3d451d806f08fa 0x169c07480310182)) (q (w 0xf2c3b1403192ba 0x124a21ec15b01d3 0xaa4264829308ca 0x247c0a081370ebe) (w 0x30427988770236 0xc421e81950062 0x64406088ac826f 0x183c2e288848283))) (q (q (w 0x18da21ec4c703ca 0x10f446f443f946e 0x262c0f2860f087e 0x63c08d814104b2) (w 0x4dc093812b0322 0x1b9a09bc0310056 0x3dc2e282890e16 0x92c02d80f105ae)) (q (w 0x96438081970e0e 0x3c407b82590dba 0x506018867f0182 0x29242e9867f0b6d) (w 0x10f636f8610831f 0x10f42d38031031d 0x19fc37041418282 0x4dc0a0418f8ba6))))) (q (q (w 0x63c26389948283 0x4dc0188141027a 0x4ac4818352827b 0x158c0188137027a) (w 0x4de2fc85628063 0x253a09ec9830b7d 0x5062c7858b08e2 0x63e2b1831d0a29)) (w 0x24da207c453081d 0x1174240443d9202 0x23fc3ce8576887f 0x3b8076)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26373865478),(2,18278953901343959779609825784405262378),(3,4058499894838886129678),(8,2474738729893287524005027519012910),(11,118210050777247),(13,14351832619318312615953),(16,8855473096556255772759),(24,69823362131476081516896302),(29,5030577385829137700545378296455215),(34,6493965560761608634401),(35,5829707105681493409824),(41,990890335050899596),(51,7859258829188887683222),(54,968376734893424754),(57,963870386419859479),(72,102816619053134),(73,8006819269330750095513),(74,1053955574985515066),(77,7969808679346279465096),(79,69521130730622216419066004),(85,1053962173398073500),(86,1751932692720738310),(89,1824007880823758854),(100,995415378846400626),(101,2914864812663677116442),(102,9150404782770046746686),(103,128657491681403),(111,279240771163602966),(112,279240771163602958),(113,279240771163570190),(114,279240221072211982),(115,35667591841229448464261202),(116,8634116675671562698867),(117,986391685037899935),(124,10604478497),(125,86871620321313),(127,981871589849776161),(128,10470228001),(129,10470162465),(130,10201727009),(134,65289410557456870878118033),(137,222104838832168),(140,8855491099951259574315),(145,1085494518957334697),(150,1040455772025569454),(151,126455515504777),(152,8486344547104082747565),(153,1040451924875927702),(155,783689564262424638),(158,15705358447),(160,594280738954348670929697456175),(161,614090803631881119930512515220),(162,1058448728715903022),(168,136901480013983),(169,9150553435097082044446),(174,8707921672960638042284),(175,842273745968218226),(176,1053944579802652841),(178,1080992564033536030),(179,8892371075658583056529),(180,98967926169768),(182,1058470170803519662),(183,103916332548273),(184,66497783078335928956305556),(185,130304812982440),(186,8892389092256384262289),(188,302092128416821739677337133103),(189,409860004838113311),(194,100615985537177),(195,37178638273127314790547487),(198,74961887138119616129646639),(199,8633859932003519160335),(212,1117005965138223182),(213,7895755965930320650266),(215,33851841631294956146851856),(225,17833685210871661313736710),(228,4206118888923669282822),(229,72844680538322124993282214),(230,118209849516213),(231,100617462112370),(233,6936818041063652671602),(234,12148170866),(236,119859250643054),(237,12282388594),(238,12550824050),(239,1116994974383554617),(240,1035946125621125294),(243,136354610241650),(245,927827290380279867),(249,75264635128894884081279129),(251,35968457966823234995486751),(253,517946396499173414),(259,1053962723153830042),(260,103916131229862),(263,8597025012095827361942),(270,932343539492151411),(279,1121496924475826326),(280,1116996623853338792),(281,136351858475160),(282,6936818032816577257612),(286,247715023680618510),(288,2474736240110525125179245532102696),(289,549472143847866394),(290,100615380738087),(291,3948013091778883608607),(295,981847948068053054),(305,9150422828507389165599),(306,463043376430113048541660438542),(310,134152365236338),(312,113810125013025),(315,55313890766013748052492302),(316,6161743977814304374806),(317,409860003831472142),(318,544998782669348889),(319,1053962723153895598),(320,355810211166109718),(327,1824024375511933004),(335,14462706763836066160646),(342,8486466153638326837385),(345,995414828620832910),(346,1080993118353195178),(347,9150580471538589622386),(348,1058466323519627465),(349,127007620407462),(350,65289705903524282327285908),(352,66800678634040638034854036),(353,8523229028602338467990),(356,4501415426636499902475),(357,481935193410887691),(363,1053962723422486682),(364,70730646931632093518160014),(366,113813212414094),(368,15906595021),(376,481935193277063238),(377,495439944778072078),(378,495439944778039310),(379,2231280483056645078669690939850766),(388,131955220938833),(391,126456051392551),(394,132505379938449),(397,117112015798416),(398,11677851755),(401,4206317070399367184467),(403,118211795902578),(405,1017933926604423282),(407,14295916658),(408,120410953375858),(410,14430134386),(411,14698569842),(412,981904030141407347),(416,136351656632435),(417,124259109585010),(419,136355885293757),(420,571994192503022884788084400151),(423,355810211233259542),(424,34760565327027762765479967),(425,8523413693231168676015),(426,531473140380483654),(427,531473140380483606),(428,531473140380385302),(429,531472590289027094),(431,119310837670039),(433,7489927595210406977578),(438,63229100089406),(440,6567554350629926445082),(442,968391028141899890),(443,136903627759817),(446,75263491412736369298186390),(447,1117012018962522312),(448,119311374590104),(449,69822218379288214724108320),(451,4464630029826665177143),(452,549489738181656650),(453,7969961801733878521992),(454,549489738181591066),(455,549489187821797402),(457,124259244089458),(458,120410952958111),(465,1080983771162296438),(468,1117021364273741935),(469,1080992568060010586),(470,986407080079573106),(472,517963990832963654),(473,1121523314097250473),(474,12617998487),(475,981870488794849340),(476,391843406298734606),(477,74962034734607802572284018),(481,17594266599438),(482,129208120270962),(484,15436898419),(485,15705333875),(487,12282405017),(488,8855495625550381531290),(489,8375353290849712988198),(496,8523238035801391882410),(499,100615985537169),(500,66524480462880),(505,128653062004760),(507,1121520563573293170),(509,486447590205251631),(510,8670811983985236181024),(511,118209849516210),(516,1062978719843836079),(517,8670987641972487217325),(519,8670987621623938113618),(521,1058448728514699406),(522,549502933797658701),(523,1085496717980852429),(525,64878904459326),(539,4501514521772093308977),(542,837734409595371582),(543,545000433816240184),(544,8634058125027915120782),(546,1080992565644091446),(551,1058472919313989746),(552,56523849896095909200216214),(554,134155586650226),(555,134154512908402),(556,124258908258418),(559,136905641074802),(560,136905640812658),(561,9150643533480057020530),(562,134704402956403),(563,1117016964482875506),(575,1049405241550602328),(578,1049405241550372920),(580,7748465774756885626994),(582,1121524415823536303),(584,131957033476281),(587,8855419042364537307226),(589,15905554491),(590,914324740318781543),(591,517974436394754110),(593,3204893096527730084613490517205018),(596,1085496714558021798),(598,8523364137141049614495),(600,69521278372129900352954400),(602,16375799922),(603,30238650343438),(605,508936997617008665),(606,596757828733772546724802691217),(607,66528171900990),(608,1040432681274720431),(609,4169459582458443063310),(610,8855473083357954695207),(613,26105430022),(614,1035945575932575886),(615,213308745809960),(616,27179171846),(617,22749986822),(618,127008090284239),(619,1040449725315334286),(620,1058466321506164850),(621,824258249557745814),(622,680075981473701917),(623,136903762043084),(624,124259512541298),(625,1080993118353580239),(626,4206100871776381009960),(627,20602503174),(628,66524144877606),(629,213310893555784),(630,15436529783),(631,544997681010171936),(632,391843406298734618),(633,842274846889312426),(634,531483586009358398),(636,549499633517707319),(637,62126433886240),(638,549504033309024303),(639,1278013),(640,85772108693537),(641,85771571142672),(642,1080950781651591198),(646,1085496717980590253),(647,63225878470682),(652,120960977199218),(657,986406526230118514),(666,12483526717),(667,8043618185727237677083),(668,113811198836895),(674,103366643654770),(677,8043708259925788049435),(678,96768164479022),(686,8855279428574112505910),(687,1085494517682487497),(688,531487985532264507),(690,131956831797359),(691,131957100232815),(692,15704383535),(693,549497982371094554),(694,9150639005139001606187),(697,126458199982199),(703,63229301415995),(706,1117010367815278650),(712,1040432681274695731),(720,64878770217022),(722,1117012568717582426),(724,126458199466099),(725,62125561430054),(727,136353804116083),(728,131957099815024),(733,14630740083),(740,517974437468495934),(741,64878568890427),(742,136354877857907),(745,15704481907),(748,64878568759358),(749,131956832059503),(750,14832836817),(751,1067469673812541582),(752,30789479956497),(753,9150562458240732831905),(754,409860003831472150),(755,391843957598109727),(756,1058459725644046478),(757,932357836364963985),(758,102260688543771),(759,1058473471284658290),(760,119311441690777),(761,716137765653635104),(762,63229100089403),(763,981902378725728346),(765,463901001343385614),(766,1053945129088696474),(767,1058466873409683663),(768,1080990919330308294),(769,990912328974811250),(770,70730646931632093517963423),(771,134154512687218),(772,116562259992721),(773,101167351930994),(774,1040449723704721522),(775,986391134678106271),(776,1058448728514674830),(777,25840603807761),(778,846779546565165170),(779,1080949676234367008),(780,10738720910),(781,103366643671154),(782,833232459436818520),(783,8633625698639917998106),(784,453139857111976738960301637702),(785,128657491705979),(786,549505682375499838),(787,136354878636151),(788,131957100691567),(789,120960977617055),(790,120407261962393),(791,134153036587122),(792,136353804632183),(793,136354878374007),(794,1040440377856114857),(795,8670811983992618975386),(796,10604380193),(797,968374535870169230),(798,3959881776),(799,136355885252793),(801,995413729243439254),(802,1040455773166624934),(803,8523382168583801094294),(804,1044962122311065775),(805,932341340871843994),(806,32989308649504),(807,14631256187),(808,1040449725382910154),(809,463919145969901590),(810,113810124955694),(811,1053962173397303322),(812,1117005969500332110),(813,3732416490000810971946652512018458),(814,1040432131183337622),(815,16643465271),(816,16644489273),(817,16644751479),(818,932341891634380959),(819,71032915289033846801662066),(820,1117010365936230430),(821,1116992773750186014),(822,1080977170870689822),(823,12617998506),(824,103366643802285),(825,4353895519991332724758),(826,702628070041542715),(827,102815075917977),(828,103915862761628),(829,120411020517526),(830,1062978718233223343),(832,932341340804694166),(833,16643973175),(834,16644489335),(835,118210050654367),(836,1062978720179241074),(837,1040432681274695830),(838,1058472920119394418),(839,968388282987126926),(840,1085494517078286505),(841,1080992564033478686),(842,1040432130981970062),(843,1053955573106466846),(844,9150404794860983148576),(846,8338770595064497520754),(847,128658296430691),(848,8670956116774760267930),(849,936862535235526801),(850,118761685950647),(851,14430150809),(852,544969643799273504),(853,1117019162029252638),(854,118210050850999),(855,549505682710954013),(856,15704899695),(857,14631010397),(858,129206173802669),(859,34088618819613),(860,517946946456313882),(861,136354006147224),(862,8486484158688973414439),(863,102816753819802),(864,120408805466254),(865,33249407921889691792883726),(866,549502383840280631),(867,8523364152535823220878),(868,65893172495472089247703110),(869,55616786528941771532173456),(870,103366643630231),(871,522480784800964637),(872,8597218666330316988586),(873,36876702141800010991755319),(874,8670987630975357657242),(875,128655075270710),(876,1053944579131490446),(877,118209782366374),(881,1117016964818419826),(882,842274846687944858),(883,136351656902713),(884,517972787932512298),(885,986402131404865678),(886,132505379938511),(887,995413729243398294),(888,130307833036989),(889,119311441510457),(890,8486430115490425069607),(891,9150666051479267631279),(892,66524144861216),(893,11878752288),(894,1085494515534741673),(895,1294399),(896,1058448728581857422),(897,8523382168583667310797),(898,120410617757855),(900,120410953302203),(901,102815008759950),(902,1053962723153674399),(903,120960977617083),(904,8523413693780991590574),(905,103915594293390),(906,96218677321870),(907,7600842272125008134288),(908,1040427732532715665),(909,100065759387671),(910,1058466323049865370),(911,1103448437078949944),(912,129207382008015),(913,14765744330),(914,1040449725315604594),(915,1035946125889749142),(916,972895730905194646),(917,118210788810902),(918,9150512881256066441231),(919,8154429267762761384050),(920,1040449725315760270),(921,1053960524197716082),(922,936862535503962271),(923,1040432130981847154),(924,711602828132696086),(925,120407194779790),(926,69823436008529866393845783),(927,1049458018310078580),(928,131953543487632),(929,36876702141800012065759319),(930,120410617782426),(931,4280162589091381600311),(932,508967234186854414),(933,8560329705972183711912),(934,932356186829086879),(935,1035946124346056878),(936,136355885252797),(937,819742001720664094),(938,842273747041992818),(939,96218407903247),(940,12349530278),(941,136351858450599),(942,8855256894083166822423),(944,124259646742642),(945,1040455773099507878),(946,1058466322915647686),(947,6715263390866586460175),(948,134704805412986),(949,117655462436947),(950,124807925784691),(951,1523835),(952,549489186278096927),(953,1121523315238363340),(955,247715573772001294),(956,846779545021571229),(957,481935193209561117),(958,36876296263881448235851818),(959,134702725243050),(960,35969712453510486592585759),(961,1040449725517127830),(962,508936997617000473),(963,788217356233130129),(964,72544220164525770350887084),(965,986376289995956366),(966,127005942538286),(967,1085494518957400233),(968,126455716888743),(969,7919747131),(970,136903627563122),(971,118761685926067),(972,127005874397230),(973,50031738896413),(975,8523219982912189857824),(976,571992983282041853086264336499),(977,8486488679886492393677),(978,119858982248502),(979,67074169126954),(980,1080990366620901488),(981,1058448728514576526),(982,14161477815),(983,71032915275520298536501362),(984,8043600154838469697559),(985,549505682375163959),(986,100616455323807),(987,544969643799085081),(988,30239791251481),(989,3959816224),(990,4243142982560129671199),(991,1040434330542137494),(992,83015275634702),(993,3357699264821437128733),(994,8671005645374336917646),(995,8634058125577939419334),(996,102815746965618),(997,4482848325663525781442146834940040),(998,1040455770481967273),(999,101167352135839),(1000,101167351980146),(1001,4501523517975896342554),(1002,8855274911782358220830),(1003,1040449725315407986),(1004,36876185511350615042121759),(1005,66528171745309),(1006,100616052662426),(1007,1080993118353596618),(1008,131956026073200),(1009,1035946125620854898),(1010,120960977641626),(1011,1035927979517992976),(1012,549504033309188158),(1013,534850550051423518200377278608),(1014,67078129041455),(1015,50033282244637),(1016,972895731106177177),(1017,118761685827735),(1018,14497276102),(1019,1085494518957662409),(1020,8892389116448459006066),(1021,9150643533480191475826),(1022,1062978720179503218),(1023,120410819068061),(1024,1085496717980950733),(1025,67078129066031),(1026,124259243876466),(1027,127008761258150),(1028,1053962173465280654),(1029,120960977658043),(1030,136354609979506),(1031,123),(1032,101167351947414),(1033,842274297670320242),(1034,8855495628299160641650),(1035,32439284260889),(1036,121510733349021),(1037,1121523315976560841),(1038,120960977658013),(1039,102816619479190),(1040,134704403030131),(1041,124259512311922),(1042,124259512279154),(1043,1058473471284396146),(1044,846779546565034098),(1045,549472143847800858),(1046,1121499123700424818),(1047,1121511768352768114),(1049,128658296397871),(1050,1044962122311327951),(1051,71032952232058840738758770),(1052,1058466323519627468),(1053,1058462474557808840),(1054,1058466322848104590),(1055,1040432130981740587),(1056,121510599155912),(1057,1121520566325100658),(1058,120410080764018),(1059,1058460275534569670),(1060,118761685508210),(1061,136354006221005),(1062,3357699267022003896351),(1063,1080966172600033338),(1064,120960977182834),(1065,9150666051479267893455),(1066,127008023109787),(1067,7932928700348474990728),(1068,517963990832963606),(1069,103366643630194),(1070,824246703410585742),(1071,932333094467453073),(1072,87971601817753),(1073,10671595673),(1074,102816753819818),(1075,1058448728514576498),(1076,8375664083211111284851),(1077,8634058124476749111358),(1078,1058472919582457970),(1079,102266796204086),(1080,1116992771334193214),(1081,213308745850927),(1082,1058459725644292241),(1083,102816485294234),(1084,7933018773990558343304),(1085,1085481321395208337),(1086,1058449279075868826),(1087,32438747398161),(1088,1058472920589369458),(1089,8892389088408227872910),(1091,1121496924475957398),(1092,1523775),(1093,1085463728604979342),(1094,1044962122311000233),(1096,12282388543),(1097,8670987648019868508330),(1098,8670987648019868377263),(1099,1040455772025577647),(1100,1121520564580032626),(1101,134705007009907),(1102,1040428282691272873),(1103,4243192539750297198647),(1104,3357586662186302021646),(1105,1040448076048335047),(1106,842269349196808334),(1107,1058472920589344882),(1108,10671579199),(1109,1099002568590942322),(1111,118208238706845),(1112,1098993770350174322),(1113,113260301246479),(1114,8855364983772758269967),(1115,1058470170803527855),(1116,1017916332539568242),(1117,120410080772283),(1118,71032435525044950306791539),(1119,698125016478736426),(1120,72845455256526777952116878),(1121,1085496716705767622),(1122,9187537021625127215218),(1123,1121523315976298665),(1124,1785979),(1125,119861063303371),(1126,1040455772025569327),(1127,1058466322915647630),(1128,102265185591326),(1129,83571004612695),(1130,136353804386393),(1131,1080992565912526906),(1132,74961296707180927906406422),(1133,115459191160925),(1134,129206643695786),(1135,1117012564825235516),(1136,495422350444281870),(1137,62126165450784),(1138,8117288054694580789388),(1139,103916131229846),(1140,100616052662429),(1141,100616455315570),(1142,515045623493308057539496787994),(1144,101167351988383),(1145,1053945128820097138),(1146,100616052662414),(1147,824246703410593945),(1148,121504155983932),(1149,4464630029828477116471),(1150,932346290217803935),(1152,12483256435),(1154,968375087236792473),(1155,15167873138),(1156,4058693567217867997198),(1157,7933045805483725889684),(1158,8670987641972487307438),(1159,129205234262191),(1160,9187518983037898793074),(1161,6899906535768945041562),(1162,119857371635742),(1163,103366643867802),(1164,14362271859),(1165,16108044397),(1166,517946396499173398),(1167,132503232192687),(1168,8670956117324985655441),(1169,644071375254183978),(1170,136355885293753),(1171,299617156619161784526542594073),(1172,8892393620597305114769),(1173,100615985537057),(1174,72846340961464289745772680),(1175,4501419935184130924573),(1176,129208119681138),(1177,941311152100073542),(1178,55312414747264123628871694),(1179,67078129041470),(1180,128656685785135),(1181,8523287577596651708530),(1182,481928594797748241),(1183,545000979813539888),(1184,62871780463769990797197343),(1185,1080993118353318063),(1186,96217938993297),(1187,124257364795506),(1188,127005942538415),(1189,12550840477),(1190,74960116115560208347357206),(1192,101712409255968),(1194,70730683775565250262589585),(1195,788217906391629969),(1196,8671010163818981802098),(1197,102816619479199),(1199,9187537021627946123378),(1202,3959881760),(1204,66524413354016),(1206,62126366777376),(1207,12415623200),(1208,549472143847866410),(1209,36876480659258542838472735),(1210,66528171753531),(1211,1062978718233125037),(1213,2287607951916737445905),(1214,3357663238224448061471),(1215,101167352111273),(1216,62126433959983),(1218,15705260155),(1219,1116992773615460380),(1220,851283145454321821),(1221,103916399558813),(1222,842272098311438490),(1223,8707921672962785812686),(1224,65288746528713412862705809),(1226,131957100494959),(1227,126457662529583),(1228,1917051),(1229,64878904459323),(1231,1058442131310518414),(1232,842269349196734606),(1233,824254950418817166),(1234,13893034107),(1235,72542264296171569928200206),(1236,495421799681744913),(1237,819742001586921502),(1238,131955220668463),(1239,131949583581231),(1242,9150404802557564420126),(1243,8043708243427744768027),(1244,119856968982552),(1245,8043744286519219970071),(1246,833266547921584281),(1247,120409074098346),(1248,129207314800791),(1249,131953878589552),(1250,10469253151),(1251,66498483964537087903039633),(1252,8523382166934332252302),(1253,1117005969499996217),(1254,126456051982451),(1255,15704998011),(1256,85772242960417),(1258,1053968764628787306),(1260,119856432111632),(1261,126458467934310),(1262,120410952949874),(1263,1035927980054863896),(1265,8670987648569691291822),(1266,16174211127),(1267,680086977596620831),(1269,1080990362393010288),(1270,1116971880411979792),(1271,8486475169635688104086),(1274,981897980947685454),(1275,9150553451042148909206),(1276,120408805474463),(1277,9150512881256066572303),(1279,8633859946850014077069),(1281,15436726383),(1282,986399377256710204),(1283,128658297176175),(1284,1080990366889271354),(1285,16108011631),(1286,544997680473178137),(1287,102815008759953),(1288,116010759012502),(1290,6789108968389319205000),(1291,118210050842790),(1292,535960794941358103),(1293,1058448729051619482),(1294,5030616993865470451630607920750618),(1295,136354072584312),(1296,136355146326136),(1297,824246153520562329),(1299,1085468127255675049),(1300,64878367195183),(1301,1085484072322023622),(1304,1085481322938507406),(1308,129207382008013),(1310,1035941176207663182),(1312,15436013623),(1313,64878568759355),(1314,101717107900569),(1315,15704383567),(1316,15705161839),(1323,8855491084562996314142),(1324,8855419042361449373723),(1325,10134405230),(1327,4353823459647710224415),(1328,87421241901089),(1330,91268995489841),(1332,10604445729),(1335,16107036719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc92229c1e30dc5 0x194c1ad833b09a6 0x37c00780270536 0xc7c339402781c6) (w 0xcee13086a8864b 0x22ac14b834b0ccd 0xd2e1e287f91002 0x1c4223ec3e50e3d)) (q (w 0x1643464481878a 0x1382269c68100b6 0xf144124515878a 0x126e24d87fc8ab3) (w 0x46a2c5c41912ed 0x6622c5c58b144e 0x68c13b45b7836e 0x13542ee86508347))) (q (q (w 0xa343ab80e28b8b 0x17760638a1a81c7 0x16da2fcc2a31075 0x26240e945b7824e) (w 0xccc04686468c83 0xe4437741e183c2 0x194e19a83648ca3 0x332033c32900cd)) (q (w 0xd144fb46678b76 0x3c0e4467386ca 0x13c41dc82010bce 0x135415f88348cff) (w 0x1a6e0468132857f 0x22405a83e70e2d 0x209c23e84548d53 0x70408e8999078a)))) (q (q (q (w 0x115623781fd03fe 0xf1419a83930ff5 0x175c19d858e8727 0xcd44af433b8afa) (w 0x135a1c9c3930ca6 0x604146447d80de 0x1b7e1e281e68dbb 0x25fa370c33705ad)) (q (w 0x22443e7422b8456 0x22a437f46ef8dfe 0x22244ad86fe8e0f 0x80c22886fe8e2f) (w 0x22243778717040a 0x15dc13a85630e0e 0x81649b820384e6 0x80c2ec4273940e))) (q (q (w 0x6dc20e844284eb 0x2943d5441d822a 0x11461dc84f10032 0x12120fec20303f9) (w 0x80c450448586d6 0x110622087308bb3 0x1bbe13581590cdd 0x104e20988bd0069)) (q (w 0x81237fc65d0ac5 0x4d412047078862 0x4d6101864d0512 0xdb2120c8b5134d) (w 0xbf436c436d8406 0x13238bc8970256 0x13e238fc307033a 0xcb414b44f98406))))) (q (q (q (q (w 0x1cc640c83971472 0xe4a3abc12b11d5 0x1e54492475f8116 0x21243e881db08ae) (w 0x80c4934775866a 0x1f3e3f082048f3b 0xd9206fc20301bd 0x80c0c447f98102)) (q (w 0x62e101818a8313 0xa2a146c2030519 0x80c143428b8406 0x38610180e0850f) (w 0x7fa072c20301c9 0x80c14441ff8406 0x80610182008513 0x1ada20dc2030835))) (q (q (w 0x80c25f46b78406 0x13d610184f4897f 0x17222d0c2030b41 0x80c31245c98406) (w 0x127e101849e8c4b 0x1e7a002c2030009 0x80c4bd479f8406 0xd4610183508ffb)) (q (w 0x28a21fec20307f9 0x80c32d48018406 0x1ece10187b28cb7 0xbda418c20310e1) (w 0x80c3db42f78406 0x1fa610187e88f6f 0x1ce2065c2030195 0x80c0c647398406)))) (q (q (q (w 0x33610180cc831b 0x10f241dc20310d5 0x80c127443d8406 0x4de1018136849f) (w 0x502361c2030d85 0x80c01341418406 0x38e10180e2804f 0x199a362c2030d89)) (q (w 0x80c33f46678406 0x115610184548cff 0x1b7219dc2030675 0x13140ff42038406) (w 0x1b763d4857d0ac6 0x1e0a424c0bb0ea9 0x20544ca486b866a 0x23430648718bb6))) (q (q (w 0x1e76235879c8c1b 0x8123a1c46d0e85 0x16bc21f488588d2 0x128e21584a2887f) (w 0x2382444c4730409 0x8ee070828b0476 0xa2a447c8330409 0x17341024891833a)) (q (w 0x22a603980de9143 0x22ae34980790889 0x81229fc4210a7d 0x20042aa48ad8ba6) (w 0x273427085728aab 0x22f63b78204916b 0x812265c4cb09d5 0x1a9c14b44eb8866)))))) (q (q (q (q (q (w 0x23fe05280e091df 0x37a481c2130511 0x11240fe40a98152 0x222a0fec21b0906) (w 0x382224c12b005e 0x189c10249258032 0x24de0ce828c924f 0x8124a7c4b10409)) (q (w 0x7043b8442f885e 0x254e2dd82048ee3 0x20940ed83bd0c41 0x256e4ca82048c43) (w 0x227e1de889f0789 0x158a19cc33900c5 0x26941024945928a 0x135435d883892bb))) (q (q (w 0x24b649685628d77 0x257e2cb84250b71 0x1a161c2c30d15 0x32c2b14961834a) (w 0x259e44285c692c7 0x18e24b5c11d0311 0x1ac14b41b18362 0x1ae635c857680d7)) (q (w 0xe52468c8d10409 0x4840ff439581ee 0x754230845692ef 0x25ee23a843c92f3) (w 0x116c255497f8472 0x260e401856288b7 0x78e0f681e308ad 0x20ac0a5814d0385)))) (q (q (q (w 0xf143a5414d8486 0x7b64c282048387 0x1d2e2b1802f133d 0x16624c4c11d0401) (w 0x2904102499389d6 0x269e4e688ac933b 0x5a24d8c6d90ac5 0x5a60cc819b027e)) (q (w 0x20644d9c00b10f1 0x7940b843a7874e 0xccc48583a701b2 0x3e453480f700ca) (w 0xe5407c80bd0c72 0xbd438f818881b3 0x21453041e58866 0x1f8c498861e85eb))) (q (q (w 0x1fc41bd88df014a 0x14ec12f82f5005a 0x158c2c480d900be 0x40404281030f0e) (w 0x40404280f701de 0x97e3048300810b 0x21607b88af0109 0xbd617182e711c9)) (q (w 0x3dc17a86a5052d 0xac402f8a6901f2 0x1702180c35d010a 0x24cc2d9435d85e2) (w 0xe5614c859901b2 0x263c1ed80530421 0xb9c17283950b82 0xc041b286430be2))))) (q (q (q (q (w 0x3e453480f7010e 0xac4155808501b2 0x17041c3839280a7 0xdec1af85c705e2) (w 0xa642cc8a69060e 0x1b4a172c2b10556 0x11bc1b28393063e 0x15dc2c48a690102)) (q (w 0x20453442e7810a 0x17c17a42f1810a 0xd94263831905eb 0x3dc17385c705e2) (w 0xac415580f914d2 0x14c2bb826105ca 0x2142c480d90b66 0x3642d9830706ba))) (q (q (w 0xda2029c2990b32 0x17c407c80f705ea 0x29a4029808114d2 0x64c2b142b1810a) (w 0xac404083668327 0x14e0428a6900a6 0xdd2158c6ab0409 0x11e42388577010e)) (q (w 0xc9c22f8456810f 0x170c211820485cb 0x13542df808705cf 0xc3418986090be2) (w 0x14c0428a690c72 0x21e43d856280a7 0x1982178c87511dd 0x158a17ac213120a)))) (q (q (q (w 0x18942e34301805e 0xbc42e043078b7e 0xc1c21884290ac6 0xbc604285bf0c72) (w 0x84c09081fb0ca5 0x1944f7809d0aee 0x7ee2b180f70102 0x3e417882911365)) (q (w 0x29a4042863901ee 0x1d4425a42f1810a 0x117413084aa861b 0xd7604087e28633) (w 0x16fc2e3846b085d 0x271a178c2f10b32 0x1a9c1b2829700be 0x7ea1afc08100ca))) (q (q (w 0xaac1af82df0bd6 0x1a9c1b3810d052e 0x16fc1bd808100ca 0x29a407c86390b12) (w 0x7ee04280f705e2 0x11d427a840d0b81 0x12401c865d0aee 0x7a408d816f02d6)) (q (w 0x2402f806101aa 0x3dc1c58365013a 0x19404081fb00a6 0x2142cc80d90b66) (w 0xdac23f84428073 0x117426481b908d2 0x10cc25f40498b8e 0xdec2e380490ac6))))))) (q (q (q (q (q (q (w 0x17142cc80c90072 0xa5c00a82e905be 0x7ec353805301b2 0x1261bc810c8073) (w 0xe3c1fc833d0645 0xb1c1758411071a 0x24c42e082db0856 0x16642d980a5079a)) (q (w 0x5ae20883188193 0x5be21988b31211 0x5bc2b1865d0d71 0x3240b582eb058a) (w 0x171c1b485990532 0x215412c85890b66 0xdec052805f00ba 0x541af80d701b6))) (q (q (w 0xd3402482970072 0x14c04280d901ee 0x1940fd86a70102 0x21407c80850c72) (w 0x1260dc85628073 0x1dbc042803914d1 0x1a413480d48073 0x4c135823480a7)) (q (w 0x3e4534803901ee 0x4fc3e540138c72 0x35c08d800910ae 0x2ec040806500a6) (w 0x3e4534803901ee 0x19a029c0130c72 0x2414b811b03a2 0x2ec0408065021a)))) (q (q (q (w 0x14c00a85f110f2 0x29a407c86390026 0xe4343803901ee 0x8640ff400981ee) (w 0xe608488ae8027 0x158a029c42712c1 0x13840f640678a72 0x3262e986c4810b)) (q (w 0x158a06ac4210409 0x5542b140d98366 0x426452856281b7 0x158a0aac5af0409) (w 0x11442b1416b8766 0x7ee236820482df 0x158a155c76f09f1 0x1eac2b142df87fa))) (q (q (w 0x190413581d285d3 0x7f60fe835685d7 0xf0a178c8150ac5 0x7fa101c2190406) (w 0xd4c2b14319823a 0xcf6130879e8647 0x9d42d9434d8b86 0xd7e3bd853286a7)) (q (w 0x16ca1c3c8b70ac5 0xa0c008438b8bda 0x6447f4011923a 0xe3621b828a8507) (w 0x812008c0110f75 0xdb42df43959412 0x10a42ea436d8b82 0x10a42bd43a78b9e))))) (q (q (q (q (w 0x4c60d981308767 0x169a000c001053d 0xe2c27841b3893e 0x15e214fc5a70aee) (w 0x15da1fcc57d0846 0xff62d380df00f2 0x1a2a211c53f0a81 0x11ec2d0442982d2)) (q (w 0x10be2bb85c30b82 0x1b2a228c2910551 0x4f4102446b821e 0x12ae0ed865c88ff) (w 0x273c25fca490409 0x4d60cf813489eb 0x169a0cbc1970ac5 0x4640c4419f89f2))) (q (q (w 0xb0c21441198316 0x14d4144418b8256 0x222c39644298426 0x11a42e345338032) (w 0x1bc00c818a8a73 0x150606f853f81c2 0x171c2f5c9690aed 0x19062dd89668bdb)) (q (w 0xf141c980590dc5 0x4ac0ed86da8c87 0x279405885370b0a 0x201c32182a88a6f) (w 0xf140958949112e 0x7c44585108c87 0x1a1409580e10032 0x38200fc6410a6e)))) (q (q (q (w 0x7c2b180290716 0x7ec2d3401f83b2 0x224c43641fb8012 0x20ac320c1490a6f) (w 0x193c0fd85c68d17 0x1f0200fc5b3003e 0x7ee09583830a66 0x1622299c06f0705)) (q (w 0x2c429f86a58bca 0x14fe21985630b12 0x1624058850f0aed 0x14fe00f853f0d73) (w 0x59c4a487a11379 0xbbc07246d38256 0x1b4c2bb8079071e 0x29a42c483210162))) (q (q (w 0x14fc00485a70c72 0x158c25982ed01ba 0x1792177c01f0866 0x254299c2610a66) (w 0x169a04ac5630c86 0x14fe03780790726 0x291c058871f81be 0xbbc04a85890aee)) (q (w 0x256176801f0866 0x223408d805b0135 0x229c1f5800b0ff6 0x26e1e2850d0526) (w 0x114c1bf805b0139 0xfb408d846300d2 0xf14286809b106e 0x2407b8a690b82)))))) (q (q (q (q (q (w 0xbbc04a863901f2 0x158c21582ed01ba 0x259200fc01f0866 0x7c2d940698446) (w 0x25600c847c803f 0x1bc00c84d70365 0x15c204dc5e504f6 0xbbe2c185a312d2)) (q (w 0x2562f2809504f5 0x63e00c8a31031d 0xdfe0bd85330ac5 0xbba229c6b90b12) (w 0xbbe00f858306fe 0xa5c15183eb0bdd 0xf1420b81db0686 0x114c39282ee88fb))) (q (q (w 0x38c03784aa8d73 0x1cb64a482130256 0x161439688010ac5 0xbbc23e858d0d72) (w 0xa9c4a0445388a6 0x114e1bf84528d73 0xc2c2f886e712c9 0xbbc2c484d50d72)) (q (w 0x10e434442ef88a6 0x113c2f783030322 0x118c091811a8617 0xa8c14b8439865e) (w 0xf1420b850d0616 0xc2c21c86ec8617 0x1602185c3c50a1a 0x114c2d385eb109a)))) (q (q (q (w 0x2522177c2ef0b12 0x16ca21cc2611206 0x121441a42ef85de 0xf9421f444f89aa) (w 0x10640dd892907cb 0x27410982250236 0x35a0ddc07f06d6 0xf442582c11022)) (q (w 0x19403f8099013a 0x1940dd88ed0c3a 0xc842d7831301ee 0x29a40b380090b4e) (w 0x98430f85c708ba 0x162405884490ac6 0x271406e86390b66 0x16ec177801f0b32))) (q (q (w 0x158c2b585c08133 0x1624058847d0377 0x37431c84490b66 0xbbc2cc89a50132) (w 0x23ec2e34099803e 0x16cc00485a70b12 0xb0617780990aee 0x1d841a181d502e1)) (q (w 0x5b449880650bf2 0x4b61e2830b025a 0xbc0dc88c10979 0x29a409681bb02e3) (w 0x3e4327831301ee 0xb042c480b10132 0x37431c801f0b32 0x5c200fc2ef0b66))))) (q (q (q (q (w 0x14cc4b140998626 0x15042b1412d8162 0x6ee046818a82e3 0x5c2160c5331305) (w 0x1fa42c741718196 0xc2e1a0858305df 0x81220cc50f0ae1 0x11a4177443f92be)) (q (w 0x16ec00f85830b26 0x143c2be42ef86fe 0x16ec177830b0162 0xbbc1a087e9003e) (w 0xc2c05884190b76 0xbbe2dd801f05de 0xbbc4af88850b79 0x2522177c5bb003e))) (q (q (w 0xbc0dd430b8426 0x106604684d68377 0xc2c14681ad0a21 0x216403f88d2835b) (w 0x62c2d3830b80de 0x158c0d6802f0376 0x171c2e1809b084e 0x16cc2c482ef003e)) (q (w 0xa7c04a85888137 0x2562d9809b05de 0x170a04dc32114bd 0xa741d841ad803e) (w 0xf0427b828f09a2 0xd443a184150592 0xc842c1859308ba 0x6ce00481b28377)))) (q (q (q (w 0x6a4225428f812a 0x10942b186f7077a 0x7c190828f084e 0x242d785a70b76) (w 0x1132147c1ad012a 0x1e841de8a450b22 0x16bc2dd812b0dee 0x1d64014896a853b)) (q (w 0x158c0d289810426 0x1494130845d053a 0x165c2c385bd01fe 0x7c06e828f12be) (w 0x6b404a800901fa 0x10940d4874681fb 0x169c2d781bb040a 0x25fc2c340ff8012))) (q (q (w 0x3f42bb80ff12be 0x16ec00f83cd035a 0x8940b440fd812a 0x158c095802f1292) (w 0x18e453481b3084e 0x1ef207fc5c301ba 0x3fc0d4c5770cc2 0x169c00f85890b66)) (q (w 0x25607e80950012 0xcea07ec07f0cb9 0x7c2cf8a5902e2 0x5c60c5856281ff) (w 0x1bc4be84ab0ac5 0x71a0d9c5890d4a 0x8c123893f09ce 0x16740c58563034a)))))))) (q (q (q (q (q (q (q (w 0x64001806f0726 0x169c0d9827b0bca 0x7d42c485c708da 0xf1437b40038d0a) (w 0xe00185b28047 0x158a096c12d0b11 0x15044c1418b8046 0x374096854b13ea)) (q (w 0x61c0c5412d8006 0x165c2c3843f0c46 0x1152096c003025a 0x1fa40c3c6230a7e) (w 0x2542c9856f03be 0x4b400184251486 0x62e00f809501fe 0x15c4102871f1329))) (q (q (w 0x3740c5854b13ea 0x25407f812d0006 0x61c102418b803e 0x257c2de85750436) (w 0x7c001812d0316 0x1612001c0ff012a 0x214c2d340ff8e4a 0x7c1e285c708da)) (q (w 0x1102096c003012a 0x169c153827b0032 0x3fc09685c708da 0x169207fc003012a) (w 0xc04a80ff0e4a 0x2694011898281ff 0x269446b8204825b 0x7c2e1812d0582)))) (q (q (q (w 0x3fc00189a5012a 0x4b609685b8830f 0x25409683ab0409 0x61c07f8003134a) (w 0x3fe3428003803e 0x1624058871f0aed 0x1702001c003012a 0x3fc0d6812d81aa)) (q (w 0xe2d980030c46 0x694014864111c1 0x16642e18563084a 0x20aa07fc3c50046) (w 0xbdc1308019107e 0xb1c25187d90ac6 0x169c06e859f0ba2 0x265425380b10012))) (q (q (w 0x62e09586d8830f 0x1bc0d6c1db0421 0x4ac0c5801901ca 0x2542c480b101fe) (w 0x91431e40e5803e 0xa4140818900de 0x158c0d2856b0b3a 0x3fc4ca818701ca)) (q (w 0x7c2c484a70162 0x3962d98003012a 0x24318801f0745 0x1392072c0e50006) (w 0x884121882b0296 0x50a07fc285043e 0xf14413880700d6 0x3fc31e406b9102))))) (q (q (q (q (w 0x170c1c58563034a 0x7c01185890b8e 0x26940fa8003012a 0x198c09640ff81ca) (w 0xc004801f0b86 0x3fe07f80e5134a 0x17a42f3811d00d5 0x198403c823d0032)) (q (w 0x7c53486390716 0x25406e80f901ee 0x169c07f857701ca 0x170a035c0030012) (w 0x188c0048631025a 0xc00f80ff00d6 0x7e43f850a8007 0x1662035c4390b11))) (q (q (w 0x1ac2b180958866 0x13aa035c90112ce 0x17b42c440e58942 0x25b42eb406b80d6) (w 0x50e37b856281ff 0x38405680770785 0x87c439418790e6 0x8ec1448077015a)) (q (w 0x10cc014834f0196 0x158c32185ea815b 0xd2c2d38261015a 0x171c2c4806b0006) (w 0x62e0148052815b 0x8e2e180230ac6 0x198429f84550fd1 0x170c01186850aee)))) (q (q (q (w 0x8e03585c7015a 0x1662035c181030d 0x98c10640238046 0xa8c3b689c11032) (w 0xb4c18982ff0e42 0x20f2056c94913c6 0x145c3fe80a50066 0x2524056856301ba)) (q (w 0x284402e871c8067 0xca02ec12b0cba 0x1c8a019c59312de 0xcc2c4826111f2) (w 0xce011800305a6 0x1a8202ec9c100b9 0xa9c20c83790506 0x158a056c6bb09aa))) (q (q (w 0x16bc02e859309fa 0x269400185d7015a 0x158a056c0330046 0x2b4234805d135e) (w 0xc01189a50066 0x17143de85a68067 0x16242bb86610e46 0xc01182d30066)) (q (w 0xcdc498871c8067 0x8e00180230066 0xcaa019c0810cf5 0xc1202ec3c51262) (w 0x3942b140ad924a 0x18e42c48a690da6 0x3742cc80090cc6 0x15842e141878046)))))) (q (q (q (q (q (w 0x243318589030e 0x169c0d480230b32 0x61e01180090b12 0x6a6151831105fd) (w 0x6a40d9c8190e45 0xc0c382d30377 0x374011863901f2 0x1fec1c8849a830f)) (q (w 0x214407c839d074a 0x37407c85890006 0x2872011c1870046 0x11a42a180a703f6) (w 0x25d42e340a78ba6 0x22b20c3c39d0b12 0x8c2c48535014e 0x71e1b08a10814f))) (q (q (w 0x174c102881d0b5d 0xc0118187014e 0x61e23488ac814f 0x8c2e980a70199) (w 0x15b40148748814f 0x77e2b185a30bae 0x77a0fdc8b300a5 0x8c1e586f7030e)) (q (w 0x8c2e980cd014e 0x98426e8382814f 0x8c52480a6830f 0x242d7843c814f) (w 0x17042cc842b03bf 0x169a053c023014e 0x1754001869b0b92 0x8c2e980cd0046)))) (q (q (q (w 0x8c2e980a7110a 0x15dc10d844e819b 0x6cc2a1420d88d2 0x225c38b82a3030e) (w 0xf2c2c485d5063a 0x158c03587ba830f 0x169c109821f1292 0xf9432441b38d36)) (q (w 0x1aa108c3cb0d36 0x158c144828d04b6 0x169c2c481b30422 0x2532035c1870d36) (w 0x1604099806f0102 0x69c25e85168267 0x6ba0b1c19d02c6 0x10d40b184cf0036))) (q (q (w 0x160410a821700f2 0x1e448e82610516 0x10b418e81330b4e 0x1ac2c985d50b02) (w 0xc01180a7019a 0x4ce3de857a8037 0x19820b1c7bd0aed 0x29c00180cd00d6)) (q (w 0x8342d381630046 0x1ac1e5801b0b12 0xc01180a7019a 0x175421085d68037) (w 0x4cc21085c282c7 0x235c2d381630436 0x1ac00d844510a6 0x29c01183cb019a))))) (q (q (q (q (w 0x255409b401b8006 0x18e42e080090b4e 0x77c04c831c80d7 0x3e407b80a700d6) (w 0x8c06e85c10c72 0x10840ef406b8036 0x6c2e0806b0b86 0x3f4244401b8046)) (q (w 0x25240b0833703b6 0x29e40c885080d7 0x13d2066c01b0c19 0x8c06685a708da) (w 0x3740fd40cd8b8e 0x4ce4cc87b281fb 0x20c209bc5230b4d 0x33401189cf1492))) (q (q (w 0x171c0998576819b 0x5862e585888267 0x1a6c2d3846d12b9 0x58e2e380cd0006) (w 0xc0b1806b0d61 0x170a001c01b0046 0x11bc2bb401b81aa 0xc2f5858880d7)) (q (w 0x1ac40b040d58b8e 0x18e407c80f70132 0x129400d80dd0b82 0x1ac06a85890b82) (w 0x8c2e380cd0006 0x1eec13081348007 0x3362e9895a8037 0x15e206ac0031141)))) (q (q (q (w 0x17341ca41358766 0x280c48080d482c3 0x98450240d58006 0xb4c203841105a6) (w 0x149c3b882f482c7 0x2b20c3c5c70446 0x19404f8973058a 0x149c0c385a700fe)) (q (w 0x1acc06a82130446 0xe2c287857712ea 0x16242e380030b66 0x58c2c489651202) (w 0xc1e480d50b12 0x24040b040ad9202 0x58617385be81ab 0x17042c485f50b7d))) (q (q (w 0x4da056c003015a 0xa5a09bc06f00f2 0x8120b1c6090d1e 0x84c32d41878c66) (w 0x6be0e784da834f 0x6ce4cf89a30235 0xe2c0d3c1a70511 0x1ca414b41cf84c2)) (q (w 0x182c29341df8be2 0x17b44b282130446 0x2b62c480ad0b8e 0x1a8a0fdc4310b7d) (w 0xc4c017804b055a 0x282c50185630372 0x24493402f8862 0x2b432780030097))))))) (q (q (q (q (q (q (w 0x16fc5348639005e 0x2407b800301ba 0x12c056402f815a 0x158a025c80f0006) (w 0x280c21883131242 0x16fc31c8a0b027a 0xc06e802f0096 0xbe2638003815a)) (q (w 0x170c2bb84750fd1 0xd342c4404b8b32 0xbc3b7804b015b 0x2b601780ac8097) (w 0x14fc2e08a190b41 0x16cc2e185770bca 0xbc02580ad0b12 0x6e611381cc805f))) (q (q (w 0x69a0e6c08d0fc5 0xe2c2c4876f04c2 0x8362768204834f 0x69e3b7802f034e) (w 0x158a108c7df0731 0x15fc2df421f891a 0xd32056c589015a 0x734110c589098e)) (q (w 0x9c0378620839b 0x7342d384770536 0x166405682210b7e 0x9e0d383850006) (w 0x181a056c8b50409 0xcc43b783ad08b6 0x24c41cb41cd84c2 0x1b3c223879a8443)))) (q (q (q (w 0x162448d83fa8447 0x1ec413d851e8477 0x135426b837b0032 0x1bc03c80710b4e) (w 0x13541b986c6848b 0x91612283c2848f 0x66600c89890331 0x98e2cc84250b85)) (q (w 0x1162140c84f0b05 0x67a141c05b00b2 0x15415e419f8012 0x6a438e876501f6) (w 0x206405e82a30572 0x3ee4e082d301ee 0x84c22c805b0141 0x47410081ff0382))) (q (q (w 0x1ebc14b88070016 0xf0a050c3c505a2 0x7240ff41998332 0x3c09080250402) (w 0x17c43f981de801f 0xf0a0d4c2970542 0x180a007c0df001e 0x72638182cd05c6)) (q (w 0x77e1b584d50b7d 0x158a142c377048d 0x1dbc4ce428d8e6a 0x77e0ef88d4851f) (w 0x158a092c1250ac5 0x56c2b1415782ae 0xde0bb803682b7 0x158a0cac1950ac5))))) (q (q (q (q (w 0x66c2b141b7836e 0x4ae09585628337 0x158a14ec1770ac9 0x6442b1402b8056) (w 0x49e09385628323 0x159a0dac1b50ac5 0x102c2b1429f82ee 0xab63a685628543)) (q (w 0x158a15cc7130ac5 0x1a442b142bd8e2a 0xb1e33e85628583 0x5b2164c8750ac5) (w 0x5dc388416d82ee 0xb9e44e856285c7 0x158a177c8950ac5 0x18442b142f58a1a))) (q (q (w 0xbfe340856285ef 0x158a188c8fd0ac5 0x18142b1431d8d2a 0xcee25685628657) (w 0x158a1a5c6710ac5 0x48c2b1434d89e6 0x5760bb815c8247 0x158a1b0c8c50ac5)) (q (w 0x26842b143739346 0xde60bb874e86ef 0x158a1c1c17713c5 0x286c2b14385944e) (w 0xe560bb87908723 0x158a097c177025d 0x231c2b141d383a6 0xe8e0bb85fc8733)))) (q (q (q (w 0x27fa1d8c17711e5 0x220c2b143b382ee 0xf9636885628783 0x158a1fdc9570ac5) (w 0x21f42b1440b921e 0x106636a8562882b 0x158a21ac6650ac5 0x192c2b144398f42)) (q (w 0x10262048562887f 0x158a13fc17704fd 0x1c042b144418dfa 0x11262608562888f) (w 0x158a0e5c1cb0ac5 0x24c2b1444d8f0e 0x113e48f85628127 0x158a229c7cd0ac5))) (q (q (w 0x219c2b144599116 0x11be39b856288b7 0x243223bc9430ac5 0x18dc2b1448582ee) (w 0x12363df85628913 0x158a010c1770041 0x12a42b143e187c2 0xd261a485628937)) (q (w 0x158a251c7190ac5 0x12f42b141318262 0x5460a88562894b 0x120200bc0170ac5) (w 0x134c2b1448182ee 0x12a62c58562894f 0x158a071c0e30ac5 0x16dc2b144ab8bba)))))) (q (q (q (q (q (w 0xbae1758562895b 0x158a0f0c17703c1 0x5dc35444bd8f8a 0x107620e85628983) (w 0x158a209c4130ac5 0x5dc36e44cf8eae 0x134e438856289a3 0x158a0b4c1690ac5)) (q (w 0xb0c2b141b18362 0x70e0bb81c28587 0x158a0ccc1990ac5 0x8ac2b141b38366) (w 0x5de0bb818e8457 0x158a04cc0990ac5 0x242d3418f92aa 0x136e07b806689af))) (q (q (w 0x13762e386750b65 0x5b4466845105a9 0x15e42bf856e85ab 0x2cc08943f987f2) (w 0x44e00185508167 0x132a228c10700cd 0x238c4e1436f86de 0xdd61ba81a88997)) (q (w 0x1c9a272c0b505fd 0x52445f44e78662 0x13d64b4858889e7 0x29411f892301d9) (w 0x7fc037807b029a 0xa1c0d0812109d2 0x218408140ed8436 0x53607b89450243)))) (q (q (q (w 0x68608080b507f5 0x53607b814d020a 0x16fc3b7826101da 0x13d407b84d70b12) (w 0x101a076c1131482 0x195446782d30876 0x3b607685c6847f 0x155a143ca0b051d)) (q (w 0x93c26b428f92da 0x3bc03e81048877 0x5ec2dc44e987f6 0xac3c5417b92da) (w 0x3dc31681050202 0x3b4263828689ef 0x3ee07d872081db 0xa1e2c4826312fd))) (q (q (w 0x13f607680230aa1 0x402285c4f50b8d 0x142a286c103128a 0x18f20a6c4fd029a) (w 0x8020bcc26102f2 0x5e203dc07b023e 0x5342c484a10436 0xa64466414d8b8e)) (q (w 0x64429b417986b2 0x118c3b1805b01ea 0x24c40f3811b094e 0xf1417a81230ebe) (w 0x132c10241e78992 0x15440f38a6f0436 0x3b40118683029a 0x80407f85928403))))) (q (q (q (q (w 0x534011855103ce 0xa8c46640ff81da 0x2ca100c417052e 0x1ec4b882430296) (w 0x7044b28217042a 0x10cc2d182010686 0x16f42c98261040a 0x3fc36f864f09ea)) (q (w 0x1d7c2d383c50d06 0x534011855103ce 0x46a03dc1f501da 0x1a0c45e40b38272) (w 0x15440f38a6f01ff 0x4e6076814d0046 0x8041a1805904e1 0x1a0c10284330b32))) (q (q (w 0x8c2a881e7078a 0x4e436f864f00f6 0x8e0fa80ed029a 0x12c12280190509) (w 0x12e01180ed03ea 0x16ca03dc36b0d91 0x1ffc14b4139913e 0x53606182fe8297)) (q (w 0x3e2100c1c50f4d 0x8042c4421581f6 0x1dbc169840d0292 0x107c100c97b04c6) (w 0xca10bc023098e 0xb84100403386f6 0x80601184c7042e 0x16240e2876f0f4d)))) (q (q (q (w 0x4210bc2b50292 0x460fa854f1376 0x90e2d383f5113e 0x6fc02183db0605) (w 0x10d430c819b057a 0x85c20282430caa 0x8042c480ed0ede 0x1f4c05885508087)) (q (w 0x10c07b80670b66 0x8043b782c50b12 0x4e42c440438b4e 0x1dcc2d38043080e) (w 0x107c10080ed0046 0x21340084043850e 0x1f5402580118b4e 0xb242c4876f07ea))) (q (q (w 0x20aa09cc2010086 0x24c22880a50a6a 0x4fc23284930702 0xf6c2a681bf0e82) (w 0x2374203814907aa 0xa3415682c90ede 0xa5432a85df050a 0x8c2c48139059e)) (q (w 0x40a049c0ed0086 0x24c31c810508a2 0x1b12021c0430592 0x98c21d409384c6) (w 0x10e02182868273 0x4fe3b78a6f0d89 0x10e01184c70086 0xe742c48261095d))))))))) (q (q (q (q (q (q (q (q (w 0xb4c20684110e46 0x66e02181570ede 0x1954180804b0fa9 0x66c01180ed050a) (w 0x443a587d48097 0x12c2c483f50086 0x10d2008c76f0336 0x55c2c480110df6)) (q (w 0x8c263813f0086 0x8c263876f0126 0x26bc27b82148023 0x8c3b780ed098e) (w 0x131c143801108ea 0x9e40c9404b8046 0x6c42a8830100f2 0x16240ab84d70c72))) (q (q (w 0x11d42c481c500ce 0x10e00880f70086 0x8c02184c7027d 0x12c09c80108087) (w 0x4601184c70086 0xa5c021c32f1085 0xfdc15082968097 0xf1440d83610086)) (q (w 0x138c2c4817b0127 0x442a88023078a 0x10dc2e1413981da 0xcdc110839d0f76) (w 0x169c23d88bd04c2 0x442c4876f0a2a 0x154409c802f01da 0x29bc27c402f81da)))) (q (q (q (w 0x24c3af81398b4e 0x4407680230ede 0x1d7c2d3413f805e 0xbc09f82810556) (w 0x8120bdc0ed0022 0x1dbc0bd82630be6 0xa5a017c13f005e 0x572021c043090a)) (q (w 0x10c049413f883e 0x8420aec3c51036 0x174050886d09e6 0x240ae80f7078a) (w 0x135c23d80ed0022 0x286011876f005e 0x984050838b0d15 0x154431c8a690a7e))) (q (q (w 0x440ae83c50ede 0xbc2c480ed0046 0x28449884e88143 0xbc07b801101da) (w 0x70c08a813e8143 0x5b4168829707de 0xb5202ec3c500ba 0x574050805d078a)) (q (w 0x3b4011802f0012 0x8c263801103ea 0x3dc09081048023 0x1702017c02b0047) (w 0x25ec02ec5c30842 0xc644d840a18022 0x4409640ed80de 0x135208ac5c30d06))))) (q (q (q (q (w 0x1740cf412186f6 0x444e7811480bb 0xbc07680f2822b 0x149a076c0f70022) (w 0x1624090812d902e 0xdec096413f822a 0x154409f81a7039a 0x10842d385f31482)) (q (w 0x170448d842f0b42 0x162405081f50b86 0x172050c1150022 0x1760508011139e) (w 0x26c2050c29f1179 0x1d40fe41158caa 0x279432f80ec80eb 0x131c07f40ed80ba))) (q (q (w 0x26434b40ff80ba 0x15a407b863901f2 0x7d4285856901da 0xc07f805d0022) (w 0x15dc008c05d098e 0x3b6044817080bb 0x125a07fc01107f1 0x4b600c830104f6)) (q (w 0x138c2c481cf0aa1 0x3fe1e4876f01fe 0x4fe11381b30221 0x3cc2728311045a) (w 0x3fc32a805d0112 0x18a445e40f38992 0x16fa079c0f301ff 0x532079c0f308e2)))) (q (q (q (w 0x282445e414d8112 0x5b6116860a82bb 0x133416984b102c1 0x1324079876f0f2a) (w 0x3cc399816180ba 0x18a44a7417180ba 0x5841e3882502e2 0x586079805d0ede)) (q (w 0x270419b882f0415 0xf1c412417183b6 0x4b40ae417182e2 0x5c43ea87950962) (w 0xc0426480f300ba 0x1ccc258412d82c2 0x19c272813e82bb 0x1954044816d0622))) (q (q (w 0x19c3ba832a80cf 0x3cc096805d029a 0x24dc0ca40678992 0x89c095811b02ae) (w 0x174115878d0426 0xf7a079c4c900ce 0x3cc096c3cb043e 0x1324033805d0256)) (q (w 0x161c02385a081e7 0x26c209fc58d0b1e 0x19c02e812b0126 0x38a0abc4c901e6) (w 0x112437f821300de 0x55c18087d503b6 0x19c02e812b01e6 0x1740958093022a)))))) (q (q (q (q (q (w 0x19e264806701e6 0x29a418083cf0365 0xbc47a40938c72 0x15dc07b809301c7) (w 0x46a049c01100ce 0x5240cb83cf0362 0xc0426682c50dd2 0x2431c8a690b7e)) (q (w 0x45616c880881e7 0xc041b980f3104a 0x170426d83c70c72 0x19c2bb80090126) (w 0x8943c640938022 0x18e453483010366 0x18e2071c0f701c6 0x442bb80e3031e))) (q (q (w 0x3cc01789b081e7 0x15dc049812b01c6 0x23d2017c01100ce 0x195407640678caa) (w 0x38e26381128127 0x8fc01740ed805e 0xbfc05a84dc81e7 0x3b407985890112)) (q (w 0x10a2079c05d0792 0x45431d8311016a 0x195402e80f3029a 0x2d601784c701da) (w 0xf02079c7330229 0x17c47581e3024a 0x195404482ff0622 0x4940a680f2824b)))) (q (q (q (w 0x2d40768655005e 0x1e644b240b580ba 0x17405a80030a92 0x131c05a805d0126) (w 0x19c2a84093805e 0x44049857701ee 0xbe01784c70006 0x2572033c7750c4d)) (q (w 0x1aac01785530862 0x24e00180110a8e 0x442bc8431030d 0x4443740b5805e) (w 0x3b64ae80b5816a 0x3b2079c5cd00cd 0x2d401780f303f6 0x26bc01740938126))) (q (q (w 0x1c741ed8a10816b 0x2242af80c30d42 0x24c017838305a6 0x1edc29340c38226) (w 0x162426e8261030a 0x17426480c30226 0x11f404940c38b8e 0x30e264805d0186)) (q (w 0xbc076c5690409 0x3ce02e89a50186 0xca402f85e30fb9 0x214c3fb83690f5a) (w 0x16bc15384d5011e 0x24c06183cb01e6 0x1462049c11300ba 0x6a079c337056e))))) (q (q (q (q (w 0x442c485c1029e 0x1744d280c3005e 0x20c42f401b8126 0x23a407b81030202) (w 0x6c049c57701ee 0x50200dc0110226 0xba061c02f0ede 0x44e2e1858912da)) (q (w 0x10e1e2881b0085 0x27c3048847052d 0x2854032837d0016 0x3e400480f700fe) (w 0x2e534822d0c72 0x135c239876f0169 0xbc00580430226 0x2e089801b00ba))) (q (q (w 0x238a021c02f0142 0x193412d825d000a 0x275423881a5029e 0xa7c008804313d6) (w 0x16061802f0016 0x2c1e3882500b9 0x1407f815d000a 0x1522002c05d0016)) (q (w 0x2840174043851e 0x47400c8118813f 0x206c2d38645048e 0xa7c00d83cb08e6) (w 0x2c002809f005e 0x644e48508813f 0x115c22f80071352 0x69400d81db066e)))) (q (q (q (w 0x1c942d340a1805e 0xa7c02e80a1027e 0xbc04f80050016 0x170c01781a50f76) (w 0x13ea002c02f0086 0xefc11d40438a6a 0x27e017800b0b82 0x285406b803d04bd)) (q (w 0x1fc03280bd06fa 0x8b431c80f71032 0x2c42b5403d94d2 0x1624017876f0b66) (w 0x170a050c00b0b82 0x206c050803d06c6 0x1dbc1e5809f0b7e 0x1744e2829f0036))) (q (q (w 0xbc00585c1029e 0x29a2005c0050b12 0x17400d800502da 0x6c26385510016) (w 0x2e19a8978800b 0x6e00d84c70225 0x1400d80110125 0x11c43cf8552800b)) (q (w 0x9c2ab82610f26 0x6e02e80050b12 0x142ed833d0501 0x6e02e801b0b86) (w 0x17400280270aa1 0xdfc2ac895e805f 0xbc140866d0bb6 0x6e002801b00ba))))))) (q (q (q (q (q (q (w 0x1400d8995004d 0x113200dc55100ba 0x5444b340278106 0x98c48080110aee) (w 0x10a017c01b000a 0x174002802f0982 0x139a017c5c30036 0x544183403d811e)) (q (w 0x98c00885770ede 0x1622021c01b000a 0x10c049c1a50f76 0x133c00d40438b86) (w 0x10c01780110aee 0x35200dc5c30126 0x173400285db1336 0x10e079805c805f))) (q (q (w 0xc004866911a1 0x6c00180050cda 0xbc07981d88007 0x176c00885770006) (w 0x6c0048627000a 0x3dc01381a0805f 0x144d6843c804f 0x24e00d84d708e6)) (q (w 0x24c49886c30b81 0x217400c87b5023a 0x9c4d6810111ee 0x3dc1f380050b12) (w 0x6c2bb8003005e 0x222426b40278022 0x11b405c81d8805f 0x4142e384251446)))) (q (q (q (w 0x135c00285990206 0xc008801b0aee 0x112001c5c3004e 0x792013c12f072a) (w 0x47409780270032 0x135c2df829b01ee 0x10943b7802e804f 0x6c2e180050b32)) (q (w 0x6c2bb8a6902da 0x23c2017c0030022 0xf9c0804045845a 0x40a022c0f7008a) (w 0x15dc07b804511d2 0x6c001802f0022 0x10f200dc0e30007 0xbe2e680051406))) (q (q (w 0x16242e380690a4d 0x1a604b8236808b 0xac22c812b0aed 0x24e00d80030022) (w 0xc6c15d89f70551 0x8a43c784010886 0x113c1c282c107da 0x2241618a110236)) (q (w 0xc002849b0f1a 0x1ed204bc12b0036 0x71c1b282c300d2 0xf8c191808f0676) (w 0x4ac04b83cb0f1e 0x6c002809300ba 0x392017c003005e 0x442b785710682))))) (q (q (q (q (w 0x27e2034c02f000a 0x1a402280938216 0x7c2c140458036 0x21fc288401f8866) (w 0x11601780450b12 0x88c2a1409792a6 0x27e23485930b7a 0x7ac415817d0515)) (q (w 0x25c2198583136e 0x16ec0178005013e 0x6c03483e7008a 0x27ec04781a2808b) (w 0x25c23485af13da 0x6c034802f000a 0xbc002801f008a 0x23a42bb401f808a))) (q (q (w 0x11607b801b0022 0x116022850d0035 0xbc00d80050981 0x1372017c0110aee) (w 0x6c08081030126 0x7c2c480110aee 0x4600184c7005e 0x7e0028a030409)) (q (w 0xf4313402f8ede 0x1740088005005e 0xf9c00d402f8036 0x193c033801e807b) (w 0x174008801b005e 0x6c0088042803f 0x7c267801a805f 0x1f42021c05d0022)))) (q (q (q (w 0x762033c01b0022 0x25bc0334069805e 0x10c03484330b06 0xe4a034c05d000a) (w 0x24f42e04093811e 0x24c2c485990a22 0x1401e80430cc6 0x6c02e801f0022)) (q (w 0x1d6c4ac403d80d2 0xf1403380930dc6 0x2ac00d8011000a 0x1402e802f007a) (w 0x144c94011803e 0x193c26b85c708da 0x131c0088045005e 0x1611c80038006))) (q (q (w 0x4600183c908ed 0x6e00182d31089 0xc16983870792 0xbe22d8002803f) (w 0xf60018011018e 0x95a021c629134d 0xa022c003040e 0x9a4001405d83a2)) (q (w 0x1a60ac800280cf 0xa049c15b0005 0x31c001409783ba 0x28605f8002813f) (w 0xa055c0c50005 0x2dc00140b1849a 0x2de0608002816b 0xa05cc0bb0005)))))) (q (q (q (q (q (w 0x95400140bb84a2 0x2fe1298002817b 0xa060c2570005 0x75c00140c381b6) (w 0x31e1248002818b 0xa06ac26b0005 0x19dc00140db8496 0x3963bf800281c7)) (q (w 0xa079c2c70005 0x1f2400140ff8e1e 0x44e33780028217 0xa08cc3d10005) (w 0x208c001411d9132 0x3ae0758002824b 0xa097c70b0005 0xbbc001413f90b6))) (q (q (w 0x53e31780028283 0xa0a8c2f70005 0x207c00141098212 0x566343800282af) (w 0xa0adc6bf0005 0x1b34001415d90ca 0x5b6489800282c3 0xa0b8c6150005)) (q (w 0xeec001417b9026 0x61645d800282fb 0xa0c7c8b10005 0xd2c00141938d3a) (w 0x67e45c80028337 0xa0d0c34d0005 0x136400141a39296 0x6c61bb8002834f)))) (q (q (q (w 0xa0bac1750005 0x1ab400141b386f2 0x70e1c88002837f 0xa0e2ca0f0005) (w 0x151400141c7922e 0x73e0e98002839b 0xa0e8c98d0005 0xe8c00141d38ef2)) (q (w 0x7661d8800283af 0xa0eeca170005 0x102c00141e38eaa 0x7ae20a800283cb) (w 0xa0a2c1450005 0x20b400141f58832 0x8064c5800283fb 0xa103c4090005))) (q (q (w 0x9fc00142119052 0x85e1da8002842b 0x11a10fc2df0005 0x202c0014047800a) (w 0x24604880028443 0xa111c9110005 0x72c0014225888e 0x8b637280028397)) (q (w 0xa0afc15f0005 0x24ec001423984ca 0x8fe40280028477 0xa107c20f0005) (w 0x26fc001424390d2 0x91e23b8002848b 0xa124c4890005 0x1234001424b928e))))) (q (q (q (q (w 0x9464068002849b 0xa129c3e10005 0x183c001425590ee 0x4c6098800284af) (w 0xa036c06d0005 0x5c001425b8aba 0xc60188002802f 0xa12ec2f10005)) (q (w 0xbac00142618956 0x996424800284c7 0xa134c7090005 0xba4001426b897a) (w 0x9e6002867e84e3 0xa0b7c16f0005 0x104c001427b8dde 0xa06269800284ff))) (q (q (w 0xa143c61b0005 0x140074003846a 0x3e15e811a800b 0x10a084c2550212) (w 0x26641024043807a 0x18a42708573046b 0x10e021803d078e 0xf41e3836d1049)) (q (w 0x27c060403d8086 0x61e4cc81868087 0xfa41d3428d8126 0x964049828d026a) (w 0x19841444135817e 0xa3e05084ff051b 0x66209ac09f0269 0x169c2bb855100f2)))) (q (q (q (w 0x3fc3a2844f0ca2 0x164030805d030a 0x2c40e08633007a 0x132063c135018e) (w 0x13613780d301a2 0x13418a83a50491 0x46c07f81950276 0x95401a8061089e)) (q (w 0x27c026c27103d6 0x31c01e81310086 0xbec20e4043803e 0x3c1cd874507ca) (w 0x304030844f0236 0xa3c098804504aa 0x10e02180c7007a 0x3e4050804d0289))) (q (q (w 0xf40988093003e 0x12602484a4803f 0x1242cc832505ad 0x16fc050855100f2) (w 0x15dc00f80f90c72 0x4c4319804309ae 0x131c01e401f807a 0x8b40df401f803e)) (q (w 0x4f4456404383ba 0x131c17680910b9a 0x13601e801f04c2 0x266450384c71141) (w 0x64c23340c784c2 0xf1c06384c703b6 0xf402680c784c2 0x7b200fc09f003e)))))))) (q (q (q (q (q (q (q (w 0x127c2a7403d8c52 0x282c2768274809b 0x87a069c01f0b66 0x3fe06984c70cc2) (w 0x34c07f80870c71 0xf240a040878126 0x3e405c802e81a7 0x7c04380d301fe)) (q (w 0x3fe0d1811a810f 0x7c4c284ed08fd 0x1dac2074087810e 0xe140b986b307fe) (w 0x31405c80bb0022 0x81c04980870386 0x4600f85b30792 0x7a431f88cb0951))) (q (q (w 0x15c02f820b031e 0x78c0b882ed0992 0x24c008809103b6 0x812008c087003e) (w 0x4409e8131819e 0x92c2e68087003e 0x460438011078e 0x6c209ac4c7048d)) (q (w 0x89c3ac413b8602 0x8ac06181910236 0xf2409a836c827b 0xf1c12540118022) (w 0x29412c8370826b 0x5140b882650a76 0x16cc09a81db0126 0x460438011003e)))) (q (q (q (w 0x18ac07780d10491 0x5140f5806100b2 0x3aa00fc0ab03ea 0xa3412c8185093a) (w 0xf2400f85bf0b82 0x10fc38640878022 0x2ac00f808701ee 0x9aa00fc0110792)) (q (w 0xcac043c0d30caa 0x4d60088017003e 0x189c2dd808704e5 0x4400f8135002e) (w 0x21e00b832a803f 0xbc1e3828305fd 0x4d6008801f0156 0x5c09a8a07124d))) (q (q (w 0x7c00880ab005e 0x7c055802f1332 0x2dc01741358022 0x21c00fc01f0022) (w 0x249a043c011026a 0x7c0438a07002e 0x7c09a89850022 0x53406384c8803f)) (q (w 0x21e00f80110156 0xbfc037808311b1 0x2442d985a7016e 0x70a063c01705da) (w 0x31c5018131016e 0x4400b8627010e 0x131c15a401f803e 0x24c01783c903ea))))) (q (q (q (q (w 0x21e00880ab003e 0x7c26385a10b85 0x5c2b980870b82 0x9c408a40878022) (w 0xba063c0170caa 0x7b2017c0c701a6 0x15cc063802f140e 0x2dc0438011002e)) (q (w 0x3dc274402f8022 0x31e09e86c0810f 0x31e06380c504ad 0x44017808905fd) (w 0xf1c12585a904e6 0x31c0e180cf002e 0x2dc0178011003e 0x17643d840118022))) (q (q (w 0x1adc298401f8786 0x3e2017c55b0ea6 0x26c2bb40c78172 0x26e1a085a70b66) (w 0xb9a054c0a90755 0x210411040cf836a 0x34e26a82bf04d2 0x171a08ac3b91369)) (q (w 0x4c62bb825907d2 0xa9c32281911011 0x4c405f41358126 0x15341ec88088283) (w 0x1740a0414d8126 0x132400881230236 0x50604983cb0186 0x15d20b8c3a90409)))) (q (q (q (w 0x5ce2bd857106be 0xd442d9418f8a8e 0x3e409180fe8327 0x24c06183cb0282) (w 0x15da07fc4c90022 0x46c13d80f907d2 0x171c0f5825504b2 0x3fc00884c90882)) (q (w 0x169c08a85768247 0x96400c80d3022b 0xf2c02280bd0212 0x171c06a83b681a7) (w 0x2f412a82590236 0x4426480d30882 0x64a069c12301fe 0x154404c8599008a))) (q (q (w 0x135c2e080f90c72 0x3fc09180d301ee 0xd1c22b40458992 0xd5a069c33509aa) (w 0xc7c365807303be 0x7bc0878457096a 0x46c118826303e2 0x3fe31885a70186)) (q (w 0x12b400c83b90aed 0x24c02483cd01fe 0x26d406985a70186 0x11409f809704b2) (w 0x1b84024c4c90022 0x115a069c0450126 0x24b207fc1f1066a 0x1bc411984430082)))))) (q (q (q (q (q (w 0x115c3a882950d4e 0xfb40db8035066a 0x4407f811b095a 0x11405f80c30992) (w 0xfa40b840418126 0x1bc422140ff831e 0xaa414882bb0247 0x49c1f681b70582)) (q (w 0x18c407f80670236 0x2fc12c80d30082 0x24c26480111332 0x16ca020c0490186) (w 0x1b841de842b0efa 0x19c04c84670b32 0x3dc07c85c10c72 0x25c4cc80bf0082))) (q (q (w 0x132402281490126 0x132020c0450216 0x27c02040458d26 0x37c24f83488093) (w 0xff4017404d8b4e 0x29400881350172 0x12404983cb0082 0x2e43598656805f)) (q (w 0x1240498041014a 0xbe02080c7005e 0x73404f8769029d 0x24c020899901b6) (w 0xa04102402f805e 0x1db402b872a8093 0x44c12c83b68133 0xbc05c85c7013e)))) (q (q (q (w 0xda408a40d38082 0x15c02f825907b6 0x65c0898019120e 0xbc0698011032a) (w 0x39413640ff8082 0x3fc06c811b03aa 0x34c00884c90882 0x1040638041005e)) (q (w 0x24c0628252805f 0x4401781430796 0xaa4149830c8083 0x8440ad811b0476) (w 0x244176817b035a 0x4ac0ed86db0186 0x34e0ed825308de 0x106008802f0082))) (q (q (w 0x46c1078209042d 0x30c1e5878f07be 0xbc020812b0126 0x68422440e58022) (w 0x3940ca81cb01b2 0x4401780410256 0xbe008802f01a6 0x10623a81731355)) (q (w 0x18c46d838d14b5 0x11cc2e18297065a 0x6442d3814d05ba 0xf7430083e30fea) (w 0x7bc12c81a30ba6 0xe6408d805d017e 0x44017881b0186 0x1f92031c0930796))))) (q (q (q (q (w 0xb3424982970566 0x153437583d905f2 0x1cf41e140d38022 0x43c52b848b0146) (w 0x64418083df001a 0x68c04980d30032 0x2fc0f881ef02b6 0x30c1cc811b00ba)) (q (w 0x34e008802f1036 0x7a06cc07b0b4d 0x340878a570146 0x124c0a680190602) (w 0x169c23980d301b2 0x206c0318299054e 0x68c29d815b0ba6 0x17405f81f103de))) (q (q (w 0x24c1e583990236 0x360618011005e 0x15dc23a809312b5 0x24c2e9800d003f) (w 0x18e23988ac801b 0x11141d587c30845 0x96414540a3840a 0x46c02e80bf01a7)) (q (w 0xbc04983cb0732 0x340ce80c30022 0x174c020895a801b 0x46c0d180f88083) (w 0x4404983cb0732 0x36006802f0186 0x1114026405d813e 0x1162d3804509e2)))) (q (q (q (w 0x1740228855003d 0x2c405280930ba6 0x340638011001a 0xf0c4558204801b) (w 0x6410e871d14ae 0x124a00fc47300c2 0xebc1eb83451206 0x33c08d82010872)) (q (w 0x7c16b8035048e 0x1d14323889b0b4e 0x1640308259072e 0x95406080bd0212) (w 0x7e0068011005e 0x11608d80d50179 0x124a026c2a702d6 0x107c14a882100f6))) (q (q (w 0xfc414c82fd01e6 0x9ec10081a102d6 0x2f202ec27103d6 0x1741e584530402) (w 0x44017804d0b4e 0x24ba026c01f001a 0x16ec0b785750642 0x174282828a80bb)) (q (w 0x96435987830b4e 0x14ec03080590602 0x440a2827103d6 0x180203dc04d003e) (w 0xf2c00884d5054e 0x16ec0518a568127 0x1ec04985a708e6 0x3412a801f009a))))))) (q (q (q (q (q (w 0x9ec13f811a809b 0xf2c229804480f7 0x7c006801100f6 0x1742a84045809a) (w 0x6543b683690b4e 0x16429d86790d66 0x91c0a281eb00c2 0x176022801f001a)) (q (w 0x13400f80450081 0x7e006825500ba 0xae400c80e10aa1 0x2e4089826f008b) (w 0x13600f80a5001a 0x17622284f10d25 0xc0423580730e71 0x15c42a8891044a))) (q (q (w 0x7940ae825903de 0x45c052800d0022 0x13600f804d0172 0x17403dc24f0b4d) (w 0x27c02688550b4e 0x13600f80a50022 0x38400c809902a1 0x6ac4dd405d814a)) (q (w 0x2942a880df00ba 0x10435982470b76 0x7c026809f0172 0x9ec067811a803f) (w 0x51402c89d10c72 0x4ec180800e8083 0x11cc066400f8c72 0x7c020800f09ae)))) (q (q (q (w 0x7c0638011001a 0x7c063800d04aa 0xc040da854c801b 0x64448854c801f) (w 0x59410284450772 0x17da00fc5a704b2 0x29c00f8041808e 0x49c15182a70b4e)) (q (w 0x9744cc802f02d6 0x35a00fc011001a 0x540a3854d007e 0x2994145403f836a) (w 0xa5c027803f006a 0x20bc243845f06ca 0x1cbc19a82a508ae 0xfc4093816b0b86))) (q (q (w 0x169a01ac011005e 0xb6c01a803f9076 0x964137801f0dc2 0x3412e813f012e) (w 0x42c00880c30236 0x274454401f801a 0x43c41784870aa2 0x15c02f8051029e)) (q (w 0x294153800f039a 0x34058812701b6 0x3e008802f02d6 0x27c2438365007d) (w 0x97402b805f029e 0x3c008802f01b6 0x7c061811b001a 0x2ec05c826e801f))))) (q (q (q (q (w 0x2940224035812e 0x7c00680350336 0x11ec11a400f801e 0x3c21784d6803f) (w 0x3e008800d04ba 0x97c16283890b65 0xc7c12e89990602 0x25e419b86b3065e)) (q (w 0x34007811704c6 0x169a01ac011005e 0x2a4102403f8082 0x43c365855100e6) (w 0xd40244041807e 0xcdc02d803f0082 0x25e412e89990016 0x14ec0e781ef02b6))) (q (q (w 0xbc007811704c6 0x3c0fe8011001a 0x7ca005c00d005e 0x2c07c8a6900ce) (w 0x3400781d508c2 0x2e01784c7005e 0x5140f5816d0cf1 0x78c1158195025a)) (q (w 0x1d641138169027a 0x2c008802f0256 0x3402b824c801b 0x2f2005c0110016) (w 0xfa2006c6550572 0x3e089857704b2 0xbe07b83fb0205 0xd6024805b05fd)))) (q (q (w 0x1662020c0b70015 0x236c24a838d05e6 0x6401585c30612 0x9c412c8061058a) (w 0x44c0a2827b0d6a 0x5c01880c3001a 0xae01581b0808b 0x169c23980450199)) (q (w 0xc40618041001a 0x21c008800b002e 0x34a006c00b0082 0xbfc2a68161033a) (w 0x44093800b0caa 0x8b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3763487111394866839558),(1,846764701413220492),(2,292188307457485764812016443414),(3,4058499894838886129678),(4,1761313),(5,1294382),(6,16107069486),(7,100066967625760),(8,1884206),(9,531454995149824022),(11,14429708334),(13,129207314800754),(15,128650243137591),(16,8855473096554242039855),(17,10671489057),(19,569502896554068063430944088097),(21,95118427299886),(23,716158112994017313),(24,8523359626942741372974),(25,136903896260761),(26,594274995560725440500926922798),(27,113259362508847),(28,118208171581585),(29,5030577385829137700545378296455215),(30,1080992568866193526),(31,8043744286523784093728),(32,1269806),(33,118209782317210),(34,932338041933381664),(37,1121520565721038962),(41,508932598563856398),(49,128650578870359),(51,12685058205),(52,15772000427),(53,12214804599),(54,118208171556978),(57,963870386419859479),(58,36574359992906269487194137),(61,119861129666670),(66,8634094158217275654254),(72,12281856078),(74,13825335343),(75,1466482),(77,74961444560393529729794079),(79,1794203),(80,14698127515),(85,14698143899),(86,8486520207830917529710),(89,101716906573991),(91,1302683),(92,1286299),(94,12617859226),(96,11946770586),(97,11611234350),(98,1499315),(100,128650578870327),(101,355810211233259546),(106,12684992669),(112,17594266632206),(113,10738720921),(115,35667591841229448464261202),(116,8634116675671562698867),(117,120409141100703),(118,128651048697903),(124,10604478497),(125,71032915284523646278934561),(126,927803648799670303),(128,10470228001),(129,10470162465),(130,10201727009),(133,11409768562),(134,65289410557456870878118033),(140,1080993118353178778),(142,136904365744242),(144,1121523315238363289),(145,72846414752957380297203888),(146,15168397426),(147,127004935774254),(149,127005875298350),(151,10671562894),(152,136352126910496),(153,136355146809454),(155,8080367521303252688919),(156,1080981566500823087),(159,12617728114),(165,120410215088285),(169,9150553435097082044446),(170,1117010363520278638),(171,12282282134),(172,14429716639),(173,12416622746),(175,100615649935474),(177,7933054828629254611086),(179,8892371075658583056529),(186,1085496714423672977),(187,596757828733844568576121626639),(188,571996609173800229522423275542),(189,101167352037490),(190,9150639004040094359666),(194,14698496188),(195,1117021365884862574),(196,495422350444249102),(197,508950191756541983),(198,9150620988539992203311),(207,124257230577778),(209,1482909),(211,129207314604146),(212,968390482010407065),(214,100616455241842),(215,824258247879999602),(217,126458267099183),(219,132503030800430),(220,136903627563189),(221,8523382164185217736849),(223,14429913271),(225,129204898447406),(226,10671562897),(227,12617965722),(228,8523382168583600185458),(231,846769099258085422),(232,98967993155738),(233,103364831731869),(235,128654807089199),(236,128653196148783),(237,12282388594),(239,1117006517242740825),(240,8080642291466648109103),(243,9150643533476633919534),(246,128657491148910),(251,35968457966823234995486751),(253,15435948079),(255,531455546046595094),(256,12684951709),(257,33549720847840844401811478),(258,8188248174),(262,126456052007022),(266,128657558978607),(267,1540247),(273,1121523313090568306),(278,101716369662106),(279,1121496924475826326),(282,15704440942),(284,53801737380825729387978766),(286,247715023680618510),(287,15168364658),(288,4868288391184540946464508590948383),(289,1022417732069671027),(290,14698340522),(296,16644849778),(299,120408470012063),(301,1080963973778366518),(302,1080993118688264238),(306,100616723734642),(308,14698602698),(314,7919747163),(315,55313890766013748052492302),(316,2393606609856020066349125359288326),(318,544998782669348889),(320,1080977167917899822),(322,1121523315238363278),(323,12617769074),(324,4026990624),(334,131956831281199),(335,131957099716655),(344,9150620975343839592478),(349,127007620407462),(352,1085494517078237230),(357,481935193410887691),(369,8523413693780991590447),(370,1121514519010885746),(389,6752188441049600581719),(391,126456051392551),(398,1040432130646196270),(403,118211795902578),(408,120410953375858),(410,14430134386),(412,539807449250148082442568892531),(416,136351656632435),(417,124259109585010),(423,355810211233259542),(425,14630699118),(426,531473140380483654),(429,531472590289027094),(430,1035946125620879474),(439,36573289955647005005004806),(442,7933032308978427805810),(455,549489187821797402),(457,1058472920454709362),(470,986407080079573106),(473,8633846428353745231919),(476,391843406298734606),(481,17594266599438),(482,129208120270962),(484,15436898419),(485,15705333875),(487,12282405017),(489,8375353290849712988198),(505,128653062004760),(523,1085496717980852429),(525,7919788142),(554,69820004526785198222139414),(575,128658296488054),(576,71032915266509249379713071),(584,131957033476281),(593,1040424433326628910),(598,1085494515131858990),(603,30238650343438),(605,508936997617008665),(607,128656685875318),(608,927842139223859247),(609,4169459582458443063310),(610,8855473083357954695207),(615,1040432129907769390),(616,72544035498868365467181078),(618,127008090284239),(619,704545),(623,136903762043084),(624,124259512541298),(625,1080993118353580239),(629,67078128787503),(631,544997681010171936),(637,62126433886240),(640,85772108693537),(641,85771571142672),(667,71032915316054894205812850),(668,16643973235),(682,1053929182142521374),(692,15704383535),(697,126458199982199),(724,126458199466099),(725,62125561430054),(728,131957099815024),(733,14630740083),(745,15704481907),(752,30789479956497),(755,391843957598109727),(756,1058459725644046478),(760,119311441690777),(765,463901001343385614),(767,1058466873409683663),(777,25840603807761),(779,1080949676234367008),(786,67078330368103),(787,136354878636151),(792,136353804632183),(793,136354878374007),(794,1040440377856114857),(796,10604380193),(809,118761685434482),(810,113810124955694),(812,1117005969500332110),(816,16644489273),(819,1117012566570066030),(821,1116992773750186014),(825,9150580474289180573846),(833,16643973175),(834,16644489335),(838,1058472920119394418),(844,9150404794860983148576),(847,128658296430691),(855,549505682710954013),(857,14631010397),(858,129206173802669),(859,3758358557),(862,8486484158688973414439),(875,128655075270710),(883,136351656902713),(886,132505379938511),(889,119311441510457),(890,8486430115490425069607),(892,66524144861216),(898,120410617757855),(899,67078128984111),(909,100065759387671),(910,1058466323049865370),(912,129207382008015),(920,1058466322378367130),(925,120407194779790),(927,1049458018310078580),(929,4501550552768538435671),(942,8855256894083166822423),(943,1058472920454783090),(947,6715263390866586460175),(955,247715573772001294),(960,35969712453510486592585759),(961,1040449725517127830),(962,508936997617000473),(964,72544220164525770350887084),(967,1085494518957400233),(971,118761685926067),(974,4464575984431777832985),(977,8486488679886492393677),(978,119858982248502),(980,1080990366620901488),(982,14161477815),(984,8043600154838469697559),(988,30239791251481),(992,83015275634702),(995,8634058125577939419334),(999,1080983765256110190),(1003,1040449725315407986),(1005,66528171745309),(1006,100616052662426),(1008,131956026073200),(1009,1035946125620854898),(1011,1035927979517992976),(1013,534850550051423518200377278608),(1014,67078129041455),(1015,50033282244637),(1020,118761685926041),(1024,7919722543),(1025,67078129066031),(1037,1121523315976560841),(1048,136351656657006),(1049,128658296397871),(1050,1044962122311327951),(1051,71032952232058840738758770),(1052,1058466323519627468),(1054,1058466322848104590),(1059,1058460275534569670),(1061,136354006221005),(1066,127008023109787),(1068,517963990832963606),(1073,10671595673),(1077,1040449725315334258),(1091,1121496924475957398),(1095,1053968764830138415),(1105,1040448076048335047),(1113,113260301246479),(1121,1085496716705767622),(1124,1785979),(1126,1040455772025569327),(1130,136353804386393),(1136,495422350444281870),(1137,62126165450784),(1139,103916131229846),(1151,85214298890254),(1162,119857371635742),(1164,14362271859),(1173,100615985537057),(1178,55312414747264123628871694),(1180,128656685785135),(1192,101712409255968),(1198,113811735363694),(1211,4353895502947090292758),(1212,136903292002418),(1218,15705260155),(1219,1116992773615460380),(1224,65288746528713412862705809),(1227,126457662529583),(1228,1917051),(1234,13893034107),(1235,1053968768856645742),(1238,131955220668463),(1239,131949583581231),(1244,119856968982552),(1248,129207314800791),(1253,1117005969499996217),(1254,126456051982451),(1260,119856432111632),(1261,126458467934310),(1262,120410952949874),(1263,1035927980054863896),(1267,680086977596620831),(1286,544997680473178137),(1295,136354072584312),(1296,136355146326136),(1301,1085484072322023622),(1310,1035941176207663182),(1325,10134405230),(1332,10604445729),(1335,16107036719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x41402282810469 0x128c09f826f10c6 0x15dc23d825d0236 0x5c2d38011001a) (w 0xd2022c0c30016 0x132402289791332 0x342bb847b04ba 0x2c00b85a70022)) (q (w 0x2c05b800d0216 0xc4061800e801b 0x1402007c5c7002e 0x3dc07180bd01aa) (w 0x10401584c7001e 0x5c00880310186 0xa1a007c00d0016 0xaa414882bb0246))) (q (q (w 0xfb40db82c10caa 0x30c08d8127095a 0x3c26381e7002e 0xae006800b0022) (w 0x2c01580b70215 0x4c40e7402b801e 0x3c263802b022e 0x73c033802f001a)) (q (w 0xac08b800b001e 0x3a2006c00b016e 0x10418e81c30caa 0x2c00b80310186) (w 0x133c008800d0256 0x2e008800b001a 0x2734006c20503f6 0x5fc0ff400f892a)))) (q (q (q (w 0x5e1a7800a8023 0x254015c4750835 0x29bc015402f8016 0x14ba01ac00b0063) (w 0x211c22585f108ba 0xcfc17186ed077a 0x13542638783063e 0x1c403c85a7054e)) (q (w 0x11d400583c300de 0x3c0178035092a 0x131c37c85c6805f 0x2c017802b0302) (w 0x15a4064402b806a 0x15dc2a8802b0016 0x2c04f81e08057 0x2c24a8802805f))) (q (q (w 0xbc2d385c308e6 0x17c08c402f8056 0xd9c1b2806907b6 0x6e4443848f0236) (w 0x3140468157037e 0x1ec01584c9006b 0xbe00589ad005e 0x1060148935069d)) (q (w 0x102022c951037d 0xbc0d94041834a 0x106a023c02b0016 0x2c4d680470b52) (w 0x26b4020402f805e 0x116022800a8083 0x81402284730b29 0x2c4d6802b0082))))) (q (q (q (q (w 0xbe2e1802f0ba6 0x1542020c7c104ed 0x13aa017c4c7005e 0xbc29c800b092a) (w 0x131c01a402f8b32 0x11cc2d381b30056 0xac017800b12ba 0xac4ae802e806b)) (q (w 0x20d424881be808b 0x694020404789aa 0x11c2d640418016 0x1061e584730082) (w 0x10400c82851231 0xac0178035008a 0x6cc0054035898e 0xd42d4802b0083))) (q (q (w 0x29bc0054035808a 0x132401ac4c7006a 0x11e06281d6808b 0x56c11b40498016) (w 0x31431a81bf10aa 0xac29c895c809b 0x132027c02f006a 0xa9c26a88c30be2)) (q (w 0xbc0158045006a 0x1cfa020c02b0082 0x175441a84d508ba 0xbc02083cb1066) (w 0x13c21684b9006a 0x8b410540418016 0x1a404f89c102ae 0x171a022c0c5048a)))) (q (q (q (w 0xc2c0ab4035806a 0x71c06a811b0252 0x1fbc29d80b90346 0xd42d385b30642) (w 0xbc0158041008a 0x2c02784310b7e 0x1544005804f0ad2 0x135c239841a8057)) (q (w 0x2c01585990866 0xd60a580f8805f 0xf2c01a881b0991 0xbc0dd82d3059a) (w 0x10601580f90c72 0xf2400784e30091 0xac07c80a10082 0x3ec0154041805e))) (q (q (w 0x641628304808b 0x2a026c23d071e 0xac26b8473135e 0xf72020c0410b76) (w 0xf2c01a83eb0546 0x18e40dd8045059a 0xac07c8041005e 0x2bc08f8000808b)) (q (w 0xabc10d804d0bce 0x2404d88590532 0xc842dd85c705da 0x626b857700f2) (w 0x2a026c1bd0885 0xbc26383cd0002 0xac02080450b66 0x5d41e7811a8003)))))) (q (q (q (q (q (w 0xdba027ca6901f2 0x11cc1ad835500ee 0x80400a800280a3 0xe8402882990f8e) (w 0x3dc16580e7073e 0xc8453480f908e6 0x13c2e0845d09ae 0x1142d9800102ce)) (q (w 0x18e418984c70b8e 0xac5348041005e 0x432001c00f0003 0xd441c807f00ca) (w 0xc4c00487a30092 0x10431c8a690172 0xbc00180f90002 0xce44c8400f8056))) (q (q (w 0x19c03f80650236 0x2e40ba81c7018a 0x5434f8742802b 0x131c2e3800f0b66) (w 0x29a40008003134a 0xbc26b800901f2 0x154401580410c72 0xe01b80f08003)) (q (w 0x15da007c30f0b55 0x82a00ac00b0062 0x3142e1808912a2 0x5600a80010016) (w 0x3bc26b847314b5 0x2dc00a800101ee 0x560058a6f0002 0xae0e28037025d)))) (q (q (q (w 0x238412c814901d5 0x131c00a402f89f6 0x149c18780128063 0x1adc29d40358aee) (w 0x3d401b80390083 0xde01586e70116 0x171c2bb80750a4d 0xac01b85a711aa)) (q (w 0x400580310682 0x169c46a803a8063 0x130447381d0806f 0x2c06281c70112) (w 0x1faa018c0310002 0x131c425811702b6 0x4441d7826f0522 0x15407786b501a2))) (q (q (w 0x6140168333065a 0x1c744e082d30e42 0x131c3334039907a 0x400a80310072) (w 0xf2c17189a68077 0x116018803b0016 0x1142d3803b00c5 0x11604480008077)) (q (w 0x304034804302a9 0x269400a84c7018a 0xc401d800b008e 0x254018c001016e) (w 0x1014060403b8016 0x1e0c19480611456 0x10e00582e3054e 0x120c29e810703bd))))) (q (q (q (q (w 0x173c10d845d0fb6 0x56402185b50af2 0x426380390116 0xc421884b9002a) (w 0x20ca021c03b0016 0x2c02183cb05c6 0x14ea021c03b0062 0x149c43186b30d5e)) (q (w 0x131c2bb85c704fa 0xc425980150002 0x5400080390b4e 0xc42b480430076) (w 0x1e3c2df40398016 0x239c034811b0486 0x11406281c70182 0x2c0188431002a))) (q (q (w 0xc601c80490072 0xc601880b70001 0xc5c1f5804d0235 0x1a420187310346) (w 0x16c12b81010e0a 0x2c00180590056 0xc407b80ef002a 0xac01b40398002)) (q (w 0x131c01880090016 0x1f7401c80150002 0xae000803101ee 0x2242bb85fb0b7d) (w 0xac02c80c10292 0x3bc07880190016 0xae000803101ee 0x54263807d006d)))) (q (q (q (w 0x3dc015821501de 0x2c00080310012 0x401880f70fba 0x8a00ac001016e) (w 0x2dc07b80f1005a 0x401880150047 0x5616982688003 0xae2f085030511)) (q (w 0x5e2016c3c5047d 0x169c000800b078a 0x238c12040318c62 0xe61e28250806f) (w 0x57a01dc8e30015 0xd3c070806f014a 0xa400080910016 0x10e00080910016))) (q (q (w 0x15c201bc0370b4d 0x5c022c5210432 0x1cc2a8800b006e 0x131c5348001005a) (w 0xdc46a8030806f 0xc6000802d00e6 0xde2e18a690075 0x1ec201dc6f30759)) (q (w 0x5c037803b0932 0x2c4cb820d0002 0x8642a3403b808a 0xdc01d80478a36) (w 0x149a01bca690062 0x2c1a7857700e2 0x28f403881fe8077 0xec29085710dea))))))) (q (q (q (q (q (q (w 0x81201dc5510016 0x131c37340499372 0xc453480370076 0xee002859a806f) (w 0x2c000834f0ae2 0x151c4bb8552809b 0x11a026c00b009a 0x15cc0268045002e)) (q (w 0xc4534803700e6 0x1a340cf87ac802f 0xc600081db078a 0x154201bc8e30b85) (w 0x5c53480458086 0x2c49c8234802f 0x170c3c08576808f 0x131c342404d8016))) (q (q (w 0x170a026c047009a 0x29a4027c00b0976 0x196426385710a42 0x29a400b8047009a) (w 0x1361f98204808f 0x11c00580170aa9 0x131c01b800a802f 0x86453480170cd6)) (q (w 0x10c023851b0a8e 0x1d7a00bc55114d2 0x2240af40478002 0x1f8a028c0010156) (w 0x22c0008017008e 0xf140924055802e 0x52400740578002 0x3e00b800b04ae)))) (q (q (q (w 0x16e29384bb0aed 0x4a007c059001d 0x15f42968013898a 0x15cc005806f001e) (w 0x26b40d2802e801f 0x1cec00c800b01ee 0x4a017c0ab01de 0xbc2be852d0eba)) (q (w 0x5c2d3800b001e 0x3e02a80570ae6 0x46c14883f1106d 0xf1408e80690f12) (w 0x2a009c3c50a6e 0x4c2b9871b006a 0x402a85a7001e 0x2c0048036801f))) (q (q (w 0xe2017c00f0dce 0x2c0c680358002 0x3e01785a7001e 0x170c004805b0015) (w 0x7e00f85768013 0x169c00589ad001e 0x1b5c10240098012 0x262638008801f)) (q (w 0x10cc24c80470419 0x2c4ee85990b66 0x24e4099402f8002 0x2c00b8009005e) (w 0xde3ce85be805f 0x169c00585270b8e 0x15dc004802f006a 0x2431882348073))))) (q (q (q (q (w 0xbc01c800b1272 0x1f8425d89b88013 0x2d41098616805f 0x76c005815f0416) (w 0x22400b80090002 0x40201cc009002e 0x5c01c80559256 0x2d402040398012)) (q (w 0x374047815302be 0xd4a020c00103b6 0x131c02880410c4e 0x2c04884330062) (w 0x2dc0eb40418002 0x10400081db0016 0x1540048039002e 0x1602004c009002e))) (q (q (w 0x2c28e857d141a 0x6425b8526802f 0xbb40488577050a 0x12ec2a340398002) (w 0x2c2e180390a36 0x400482ed0122 0x1061e284e28073 0xa7c25d85b10fd9)) (q (w 0x146293847b0016 0x15dc00080410b4e 0xe400082ed0122 0x200c29640558012) (w 0x1fb425d87e080b3 0x26e402c405b8016 0x29bc02cc00b00b6 0xfc005857700b7)))) (q (q (q (w 0xbb4048803900aa 0xe626380010012 0x2402ac0010035 0x17e00084e080bb) (w 0x15cc02888010af5 0x1741e3805f0b4e 0x2417680910016 0x14626380390002)) (q (w 0x2c3c280050a51 0x126440140618002 0x2c03080638aea 0xc9c3cb82e480c3) (w 0x1962f484df02c6 0x12dc30980190a26 0x2444ef800b08f2 0x192033c00105da))) (q (q (w 0x184c1e185070032 0xbb4048800b00eb 0x1943b340778002 0xbb4048800b0032) (w 0x19c03b40658002 0x4176809100c2 0x126038804880cf 0x2c024806500a5)) (q (w 0x194003404980ce 0x19c02489df00e2 0x2402882ed0122 0xa7400085c3034a) (w 0x1e2a8800b0072 0x15f4296821909a1 0x146c3dc85468093 0x15cc02481a500c2)))))) (q (q (q (q (q (w 0x2a024c00b00e6 0xf44ef85770976 0x400482ed0122 0x24402485c3000e) (w 0xe4000800905da 0x8d2003c4c700a2 0xbb4048800b0902 0x288201cc0010012)) (q (w 0x400587ed08aa 0xe40398055001e 0xbb404880070dce 0x5a007c0010012) (w 0x24176809100b2 0xd0c45140178002 0x2440058097119a 0xe620b800105da))) (q (q (w 0x400483c5002e 0x3e003800f03da 0x417680910d09 0x1dda00bc009000e) (w 0xa9c295857b02ee 0x417680910902 0x15ea01ec00b085a 0x126216852b0406)) (q (w 0x1cc02483c50071 0x3c21385c3007a 0xbb4048800b002e 0x3e2a880010012) (w 0x276a00ac0150011 0x18cc0058017800a 0x81400082ed0122 0x417680910c66)))) (q (q (q (w 0x12613a8574807b 0x18cc00a8051807a 0xbb40488007001e 0x17fa00ac0010012) (w 0x14e03783310ce6 0x5402982750f61 0x244003800f0c66 0x56000800905da)) (q (w 0x18cc00a83c70109 0xbb40488007001e 0x14200ac0010012 0x1cc007863300ba) (w 0xbb40488007002a 0x61a00ac0010012 0x5400082ed0122 0x1e0048007001e))) (q (q (w 0x15e429480710405 0x3c00580070862 0x400482ed0122 0x16a003ca690aa2) (w 0x11ec263800b0082 0x132007c0010b4e 0x11ec263800f009e 0x1c2bb87d70b4e)) (q (w 0x400482ed0122 0x3e00584c714de 0x81400780351331 0xbb404885770d06) (w 0x15a4004800f0002 0x3e005800f006a 0x2442bb802f0015 0x2402a800105da))))) (q (q (q (q (w 0x3c005829d040a 0x277c25d87a8802b 0x2c2638577002a 0x3c00482ed0122) (w 0x2ac0ec40158002 0x54017c0010016 0x261423f4041800e 0x2614419820c809b)) (q (w 0xbb40488041002a 0x2c00780010012 0x2dc000806c802b 0x1e7450f4041800e) (w 0x169c02a89db1372 0x3c00a800b0082 0x1c1c2e7404f8012 0x2a028c6330016))) (q (q (w 0x14402085a7006e 0x2440078015009e 0xde000800905da 0x13c01b87070a51) (w 0x3c00a86330016 0x400482ed0122 0x2417680910aee 0x1064cc80378002)) (q (w 0x1043198037111d 0xbb4048800f002a 0x8c004800b0002 0xea003c009000e) (w 0x260058001069e 0x3e00080050015 0x2200ac033000d 0xce2d3800980f2)))) (q (q (q (w 0x62c2b840378ae6 0x5400580370afa 0x56264855100ae 0x52007c00f0b7d) (w 0xd7200ac0010036 0x2201bc0070002 0xdc2bb85a70c66 0x154400a84c700ae)) (q (w 0x40d380010036 0x2c07e85c28013 0x401640158aa2 0x404b82388037) (w 0x17a4025402d8016 0xb400c801d13b2 0x4c40d800b0fc2 0x4e00083c50036))) (q (q (w 0xee4012818304f1 0x2c03c8013040a 0x6c01f85a70aa2 0x96c13a40138002) (w 0x6c01f80130aea 0x2a009c0090002 0x1bc00240258986 0x744ec85e906ea)) (q (w 0x1af44ed80250032 0x81400380010016 0x1242e1800b053a 0x4c14e8009002a) (w 0x400b40058016 0xa7410280790016 0x142d380490016 0x2c009829d0012)))))))) (q (q (q (q (q (q (w 0x6a404b82e4800b 0x6400e87e70bd2 0x15cc00080070786 0x7e447140178016) (w 0x5e3d4800b002e 0x66005800100e9 0x5c00c806f0ca5 0x142b9837b002a)) (q (w 0x15440098001000e 0x2c2778a1e800b 0x24002800b1006 0x18c2009c5c30aee) (w 0x4e00280130036 0x2c2778a1f0409 0x18c005829d0c66 0x4c2e186330016))) (q (q (w 0x160228009000a 0xd3c2cc4013898e 0x2c00d85a700f2 0x15c42198274802b) (w 0x2c00a80178aea 0x279c1c940158012 0x2c00a86310cb2 0xf1401c80010026)) (q (w 0xca00ac0050002 0x240058017006e 0x5e00980150c66 0x105c461829907a5) (w 0x2c01e806f06ea 0x276c2598001000e 0x18cc00586bd0f4a 0x18cc0028009001a)))) (q (q (q (w 0x3600b8013002a 0x15dc007c079001d 0x54319800d0b4e 0x10c006c5510026) (w 0x4c48a82b08027 0x24426384330062 0x2c0048005001a 0xcd43fc40058002)) (q (w 0x170a004c001000e 0x109c1a9400d898e 0x2c2e180570027 0x142bb84d708f6) (w 0x62200ac035098e 0x5e00584311166 0x69400b805506a5 0xc3c2bb84d708f6))) (q (q (w 0x1400a85bf0862 0x179a006c00d0016 0x54187800d0cc2 0x1426b85770016) (w 0x1fc003400d8aa2 0x82c0d780b2802b 0x9940348015035a 0x34003800103b6)) (q (w 0x1662002c00501f2 0x7c0fb85a70242 0x26642e18803034a 0x131c003800b053e) (w 0xf1c4cc80ac801b 0x14006800b1066 0xfc3f6400d8aee 0x1c1bd8008802b))))) (q (q (q (q (w 0x2c14f80150013 0x131c0068005130a 0x204435400d8aa2 0x272c00886f8802b) (w 0x461a783c30b46 0x166200bc8ff026d 0x4409b80a50196 0x46005800d0002)) (q (w 0x19640148017069d 0x4006800b0022 0x13540e485f08023 0x4600380010022) (w 0x4400bc63101d9 0x34002800b1332 0x10b403582048023 0x442bd85810dae))) (q (q (w 0x4600680050016 0x140088985097d 0x1a140008007002a 0x340058017001a) (w 0x460028011130a 0x1400883c700bd 0x5400785a6802b 0x3e00680110c66)) (q (w 0x189400ac0051331 0x20cc00785810af2 0x3400880050016 0x18cc002804c801f) (w 0x1544007800d0022 0x812006c5510086 0x140058569002a 0x3426b857708f6)))) (q (q (q (w 0x88c114817c801f 0x5ea008c0070002 0x1c1148011004e 0x3c13283b30122) (w 0x407c80050016 0x85a008c00d0c72 0x11b42e3822f0402 0x3407c84d7000e)) (q (w 0x44000800f03b6 0x2c2b48999040a 0x15c4644005800a 0x4e42bb400d9332) (w 0x34002800b008e 0x2c05b81d8801f 0x3e00780050002 0x20c2008c10703a5))) (q (q (w 0x3c26380350ad2 0x1a006c00b001a 0x832007c005038a 0xa7400289dd1192) (w 0x56005800d0002 0x2c00a80210b4d 0x4a00ac00d001e 0x2c00680090ae6)) (q (w 0x1f3a004c01500aa 0x5402a80090f52 0x1324006800b053a 0x4600880068013) (w 0x3414e89850419 0x24017800b0012 0x99c4c34009800a 0x1a6412c80110056)))))) (q (w 0x24002800b098e 0x2d40014009801e 0x2408180f70046 0xe002800b001e) (w 0xc04180b702bd 0x38001000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h48 h67 h69 h73 h95 h96 h112 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z1367 u155 155),Z2733,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u73 Z542 73),(R u63 Z1573 63),(R (R Z3093 u64 64) u188 188),(R u73 Z542 73)⟩,⟨(R u32 Z789 32),(R (R Z2008 u111 111) u119 119),Z3895,(R u32 Z789 32)⟩,⟨Z1139,(R Z2271 u112 112),Z4048,Z1139⟩⟩,⟨⟨Z310,(R u32 Z1412 32),(R u63 Z2808 63),Z310⟩,⟨Z616,Z1777,(R u63 Z3137 63),Z616⟩,⟨Z935,Z2076,Z3928,Z935⟩,⟨(R u32 Z1187 32),(R u62 Z2337 62),Z4111,(R u32 Z1187 32)⟩⟩,⟨⟨Z386,(R Z1469 u157 157),(R u128 Z2905 128),Z386⟩,⟨(R u73 Z656 73),(R u98 Z1840 98),(R u63 Z3245 63),(R u73 Z656 73)⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3957,(R u82 Z1009 82)⟩,⟨Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4136 u48 48) u112 112),Z1235⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u62 (R u32 Z1504 32) 62),Z2995,(R u73 (R u65 Z452 65) 73)⟩,⟨(R Z748 u143 143),(R u98 Z1937 98),Z3525,(R Z748 u143 143)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2211,Z4023,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1389 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z184⟩,⟨(R u73 Z550 73),(R (R (R u32 Z1629 32) u64 64) u160 160),(R u128 Z3110 128),(R u73 Z550 73)⟩,⟨Z805,Z2021,Z3902,Z805⟩,⟨(R Z1154 u151 151),(R Z2297 u173 173),(R (R Z4056 u48 48) u112 112),(R Z1154 u151 151)⟩⟩,⟨⟨Z320,Z1428,(R u63 Z2817 63),Z320⟩,⟨Z622,(R (R Z1794 u67 67) u97 97),(R (R (R u62 Z3198 62) u64 64) u190 190),Z622⟩,⟨Z952,(R u73 Z2094 73),Z3934,Z952⟩,⟨(R u32 Z1197 32),(R (R Z2376 u112 112) u126 126),Z4118,(R u32 Z1197 32)⟩⟩,⟨⟨Z403,Z1478,Z2922,Z403⟩,⟨Z701,Z1867,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z701⟩,⟨Z1023,(R u98 Z2158 98),Z3965,Z1023⟩,⟨(R (R Z1260 u9 9) u17 17),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4153,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z497,Z1532,(R u63 Z3019 63),Z497⟩,⟨Z752,(R u98 Z1948 98),Z3613,Z752⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z4030,(R u82 Z1103 82)⟩,⟨(R u82 Z1325 82),Z2678,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1393 u95 95) u123 123),Z2753,(R u1 Z211 1)⟩,⟨Z565,(R u98 Z1735 98),Z3117,Z565⟩,⟨(R (R Z829 u96 96) u112 112),Z2044,(R (R Z3909 u48 48) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1167,Z2307,Z4062,Z1167⟩⟩,⟨⟨Z346,(R Z1442 u96 96),(R u63 Z2824 63),Z346⟩,⟨Z634,(R u98 Z1826 98),(R u63 Z3237 63),Z634⟩,⟨(R (R Z967 u67 67) u81 81),Z2102,Z3940,(R (R Z967 u67 67) u81 81)⟩,⟨Z1211,(R u63 Z2394 63),Z4122,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1495 u95 95) u125 125),(R Z2938 u185 185),(R u73 (R u65 Z437 65) 73)⟩,⟨Z713,Z1886,Z3325,Z713⟩,⟨(R Z1044 u17 17),Z2185,(R (R Z3972 u48 48) u112 112),(R Z1044 u17 17)⟩,⟨(R u73 Z1267 73),(R Z2619 u179 179),Z4158,(R u73 Z1267 73)⟩⟩,⟨⟨Z518,(R u63 (R u32 Z1557 32) 63),(R u63 Z3029 63),Z518⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1979 u167 167),Z3704,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2233,Z4038,(R u82 Z1119 82)⟩,⟨(R u82 Z1332 82),Z2682,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z300,(R u32 Z1400 32),Z2783,Z300⟩,⟨Z612,Z1746,(R u63 (R u62 Z3127 62) 63),Z612⟩,⟨(R u82 Z910 82),(R Z2058 u112 112),Z3918,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),(R (R Z4105 u48 48) u112 112),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1447,(R u128 Z2896 128),(R (R Z352 u67 67) u69 69)⟩,⟨Z648,(R u98 Z1836 98),(R u63 Z3241 63),Z648⟩,⟨(R u82 Z998 82),(R Z2111 u97 97),Z3950,(R u82 Z998 82)⟩,⟨Z1218,(R u63 Z2401 63),Z4129,Z1218⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1500,(R (R Z2964 u123 123) u125 125),(R u73 (R u65 Z446 65) 73)⟩,⟨Z720,(R (R Z1903 u69 69) u97 97),Z3491,Z720⟩,⟨Z1058,(R Z2195 u171 171),Z3978,Z1058⟩,⟨Z1274,Z2630,Z4165,Z1274⟩⟩,⟨⟨Z531,(R u63 Z1566 63),(R u63 Z3036 63),Z531⟩,⟨(R u32 Z780 32),Z1985,Z3774,(R u32 Z780 32)⟩,⟨Z1130,Z2258,Z4044,Z1130⟩,⟨Z1351,(R Z2721 u181 181),Z1351,Z1351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1369,Z2736,(R u1 Z99 1)⟩,⟨Z544,(R u32 Z1617 32),(R (R Z3094 u64 64) u188 188),Z544⟩,⟨(R u32 Z791 32),(R (R Z2009 u111 111) u119 119),Z3896,(R u32 Z791 32)⟩,⟨Z1148,(R Z2275 u112 112),Z4053,Z1148⟩⟩,⟨⟨Z314,(R u32 Z1413 32),(R u63 Z2811 63),Z314⟩,⟨Z617,Z1778,(R u63 Z3138 63),Z617⟩,⟨(R Z941 u17 17),(R (R Z2088 u9 9) u33 33),Z3929,(R Z941 u17 17)⟩,⟨(R u32 Z1190 32),(R u62 Z2339 62),Z4112,(R u32 Z1190 32)⟩⟩,⟨⟨Z399,(R Z1470 u157 157),(R Z2908 u119 119),Z399⟩,⟨(R u73 Z657 73),(R u98 Z1841 98),(R u63 Z3246 63),(R u73 Z657 73)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3959,(R u82 Z1011 82)⟩,⟨Z1236,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z4137 u48 48) u112 112),Z1236⟩⟩,⟨⟨(R u73 Z455 73),(R u62 Z1510 62),Z3001,(R u73 Z455 73)⟩,⟨(R Z749 u143 143),(R u98 Z1942 98),Z3546,(R Z749 u143 143)⟩,⟨Z1076,(R (R Z2217 u111 111) u123 123),(R (R Z4025 u48 48) u112 112),Z1076⟩,⟨(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R Z2749 u119 119),Z185⟩,⟨(R u73 Z551 73),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u128 Z3114 128),(R u73 Z551 73)⟩,⟨Z808,Z2040,Z3906,Z808⟩,⟨(R Z1155 u151 151),(R Z2299 u173 173),Z4059,(R Z1155 u151 151)⟩⟩,⟨⟨Z334,Z1429,(R u63 Z2820 63),Z334⟩,⟨Z628,(R (R Z1795 u67 67) u97 97),(R (R (R u62 Z3199 62) u64 64) u190 190),Z628⟩,⟨Z961,Z2096,Z3935,Z961⟩,⟨(R u32 Z1200 32),(R (R Z2378 u112 112) u126 126),Z4119,(R u32 Z1200 32)⟩⟩,⟨⟨Z404,Z1481,(R Z2933 u185 185),Z404⟩,⟨Z707,Z1872,Z3317,Z707⟩,⟨Z1025,(R u98 Z2160 98),Z3969,Z1025⟩,⟨Z1262,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4154,Z1262⟩⟩,⟨⟨Z498,Z1534,(R u63 Z3023 63),Z498⟩,⟨Z755,Z1955,Z3632,Z755⟩,⟨(R u82 Z1107 82),Z2223,Z4031,(R u82 Z1107 82)⟩,⟨(R u82 Z1328 82),Z2679,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨Z287,Z1394,(R u62 Z2755 62),Z287⟩,⟨Z598,(R u98 Z1736 98),(R Z3121 u123 123),Z598⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2047,Z3912,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),(R (R Z2323 u111 111) u125 125),Z4063,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z1443 u96 96),(R u63 Z2826 63),(R (R Z347 u67 67) u69 69)⟩,⟨Z638,(R u98 Z1827 98),(R u63 Z3238 63),Z638⟩,⟨(R u18 Z972 18),(R u73 Z2103 73),Z3944,(R u18 Z972 18)⟩,⟨Z1212,(R u63 Z2396 63),(R (R Z4124 u48 48) u112 112),Z1212⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1496 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R u73 (R u65 Z440 65) 73)⟩,⟨Z717,Z1892,Z3327,Z717⟩,⟨(R Z1046 u17 17),Z2186,Z3975,(R Z1046 u17 17)⟩,⟨Z1268,(R Z2620 u179 179),Z4159,Z1268⟩⟩,⟨⟨Z519,(R u63 (R u32 Z1560 32) 63),(R u63 Z3030 63),Z519⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1982 u167 167),Z3706,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2252,Z4039,(R u82 Z1120 82)⟩,⟨Z1337,(R Z2699 u114 114),Z1337,Z1337⟩⟩⟩,⟨⟨⟨Z305,(R u32 Z1401 32),Z2789,Z305⟩,⟨Z613,Z1763,(R u63 (R u62 Z3128 62) 63),Z613⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2059 u112 112),Z3919,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z4108,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1455,(R u128 Z2899 128),Z353⟩,⟨(R u73 Z650 73),(R u98 Z1837 98),(R u63 Z3242 63),(R u73 Z650 73)⟩,⟨(R u82 Z999 82),(R u34 Z2119 34),(R (R Z3952 u48 48) u112 112),(R u82 Z999 82)⟩,⟨Z1224,(R u63 Z2402 63),Z4130,Z1224⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u32 Z1501 32),Z2965,(R u73 (R u65 Z447 65) 73)⟩,⟨Z723,(R (R Z1904 u69 69) u97 97),Z3495,Z723⟩,⟨Z1064,(R Z2196 u171 171),Z3979,Z1064⟩,⟨(R u73 Z1277 73),Z2636,(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨Z532,(R u63 Z1569 63),(R u63 Z3037 63),Z532⟩,⟨Z782,Z1988,Z3854,Z782⟩,⟨Z1132,Z2259,Z4045,Z1132⟩,⟨(R Z1363 u155 155),(R Z2722 u181 181),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1375,Z2745,(R u1 Z100 1)⟩,⟨Z545,(R u32 Z1618 32),(R (R Z3096 u64 64) u188 188),Z545⟩,⟨(R u32 Z794 32),(R (R Z2010 u111 111) u119 119),Z3897,(R u32 Z794 32)⟩,⟨(R Z1151 u151 151),Z2276,Z4054,(R Z1151 u151 151)⟩⟩,⟨⟨Z317,Z1423,(R u63 Z2814 63),Z317⟩,⟨Z618,Z1780,(R u63 Z3139 63),Z618⟩,⟨Z948,(R (R Z2089 u9 9) u33 33),Z3930,Z948⟩,⟨(R u32 Z1191 32),Z2362,Z4114,(R u32 Z1191 32)⟩⟩,⟨⟨Z400,(R Z1471 u157 157),Z2912,Z400⟩,⟨Z660,Z1852,(R (R (R u63 Z3247 63) u64 64) u191 191),Z660⟩,⟨(R u82 Z1012 82),(R u98 Z2154 98),Z3963,(R u82 Z1012 82)⟩,⟨Z1248,Z2525,(R (R Z4138 u48 48) u112 112),Z1248⟩⟩,⟨⟨(R u73 Z486 73),(R u62 (R u32 Z1515 32) 62),(R (R Z3016 u114 114) u126 126),(R u73 Z486 73)⟩,⟨(R Z750 u143 143),(R u98 Z1943 98),Z3553,(R Z750 u143 143)⟩,⟨(R u18 Z1077 18),(R (R Z2219 u111 111) u123 123),Z4028,(R u18 Z1077 18)⟩,⟨(R u82 Z1319 82),Z2647,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1391 u123 123),(R (R Z2750 u119 119) u125 125),(R (R Z190 u66 66) u67 67)⟩,⟨(R u73 Z554 73),(R (R (R u32 Z1631 32) u64 64) u160 160),(R u128 Z3115 128),(R u73 Z554 73)⟩,⟨Z814,Z2041,Z3907,Z814⟩,⟨Z1158,(R Z2300 u173 173),Z4060,Z1158⟩⟩,⟨⟨Z335,Z1430,(R u63 Z2821 63),Z335⟩,⟨Z632,(R (R Z1796 u67 67) u97 97),(R (R (R u62 Z3200 62) u64 64) u190 190),Z632⟩,⟨(R (R Z964 u67 67) u81 81),(R u73 Z2097 73),Z3936,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1202 32),(R (R Z2379 u112 112) u126 126),Z4120,(R u32 Z1202 32)⟩⟩,⟨⟨Z405,Z1490,(R Z2934 u185 185),Z405⟩,⟨Z709,Z1880,Z3318,Z709⟩,⟨Z1037,Z2170,Z3970,Z1037⟩,⟨(R u73 Z1264 73),Z2594,Z4155,(R u73 Z1264 73)⟩⟩,⟨⟨(R Z511 u66 66),(R (R Z1548 u96 96) u126 126),(R u63 Z3024 63),(R Z511 u66 66)⟩,⟨(R Z772 u111 111),Z1958,Z3639,(R Z772 u111 111)⟩,⟨(R u82 Z1109 82),Z2226,Z4032,(R u82 Z1109 82)⟩,⟨(R u82 Z1329 82),Z2680,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨Z288,(R u32 Z1395 32),(R u62 Z2767 62),Z288⟩,⟨Z604,(R u98 Z1739 98),(R u63 (R u62 Z3125 62) 63),Z604⟩,⟨(R u82 Z906 82),Z2053,Z3913,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2324 u111 111),Z4103,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1445 u96 96),Z2859,(R (R Z348 u67 67) u69 69)⟩,⟨(R u73 Z645 73),(R u98 Z1828 98),(R u63 Z3239 63),(R u73 Z645 73)⟩,⟨(R u18 Z981 18),(R u73 Z2106 73),Z3945,(R u18 Z981 18)⟩,⟨Z1214,(R u63 Z2398 63),Z4127,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1497 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R u73 (R u65 Z441 65) 73)⟩,⟨Z718,(R (R Z1900 u69 69) u97 97),Z3488,Z718⟩,⟨Z1051,(R Z2191 u171 171),Z3976,Z1051⟩,⟨(R u73 Z1271 73),Z2623,Z4160,(R u73 Z1271 73)⟩⟩,⟨⟨Z522,(R u63 (R u32 Z1562 32) 63),(R u63 Z3031 63),Z522⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1983 u167 167),Z3756,(R (R Z776 u95 95) u111 111)⟩,⟨Z1126,Z2253,Z4040,Z1126⟩,⟨Z1341,Z2700,Z1341,Z1341⟩⟩⟩,⟨⟨⟨Z308,Z1404,(R (R Z2804 u114 114) u126 126),Z308⟩,⟨Z614,Z1764,(R u63 Z3135 63),Z614⟩,⟨Z917,(R Z2063 u112 112),Z3923,Z917⟩,⟨Z1182,Z2329,Z4109,Z1182⟩⟩,⟨⟨Z380,Z1456,(R u128 Z2902 128),Z380⟩,⟨(R u73 Z651 73),(R u98 Z1838 98),(R u63 Z3243 63),(R u73 Z651 73)⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3955,(R u82 Z1000 82)⟩,⟨Z1227,Z2488,Z4131,Z1227⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1502 32),(R u62 Z2966 62),(R u73 (R u65 Z449 65) 73)⟩,⟨Z724,(R u98 Z1932 98),Z3498,Z724⟩,⟨(R (R Z1070 u69 69) u81 81),Z2198,Z4017,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u73 Z1280 73),(R (R Z2641 u119 119) u123 123),(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 Z539 73),(R u63 Z1571 63),Z3071,(R u73 Z539 73)⟩,⟨(R u32 Z783 32),Z1997,Z3866,(R u32 Z783 32)⟩,⟨Z1133,Z2265,Z4046,Z1133⟩,⟨(R Z1364 u155 155),(R Z2724 u181 181),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z1388 u95 95),(R (R Z2747 u119 119) u125 125),(R u1 Z102 1)⟩,⟨Z548,(R (R (R u32 Z1628 32) u64 64) u160 160),(R u128 Z3109 128),Z548⟩,⟨Z804,Z2011,Z3901,Z804⟩,⟨(R Z1153 u151 151),Z2283,Z4055,(R Z1153 u151 151)⟩⟩,⟨⟨Z318,Z1424,(R u63 Z2815 63),Z318⟩,⟨Z621,Z1789,(R u63 Z3140 63),Z621⟩,⟨Z950,Z2093,(R (R Z3931 u48 48) u112 112),Z950⟩,⟨(R u32 Z1196 32),Z2364,(R (R Z4115 u48 48) u112 112),(R u32 Z1196 32)⟩⟩,⟨⟨Z402,(R Z1473 u157 157),Z2916,Z402⟩,⟨(R u73 Z663 73),Z1866,(R u128 (R u127 Z3295 127) 128),(R u73 Z663 73)⟩,⟨Z1021,(R u98 Z2157 98),Z3964,Z1021⟩,⟨(R (R Z1259 u9 9) u17 17),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4139 u48 48) u112 112),(R (R Z1259 u9 9) u17 17)⟩⟩,⟨⟨(R u73 Z489 73),(R u62 (R u32 Z1516 32) 62),(R (R Z3017 u114 114) u126 126),(R u73 Z489 73)⟩,⟨Z751,(R u98 Z1944 98),Z3560,Z751⟩,⟨(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),Z4029,(R u18 Z1081 18)⟩,⟨(R u82 Z1323 82),Z2652,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1392 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R u1 Z205 1)⟩,⟨Z557,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u128 Z3116 128),Z557⟩,⟨(R (R Z827 u96 96) u112 112),Z2043,Z3908,(R (R Z827 u96 96) u112 112)⟩,⟨Z1161,(R Z2302 u173 173),Z4061,Z1161⟩⟩,⟨⟨Z336,Z1436,(R u63 Z2823 63),Z336⟩,⟨Z633,(R u34 Z1801 34),(R (R (R u62 Z3201 62) u64 64) u190 190),Z633⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2100 73),Z3938,(R (R Z966 u67 67) u81 81)⟩,⟨Z1205,(R (R Z2381 u112 112) u126 126),Z4121,Z1205⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z1494 u95 95),(R Z2935 u185 185),(R u73 (R u65 Z434 65) 73)⟩,⟨Z711,Z1881,Z3319,Z711⟩,⟨Z1038,Z2183,Z3971,Z1038⟩,⟨Z1265,(R Z2616 u179 179),Z4156,Z1265⟩⟩,⟨⟨Z512,(R (R Z1552 u96 96) u126 126),(R u63 Z3025 63),Z512⟩,⟨(R (R Z773 u95 95) u111 111),Z1974,Z3644,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2231,Z4034,(R u82 Z1113 82)⟩,⟨(R u82 Z1331 82),Z2681,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u32 Z1399 32),Z2782,(R (R Z294 u66 66) u69 69)⟩,⟨Z610,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u62 Z3126 62) 63),Z610⟩,⟨(R u82 Z907 82),Z2056,Z3916,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z4104,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1446 u96 96),Z2863,(R (R Z349 u67 67) u69 69)⟩,⟨Z647,(R u98 Z1829 98),(R u63 Z3240 63),Z647⟩,⟨(R u82 Z997 82),(R u73 Z2109 73),Z3949,(R u82 Z997 82)⟩,⟨Z1215,(R u63 Z2399 63),Z4128,Z1215⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1499 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R u73 (R u65 Z443 65) 73)⟩,⟨Z719,(R (R Z1901 u69 69) u97 97),Z3489,Z719⟩,⟨Z1053,(R Z2193 u171 171),Z3977,Z1053⟩,⟨(R u73 Z1273 73),Z2624,Z4163,(R u73 Z1273 73)⟩⟩,⟨⟨Z530,(R u63 (R u32 Z1563 32) 63),(R u63 Z3035 63),Z530⟩,⟨Z777,(R Z1984 u167 167),Z3773,Z777⟩,⟨Z1129,Z2257,(R (R Z4041 u48 48) u112 112),Z1129⟩,⟨Z1350,Z2706,Z1350,Z1350⟩⟩⟩,⟨⟨⟨Z309,(R u32 Z1407 32),(R (R Z2805 u114 114) u126 126),Z309⟩,⟨Z615,(R Z1769 u33 33),(R u63 Z3136 63),Z615⟩,⟨Z934,Z2064,Z3924,Z934⟩,⟨(R u32 Z1184 32),(R u62 Z2335 62),Z4110,(R u32 Z1184 32)⟩⟩,⟨⟨Z384,Z1464,(R u128 Z2903 128),Z384⟩,⟨Z654,(R u98 Z1839 98),(R u63 Z3244 63),Z654⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3956,(R u82 Z1007 82)⟩,⟨(R Z1234 u96 96),Z2499,(R (R Z4135 u48 48) u112 112),(R Z1234 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1503 32),Z2994,(R u73 (R u65 Z450 65) 73)⟩,⟨(R Z747 u143 143),(R u98 Z1936 98),Z3521,(R Z747 u143 143)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2205,Z4018,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1290 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u73 Z541 73),(R u63 Z1572 63),(R (R Z3092 u64 64) u188 188),(R u73 Z541 73)⟩,⟨(R u32 Z785 32),(R (R Z2005 u111 111) u119 119),Z3868,(R u32 Z785 32)⟩,⟨Z1135,(R Z2270 u112 112),Z4047,Z1135⟩,⟨(R Z1366 u155 155),(R Z2726 u181 181),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
