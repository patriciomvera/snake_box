import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 548875) (lf 1499289) (lf 1925227) (lf 3473791)) (node (lf 7600842263877932630150) (lf 14564335817) (lf 65428660183123) (lf 113260301500446)) (node (lf 120409073901723) (lf 1728595) (lf 14093888997944969642046) (lf 131953878499386)) (node (lf 11342766217) (lf 68725987057693) (lf 3359067) (lf 11342766217))) (node (node (lf 11208351879) (lf 12550824091) (lf 1941613) (lf 9664503824)) (node (lf 116558434312338) (lf 120410416439435) (lf 68727597867093) (lf 13825761358)) (node (lf 10671571086) (lf 7852433491) (lf 3514795) (lf 119860592590926)) (node (lf 129205167055019) (lf 106390194929471084095537232) (lf 3309923) (lf 129205167055019))) (node (node (lf 11476787339) (lf 4228243487) (lf 1135037413930401964) (lf 119856968712216)) (node (lf 118208171532423) (lf 1695823) (lf 13872528070710259515496) (lf 102266258800686)) (node (lf 1368227) (lf 118211594469526) (lf 3522863) (lf 16913186940)) (node (lf 91277957943850287122169870) (lf 108203214782563847118798918) (lf 3285391) (lf 91277957943850287122169870))) (node (node (lf 87420906365067) (lf 118211393167559) (lf 62129722695761) (lf 14362574876)) (node (lf 50031738724379) (lf 53331750412361) (lf 2072701) (lf 14362787894)) (node (lf 100617059377319) (lf 12765570287955625000986) (lf 3195205) (lf 16643981413)) (node (lf 32439284424723) (lf 62129454243881) (lf 3424633) (lf 32439284424723)))) (node (node (node (lf 1335431) (lf 1384601) (lf 13355938164705535475786) (lf 85771570872336)) (node (lf 114358941237384) (lf 14564270217) (lf 13651122102529593851954) (lf 10604027934)) (node (lf 14832345243) (lf 12470512450370236071954) (lf 8658034801) (lf 13825065027)) (node (lf 15637749897) (lf 1135028616763703452) (lf 3490139) (lf 15637749897))) (node (node (lf 13356032135) (lf 2072763) (lf 68726792478797) (lf 133050571571216)) (node (lf 30238650327047) (lf 6241755211) (lf 138554908754132) (lf 786467)) (node (lf 2080612369) (lf 14295916693) (lf 3522847) (lf 131955220676686)) (node (lf 3288703019) (lf 106994141352965631956762658) (lf 3424615) (lf 3288703019))) (node (node (lf 13624500363) (lf 811075) (lf 7584211023) (lf 128653061865496)) (node (lf 7896026202252887867526) (lf 100949364644900102929432590) (lf 136905574121688) (lf 119858445107246)) (node (lf 10773348927599370633250) (lf 66526963769417) (lf 3473719) (lf 131956025983066)) (node (lf 11745444006) (lf 128108608643239) (lf 3457393) (lf 11745444006))) (node (node (lf 96216999387271) (lf 127007486173319) (lf 111225898279995991998988336) (lf 126454307012636)) (node (lf 50031738707979) (lf 62128917192781) (lf 1711438235534458972) (lf 128655075131446)) (node (lf 100617059360903) (lf 14698569931) (lf 3342661) (lf 136354877866086)) (node (lf 837769598262853778) (lf 108807456308923179341512744) (lf 3187075) (lf 837769598262853778)))) (node (node (node (lf 89070240874630) (lf 1531963) (lf 15906726115) (lf 95667175669776)) (node (lf 5570453523) (lf 58829174317131) (lf 16309182643) (lf 133051511095326)) (node (lf 2080595983) (lf 133605361377491) (lf 3187075) (lf 827459)) (node (lf 32438747488267) (lf 6510338079) (lf 3408225) (lf 32438747488267))) (node (node (lf 900812294652502150) (lf 2072733) (lf 110016382146554406048989228) (lf 86871619387416)) (node (lf 100615985504407) (lf 15906480331) (lf 8121147447) (lf 15704809578)) (node (lf 6509813777) (lf 119311441748167) (lf 3326245) (lf 14631485530)) (node (lf 11611234445) (lf 133056343859362) (lf 3309929) (lf 11611234445))) (node (node (lf 918828892453707914) (lf 1745097) (lf 7449960495) (lf 138548666662936)) (node (lf 10268893321) (lf 113813078204559) (lf 2072763) (lf 128654538260526)) (node (lf 11544101026) (lf 119311441764505) (lf 3391803) (lf 827488)) (node (lf 62125695688749) (lf 127558852821158) (lf 3359091) (lf 62125695688749))) (node (node (lf 113811198713999) (lf 1646665) (lf 16175169744) (lf 136349911810076)) (node (lf 120407194837147) (lf 114912858316945) (lf 1056863) (lf 138550679928886)) (node (lf 6715398561535624495238) (lf 990912328639266970) (lf 3359055) (lf 138554169589866)) (node (lf 1499191) (lf 132506789404873) (lf 3416479) (lf 1499191)))) (node (node (node (lf 9597689991) (lf 1414164371814563866) (lf 15772442827) (lf 113259361976336)) (node (lf 12013756563) (lf 120410416455883) (lf 66528306159701) (lf 11678277678)) (node (lf 87421577519247) (lf 1089990970819895442) (lf 3326211) (lf 16241279043)) (node (lf 96218878664843) (lf 53332690018385) (lf 3514795) (lf 96218878664843))) (node (node (lf 9597722763) (lf 4228341807) (lf 132507057873069) (lf 102264782405656)) (node (lf 100615985488019) (lf 15906611405) (lf 2039929) (lf 16643981347)) (node (lf 6509764625) (lf 118761685926086) (lf 3359023) (lf 15705227370)) (node (lf 26941189349391) (lf 893029) (lf 3457387) (lf 26941189349391))) (node (node (lf 43433863553039) (lf 56630151028807) (lf 1974385) (lf 100066027552796)) (node (lf 1269787) (lf 114363102445710) (lf 1925339) (lf 138550143057966)) (node (lf 56628540153895) (lf 1117012018828214424) (lf 3522875) (lf 16241279072)) (node (lf 1466419) (lf 127008761233574) (lf 3539315) (lf 1466419))) (node (node (lf 96217938911367) (lf 14027399367) (lf 65428794531939) (lf 95668115193886)) (node (lf 102815008776339) (lf 132505178579089) (lf 974911) (lf 119859250413626)) (node (lf 1384489) (lf 68725987057755) (lf 3162451) (lf 136355683172466)) (node (lf 93696104730988573316399126) (lf 136905372803241) (lf 3359103) (lf 93696104730988573316399126))))) (node (node (node (node (lf 9518817198302440800262) (lf 2039991) (lf 61030211084331) (lf 3506559)) (node (lf 79724123619464) (lf 15638077641) (lf 13651122103080490647634) (lf 14362591262)) (node (lf 8043618171440365453450) (lf 63228026200147) (lf 8658067577) (lf 133053390143546)) (node (lf 15637749927) (lf 121510733455517) (lf 3391835) (lf 15637749927))) (node (node (lf 13355835527) (lf 12550758555) (lf 68727060930667) (lf 126453501706256)) (node (lf 116558702747794) (lf 129206509461643) (lf 68727597867061) (lf 1753123)) (node (lf 10671538318) (lf 7852499029) (lf 3547567) (lf 13825212494)) (node (lf 129204361715851) (lf 1859683) (lf 3342691) (lf 129204361715851))) (node (node (lf 13624270987) (lf 581699) (lf 1135039063399170220) (lf 10201333784)) (node (lf 118209782210711) (lf 100949364644900102929465414) (lf 13872528070710259515480) (lf 11677491246)) (node (lf 1400995) (lf 1777753) (lf 3359031) (lf 14630518874)) (node (lf 91277957943850287122137102) (lf 108203214782563847118798886) (lf 3375473) (lf 91277957943850287122137102))) (node (node (lf 96216999387275) (lf 127008023060679) (lf 62129722695729) (lf 119857237147676)) (node (lf 50029859659795) (lf 62128917192783) (lf 14020102025498824900700) (lf 119858981978166)) (node (lf 96218610196615) (lf 12765570287955624935450) (lf 3227973) (lf 128658296356966)) (node (lf 63225878470707) (lf 66527500754985) (lf 3449251) (lf 63225878470707)))) (node (node (node (lf 1204363) (lf 2039977) (lf 13355938164705535475754) (lf 86871082516496)) (node (lf 114358941221000) (lf 15638012041) (lf 16443662563) (lf 126454441230366)) (node (lf 990878240020267148) (lf 120410953392339) (lf 8658034785) (lf 1753155)) (node (lf 1400875) (lf 1135028616763637916) (lf 3539291) (lf 1400875))) (node (node (lf 92919001391241) (lf 16980074653) (lf 68726792478765) (lf 136349106503696)) (node (lf 87421443301523) (lf 7315497035) (lf 138555110105300) (lf 1335392)) (node (lf 6509813789) (lf 14832836821) (lf 3178789) (lf 133054732320846)) (node (lf 7315234859) (lf 106994141370980030466244642) (lf 3457383) (lf 7315234859))) (node (node (lf 95117487743115) (lf 696393) (lf 7584210991) (lf 131951596797976)) (node (lf 7896026205551422750854) (lf 100949364644899552838074382) (lf 2072819) (lf 11677728814)) (node (lf 1384611) (lf 53332287234073) (lf 3506487) (lf 133055537627226)) (node (lf 11745443982) (lf 128108608413863) (lf 3482023) (lf 11745443982))) (node (node (lf 113809185431687) (lf 127008023044231) (lf 111225898279995991730552880) (lf 128653330300956)) (node (lf 87421711769747) (lf 62128917192777) (lf 2072813) (lf 131953610063926)) (node (lf 127005875364007) (lf 120410684874907) (lf 3211591) (lf 138553901154406)) (node (lf 1089973376620322978) (lf 108807751456828358694338600) (lf 3219847) (lf 1089973376620322978)))) (node (node (node (lf 4764852231) (lf 32439015923739) (lf 130307900334251) (lf 100065222246416)) (node (lf 10134659219) (lf 58829979639883) (lf 1099011914909499570) (lf 136350046027806)) (node (lf 4228112411) (lf 120410953375891) (lf 3195139) (lf 15435874371)) (node (lf 58827831894059) (lf 6376087631) (lf 3440993) (lf 58827831894059))) (node (node (lf 1138699) (lf 16979959965) (lf 110016824881924623227781164) (lf 10939990040)) (node (lf 118208171548823) (lf 14832771277) (lf 7986896999) (lf 16107462768)) (node (lf 1946361873) (lf 119311441748119) (lf 3162411) (lf 1753184)) (node (lf 1417357) (lf 133056612294818) (lf 3359083) (lf 1417357))) (node (node (lf 1171471) (lf 1745101) (lf 7449927759) (lf 86871887822876)) (node (lf 14563877015) (lf 114363102478534) (lf 1990891) (lf 131953073193006)) (node (lf 1368103) (lf 136903762043081) (lf 3440955) (lf 15435874400)) (node (lf 26941189333009) (lf 1044962122311188646) (lf 3391859) (lf 26941189333009))) (node (node (lf 96217938911371) (lf 5973286983) (lf 16175136976) (lf 138548935098396)) (node (lf 120407060603027) (lf 132505178595529) (lf 1056831) (lf 12482797626)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3408207) (lf 133057014022256)) (node (lf 11437512784544503578662) (lf 132506789404841) (lf 3441021) (lf 11437512784544503578662)))) (node (node (node (lf 11208302727) (lf 11584834533905444192282) (lf 15772442795) (lf 14362476560)) (node (lf 14161240211) (lf 129206509478091) (lf 66528306159669) (lf 12215148598)) (node (lf 87421510402190) (lf 1089990970954113170) (lf 3350935) (lf 16643981379)) (node (lf 129204361732267) (lf 53332555800657) (lf 3539297) (lf 129204361732267))) (node (node (lf 10403029131) (lf 4228341791) (lf 139104396091597) (lf 10201096216)) (node (lf 118208171532435) (lf 14832738445) (lf 66528440393817) (lf 16644333688)) (node (lf 352291) (lf 972895731106496662) (lf 3440943) (lf 16107880560)) (node (lf 25841409253391) (lf 1892455) (lf 3539307) (lf 25841409253391))) (node (node (lf 25840603750411) (lf 56630151012359) (lf 62129856946281) (lf 102265050841116)) (node (lf 32437673631771) (lf 113813011087502) (lf 1925307) (lf 102266795671606)) (node (lf 30239724199943) (lf 1794139) (lf 3350935) (lf 16643981408)) (node (lf 32439284441139) (lf 1908841) (lf 3252619) (lf 32439284441139))) (node (node (lf 113810124955783) (lf 14564270279) (lf 65428794531923) (lf 100066161770526)) (node (lf 120407194820755) (lf 132505178546321) (lf 909407) (lf 12483035194)) (node (lf 3288670247) (lf 53332555816989) (lf 3277139) (lf 138554706460786)) (node (lf 12282290327) (lf 1080992019110232232) (lf 3383707) (lf 12282290327))))) (node (node (node (node (lf 1138823) (lf 16711606441) (lf 59930565173323) (lf 3539327)) (node (lf 936828446616682632) (lf 14027399305) (lf 13651122103080490647602) (lf 119857371365406)) (node (lf 1286173) (lf 63228026183699) (lf 8658067569) (lf 136351925076026)) (node (lf 1384585) (lf 121510733389981) (lf 3440987) (lf 1384585))) (node (node (lf 11208417415) (lf 1532077) (lf 62129722712141) (lf 128652524994576)) (node (lf 1237015) (lf 1053962173263995018) (lf 136905641320661) (lf 1753251)) (node (lf 87421510402190) (lf 14564368595) (lf 3383707) (lf 126457662455886)) (node (lf 8633913990596238000266) (lf 63229100089443) (lf 3359079) (lf 8633913990596238000266))) (node (node (lf 11476885643) (lf 614467) (lf 7584211051) (lf 10201374744)) (node (lf 118209782145159) (lf 100948774286038799349235726) (lf 13872528070710259417176) (lf 113261375242286)) (node (lf 1466531) (lf 66526963769429) (lf 3408183) (lf 126458467762266)) (node (lf 91277957943849737030778894) (lf 108203214782563847118569510) (lf 3408241) (lf 91277957943849737030778894))) (node (node (lf 113809185431691) (lf 127008023109831) (lf 111225898279995991999184976) (lf 10469769244)) (node (lf 50031738740763) (lf 53331750412305) (lf 1711438235534524524) (lf 12214599734)) (node (lf 127005338443943) (lf 12765570287405265141786) (lf 3260741) (lf 131956831289446)) (node (lf 63225610002451) (lf 66528037642313) (lf 3506553) (lf 63225610002451)))) (node (node (node (lf 1335435) (lf 2039961) (lf 13355938164705535279146) (lf 9663963152)) (node (lf 1812127763) (lf 1663051) (lf 134706483716307) (lf 128653464518686)) (node (lf 1302559) (lf 133605092925651) (lf 8657969249) (lf 14630469699)) (node (lf 32438747504683) (lf 6510338139) (lf 3318163) (lf 32438747504683))) (node (node (lf 110511187435657) (lf 1417373) (lf 68727060930637) (lf 138548129792016)) (node (lf 118207768879251) (lf 7315628109) (lf 8121147507) (lf 1335397)) (node (lf 2080579601) (lf 16443449557) (lf 3227941) (lf 136353267253326)) (node (lf 7315267629) (lf 133606435250403) (lf 3539303) (lf 7315267629))) (node (node (lf 112711552868493) (lf 11953940565911115726914) (lf 7449960551) (lf 133051108442136)) (node (lf 1253401) (lf 114912858300615) (lf 2072811) (lf 11677769774)) (node (lf 1417379) (lf 66526963769369) (lf 3522871) (lf 136354072559706)) (node (lf 11745411214) (lf 127008828350631) (lf 3506545) (lf 11745411214))) (node (node (lf 96217938927759) (lf 963883583378350214) (lf 132506990739664) (lf 131951865233436)) (node (lf 87421711769739) (lf 62128917192721) (lf 1056887) (lf 133053121708086)) (node (lf 127005338427527) (lf 14698569883) (lf 3342663) (lf 131957099724906)) (node (lf 1089973376418857106) (lf 108807751488355205353373736) (lf 3375485) (lf 1089973376418857106)))) (node (node (node (lf 4764917767) (lf 1414164371814629418) (lf 15906726091) (lf 102264245534736)) (node (lf 10403111059) (lf 58829174300683) (lf 2007157) (lf 138549069316126)) (node (lf 17044242358287) (lf 133605092909203) (lf 3260675) (lf 15704342595)) (node (lf 58827831861259) (lf 6376087583) (lf 3473761) (lf 58827831861259))) (node (node (lf 1812062219) (lf 138550948757660) (lf 139104396091627) (lf 95667712540696)) (node (lf 118207768879239) (lf 15906513101) (lf 7986896951) (lf 16241279011)) (node (lf 6509797401) (lf 119311441649815) (lf 3309867) (lf 1753189)) (node (lf 1941677) (lf 827491) (lf 3391851) (lf 1941677))) (node (node (lf 25840603766799) (lf 14228750536) (lf 7449927727) (lf 10940022812)) (node (lf 14563877001) (lf 936862535504150670) (lf 1990875) (lf 133052584837166)) (node (lf 30239724216359) (lf 119311441666201) (lf 3473723) (lf 15704342624)) (node (lf 62125695688745) (lf 1044962122311188646) (lf 3424627) (lf 62125695688745))) (node (node (lf 113810124955787) (lf 7047028807) (lf 132506990739664) (lf 10603487262)) (node (lf 102814874558603) (lf 114912858284177) (lf 974959) (lf 113262180548666)) (node (lf 8486322021408760414342) (lf 53332555817045) (lf 3457359) (lf 136355548954736)) (node (lf 11437512784544503578646) (lf 136904835915945) (lf 3506557) (lf 11437512784544503578646)))) (node (node (node (lf 13355786375) (lf 12550758555) (lf 15772246187) (lf 119856431841296)) (node (lf 7748434236364146507923) (lf 113813212455051) (lf 68727329415253) (lf 12483584058)) (node (lf 87421510402190) (lf 1744981) (lf 3449251) (lf 16912449603)) (node (lf 129204227498123) (lf 6510321753) (lf 3162467) (lf 129204227498123))) (node (node (lf 13624254603) (lf 4228309039) (lf 139104396091565) (lf 113259898847256)) (node (lf 118209782145171) (lf 15906480269) (lf 66528306077785) (lf 16912769148)) (node (lf 417827) (lf 118761685926038) (lf 3457327) (lf 16242098290)) (node (lf 61026049810471) (lf 61029942616163) (lf 3244397) (lf 61026049810471))) (node (node (lf 25840603750407) (lf 12027628456416746422278) (lf 62129856946257) (lf 10469531676)) (node (lf 50029859676187) (lf 1712209) (lf 1794235) (lf 12214362166)) (node (lf 56628540203047) (lf 51133398278171) (lf 3547567) (lf 16912449632)) (node (lf 63225610018867) (lf 66528037642343) (lf 3375481) (lf 63225610018867))) (node (node (lf 113811198697607) (lf 15638012103) (lf 64329148555347) (lf 102265185058846)) (node (lf 102815008776331) (lf 941365585509941392) (lf 909375) (lf 126456320278586)) (node (lf 7046832169) (lf 68725718605853) (lf 3293523) (lf 138555109113976)) (node (lf 100617260679318) (lf 1117020816129196200) (lf 3408255) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 16711606425) (lf 59930564976683) (lf 83572547584016)) (node (lf 114358941237388) (lf 15638143177) (lf 13651122103080490516530) (lf 10603986974)) (node (lf 10537361549) (lf 12470404363979179180050) (lf 8658067553) (lf 138550948364346)) (node (lf 1908905) (lf 1135028616763703500) (lf 3473755) (lf 1908905))) (node (node (lf 13355901063) (lf 1532061) (lf 62129722712109) (lf 131951059927056)) (node (lf 30238650343447) (lf 1679437) (lf 139104933028053) (lf 14631067738)) (node (lf 2080612377) (lf 14832804051) (lf 3490079) (lf 128656685744206)) (node (lf 1417261) (lf 106993846205060452603936802) (lf 3408231) (lf 1417261))) (node (node (lf 13624369291) (lf 680003) (lf 7584211047) (lf 126454038577176)) (node (lf 6715326495144419672198) (lf 100949364644900102929465358) (lf 16712016089) (lf 14362722350)) (node (lf 1859747) (lf 53332287332377) (lf 3424567) (lf 128657491050586)) (node (lf 96218744414351) (lf 108203214782563297027211302) (lf 3441009) (lf 96218744414351))) (node (node (lf 87420906365063) (lf 118211393151111) (lf 111225898279995991999184944) (lf 10469810204)) (node (lf 50031738707987) (lf 62127843434513) (lf 1711438235534524508) (lf 126456051843126)) (node (lf 127005875314855) (lf 14832853203) (lf 3293509) (lf 133056342933606)) (node (lf 133602945163411) (lf 66528037642281) (lf 3539321) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 136351657033880) (lf 13355938164155175485482) (lf 10939924496)) (node (lf 5570256915) (lf 50033081294923) (lf 16309313747) (lf 131951999451166)) (node (lf 2080595991) (lf 118211795902611) (lf 3162371) (lf 786499)) (node (lf 58827831877675) (lf 6510338127) (lf 3375457) (lf 58827831877675))) (node (node (lf 900812294115631238) (lf 2072749) (lf 68727060930605) (lf 85772107743256)) (node (lf 87421443301511) (lf 14027432139) (lf 8121147495) (lf 15436374118)) (node (lf 6509813785) (lf 16443482325) (lf 3309861) (lf 138552290541646)) (node (lf 1417387) (lf 128658297348258) (lf 3211625) (lf 1417387))) (node (node (lf 918828891648401546) (lf 1679561) (lf 7449960527) (lf 136349643374616)) (node (lf 5972893719) (lf 114912858267791) (lf 2072795) (lf 126455514972206)) (node (lf 1417385) (lf 136903762043093) (lf 3359035) (lf 138553095848026)) (node (lf 96218677297294) (lf 127558852821190) (lf 3539313) (lf 96218677297294))) (node (node (lf 113810124972175) (lf 1035941177416278150) (lf 16175169768) (lf 133051376877596)) (node (lf 102815008792731) (lf 132505178595533) (lf 1056879) (lf 136351656640566)) (node (lf 127005875298439) (lf 14698504347) (lf 3244363) (lf 136355146301546)) (node (lf 7852171315) (lf 136905372803303) (lf 3391869) (lf 7852171315)))) (node (node (node (lf 4765048839) (lf 1414164371814629402) (lf 15906726059) (lf 9664225296)) (node (lf 14161207443) (lf 99739700883462732043010058) (lf 68727597867123) (lf 11677319203)) (node (lf 86441664369572064459407374) (lf 1089988771796639890) (lf 3293443) (lf 16107044931)) (node (lf 90067113590792198824411146) (lf 6375989279) (lf 3490145) (lf 90067113590792198824411146))) (node (node (lf 2885902347) (lf 4228341815) (lf 132507057873101) (lf 100065759117336)) (node (lf 118209782161559) (lf 14027432077) (lf 7986798647) (lf 16241680498)) (node (lf 6509797393) (lf 118211661586583) (lf 3326251) (lf 15436791910)) (node (lf 1433647) (lf 860261) (lf 3441003) (lf 1433647))) (node (node (lf 43432789811215) (lf 1630279) (lf 7449731119) (lf 95667980976156)) (node (lf 972861642219094152) (lf 114363102478478) (lf 1990843) (lf 136351119769646)) (node (lf 56628003282983) (lf 136903762043033) (lf 3506491) (lf 16107044960)) (node (lf 62125695688721) (lf 127558852591782) (lf 3506547) (lf 62125695688721))) (node (node (lf 113811198697611) (lf 7047159881) (lf 1990771) (lf 10940039198)) (node (lf 120407060603019) (lf 132505178595473) (lf 974943) (lf 14362820666)) (node (lf 8486322024707295297670) (lf 53332555817037) (lf 3490127) (lf 138554572243056)) (node (lf 11437512784544503480342) (lf 136905372803273) (lf 3539325) (lf 11437512784544503480342)))) (node (node (node (lf 10134610055) (lf 1532075) (lf 1062978719843958954) (lf 9664462864)) (node (lf 86321931657363) (lf 129207314800843) (lf 68727329415221) (lf 1335363)) (node (lf 10671571094) (lf 5973385299) (lf 3482023) (lf 14362984526)) (node (lf 102816082649227) (lf 6510288977) (lf 3195235) (lf 102816082649227))) (node (node (lf 10403045515) (lf 4228309023) (lf 132507057627309) (lf 14362542104)) (node (lf 100615985488007) (lf 8707854109071898132620) (lf 113643749955258445950943320) (lf 100067235512366)) (node (lf 811043) (lf 118761685827734) (lf 3506479) (lf 16644751480)) (node (lf 91277957943850287122169894) (lf 57731273482311) (lf 3309933) (lf 91277957943850287122169894))) (node (node (lf 43433863667727) (lf 12027736542807803314182) (lf 62129856913489) (lf 113260167282716)) (node (lf 32437539397643) (lf 53331750412365) (lf 1135040162709586106) (lf 113261912113206)) (node (lf 56628540137479) (lf 12765570287955625001034) (lf 3178821) (lf 16241279077)) (node (lf 63225878454323) (lf 62129454243913) (lf 3408249) (lf 63225878454323))) (node (node (lf 113811198828687) (lf 13490512009) (lf 64329148424243) (lf 10603749406)) (node (lf 120407194820747) (lf 1080978823225868432) (lf 778303) (lf 128655343566906)) (node (lf 1384615) (lf 68725987057749) (lf 3342675) (lf 1384615)) (node (lf 1499305) (lf 1117024664621220008) (lf 3441023) (lf 1499305))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a3bfc3110671 0xb0a3c0c61f03ae 0x1e0e1718449071e 0xf023c2c28104a9) (w 0x112c3674787895e 0x115436947898eca 0x7023c4c789088e 0x17ec2d2478b80aa)) (q (w 0x14ee2f1853a8f1b 0x1e3e3a983dd0eb5 0x192a3c8c34d0c8d 0x1e4e3ba8757069a) (w 0x1c43cac2f105ad 0x1da43c887528f2f 0x1e662f185e08f23 0x171e2f085e30b8d))) (q (q (w 0x9523cdc3ad079d 0x17ec29c479d86aa 0xf7425784be8a73 0x14942fc85008f3f) (w 0x1e8e2fd85dc8f43 0x17e23d2c5fb0b1d 0x1e342ee47a78bf6 0x111c1ee879f0782)) (q (w 0x17ec2a747a9895e 0x1eae05981228a9f 0x1eb634782ed0c15 0x17723d7c51f0b55) (w 0x1ec628087a78f4e 0x1ece257879f088e 0xffa3d1c7a30a85 0x7c16c47b58306)))) (q (q (q (w 0x1ee615787848f6f 0x17ec2e147bb85b2 0x9523dfc5f90f7b 0x9523e0c2f105ea) (w 0x148c29447c3853a 0x6860d081ce8a53 0x170a3e2c15d037d 0x180c28047c78a72)) (q (w 0x1f2605781228c07 0x1cda3e5c0b5067d 0x11343b247cd895e 0xe3439847cf888a) (w 0x1f363e6873e8fa3 0x1b823e8c7d10e65 0xb6a3e9c73f0962 0x12c437347bb8f76))) (q (q (w 0x12dc3b447d5895e 0x1a123eac7d50dde 0x1a1a3ebc38d0722 0x1f5e3eb8743072a) (w 0xff23ecc1930381 0xb4a3edc27d0796 0xc23eec2ef053a 0x1ef42d247df8036)) (q (w 0x13142e384668b4b 0x1134281842307ba 0xbbc12a47e1895e 0x1f9619287b88fc7) (w 0x1b1c3f3c0b3023d 0x2cc37047e98cf2 0x4823f5c11f0162 0x1a9400847ed80fe))))) (q (q (q (q (w 0x1afc03f86de8fdf 0x1fce03980108fe3 0x1b623fac6bf0d36 0x17b23f9c6bd0fe6) (w 0x8c434a45258a4a 0x1fe62cc85968fef 0x15da2bac5cb0ae9 0x14fe29f85778b32)) (q (w 0x19f23fdc51d0a8d 0x17ec2c047fd846e 0x155a400c58f0fff 0x17c42a848038a42) (w 0x200e40185888aa3 0x17b2353c6a70021 0x1af400848058ffe 0x20263558010900f))) (q (q (w 0x3b4405c69d0021 0x146c2b4480d81d6 0xb4a407c531049a 0x17fc280481184ca) (w 0x204e10481508bff 0x7223cec3510f39 0xe4c398481582d6 0x1a9c03a8720902f)) (q (w 0x206e28f853c9033 0x207640480750e45 0x1a9438f80750021 0x20861c78732903f) (w 0x2ac059881f903e 0x1b2a411c121023e 0x1b1a412c72300fe 0x150a413c71f00fe)))) (q (q (q (w 0x148c2e745438bf6 0x1a6c008482988d6 0x20b62e586009057 0x70c29ec5010a7a) (w 0x20c62918540905f 0x17ba0ccc1990395 0x148429348338be2 0x149e03f81248a43)) (q (w 0x204a41ac0750241 0x20de36d869b044a 0x54241cc07f0395 0x157c12646a58d4a) (w 0x1af635e81509077 0x1c1c41ec22f02a1 0x1a0234ec2090d3a 0x14c241fc68f0892))) (q (q (w 0x48228dc1490a36 0x2ac08f453180e6 0x7f2421c0f91083 0x1a9a422c141028a) (w 0x211e08080fd01f2 0x1d6a424c43b08d9 0x1512425c6e50962 0x1fc31e484d8aa2)) (q (w 0x3ec08f484f8c6a 0x214e2fd857090a3 0x215e16488558b1e 0x1cda2c1c5f10b05) (w 0x1d6a42cc73b07de 0x1d6a42dc5070a06 0xf5a42ec5090a1a 0x1d7242fc16507e6)))))) (q (q (q (q (q (w 0x1b4a41ec6ab107a 0x151a430c6cf07de 0x8ec360453b8a76 0x8e433e45478cf2) (w 0x1cc22a3c5470482 0x1a32431c683072a 0x1a02432c68f088a 0x1a32433c68b08a6)) (q (w 0xf12434c681089e 0x1a64008486b87ba 0x2116422801090db 0x21be38f84530e6d) (w 0x1a0a350c6a10021 0x1a2a438c7330722 0x1a32439c7530722 0x21de3488875874a))) (q (q (w 0xe443ac83a50ea9 0xe4433b487790ee 0x3743a146ab8d56 0xc3c19e48798cca) (w 0x5040b9487b86a2 0x11bc14183fc82e7 0x111c3b6487d88e2 0x142c3ba487f889a)) (q (w 0x11ca42ec85d0eae 0xa061408881850e 0x1b4a28fc51f0b91 0x1b422e4c76d08a2) (w 0x17262e4844b088a 0x220e36584510ea9 0x19943ae837d0e85 0x110e15a8442910b)))) (q (q (q (w 0xbfe128825305fd 0x17742d9c5fb0b65 0x22260c98218910f 0x119a445c14f041d) (w 0x178c2ea488d8f8e 0x1742447c5530bab 0xad422048918bf6 0x61c449c47308de)) (q (w 0x225e03d8010912b 0x17b244cc0bb023d 0x22442e1489b8b66 0x174c2f88544913b) (w 0x139c29285d0913f 0x149627881e3090a 0x17ca2e8c5dd0989 0x14762f084e70a3a))) (q (q (w 0x178606080bb0021 0x228616e84710e75 0x2142451c8330bbd 0x14ec0f948518176) (w 0x14ec0e248a5838a 0x78c0c988a4914f 0x1d0a452c4ff09f6 0x143a454c7230726)) (q (w 0xc29588ab8bd2 0xf6c26048ad8292 0x4a6094861e915f 0x1a4a458c34d0985) (w 0x17c42e948b3892e 0x121444f81f48ba7 0x64c0e248b589fe 0x22e605c811e916f))))) (q (q (q (q (w 0x18fa459c8b30d29 0x1bc30d88230272 0x1d403d87ef01f6 0x144428780029047) (w 0x144607881208a1f 0x20222e2c8330b89 0x1e8c26248bb81f6 0x64c36b48bd83ee)) (q (w 0xe3c39548bf8e0a 0xe3c36f48c18eb2 0xe3c39048c38dca 0x4a2390c8a9071a) (w 0x190a454c75705ee 0x4d432948c5824e 0x23261798254918f 0x1562465c15d0389))) (q (q (w 0x30409145238a46 0xec60a383b08ab3 0x48a466c54f0bd9 0xa7c16d48cf80f6) (w 0x11c414182fc91a3 0x75c23548d388de 0x235627d84f105da 0x1a022b8c7bd0ae1)) (q (w 0x1a1a3dec38f0722 0xe5e3de8723072e 0x7ca14fc7d7053e 0xe4432147bd909a) (w 0xe4433d48d78c62 0x78c24448d98dca 0x2376410871e91b7 0x1b2c3c0888d0381)))) (q (q (q (w 0x223627f84fb09e2 0x232e27f84fb1195 0x1992355c6ab0021 0x4dc30548df824e) (w 0x17a429548e18ca6 0x187a471c1490af2 0x239e34388e5825a 0x23a636583910cf1)) (q (w 0x23ae3aa83910d19 0x16e2476c84d0429 0x23c62aa88ef8b96 0x85a479c1af0395) (w 0x64c20648f583c6 0x16d62f885b4881b 0xe3c35048f78a8a 0x23c420548f99012))) (q (q (w 0x148c10a48f18432 0x1f1e3e381c091f7 0x225a47ec1390c35 0x1a6e34d88c300ea) (w 0x1ec40e838d1031 0x1bea40cc7210582 0x3ec07c86f9071a 0x23fe210846c912f)) (q (w 0x24063a9838d0e89 0x15e2481c0d9023d 0x24162af85798bd2 0x21b2483c4970e5d) (w 0x1f22484c07b00fe 0x108c27447c980f6 0x243621184689217 0x47a2d4c5e30b51))))))) (q (q (q (q (q (q (w 0x5fc0b945e38186 0x244613282da921f 0xcf2489c26105a5 0x3ec092491584f6) (w 0x1f963f2833e922f 0x11c248cc2670681 0x7640fe491b8842 0x247e25484c8923b)) (q (w 0x24860fe8099023d 0x23c627f84fb11e1 0x7d2491c0ff0241 0xfea426c215109a) (w 0x4821fdc4c9030e 0x249e16d8925808e 0xb6a221c1b50885 0x20a42a0492980fe))) (q (q (w 0x26448781fc8a83 0x18ce31980109053 0x93400188ab0abd 0x76c0f088ac9157) (w 0x52e0a58010915b 0x23c2495c0610241 0x205c38f48f18326 0x24be04a8122925b)) (q (w 0x1982407c80f0291 0xe2a498c73101c2 0x17321c4c38904a6 0xc4419e438b8b32) (w 0x1f2e3ce87ca8b9b 0xd02499c1870991 0x12c44584915922a 0x24d61e683b09163)))) (q (q (q (w 0x1e9e28087a70985 0x17f249bc4ad092e 0x14041af89398b06 0xe3428383791277) (w 0xa0c13c83d6927b 0x250615c8440927f 0x250e20782130911 0xb8c16388550741)) (q (w 0x108c20448558892 0x9fc0184945888a 0x11ca00ec185003a 0xf6c239427f87de) (w 0x16e42e58586928f 0xa4c207835f0b73 0x21c00c80308b97 0x9941a049498116))) (q (q (w 0x25361bc83629297 0x253e023803f05ad 0x48a017c185005d 0xe2c2cb495180de) (w 0xf7c17584648717 0x19e407686568b2f 0x14024a9c12f026a 0x8ac32b49558bfa)) (q (w 0x8ae1bc837b0db2 0x255e2f785f10bf9 0x256e27189598a02 0x13922b4c5690499) (w 0x8fc35f495d8bda 0x18d4097867892bf 0x258e061812292c3 0x1e1c280882d0b55))))) (q (q (q (q (w 0x16ae369878907ba 0x1192416c07505b5 0xe824b2c5c3073e 0xf022fcc5f90f4a) (w 0x13a22d2c4650b4a 0x18123d2c50112ae 0x140410d89578a46 0x1e7c2e384648437)) (q (w 0x15742a645c787ba 0x14040fa86050a9b 0xce4013833c8abb 0xb5c01182d292cf) (w 0x25ae00f82da92d3 0xe824b6c91904ce 0xb6a1c5c4650716 0x15c4232496f804e))) (q (q (w 0x7e22b8c2e30f06 0x9bc19c49718a9a 0x1ec43cf497392ce 0x25de098867892eb) (w 0x157a3dfc7bf0a01 0x157e126859d0bd2 0x1604280811306c1 0x17b42f885fb0bfa)) (q (w 0x204c31a41138bde 0xf422c0c699025e 0xf422f7c3f502fe 0x9320b3c3f502ce) (w 0x171427145638ac6 0x1ed41ec45c588ca 0xfbc26445f1879e 0x178405689608bf7)))) (q (q (q (w 0x18d22f0c6990022 0x83431a45fd826a 0x1b623dac12f0d33 0x3941b148138996) (w 0xd0405b835892f3 0x159c126497b8672 0xcf405686348acf 0x14024bec343069a)) (q (w 0x241412645f98bf2 0x16262cc8588920b 0xf022ccc9570a01 0x1e244ba495787b6) (w 0x12bc2d549758da6 0x12bc4ba45ab8d9e 0x8dc36049758d9e 0x16662cc821692ff))) (q (q (w 0x19e2416c2a31059 0x53c43e495f92be 0xd824c1c5811303 0x12fa49cc5011272) (w 0x99419c498587b6 0x262601f8122930f 0xeba0c0c1810fbd 0x5140f643af828e)) (q (w 0x5c60a0817083db 0xeca0bbc14102ed 0x50c0d243b3828e 0x5d60a08174834b) (w 0x7a20f5c14503d5 0x20643eb41e9828a 0x206603a89088fbf 0xfa23cfc5090f3d)))))) (q (q (q (q (q (w 0x90c12f43e9876e 0xa5e122829684bf 0xfb21f5c3b707d5 0xee421943b7876e) (w 0x10c61dc843087db 0xc22183c247060d 0x4ec0cb4309848e 0x976121825c832f)) (q (w 0xe9a1d4c13f0751 0x4fc1d543a7827e 0xeae1008836827f 0x21c2219c82710e1) (w 0x2b443d481f903e 0x20de28588b0904f 0x253234dc69b11b1 0x14243d4487b871a))) (q (q (w 0x22c625a88b48f53 0x15c242ac50d10a9 0x12d445245718a1a 0x149625a8524914b) (w 0x16921c5c50d0715 0x145c00145a5888e 0x146628c80028a2f 0xa289c5130005)) (q (w 0x14ac0a440038a2a 0x14ae29681488a2b 0x9320a4c52f0291 0x1594126452d8ac2) (w 0x14be3028500849b 0x1672280c6010a01 0x17a429945618bd2 0x15962f5859e8a67)))) (q (q (q (w 0x14b2289c5eb0a25 0x176c295452d8bd6 0x158e2ed85628a57 0x932001c5c10005) (w 0x16342be424d8b82 0x145e2c685168afb 0x14da2b3c58d0acd 0x156c28c45378ab6)) (q (w 0x5060a080108a33 0x420a3c1470021 0x51400841438286 0x5360a68010828b) (w 0x422adc69f0021 0x19dc008458d8d5a 0x167e35780108b3b 0x422e0c6b70021))) (q (q (w 0x195400845db8d66 0x17ae35d80108bd3 0x42300c6b10021 0x240a840118c1e) (w 0x3600681508013 0xea2007c00f02a1 0x9241d341518492 0x4fe124813e874f)) (q (w 0xe9a0a8c3b502a1 0xed409f43a7876a 0xea60c187da827f 0x22221dac8210865) (w 0xe3c42a44338472 0x15c622485708c0b 0xb4a307c0210245 0x160c2b9465584ae))))) (q (q (q (q (w 0x53c1fe84728cef 0x80c35f44418882 0x85a356c2370d3f 0x240a246af81c2) (w 0x36409046b1801a 0x10c15246b380a6 0x1aee16c82d30d6f 0x17244a288ef0a01)) (q (w 0xd8a3edc6d10da6 0xdf407084e9100a 0x129625285fa9043 0x48442ac0390215) (w 0xe8c4a2488981da 0x42c04980a0916b 0x14642d14093823e 0x23bc45a490982a2))) (q (q (w 0xa4c40886c4916b 0x14642bf494d851a 0x3c004886c9317 0x108c3d2498d801a) (w 0x1b4436985c90f4b 0x264626a86c8931f 0x18d24c9c26b0681 0x95c16149958402)) (q (w 0x2666105898c932f 0x1b024cdc0c30cf1 0x11fc1b046ad8d5a 0x160c23fc4e70d5e) (w 0x1e844aa85ed0aa2 0x840a0499d81c2 0x147628e84c2933f 0x16fa2d8c5670b61)))) (q (q (q (w 0x21b2218c4310ace 0x19c09145bf8086 0x1e7c44389449343 0x21b2443c497074a) (w 0x268e19e8967012a 0x30416d804710d9 0x20640908123066e 0x269e0528122934b)) (q (w 0x10b6217842d101d 0x1192217c7bf08c9 0x10e423747bf8846 0xdf4070847e9353) (w 0x26ae011834088ff 0x12fc4d6c3db08d9 0x97c1258308935f 0x23c28c856d0afe))) (q (q (w 0xd7c1b18013006a 0xc0419c457f8f06 0x26ce1af82571363 0x214c3ff89b58f06) (w 0x10240d583ec936f 0x241418441ab881e 0x113c149893a87db 0x97e009825e920b)) (q (w 0xb8c22482c70f06 0x112417185f89277 0x12b423e87a68bf3 0xc0c2b185bd0356) (w 0x25542da8293120a 0xb7423841ab895a 0x15b22dec3a10ac7 0xc1401a80130a32)))))))) (q (q (q (q (q (q (q (w 0xd8c3c182c71276 0xcf24dcc2e306be 0x8244c649bb8166 0x19e24dfc22f137b) (w 0x270e4dd89c18222 0x15dc1808363058e 0x255430189050b06 0xefc23249c58526)) (q (w 0x170c204893b0f06 0x180c3d085b50aee 0x12b430149c792aa 0x272e18083409393) (w 0x22aa4a1c94306c9 0x6544a18303060a 0x964232840f084a 0x17c436783dd074a))) (q (q (w 0x1e0c16382570026 0x1b0c36686d305c6 0x113c36b84ad0d2e 0xd3431a49cd8526) (w 0x36407287e90b7a 0x25542c1829306c6 0x113c25686030ff2 0x273e11886568b7b)) (q (w 0x1b2436a85bd06f6 0x140428f89cd09d6 0x17542da86030aee 0x17fc4aa85830766) (w 0x1b4422786d7095a 0x1b5426886c1099a 0x6aa2dec6c90996 0x113c1d082e105be)))) (q (q (q (w 0x1b2c2de86d88357 0x139a4e6c6c50b7b 0x274e4aa89d19066 0x112425689d5892e) (w 0xd6c2de49d786f2 0x1b622dec6d713ae 0xd3431a89d7137e 0x26fe36b84ad0bf2)) (q (w 0x133436849d9873a 0x275c4eec6d913b7 0x5ec0a449d78dae 0x1e7c1e1846b0936) (w 0x24ec21383dd074a 0x1e642d482e3138e 0x1124280851f0bfe 0x27644eb8293095a))) (q (q (w 0xdd429685670ad6 0x16f413889bf06ee 0x1b3422489c90aee 0x5ee36b86970d86) (w 0xcfc19c80970631 0x1b622dec26304e3 0x125c273479f899a 0x2554419879f1277)) (q (w 0x1b4436b89bf895a 0xb1c08887e8938f 0xf3a4ebc0d90526 0x275a131c26307e2) (w 0x271c1498363073e 0x16242bb834d0c6a 0x23fa4e3c6d71392 0x125c25f84e307b6))))) (q (q (q (q (w 0x20cc2ff87990f3e 0xe8416e84ad12aa 0x6aa4ebc9c90ff2 0x271c4eb86d1126e) (w 0x1b0c36689c90ff2 0x5ee0bd86d30dae 0x6ae0bd844f13b9 0xc044dd85810cf1)) (q (w 0x44416249c78906 0x26ec19c867904ae 0xa3c43d835f0602 0x271c1d385a10ace) (w 0x16242bb86c30d9a 0x4ac11686568223 0xa3c2af83a6858b 0x26ec180835f0906))) (q (q (w 0x224408882c50cf2 0x162436186cd0bda 0x125c27384ad092e 0x4442fa84e68223) (w 0xe7c229844f092e 0xd141a483430356 0xd3431a817b0d8e 0x2dc0b841118dae)) (q (w 0x273a162c02502f7 0x1e64261455f826a 0x125c27384ad0be6 0xe844e88590938f) (w 0x1b5c4e381aa9393 0x8c436c41118222 0x4441bc837b0cae 0x6ae05b833e8223)))) (q (q (q (w 0x108c4e3c4d30da1 0x38c2bd8308939f 0x26ec1b1824d0cf2 0x2714180858305be) (w 0x113c149890512aa 0xc22071c6c30d9a 0x38c4e349c5811e 0xd241a2834d0c6a)) (q (w 0x44436386d50686 0xa0c23740e38dae 0x15f42d049d188e2 0x102404781510612) (w 0x1ffc2d9887b06be 0xd7a2bec4e30bda 0xb0a4e2c87b138a 0xe7c12fc2c704be))) (q (q (w 0x27142c38575073f 0x14b4126856b0af6 0x1b0c366857d0852 0x1b44409824d8526) (w 0x13d425784bb09a6 0x1b541a2834901c6 0x1812071c6d70222 0x134c36882930afe)) (q (w 0x12bc2c788530ffe 0x1b0c17185f90742 0x44436a86d70d2e 0x134c36a44bb81c6) (w 0x138c21d86d88afb 0x108418e832104aa 0xb2c1aa89c28aff 0x1b3c2af83bf0c6a)))))) (q (q (q (q (q (w 0x138c25f82630db2 0xb7c1f683210afe 0xe8404783a305c2 0x15dc3fc83630812) (w 0x1e642c185b51066 0x17fc4aa86030602 0x1b442278293120a 0x1b0c36684210afa)) (q (w 0x15f6088857c877f 0xb7c1f68321135d 0xe8404782dd05c2 0x1e642c187f906c6) (w 0x24142ff89550c06 0x15f4368844f0526 0x1b5c36186cd077e 0x12ec36980e30222))) (q (q (w 0x23c48443bf8d8e 0xd7c20480350026 0x16cc16182c706c6 0xe842c788530ffe) (w 0x24c33c457d8526 0x208407287e90cae 0xaf436c84d70d82 0xc7412a843b0572)) (q (w 0xd7c06c808f07da 0x1b5436186cd06c6 0x128427142bd8842 0x5442d089cd0ace) (w 0x1ffc47785ed0812 0x1b0c36682bd0b0e 0x1b5426986d10dae 0x11ca15ec42106b6)))) (q (q (q (w 0xb8416f82bd07e2 0x1b0c210857d05ba 0xa4c27a80e30d2e 0x12bc36784d30da2) (w 0x12ec36983bf0dae 0xaf616081110daa 0x15ac184824b04bd 0x23c00185130af6)) (q (w 0xd8c1af80350026 0x214c3ff82c3058e 0x158c001c3a10b1e 0x134c3688293057a) (w 0x1b4c1df84f5095e 0x1a5c36180e30976 0x38e08886d50dae 0x1b5407183791025))) (q (q (w 0x24418340e38222 0x1b42088c4850906 0x38c364844f09b2 0x24dc26a86d48497) (w 0x92c07186c90dae 0x30405a89608497 0x133c36c42bd8bc2 0x38c364824b05bf)) (q (w 0xc1e06289928497 0xaa615682a90811 0x1b22156c39d0495 0x10141cf430989b2) (w 0x20ec2b585790222 0x15dc27184290a5a 0x255430185d51066 0xc24368844f0bfe))))) (q (q (q (q (w 0xd2436186cd0776 0xc2636a8497068a 0xc24367845313a9 0x1b2415684d50daa) (w 0xab636b824b01c6 0x121408880911315 0xcc25e815f0906 0x21b435f8787078e)) (q (w 0xce44b380b704ae 0x1a5c361897d067a 0xd3431a83450686 0x38c26786c88123) (w 0x17320afc2ad0db2 0x12b435f86d5016e 0xd3431a815f0962 0x1b2412583430d8e))) (q (q (w 0xf42071c6d701c6 0xf020afc3d904fa 0x9ac19f424b935a 0x2d4056886c84d7) (w 0xab612885bc84fb 0x952071c0e30d95 0x1a62184c3850706 0x4e43084345826a)) (q (w 0x48415e863500c2 0x1b1c33c811f0fd2 0xe7e2d883ea870b 0xe12049c3290125) (w 0xd141dfc65701e2 0x1b2c364867901c6 0xf3c0148170868b 0x7b40fe43eb87a2)))) (q (q (q (w 0x101605f816f03db 0x12ee1a9834f04a9 0x9aa289c2bd067d 0xcbc48f426b818a) (w 0xcac15987848ac7 0xe7e0be839e8acf 0x4bc103c2070c69 0x1b2c3da80e28af3)) (q (w 0x127c0ef84848af7 0x1b3429b851b032e 0x127427145378d2e 0xf8429b856906fe) (w 0x102c23284690352 0x108c14a82910b2e 0x1b3436987db05c6 0x17b42e183a50d86))) (q (q (w 0x16d42ff85d50f42 0x1b4422784b312aa 0xa462bd83448353 0xa561288283123d) (w 0xd1628a8533032d 0xdfe2ff85d50905 0x10e4299c5ef1319 0x10461f7846f0822)) (q (w 0x3b41b083011345 0x162432b838501b2 0x1b1c1bc8603133a 0xfc43645378cf2) (w 0xcf41c281230136 0x12d435f826b0186 0xa4436a86790a6e 0x1b4c22487b50d8e))))))) (q (q (q (q (q (q (w 0x1b2c36c80e30822 0x14da135c4db0d82 0x1b3c36a84530966 0x9ac3da82910db2) (w 0x1b2c07184db0d82 0x1124430426b899a 0x11f42e2441188a6 0x1b4c3ed82e30846)) (q (w 0xde44828293089e 0x11f636886d50522 0x96401b84291155 0xf04207840904b6) (w 0x11f41f786cf074a 0x16242d485b510f6 0x17fc4aa8303060a 0x1b0c36689050c06))) (q (q (w 0x113c36a80e30d2e 0xa441bc86d10526 0x16cc4a2403787b6 0x11942e285c308f2) (w 0xfbc36982e30846 0xf6c01b84b30d9e 0xa4c22786d501c6 0xde14883790da2)) (q (w 0x1084211846f0da5 0x17b4264849509c6 0x1b4422780e30f42 0x1b6401b829106f2) (w 0x1a7a01bc26b0d96 0x38c01b8479896a 0x8cc4c640378daa 0x11f61bd86570467)))) (q (q (q (w 0x11f42fc82731371 0xfbc1fa86d30f06 0x38c34b86c30776 0x15dc01b86cb0526) (w 0x1b4422786030b12 0x14de36a829104d6 0x250c0ca83050a31 0xdd426885690d82)) (q (w 0x1a5c36186cd06ee 0x3940cb4195881e 0x26c448241978cf2 0x96c12c86c7032a) (w 0x1b3c1d283c104ae 0x16a42ea85b50a6e 0x180c2ff89550b12 0x1b44149844f0daa))) (q (q (w 0xdc365829104d6 0xfd423e419587b6 0x96636a84b30d9e 0x9cc42987ff1371) (w 0x15c4232838b0b86 0x96e1718293089e 0xc042bc899b0679 0x14de2b9858306be)) (q (w 0x15ac296831d04e1 0x16441d0827304be 0x1e0c12b89b50b06 0x96412d84250a6e) (w 0x1afc1f786d305c6 0x12cc25a86c70d9e 0x1b0c36683db032a 0x113c36a835b0d2e))))) (q (q (q (q (w 0xa4413586d10526 0x65607180370d96 0xe7a12cc43d0a65 0x1e0c234846504ea) (w 0x108412c86d305c6 0xeec25c86c30d9a 0xf3c16e899684b3 0x5fc1ea425b88da)) (q (w 0x1b4c3c1825708fa 0xdd41bb825904b6 0x12140f1869e84bf 0x134436084c9092a) (w 0x175412f86cf074a 0x180c2ff85c30aee 0x113c1d986d50f42 0xa4413586d10526))) (q (q (w 0x65407180370d96 0x1afc102823284bf 0xdec32b825f096a 0xdc36582910daa) (w 0x96c369420581c6 0x9541538259136a 0x162418186c7055a 0x180c48285c30aee)) (q (w 0xecc36a835b0f42 0x9ac3688293089e 0x129c10286cb0522 0xdc07181950992) (w 0x96607186d508f2 0x121410984d10d81 0xd8c20784c9092a 0x25542c485d50b6a)))) (q (q (q (w 0x12cc1d286030bfe 0x65410282590d9e 0x113c36a80e3006e 0xa4413586d10526) (w 0x184417c8472806f 0x12ec1ab86350272 0x17e436986c707de 0xde401b834301c6)) (q (w 0x30c4e041958522 0x81618082570682 0xdc12cc4c701c5 0x21ec102835e84bf) (w 0x214c3ff82c3058e 0x13d41bc83a10b1e 0x81625a86bf0d8e 0xb7417184730da5))) (q (q (w 0xd0c10286d484d7 0xc0e23d84e6840b 0x36407285e30cf1 0x12d435f830306c2) (w 0x163c3ff86d50d8e 0xde41d085911066 0x1b0401b83430522 0x81414986d109b6)) (q (w 0xdc0ca825f04d6 0x30c0cb41958522 0x145c1a0840f0a6a 0xd418083050902) (w 0xd8c1af82570026 0x214c3ff85b30586 0xe2c1d084270b1e 0x13d434b86c30c0a)))))) (q (q (q (q (q (w 0xb8c25a86bf0d8e 0x1334368847d0027 0xf6c1f783f50da6 0x65436c83430522) (w 0xdc07186d50d96 0x65e0ca879e806b 0x1ffc16182751371 0xe84009858f10a6)) (q (w 0x4e27a86970d86 0xdec32b81670465 0x214c21d825a82cf 0xe84009858f0da6) (w 0x13d41dd834302ce 0x1b1c25d84b50d7e 0xb8c42486d28027 0x1b441d9801305ba))) (q (q (w 0x1b641488035032e 0x1b1c25d86cb032a 0x4e07180370daa 0x276a01ac80106c5) (w 0xa4400981678526 0x4e36581950db2 0xfd4369847d0bf1 0xdc1a1829107de)) (q (w 0x81607181950db2 0xb0c36982dd08e5 0x15dc1e782570f06 0x1b441d9844f0c06) (w 0xa440b38205032e 0x1b2c00981950db2 0x59e21b84708027 0x1b4c36382dd0976)))) (q (q (q (w 0x38c1bc85f90742 0x163c36580370686 0x12cc14884530f42 0x1e7c36a80130d9e) (w 0x65e16e8474832b 0x1b2c1bc81a90742 0xdc1a187a10b1e 0xe94204842104be)) (q (w 0x1b5425989550b6a 0xa4c00986cf08a6 0x4e14881950da2 0xd5c31a855f0d95) (w 0x4c36c80370d8e 0xde269801381c6 0x1a5c361826b0005 0xe27a801308ee))) (q (q (w 0x12dc35f820301c5 0xd0c1bc8003032b 0x1b6412c86d10526 0x4a0d4c0370d96) (w 0x6a60d482058996 0x108c23289b70b85 0x8ce1bc829305c6 0x1b4c1f781950d9d)) (q (w 0x1b4427a80e30466 0xa4c001419587b6 0xe36c83790da2 0x11dc1a583470499) (w 0xc34c83790026 0x654264849509ea 0xe07186d10db2 0x38c00184b70d3d))))) (q (q (q (q (w 0x1b2c0d482050d8e 0xe12001c291006e 0x1624097887b01b2 0x1b4422782930c06) (w 0x38c1ab863509a6 0x1b1c00186cb0026 0x1efa0cac0131322 0x65436c41a985c6)) (q (w 0x23fa0cac0130996 0x17b41d084e305ba 0x271a102c3790b1e 0x8143d08233889e) (w 0x1b4c1f785fb092a 0xc00980e30bf2 0x9363658379032a 0x1b4c2e181a9138d))) (q (q (w 0xf6c20883ef0f42 0x1b2c001801301c6 0xb8413982c284b3 0x21ec18f808f07da) (w 0x1b4414989050852 0x132424a84e309a6 0x180c2f685770b12 0x11dc36186cd0f42)) (q (w 0x65400180e30026 0x96412686cb06f2 0x25ca119c0130466 0x93636889050602) (w 0x1b4c0d480370da1 0x114c3d085c30d96 0x1b6400182330d9e 0x134c12641a987b6)))) (q (q (q (w 0x4c16081a907ee 0x1b2c1bc819501c6 0xc36c82330d8e 0x12544e784e28353) (w 0x4c0ca81a90992 0x17b4365837901c6 0x8cc36784530f42 0xfb2126c0030db2)) (q (w 0xe84161831f04e6 0x10a443d808f032e 0xdc3688293120a 0x138c210824d0da6) (w 0x16240d484c9092a 0x180c2c785ed0aee 0x8cc36784530f42 0x4c23b86c30d9a))) (q (q (w 0xde40ca800301c6 0x4c4c886cb0db2 0x1e22001c0130996 0x4e14d881102ce) (w 0x19e201bc06f0241 0x23e0978135077e 0x48a071c265079d 0x18444a9806f057a)) (q (w 0x4bc09c8679070a 0xda0cac63502cf 0x19e432b861101e2 0x65e09781350272) (w 0x1b140d4c1670d31 0x1edc19f42338006 0x19416d424d84ce 0x8ce11986ca84b3))))))))) (q (q (q (q (q (q (q (q (w 0xfd419f82c507b1 0x21b212dc26501c6 0x1b1a12fc06b00ca 0x79428c42338466) (w 0x15b424486bf0066 0x97418080b7057a 0x9cc00b8339067e 0x1b0c1e083c304ae)) (q (w 0xb6205bc6c70d2e 0x994408824d0b7e 0x9ae3ce819483cb 0xc36288110536) (w 0xa4636586c704e7 0x9940f28097067d 0xa4436381e5930e 0x138a148c0030d8a))) (q (q (w 0x12b424b84bf08b6 0x20cc3cc879f058b 0x163c2c885930f42 0x1b5c25683430742) (w 0xc0e16e86d30daa 0xc3c12f841905b5 0xab413885f105fe 0xc0c363898704ca)) (q (w 0x1b2c00186c50522 0x26fc36a425f8466 0x8cc36b825f0f12 0x1e644c2820484bf) (w 0x9aa102c5ff0f42 0xb744e442918026 0x1b6424b82050522 0xc36284ad099a)))) (q (q (q (w 0x9aa102c3430daa 0x81436b429185de 0x9441308270840b 0x19e44138818855b) (w 0xb5c0b385810c6a 0x11c412a84150872 0x26fc00186c50026 0x26ea009c6d50dae)) (q (w 0x18d433c8827134a 0x184412a81670262 0x1b1400982f705de 0x81415682050006) (w 0x1b1c36480030d8a 0x4e11986cb04be 0x1e8441987990589 0xe842c785910b26))) (q (q (w 0x4e26c8012840b 0xc362827303c9 0x816256820484bf 0xd3419f827d0c69) (w 0x1e6426242738686 0xc041af8585055b 0xa940b8825312f6 0xd0c14380430042)) (q (w 0x79440882d9129a 0x1b4411986d7095a 0xf640c183db0daa 0x4c1d980e304ca) (w 0xb1636480030d8a 0x1b2c1d082ad0b25 0xf6c36a86d7095a 0x38c162823305ba))))) (q (q (q (q (w 0xc36280130766 0x18d4002817a855b 0xd0c1a68273067e 0xc2c05e894a82f7) (w 0x8412a886d02e2 0xb6414382990542 0x60c13281e51022 0x12fc24b82de84e7)) (q (w 0xb741d085930f32 0x60c0bd82ad04e6 0x99407183d907b6 0x8cc36b84ad0d96) (w 0x1b1400983b30daa 0x17c20bdc6c70006 0x15ac12e42738506 0x12641e1852d002e))) (q (q (w 0x25d41ee82eb05d2 0x1b0c36686d30b56 0x17fc2d486cf0006 0xaf44e54017895a) (w 0xb64146804306be 0x251c3c3425d85a6 0x1b5c12e82ad84ae 0x5c15ec6cf089a)) (q (w 0xe9400186c50742 0x180c2c487a10b1e 0x1b3c22685ff0b52 0x2da162c6d7095a) (w 0xe9400186d307ba 0x11342ff85d50b52 0xd0c36a84ad0d9e 0xb1415e834d0c6a)))) (q (q (q (w 0xe9400186c50d92 0x17fc2d486030b12 0x1b5c25686cf089a 0x1e7428942bd8daa) (w 0x18d416982990542 0xe8400b82ad011e 0x163c1d280030d8a 0x11342ff85a90f42)) (q (w 0x5e36b84ad0d9e 0xc0424184bd016d 0xd0c1a680910c6a 0xc15e835b002e) (w 0x17fc2ea85a9074a 0x1b5c25686cf089a 0x26ec4bb40178daa 0x120c17b83010c22))) (q (q (w 0x2dc1ee84bd0da6 0xe841a1834d0c6a 0xc362801705ba 0x16a43d0858f074a) (w 0x1b3c22685ff0baa 0x1b1c36a86d7095a 0x1b2c009817b0da2 0x8bc4c640138466)) (q (w 0xf8c0ac83c2802f 0x138c45184be811f 0x125c102845d08be 0x6a43634091895a) (w 0x2de36b80030d8a 0x1b2a0acc167040d 0x20cc27440b7816e 0x17c20bdc4230b22)))))) (q (q (q (q (q (w 0x9741aa8587116a 0xb7431a81e5129a 0x9940bd83a102ce 0x12e436980030d8a) (w 0x1b3c257898e82f7 0x1b2436886c702f6 0x97a0bdc4d509a6 0x9941d6879b04e6)) (q (w 0x1b620d4c0030d8a 0x1b2c00980b702f6 0x5ec265801282f7 0x180c2c4836282f7) (w 0x123c12d8194840b 0x1b141a186c7130e 0x1b1a0cac6d70006 0x1b1425b86bf02b2))) (q (q (w 0x1b5c269898f0006 0x5660ca86cf0db2 0xcf20cac2a305ad 0x5ea103c315017a) (w 0x132c365801302b2 0x9940d541598026 0x12bc25886cf0d7e 0x170c25e84648357)) (q (w 0x108c08987a109c6 0x1b4c0d486d10b92 0xb744c383010356 0x19e43bf86c903ca) (w 0x1b14132833f0166 0xd3431a83430006 0x44e40984b90d8e 0x25920d4c4d30025)))) (q (q (q (w 0x6a436884230f42 0xd3431a81ab0db2 0xc36283430d8e 0x44c36783dd0f12) (w 0x1b4c365801302f6 0xa6c3ca411382b2 0x4c265811282b3 0x1e8422686d08227)) (q (w 0xbbc464417b89a6 0x6ae17989128353 0xf62119c3150679 0xc54247886d0042) (w 0x1eec3ee827d1296 0x13a212dc25304ca 0x12bc210817b0bda 0xd6412d86cf08e2))) (q (q (w 0x1b14089824f04a6 0x4c05b84b90006 0x204435b82d882f7 0x5ec135425b84ca) (w 0x1b6400186c50d96 0x1b1408986cb0522 0x6a20bdc6c70006 0x7964c381e5061a)) (q (w 0xe144dd809b1349 0x13a421089830cf2 0x11020b3c1670c6a 0x12e40b3425d8562) (w 0x12bc22689551066 0x134c36881e50d9e 0x59e36c80030d8a 0xb6a0f2c25d08e1))))) (q (q (q (q (w 0xfcc237425d851a 0x5ec0b386c684bf 0x2dc08980130d96 0xf02009c0130996) (w 0xb6412b80b7928e 0x59e19283188227 0x99419f8097130d 0x26c04a894a82f7)) (q (w 0xf3c14385f084d7 0x9f62ee84be84e7 0xe0432b822d1379 0xde436481970c6a) (w 0xc36286cb0026 0x195c11880038db2 0x1b2c364801306f6 0x476075811c8027))) (q (q (w 0xe00184cf0025 0x5a009c8030431 0x1b5c275846f07f2 0x1b6428686d30a16) (w 0xe00186cb0a0e 0x7da00bc5230431 0x135448f41978a9a 0xa6e0da846e8523)) (q (w 0xab635682251331 0x63c36042bd8006 0x146c0a884d70816 0x128441d85690ac2) (w 0xf9c1f282e90946 0x1e6423384690986 0x16542c985b30a3e 0x1a5c36186cd0b1e)))) (q (q (q (w 0x108c27e84f909e6 0x48a162c6d50fc2 0x19e431a806f01a6 0x4ac09a86c50c22) (w 0x1afa069c2e305da 0x1b044c6823703fe 0x147216fc227045a 0xba627c84f3092e)) (q (w 0x17d43fc80d30741 0x134c368842309d2 0x195c1c082e90daa 0xd0c00184f305be) (w 0x13a423184c481a7 0xaf406986d685d7 0x34e36586d90da6 0xaf625184a10859))) (q (q (w 0x8fc09789950d7d 0x284194837085e7 0x7c43688890086 0x1afc08f88b90162) (w 0x151c11b851101e2 0x1b2432b82270d82 0x2861b983790702 0x1b4217fc0e106c1)) (q (w 0x125c36a84d3058a 0x13cc2c987990986 0xbaa162c00309f2 0x164c16288330f32) (w 0xc27c84f30b22 0xbae0d98086858b 0x1b14104806f131a 0xb8c33c86110c6a))))))) (q (q (q (q (q (q (w 0xbcc09b813505ba 0xab436b82c50742 0xc27982df0cae 0x28636980030142) (w 0xcec06b83290145 0x3f443680230032 0x1fa4421812301de 0x8fc36086790166)) (q (w 0x18d410086bf046e 0xab436b86c7069a 0x1b2c36c80030142 0x25c0a0401981a6) (w 0x115c36f40a1804a 0xfc075882a8147 0xab642b83a081a7 0x18da162c01f023d))) (q (q (w 0x1bbc370834d0166 0xbce222890c85bf 0x20aa181c4b30f41 0x120a182c00f001a) (w 0xc544a5431f892e 0x94c26a86ba8677 0xc160048304868f 0x1a40e6434b8412)) (q (w 0x39401a83a086ab 0xdd626a83b2806b 0x13921bbc07705b5 0x5941e843858806) (w 0xe7e15782a48717 0xefe07e80f91055 0xc121eac0710399 0xa2c4a443e5845a)))) (q (q (q (w 0x5d20c4c08b0312 0x8c19f428b8306 0x5940e443e78246 0xfd6112830487db) (w 0x13e08581b3009d 0x23a21fbc0e10865 0xdb44b64403839e 0x99416d803f0d56)) (q (w 0x1f5c1cb887104d6 0x105609b86528823 0x2362214c91d11b1 0x574214442d83fa) (w 0x20c444881c30912 0x13ec27f85cf0b86 0x221c439443789ee 0xd0c25d86930be2))) (q (q (w 0xe5c14682cd0672 0x21c412a830b0d1e 0x1a4447584cf0d2a 0x1f5c26c84d50766) (w 0x10442e388728877 0x12ec1b886931166 0x13ec27883430ace 0x10f616e87d710e2)) (q (w 0xe04292820311b1 0x25435580f70ca6 0xfec24a832f06e2 0x21dc2d283dd0d26) (w 0xcf44c3825710e6 0x10ec4b6843d0672 0x19f447586910846 0x137426c84d50d2a))))) (q (q (q (q (w 0x954347830b099e 0xb7417882f505ee 0xe5c43884f709e2 0x1aaa21dc6870fae) (w 0x19421ec371012a 0x1f5c1fd82d7065e 0xcf44b383971022 0xe642d2444190e2)) (q (w 0x13c41d288b30f52 0xe6634983dd09ee 0xe6422dc4d50d21 0x23aa22ec4e10846) (w 0x1a1c3eb845d09b2 0x10ec1cb881110e6 0x110412b868f10e2 0x1a5421d88710672))) (q (q (w 0x110612a87d7099e 0x1364475865508b9 0x21cc34384410976 0x21c421d83971022) (w 0x1f5c26786950d1e 0x21dc21188f08883 0x135447580d90cfa 0x1f5c26c837109ba)) (q (w 0x21c41cb881110e6 0x242c44d840a88bb 0x23ac43b84230326 0x137426c84d50cfa) (w 0x117e3eb84fb09e2 0x118e21988cd1215 0x23a422e837308bd 0x133c34a84410f2e)))) (q (q (q (w 0x1a3c40888730fae 0x244c43883970876 0x110621d839710e2 0x10ec1cb806505ad) (w 0x99c03582d488bb 0x16d448d840a88bf 0xf6c0c983c10b4e 0x11cc33e88eb10ee)) (q (w 0x13ec26a84dd09b2 0x95c408887309ee 0x1f5c438839705a6 0x10843d7824a88cf) (w 0x21dc21988f10aaa 0x13ec26c84d511d6 0x23a2125c7d709ee 0x110416b807108ce))) (q (q (w 0x10ec1cb87d70626 0x1174355443390e2 0xe5c438845f0866 0x1ac16c44338876) (w 0x64c201444184ce 0x2f4207828b0316 0xd3c2d3833d0b6a 0x79423981130cfa)) (q (w 0x135443b84cf09ba 0x994130887304aa 0xa3427b84fb05b2 0xc4c14f88eb0532) (w 0xa8421d84410d56 0x21c43eb83970866 0x22940a983d88227 0xecc26e867d03ca)))))) (q (q (q (q (q (w 0xa6412a83470d22 0x14c14f88eb1102 0xce425d807111d2 0xd0405e88d90532) (w 0x1aac189811305a2 0xa84438843b0882 0x133c1cb87d70866 0x31435541138fae)) (q (w 0x1f5a05ec871017a 0x73447440c5899e 0xf1c46c815302ba 0x16dc19e85a9017a) (w 0x21dc1cc8945069e 0x95418984d50d22 0x98416888730d56 0x13ec12b826504ce))) (q (q (w 0xa34343887109ee 0xe5c3eb82a10532 0x1a3c06286950846 0x10cc14f88eb0226) (w 0x1a4c443845a868f 0xc4c19c83430976 0xe6422086aa8733 0xa64146843b10e2)) (q (w 0x23ac1cb87d70542 0x44c3478433053e 0xe661a380c50d2a 0x5ec25d837504e5) (w 0xe5c43884410d56 0xe6443944038fae 0xa8408983470806 0x10ec219829f0532)))) (q (q (q (w 0x235a089c7d7072e 0xce43ce83478272 0x1a1c089860b10e2 0x21c44b6843c8733) (w 0xdc2201c7d7072e 0xb4c16d8567007e 0x159c20144338542 0xa6416984330807)) (q (w 0x21c419c83410732 0x23821ccc7d7072e 0x1a1c3eb837101e6 0xe5c13386ab0226) (w 0x105221dc8710732 0x1f5c21d843d8612 0x984089860b0d0e 0x10ee1cb88710732))) (q (q (w 0x10f222dc5630991 0x21c41cb839904c2 0x44c30586870fae 0xdc407b8414887b) (w 0x1a1c3eb843b087a 0xd1a20ac1130c16 0x98414c8255104e 0x1f5c20a82a10d56)) (q (w 0xe5c438839904ce 0xd1e34381130c16 0x11921ccc4a907f5 0x22cc1ee8483113a) (w 0x13dc27d84f10d26 0x7640f1842c87f7 0x22441e1848902a6 0x13c423285c30f1a))))) (q (q (q (q (w 0x203a20ac4f709f6 0x120c0c7849f093a 0x13ec2d988910816 0x1f4355442d89ee) (w 0x75c474843b80ee 0xf7c21685c305e6 0xccc3dd841507c2 0x95415383990662)) (q (w 0x19fc33a839709e2 0xc2c18983bb0d12 0x108c1fd84dd0cfa 0x182c17688eb0d2a) (w 0x21dc34786870226 0x21c43eb83110d22 0xb4a153c3470602 0xa9c1308353052a))) (q (q (w 0x1a3c176842307f6 0x44c3058687072e 0x1a4418088eb0d2a 0xda4438831110ee) (w 0x2da14ac3470fae 0x13dc27d85b70b52 0x2dc210840a816f 0xe447482bf0326)) (q (w 0x25a412b86ab00ee 0x95417782d305ae 0xda433e82950356 0xe5c27d84dd06ce) (w 0x21dc185831311d6 0x21c43eb83470622 0xa5626c87d6816f 0x2de3eb84d9016d)))) (q (q (q (w 0xa5c0f7852b0add 0x12240ab8425084e 0x6fc205840f0906 0x170c41885b31122) (w 0x13dc27d84ff0b9e 0x120c44f81f682af 0x2da0f7c4c9092a 0x9ca05bc7d7099e)) (q (w 0xecc25d825504c6 0x1a2c132829f0532 0xc2c1888397016e 0xcfa14bc7d710e2) (w 0x179a153c3390142 0x2f425f88d9032e 0x252c34988b3014a 0xa9c1a182970976))) (q (q (w 0xf3c1ec83db02a6 0x13fc27886910766 0x2dc345826509ee 0xa6414f80c510e2) (w 0x13541cb87d70542 0xc4c1b840c58fae 0xa9c01085670d56 0x99416d88110fae)) (q (w 0x314208839710e2 0xeca14bc0b70d16 0xa5c14fc3d909b2 0x1a2c26a839704ca) (w 0xa5e43887d7016e 0x9943eb84d5053d 0xe5c05b868b10e2 0x1f7446a868e868f)))))))) (q (q (q (q (q (q (q (w 0xa0c29c82550b86 0x64c1e781c507b6 0x136433e88eb0766 0x182c27d84ff09ba) (w 0x135402988110226 0x1dc47487d70d0e 0x99406282db052e 0xe5c05b868b10e2)) (q (w 0x261a062c34702a6 0xa5c062830b0866 0x21c405b868b04ca 0x22f205bc7d7072e) (w 0xf3c1ec83db02a6 0x13c41a7875b06ea 0x29426c84f709fe 0x10cc05e88d90686))) (q (q (w 0x2dc1c88265130e 0xe5c438894b0fae 0x44e26a87d6818b 0x95414c84031021) (w 0x44c1d983cf050e 0x261c26c8433018a 0xe5c43882651296 0x100c16940c58fae)) (q (w 0x21c419c84330682 0x1bea143c3970fae 0x7d414bc1e309ba 0x236405284f709fe) (w 0xe5c1a08433017a 0xce405b83910fae 0x133c3ae434790e2 0x150c2ee84c3092e)))) (q (q (q (w 0xe443eb84f709e2 0x1d6c1a38343016e 0xce414382990976 0x1f5c05b83910eb2) (w 0x1f5c26a8871072e 0xd1e07988de850f 0xdc20f2c2cd03c9 0x1ea43ab81e5068e)) (q (w 0x12ec195875b092e 0x98412b833d0686 0x44c43b82530eb2 0x209c46b80c510e6) (w 0xe5c14382670d56 0x1f5c267875d10e2 0x22c20f2c0b70722 0x1ebc4ab42cd892e))) (q (q (w 0x7d424a85490992 0x13dc27d84ff1162 0x23640f182cd0eb6 0x7940528335017a) (w 0x133c26e875d0df6 0x21c414382570fae 0x21dc05b83910eb2 0x2f606288730226)) (q (w 0x23a20f2c37309cd 0x62c0c982cd8396 0xdc41c18664868f 0x8621a9c0d901b6) (w 0xdd62d6852309fe 0x64c4748077068d 0x13ec1ed83c106ea 0xd1e1cb887309ee))))) (q (q (q (q (w 0x22a421188f10599 0x11407b894f0cca 0x116c166c371007e 0x314439811310ee) (w 0x133c1a9834f0eba 0xe4443883970542 0x23ac05e87d7016e 0x23ac12b8353068e)) (q (w 0x314439811310ee 0xe5c14380bd0542 0xd1e05b83910fae 0x63c0ef83e311c5) (w 0x86410b83c10222 0x17b4291878d1122 0x13fc27881e50bee 0x1f5c1ad84f709f6))) (q (q (w 0x2dc1c886a90ea2 0x1d6c1668497063a 0x137437d8353068e 0x2f415084cf0eba) (w 0x21cc3eb88eb10ee 0xe5c1438257018a 0x2dc1c881130eb2 0x4a205ec7d709b2)) (q (w 0x95414c81118f2e 0x21c41438261017a 0x2dc1c883970fae 0x3dc07986aa831f) (w 0xa64133830906e2 0xa1c13080bd04aa 0x3de3eb839710e2 0x108c478818f11d1)))) (q (q (q (w 0x136443b88eb0eae 0x36c06288730226 0x137437d80f70cca 0xe443eb84cf0eba) (w 0x4444744113816e 0x36c08982ef0496 0x137437d80f70cca 0x98405e82550532)) (q (w 0xe5c438828704ae 0x21cc05b83910fae 0x15040e140bd818a 0x1e0427d84ff09e2) (w 0x1dc47440c5836e 0xb4c17882dd018a 0x8425d86ab0532 0xf6413983db02a6))) (q (q (w 0xe5c3dd8053079e 0xc2c18980b70722 0x2f443883310fae 0x10ec3dd40c588b2) (w 0x1f5c1858313072e 0x3de05e88710662 0x1bec179819302ad 0x133c26e82dd0eba)) (q (w 0xa8403282d30f02 0xe5c16084f10066 0xc04354875106b6 0x3dc47483310eb2) (w 0x314439887711d6 0xc4405b83910766 0xa5443887d7017a 0x1d7421b82f28067)))))) (q (q (q (q (q (w 0x1d6418084f1099e 0x21dc47588e90666 0xc441d980c510e6 0xa5443887d7017a) (w 0x2dc1c880f70f02 0x1e7409688d6818b 0x31416e82d30532 0x1aac010806b0c3e)) (q (w 0xcc418983970066 0x1f5c05e80b70722 0xe5c3dd805310e2 0x21c419887d70616) (w 0x11044724033817a 0xc4c15086ab0f72 0xe5c14c879d11ae 0x2f405b83910616))) (q (q (w 0x1f8a062c8710fae 0x1d5c06282d30356 0xe441cb83310066 0x21c405e830b016e) (w 0x64c3e340338fae 0x1d7437d80c585e6 0x23a43c088eb09ba 0x1aac03b8295099e)) (q (w 0xcfc16d8053003e 0xc4c27d84ff09e2 0xcc43887d7017a 0xbbc3ab82f105ba) (w 0x3de05b8391072e 0x1bec3c784230829 0x133c26e83990eba 0xc443ac830b0602)))) (q (q (q (w 0x1d5c43887d7017a 0x21dc43980b70722 0xcdc439829511d6 0xb7417780f704ca) (w 0x9540198311072e 0x1f5c43880bd0616 0x12240a9842881ef 0x20c42ea81c51196)) (q (w 0x64c20585bb0b6e 0x21dc26e84210df6 0xa5447482bf11d6 0x21cc02980770072) (w 0x204416b86ab066e 0x95407b824d05a6 0xe5c27b84fb09fe 0x1d6418583130602))) (q (q (w 0x21c43eb80bd0622 0x3de01980b70722 0x1e3c21181931119 0xa44071875d0df6) (w 0x23ac1d984cf09ba 0x1aac03b829511d2 0x14c00f828305ea 0xcfc16d82d30eae)) (q (w 0xe5c07b82610356 0xc4418980b70722 0x1f5c43880bd0616 0xbd447240e38066) (w 0xc4c35587cb11ae 0xc2c14c825504c2 0x21c405b8391017a 0xe5c3eb80e30542))))) (q (q (q (q (w 0x38c15086ab049a 0x2f418983970066 0x2f41b388710fae 0x214439040338fae) (w 0x1e403f83b511f2 0x2de01981b700e6 0x23e205ec0bb122d 0x237405e80ff0ab2)) (q (w 0x48401980b70e42 0xca071c033016e 0xcfa07bc0b70242 0x304404411182ce) (w 0x225c07e87d10227 0xcc09181210202 0x248c40441578df6 0x7320b3c0b70066))) (q (q (w 0x2ec399418f804a 0xcc0c7816703bf 0x2dc0198123016e 0x7961cf82d882cf) (w 0x24a4125c7e505b1 0xca133c2671232 0x72a141c0b70246 0xa460908287808a)) (q (w 0xa0c0c780bb1012 0xcc05b81670fa2 0x30407f88f8816f 0xcc05e81230242) (w 0x9ba05ec8dd0e42 0x3ec47c416784f6 0x9be390803301fe 0xa560a18141039d)))) (q (q (q (w 0x3ec14a818f0245 0x38c03f80f701fe 0x30413340f78066 0xa44353418f80fe) (w 0x1cc40c782830176 0xe34071807f01ee 0x249a05bc033016e 0x2ec35340e380ea)) (q (w 0x9ac3ef40f78182 0x38c07b8123023e 0x1f4439082650066 0xf640c1817084cf) (w 0x1ec4144171879e 0x30c091811f0fbe 0x1c8405b80330507 0x198a148c2670fa2))) (q (q (w 0x187408f80eb026e 0x1d43ef806f01ee 0x1d0c3e887210066 0xa8621c82348533) (w 0x107c0eb84cd0e92 0xf1c04183a30c3a 0x1d1c0718257003a 0x13ec46581c30326)) (q (w 0x11c022803b01da 0x1ebc40d86f90242 0x48c05281f70a92 0xb360ae84ff09ee) (w 0x6e627f81b90431 0x107c26682a10885 0x6fc0c987470543 0x1be427d84ff0372))))))) (q (q (w 0x38c12b83c70746 0x1ebc2a882cd129e 0x7dc2a485451036 0x57427b84fb09fe) (w 0x36409180a50d92 0x484023804501da 0x30405980f7108e 0x1b8c14c81230242)) (w 0xcc13389010522 0x3de3e88721016e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95663820357678),(4,11544100999),(6,11544101003),(7,11544101011),(8,657604719695413264),(9,1562783159517790234),(11,1950092727471652890),(12,1135039059170410542),(14,13355909257),(23,109960827576454),(25,1294431),(26,21269615559050744215698446167692501023),(27,113810125045905),(39,66498447057536491931697290),(71,886401642488302673346198691881),(72,174245343505410955010899697949711190917182),(73,544757393989323757898312097932),(80,116009685147786),(81,927841586245976111),(91,1433695),(94,13825589343),(98,174245343343139296966760895555639070547982),(105,55011991564231430332530742),(113,113812742332555),(123,14630510682),(136,73148055835491134084399250),(137,7932816107058786025568),(142,716158662482223246),(148,79171279904797),(159,194621209395299),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,14905419600110310195234),(165,92918531571846),(166,95117554827398),(168,194621209362531),(171,78071768801338),(172,1058459725644046478),(175,127008761258150),(179,1035947225132884102),(184,8523413684433464967302),(185,1035923583082487942),(186,1035927981128999046),(187,1035927981531652230),(189,1040450275608486035),(192,109962371203209),(196,1049453072588349580),(199,968387731083485319),(202,1058460275534053515),(203,15975411826677053177878),(204,96218878427275),(208,1058448728514674830),(210,1053944578930204810),(212,132505379938511),(213,1085485721589465289),(220,94904181986861714233311247),(239,87421309050976),(242,70730204160228680669446282),(244,102266796662930),(245,133053390700723),(246,8929061901822569136274),(247,338959789446425135168100725812565580759062),(258,2596440616365613605679482521763866),(259,1094493471136735379),(269,2596440616365613470553899903827994),(277,6899865963235090587694),(281,1094493471136465043),(293,64987548262642160155934862),(294,972895730972352647),(300,932356186828841099),(301,70730683825120790760251596),(302,113812742193227),(303,132506990731433),(305,1085494518957662409),(309,1040449725315375251),(311,113260100632671),(312,8929206035155875692742),(313,9150666051479267909830),(318,124524082331790108523298904),(319,136905372786896),(320,16175014089),(321,569518312461476221178583703647),(323,96217670467723),(325,1049465169229701254),(330,788210208669253766),(331,986351546755637299),(333,16175136941),(335,1089998118115131558),(336,71032730772044166009798812),(339,972895730300936330),(340,13355938164155175641165),(342,21269879237803836422929534593696055310),(350,20771641895413477735266988153133924386),(354,87421510344839),(367,74960116147105199498666038),(372,4612231017210393067583),(373,114360820310158),(383,104575551798932480008347677),(385,124826313759667769133744190),(386,100067102228534),(387,1040449725516931207),(399,111830250545372059864416338),(413,8966158069548157419667),(418,2028384577127457100133599765872650),(421,100067102105654),(426,96218408689799),(443,932356186829086859),(447,2596440618179777179421165010698302),(450,114852675792886373787983915),(452,138553297944732),(453,1044962122311000233),(467,194620672491619),(468,136355079839911),(469,10268131382),(471,15705358563),(472,16242229475),(473,16242262243),(475,13282196226605859799080),(479,6899902026121131114550),(490,113811198886033),(498,100066833702966),(499,972895727683551367),(500,13282160193960348811304),(501,8560329705972183711912),(502,127005338452137),(506,102816552386614),(507,11585037213481465929757),(514,73148535320217265558929543),(518,109411845445267745006903343),(535,2596440617272898338265555314278462),(536,2271899778577775247328590166507564),(544,968388282986668167),(561,316950433158366403935867363354),(575,517286693199637728055689100903967705489437),(594,9187573055923462799573),(605,136903762043084),(640,15643415500136571977790),(647,14351864145614343323654),(648,120407194837134),(650,14315123789751604543522),(651,14942159955973048975366),(652,15089733908562725388294),(654,38690238458686994861752408),(655,3481969),(656,3514655),(657,3547451),(659,932341340804694166),(660,3547423),(663,15938563405315924803646),(664,96217939001483),(669,2548015),(670,11179303434298860486718),(671,2744623),(673,3383607),(675,102266259619903),(678,3547447),(679,3383611),(680,3416379),(684,118208171458695),(685,80273610948675),(686,316948317427443050604455673878),(688,3187043),(690,3219811),(691,14832836817),(698,3481935),(699,3514703),(705,3416411),(708,3514715),(710,80273610948709),(716,316948317427443050604724109338),(718,711649014735487006),(719,1035908187906162790),(724,3449191),(728,13318999627365622546498),(730,3416427),(732,2974043),(736,1089951383434608754),(740,131957100232815),(741,2231330005192241800838497230774314),(744,15200693644017347133528),(745,3416435),(746,3449203),(749,1080944184179867760),(756,702641815480746012),(757,1116972981198831736),(764,2596440617272418659862646610321470),(765,1121530463808970968),(766,783709904556113949),(767,15495841547546895564862),(768,1053922586415644778),(769,15790989452726248390718),(770,34155733486843123370377230),(775,91819892457607),(793,684627416971264024),(827,2842959),(845,819735406127603766),(846,102264850055226),(848,927821796849270862),(850,14362706088),(851,981864992377716826),(855,11584965139944509423645),(856,98417834786962),(857,10670530575),(862,138550009200764),(912,14631419999),(960,783705507583754289),(964,131956831797359),(965,747749031476021552104815714321),(967,1117019159009239136),(968,1117019161626460249),(969,1117024659184681049),(972,3449209),(974,119311441690777),(976,15237587130514961842238),(977,3088695),(978,2596457949944716297580981149990974),(979,316949224417054772338388303934),(981,118208171548814),(982,8855148803293056737310),(983,3481959),(984,13909421557207874125886),(985,316949224343254281396377288766),(989,977397681265098894),(990,11621980225281599094822),(992,116562259992721),(993,954876934080757899),(994,747749032988717620942231429162),(996,113810125037703),(998,136354878636151),(999,131956831281259),(1000,14631485535),(1001,136353804632183),(1002,136354878374007),(1004,747749033136291575730931097614),(1007,119856566493279),(1011,118208171557017),(1013,87421510426678),(1014,113811198828698),(1015,117657543196806),(1016,6715330993791345016878),(1017,76168193357941247314985006),(1018,55011991514685236757053486),(1019,86871955701790),(1020,3514721),(1021,3449143),(1022,837756396337815582),(1023,3383643),(1025,2842939),(1026,3121499),(1027,1134987379708313724),(1028,80273610948704),(1029,837749804301860922),(1030,6862904954082770862138),(1031,2028448957264014187371642338213922),(1032,1040449725382910154),(1034,127005875364010),(1035,119861129502799),(1036,932332543839166510),(1037,3481903),(1038,5866722219609308266574),(1039,963850594203779167),(1040,316950432973840415854866948125),(1041,66196584762697038640717919),(1042,716150962276384814),(1043,118211795427475),(1045,819735405792378934),(1046,1058459725174399115),(1047,2596440616365613470547852388515854),(1048,3547439),(1049,3416445),(1050,113810125045899),(1051,13872496542762679066649),(1052,113811198918815),(1054,11275305056),(1055,1080977170870689822),(1056,87421510426771),(1058,824241204979908742),(1059,842260551895662682),(1061,136351656632416),(1062,35665599340639318578642966),(1063,5866749241203313983512),(1064,120410952949907),(1065,3383631),(1066,8117274542246028501131),(1068,1121524414682103910),(1069,16644055165),(1070,16644964481),(1071,1085494517078286505),(1073,119861130018911),(1074,1080992564033478686),(1075,1035941174596984862),(1076,1053955573106466846),(1077,886401642488316187993707167782),(1078,783706608773414958),(1079,126458200178799),(1082,8633787858466026315806),(1084,981870487116439579),(1085,12765709902292852490266),(1086,1117025214578606248),(1087,131957099716711),(1089,128654538301536),(1090,1135026963334561885),(1092,990879339733221515),(1093,136351657074840),(1095,3039547),(1097,1135039612953886892),(1098,1135039612953395369),(1099,716157562768842810),(1100,118208171557011),(1101,3121515),(1104,129756734292049),(1105,3121529),(1107,93998041037982652673867790),(1110,16616688732438838669006218255830958086),(1111,13873000952519625457780),(1115,747749033136291575730863915022),(1116,100615985512595),(1117,8080390061846948790368),(1119,9150422825756194070571),(1120,133054732320863),(1121,113261912252470),(1122,83569326415901),(1123,711654509541310489),(1125,91277699838055891182370830),(1126,3121467),(1127,113810125013127),(1128,1058466322848465038),(1129,1085497266394464400),(1133,111829992263922432835280951),(1134,14362984543),(1135,85768349671449),(1136,711654512695975966),(1139,86871083057177),(1142,1400653572932517930),(1143,3481963),(1145,11745468558),(1146,11585073226335566356506),(1147,2974007),(1149,1950092727471718442),(1150,117657408643097),(1151,132506722107501),(1152,126458467762271),(1153,10671538203),(1155,9298086821201158496334),(1157,14020102025498623565916),(1159,126455515504774),(1160,1040449725315760270),(1162,118211594494102),(1168,824250001945444499),(1169,120407194714251),(1170,111611101692043),(1172,932356186829086879),(1173,87421510361227),(1174,119861130412127),(1175,87421577486478),(1176,981902376980406299),(1177,136905573990569),(1178,133056142303399),(1179,316950433453550347810192949310),(1180,2596440616365613605679483058634778),(1181,14020102025499160502364),(1182,309520677191744295698673778750),(1183,127007620407462),(1184,1135037413930541228),(1186,13356005721448725102666),(1189,1040449725517127830),(1191,114363102093451),(1192,113810125013137),(1194,15348267594957219151934),(1196,14056995509797550538814),(1197,2596457949944826978045973163114558),(1198,1855553423610380396),(1199,819750800296763438),(1201,118209782210702),(1205,932356186828890247),(1207,932356183674699911),(1208,130870573684138420438614038),(1209,8486475169637500305608),(1212,104575551798932479471476767),(1215,837765192430837806),(1216,1117025214578606253),(1219,1040450275608510671),(1220,87421577511051),(1222,95669055717422),(1228,136900876009518),(1231,91819019985034),(1232,87421241925767),(1235,10671472663),(1236,132506923630765),(1237,968389378673074311),(1241,856719797112265680849350508615),(1245,972895731106177177),(1256,16175169737),(1257,316950433342874386967563042878),(1258,2596457950851595152252337530830910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c4a783b10541 0x232a133c047008a 0x1d540c981bf0372 0x151440d855104ce) (w 0x36407e81f70a92 0x2024090815701da 0x13fc06080bb103a 0xb043e884f709f6)) (q (w 0x5741dd80330e42 0x2dc07b838d0d96 0xf6c239875682af 0x1ebc0e183c50f02) (w 0x13dc27d84ff1036 0x1d520dcc0b70d96 0x15240fb42678326 0xd0412b82cf0372))) (q (q (w 0x14c3ef806f0136 0x13fc0ab8123023e 0xcc3e8872109ee 0x3dc1c686cb02ba) (w 0x134c3aa4157816e 0x64c14cc7590523 0x13fc10b821903c6 0x6e42aa80b70d96)) (q (w 0x26c1a08257059e 0x1f7c03780d9112e 0x294091811f00a6 0x1f44390815d02ae) (w 0x2dc07b838d0d96 0x9ac08f41578066 0x156440441b98176 0x99407181b90fbe)))) (q (q (q (w 0xe343e887210066 0x2dc14141b981ee 0xcc0dc87d10e42 0xa0c0ab86e48507) (w 0x3dc1c681b91202 0x55e07f88ba81ef 0x13640dcc2670df5 0x1ef410b426789ba)) (q (w 0x1bec133884c8507 0x1354460829709ba 0x47c05280c31186 0x1b2c07b84f709fe) (w 0x99e01988dd016e 0x464011836d0681 0x2f4133826f84de 0x2f601980f711ba))) (q (q (w 0x4840ab802705b6 0xdbc019812301ee 0x99e01980f70242 0x3dc0ab81df023d) (w 0x99c03d80751012 0x7e205ec033017a 0x13fc0ae88cb0a76 0x4e430c415789ee)) (q (w 0x2cc350863d00c2 0x99e0f1880a83bf 0x18ca14bc1390021 0x207a150c63f0176) (w 0xcc08c80c31172 0xb5e13283d8859b 0xa8428881350bd1 0xbce3fd81f885df))))) (q (q (q (q (w 0x3ec1b7896f0fdd 0x208c090812301fe 0x3dc05e803311ba 0x5c6132817085eb) (w 0x1a6c0f181570b3e 0x14c05b80a5059a 0x64c26a85c1028e 0x202c40c84d90c02)) (q (w 0x214426e807b00ea 0x2de01980f705ea 0x47c078814d0469 0x137403a807b016e) (w 0x3dc17a8851099e 0x9bc01940b78066 0x55e05b82f501ee 0x55c08f801f03bd))) (q (q (w 0x214405e838f016e 0x2de01980f705ea 0x3fc05980c105dd 0x214405b81210246) (w 0xcc07b80bd05ea 0x2de48781ec8067 0x252a05ec1e303e5 0x3de13289110496)) (q (w 0x59a0abc26507ad 0x59e1a0833d0046 0x2de05b802103d9 0x77e010802307b1) (w 0x322125c4710e01 0x1392064c0050016 0xfbc1e8426f9146 0x125c1a6851c859b)))) (q (q (q (w 0x8dc0ed821485df 0xc2620c82a485eb 0x19ea18ec42309c9 0xb1a198c241047a) (w 0x23ec297434785c6 0x3400485c086a7 0x7240d781a486cf 0x8fc11d83aa86df)) (q (w 0x240a181c886e3 0x340048141001a 0x202a1c1c20906eb 0x7221c8c00d0012) (w 0xe0c4c643978282 0x804182800f047a 0x8dc40543838412 0x2bc03987f50733))) (q (q (w 0xe7e0db811f0242 0xed605780790245 0x1b8a1ccc3991055 0xe621ddc6f9046e) (w 0x3fe1cf83b501fe 0x21021cfc7fd0cf5 0xe7c07f83d781f6 0x25fa07fc20106e2)) (q (w 0x8e435f43d9847a 0xf8e10083d90756 0xb7417384710dd5 0xd8c33b82c687f7) (w 0x1b82201c4ff09fa 0x134c20f89350682 0x100c14682930dd2 0x72c02981b507f6)))))) (q (q (q (q (q (w 0x7241be80e1035e 0x184c055811f0136 0x196437887f50fe2 0x6dc117822d0756) (w 0x6bc1da81cb00da 0xfee11283e30402 0x92e16e82e70495 0x107c49a83410ded)) (q (w 0xa3414986ff09a6 0x26c0e4824b0806 0x185408f837d01b2 0x2ac34e865b0dea) (w 0x1b41fd8399046e 0x72c029807f00e6 0x3fc1cf83bb076a 0x6bc0da83e306e2))) (q (q (w 0x3fe1008225045a 0xe0a125c00f06e9 0x4dc2f440ff81fe 0xfc4cf43718022) (w 0x1b6a1bac1cb0392 0x18521c1c23f0476 0x3c1c843bb826e 0xcc6198895e8723)) (q (w 0xf8e30a81370cb5 0x16721cfc383073d 0xfee0078009001a 0x13e4279826f0981) (w 0x5ca137c42307ba 0x48c467840380fe 0x100e01084028823 0x72220ac3ad07a1)))) (q (q (q (w 0xbb4394441982fe 0xdec339442585ca 0x3e4404442986f2 0x59a216c6fb01fa) (w 0xc440814307860e 0x1b2c11c842c8867 0x100e4a58402886f 0x196a21dc5fd0cad)) (q (w 0x8e421ec639026a 0x3fc07584370876 0x5fc201816702d6 0x26c04c81fd12c6) (w 0x18ba0b3c0c3108a 0x59a201c671069a 0x30c08f80c31312 0x10de09c86fa82cf))) (q (q (w 0x233c0918491060d 0x59c00381fd03da 0x59c061860f0186 0x1e4039839882cf) (w 0x1bec1bd865a860f 0x34c09986588887 0x48a069c613023e 0xa1c1cc445b804a)) (q (w 0x48c09080bb0182 0x8dc0b382390d7e 0x10d621a846e88bb 0x1fd403680bb01a5) (w 0x3fc31b845d00f2 0x8dc0b382390d7e 0x1e40bf817481a7 0xb0a22ec1cb0392))))) (q (q (q (q (w 0x3ac44c445f8526 0x3fc21b863888cb 0xa1c405443781a6 0x48c09080bb0182) (w 0xf6421b861500da 0x34e0b380d30db6 0x34c090821d0395 0xf6607c8898843b)) (q (w 0x1e403680730021 0x119e0618844886f 0x17a2234c20b0011 0x87c069446d8266) (w 0x8740398079072e 0xba210ec0d307b2 0x1b54365834d0456 0x1b5c31a86d90d92))) (q (q (w 0x19c422422b81fe 0x26621cbc0c300c2 0x82c1018305047a 0xc9426b831888f3) (w 0x48c0118341067e 0x11ee26e83d90182 0x34c10e822508f1 0x1b2411e86e288f3)) (q (w 0x21b411e882a88fb 0x1b2c11e86e48903 0x198c1c0874e8907 0x241c39544918852) (w 0x18b424b86288933 0x119e2338480893b 0xba2240c4d101a5 0x1b5c36a82e986fa)))) (q (q (q (w 0x34a250c6570db2 0xba4376447b88f6 0x8f432c86ef0de2 0xb7c24142e98942) (w 0xb7c11e822a85bf 0x11e4240822705d2 0x30c26e847d09ae 0x11ec23380fd023e)) (q (w 0x87610e80d307b2 0x8ae370823d0d8d 0x20c04482b700a1 0xcc410e822a8113) (w 0x48c060863e8457 0x4dc30342b7876a 0x8ac03c82b685bf 0x88e11181ce856f))) (q (q (w 0x18c2174c0ff0c6d 0xba411f83b581fe 0x48215bc2b705d3 0x8ac14a846781fa) (w 0x11ee1ec863e88f3 0x18ca23ec21f0831 0x3fc115807308f6 0x48223dc2b705d2)) (q (w 0x119c319448181f2 0x11ec15b82e901fe 0xade174847b0902 0x1e4039846d086d) (w 0x48411382b70456 0x48c012822285d3 0x88e115807905d2 0x17a423c8133086d))))))) (q (q (q (q (q (q (w 0x89c17480fd0446 0x3a111c2b70456 0x124444242e982fe 0x89417481c888cf) (w 0x88e10f82230456 0x8fc32c8127056d 0x5b40e642b7844e 0x58e0b1835485d3)) (q (w 0x1a603480630b39 0xadc112847d07f5 0xec2111c22b0446 0x11aa236c41f09a6) (w 0x94c17e446b8896 0x194035859c85fb 0x73402081a480d7 0x6960bf814f0832))) (q (q (w 0x122223cc3ef08dd 0x4e4318447b8baa 0x1206463863088fb 0x952241c29306c5) (w 0x108c217449185f6 0x64c205442f8a0a 0x128e1bc86848943 0x216c3ae850b0ef9)) (q (w 0x8e40708204894f 0xe7c06986e0840b 0x21f2069c2370422 0x59c39f4237836a) (w 0xd3431f44a98d26 0xd3431844bd8e66 0x12f40b38687097f 0x8ec10882030952)))) (q (q (q (w 0x2e4490416781a6 0x138e25e873e8993 0x722278c09b0679 0x3fc0b340418082) (w 0x13de11683fa82cf 0xfea020c0410399 0x3c30045138416 0x11a61058469001a)) (q (w 0x20aa28dc4510fb1 0xe0a28ec0ab015e 0x8041a542b7856e 0x1ae037806a8697) (w 0x25e2058c0b10a39 0x3c3584383872a 0x1476281893a872b 0x2682292c5051215))) (q (q (w 0xc1c1cf452b815e 0x23e258808e860f 0xd1a00cc0330031 0x1c20243478892) (w 0x118e2828462880b 0x24da296c5090f65 0xe4c2e545338a06 0x14de28685f88a6b)) (q (w 0xbba15ec3b90579 0x111421742ef895a 0x31622880c4885f 0x7ba048c4fb0121) (w 0xe3c1a341ef896a 0x128622884a0868f 0x14da27dc44f0a69 0x140c1774535871e))))) (q (q (q (q (w 0x31628280c485df 0x19ca048c4ef0121 0x26aa29bc75d0256 0xf2c1454539803e) (w 0x7fc12540298052 0x4fe2d1813e8797 0x10ea29dc1ff1319 0x8b429d443b81fe)) (q (w 0x10ee11c843a8a83 0x27440b5820307f9 0x6bc0da81c908de 0x34c0ff824b01a6) (w 0x34c2a0843a87fb 0xff4365823907fa 0x87436343fd8472 0x15060d781c88877))) (q (q (w 0x157e0ff82370795 0x6d40d788151301 0x15a607588b88ac7 0xdd22b5c20301a5) (w 0x57c1ff456d808a 0x6bc1e5415f87a2 0x15be0e480d307ff 0x1a1c09a84f70ca5)) (q (w 0x15bc0b080ff0c62 0x1df207fc23b01a6 0x4822b8c76b07ba 0x15ee039857981da) (w 0x47c091803f0281 0x3fc10e87328afb 0x8bc11684288aff 0x1fe41d086a50e62)))) (q (q (q (w 0x13cc1ee84c50bca 0x1cec25484ff09f2 0x15fc0b3823b0422 0x8742be811f01f6) (w 0xff42b5816102d2 0x15bc07f80d303f6 0x15bc0b5821d0e6e 0xb7a0b3c0ff01a6)) (q (w 0x1b4175423b826a 0x1d5c172862705bf 0xbae16e8729001e 0xbb430c82df001d) (w 0x15f4175873305c6 0x104410e82dd02d2 0x15bc0fd816b02c2 0xff407f816701a6))) (q (q (w 0x3fe21d854681a7 0x34e11c80d30422 0x58630f82e70e45 0x16720b3c06d0245) (w 0x1de20b4c07d00ee 0x17aa11cc76707ba 0xb7e004800d001e 0xbae39e84970e81)) (q (w 0x19f411182250795 0x66c0e443fd81a6 0xf2c10185628823 0x201427342b7856e) (w 0xade15b83fc8797 0x7fc29d824107f5 0xadc1988547044a 0x201c24b8366856f)))))) (q (q (q (q (q (w 0x24006800f0bd6 0x3400781468663 0x5ac0af43fd8012 0x10ee00781408853) (w 0xe7a254c3dd0981 0x89c33e439f8446 0xed434388c701a6 0x13e62688694876b)) (q (w 0x182a21fc43f08e1 0x140c4ea44ff83ae 0x7d22b5c4ad0a77 0x88c31c41f583c6) (w 0x134c326456f81a6 0x304150457d8c92 0x112c224884e8543 0x3400786328aff))) (q (q (w 0x2430045818012 0x1a822c2c00f001a 0x164e007800d0012 0x165622a84510ec5) (w 0x198a07fc0ff0005 0xfbc1f5459781b6 0x1c8c149874287d7 0x165e07285968b47)) (q (w 0x57425088f703e5 0x78c11e84b5074a 0xaac19085b08b4b 0x121413a817d076e) (w 0xf0c1e3840f0912 0xe940c985a5037e 0x23bc3d7881b08aa 0x7cc2a285d30a92)))) (q (q (q (w 0x8f425b815d03c6 0x5f4266846882fb 0x132c1b384d10722 0x11642c6855b0b3e) (w 0x82c10183050972 0x82c006820b0012 0x6dc1f5820b001e 0x5f610583fd0406)) (q (w 0x82c0be824b1319 0x54c0c581c882fb 0x5f6117817c837f 0x3400780091011) (w 0x3c004837084eb 0x34c05e42ab801a 0x3840728652817b 0x1166227845e876f))) (q (q (w 0x4222fc4eb08dd 0x142c1d044b9801a 0x242cf44eb869a 0xd9a2d2c00d001e) (w 0x14fc1634367801e 0xbdc239453f8382 0x34c28285008b4f 0x166606985988b57)) (q (w 0xed22d6c32d0955 0xd7427342418482 0x174c4198217090e 0x13d427e84ef0aa2) (w 0x121e25a873c86bb 0x16c622b84510e4d 0x1bd2250c4230941 0x72a2d9c0d30446))))) (q (q (q (q (w 0x4c1b145b780da 0x16ee3d884c08027 0xda2dec5a102a1 0x3ac42045bf81de) (w 0x171e26c87308b8b 0x1b409045cb86f2 0x68e0d181ca8b9b 0x72a2e7c8ef0815)) (q (w 0x3b449545e180ee 0x121444782148bc7 0x108c2e785aa8bcb 0x5c29745cf888a) (w 0x218c0728598802f 0x149a2f7c6830e62 0x2ac08e452781b2 0x13a42038362823b))) (q (q (w 0x17c611686a4880f 0x17d611682090d49 0x7222fcc17f0d49 0x82c2f845fd82a6) (w 0x17d447982348c1f 0x7cc0d785fc8c23 0x17d431f4655846a 0x1ccc095812f0cc2)) (q (w 0x134c39c46758d06 0x1a260d786a48cf3 0x83c0da847908b9 0x117639d86a50d12) (w 0x1fbc1ae83d70e61 0x1e4039854505d6 0x83430886550e7e 0x13d427080d30bea)))) (q (q (q (w 0x1a5e37b873d03c6 0xf4c136c27904d9 0x61c12f84730826 0x1cec22e817f0832) (w 0x21bc22784490e72 0xf4e03f80790e3e 0xf4c0e688f30bf1 0x59434443d38d2e)) (q (w 0x1cdc03f81cb039a 0x1ce4227844d0e3e 0x1494450445d89a6 0x1ffc2ba85ed058e) (w 0x24b414983630b0e 0xdf4029807f0e3e 0x198449881b511e6 0x1ce40d285f10d4a))) (q (q (w 0x1bdc26a84d30e62 0x1b8422e83d28b0f 0x4e439943d38cea 0x5fc0e6806d0c36) (w 0x186a22ec63f0be2 0x8d409988f300da 0x117631f845d0cc2 0x1fbc29783d7102d)) (q (w 0x1cc2a685030e3e 0x195439f807f00f2 0x34c2fa820d0c22 0x78c22e86f709c2) (w 0xf4c2c3873d090e 0x138437086f70cea 0x39426a873087a7 0xa2e010828a88bb)))))))) (q (q (q (q (q (q (q (w 0x72a2c3c4cd0e71 0x34c47a45f580a6 0x82409a863e8bf3 0x8bc11886a50cc2) (w 0xf4e1e987410e66 0x952308c22f0d49 0xa0623882810572 0xae60f184d30e79)) (q (w 0x7ca0c4c18908e9 0x1b8415c80d311da 0xae6228873909ea 0x1b1c23ac4510cf1) (w 0x1e64457465587a6 0x8541d1855307a2 0x1cf417581e30bca 0x1bdc37080d30caa))) (q (q (w 0x13d43a087330a0e 0xf4c36384550e6e 0x1bdc15c81530e7e 0x171a15cc3d30d8e) (w 0x78c05e854506ba 0x1d04269873d05d6 0xae40de873f09ea 0x114439c86f70dc2)) (q (w 0x186a15cc3d30d8e 0xae442c85a70262 0x115422b873b0e3e 0x1a0c1e986c70896) (w 0x5540f942b98e66 0x34c22e821886bb 0x1b1c26987390326 0x1f4c297852307a6)))) (q (q (q (w 0xcc3a087330a0e 0xd4a1e8c6f701a6 0x13642f7445d81a6 0x64c39c45c783c6) (w 0x1cf40f1845d0b8e 0x1b1c37087d307a2 0xcc34186f707a6 0xae43a087330a0e)) (q (w 0x4bc106863e8573 0x171e0c9867887a3 0x1a0c15c83d10e65 0x56c0aa88ac8573) (w 0x13a21e8c18d0322 0x39c28785150856 0x1c2c398837901d2 0x135428386a30e6a))) (q (q (w 0x86439984d30e72 0x34c0e2815b02aa 0xe82073c2f508ea 0x1acc10c42f58692) (w 0x2554419855101ce 0xcc23a852f1062 0x39e06987330a0e 0xf4c36385c70ded)) (q (w 0xf4c36386e101ce 0x39e3a082b90dee 0x1e8c0fa43498fa6 0x1fbc055863f106e) (w 0x484052801f00ea 0x1472215c0d3023e 0x1d042a785ed0b96 0x17e422887390e7a))))) (q (q (q (q (w 0x115c38f842b01b2 0x1cfc175873d0e66 0x1ce42e5856a8857 0x141c019845d0326) (w 0x10ac06981e30e66 0x1cfc3e983490e7a 0x1bdc1e986c70dc2 0x24c215cc7410572)) (q (w 0x1bdc26a83498c1e 0x11e439d442b8572 0x1cdc27485250842 0xe04307866088bb) (w 0x17b4269873908ba 0x141c06982190a9e 0x1b1c2e386e1096e 0xf4c37b80e70856))) (q (q (w 0x39e15c87330e82 0x34c228819306a5 0x1ce426c834886a7 0x121c39e81e306a6) (w 0xd2601987330a0e 0xde4274842108f1 0x1cec39b84d90e62 0x153c22584550bda)) (q (w 0x1ce41a485f90b32 0x1ccc283803306a6 0x39c39e81e3090e 0x1b1c37086f70572) (w 0xaf2073c74107a6 0x34c14142b983aa 0x146409f808e8507 0x1cea047c1e1115a)))) (q (q (q (w 0x132c073413f886a 0x78c1a98586857b 0x1bdc15e873d090e 0x11442c342bd8dc2) (w 0x45408d86828693 0x7dc02980d9014a 0x34c08ac219038a 0x4fa215c15d08aa)) (q (w 0x541e283db07ba 0x63404781f708aa 0x1c2c39c842b0322 0x115406986a30e6a) (w 0x64c08a401582ba 0x34c0f9408f81a6 0x78c00a411582ba 0x15342d4808f022a))) (q (q (w 0x14bc2ff85511062 0x34c22a815d12aa 0xf4c1a486c6802b 0x126c242408f81ce) (w 0x4562d08149074e 0x45428b808d0ab9 0x6440c680bd02b6 0x17e41a9821506ba)) (q (w 0x1534265873d03c6 0x255429785510ba6 0x1cd43858015011e 0x1b8437b80d30d46) (w 0xcc07383d30d8e 0x1ccc39f850b0fa6 0x1b1c01982bc802b 0x5f439d850d07a6)))))) (q (q (q (q (q (w 0x5639980e7002a 0x16e02e805b0a2d 0x124202ec32b0501 0xe942e7408d85f2) (w 0x39e256873c811f 0x4561f882fb08e5 0x4fe22b82930819 0x18420f9c1ff0be1)) (q (w 0x1d8a140c01503fe 0x1d3215ec7cf10fe 0x169a17dc77d06f2 0x1f4174434987e6) (w 0xd761bc84e685d3 0x11e21e9c4d310d1 0x1f40e743f1836a 0x113c2228728881b))) (q (q (w 0x186417186268857 0x14143ab4425884a 0x11761bc89d2886b 0x12dc22a815d105d) (w 0x115c225872888eb 0x18b41bc861c890f 0x126e25186948923 0x128e32c84b10ce1)) (q (w 0x12e6004800f0971 0x1662273c8bf0edd 0x1a82287c4b503c6 0x39c39f4517815e) (w 0xb8617082f481cf 0x34004800f0bd1 0x2400785da85eb 0x6d44494519801a)))) (q (q (q (w 0x12d42e0454f88de 0xc14004800d001e 0x1a4425a867a860b 0x12d425986e68b0f) (w 0x196c095867c8b43 0x1db40be876e8b8f 0x4ac33545cb8ee2 0x12a438245cf8d1a)) (q (w 0xb7a254c6fd0e02 0x1796104834b0962 0x17be3a684b10dc5 0x183e09581310c11) (w 0x1dda27fc4ff0d1d 0x1a52308c50d0a0e 0x64c3b645378a6e 0x12c43be461b8e02))) (q (q (w 0x183c47046558de2 0x1ca40eb86188c1f 0x1a1c09486648ceb 0x112c2ed46798c1e) (w 0x18dc25b86468d07 0x3400486a68d13 0x4ac3174697801e 0x12062408699825e)) (q (w 0x182234dc8fd0c7d 0x8ee11d862f0272 0x1a762c0813505e9 0x1a7e328834d0ef9) (w 0x181a23ec13108f9 0x11f623e860b025e 0x1bdc33083f70e71 0x4d432f46a38e62))))) (q (q (q (q (w 0xde432846ab8c7a 0x1ab624881390c82 0x1cea358c53306cd 0x155c3fc83a105c6) (w 0x155e23384d30d46 0x1ade32581350cd9 0x1a5a35dc0d30ded 0xcb424946c5845a)) (q (w 0x20441588470865b 0xcfa12dc2f704b6 0xa2419f427384e6 0xb7a00ec031003a) (w 0x1d9a144c6bd0d62 0x32158c4ad095e 0x12cc3bc46b1845a 0x23e259808e8d8f))) (q (q (w 0xf240418043083d 0x12c0ce843908de 0xc3c1a0419d801a 0x11bc17c83a904aa) (w 0x504007843908e2 0x5bc08a801d033a 0x1cdc175852c822b 0x67639f84e30e76)) (q (w 0xbae3bb85330ee5 0xc3e39585330e5d 0x1dc2139c26504e5 0x962259c7070326) (w 0x23c3ba42598546 0x1de43b4876f09ce 0x2112047c7050efa 0x1da20f6c1ed02de)))) (q (q (q (w 0x1cb2158c2b10d8e 0xbac3ba430f861e 0x14b618782e305d7 0x10ea363c265067d) (w 0x174221dc00d0012 0x9ec1ac45d18f42 0x174213dc33d0682 0x9943dd46c987ba)) (q (w 0x110e22186f88d97 0x120409781ff09ed 0xfcc44946cd819a 0x75c23543f3829e) (w 0xc72176c3dd05da 0x8b42c0431d892e 0x1b3410081ff0d9f 0x1b3410086310d32))) (q (q (w 0x1b3629287488d33 0x20d2368c0c30d35 0x148c35146d381da 0x166e16e83a10b36) (w 0x1bc0908103129e 0x119c27185570d56 0x10f6069843c8d47 0x249236cc0611245)) (q (w 0x2fc4d046e180c2 0x112c1c0853a817f 0x201c2f485eb01a6 0x14ee2e0880b0bb6) (w 0x1aaa1cbc39712c5 0x18ca373c6b70a6a 0x15a410086f7852e 0x1b4408f471f8d32))))))) (q (q (q (q (q (q (w 0x22368c20101da 0x1b4438f81ff045a 0xf3419646d18d32 0x8ea13dc34104f6) (w 0x2112196c2010da2 0x1b4601f808104d6 0x5ce00381730991 0x11c238fc2010475)) (q (w 0x8d423381b50b36 0xa6a2cdc4e30be2 0x132400783410752 0x166c0618397062a) (w 0x80c10084d309aa 0xea634c832d03fe 0x178c0a3814102bd 0x2fc0ff82030ad2))) (q (q (w 0x138c2ab86aa8283 0x21c14280308aaf 0x51c0af40318106 0x155a142c0b903f6) (w 0x2fc142812300de 0x1a64196814109aa 0x80c10081ff0752 0xa1400586a2850b)) (q (w 0xcb40a084d50402 0x80c1d484d30d32 0x81c13d84c88283 0x30c1cb81e7062a) (w 0xcb410182010282 0x34c2e841418d32 0x17ac40585db07ba 0xec018427b8b3e)))) (q (q (q (w 0x9ec142c0610242 0x138c3e683a90f12 0x2fc0a08173072e 0x80434c81b7065a) (w 0x14ca0a0c1ff0406 0x17ac405880701a6 0x11fc3a6427b8b82 0x1c143be86710ef2)) (q (w 0x7b4076811e865b 0x15a411686a50186 0x1b4409143a983fe 0x1c7a2abc0c3023e) (w 0x166e34c81410752 0xa222f8c68304f5 0x121c116839101a6 0x17c4076812100ea))) (q (q (w 0x2dc09142898ad2 0x1a6c05bc0c302e6 0x80434c81b70b36 0x5320b9c14103fe) (w 0x174439f459b8172 0x115c35545f181ce 0x137a2f8c4e30be2 0xe5c42884c9022a)) (q (w 0x1bc2cd843d0be2 0x6cc1ed803100c2 0x8041d482350536 0x2fc0a081ff0406) (w 0x167a1d4c1730d32 0x15a42f1827b08aa 0x8dc11a427b817e 0xea405b84e304f6))))) (q (q (q (q (w 0x7fc1018201036e 0x8de34c81730282 0x15a4144839709c5 0x1bc373427b817e) (w 0x22e407d812308ce 0x8dc13d843d0172 0x138c34c81ff02e6 0x50410180e70402)) (q (w 0x2e4142853a8173 0x8dc13d80bf01ce 0x50434c81ff02e6 0xab205cc2010406) (w 0x95c1a1830f0a5a 0x9ac1a0833d090e 0x14c23380b70136 0xe5c08f812310a2))) (q (q (w 0x9ec21e80b90186 0x7fc0a08173046e 0x1a640db82010406 0x7f411081248173) (w 0x5a2073c16f03be 0x2cc150412580fe 0x5a610685e48283 0x8620b7c0d3042d)) (q (w 0x34c10a417381a6 0x85606986ae83fb 0x2f210bc0d30a35 0xe4c22c40bd896a) (w 0x88606983028433 0xb820fac4b503e9 0x142417642378a16 0x4ee09d834484d7)))) (q (q (q (w 0x10c2062c0d30189 0x34c009427b8772 0xa2609e83d08027 0x86a150c23d08e9) (w 0x13f4048421b81a6 0xab622b853e8123 0x117209ec13d1159 0x34c00b42e18a0e)) (q (w 0xbb6069847e802f 0x8da0fac0d303e9 0x141c1ae4237871e 0xc3e1c984828607) (w 0x2112170c38d05c1 0xf6408f80e701fa 0x94417e40e78186 0xd2c113869c85fb))) (q (q (w 0x2e411281f103fe 0x14e401181108173 0xd1626880b88223 0xd161a282810171) (w 0x162c1aec52302dd 0x2de0ff80b6871b 0x7b411781ff001d 0x48c01f84d1016e)) (q (w 0xd1426580c3023e 0xd160db86990172 0x1d0a1c7c4230ea9 0x14bc29183f709aa) (w 0x178c404439381a6 0xee611282748753 0xd1439943d183fe 0x1be41be865a87ef)))))) (q (q (q (q (q (w 0x11660d980308863 0x11762e885330ae1 0x1d643ae84670ad5 0x8b416f44758eb6) (w 0xb9e17380c488ff 0x1f3425e878f0ba1 0x174422e82388907 0x3fc112898c8473)) (q (w 0x34c21e86fa897b 0x1d4c229872289c7 0x7fc34e82748a37 0x14b61138201044a) (w 0x14ee33881350c9d 0x6bc40a84e30339 0x14b40f982350402 0xbaa0cec3f70032))) (q (q (w 0x92c25e42eb8472 0x158c07f44bd83fe 0xfdc0ce84bd044a 0x138e22386c8833b) (w 0x1aea29fc4d30579 0x1a722b1c19d09ae 0x7fc03680bf08b2 0x1d6a05fc23b0902)) (q (w 0x7fc23f44598906 0x11640f980be8907 0x67426b83f701fe 0x8b428c40bf8ac6) (w 0x1d5c35b81f383fe 0x1041b740bf817e 0x80405f404182d6 0x3fc26980410a7e)))) (q (q (q (w 0x2fe0ce83f709ae 0xfdc26b855f01fd 0x3fa05fc19d017e 0xfdc05f84d70082) (w 0x1d5205fc19d09a6 0x1d643ab875d063a 0x125c3c785ba833b 0x1d643ab875b0eba)) (q (w 0x4bc327431d8562 0x13041ee85a486df 0xfde15885190662 0x9ba10ec21d0a8d) (w 0x1c0437f86fd092e 0x9be06987070e06 0x125c326834d0639 0x1e842ee84c105d6))) (q (q (w 0xc7222cc2b1057a 0x8041ee84590d3e 0x14b415e826f05d6 0xbac3c887930562) (w 0xac429682bd04de 0x127c407426f8402 0x13a427282a90646 0x1c6c35c83e107be)) (q (w 0x69c1d284230ec2 0x16ac47782210bda 0x8842fe83c28443 0x1ebc477840b0316) (w 0xb7c2d58423074a 0x1da4382876f011e 0x9bc3bc877d0eea 0x14b415e82b103fe))))) (q (q (q (q (w 0x13a426a8430811f 0xdf426a87448443 0x8b4110426f89d2 0x7fc1c88423011e) (w 0xd3437d42218a5a 0x8842f98799098a 0xf74100852d0c72 0xaa620186648443)) (q (w 0xe6c191c22d04e9 0x17b426a852508ce 0x34c3d084e3085e 0x7fc04782bd0442) (w 0xd343aa422187ba 0x1bfc32480d309c6 0x886100852d0442 0x138c1cdc69f0eb9))) (q (q (w 0x14b4110870701a6 0x8b42d242218402 0x17b413786690787 0x1d8c06984230f42) (w 0xaf4110876b0dfa 0x8860ff808f0a5a 0x19a432381350ea5 0x88425785a5045a)) (q (w 0x5a110c1ff0402 0x1d241be80e1080e 0x17b43b6877709aa 0x34c4aa85830f42) (w 0x9bc116866c84df 0x1d943808519095e 0x14b415e81ff0442 0x14ec3ad408f811e)))) (q (q (q (w 0x23e04784830402 0x1d141be82ef0ea5 0x8863b386690c8e 0x9be1be82ef0ead) (w 0x20cc26c84310a39 0x1c0c24b84a90bbe 0xd1418e42ef8562 0x14b404782ef01a6)) (q (w 0xb2c435872487bb 0xcfc146825705a2 0x14c0a981fb083e 0x66c0e581c9036a) (w 0x15d43d783dd01fe 0xbac1a183b10b56 0x34c3d085dd07ee 0x14b405f808f05de))) (q (q (w 0xbac3c981ff0562 0x80404782ef01a6 0x8820fdc52d0562 0x9bc3a442218402) (w 0x111c3b9866d0c96 0x23c0fd84d90442 0xe6c22e41fb8402 0x1c1c3bd844701a6)) (q (w 0xac40fd87770ed6 0x23c26982010a5a 0x886116839083f7 0x34c11c834d0d9d) (w 0xc72110c2b10442 0x7ec11086fb01a6 0x8860ff82010a5a 0x7fc11084470785))))))))) (q (q (q (q (q (q (q (q (w 0x134c0fd81f303f6 0x136419641f3811e 0x17b42978523011e 0xac44aa85830f42) (w 0x34c3ba8769088e 0x120c0f9852d0e0a 0x23e04784d303e6 0x1d6425689590339)) (q (w 0x67426c8474833b 0x7ce0eb82e6833b 0x36c23184d508cd 0x199437d86870eaa) (w 0x641a283b883f7 0x3ec26f401983fe 0x30c08f8557072e 0x112c3ab4221880a))) (q (q (w 0x3fc10e8345033a 0x1d5a00cc0bf0032 0x14e20cec75d03f6 0x7ee01f80070866) (w 0xd041e685ad0925 0xc54264820703ce 0x48c01f81fb108a 0x6740f3c0c3023e)) (q (w 0x134c26b80ff068a 0x6604780bf0032 0x72410f81af0469 0x66047801902d6) (w 0xd1413a419d844e 0x8b40ce80ff03fe 0x106c0e440198032 0x5ac0ff84290766)))) (q (q (q (w 0x7ee00c808f033b 0x1061d684d70081 0x640ff842903f6 0x10142ab4019811e) (w 0x1b5c1a2875a83f7 0x23c0ce80198032 0x5ac0ff815f0082 0xf4200cc08f0032)) (q (w 0x10611284bd068a 0x190c09383230cc9 0xd143438201011f 0x3fc05f80b703fe) (w 0xdf428e40418082 0x136c1d980e6816f 0x7b408a84c881cf 0xfc073822103f6))) (q (q (w 0x30c08f81230402 0x80432140e783fe 0x39c3438665024e 0xd1400c80bf0082) (w 0xc0ff83450646 0x2fc02080e7056e 0x12bc1c940418032 0x1bec3a986650eaa)) (q (w 0x134c07f8595068a 0xd143ad804109ae 0xc8c02084d701fe 0x135c07f834503fe) (w 0xff40ef40e78082 0x3ac01f822d108a 0x30c08f812303ce 0x19e208ac4d307e6))))) (q (q (q (q (w 0x64c00985a304b6 0x1d543a1846710f2 0x3fc1a286fb0d0e 0x45419184d509a6) (w 0x135c1f980ff068a 0x2fc02084d301ce 0x6d425e40418032 0x1040db81ff10fa)) (q (w 0xffc0e440198032 0x66020801902d6 0x8bc13a404189a2 0x3fc1a2801903fe) (w 0xa4c15640418082 0x104117824a817f 0x191a020c01903fe 0x68a073c6230272))) (q (q (w 0x4e4325411580c6 0x72c0d88030824f 0x5ae03c847c82bf 0x17a20cec5e30bb5) (w 0x6520d8c0f901de 0xb4042419580ca 0x124c26585ac805b 0x79e2f185ea810b)) (q (w 0x1802031c0630395 0xb4a0f6c59f089a 0x113434641fb8352 0xbdc0ca42018d16) (w 0x81e03e81cc832b 0xa52088c0070221 0x10c16c421d80fe 0x6660cc800c843f)))) (q (q (q (w 0xb5a110c94108e1 0x9940bd82a7028e 0x8e602c81f282f7 0x59a12dc0c11341) (w 0x2ec119426f8166 0xc9c19784928467 0x3f42ed42ad84aa 0x67c0e542b181f2)) (q (w 0xb4e06083e6833f 0x8d2173c2790671 0x63409e42eb9116 0x304467418d8322) (w 0xbbe25886e88323 0x1d3c2598059017d 0xcc3b8862d0e5e 0x1ba423186ea817f))) (q (q (w 0x11243b6431d8de2 0x1b343a3432d8856 0x8c00f833e865f 0xcc07283608047) (w 0xe4e09c8648868b 0x862110c22d0441 0xa4c42987ff1366 0x239c32142198066)) (q (w 0xacc156439788fa 0x8841fe89d1072a 0x8b44a08893030e 0x132c1c484d30996) (w 0x14c33a80c48443 0x14c42bc842501fe 0x1ca435080ed0bc6 0xab601987230e4e)))))) (q (q (q (q (q (w 0x7ce07f805303e5 0x178c29885790c3e 0x1d5c3aa880901da 0x67421243958066) (w 0xb4c156419d85c6 0xab626b84d30466 0xe6e11682090b25 0xab4340812f0c7a)) (q (w 0x2cc09342ad8e46 0x3b42f1811f0c4e 0x17b429241278bb6 0x14c40f9861c875b) (w 0x1a9c07685e30af2 0xcc16983ad0432 0x1894059839283e7 0x180407685e3023e))) (q (q (w 0xe540ce812703e6 0x134c26b823305a6 0x7ce3ff83ac824f 0x1d542d186870706) (w 0x25521c9c7570e86 0xec62c1822d02d2 0x1a3c09783830c96 0xeb21dcc03301a6)) (q (w 0xee410cc2e30432 0x1e821e8c5070526 0x19041d6822d02d2 0xf443428749025e) (w 0xf46019850701a6 0x192411682090b09 0xe4c1e8868d025e 0xdcc156832d024e)))) (q (q (q (w 0x49e265838909a6 0x18b43f981d7017d 0xb4c40385e30af2 0x135c26984cb0466) (w 0xe0c1d88650817f 0xb8c05f8695025e 0x1ddc308842b0526 0x1d743b8872f0e9e)) (q (w 0xdcc0698221024e 0xcc265838909a6 0x88410c8700817f 0x1be437a86ff0e0e) (w 0x132c1b980bf0df6 0xc3a05fc4d709a6 0x214c3ff82c70d66 0x49e0198293089e))) (q (q (w 0xa4c01980e10025 0xe1c159805c8027 0x2fc10cc32b0996 0x141406987a48443) (w 0x3041ca42ad8066 0xc3c06c811f0176 0x1c8c3aa875703e6 0x8841c4875d0e86)) (q (w 0x135c26984cb06e6 0x8641c9875c83e7 0x134c265837303e6 0xb8c01a41f3817e) (w 0x1d3c3bb86950526 0x82c2c940358ee2 0x42408f42d3845a 0xcac16983590166))))) (q (q (q (q (w 0x19c05d819c8213 0x364212811f0242 0x6763ff830f024e 0xb4e11682090a31) (w 0xb4c1ac820b0a31 0xcba169c2e3045a 0xbbc3b7432f833a 0x11a2177c0330082)) (q (w 0x1e8419782ef045a 0x20cc069832d0b1e 0xd0c16983a10b22 0x6743a7432f8066) (w 0xe842c7832f0ee2 0x864308810905a6 0xe241a184d306e6 0x132c0f98387049e))) (q (q (w 0x42601980bf0656 0x8b42c9802b0115 0x4c409786190c7a 0xaec15983890d02) (w 0xee2015c32b070e 0x14920cec7490526 0xb8c1d085911066 0xbba0cec033033a)) (q (w 0x4bc29a864906ae 0xdcc0ce868d0eda 0xd419680d30686 0x42411086110056) (w 0x132c1b981f30712 0xcc05f834309a6 0xd62b3805c8057 0x1bec17181270759)))) (q (q (q (w 0x1be41b980350e02 0x135c37f84cb0e0e 0x21c30a403589a6 0xaec302805300ae) (w 0x88438083870df6 0x159c14980350cfa 0xac37c86f50dfe 0xdcc05f83430656)) (q (w 0xae26b84d30996 0x712009c1930025 0xcc0ae84b70a7a 0x15e21c83fa806b) (w 0x176239847107f2 0x3941a2880302e5 0xcc05c84bc817f 0xf9425b85a48173))) (q (q (w 0x2e6105822d0172 0x1b8a084c20b0645 0xcb43934127896e 0x2014187419d8856) (w 0x82435e41f38a4a 0xe3c3ab4219845a 0xcc020884a8443 0x4fe211813e8567)) (q (w 0x1d1215dc20b0785 0x113c3aa4127824e 0x12dc37242d38e46 0xcae0c984fa85df) (w 0xcbe13a850b05bd 0x1d521acc12b04e9 0x3fc0c984e70a16 0x1a1a1b9c0330422))))))) (q (q (q (q (q (q (w 0xe0e2408665118a 0x1d4a1aac16d06a9 0x141c39742ef85de 0xb8c3b643878e46) (w 0xcc16582c90526 0x886110875c85c7 0xe3e30884350eb9 0x1cb21c9c0331271)) (q (w 0x12d43bc43958932 0x12b437743ad8962 0x8521d8c3ad0dda 0x147205bc0b7119a) (w 0x45a0b7c16f119a 0xcc1b141178066 0xd860198360842b 0xe821afc03306bd))) (q (q (w 0xcc1b243638066 0xb1e01982c686cb 0xb0a164c0330591 0xcc16542c38066) (w 0xe8601985328597 0x1e821dcc0330ab9 0xcc3d343d18066 0xf7e019852e87bb)) (q (w 0x25521f2c0330bfd 0xcc30143e78066 0xfe6019850087ef 0xbb210dc0330435) (w 0xcc41042ed8066 0xe019800287ff 0xbfa102c0330409 0xcc1bf42ff8066)))) (q (q (q (w 0x1016019895a86ff 0x15aa07fc03301fd 0xcc2cc440b8066 0x10a601984ea8837) (w 0xd4a203c033080d 0xcc15043538066 0x5e01980168543 0x138a215c0330a1d)) (q (w 0xcc2e8442f8066 0x10601980408863 0xfda00cc0330031 0x840ba40338b12) (w 0x5d6105824a8043 0xa2e0e4828b0395 0x5ea088c01f0221 0x8341d644338046))) (q (q (w 0x19340978758886b 0x11660f88587086a 0x48c06080bb0b81 0x8b4182445d8af2) (w 0x1d6409a866f0416 0x10d432681f1075a 0xc1410186ec860b 0x1bb42768040875b)) (q (w 0x11e2182c3ad060a 0x1842e043ad8872 0x2cc39e406780ce 0x18a409c84358c9a) (w 0x2ac2e044638bc6 0x117439e40af815e 0x193409c862900ce 0x1cf2057c463015e))))) (q (q (q (q (w 0x10d2057c0af0176 0x2be057866f026a 0x8b41b3c20906cd 0x193422ec66f086b) (w 0x2bc348812f0256 0x1176095845c815f 0x118e057811f0d22 0x13a40e182b904f5)) (q (w 0xa4c1448321046e 0x1fe441885ed051e 0x1bb400b841b05c2 0xf7c1e88393040a) (w 0x129c3bc804107ee 0x69c117820d0ef6 0xc1435a87190ebe 0xdec06986d508ae))) (q (q (w 0x3ec381874b06ce 0x1bc033872b01f2 0x19bc09b862902ce 0x1a440918053086a) (w 0x2bc23180d908ba 0x3ac03381228387 0x1a44314866f023e 0x19340978139026a)) (q (w 0xf7a033c0af0386 0x15b2057c1170a52 0x19c3ac41c38016 0x8de0c9821a80cf) (w 0x90422581d70f15 0xde41af4241821a 0xa3e33b82c684f7 0x22a0f2c1e505b5)))) (q (q (q (w 0x162418742b98366 0xd9e0f182828643 0x176221ac51f07f1 0xd76072848906ba) (w 0x11c222ec19b0395 0x140c00c446385ee 0xa043a082030e7e 0x4d43994015802a)) (q (w 0x1a9433082090c7e 0x5600a8225044e 0x257200cc8ef07f1 0xa06211850507a2) (w 0x722211c1650399 0x852010c1cb0042 0x11543e2446986f6 0x34c11186da88eb))) (q (q (w 0x11a6070846888fb 0x1562241c0c10029 0x125c202449980f2 0x127e1018040880b) (w 0xf7a00cc019081d 0xe140fe440f92e2 0x86a1c2c5511066 0x1c5210dc4b503c6)) (q (w 0x12a612282490812 0xb2a11fc23f0769 0x4bc32344bd80be 0x52262c68b0ea6) (w 0x12c01840c38186 0x4ee213813a8097 0xeca213c49b0d0d 0x132616b89110546)))))) (q (q (q (q (q (w 0x190a025c0050095 0x4c33244df91be 0x1bec3a187550e46 0x142c37d401388ce) (w 0x1a521b9c4e706e6 0x8fc05744e38a0e 0xa1c14a40af821a 0x1fb40918095004e)) (q (w 0x9e1da892900fe 0x233a04ac1f10445 0x1fb2143c80b004a 0xa1a14ac07f125e) (w 0x72c02481cd01a6 0x9c04a829500fe 0x9e0f885b3076a 0x8f401382230d81))) (q (q (w 0x127a013c0d303e2 0x9c23e828789e6 0xed60e187ec804f 0x434143c287073d) (w 0xabc16c4027804e 0x129c02042af85b6 0xcbe117832e873f 0x7fe020817d03fe)) (q (w 0x1162196c2c10659 0x3f40d84459896a 0xace27682b28363 0x12f223ac23d08e9) (w 0x53c025449f88ae 0x10be257842e8097 0xd200ec1850039 0xcb4171403588aa)))) (q (q (q (w 0xcb6256840485c7 0xe12156c44f0559 0x53c0af438589de 0x2e627680b882bf) (w 0x11b423783c9083d 0x72421c81cb0086 0x1424217419b8336 0xd611e80348793)) (q (w 0xa02196c5030659 0x5f405c4281888a 0x101610480088173 0xa9a20fc8390005) (w 0x77c13280050d96 0xce2217c17105ae 0x384332446d891a 0x21740ff839e891b))) (q (q (w 0x6d40c440418082 0xa3c10a41898366 0x106101804083ff 0x1d7437d82ad0521) (w 0x137a101c4670eae 0x12c41ee42158902 0xa462718686851f 0x1bf2156c3b7002d)) (q (w 0x5821cfc6db096e 0x1a4a0b0c2c7068e 0x2b404e42c786de 0x2b62b285ae813b) (w 0x6aa11bc451046d 0x6ae13081a9043e 0xab42f68583080d 0x87e1db83d107ce))))) (q (q (q (q (w 0x196a019c033061d 0x165c37c80dd076e 0x9860c9801681bb 0x5ea111c0410445) (w 0x93440882d90086 0x11e415a827e8087 0xc341a8833c84ff 0xad60da8274855b)) (q (w 0x5a1a3c3110a71 0xdda144c41b0512 0x5ee0bd82650546 0xb1607882c50a21) (w 0x11aa1b7c0e506c9 0x35a1dbc44b086a 0x172a06bc329064a 0x67a192c50b0a0e))) (q (q (w 0x1b642f4419f80ee 0x19a40bd865e886b 0x111422384490cd6 0xd8c230832c82f7) (w 0xcb625683d10b1e 0xe8422284d90cd5 0x1384233839d0ce2 0x2d40bd446b8cca)) (q (w 0x195c32f86690d8e 0x102c2258449088e 0x19c41a182a90cc2 0xcb413e417b88d6) (w 0x11ac0bd809107a2 0x125c25685090cca 0x16c2de40918ce2 0x5ee0c9821708ea)))) (q (q (q (w 0x158402d803502a1 0x7440ea85150292 0x16e0c984a102f6 0x52606080bb0bd5) (w 0x54625a84d50609 0x5ee25a84d30609 0x7c425181351095 0x2cc0a4864f0af2)) (q (w 0x74625880150246 0x75625a84cb0609 0x1d40a4833b0bd5 0x123c29c421780f6) (w 0x12d418281d103be 0x77e0f887d5002a 0x7fc32780d90fcd 0x212c17d82e50272))) (q (q (w 0x1cb4149805309ea 0xc143ea81d1042e 0x5ec3b78015096a 0x7c40a885ef0962) (w 0x240c43d41ff83aa 0x95c16585730b06 0x5242f583150682 0x7fc31580611096)) (q (w 0xa4c02984f503be 0x1f540e882170e5a 0x1dbc00a84b5060a 0x5442f784b102f6) (w 0x5260f881d50caa 0x1d720bdc4b10d26 0xa5c0a041d18996 0x12ea0eac0bb0182)))))))) (q (q (q (q (q (q (q (w 0x77e0a4801504fe 0x9fc12a848b04c5 0x9e4236826283ff 0x17ea10bc47304aa) (w 0x5240ef84a503fe 0x52625a8305002a 0x12ec25282170bf5 0xb320efc3ef04fe)) (q (w 0x520ffc43b07fa 0x77e25a830503be 0x193c338820908fd 0x7c4425812f0256) (w 0x5240ef84b10d26 0x85e15782548293 0x1a2c34483571375 0x5425b812b026a))) (q (q (w 0x19a2131c1f10faa 0x2e433442798576 0x1f5425b8689026a 0x4c43a940b983e2) (w 0x9fe173897284fb 0x7c43ea820d0171 0x2e60a484b70ea6 0x19a41be83cb05fd)) (q (w 0x12dc15d414989da 0x98a14bc1f10faa 0xa5c33481490602 0x1dac0938753092a) (w 0x12d418281510996 0x1a22093c4b703e2 0x12dc3348135041a 0xf0a0a4c1f10faa)))) (q (q (q (w 0x1d4c09381491266 0x49e25b81f10faa 0x12dc3a9813504f1 0x543ea83570d12) (w 0x252a093c12703e2 0x1d40a383150176 0x85a0a4c6cb00f6 0x261c186815184ca)) (q (w 0x12e030804a842f 0x202a131c22d001d 0x9e6090853100f2 0xeea115c0410455) (w 0xa1c082843d04de 0x54111822b01a6 0x48c0608398852f 0x119413c830701da))) (q (q (w 0xa5c00a82230cb6 0x8ac020828701a6 0x8ac11186fa8457 0xfc4145422381a6) (w 0x894449422b835e 0x8940c3824a84f3 0xa1e270827984f2 0x1d5439182d30065)) (q (w 0x153414481f68067 0x1240f2428987be 0x39408b429785b6 0xabe224864a8553) (w 0x19a15dc4d300cd 0x125c14042cd89aa 0x9440d54281895a 0x99613280428357))))) (q (q (q (q (w 0xb9e01184f10c65 0x7f217dc4d700cd 0x153429180bd037e 0x3ac0a141bf83c6) (w 0x1194319414381da 0x16a17fc5e304b6 0x23bc0f181db03c2 0xf7c1fc83531062)) (q (w 0x5f4325405b88a2 0x76e285850d0c9e 0x92a0f0c20b0b01 0xd4c31a8305834a) (w 0x116431c864903c6 0x137426c822d00ce 0x133c328850709aa 0x10431b864305fe))) (q (q (w 0x95c14f8646860f 0x7e4164815302ba 0xfdc0f1854d0aee 0x141c25a863907be) (w 0x115c328806709ba 0x18d411884d505ca 0x47c298863d014a 0x3c4319805300ea)) (q (w 0x181c16288510a22 0x18dc3218307072e 0x18ca03ac0410ade 0x8ec36c825b10a2) (w 0x1d632180750902 0x76e28381db0ca1 0x160c32580b907cd 0x98214fc30f03e6)))) (q (q (q (w 0xed448886350d12 0x1924328829f0c7a 0x10431b84d30996 0x10ac033429f80c2) (w 0x15bc31b829f058b 0x654325429f8082 0x1144225863d0c92 0xdd431a430788ae)) (q (w 0x11431c829f060e 0x1b8409080d901fa 0xdec0ed863300c2 0x11612d86430c82) (w 0x134c30282930c91 0x12d405c80670c96 0x192426982c4853f 0xd0c14f82050526))) (q (q (w 0x76c020863705ce 0x14c31780e106f6 0x1bc31a863d08ae 0x18e4091811f00da) (w 0x11400583d90176 0x1904321862f0902 0x5740fb400b80ea 0x81610586ce808b)) (q (w 0x106c00b81790319 0x8b414480a90b02 0x76c2b786450c76 0x81432784b10c86) (w 0x190407280410c6e 0x2c17f863100ea 0x5c0c584188153 0x18c4072822d0b02)))))) (q (q (q (q (q (w 0x12c403a864105fe 0x18dc00582050c9e 0x18d4020864303b6 0x76c32140a98152) (w 0x18ac098875a831b 0x14340dc41db8d26 0x3fc1b9817d0c36 0xa7e26580668373)) (q (w 0xb163aa850d0649 0x6e437d85070965 0x6e61628193036e 0xb1613a85070d79) (w 0x894173c17d0416 0xc1c26884a6860f 0xc1c268838e860f 0x141c3b541b98372))) (q (q (w 0x141c30f43078ea6 0x89416243258c5a 0x1b9428386f0865b 0x141c383433b8082) (w 0xfc416243738df6 0x129a162c4a707e6 0x14c4d343758416 0x206c3fd81c503ee)) (q (w 0x13bc27685550aa6 0x229c0fb41c589e6 0x47c09080a500a6 0x13b40e2817301b2) (w 0xdcc0ae84f309de 0x6e419d8375065a 0x6e416283068373 0x85409781088373)))) (q (q (q (w 0x6e4148818d094e 0x117a0dcc4a7041a 0xcba0e2c1b9030e 0x6e60dc81c502fa) (w 0x9d20e2c13d03f9 0x6e410585190a1a 0xe3c0dc885d045e 0x141c3a141b98372)) (q (w 0x17c15442c58e9e 0x644416814c80bf 0xc9404b812d0522 0x10e4231833f0672) (w 0x12c0a6412d8372 0x9fc17e80970182 0x17c1488271067e 0x4b41c384f306b6))) (q (q (w 0x1364162833f014a 0x14841e28257002a 0x2f42a4854b0f5e 0x136c269837300ce) (w 0x57410684c7031a 0x11e423883db060e 0xcec17384391352 0x6e427784ed02fa)) (q (w 0x17c266838e80bf 0x1334253405f8372 0xa02fc05f0372 0x8bc279805f0496) (w 0x133411481a4825b 0x13cc02f8003025a 0xe3a0c6c4a7025b 0xfc4010412d825a))))) (q (q (q (q (w 0x634020820b02ea 0x13cc02f8003025a 0x6340d78174825b 0x13cc02f8003025a) (w 0x4b63d5801480bf 0x12d40f181bb081d 0x63602f823d0436 0x64631b81350dc9)) (q (w 0x19a0dcc4bf0d25 0x124c03341bb8622 0x9fe23b83b28437 0xc62148c48f00cd) (w 0x17c26142a988ee 0xb9e02f84c0858b 0xc5a17ec30d00cd 0x11dc18d430788ee))) (q (q (w 0xc4618a8066861b 0x139218ac05f09d1 0x17c1b1431780be 0x7ae23b81ea8633) (w 0x9c218dc05f0771 0x17c1e8427188ee 0xcb602f83dc864b 0xf92197c05f07bd)) (q (w 0x17c1f3433b80be 0xd6e02f83f6867f 0xbb21b1c05f07f1 0x17c1ff42ed80be) (w 0xdd602f837e86e7 0xcc21bdc4770939 0x17c20d433188ee 0xe1e02f840686ff)))) (q (q (q (w 0x19a1a9c05f06a5 0x17c150438f87a6 0x5e02f80168543 0x10c21ccc05f0855) (w 0x21403343b380be 0x44623b8110810b 0x19a1d8c4770761 0x17c01a402b8056)) (q (w 0xe4e02f8392806b 0xe52119c23300cd 0x1054033439588ee 0x6602f80188773) (w 0x19a057c05f015d 0x11dc26442038406 0x87e02f821e8777 0xa3a11bc05f046d))) (q (q (w 0x17c130428f80be 0x5260a4806684c3 0xca0e8c1d100cd 0x17c1db403380be) (w 0x85e10b8066876f 0xa22156c2ad00cd 0xd1c033428980be 0x16e02f805a80cf)) (q (w 0x17e25b81df0ea5 0x1bec1b984650cc9 0xa7c0e882fb0442 0x3da0efc2bb00be) (w 0xbb4101434780fe 0x160c2a886fb020a 0x1d5c224833f1066 0x4163ae87430446))))))) (q (q (q (q (q (q (w 0x5020a7c14f1129 0x50600888090272 0x14c41ec811f0b9a 0xc841ad42038932) (w 0xbb6227822306fa 0x12d417684d1100d 0x1041df81b101b2 0x1a8426d8601108e)) (q (w 0x3e424c80fd043a 0x5ca07cc2fb0406 0x3f6070837d070e 0x20e20b9c0730345) (w 0x1fc488821d0092 0x13f422880028093 0x80e12d83a88347 0x20aa176c1e30635))) (q (q (w 0x184c23285e304b6 0x5409781390cf6 0xdf61c0840a8643 0xea61eb86d91055) (w 0x19ec31b86130a56 0xf0e03681cc877f 0x8b41a543c582ca 0x4d411886588797)) (q (w 0xd2a1e8c6370dca 0x4dc37243d3845e 0xf4c1e843d78c26 0xf4e059801487a3) (w 0x1b6c15f828d08d1 0xd2c0268225036a 0x18dc23e835b0b12 0x1b9409b8613026a)))) (q (q (q (w 0x11c424386be87bb 0x21c0da806d00de 0x1f4a026c34b009a 0xae410680d51376) (w 0x4dc30981350c6e 0xd2c32c812b0cf6 0x2c4415811f0136 0x184c09a86370a56)) (q (w 0x1b94095867b026e 0x18409640b18cb2 0x1b8c02683dd0162 0x4ac33d852b0752) (w 0x4d431b81370c26 0x1afa026c6590dca 0xaec13780e1063a 0x8341d887d30756))) (q (q (w 0x1b8c1e886f10702 0x4ac33d852b0752 0x4d431b81370c26 0xdf415d40b18cb2) (w 0x1bc423e820d0dde 0x1b9409a863707a2 0x17b429286e907bb 0x1bac22480b1064a)) (q (w 0x134178808d0dbe 0x1b9409b83810c26 0xf44378847d04a6 0x163c18c404d8cb2) (w 0x112c20f86de8163 0x28c35f42f18892 0xbc437585b705ee 0x16241c386e88147))))) (q (q (q (q (w 0xd6c00b83dd0bda 0xeac07080a3064a 0xe0423e834b035e 0x14ac1d486e30dca) (w 0xc7200bc3d10de2 0x1bac35f82f107ba 0x384068847102ce 0x6bc1d582b9036a)) (q (w 0x1b941c0847d0696 0x1bc429583a90dc6 0x5e32c801707a2 0x8cc3f580610205) (w 0x1f4c1fa87ab0f3a 0x5c10682090762 0x644026852b0752 0x5e32c83d70cb2))) (q (q (w 0x5c33d812b0dc9 0x4ac1df40178cb2 0x1b941c48135026e 0x5e32c801707a2) (w 0x5a026c0d50115 0xc8400b408b8796 0x5e04586370dca 0x1d0a045c2dd0631)) (q (w 0x3e400a40a3891a 0x36104800c81ab 0x38640481310021 0x48a0c8c20907f5) (w 0x44a0a0c5590282 0x61404141138176 0x1b644288808830b 0x4ac3a142f184b6)))) (q (q (q (w 0x10bc2d0431d8cc6 0x1c8c08286648643 0xe1e16e80b0820b 0xcfa1d4c5d50675) (w 0x93c0c043ab8b06 0x57c018808900a2 0x72c0a18355039a 0x1b41e28355022a)) (q (w 0x1494419833e8113 0x15d41b14143888a 0x6ac3e181fa8303 0x1943e082d48357) (w 0xeec49f8216849f 0xb5602382da842f 0x11e01e80470215 0x13a1d8c3370029))) (q (q (w 0x1672027c253064e 0xfc42a43bb81c2 0x19e41dd82a305b6 0xca404b8397016a) (w 0xcdc15d8271064e 0xd121dfc0150666 0x202c07281e3071a 0x1a9c403837909b6)) (q (w 0xc0405a859d1012 0x5415d84cd002e 0x1bea1c6c0970082 0x78c37c870704f6) (w 0xcbc2c4854d03f2 0x1e24262815d06b6 0x107420682d70006 0xb0401384db0612)))))) (q (q (w 0x7c16d828d096a 0xe34063844105ee 0x5c04b83bf099a 0x9c412980a10082) (w 0x5415d8333066e 0xefc12c80a50602 0x96626c8015066e 0xe9424484dd04cd)) (w 0x7c300882b0b3e 0x99e2d080970602 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,11677450286),(4,11544100999),(5,968359691993358360),(6,11543978123),(7,11544101011),(8,657604719695413264),(9,623992510003987374281532899375),(10,214),(11,1490998),(12,35667370444266817920155690),(14,968357492835819654),(16,1035927981598785704),(17,118761685377159),(19,639039),(20,128106460790951),(21,995415378846400626),(22,7674750842310646415500),(23,109960827576454),(24,6198790635633893277830),(25,579418202419132119598611546138),(26,463901001343385614),(27,113810125045905),(32,183),(33,8523368657784785199302),(34,93696104915640006664904726),(35,990903528989032587),(36,69823399115037870751105158),(37,779210156911239307),(38,977395478617530508),(39,64383085127627922809684106),(43,8892398125843582533662),(45,1393957206962866535198221959118571589997969439),(46,9187564045424129196062),(47,1121528806353141815),(49,96218677125259),(51,986406525491798130),(52,6457072074813548388382),(53,932325396946477086),(58,120410952892440),(66,9150602993386829267058),(68,71032915086338874194198673),(69,1585381974309830744),(70,132505379938449),(71,92369178066975),(72,74959156763271189135605788),(73,544757393989323757898312097932),(74,12549873719),(78,64987511238522682488291475),(80,116009685147786),(81,981870487116668955),(84,7932784578560442982424),(86,2957667),(87,35667370210042800435806222),(88,1855536378965327952),(91,37783396492986988307562525),(92,16174211127),(94,1396179110363324454),(95,3394610782212584718367),(97,12282224791),(98,309519165923712734181814820878),(100,963870386017198219),(105,516155),(106,12550791327),(107,959382729375531144),(110,8043618172539943247899),(112,657604719695413279),(113,113812742332555),(115,1035911486843437153),(123,1040449725315334286),(124,118210050777247),(126,940939013525403961419945697309),(127,12483674158),(130,623994323392716796225295138912),(132,16711393376),(136,981902925864427635),(137,968361341193633888),(138,129204361502859),(139,10551816850382935736334),(142,716158662683549838),(146,932341339932188702),(147,126451823632439),(148,79171279904797),(150,10671562894),(157,18777556488058128429460754557214982154),(158,2028404386284037923462673126735878),(159,896306371543924372040243961903),(160,7932816104309872771210),(161,4612217505313005994046),(162,98416089710726),(163,124804368777350),(164,571996912696964135681015406706),(165,92918531571846),(166,95117554827398),(167,138554640253097),(168,8523364152535823220878),(171,1044962121573064870),(172,1058459725644046478),(175,6457139632106493821062),(176,827006211235515437499797815310),(177,96218610016391),(179,96217938968721),(180,11543978103),(181,6457045052116138254433),(183,37783396492987538063376410),(184,69823804979453883109982342),(185,129204361617547),(186,16711540908),(187,1035927981531652230),(189,136347428249630),(190,16980582641),(192,184176117399614),(194,92918464495756),(196,1085481871016657041),(198,284759456672640390046603722767),(199,968387731083485319),(200,94568604442654),(202,1085496716705276043),(203,15975411826677053177878),(204,96218542882955),(205,1085496714558021771),(206,131957100494959),(207,113812004266123),(208,1058448728514674830),(209,11677851755),(210,128655344132265),(212,132505379938511),(213,8892299034010014236811),(216,842260551895662620),(220,9150296712870456139806),(221,120410953375858),(223,1950154853636857911),(225,11745321099),(226,52174227238944232049366363492227039238),(232,8322433120),(234,7932816107058651807841),(237,136350046224504),(239,41376582480579656560732461133403340855),(240,136900741627928),(242,8634058125027579117706),(243,74959267587867864047075448),(244,102266796662930),(245,102266796662899),(246,8634112134683976319087),(247,41376927422658410936198717563786805270),(249,37783101309053563839307802),(250,1396179110363324438),(253,1085484072322023622),(254,172627285393450),(255,1121528813869957288),(256,1053968767246000158),(257,7932816110357320966240),(258,136899734994968),(259,113811198886023),(266,86871888822303),(267,571993588077146194806651863179),(268,138549002444924),(269,1099002567986659442),(270,7637740263871517638790),(271,26255417282170935342225657457044602939),(272,1135039063197065312),(273,63),(277,9187564044322872877229),(281,972895727683526770),(283,4353913518994531672090),(284,37783101309046414865981457),(285,85772108693601),(287,10603716663),(288,11142342353119804121105),(293,11745460392),(294,972895730972352647),(295,7822351843439678726283),(300,1058461924801626263),(301,118208171483271),(302,113812742193227),(303,132506990731433),(304,4353927056182296829978),(305,11275575443),(306,1040450275608494287),(307,61481541458418228157924844856016978035),(309,111225640025575111036100625),(310,963885233048445062),(311,968370137823649937),(312,8043753311868605218931),(313,74962256293718162583183510),(314,11544100960),(316,1135039612953518255),(317,12765709902292852555850),(318,126450682552337),(319,15705333875),(320,4612231017211802509374),(321,4353697344013394559002),(322,6198822164679776886918),(323,1085496165607530621),(324,19608344250491868229839492455707394070),(325,1049465169229766826),(327,4464634543873532084279),(328,15235440754),(330,113811198828691),(331,8634058125027579355278),(332,7651278944),(333,16175136941),(335,2072690),(336,463901001410535438),(339,972895730300936330),(340,981901281160478835),(341,774711505354621025),(342,968391028141899890),(343,1080947480902361112),(344,8855279415932480438384),(345,16643973216),(346,15906177120),(347,16174530623),(348,114360820310152),(349,1925234),(350,131957100691567),(353,12322920481182758551622),(354,1693419988264583256),(355,1116979579208007777),(356,12322920481182758518798),(357,12322920480632667160590),(358,1794162),(361,128656685785184),(362,932353984919879819),(363,1040455773166624934),(367,136350985945208),(368,37783285817036593588559934),(369,827016490425324027076103684110),(371,1693419988264583272),(372,127007485976711),(373,9298276008123998371992),(374,35667554925198561681793046),(375,126456051982432),(376,986406526565621856),(377,127243796225294532914495510),(378,94569275555868),(381,1532018),(382,118211795902578),(383,7932816110357723619352),(385,1711436585662947419),(386,128655344132268),(387,963886882650996851),(390,981902380672106611),(391,12765628834750780792858),(392,118211661160562),(394,208915598770268),(395,208915598835820),(396,1585320401323098192),(397,4353927031443016794134),(398,119857237147679),(399,111830250545372059864416338),(400,559613885342148003015496228979),(401,11275575392),(402,227057070882878),(405,264948790484262719457119920175),(406,4464643554372798316606),(407,237502431346750),(408,9298276000426477133939),(413,230905361580094),(415,228706338324542),(418,12765561280206010277919),(419,8523364149784896331926),(420,1085494517682217105),(421,11543978038),(425,531483583861637167),(426,127005338247303),(428,94569274531869),(429,235303408091198),(430,292188609504635376562065522719),(431,1558296054712647754),(432,1558296054712647706),(433,233104384835646),(434,1558295504352788506),(435,4353949547791886106650),(439,12765556771658043711519),(440,5756041755717075517537),(441,4612172457219889520669),(442,35667591841231098134282302),(443,932356186829086859),(445,9297807598024261525520),(446,37783396492997436218261533),(447,531485233129078810),(449,10604478616),(450,126035128903322105702473778),(451,1855597951952060504),(452,138553297944732),(453,1044962122311000233),(455,927828392308236318),(456,102266125484090),(457,35667370376708975755771930),(458,9298276019114752237646),(459,10604445840),(460,517974434247008282),(461,113260235006030),(463,1035930181091385402),(464,4612231017211601027134),(467,194620672491619),(468,203967326699582),(469,190773187166270),(470,1121528814138876077),(471,15705358563),(472,14161600663),(473,4464643551073860780094),(474,113811198828683),(475,35667481111210564885282863),(476,1058473471284396146),(477,711649015138173062),(481,96218408804497),(484,544997684231733310),(489,10671562903),(490,113811198886033),(492,118210050646163),(497,837755302262349882),(500,13282160193960348811304),(501,75264524642109965081100456),(502,127005338452137),(505,1135039612953878697),(509,94569275572254),(510,15235121320),(513,9150287705671201398812),(514,11543978119),(517,4612231017211601059902),(520,129204361732262),(529,127005338443918),(530,1080977169931051089),(531,1135026963468754974),(532,12987052816778924785689),(534,716157561896435770),(535,69823804979456633566838958),(537,8523368657784717566090),(538,66194555391158202903085084),(539,788217355763310608),(541,11544101031),(543,132505111470253),(545,981886983817895994),(557,91819892392071),(558,129204361732238),(561,132506990534801),(562,118208171581587),(563,138553096110173),(572,136905372827879),(573,15532689998047968116786),(576,86871888822369),(577,10671546503),(579,131955220668463),(584,9298140877039728304144),(588,118209245339783),(589,9298140884736309698590),(591,12322780866295170981919),(593,1116992773615968284),(596,1630431715351429187),(601,9298212957725321977899),(604,94569275457552),(610,126454441640038),(635,92369581219870),(636,102814941413406),(639,8855148803289835233310),(649,136900741677086),(651,62265546463902608049389646),(652,131952939434096),(653,126457662529632),(654,1711436585998639196),(656,3514655),(657,3547451),(658,1711436585461702748),(659,932341340804661275),(666,35667481079691966308540478),(667,138549069578364),(668,118211594018951),(672,11745468582),(673,3383607),(678,3547447),(679,138554640253160),(685,80273610948675),(698,3481935),(699,3514703),(700,87421711663243),(701,96217939026059),(702,83570534989848),(703,5866749241205663326232),(704,94569275523096),(706,128654404550762),(708,3514715),(710,80273610948709),(713,113261241761870),(714,128658296397871),(718,711649014735487006),(719,1035908187906162790),(720,126456051982451),(721,981897975645864011),(722,126455381295206),(723,132506722099345),(724,3449191),(726,138555110105305),(728,128656685785135),(730,3416427),(732,2974043),(735,932347937874485393),(738,87421711753363),(739,837756402579284026),(740,131957100232815),(742,96217939001489),(743,1053929184693141601),(745,3416435),(746,3449203),(749,1080944184179867760),(752,113811198918795),(753,87421711687819),(756,702641815480746012),(757,1116972981198831736),(762,11745443855),(764,1414193508872806426),(768,1053922586415644778),(770,34155733486843123370377230),(775,86871888756833),(793,684627416971264024),(828,10604478608),(843,119858311528538),(846,774711505354686561),(848,927821796849270862),(851,981864992377716826),(853,927827295346630734),(854,9298140881440928964701),(856,11275575435),(857,10670530575),(859,1080949682677350497),(862,138550009200764),(866,119858043002970),(867,1040450275608486038),(871,92369514070040),(873,113810125070475),(880,111611101716619),(883,4868288383326301785067632783458366),(891,5608467803127399104609),(964,131956831797359),(981,118208171548814),(982,8855148803293056737310),(983,3481959),(989,977397681265098894),(992,116562259992721),(996,113810125037703),(1011,118208171557017),(1014,113811198828698),(1019,86871955701790),(1020,3514721),(1021,3449143),(1027,1134987379708313724),(1028,80273610948704),(1029,837749804301860922),(1030,6862904954082770862138),(1042,716150962276384814),(1043,118211795427475),(1045,819735405792378934),(1048,3547439),(1051,13872496542762679066649),(1052,113811198918815),(1054,11275305056),(1055,1080977170870689822),(1056,87421510426771),(1061,136351656632416),(1064,120410952949907),(1071,1085494517078286505),(1074,1080992564033478686),(1075,1035941174596984862),(1076,1053955573106466846),(1082,8633787858466026315806),(1089,128654538301536),(1092,990879339733221515),(1093,136351657074840),(1097,1135039612953886892),(1101,3121515),(1105,3121529),(1115,747749033136291575730863915022),(1127,113810125013127),(1128,1058466322848465038),(1129,1085497266394464400),(1133,111829992263922432835280951),(1143,3481963),(1145,11745468558),(1151,132506722107501),(1160,1040449725315760270),(1162,118211594494102),(1173,87421510361227),(1182,309520677191744295698673778750),(1183,127007620407462),(1186,13356005721448725102666),(1189,1040449725517127830),(1192,113810125013137),(1205,932356186828890247),(1219,1040450275608510671),(1235,10671472663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb6a184c0b5072d 0xaf419d85d504ce 0x9c05082d70b42 0x6ec13f80410582) (w 0xcdc18581fb04b2 0xf6c0f74267802a 0xedc1d2815d0d26 0x1eb427f868b04d6)) (q (w 0x1a3430586870d1e 0x4c43ab41ef8cf6 0x1534022426b8c4e 0x9f4311438d865e) (w 0x9f41c6801684fb 0xc8419285c303de 0xddc00185c902e2 0x7ec1338005049e))) (q (q (w 0xc0405282c1004e 0xc2c19b83330082 0x96400a81bb04fe 0x7c0f241bb86d2) (w 0x6ec19b80970b3a 0x73a0f7c259002a 0x9741af41cf852e 0xc0414f849b03f7)) (q (w 0x16243428687066e 0x19ec34584b706b6 0x96410081bb0082 0x97600a82c1004e) (w 0x1ac00184ff0541 0xb04013805300ee 0xa86022800284cf 0x12240f1867d033e)))) (q (q (q (w 0x7bc133825d10ea 0x153404b8301014a 0x12dc19d85d5065e 0x804020867b0d16) (w 0x7be160802704b2 0xa8212ec93d09f1 0x97414682db024a 0x21d424481e30cfa)) (q (w 0xcbc2a686850602 0x9c25b833b0baa 0x9342ce425d8582 0x97417e81ab0352) (w 0x294100868b03de 0x5419b8333012e 0x10433d81bb04b2 0x24fc0a841ef8d0e))) (q (q (w 0xccc02180a10866 0x65c19740a1866e 0x65e106817a82a3 0x9c10b815302a2) (w 0xa440b841518582 0x140638151024a 0xbf40d488650142 0x10433d8097014a)) (q (w 0xcdc199804304b2 0x662021c01503de 0x940c18171024a 0x9fc16b83cf054e) (w 0x10404b81ef0086 0x96400a83370666 0x1dc14b85e08087 0x54613f8171024b))))) (q (q (q (q (w 0xa9c0a8812502ed 0xcdc12c8041004a 0x5460dd80150666 0xb6a0bbc077039d) (w 0x11e08580470072 0x45c1b0818d0885 0x5c02380dd063a 0xb52085c2c1004e)) (q (w 0x14842c4810b007e 0x5dc001859506b6 0xc0405282c1004e 0x9c419383290086) (w 0x16840dd8333066e 0x9fc00a815105ae 0x11ea085c04104b2 0x202c1d2833b03c6))) (q (q (w 0x25ac30081ed0b3e 0xc041608027002e 0x9fc0a882d70b42 0x9c412982a50082) (w 0x96400a8333066e 0x42e0dd80970216 0x2d408bc2270429 0x1344106833082ef)) (q (w 0x7b42cf83a506ea 0x31c300814b029a 0xc04160802702ee 0xb5c2d080970086) (w 0x96413f801502a2 0x11a0bbc10b0082 0x1940fd404781ea 0x11c33c831d08ce)))) (q (q (q (w 0x9c1ad858909a2 0x67c00185950582 0xb5c2d0810b02ee 0x9fc194832702a2) (w 0xc04160802704e2 0x6ec19b83330082 0x11e0218259002a 0x3d63bb84b30481)) (q (w 0x1834312805b0c59 0x42e30a86170c42 0x75c3aa80c50df5 0x42c098805501ea) (w 0x1724197883104d6 0x1f0414f81250006 0x6ec160802705ba 0xbf40d5804304b2))) (q (q (w 0x5c00a8337008e 0x11413e40558082 0xcbc2a681250006 0x1161608027057a) (w 0xa7401e802d04a9 0x114016c065049e 0xccc052805504ca 0x6ac02182590376)) (q (w 0x5419b804705fa 0x5c04b8005018e 0x1f04016403d8082 0x116093839e805b) (w 0xf4258820d03b5 0x31c00b802d05f6 0xcdc0208097000a 0xb600a804705fa)))))) (q (q (q (q (q (w 0x10c04b830901c1 0xb6201ec015005a 0xbf401e87c1066e 0x202a021c015008e) (w 0x167c01a819305f6 0x10c029801f0c02 0x25c16080270006 0xbf401680a104b2)) (q (w 0x10400b8015008e 0x7c03881e4803f 0x9640dd802d007a 0x38a00fc015066e) (w 0x30c00f402d866e 0xc1c194804e806b 0x1bc08c81d50556 0x52c0a68809003e))) (q (q (w 0x78c179403d812e 0xb04013880b0676 0x3bc059869c8087 0x10c26e8121061a) (w 0x53440480a5007a 0x5c0ae84550296 0x25c10e8003006a 0xf61608027003e)) (q (w 0xa341b583650d4d 0xc0406c811905b6 0x1802021c01f012e 0x14c45b80478576) (w 0x20c41d880430242 0x202c1ad832f0b12 0x5c0ae845505f6 0x25c10e8003006a)))) (q (q (q (w 0xf41608027003e 0x10e0ea8014807b 0x167c027c1710029 0x7c10e8035007a) (w 0x10ba01ec097028e 0x12dc00a859f05fa 0x8740a3803d096a 0xd400b801f012e)) (q (w 0x32201ec01f0906 0x7c01e8035005a 0x1eea00fc01f07a6 0x86a016c33506a2) (w 0x3201ac2bb075e 0x10400280c7045a 0x39416686a6800b 0x89c405828905da))) (q (q (w 0x167415b800308ae 0x12c4350858d0ab6 0x104415820d0bd6 0x156116824a807b) (w 0x1405280b50079 0x8b4202400580aa 0x1602080050196 0xb5c2d284550719)) (q (w 0xd2c21d83fd0196 0x294020800902d2 0x19605a814c807b 0x154001822d0079) (w 0xb32002c2b7000a 0x56c0e2403d837e 0x70445b80df03a6 0xc0c9805904c2))))) (q (q (q (q (w 0x148c07e8743007a 0xcbc2c485ed1062 0x1c8c30f835b064a 0x10fc0d482f905a6) (w 0x1c3c1048275034e 0x2e406987550ea2 0xf612980410dca 0x199202cc1e30599)) (q (w 0x1641a9403d807a 0x1b9405c80fd0e86 0x78c1a940598082 0x2e402c875d053e) (w 0x34c00180410dca 0x17b41ad85890eaa 0x220c1978523064a 0x10437280b901a6))) (q (q (w 0x8c40a7827480b3 0x16602c8665045a 0x83a04bc22d0609 0x1b411588d3007a) (w 0x23cc15a829b00fe 0x164020883d04ea 0x1bec02c8097034a 0x168c4288014807b)) (q (w 0x1e403681611012 0xd6c2bb805300e6 0x1bec0698755088a 0x269c0fb40598e46) (w 0xcec3fd81cd02a6 0xf40698757088a 0x10437287550df6 0x1d5c03f805880e7)))) (q (q (q (w 0x16606a803d00e6 0xdcc404857b0cc9 0x12643a181d103be 0x1bec25a884b059a) (w 0x104372801501f2 0x168c412891080e7 0x884039828d0526 0xb3414f874300be)) (q (w 0x212c25a82ef002a 0x10437281b70eaa 0x82c047405980b2 0x36c1cc405f841a) (w 0x16402f868680e7 0x23e0e388f280bf 0x9cc17d822d0209 0x28611780411096))) (q (q (w 0x168c18883770299 0xf344a28341051a 0x840b680a10746 0x5405282cd011e) (w 0x1d742a0815303ee 0xcfc2da833b0ff6 0x17c4258275045e 0x1043728059047e)) (q (w 0xa043aa8757088a 0x8fc13a822f0eba 0x1d543ab86e500b2 0x8602f875b0082) (w 0x82402c81170d0d 0x8601081a50042 0x4a202fc22904f1 0x1d0c233803308c6))))))) (q (q (q (q (q (q (w 0x36c14181e3059a 0x8fc42580550cca 0x16434380410dca 0xad441e84e10df6) (w 0x9d40d781c902a6 0xce010805f034a 0x6bc01984790515 0x69415a827508de)) (q (w 0x86020802100be 0xc7a019c22d0321 0x1bcc17d82470492 0xcec00c85d50326) (w 0x12c411e8249048a 0x1b0a02cc1b70346 0x134438e805900be 0xa1c1f540598802))) (q (q (w 0xfcc0f882fb04fe 0x1c6c0be871d0802 0x64c00c405980b2 0x92412280ff0346) (w 0x1b1a047c6f301a6 0x122050c987003e 0x1972024c3470176 0x19fc01080970256)) (q (w 0x126174870b0092 0x15dc0c585f50595 0x113c05ac35b0032 0x2e404780490e12) (w 0x90c02c86f301a6 0x1262008249048a 0x91412180b90169 0x15202cc44f0492)))) (q (q (q (w 0x4bc31d40b58412 0x3161d681748187 0x31e123824911b5 0x32622b8181093d) (w 0x32e123824506dd 0x32612282430191 0x12406ac2bb0e29 0x3861bc870e81bf)) (q (w 0x136438e870d06be 0x31c2eb8589099a 0x12438a8247048a 0x1bca06fc0df096a) (w 0x1c5406f80e389b6 0x91413d40498092 0x149c33f40df848e 0x1c3407ac0cb06ca))) (q (q (w 0x114c052870909b2 0x15342c4833f03ea 0x31c2ec85d70ba6 0x1c4c25b8247048a) (w 0x3f607180490576 0x3d6123824501e9 0x5741e387af06c5 0x3f4361845501ff)) (q (w 0x1c4c25b82490486 0x34c07140fd8092 0x17e02f80fd81fa 0x17c37980d300b1) (w 0x11ba02cc0fd0e2a 0xf0420483db0842 0xcec1b185a911de 0x9141218059004e))))) (q (q (q (q (w 0x1c5422684b70492 0x166024871301fa 0x164361823d01fd 0x12dc07e8715089a) (w 0x92412180490e26 0x2514268871c8093 0x17e1b188ef00b3 0x92412282fb096a)) (q (w 0x12438b844b047a 0x3f426d871481fb 0x1acc1b240fd8d86 0x15d42c4867f0596) (w 0x90c1b1835b0192 0x112c3868247048a 0x1c34070832a8193 0xaec166871d0e2a))) (q (q (w 0x1bcc1238249053e 0x38636180fd096a 0x1b0c11e82cd0191 0x32607080490e2e) (w 0x32407fc3a9018d 0x1b0c225823d01c2 0x3f437980490e2e 0x112c11e80fe8193)) (q (w 0x1bcc02487170d86 0x24f438640e181fa 0x91414f84d90e3a 0x1b0c225823d048e) (w 0x1c5407080490e2e 0x42e38780fd011e 0x2841a78149085d 0x11425a817b0e16)))) (q (q (q (w 0x3f40f8810d0216 0x1c3a085c0c90e12 0x1c2c05083570186 0x7c402284b10e36) (w 0x19fc064870901fa 0x38406a40458216 0x11607e8045011e 0xb3438683ab0195)) (q (w 0x1c4c22382fb0de6 0xb0401380490e2e 0x5cc05d855a811f 0x642c4871501ea) (w 0x62c166870d06b6 0x3e40c781cb0de6 0x914047867f00fe 0x1c4c22380450492))) (q (q (w 0xb0401380490e2e 0x4ec00c408f8e16 0x77426d87150952 0x23bc1e0848907c2) (w 0xcec1b185a90baa 0x92412282430422 0x6dc12380010e22 0x12438b8447008a)) (q (w 0x1bca000c2c1004e 0x9c047800101fe 0x1c5c38984470582 0x34c07f40018092) (w 0x118415d84a88033 0x15d447783c10586 0x90c19d83630b52 0x43848249048a)))))) (q (q (q (q (q (w 0x1c4c223801901a6 0x9e37980490e2e 0x14c23081a10951 0xf1c16582c302a6) (w 0x16a42ba88ef0782 0x914121833b06c6 0x1c4c22380450492 0x438480490e2e)) (q (w 0x11407c823f004e 0x1bca000c70b004e 0xaea013c0d3012a 0x111438a85d7018e) (w 0x12438b802706b6 0xd6c222871501c6 0x23e01380490e2e 0x136c38a844500bd))) (q (q (w 0x12438b8249048a 0x2444385405f804e 0x11400080770546 0x19fc060870a80ef) (w 0x2344386835d01ea 0x91c124807d04d2 0x1dc2ad407d8e2a 0x78c222871500fa)) (q (w 0x1c5c02f86f30032 0x162400080450092 0x4bc33f405f811e 0xb405d863b0e1e) (w 0x438580a101ee 0x185c098870e8003 0x403f80710cfe 0x1c52000c05f008a)))) (q (q (q (w 0xd8c477824900b2 0x112400c86f3004e 0x12438b80010e12 0x6437984db048a) (w 0x1c5c00087090892 0x6615d80018092 0x23bc4a2829f0e39 0x6438a844506c6)) (q (w 0x1c5c12482450002 0x37a000c0270092 0x1c7438689450b72 0xaec14f82cd0e2a) (w 0x12438b8249048a 0x63878001096a 0x600080410db9 0x66232825b03cd))) (q (q (w 0x1d5a013c84b0209 0xb6347864b025e 0x19b4347812b0ead 0x12607d80f3008b) (w 0x7aa02cc6b70ead 0x17e26e82cd0082 0xb404e809f0089 0x1cec189805f0092)) (q (w 0xb4428873a805b 0x12d41ab8232805b 0x189a022c10d02f6 0x1d5c336813712a2) (w 0x12642080eb0156 0xb8a02fc2bb0339 0xaec1ad82570aee 0x26c3a4805f0682))))) (q (q (q (q (w 0xb61118729005a 0xc0b381370c4d 0x1140168399090e 0x2ac09180530e76) (w 0x1c158870101b2 0x1bac42080eb0cda 0x88c02487570082 0x164232873a805b)) (q (w 0x88c0e0402d805a 0x16611181f68093 0xe8202fc22303f1 0x88c18d40778446) (w 0x23e111832480fb 0x14d204ac2230659 0x88c197409d8446 0x286111835a813f))) (q (q (w 0x102a001c2230005 0x409e40ab8446 0x30e11182e08183 0xeca063c2230791) (w 0x88c37340c98446 0x34e11183928197 0xa3a06ac223043d 0x88c04840df8446)) (q (w 0x411182888123 0x4111805a81c3 0x16e111837c8003 0x50a071c22305d9) (w 0x43406e40eb8446 0x3ce02082ea81bb 0x8d2017c02f01ad 0x8643284097812e)))) (q (q (q (w 0x1a543ae8537025e 0x3d615d85b081af 0x3ee16e88ff0629 0xfb412f84130715) (w 0x1924323820f030e 0x115c22784530006 0x11cc0c3820e81fb 0xc540c388fe81ff)) (q (w 0x17b418c82dd041e 0x3f4050808f0ff2 0x193c258809d0c96 0x19443208379002e) (w 0x42e0b1816a820b 0x45e036807f0c31 0xa54369845b0439 0x12e208cc1170c32))) (q (q (w 0x114c0738165045a 0x4e4066823b0232 0x1560bf80548233 0x19a433580890241) (w 0x334227845300aa 0x15608c806d026a 0xed44a880250439 0x22606686ab052a)) (q (w 0x9404181070235 0x83a00dc06d0036 0x6c0af817f02ea 0x154044806d0082) (w 0x73200dc0cd0232 0x15600d8139022e 0x10dc42f846504d9 0x3fc0e6824b0216)))))))) (q (q (q (q (q (q (q (w 0x39c3138411018a 0x113c22984490c4a 0x8ec02080550582 0x4e4066801b0786) (w 0x98c20b825e8037 0x1c441f886710d2 0x1560e681c900d2 0x1a6433816509ed)) (q (w 0x5b40b2815f0495 0x2260348071019a 0x1a3c17b805d01fd 0x2242628201088e) (w 0xe0c020805500d2 0x4bc066801b072e 0x118c1a480568037 0x1a34340868f098a))) (q (q (w 0x115c0d180cd072e 0x15600184550896 0xe5418b88a3106d 0xee4210872f0e5a) (w 0x61c0bf825f0692 0x15e02080cd041e 0xfca02ec20b03fd 0x8c402e820f00ae)) (q (w 0x15e02080cd045a 0x1b4c4a884830bb5 0x115c02b8729005a 0x21a016c0030896) (w 0x1bc01b82f7020e 0x115c01687890e4a 0x142016c00308aa 0x6540ac80870312)))) (q (q (q (w 0x1adc335806f05ee 0x10400b802d0d56 0x115c0d18135019a 0x6c02a80030896) (w 0x10c091402d825e 0xde066823b0da6 0x44021c4650029 0x1864369803700f6)) (q (w 0x115c02a802d0476 0x4e4097801b0006 0x10c319401b819a 0x13a016c6d30036) (w 0xb42e2859f028e 0xc22a86d30082 0xb424188ce805b 0x8740128206805b))) (q (q (w 0xb403f82950246 0x108c36740258da6 0x115c22980030c8e 0x145c091402d8c7a) (w 0x47400184570af2 0xe6a016c02d016a 0xde05a800308ae 0x192432380c501f9)) (q (w 0x115c22784530006 0xdc2bf863d0c96 0x10400d8025005a 0x8b410484b8804b) (w 0xcc01283970262 0x1872012c025072e 0xaec0f180b709b2 0x45c479402d8c5a))))) (q (q (q (q (w 0xb431281a3089e 0xb611786090c56 0x68c22788390cbd 0x7f40de80028067) (w 0x148c0df80bd006f 0xb9c2f380438a9a 0x19ac15d81e3092e 0x4dc33886730066)) (q (w 0xf6c1f181af005a 0xaac117829b044a 0x10400b84f5041a 0x94307823b0412) (w 0x1fb40e18370805b 0xc30c87c9052a 0x8ec313844b0892 0xce01680250c1e))) (q (q (w 0xc32f807f0259 0x4dc336844b0892 0x183c11d802d0066 0x78c0b74025804a) (w 0xce25a8366805b 0x1fda027c0fd055d 0x4bc00d805180ee 0xb3424d40558902)) (q (w 0x6e4340817b013a 0x15e097868f002e 0xb3421380fb0851 0x15c2c785ed07b6) (w 0x8c43fb808f0192 0x120416381b900aa 0x5c097817b0036 0x8b444940558082)))) (q (q (q (w 0xd3406440578576 0x62034c62b00bb 0x15c1ed806900ba 0x5ec09c801b01e6) (w 0xbec0208017025e 0x119c065405780aa 0x2742ed405d8806 0x10942f1825b0d42)) (q (w 0x1a9a034c4650632 0x178c12d880706f2 0x18aa03fc4650922 0x1fc034834d0032) (w 0x4d409c805700ba 0x6c047858f00aa 0x10400b812f02f6 0x214421a4057859a))) (q (q (w 0xa7c02b405d84b6 0xdec1a680de80af 0x125c06f40698c56 0x178c00c8807069a) (w 0x1194118806904b6 0x4e400d8041002e 0xe62034c05700aa 0x7d4052811f01b2)) (q (w 0x19cc2a684d10cb6 0x100c3388077013e 0x6c02a805700d2 0x5c097817b026a) (w 0x57402c40558082 0x244404f86690a9a 0x17a41da86e10006 0x96c4a880a50176)))))) (q (q (q (q (q (w 0x6c1c1823b00de 0x5c097817b026a 0xd202bc0550082 0x1f40b8849503b2) (w 0x7c1a680e3012a 0x202c10e8147014a 0x16fc12d89510032 0x6636984650082)) (q (w 0x4600881d5119d 0x6c23286d30032 0x5c097817b0272 0x14418840198082) (w 0x1a3c06384c51296 0x6c06483db0b4e 0x4bc0dc839702f6 0x15402b8019058e))) (q (q (w 0x1a3a00fc041002e 0x32406383db0b4e 0x1ac07b868b00a3 0xe5c0bd801b003e) (w 0x64163812f0372 0x10400b805500ae 0x1640a98156803f 0x1442a683db098a)) (q (w 0x7c052809f0192 0x6e41cb817b0036 0x15c00c82c7025e 0x66020801700aa) (w 0x7e240822d0a25 0x8d2028c019025e 0xa7c01881b3020e 0x48406c820b0732)))) (q (q (q (w 0x156108806f04b6 0x8ec23286d30021 0x6c4406865a8023 0x1bc12d80550242) (w 0x10400b80510022 0x6409a81390036 0x196c112869c8023 0x89c1c840518416)) (q (w 0x82c09a8051045a 0x12d407140518032 0x5540d680c080ab 0xc5402c804902b6) (w 0x20c42a680e90426 0x27c03e80e10bda 0x226c09f4049811e 0xaec28c86010a4a))) (q (q (w 0x1a9c03f80490172 0x8c44038055059a 0x173405280530006 0x82c116811f0242) (w 0x96c23285e30b1a 0x1fc0f9860080af 0xa7c15d8519100e 0x119435384b50172)) (q (w 0x18041cc82ba80b3 0x96c0208017061e 0x2842c485e308ca 0x133430040698036) (w 0x8c403f406b846e 0x3c4353805900d2 0x178c2c9805701b2 0x10400b8465045a))))) (q (q (q (q (w 0x96c00881390036 0x15e00c80510416 0x74067808b0571 0x17a400180bb0092) (w 0x19cc233805300da 0x6cc11780310096 0x5c047858f05ea 0x82c12d801b0082)) (q (w 0x198c333801900a2 0x6e02b813500ba 0x14c14f84670c09 0x2ec11981230686) (w 0x7414285e8803b 0xaec336866b0526 0x198c00d84b50172 0x82c02b86ab00ba))) (q (q (w 0x4d4020801704b6 0x752008c0110032 0x12e200dc1230af2 0x4411d822d0416) (w 0x6400f81390032 0x8b40f08011825e 0x10444540198902 0x7e0d1857c803b)) (q (w 0x18f2024c30101a5 0x5fc027801f07aa 0x89c31c85810152 0x6400e80110082) (w 0x5ba00ec3970902 0x194407281e306f2 0x7411382310c72 0x120431880190c9e)))) (q (q (q (w 0x1d43208041002e 0x2c11d40198022 0x194435680aa8017 0x76012864f0462) (w 0x44437b820b0d61 0x6c2328075003a 0x64008800b05fe 0x44102800a803b)) (q (w 0x1b4c03d86f6803f 0x222404983388097 0x1bdc12b8039007e 0xd0c2bb80230592) (w 0x5ec14f81050142 0x18f401582e5003e 0x6c029801d0096 0x119417f80250c0e))) (q (q (w 0x1d400c810d0016 0x2e02080170022 0x2022008c4650405 0x11943698113119e) (w 0x6e088829e8033 0x1d5401e82390ead 0x44415d401d8df6 0xc00d875d003a)) (q (w 0x3b4404814100f2 0x187c23280ef01e2 0x2c00c87230022 0x7e02a82ba8037) (w 0x10400b86fb003a 0x1d7405280110c3e 0x15ec00184570462 0x1c8c00d811f0226))))))) (q (q (q (q (q (q (w 0x46113800b0032 0xf64216892b1011 0x8200cc25b0422 0x614018401b822a) (w 0x96c03081210076 0x4433281330c3e 0x4a00ec00b0c86 0x115c1cc82bb053e)) (q (w 0x254403687230006 0x28c00e81130246 0x187c17880190df6 0x5c00886650266) (w 0x4600586430082 0x108a00cc4d90c01 0x111c391875300e2 0x2b41f4401d8892))) (q (q (w 0x741de83a704ee 0x177424282e7058a 0x7d42a285430ba6 0xaec24b80e303c6) (w 0xacc3ad82310eba 0x1bec20081790416 0x83a00ec02109b6 0x82011c0410212)) (q (w 0x7401140218576 0xe5c1c18687014e 0x2c3218041002e 0x2c191401d8022) (w 0x42a787568047 0x89c11886fb0eba 0xc0c3820b0566 0x1d5434387510d52)))) (q (q (q (w 0x440058041002e 0x1d4a015c023003a 0x115c22a872302ae 0x89c37d401f803e) (w 0xac0c3817f003e 0x5c34380a70046 0x4400586430082 0x441c1801d0006)) (q (w 0x19cc048866c8017 0x76104800a8023 0x35a00fc22d0d79 0xde419140238462) (w 0x8e00e80230d8a 0xb142ef83850031 0x83416f833100ee 0x78c1ce84b50012))) (q (q (w 0x7c1c88275059a 0x8c411686b104c6 0x2c02080170046 0x2d401b4019803a) (w 0x43c2a6852300be 0x2ac28e816f0bee 0x10400b84b503c6 0x43c2a681f48047)) (q (w 0xb7c28e816f0bee 0xe4416681e3041a 0x8c411684f7003e 0x7402080170016) (w 0xb415d402b8032 0xb7c28c80eb0c02 0x241068169000a 0xa002c39101ca))))) (q (q (q (q (w 0xaec04b85850326 0x2fc2c585230bf2 0x261c880e5068a 0x16b416f80230435) (w 0x24180833d06ae 0x7c1fe8391000a 0x1ac413186c503d2 0xac118822d09ee)) (q (w 0x2c02080170032 0xfea002c227003a 0x1172004c2f506b2 0xc391875500e2) (w 0x662258449088a 0x3543478463071d 0xb342e7868501d6 0x194c1c085c70576))) (q (q (w 0x147402185f6803f 0xe0400f805b03c6 0x8940da85370b8e 0x240bd8693045e) (w 0x10400b8209041a 0x1432986870016 0x1400e8008803f 0x8e2e78754803b)) (q (w 0x15340e4815300bd 0xdfc04f8003021e 0x197c0f1844f06a6 0x5c25a812b0b8e) (w 0xb4c039402b8082 0x8c01586650df6 0x532015c041002e 0xc00d8355104e)))) (q (q (q (w 0x36c1cc84570a36 0x6e33286fb0e46 0x66c0e48029054d 0xa602084570006) (w 0xa41cc84d901b9 0x6c09585c70cbe 0x11c4237808d06a2 0x7c00584630056)) (q (w 0x6bc1128041002e 0x6e00e8005036a 0x2c095820d0021 0x74117801f000a) (w 0x641cc40118036 0x19943ab86fb01b6 0x74112801b0022 0x7c0028041002e))) (q (q (w 0xacc00082988023 0x5c117820d0a6e 0x1bec3a886a90082 0x440108003003e) (w 0x22000c00b000a 0x2c00080098412 0xb342334001800a 0x600087568033)) (q (w 0x6e020820d0945 0x8c00d801901d5 0x2c11785370576 0x4004812b0cda) (w 0x4400f80050016 0x6611280088003 0x6002800b0002 0x68c16680dd015d)))))) (q (q (q (q (q (w 0x194041806300a6 0xab441380a501a2 0x8c23880b9011a 0x7c02080170576) (w 0x2c00080190022 0x140da81b3035e 0x6002800b0012 0x433c820904c5)) (q (w 0x341dd40058016 0x19e41168405000a 0xe62000c00b0002 0x13442cf880b08aa) (w 0xc020814702e2 0x26104800e800b 0x1eac01f87c90009 0x202002c7e701b2))) (q (q (w 0xfc0048005080a 0x5c11787e70f56 0xa7c00580010082 0x2d42678102800b) (w 0x1407c822f0012 0x43f387ab007e 0x78c03540058016 0x24405829f096a)) (q (w 0x96c114822f0006 0x10400b800502ce 0x3643d5803f0166 0x1600580010fce) (w 0x2842c4830f008d 0xb3434b8379032e 0x1a84403814b1012 0x36401f810d0012)))) (q (q (q (w 0x1bc07a825b0fce 0x2cc0b380030f56 0x1341c38012801b 0xaec233808f0686) (w 0x53442880450466 0x3411281b3045a 0x96c3f3803f01ea 0x59c00187ab00de)) (q (w 0x894081400d8166 0xfc0338007045a 0x1e20287ab0fce 0x12ac0b480490435) (w 0x1a5c0128379041a 0x5140a58809059a 0xfc0048147100e 0xab43f380d90f56))) (q (q (w 0x1400380b3001a 0x10400b800b0002 0x5242a080808013 0x16b40428035079a) (w 0x264119834106ae 0x1c004814d0622 0xfc0208017001a 0xab400287e70f56)) (q (w 0x1e00580010166 0x2616882cf057d 0x121c013808f0161 0x20402682dd011a) (w 0xd0c23380410006 0xcc1f1842c801b 0x3413781c902a6 0x6d40d781b30012))))) (q (q (q (w 0x12d406c87ab007e 0x82400783d9041a 0xcf40208017000e 0x245441382550682) (w 0x1f9c04d83890166 0x2144002800b0b8a 0x228c16240098002 0xcf440483430606)) (q (w 0x115c350400d8166 0x59c03780c30006 0xaa4128802f1012 0xfc05986a7001a) (w 0x3c411a4003892e 0x17ac0a680030202 0xfc1068009100e 0x2c00087e70f56))) (q (w 0x5c00384b5000a 0xdb429c40038082 0xc08887ab0fce 0x2c00087ab000e) (w 0x2a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h88 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u96 (R u92 Z1426 92) 96),Z2700,Z3884⟩,⟨Z349,(R u98 Z1836 98),Z2926,Z3969⟩,⟨Z660,Z2064,(R u63 (R Z3247 u61 61) 63),Z4061⟩,⟨(R u82 Z999 82),Z2345,Z3733,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u125 Z1492 125),Z2753,Z3910⟩,⟨(R (R Z509 u66 66) u90 90),Z1893,Z2977,Z3994⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z2125 34),Z3337,Z4104⟩,⟨Z1064,Z2456,Z3773,Z1064⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1573 63),(R Z2804 u114 114),Z3930⟩,⟨Z556,Z1958,(R Z3093 u28 28),Z4018⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2222 u111 111) u123 123),Z3543,(R Z4123 u43 43)⟩,⟨Z1153,Z2615,Z3823,Z1153⟩⟩,⟨⟨Z328,Z1777,Z2871,(R Z3950 u43 43)⟩,⟨Z628,Z2016,Z3177,(R Z4039 u43 43)⟩,⟨Z948,(R Z2299 u61 61),Z3633,Z4149⟩,⟨Z1247,Z2654,Z3860,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 (R u92 Z1437 92) 96),(R Z2721 u61 61),Z3896⟩,⟨(R (R Z404 u80 80) u88 88),(R u98 Z1840 98),(R Z2938 u61 61),Z3973⟩,⟨(R u94 Z707 94),(R Z2088 u43 43),(R u63 Z3269 63),Z4079⟩,⟨(R u82 Z1012 82),(R Z2378 u112 112),Z3739,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u94 Z1530 94) 96),Z2761,Z3915⟩,⟨Z529,(R u34 Z1910 34),(R (R Z3016 u90 90) u114 114),(R Z3999 u112 112)⟩,⟨(R u16 Z779 16),(R u98 Z2152 98),Z3467,Z4110⟩,⟨(R u18 Z1077 18),Z2512,Z3787,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z2814 63),Z3935⟩,⟨Z562,Z1983,(R (R Z3118 u123 123) u128 128),Z4024⟩,⟨(R u18 (R Z900 u2 2) 18),Z2240,Z3577,Z4129⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2624,Z3829,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1791,Z2883,Z3955⟩,⟨Z638,Z2025,(R (R Z3201 u30 30) u61 61),Z4045⟩,⟨Z960,(R u125 Z2319 125),Z3641,Z4156⟩,⟨(R Z1282 u90 90),Z2670,Z3866,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1447,(R u125 Z2731 125),Z3900⟩,⟨(R u1 Z426 1),Z1855,(R u125 Z2957 125),Z3978⟩,⟨(R u16 Z726 16),Z2102,Z3318,Z4087⟩,⟨Z1037,(R u63 Z2392 63),Z3759,Z1037⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u94 Z1542 94) 96),Z2776,Z3919⟩,⟨Z544,(R u98 Z1937 98),(R u63 Z3025 63),Z4008⟩,⟨(R u16 Z786 16),Z2198,Z3496,(R Z4114 u43 43)⟩,⟨(R u82 Z1108 82),(R (R Z2538 u97 97) u114 114),Z3799,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1736 98),(R u63 Z2821 63),Z3939⟩,⟨(R u92 Z599 92),Z1997,(R u127 (R u125 Z3154 125) 127),Z4029⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u90 90) u114 114),Z2253,Z3591,(R Z4133 u112 112)⟩,⟨Z1186,(R (R Z2642 u119 119) u123 123),Z3833,Z1186⟩⟩,⟨⟨Z336,Z1799,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3959⟩,⟨Z648,Z2041,(R u63 Z3235 63),Z4049⟩,⟨Z964,(R Z2324 u111 111),Z3680,Z4161⟩,⟨Z1341,Z2679,Z3875,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1471 u30 30) u61 61),(R u125 Z2743 125),Z3906⟩,⟨(R u65 Z449 65),Z1880,Z2968,Z3982⟩,⟨Z761,(R Z2115 u97 97),Z3327,Z4097⟩,⟨Z1052,Z2440,Z3763,Z1052⟩⟩,⟨⟨(R u65 Z221 65),(R u63 Z1568 63),Z2783,Z3924⟩,⟨Z550,(R u98 Z1948 98),Z3071,Z4013⟩,⟨(R u16 Z795 16),(R (R Z2217 u111 111) u123 123),Z3536,(R Z4119 u43 43)⟩,⟨Z1132,(R u34 (R u18 Z2560 18) 34),Z3806,Z1132⟩⟩,⟨⟨Z310,Z1752,Z2859,Z3944⟩,⟨Z618,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z4033⟩,⟨Z926,(R Z2275 u112 112),Z3596,(R Z4138 u112 112)⟩,⟨Z1235,(R (R Z2646 u119 119) u123 123),Z3841,Z1235⟩⟩,⟨⟨Z343,(R u98 Z1826 98),Z2914,Z3963⟩,⟨Z656,Z2053,(R u63 Z3243 63),Z4055⟩,⟨Z970,Z2332,Z3697,Z4165⟩,⟨Z1367,Z2691,Z3880,Z1367⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 (R u92 Z1427 92) 96),Z2704,Z3885⟩,⟨(R (R Z400 u80 80) u88 88),(R u98 Z1837 98),(R Z2933 u61 61),(R Z3970 u43 43)⟩,⟨Z669,Z2070,(R u63 Z3265 63),Z4062⟩,⟨(R u82 Z1000 82),Z2362,Z3735,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u125 Z1493 125),Z2755,Z3912⟩,⟨(R (R Z510 u66 66) u90 90),Z1894,Z2978,(R Z3995 u43 43)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z2134 34),Z3339,(R Z4105 u112 112)⟩,⟨Z1065,Z2488,Z3774,Z1065⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1663 1) 34),(R Z2805 u114 114),(R Z3931 u112 112)⟩,⟨Z557,Z1979,(R Z3094 u28 28),Z4020⟩,⟨(R u82 (R u65 Z862 65) 82),Z2223,Z3572,(R Z4124 u112 112)⟩,⟨Z1154,Z2616,Z3826,Z1154⟩⟩,⟨⟨Z329,Z1780,Z2872,Z3951⟩,⟨Z631,Z2019,(R Z3198 u61 61),Z4040⟩,⟨Z949,(R Z2300 u61 61),Z3635,Z4153⟩,⟨Z1248,Z2656,Z3861,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 (R u92 Z1438 92) 96),(R Z2722 u61 61),Z3897⟩,⟨(R (R Z405 u80 80) u88 88),(R u98 Z1841 98),(R u125 Z2943 125),Z3975⟩,⟨(R Z719 u80 80),Z2091,(R u63 Z3270 63),(R Z4081 u43 43)⟩,⟨Z1023,(R Z2379 u112 112),Z3741,Z1023⟩⟩,⟨⟨Z184,(R u94 Z1536 94),Z2762,Z3916⟩,⟨Z539,(R u34 Z1911 34),(R (R Z3017 u90 90) u114 114),(R Z4000 u112 112)⟩,⟨(R u16 Z781 16),(R u98 Z2154 98),Z3488,Z4111⟩,⟨(R u18 Z1083 18),Z2513,Z3789,(R u18 Z1083 18)⟩⟩,⟨⟨Z276,(R u34 Z1720 34),(R u63 Z2815 63),Z3936⟩,⟨Z564,Z1984,(R u127 (R u125 Z3151 125) 127),(R Z4025 u112 112)⟩,⟨(R u82 Z901 82),Z2241,Z3578,Z4130⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2630,Z3830,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1792,Z2884,Z3956⟩,⟨Z645,Z2028,(R u125 (R u94 Z3212 94) 125),Z4046⟩,⟨Z961,Z2320,Z3644,Z4157⟩,⟨(R Z1283 u90 90),Z2671,Z3868,(R Z1283 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1464,Z2733,Z3901⟩,⟨(R u65 Z434 65),Z1866,(R Z2962 u123 123),Z3979⟩,⟨(R u16 Z727 16),Z2103,Z3319,Z4091⟩,⟨Z1038,(R u63 Z2396 63),Z3760,Z1038⟩⟩,⟨⟨Z194,(R u94 Z1546 94),Z2779,Z3921⟩,⟨Z545,(R u98 Z1942 98),(R u63 Z3029 63),Z4010⟩,⟨(R u16 Z788 16),Z2200,Z3517,(R (R Z4115 u43 43) u112 112)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2539 u97 97) u114 114),Z3801,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z300,(R u98 Z1739 98),(R u63 Z2823 63),Z3940⟩,⟨(R u92 Z601 92),(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3161 125) 127),Z4030⟩,⟨Z917,Z2257,Z3593,(R Z4135 u112 112)⟩,⟨Z1188,(R Z2643 u119 119),Z3835,Z1188⟩⟩,⟨⟨Z340,(R u34 Z1801 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3960⟩,⟨Z651,Z2043,(R u63 Z3236 63),Z4051⟩,⟨Z966,Z2329,Z3682,Z4162⟩,⟨(R Z1363 u28 28),Z2680,Z3876,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1473 u61 61),(R u125 Z2744 125),(R Z3907 u43 43)⟩,⟨(R u65 Z450 65),Z1881,Z2969,Z3984⟩,⟨(R (R Z771 u80 80) u95 95),(R Z2116 u97 97),Z3328,Z4099⟩,⟨Z1053,Z2446,Z3764,Z1053⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1569 63),Z2793,Z3926⟩,⟨Z551,(R u98 Z1949 98),Z3074,Z4014⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2218 u111 111),Z3539,(R Z4120 u43 43)⟩,⟨Z1141,Z2594,Z3809,Z1141⟩⟩,⟨⟨Z314,Z1765,Z2860,Z3945⟩,⟨Z621,(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3165 125) 127),Z4034⟩,⟨Z934,Z2276,Z3613,(R Z4139 u112 112)⟩,⟨Z1236,Z2647,Z3854,Z1236⟩⟩,⟨⟨Z344,(R u98 Z1827 98),Z2915,Z3964⟩,⟨Z657,Z2056,(R u63 Z3244 63),(R Z4056 u112 112)⟩,⟨(R u18 Z971 18),Z2333,Z3703,Z4166⟩,⟨(R u92 Z1375 92),(R Z2696 u114 114),Z3881,(R u92 Z1375 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 Z1429 92),Z2706,Z3886⟩,⟨(R Z401 u80 80),(R u98 Z1838 98),(R Z2934 u61 61),Z3971⟩,⟨Z671,Z2083,(R u63 Z3266 63),Z4063⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2364,Z3737,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u94 Z1528 94) 96),Z2756,Z3913⟩,⟨Z512,(R Z1903 u97 97),Z2994,(R Z3996 u43 43)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2145 98),Z3341,Z4108⟩,⟨Z1074,Z2499,Z3784,Z1074⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z2808 63),Z3932⟩,⟨Z558,Z1980,(R Z3096 u28 28),Z4022⟩,⟨(R u82 (R u65 Z864 65) 82),Z2235,Z3574,Z4127⟩,⟨Z1155,Z2619,Z3827,Z1155⟩⟩,⟨⟨Z330,Z1789,Z2880,(R Z3952 u112 112)⟩,⟨Z634,Z2020,(R (R Z3199 u30 30) u61 61),(R Z4041 u112 112)⟩,⟨Z950,(R Z2302 u61 61),Z3637,Z4154⟩,⟨Z1251,Z2664,Z3863,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u92 Z1439 92) 96),(R Z2724 u61 61),Z3898⟩,⟨(R u1 Z417 1),Z1852,Z2946,Z3976⟩,⟨Z724,Z2093,(R u63 Z3272 63),Z4083⟩,⟨Z1025,(R u63 Z2385 63),Z3756,Z1025⟩⟩,⟨⟨Z185,(R u96 (R u94 Z1540 94) 96),Z2767,Z3917⟩,⟨Z542,(R u34 Z1922 34),(R u63 Z3019 63),Z4003⟩,⟨(R u16 Z782 16),(R u98 Z2157 98),Z3491,Z4112⟩,⟨(R u18 Z1089 18),Z2525,Z3792,(R u18 Z1089 18)⟩⟩,⟨⟨Z289,(R u34 (R Z1729 u2 2) 34),(R u63 Z2817 63),Z3937⟩,⟨Z565,Z1985,(R u127 (R u125 Z3152 125) 127),Z4026⟩,⟨(R u82 Z902 82),Z2242,Z3579,Z4131⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2636,Z3831,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z334,(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨Z646,Z2031,(R u63 Z3233 63),Z4047⟩,⟨Z962,(R u125 Z2321 125),Z3651,Z4158⟩,⟨(R Z1286 u90 90),Z2673,Z3873,(R Z1286 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1469 u30 30) u61 61),(R u125 Z2734 125),Z3902⟩,⟨(R u65 Z443 65),Z1868,Z2965,Z3980⟩,⟨Z735,Z2106,Z3323,Z4093⟩,⟨Z1043,(R u63 Z2398 63),Z3761,Z1043⟩⟩,⟨⟨(R u1 Z205 1),(R u94 (R Z1551 u90 90) 94),Z2781,Z3922⟩,⟨Z547,(R u98 Z1943 98),(R u63 Z3031 63),Z4011⟩,⟨(R u16 Z790 16),Z2205,Z3524,(R Z4116 u43 43)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u34 (R u18 Z2551 18) 34),Z3803,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z308,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2824 63),Z3942⟩,⟨(R u92 Z611 92),(R Z2006 u111 111),(R u127 (R u125 Z3162 125) 127),Z4031⟩,⟨Z922,Z2258,Z3594,(R Z4136 u112 112)⟩,⟨Z1189,(R Z2644 u123 123),Z3837,Z1189⟩⟩,⟨⟨Z341,(R u34 Z1802 34),(R (R Z2911 u88 88) u128 128),Z3961⟩,⟨Z652,Z2044,(R u63 Z3241 63),Z4053⟩,⟨Z967,Z2330,Z3684,Z4163⟩,⟨(R Z1364 u28 28),Z2682,Z3878,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u94 Z1481 94),(R u125 Z2746 125),Z3908⟩,⟨Z455,Z1882,Z2971,Z3986⟩,⟨(R (R Z772 u80 80) u111 111),Z2117,Z3333,Z4101⟩,⟨Z1059,(R u16 Z2448 16),Z3765,Z1059⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z1571 63),Z2794,Z3928⟩,⟨Z554,(R u98 Z1950 98),Z3085,Z4016⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2219 u111 111) u123 123),Z3540,(R Z4121 u43 43)⟩,⟨Z1142,Z2595,Z3813,Z1142⟩⟩,⟨⟨Z317,(R Z1768 u43 43),Z2862,Z3947⟩,⟨Z622,Z2011,(R u127 (R u125 Z3166 125) 127),Z4036⟩,⟨Z935,Z2283,Z3620,(R Z4140 u112 112)⟩,⟨Z1239,Z2652,Z3858,Z1239⟩⟩,⟨⟨Z345,(R u98 Z1828 98),Z2920,Z3965⟩,⟨Z658,(R Z2059 u112 112),(R u63 Z3245 63),Z4059⟩,⟨(R u18 Z983 18),Z2339,Z3704,Z4167⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2697 u114 114),Z3882,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 Z1430 92),Z2710,Z3895⟩,⟨(R (R Z403 u80 80) u88 88),(R u98 Z1839 98),(R Z2935 u61 61),(R Z3972 u112 112)⟩,⟨(R u94 Z705 94),(R Z2086 u43 43),(R u63 Z3267 63),Z4064⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2376 u112 112),Z3738,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u94 Z1529 94) 96),Z2757,Z3914⟩,⟨Z518,Z1905,Z3003,Z3998⟩,⟨(R u16 Z778 16),(R u98 Z2148 98),Z3465,Z4109⟩,⟨Z1076,Z2511,Z3786,Z1076⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z2811 63),Z3934⟩,⟨Z559,Z1982,(R u92 Z3117 92),(R Z4023 u43 43)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2236,Z3575,Z4128⟩,⟨Z1167,Z2620,Z3828,Z1167⟩⟩,⟨⟨Z331,Z1790,Z2881,Z3953⟩,⟨Z637,Z2021,(R (R Z3200 u30 30) u61 61),Z4044⟩,⟨Z952,(R u125 Z2308 125),Z3639,Z4155⟩,⟨Z1277,Z2665,Z3864,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 (R Z1444 u90 90) 92),(R Z2726 u61 61),Z3899⟩,⟨(R u1 Z424 1),Z1854,(R u125 Z2955 125),Z3977⟩,⟨(R u16 Z725 16),Z2094,Z3317,(R Z4085 u112 112)⟩,⟨Z1032,(R u63 Z2390 63),Z3758,Z1032⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R u94 Z1541 94) 96),Z2768,Z3918⟩,⟨Z543,(R u98 Z1932 98),(R u63 Z3023 63),Z4006⟩,⟨(R u16 Z784 16),(R u98 Z2160 98),Z3495,Z4113⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2537 u97 97) u114 114),Z3794,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1735 98),(R u63 Z2820 63),Z3938⟩,⟨(R u16 Z572 16),Z1991,(R u127 (R u125 Z3153 125) 127),Z4028⟩,⟨(R u82 Z906 82),Z2252,Z3589,Z4132⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z3832,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z335,(R Z1795 u97 97),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3958⟩,⟨Z647,Z2040,(R u63 Z3234 63),Z4048⟩,⟨Z963,(R u125 Z2322 125),Z3665,Z4160⟩,⟨(R u18 Z1297 18),Z2678,Z3874,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1470 u30 30) u61 61),(R u125 Z2735 125),Z3904⟩,⟨(R u65 Z447 65),Z1874,Z2966,Z3981⟩,⟨Z750,(R Z2114 u97 97),Z3325,Z4095⟩,⟨Z1044,(R u63 Z2402 63),Z3762,Z1044⟩⟩,⟨⟨(R u1 Z211 1),(R u63 Z1566 63),Z2782,Z3923⟩,⟨Z548,(R u98 Z1944 98),(R u63 Z3036 63),Z4012⟩,⟨(R u16 Z792 16),Z2211,Z3525,(R Z4118 u43 43)⟩,⟨Z1129,(R u34 (R u18 Z2557 18) 34),Z3805,Z1129⟩⟩,⟨⟨Z309,Z1746,(R u63 Z2826 63),Z3943⟩,⟨(R Z613 u80 80),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127),Z4032⟩,⟨Z924,Z2259,Z3595,(R Z4137 u112 112)⟩,⟨Z1192,(R (R Z2645 u119 119) u123 123),Z3840,Z1192⟩⟩,⟨⟨Z342,(R u34 Z1813 34),Z2912,Z3962⟩,⟨Z653,Z2047,(R u63 Z3242 63),(R Z4054 u43 43)⟩,⟨Z969,Z2331,Z3686,Z4164⟩,⟨(R Z1366 u28 28),Z2690,Z3879,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u125 (R u94 Z1482 94) 125),(R Z2749 u119 119),(R Z3909 u112 112)⟩,⟨Z486,Z1892,Z2972,Z3991⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z2119 34),Z3335,(R Z4103 u43 43)⟩,⟨Z1063,(R u16 Z2453 16),Z3767,Z1063⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1572 63),Z2795,(R Z3929 u43 43)⟩,⟨Z555,Z1955,Z3092,Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2221 u111 111) u123 123),Z3542,(R Z4122 u43 43)⟩,⟨Z1151,Z2597,Z3816,Z1151⟩⟩,⟨⟨Z320,(R Z1770 u43 43),Z2865,Z3949⟩,⟨Z626,Z2013,(R u125 Z3175 125),Z4038⟩,⟨Z937,(R Z2297 u61 61),Z3632,Z4147⟩,⟨Z1242,Z2653,Z3859,Z1242⟩⟩,⟨⟨Z346,(R u98 Z1829 98),Z2922,Z3967⟩,⟨Z659,(R Z2063 u112 112),(R u63 Z3246 63),Z4060⟩,⟨(R u92 (R u82 Z998 82) 92),Z2341,Z3706,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z2699 u114 114),Z3883,(R u96 (R u92 Z1425 92) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
