import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2400177 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 113261912113206) (lf 548871) (lf 548871)) (lf 166029410254886) (lf 118211661586583) (lf 3547567)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 66524279136309) (lf 6376087583) (lf 3457359)) (node (lf 1269787) (lf 680003) (lf 130307900137643) (lf 3277173)) (node (lf 1482915) (lf 1695823) (lf 9150688575524852891828) (lf 100066161770526))) (node (node (node (lf 4765048839) (lf 12885639232) (lf 4765048839) (lf 4765048839)) (lf 132504104607917) (lf 66526963769369) (lf 3195173)) (node (node (lf 1237015) (lf 15435874400) (lf 1237015) (lf 1237015)) (lf 94300641436780481642561560) (lf 893029) (lf 3490139)) (node (lf 86871821664394) (lf 1630279) (lf 132507057873069) (lf 3408255)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 16712106200) (lf 11677319203))) (node (node (node (lf 11476787339) (lf 786499) (lf 11476787339) (lf 11476787339)) (lf 1089971177462849698) (lf 12765570287955625001034) (lf 3424567)) (node (node (lf 100615582834835) (lf 16912449637) (lf 100615582834835) (lf 100615582834835)) (lf 4094009373) (lf 127008761233574) (lf 3424615)) (node (lf 157236471259158) (lf 8486430125394151096454) (lf 1990771) (lf 10201284632)) (node (lf 11879653543) (lf 1089987672217763986) (lf 14020102025498287898684) (lf 1876131))) (node (node (node (lf 783713206178758790) (lf 117661569302606) (lf 783713206178758790) (lf 783713206178758790)) (lf 1499191) (lf 68725987057693) (lf 3473729)) (node (node (lf 7895918115861830975622) (lf 138555109113976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 70922862567481) (lf 136904835670185) (lf 3244397)) (node (lf 105563922088092) (lf 129206509461643) (lf 68727597867123) (lf 13087506460)) (node (lf 1053937981860438178) (lf 14832803989) (lf 8658034785) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 12214640694) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 118761685827734) (lf 3490073)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 31339772715033) (lf 6510321753) (lf 3342675)) (node (lf 1946378251) (lf 1728707) (lf 1941613) (lf 3375481)) (node (lf 1482925) (lf 113813011087502) (lf 66528306077785) (lf 113260301500446))) (node (node (node (lf 11208417415) (lf 126456722931776) (lf 11208417415) (lf 11208417415)) (lf 1080969475564863656) (lf 136903762043081) (lf 3326245)) (node (node (lf 30238247673863) (lf 16643981408) (lf 30238247673863) (lf 30238247673863)) (lf 3422904347) (lf 1941733) (lf 3318163)) (node (lf 10478164998020038606868) (lf 12027664488512300269574) (lf 9298240007368016167084) (lf 3539327)) (node (lf 100617059360903) (lf 63228026216531) (lf 2072819) (lf 12885426211))) (node (node (node (lf 13624500363) (lf 15435874371) (lf 13624500363) (lf 13624500363)) (lf 4094074931) (lf 1810525) (lf 3211577)) (node (node (lf 118208171548823) (lf 133056342933606) (lf 118208171548823) (lf 118208171548823)) (lf 35738221912093) (lf 66527500754985) (lf 3178857)) (node (lf 88521357582479) (lf 15638143177) (lf 1666395641519685682) (lf 126454038577176)) (node (lf 1400875) (lf 6241820755) (lf 16980484317) (lf 15704809578))) (node (node (node (lf 3422724115) (lf 15369617486) (lf 3422724115) (lf 3422724115)) (lf 1396146674501828646) (lf 139103053717661) (lf 3178821)) (node (lf 31337759301653) (lf 175930450911292) (lf 1925227) (lf 3375473)) (node (lf 352291) (lf 6241755211) (lf 68727329415221) (lf 10469769244)) (node (lf 7315234859) (lf 48934106587207) (lf 8657838145) (lf 11677728814)))) (node (node (node (node (lf 1335435) (lf 131953610063926) (lf 1335435) (lf 1335435)) (lf 96768768688270) (lf 66526426882133) (lf 3522845)) (node (node (lf 117108525670547) (lf 15435874394) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023605) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 50029859659787) (lf 1679555) (lf 68726792478765) (lf 3187075)) (node (lf 1368103) (lf 6510207053) (lf 66527500640313) (lf 10604027934))) (node (node (node (lf 2885902347) (lf 136352327729216) (lf 2885902347) (lf 2885902347)) (lf 3691405331) (lf 136903761928345) (lf 3440943)) (node (node (lf 47832446984211) (lf 15704342629) (lf 47832446984211) (lf 47832446984211)) (lf 172626681348122) (lf 1612345848116297766) (lf 3490145)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 1974385) (lf 10939990040)) (node (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 2072701) (lf 13825761358))) (node (node (node (lf 112161729912970) (lf 16107044931) (lf 112161729912970) (lf 112161729912970)) (lf 7852236853) (lf 53332555816989) (lf 3440955)) (node (node (lf 100615985488019) (lf 133056611369066) (lf 100615985488019) (lf 100615985488019)) (lf 106115557073053) (lf 13282196226605860028456) (lf 3342697)) (node (lf 87971601793166) (lf 58829979639883) (lf 16443662515) (lf 136349643374616)) (node (lf 3154468875) (lf 7852499029) (lf 1139544861982818492) (lf 16241680498))) (node (node (node (lf 5570256915) (lf 133054732320846) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 138553297895580) (lf 3293509)) (node (lf 88520954929301) (lf 106115489988768) (lf 58830516477995) (lf 3539313)) (node (lf 1400995) (lf 7315628109) (lf 112434676543674628493180980) (lf 128653330300956)) (node (lf 15906218155) (lf 12617996333166656897094) (lf 3227907) (lf 128654538260526)))) (node (node (node (node (lf 873787397950750854) (lf 12885450816) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030849709) (lf 66526426882073) (lf 3473695)) (node (node (lf 954848893111279762) (lf 16643981402) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524816023577) (lf 8929260084949279064226) (lf 3359067)) (node (lf 85232590831888008332066826) (lf 1745101) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 30239724199943) (lf 7584096333) (lf 13872528070709319761976) (lf 131951999451166))) (node (node (node (lf 10403029131) (lf 14362001475) (lf 10403029131) (lf 10403029131)) (lf 100617462112403) (lf 51133398278219) (lf 3277107)) (node (node (lf 47832446984199) (lf 16241279077) (lf 47832446984199) (lf 47832446984199)) (lf 4362575901) (lf 128108608413863) (lf 3260771)) (node (lf 1302559) (lf 118211393151111) (lf 132506990739632) (lf 10201096216)) (node (lf 8486322024707295297670) (lf 133604958691475) (lf 68726792364093) (lf 1335386))) (node (node (node (lf 96217938911367) (lf 16643981379) (lf 96217938911367) (lf 96217938911367)) (lf 12685058197) (lf 68725987057749) (lf 3350935)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 139100905906333) (lf 136904835915977) (lf 3457387)) (node (lf 106113677910173) (lf 99740291179273090748661770) (lf 16309313715) (lf 95667980976156)) (node (lf 96218878664843) (lf 14295916693) (lf 8658067569) (lf 16912769148))) (node (node (node (lf 14161191059) (lf 14362083414) (lf 14161191059) (lf 14161191059)) (lf 12282282134) (lf 6510338127) (lf 3342663)) (node (lf 972865490711134356) (lf 12953452704) (lf 1630361895557480490) (lf 3506547)) (node (lf 434217) (lf 15906611405) (lf 136905641320629) (lf 138548935098396)) (node (lf 12684992653) (lf 12617996332616565440534) (lf 3416479) (lf 138550143057966))))) (node (node (node (node (node (lf 155659) (lf 117659958689846) (lf 155659) (lf 155659)) (lf 20267261994) (lf 118761685926086) (lf 3383707)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 35737953558569) (lf 6376054863) (lf 3490127)) (node (lf 2080612379) (lf 811075) (lf 15772442795) (lf 3309941)) (node (lf 1417385) (lf 1504253957890457670) (lf 9298262528114529304756) (lf 105563719991326))) (node (node (node (lf 10134610055) (lf 12885688384) (lf 10134610055) (lf 10134610055)) (lf 132504104607913) (lf 12691900403601495457816) (lf 3227941)) (node (node (lf 30238247673875) (lf 15704342624) (lf 30238247673875) (lf 30238247673875)) (lf 4094058539) (lf 958565) (lf 3539291)) (node (lf 1286173) (lf 56630687948871) (lf 139104396091597) (lf 3441023)) (node (lf 100617059377319) (lf 50033618231379) (lf 136905574121688) (lf 11678277678))) (node (node (node (lf 13624270987) (lf 1597536) (lf 13624270987) (lf 13624270987)) (lf 1089970077883973778) (lf 12765570287955625000986) (lf 3473719)) (node (node (lf 118207768879251) (lf 16913309820) (lf 118207768879251) (lf 118207768879251)) (lf 8389107757) (lf 1908841) (lf 3457383)) (node (lf 1288081172555055126) (lf 8486466154191170060422) (lf 64329148424243) (lf 10201333784)) (node (lf 15637749927) (lf 1089988771729391762) (lf 16980549869) (lf 15435874339))) (node (node (node (lf 927828394254614662) (lf 13825163342) (lf 927828394254614662) (lf 927828394254614662)) (lf 31339772796967) (lf 68725718556701) (lf 3506497)) (node (lf 7896026202252887867526) (lf 175926223011896) (lf 8855486620552901755048) (lf 3309933)) (node (lf 105563922088088) (lf 1053954476615417994) (lf 66528306159701) (lf 113260167282716)) (node (lf 1053936882281627786) (lf 16443416725) (lf 8658034753) (lf 113261375242286)))) (node (node (node (node (lf 1335431) (lf 15369420854) (lf 1335431) (lf 1335431)) (lf 97318524510351) (lf 118211594469526) (lf 3162395)) (node (node (lf 86321931657363) (lf 786522) (lf 86321931657363) (lf 86321931657363)) (lf 66524279136297) (lf 12987084341976450695256) (lf 3359063)) (node (lf 6107144219) (lf 1859779) (lf 68727060930667) (lf 3424633)) (node (lf 1876141) (lf 13893189774) (lf 66528306077753) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 128655746220096) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 119311441666201) (lf 3162407)) (node (node (lf 47832447000599) (lf 16912449632) (lf 47832447000599) (lf 47832447000599)) (lf 172627352502314) (lf 2007269) (lf 3375457)) (node (lf 1279072875734867994) (lf 12027736546106338197510) (lf 8855504637150434525356) (lf 85772107743256)) (node (lf 127005875364007) (lf 50033618214931) (lf 2072811) (lf 12886237248))) (node (node (node (lf 7453250302387237781643) (lf 15436636262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852171315) (lf 53332555817045) (lf 3326265)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 68723839311917) (lf 66528037642281) (lf 3211625)) (node (lf 720663361889681550) (lf 1663051) (lf 1666395090623021106) (lf 128653061865496)) (node (lf 3154485291) (lf 7852433491) (lf 16980484285) (lf 16107044899))) (node (node (node (lf 1812127763) (lf 126457662455886) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828630) (lf 139103053652125) (lf 3195205)) (node (lf 3825410071) (lf 175930450911288) (lf 59930565173323) (lf 3441009)) (node (lf 417827) (lf 7315497035) (lf 68727597867093) (lf 10469810204)) (node (lf 7315365933) (lf 48934106587159) (lf 3162371) (lf 11677769774)))) (node (node (node (node (lf 1597579) (lf 133053121708086) (lf 1597579) (lf 1597579)) (lf 96768768655502) (lf 48934106603545) (lf 3359007)) (node (node (lf 99516339658901) (lf 15704342618) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119897) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 6107160603) (lf 1745091) (lf 68727060930637) (lf 3219847)) (node (lf 30239724216359) (lf 7584096335) (lf 13872528070710125199448) (lf 15369224222))) (node (node (node (lf 5033385995) (lf 138551351017536) (lf 5033385995) (lf 5033385995)) (lf 7717969971) (lf 1117012018962530504) (lf 3457327)) (node (node (lf 30238650327047) (lf 15705350250) (lf 30238650327047) (lf 30238650327047)) (lf 1548349) (lf 1612345848116068390) (lf 3514795)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 1657395039200706664) (lf 95667712540696)) (node (lf 8486322024707362447522) (lf 102158438002440724053245970) (lf 70926889492541) (lf 14362001443))) (node (node (node (lf 96217938911371) (lf 16107724912) (lf 96217938911371) (lf 96217938911371)) (lf 12685058227) (lf 68725718605909) (lf 3473723)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 139101174472877) (lf 136905372803303) (lf 3359083)) (node (lf 87971601760398) (lf 50033081278475) (lf 134706483716307) (lf 138548666662936)) (node (lf 7181033515) (lf 14564368595) (lf 1056863) (lf 16643981347))) (node (node (node (lf 10134659219) (lf 136353267253326) (lf 10134659219) (lf 10134659219)) (lf 100617260679318) (lf 138553297830044) (lf 3342661)) (node (lf 119307817394327) (lf 12953551024) (lf 1630362445917470794) (lf 3359091)) (node (lf 1466531) (lf 14832738507) (lf 112434676557187076642734132) (lf 131951865233436)) (node (lf 12685025453) (lf 103366625961301253300994070) (lf 3293443) (lf 131953073193006)))) (node (node (node (node (lf 319495) (lf 13087801408) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 66526963769429) (lf 3490079)) (node (node (lf 954862087250813074) (lf 16912449626) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524279021593) (lf 8929278099347788546210) (lf 3391835)) (node (lf 87421711769747) (lf 1876173) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 56628540203047) (lf 794701) (lf 136905641238745) (lf 133051511095326))) (node (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (lf 133602945179827) (lf 51133398278171) (lf 3326259)) (node (node (lf 84022336846697872777953286) (lf 16242221170) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8389140541) (lf 127558852821190) (lf 3309923)) (node (lf 157232243359766) (lf 127007486173319) (lf 16175169712) (lf 13087473688)) (node (lf 3825541159) (lf 133605092909203) (lf 14020102025498824900700) (lf 786467))) (node (node (node (lf 113810124955783) (lf 16644595832) (lf 113810124955783) (lf 113810124955783)) (lf 16443220149) (lf 53332555767837) (lf 3375425)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 1135012671898681516) (lf 136904835915945) (lf 3506539)) (node (lf 106113677910169) (lf 99740291233316286277107722) (lf 16309182643) (lf 100066027552796)) (node (lf 129204361732267) (lf 14832836821) (lf 8658067553) (lf 100067235512366))) (node (node (node (lf 10403111059) (lf 14362124374) (lf 10403111059) (lf 10403111059)) (lf 100617260679318) (lf 6510338079) (lf 3162443)) (node (lf 118757524684948) (lf 1597507) (lf 15906726115) (lf 3539315)) (node (lf 434221) (lf 14832738445) (lf 139104933028053) (lf 10603487262)) (node (lf 15906349229) (lf 119311441748167) (lf 3449251) (lf 105565330604086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214550582) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 20267261990) (lf 118761685926038) (lf 3162391)) (node (node (lf 14161436819) (lf 133055269191766) (lf 14161436819) (lf 14161436819)) (lf 35737953558553) (lf 6376054815) (lf 3162451)) (node (lf 50029859676187) (lf 1630403) (lf 15772246187) (lf 3342709)) (node (lf 1482921) (lf 113813078204559) (lf 9298276040562678857908) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 12885729344) (lf 11208351879) (lf 11208351879)) (lf 864788446912544936) (lf 136903762043093) (lf 3260709)) (node (node (lf 30238650343447) (lf 16107044960) (lf 30238650343447) (lf 30238650343447)) (lf 4094058523) (lf 1876195) (lf 3244381)) (node (lf 33537051025429) (lf 56630151012359) (lf 139104396091565) (lf 3473791)) (node (lf 127005338443943) (lf 63227757764691) (lf 16712007896) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 1597541) (lf 11476885643) (lf 11476885643)) (lf 1089971177395601554) (lf 12765570287955624935450) (lf 3506487)) (node (node (lf 87421443301511) (lf 128658296356966) (lf 87421443301511) (lf 87421443301511)) (lf 8389107741) (lf 66528037642343) (lf 3506535)) (node (lf 88521357615255) (lf 14564270279) (lf 1666395641519816786) (lf 10201374744)) (node (lf 15637815465) (lf 1744981) (lf 16980549853) (lf 15436374118))) (node (node (node (lf 927837190347636870) (lf 13825212494) (lf 927837190347636870) (lf 927837190347636870)) (lf 31339772796951) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 7896026205551422750854) (lf 1441222253865304120) (lf 9150634525732254580904) (lf 3342701)) (node (lf 105563922071704) (lf 1679437) (lf 66528306159669) (lf 117658213859356)) (node (lf 1417261) (lf 9003002018649834406036) (lf 8657969249) (lf 117659421818926)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 97318524477583) (lf 1777753) (lf 3391773)) (node (node (lf 117108257235091) (lf 827482) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136281) (lf 1859683) (lf 3408215)) (node (lf 2080595987) (lf 1459221260487196738) (lf 62129722712141) (lf 3449251)) (node (lf 1876149) (lf 13893157006) (lf 66528305946681) (lf 10603937822))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 3691421747) (lf 136903762043033) (lf 3359023)) (node (node (lf 30238650327059) (lf 15435874405) (lf 30238650327059) (lf 30238650327059)) (lf 172627352502298) (lf 1892455) (lf 3408225)) (node (lf 103914654638229) (lf 12027736550504384708614) (lf 9298226494919463764140) (lf 86871619387416)) (node (lf 127005338427527) (lf 63227757748243) (lf 1990891) (lf 1335363))) (node (node (node (lf 112711552966797) (lf 15704342595) (lf 112711552966797) (lf 112711552966797)) (lf 4094107701) (lf 53332555817037) (lf 3359035)) (node (node (lf 118207768879239) (lf 138553901154406) (lf 118207768879239) (lf 118207768879239)) (lf 106115557138589) (lf 13282160193960349040680) (lf 3260777)) (node (lf 720663361889681550) (lf 50033081294923) (lf 16443662563) (lf 131951596797976)) (node (lf 58827026571307) (lf 5704933397) (lf 139104664527037) (lf 16107462768))) (node (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 1396146674501730326) (lf 138553297895628) (lf 3227973)) (node (lf 48932092846103) (lf 1441222253865304120) (lf 59930565173291) (lf 3457393)) (node (lf 811043) (lf 761933) (lf 68727597867061) (lf 15369207836)) (node (lf 11879686315) (lf 48934106488855) (lf 3187075) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 96218677297294) (lf 66526963769431) (lf 3408159)) (node (node (lf 117108525703317) (lf 16107044954) (lf 117108525703317) (lf 117108525703317)) (lf 35737953443865) (lf 133606435250403) (lf 3539287)) (node (lf 6107127827) (lf 1679561) (lf 68727060930605) (lf 3375485)) (node (lf 56628003282983) (lf 794703) (lf 13872528070710125199416) (lf 126454441230366))) (node (node (node (lf 5033517067) (lf 13825065027) (lf 5033517067) (lf 5033517067)) (lf 7717937171) (lf 977398781112287384) (lf 3506479)) (node (node (lf 47830836371463) (lf 16107044965) (lf 47830836371463) (lf 47830836371463)) (lf 4362575925) (lf 1612345298024710182) (lf 3539297)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 132507057856689) (lf 100065759117336)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 68727329366077) (lf 14362632278))) (node (node (node (lf 113810124955787) (lf 16241279043) (lf 113810124955787) (lf 113810124955787)) (lf 12148170901) (lf 68725718605901) (lf 3506491)) (node (node (lf 118209782145171) (lf 138554169589866) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472861) (lf 132506789404873) (lf 3391851)) (node (lf 87421510402190) (lf 58829174300683) (lf 134706483585203) (lf 86871887822876)) (node (lf 58827026554891) (lf 14832804051) (lf 25636634718) (lf 16644333688))) (node (node (node (lf 10403094675) (lf 138552290541646) (lf 10403094675) (lf 10403094675)) (lf 12282380454) (lf 6510338139) (lf 3162439)) (node (lf 119307817394325) (lf 12953551008) (lf 1630362445917470762) (lf 3391859)) (node (lf 1859747) (lf 15906480331) (lf 139104933028083) (lf 133051376877596)) (node (lf 11879686285) (lf 12617996333166656897046) (lf 3326211) (lf 133052584837166)))) (node (node (node (node (lf 2617434119) (lf 113262583201856) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 53332287332377) (lf 3522847)) (node (node (lf 954862087519248530) (lf 827488) (lf 954862087519248530) (lf 954862087519248530)) (lf 94298575369917379513745432) (lf 827491) (lf 3440987)) (node (lf 87421711769739) (lf 1876181) (lf 139104396091627) (lf 3359103)) (node (lf 56628003266567) (lf 925773) (lf 136905574121688) (lf 136350046027806))) (node (node (node (lf 13624254603) (lf 737347) (lf 13624254603) (lf 13624254603)) (lf 133602945163411) (lf 51133398212635) (lf 3359031)) (node (node (lf 84023517438318590189256710) (lf 16643981413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094074909) (lf 127558852821158) (lf 3342691)) (node (lf 1288081172555055126) (lf 127008023044231) (lf 16175136944) (lf 113259898847256)) (node (lf 7046766631) (lf 1089988771796639938) (lf 14020102025498824900668) (lf 1335392))) (node (node (node (lf 113811198697607) (lf 16912449603) (lf 113811198697607) (lf 113811198697607)) (lf 16443154581) (lf 68725987057741) (lf 3408193)) (node (node (lf 118209782145159) (lf 136355683172466) (lf 118209782145159) (lf 118209782145159)) (lf 1135011022027194524) (lf 136905372803273) (lf 3539307)) (node (lf 106113677893785) (lf 129206509478091) (lf 1099011914909499570) (lf 105563585773596)) (node (lf 129204361715851) (lf 16443449557) (lf 8658067521) (lf 105564793733166))) (node (node (node (lf 12013723795) (lf 15369683030) (lf 12013723795) (lf 12013723795)) (lf 35737953558581) (lf 6376087639) (lf 3244363)) (node (lf 118757994471574) (lf 581699) (lf 15906726091) (lf 3178869)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 139104933028021) (lf 10940039198)) (node (lf 15906218125) (lf 119311441748119) (lf 3482023) (lf 12214362166))))) (node (node (node (node (node (lf 1138823) (lf 12214599734) (lf 1138823) (lf 1138823)) (lf 166029410254886) (lf 972895731106496662) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023607) (lf 6375989279) (lf 3293523)) (node (lf 1946378259) (lf 1663171) (lf 1062978719843958954) (lf 3252619)) (node (lf 1876137) (lf 13893189830) (lf 2039929) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 15369502784) (lf 13355835527) (lf 13355835527)) (lf 1080961229026328744) (lf 119311441764505) (lf 3309861)) (node (node (lf 47830836387863) (lf 16241279072) (lf 47830836387863) (lf 47830836387863)) (lf 4093992987) (lf 1908965) (lf 3293533)) (node (lf 51131384569883) (lf 56630687883271) (lf 132507057627309) (lf 3506559)) (node (lf 127005875314855) (lf 63228026200147) (lf 136905574121688) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 1876163) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 12765570287405265141786) (lf 3522871)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311925) (lf 62129454243881) (lf 3539303)) (node (lf 88521357615247) (lf 15638012103) (lf 1666395641519816754) (lf 15369175064)) (node (lf 127555161366694) (lf 5973385299) (lf 16980549821) (lf 15704342563))) (node (node (node (lf 1204243) (lf 13825253454) (lf 1204243) (lf 1204243)) (lf 31339772698647) (lf 105181121531399715324264476) (lf 3547567)) (node (lf 1253401) (lf 1441222253865304120) (lf 9150666052578913616040) (lf 3285391)) (node (lf 319523) (lf 630859) (lf 68727329415253) (lf 10469720092)) (node (lf 4094009387) (lf 1761367) (lf 8657969217) (lf 11677679662)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 96768768688294) (lf 53332287348821) (lf 3490077)) (node (node (lf 99516339626131) (lf 1876058) (lf 99516339626131) (lf 99516339626131)) (lf 35737953542169) (lf 63229100089443) (lf 3424599)) (node (lf 2080595979) (lf 1646787) (lf 62129722712109) (lf 3539321)) (node (lf 1026919682631073954) (lf 113813011087502) (lf 70926621024313) (lf 10603986974))) (node (node (node (lf 1138699) (lf 133053792796736) (lf 1138699) (lf 1138699)) (lf 7717953587) (lf 136903762026649) (lf 3408175)) (node (node (lf 47830836371475) (lf 15436914790) (lf 47830836371475) (lf 47830836371475)) (lf 172627352436762) (lf 1612345848116297798) (lf 3440993)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 9298240007367613317292) (lf 10200834072)) (node (lf 127005875298439) (lf 63228026183699) (lf 16913416426) (lf 1597603))) (node (node (node (lf 94568470126730) (lf 15705071722) (lf 94568470126730) (lf 94568470126730)) (lf 7852204085) (lf 68725987057755) (lf 3391803)) (node (node (lf 118209782161559) (lf 131957099724906) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472885) (lf 13282196222757368004648) (lf 3309929)) (node (lf 87971601793174) (lf 58829979623499) (lf 16443662547) (lf 133051108442136)) (node (lf 7181017131) (lf 7852466261) (lf 139104127525053) (lf 16241279011))) (node (node (node (lf 5570224147) (lf 131955220676686) (lf 5570224147) (lf 5570224147)) (lf 1396146124410372118) (lf 121510263619740) (lf 3260741)) (node (lf 10330573028832560988180) (lf 106115557105825) (lf 59930564976683) (lf 3482023)) (node (lf 1368227) (lf 893005) (lf 112434528969722038816768052) (lf 126454307012636)) (node (lf 12684992683) (lf 47834326425623) (lf 3195139) (lf 126455514972206)))) (node (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (lf 106114751783085) (lf 53332287348761) (lf 3440927)) (node (node (lf 117110136316053) (lf 16241279066) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023593) (lf 8634112179769926238370) (lf 3211609)) (node (lf 6107127819) (lf 1745097) (lf 110016382146554406048989228) (lf 3391869)) (node (lf 56628540153895) (lf 925775) (lf 13872528070710125068344) (lf 128653464518686))) (node (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (lf 92487031301390908245950482) (lf 1117012018828214424) (lf 3522863)) (node (node (lf 47832447049751) (lf 16108003440) (lf 47832447049751) (lf 47832447049751)) (lf 4362575917) (lf 128108608643239) (lf 3162467)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 16175169768) (lf 105563317338136)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 68727329235005) (lf 737315))) (node (node (node (lf 113811198697611) (lf 16241942642) (lf 113811198697611) (lf 113811198697611)) (lf 16443154611) (lf 68725718605853) (lf 3522875)) (node (node (lf 100615985488007) (lf 133057014022256) (lf 100615985488007) (lf 100615985488007)) (lf 139100905971869) (lf 132506789404841) (lf 3441003)) (node (lf 88521357631641) (lf 58829979607051) (lf 16309313747) (lf 10940022812)) (node (lf 7181000715) (lf 16443416787) (lf 8658067577) (lf 16912449571))) (node (node (node (lf 12013707411) (lf 14362034262) (lf 12013707411) (lf 12013707411)) (lf 12282380438) (lf 6510338135) (lf 3211591)) (node (lf 87971199107220) (lf 106115489988768) (lf 1630362445917274154) (lf 3424627)) (node (lf 368681) (lf 13758980237) (lf 136905641320661) (lf 136349911810076)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 3350935) (lf 136351119769646)))) (node (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 132504104607919) (lf 66526426865689) (lf 3178789)) (node (node (lf 954862087519273109) (lf 1876064) (lf 954862087519273109) (lf 954862087519273109)) (lf 94300641405253634983526424) (lf 860261) (lf 3473755)) (node (lf 85772310036618) (lf 1026937276964864194) (lf 132507057873101) (lf 3383707)) (node (lf 56628540137479) (lf 925793) (lf 16712106216) (lf 138549069316126))) (node (node (node (lf 10403045515) (lf 1597530) (lf 10403045515) (lf 10403045515)) (lf 819754100241744018) (lf 50033349713947) (lf 3408183)) (node (node (lf 87421443301523) (lf 16644874360) (lf 87421443301523) (lf 87421443301523)) (lf 8389107765) (lf 127558852591782) (lf 3408231)) (node (lf 157236471259162) (lf 7896134315035445444742) (lf 132506990739632) (lf 117657945423896)) (node (lf 7046897705) (lf 963886882651390098) (lf 14020102025498824769596) (lf 1335397))) (node (node (node (lf 113811198828687) (lf 16913031292) (lf 113811198828687) (lf 113811198828687)) (lf 1098981675319574676) (lf 53332555702301) (lf 3440961)) (node (node (lf 6715326495144419672198) (lf 138554706460786) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1581121) (lf 136905372803241) (lf 3178861)) (node (lf 88521290514584) (lf 113813212455051) (lf 2007157) (lf 10469531676)) (node (lf 783720904639398026) (lf 14564368533) (lf 8658034801) (lf 11677491246))) (node (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 31339772813337) (lf 6376087631) (lf 3440975)) (node (lf 118757994471572) (lf 614467) (lf 15906726059) (lf 3228021)) (node (lf 1417379) (lf 1062970472097464460) (lf 136905641074869) (lf 95668115193886)) (node (lf 1433647) (lf 119311441649815) (lf 3514795) (lf 13087719478))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ba471c4a10a31 0x12c2472c2fd0606 0x100a473c16702da 0x184a474c4af0642) (w 0x23ae32d86138e3e 0x1b04476c70d0c61 0xe2a478c20111df 0x131445448f38082)) (q (w 0x10843a448f59142 0x23e638f865a91ef 0x236445284210e99 0x1996300866491f7) (w 0x23de46588f71141 0x197c47ec70d0e15 0x23fe17585950cbf 0x1bae385870d0dd5))) (q (q (w 0xc7a385c0230719 0x1c7c316442b8856 0x1abe38686ae9203 0x2242481c4c50b25) (w 0x184c35549058226 0x1752484c141120f 0x1c22485c6030e3a 0x1c7c38e490d8e3e)) (q (w 0x24462ea86ab121f 0x1aac326c71f0c99 0x24561cf88c69227 0x1b0a48bc39f0f31) (w 0x246e25a89198bfa 0x1754487c90f0e11 0x18b248fc903123b 0x243431e462d91f2)))) (q (q (q (w 0x24862008386921b 0xe1a491c321070d 0x70c2734925866e 0x24a6021838c924f) (w 0xc7a495c39f119d 0xfc1c5492d86be 0x24c6300861c925f 0x146431187070dc1)) (q (w 0x188e0cd82008a33 0x2364499c39f1151 0x24de1cf8894926b 0x24e644a84510ee5) (w 0x24f6245893b873e 0x1ca249fc7270ba9 0x187630e85d50c02 0x250631986ef0c31))) (q (q (w 0xe324a1c2b90ee5 0x66c10249458642 0x25260508276928f 0x252e25a819104f5) (w 0x84a4a6c39f1059 0x11dc43b494f80be 0x11f4445495188ea 0x4fa4a8c95110f2)) (q (w 0x11ec3c649538226 0x12043c7495588ea 0x80a4abc9551116 0x36c0aa495983a6) (w 0x2576143826892b7 0x257e1a384b909c9 0xb924b0c35f070d 0xafc2de49638576))))) (q (q (q (q (w 0x14ca4b2c5d70ada 0x2940a049678996 0x25ae326865a92d3 0x14da4b6c15d1045) (w 0x6ac25e496f8a3a 0x1fec41484d312e3 0x25ce418882d0fba 0x25d638b87190d59)) (q (w 0x53a4bbc0c902a5 0x32440149798192 0x5424bdc14f018e 0x1ed400c497d80be) (w 0x2606029897f9076 0x260e3ed805f1001 0x198c358c6b30d61 0x261e3778680930b))) (q (q (w 0x1e0a4c4c22305f1 0x1a0a4c5c78f0bd2 0x17ec32046838d66 0x1c5c38c865c931b) (w 0x1e324c8c2e9131f 0x1c7c34c499388fa 0x19524cbc6ab132b 0x1c6432749998bfe)) (q (w 0x1a824cec6151337 0x177445549999332 0x222c2f48820933f 0x20fc3dc80189343) (w 0x25e64bc89508f73 0x624d1c9950e29 0x624d2c7d910be 0x623d5c81b0f56)))) (q (q (q (w 0xb724d3c7bd1086 0x17dc33949a983e6 0x17524d5c629061a 0x109c21547238e46) (w 0x1f9c02f88628857 0x1ee402a8862935b 0x26c62fe8632935f 0x26d633089b3840a)) (q (w 0x26de4d3805510c9 0x1ed443080550031 0x26e64db84771076 0x26e423c848310f1) (w 0x5440a780bf0192 0x17c3f449b982b6 0x1f0400c49bb90ca 0x11d444747c1863e))) (q (q (w 0x11d444d49bd913e 0x1c7c31e49bf9156 0x270e486826c9383 0x196a32fc65f0b2d) (w 0x271e13689c59382 0x1a3a4e4c5ff0c89 0x273630b89cb8e1a 0x1c7c34549cf87ee)) (q (w 0x185a4e8c7090d17 0x18c410249d3931a 0x1ffc3d3801893ab 0x275e37787248f4f) (w 0x814319c5d50c66 0x18de300863693b3 0x277634a89db840a 0xb4c4efc21705ed)))))) (q (q (q (q (q (w 0x200c143888693c3 0x6ac13d49e3903e 0x200c20a881493cb 0x1c6438b49e7900e) (w 0x27ae2ff861a93d3 0x63a4f6c42d0b41 0xa1c45449ef8386 0x18824f8c8071046)) (q (w 0x19260be86490e26 0x63a4f9c05502a1 0x1f643fc89f5842e 0x17c10849f79186) (w 0x8142ff863493f3 0x86c3fc45ff8c36 0x1ed40c749f793ee 0x19a418647b590fa))) (q (q (w 0x230c3ec818e90fb 0x27ee16982f68fb3 0x17de0be85f70c51 0x53a314c05302a1) (w 0x15d42d049fd817e 0x27d610d89f493ff 0x1694255857913dd 0x1ee24f7c16f0b42)) (q (w 0x1aaa500c9a708ea 0xba2501c2051202 0x1543d54985930a 0x5bc0b9827a940b) (w 0x28260298154940f 0x102a502ca051039 0xbb2505c3050612 0x17c0aa42ed938e)))) (q (q (q (w 0x283e10f82f2941b 0x18fa28cc51902f9 0x9bc1568a119336 0x285638c869a9427) (w 0x274c09d4a178d1a 0x286e19b838c9433 0x28763fc821f11b5 0x20c250fc5750b39)) (q (w 0x1862510c5df0bce 0x134c43f4a23930e 0x175c4544a259106 0x17843ce4a278bb6) (w 0x17944544a298f1e 0x148c29d4a2b8bbe 0x208c2f08830945b 0x17a42f188a8945f))) (q (q (w 0x178440a4a2f945e 0x27d44fd4a31900e 0x227c45587e9031e 0x30c07d47bd8f7a) (w 0x28ce02b838c93f7 0xbda476c8ed0c81 0x28de1698a358442 0x28e60b7817304e9)) (q (w 0xe341c3804300c1 0x28f618283429477 0x50251fc25304e9 0x1c3433f49cf939e) (w 0x6ac51f89f48cff 0x264c3c549f59472 0x121424088769327 0xd7c1c549939326))))) (q (q (q (q (w 0x29060d584be9473 0x124521c1ab0429 0x15c1c6838b0686 0x23241d48890948b) (w 0xaec15c8778948f 0xba447c871c9493 0xae43ba471d8baa 0x20841d4882e9497)) (q (w 0xc1418584c0949b 0x29362d68a4c949f 0x62528c649053d 0x623d1c7a30fc2) (w 0x294e5058a07940e 0x1ec641b87b10031 0x1e6c52ac48f0f2d 0x296624788a294af))) (q (q (w 0x222a52dc2550139 0x232a52ec769020a 0x50252fc8a10bc2 0x4d2530c2051282) (w 0x1012531c46b05b2 0x109e2138a65876e 0x90a0dac16f0369 0x84a533c2570aa2)) (q (w 0x1c9a534c1a30436 0x29ae30d87278d66 0x2362536c61d0281 0x28ae51588a50bc2) (w 0x29be25384ab0b3d 0x1bb2538c3490a79 0x10543fb46ed8bfa 0x115c4454a738fca)))) (q (q (q (w 0xe3253ac7691156 0x130c29e4a778676 0xb140e982ae94f3 0x174c4da82ea94f7) (w 0x1c3437b49b58336 0x1bca53fc65114fb 0xce41c646f38e3e 0x3240ab814e8e3f)) (q (w 0x1b4e47c86d29503 0x11d441089b51359 0xc1c1c349ad88f2 0x263c17349b5860a) (w 0x66c4484a838b7e 0x1c6431f4a85900a 0x1c242cc4a878dea 0x2a2e1cf88829513))) (q (q (w 0xe32546c4a90a59 0x23b41344a8f8056 0x23b41034a91840e 0x8cc0e98a9091db) (w 0x219423f888a9523 0x2a5638885ea9527 0x2a5e0be80050c3e 0x165a0e6c1cd03aa)) (q (w 0x15843ce41d58842 0x2a6e38c86f49533 0x14da54ec1d3040d 0xa343a14a9f8a12) (w 0x2a1c13749b99372 0x1c6435f4a878a8e 0x26e44f84aa18dea 0x4ea4dcc2611152))))))) (q (q (q (q (q (q (w 0x18bc103413b93d6 0x2a6654c879e9547 0x2a96101862d05d1 0x9ca553c5d30576) (w 0x17ac0024aa98456 0x266c35f45eb8bda 0x2aae10f8a8a8bdb 0xabc32785f91545)) (q (w 0x2ab610f853c9547 0x1522557c02d0719 0x28441374ab18ac2 0x802508c2330556) (w 0x7b40f14ab39362 0x2ade38c862e956b 0xaec1744ab98c9e 0xa1414387509577))) (q (q (w 0x25ae4b582ae957b 0xbca0d9c16f0365 0x2b061118abf85ba 0x1fda561c183030a) (w 0x11e44314ac583a6 0xac223cca9308ea 0x180432b4a938466 0x118416285be8c03)) (q (w 0xa340ea46578ba6 0x2b1e050815483ab 0x1262564c05f0715 0x1c5224cc175094a) (w 0x2b361568acb8c9a 0x16fa567c05b02a5 0x29d43b482c5159a 0x174c11989a70236)))) (q (q (q (w 0x2b3608089571156 0x27c4146815b0e85 0x2292568c8a904c2 0xa1c1754ad3872e) (w 0x2b5e1cf886e95ab 0x1e0a56cc39f0e99 0x8cc2a54adb850e 0x2b7e56b886495bb)) (q (w 0x1602570c32f070d 0x27141354ae387ba 0x286413549c585ce 0xe7c10f87989433) (w 0x2a460cd8a9095cb 0x1b6237acab70de9 0x7cc1084ae78dde 0x7041084ae983de))) (q (q (w 0x12d42f68a9295d7 0x2bbe11982ac95db 0x1cfa578c7190da9 0x9844f1828d02b6) (w 0x1bdc38686d695e7 0x2bd62a284f30def 0xaaa57bc6f709f1 0x135429b4af98c02)) (q (w 0x1b5655b86d495f7 0x16c4db8475135d 0x9a24d7c4790702 0xe7c46b4ab78336) (w 0x228423a889095fb 0x228c23a889295ff 0x1a1638886849603 0x130c2574b038cd2))))) (q (q (q (q (w 0x2c1e3178202960b 0x1c4433d45f98bf2 0x16c02f87a28cf7 0x71e1a381c69613) (w 0x1702585c19104d9 0xa344184b0d8a16 0x2c461cb882c961f 0x12d2386c70d0d81)) (q (w 0x11d44114b1391de 0xcdc1c74b159042 0x2c66162875c962f 0xc7a4e1c9c30b29) (w 0x16c5024b1b87b6 0x1bd42a54a05903a 0x2c7e1a28404963b 0x80425884ed0a65))) (q (q (w 0x14ec0e284e49643 0xce42054b238a6e 0x2c9e1a2831e964b 0xe222fcc5f90c9d) (w 0x20c0a7464f940a 0x20a4247882a9653 0x2cb62af859c9657 0x14cc2dd8b2f8986)) (q (w 0x2cc62e986e90e2a 0x1ba431886c31641 0x190c30185fb0bfa 0x1314136863d0c82) (w 0x17ee0cd85d3051a 0x16921c4c35f0711 0x77410a45fd838a 0x18f657384f68c07)))) (q (q (q (w 0x80a320c305070d 0x17c1c74b219362 0x2cd604082769667 0x6259bc0d1029e) (w 0x19a2398c73b0e62 0x19a61868005152a 0x8fe11f825305e9 0x5f239dc4c30b3d)) (q (w 0x7cc17a49ab9356 0x17ec44c4a9585f2 0x1d0444888951126 0x42c3b24b398fce) (w 0x23b41374b3b90ee 0x1cca59ec19b11db 0xd0a59fc7db050a 0x115c2e041c7838e))) (q (q (w 0x125a5a0c5d30a16 0x17a44194497894a 0xd1419f4b438bb6 0x26164c2848a968b) (w 0x11c6238831908e5 0x122a239cb1f0815 0x8e413b4907920e 0x2d1e38c8614963f)) (q (w 0x243e2ea890f0b2d 0x24442454b498ac2 0x2d3650a87209697 0x113c5a7c5d50882) (w 0x19a25a8c4750bb6 0x5021a6c34d06a6 0xb9a1a9c26b13a6 0x14b232fc5e30cbe)))))) (q (q (q (q (q (w 0xaa42a5452d86f2 0xffc1f24b5389f2 0x88c29c43e58802 0x2d5e28584f296ab) (w 0x4f25acc4d30a79 0x57417a4b5b8226 0x1a6e5a3869a96bb 0x2d1e089844516b6)) (q (w 0xe8e1d583a30cd1 0x14b2334c29905d5 0x2d7e29e853703ee 0x1b6636c86ef0d3d) (w 0x2d861a884f90882 0x29c429c8527063d 0x2d8e2d683c094e3 0x102a5b2c1030279))) (q (q (w 0x113c2224b67866e 0x2bae575821496d3 0x2dae1c680251475 0x122a497c047125d) (w 0x2dbe2218b6d932e 0x29ae2ea8a6b027d 0x1a842a286b30df1 0x9ac4e4869296e3)) (q (w 0x2dce1ca87e89393 0x1a3e34786af0915 0x1abe1fa89cd0281 0x50a5bac4511695) (w 0x12f230dc6b30c36 0xc325bbc1a709ae 0x108424546738ce6 0x2dee0e081b496f3)))) (q (q (q (w 0x1a4a5bec2d505e9 0x122a393c5d50e4e 0x2dfe38b87190d5a 0x2d2a5c0c7210ba9) (w 0x2dcc3f14b8388c2 0x2e1e2278b4a970b 0x1c5e38b87190e41 0x2e262dd87218baa)) (q (w 0x1b0e2ea89d70d85 0x1a4a4ebc055071d 0x1c5c2e04b8b8d66 0x180439447178baa) (w 0x2e3e2ea82b1171b 0xe0a5c8cacb0b81 0x1a0639286ef0d02 0x1ca4323c6670c8d))) (q (q (w 0x1012377c5d504d6 0xe1a5c9c4030056 0xab25cac38b004e 0x1a042ea4b97858a) (w 0x2e6611182f28d03 0x100a5cdc64704dd 0xd0a5cecb930682 0x122a1a1c387172a)) (q (w 0xa40da4b9f881a 0x1fa25d0c27504ee 0x4f25d1c7f3073e 0x1aa43814ba5816e) (w 0x2e9e18685710ce2 0x9da5d4c4c5095d 0x136c2d24bab80fe 0x136c0d384bc975b))))) (q (q (q (q (w 0x19b6336830c975f 0x11025d8c6ab0915 0xb419f4b6d96da 0x13025d9c4bb097a) (w 0x249c2604bb58676 0x134c2ce49278976 0x2ee608982b0976f 0x138a5ddc35d0685)) (q (w 0x44c2224bbd8386 0x2f0612e8086977f 0x100c20580cf086d 0x19c6338830c9787) (w 0x1682581cb030619 0x130c29b4bc5885e 0x1a8635986a0978f 0x1a625c6cb8d0ba9))) (q (q (w 0x1b14582469991f2 0x1a4e34986b30a6e 0x4d247cc0b704d5 0x2e341564b0580a2) (w 0x19fe33f86c09793 0x1b062ea8b4d0885 0x100a5a6c4c30b25 0x2b2c2df4bcb866e)) (q (w 0x2f3e2698536979b 0x2f460a7803f02a5 0xbaa5e9c2990cbd 0xc2c24c4bd5850a) (w 0x296e03b8a5a8933 0x90a24bc175092d 0x5bc0d8424382e6 0x6e60b781b88363)))) (q (q (q (w 0x16021dfc309077d 0x12ac2c145818956 0x126e0ba849a8b07 0xf0219fc305067d) (w 0x5c40ef43c18612 0x7860b881e083bf 0xef20f1c17103c5 0xc241e143bd8612)) (q (w 0x6de0b781b68787 0x257a122c1730489 0xc141a0495f894e 0x9060b982408683) (w 0xd8a2c2c4ab0b09 0x12a42954363860e 0x138e25384e28a57 0x14ba273c4a709cd))) (q (q (w 0x12a4294452f8952 0x139625384e48a53 0x255a533c17314cd 0x15458449af935e) (w 0x2b8e2558ae29613 0x2d1255ac1711569 0xc245b14b45860a 0x240e2ef890296c7)) (q (w 0x15c2266c49f0999 0xbf419645718946 0xd6e17f835a865b 0x133a1acc2ff06b1) (w 0x127c26844cf893e 0x15ce251857289a3 0x8da2b7c4a30add 0x128428d423782d6)))))))) (q (q (q (q (q (q (q (w 0x145e25085168a37 0xeca1d8c3010761 0x59c0d043b38602 0xcae17e832a8343) (w 0x124a194c2fd0651 0x5b4248449382da 0x25a623d89688923 0x298a213c0c3084d)) (q (w 0x17840ea4a63809a 0x2d6e2408b5a83ab 0x2da2301c0530c05 0x177c4b34b6988ea) (w 0x25e64bc895692cf 0x8fa579caf3110d 0x11ec4a9423f82e6 0x71e18281c697af))) (q (q (w 0x2552522c0131489 0x5a40e64955935a 0xd3617f834c839b 0x2e1a4c2c5e91309) (w 0xc041d149ad88ea 0x2dbe23a8b6e8747 0x122f9c5f30009 0x17bc00245f58bea)) (q (w 0x162f880048bdf 0x5f22f8c61f02f9 0x18940be461f8c42 0x5f6313817c8c43) (w 0xc32312c66b0619 0x1ca42ea430d8cde 0x175639285d48c4f 0x1822306c7190c19)))) (q (q (q (w 0x1acc30746098d66 0x184633386108c1f 0x19d2333c7110d6d 0x1c44302466b8e22) (w 0x182e388860a8c0b 0x17ba315c7110c55 0x1c4c30f45ef8e26 0x189638986248c3f)) (q (w 0x12337c7070dfd 0x1c1c33640058e0e 0x19d637386b88cdb 0x1882359c6e70d99) (w 0x1b9c18646218dce 0x181e3548606861b 0x1a9a343c6a90d0d 0x1aa42f946a78d52))) (q (q (w 0x19c635486708be7 0x192a31dc6590c75 0x19642fa464b8cb2 0x5be0b780188beb) (w 0x620c0c1810031 0x5c400c417582ea 0x5ce0b9801882e3 0x620bfc17f0031)) (q (w 0x1efc00c46598f5a 0x1ade3be80188d53 0x6235cc7c50031 0x1f3400c46cd8fa2) (w 0x1bfe3ab80188dcf 0x62383c7d50031 0x2c0c740198f92 0x46008818e8017))))) (q (q (q (q (w 0x63a00ac015031d 0xc0c249418f8f5e 0x124618184908927 0x1242249c49d0925) (w 0xc2c24b4491893a 0x126e252849a8e23 0x5d2389c1c312bd 0xbec32c41758616)) (q (w 0x196642286a885f7 0x1ada0c7c847031d 0x212c35c46a98f0e 0x1ae642b86cc8d6f) (w 0x1bfa366c8530dcd 0x216c38346e78ec2 0x6642780188dff 0x2e92383c5dd12c5))) (q (q (w 0x12045a34719890a 0x1ca60038a448e4b 0x19c23abc5db1359 0x97c00a47618822) (w 0x13e027837e8efb 0x7dc0c184e50a79 0x42c5cb47ad951a 0x1efe56585bc8f5f)) (q (w 0x1f16008800b02e5 0xb9a3e4c48114d9 0x254c3bf47cd8572 0x1f5650a8b808fa3) (w 0xd4a422c351169d 0x18440954353814a 0x184608585bf0e36 0x196a423c4c91355)))) (q (q (q (w 0xa9c27b484b9216 0x26b61fe827692bf 0x27462cb89d107e9 0x2c8a522c1050e31) (w 0x288c09f4b478a46 0x285c2234a238706 0x2e1e09f877e969f 0xe1c5cbc04306c5)) (q (w 0x7dc5464ba5871a 0x17da5ecc5370a7a 0x1f5422242cb8596 0xac0a947d58216) (w 0x26464c885c097b7 0x29b25eec07f077d 0x17d435e4bdf814e 0x2f8e42582ea97c3))) (q (q (w 0x1e8a30dc61b127d 0x2f9600880150016 0x9da5f3c009023d 0x2d7a5f4c23d01a2) (w 0x8ac13b4beb89a6 0x14dc284899097db 0x2bc4279499189a6 0x2fc60f9822497df)) (q (w 0x2fce06a80dd0f45 0x16fa5fac1c104e9 0xebc1a64bf793d2 0x2fee28485ba97f3) (w 0x27424d1c9a30885 0x1a8436249d18156 0xd4419184af0882 0x212e42582e697fb)))))) (q (q (q (q (q (w 0xb1408589a30b7d 0xb145fb8b809347 0x1c51e838c97ef 0x30061b18bff8086) (w 0x150c2214c038686 0x2854602c5bf0f5e 0x242c5c087151336 0x14ea603c10b058a)) (q (w 0x150c2df4c098a42 0x303609e877e9817 0x5ba607c0ab07e9 0x8ac4a44c11804a) (w 0x274614689d09827 0x305628b86710dc5 0x124260bc6cb0999 0x2b9c3484be197c2))) (q (q (w 0x123c1f884f30d23 0x30661d483510646 0x4fa60dc0430f45 0x115c4d14c1d8206) (w 0x145428989aa9347 0xbd40f982268a27 0x2840a7451585f2 0x19e41954c1f8202)) (q (w 0xe8420246798bea 0x308e29085389843 0x301622b810b1809 0x309608284570885) (w 0x1a725d5c0851755 0x2dc42204c2794fa 0x4cc03a809a96e3 0xea44d14c29826e)))) (q (q (q (w 0x30b6013840a9857 0x2f92196c6770659 0x2c0c1d94be58fda 0x130c0c884bc8767) (w 0x13360df84cc9607 0xc7a617c0c90809 0x152a234c46908d6 0x17dc3724c31891a)) (q (w 0x30d6358848a9867 0xf0261bcb53088d 0x30e6204840300fe 0x16ec2df81eb0a2d) (w 0x30ee26a84ba8a2f 0x130c54f4c3d866a 0x30fe2488546953f 0x14da620c3350975))) (q (q (w 0x16441754c43868e 0x166412785708b23 0x13342cb4c458b26 0x1a9423244cd8b26) (w 0x1aec2484c478cda 0x312e16680109893 0x303605080c91819 0xdc61b8836909e5)) (q (w 0x145a626cb7f0b7d 0x3ea28bc6710dc6 0xd1c25e4a5b94b6 0x2dc0a04c4f8982) (w 0x314e15c898498a3 0x1c7262ac34912dd 0x257c2224c578576 0x316605a834c92bf))))) (q (q (q (q (w 0x14da62dc32307e1 0xcd461c4bfb97f6 0x13545ec4c5d862e 0x28461044d5862a) (w 0x3fc039809c98bf 0x17dc382407381fa 0x318e06c840898c3 0x6c2632c9750b81)) (q (w 0x319e25e84bb005a 0x31a606b81af04f1 0x1e8a635c40d0b41 0x2e4c2028c6d81a6) (w 0x31c626e831e98df 0x31ce2148425063d 0x310263ac4d90975 0xd145d944d989b2))) (q (q (w 0x10bc18f4c418976 0x13742d2442f8862 0x31de28f85368863 0x167a63cc0a114d9) (w 0x29f42a24c7b8afa 0x130c2594c7d8e46 0x320626f85a498ff 0x160a641c1ed0449)) (q (w 0x2f92642c4e3030a 0x17d2643c2d705b2 0x19cc61b81d7075e 0x1f7c3f5844d0896) (w 0x2fe2644c4f90f42 0xaec4c24bf9874e 0x316e1d48c5a9917 0x316a646c101029d)))) (q (q (q (w 0x15e42d047278e4e 0x32465d68c66991f 0x4f24c8c2bb1321 0x1c545fd4c93814a) (w 0xd741c34bfb889e 0x248e1a58922992b 0x1102602c2c51809 0x1a2c4ca83f11246)) (q (w 0x10345a549239762 0x325e0e284e29763 0x103464ccb4b0fd1 0x32762af859e9937) (w 0xd0a64fc3370975 0x2e1a650c387068a 0x1ac33c4b879612 0x1104221801f0066))) (q (q (w 0xe1a33cc3f507e2 0x31bc3bf4ca386c2 0x1104637c1130742 0x123c2574ca596d2) (w 0x2494653c3210fde 0x329c2014ca9870e 0x2d44653c3a11796 0x258a655cca90696)) (q (w 0x55c13d87dd167e 0x10140a7808502b2 0x64458480d30236 0x1fbc4a984b30efe) (w 0xe1c1c589250642 0x1dfa4b1cb730fc6 0x31bc5b4477f98da 0x258c1a5836116a2))))))) (q (q (q (q (q (q (w 0x1f8c584cc070eb2 0x27ac485865b16e6 0x1c8c386893f0d42 0x2dcc3f18cab0fe2) (w 0x1fd4391870d0986 0x301e2bf85a0967f 0x1c2e19c870b0811 0x2cfe2d28b3f0ff1)) (q (w 0x1102636c57b0b41 0x31be654834b194e 0x1fc463784c30b49 0x2cfc5b987e30b56) (w 0x1c8c386893f0d42 0xf5c18f4b3f8fea 0x326c59f87e8994f 0x21f433d8358967f))) (q (q (w 0x1fac274836706b3 0x6d233dc0330fbe 0x9e4655c4df09a6 0x1f6c1cf87f30b4a) (w 0x28403585eb0172 0xe1c5ca832107f2 0x2dcc3f187a10fbe 0x152c1258572995b)) (q (w 0x32b443e4caf8a8a 0x1fac33d87f1069e 0x2e2c2078b730fbe 0x110c019834b1696) (w 0xea449f86a10882 0x1fa459f87e50fea 0x105c607434f9936 0xd3e1a787e68cf7)))) (q (q (q (w 0x24943858c1b0719 0x5043bf4b3f866e 0xe8420580a10046 0x1aac49889950882) (w 0xd2c1b0848b0d6a 0x1f8c19b8925071a 0xcaa3bfc40d16e6 0x303e1fa83f1003e)) (q (w 0x1f94491c3a91245 0x1f8c3f4840d0efe 0x10223bfc7f516e6 0x2f2c19b8b3f00fe) (w 0x1f945398922967f 0xd3c3f4877f167e 0x1dfe3fa8b730fc6 0x1f9a33cc3a90cf1))) (q (q (w 0x2c243fc477f8efe 0x27ac5b987e30b56 0x1c8c386893f0d42 0x248e3fa86270cca) (w 0x248c539ca731695 0x1dfc3f784c51762 0xd3c3fb87e90fe6 0x2d345fd477f8fce)) (q (w 0x248e391890b11fa 0x145e2dd836f0a2d 0x2e0449189e90836 0x14c427487df0fd6) (w 0x248e2d587f90ac2 0x2c2618b832f1871 0x1f9c3fa89230fed 0x1dfe1a787e90efe))))) (q (q (q (q (w 0x9da491c70b0f45 0xc645f98bc3010a 0x941b187a30362 0x24941c683490086) (w 0x13040e1834f167e 0x1dfc24d8c9f066e 0x2d365b987e30fc2 0x29ca5f9c5610b7d)) (q (w 0x2d361a787e9169a 0x1f8c3f984c518dd 0x1c3449f86a116e6 0x1f9c3fa87ef0e46) (w 0x30342024bfb881a 0x151427983a1087e 0x31bc59185890a12 0x1084584873317f6))) (q (q (w 0x1fb43f38b4b081a 0x27ac2478b730fc6 0x29f4386893f0d42 0x1fbc5c08af10e46) (w 0x1fc453987f50fee 0x19de31286768e67 0x1fa43bf8b4d0e65 0xb3c5f2434f869e)) (q (w 0x65c258473385a6 0x940d844c98992 0x19c4381856e8eff 0x2c6e1b98b1a969b) (w 0x2fee12883cf1699 0xe2a606c347070d 0x3542024c1b86c2 0x16ea656c3bb18df)))) (q (q (q (w 0x14da5fdc5c117f6 0x134c4928cb186ea 0xe2c02a87d09967 0xf4c21a47d186be) (w 0x2f2c2a98c9e996b 0x16822a9c4d3176e 0x1f444914cb78aee 0xc7c26e8bd89247)) (q (w 0x241e48389529973 0x2eea65dc3bb0809 0x134c2d24bbb862a 0x32e418b8c02997b) (w 0xeec27588e8997f 0x1f9c3e88923194a 0x2fec28485370986 0x1c542a087df0fd6))) (q (q (w 0x24fc35089eb1216 0x154c3f787230e1a 0x1fdc20685ad0fe2 0x13ae1b28b730fc6) (w 0x1fb42758cb71971 0x10343f085ad0ff2 0x6c2fa44eb8fee 0x12cc3d087df022e)) (q (w 0x14dc1d583e90986 0xd2c1ba8441088a 0xd941a186730fce 0x1f7c3f587e1062a) (w 0x32fc3f787e5081e 0x24fc39186a10e1a 0x1fb43f085ad197a 0x1f8c3fb840d09d6)))))) (q (q (q (q (q (w 0xd3c3f48c9916e6 0x6e1a785a91746 0xcdc4928b970719 0xc5418c84328757) (w 0xe3c023815087d3 0x154e05b8b5a89d7 0x257c3ac834b12c5 0x16ec2e08589058a)) (q (w 0x1fb42458b230a12 0x2854391870d0b0e 0x189c4988b8115e2 0xc541978ba48b13) (w 0x1aac38a85890b77 0x1f9c3f8890b0cb6 0x2dcc3f18b3f0b5a 0x1eb61ba87ac8b13))) (q (q (w 0x29ca2c4c5890ff1 0x32c45ec47d18b0e 0x1eb63d68b2291d3 0x1f42491c34b071d) (w 0xd1c5ec45898b12 0x1f4618a85ad174a 0xd3c3f48c9b0b11 0xd3c2d4801b1746)) (q (w 0xd3e12c80fe8037 0x1aac34589950cf1 0x19c438145898916 0x257e2698c9e8cf3) (w 0x27124b1cb6b0981 0x13e24e2c2bb0466 0x113c3f34a7383ae 0x2e5e3f4801b0ff2)))) (q (q (q (w 0xf025fdc34b1729 0x8c5b38c9987a6 0x2cfc1c680430f46 0x2f2a59fc337124a) (w 0x326e19b840900fe 0x4d40d880791785 0x2cfc1bb80250632 0x70c492838d0756)) (q (w 0x1f8424d84bb0982 0x30f40e18c87066e 0x126c26084bb12be 0x11243f08ba30b56) (w 0x1f9c2288759172e 0x1f8c19b87e90036 0x2d9a1bbc7e516e6 0x2cfc1d5c08300f6))) (q (q (w 0x2dcc3f187e506ee 0xebc01085f486ef 0x75c25884af0dca 0x7a4261851b186e) (w 0x148c27984f90a6e 0x1f7c1c38ba50696 0x1f9c22685b10f42 0x2cfe3f8848f0a62)) (q (w 0x1841f2811b010d 0xedc048855f0456 0x2e1c2a2854b001e 0xd2c21e84390716) (w 0x142429184f3063e 0xce425784c30a6e 0x1c3459f8321065e 0x27ac3508af11536))))) (q (q (q (q (w 0x123c49f8b810e46 0x1fbc5d185ab0fe2 0x1fd43f687e106ee 0x1f9c22887590fca) (w 0x6c2248b970fd2 0x249a048cb730fc6 0x303a1bbc4bb0692 0x1be21f2c87d0cd6)) (q (w 0x157c2a447e39716 0x2e1e2d58b96967f 0x1fac49f8b8b07c9 0x112c2568b730fbe) (w 0x1f9c1d4801b089a 0xf963f480910fea 0x19cc64483570be9 0xfc42a5801f00da))) (q (q (w 0x1a845788a9b07ea 0x123c49f8b811716 0x2e1c3f883e50fde 0x11343d087df0fd6) (w 0xea43f4801b0896 0x12243f387f50122 0x31d200dc01b0fd2 0x7040d840918662)) (q (w 0x1e8633c8cae87cb 0x6e5cb85a90035 0xfd2199c3330719 0xea41f84b738752) (w 0x197e2b0865e970f 0x1abe05383a90d5d 0xaba5cbc0d1029d 0xae438e4c379332)))) (q (q (q (w 0x31d61158274987b 0xc541a28c551749 0x321e085844298ab 0x32261d4893f0d42) (w 0x14dc0e2873305e9 0x172c17a47338a76 0x166c2e847338e66 0x329629d853705de)) (q (w 0x167c658c53505e5 0x168265bc5c30b96 0x15f42d34cb98afa 0x14f4292822317ca) (w 0x18041574cbf8a6e 0x32dc65287329983 0xc7c1bc85368e67 0xc34380857286f3))) (q (q (w 0x110c11983a70a8e 0x9e43508a9b0fb6 0xffc36286bf0216 0x32846548759036a) (w 0xdcc2358b95070e 0xc7c123848f06ca 0x134c26e8be50fde 0x14dc0e282210986)) (q (w 0x16a465b87f50a76 0x11241ed85ab0fe2 0x1fac3f687e10e66 0x17a43ee87e70fbe) (w 0x176c3fc85e10fee 0x2f92399c5e50fe6 0x137c29d82211972 0x1fe43998cbf196e))))))))) (q (q (q (q (q (q (q (q (w 0x176c3ee87f70fe6 0x6c2f485e10bca 0x2fc42e8401b970a 0x1cce29b81c50b36) (w 0x1fa23acc33712c5 0x134c25d401b8036 0x1fae2cd85368fc3 0x160a3f6cc650915)) (q (w 0x1fc62cf87ef87ba 0x89a3f9c4611899 0x54a113c1850312 0x1fc0b74963818e) (w 0xe544004b858052 0x201a626c80717e3 0xe7c4084c65873e 0x322e2278c8a994b))) (q (q (w 0x1e9a654c45118a5 0x31944084cb78236 0x260e1ca898298cb 0x1cd265fc2991029) (w 0xae41744cc38192 0x331e2108756998b 0x20544f384211985 0x332616285c09987)) (q (w 0x32da265c4cb0a25 0x15c1c54cb7823a 0x333631682029997 0x333e086810f0be9) (w 0x25ae15d896b1575 0xb9a668c36f0a35 0x1e9a147c2b5051e 0x334e40580150022)))) (q (q (q (w 0xf96012820d07c9 0x2dba66ac21f041d 0x2c6694cd788a2 0x336610c821099a7) (w 0x85266dc3d3077d 0x85266ecaeb036e 0x83a55ac213156a 0x29c4e74cdf83c6)) (q (w 0x33860d284bc939f 0x14ea671c4ff0a75 0x17c1c64ce58a3e 0x2f761e98bdc99cf) (w 0x2d3e1d48b4f18b5 0x33a62238a1707e1 0x334a33cc6791889 0xb3417a4c459016))) (q (q (w 0x33ae2f4893e99a7 0x33b616882cd1889 0x33be0998075026d 0x83a678c1c3036d) (w 0x18dc1014cf3834a 0x33de0858a7a99eb 0x33e60828481027d 0xa144f8842d0e85)) (q (w 0x33ee10f853a93e3 0x1e3a09dc13b0ca9 0x33fe3cc8cfd873e 0xb1453d8acb1619) (w 0x193438a86569597 0x34060c882048caf 0x1682681c2330a8d 0x1022642c5a5190a))))) (q (q (q (q (w 0x9aa682c403170a 0x86429d4d078466 0x276e4ed86c69a13 0x26ea685c637040d) (w 0x11e2686c1ff072e 0xbaa687c95700be 0x326420449c7938e 0x344e19c8b251a23)) (q (w 0x337268ac0d9134d 0x1f40b94d179436 0x255c06c89509a33 0x6dc0c181e29a37) (w 0x11468ecab519ba 0x24bc0aa4d1f99ba 0x343c23c89571a43 0x5bc59a8d1e9a47))) (q (q (w 0x210c1c68339066e 0x255c0aa895108f2 0x25c07d4d259a1e 0x11e44978d24812f) (w 0x3496687895702aa 0x349e10a80451569 0x343c4ab81551a4a 0x34a613b8cdc9a4b)) (q (w 0x210c0b783ab0102 0x348c0aa895108f2 0xe2a695cd0f12ae 0x1c7c6928d2b0a0a) (w 0x34ae687847912a2 0x208c10d82ef0ef9 0x26fc566896b0abe 0x201c2d685ab114e)))) (q (q (q (w 0x1d40e481ed04f6 0x269c10982150102 0x3494691871f1a56 0x174c0aa81530202) (w 0x11e4687889f12ae 0x124564477d92a2 0x254406989a7042a 0x255c23c877d1a36)) (q (w 0x14442de496b9a1e 0x2c5414289c69a47 0x174c08e815102b2 0x201c06487430142) (w 0x255c06989a701b6 0x343c3be8d1b12a2 0xbb24e3c96b0322 0xbb62e982b9050a))) (q (q (w 0x228c2d48b41137d 0x84410f85ad114a 0x266c4f482af0392 0x1d0c17688231a1e) (w 0x284c11988a70192 0x42c4b581910142 0x201c44589c70ed2 0x25444ab877d01b6)) (q (w 0x34961048d169683 0x1244f783ff1665 0x2b44692821103b2 0x229c5a0863f04da) (w 0x34c4d38a130466 0x42c68784791a36 0x6444e387691116 0x254406d880712d6)))))) (q (q (q (q (q (w 0x27be4ab877d0142 0x266c54981c91a2d 0x229c119826f0c7e 0x27bc16288ab0b52) (w 0x343c23c8d1b0142 0x255c3be80db100e 0x42c4b5819112a2 0x25ae44589c70ed2)) (q (w 0x114599833719b9 0x269c4b58151008e 0x1df468d80db01a6 0x255c687847912a2) (w 0x25ae1a283408efb 0x21924e3c40b080a 0x2a4e45289ef872e 0x2ab25a0c1e7152d))) (q (q (w 0x6ac13c4aad89a6 0x5c40b782149a1f 0xc141838b329a2f 0x346e02f871e9667) (w 0x34a428282771a39 0x11c3dc83ab0102 0x21dc68d805f02aa 0x11e43be847508ee)) (q (w 0x255c23c8ac912ae 0xcdc0248cdc9a3b 0x1ee4692c38d0716 0x346c68e80db01a6) (w 0x11e402f847710ee 0x1df63be847512ae 0x1ee2275c05509d5 0x26ba68ec0d901a6)))) (q (q (q (w 0x34740a9814f0756 0x11e419b895709d6 0x70c0d84d2992a2 0x26ba0d8c4bb0982) (w 0x10b40a984050106 0x1d0444c80c912f2 0x25444ab8285050e 0x474176876692f3)) (q (w 0x2840648d1d0e82 0xb7c4aa815302a2 0x25444ab819b12f2 0x2bfc3be87e71116) (w 0x2cd44d749559a52 0x255c06d8153029e 0x262444a497992a2 0x157444b4d2b873e))) (q (q (w 0xab425a8233091a 0x18c412d899b0e1a 0xacc10280150c5e 0x66c17c82f50442) (w 0xc8469587e7126e 0x40404080830816 0x1544d78d1d029e 0x254423c89bd12ae)) (q (w 0x34a457f877d1116 0x25e44028955162a 0x224c0e98aa29a57 0x284c11988970b5a) (w 0x28408082f50566 0x2c54695815302a2 0x25e4402819b12aa 0x255c3f38d2915fe))))) (q (q (q (q (w 0x24bc0a849558efa 0x36406989b7134e 0x255c23c838112a2 0x1fa2551c95508ea) (w 0x228a694c77d1366 0x16b41578d2b83a6 0x8cc17a88a70566 0x34a4321865304de)) (q (w 0x255c551814f0202 0x255423a87e90336 0x16b44514aa38efa 0x74c697c8a71a5b) (w 0x1fa415682af0466 0xacc17a4d318efa 0x34a43298d311a67 0x2a8c050814f0202))) (q (q (w 0x255423a87e90336 0x53a551c9570efa 0x54a694c0d30756 0x34a44d789a701b2) (w 0x11e44ab833709d6 0x34a64aa847512a2 0x2bfc4bc8aa3100d 0x25e64aa84751a52)) (q (w 0x4740cd82ed0ed1 0x36c4d38743100e 0x54405080d90192 0x25444ab89af02a6) (w 0x1df44aa84750fd2 0x34a457f8979162a 0x66c13d880685db 0x196c48082050322)))) (q (q (q (w 0x2043b482b905d2 0xbb4069814f0236 0x255c2e98d2915fe 0x255423a87e912a2) (w 0xbb64bc8b150efa 0x255624d8c95063d 0xc7a4bcc9f1100d 0x123427c49f19472)) (q (w 0x29de02d8a769473 0xaaa551c1d31565 0x2ae61018ab39572 0x1b5610186d509ed) (w 0x1302694c0d3029d 0xcdc0d84d31866e 0x74c2478aec9a6b 0x90c13b4aed8336))) (q (q (w 0x34de13c81b5030a 0x2e4269cc92f1401 0x174c67b8457058a 0x6740ca8a969723) (w 0x33dc1628bcc9a77 0x15744df8a750abe 0x2bb424b88a70b52 0x1fa457f85d309d2)) (q (w 0x2f363b4888b0efa 0x1d0c09480e904d1 0x1944216860f131a 0x1ebc50988a90caa) (w 0x229c56682330ac2 0x16c422b82c50b5a 0x255c0a284050202 0x1fa40cd888b05da))))))) (q (q (q (q (q (q (w 0x16ac45540e98efa 0x201c5e688a301d2 0x2bfc50581010ed2 0x514205832104ee) (w 0x224a074c2ed12ae 0x183c0954acd8b56 0x2f36156860f8caa 0xb142d688970466)) (q (w 0x224c56689bf08c2 0x29ea566c4750202 0x157c2d489bf0cae 0x2bb424b88970aba) (w 0x1d9c4028acd09d2 0xc8407484750fce 0x20c57f82770816 0x3c1d5811b0102))) (q (q (w 0x282c080877d1a72 0x1c7c1768957028a 0x125e119854881d3 0x16b4451850b1721) (w 0x270a32bc77d0fd2 0x22a44dc88f50ac2 0x34ba4e1c9570ba6 0x12b445489c30bf6)) (q (w 0x270e3be87e90336 0xe261ff838918e5 0x2cc45ab83ff1245 0x228a491c50b091e) (w 0x195c45389231836 0x1da432189c115ce 0x201c06487431386 0x2844ab80d901b6)))) (q (q (q (w 0x8cc403492381d2 0xe324e1c95701b6 0x195c4534acd87fe 0x66c491826f1386) (w 0x36c06c8a01100e 0x1fa44ab80a101a6 0x55444587690efa 0x22ac074895714ea)) (q (w 0x3a40aa89568caf 0x208c0ac86569247 0x270432d82eb0caf 0x66c17685d304da) (w 0x1fa4074895b100e 0x270e4ab80a10efa 0x1d0c4e182850cad 0x256c40382ed0192))) (q (q (w 0x3a40aa895701d2 0x22fa32bc39f12ae 0x19dc19449c394de 0x11d4402432985fa) (w 0x3a44ad8677900e 0x2a6c2a44aed92ae 0x17ee2fd88a89663 0x1df42fd84751671)) (q (w 0x17ee27484ad0a62 0x27c21c4c0130711 0xe2463685a91612 0x26f400980c90bf6) (w 0x255c57680a10cae 0xe242d58b008713 0x11d43a043898cae 0x11d43f345fb8e86))))) (q (q (q (q (w 0x17ec1c486578fd2 0x28044ab80c90efa 0xe264ab80d301b2 0x5523f3c23304d1) (w 0xe2607489570712 0x12942538c9f115d 0x195e3be865695db 0xe261c48a1b15fd)) (q (w 0x2ce645284751129 0x225a316c62d0401 0x22625c8c8a708ea 0x27c24dcc9b908ea) (w 0x27c6009838d065e 0xe2c1b08a9d1601 0x127454b4d2f8cae 0x18dc6974d398606))) (q (q (w 0x2bfc0cd84b30d8e 0x256c33b8321066e 0x34c500865701d2 0x130c4ab892301b2) (w 0x26e44ab4d2f871a 0x22a24dcc28d0b4a 0x2f6269ec89908ea 0x2c042478b910b52)) (q (w 0x12d46a0cc1b1a7f 0x66c13686431232 0x2f2c2018aff0642 0xc64050865707ae) (w 0x2ce40698a0113e2 0x34bc4dc89bd0712 0x248c06c80c90bf6 0x3a44ab895b0cee)))) (q (q (q (w 0x2e442b089be9a87 0x13e26a2c5ad0b56 0xc840e9838f0696 0x327c57f848f096a) (w 0x4c32b849b1722 0x248c06c80d31402 0x12fa6a3cb0112ae 0x6440cd8aff066e)) (q (w 0xed424d4d498cae 0x2c5c5e58d3506c2 0xed46a34b178026 0x34fc25a83210806) (w 0x190c57389190632 0x26e40508d4904da 0x19dc06485fb1a5e 0x26f44f88b1715fe))) (q (q (w 0x248c06c80d31402 0x3a44ad83891672 0x2a1a4dcc77d12ae 0x35145c882331a82) (w 0x2c5c57f89b90b5a 0x350c2ce8d3d1a92 0x256c33b877d1a5e 0x27c418c80a101d2)) (q (w 0x248c06c80d31402 0x26f41c48b3912ae 0x1022074c923159a 0x11e21c4c349068e) (w 0x74c55c40e981d2 0x188c1198ab29247 0x1014013896a9373 0x9413c496b8816)))))) (q (q (q (q (q (w 0x2acc10349f19a6e 0x9401384c09403 0x196c4808958950f 0x269c1cf86cc9567) (w 0x26be4d780e89573 0x9e258bc4370809 0xbb44ab80e90292 0x66c58986229a5f)) (q (w 0x34fe13c86769627 0x9da6a0c3211626 0xc845898677047a 0xbb40a483bb0816) (w 0x2bfc32b895701d2 0x2bfc6a086569627 0xbb44ab80e90292 0x350e54d854a9a83))) (q (q (w 0x19dc31182331639 0x102c1d0808504ee 0x5245898b911a82 0x26bc4ab80e905da) (w 0x2c0432b81d315fe 0xf7412e809e9627 0x34f258ec55d010e 0x130c134828d0b3e)) (q (w 0x18c44c6870d0966 0x350632b819b0c46 0x15446a0823d0ced 0x56c2fd8b1d0456) (w 0xc845538b1502b2 0x16a42058405137e 0x2c4c2478b910776 0xbb40a4814703a6)))) (q (q (q (w 0x3a432b8711135e 0x2a9e5808aff12ae 0x351469e8c9518e5 0x8143178a9b0a92) (w 0x9dc33b819b0466 0x102c20483a1010a 0x26bc17681491416 0x3a423c8657137a)) (q (w 0x16b45c88aff12ae 0x160c12b8bc0937b 0x5240a384370b3e 0x16b42d589af01d2) (w 0x255c0ad8479065e 0x2a9c4de83fb05da 0x165c1468d3e87f7 0xfec2128d3d1a8a))) (q (q (w 0x3a40a485d3081a 0x1c3425984c311fa 0x17ec57f89bd0642 0x2a9c176895702b6) (w 0x8cc146826887f7 0x34bc2d286771a7a 0x255c0ad85fb07f6 0x26342d68b9105da)) (q (w 0xc8438684b30986 0xfee5538aff137a 0x2c541fd819b1a7d 0x18c4480865b1576) (w 0x195c17681490ba6 0x16ac4df8aff12ae 0x195a1fdc0e9154e 0xbb40a48d3f128e))))) (q (q (q (q (w 0xfec0748aff12ae 0x155c1c4895487f7 0x12fc576840907a6 0x12b419b8b670982) (w 0xbb40a48a0b07f6 0xfee4ab80e908f2 0x9840d8848d15b9 0x2e441d083370efa)) (q (w 0x1540b78b670776 0x524505847900b6 0x18bc54d82ed12ae 0x195c1fd8191040a) (w 0x9dc33b45d381d2 0x5bc5b380850ba6 0x282c02d805507f6 0x3a423c82ed0292))) (q (q (w 0x160c2cf45d392ae 0x14bc26283191a7a 0x141c2d5853d1672 0x12d4259848f1602) (w 0x70c11c8aff0322 0x6d40c181df0382 0xc8411e8b910932 0x9dc042840b070a)) (q (w 0x5bc3be85d30372 0x282c02d805507f6 0x11e417689570292 0x64432b89db01d2) (w 0x3444bf40e987f6 0x3c07141b981ae 0x6e40aa41df800e 0xaac0c88c7485db)))) (q (q (q (w 0xe1631b86010402 0x9e413a80d71a31 0x11e60cd88a087f7 0x14be5ec83470719) (w 0x8022e9c4d30979 0x70455f45fb8322 0x6d40c286578306 0x19de13b827501ae)) (q (w 0x25422fdc5fb04e9 0xafc15540e981d2 0x644554422d845a 0x1df61a38a3c857f) (w 0x28f2480c50b0b79 0x4740a84951868a 0x255e247854692ab 0x138a4d7c4dd0a6d))) (q (q (w 0xe4c40e49bd8982 0xe5445249bf9046 0x11e440349db90de 0x2a9e05b83f488f3) (w 0x1dca55bcab70035 0x2bfe3cc8abf8206 0x1e643c483930f1d 0x2c4e4df882c9603)) (q (w 0x2c56416839f1045 0x1e2258ec9151141 0x2be43134b398726 0x1ae25c8c2bb15f3) (w 0x2f0645d80110016 0x31d610d82170015 0x34be10781ef03c5 0x440058171041d)))))))) (q (q (q (q (q (q (q (w 0x44005816f031e 0x1640a94d3d831e 0xfc6084d3f818a 0x2dba608c211041e) (w 0x5469e4b6f8752 0x2c00886a89a7b 0x35063c980150f26 0x2c00880150f55)) (q (w 0x8646084d45904e 0x6a4065827a9a8f 0xea42b089a29a93 0x35361ca881c9a97) (w 0x313c19f4d4f9046 0x9ec0408b96867f 0x35462d5883284f7 0xefa6a9c3210981))) (q (q (w 0x10241df43d587aa 0x355e1cf88b69aab 0x21c26acc39510e9 0x14946844d5b872a) (w 0x2b5e1ca8ad69a13 0x1de26aec39f0ee5 0x8526afc44f08a2 0xe543d84d618352)) (q (w 0x25ac0d580649ac7 0x218c1c988949acb 0x1ddc210872a9acf 0x226421087409ad3) (w 0xe261c484e49ad7 0x35b62fb86bd0925 0x229a694c11b1a51 0xe544514d6f9ab6)))) (q (q (q (w 0x35ce06d8a529ae3 0x35d656f8ad715a5 0x5526bbc13502c9 0x35ee68c8d7980ca) (w 0xc5418c83c1162d 0x35f61ca8862962f 0x35fe21083930e79 0x35fc6c0c39510e5)) (q (w 0x360e230889a9aff 0x1d9a6bfcd7f11f5 0x23626afcd5f1b06 0xf6c2374d83873e) (w 0x1a3e3478b7288df 0x1cf26c2c48f1019 0xe7c4d34d87872a 0x4c41bd80509b13))) (q (q (w 0xa40a9437b825e 0x36361ca88609b17 0x21b253acd5f14e9 0xa41094d8f872a) (w 0x16b424c4d918046 0xd245de4d938a0e 0x16926cac59f0b42 0x160c1ee8317177a)) (q (w 0x17642994d979b2a 0x366e10482749b33 0x17c26cec4c50a65 0x134c29c4d9f8cd6) (w 0x1c8c53e854a9b43 0xe543c44da38bd2 0x369e26f853c9b4b 0x35026d4c21d0a79))))) (q (q (q (q (w 0x1e0a6d5cc811972 0x1e343aa8ca99952 0x36b62e882d7059e 0x1e0c11583a91b45) (w 0x295c179825f0f1a 0xf7c2d485cb0f36 0x14d4639831f0f16 0x10343c98dad0a46)) (q (w 0x1e1c26e878f01d2 0x134c3ca859b0b56 0xea45fe87889b47 0x57c216878b1942) (w 0x295c629878305ea 0x16ac2d487970f36 0x3a43ca840d0f0e 0x32a2629c7550f1e))) (q (q (w 0xc7c1b98c53059e 0x11a41ed878d0eaa 0x3a43c78da30892 0x137c26e84d31a82) (w 0x10343c987870986 0x170c2cf4c539b56 0x1112629cc530a6e 0x19fc2574ca986a2)) (q (w 0x30e400483408cff 0x3a46454da38782 0x74c66682e49917 0x36ae0e984f4999b) (w 0x12f26d6c44f0f19 0x10644e84daf89b6 0x1fc13b8cf093a3 0x11c0904db18012)))) (q (q (q (w 0x22ac2f088e0808f 0x267c4114a27944e 0xb642e8499f9686 0xa145f14b4388d2) (w 0x246c2ea4db38bd2 0x7ec29d491b891e 0x227c20a89c29b6b 0x105420c87429b6f)) (q (w 0x1d4420b88a89b73 0x108439f4dbb9b72 0x10843964dbd90f2 0x370610d82f89b7f) (w 0x90a13dc0d104f5 0x155612b8555010a 0x36ee6dd8dbd110d 0x370e39e841710c1))) (q (q (w 0x2e726e2c25704e9 0x1d2a6e3c403068e 0x229a6e4c8a3082e 0xbca6e5c74f082e) (w 0x34f26e6c21705a6 0x83a6e7c53b03f6 0x1f41214dd18082 0x332a6e9c27904ea)) (q (w 0x33c3c54ccb8696 0x375e06780fc9bab 0x376616882cd1a81 0x84a692c0571a49) (w 0x8846a04dd19ba2 0x1f8c2a54ddb8446 0x84a3f1c3a916e6 0xe326eec1c50386)))))) (q (q (q (q (q (w 0xc542974ddf8efa 0x37861b1838a8a5f 0x16946dd4de3862a 0x2ccc3d84de5881a) (w 0x40d04de782de 0x1b24365862b0c4a 0x624f81bd099e 0x68611182211889)) (q (w 0x224115855f04bd 0x27a409482ad0b7e 0x226162860d1336 0x4c409b803900a1) (w 0x2fc06287a68073 0x4c6185849a80a3 0x2f7209bc3091709 0x12a429641bd87fa))) (q (q (w 0x14b62538bbc8937 0x334a0dcc0db0371 0x36e46de462b82ba 0x2c6e1838b1a8d93) (w 0x2aea028c0c700a1 0x12045df4abb8bba 0x1f1600a87c4970b 0x2c325dec5d717e5)) (q (w 0x12145534b0d8bb2 0x2dce23e8b72954f 0x4fa5dfc4811849 0x12044a94bdd890e) (w 0x309623f8c5a97e7 0x25e2628c48518a1 0x11ec675497985be 0xbb64ad82ec88f7)))) (q (q (q (w 0x367262dc16d1a71 0x17a41734ceb8bbe 0xece18083b29a73 0xd625a6c4a31699) (w 0x11fc393435985fe 0x34960038d248e4f 0x3652565c5d91595 0x62c5a14d9594de)) (q (w 0x177e2ef891e9687 0x2d8248fc5d71691 0x62c5384b4988fe 0x2a0e2ee8a8294e3) (w 0x2d3a289c4a10a25 0x11f46744b4f88fe 0x132e24f84ca96c3 0x1aba3f9c5db0fe5))) (q (q (w 0x59c69d46af8902 0x211e24f884699d3 0x3592242c485139d 0x120c5fe49cf804a) (w 0x1a06243868097fb 0x162269dc5e30cd1 0x63c3e2458988ea 0x19ee23b867a8f8b)) (q (w 0x2c2223ec47d170d 0x179c5ea4b098852 0x211623f8844970f 0x2e425eac5dd18ad) (w 0x120c60c4b918bba 0x26462f489908907 0x9e260cc0231859 0x46c1bd4c2d8352))))) (q (q (q (q (w 0xdee00782cd011e 0x2dbe228810b16dd 0x2f9a62bc48f0961 0x35960aa8be7800e) (w 0x1436287850d1355 0xb46cec4b919e1 0x36f616782f29b73 0xe543b14de99a7a)) (q (w 0x37b60f881e29bd7 0x8446f7c5010092 0x37b26f8c05f1592 0x2a326f6c20f1ba2) (w 0xc8c2594df3862a 0x37de0688b1e9beb 0x6d26fcc4c31845 0x37ee6e982430012))) (q (q (w 0x12a429c4dfd84a6 0xc8c4664dff894e 0xd042044e0190ea 0x380e6f6853a8683) (w 0x1392702c02304f1 0x46c5cb4df39be6 0x38260d58d949c0f 0x339c705cde31479)) (q (w 0x383e024838a9c1b 0x3042708ce0904f1 0x313c2734e13808a 0x37dc00a44e7897a) (w 0x1fce2b087f29c2b 0x2df270bc0c7029d 0x4c425d4e1982b2 0x38762d48dd29c37)))) (q (q (q (w 0x334a70fc1c11ba5 0x134c2cf4e2182b2 0x36c4f8895a9c47 0x389e02d83329c4b) (w 0xe8a714c23904e5 0x6a40b743a3864e 0x35c68b4e2b87f6 0x96c2cf4e2d81a2)) (q (w 0x17402b86a89c5f 0x167c12b82769c63 0x38d600a8d169c67 0x86c0c78c750022) (w 0x5435b4e37842e 0x86c10b8c750022 0x4400a86fe98eb 0x130271cc8bf0016))) (q (q (w 0x34459a433f867e 0x38ac7168a0d1c77 0x282a715cb3300be 0x38f6006897f0372) (w 0x229c4458b7310f1 0x39061a884469c7f 0x390e44285611111 0x2f62722c35109f1)) (q (w 0x20aa1bec53706fa 0x113c4194d519aa2 0x3926292853a9c8f 0x1682725c1db041d) (w 0x1c4c1c64e4d884a 0xe1a728c2131c9f 0x71e0e3853b0a02 0x9da729cda50f1d))))))) (q (q (q (q (q (q (w 0x37543964e55819e 0x395e28e853a9bab 0x151236cc6d909f1 0x70c6e94e598752) (w 0x22ec2b088c29cb7 0x15845e048c3917e 0x4400a86ff134a 0x5d2461c8c30016)) (q (w 0x12940058011002a 0x397e0d584e69cbb 0x44730c01502dd 0x158446b4e63831e) (w 0x115c44c4e6591b6 0x86c1794e678eee 0x303660684e29cd3 0xe2a320c6411941))) (q (q (w 0xac13c4ca18416 0x39b61ff80e09cd7 0x1682737c41916e5 0x3812738c57b07b6) (w 0x82429e4e05804a 0x37ce6f9853c9ce7 0x9d273ac0d504ed 0x1c845de4e778356)) (q (w 0x25d45de4e798bae 0x88c29d49758916 0x1fc63f885a49cf7 0x136c3f84e7d89be) (w 0x3a0606d8d0e9cff 0x1cc2728c05f1ca1 0x2c3a38011002a 0x2c00c47478e8e)))) (q (q (q (w 0x3a0e45980150022 0x3a1600a800b02e1 0x54008800b0f61 0x66c400486990d2) (w 0xf2c1944e8790d6 0x3a2e29a859e9d13 0xc1c1c38d63134d 0x341828013002e)) (q (w 0xac42f684b09ac7 0x74c3d382330336 0x1adc6e9848f0216 0x1ae437380190f72) (w 0x356a2f6c1810f46 0x123c19088a7070e 0xac23d1c4b10966 0x23240e982330216))) (q (q (w 0x266c38687a30ede 0x1e8e102862f0c62 0x123c10288ef0961 0x1e8e3d18813101a) (w 0x2562746c2c119d1 0xd441944e8f8c6e 0x111425783a9074e 0x3a3c35186c7190e)) (q (w 0x2034085848f033a 0x3a43ad88131012 0x3a4e4d889589d23 0x42c1588e958ca6) (w 0x232445681cd0466 0x6640c9876f1092 0x7363d18e910336 0x12c23d1c23904e9))))) (q (q (q (q (w 0x123c0e9819b11e2 0x73444b8891100a 0xe9c1ca8358839b 0xac4643844503a2) (w 0x42c317899b142a 0x224c119819b040a 0x22c440788a311a2 0x3a40e68771118a)) (q (w 0x97c07a8098839b 0x17b4122800b115b 0x91c0e641b38366 0x6c0d98067002a) (w 0x32ac3d141b381d2 0x57a0e6c009002a 0x23c61fd82790196 0x2fcc748c1030ecd))) (q (q (w 0x314c2ff8e97827e 0x23c40c8802902aa 0x17fe07482211c0a 0x47c2ff8cab0bd9) (w 0x16ac2d481b3039a 0x2c6c26984c30892 0x137418f836508d2 0x39c42c389c30b3e)) (q (w 0x6c5cc82211ac6 0xbd42e885a101d2 0x57a0d9ca0f05e6 0x34dc079843501b6) (w 0x73412288ac839b 0x6cc003800f0022 0x168426e84d308d2 0x174473889c30b3e)))) (q (q (q (w 0xbd46b185870b52 0x283c5cc82f30442 0x7360e986d48367 0x6ce1798e8b0365) (w 0x123c6d586f70a8d 0x68613a81a08bdb 0x319a2f6c2330bd9 0x1bd410045ff89a6)) (q (w 0x123c0cd86f58a8e 0x98411985ff0d6e 0x63c0b78e5d0342 0x3a0c1108be503a6) (w 0x440058bc10b56 0x15d42be87c5002a 0x283c0d9855f0956 0x68617982211732))) (q (q (w 0x32720d9c1d31401 0x12c42a386f78986 0x123c0cd891914fa 0xaac35b86530ca2) (w 0x9840ff81d30bfe 0x33545f248ad8466 0xacc2d58e83115a 0x39742d48bc102e2)) (q (w 0x54008800b02de 0xb4c0c785871386 0x3112456c1a1059e 0x2c0b788ad04ea) (w 0x270c00887c5002a 0xb3c169818f0b0e 0x12a429b48ad8342 0x173429f48f1894e)))))) (q (q (q (q (q (w 0x88c0d084df0b3e 0x15d42cf41a1915a 0x22b624788908b9b 0x280643283511115) (w 0x37425f2c1131d21 0x7241074c9d836e 0x29439f4cd58322 0x74c4074e71816e)) (q (w 0x3a6605084049d23 0x178474dc4211695 0x3a7607488a70e9e 0x1b9c4d384510f71) (w 0x5400589a69d3f 0x78c1084ea18022 0x1d52751c007004a 0x200a752c10b0226))) (q (q (w 0x39c67388735014e 0x2fca753c5cb0a71 0x3a82754c2031282 0x2c35b4ea1913e) (w 0x3aae4578011002a 0x201c4518a911141 0x3a9c1794ead914e 0x17542c784b09d4f)) (q (w 0x80431889b10e1a 0x2284247819b1d5a 0x22a4453880701d2 0x7fc63388a303a6) (w 0x163e074801b0262 0x2f02757c2cf05e9 0x6842c74eb1802a 0x87c11185a90b56)))) (q (q (q (w 0xd2c27b458f9d4e 0x39bc43c4eb38a12 0x8ac13b80a101b6 0x18c44cd89cb0562) (w 0x1f8c43c4e6f8c5e 0x28406d848f1bca 0x12f413c822b1142 0x39bc100819104ea)) (q (w 0x56c3b487430216 0xbd4754878f1c32 0x3a843f481d3059e 0x229c44588a31152) (w 0x4c40d0858f01d2 0x88411185a90b56 0x221a2c7cea7043e 0x1ac424585e107ee))) (q (q (w 0xc8431886351396 0x64425d8de50402 0x2e8405080c701b6 0xac4115827704ea) (w 0x1f8e0e980e91d2a 0x189c11586370bf5 0x11443bb85e1171e 0x17ee0e980e90fc6)) (q (w 0x17843f1ce8f0c4d 0x17ec08587770fd3 0x342c31345fb81d2 0x178475ac19b1d1f) (w 0x3a43bb875b0ede 0x178411988dc9d6f 0x266c2ea82b11462 0x2564074862f1362))))) (q (q (q (q (w 0x17ec6338eb70216 0x3a6c3a545fb83a6 0x178422882f502b6 0x3a0c4698771059e) (w 0x16ac09881a10bf6 0x6c11082230b52 0x3a9c10f858f01d2 0x1fa444c45fb9c32)) (q (w 0x6842fd87e99126 0x163c074801b0b56 0x1fa22fdcea7043e 0x2fcc3cb47e981d2) (w 0x3a449f89eb0fc6 0x74c7544e9b8bc2 0x3a6c469879d1d6f 0x3a400d85fb0fd2))) (q (q (w 0x16ac753821f0b1e 0x121c511458f8342 0x1fa62ec85d48bf7 0x9ba511c1031925) (w 0x93c0be4c938462 0x28ba74dc4a30376 0x1862753c99f0afa 0x2e2c71f4b219642)) (q (w 0x125e1d484969d73 0x8dc2b7863b0e09 0x157c635456f8496 0x31ae0818bc88c77) (w 0x3aee25584a70b39 0x2564407819b1189 0x1c1c4154ebd840a 0x178c46c4ebf91aa)))) (q (q (q (w 0x142c6d54ec18bce 0x203c2d688129d87 0x3b1e1438be29d8b 0x1112764cdd107f5) (w 0x24c45f94c37986e 0x3b361cf88789d97 0x34e248ec91d0b29 0xb1c1654d398532)) (q (w 0x54408e897e858f 0x117422c86728597 0x3b3e2a08dd288b3 0x17da0d6c1ad1769) (w 0x220a5dac2030396 0xa042fb4ed19d9a 0x162c2de4ed38516 0x46c4fe4ed58a66))) (q (q (w 0x3b6667a86269daf 0x1e2a76dc0a10279 0x1b0c2584edd827e 0x3b7e57384f48d87) (w 0xcfa770c0570421 0x43c2f54ee3950e 0x36be0d28dae9dcb 0x1d92280c5010715)) (q (w 0x3b7c3f44ee78206 0x33043134ee98a16 0x87410c87b49983 0x3bb633287069dd7) (w 0x2832777c0e917a9 0x46c0a54ef18202 0x3a4485414b817e 0xb9c77ac65b1de7)))))))))) (q (q (q (q (q (q (w 0x3bde15d85dd05cf 0x13be2e084ef0889 0x189a77cceef103d 0xb443da4efb9d96) (w 0x3bfe0ae82f89dfb 0x21e408985db14d5 0x264e3c5899310ee 0x1ed2555caab10f1)) (q (w 0x3bfc315821b042e 0x3bf61668efc9dff 0x1fa277ccaab1df1 0x36ec5a54f018dda) (w 0x21846f8853a9e07 0x21e476683951106 0x17aa4c9cef91326 0x11845e64df18166))) (q (q (w 0x283a77cc2c50206 0x33c429e4f0584a6 0x3de12c80f69e0f 0x321a784c02519e1) (w 0xf2c2b94f0b88a2 0x3c3e2d588809e1b 0x3bec788c5e910f1 0x1e2c074881f10ee)) (q (w 0x3c5626e853c9e27 0x200c11985a91109 0x54405f89809e2f 0x34fc1654981829e) (w 0x46c4bf414b8296 0x34fc0a5898100a6 0x189a0a5cf1302ae 0x3bd417542cb81d2)))) (q (q (q (w 0x1cfc1428f111303 0x3c4632d8d3a9deb 0x200c40f814b1de9 0x3bd608b8b8e8297) (w 0x8cc789cb3b0559 0x200c78cc5a9110a 0x331432d864d0572 0x1d9440f88790bd2)) (q (w 0x52e0a589931112 0x17c2662cea31e0d 0x2aac0a54f1b8582 0x222416a82f29557) (w 0x29aa78ec14b1326 0x1d9408188870bc2 0x2aac07488791e3a 0x3c7e77d88769e3b))) (q (q (w 0x30d2790c15b05f1 0x3c6443b865508a2 0xb543b28f211b76 0x21e42f080e90566) (w 0x2aac78e878b110e 0x200c4c988890296 0x2aae555814b05e6 0x2f7261ac61d17b9)) (q (w 0x6847684f199262 0x264c444814b1556 0x264e5ea88888297 0x12c2538c3dd14e1) (w 0x3a44c944d189a2 0x15a42a34993903e 0x17cc35e817d0922 0x6640c9806b0bea))))) (q (q (q (q (w 0x2aae11987e71a0e 0xa2e145819304d1 0x1f942d689591101 0x176c31386370296) (w 0x3c76074888910f2 0x4fa772c10d1dc9 0x3b942f84f23854e 0xb0c0cc81931e4b)) (q (w 0x2e3c155822d040e 0x3c9e31386010c6e 0x17cc35e8e9b187d 0x66c0cc8aab199e) (w 0x191c577810d13b2 0x1c8c53e86270c02 0x3c9c0e981cb03a2 0x1ecc3c585db0466))) (q (q (w 0x3c9c791883910f6 0x2214119893f13d6 0x3a443c85db1e3a 0x200c3d9887b1072) (w 0x1e2c444814b0fca 0x2b60568df09557 0xac261fc2211811 0x3bf417a45f98bf2)) (q (w 0x2be26f8c2f90446 0x56459d4af983a6 0x6640c98a969e47 0x27a42df8569040a) (w 0x220c3f48b811362 0x2e3415581cb1be2 0x2cec2278117022a 0x1ecc43d883910ee)))) (q (q (q (w 0x221479182330bb6 0x3a45e480e910f2 0x221411988790bb6 0x5646f88ed09677) (w 0x3c7459d82c50eca 0x22240a587e51006 0xaba555c9931556 0x251a59dc1d31d2a)) (q (w 0x8ac57c4b8d8c66 0x3a5607489d89be3 0x3c760cd88790bd2 0x207c0a587e51006) (w 0x21e42f482e69e47 0xc7a793c81f13c6 0x16a45554f298a46 0x151c786854a9e57))) (q (q (w 0x199c38284911e1b 0x9f4796c5f10bee 0x72c1728f2f8506 0x266c54d86650556) (w 0x8cc57c8b810c4e 0x1ecc43d8f2b110a 0x16c40a587e51006 0x21e42f480e91556)) (q (w 0x207c7918f270b0e 0x3c9e15182069e47 0x189c31b864712ba 0x3bd24aec5e90336) (w 0x1bc1d885f303a2 0x2a6c2a3854b0ac6 0x13da77ac6871702 0x17cc0198b8719a2)))))) (q (q (w 0x2e3c772806b017a 0x1b9477a849103a6 0x17c42fb86070cce 0x1f9c145819902fa) (w 0x1bbc57886650c8e 0x22141198b810c4e 0x21ec41c895d1e56 0x52c3f288030f66)) (w 0x17a40748aab0b62 0x3c8c15a82b710f2 0x2f64f18887103e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648864107700827897895),(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,11677712430),(28,66498447197157976790245524),(35,111611034689682),(39,71334740848004539339735178),(40,716156463526002742),(57,7969948301930314039449),(68,1032498818955826920997892890650),(72,1121523315976560841),(75,972894629648343190),(86,117570471175457090184601610),(94,1117010368218447958),(116,95),(123,851279846114009238),(152,16242262243),(155,116009685147786),(157,173175161962518),(165,117659959418966),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(190,14905419600110310195234),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(208,139104932995265),(214,1040455772629491847),(216,8523413684433464967302),(217,481918148833304614),(218,1035923583082487942),(219,1035927981128999046),(220,824246153117778006),(222,14564352151),(227,40047760308794552054145898479200026758),(230,59380809154607),(234,13872496542762679066649),(239,963870386017198219),(240,128654538801323),(241,128654404575370),(275,131953543487662),(278,1414199006162493482),(283,11289920813158069854226),(287,869294795654430866),(288,133053122248883),(289,133052988022930),(290,133053122240658),(317,824250002012627091),(325,11437526291494759424041),(327,1441222253865246745),(351,100615380688935),(355,123617277192009961460531234),(357,3539072),(371,70373106745400),(374,6752224487990373728342),(381,80273610948675),(390,1805998431794724930),(404,30226318708691662163992582),(405,1468229558850871302),(406,1765467134794194950),(409,113812943519879),(415,8523413693231168536710),(416,69521204589668203077222534),(417,8486466158039662133442),(422,247615514018881117781284241414),(423,972881435508867225),(425,3468240117676453912601),(428,32040223946947669793529866),(429,12175328519691929477130),(433,128656552321162),(440,1630361895557636173),(443,74962256293719262833090758),(444,72846340947973834312057026),(445,58337349292467648046801043),(446,1135039612953886861),(450,1950159247992283178),(452,9150634525731381903510),(465,2089335804690251633263741172465674),(469,1040449725315375251),(472,12470404365078758055954),(473,34458075595187426402336786),(478,133055269994707),(479,117661972979858),(480,133055135768722),(481,133055269986450),(490,121510397894802),(498,100067437764751),(500,136354006221005),(509,873798944165191818),(531,118211795427475),(533,8412692696941886718105),(535,9187505488733100589209),(536,136905372664009),(556,15053106169082507141186),(564,9335079443521531822237),(567,121510599164060),(568,16913244316),(569,118211594494102),(572,1035927976296177703),(573,235301998436383),(574,12618090910408166268998),(577,284758853980834210783664201807),(578,396364600662286361),(584,194620672491619),(585,194621209362531),(587,13651113095329869389879),(588,16242229475),(589,1135037413930541228),(612,13208413748962376736809),(613,2535600816102142132265419658395682),(614,931039717589282765553613455448),(615,1621361843598311464),(616,891425031574052344718489354278),(618,1135039612953878729),(620,1121523315976626377),(625,1080992019110232232),(626,1117020816129196200),(627,9150666051479267508390),(629,932353985255563403),(631,517286689427102108695301729244003095109658),(640,1067482318196007054),(646,2292182188483658372650695810940962),(649,309519165997517728723721584674),(650,1080970025119318176),(651,63140926257732844179407102635525439554),(652,2515288693821595256373964144181282),(653,13429788193594314162220),(660,1135039063399415980),(661,1080994218401956012),(662,1080992019110232231),(663,9298244509316563935374),(681,1288079527045947423),(682,16443400371),(695,36272091640008663909163026),(696,13724936101522781667380),(697,13724936103172250435636),(704,1117027414004367540),(705,1135041812513849524),(706,1135043461982617780),(708,174243681585005869207664093169994271572002),(711,139104396050625),(712,11806492734453917098049),(733,128657290551497),(742,139104933011688),(745,1121528813870399654),(746,28455207006),(751,4464634545523806421080),(757,14351864145614343323654),(758,35063092006408789804113967),(759,14499438098204019736582),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,27490945155098),(765,355825057190371354),(766,136903694622889),(767,75264524642109965081100456),(768,3547451),(769,1058442130840871051),(770,3186967),(772,3514649),(773,3186971),(774,3416349),(775,1418684464183353370),(776,38690238436154701395755037),(777,3383583),(781,576512431430516758),(782,19261292638),(783,14499591230488700059682),(784,14794739135668052885538),(785,1360143716006092842),(786,1769969634775760962),(787,28992077918),(788,788217906391629963),(789,106115020071065),(790,176474770718758),(793,20335034462),(795,3547439),(797,16711065689),(798,1914089222441615402),(800,1035947225669820618),(803,3547447),(804,11548112178695171801122),(805,3350841),(806,3383611),(807,512568234323813404319970607168),(811,9298028306845085786268),(812,80273610948709),(815,37783396492985339442855992),(818,3547457),(819,3187043),(820,1441222257623441433),(821,3187015),(822,1787984033285242946),(823,3252597),(824,1824012830304206914),(825,1837523629186318402),(826,3285347),(827,623991300155726968778613055644),(828,511805950012342414503419297278938575372354),(829,12618009843415447429145),(831,1508763056686776390),(832,576504187979350047),(833,3514703),(834,3187027),(835,3318099),(837,3383639),(839,2596433184796368979650289248952342),(840,2974039),(841,12655551931824233791558),(844,2842945),(845,2842911),(848,3514715),(851,3318109),(852,711649014735487006),(855,4243161012903637934105),(856,3514721),(857,3285353),(859,1035908187906162790),(860,1089951383434608754),(864,4722789871818260496410),(865,4722834913862318014502),(868,117657945710681),(870,1080944184179867760),(873,2974017),(874,486447588594540586),(876,1562807901146923050),(883,702641815480746012),(885,3088753),(886,3481969),(887,4722789852024635015190),(889,3383667),(890,35063091961341453690814502),(891,16711065705),(895,1116972981198831736),(899,175930249584696),(901,118761685901447),(902,3449191),(904,15705358563),(905,136355079839911),(907,4722929492203003412540),(908,1288077325875011610),(910,70375052943420),(911,118211392684167),(912,25569525854),(913,28186771550),(914,414381198463459350),(915,38689869442725882091987023),(916,7896138818633998917771),(920,684627416971264024),(921,5132066196709925222530980943110318),(925,16712106089),(931,810742502202212376),(939,68725987041368),(940,8523413693780991525022),(944,122408203798455938494070850),(958,1049465171377447046),(959,819750800968704143),(976,61479310120983581664529046252072566850),(977,100617462005907),(979,819735405792378934),(981,864771402066083904),(982,623996742093032377857938645192),(983,1414199008578387997),(984,927821796849270862),(986,963869287847886934),(988,80273610948698),(990,58337312380965099768905774),(991,11622025295916583190588),(992,64080595611984007657504902),(994,1026919683100868776),(996,70374851338262),(998,1441222253865271325),(1000,1135040712935071945),(1002,4722789871818260430877),(1004,1135006073687965820),(1008,1121528813870399686),(1009,70375925596207),(1011,1396179110161997862),(1012,233104854622302),(1013,1121531013564825817),(1014,316950432973853928304224698428),(1015,1135041812513890484),(1016,1135044011537268916),(1017,309521584070576449057320304669),(1058,4722848418613416312911),(1059,2454431560583041301546289728946210),(1061,576512433712496696),(1076,927840490828922958),(1086,1747451636638908482),(1110,1035891143395270746),(1121,76171477310752275358351477),(1137,13429788191944845393964),(1138,196819561537603),(1139,196819561537571),(1140,1135039612953886923),(1141,2629919),(1142,2029367053930761338902),(1143,2941231),(1144,1974501),(1145,113813010866315),(1146,1117019159009239136),(1147,1117019161626460249),(1148,11437373169657520209951),(1149,1117024659184681049),(1150,3449209),(1151,4722911482203211309112),(1152,114852675792886373922201660),(1153,13872496542763753201752),(1154,126450682552347),(1155,38689205319407381858943007),(1156,194070110789654),(1157,27717009502),(1158,3088695),(1159,4722911482202540408888),(1160,23690477662),(1161,2892091),(1162,131956831207521),(1163,131951999328286),(1164,3481959),(1165,38689869460746878073749542),(1166,4722911482203211546680),(1167,4612231017210527285304),(1168,968389932254576791),(1169,58827899027503),(1170,127008023109834),(1171,74962256293719262832951494),(1172,113813078196363),(1173,131957099675745),(1174,68916594069877852527411339),(1175,13892804747),(1176,3547423),(1177,16643981425),(1178,16644964472),(1179,16106922074),(1180,1080949679992873053),(1181,131951865110621),(1182,106394327265874665083224152),(1183,28723642462),(1184,2482463),(1185,1080949679992610877),(1186,13892698183),(1187,166033168457775),(1188,12282380311),(1189,108205613165563492789141574),(1190,131954281029696),(1191,932341891634348191),(1192,1035947225669755014),(1193,157236471750687),(1194,720663362090942603),(1195,13651113095330943262770),(1196,20267753519),(1197,968374535870169230),(1199,9187564043226314367183),(1200,113813212414091),(1201,824246703410585742),(1202,1711436585998581813),(1203,1657391190910009385),(1204,1288082823433150489),(1205,8486470663288824971407),(1206,725165861937872960),(1207,139104396075240),(1208,1044962122311065775),(1209,559606930624056423382736355374),(1210,2596457950851484390714305753579580),(1211,968361891486441614),(1212,8006855301971831169081),(1213,5903674260600472125494),(1214,932341340871843994),(1215,963850593868234838),(1216,8590467128),(1217,6715330993792620085294),(1218,3579091739248066830396),(1219,3481935),(1220,132504104542368),(1221,105563720523806),(1222,3449143),(1223,3121473),(1224,75264524642054434038972481),(1225,138552827969622),(1226,3383643),(1227,2892123),(1228,2842939),(1229,3416379),(1230,2580767),(1231,16913006721),(1232,12885958746),(1233,38690238436155800907563037),(1234,1134987379708313724),(1235,80273610948704),(1236,1135011022027235484),(1237,247613398103490327562007412770),(1238,977399330800853170),(1239,136905372827849),(1240,3481903),(1241,28521652262),(1242,1695939),(1243,5866722219609308266574),(1244,4243215040703856238634),(1245,716150962276384814),(1246,72544146377539579370864806),(1247,113262583488576),(1248,3383607),(1249,1876088),(1250,38690238431636256012558358),(1251,8486470663288824971398),(1252,1544765462205054998),(1253,3449175),(1254,2810143),(1255,532377693099126095157727977610),(1256,316949224343168704206558650393),(1257,2547999),(1258,28186107942),(1259,932356186828955787),(1260,70375052795942),(1261,16107815024),(1262,23018725414),(1263,869298093920985248),(1264,1139516820342284448),(1266,1040432131183337622),(1267,1117010367546597430),(1268,3416445),(1269,3514655),(1270,136905573982361),(1271,13825351776),(1272,73148498413213370851410063),(1273,932333094467485835),(1274,69823878667341090608521391),(1275,9298028306845622304814),(1276,932341891634380959),(1277,972895727280881811),(1278,720663361889706131),(1279,139104933011672),(1280,113256879095883),(1281,23689814054),(1282,7084265876919165763648),(1283,7158160941804285935750),(1284,788217356300238987),(1285,14430003350),(1286,932341340804694166),(1287,132504104698031),(1288,4243021383170227748886),(1289,2213857014314992615446),(1290,3416411),(1291,2842967),(1292,2066283061724846440470),(1293,127008023109774),(1294,9298028305192797995054),(1295,1139547611231748312),(1296,136352327802993),(1297,10551960978765486727193),(1298,9187528005075795230806),(1299,16913465473),(1300,136350046101534),(1301,16644964481),(1302,139104395829424),(1303,16644571265),(1304,136351656714294),(1305,113812742463627),(1306,1085473625686253728),(1307,1139543209829310624),(1308,1630427866859126826),(1309,932353986195079302),(1310,1035945575462789254),(1311,103916131229862),(1312,1044962120432017583),(1313,1040432130981970062),(1314,10551947485560401289245),(1315,1089997560506671187),(1316,138548934615101),(1317,1089956879381569597),(1318,1058451471387484224),(1319,15503745190),(1320,2434136757675242939008448914014232),(1321,7932924192900087103622),(1322,8633787858466026315806),(1323,8929278060856559296542),(1324,1053905541636317280),(1325,7969948301380289765526),(1326,85768349671451),(1327,136354877939814),(1328,423364206046470166),(1329,9334975834338937225364),(1330,972895731307430035),(1331,16443138194),(1332,869295345141883022),(1333,70375052664858),(1334,70375052664854),(1335,2040037),(1336,74055598826993988536762541),(1337,1630361895557480459),(1338,16912711773),(1339,127007485845639),(1340,16174678121),(1341,11585118287070046167066),(1342,3449203),(1343,3039547),(1344,968361341596418201),(1345,4612208486566060326968),(1346,1035927975893524519),(1347,127008760782983),(1348,15200693644016407478328),(1349,131955757424726),(1350,1135037413930401964),(1351,113809588076679),(1352,4243233078741932892207),(1353,16107815008),(1354,12953428128),(1355,2028404384168011861222355525255174),(1356,9298275992726473170974),(1357,3416435),(1358,166033436827686),(1359,16174129257),(1360,3039591),(1361,233653401935910),(1362,576496490458243114),(1363,12617969311018801094687),(1364,100616455241779),(1365,138552827887702),(1366,1121528813870129327),(1367,113810661818503),(1368,13651153631026661179442),(1369,21542821935),(1370,1053938531213361290),(1371,93698170950993854387904562),(1372,131951194357894),(1373,21475860545),(1374,1116976274834137143),(1375,1080949679992332315),(1376,76171218835658861683482780),(1377,1135039610201907356),(1378,1116988373153439787),(1379,87421510336535),(1380,113813010899103),(1381,37783101309053560886108186),(1382,977399330532155534),(1383,932333094467453063),(1384,9150310227517561577527),(1385,16106913871),(1386,1441222257623441463),(1387,16107815009),(1388,131951596675096),(1389,7084261359569871495198),(1390,1666395090623021111),(1391,16107814990),(1392,118211393175753),(1393,1117027414004408500),(1394,7121240445803802927134),(1395,3481963),(1396,103915594293390),(1397,96218677321870),(1398,125908511481958),(1399,1414193508939915290),(1400,3416427),(1401,74961296747737513472761911),(1402,35063092006408789468790858),(1403,1670894292203814954),(1404,4722848419710847303727),(1405,132506990731465),(1406,133057014022241),(1407,1080950782457413659),(1408,131955221053470),(1409,127008760471591),(1410,544755279439118144216222564490),(1411,27917672490),(1412,1121529362552316105),(1413,1396207697464320022),(1414,14020088508102268911676),(1415,9150449786876590481433),(1416,131954280882240),(1417,131955221332032),(1418,16107700288),(1419,74962330008625314283045010),(1420,864776898751234109),(1421,1026942225639629000),(1422,16108011622),(1423,100617461874835),(1424,19260629034),(1425,9150670557827942875336),(1426,968389382498336903),(1427,8412692695292619317442),(1428,950347492976935059),(1429,8634112159971199967296),(1430,136904768684149),(1431,136903694131305),(1432,1878064824006098994),(1433,113812541137055),(1434,100615717044371),(1435,100616052662419),(1436,927828392241012766),(1437,58827899002906),(1438,3800277004654618165270),(1439,1666466560019677234),(1440,16616688737389691836617105506075492358),(1441,76473561164692741804105885),(1442,977398780709625990),(1443,76473708761179824573751496),(1444,32342381650910976496230442),(1445,576514084926357592),(1446,36272091640008665385680948),(1447,284757342233196325944452268058),(1448,563003285842837578),(1449,916185041101089603360561643547),(1450,1085497268139204777),(1451,13356005721448725102666),(1452,136905372786864),(1453,157236269932566),(1454,106115489833113),(1455,9298244509318241878237),(1456,27506309415048039130251290),(1457,129206845071506),(1458,1288081172555079702),(1459,1040449725517127830),(1460,12765709902292852490266),(1461,932353986195153054),(1462,316941969976585272188461531210),(1463,38689869415704284327763997),(1464,287236849347507371761057022026),(1465,12618090910408166268950),(1466,4722803383716654284829),(1467,1085494518957400233),(1468,106390195037559124554121241),(1469,1035925232752582790),(1470,139101174235293),(1471,14056995498251604688984),(1472,27918336094),(1473,4722929486155689426973),(1474,1558296054712582175),(1476,4722929496601989464156),(1477,3514711),(1478,576517383460937775),(1479,576512432705716250),(1480,563001634830303274),(1481,118761685926023),(1482,13893189767),(1483,824246703410593939),(1484,132504104698025),(1485,1950088878576943126),(1486,69521204589670402503540930),(1487,12987485179385918242908),(1488,1035928531555958952),(1489,16107552814),(1490,128656753656006),(1491,307044495029306091031446962228),(1492,13208413754460270772294),(1493,14161469587),(1494,136904701575337),(1495,1121523315976364201),(1496,977351494393905244),(1497,70126220951341723301773506),(1498,123623807339404906876698658),(1499,1121530463808970968),(1500,1414180314129186847),(1501,8671005660219421860034),(1502,14020088512500852293692),(1503,12765709898993713274909),(1504,8929034874177625145458),(1505,74961333870937287085834423),(1506,136905573965977),(1507,16175169641),(1508,576512433376870426),(1509,1040450275608510671),(1510,414364154422599706),(1511,136905372827879),(1512,87971601760395),(1513,4464634531777360658457),(1514,8389378113),(1515,157236673077279),(1516,1135039612953886924),(1517,896304297448423559),(1518,157235464626202),(1519,576512435188654105),(1520,262474119589653374185372729350),(1521,70375052943416),(1522,10469236763),(1523,10470252679),(1524,133602944999571),(1525,76171514199766513923948765),(1526,12282150963),(1527,1878060425422848074),(1528,113261912268854),(1529,19193880607),(1530,100617260769449),(1531,4722929496601049923613),(1532,284756435538809092576119111686),(1533,13892640843),(1534,2170475350252355925755882562535503),(1535,8486466158039729242251),(1536,70730646913613846516687048),(1537,70730646913613846516662466),(1538,7708172398800220013494627191185437),(1539,136903694917813),(1540,132506923172013),(1541,940873120095320660024565923891),(1542,8855486620551492485288),(1543,846849518089057878094811643982),(1544,7158129430352400441490),(1545,12281339927),(1546,277331515939669829996165742636),(1547,1765472633627656232),(1548,118211594018951),(1549,129206508961931),(1550,157236471259165),(1551,87971600752663),(1552,118761685434451),(1553,1085496718383251629),(1554,103367400792108542938767439),(1555,3039579),(1556,544757697290793403921059741836),(1557,316950433269082898276803076125),(1558,100617059221639),(1559,972895731106177177),(1560,1666456664415027250),(1561,13466573562360965169186),(1562,576512434651783194),(1563,28413151371721600210911258),(1564,1089989871509602502),(1565,1085494518957547718),(1566,70375052943389),(1567,132506923311277),(1568,70126220951343373106135234),(1569,132506990485703),(1570,819754099772031030),(1571,307039356319764441765379588124),(1572,222108463186019),(1573,68915893012521213693763723),(1574,13825916982),(1575,127008761258150),(1576,157236001693727),(1577,9335174030106943537182),(1578,1139543211440201929),(1579,13208386729564038815782),(1580,16617195862012337906097594810427957266),(1581,29922832695026112912244742),(1582,1089998117913944265),(1583,118761684885527),(1584,13761721467540317995042),(1585,972895730300870791),(1586,16107618358),(1587,8560329705972183711912),(1588,127005875232903),(1589,4722789854223322570781),(1590,139104932790485),(1591,972895731106373779),(1592,75264524651118265860980930),(1593,9187505488733838868674),(1594,69521647212432485109850214),(1595,132506923630797),(1596,83021718601759),(1597,139104932921525),(1598,4722888963654916227154),(1599,1612416766616059942),(1600,136905372663977),(1601,864788446912536744),(1602,623997044361407791259610415304),(1603,12765570287955625000989),(1604,38689869402194035402792989),(1605,563003285842886721),(1606,87971601760283),(1607,136905506881717),(1608,75264192600716640590938286),(1609,1396146123604934675),(1610,129206509478086),(1611,1080992019110232241),(1612,133055471313042),(1613,1040450275608486035),(1614,69519950035413760782459014),(1615,1044962122311327951),(1616,932356185419800747),(1617,129206509420683),(1618,131953609941046),(1619,9039931532844889342146),(1620,104576031423286146071388186),(1621,9187564044322335940742),(1622,1094493471136735379),(1623,921139219441970303187357958226),(1624,1085497817962127548),(1625,9187564043225576104141),(1626,977398781045178520),(1627,6715331001493094449206),(1628,139104932790453),(1629,1094493471136465043),(1630,136905372786904),(1631,9150404751430072582169),(1632,576512433376804890),(1633,74960116147105199498666038),(1634,596757829582322774115442065575),(1635,563016480385097753),(1636,14020102025498287898653),(1637,113811198664779),(1638,4722848403767928750127),(1639,15089733908563597942790),(1640,1639378441600868396),(1641,106115020095645),(1642,96768767647783),(1643,38689205305894383349112858),(1644,1085463729074946190),(1645,119311374639250),(1646,8486322025257252274310),(1647,8633868956249298878602),(1648,1044962122311000233),(1649,132506923172011),(1650,132506923409584),(1651,113812742463647),(1652,2089335797133173826439968242941962),(1653,1657391190910009447),(1654,7121294492848293650486),(1655,8117414157133615882380),(1656,1049465169229701254),(1657,1040428282691272873),(1658,29058523178),(1659,11585118287072999104541),(1660,157236269932573),(1661,132506990420143),(1662,10604126238),(1663,16107421726),(1664,20268245039),(1665,1666395641519816759),(1666,7969961822627082592394),(1667,1396179110161997846),(1668,139104395583661),(1669,238047421874214),(1670,788217355561738336),(1671,127005875363990),(1672,8929192521607073153170),(1673,8929192519404828639367),(1674,7932816107058786025568),(1675,7158124910807975280774),(1676,873796744135131270),(1677,968387731083485319),(1678,968361341193633882),(1679,70730646769481062965952646),(1680,932332544107593867),(1681,114852675792886373519163437),(1682,968387731553378443),(1683,1053938531213467790),(1684,968361891486474387),(1685,128649303285803),(1686,16308322400),(1687,8633927503594411835530),(1688,1040455773166624934),(1689,12953321533),(1690,69823804979453883109982342),(1691,73148498413213370851410054),(1692,11806461196059701379097),(1693,175929981149209),(1694,8412526042313250930856),(1695,788217906391621767),(1696,810742502202261534),(1697,1878064273109434418),(1698,864790096045736000),(1699,72844938756707061037490322),(1700,824256600088977543),(1701,316950433453550339013898592285),(1702,113262583357504),(1703,13825998912),(1704,105561438634048),(1705,127008760971335),(1706,7969948318975294357650),(1707,16108003425),(1708,138552290541665),(1709,133054732320865),(1710,131951865110556),(1711,138548934877277),(1712,824254950485901447),(1713,195),(1714,716158112726368391),(1715,131955220553818),(1716,9150287705671201398812),(1717,1116976276981891161),(1718,282281160255261575416230772770),(1719,16242032754),(1720,15704342607),(1721,7932924197847889428614),(1722,1966286),(1723,544751652661609759083395711116),(1724,62266099893248066636038278),(1725,510089935692546074918104678534),(1726,13825220698),(1727,9150666037730405523545),(1728,136353267253345),(1729,136355548954721),(1730,8486321992267675230262),(1731,113259899002904),(1732,80273610948721),(1733,752189109372567687),(1734,117661569392726),(1735,128656685744225),(1736,96768768532615),(1737,1062978720112394410),(1738,1121530463741853863),(1739,623997044361407791260415459495),(1740,1657393389933265000),(1741,824256600223375531),(1742,1049448126799470726),(1743,12064621012759039246370),(1744,1121528814205984944),(1745,599232500218713724553526886600),(1746,113260301656094),(1747,136905372336297),(1748,132506721837225),(1749,1630362445917470767),(1750,711637467111596062),(1751,1121523315976298665),(1752,8597218682273369743507),(1753,436900845263970329),(1754,132503836164269),(1755,15368659031),(1756,128106460790951),(1757,136353804386393),(1758,139101174407344),(1759,5829855740962542395422),(1760,106114617516192),(1761,7896134288640320413774),(1762,134702456807590),(1763,70428415467721786926940354),(1764,1053925882802675799),(1765,1089954680358510679),(1766,139101174358189),(1767,72846193198358316763701416),(1768,96768768655499),(1769,133053189357734),(1770,6752219982737719935000),(1771,972895729294246041),(1772,7121294485151041167390),(1773,8892199937224012447774),(1774,128104850071694),(1775,8597218683924583137414),(1776,1053956125949542538),(1777,1053956125748215946),(1778,127557711364185),(1779,52896666536813259746492494),(1780,76472970675214403706912936),(1781,113260167438364),(1782,1067481766359851174),(1783,15906463915),(1784,6604510897970503712815),(1785,5111781311226231937892171847663784),(1786,13208337187767973437478),(1787,100617461948563),(1788,1085496714625130601),(1789,73148498413216671332679848),(1790,73148498440239918364344488),(1791,16175112368),(1792,9298194954321929101383),(1793,1085496164869333158),(1794,12282093703),(1795,824246703410618515),(1796,9187577558970112794791),(1797,579425459516324627911827079302),(1798,4746653364357731243776642494054534),(1799,113810930253963),(1800,9187577558970112794774),(1801,7158129430351393734795),(1802,8412539550912639918227),(1803,824246703410593945),(1804,139101174227101),(1805,1089999768255258822),(1806,139100503310502),(1807,1089971727218647209),(1808,106115020087453),(1809,136905574195431),(1810,599232500181676100323820912786),(1811,113812943659143),(1812,824258248752414867),(1813,932345739924988042),(1814,58639654547857848767987850),(1815,136904768463029),(1816,7637740263321761865758),(1817,1121523862846480534),(1818,4624869764775942602002249773301894),(1819,8412584591307564245134),(1820,1116991675178483832),(1821,100615985520787),(1822,7195054434899507363926),(1823,12618662935181344309270),(1824,104576031423285595711594522),(1825,9298249001915302977622),(1826,13355924648408021327914),(1827,9298023757610624966720),(1828,139104395591853),(1829,1058442681200779430),(1830,136905573982421),(1831,1117020814585421966),(1832,9150634513084380995743),(1833,13825720350),(1834,118209782366361),(1835,139104396075184),(1836,13651113095330339184727),(1837,1089999215210692777),(1838,124806650757288),(1839,74962256293718160435437736),(1840,564559297457987292910505246854),(1841,8412526040113757872262),(1842,9298249016208954138736),(1843,1116978477884440669),(1844,106115489980585),(1845,109413689245831),(1846,65591568229887283272237190),(1847,50348222415012663683897077253582045209),(1848,963870386016215063),(1849,1085495065290563751),(1850,118209782366355),(1851,127005875388591),(1852,4612231017210527318076),(1853,132506990420137),(1854,9298280542513910939817),(1855,9298280542513239851177),(1856,1040449723704926367),(1857,1053941280395296874),(1858,68915929865476964667949194),(1859,8486430115490425069607),(1860,289708195511483172388931690502),(1861,1121530463809020081),(1862,17115838850117680253771304298539532298),(1863,576512432504389670),(1864,1053942371987087403),(1865,28522143791),(1866,8590319654),(1867,157240632524831),(1868,118761685925911),(1869,14905496164052754554914),(1870,1089954680828477532),(1871,702641815480746077),(1872,98967590600800),(1873,8633868956249298886791),(1874,86871888322587),(1875,134703060787329),(1876,50030933524511),(1877,1035926881885814886),(1878,73148646198839537436131375),(1879,139101174407328),(1880,8929251051358054056050),(1881,1630433370859986986),(1882,4722830405312002252842),(1883,58829979377695),(1884,15828396404006806290454),(1885,16711983320),(1886,1360215745762869295),(1887,11807051242935956619320),(1888,136355549028417),(1889,13356005721448725102639),(1890,100063209406518),(1891,576527279065669687),(1892,7158160956099883483295),(1893,29058883615),(1894,14362222678),(1895,100617394897011),(1896,16107880534),(1897,123617129618052973334986786),(1898,7708226811946787259666526789664825),(1899,720663362091032723),(1900,70375052795946),(1901,1288112512864346138),(1902,10552501467349848342554),(1903,1914089222441812010),(1904,932341891634380939),(1905,8523413693231168536719),(1906,14351864145615215878150),(1907,963856087935868955),(1908,4612194984015730294826),(1909,8892294512816187367510),(1910,238052656554040),(1911,1024065),(1912,932341340804661275),(1913,3383424),(1914,36995687607346961306994354975636335830235271585798),(1915,8389140536),(1916,563003283090956317),(1917,70375053156383),(1918,7896075762190894997590),(1919,7896075754493575372886),(1920,202868284858462),(1921,74961296707188075134697564),(1922,1085473625216540847),(1923,8892366571509669748870),(1924,1049465169229701263),(1925,12765583799854018740253),(1926,921139219441970303187357696050),(1927,139102583078998),(1928,226507516026905),(1929,11585519134377534521394),(1930,136905372541104),(1931,1139528365683425331),(1932,238049569267738),(1933,117269494126181939113377821),(1934,7895670381592669773871),(1935,963840695310401567),(1936,106114684543129),(1937,963875885588070460),(1938,2028404384168011861222356397809670),(1939,1360120625993474086),(1940,76473450488747293545136322),(1941,133605025562710),(1942,4125806661722910743014263376384913609589063714),(1943,33798608172834084806772845579824859166915435003938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400177,get4 s2400177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc1348a9d1e5d 0x45c43b46078466 0x17cc08a887692bb 0x12440e98b8f12ba) (w 0x17dc33387051e1a 0x6640c9817d0be2 0x2a6c31b86470c0e 0x22141198b810c4e)) (q (w 0x21ec41c8f1d0b52 0x17a407485b10f66 0x161c15a82b710f2 0x200c40f8f23017a) (w 0x2f6555814b0fca 0x5f424885650a8d 0x38643b246078d76 0x17cc08681070f16))) (q (q (w 0x72c10281990c0e 0x2be4155828b03a2 0x16a4442823315de 0x266c54d86370c8e) (w 0x20e45c68b810c4e 0x1f9440187b310f6 0x2f40748aab0296 0x199e43c88870bc2)) (q (w 0x22141198af91e1d 0x1f9407488031e56 0x68444185e50296 0x21e405e8aab0cce) (w 0x25760e582008ccf 0x278e3c58af305e9 0x17c474781d1015a 0xa06137828b0502)))) (q (q (q (w 0x18dc323895d0fce 0x20e444385e10c4e 0x8cc15987b310f6 0x220c2f28b8c95e7) (w 0x3cac4428af30342 0x52c3f288030336 0x2f443c80e91556 0x18dc7934af38cce)) (q (w 0x199c44385e10c4e 0x52c3f280e910f2 0x2e1c1408268970f 0x1ecc43d883912ba) (w 0x2f40a587e51006 0x191c31b86670566 0x21e444385e10c4e 0x178476c428181d2))) (q (q (w 0x1af42b285f6970f 0x3bd403784910a92 0x3bd65c08a9b0c0e 0x3bd4377814313c5) (w 0x72c15386070be6 0x8cc5c381d303a2 0x6640c985a9110a 0x2e044f58a9b0502)) (q (w 0x20e444385e1127e 0x1f9440187b310f6 0x21e40748aab0296 0x2bcc33382b3017a) (w 0x181e2f289d88503 0x133e0f584cf0a65 0x17d4126806f1a0d 0x151c2a484910d7a))))) (q (q (q (q (w 0x7440e58f2d04a2 0x6640c98ed903a6 0x3c5c79588850c0e 0x2e043138a9b0c8e) (w 0x200c3d9887b1072 0x161c33380e90b62 0x17940a587e515e6 0x2aac14081a11106)) (q (w 0x188a05ec879017a 0x39c43c5414b83a6 0x181e68082788503 0x108e31286970845) (w 0xba2333c6f70b79 0x1a5e2f482bb1566 0x14ec29e852718e1 0x1bde0e982aa8a4f))) (q (q (w 0x2d340bd824b182a 0x17042df836f079e 0x196c32e864d13d2 0xaec2f482e91916) (w 0x364468c417b889e 0x6ac68782751ba2 0x365412b8d968cbb 0x221c69d873e8f67)) (q (w 0x21e42f4890b0cb6 0x123c2a5473f81d2 0x17a40748f1e9007 0x13d24f1c78b10f2) (w 0x337a151c2a319a2 0x162c1754aab9ba2 0x21fc24784b10a8e 0x9e4687822b0322)))) (q (q (q (w 0x2a6c38680c704ee 0x2e04391873f0cb6 0x22042d488851216 0x21e42f480e90b56) (w 0x207c4f18887017a 0xacc2e8473f9326 0x2d2c38e89e38892 0x15f429a85a1081a)) (q (w 0x220c2f48eeb18f6 0x2bce2f48f1e9567 0x16942cf8a710f69 0x1c3425884c318f6) (w 0x68c442848f0e46 0x3b2443f85a90322 0x16ac4408ab30cba 0x220c39f8af30f16))) (q (q (w 0x17a407480bd1076 0x1cfe4c9881f10f2 0x1cfa538c0c112fd 0x168239fc7e51d9a) (w 0x31ec2be84e30692 0x264e2d589928fcb 0x15c2559c5e90fc5 0xf3e2ca8599079e)) (q (w 0x2aca2b8cc330a35 0x264c440887901d2 0x13e239fc73f103e 0x264e2478b8115e2) (w 0x2a9615d85dd1549 0x374a095c4570255 0x28413c4ab38346 0x2bce10381410322)))))) (q (q (q (q (q (w 0x176c483c44f120d 0x134c10f8ba0970f 0x20cc3ab88209867 0x334620a8d8098e3) (w 0x226266fc9eb18a1 0x1e0a6c8c8e1089e 0x2dcc35c4ec998a2 0x3bae01983589db3)) (q (w 0x236a77ac39510d1 0x33442454f0f873e 0x3c5e03b80fa99a3 0x25060a08941040d) (w 0x3c7662284df1021 0x3c7e17e830107f1 0x3c8e207839b0ce5 0x16fa793c28305d5))) (q (q (w 0x13842d24f2b889e 0x7cc6d044e1863e 0x2cfc2d04f2f83f6 0x3cc65368782967f) (w 0x245a799c05d0429 0x11846ac4f359bb6 0x3ce66688f379bd6 0x340279dc2231b4d)) (q (w 0x3cf62ea82791362 0x17644524f3f8142 0x122c2278d7c9e83 0x2af465f87349e87) (w 0x2af45878736997f 0x39c4055872c961f 0x447424f4587ce 0xfac2214e85831e)))) (q (q (q (w 0x27345b943eb8d42 0x3d260e08c669e8f 0x21343e384510b11 0x11f27a5c8d10ee2) (w 0xfac30d4f4d8642 0x31421f5cb4b127e 0x22ec75849cd939a 0x3d3e26f85369d63)) (q (w 0x334666884511bd5 0x22527a8c16f04e9 0x1e7a7a9c8db089e 0x17ac36f4dad9b5a) (w 0x117c22d86729eab 0x21e42f4881e88b7 0x3d5e1ca88a888bf 0x186a1f5c11307d5))) (q (q (w 0x3cfc5364f598226 0x3d6e20786729e7f 0x3d76431810b0ec5 0x164a7afc1a71ba5) (w 0x5f27b0c4a3093e 0x19c41488297056e 0xdb422582eb0e3a 0x1e04143884a9ec7)) (q (w 0x2dc402484b8f3a 0x17dc7914f6590ee 0xc2c18284ba9e47 0x28541b384449ecf) (w 0x3d2a7b4c44d1702 0x3d2e4698893082a 0x234a7b5c1731ea1 0xd9c7754ac5958a))))) (q (q (q (q (w 0x135e26b853c9dd7 0x17ea7b6c23b1ca9 0x3b1a7b7c2fd05fe 0x179c38e4ec78bc6) (w 0x3dce590813e9ee3 0x1dc27bac2331791 0x28927bbc76306a2 0x2fe42214a25873e)) (q (w 0x66c6fa4bf9888a 0x3de61c988749beb 0x3dee400828710e5 0x4400580150dcd) (w 0x2c00a86cc9efb 0x2ed43394f7f8022 0x8cc1d4854a976b 0x30f62f48c3c9f03))) (q (q (w 0x1f2c45a88511355 0x113422586729357 0x3e1620a8b4a9f07 0x3e1e46a844f1125) (w 0x9b27c4c1f31c91 0x388a7c5c1910142 0x45c2f94f8d8af2 0x3e462918bce9f1f)) (q (w 0x3a3a7c7c1151f1d 0x31b42704f9383a6 0xa8632482a089c3 0x354a324c5790b3d) (w 0x2fcc3c14d538322 0x3e5e74986189f2b 0x1d725dcc1d31771 0x1b645c24f9988a2)))) (q (q (q (w 0x7ec29c46d983a6 0x2e161ab84468a73 0x56c17a4f9b8222 0x3e7e0cd8c569f3b) (w 0x3e864368c251189 0x3e8e27c843f0a95 0x234a7d2c1910fcd 0x3e9e46a88cf0342)) (q (w 0x1e227d4c9530f2d 0x30743bb4fab92a6 0x3ebe1108e5c9f5b 0x3ec616982cf1c71) (w 0x23843bb8cf71131 0x176c6ac4fb391a6 0x17942ed88da9f6b 0x3ee60e988ce9f6f))) (q (q (w 0x39527ddcbf30f3d 0x224a52dc0cf14b6 0x123c6d54fa99f52 0x222a7dfc76f1f7b) (w 0x3f06451878f1d6e 0xbca7e1c0a116c9 0xf342b74fc58442 0x2efc60285bf00d2)) (q (w 0x28544f481290f5e 0x33e430a860d1336 0x2c3dc4069858a 0x245a094c0150022) (w 0x22dc7bf43cd8342 0x22de1108e488adf 0xe5439e842110e5 0x33e65f98894977f))))))) (q (q (q (q (q (q (w 0x122a094c88f0251 0x10844704bbf977e 0x11843bb4f7f8ea6 0x122c2278d589f8f) (w 0x236c23087729ab3 0x3d4e1cf8f529f93 0x3f2e5df844f1efd 0x3f363a984171111)) (q (w 0x35627e3cfc711c1 0x4fc3c64fcb9f96 0x3f463d982789f9f 0x1d226bfcd7f0915) (w 0x29d45a54fd3882e 0x3f5e51f8dd29fab 0x22244438e430b7d 0x9dc30a8eda9fb3))) (q (q (w 0x26a044c1030112 0x4be097813307c2 0x236a1f0c9c30f89 0xb340944edb9ef2) (w 0xfac44a4fdb85a2 0x10d41988b6a9fbb 0x169412b857f04ea 0x3f7e71184d30fe2)) (q (w 0xdb447e83d10cf1 0x2d2c39184c50bbe 0x3f86497817e8cf3 0x3f8e35a89311d2d) (w 0x3f2c44d8d6b1e85 0x3eee7dd889a9f97 0x153c2ad89ad0b41 0x167c25b855c935b)))) (q (q (q (w 0x100c2cd84ba9fcb 0xffc25c85a49fcf 0x9d47f2854d1fce 0x13027f2c9ad04ee) (w 0x102a7f3c27107fe 0x3f9c13c8fe98972 0x15642a885a10b3e 0xbca4d6c9ad1fca)) (q (w 0x122a7f2c2210a72 0x24264848fe79ea6 0xbca7f5c1131135 0x23ea7f6c2211b6a) (w 0x155c4934fef873e 0x2d9c19b8aed0b76 0x5d22abc5ad095a 0xbca7f8c0d501ba))) (q (q (w 0xc2c6394ff3859a 0x134c4af8cb30b4a 0x257e1688c4a8617 0x94c6fe84d30fe1) (w 0x3fd671987f09897 0x22024ecc19113b1 0x2e1c44c4ff79f26 0xe7c67c4ff991c2)) (q (w 0x74c46a461d8c3a 0xddc62e892699f3 0xdde256833715da 0x34da493c7571131) (w 0x2bb613c89f1155e 0x2eac13c802d1a6d 0x3d7e0c28f5e98bb 0x2e827fdc5610b79))))) (q (q (q (q (w 0x39f27e8ca6f1fa2 0xcdc2044e7d830a 0x63c0058e609ffb 0x3ffe6e98e618022) (w 0x163a544c90b1511 0xbcc12b85d10a6a 0xd1421b5001859e 0x2a2221bc4050816)) (q (w 0x7041795003898a 0x21da802c2751742 0xf02803c8811d6e 0x393604285551c9a) (w 0x3692804c2570485 0x1d5c3c6500b9e7e 0x10d43e88fdea01b 0x388c18585a507ba))) (q (q (w 0x40343cf430b89a6 0x299a807cf3f1fbf 0x137c5d0855518de 0x245c2d085a50616) (w 0x403c20684170f16 0x7fc07387932016 0x37451d430b9e7e 0x135e11184d698df)) (q (w 0xc2c3ce84211fbd 0x3cfc1e6430b9e7e 0x16a418543cd8616 0x14d42af85d0a017) (w 0x130c16782f30b26 0x245c45b858f1a82 0x1c242108b4b0892 0xc2c1e6879d1216)))) (q (q (q (w 0x403e8058f5f1e7e 0x22dc6a090011741 0x295c6d585091cf6 0x1e540ff85ab0f2e) (w 0xc2c5a58449122e 0x402c5c08af10842 0x3cfc1e6879d201e 0x18ac168856e8617)) (q (w 0x18ac1688e82879b 0x9dc4988fc29cf7 0x3be4245822b0d6a 0x235473d877108c2) (w 0x2c00a8f509f87 0xb44008818f0f8a 0xffc5a24f518c56 0x15442cf4b458056))) (q (q (w 0x136e0d384db04ea 0xaba5c3cb870e81 0x113c089848b1226 0x2e1e5c387529227) (w 0x2d747ea500b8616 0x1f640e98912a01f 0xacc31582d11fb6 0x402c8078fc31faa)) (q (w 0x88c48449138b5a 0x403c16e815d05f2 0x69c13c80a1170e 0xc2c48981850306) (w 0x5744af82f09213 0x244e1cf856e85e3 0xe7c46d8ef90ee5 0x403e13b822b1f87)))))) (q (q (q (q (q (w 0x96c17a80f3170d 0x388c2d287f11fea 0x3b9c76e501189a6 0x504050900e9dbb) (w 0x29d424586b51262 0x402c0ff851502ba 0x24247af830b2022 0x402e5c58b729dcf)) (q (w 0x3ac4159844f12e9 0x2d741688fdb0fb2 0x3f8c245500f8c56 0x3d7c7fc900f14ea) (w 0xc2c4848b871dce 0x18ac8078e389213 0x3b9e0c88f92970f 0x18dc23089590ee1))) (q (q (w 0x29aa7c9c6271696 0x3e4c3bc8a6b8206 0x29bc7a88b5c9f27 0x3f8e0608b1e9ea3) (w 0x3fe63a58eb70e81 0x33c72a855b0809 0x105477d8898a01f 0x16b47fc900f200e)) (q (w 0x24242068cbd0616 0x18544f485169ff3 0x106c4a9c44f12a6 0x1d3c3a887410ac2) (w 0x14c43a287390ea6 0x10546eb8efca00f 0x18ac5ae82d11c72 0x3a5a808c40d02ba)))) (q (q (q (w 0x4044809c93f13d6 0x40562068cbd1ebe 0x1ddc44c810300d1 0x390c4a9406991c2) (w 0x222443b883910f6 0x13a480a900692a7 0x24242068cbd0616 0x18dc5794e439ff2)) (q (w 0x74c49f862713d6 0x29ea579c30b0e96 0x16ba803c6151336 0x39e2721cff91c86) (w 0x96c1794ff9889e 0x2dac56b5015844e 0x7fc80a8dd30972 0x90c12a80fa96d7))) (q (q (w 0x29d41cf8fdca02f 0x10345d68ad91ea2 0x28941858e431212 0x10344d685a5095a) (w 0x2dac2d04a259212 0x390c484840d0b4a 0x57452d4a25944a 0x33c20283b51bae)) (q (w 0x360c20a8ad91516 0x390c484830b081a 0x21480b4a5b944a 0x2a2c0678e55080a) (w 0x10346c18ad9082a 0x24247218a2514b6 0x3bec3a049098616 0x2ec42d04a258616))))) (q (q (q (q (w 0xbcc11083e104ae 0x3d445d08a751896 0x296e2c385ad1cfa 0x5747a881c505f1) (w 0x374a545c62b0fe2 0x16825b5ca6f1b2e 0x40547e8851501e6 0x296c2d68b6b030a)) (q (w 0x296e48481ff144a 0xb441119011170d 0x2e1e0ae8b5d05f2 0x9e401680851a6d) (w 0x33c72a8409080a 0x106c20a89531763 0x29d40348b4b081a 0x98429885ad170e))) (q (q (w 0x296c51284e903fe 0x3eb2034c61d1212 0x2e8230ecedd082a 0x1a457949539bf6) (w 0xacc57c8e7a944b 0x7fc5d0822b16ba 0x70463c827894b7 0x296c0ae82f915e7)) (q (w 0x296e51280691212 0x1f143ec8ef90ed9 0x2e8411d8fed0456 0x3f0c4848a5b03fe) (w 0x296c0ff8ba10456 0x2bcc1794b879212 0x2bce0c2818305ba 0x3cf25c3ca5b170e)))) (q (q (q (w 0x94c2d082f501e6 0x2bcc5d0895304ae 0x2e1c512890903fe 0x2ec430e4af394b6) (w 0x24fc4f58f93081a 0x242403481ff15e6 0x1a652d8b87144a 0x5743158f3505f1)) (q (w 0x1876034830b0e5a 0x1e34484cea51981 0x74c30e8755058a 0x1a43cf85ad0f2e) (w 0x157c5cf85a0944b 0xb1473c85bf0f3a 0x1c5430e875508c2 0x28943cd890b0d56))) (q (q (w 0x1d2a034c0690f3e 0x1a418585ab0fc6 0xc2e03482d516ba 0x21b230ec5a900d1) (w 0xc2c74b4a258726 0x1e2a52dc93f13d6 0xd2c1d48789124a 0x3a943ea84431952)) (q (w 0xc2c3aa878d08a2 0x16ac3cb893f0d42 0x16a43cd8a5b00d2 0x1e32579ca5b00d2) (w 0xaf47464b8788a2 0x130c15783af0962 0x1144752844306ae 0x1e443c2878d0b1e)))))))) (q (q (q (q (q (q (q (w 0x74c27c81d30eaa 0x1a842d5879714ae 0x2bc43138601127e 0x1e6c391870d1702) (w 0xc2c57987950c3a 0x296c48b8a5b00d2 0xc2e2858b8880d3 0x18760d381c50979)) (q (w 0x242c3558f391b19 0x296e3b68f7c94af 0x2bce5a5839f1f91 0x2bcc5cfc4151da1) (w 0x388c5bc8e389763 0x1ad438d85bf0abe 0x3a0c22781d3070a 0xb447ed87470fb2))) (q (q (w 0x56471082f50566 0x2de62d684d700d2 0x26b426a85770869 0x312e2d68cbd1c46) (w 0x156c3e2831d086d 0x31e606d82770476 0x3fa26c6ca751e05 0x9dc13c8fe50ab6)) (q (w 0x36326cbc0db18f2 0x1a426b8d9716f2 0x37c45d04b799896 0xacc16882231d06) (w 0x56471082f505f2 0x3fb41f04c4b83fe 0x19dc11d85871b2f 0x2de40ff85ad1896)))) (q (q (q (w 0x47c1764dd780d2 0x6d4176c0071c0a 0x2fa41f380db04f2 0x3f9463c4a5794ae) (w 0x295c3e884e51b1a 0x2de462581ff1bae 0x2b0252bc0690b5a 0x19dc11d8a570306)) (q (w 0x7fc2d68b791896 0x36dc3474a5780d2 0x36c7b58efd0022 0x63c3ec844f0142) (w 0xb447ed82771782 0x381c71082f50486 0x13ec3f04ac182b2 0x36c21a834515f6))) (q (q (w 0x134c7118ff507ba 0x1a46c68345997a 0x280e5018bbe95f7 0x10241e9808516c5) (w 0x2efa5b1c33716ce 0x36c13b8b631222 0x3d7c5608a7515f6 0x1a452b834518d2)) (q (w 0x3f521a2ca570b5e 0x388453385a1081a 0x39f44a98ba11bee 0xd1452b806903fe) (w 0xbe411189529583 0xbb257dc1591c42 0xf9c4a981b51bee 0x2b0c6c680db04f2))))) (q (q (q (q (w 0x1a40ff8ac115f6 0x2d2a176c34514ae 0x1f8c74143459e6e 0x9d42ac861c8fc7) (w 0x187628a81a705f2 0x1a40ac81ff05da 0x1d3420b888294af 0xb1458688949583)) (q (w 0x3c3c3008d5d19ee 0x1ad435689e91256 0x2b5a356ca751fce 0x372444046b5871a) (w 0x52425c86b495f7 0x16842a8827704ea 0x26b4356840d1bca 0x16b403484db0a2a))) (q (q (w 0x136e52b81ff05da 0x1a46c680db0aad 0x295c17684db15ae 0x1ab608e89f289b7) (w 0x189c1cf8fb90709 0x56417a82b30b5a 0x35724d6c2ed00d2 0x2fdc6ae49f39706)) (q (w 0x105c3b24a578912 0x157c52b4b638e56 0x2bcc2068fcd0b42 0x2c9432b81b494af) (w 0x36c13c8d950aaa 0x8ec1768ad714ae 0x136c0ff89ad0cee 0x36ec579465780d2)))) (q (q (q (w 0x2c9667c8e8e94af 0x35ac78589990f5d 0x10346b484050742 0x9e40c88b2513e6) (w 0xbb432b8a5701b6 0x7fc4d686770456 0x136e2d6806909b6 0x388417c8e1f0a29)) (q (w 0xbb403481ff02b2 0x39347f4465789b6 0x36c13b82791fea 0x3c4c20b8740935b) (w 0x52413b822b0f5e 0x16fc38d86010d6a 0x374c25c8b63058a 0x37942d0855f202a))) (q (q (w 0x26b47ea840d1f9a 0x136c7af851500d2 0x195c53a81ff05da 0x89c12982f28d6b) (w 0x2bca33bcb6b0cee 0x2b0233bc6771fde 0xcdc50149ad873e 0x36c13c84090322)) (q (w 0x3dfc6b48dbb08c2 0x1a435a8af3081a 0x195c33b82ed0cae 0x1a40ff82ed09b6) (w 0x4747028f6a85db 0x36c505814f02a6 0x6bc1fd44db9c0e 0x15842ef41af9ed6)))))) (q (q (q (q (q (w 0x3d440e082f88caf 0x10cc17a82f91352 0x294c187831301fa 0x9e47028f6b0476) (w 0x54c01f8be904ee 0x19de0ad80c7029e 0xc3c189843301f1 0x3dac26d824304aa)) (q (w 0x54c01f82771c0a 0x2a2c70380c7029e 0x3dc4d4443382b6 0x19dc21982f505f2) (w 0xbb4219c0c702b6 0x1aac7e542ed80d2 0x19de02a8d2089b7 0x1c02d811f02a9))) (q (q (w 0x14e417b46b58012 0xeac52945398442 0x9ea4d4c03f00ca 0x47a13dc009036a) (w 0xb4451a4a03807e 0x1f462d487d0946b 0x3a6a52bc05f1c61 0x9847a24a8b82ce)) (q (w 0x2de60098e3c964b 0x3c2a457c8af18e9 0x12047cd4bc188ea 0xc461888bba8903) (w 0x39fa1bdc18906f5 0x137c6194bbb830a 0x30ce0d08e7c97ef 0x15c260ac4a11829)))) (q (q (q (w 0x5dc26745718942 0x133e0c5852682ef 0x1a3a293c48714d9 0x29bc3d9447588ea) (w 0x121e2438c348d1f 0x25da23bc4771e71 0x5c5bc47b382b6 0xdee0ac837a92ef)) (q (w 0x32a25bcc5db1e55 0x2146d84c3588fe 0x11fe23f8bf89897 0x1b9c37f87f31349) (w 0xc645d247f38d72 0x215423e883897f3 0x440d74c7585fa 0x30640138d1098f3))) (q (q (w 0x32a60f88e84804f 0x335a49dc93b1695 0x2dbc52d4cd78216 0x2dbe09487b51d62) (w 0x34463ba8fbf0ee1 0x224444b8fbd1125 0x38a26c6cd1108a2 0x74c7a54db181a2)) (q (w 0x24e47478ff70726 0x7044a984ad1696 0x7fc1138dd30322 0x40044ec82749b6f) (w 0x88c5b78b4b0892 0x36ec0ac8db7116e 0xbb4179806902b6 0x36324ecc2ed0b56))))) (q (q (q (q (w 0x2e04578853b0a12 0x4c45bb8dbb1696 0x36ec4ec893b05de 0x2dbc034815902b6) (w 0x1a40ad8dbb02b2 0xbb44ec82d3059e 0x27642d582ec93b3 0x1a470c893a93b3)) (q (w 0x1d408f4b6f85da 0x53c0a980f9007e 0x2dbc2068dbb018e 0xbb40348e1913b2) (w 0xb3c11187e296df 0x2dde17a88b705f2 0x2dda6c6c4c30b1d 0xbb44ec8b6f0b56))) (q (q (w 0x7042e382f293b3 0x63c70a8c7896df 0x18d4358893c96ef 0x6440d08e19040a) (w 0xbb44ec80691ba6 0x27640d0815b135a 0xbca49ec06905da 0x24f463cc2cf044e)) (q (w 0xbb44ec81a103fe 0x7045bb8952927b 0xbe416782d31ba6 0x276449e8a6f05ea) (w 0x24f6176806903fe 0x24f24ecc95911a5 0x24ea49ec2ed0b52 0x35ea6dbc06902b2)))) (q (q (q (w 0x3c040808516ce 0x265c6bf4dc98486 0xcdc6b584511782 0x102420283a118ba) (w 0x36c6db840d1ad2 0x1a449e815b02b2 0x265e17685a903fe 0xe261c481851cb5)) (q (w 0x265c6bfc5a90b1e 0xbb449e806901b6 0x2c5c23784089b6f 0x38545bb90010e26) (w 0x36c13b88b704f2 0x16a47af815b02b2 0x265c6db858f094e 0x11be034893d05da))) (q (q (w 0x37246ca8b6f12a5 0xf9c4bb82430012 0x31e406d827904ee 0x7fc23785a90342) (w 0x11be034893d05da 0x36c0a98b3713e1 0x1c4c63489a88e27 0x25de06d814f02a6)) (q (w 0xfc59b8e0514a5 0x265e06d814f02a6 0x24f423785a912ed 0x1a60ff806905da) (w 0x16f2176c50b1145 0x27a423185930996 0x2e0473c829311fa 0x1584162891f0e46))))))) (q (q (q (q (q (q (w 0x15ac14d851288c7 0x164c2cc85330ada 0x180467b888a88df 0x15ae69684cb8c4e) (w 0x15b63b48c2b1115 0x229c2b0887902b2 0x1a445480691156 0x5643b488ab0ad6)) (q (w 0x143c0be456b80d2 0x158c2d586711146 0x164c1ce82930536 0x1eec42085331512) (w 0x1bb439188fd113a 0x2564451439d8baa 0x189c31b85ab0b7b 0x15ae034856b127b))) (q (q (w 0x15ac4bbcf3f0f1d 0x25b43b4456b80d2 0x26a605381030e86 0x1e3258bcc050f19) (w 0x26a409f4b6f99ee 0x26a649f89eb14da 0x1da44458a751911 0x25dc03488a702b2)) (q (w 0x2dde034887900d2 0x31e44518ee71ba5 0x7fc2b58b770342 0x15ae5bb85ab00d2) (w 0x1a445584cb0ed1 0x26a43c74b7782b2 0xb7c2d688a316ee 0x16a4034856b10f2)))) (q (q (q (w 0x401c09f456b8ad6 0x1c6c333853296ef 0x36ea333c3850de2 0x22ac2b085df0866) (w 0x10ce45288a9114e 0x1452378cb37035d 0x10cc450871b9ebe 0x10ce03481ff0ad6)) (q (w 0x7cc7508e210ad9 0x22ac2b082f505f2 0x222a2b6c0691312 0x15b42194c2b980a) (w 0x1a44548879114e 0x89c70f44338ad6 0x115c73c456d8a2a 0x372608587789b6f))) (q (q (w 0x322644c8e671911 0x23826ebd00b127d 0x24fa644c7771912 0x36ec3a180a71d72) (w 0x39e26f8c8790f1e 0x22a445388ab14ea 0x10cc0348df09bf7 0xb341688e389be3)) (q (w 0xbe40ff856c9c3f 0xb34750456d8ad6 0x38f64f58b649c63 0x3dc49f87690142) (w 0x26243c78ea1059a 0x1a417a82f903e6 0x10cc2b5856d1be2 0x6140e287f08867))))) (q (q (q (q (w 0x15b40ff85148adb 0x37c6219856b05f2 0x94c12d8bf70b3d 0x1fc426989529c87) (w 0xbe42b68df11c86 0x15ac0ff843305ea 0x2dcc19188908867 0x1a449e456d87ee)) (q (w 0x1a475044338866 0x37c62b582f4927b 0x35b2726c50b19d5 0x3b0c4b38965093a) (w 0x2be445149658a16 0x1a40e082750456 0x14524b3cdf10566 0x16b40ff89670ad6))) (q (q (w 0x256446a49678866 0x15ac4b382f89adb 0x399e4ac88ce92cf 0x2a22565c10b1595) (w 0x11ba73dc6c911ea 0x340451f4e7d91ea 0x26c41c281d31d06 0x7cc15985d50c4e)) (q (w 0x16b46f8856b05f2 0x10cc4b3856b1312 0x15ae546853a8867 0x259e3b7810b1121) (w 0x10cc0c28ab31745 0x33ac37589029be3 0x39fe5368cfe8dd7 0x1baa746cafd114d)))) (q (q (q (w 0x228c450850b0ac2 0x1bae45588a7114a 0x2f7c3a64e9b9762 0xe7c75cc8830f32) (w 0x36ec3758e9b02b2 0x22843748e4c8dd7 0x242c45588a51146 0x24d43758b5d1762)) (q (w 0x2e8c6f881311cbe 0x3d4c5a546eb8866 0x195c4504e9b9b76 0x195e45588a7114a) (w 0x1da2761cdbb1d36 0x21e4453888b1a96 0x2d746a5cbb11156 0x2382761c9351d86))) (q (q (w 0x52473f4927924e 0x140c5218d0f0142 0x1bac76181ab09ce 0x1bae6f884331746) (w 0x1da273fce4d115d 0x229c452874308c6 0x2ec442087bb1156 0x2bcc45444639b76)) (q (w 0x3a82231cdbb08c6 0x57416682d11d36 0x322446e4d4b9a96 0x32266a58e1f110e) (w 0x32226a5c1ab1fad 0x1972375c6eb1be2 0x6a644c1ab149e 0x37c621986eb141e)))))) (q (q (q (q (q (w 0x229a6f9cdf30a75 0xd1438a88ab1ff6 0x84402f8e1f9216 0x1424219801b09fe) (w 0x23847e387ec9d37 0x142474d87ed9152 0x14ec0fd8df302be 0x2b0c6dd82ef0566)) (q (w 0x78a74dc6eb1be2 0x37447028063038e 0x34f40d18a69041e 0x3a6c0ac82cd05a2) (w 0x6c6a582ef1bfe 0x71e3758df10866 0x3043f9c7f3134d 0x84c6e882731c0a))) (q (q (w 0x14041084e9b8566 0x15c7f187f28a03 0x3a6c0d48e1f0a02 0x37cc28482b30fda) (w 0x352c29d81fb05ba 0x1c863908fd88a03 0x37ec20a871711c1 0x3c142808a750e42)) (q (w 0x14ec28481fb05ba 0x6c0e3815d1586 0x10cc6f882b305de 0x27d417a41c78dd6) (w 0x129610d8e5f094a 0x24fc3c78e3d0ed1 0x28406389351762 0x118c17a82dd01ee)))) (q (q (q (w 0x22ba07bc2f9042e 0x15bc71c88c30bbe 0x3dc6dd82f5059a 0x118e25282170436) (w 0x230c45784150bbd 0x18ac1e68ea11c72 0x12942318b5d1dfe 0xbe407b821b042e)) (q (w 0x3de0e384331746 0xbe21e6c0571835 0x3dc00d8463843e 0x3a8207bc433038e) (w 0x85c10d89f713e6 0x1c2473e41c78036 0x22ac45287430dd2 0x2d2c48588410f76))) (q (q (w 0x3502280cdbb14ea 0x1bae3da874717be 0x1e6238bc2170436 0x131444a872196b6) (w 0x1fb653687948e8f 0x1c244f585930e8e 0x97c485893f0abe 0x6a405080e1011e)) (q (w 0x1c5c11d827504ee 0x3dc00d850102b2 0x23e49a8dbb0866 0x3a843da8415038d) (w 0x71e00d82170436 0xe7c190838d13dd 0x1e62280c4c50966 0x1c5e46d87730112))))) (q (q (q (q (w 0x1404466830b1189 0x157c391870d0e2e 0x3c42d6825f14ea 0x9d413b8191041a) (w 0x3dc00d81c70476 0x23c0ae815b0866 0x1e7411d808881e3 0x238471c8fc70eee)) (q (w 0x56c0ae80f11152 0x6c10b821b011e 0x9d2044c43301ee 0x22472f81ab0ab2) (w 0x10cc07b801b0436 0x23e179808985de 0x1d0a078c6791155 0x239c078839f08de))) (q (q (w 0x1c3437484c511ca 0x242c3848f610e46 0x1d5c44a41c79b76 0x11be46d830b914a) (w 0x11bc58e81c71265 0x71e07b85411b76 0x2bcc3b48a6b0f1d 0x19e60ad8cfc88df)) (q (w 0x19e476684151351 0x1054444467985be 0x19e423747179156 0x2bca237c15d02b6) (w 0x11bc44188a5082a 0x3f1c586446f82ba 0x22a447088d911a6 0x574485871508de)))) (q (q (q (w 0x16b404782b3038e 0x6c0448c8901ee 0x39fc74140898866 0xbd410d8217059a) (w 0xb342b7408f85f2 0xbe417a821b042e 0x19e616889de88df 0x6ac17b8dd11a5d)) (q (w 0x336c07f4747894a 0x8ec12c8fe30aba 0x23a3dac2f504b6 0x38e416e87e90dda) (w 0x85c3da89f70ade 0x71c17c82f50436 0x16b404487470e22 0x22607b84330036))) (q (q (w 0x283c5618db51be5 0x70c555408f843e 0x1d1e29e8df3038f 0x1d1c04782d1141d) (w 0x10cc3dac01b043e 0x1fce07b80890b5a 0x6c10f81ab1c05 0x2242d684330fe6)) (q (w 0x16b43da408981ee 0x12c4010832881ef 0x23d448e43299752 0x229445488ab0ac2) (w 0xc4c5e147b5914e 0xe5c4364313860a 0x22264898ea08fe7 0x22bc7418e4d0add))))))))) (q (q (q (q (q (q (q (q (w 0x254a461c2170436 0x230a489cdd30382 0x7fc4fb856f1e02 0xbb2461c2170436) (w 0x1e7a48ecceb073e 0x1a445149a994da 0x1ba403488ab1c9a 0x2d6c3cf49df9216)) (q (w 0x9dc44d80a101b6 0x1e7a4f9c8c30476 0x39540ad822b18d6 0x22ac7bf80f093eb) (w 0x23944fa80f19182 0x27d626287230e1a 0x27d43bc815d01e1 0x27cc17c82f30566))) (q (q (w 0x239431389310a82 0x247426287230e1a 0x242c37489df0036 0xe12078c5af0112) (w 0xe160e989650586 0x28406d8b5b0f29 0x22bc11d82771122 0x1f0c2a083850036)) (q (w 0x113c45043859262 0xbcc1598b0d1122 0x1bb45738715070a 0x23143f486271216) (w 0x16bc04480f1119a 0x28406d872081e3 0x230c11d8277112a 0x6c03488a4870b)))) (q (q (q (w 0xe163138931070a 0x2e0c206900f11f5 0x1dcc46d8089114a 0x57447d830a8e43) (w 0x236c1c282f90e42 0x3c62d7808901e2 0x24d2185cc1d0f39 0x32846c940f181e2)) (q (w 0x229c6158768870b 0x1c543138601073e 0x1c865c08a151216 0xb1444a84570c21) (w 0x16b43908e650ee6 0xe7c455461181e2 0x1844461c8db0e43 0x24760c28ab28c23))) (q (q (w 0x2596168821705e5 0xa4c20f85131b31 0x1ed43a186570536 0x131447288e7073e) (w 0x1fa458e86ed1232 0x2464280429382ba 0x6441068eab0fd2 0xb4416689130436)) (q (w 0xa4c17a82f91fae 0x241c44a42938c22 0x57445288fb0f32 0xb34489441f82b2) (w 0x107c17a82f908de 0x16b446186110526 0x37ea078c93501e2 0xa4e4558769058a))))) (q (q (q (q (w 0x28543cd8b170ea9 0xa4a20fc6010e2a 0x107a237c01b00d2 0x189c4858b8114da) (w 0x3a0468780a11352 0x107e078808908de 0x140616281030559 0x1d543c684571595)) (q (w 0x31bc2ab45138f2e 0x2ddc3cc4611866e 0x195e3b988cf15fe 0x36c452855713dd) (w 0x26c44ac87f28aaf 0x144c3088e970c32 0x6c03485570b5a 0x195c04480f1083e))) (q (q (w 0x6c03485ad0aae 0x22ac04480f1083e 0x139a289c01b00d2 0x9d432e85590436) (w 0x144c2abc1ab149e 0x1e3220fc0f1083e 0x1e7c3cd87551b6e 0x107c0ac89768a27)) (q (w 0x1c6c2acc01b00d2 0x44c243461181e2 0x195e6ec82f4890f 0x1c6e4678eb71129) (w 0x1564308861d01e1 0x184610d865c8ab3 0x2b5c445848710c9 0x343c7f880571ca6)))) (q (q (q (w 0x290c10784a502b2 0x397c20f81310a06 0x2240d58a4f0c22 0x15642ab855901e2) (w 0x103461040f181e2 0x1fe403488aa883f 0x1a40ac8292890f 0x3bec44542938036)) (q (w 0x1a414984a58f1e 0x334c75042938036 0x27ac60e8769146a 0x2624034878f127e) (w 0x37f45d0450381e2 0x6c38985028aaf 0x1e5a281c0890526 0x564252455992b2))) (q (q (w 0x28d4669893c894b 0x140c1498f5f08de 0x228a149c01b01e2 0x1a424387690996) (w 0x74c484446f8036 0x1e7c3cb878d058a 0x11ba265d0130eaa 0x1a425282930b5a)) (q (w 0x9ec501446f8036 0x9ee06d814f02a6 0x262413d84cb0035 0xa4c07885ad08de) (w 0x334c3f1427b8112 0x11bc4c4827b146a 0x3c414985ad0036 0x2d9c1d08c8684f7)))))) (q (q (q (q (q (w 0x30dc32a8a010d42 0x74c162810b19ee 0x1da4451888b14ea 0x1a406d8159090e) (w 0x24947d5446f8036 0x30dc4f5834b06a2 0x2dbc75284570caa 0x1e5c3c681d3058a)) (q (w 0x4aa243c7550f3e 0x256446a8771058a 0x224c53d87668257 0x26c45f2812b1136) (w 0x185430c860d1336 0x3f02095c4871d2e 0x6c03485ad08de 0x6c2d6812a88df))) (q (q (w 0x124c2dc86d88257 0x8dc31c8675039a 0x2ee4157806d0492 0xe0a036c11303a6) (w 0x26c44c382071aa6 0x21a41a8806d0ca6 0x44c7cb81430eb2 0x3974741812903a6)) (q (w 0x28d466986570fb2 0x6c23789970256 0x16b413d84ad09ae 0x22413082930a82) (w 0xe2429e406d81e2 0x1e72095c21f01b6 0xacc0508a6d0a26 0x34f478282f304ee)))) (q (q (q (w 0x2b0c095808f1812 0x3c4036821f1bfe 0x25943a340898112 0x3fcc69e408f843e) (w 0x37fc044808f0a42 0x1b410f891d0a76 0x1b40ff80f701e2 0x1b410f8c8901e2)) (q (w 0x74c5c7406d81e2 0x189c31b85bc8113 0x315a047c01b00d2 0x229c45088a311ea) (w 0x16ac04740f1914a 0x2fd45d0408f80da 0x1d0c47a839c81ef 0x24ec45288a71152))) (q (q (w 0x1b470c815b1b76 0x123c26286c28257 0x3a0c2b78e390322 0xbe44578dd31d62) (w 0x373448e812b1d5e 0x1b42d5808f00da 0xacc0e482aa8257 0x1b42d4812a8287)) (q (w 0xa6c2b1850c8257 0x1d0c73d85df19d6 0x227442087bb1146 0xe7c45388a11152) (w 0x3ae46dd85d50dda 0x373448e86eb048e 0x736047812b00da 0x6ec14e864b08b5))))) (q (q (q (q (w 0x122c2b288e50962 0x3d8448184c52006 0x38e47558ea1091e 0x296c7588e830ade) (w 0x1c3447e893f0d62 0x6ec28642378e46 0x177c8018ceb0ac6 0x22a445085d50dda)) (q (w 0x22943dd8841113a 0x24ec45388a301e2 0xb7c1308237048e 0x373448e87230e1a) (w 0x1dda11bc08f00da 0x12ba124cb9f0616 0x23d42478b6507da 0x228445187690f1e))) (q (q (w 0x92443c88a5114e 0x734073815d046e 0x1c3449f89eb0256 0x4ae03685ab0e46) (w 0x22920e6c13f0f31 0x8de46c8883082a 0x4ae03685a90255 0x23c4f08dc11111)) (q (w 0x4ae036812b1d5e 0x240c24785630651 0x3aac7588e83098a 0x3c60c880f08493) (w 0x1d0c47a839d114d 0x9ee0368933073e 0x33c13c839f01e1 0x4ac391870d04f6)))) (q (q (q (w 0x22545f9879881e3 0x24fc4f5893b02b2 0x1b42d580f1114a 0x922078c06d0b52) (w 0x1c341c983990b52 0x177c39184a311fa 0x1ef47558e390ade 0x3c475789e11b82)) (q (w 0x16ac1f381ff0b62 0x3c6036808f0256 0x36c3c78b5b1115 0xc8420482498142) (w 0x1c8c4f5870d095e 0x23d4453848f127e 0x10341cf88a11146 0x1b409585ab01e2))) (q (q (w 0x152c15f84b484f7 0x101420483a10642 0x1b42d4827a8527 0x246c2d488d684f7) (w 0x102413c83210322 0x231c46788fb019e 0x16ac078827b081a 0x1e32078c06d0256)) (q (w 0xa4a095cea517ca 0x9246bf427b8142 0x1b4219893f13d6 0x92600d806901e2) (w 0x34f214dc9591189 0x37fc6de85a9123a 0x3c4124821f1a12 0x247472f40f180da))))))) (q (q (q (q (q (q (w 0x16ac04785a90262 0x1e3a124c06d01e2 0x392469e429d97e6 0x129c047821f1b7a) (w 0x9242d4858f1ebe 0xc4a036c06d01e2 0xa4a047c30f0612 0x68c6e840f1891e)) (q (w 0xafe11e8e748493 0x2d2c22c82c70e39 0x33c07842c7852e 0x113c5bf8b7881e3) (w 0xc3e5998d168617 0x1e6c3c58dd70f19 0xca60678a708627 0xba21c4c5f51f05))) (q (q (w 0x3d64431439d8c5a 0x116e2d48d368867 0x1cfc0dc8cad14a5 0x1cfa0dcc40d082a) (w 0x11be2068415080a 0xca603d83290e61 0x21443e58f631695 0x2254485865b116a)) (q (w 0x129661e8772890f 0x105447d897b02ae 0x1b4416848704c2 0x27ac5eb8894890f) (w 0xe7c2438799127e 0x73408e84a4890f 0x24fc4f58101105a 0x121e1cf806d090e)))) (q (q (q (w 0x2e5c0ab86690e99 0x2d2c1d0846e894b 0x12943b989391782 0x242c32d882d01a2) (w 0x129644a893f0d42 0x22542528bd70f31 0x1b34036893f13d6 0x73408d8938894b)) (q (w 0x40449f8b4b13d6 0x129403d808308de 0xe7c03684870d9a 0x1cb45ad8d6a839b) (w 0x3752243c0a1019e 0x3daa252c0a10c36 0x3e6441044c5811e 0x2084720881c8997))) (q (q (w 0xadc42345039056 0xa6469c828f1512 0x360a286c90b0cb6 0x28346c041cd839a) (w 0xadc2fb451381a2 0x1596029895a8ac7 0x110a2dcc0d11419 0x24fc3508b4b083e)) (q (w 0x177e5628ea88b7b 0x2f22306c40d1d31 0x2512308c61b1826 0x2e2c3b1847d00aa) (w 0x1dd420a893f0e4e 0x1876228876f0eca 0x21c2316c1571c2d 0xf4c1a046398646))))) (q (q (q (q (w 0x122a1a0c3c1062e 0x2dcc05a80af0712 0x1ea4417881f082a 0x1ac45c58819104a) (w 0x5ac0b6854a8713 0x2bc33985f502d7 0x2d61d48b73016a 0x1cda32bc04911e5)) (q (w 0x20a4417882b01e2 0x3a7c7c2897e81e3 0x19a61d488028cbb 0x2f8c417891f1065) (w 0x20bc48d882a8ceb 0xb1c48f46c39052 0xc841a5864e858f 0x74c4c98783103a))) (q (q (w 0x20ac1c48c2508fa 0xbc0078829105e 0xe2639f84151716 0x38041a589d70f3d) (w 0x11f44c980b50642 0x33e446f8f87119a 0x31d43918a7d005e 0x1134225893f1716)) (q (w 0xfdc31c88c88c9f 0x18b439e463996e6 0x116a36cc7630f12 0x116e0078b730142) (w 0x18b4375cbf30f35 0x116c3ba87138e9e 0x242c32d89eb1a76 0x24fc1c484511716)))) (q (q (q (w 0x1c8c47e8f610c9e 0x1cfc20a87571696 0x1e221c4c01b00da 0x1e5205acc25016a) (w 0x10f4660445b97e6 0x36ac27c857103d6 0x23341488297091e 0x19d47c388330fae)) (q (w 0x2e045788cf911be 0x193e5a5844d0eae 0x1cb233acf590f05 0x19d469d84a50226) (w 0x196c05080db019e 0x3c69b83e71216 0x36c3f6474780da 0x36c24347598142))) (q (q (w 0x1ed62108d370ecb 0xe8a1c4c7470711 0x2dcc1fb83f50f9e 0x34da1d1cb731192) (w 0x3d841d180a1001e 0x2d2c5c588fd089a 0x1054017893f0e46 0x3d643cf47478e7e)) (q (w 0x16ac69b80a101b6 0xd061a089c68f7b 0x1ed400787570f79 0x1ed6007893f13d6) (w 0xe2603683890e8e 0x246c05a83211465 0x1d1e01787970f36 0x64402b86570429)))))) (q (q (q (q (q (w 0x3bec3cd8747016a 0x29f449f8b8b005e 0x2d2c226844b0e46 0xe8c0508a0908b6) (w 0x23f42268c751ec2 0x1c8c5a589eb1716 0xe8e20a802f127e 0x1d1e3cb862d0e95)) (q (w 0x1cb21d1c3a30e7d 0x3d643bd87850a1a 0x28406787590cea 0x19d65a5844d0896) (w 0x1dc43ba891b0edd 0x9dc1218255026a 0xc84361871d0566 0x6441c5838d007a))) (q (q (w 0x19d41a0827900ae 0x3c5a5844908a2 0x12ca361c3a30aca 0x196c391870d0b22) (w 0xc840c8845b1216 0x121c20480f104f2 0x29f4361840d0842 0x24fc39189eb0e1a)) (q (w 0xe2403683a30aca 0xe8e4888d5881e3 0x116e39f8415079a 0x1d5c243c9eb1f75) (w 0xaec7fc4591927e 0x10847bf87370e9e 0xf341a080cf0b22 0x3c42d5845b0aca)))) (q (q (q (w 0x3c6007806d0712 0x14343a9862d1f75 0x1f5c42e838994ea 0x113422584151066) (w 0x2d2c3ab89eb0b52 0x116e39f8415127e 0x116c361c5a91199 0x1cfc20a845b8eae)) (q (w 0x23545dc879e8eb3 0x1f8e03687588f7b 0x18b413b822b0f79 0x29d42868753019e) (w 0x112c41987d710ba 0x1d5c5a585a9089a 0x1b400d86270c02 0x21143a387708a1b))) (q (q (w 0x2f042de81130db2 0x9da36cc93f0d42 0x10843b2846f0ab6 0x24fc4f580f10fc6) (w 0x1434361474780da 0x3c43f187470eae 0x1b0e5a3831e8a1b 0x1b0a243c487127d)) (q (w 0x44c3c987890b76 0x4c24485bd108a 0x11341c447479f52 0x24fc5a589eb0896) (w 0x233441987d710ba 0x1ef620a83898eae 0xe845a88ccb0db1 0x24fc4f5876508de))))) (q (q (q (q (w 0x1b66227842100da 0x211c2fb8297079d 0x19cc15b82b50e02 0x23f47b48611061a) (w 0x21743cf87230226 0x233446088330fae 0x15942c8841b0db2 0x150403687bd0e7e)) (q (w 0x16b4078850d0b52 0x87412440f181e2 0x2840688ed88493 0x74c1ab8992861b) (w 0x34ec3d4882b0bd6 0x7c43e86050176 0x31d47b08b7308fa 0x34ec316874e879f))) (q (q (w 0x19c1e7882f0eea 0x98409c830d1a6e 0x24fc5c587090cb6 0x122c22684510896) (w 0x1cfc00d890b0d56 0xc4e7ac8312861b 0x3e8405a84810f11 0xf3a286c3a9184a)) (q (w 0x34dc03386eb17e6 0x98418683130142 0x112c38489eb0cb6 0x242c355848b089a) (w 0x6c49f8b8b0e7e 0xc8423e86ea861b 0x3c41864313974a 0xd54223430d80da)))) (q (q (q (w 0x19ac2f58c0f022e 0x2dcc23e801f10fa 0x232452388c500ce 0x31d418687c30d6e) (w 0x24fc3508b8b0e7e 0x112c3848f6101e2 0x242c355848b089a 0x1db4361430d80da)) (q (w 0x2c121e7c4270c5a 0xc6459185250b96 0xf3c21b8165063a 0xc7606a808f172e) (w 0x1cb41e7c4270d85 0xf3c3a544278f26 0xf3e2138bb91166 0xc741e78d3b1f29))) (q (q (w 0x271c115807718aa 0x3545d58277080a 0x196c186808f098a 0x189c300893f13d6) (w 0x734298864f01e2 0x1aac24584510892 0xc3600d806d1216 0x1d942048c5d08dd)) (q (w 0x1054210873f063b 0x24fc4f5830d081a 0x2fcc354430d80da 0x1b422d830c879f) (w 0x116e15f84c4886f 0x10de18680f1086e 0x6e439f8cad079d 0x27ac21b840d082a)))))))) (q (q (q (q (q (q (w 0xc3403680f1127e 0xa4414b8bb48373 0x20cc3eb885d17c6 0x18dc225844d1182) (w 0x10543138b4b0eae 0x158415d830a861b 0x24fc4f5831c8617 0x6c2d5830d0e7e)) (q (w 0xe24210840d00da 0x16b40dc806d0b56 0x18b41e741b98372 0x1eac32e8d3b0e62) (w 0x24fc4f5890b0cb6 0x2ec69d881c861b 0x19c13081390b72 0xc6c1ba8b22863b))) (q (q (w 0xc6e5d28387062a 0x3d84393831d0a19 0xc765b9847d003e 0x17ac69d84810175) (w 0x3e8418e87c31052 0x7c43e86050636 0xea45b9847d0642 0xc760338f6104c2)) (q (w 0x20bc3ba8d3b0e25 0x113463a830d063a 0x1a8453e844b08a2 0x196c38489eb1716) (w 0x242c49f87231696 0x6e439f8415039a 0x1642186c06d01e2 0x269423e8e010b72)))) (q (q (q (w 0x24fc3ab8b8b11be 0xc2c4d2431d882a 0x1cfa185c7ab0d72 0x1b407881b9063a) (w 0xe22186c30d0b56 0x16e47ca431d80da 0x2d4c281438980da 0x271c40e83a106a2)) (q (w 0x1b4415848f0712 0x24fc35089eb01aa 0x2e04578872314fa 0x16ec5f984268713) (w 0x39d21e7c5ab0b72 0x109e4e38085810a 0xf3e06a8d3b079e 0xf3c4148389105d))) (q (q (w 0x242c49f865b13d6 0x131418e85ab011e 0x6e418681cd00da 0xc6436141b981e2) (w 0x6e4042846e863b 0x1b418684c501aa 0x1d5c4d2408581e2 0x1b43ac80848373)) (q (w 0x216078808508b6 0x90c12b82530ba1 0xe1c191886281e3 0x14dc261877d095e) (w 0x13d41a585091122 0x2bc40e9848f1326 0x1c8c5c088930e1a 0x20f4163889b0b56))))) (q (q (q (q (w 0x225c44887b7111a 0x19c454542c7882a 0x73c4238a890962 0x151c28483a509ea) (w 0x20f411580f10a96 0x1c3420a87b7111a 0x2e04578872314fa 0x1e32186c897091e)) (q (w 0xe2605080c714da 0xc84191831b10c5 0xe2413981911236 0x224c3a08247061a) (w 0x34242d58d3b0252 0x11241b68bd51136 0x20844858b4b0cb6 0x105444b889100da))) (q (q (w 0xb1c00d87b90492 0x73403688210e7e 0x8740d1820e84e7 0xc3458f8014861b) (w 0x34ec0f187410182 0x196c44d8d090b56 0x223c410890b17aa 0x6c139800f00da)) (q (w 0x20840e6873f058e 0x1d02163c08500da 0x34dc06783899a76 0x1b4410890b0cb6) (w 0x271c62a8b22879f 0x1c3406a8bab0526 0xf3c0e6872314fa 0x74c24784f50a12)))) (q (q (q (w 0x2f5444d85ab1126 0x208400d8b8115e2 0x225c448888f00da 0x16ec18e842a879f) (w 0x16ac06783410526 0x16ac449848f0712 0x1c3453e8bd51136 0x73448587230cb6)) (q (w 0x223c41f806d1042 0x4a2149c8971122 0x16ac0f1830d163e 0x20845ea889b1a12) (w 0xa4c06a800f00da 0x2140e682c7079e 0x16a45ea889a858f 0xe26036830d9042))) (q (q (w 0x38b2042c085058e 0x2eac69b42c78292 0x12060dc87b8886f 0x108423787650e7d) (w 0x184c26d4503882a 0x136e1a08765019e 0x1d72185c30b0f71 0x1dc2286c83308c2)) (q (w 0x33040e98cf91706 0x14365a5850d1492 0xe8a1a2c92f0689 0xfc00782731836) (w 0xf3a308c0850b5e 0x18442d783cf8f6a 0x36c2c882928c9f 0x184432783cd0682)))))) (q (q (q (q (q (w 0x1cfa308c5af001e 0x16bc3088415079e 0xf3426d43cf80da 0x1054210873f079e) (w 0x16bc036800f0c22 0x46c09f8dac879f 0x24fc5a589eb14ea 0x1b41e7830b0202)) (q (w 0x20c262430b810a 0x108439f832908de 0x1b41e7830b082a 0x2dd43ae430b810a) (w 0x13144bf43299042 0x47c30e8272879f 0x24bc1a044db810a 0x2d2c26d80db0c23))) (q (q (w 0xc6a26dc085023e 0x1ec45c583f10642 0xf3c393893f0752 0x4743dc86b90d6e) (w 0x136e0e6808509b6 0x2d4223835110d5 0x1e6a05ac3a91f42 0x31d41c580b51df6)) (q (w 0x40439f82730896 0x48401f802f008e 0x24fc3508b8b010a 0x2d2c1b6872314fa) (w 0x136c48587091ec2 0x19d41a0427380da 0x48401f80470716 0xa4c03684db010a)))) (q (q (q (w 0x3ec0b2404784e6 0x4741e0815307b2 0x36c1e7846f007e 0x9ce20a873f081a) (w 0x108408084a50c21 0x9cc09084150e7e 0x11e0368085008e 0x17c61e8d110035)) (q (w 0x28f429b8de30a12 0x35f2139c31b0efa 0x1aac578827319a2 0x1cfc194890b1702) (w 0xa4e0408e7484e7 0x3c0e6811b04e6 0x11c03d808308de 0xc4a139c06d010a))) (q (q (w 0xc4e18d8a3d062a 0xea47d08b850169 0x112c63a83130dd6 0x24fc3508b8b13d6) (w 0x2d2c1b6872314fa 0x3f3c48587091ec2 0x11bc080893f13d6 0x11c03d82730106)) (q (w 0x1b439f81cd010a 0x11e04280470526 0x11a01cc1630071 0x1dc2023c30b0b56) (w 0x24bc1d140898112 0x1ec13b40b58372 0x10542d480b50102 0x214036830d0e7e))))) (q (q (q (w 0x4742c840b5808e 0x6c08084810a1a 0x47411580888373 0x40406d845b04ee) (w 0x16a40dc40898036 0x11c03680850712 0x4843a384868373 0x16f422784510112)) (q (w 0x140c3b283a1076a 0x4040e686271262 0xe2403680b5010a 0x2260dc8421008e) (w 0x11c044800f08b5 0x3d0c44d4089816a 0x4743558591125e 0x3dfa0dcc3451216))) (q (q (w 0x16f2139c7d91eda 0x2f54410430b889e 0x189c49887650616 0x6e4210827300da) (w 0x131402282491a8e 0x2d404780850202 0x73402380890b52 0x16b404280b50526)) (w 0x47808e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700827897895),(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,11677712430),(19,8929192488068478787719),(28,4462635250374772020400477166567572),(35,614087779472288341232139903070),(39,71334740848004539339735178),(40,716156463526002742),(52,7121267441558950232111),(54,1116998822741934174),(57,7969948301930314039449),(72,1121523315976560841),(75,972894629648343190),(86,117570471175457090184601610),(94,14362787926),(116,95),(120,9335142502163994271890),(123,1035928531555983534),(148,98967590600794),(149,10604478491),(151,465519862336850895076083253388),(152,16242262243),(155,116009685147786),(157,173175161962518),(161,172636010537010),(165,1360145918250639407),(181,203417369329699),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(187,911232676960712175905661231149),(189,20771621605575931284374485218900844591),(190,14905419600110310195234),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(208,139104932995265),(214,1040455772629491847),(215,8523269560997508169866),(216,8523413684433464967302),(217,481918148833304614),(218,1035923583082487942),(219,1035927981128999046),(222,14564352151),(227,8634125661978016186537),(230,74962256077494797095149662),(234,13872496542762679066649),(239,963870386017198219),(240,128654538801323),(241,128654404575370),(275,131953543487662),(278,1414199006162493482),(283,1117024663345430617),(287,869294795654430866),(288,133053122248883),(289,133052988022930),(290,133053122240658),(292,1085468127255666827),(317,7505377983709173572500941930512407),(320,7896026205551489368087),(325,11437526291494759424041),(327,1441222253865246745),(333,1360215745762213935),(334,157240766759003),(336,2434136759790973803798492227059736),(337,7383693401798483610300882081964076),(351,133605092679827),(355,58639654547858948816560266),(357,3539072),(371,70373106745400),(374,1053911039865626720),(376,68915892953972218776461451),(381,80273610948675),(391,62568368241635472765436038),(392,1058472370632253645),(397,9150670556728431075526),(398,626472622171585122908172255426),(405,1468229558850871302),(406,1765467134794194950),(409,113812943519879),(415,8523413693231168536710),(416,73148498557346151113310342),(417,8486466158039662133442),(422,247615514018881117781284241414),(423,972881435508867225),(425,3468240117676453912601),(428,32040223946947669793529866),(429,12175328519691929477130),(433,128656552321162),(440,1630361895557636173),(443,74962330121229603585056975),(444,72846340947973834312057026),(445,869294244556415123),(446,1135039612953886861),(450,71335294362919492103053487),(462,4722659249833927589926),(469,1040449725315375251),(472,12470404365078758055954),(473,34458075595187426402336786),(478,133055269994707),(479,117661972979858),(480,133055135768722),(481,133055269986450),(486,129206509232267),(490,121510397894802),(496,810746350761476216),(498,100067437764751),(500,136354006221005),(501,38689205319407381858934815),(509,873798944165191818),(527,118207567044691),(529,297135835857889432578000699416),(531,69521167655635011272597638),(533,8412692696941886718105),(535,9187505488733100589209),(536,136905372664009),(537,7600635070802919940118),(539,73148498539319109830754438),(556,15053106169082507141186),(559,117660630130774),(561,132504104591520),(564,9335079443521531822237),(568,16913244316),(569,118211594494102),(570,316947410253454002462005059606),(571,871585959134056323020663562327),(572,1035927976296177703),(573,235301998436383),(574,12618090910408166268998),(575,7017998479299053705295266750611462),(577,284758853980834210783664201807),(578,396364600662286361),(584,194620672491619),(585,194621209362531),(587,13651113095329869389879),(588,16242229475),(589,1135037413930541228),(612,13208413748962376736809),(613,864776896872423488),(614,931039717589282765553613455448),(615,9187564032778806100141),(616,891425031574052344718489354278),(618,1135039612953878729),(619,132506654875817),(620,1121523315976626377),(624,76473745596113478644940969),(625,1080992019110232232),(626,1117020816129196200),(627,9150666051479267508390),(629,932353985255563403),(631,517286689427102108695301729244003095109658),(640,1414199005826768925),(649,614073574298872568446064722017),(650,1080970025119318176),(651,63140926257732844179407102635525439554),(652,2515288693821595256373964144181282),(653,13429788193594314162220),(659,70374046031894),(660,1135039063399415980),(661,1080994218401956012),(662,1080992019110232231),(663,9298244509316563935374),(668,1085495066498539680),(681,1288079527045947423),(682,16443400371),(683,8929260063505849368744),(684,1360215740929925150),(689,123616354697178089397747746),(690,7932924206644854997131),(693,9298244509316362404012),(694,846820504349002472911067013142),(695,1080962878159519856),(696,307042983687456028022492430370),(697,13724936103172250435636),(704,1117027414004367540),(705,1135041812513849524),(706,1135043461982617780),(708,174243681585005869207664093169994271572002),(711,139104396050625),(732,7637776301465502171283),(733,128657290551497),(742,139104933011688),(745,1121528813870399654),(746,28455207006),(751,74962034676025816869363743),(757,14351864145614343323654),(758,35063092006408789804113967),(759,14499438098204019736582),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,27490945155098),(765,355825057190371354),(766,136903694622889),(767,75264524642109965081100456),(768,3547451),(769,1058442130840871051),(770,3186967),(771,166038537945135),(772,3514649),(773,3186971),(774,118211593576471),(775,1418684464183353370),(777,3383583),(781,576512431430516758),(783,14499591230488700059682),(784,14794739135668052885538),(785,1360143716006092842),(786,1769969634775760962),(787,28992077918),(788,788217906391629963),(789,106115020071065),(790,824246153520562329),(793,20335034462),(795,3547439),(796,6937183316948720518830955654995990),(797,16711065689),(798,1914089222441615402),(800,1035947225669820618),(803,3547447),(804,136905507012789),(805,3350841),(806,3383611),(811,13892935819),(812,80273610948709),(815,37783396492985339442855992),(818,3547457),(819,5050773116053882807396175175868458),(820,111829881547431942942285874),(821,3187015),(822,1787984033285242946),(823,3252597),(824,1824012830304206914),(825,1837523629186318402),(827,113810125013131),(828,869290946961080477),(829,12618009843415447429145),(831,1508763056686776390),(832,576504187979350047),(833,3514703),(834,3187027),(835,3318099),(837,3383639),(839,76171514204273412018692263),(840,2974039),(841,12655551931824233791558),(843,563008783803490351),(844,2842945),(845,2842911),(848,3514715),(851,3318109),(852,711649014735487006),(854,932333094467510411),(855,4243161012903637934105),(856,3514721),(857,3285353),(858,932332544510312583),(859,1035908187906162790),(860,1089951383434608754),(864,4722789871818260496410),(868,117657945710681),(870,1080944184179867760),(873,2974017),(874,486447588594540586),(883,702641815480746012),(886,3481969),(887,4722789852024635015190),(888,8523269560997575385226),(889,3383667),(890,35063091961341453690814502),(891,1414189110893363247),(895,1116972981198831736),(899,175930249584696),(901,118761685901447),(902,3449191),(904,15705358563),(907,1135024762164027481),(908,1288077325875011610),(909,1080992560945946655),(910,70375052943420),(911,118211392684167),(912,16912449649),(913,28186771550),(914,414381198463459350),(915,38689869442725882091987023),(916,7896138818633998917771),(921,5132066196709925222530980943110318),(925,16712106089),(927,14362869846),(939,68725987041368),(944,122408203798455938494070850),(959,819750800968704143),(976,61479310120983581664529046252072566850),(977,100617462005907),(979,819735405792378934),(981,864771402066083904),(982,623996742093032377857938645192),(983,1414199008578387997),(985,968380033428299918),(988,80273610948698),(991,11622025295916583190588),(992,64080595611984007657504902),(994,1026919683100868776),(996,70374851338262),(998,1441222253865271325),(1000,133606837706953),(1002,4722789871818260430877),(1004,1135006073687965820),(1008,1121528813870399686),(1010,9335174029561080225960),(1011,1396179110161997862),(1013,1121531013564825817),(1015,1135041812513890484),(1016,1135044011537268916),(1058,4722848418613416312911),(1061,614073271440088721703345553438),(1076,927840490828922958),(1086,1747451636638908482),(1110,1035891143395270746),(1115,139104395731117),(1137,13429788191944845393964),(1138,196819561537603),(1139,196819561537571),(1140,1135039612953886923),(1141,2629919),(1142,2029367053930761338902),(1143,2941231),(1144,1974501),(1146,1117019159009239136),(1147,1117019161626460249),(1148,11437373169657520209951),(1150,3449209),(1151,4722911482203211309112),(1152,114852675792886373922201660),(1154,126450682552347),(1157,27717009502),(1158,3088695),(1159,4722911482202540408888),(1162,131956831207521),(1163,131951999328286),(1164,3481959),(1165,38689869460746878073749542),(1166,133053189316777),(1167,4612231017210527285304),(1168,968389932254576791),(1169,58827899027503),(1170,127008023109834),(1171,1135043453593067608),(1172,113813078196363),(1173,131957099675745),(1174,68916594069877852527411339),(1175,13892804747),(1176,3547423),(1178,16644964472),(1179,16106922074),(1180,1080949679992873053),(1183,28723642462),(1184,3468199578132176691222),(1185,1080949679992610877),(1186,13892698183),(1187,166033168457775),(1188,12282380311),(1189,108205613165563492789141574),(1190,131954281029696),(1191,932341891634348191),(1192,1035947225669755014),(1193,8929260060207113158824),(1194,720663362090942603),(1195,13651113095330943262770),(1196,20267753519),(1197,968374535870169230),(1198,166029410279462),(1199,8412584596254762442891),(1200,113813212414091),(1201,824246703410585742),(1202,106114617548957),(1203,126454307012635),(1204,1288082823433150489),(1205,8486470663288824971407),(1206,725165861937872960),(1207,139104396075240),(1208,1044962122311065775),(1209,559606930624056423382736355374),(1210,2596457950851484390714305753579580),(1212,8006855301971831169081),(1214,932341340871843994),(1216,8590467128),(1217,6715330993792620085294),(1218,3579091739248066830396),(1219,3481935),(1220,132504104542368),(1221,105563720523806),(1222,3449143),(1223,3121473),(1224,75264524642054434038972481),(1226,3383643),(1227,118209782218911),(1228,2842939),(1229,3416379),(1230,2580767),(1231,16913006721),(1232,12885958746),(1233,38690238436155800907563037),(1234,1134987379708313724),(1235,80273610948704),(1237,72539681625894415052931112),(1238,1080981568514433113),(1239,136905372827849),(1240,3481903),(1241,28521652262),(1242,1695939),(1243,5866722219609308266574),(1244,4243215040703856238634),(1245,716150962276384814),(1246,72544146377539579370864806),(1247,113262583488576),(1248,3383607),(1249,1876088),(1250,38690238431636256012558358),(1251,8486470663288824971398),(1252,1544765462205054998),(1253,3449175),(1254,188572083085343),(1255,532377693099126095157727977610),(1256,316949224343168704206558650393),(1257,2547999),(1258,28186107942),(1260,1360223442612191279),(1261,16107815024),(1262,23018725414),(1265,1139544861981777981),(1266,1040432131183337622),(1267,1117010367546597430),(1268,3416445),(1269,3514655),(1270,136905573982361),(1272,73148498413213370851410063),(1276,932341891634380959),(1277,972895727280881811),(1278,720663361889706131),(1279,139104933011672),(1282,7084265876919165763648),(1283,7158160941804285935750),(1284,788217356300238987),(1285,14430003350),(1286,932341340804694166),(1287,132504104698031),(1288,4243021383170227748886),(1289,2213857014314992615446),(1290,3416411),(1291,2842967),(1292,2066283061724846440470),(1293,127008023109774),(1294,9298028305192797995054),(1295,1139547611231748312),(1296,136352327802993),(1297,10551960978765486727193),(1298,1053955570086527073),(1299,16913465473),(1300,136350046101534),(1301,16644964481),(1302,139104395829424),(1303,16644571265),(1304,136351656714294),(1306,1085473624679514269),(1307,1139543209829310624),(1308,1630427866859126826),(1309,932353986195079302),(1310,1035945575462789254),(1311,103916131229862),(1312,1044962120432017583),(1313,1040432130981970062),(1314,10551947485560401289245),(1315,1089997560506671187),(1316,138548934615101),(1317,1089956879381569597),(1318,1058451471387484224),(1319,15503745190),(1320,2434136757675242939008448914014232),(1321,7932924192900087103622),(1322,8633787858466026315806),(1323,932341339932188702),(1324,1053905541636317280),(1326,85768349671451),(1327,136354877939814),(1328,423364206046470166),(1329,9334975834338937225364),(1330,972895731307430035),(1331,16443138194),(1332,869295345141883022),(1334,70375052664854),(1335,2040037),(1337,1630361895557480459),(1338,16912711773),(1339,127007485845639),(1340,16174678121),(1342,3449203),(1343,3039547),(1344,968361341596418201),(1345,4612208486566060326968),(1346,1035927975893524519),(1347,127008760782983),(1348,4722911475605470642232),(1349,1819518574713471015),(1350,1135037413930401964),(1351,113809588076679),(1352,4243233078741932892207),(1353,16107815008),(1354,12953428128),(1355,2028404384168011861222355525255174),(1356,9298275992726473170974),(1357,3416435),(1358,166033436827686),(1359,16174129257),(1360,3039591),(1361,233653401935910),(1362,68723839197226),(1363,12617969311018801094687),(1364,100616455241779),(1365,1053939081573400742),(1366,1121528813870129327),(1367,113810661818503),(1368,13651153631026661179442),(1370,1053938531213361290),(1371,93698170950993854387904562),(1372,131951194357894),(1373,21475860545),(1374,1116976274834137143),(1375,1080949679992332315),(1376,8855401009271242760281),(1377,1135039610201907356),(1378,1117021362126258219),(1379,87421510336535),(1380,113813010899103),(1382,977399330532155534),(1383,932333094467453063),(1384,9150310227517561577527),(1385,16106913871),(1386,1441222257623441463),(1388,131951596675096),(1389,7084261359569871495198),(1390,1666395090623021111),(1391,16107814990),(1392,118211393175753),(1393,1117027414004408500),(1394,7121240445803802927134),(1395,3481963),(1396,103915594293390),(1397,96218677321870),(1398,73148498521304711321272466),(1399,1414193508939915290),(1400,3416427),(1402,35063092006408789468790858),(1403,1670894292203814954),(1404,4722848419710847303727),(1405,1053959970750283865),(1406,133057014022241),(1408,131955221053470),(1409,127008760471591),(1411,27917672490),(1412,1121529362552316105),(1413,1396207697464320022),(1414,14020088508102268911676),(1415,1116998270905163831),(1416,131954280882240),(1417,131955221332032),(1418,16107700288),(1420,864776898751234109),(1421,1026942225639629000),(1424,19260629034),(1425,9150670557827942875336),(1426,711652309847171095),(1427,8412692695292619317442),(1428,950347492976935059),(1429,8634112159971199967296),(1430,136904768684149),(1431,136903694131305),(1432,1878064824006098994),(1433,113812541137055),(1434,100615717044371),(1435,100616052662419),(1436,927828392241012766),(1437,58827899002906),(1438,3800277004654618165270),(1439,13651712129607257440306),(1440,16616688737389691836617105506075492358),(1441,76473561164692741804105885),(1442,119310837670039),(1443,76473708761179824573751496),(1444,32342381650910976496230442),(1445,576514084926357592),(1446,36272091640008665385680948),(1447,284757342233196325944452268058),(1448,563003285842837578),(1449,916185041101089603360561643547),(1450,1085497268139204777),(1451,13356005721448725102666),(1452,136905372786864),(1453,157236269932566),(1454,106115489833113),(1455,9298244509318241878237),(1456,27506309415048039130251290),(1457,7895909108658951888924),(1458,1288081172555079702),(1459,1040449725517127830),(1460,12765709902292852490266),(1461,76171514204273412018725044),(1462,316941969976585272188461531210),(1464,287236849347507371761057022026),(1465,12618090910408166268950),(1468,14020088509750865256508),(1469,1035925232752582790),(1470,139101174235293),(1472,27918336094),(1475,711622073679855645),(1476,4722929496601989464156),(1477,3514711),(1478,576517383460937775),(1479,576512432705716250),(1480,563001634830303274),(1481,118761685926023),(1482,13893189767),(1484,132504104698025),(1485,1950088878576943126),(1486,69521204589670402503540930),(1488,1035928531555958952),(1490,128656753656006),(1491,307044495029306091031446962228),(1493,14161469587),(1494,136904701575337),(1495,1121523315976364201),(1497,70126220951341723301773506),(1499,1121530463808970968),(1500,11585037213480861949983),(1501,1135044011537260713),(1502,14020088512500852293692),(1503,871584748658466996424765325404),(1504,1558298803491717149),(1506,136905573965977),(1507,16175169641),(1508,576512433376870426),(1509,1040450275608510671),(1510,414364154422599706),(1511,136905372827879),(1512,87971601760395),(1513,4464634531777360658457),(1515,157236673077279),(1516,1135039612953886924),(1517,896304297448423559),(1518,157235464626202),(1520,262474119589653374185372729350),(1522,10469236763),(1523,10470252679),(1524,133602944999571),(1525,76171514199766513923948765),(1526,12282150963),(1527,1878060425422848074),(1528,113261912268854),(1529,19193880607),(1531,75264524651099022461124785),(1532,128657156333766),(1533,13892640843),(1534,2170475350252355925755882562535503),(1535,8486466158039729242251),(1536,70730646913613846516687048),(1537,70730646913613846516662466),(1538,7708172398800220013494627191185437),(1539,136903694917813),(1541,940873120095320660024565923891),(1542,8855486620551492485288),(1543,846849518089057878094811643982),(1544,7158129430352400441490),(1545,12281339927),(1546,33853944816845430664478764),(1547,1765472633627656232),(1548,118211594018951),(1549,129206508961931),(1551,87971600752663),(1552,118761685434451),(1553,1085496718383251629),(1554,103367400792108542938767439),(1555,3039579),(1556,544757697290793403921059741836),(1558,100617059221639),(1559,972895731106177177),(1560,1666456664415027250),(1561,1121529364297031849),(1562,12765628834750780792858),(1563,28413151371721600210911258),(1564,1089989871509602502),(1565,1085494518957547718),(1566,53332622712861),(1567,132506923311277),(1568,70126220951343373106135234),(1569,132506990485703),(1570,819754099772031030),(1571,307039356319764441765379588124),(1572,222108463186019),(1573,1049465171175858323),(1574,13825916982),(1575,127008761258150),(1576,157236001693727),(1577,9335174030106943537182),(1578,1139543211440201929),(1579,13208386729564038815782),(1580,16617195862012337906097594810427957266),(1581,29922832695026112912244742),(1583,118761684885527),(1584,13761721467540317995042),(1585,972895730300870791),(1586,16107618358),(1587,8560329705972183711912),(1588,127005875232903),(1590,139104932790485),(1592,1135012665723912256),(1593,9187505488733838868674),(1595,132506923630797),(1596,1139542660073562286),(1597,139104932921525),(1598,4722888963654916227154),(1599,1612416766616059942),(1600,136905372663977),(1601,864788446912536744),(1602,623997044361407791259610415304),(1603,12765570287955625000989),(1604,127005875372207),(1605,563003285842886721),(1606,87971601760283),(1607,136905506881717),(1608,75264192600716640590938286),(1609,1396146123604934675),(1610,129206509478086),(1611,1080992019110232241),(1612,133055471313042),(1613,1040450275608486035),(1614,69519950035413760782459014),(1615,1044962122311327951),(1617,129206509420683),(1618,131953609941046),(1619,9039931532844889342146),(1620,1067478468093370536),(1621,9187564044322335940742),(1623,921139219441970303187357958226),(1624,1085497817962127548),(1625,9187564043225576104141),(1626,977398781045178520),(1627,6715331001493094449206),(1628,139104932790453),(1629,1094493471136465043),(1630,136905372786904),(1631,1116992773347090489),(1632,576512433376804890),(1633,74960116147105199498666038),(1634,596757829582322774115442065575),(1635,563016480385097753),(1636,14020102025498287898653),(1638,4722848403767928750127),(1639,15089733908563597942790),(1642,96768767647783),(1643,4722803382067185467421),(1644,1085463729074946190),(1645,119311374639250),(1646,8486322025257252274310),(1647,235851083079711),(1648,1044962122311000233),(1649,132506923172011),(1650,132506923409584),(1651,113812742463647),(1652,2089335797133173826439968242941962),(1653,1657391190910009447),(1654,7121294492848293650486),(1655,8117414157133615882380),(1656,1049465169229701254),(1657,1040428282691272873),(1658,29058523178),(1660,1135035757279698987),(1661,132506990420143),(1663,16107421726),(1664,20268245039),(1665,1666395641519816759),(1666,7969961822627082592394),(1667,1396179110161997846),(1668,139104395583661),(1669,238047421874214),(1670,788217355561738336),(1671,127005875363990),(1673,8929192519404828639367),(1674,7932816107058786025568),(1675,7158124910807975280774),(1676,873796744135131270),(1677,968387731083485319),(1678,968361341193633882),(1679,70730646769481062965952646),(1680,932332544107593867),(1681,114852675792886373519163437),(1682,968387731553378443),(1683,1053938531213467790),(1684,968361891486474387),(1685,128649303285803),(1686,16308322400),(1688,1040455773166624934),(1689,12953321533),(1690,69823804979453883109982342),(1691,73148498413213370851410054),(1694,8412526042313250930856),(1695,788217906391621767),(1696,810742502202261534),(1697,1878064273109434418),(1698,864790096045736000),(1700,824256600088977543),(1702,113262583357504),(1703,13825998912),(1704,105561438634048),(1706,7969948318975294357650),(1707,16108003425),(1709,133054732320865),(1710,131951865110556),(1711,138548934877277),(1712,824254950485901447),(1713,195),(1714,716158112726368391),(1715,131955220553818),(1716,9150287705671201398812),(1717,1116976276981891161),(1718,1360225641635479599),(1719,16242032754),(1720,15704342607),(1721,7932924197847889428614),(1722,1966286),(1723,544751652661609759083395711116),(1724,62266099893248066636038278),(1725,510089935692546074918104678534),(1726,13825220698),(1728,136353267253345),(1729,136355548954721),(1730,8486321992267675230262),(1731,113259899002904),(1732,80273610948721),(1733,752189109372567687),(1734,139104395731049),(1735,128656685744225),(1736,1135043453593067613),(1737,1062978720112394410),(1738,1121530463741853863),(1739,8892199937224146747512),(1741,824256600223375531),(1742,1049448126799470726),(1743,12064621012759039246370),(1744,1121528814205984944),(1745,599232500218713724553526886600),(1746,113260301656094),(1747,136905372336297),(1748,132506721837225),(1749,1630362445917470767),(1750,1134993974026280990),(1751,1121523315976298665),(1752,824258248752488595),(1753,436900845263970329),(1754,132503836164269),(1756,128106460790951),(1757,136353804386393),(1758,139101174407344),(1759,5829855740962542395422),(1760,106114617516192),(1761,7896134288640320413774),(1762,134702456807590),(1763,70428415467721786926940354),(1764,1134992876326576155),(1765,1089954680358510679),(1766,139101174358189),(1767,72846193198358316763701416),(1768,96768768655499),(1769,133053189357734),(1771,38689869402193485445652502),(1773,8892199937224012447774),(1774,128104850071694),(1775,8597218683924583137414),(1776,1053956125949542538),(1777,1053956125748215946),(1778,127557711364185),(1779,52896666536813259746492494),(1780,76472970675214403706912936),(1781,113260167438364),(1782,1067481766359851174),(1783,15906463915),(1785,623996742093032377854448730280),(1786,108202698242195238399959087),(1787,100617461948563),(1788,1085496714625130601),(1789,76171477310739076117938236),(1791,16175112368),(1794,12282093703),(1795,824246703410618515),(1796,9187577558970112794791),(1797,579425459516324627911827079302),(1798,4746653364357731243776642494054534),(1799,113810930253963),(1800,9187577558970112794774),(1801,7158129430351393734795),(1802,8412539550912639918227),(1803,824246703410593945),(1804,139101174227101),(1805,1089999768255258822),(1806,139100503310502),(1808,106115020087453),(1809,136905574195431),(1810,599232500181676100323820912786),(1811,113812943659143),(1812,824258248752414867),(1813,932345739924988042),(1814,58639654547857848767987850),(1815,136904768463029),(1816,7121294487350735511648),(1817,1121523862846480534),(1818,4624869764775942602002249773301894),(1819,8412584591307564245134),(1820,1116991675178483832),(1821,100615985520787),(1823,12618662935181344309270),(1825,75264524470952838343073969),(1826,13355924648408021327914),(1827,9298023757610624966720),(1828,139104395591853),(1829,1058442681200779430),(1831,1117020814585421966),(1832,9150634513084380995743),(1833,13825720350),(1834,118209782366361),(1835,139104396075184),(1836,13651113095330339184727),(1837,1089999215210692777),(1838,124806650757288),(1839,74962256293718160435437736),(1840,1026919682631073959),(1841,8412526040113757872262),(1843,1360219044565614639),(1844,106115489980585),(1845,109413689245831),(1846,65591568229887283272237190),(1847,50348222415012663683897077253582045209),(1848,963870386016215063),(1849,1085495065290563751),(1850,118209782366355),(1851,127005875388591),(1852,4612231017210527318076),(1856,1040449723704926367),(1857,1053941280395296874),(1858,1026919682631098536),(1859,8486430115490425069607),(1860,289708195511483172388931690502),(1861,1121530463809020081),(1862,16242311282),(1863,576512432504389670),(1864,1053942371987087403),(1865,28522143791),(1866,8590319654),(1867,157240632524831),(1870,1089954680828477532),(1872,98967590600800),(1873,8633868956249298886791),(1874,86871888322587),(1875,134703060787329),(1877,1035926881885814886),(1878,73148646198839537436131375),(1879,139101174407328),(1880,1089970077414260850),(1881,1630433370859986986),(1882,4722830405312002252842),(1883,58829979377695),(1885,16711983320),(1886,1360215745762869295),(1887,11807051242935956619320),(1888,136355549028417),(1890,100063209406518),(1891,66526762246199),(1892,10552402388157576249399),(1893,29058883615),(1895,100617394897011),(1897,123617129618052973334986786),(1898,7708226811946787259666526789664825),(1899,720663362091032723),(1901,1135039061318140001),(1903,1914089222441812010),(1904,932341891634380939),(1905,8523413693231168536719),(1906,14351864145615215878150),(1908,4612194984015730294826),(1909,3911160149773885464603),(1910,238052656554040),(1911,1024065),(1912,932341340804661275),(1913,3383424),(1914,927840490828922977),(1915,8389140536),(1922,1085473625216540847),(1923,8892366571509669748870),(1924,1049465169229701263),(1926,921139219441970303187357696050),(1927,138554572243041),(1928,226507516026905),(1930,136905372541104),(1931,972875936071598227),(1932,238049569267738),(1933,117269494126181939113377821),(1934,75264229273503114548084790),(1935,1540282755446235158),(1936,106114684543129),(1937,2028481147634597923328545819787298),(1938,2028404384168011861222356397809670),(1939,1441222253865263145),(1940,76473450488747293545136322),(1942,4125806661722910743014263376384913609589063714),(1943,1121528813870096557),(1944,7084261363420645294102),(1945,932341341542989959),(1947,1135020366264803421),(1949,136905372475561),(1952,131950053400672),(1955,10588949062300115591190),(1956,70126220951324129169359015),(1958,12618469225971206258775),(1959,136905372827817),(1962,13466420430076284846086),(1963,16643981391),(1965,123314123386405015691821122),(1966,113260167282715),(1967,133056410607785),(1968,1693423836756484184),(1970,963870381855465495),(1971,15571148995),(1972,4722803383716654194714),(1973,873798942822842502),(1975,43435205845018),(1976,62128715735100),(1977,423364206314905626),(1978,4722884448507866308634),(1979,8634004053787322966044),(1980,1135020364117450849),(1981,9150512902143969075257),(1983,9298275989428407902297),(1984,13651108582384393183287),(1987,1135035756072149085),(1988,139104395698349),(1989,1396207703839670327),(1990,1121529914053157045),(1991,14942272563556993163270),(1992,1139547611097522381),(1998,106115489849497),(1999,108203104088588605979025455),(2001,7505387856700126030734667175772187),(2002,1396207701423751223),(2003,8633945489401927565418),(2007,8892353066758370107560),(2008,9335169500120178032760),(2009,94909975115782900746747951),(2010,138552290582625),(2011,138554572284001),(2012,1080992560945946667),(2013,157247075500156),(2016,128653464436783),(2018,132504104698029),(2021,871585959134056320821640306782),(2022,9298122867041077305433),(2025,8486186877131357364311),(2027,133053592035494),(2029,869298643206905946),(2031,1134993974026240030),(2032,7637825839961623117958),(2033,100617461899411),(2037,138546786852891),(2038,16174817453),(2046,1040450275608486038),(2047,8929251053007858401448),(2050,8486371572000851640494),(2052,134706416214162),(2054,711637467111555102),(2058,1103513863054598318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dca042c48f1c89 0x55405080c71b76 0x38944438d8100aa 0x226446e87231396) (w 0x2382044c0470dfe 0x2242a0817b0b52 0x22f442c81cd0a62 0x11c41887f71132)) (q (w 0x1d5c470408980da 0x36ec6eb88dd0b52 0x282444380a1018e 0x226437f80890aca) (w 0x16ac5624089808e 0x2aec10188e1011f 0x189c32d86370fee 0x11c03688311216))) (q (q (w 0x22602380890a26 0x2d661a8f190d45 0x1e7423d89eb17ad 0x226403688310112) (w 0x2fb41564089808e 0x2ad20dcc65502f7 0x344a139c1a900ba 0x2401342938012)) (q (w 0xc2e02f830e804f 0x100a186c09b0269 0x78a187c309060a 0x23a2189c38b0a0a) (w 0x306a194c7ad094e 0x5d4698434580aa 0xe2619b8c9b1a0a 0x255a1d1ca7f15dd)))) (q (q (q (w 0x2c9414043cf8466 0x1c3c3238d068503 0x11be38580de88b7 0xce41ff8d1f1419) (w 0x32ea23dc05f19ce 0x1c1b1448181a6 0x12960628ace890f 0x318a262cf5d055d)) (q (w 0x134c62044db8672 0x12f40e08da68a07 0x2f82282c5ff09a6 0x2c3c3fd450d8606) (w 0x16466e4889a8a27 0x224a2dec0e91095 0x3a4536461197e6 0x189e4d88ebc8c3b))) (q (q (w 0x110a327c1131041 0x1a6c32ec0e90226 0x3a449f467596b6 0x1b6676d88aa8d87) (w 0x3a408582c5186d 0x11b2375c1d306a2 0x2eda387c315062e 0x3a475a47138af2)) (q (w 0x1d1e1ca88aa8e63 0x16823acc2870e0d 0x16fe2df87658abe 0x22922fec5fd05f1) (w 0x3a45a542ed85da 0xa7614e888a8edb 0x1df65108ec11059 0x3a428986ef0ff5))))) (q (q (q (q (w 0x222c6b58b4a8f27 0x3adc41547ad81d2 0x3a461e47b18f06 0x17942f4882c8f6b) (w 0x1f8e4ce82b08f7b 0x1fa643285e110e5 0x1fb675085e11c71 0x74c56285e11145)) (q (w 0x222a3f9c0e90036 0x28e23fbc8990bc2 0x250c41647f983a6 0x211e75b878e9007) (w 0x226444585e10f59 0x122e074848a8f5b 0x18ca38ec0e90e39 0x176c43a463381d2))) (q (q (w 0xbb4455484b90ca 0x22260748ec6910f 0x223e40b8757100d 0x22be463819b1021) (w 0x22ce7db8f411155 0x33ea360c0e90d81 0x6f413b48c38a3a 0x4f6074813c91e7)) (q (w 0xfc20a0c0e90281 0x3a409f43f181d2 0x11160748444827f 0x1102221c0e90885) (w 0x3a41fb444181d2 0xfe607483f887ef 0x111a1fac0e907e9 0x3a41f9444781d2)))) (q (q (q (w 0xe0e074838287e7 0x261247dc0e914c1 0x3a448f490381d2 0x24260748b64920f) (w 0x268a377c0e90ddd 0x3a4487490b81d2 0x1c8e0748722921f 0x1752488c0e91701)) (q (w 0x3a45b845d581d2 0x247e07489d09227 0x186a499c0e9171d 0x3a4602461b81d2) (w 0x6e074801a9277 0x2ada49ec0e9181d 0x3a45c8493f81d2 0x1f5607487d49287))) (q (q (w 0x246a4bbc0e9190d 0x3a463e491b81d2 0x25fe0748db292f7 0x3a5a4c2c0e91711) (w 0x3a473c499381d2 0x268e0748bc8933b 0x3ba24d4c0e91445 0x3a427749d181d2)) (q (w 0x275e0748af889df 0xfaa4efc0e91d1d 0x3a45c643eb81d2 0x27be0748f3093c3) (w 0x33024f9c0e91ed1 0x3a478f49f581d2 0x28060748bbe93ef 0x3dc21a9c0e906a5)))))) (q (q (q (q (q (w 0x3a47ba4a0381d2 0x288e0748f729443 0x37ea034c0e900d1 0x3a44a04a3381d2) (w 0x15b6074856c9283 0x2a2252dc0e91f95 0x3a40364a6181d2 0x25d6074897480db)) (q (w 0x18e2023c0e9008d 0x3a40e6463981d2 0x10ce0748432839b 0x222535c0e916d9) (w 0x8c6b0408981d2 0xc8c1a8838281d3 0x235c0d088de94db 0x1b1a538c5e50bb6))) (q (q (w 0xa043c04a7b9736 0x27241fa42819ce2 0x29fe11d83e09393 0x140a479c8f30ab9) (w 0x39aa281c7e1060a 0x38141c687e1805a 0x2ace11084ce9513 0x19fe191867f0705)) (q (w 0x36aa55bc025036d 0x266c57882ab0b66 0x123c0e989590c5e 0x2e8412b89528b67) (w 0x25da565ccbd0b42 0x947834ad79332 0x842012c20f0422 0x2012579c20f1e12)))) (q (q (q (w 0x21de44888771bea 0x9a57cc5410b5d 0x107433940278046 0x2b2e6408aca95ff) (w 0x4fa582cdc50b41 0x8e473a48eb91d6 0x299606a8a64962f 0x329a58ec39f114d)) (q (w 0x2c7e2d285a109ba 0x502592c103027d 0x37147114b219642 0x740dd8b409697) (w 0x814101806b0062 0x24c431b8141027e 0x15ec5db401d849a 0x2f3c0fb8b5880d7))) (q (q (w 0x109e004842683ef 0xba2290c5211b41 0x7633282eb003a 0x9e2303c6370c0d) (w 0x10242d283470a5a 0x46c35c4b41885a 0x2fc35c4b65829e 0xc841fb40c5818a)) (q (w 0x2dbe2d2806c96db 0x24425b8c05319b1 0x3c7094b7593d2 0x2dfe0e9893296ef) (w 0x23725c0c15b029d 0x5ca538c5e114e2 0x2e0e799817380ae 0x111a074c0e901c1))))) (q (q (q (q (w 0x20c25c2c54b184e 0x15844194b89808e 0x2e3e0d584c0971b 0x1b025c8c34b088d) (w 0xa242b84b978752 0x9941fa4b9b84fe 0x2e7e1d4844684cb 0x28405b82770ff5)) (q (w 0x27364e683f89747 0x1e721d1c3a3092d 0x1a6c2234ba998a6 0x1a8c498813e8d37) (w 0x2ed67aa851a9763 0x38d25dfc2050035 0x33625e1c0110016 0x6a5e4cbc303b6))) (q (q (w 0x17144cf4bd59a4a 0x3ec03c809c97bf 0x2760b28c2f0192 0x34c53180790809) (w 0x8925f0c11b002a 0x5240a28a631786 0x2f8404d83c1080a 0xc3c4cf809d02ae)) (q (w 0x35142f48ea08137 0x5fc04589fa813b 0x58c026837f06be 0xc3c5ef809b02c2) (w 0x22e753809d0e16 0x11ac0998cef1fc1 0x4ce42388a28137 0x17a46a88eb70f05)))) (q (q (q (w 0x6c2d889a10266 0x12a0b0c99f0432 0x28141bfc92f06be 0x17b2423c38102fe) (w 0x2cdc3fd8a911736 0x20ac4178737108e 0x14c42d887a91052 0x267c2d581e506ca)) (q (w 0x201c1428eac908f 0x26dc1bf49fb966e 0x17a43a189fb02fe 0x26c0398161108e) (w 0x22c7c481f50b56 0x27410c81ed0036 0x157c753870b063e 0x168426e84df0a6a))) (q (q (w 0x3aec4ff85a5197a 0x1ce1878381133e 0x22e09985e90f61 0x3ca2039c073145d) (w 0x1cc29e853b09ba 0xc3c4cf8a2f1d76 0x22942f3882280e7 0x1ce039809b8f7a)) (q (w 0x1fea0b0c5ab133d 0x20a4415882f1522 0x28ba0bfcead0bd2 0x1ce4cf807318da) (w 0xe341c38043134d 0xdfe1ff80dd01aa 0x17441e08c4b1fad 0x14dc1c3840b1636))))))) (q (q (q (q (q (q (w 0x3e2458b809c8f63 0x1ef604d899f0ba2 0x9da4fdc46b1325 0x24c44fd87bd01e2) (w 0x1ec419084af0d8e 0x10a44cf88a7091e 0x130c6398cb31142 0x227c29b84df0b36)) (q (w 0x16a4212809b06fe 0x274c683437f933e 0x16a44d088a716b6 0xdfc4bc8807014a) (w 0x17a445187430f1e 0x31821bfc42d133e 0x9341d385730512 0x152c2a38d0703ce))) (q (q (w 0x2a6c4c68aef0562 0x8cc30a86171336 0x20bc0898b5b091e 0x1fec2d480a51342) (w 0x1ea4412899f0b62 0x306468c47b18f06 0xe34205896104ea 0x12bc25883210322)) (q (w 0x2d6c078894893a7 0x274c363893113f6 0x86404e8b170782 0x20bc045848f0036) (w 0x130c3c185a91342 0x20a429b87b109be 0x10944cf853b1966 0x1cdc4138c730136)))) (q (q (q (w 0x1cc1bf882b085a 0x1ef4078408b8b0e 0x265c13b816508d6 0x31cc29b859b09be) (w 0x267c2d480db085a 0x62c04e40f18136 0x20ba0c3c18d030e 0xac417088470a86)) (q (w 0x14ec0fa81d31676 0xb864cf809b0a46 0xb8445185e91aa1 0x4044cd8a150886) (w 0xffc75e814f0c5e 0xdcc4d08b95070e 0x16a42e8817f0892 0x8945a18f8902ca))) (q (q (w 0x3c423d801b1906 0x14dc045859b09be 0x31cc2918cb30a76 0x10a4216899f0b62) (w 0x1ce03981870136 0x22e42185e91035 0x267c04585ab00e5 0x195c0f14073945e)) (q (w 0x22842f4882881e3 0xc7c5e7831085c3 0x17a44154311935e 0x137460143739146) (w 0x14ec5ac853d0a46 0x16721bfc9b51cae 0x14d42d2446b9d4e 0x9f42b885ec88f7))))) (q (q (q (q (w 0x1eec45388070506 0x2bdc7c045718bd2 0x15c441787fb091e 0x6c4a9817f03a6) (w 0x15f404e81e50432 0xdcc17085a10abe 0xd8c1b2845f1342 0x137c1a58bff0b56)) (q (w 0x26bc5e785370686 0x26d41bf89ff08f6 0x1cc4cf85b10a62 0x29120bfc09b145e) (w 0x20ba0f2c1050d36 0x26a23dc8a70bd2 0x15c60bf899f18aa 0x388a2f6c22b0561))) (q (q (w 0x2f3c291831f07ba 0x28bc04583430f63 0x1cc0bf857111e2 0xdfa3dec09b133e) (w 0x1cc4cf85230e66 0x26c600873382fe 0x1ef44138b1b00e6 0x13a40ff857102fe)) (q (w 0xc7618e8c00908f 0x13a442389498efa 0xc1c2b88073133e 0x3bc2423c8270f7a) (w 0xc844a88b610056 0x19d24cbc40d19ce 0x265c228898b1746 0xb5c12983a90eba)))) (q (q (q (w 0x3a9c2d485d108f6 0x8741b1809d0a46 0x267c1bf8bff0432 0x2084039881f0696) (w 0x15c40bf87bd1636 0x58441588470036 0x2524411809b104e 0x1cc4cf882702c2)) (q (w 0x211e3de83070ae2 0x1df445f81610639 0xc1c2b88073133e 0xc7642385e30f7a) (w 0x201c7f18d491ed5 0x265c3b4898b03ca 0xea42e882d704a6 0x87423d859b013a))) (q (q (w 0x10d42d485370432 0xd8c18c83750e66 0x2c6c0b08bff06fe 0x26c0c3845f1342) (w 0x267c42385e9063a 0xd2c2b8817f00e6 0x1ec2039c7bd060e 0x267c517809b030e)) (q (w 0x1ef4183857102fe 0x42c5b0407380e6 0x121c320417f8752 0x26d45d28c7312a2) (w 0x20742f4886483cb 0x1424349431d80e6 0x123c1918483184a 0xf24180866c8907)))))) (q (q (q (q (q (w 0x3c341548c35088e 0x864337809d048e 0x74c28d801b0dc2 0x2bc454d8e45039e) (w 0x12bc36286bf0d42 0x28bc2c3899f0b62 0xc741a8809b0a62 0x111a154c4a1091e)) (q (w 0x1b8c2f58f8f075e 0x75c0e7851b0dbe 0x1a845788e4502d2 0x121e1a886c50d7e) (w 0x146e1d782351709 0x15c60eb81cf1769 0x190615789e31869 0x1b7436d86010d42))) (q (q (w 0x16c428d85711c8a 0xf442a2466f86a2 0xe9c36b8b4914fa 0x17ac2b8887d1c8a) (w 0x239c3378117022a 0xaa417e8325090e 0x14c44cf85b10942 0x121e247831d0136)) (q (w 0x10ec65783d115e9 0xf4627986d714fa 0x19be44e85e91049 0x190608b81d70c81) (w 0x110228dc1150a35 0x19cc1d3844707a2 0x190428d85f50e0a 0x239c25884af0042)))) (q (q (q (w 0x180438686a111ca 0x13cc36e86d70db6 0x130c2cd84df090e 0xd94291853b0a6e) (w 0x123c241845f18e6 0x26c206899f0b62 0x28bc2c3808b030e 0xf4618e83510cde)) (q (w 0xf44241c5a908f5 0x1d721e8c99f1342 0xf441b944878bd2 0xf464cf85ab05c2) (w 0x31042fac5a90261 0x2f3c4b7852318e6 0x1cc4cf83d109a6 0x22c0c3809b145e))) (q (q (w 0x19062d4899e87a3 0x19be0cd82330de9 0x36bc63d82190139 0x28bc4cf84d31b42) (w 0x134c7b346938136 0x1cdc05587fa8d8b 0x144e65f85128dbf 0x2722171c28505c5)) (q (w 0x8cc13746e18466 0x1cce08583a28deb 0xe0a3bec30f1075 0x371c2ce47b18d06) (w 0x1a4c64847bd976e 0x170c6218b9d09a6 0x100c039899f0f7a 0x101406d8a2f07a2))))) (q (q (q (q (w 0x16ac3be873f0262 0xe8404d83d1133e 0x267a349c3a90a82 0x1a4e34984838906) (w 0x268241dc48f0cdd 0x14dc04d46938d26 0x22fe6d183bc908f 0x1cc45f8319163d)) (q (w 0x1374045818707a2 0x16a404d884709a6 0x22fa423c99f145e 0xc947c749498af6) (w 0x12bc47388e5088e 0x15cc38686a10e06 0x13cc57a86d70db6 0x91c320847b091e))) (q (q (w 0xc7c04e82e1078a 0x130c26e84df09a6 0x61c04d899f0b62 0xd4451785870116) (w 0x2cb457a43c586e6 0x287c23d8351091e 0x23964cf8a2f07a2 0x12ec18f83350779)) (q (w 0x4c447282e100d6 0x14741b983c5143e 0x211c28485250a46 0x1a4c04d83d1133e) (w 0x26840458187145e 0x2f3c2e18bb6866b 0x26c51783d1133e 0xaa45f786be877b)))) (q (q (q (w 0xc8c5fe836d095e 0x14ec2618dc708be 0x1a4c1e880730a6e 0x123c4d083510116) (w 0xef4170816106e6 0x3d3c04d83350906 0x117a0b0c09b145e 0x1c3425783230f7a)) (q (w 0x13cc261855f0dae 0xd4424788e515ea 0x584284851d06e6 0xcd424183bd05c2) (w 0x267c517808b1342 0x1a4c04d83d100e6 0xaa62d5884e82c3 0xcd62698f671765))) (q (q (w 0x32021dec34b0705 0xf16517809b07a2 0x142430a848f17dd 0x17441a88bf308f6) (w 0x16ac16b83730b52 0x11aa16bc09d1d4e 0x149429b446b87a2 0x26c4cf846b013a)) (q (w 0x117a04ec3c5145e 0xd442478dc70cfe 0x16a41b9894908f6 0x267c29285ab1686) (w 0x268404583d100e6 0x134c17084dd0986 0xb5c517809b013a 0x267c04e84d305c2)))))))) (q (q (q (q (q (q (q (w 0x262c1e28a2f0136 0x15c2039c9a102c2 0x13cc27c837111ce 0x2bc438683250a36) (w 0x3dbc05a85fb091e 0x44c23d86150c2e 0xdcc1a886411326 0x14c44cf85b10b56)) (q (w 0x1cc4d081611316 0x26c26982e10986 0x121c52e409d945e 0x117a082c9a1020a) (w 0xc8422383a91872 0x287c23d89a10bf6 0x267c51783d1013a 0x41409f8615142a))) (q (q (w 0x1ce0b0898b00e6 0xd4416bc5ab06e5 0x267c2ce857b00e6 0x2744d08a2f07a2) (w 0x28bc1e8859c80e7 0x41405a82d6813b 0x267c04e84dd08d2 0x22c0c38a2f0136)) (q (w 0x11244d081611316 0x1714039408b80e6 0x2fca039c99f0116 0xc72045c1130d36) (w 0x7dc434407380e6 0x26e5db857d175a 0x2c29180910f81 0x2f3c72e80150022)))) (q (q (q (w 0x12ac2be809b03ee 0x1ac2698f67175a 0x170c2ce409b976e 0x31b418f409d8a6e) (w 0x27426e88f10a46 0x151c13182ea816b 0x196c3868a7d0962 0x3dac78e8ef30e46)) (q (w 0x130c03985a10abe 0x16a4758848f1a8a 0x542d5800b0032 0x14c447884df0022) (w 0x2e04e84df1d56 0x27629d8b7b1c39 0x6c03986270ba9 0x16ac10c809d020b))) (q (q (w 0x27605a853b0016 0x14ec2d582190209 0x3da082c0b50016 0x414121853b0432) (w 0x2c2d4809d0012 0xfe2005ccb9016a 0x26c005409d8752 0x35c13c400b936a)) (q (w 0x218406d8404816b 0x1c8a082c3a10752 0x10ca0b0c54714fa 0xea43c4886104f6) (w 0x25ec3868a7d020a 0x21b4431848f0e46 0x157c2ba88710b56 0x2c43580730b42))))) (q (q (q (q (w 0x1ef443041058136 0x152c7c0855f0742 0x123c3918a7d0a8e 0x21b443188710466) (w 0x21ac41b85ab0b52 0x26c00581051002 0x3dec40e409b80e6 0x61e5c583f8820b)) (q (w 0x4fa00ec01d0595 0xb5e361827b93d6 0x18a170cb311221 0x18e53481a31ba2) (w 0xc760b4816d09f1 0xbae16f807305d5 0x122a1b8c63d0ba9 0x2b9c2ea4373889e))) (q (q (w 0x84455b820e878b 0x10ce228844487a3 0x23fa131c26309a1 0xe3222fc5370986) (w 0xd441b8446b87ca 0x341c2c6849686e3 0x1a8c32380b7154e 0xea434e8a7d1396)) (q (w 0x120e0818a2288f7 0xb5a243cb750b81 0x14ec65244bb8206 0x10ce08584328a37) (w 0xb7c15c80730e39 0x16762b0890a8ae3 0x21f22fdc2bb090d 0x2a5403946278736)))) (q (q (q (w 0x27a427782ae8c7b 0x2fcc30a899b142a 0x19062d688cf058a 0x290a33fcc210885) (w 0x10642424693950e 0x1a76050861c890b 0x1a8e46a84570ee1 0x1e0a1e2c3c509f1)) (q (w 0x3a5235fc0731302 0x44c44a46d78322 0x7ec2e7849a8f7b 0x126e74985d483f7) (w 0x4ea2e7c2331265 0x377a09dc5010206 0x38ac003892f12b6 0x17c189450180be))) (q (q (w 0x36e467343138cae 0x134c2808313042a 0xd8a189c18900be 0xd2427143638b56) (w 0x1f065b5859f030a 0x277a423c51f0621 0x3b2c165486183a6 0xadc792813e91cb)) (q (w 0x24c4059827d0506 0xb2c30e89810e3a 0x356a47fc2df00e6 0x2943e4490b8702) (w 0x252605b89cc9267 0x5823e2c2190f89 0x17943c74161891e 0x2964450498b8f32)))))) (q (q (q (q (q (w 0xba44c78b78932f 0x103454d8b3e931f 0xea40a086af0c2a 0x229c43c87431116) (w 0xc8c04e499f8f1e 0x1a76039869c813b 0x225c4abc9571125 0x272603986c29343)) (q (w 0x26824e6cac11149 0xf024d0c5490752 0xf0664c85a107ae 0x1e3a4e9c1410f05) (w 0xffc51e49e39b5a 0x287e1e3835893f7 0x288e2d080f302bd 0x228a517c1b31145))) (q (q (w 0x28a403449d793ae 0x1a44eb4a598f1e 0x17842ef889893af 0x29647e0801b00d2) (w 0x1da22efc01b0342 0x228c45588650dd6 0x1a2375ca751116 0x6844254a599f6a)) (q (w 0x176c3cf47e98fd2 0x20de4da883694bb 0x6a1f5c44f07d5 0x23cc6474a919d6e) (w 0x214a479c23b0af2 0x2ac1fb4a958d8a 0x1ec0a94aa7882e 0x14f203dc05f12fa)))) (q (q (q (w 0xf347164ab79b72 0xe32560c05f1666 0x2bde5b78af592a2 0x38ac003805f0a02) (w 0x3cc736838c9637 0x32145848dde963f 0x6ac1068b1f16de 0x254258fc06d0052)) (q (w 0x1544347495187fe 0x68c12b83e11b9a 0x9e413b8e111a1e 0x2aaa2a8c06d0b0e) (w 0x1e5a347cd3d0346 0x187438a879f1202 0x115c32049019de6 0x225455f877311b6))) (q (q (w 0x38242af89010f32 0x25940f7820f13f2 0x16a438888f30d1e 0x32240508a6f0b5a) (w 0x190603682f30566 0x38242e3825b16d5 0x322417986411fae 0x36c58d464180da)) (q (w 0x25966ef8af69203 0x24044b28e75163d 0x2dac12d857f05ea 0x9c40d58e09041a) (w 0x5c2480c06d0052 0x8541c6802b0cae 0x5c4011817282e3 0x2c1412b87c1149e))))) (q (q (q (q (w 0x240413a8dd300fa 0x17c070417380da 0x130469881710056 0x3cc1a484e3149e) (w 0x1f417a8b0518f6 0x1b413a8fd71ba6 0x38da3e0c5ab0262 0x1f04704820d0afa)) (q (w 0x86c0368a6f02e6 0x8342bc8e3682e7 0x5cc53f82751c12 0x2b7c320821b042e) (w 0x1b453785870aa2 0xc14183838e82e7 0xe3e25c838c860f 0x10d22a8c06d0b3e))) (q (q (w 0xf741c68a1b0662 0xe3c5b7433181e6 0xbd42a88331071f 0x3dc0e08e6303e6) (w 0x9c4014806d14de 0x1f0647d878e8c83 0xe3c17c83310aa1 0x16b47e043318c82)) (q (w 0x171c16e87f102b2 0x2e846ca81830386 0x190417c82f30662 0x9c400d806900da) (w 0x6d480a85508663 0x6d60148331030a 0x16b400d88611145 0x40146ca85c716d6)))) (q (q (q (w 0x9c40c8801b00d2 0x14540a487c08663 0xe3e0c880a1034e 0x40146ca825b0661) (w 0x9c400d8069071e 0x34b20dac06d036a 0xcc61598fd70dee 0x22ac44382c50ccd)) (q (w 0x2c843c781590ed2 0x1a445288a303a6 0x33e4590879e8aa3 0x16b42d485508c83) (w 0x28417982271ba6 0x154600d81b500da 0xacc7eb85ad13ad 0x6d413a822b0aa2))) (q (q (w 0x221c3df45518036 0x8ac03483311156 0x3f5c2d682b304ea 0x7142cf85cd0abe) (w 0xbd417c85151fae 0x6c03681b50aa2 0x64474a801a836b 0x9e20dac1b504f2)) (q (w 0x6d443243318dae 0x5ce0b9801b00d2 0x69c17985c71b29 0x22cc0c28e1d0382) (w 0x6d60b98a2b02e6 0x2a422a8ca2b02e5 0x82c07446679b9a 0x138c0b88d3100be))))))) (q (q (q (q (q (q (w 0x38241a480f30f46 0x31ec6de8cb91c22 0x4c463c8eaf0afa 0x220a074c5ab0b52) (w 0x8ac1d4827701b6 0x285408582b11782 0x56431787731336 0x199c7dc87990402)) (q (w 0x18f46e681910036 0x2294074856f1ba6 0x16a4467889511ae 0x21bc45988530b56) (w 0x5c62a881b502e6 0x42c13b899b0bd9 0x8043b4838f0c5e 0x4cc0e98159071a))) (q (q (w 0x64400d88a31116 0x16a463c8dd30972 0x56c099438f8b56 0x327c2bd888b086a) (w 0x2441c7859f0b4a 0x16ac2d489530262 0x219428a8c790036 0x5c42f28551036a)) (q (w 0x4c44de409182e6 0x38242d48349168a 0x15f463d8cb91c22 0x374a099cdcd10d2) (w 0x16a40d58a4f01d2 0x3a43f28ffe81d3 0x16ac6e681330b52 0x154453781b50122)))) (q (q (q (w 0xe32048c1731166 0x3a605a814913f6 0x364c50a83af1721 0x226c7f5861519d2) (w 0x23ec0e481cb03a2 0x1e7c3208b211f76 0x217446088cd11be 0x267c1ae8c728267)) (q (w 0x16cc0e488a31b26 0x229c450878f1642 0x20dc07481330bb6 0xbcc17a853501e6) (w 0x29bc1238a3f0476 0x168471180a10456 0x1f4533859f09ba 0x365c048827504f2))) (q (q (w 0x4ce048858704ea 0x289a0b8ca3f05e9 0x8841f041338266 0x21e20b8c17105f2) (w 0x18743c7417381b6 0x167c26e817101d2 0x2845338e230b42 0x161c13a827900fa)) (q (w 0x244099806d00d2 0x95c7118aec81d3 0x4ce13882390476 0x6d607083ff1475) (w 0x36c1a2852f0869 0x3cc7b581b50292 0xe2c27e88e8836b 0x6d400780d100c2))))) (q (q (q (q (w 0x32f4711857f179e 0x3dc5fb8029152a 0x4ce298813304ee 0x94c12d8e231741) (w 0x398a099c13305e6 0x9dc5d080291e5e 0x6d46da83e0836b 0xe3e537858705e6)) (q (w 0x29bc1c782211cc1 0xbd472182f8871f 0x1b2099c38f0266 0x3a4099838f944e) (w 0xe3a074c0910036 0x24407482231b4e 0x5642d585de81d3 0x1fb2099c2d505ea))) (q (q (w 0x6844c48a371d5e 0x23e0d0808e8973 0x9d42c781491c9d 0x68403684b904ee) (w 0x15fe08588988aa3 0x266c2a8822b0562 0x120c51482030c5e 0x1b42f081a100da)) (q (w 0x396c2c745518342 0x15422f6c5a9030a 0x6c2f08777011e 0x23e0d0806d0266) (w 0x26da2a8c5ed0121 0x38fa2f6c1491c52 0x36ec1a584f90d22 0x348405080db0716)))) (q (q (q (w 0x2dec2f68db10302 0x35c6b245ed9086 0x265c2f6464180b6 0x5fa2f6c8a3114e) (w 0xcdc1a588791b76 0x26dc1c6838b0642 0x19042f68df71116 0x36f42418a2902b6)) (q (w 0x229c3b485511d42 0x4cc2d4801b011e 0x1b42d587f30972 0x22dc04880e90342) (w 0x21a2047c09101d2 0xbd417c8e430442 0x1fa403440e99312 0x24400d808f10ca))) (q (q (w 0x19742a18b78811f 0x266c50a89e9055a 0x113c5f981130c2a 0x8440a482768267) (w 0xabc15681c90456 0x5643b18f5d0c1e 0x1e220bfc863089e 0x21c4431817f0266)) (q (w 0x68443a88650b5a 0x1b417982b301d2 0x373a074c21f0fd2 0x6846ff85af11e6) (w 0x3224074871105e6 0x23c10f87e900da 0x304c4d140e98122 0x369c074417f8c36)))))) (q (q (q (q (q (w 0x23c10f87e900da 0x37346f440e98122 0x9dc2808a228aa3 0x3c14717825b059a) (w 0x87c64482f9141e 0x37fc2a88dcf071e 0x289a280c21f141e 0x16b4619806d1cae)) (q (w 0x14040c281830d1e 0x23c074821f1bfe 0x19a4410408f8122 0x20ac414881f105e) (w 0x20a40b0882e8123 0x36a2074c0731056 0x1054245416189be 0x154602d81548a03))) (q (q (w 0x16be1c08c730015 0x1ca2f6c4a91951 0x68404d464194e2 0x199e3f480728137) (w 0x2dda2f3c5e705d1 0x7645b846918026 0x1efe0ab8ed68daf 0x1ca1b9c5db06e5)) (q (w 0xc3c68244b98972 0x11e2f080468f83 0x16723f4c3810015 0x23c45af459d8bae) (w 0x20de4788b228fe3 0xd0a187c30f1739 0x2e221a1cbff136a 0x63c5e1486180e6)))) (q (q (q (w 0x21a62ee89c4831f 0x25d2480c05f1c19 0x17a44c745d78bae 0x1e4e03987928bd3) (w 0x117a2abcc330aad 0x1cc174445f8bc6 0x254e32d85e385be 0x25424b2c1410c26)) (q (w 0x161c02349518056 0x17762ee85fa808f 0x6a213c0d5084d 0x33c5a045fb843e) (w 0x18e10d806292eb 0x286a4c7cadb0f01 0x348a4cfcd35150e 0x42c3b449bd8586))) (q (q (w 0x42c7378202938b 0x38640ad87690e86 0x1fcc00d888b0bbe 0x28ac25c85a9114e) (w 0xe3c03685e10b56 0x36f4724868e8973 0x16ac44f84b9043e 0x1b41c78a2b0bc2)) (q (w 0x1b604783951152 0x23a1c7c395011d 0xdc09744b9872e 0xf847308274825f) (w 0xf8603685871386 0x12e625c838f1149 0x1b425c8b591741 0x3cbc2d685568bbf))))) (q (q (q (q (w 0x94c0d982dd1f4e 0x56456185df0456 0xacc0ff85310b0e 0x12e40d082f905e6) (w 0x2d642ab45df80da 0x1b417984b90b5a 0x6cc60989408aaf 0x1e7c2ab88d519f2)) (q (w 0x7fc25c81a10bbe 0x177e03682f30566 0x32ac7178da70369 0x161c4e182770052) (w 0xa603682f30972 0x28ba034c5db00d1 0xacc0ff80290456 0x6442ef806905e6))) (q (q (w 0x9da014c1ff0aae 0x25dc11583a902e6 0x5643b48a750f5e 0x16b4453888b053a) (w 0x1b425c81a11156 0x3e345a28e1a80d3 0x9dc07b8bf7197a 0xf84036808f0702)) (q (w 0x3de25c82210446 0x130c45089970961 0x95c71988a71c46 0x1a407b827114fe) (w 0x266c50a870d13d6 0x81431786310c6a 0xbd40c881ff0b0e 0x88411183e11c86)))) (q (q (q (w 0x296403680290972 0x12e403681a10702 0x88c53f4029811e 0x12e403685870442) (w 0x12c19183bc81ef 0x2d640f781f91142 0x36c0a482dd10f2 0x1e3c1fd8159028a)) (q (w 0x19544c389eb0282 0xbe415986f70ca6 0x8ac11d80f705e6 0x210c13c80a104ea) (w 0xa403684b90342 0x18ca025c08f071e 0x2d2c45089590b66 0x8ac0258dd3114e))) (q (q (w 0x12e40d088ab04ea 0x12e1c7802900da 0x1864329869f00d1 0x228c2d68c3302e2) (w 0x9d425c838f0096 0x1a603685870052 0x22c43c80db0f1d 0x3e3c1a583af169e)) (q (w 0x7440be850719d2 0x6740ca81c90396 0x1a44d882050406 0x91c45084990a6a) (w 0x222c711859f081a 0x299c5658dd3114e 0x12c45185ad0aae 0xe3c44e88410f76))))))))) (q (q (q (q (q (q (q (q (w 0xa413a827900fa 0x12e4036808f03fe 0x12e6da83e08053 0x12e2034cdb5141d) (w 0x288c13b40f79fda 0xb74782814584b6 0x87c17c8a0f0342 0x12e403680290036)) (q (w 0x18c1f0417181ee 0xe047028171059a 0xa400d8a0f011e 0x512031c0f70972) (w 0x29a47428f05059a 0x270c07b80630422 0x87c17c8a0f0b0e 0x1b425c80290036))) (q (q (w 0xc64671856a80c7 0x13742d080db086a 0x3c14717825b04ee 0x270c1088ae91d0a) (w 0x2b0c0ad8a0f0b0e 0x87c17c806302b2 0x1b40d080290036 0x3c14025408f8972)) (q (w 0x2b0c047814904ee 0x283c17c806302b2 0x684014801b043e 0x1db2014c06d0972) (w 0x2684523404b9e6e 0x110a031c2e11536 0x331c3ce406d9762 0x1cb43c6878f0f3e)))) (q (q (q (w 0x1d040528804811f 0x5160ae867881ef 0x33ca0b8c28d121d 0x218a0b9cce1038a) (w 0x1d0a0dac7890226 0x1e3c44588071266 0x76e0ed83d083f3 0x4820e0c1c104f1)) (q (w 0x29743c74121807e 0xe3e4c7879c853b 0x2044416828711b1 0xef675289f4875f) (w 0x22aa1f0c1d31c89 0x239441044999576 0x141e3c184b980e6 0x23822abc44f10e9))) (q (q (w 0x48409a456b9112 0x155c4314037806e 0x155e72388208243 0xfc22d9c21d0f89) (w 0x2e0c10a45df8646 0x18ce02e871e8c33 0x18623c4c36706b1 0x6ac0608d1903ba)) (q (w 0x25f230ccd0f1cee 0xde2079ca0d01e6 0xa405e437987b6 0x2ac3a443db8e7e) (w 0x1cfe2ef83f5101a 0x10123e2c07d1e2d 0x11642454879885a 0x1cb414c879c88b3))))) (q (q (q (q (w 0xcbc4948ae09343 0x1f603e8244865f 0x1e7a307c60f0f5d 0x1fac2e849299dde) (w 0x14dc2e487f08fd7 0x1c5450a84ee8b93 0x3a947798911077a 0x1fc64cc8aee877b)) (q (w 0x234a48fc3a9123d 0x2666415880f15aa 0x207222fc28708bd 0x20824e1c7630572) (w 0x20124ebc741050a 0x10c1c449fb8226 0xe263858925071a 0xc9e193819f0969))) (q (q (w 0xea45b98a1712ed 0x37ac2288d7c942f 0x25742f84a238eda 0x324a4aec27d0506) (w 0xdbc2794a2f8162 0x6ec258436786ce 0xc6442341bf837e 0x211e78a831e8963)) (q (w 0x316a51dc4d71f5d 0x36144074a3f8152 0x8545578cdc948f 0x29447d4a5980be) (w 0x53c08d87aa91f7 0xea423d865c94bb 0x155e2d4855688f7 0x1a72533c113088d)))) (q (q (q (w 0x1cc24d4a698052 0xa453fc82b14e3 0x2a44139801a9523 0x1542548c0290f56) (w 0x404089878301ae 0x2fec2234a958052 0x2a5403986c30d42 0x16b4014882f0752)) (q (w 0x1eac54880291042 0x2a46014881f0052 0x223445c8e5910f5 0x244243dc4a3093a) (w 0x19a43cb406380c6 0x2a3a334c7950f1a 0x1cc1984a8f8046 0x3bbc45543318052))) (q (q (w 0xce402d838c952b 0x9ce00382728673 0x3e9a557c6c917a5 0x2afe03985e10bb6) (w 0x14f40038cf11ba1 0x369c1e881ef03c6 0x30b2561ca0f043e 0xea43704acb8196)) (q (w 0x23ae4758aba8dc3 0x2b5608e811b0dfd 0x174a56dc0c91701 0x34c256fce611cba) (w 0x1c7a235c33708d6 0x1dfe6988d350efe 0x2d6a570c92f0d6d 0x34c5b34ae9814a)))))) (q (q (q (q (q (w 0xeec040855c95db 0x53c0a9803f023e 0x5d41dd8aec95ef 0x2bb650d805b00aa) (w 0x1eaa582c05f1435 0x2c6e4d280190d2e 0x255258fcb051ae9 0x3f4c450495582b2)) (q (w 0x6ac634833e9647 0x2cc620b8a6a965b 0x54c0aa815917cd 0x5646944b3b81b2) (w 0x7bc7978af2967f 0x37cc0e18dd09683 0x70e57981ef03c6 0xacc29d8509090d))) (q (q (w 0x34f41668a75144e 0x70c26b8dff00d2 0x16c450780290a7a 0x78c0038c9c80d3) (w 0x369c2698b4107a2 0xa4507853d00d2 0x4d401d821080d3 0xde0078691006e)) (q (w 0x7244fc8f5710e5 0x87c6c1403b958a 0x1e7456288a90076 0x1cc38e88308077) (w 0x1ae201dc2a70076 0x237a0e1c05900a6 0x190445344878b56 0x1e6c4728896958b)))) (q (q (q (w 0x38643ba4b41958a 0x68446e850108a2 0x225c74686c30d62 0x2d165a088a7158a) (w 0x2d340e282471d61 0x17042af836f0b4e 0xbd415981f316f2 0x103c0ad88dd05f2)) (q (w 0x27a42068dcb082a 0x113c42a89110eae 0x225c5a288df114e 0x287a2d3cb41158a) (w 0x1f542e0c1d103a6 0x1cc43b689f30d82 0xeac3ba88c908a2 0x53c35c81010f7e))) (q (q (w 0x1ecc25280c900aa 0xa440988b902b6 0x42c33f4a1f90e2 0x1ae469480d30eea) (w 0x237c22783450e16 0x1a84442840d0b56 0x1d5c2434b458d86 0xc1ac4487968a)) (q (w 0xe6c3b683c70766 0x1dd422887d51782 0x22e4468848702b2 0xe36186a110e2) (w 0xf1c118c2310765 0x2f041cd8b7f0eda 0x5643ba810b08a2 0x1a8401488131172))))) (q (q (q (q (w 0x8c45bf44878d86 0x22e40858bc113e6 0x2bf2118c6c30d42 0x1dd47108eb1146a) (w 0x107446e85fd0462 0xa4409840d0842 0x8c644b84870e9e 0xbdc311846b1191)) (q (w 0x237c228877505aa 0x121c11887570eda 0xc27481d30262 0xa440982cb0c6e) (w 0x225c4428a1f10e2 0x8c602d8b3a8007 0x1fd45a085a70005 0x229c48588a7158a))) (q (q (w 0x196c55d88de8007 0x1cc77985ab08d7 0x2342243c003105e 0xc3fa848714e2) (w 0x3160628b648007 0x9aa243c36f0a31 0x191c052861b054a 0x47431445198596)) (q (w 0x55c69f80c50b4f 0xba441740c58006 0x1fd630e879a85d3 0x1c1a485c28d04d9) (w 0x2b1425d4a1f8532 0x2ad225dc79b0eea 0x2adc1c64a718cae 0x16e46ce4ab78426)))) (q (q (q (w 0x27d435c853f0202 0x72432b8def005a 0xe3456282110426 0x14fe001805f0716) (w 0x199429f821f05d1 0x2b1400188d70596 0x12ec46f8775058a 0x1e6a174cd6f163a)) (q (w 0x12ee001805f027e 0xe2a29fc21f15f9 0x60c0e344bb8976 0x16e647f879a838f) (w 0x14fe001853f105d 0x378a35cc21f1e41 0x28f651e838b0092 0x372c1f680c50fe9))) (q (q (w 0x12cc19087c1110a 0x1904391870d0322 0x5746e043ed881a 0x1904779846a8f83) (w 0xd2c21e84ba88d7 0x2b9c1b884f710e2 0x12ee36189eb0baa 0x15ec1cf884711ad)) (q (w 0x4d40fa81fd0ba2 0x90c040807714c6 0x7d642b88bb0312 0x3dac3488a09006d) (w 0x95411c85d10a6a 0x3ac42be8c7b0fca 0x343c616827703ea 0xde001891d10ae))))))) (q (q (q (q (q (q (w 0x14d41088e150385 0x1f2446b81c90f36 0x142444b85330976 0x15f463d85d10986) (w 0x3bcc37488bb1d62 0xc2d588d10892 0x3dac36b88d68387 0x6a442b80d1163a)) (q (w 0x1fd400181891ba6 0xdc05081c303eb 0x11241598003123a 0x190438e8a4b0eda) (w 0x3142dc403788d6 0x70e409897f0e9e 0x22e442a87cf006e 0xde320871d1496))) (q (q (w 0x221423283c907e9 0x343c05080cf0f92 0x1a9c3cd8acb008e 0x204c3a7817d018a) (w 0x23744448299052e 0x292c15c82b7006e 0x22e43e7876d06da 0x93439189cb0006)) (q (w 0x16c432089810e3a 0x33c442403788d6 0x3162448e9d082a 0x32e448e81f51d61) (w 0xc05080c511ba 0x190401b840d08d6 0x402400783ec818b 0x16846e982770986)))) (q (q (q (w 0x23242068cb90b4a 0x11a0fac0031a1e 0x7d446e8e9d1596 0x11ac00180c51a1e) (w 0x1c7452580370912 0x1f3c52581c30c82 0x190438e88b910aa 0x283c16682e8806f)) (q (w 0x2d6429d8af30bda 0xe7c46b853d02c2 0xa429f80030b62 0x2bf2062c037105e) (w 0x20bc06288df0342 0x25a43a740c5806e 0x57459287748387 0x39443cd81c305f2))) (q (q (w 0x356c1cf88d70a7a 0x14fc0148813018a 0x1b0c4f58037105e 0x2da2001c6410006) (w 0x54a01bcabb0d32 0x38bc17a40c59f16 0xe00188a68387 0x9e20fac523106d)) (q (w 0xfea0fec1ab14d2 0x206c0fe87830c06 0x151a0fec0290356 0x7f43ee42398b6a) (w 0x32243ee41fd8052 0xa43ee820b0052 0x256c49889d28417 0x2841c5833f0596))))) (q (q (q (q (w 0x1c022804904f2 0x6ac039820b156a 0xa43ee81fd0262 0x1cc02989ee8417) (w 0x1f7410580a11486 0x12143c142558052 0x304068881f0e6e 0x351412a818101aa)) (q (w 0x206c41884e70432 0x6ac1078b8f0642 0x7f4098869302e6 0x35601487dd0416) (w 0xa403980d113dd 0x15c4df41738142 0x161c4b981730f56 0x1a4c256826101aa))) (q (q (w 0x82c52181fd0262 0x1f7468780290fba 0x1a744f240d58052 0x17402b87ab047a) (w 0x1f7402f878301aa 0x8ec2d941738052 0x209c0fece771912 0xa406a87dd0417)) (q (w 0xa40b9881d1622 0xe5c32b881c82e7 0x290473b87e11a32 0x20b411481c1038a) (w 0x84c52181ed1036 0xa43ee81ab02e6 0xa43ee80d50416 0x5ce79782da81ab)))) (q (q (q (w 0x1d72097c12f02a1 0x16b400141ed8216 0x84e162899c8417 0x16fa114c1c70a79) (w 0xb144d142558576 0x10ec17042e98bb2 0x1584119899d1442 0x1f9c66a82aa8793)) (q (w 0xfb611986470c02 0x1196225844d10f9 0x1d32235c5a90005 0x17842f287510342) (w 0x201a242c5db0ea6 0x1d0a25dc8110bca 0x17944454485890a 0x106444c44e7912a))) (q (q (w 0xfdc1fc83a90e82 0x14fe1cf88ae8833 0x6847dc85e51a55 0x6c590801b0fe6) (w 0x228c2f28abe8b67 0x1f622dcc1d30b6b 0x23322dfcea10bb6 0x22722ecc8a10bb6)) (q (w 0x1ca320c8c10bb6 0x23bc7cf4485890a 0x176c40b46938c46 0x1a660398029100e) (w 0x1a4a1f7c3ef0179 0x3e74242469d8e76 0x2dc055829d0d4f 0x102a36bc69900e6)))))) (q (q (q (q (q (w 0xc8436b80bd0ab6 0xc32484c30966 0x1c3413780a10d3a 0x188c0cd8631131a) (w 0x95c71185d90d32 0x8ac0148a270b7e 0x95e03982210446 0x18bc4cd8be50561)) (q (w 0x28a405284850c56 0x1cc01481a11462 0x56c07584848ab7 0x18c44c682690ab6) (w 0xa40d08a310402 0x80a075c07305ea 0x3c0408d7b0ab6 0x34c4260833d048a))) (q (q (w 0x297c52785a90262 0x7fc07581910336 0x95c0d08a310456 0x1cc01485b90b6a) (w 0x2ac3538a288ab7 0x1cc0148a31016e 0xa42ad80bd0d3b 0x16d412b81a10fda)) (q (w 0x1cc11182210b72 0x4240838a968ab7 0x266c37b82b10582 0x64c0cc82030c5e) (w 0x1f4c45e88590456 0x38843bb80730342 0x16d40ff85b31452 0x68451888ed048e)))) (q (q (q (w 0x16e411580730052 0x1bdc09282b08d4f 0x18fc304899b01de 0x12146dd826b0c8a) (w 0x38840ad8ad10ed2 0x178417a85b31452 0x28c411581ff0d4e 0x95c0d087ed0052)) (q (w 0x88c11085b90b6a 0x28a2077c55b00e6 0x16cc00780811af6 0x34c4260833d048a) (w 0x68401485a90262 0x297c0778a4f00e6 0x156c47681910336 0x16d412b81a11462))) (q (q (w 0x8ac2dc81ff0052 0x16a412040ef80e6 0x95e62880bc824b 0x90219ec0ef1165) (w 0x1cc01485a9044e 0x3be19e80ef03fe 0x89e5f287e31325 0x3bc120c2f300e5)) (q (w 0xcf62aa840481df 0x94c03980290249 0xa409288b28ab7 0x16fa092c25300e6) (w 0x289c03984d71e5e 0xacc11581b28c13 0x1a6430485d90336 0x94c2da81250ab6))))) (q (q (q (q (w 0x3cec51340ef81de 0x3ed4375412580e6 0x153c65a85a084a7 0x15e46da85be8a9f) (w 0x1c44077854f0aba 0x289c29e84dd095a 0x16fc3be84ce8ab7 0x289c2bc85770b36)) (q (w 0x133c51346a787ce 0x8c433b81808e77 0xeec39d85bf04a6 0x15741fe83d30612) (w 0x14f42ad86a70b42 0x12b43888a2701de 0x1cc0ac82ef024a 0xc11981b28303))) (q (q (w 0x66c15985b50302 0x1cc17c81818d32 0x153c0de8af68367 0x38bc647855d09ba) (w 0x7cc2df825b059a 0x6044dc80030366 0x1a6451380ef0b72 0x12b438882b300e6)) (q (w 0x6f45944181824a 0x323c2ae89ed19b6 0x26e42df800304b6 0x4940c0815b0c7a) (w 0x3bc2dc84ad0e22 0xacc0398699144e 0x134c71786088303 0x60651381810bb2)))) (q (q (q (w 0x134c28286490261 0x157c33741b38052 0x1924001848f0b3e 0x7fc0d985d90b6a) (w 0x16e434c8073144e 0xf4c03c8098837b 0x15e4647825f0aba 0x6f426186930006)) (q (w 0x56c0d987110bb2 0x16e40ff8e2105ea 0x1a6451385b501de 0x16fa03cc18100e6) (w 0x60403981251f8a 0x28ec29e407980f2 0x1de42ed87688133 0x60647d8484824b))) (q (q (w 0x157c2bc883b0005 0x4940c0809304be 0x88c11085bf0906 0x16e4039819b0482) (w 0x1a6451385b501de 0x262049c079053a 0xa426985050366 0x66c4a0409980e6)) (q (w 0x16e451380990bb2 0x1a6424280a503fe 0x492077c079053a 0x88c2df82cd0906) (w 0x4920c0c07303e6 0xbe40ae813f0206 0x604103863513d6 0x17640cd809301de)))))))) (q (q (q (q (q (q (w 0x1a6403c829d0132 0x16e40ff8073144e 0x121405285b280f3 0x1fb2049c0730c56) (w 0xb5445b80931732 0x16a40018233044e 0x68451480291462 0x16e40ff809380e6)) (q (w 0x172c179409980f2 0x88c03c853b00e6 0xd1c18d40ef80e6 0x199c2c7818189ca) (w 0x1cc03c81a101de 0x56c5c58418837b 0x125c17a869d0df2 0x1cc0148a310abe))) (q (q (w 0x89c65885d0844f 0xa405e81a11132 0x29dc0d8832100e6 0x16a400181a11f62) (w 0x1cc014877f0b1e 0x7fc0de85a90262 0x3bc333809900f2 0x89e7ce8072837b)) (q (w 0x36ec055828d0dc1 0xa405e8a31090a 0xb3c3f6424180e6 0x56c1138a3704a7) (w 0x94a113c0730342 0x902129c07305a6 0xc09881810efe 0x89c2d4858f1116)))) (q (q (q (w 0x26407781bd0bc2 0x68433381ff0052 0x23b204cc07300f2 0x66c45b87ed01d6) (w 0x7fc1188d3514be 0x8cc12986670b72 0xa403c81a11462 0x3ae2a0813100e6)) (q (w 0x90450b8e190eed 0x121405e80ab1b76 0x1fdc03980291462 0x68404c844901d6) (w 0x3ae03c822700e6 0xa0c0c5a900f1 0x2cf2075c18101d6 0x1cc0148a310466))) (q (q (w 0xea4350865c8303 0x1dfc5dc80bd0caa 0x28c411981ff0fee 0x68422480730052) (w 0xdac74441bd80e6 0x13e42a3854b093e 0x1bec7cf84b509ea 0x2dc05986c70dba)) (q (w 0x66c24781811a16 0x28c411981bd14be 0x199c03980290342 0x16d42dc85410262) (w 0x6840758a290132 0x1e4235807300f2 0x88c0fd82f281d7 0x1cc111853b00e6))))) (q (q (q (q (w 0x1b5204cc09901d6 0x2642dc87f706a2 0x1cc03c81a10b6a 0xf9459d824081d7) (w 0x24c26081b1044e 0xe0c1ca83211152 0x16d401487f706a2 0x6842d481310006)) (q (w 0x3634349409380e6 0x16d40ff809314be 0x18d434180291462 0x16a400185b90406) (w 0x1cc0d080ef0132 0x3ac284853b00f2 0x1dcc2f2876880f3 0x4241608c5a8127))) (q (q (w 0x2c844c58e190126 0x9ac0c98199049a 0x12ec318898d04de 0xac4039802900f2) (w 0x80c317899b0556 0x179475040998b72 0x179446340eb8ade 0x3d2425e40ef9142)) (q (w 0x2a6c7d182b08303 0x21ba0dec99b15e2 0x2c1a0fdc8650bca 0xc2dc84e7037a) (w 0xc11980790b52 0x42c27341bd8b52 0x53c0508098844f 0x454089898b02b2)))) (q (q (q (w 0x404113809309ce 0x16a400180730466 0x8cc0de85f900f2 0x16d42d480030b72) (w 0x1e403980290976 0x6f62e3859e8133 0x90642985e51085 0x1e604c80791165)) (q (w 0xbf418089490f09 0xbbe2d580788133 0xc7a18dc19b13b9 0x16fa1a8cc070862) (w 0x12fa1b5c351187e 0x17643628cbd164e 0x68434c81910336 0x263437a43d380e6))) (q (q (w 0x15e400181a10d32 0x176c44543e580e6 0xf944ea44199136 0x210c2ed885e87cb) (w 0x31cc640836a8907 0x1cc0d0848300f2 0x16441d1436b8956 0x1ccc44543a39136)) (q (w 0xb4409283a30bb6 0x88400182f30566 0xd4418f85bf0aee 0x120c34c84dd09be) (w 0x2f4255855f0342 0xd46039802906d6 0xe8e03982211845 0x169225fc15b0539)))))) (q (q (q (q (q (w 0xf4c1f2435186a2 0x121411180ab0b7e 0x166c21783a30a7a 0xdac05e835107ba) (w 0x120c34c80790052 0x88e25580730342 0x285c119813b1135 0x56c092829d14ea)) (q (w 0x1a6420684350c56 0x88c18c83150342 0xa405e85790006 0x24646fa413b80e6) (w 0x9bc18886431096 0xc6425584830466 0x2f403c82230a3e 0x68434c819b0052))) (q (q (w 0x17642d284c300e6 0xa405e86d7197a 0x1b5c09d80730342 0x15e40018029017a) (w 0x1cc0d0825b05ea 0x1e463b82228277 0x8cc53d84b286a3 0x17640cd8c390642)) (q (w 0xd44261859b09a6 0xc11183190d32 0x6842df813b0af2 0x2a842a4435180e6) (w 0x101419083a10966 0x66c11980031872 0x130c2cd84d30bb2 0x157c03981a10d32)))) (q (q (q (w 0x14dc00182230632 0x15e409d83510142 0x147c03981a10b7e 0x1ca09dc0790446) (w 0x2d521a8c3191566 0x147c1a8813b09be 0x68424180790446 0x88e2cf813b80e6)) (q (w 0x2dcc34a86470de9 0x4ec71185d90336 0x103403981a10d32 0xdae2d6807886a3) (w 0xdac00183510831 0x11fa1a8c0730342 0x38840928a750216 0x1cc1928b5b053a))) (q (q (w 0x1a844f584190c82 0x66c119826f0c8a 0x325433343258d32 0x12cc4738321064a) (w 0x8cc13786431232 0x1a6471185d90336 0x88c26f85bf0986 0x1e409d80730342)) (q (w 0xd4405e8c730416 0x68424180790052 0xc9611184a700e6 0xea4425831b0bbd) (w 0x1a6401480bd0622 0x103425385d90906 0x16b420c80030a3e 0x4ec71182230632))))) (q (q (q (q (w 0xc4603981a100f2 0x111447383a70699 0x18c450a870d12ee 0x66c32082050c5e) (w 0x13a18dc10b0d32 0xc6c333835d0cee 0x3884092847114ea 0x29405480a3053a)) (q (w 0x106418889ed090a 0x1e428f85ad0006 0x4ec71185d90d32 0x68426f85bf0986) (w 0xc94050822300e6 0x2f40558484809f 0xc940278c73085e 0x68424186990052))) (q (q (w 0x168411184a700e6 0x1e40398c3f0276 0x29bc63984e0809f 0x13c2d588b28147) (w 0xbbc513404f80f2 0x283c515404f809e 0x1e6039804f0036 0x2dcc05e89251ae9)) (q (w 0x17444e5852b06ea 0x29457484690c2e 0x4e4120848502be 0x138c20682f5031a) (w 0x32e42be859f0692 0x6c10b8e6901d6 0x12ec2d48003009e 0x1cc01480790342)))) (q (w 0x2dc7a38a448153 0x10b45ae80bd0126 0x12ec65c840d0152 0x85c2d4800301d6) (w 0x13c00d8e690052 0xbcc03980790342 0x1e40d084e700e6 0xa980e6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,1982578),(2,14647012050793696149510),(5,76473745654660274002067534),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,1425454),(14,38689315873756188189671455),(18,8892366571509669814442),(19,133055336538247),(20,1581239),(27,4612122917623988494362),(28,4462635250374772020400477166567572),(29,9150638968846325891099),(35,1035928528602734689),(37,9298086840443350032472),(39,1056815),(40,716156463526002742),(49,599233709660650307295986245682),(52,8892384591955493249149),(53,9335174030110903435477),(54,414381199000330266),(57,1572993),(60,16644538497),(61,932341340871843987),(62,133053122240663),(66,109412029908202684592807978),(68,74961887142624318423302241),(69,50033282596895),(71,1135043456143654942),(72,916148777717380260561416618034),(73,131951865372700),(75,972894629648343190),(76,86867257614391),(77,1139547611097399374),(78,103367400792108542871592982),(81,9335174015815440154793),(84,1139539361202708511),(86,117570471175457090184601610),(90,100616455315591),(94,14362787926),(98,93697912953317741113573431),(106,127005874454574),(116,73148646198845036336513074),(117,1080962878159519873),(119,131956831428710),(120,128656753393835),(121,8006819269330750095513),(123,819738701105192983),(130,9150512907648506642489),(144,1135020362305347662),(148,98967590600794),(149,10604478491),(151,3813538712263556332951467646402699),(152,16242262243),(153,4612203985716956856351),(155,116009685147786),(158,157232243359766),(159,19193389082),(160,19193389078),(161,172636010537010),(162,869290946961055897),(165,1360145918250639407),(176,136905372328105),(181,203417369329699),(183,873790146729820294),(184,4722911482202137485337),(185,76171514199764862038941876),(186,124804368777350),(187,911232676960712175905661231149),(189,1414230898375098394),(190,14905419600110310195234),(191,824229104579764250),(192,8560329705972183736494),(195,1932092074401251350),(199,8412526041763293757582),(208,139104932995265),(214,1040455772629491847),(215,8523269560997508169866),(216,8523413684433464967302),(217,75264524655623513480536238),(218,113260301500443),(219,1035927981128999046),(220,1927641255895334938),(222,139104932921533),(223,1612345298024603689),(224,100617193595030),(225,1121523863517569184),(227,1053970417721925801),(230,9150666025084814098529),(234,13872496542762679066649),(237,71032878224385271357874344),(239,963870386017198219),(240,128654538801323),(241,128654404575370),(242,75264266383190435380715724),(246,864776896469532699),(250,9335169526511208865992),(251,136905372786861),(252,819742003801620576),(253,131955220815950),(254,8966203114341933703343),(261,1925234),(265,563016481593065501),(275,131950052614171),(276,1085496164869333161),(278,1414199006162493482),(280,968387732291444871),(283,1117024663345430617),(284,111830250518345513156714546),(287,869294795654430866),(288,16107724929),(289,133052988022930),(290,133053122240658),(292,1085468127255666827),(297,1139547057851531393),(298,114857140314786375599358017),(299,1288147153386397727),(305,59822521210098784730594229708680224808),(306,103366404595866018702090291),(313,1053956124540526727),(317,28789956634),(320,963870386419859479),(325,11437526291494759424041),(327,1441222253865246745),(329,1089989321216409735),(333,1360215745762213935),(334,138549069357086),(336,2434136759790973803798492227059736),(337,7383693401798483610300882081964076),(340,16980140138),(351,133605092679827),(355,58639654547858948816560266),(357,3539072),(363,8590188570),(368,576524531696025650),(369,1441187618913443865),(371,70373106745400),(372,563012079183962138),(373,21475369016),(374,1080992561818869856),(376,68915892953972218776461451),(381,80273610948675),(387,13893132430),(389,7637740263871517638790),(390,4462655056206179551408873255616652),(391,8486475169637500305608),(393,75264524651106718908276895),(398,199018785882147),(403,13208332681419566800903),(404,76171477306278366437531848),(405,1468229558850871302),(406,1765467134794194950),(407,118211393167499),(408,12282150959),(409,113812943519879),(410,75264524642109967228846280),(412,118211392823431),(414,1103500670391443606),(415,8523413693231168536710),(416,73148498557346151113310342),(417,1035945575932559499),(418,129206509101195),(423,972881435508867225),(425,252231819058208793),(428,32040223946947669793529866),(429,12175328519691929477130),(433,139101912785034),(435,199018786078797),(440,4722852930459380867114),(441,1585335794821455960),(443,74962330121229603585056975),(444,72846340947973834647601346),(445,869294244556415123),(446,1135039612953886861),(447,9335174030109762511024),(449,183623744045126),(450,71335294362919492103053487),(452,8523368657784718016706),(455,9150449851754554531870),(462,4722659249833927589926),(469,1040449725315375251),(471,9150666030035837517881),(472,12470404365078758055954),(473,34458075595187426402336786),(478,391236205244074629059050168380),(479,117661972979858),(480,136905439731858),(481,133055269986450),(482,576519582752784426),(484,38690238458685343916326967),(486,129206509232267),(487,13651113095330943262775),(488,8486322025807343861928),(490,121510397894802),(493,1753174),(496,13355924648408021327919),(500,136354006221005),(501,4722929486155488092191),(502,130872714015390714659536951),(503,963870381386031127),(504,1540279456911474758),(505,12617969311018801217558),(506,1540279456911474710),(507,1540279456911376406),(508,1540278906820018198),(509,873798944165191818),(527,118207567044691),(529,297135835857889432578000699416),(531,1035946125621125267),(533,8412692696941886718105),(535,9187505488733100589209),(536,136905372664009),(537,1558298803491651613),(539,73148498539319109830754438),(544,1558296054712647754),(545,1558296054712647706),(547,1558295504352788506),(556,1010265462251925879490217705538),(557,1697920285195821078),(559,8892393559568301957175),(561,132504104591520),(562,14315123814493904920642),(564,9335079443521531822237),(565,2072690),(567,534855084371860353594118299794),(569,118211594494102),(570,316947410253454002462005059606),(571,871585959134056323020663562327),(572,1035927976296177703),(573,36574249208860685067804703),(574,12618090910408166268998),(576,1094493471136538771),(577,16913031297),(578,10201604120),(579,307042076882518938999410982946),(581,1585337444088905816),(584,194620672491619),(585,194621209362531),(587,13651113095329869389879),(588,175938772664385),(589,8590811183),(594,932333094467477639),(600,616566986015747811327707029698),(604,12885426207),(605,131953610203190),(607,9298028296398651269150),(610,11585483105579978686506),(612,13208413748962376736809),(613,864776896872423488),(614,931039717589282765553613455448),(615,9187564032778806100141),(616,891425031574052344718489354278),(618,1135039612953878729),(619,132506654875817),(620,1121523315976626377),(621,972895730904850567),(625,1080992019110232232),(629,932353985255563403),(631,63145347830456800377835441619514777626),(640,12987084355170791555159),(641,75264524642109967430238414),(642,9187564043226314096814),(643,12886196288),(646,32040297801453765893636102),(649,1116998272919207993),(650,1080970025119318176),(651,63140926257732844179407102635525439554),(652,4722641233236931633177),(653,1062949579429519414),(656,9187564045425672847533),(659,70374046031894),(660,1135039063399415980),(662,1080992019110232231),(663,9298244509316563935374),(668,1085495066498539680),(671,8855473083356948062247),(680,932332544376094855),(681,1288079527045947423),(682,16443400371),(683,1094480269077618752),(684,1360215740929925150),(689,123616354697178089397747746),(690,7932924206644854997131),(693,1135043453861240887),(694,103371643597287042329468950),(696,532509),(697,13724936103172250435636),(703,136347495145499),(704,1117027414004367540),(705,1135041812513849524),(706,1135043461982617780),(708,174243681585005869207664093169994271572002),(712,138548935098395),(718,4612231017210325909533),(723,788217906391654539),(727,5132066196709630052102306700738752),(730,15704531050),(733,128657290551497),(734,74960116142588953339854878),(735,1135006073687965825),(736,247614909519073319272157929515),(740,132506856521949),(742,139104933011688),(743,576523977913352218),(745,1121528813870399654),(746,3473536),(747,37783396492990289057349692),(748,138553901195366),(750,68726725247041),(753,21475369020),(755,175929444278332),(756,4612208489316584267836),(757,14351864145614343323654),(758,130304208887976),(759,14499438098204019736582),(760,14315123789751604543522),(761,14942159955973048975366),(762,16980459747),(763,15089887040847405711394),(765,132504104607790),(766,1121515067424448672),(767,75264524642109965081100456),(768,3547451),(769,1058442130840871051),(770,3186967),(771,238056549564463),(773,3186971),(774,118211593576471),(775,37782326473727279062294554),(776,157245867114527),(777,3383583),(780,581901641568037319497951158406),(781,70370824765462),(782,8590188566),(783,14499591230488700059682),(784,14794739135668052885538),(785,1360143716006092842),(786,1769969634775760962),(787,1747451637511389250),(788,788217906391629963),(789,106115020071065),(790,824246153520562329),(793,118211392954503),(795,3547439),(796,846824135369716858559388114966),(797,16711065689),(803,3547447),(804,136905507012789),(805,3350841),(806,3383611),(807,105557411487771),(811,13892935819),(812,80273610948709),(814,1558296054712647711),(815,37783396492985339442855992),(818,3547457),(819,132504976629838),(820,916146359717842765107347996702),(821,3187015),(822,1787984033285242946),(824,1824012830304206914),(825,1837523629186318402),(826,414381199000330262),(827,113810125013131),(828,869290946961080477),(829,12618009843415447429145),(831,104580053358461655569883162),(832,576504187979350047),(833,3514703),(834,3187027),(835,3318099),(837,3383639),(839,70730572987011117943742636),(840,96768768565387),(843,563008783803490351),(844,16912490550),(845,1292583126337929242),(848,3514715),(849,9298212941231439978587),(852,711649014735487006),(854,932333094467510411),(855,4243161012903637934105),(856,3514721),(857,3285353),(858,932332544510312583),(859,1035908187906162790),(860,1085473624813723801),(863,105563719925790),(864,576511335945879578),(865,3506304),(866,136905372786883),(868,117657945710681),(870,1080944184179867760),(873,2974017),(876,138554572914812),(879,7084369463005371957271),(883,702641815480746012),(885,9298212968722586140719),(886,3481969),(887,576491542320398358),(888,8523269560997575385226),(889,3383667),(890,1396179110094749718),(891,1414189110893363247),(895,1116972981198831736),(899,175930249584696),(901,118761685901447),(902,3449191),(903,16913244361),(904,15705358563),(905,9187573055923462799541),(907,1135024762164027481),(908,1288077325875011610),(909,1080992560945946655),(910,8590467132),(911,118211392684167),(912,16912449649),(913,3440768),(914,414381198463459350),(915,38689869442725882091987023),(916,7896138818633998917771),(920,576517380843626538),(927,846820506821127387566534443087),(931,16912449615),(939,68725987041368),(940,1441220608355999799),(944,122408203798455938494070850),(946,16711876725),(950,70375254491224),(958,14497112150),(964,3911160149773885464586),(969,74960485185570012660121622),(976,61479310120983581664529046252072566850),(977,100617462005907),(979,819735405792378934),(981,864771402066083904),(982,136349643145306),(983,1414199008578387997),(984,235850546364486),(985,968380033428299918),(986,6510092317),(988,80273610948698),(990,131948911779867),(991,87421711753363),(992,869290946692620441),(994,118759269539987),(996,70374851338262),(998,1441222253865271325),(1000,133606837706953),(1002,576511335945814045),(1004,1135006073687965820),(1010,9335174029561080225960),(1011,1396179110161997862),(1012,9335174030109896728768),(1013,76473745654671269990965436),(1015,1135041812513890484),(1016,1562812296643141658),(1020,1630427866859126831),(1025,1080969474155085885),(1051,1117025214578606280),(1058,4722848418613416312911),(1072,74961887183172657987985472),(1076,4612203968122421960726),(1083,886434589258986293865833160751),(1084,1121514518809354390),(1085,203425893236837),(1086,1747451636638908482),(1091,1135039063197065312),(1092,8120705079),(1095,1135007167763120182),(1110,1035891143395270746),(1111,8855473083357954695207),(1113,16913399937),(1115,139104395731117),(1119,73148498561853053369696456),(1121,1139543212648046767),(1137,13429788191944845393964),(1138,8590680095),(1140,1135039612953886923),(1141,68723839066138),(1144,1974501),(1145,1121529913046130869),(1146,1117019159009239136),(1147,1117019161626460249),(1148,11437373169657520209951),(1150,3449209),(1151,3689646088055135944735),(1152,579425459516324614718828396678),(1153,436899747295928380),(1154,126450682552347),(1155,563016481593032760),(1156,157232243384342),(1157,11437526291493953937430),(1158,3088695),(1159,576527280542253112),(1160,3408000),(1161,35063091961364546388115530),(1162,131956831207521),(1163,131951999328286),(1164,3481959),(1165,4722884455657577693222),(1166,133053189316777),(1167,316949224343263281998092230681),(1168,968389932254576791),(1169,58827899027503),(1170,127008023109834),(1171,1135043453593067608),(1172,138549068832798),(1173,131957099675745),(1174,68916594069877852527411339),(1175,13892804747),(1176,3547423),(1177,576510783773728793),(1178,16644964472),(1179,16106922074),(1180,1080949679992873053),(1181,940939013525417482116043333661),(1182,103375185313602399407587406),(1183,11437765008663691845682),(1185,68723839221802),(1186,13892698183),(1187,166033168457775),(1189,108205613165563492789141574),(1190,131954281029696),(1191,932341891634348191),(1192,126458401448087),(1193,27649384508),(1194,869282149794168971),(1195,111834271913060480337002546),(1196,20267753519),(1197,968374535870169230),(1198,7870322672226120318008302663680034),(1199,8412584596254762442891),(1200,113813212414091),(1201,824246703410585742),(1202,35738154688534),(1203,126454307012635),(1205,8486470663288824971407),(1206,725165861937872960),(1207,139104396075240),(1208,1044962122311065775),(1210,9187559539076192723097),(1211,1558296054712647709),(1212,8006855301971831169081),(1213,576524531696156754),(1214,932341340871843994),(1215,53330676473881),(1216,8590467128),(1217,6715330993792620085294),(1218,576529479565672540),(1219,3481935),(1220,132504104542368),(1221,131951999590430),(1222,3449143),(1223,7084369466306188484638),(1224,75264524642054434038972481),(1225,19194413087),(1226,3383643),(1227,1053968764360220768),(1228,96723216208178772049920106),(1229,3416379),(1231,8523413693780991590574),(1232,9150296712868308394014),(1233,70372771119130),(1234,1134987379708313724),(1235,80273610948704),(1236,1288059732078338073),(1237,72539681625894415052931112),(1238,1080981568514433113),(1239,136905372827849),(1240,3481903),(1241,28521652262),(1242,1695939),(1243,5866722219609308266574),(1245,716150962276384814),(1246,14020102025498824892461),(1248,3383607),(1249,927847086824210493),(1250,85768350162971),(1251,8486470663288824971398),(1252,3506368),(1253,3449175),(1254,1080981568514555993),(1255,532377693099126095157727977610),(1256,563012083009732650),(1259,864774697379110967),(1260,1360223442612191279),(1261,16107815024),(1263,70371898638374),(1264,70375656841263),(1265,138549069062174),(1267,1117010367546597430),(1268,3416445),(1269,3514655),(1270,136905573982361),(1272,73148498413213370851410063),(1273,576514084724908058),(1274,70372771053594),(1275,188022327369750),(1276,932341891634380959),(1277,100059182260251),(1278,720663361889706131),(1279,139104933011672),(1280,106394622638973022024507484),(1281,7583834172),(1282,7084265876919165763648),(1283,7158160941804285935750),(1284,788217356300238987),(1285,14430003350),(1286,932341340804694166),(1287,132504104698031),(1288,4243021383170227748886),(1289,2213857014314992615446),(1290,3416411),(1292,2066283061724846440470),(1293,127008023109774),(1294,9298028305192797995054),(1295,1441220608355999769),(1296,576523978249003034),(1297,927827293736018008),(1298,1053955570086527073),(1299,16913465473),(1301,16644964481),(1302,139104395829424),(1303,1396163716931960851),(1304,136351656714294),(1305,9298276038908578627644),(1306,1085473624679514269),(1308,1630427866859126826),(1310,579425459516324627913773269126),(1311,2008094739883495912427413026521098),(1313,1040432130981970062),(1315,8634112154473641828406),(1316,138548934615101),(1318,1058451471387484224),(1319,15503745190),(1320,2434136757675242939008448914014232),(1321,7932924192900087103622),(1322,8633787858466026315806),(1323,932341339932188702),(1324,8486434619096563007647),(1325,106394770402106484475297889),(1326,475417337985142373782020735040),(1328,576527279736946744),(1329,9334975834338937225364),(1330,972895731307700371),(1331,1558295504352788511),(1333,38689205310399632647012426),(1334,12322906983029065572431),(1336,8634008567837680255118),(1337,1630361895557480459),(1338,16912711773),(1339,127007485845639),(1340,16174678121),(1342,3449203),(1343,128655745876015),(1344,968361341596418201),(1345,4612208486566060326968),(1346,1035927975893524519),(1347,127008760782983),(1348,13893034119),(1349,1819518574713471015),(1350,1135037413930401964),(1351,13892771975),(1352,7896138809285666750528),(1353,16107815008),(1354,16912220225),(1356,9298275992726473170974),(1357,3416435),(1358,166033436827686),(1359,16174129257),(1361,233653401935910),(1362,68723839197226),(1363,12618009843414642122777),(1364,100616455241779),(1365,1053939081573400742),(1366,1121528813870129327),(1367,64683139704580399499280409),(1368,13651153631026661179442),(1370,1053938531213361290),(1371,8892262988718240293006),(1372,131951194357894),(1373,21475860545),(1374,1116976274834137143),(1376,8670902060383414247575),(1377,75264524655622963724730543),(1379,87421510336535),(1380,113813010899103),(1382,977399330532155534),(1383,932333094467453063),(1384,9150310227517561577527),(1385,16106913871),(1386,9150301219222755262584),(1387,1418684466264162333),(1388,131951596675096),(1389,968380033428308121),(1390,1666395090623021111),(1391,75264524642111064458494120),(1392,8486434604251209580646),(1393,1117027414004408500),(1394,7121240445803802927134),(1395,3481963),(1397,96218677321870),(1398,8966158076145764524191),(1399,1414193508939915290),(1400,3416427),(1402,8486479672687170011270),(1404,16913350771),(1405,1053959970750283865),(1407,123314123386405014953541657),(1408,131955221053470),(1409,127008760471591),(1410,1040449725315539103),(1412,1121529362552316105),(1413,1396207697464320022),(1414,14020088508102268911676),(1415,1116998270905163831),(1417,131955221332032),(1418,16107700288),(1419,118209782390931),(1420,864776898751234109),(1421,623992509044486440081238532143),(1423,1080990918591766687),(1425,1035911484024758359),(1426,19193389085),(1429,8634112159971199967296),(1430,69823804974949733793915039),(1431,136903694131305),(1432,316941969902793790094569979929),(1433,113812541137055),(1434,100615717044371),(1435,100616052662419),(1436,927828392241012766),(1437,968380033428209799),(1439,968380033428332691),(1441,76473561164692741804105885),(1443,76473708761179824573751496),(1445,9187564043223428407462),(1448,563003285842837578),(1449,916185041101089603360561643547),(1451,13356005721448725102666),(1452,136905372786864),(1453,157236269932566),(1454,106115489833113),(1457,7895909108658951888924),(1459,1040449725517127830),(1462,1540340479873966102),(1465,12618090910408166268950),(1469,1035925232752582790),(1470,139101174235293),(1471,576519579531337754),(1472,869282149592932502),(1475,711622073679855645),(1477,3514711),(1478,9298023770806375309376),(1481,118761685926023),(1482,13893189767),(1483,4722884447410435317786),(1487,12765664862997775466522),(1490,128656753656006),(1491,307044495029306091031446962228),(1492,9335137963375833579550),(1493,14161469587),(1494,136904701575337),(1495,1121523315976364201),(1501,1135044011537260713),(1502,14020088512500852293692),(1503,20268302374),(1504,1558298803491717149),(1506,136905573965977),(1507,16175169641),(1508,596758131740044746872449204366),(1509,1040450275608510671),(1510,414364154422599706),(1511,136905372827879),(1512,87971601760395),(1514,968387731553083438),(1515,157236673077279),(1516,1135039612953886924),(1517,896304297448423559),(1518,157235464626202),(1522,10469236763),(1523,10470252679),(1524,133602944999571),(1525,76171514199766513923948765),(1526,12282150963),(1528,113261912268854),(1529,19193880607),(1532,128657156333766),(1539,136903694917813),(1541,940873120095320660024565923891),(1542,8855486620551492485288),(1544,7158129430352400441490),(1546,33853944816845430664478764),(1547,1765472633627656232),(1551,87971600752663),(1554,103367400792108542938767439),(1556,544757697290793403921059741836),(1558,100617059221639),(1559,972895731106177177),(1560,1666456664415027250),(1562,12765628834750780792858),(1564,1089989871509602502),(1565,1085494518957547718),(1569,132506990485703),(1570,819754099772031030),(1571,307039356319764441765379588124),(1572,222108463186019),(1574,13825916982),(1575,127008761258150),(1576,157236001693727),(1577,9335174030106943537182),(1578,1139543211440201929),(1579,13208386729564038815782),(1580,16617195862012337906097594810427957266),(1583,118761684885527),(1586,16107618358),(1587,8560329705972183711912),(1588,127005875232903),(1590,139104932790485),(1592,1135012665723912256),(1593,9187505488733838868674),(1597,139104932921525),(1599,1612416766616059942),(1600,136905372663977),(1605,563003285842886721),(1606,87971601760283),(1607,136905506881717),(1611,1080992019110232241),(1612,133055471313042),(1615,1044962122311327951),(1617,129206509420683),(1618,131953609941046),(1623,921139219441970303187357958226),(1625,9187564043225576104141),(1627,6715331001493094449206),(1628,139104932790453),(1630,136905372786904),(1633,74960116147105199498666038),(1634,596757829582322774115442065575),(1636,14020102025498287898653),(1638,4722848403767928750127),(1639,15089733908563597942790),(1643,4722803382067185467421),(1646,8486322025257252274310),(1647,235851083079711),(1648,1044962122311000233),(1650,132506923409584),(1651,113812742463647),(1652,2089335797133173826439968242941962),(1653,1657391190910009447),(1654,7121294492848293650486),(1656,1049465169229701254),(1658,29058523178),(1660,1135035757279698987),(1663,16107421726),(1664,20268245039),(1665,1666395641519816759),(1667,1396179110161997846),(1668,139104395583661),(1670,788217355561738336),(1671,127005875363990),(1674,7932816107058786025568),(1675,7158124910807975280774),(1676,873796744135131270),(1677,968387731083485319),(1678,968361341193633882),(1683,1053938531213467790),(1684,968361891486474387),(1688,1040455773166624934),(1689,12953321533),(1690,69823804979453883109982342),(1691,73148498413213370851410054),(1694,8412526042313250930856),(1695,788217906391621767),(1696,810742502202261534),(1697,1878064273109434418),(1698,864790096045736000),(1702,113262583357504),(1703,13825998912),(1706,7969948318975294357650),(1707,16108003425),(1710,131951865110556),(1711,138548934877277),(1713,195),(1715,131955220553818),(1716,9150287705671201398812),(1717,1116976276981891161),(1718,1360225641635479599),(1720,15704342607),(1721,7932924197847889428614),(1722,1966286),(1723,544751652661609759083395711116),(1724,62266099893248066636038278),(1731,113259899002904),(1732,80273610948721),(1733,752189109372567687),(1734,139104395731049),(1735,128656685744225),(1736,1135043453593067613),(1741,824256600223375531),(1743,12064621012759039246370),(1744,1121528814205984944),(1746,113260301656094),(1747,136905372336297),(1749,1630362445917470767),(1750,1134993974026280990),(1751,1121523315976298665),(1756,128106460790951),(1757,136353804386393),(1759,5829855740962542395422),(1761,7896134288640320413774),(1766,139101174358189),(1768,96768768655499),(1773,8892199937224012447774),(1774,128104850071694),(1775,8597218683924583137414),(1776,1053956125949542538),(1778,127557711364185),(1779,52896666536813259746492494),(1781,113260167438364),(1782,1067481766359851174),(1785,623996742093032377854448730280),(1788,1085496714625130601),(1791,16175112368),(1795,824246703410618515),(1797,579425459516324627911827079302),(1799,113810930253963),(1802,8412539550912639918227),(1803,824246703410593945),(1804,139101174227101),(1808,106115020087453),(1809,136905574195431),(1811,113812943659143),(1813,932345739924988042),(1815,136904768463029),(1816,7121294487350735511648),(1817,1121523862846480534),(1821,100615985520787),(1827,9298023757610624966720),(1828,139104395591853),(1829,1058442681200779430),(1833,13825720350),(1834,118209782366361),(1838,124806650757288),(1839,74962256293718160435437736),(1840,1026919682631073959),(1843,1360219044565614639),(1844,106115489980585),(1849,1085495065290563751),(1851,127005875388591),(1856,1040449723704926367),(1857,1053941280395296874),(1859,8486430115490425069607),(1861,1121530463809020081),(1864,1053942371987087403),(1872,98967590600800),(1873,8633868956249298886791),(1877,1035926881885814886),(1879,139101174407328),(1881,1630433370859986986),(1886,1360215745762869295),(1887,11807051242935956619320),(1890,100063209406518),(1892,10552402388157576249399),(1895,100617394897011),(1897,123617129618052973334986786),(1898,7708226811946787259666526789664825),(1899,720663362091032723),(1903,1914089222441812010),(1904,932341891634380939),(1905,8523413693231168536719),(1906,14351864145615215878150),(1909,3911160149773885464603),(1910,238052656554040),(1911,1024065),(1912,932341340804661275),(1913,3383424),(1914,927840490828922977),(1915,8389140536),(1922,1085473625216540847),(1923,8892366571509669748870),(1926,921139219441970303187357696050),(1927,138554572243041),(1928,226507516026905),(1933,117269494126181939113377821),(1936,106114684543129),(1937,2028481147634597923328545819787298),(1939,1441222253865263145),(1942,4125806661722910743014263376384913609589063714),(1958,12618469225971206258775),(1965,123314123386405015691821122),(1967,133056410607785),(1968,1693423836756484184),(1970,963870381855465495),(1973,873798942822842502),(1979,8634004053787322966044),(1980,1135020364117450849),(1981,9150512902143969075257),(1983,9298275989428407902297),(1984,13651108582384393183287),(1987,1135035756072149085),(1990,1121529914053157045),(1991,14942272563556993163270),(1992,1139547611097522381),(2002,1396207701423751223),(2003,8633945489401927565418),(2009,94909975115782900746747951),(2012,1080992560945946667),(2013,157247075500156),(2022,9298122867041077305433),(2027,133053592035494),(2029,869298643206905946),(2031,1134993974026240030),(2033,100617461899411),(2037,138546786852891),(2046,1040450275608486038),(2054,711637467111555102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400177 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc0278dcd0035 0xf7c58f8434824b 0x6c03981a104be 0x4ee03c857d009e) (w 0x2040afca0d1ae9 0x138c09d807d048a 0x32e40ad859f0692 0x3ac17a857d0b52)) (q (w 0x6c7348029024a 0x684054898b009e 0x1e62d5807300f2 0x1cc4c58f210909) (w 0x87c10d80ea80fb 0xb3c169804f0036 0x94a054c07300f2 0x6c0548a2b0452))) (q (q (w 0x49603c85ab009e 0x26a405e89ed0909 0x4ee03980290e32 0x341c381827f0ae5) (w 0xc8420580a10ce2 0x167c1b284c3095e 0x9042c385b10146 0xe844c686531232)) (q (w 0x152c1e584a30602 0x151c2af813b00fa 0x123c119865114fa 0x16d40988daf01de) (w 0xc577865513d6 0x6c15985ab0b52 0x3ac16a8093009e 0xb3c16981250342)))) (q (q (q (w 0x28e054807300f2 0x13e44fc835503f5 0x17ac01781d703c6 0x59c13f8f0d0dfa) (w 0xeb40558a131a0e 0x1f405180bd064e 0xc042af813b1316 0x263453e854b0a8e)) (q (w 0x194448c8ae713d6 0xa457786530caa 0x24c2c382b30b62 0x123c11980a905aa) (w 0x6c0988daf01de 0x16a400185b5009e 0x4940d082d301d6 0x1cc2d58079059e))) (q (q (w 0x4940d08093044e 0xbe039807905aa 0xa451881a10975 0x289c017c02f00e6) (w 0xbc25f82f880f3 0x87c459407d80e6 0x13c00d807d0127 0x9203ec02f00e6)) (q (w 0x13c00d821f0052 0x87c03c8b5900e6 0x22cc039804f0036 0xbc4594025805e) (w 0x320412d85be8147 0x1e401782f30b42 0x13c00d80a3043e 0x337c32a40a980e6))))) (q (q (q (q (w 0x940e482330556 0x2a2075c02f0d32 0x28c507802503de 0x28e027801b00e6) (w 0xa45ac85ad1585 0x1e4039804f0036 0x6a054c02f1166 0xbc039804f0126)) (q (w 0x339456140a98152 0x28c0148c7316b2 0x13c00d84831bfe 0x3be03c802f00e6) (w 0xc8c0c8894f0ccd 0x2ac2ec83f71422 0x1f414e848516b2 0x2e2c07780bd01d6))) (q (q (w 0xacc11982ab0caa 0x6c014869905e6 0x1e40178073009e 0x28c20680250392) (w 0xbc45980a90006 0x1cc027801b0126 0xbe30e8025805e 0x1afa027c0250e39)) (q (w 0x1c546054073871e 0x9477989a30d82 0x7dc3898ade80f3 0x24e01282d680fb) (w 0xab2051c02505c9 0x392a054c1130576 0xaec09940eb8432 0x49663f85a481df)))) (q (q (q (w 0x90a09dcdbf0f39 0x8ec001418d8a82 0x7ee2bc800283df 0xa111c55d0005) (w 0x15042c04227892a 0x8ee2a085828453 0xa098c5410261 0x9424542418a9a)) (q (w 0x9162ba80028487 0x1662129c0250b2d 0x942c9425f804a 0xb5e0128594853b) (w 0xa172c3b50005 0x15041e142ef8772 0xc6e1dd80028623 0xa192c0250a65))) (q (q (w 0x8f400143278aee 0xd362a08ae2847b 0x1bba1a8c0250ed9 0x150461c436b804a) (w 0xeb601286808747 0x243a1dac0251de5 0x9426643b9804a 0xb2e01282ca8777)) (q (w 0x24421e1c0250e45 0x9436143d3804a 0x106601285d487cb 0xa222c0251089) (w 0x9449d447197d2 0x120e012872688ff 0xa3a242c5411611 0x1f44001428f804a)))))) (q (q (q (q (q (w 0x125601285888917 0x27c2253c5411a6d 0x943ea44ab8a82 0x12fe012891a8977) (w 0x3332266c02512f5 0x15045dd44dd804a 0x1386012898489bf 0x268a272c5cd0005)) (q (w 0x15043f744e7804a 0x13be01284ee8a57 0x5da299c9ff0005 0x944ef4177804a) (w 0x153e01285bc8a9b 0x27822adc0251ec1 0x9428b455d804a 0x149e01285268a2f))) (q (q (w 0x27d22b7c02513e5 0x947934575804a 0x11d601284748aef 0x280223bc02508ed) (w 0x945104579804a 0xdde2a083768b03 0x3f5a2c1c5411465 0x9466b45898a82)) (q (w 0x164e0128a5a8b1f 0x33222cac02514c1 0x150448e4597804a 0x16a601289808b33) (w 0x7322d6c5410c71 0x941ce41cd804a 0x10de2a08436873b 0x9a2d9c0250f91)))) (q (q (q (w 0x150414940278a82 0xd062a083408527 0x2222dac02514d5 0x15047af4089804a) (w 0x16f601287308b73 0xa2dfc0250d81 0x945cb44818902 0x17362a088be8b8f)) (q (w 0x1f322eacc8f0005 0x942e745d9804a 0x176e01289328b9f 0xf122efc6490005) (w 0x941b843c5804a 0x1406012850086e3 0xfaa2f0c0250c35 0x3e3400143eb804a))) (q (q (w 0x2462a080908bcb 0x5fa1e0c5410781 0x1504074417f804a 0x17e62a08c9881d3) (w 0xb82025c0250095 0x944de42e1804a 0x186e47980028c13 0xb9a30ec0251445)) (q (w 0x941de42e7804a 0x18be0128b7e877b 0x23920b8c02502e1 0x9422c4631804a) (w 0x18d6012891e88b3 0xa0fcc02503f1 0x944cc42bf857e 0x76012801c8c73))))) (q (q (q (q (w 0xa31ecaed0005 0x9403145578aae 0x150443d40638a82 0x19060128b308a83) (w 0xa28cc0250a31 0x9476a41fd83fa 0x95601282548c87 0x126a1e4c0250791)) (q (w 0x1f40014025804a 0x1f654a88228007 0x3954067842d0679 0x1f140c6433d93da) (w 0x37e4451449b9972 0x246445284bf0966 0xf6c20c83970646 0x6441068e15139e))) (q (q (w 0x9e42cc8bab1142 0x17c44f8d0f08e2 0x269c06881ff1376 0x552322c05900a6) (w 0x191632280d11c76 0xf0a324c0591675 0x7242e74651931a 0x199e32d82ea8ca7)) (q (w 0xf7c0968259013d 0xc6c202808701ea 0x27e6b987a6810f 0x115c16284ef055d) (w 0x2b5c3d740f58216 0x14c0ee8cdc825b 0x47450443df800e 0x13be32887e688af)))) (q (q (q (w 0x3b7a328c3711001 0x21b4337c419091e 0x22b427a468190d6 0x1a4e20c8ae706e2) (w 0x1a6644584151131 0x1a4e0e485090d25 0xa410f8f071ba1 0x1a4c340469d800e)) (q (w 0x1a4e28481c909fe 0x16822e6c5cd061d 0x170e27f8af90b86 0x10440578c590759) (w 0x170c50488d30f2e 0x120c04e840d0142 0x22c41ed83231126 0x78c02281e10f8e))) (q (q (w 0x13fc1f28b8b03e2 0xeb62d98796815f 0xa143b88e191055 0x1d2c2e78d070216) (w 0xeb42b280c9101e 0x224c57c83410142 0x1141658647015e 0x78c0f08007001e)) (q (w 0x14243408693118a 0x2be0f884ff0392 0xeb627f8d7110d9 0x2be2208ce730979) (w 0x283c0f0448389fe 0x120c2e584ff03e2 0x20841b8881c8907 0xeb40e485090906))))))) (q (q (q (q (q (q (w 0x37b429a84bc8907 0x191c14387e6897b 0xdc41658899100a 0x20047bd84ee8b87) (w 0x72428484830b86 0x12f40d58191075a 0x13fc0f881e10262 0x12f41048b59015e)) (q (w 0x7c40f080af0262 0x2262057cd7509fe 0x3ddc220420986e2 0x7bc6cd43ad92ee) (w 0x9240fe85ed1be6 0x14a40f081e30952 0x7be0f884ff08d6 0x226c34e87071041))) (q (q (w 0x28420483da8907 0x97c1368761081a 0x130c0c88db90d76 0x12b420884bd0926) (w 0x2b9c27a848d0906 0x106432d87090c8e 0x224c40283b50596 0x724284883d111a)) (q (w 0xd9429481e103c6 0x11ac27f81f1151a 0x203a208c0af03de 0x355411144838ca2) (w 0x9a4136822b0142 0x191c2af840d0906 0x3c16582d704be 0x37440c88db9096e)))) (q (q (q (w 0x72428484c30a6a 0xc640f1852903c2 0x13fc0f8846b151a 0x1c2420880af03de) (w 0x21d4383881c85af 0x87c249cebf06e2 0x142432d82d70a7a 0x11ac29481e10392)) (q (w 0x104405781f109fe 0x199424942d7876a 0x104416b869d0596 0x7840f181c90a12) (w 0x11ac0f884ff0a52 0xdc441542d7815e 0xdc42624105820a 0xdc435183ac86e3))) (q (q (w 0x96c16682230742 0x33c42f684b71e0a 0x14246e8853d038e 0x1c29481e10392) (w 0xacc0f884ff03c6 0xf9435082cb0c02 0x283c10f80af08d6 0x14242418287020a)) (q (w 0x7c429481e10392 0xb5c0f7846b09fe 0x4ac2ba4105815e 0x283c35c82f10566) (w 0x1d0434e821f09ae 0x2014143828d1042 0x12a416b81ef020a 0x14a40f081e30392))))) (q (q (q (q (w 0x13fc0f880af08d6 0x21cc10488d2820b 0x13fc0e48509020a 0x1794388861a820b) (w 0x5842f285ec83df 0x7c4294810503c2 0x82627f80af08d6 0x8240db8e8b1bd9)) (q (w 0x7bc0fd81e3000e 0x4140f081610bda 0x2bc0f8846b0a52 0x13fc07840af89fe) (w 0x36aa057c0af03e2 0x3c63ca879714aa 0x8bc37b825105c1 0x1dda082c2cb0c02))) (q (q (w 0x222a0f0c8a91782 0x256400d41f1926e 0x7160e281c68413 0xf920e3c1850fc9) (w 0xc8423e825b9716 0x10342d581310982 0xb3623581f107b6 0x16ac1a481c509c5)) (q (w 0x18c1198a46838b 0x157c2be8ecf099a 0x18e23583a90b56 0x18dc16bc5ab1d79) (w 0x6c0c28ecf0596 0x167c1a481c509c6 0xf6c0f882cd00c6 0x325c0de406388d6)))) (q (q (q (w 0x3a20c2c2f505f2 0x20320dec7fb0466 0x3b3a166c74912fe 0x2042178c46b038e) (w 0xb341cf88cf079e 0x201a166c3c314fa 0x6f416689971a06 0x10b42af83c314fa)) (q (w 0x16ac23582f100c6 0x71416b801a859b 0xb2c31b82cd0b3e 0x176c3a642cd85e2) (w 0x35740ac8917073e 0xb5e0f8835108a2 0x42c0e2862f0035 0x38642af87690b3e))) (q (q (w 0x228c4cb81f90a8e 0x31940f8823305ae 0x16ac1e18a7d081a 0xbc4166818508d6) (w 0x616031842d0852 0x18c0c28d311ae9 0x18e2d5846b0262 0x171a0c2c2330c5d)) (q (w 0x114440241c58216 0x1d6c403840d06a2 0x2d6410f850483f3 0x84e2308212859b) (w 0x201216bc2b30bc5 0x96c5b942f18c62 0x446088813e86e3 0x178a1d6ceef102d)))))) (q (q (q (q (q (w 0x16a21e7c6730ac6 0x7cc16d44118b16 0xb6e77b881683e7 0x205a241c2f10f01) (w 0x23ac40b449388d6 0xaaa254c46b13f6 0x4042c0403b8076 0xd242e485d0896f)) (q (w 0xd342928b4305b2 0x52c45043498312 0x131629287ea897b 0x60c6d082190bfd) (w 0x6c24b8876899b 0x173410c84c3017a 0x14ec29b870d14fa 0xe0426683c3135e))) (q (q (w 0x15ec09884c50136 0x9842e885ab0abe 0x131616c852508d6 0x133626285c50b41) (w 0x11a2271c3511085 0x133420684e3135e 0x14940c584c50892 0x174422484e2898b)) (q (w 0x6242068349069a 0x131416c85ab0a4a 0x1e1c2228de68693 0x293c0d8847b0752) (w 0x20fc154885b0efa 0x341828013002e 0x310c61d400d84c2 0x112400684688363)))) (q (q (q (w 0x4c40d883490316 0x3629284c50b56 0x16cc5878c2f131d 0x284119826106d6) (w 0x8cc143836a8317 0x1014050818b1042 0x10545e3829c8317 0x3fa0d8c6f30e12)) (q (w 0x6c43c7874302ae 0x125c37d89310aa6 0xf8c2af83490c6a 0x174426281890452) (w 0x6c629282d9001a 0x22dc0d8845f1041 0xb6400685d10abe 0x62c05e41b18a4a))) (q (q (w 0xd2445b82610362 0x13140c4822907ae 0x149416c800d0ba2 0x1e746178b0e8317) (w 0x101405085b306d6 0xa761d482e08363 0x226411981b1017a 0x157c11483d70316)) (q (w 0x624130800d0ba2 0x131416c88b70a4a 0x52c465400d8692 0x22240a588288313) (w 0x199431b86390312 0x34684801b0596 0x131413085ab116e 0x33d4165400d88d6))))) (q (q (q (q (w 0x62e012801a8313 0x76477041b18432 0x6c60d88e4883b3 0x20ac08582b90b01) (w 0x22dc00688930ee2 0x360d885ab08d6 0x1c0436882631e19 0x9f414186210bee)) (q (w 0x7b60f688208363 0x1dda114c9c51115 0xae45e642638afe 0x3452154c2330216) (w 0xb3c750430581a6 0x19843768324859f 0x25bc38743498bce 0x1d5c402434d86f2))) (q (q (w 0x311a1bcc40d100e 0x203439f8c25074a 0x4c428187fd1012 0xe041c988110b56) (w 0x201c0fc8123081a 0x31cc05e842f06da 0xe4e40b880b0ffe 0x31141f1c57d1c45)) (q (w 0x134c098818119c2 0x205c2d58b5903ee 0x6064038ca506f2 0x6042d5880b03c9) (w 0xde440b83931002 0x272c403840d06a2 0xea449e41818786 0x267c106851a8727)))) (q (q (q (w 0x24946988a1b06ea 0x12b44008393017a 0x2024232866b072a 0xf0c4e581310ffa) (w 0xdd6206880706a2 0x202414b8291079d 0x113422587fd0f4a 0x60440a83b50cb6)) (q (w 0x2014206880706a2 0x10441dc43cf8ff6 0x20543fd83cf0b2a 0x7e470c840d0302) (w 0x20144038757102e 0x15ca0c0c483081a 0x4542a484e704a2 0x2fcc05d4115846a))) (q (q (w 0x21f43818605022a 0x11f4225801f0ce2 0x272c1a883710752 0xf944f583c314fa) (w 0x10d42c380e7100a 0x202420680bd07d2 0xc6418a88070ffa 0xdd200fc18106ca)) (q (w 0xe7c4088b470b56 0x60418a88071016 0x29f421c87a08177 0xd441e183c50896) (w 0x203c3fe8809148e 0x4544cf8bf0822b 0x16ac3ed81311d22 0x2ec2c3881706ca)))))))) (q (q (q (q (q (q (q (w 0x205c403840d100a 0x7e1bc801f0302 0x120c4038d1b17e1 0xffc67340bb803e) (w 0xe544c1880102aa 0x32dc00f81ff100e 0x2ee0fc84830176 0x260c0288cb702a9)) (q (w 0x10d40ab85a71a7e 0xc5440381f90176 0x120c0ff81810632 0x45c2e7401f803e) (w 0x2ee6ee818e80a3 0x1d0c3a084510389 0x29f41e141158e56 0x71615b8f2c8303))) (q (q (w 0x2f020fcc58f0ee5 0x1dcc40888030fe2 0xdd66e18864862b 0x19ea1bcc2990b51) (w 0xa1c05143b98752 0x61e0c383e4879f 0xfa619a85030861 0x10465248b191065)) (q (w 0x16042e385b705c1 0xf4a21ac2330752 0x2e9222fcb0d13d2 0x23c46ab447b8642) (w 0x1316285866e88fb 0x30b2266c273008d 0x3bbc3ec40dd81ba 0x11f623e889e89c7)))) (q (q (q (w 0x2482277cd330b01 0x8c03f86a90086 0x8140ca8a5089ff 0x13c0f389b1049a) (w 0x62407384190b52 0x1e5402384ff01c2 0x8c3bd879104c2 0x1e0c03f8a570036)) (q (w 0x6ec6cf40e18052 0x814010832b03ce 0x26c412683f90406 0x10642d4804f1396) (w 0x1dec3c883a10786 0x1e2c25680290f06 0x384492801b0142 0x295c1c086a90086))) (q (q (w 0xfe2010c07f0046 0x841e189cb128a 0x1e2c1d080a10f1e 0x1004010838c8047) (w 0xe1a010c0230f1e 0x8e23e832f125a 0x3865ad81130d35 0x840c4c0a1005d)) (q (w 0xcae18b87288043 0x8403f8a8f01c9 0x13fe38b88e0865f 0xff403f802108dd) (w 0x328c354446f865e 0x28423780cd005e 0x336197840100fe 0x29f41d08a5515b9))))) (q (q (q (q (w 0x1c2c354446f8786 0x1e5423782e50046 0x10041fe807f0612 0x843c080cd065e) (w 0x10041fe83090712 0xe32010c189065e 0x36c1ed40cd8292 0xcac1df41898042)) (q (w 0x1fc184805f1a2e 0xb9601080db01ae 0x2bec7e686970e6d 0xb5c58a432b882e) (w 0x1aac1218a75026a 0xfcc34a868b0cca 0xf41ec846b0656 0xc8418883bf07aa))) (q (q (w 0x2841c6892f0716 0x62406380290742 0x1fc06d80550036 0x4d61728021068a) (w 0x22ac27b86d31575 0xc441a5846b110e 0xa441180550716 0x6c03f80db03a6)) (q (w 0xd1409a88a305ca 0x35c03f8ab90042 0x346413a41358042 0x8406b81370612) (w 0x36ec2448990826f 0xc5c1f98fcd0686 0xc441df832108d6 0xe8432d868b071a)))) (q (q (q (w 0xf646bb427580aa 0xefc1ea8151007a 0xacc02a892f0716 0x28401482750bc6) (w 0x4dc09a8189018e 0x4d603f802101b6 0x20842358e470c81 0xa41d0834b0622)) (q (w 0x15409a87370716 0x31c014807f026e 0x4d60c4802101b6 0x4de1d080a1030d) (w 0x26dc1c683210312 0x1fc1c080d7026a 0x2a3c07141358042 0x2692071c13500fe))) (q (q (w 0x34742d5815196a2 0x9d618c83be8313 0x100418480230609 0x33401040238042) (w 0x54468e40cd8802 0x8406c807f0742 0x54406684ea82a3 0xe8c1a5846b0046)) (q (w 0x8407183fd0802 0x8e071840117f2 0x8c1b081890609 0x1fc1d080e301b2) (w 0x82a011c34b0042 0x8c064807f0622 0x11ec0c340cd8042 0x4d405e80a10742)))))) (q (q (q (q (q (w 0x8401180c904ea 0x169a010c0cd00fe 0xc8409b402382ae 0x1fe09a8401017a) (w 0xe1a066c1d30b79 0x2552010c02100fe 0x383c66e407f80aa 0xa402b8acd1796)) (q (w 0x1bd2071c021000e 0xbc3ca87810336 0xa409ac3c3131a 0x82c3888222826f) (w 0xa411f813702a3 0x17f407f80950b0a 0x2d7416a82d10022 0x6c0ae80a10c56))) (q (q (w 0x845e580df01c6 0x11f4014800701ca 0xffc4b0842a812b 0x37c0728013012a) (w 0x35d423e8029000e 0x38e23e895e812b 0x5744c440e596ba 0x1c06f809501ca)) (q (w 0x51469e40958052 0x11f418f40df88fa 0x3fe23e842a81cb 0x5209bc47d17d5) (w 0x11f4008401588fa 0x51623e8c728023 0x11a20c4c47d085d 0x11f45e4422388fa)))) (q (q (q (w 0x63e23e818e847f 0x1a3a0f2c47d03c9 0x11f4730427588fa 0xb5e23e85ae85a3) (w 0x2b7a172c47d0961 0x11f40fe430988fa 0xe23e800283fb 0x2ea188c47d0699)) (q (w 0x3d444540bb88fa 0x228c10f818a862f 0x17ac15e8f1a863f 0x8cc08481071246) (w 0x41e0c98199030a 0x1eec18b88ab08d6 0xa4403889d1082 0x2ac48541098036))) (q (q (w 0x228c0848a9c8327 0x1c541f286a10036 0xb2c3008637076a 0xaf60ac82f88213) (w 0xc5a084c1090ed2 0xb2c35087150c02 0xc5e45583e5076a 0x2ac11580870179)) (q (w 0xacc1f6826d04d2 0x14f426983d0810f 0x26340438ad11b4e 0x51c4d383c30596) (w 0x64475180530292 0xa4403820f0422 0x1ae43a182f305f2 0x6da029c31f0212))))) (q (q (q (q (w 0x21e0148da716b2 0x18fc4cd8229055d 0x6440438ad104da 0x1a446e88041158e) (w 0x14c0e481e3000e 0xbe415e8029100e 0xc7c17982b30212 0x10416983168083)) (q (w 0xc7c15e876905e6 0x31469340419146 0xa440383c3131a 0x14c68688a480a7) (w 0x10454940538082 0x14e029897d010f 0x14c0ac83170ed1 0x3e9469340539146))) (q (q (w 0xdac1e18ac7131a 0xa4403846b0466 0x14e043805300be 0xb3a043c04115a5) (w 0x373417c82f50436 0x39a40a18aea818b 0xe346dc859e8213 0x3a8465c857d00c6)) (q (w 0x21c43289bb0212 0x314568846b0466 0x373402082cb0c02 0x14c014880703fe) (w 0xb1422f88a480c7 0x22ac4518a750082 0x21e0ac876900c6 0x1c5417a82b30c85)))) (q (q (q (w 0x229444383b50dd2 0x22a404380631156 0x38ba029c04100a6 0x85c1928ea10986) (w 0x14c17c82f50436 0x229444383b50dd2 0x14e03180870082 0xbe417a821b1c61)) (q (w 0x29d41de40638cf2 0xbd4031888b0566 0x228c02980c51156 0x21e05b802e80c7) (w 0x1d0c4b68b250ed1 0xf944f5802f014a 0x1e3c014880705be 0x1e7a029c05300c6))) (q (q (w 0x2b943c740638b56 0x6c0e983c4818b 0x2ada084c30305fe 0x2640a1c21f00be) (w 0x847fe409984c2 0x22c41e41479796 0x2c1418082ff0f0a 0x26604c81499072)) (q (w 0x20d4107c7b107c9 0xbfc17e81090132 0xbfc17e820e8133 0x5140a3420f906a) (w 0xae43af42119966 0x54c080815715de 0x1e1439c805f141a 0x27dc05080b70156))))))) (q (q (q (q (q (q (w 0x1bec37c86011716 0xc0418182330a96 0x103400188588437 0x210441e858f082a) (w 0x349c0ab81a50ebe 0x2ac50681530e72 0x86c27483010142 0x42402f80991032)) (q (w 0x111c41e41a5841e 0x9a618082ff0202 0x55c14385d90ebd 0x20640798cbd10b2) (w 0x83c084897d0132 0x2ad41428b0a81e7 0x283407981df0e72 0x19943238a1504d2))) (q (q (w 0x6944fb86950d1a 0x2064274826100be 0xf9c10781090132 0x1c6415280a281e7) (w 0x2172051c81911f2 0x216426984e51576 0x24c432380a3050e 0x2dc4fb86950cca)) (q (w 0x206410d80f30f0a 0x52410781090132 0x37a04cc20f0212 0x28e10f87c10c56) (w 0x37e180830315b9 0x264079c20b1099 0xc0417f8a668293 0x11042278840834b)))) (q (q (q (w 0x1a842d5885d107a 0xc0417f80df0df2 0x2660a48099109a 0x6942238ef10f09) (w 0x37e0c080de8293 0xbfc0a441818416 0x2bc1e841498602 0x2a7c27941df8a76)) (q (w 0x10643868ae7095e 0xc0c17f82fd0786 0x213404c8849041f 0x11ac42e40998302) (w 0x1064573821b96ae 0x1a84050814884d3 0xc0417e83e5030e 0x604134884c84db))) (q (q (w 0x214418182ff01be 0x22c3c240998132 0xbf412d83f081bf 0xbfc10d41818602) (w 0xf1210dc84d0606 0x82c426830305fe 0x82c42687df03a6 0x2643fe81fd04b7)) (q (w 0x212410780f284d3 0x103412a40f384d2 0x9560638276841f 0x20e441e826d04b5) (w 0x15406f425b906a 0x20d441e830105fe 0x4044ad878481bf 0x1b6c3508447034a))))) (q (q (q (q (w 0x74c17d84f901be 0xbfc105884d057e 0x96c41e83010606 0x20d404c87fd1512) (w 0x1d7c15c81b881bf 0x52422b81010d42 0xa440c80db0aca 0x1ff412d8835107a)) (q (w 0x86c42841498132 0x1a7c57383cd01e6 0x20f40a48785034a 0xbec06f87df106a) (w 0x2643fe8a89057e 0x21441cb825b106a 0x350c1e940df81e6 0x3ce06f83010606))) (q (q (w 0x69613b81498456 0x60420b8739018e 0x6920c0c0990ffa 0x1ff40c0883901b6) (w 0x21620c0c8410132 0x10342af85610b42 0x217422785b51226 0xc0418182ff0b56)) (q (w 0x37e41e884101be 0x2840c0802f0f09 0x8ac386894a8303 0x21240c080f30786) (w 0x2643fe830305fa 0x7fc084884c81e7 0x52473b40df81be 0x37c3ef80990ffa)))) (q (q (q (w 0x18ec1b8409981e6 0x2cac1e240df85c2 0xe8420340f389d2 0x426257854b0642) (w 0x36606c80d31349 0x3c3a0a4c18303b5 0x6964d681818eae 0x2e9a0edc889102d)) (q (w 0x86e04c844d0896 0x46c00780091af1 0x11446b3425b81a2 0xebc173426986a2) (w 0x9b61da865b0bce 0x21fa157c46b1f0d 0xb142eb42bd9646 0x2b423242cf88c2))) (q (q (w 0xf941a889eb0222 0x17bc19641118132 0xbc34180b30706 0x3b3a169c09907ca) (w 0x270433342df8f46 0xbee2ae88c685f3 0xbf60a3842d06ed 0x9bc545819f0be5)) (q (w 0xbfe04c80b711f2 0x16a2180caa30831 0x57a181c82d050a 0xb24791415f817e) (w 0x178c2bb824304fa 0x1f2c32d86ab05d6 0x24e41da8099116a 0x27f40ab8773114a)))))) (q (q (q (q (q (w 0x204405f8b81105a 0x200c2f142c99106 0x53218bc82d02ae 0xed432d831700ca) (w 0x2fc5c0800f0012 0x3ff417d406582be 0xbee408801b017e 0x1ac41218a811271)) (q (w 0x22941d782eb0cc6 0x19417d840d085a 0x2e0441682c902be 0x200c4814065817e) (w 0x57e49c882d081a 0x57c7fe89750399 0x236a0afc8a50012 0x8f41d4849b025a))) (q (q (w 0xb2644a82770456 0x229449c823706a1 0x10341d481f885f7 0xbec13b82c9047a) (w 0x2e0444a815f1106 0x18b449c8773017e 0x1966ba8065114a 0x22920afc0bf166a)) (q (w 0xb26032811b1272 0x10d42ba820b1f71 0xbee1628101112a 0x6a096c3a90259) (w 0x17041a842fb85f6 0x12ec2de85bf0ade 0x22d43d9805f0036 0x120218bc8c70702)))) (q (q (q (w 0x1dcc44a840d0552 0x240c41688831022 0x225418b882d1006 0x229416487730202) (w 0x220c03283ab0236 0xc52154c15f1022 0xd2c01b43158752 0x11ac46d82fb1592)) (q (w 0x40444a882d062a 0x46c15488110ee6 0xde032815f114a 0xbec46d85c708d5) (w 0xaa401b815b00f6 0x46c3b98101112a 0xb240af881100ca 0x9a420680f8806f))) (q (q (w 0x2fc0ad88a50ee6 0xdc032811b00ea 0xdc3da882c806f 0x19408d8773114a) (w 0x19649c8242806f 0xea445289cd03f1 0x1d601b88951106 0x30c207cc28505d5)) (q (w 0x57e5b38d350742 0x20b459f80651149 0x1f9c137828501da 0x2400d815f115e) (w 0x1aac11980370e9a 0x2a6c1658647076a 0x33720afc81107a6 0x17c58281010ca6))))) (q (q (q (q (w 0x24408815f141a 0x57c0078e2a82bf 0x7e4198801a83f3 0x74451f415f82be) (w 0x16f413784b50396 0x24fc457828904fe 0x8ac0408a0d0036 0x231c01b874d00ce)) (q (w 0x191c408840b0642 0xafc20c89190596 0x7e60af831b16ce 0x914452875711b5) (w 0x5442af817111b2 0x103401b874d03f2 0x2d9c15f88110902 0x57e44a815f0636))) (q (q (w 0x200c0858bed09cd 0x6a0b8c0290ee6 0x5c408d8a0d0c0e 0x233a0b8c8950596) (w 0x11ac10588db01ea 0xb2c300871500ea 0xed43b983e50d42 0xc0a03ac89502be)) (q (w 0x1d408d814f02b2 0xdc3a681711022 0x3e607c874c80eb 0x20b470c81a51149) (w 0x22541da865b01f2 0x1d4068881101a6 0x273403240f9806e 0x1aac01b80f9114a)))) (q (q (q (w 0x276c03a80d3076a 0x1d60cd8192806f 0x3e604c801d0035 0x90c1b9824b0435) (w 0x184c47e86ab04a6 0x57e09e8a190c2e 0x17ca002c0990009 0x26462341718132)) (q (w 0x69604c866c8327 0x21f20fcc0990ce1 0x26433942458132 0x9a604c86248497) (w 0x1252154c0990bd5 0x26466742c98132 0xc0e04c8ce885f7 0x2b218ac0991829))) (q (q (w 0x26477240ad8132 0xc7e04c8516862f 0x2bfa195c0991f1d 0x26447f432d8132) (w 0xd3604c8422865f 0x189a1b0c0991eb5 0x26422c436b8132 0x7604c801c8707)) (q (w 0x41a1c4c09908c9 0x15c36640998132 0xe5e0148cec820f 0xb5a04ac00f0129) (w 0x3c09742d78342 0x51c2fc8b66825f 0x8d611a862e8747 0x4fc2f182a70405))))))))) (q (q (q (q (q (q (q (q (w 0xb2c4f586650c6e 0x60c0db43ab9392 0x6de2c087fa8307 0x234a1d7c411009d) (w 0x2354407882b0eb2 0x22ac2cb8768877b 0xb142ba43bf910e 0xf56748875b102e)) (q (w 0x10421ecc1ab1695 0x20cc02783ed823a 0x7fc3908a1c87e3 0x217c60843f187e2) (w 0xfc61f88045001e 0x23821f9cfeb027d 0x10621fec75306f2 0x2aa415643ff9366))) (q (q (w 0xd561aa8a728803 0x101e15580310559 0xc2a211c2a90be1 0x1ec185442b9b16) (w 0x2972217c6ad094a 0x60c55a44419a7e 0x8cc408418383c6 0x1166687801a888f)) (q (w 0x195457782b305e5 0x3bbc43a427b84f6 0x1196318888a85e7 0x11a63a183791151) (w 0x1fc1828acf134d 0xa34483407f9a52 0x241c3068d06860b 0x11ee01288a288df)))) (q (q (q (w 0x102e20485f90815 0x51a23ecab50035 0x11cc0724489881a 0x4ac2c044739416) (w 0x126e1938150892b 0x3a0a258c55d0035 0xa44078eaf001a 0x233c7c3815b1312)) (q (w 0xbd225ac351073e 0x3c841108e83069e 0x12d4206815b1312 0xf1c32e42219256) (w 0x13841b786a1069a 0x39c458875707ca 0x224c15782210f2e 0x161c1f3853311aa))) (q (q (w 0x39e4f6855f085a 0xd362f08c5f0b7d 0x242400c80950ee1 0x10145c980a10186) (w 0x27ac11982e10742 0x27b42af80e707ca 0x1e5c014880f085a 0x25400c40e78442)) (q (w 0x662028b930186 0xe845588b7d11a9 0xf4c54d815d0032 0x1dc4014880f0466) (w 0x24c41108797164a 0x6607388d30596 0x25610f8cc51555 0x28c3b8810304f5))))) (q (q (q (q (w 0x1e5c014880f043e 0x19f41ad40c38442 0x43c16980b3000a 0x24c2938111021a) (w 0x1f1c061899f10da 0x1e5c014880f1162 0x103409883e70442 0x213c00c80ff06ca)) (q (w 0xbf45124005895a 0x160028131119e 0x1446280c30961 0x164958029101e) (w 0x14ea00ccf8706a1 0x11ac00c40af815e 0x142354019800a 0x3e1c089834c800b))) (q (q (w 0x6420680051126 0x16ca002c2210f2e 0x203c0028881016e 0x224c11087970052) (w 0xa3453c8594800b 0xa440787571f4e 0x233c44980050e96 0x661cf88cf043e)) (q (w 0x14c410f80691f4d 0x1d2c00c84211256 0xabc1214019800a 0x2940a086130d56) (w 0x267c098863d0f2e 0xa44078147081a 0x1a600c80050e96 0x161c2d8839f1f4d)))) (q (q (q (w 0x100c19081248187 0x3bac5a840e78042 0x39c20283a10b7e 0x3e1c3ab840d083a) (w 0xf0c38680c311aa 0x143a588b11126 0x1a4462819b0702 0xa440780190036)) (q (w 0x23a42698ebc80d3 0xe1c1cf88cf0342 0x2e2c31b8aa70642 0x1d2c40783e50596) (w 0xa444080190036 0x9aa00cc00500d2 0x646c740698c8e 0x38c08e812e8033))) (q (q (w 0x1d5c46a40c382b2 0x234c210815916fa 0x38e002874b0032 0xd4c089823302bd) (w 0x22c40718797014a 0x1084014880f051a 0x143a5801911a6 0xd42071c8930ee2)) (q (w 0x234c210889308a2 0x143a580e30032 0xc401983c4800b 0xc60dd82068033) (w 0x119a019c2190035 0x1a9414a87070bb2 0x92c0d2828f0bee 0x19d430983690cb6)))))) (q (q (q (q (q (w 0x38605380e116b6 0x38430982b712a5 0x22743dd882316b6 0x3c42070c78f014e) (w 0x29c4b240e38d16 0xea42278674814f 0xe4c335838881cf 0x40e1f283511716)) (q (w 0x2fc2088c6850489 0xe5409041258052 0xdc42b68862825f 0xa410b81488283) (w 0x6960b0801a82bf 0x222a10bc7570ea5 0xcac2b742198226 0x3e0424886bb03f2))) (q (q (w 0x12da110c3d31536 0x16e472f42458566 0x97c48687e684d7 0x10543ab428f8986) (w 0xabe4948782852b 0x81a169ceef1135 0xd3e0b4820782ce 0x16721a9c02918c9)) (q (w 0x29d41df435b8752 0xda63da877686cb 0x2f21c4c2bb0a9d 0xe243cf4393810e) (w 0xefe2ad88bc8713 0xf1e04983950431 0x1d046b582990cbd 0x6d404943e79132)))) (q (q (q (w 0x12241ed41b58272 0x6ac5388a428807 0x272c7a6838688cf 0x2fcc04586170696) (w 0x5e460b408b8752 0x112c226821b04d2 0x22ac129825f0486 0x5e646088e109fe)) (q (w 0x119c02b82df0f71 0x86e0d585ab04e6 0x94e26081911539 0x22343db821b01f1) (w 0xf1c31888631042 0x18c441082d308d6 0x10340c8828e81f3 0x86e0a38d31193e))) (q (q (w 0x86c1ed82f911f1 0xf1c43185ab0262 0x8cc4108899050e 0x86e31880f9100a) (w 0x21a432f84891ec9 0x218c10d889b0576 0x3e44028287078e 0x11ac31888211132)) (q (w 0x86c77b889a8437 0x226407c8805050e 0xf6a07cc6311042 0x86e2068415028e) (w 0x97e24f84a10649 0x41a134c63103e1 0xeac00d410780ba 0x76e77781da851f))))) (q (q (q (q (w 0x23820f4c1e90629 0x9ac00d42d39dde 0x106c2b0831e84d7 0xc564e1804e85f3) (w 0xe44125841b0705 0xe0e0e782aa8497 0x23521c3cc5107b5 0xb7c7b543ab9dde)) (q (w 0x721e3c1ab05bf 0x21c1ed444d8f8e 0x12267778d6c88cf 0x236a24fc2cb0c6e) (w 0x30b400d44a19dde 0xf944f586108963 0x12de06e8046896b 0x271c04480830681))) (q (q (w 0xe5410c8bdc8977 0x6d61f289eb036a 0x3782270c6311131 0x1396003833303ea) (w 0x13840238273051d 0x120c2d581b501f2 0x1382147c13908ca 0x11a147c28f1112)) (q (w 0x106c18f44838e3e 0xed438a844f0eae 0xf944f583f289c3 0xa3c273ceef07e7) (w 0x73c28884f4851f 0x1336266801a89d7 0x3c32279ceef1e1d 0x17dc37287050546)))) (q (q (q (w 0xf0c53e82b5056e 0x3c34152813e8547 0xad415b85f70e0a 0xf0c53e83e513d6) (w 0x33ac0f58486854b 0x16a40f5c291052e 0xa5e1da86e90523 0x1d1439781eb0e91)) (q (w 0x6f20f5c2990e9a 0x14042c683db096e 0x6f61da86ab06a2 0x20da148c2911405) (w 0x20da199c0470666 0xd1e28e896f068e 0x1d5a139c2730035 0xca41c54487881a))) (q (q (w 0x10341a643298a5e 0xdca1a6c44f0eae 0x28543558443083e 0x4fc22786150c26) (w 0x174241413f8142 0xa3c25c441f808e 0x147c0a28cbc851f 0xe2221c6c5179e)) (q (w 0xc440c4852b04ba 0xacc20885a51c46 0x7dc5e7851f009e 0x1b14269813912de) (w 0x1ac0724039851e 0x13647c886c5028a 0x4c41f48af9051e 0x1baa01cc28f0072))))))) (q (q (q (q (q (q (w 0x1ae53a84111206 0x6a001cc810005 0xc24614816100d6 0x7dc0b185df02e6) (w 0x2f6418c837d026e 0x1034269846b0416 0x90419a406b8006 0xc035842d1c46)) (q (w 0x11ac105813909aa 0xe66ba8039051e 0x236c40882bb0b01 0xaec0bf406b8f7a) (w 0x5ce0fb82d0826f 0x32f20bfc4290861 0x250c466425d803e 0x1f1c4e887d68623))) (q (q (w 0xbca0b6c16902da 0x3d43b142f3872a 0x85c3a1433590da 0x85e206842d01ee) (w 0xdf60148125100d 0x36aa214c02905e1 0xbf2218c8ab05da 0x152c07b848d0146)) (q (w 0xe8401482330c62 0xf0c53e80a116ce 0xf6c1f289eb1326 0x3c03081b5016e) (w 0x286c09c83a30526 0x6d405080b707b6 0x2d72030c429005e 0xc9c5e24293872e)))) (q (q (q (w 0xf6c0438428872f 0x2a1c3fc801a8853 0x10c31887b90c66 0x14492831b0696) (w 0x2841058a1b16ce 0x1841e9802f15e2 0x10e23281b50852 0x2262030c5ab102d)) (q (w 0xc6e2a3889b0ac2 0x1584146845b03a9 0x10a644c87411136 0xcd222dc0a317c9) (w 0xcd64f48a151336 0xb3601481310599 0x201c40280e7102d 0x846362821081cf))) (q (q (w 0x108a002c0051145 0x4240378251098e 0x1c34156854b0a8e 0xb2c30083c314fa) (w 0xf2c1d841098142 0x442232c54b0a8e 0xbfc58683b108ba 0x152c27582a70796)) (q (w 0x8cc24784c512ae 0xf0c53e898d0e2a 0x43408783d315e2 0xed4089888d0f6e) (w 0x22441a688cc821f 0x85c26489268223 0x94408485f1081a 0x75c2a380ad0946))))) (q (q (q (q (w 0x8cc2e7848f03ce 0xf0c53e870d0b02 0x2b62f080a50166 0x1a24232855d0921) (w 0x4261a782fb0d7a 0x3de014845b01ed 0x24c1348113005e 0x18dc75e801a83af)) (q (w 0x75c02180290596 0x283c0b08fda83af 0x2f9405188c30852 0x75c134811301ee) (w 0x9ea07bc1d70416 0x82c07b8269043e 0xa44fd40f783ae 0x4fc40b416181ee))) (q (q (w 0x150c158413f8052 0x266c4f48035063e 0xe6c30a83a706b2 0x113c09e86750e4a) (w 0xe044618817027e 0x13a42988805024a 0x3dc40481d704d2 0x3ea01ac02902c2)) (q (w 0x283c05182dd04b2 0x4e401480a10502 0xd41ed85ab01ce 0x75c0af8269003e) (w 0x82c014804301ee 0x2cc084403583ae 0x29f408681130466 0x28e16586370786)))) (q (q (q (w 0x2ce00d8a8504dd 0x263405980b70145 0x6c27481130786 0x28d475540a38466) (w 0xd405180928167 0x82c014804303ae 0x86401482f103ae 0xcd443a40358126)) (q (w 0x14347c0404390c6 0x26454e40a38172 0x3c424782388133 0x140420140b78f2a) (w 0x39e1f286b106a2 0x6c1598ae505ed 0x349a078c1850b02 0x25f402f807b0856))) (q (q (w 0x8cc69986f680f7 0xe7c231879881ef 0x49601a81098036 0x1f9c07680fd0e59) (w 0x1e5409a819b0142 0x3f620680350052 0x37c20780b90441 0x51c3ce83db0752)) (q (w 0x103407e84ad01ce 0x16ac3cf89e306e6 0xf943588233024a 0x1dec3c882cb0c8e) (w 0x13a401a878d0f1e 0x14242e840fd8416 0xb5406282f6824b 0x31601a8af90036)))))) (q (q (q (q (q (w 0x4d60e985bd0f29 0xb8427b855f0249 0x2bc4224843b087a 0x6843ce412587a6) (w 0x4d409280e7122e 0x8cc37b82b303a6 0x49601a82cb0c02 0x39c3cc85050f39)) (q (w 0x1e7c4f1839f016e 0x3140ff86f7024a 0x4c411980f10256 0x29f416586010052) (w 0x1e3c1e98af10786 0x2de00280350f1a 0x31601a81090f1d 0x1e5407380030f39))) (q (q (w 0xdcc48b840d0296 0x314235879f13c6 0x1e3407e8005016e 0xf9435880350f1e) (w 0x13ba05bc2cb0c6e 0x1382062c97d0202 0x9140a740f18ac2 0x8cc13780a105ea)) (q (w 0x28d47108eaa81fb 0x14fc23f89890ede 0x3f40cd88cd150a 0x191c1f286a10052) (w 0xed438a82cb0c02 0x13ec5e741098036 0x12943df87b8824b 0x754095c6ad0e82)))) (q (q (q (w 0x226c07385611abe 0x4e61da87091132 0x23041ed84ff0205 0x34a406c840a827b) (w 0x113c356813d066e 0x4f625683811abe 0x51c1ed840f0441 0xd44073840d117a)) (q (w 0x4e62568139027a 0x137c28a81250ba5 0x6440b381990272 0xb2c323810901fa) (w 0x16ac27480c50036 0xcac6244109816e 0x1fc1ed84351f02 0x11fc0cd81990ed2))) (q (q (w 0x1eec44588ab01fa 0x1a8427485ab0212 0xb2c300864707ca 0xf0c53e83b50e2a) (w 0x1fe05b80c50036 0x6c03f80f70009 0x2dc1658601018a 0x6041cf823680ff)) (q (w 0x4ac6af40c5926e 0x224444c850100ea 0x42603f820a80eb 0x4ae4be892f00f5) (w 0x1ea09cc07f08d5 0x1164be8a59008a 0x23dc2408ae115b5 0x23344488373081a))))) (q (q (q (q (w 0xf9435882310296 0x6c00282cb0c6e 0xdca09ec029008a 0x33446688cb082a) (w 0x1ac409e83db00ea 0x14165864707ca 0x1d601480450036 0x4f600d84bd0009)) (q (w 0x1dbc4c485d50165 0xdcc07a8915081a 0x2efa059c8cd1122 0x4f403a80b30336) (w 0x1a8401480450036 0x180431b83e50d62 0x141da87150596 0x8c431e8d3480eb))) (q (q (w 0xdec3dc40b38052 0x1ab451a8a770252 0x4a644c80e71abe 0x3ecc35687bf0dfd) (w 0x4f61ed8dbb082a 0xdcc1fb826702f1 0x1304190833b027a 0xf943588b8b0322)) (q (w 0xed438482cb0c02 0x14c4095801b095a 0xf6c06284d70252 0x36ec252813c827f) (w 0x5e4132862e827b 0xd441b9843d0872 0x4fc24683c5027a 0x14c426b81290602)))) (q (q (q (w 0x74c05983db018a 0x1ac45c5812b0036 0x1c24165860107ca 0x1d42568005076a) (w 0x4e405b807f0212 0x4a402982088253 0x42400282cb0c6e 0x10345d685148253)) (q (w 0xc2209ec9370302 0x6cc4c484d30a72 0xc92095c12b027a 0x10c4180848d1606) (w 0x104176801b114a 0x4a409588ab00a6 0x424002813900ea 0xed437480b700fe))) (q (q (w 0x33fa03ac3d315e2 0x2c14059407f806a 0x1bfc14a87b88167 0x41421f82b0816f) (w 0x4161658601045e 0x5f4181832b0469 0x13e42878357020a 0x1e944048a470cde)) (q (w 0x6740ca83d315e2 0xa4c39a4105901a 0x279c20b875b175a 0xf6c1d481031782) (w 0x20241c0801f028e 0x1a842568029100e 0x2624622410987ca 0x11fc3ad8a351c42)))))))) (q (q (q (q (q (q (w 0x16ac3508601102e 0xed41f282cb0e2a 0xa440280350f02 0x62a094c3530416) (w 0x1e040948005008a 0x11603a8029006a 0xa402281091009 0xc4f3410980ea)) (q (w 0x113c4038351081a 0x42423580b3102e 0x201c4028353008a 0xd401480750f02) (w 0x3f2022cd750007 0x350203ac6b70336 0x1cb451a862b1312 0x2a6410981d50eaa))) (q (q (w 0x1e7c1da87090f3a 0x3f41ca8e868167 0x9e0138b3a8213 0x34c0a78083138d) (w 0xb2c323802700ea 0x19244d340758036 0x3692041c02907be 0x38840614129806a)) (q (w 0x3f4277819b12ce 0x1d45e880c91312 0xb2c32384630036 0x20c00d40758252) (w 0x3f43b484791a52 0x1a84323860108fe 0xed41f282cb0e2a 0x1d43c7888b1156)))) (q (q (q (w 0x1d62d580350052 0x118c32381090035 0x20e09480290596 0xc8c21a8c1f030d) (w 0x228443288ab0752 0xf6c041878f1116 0xd402285ab00ea 0x3242c940758006)) (q (w 0xde1cf80368107 0x124435e8ed308dd 0x151c16183a107b6 0x15841e48ab1053a) (w 0xb2c3238233095a 0x226a061c3c314fa 0x426446889905f2 0x1bfc32c80f11349))) (q (q (w 0x4e6080867e8257 0x42409580d3029e 0x1a840978351081a 0x4261da871507ca) (w 0x9c084808317a1 0x14c405983e50d62 0x9e01a85ab09d2 0x20e1198f810635)) (q (w 0x3b8c19f8bdb0981 0x9c1ed8083091a 0x29f405980fd0322 0xd416583c30c8e) (w 0x1d402280030b56 0x14e40e18308804f 0x22a2041c98909a6 0x1eec44588ab0186))))) (q (q (q (q (w 0x16ac0418027113a 0x9e03a84e9008a 0x1407b84630035 0x11401382cb0c02) (w 0xb2c31b8098804f 0x20e013820a80eb 0x10601a80410f1d 0x262451a8e211de9)) (q (w 0xf4c1ca80428133 0x11ac09480990087 0xc04180450082 0xc1be4027804e) (w 0xd448b4003804e 0x1161cf8064804f 0x1961ed84170229 0x20e7bf87af0f59))) (q (q (w 0x266206814711ed 0x105c7e6812d0e81 0x183a059cd5f16c6 0x236c44a82c50216) (w 0x357c1cf84470ee6 0x1fc0ac80290b56 0xba445540c38006 0x1da411982290b56)) (q (w 0x1fc0ac80c3114a 0x29542a340c38006 0x51c2d087950abe 0x165a07bc3c314fa) (w 0x2b2400d40fd88c2 0x42c21981850696 0xf943508d6b1ad2 0x151c24789148213)))) (q (q (q (w 0x29f40a385a10abe 0x42411980650786 0xf943588045081a 0x5640ad80c3000a) (w 0x6a022c00300fe 0x1eec3b4805300ea 0x1fc0ac8045113a 0x35d400180c3000a)) (q (w 0x11aa032c20b008b 0x3d444a4045808a 0x5641cf877311b6 0x1a843008715004e) (w 0x1141f282cb076a 0x9e03280050006 0x9c029847b0035 0x4ec182402780ca))) (q (q (w 0xc7a022c72d0f3a 0x103420e8dad0eca 0x1e7c3c884e90a62 0x14e01a83b50e2a) (w 0x11402980352019 0x9c2d5879f0e5a 0xb1424a4045806a 0x1e7c022815d0eaa)) (q (w 0x82c01a80030b56 0x35a42308082808b 0xb2c30082331efe 0x1ac453a824280a7) (w 0x82c029806587ca 0xc022815902b6 0x36433f40538b56 0x1d0203ac89b0b22)))))) (q (q (q (q (q (w 0x2d4203fc72b08fe 0x19fc1d0811706b2 0x1b9c1cd80d3080a 0xaaa041c76b0ece) (w 0xb1407e839b03d2 0x1d403f841d0106 0x14c426d8d5f068a 0xf94350838109d2)) (q (w 0xed438a82cb0c02 0x2cc1ed4075881a 0x9c032823300ea 0xc022815902b6) (w 0xee444d40758b56 0xf5c2d0407f8ea6 0x12c206830f0b9a 0x5fc022800302b2))) (q (q (w 0x1d42d5802700a6 0x12c1ca83748107 0x5640ad80750106 0x82c2d58003008a) (w 0x137c0928c66808b 0x16ac02984d3155a 0x9c01480450416 0x315c2c587e6808b)) (q (w 0x151c10f8aab0322 0x4d452a82330036 0x1c3416586470f2a 0x345d483c314fa) (w 0x114002846b006a 0x3d43c6404b804e 0x14001815d0eaa 0xb2c30083e50d42)))) (q (q (q (w 0x1e7c02283b50e2a 0x17ec0ef4053806a 0x52c2068c810036 0xa43c6808f0eae) (w 0x14c3cf82cb0c6e 0x1e540258027000a 0x50a025c035008a 0x52c4b340538052)) (q (w 0x18dc029801b030a 0x12c0ac80050596 0x11ac02280270006 0x20e029801a80eb) (w 0x1dbc46680f51121 0x1c54029801b0296 0xed435086370c02 0x9c00283e50596))) (q (q (w 0x1d4001804b02b2 0xa404a4075808a 0x23e0228027001a 0x248c0a581270edd) (w 0x14047801b030a 0x15e4165863702b2 0x68411983e50d62 0xc025815b004e)) (q (w 0x10c2358075008a 0xc03a804b02b2 0x36342ca404b808a 0x1cb414681a10276) (w 0xc0068ba902ba 0x39a03ac027006a 0x369401a8ba9170e 0x1d54013800d0096))))) (q (q (q (q (w 0x36ea03ac03500ea 0x40c3b3408f8132 0x61449183db024e 0x29dc029801b1a6a) (w 0xe0404783bf06a2 0x4c425680050052 0x8cc1da8709008a 0xc0ad81590342)) (q (w 0x9c025807508d6 0x11446b5861c800b 0x1ac40028deb0af2 0x5640ad81a107ca) (w 0x1601380750006 0x143ce89e301cd 0x2d62029c0350096 0xb3426985df1bb6))) (q (q (w 0xd4022804b00a6 0x14e01a8da5004e 0x14256808f00c9 0x14c0ac815b0096) (w 0x7dc18440658006 0xb3426985df00eb 0x12c01384d700ca 0x1140028043008a)) (q (w 0x16001805302b2 0x1602021c5ab0081 0xb14020820b0452 0x5643b480431156) (w 0x9c00280350f1e 0x66c14d40058006 0x68c00d402787fe 0x10e0ee801a8083)))) (q (w 0x6a022c1a90035 0x16400d404b80ba 0x16610e801a80a7 0x6a02ec1ff0449) (w 0x65842a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,1581216),(2,1581111),(5,76473745654660274002067534),(6,139104395567159),(8,98967590600843),(10,98967590600851),(12,58830448975883),(13,1425454),(14,450395700019347487),(15,119309226369078),(16,14161666199),(17,788217356501590155),(18,876591),(19,1360215745761828911),(20,1581239),(23,253974),(24,1360118426701742121),(25,132503030833198),(26,1581087),(27,131952066846817),(28,1040444776505679903),(29,777501306705651611085540933659),(32,100616656707630),(33,129204093018158),(34,100616522227758),(35,1035928528602734689),(37,113809051148334),(39,532540),(40,517963988618002443),(41,87420772081710),(44,132503030800430),(46,864788446778294319),(48,129204831092790),(49,129203220480030),(50,93469629595694),(52,1950089428668399638),(53,76171181892595380208017439),(54,414381199000330266),(57,1116998272919257118),(58,1121528813870022824),(60,4612203982968177786906),(61,8634008567836942000266),(62,16913006688),(63,846827154806204537658933960759),(65,1085481322603077678),(66,109412029908202684592807978),(67,5838921759),(68,9150620989089882620001),(69,7637470010506587332639),(71,1117006517242740825),(72,916146359718095009019557576754),(73,253978),(75,972894629648343190),(77,1139547611097399374),(78,103367400792108542871592982),(79,7932816104309470052406),(81,503637012845616319352831071158308473815050),(83,391848905735921689),(84,11585118278275161276447),(86,2810186568092680183930126499813241470190870554),(87,16174678187),(90,100616455315591),(91,74958787886946956266446935),(93,1049437680969285774),(94,14362787926),(98,1135043461647089761),(102,58830784749615),(106,127005874454574),(110,118209782341767),(111,75259875432023019672190998),(112,475416731197645540966382845977),(113,188574364868633),(114,116561924391106),(115,1040445321497026652),(116,70730646814484620961644594),(117,1085496714558021798),(119,4612203985716956897311),(120,309521584070644009649606238299),(121,69520318695538267999698986),(122,114860719424487788259270685),(123,5050899412537578785005180903899166),(124,136354945564703),(127,977399330331181209),(129,284757040333823350210204196942),(130,318542514434560526362806688833048727076903),(131,8855369496720516964464),(135,38882454462669610879348082286063247387),(136,76170813106325545887719450),(144,1135020362305347662),(146,1121528814138876131),(152,15705333875),(153,4612203985716956856351),(155,824227455647866906),(156,104580053358464408241274971),(160,103371644007129451894333462),(162,1121515618656944322),(163,127008090284239),(164,8671005642625155195053),(165,1360145918250639407),(168,1099004767009914994),(181,203417369329699),(182,138554169499683),(183,873790146729820294),(184,1823976541990764550),(185,9187564043223226974375),(186,124804368777350),(187,111234457600773039487164461),(189,1414230898375098394),(190,14905419600110310195234),(191,136905372655817),(192,1135039054003003480),(193,579425458335588876613177131142),(194,517972784711065626),(196,1121515617918664857),(198,98968060182643),(199,810744151738220686),(201,37480390175752495332687900),(208,139104932995265),(210,136905372278830),(214,1040455772629491847),(215,8523269560997508169866),(216,276899572657911084732245871725231149004965029429477410),(218,1687583),(219,7084369442662863306778),(220,1927641255895334938),(222,38884584306339499221458063096000544825),(223,1612345298024603689),(224,100617193595030),(226,33798608172834084806772845579824877179664677011490),(227,1139547611030405301),(230,1117024661265236065),(236,932341891634405515),(237,138550679904321),(240,12766263877484558377042),(241,128654404575370),(242,9187532517478562914508),(245,61149356153909368382234678588799950905),(246,105563585773595),(247,9187564044872695849074),(248,1966170),(249,1135012671898681521),(250,9335169526511208865992),(252,222657816199244),(253,136905640812658),(254,1085494516071653490),(259,166029410254883),(261,1925234),(263,14020646961052125962305),(264,1121528813870309583),(265,563016481593106461),(268,6442704923),(269,1040445321497026649),(273,1139532215182966941),(275,129208120270962),(276,10469769243),(278,1414199006162493482),(285,1135041810500321395),(286,100617327632498),(287,72846451475293346767110286),(288,16443531378),(292,1085468127255666827),(293,123323420671536547930841167),(297,11142873876292594130991),(298,100617260621977),(299,1288147153386397727),(301,7600882812768327278739),(302,9187564043223360757814),(303,24696987749),(305,136349911810075),(308,1966111),(309,74962256293718160434946094),(310,9150666030035837132860),(313,1053956124540198958),(314,8633900484195738050732),(325,11437526291494759424041),(327,16644571167),(328,7464233779847732975262146411110434),(330,563016480385097815),(331,2515318406498379772378626921046050),(336,2434136759790973803798492227059736),(337,4036603680928788265304912132200575579160117282),(338,20605468108575070027442318021306368031),(340,1751918947952836614),(343,138551351296030),(350,1035945572240769113),(351,118209782112370),(355,58639654547858948816560266),(356,2332729673507802052770283804803106),(357,432),(359,4612231017210728611869),(360,98967590600871),(361,138555109081153),(363,76473745654659724246352066),(365,1135007166018027574),(367,7158160950599842054259),(368,63779392602162),(369,1441187618913443865),(370,75264524660117768198791362),(371,4362567736),(373,21475369016),(375,117112149532786),(377,138552290320449),(382,72544072590571531473723507),(385,255045873156951779398740230154),(387,13893132430),(388,9187564043223227007144),(389,7637740263871517638790),(390,4462655056206179551408873255616652),(392,9298194897143364730922),(393,75264524651106718908276895),(394,927847086824210497),(395,1751918948825391110),(398,199018785882147),(402,202317723697256),(403,136905641074802),(404,76171477306278366437564558),(405,1824007879146037254),(406,15052993577442018426905),(407,450395700556218399),(408,12282150959),(409,5030634340139659610314185108299873),(412,118211392823431),(414,136903627563161),(416,69521167655616869062197363),(417,1035945575932559499),(418,129206509101195),(419,9335169526511544615111),(420,508966138500620348),(422,7932662954980949614618),(423,20267261987),(424,6510313560),(426,1630361895557521419),(429,4612231017210325950493),(432,15052993577442018517068),(433,139101912785034),(434,14020660535082456678496),(435,199018786078797),(436,1116978477548707905),(437,213311967469652),(440,517963990832963606),(442,963883580156223566),(443,74962256293718162583183475),(444,8120705049),(447,9335174030109762511024),(449,1414189110893363245),(450,71335294362919492103053487),(451,157244524519455),(452,9298276005923363758110),(455,9150449851754554531870),(457,117659958435871),(459,136903493099634),(462,292766964282376230),(465,8523364149783218503795),(469,138554169442369),(470,138550679445558),(471,138551351279681),(472,12470404365078758055954),(473,34458075595187426402336786),(474,413),(477,113652309244507547402813528),(478,96723363845204846925234282),(480,136903358824563),(481,420),(483,69822624243700382483660915),(486,129206509232267),(487,1441218405574606903),(488,8486322025807343861928),(489,416),(490,76170960531689031789305882),(492,9187564043223428407471),(493,1753174),(496,13355924648408021327919),(497,1139547611097522357),(498,428),(499,614064203278897957975494238268),(500,9187564043226314358990),(501,563003285842878495),(502,9298023791699646570557),(503,963870381386031127),(504,9297947230505981272188),(505,16912449567),(506,1540279456911474710),(507,1540279456911376406),(508,1540278906820018198),(509,873798944165191818),(510,1135043455740772417),(511,385062),(512,11585379528290939142170),(515,172627352502283),(517,968382781603332211),(520,138551351279677),(524,424),(527,69521167660138612577476705),(529,247603725516224686323537100806),(531,1035946125621125267),(535,7637740264422146023577),(538,4612203982418153496602),(539,69521019978094682364231795),(544,3894655971277770160843957770207296),(545,1121528814138876119),(546,481935743771099215),(550,8633553663036515278879),(555,788217356501565579),(556,127005875159086),(559,563012083009683516),(563,14361747487),(564,136349643178049),(565,2072690),(568,100615985455218),(569,968390482211733654),(570,34760196396652087829258262),(571,106394770402106484743479383),(573,15704260655),(574,1053933581800390702),(575,114860719424487788796141597),(577,69521167660138610362884193),(578,1121514518608420979),(579,119305401016411),(580,1360225641634996271),(581,132505044328562),(585,100063880560694),(587,13651113095329869389879),(588,175938772664385),(589,9187514493733734596722),(591,138554169106479),(592,138554572144705),(595,69519986919880963575038067),(596,819717808706732063),(597,69519986919880963575111795),(600,100615381377070),(602,15704342559),(604,12885426207),(605,5030607099111049227151262566211681),(607,517972787932479526),(613,864776896872423488),(614,70730646882075449414656046),(615,9187564032778806100141),(616,891425031574052344718489354278),(622,481920898283536431),(625,1135006073687965761),(626,626472622171603138406327107719),(627,16911966239),(629,1630371791766306861),(633,138554572021825),(642,9187564043226314096814),(643,12886196288),(649,1116998272919207993),(652,274750367286419481),(656,9187564045425672847533),(662,1080992019110232231),(672,203424013377637),(678,3154460710),(680,932332544376094855),(682,16443400371),(683,864753807128240192),(684,1360215740929925150),(686,6912663599),(693,1135043453861240887),(696,532509),(699,175926222970921),(704,63225945579546),(705,9298275991626827169852),(708,103916131106931),(711,436899197540253725),(713,12987642871350889218145),(714,66527433523256),(716,100617059377267),(723,788217906391654539),(724,532536),(726,846820507706404471567714803734),(733,128657290551497),(739,517964540790104090),(743,63225609928730),(745,1121528813870399654),(747,37783396492990289057349692),(749,50031470305305),(750,68726725247041),(752,2080587798),(753,21475369020),(756,4612208489316584267836),(760,14315123789751604543522),(762,16980459747),(763,15089887040847405711394),(768,3547451),(769,1058442130840871051),(772,1711436585663029293),(773,3186971),(780,581901641568037319497951158406),(781,1121520564311597170),(782,113260167438424),(783,14499591230488700059682),(784,14794739135668052885538),(785,1360143716006092842),(788,788217906391629963),(790,824246153520562329),(791,58827227914266),(792,745503),(795,3547439),(796,11807033228537447759978),(797,16711065689),(802,824254949747744864),(803,3547447),(805,3350841),(806,3383611),(807,105557411487771),(811,13892935819),(820,916146359717842765107347996702),(821,3187015),(827,113810125013131),(829,12618009843415447429145),(835,3318099),(837,3383639),(843,563008783803490351),(844,136345482371159),(848,3514715),(854,932333094467510411),(855,4243161012903637934105),(856,3514721),(857,3285353),(858,932332544510312583),(859,1035908187906162790),(866,136905372786883),(868,117657945710681),(876,138554572914812),(879,7084369463005371957271),(888,8523269560997575385226),(895,1116972981198831736),(899,175930249584696),(902,3449191),(904,15705358563),(909,1080992560945946655),(916,7896138818633998917771),(931,16912449615),(939,68725987041368),(946,16711876725),(964,3911160149773885464586),(969,74960485185570012660121622),(979,819735405792378934),(981,864771402066083904),(986,6510092317),(988,80273610948698),(1004,1135006073687965820),(1011,1396179110161997862),(1012,9335174030109896728768),(1051,1117025214578606280),(1072,74961887183172657987985472),(1076,4612203968122421960726),(1084,1121514518809354390),(1091,1135039063197065312),(1092,8120705079),(1095,1135007167763120182),(1137,13429788191944845393964),(1140,1135039612953886923),(1146,1117019159009239136),(1148,11437373169657520209951),(1152,579425459516324614718828396678),(1154,126450682552347),(1169,58827899027503),(1170,127008023109834),(1172,138549068832798),(1175,13892804747),(1176,3547423),(1178,16644964472),(1179,16106922074),(1182,103375185313602399407587406),(1186,13892698183),(1187,166033168457775),(1190,131954281029696),(1192,126458401448087),(1193,27649384508),(1196,20267753519),(1197,968374535870169230),(1198,7870322672226120318008302663680034),(1201,824246703410585742),(1205,8486470663288824971407),(1208,1044962122311065775),(1212,8006855301971831169081),(1214,932341340871843994),(1215,53330676473881),(1219,3481935),(1224,75264524642054434038972481),(1226,3383643),(1227,1053968764360220768),(1232,9150296712868308394014),(1234,1134987379708313724),(1235,80273610948704),(1237,72539681625894415052931112),(1239,136905372827849),(1242,1695939),(1243,5866722219609308266574),(1248,3383607),(1251,8486470663288824971398),(1252,3506368),(1259,864774697379110967),(1260,1360223442612191279),(1265,138549069062174),(1267,1117010367546597430),(1270,136905573982361),(1278,720663361889706131),(1281,7583834172),(1282,7084265876919165763648),(1283,7158160941804285935750),(1286,932341340804694166),(1293,127008023109774),(1295,1441220608355999769),(1302,139104395829424),(1303,1396163716931960851),(1308,1630427866859126826),(1310,579425459516324627913773269126),(1313,1040432130981970062),(1318,1058451471387484224),(1319,15503745190),(1321,7932924192900087103622),(1322,8633787858466026315806),(1323,932341339932188702),(1324,8486434619096563007647),(1329,9334975834338937225364),(1330,972895731307700371),(1334,12322906983029065572431),(1338,16912711773),(1339,127007485845639),(1342,3449203),(1343,128655745876015),(1345,4612208486566060326968),(1348,13893034119),(1351,13892771975),(1352,7896138809285666750528),(1354,16912220225),(1356,9298275992726473170974),(1362,68723839197226),(1365,1053939081573400742),(1367,64683139704580399499280409),(1373,21475860545),(1374,1116976274834137143),(1376,8670902060383414247575),(1383,932333094467453063),(1386,9150301219222755262584),(1388,131951596675096),(1395,3481963),(1400,3416427),(1402,8486479672687170011270),(1404,16913350771),(1408,131955221053470),(1417,131955221332032),(1418,16107700288),(1419,118209782390931),(1421,623992509044486440081238532143),(1429,8634112159971199967296),(1430,69823804974949733793915039),(1431,136903694131305),(1433,113812541137055),(1435,100616052662419),(1436,927828392241012766),(1448,563003285842837578),(1449,916185041101089603360561643547),(1452,136905372786864),(1459,1040449725517127830),(1462,1540340479873966102),(1465,12618090910408166268950),(1469,1035925232752582790),(1477,3514711),(1478,9298023770806375309376),(1482,13893189767),(1487,12765664862997775466522),(1492,9335137963375833579550),(1493,14161469587),(1495,1121523315976364201),(1502,14020088512500852293692),(1514,968387731553083438),(1515,157236673077279),(1523,10470252679),(1528,113261912268854),(1539,136903694917813),(1542,8855486620551492485288),(1556,544757697290793403921059741836),(1562,12765628834750780792858),(1574,13825916982),(1575,127008761258150),(1576,157236001693727),(1577,9335174030106943537182),(1578,1139543211440201929),(1586,16107618358),(1588,127005875232903),(1590,139104932790485),(1592,1135012665723912256),(1597,139104932921525),(1605,563003285842886721),(1606,87971601760283),(1623,921139219441970303187357958226),(1627,6715331001493094449206),(1628,139104932790453),(1630,136905372786904),(1633,74960116147105199498666038),(1646,8486322025257252274310),(1651,113812742463647),(1660,1135035757279698987),(1663,16107421726),(1664,20268245039),(1667,1396179110161997846),(1668,139104395583661),(1675,7158124910807975280774),(1683,1053938531213467790),(1688,1040455773166624934),(1695,788217906391621767),(1696,810742502202261534),(1698,864790096045736000),(1702,113262583357504),(1703,13825998912),(1713,195),(1722,1966286),(1731,113259899002904),(1732,80273610948721),(1735,128656685744225),(1736,1135043453593067613),(1751,1121523315976298665),(1775,8597218683924583137414),(1778,127557711364185),(1795,824246703410618515),(1797,579425459516324627911827079302),(1803,824246703410593945),(1809,136905574195431),(1811,113812943659143),(1813,932345739924988042),(1817,1121523862846480534),(1833,13825720350),(1834,118209782366361),(1838,124806650757288),(1843,1360219044565614639),(1851,127005875388591),(1856,1040449723704926367),(1864,1053942371987087403),(1881,1630433370859986986),(1890,100063209406518),(1892,10552402388157576249399),(1895,100617394897011),(1899,720663362091032723),(1910,238052656554040),(1911,1024065),(1926,921139219441970303187357696050),(1928,226507516026905),(1942,4125806661722910743014263376384913609589063714),(1973,873798942822842502),(1980,1135020364117450849),(1984,13651108582384393183287),(2012,1080992560945946667),(2013,157247075500156),(2022,9298122867041077305433),(2031,1134993974026240030),(2033,100617461899411),(2037,138546786852891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400177 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a04ac1ab0035 0x15c00d4099841a 0x17e02f801a80af 0x6a059c7290035) (w 0x337400d40c38c06 0x3660ff84a681a7 0x6a07ecce70035 0x7fc25541099a2e)) (q (w 0x49e599801a822b 0x6a094cd3f0035 0x295c00d412b9a12 0x4be506801a825b) (w 0x6a09ace2b0035 0x240400d413b9486 0x4fe4b8801a827b 0x6a0a1ce810035))) (q (q (w 0x7fc21b414f870a 0x57e1e6801a82bb 0x6a0b0c6290035 0x92400d4179858e) (w 0x62e0ff8b7a830f 0x6a0cac1ff0a09 0x8fc00d419d9b5e 0x63e0c7801a8347)) (q (w 0x6a0d4c97d0035 0xc4c00d41ab87a2 0x70e13a801a8367 0x6a0eace770035) (w 0x186400d41d79582 0x77e52c801a83bb 0x6a0f3cb2d0035 0x7f400d41e98b4e)))) (q (q (q (w 0x3ae075801a83ef 0x6a011c0230035 0x6b400d40bb8176 0x7660ec801a835b) (w 0x6a0fec6450035 0x115c00d42098616 0x856693801a841b 0x6a10bcaab0035)) (q (w 0x7fc12d41498292 0x8761f8801a83ff 0x6a10fc3d90035 0x60c00d42218882) (w 0x896217801a8307 0x6a083c1070035 0x6f400d422f8b32 0x8c61e3801a837b))) (q (q (w 0x6a03dc07b0035 0x37400d4235883e 0x3761d480de8037 0x37e2468f81044d) (w 0x114408580790415 0x20142d58817058a 0x5643ad8807101e 0xa401a87810006)) (q (w 0x68440a4079800a 0xd441cf84211022 0x201c40284510052 0x56c39a81590eb6) (w 0x1401a87810006 0x20c408415b8052 0x1e4274845f07aa 0x56c40b8461058a))))) (q (q (q (q (w 0x1d6c402810b100e 0xd43c0800302b2 0x201c5f88029000a 0x1ea001c029000a) (w 0x5f2002c1a9043a 0xc58a40298656 0x89203cc889006b 0xd1c07e407b82ae)) (q (w 0x1e416988308107 0x208203cc5ab0006 0xc41284e901e2 0x208c03c85310416) (w 0x222400185ab1066 0x20c42d582d280f3 0x1eaa03cc00300f2 0x2fe0948221017e))) (q (q (w 0x392078c0031d91 0x42e242814518da 0xadc4a387c31e59 0x15dc2d4824d0466) (w 0x18dc1da865b1406 0x5661e18a7d0596 0x56e251849d0a8d 0xe842598b2f05c1)) (q (w 0x28420484050642 0x1c34165864704de 0x1d9417041a18786 0x1cdc21684050742) (w 0x23e405e8003014a 0x191c68380a104c2 0x6a611980790596 0x2940d0842d0e6d)))) (q (q (q (w 0x3c405e802f04ce 0xb2c498823304c2 0xc3c1882900f2 0x6a600187830352) (w 0x99c0cf83170bc1 0x10b415b81a10be2 0x9f43a98387009e 0x23342bb85a9050a)) (q (w 0x6a4777879f0fae 0x196c4988a7d02b6 0x1e41da82cb0786 0x10420d4c2330b56) (w 0xa143a9804f00f6 0x2c5410ec5a91dde 0x6a60d485ab0006 0x6a45898eef0db1))) (q (q (w 0x3eea0d4c5ab0006 0x88616589311dde 0x562112c42d0341 0x29f40ad85871dde) (w 0x1284113c2330786 0x13a42d58003129a 0xc0d4807d00f2 0x323421a41a98b56)) (q (w 0x66c13780a11042 0x191c00182331052 0x16ac11042378596 0xc4a388288473) (w 0x2c0211fc2cb0c6e 0x10442f14243836a 0x9264bf8752848b 0xd320d4c1a90415)))))) (q (q (q (q (q (w 0x20cc128c8210c9e 0x29439b842d0016 0x3c43c180bd005e 0x24c41c081a904c2) (w 0xbe00180790596 0x6942d281b30345 0x17c2d58c71081a 0x55c11b42599036)) (q (w 0x1d740d08737017a 0x9bc23f840d01da 0x20cc63888210fce 0xbc12c85ab0336) (w 0xc41488230466 0xed438a81a904c2 0x1a8416586010c8e 0x8e4017c07907ca))) (q (q (w 0x686001821c81db 0x2e415481d100a1 0x1d4c11280bd145e 0x1f9c137895d050a) (w 0x1f5c466889b0336 0xb2c323863704c2 0xf0c53e823302b6 0x113c107875680a3)) (q (w 0x1420cdc3b50e2a 0x16ac07681a11dde 0xbe1058079005e 0x147c1ae814f0a75) (w 0x3b6019814880a3 0x1a5414280ab00d1 0x11d2034c07f0ea6 0x2a3c35a407f882e)))) (q (q (q (w 0x21e04387828293 0x20720a7c0030a0d 0x1d1a0d4c8751dde 0x6a60d48d4f1dde) (w 0x2ae14280ab10d1 0x55c0948ed70d6d 0xc2d581a8841f 0x3bbc124402f805e)) (q (w 0xa1428c82e28353 0xed432d879f0ea6 0x8c0ab80be843b 0x1d7411bc737017f) (w 0x4a476b89a48473 0x1bfa124c1570046 0x8c0948ad513fa 0xae42f1425982ae))) (q (q (w 0x193420380a284b7 0x3bb432d80b10df6 0xaec119870710d2 0x2e40cc826e8147) (w 0xab40e580288163 0x270432680b10556 0xa6141827d12a6 0x24c42d5822101e1)) (q (w 0x1a445540b18596 0x7b433d823680d3 0x20cc41084350752 0x9f40e240b99046) (w 0x3c62d48a030aee 0x8cc0ad87d711b6 0x196c53e894d1dde 0x12b427483b50786))))) (q (q (q (q (w 0xa405141c58b0e 0x1f2014c2bb0466 0x1e40178003038a 0x2c405e40a38b56) (w 0xbc05180790422 0x2e2c05c40b184c2 0x16ac00183e50342 0x1e410880bd0162)) (q (w 0x2c6130802f0146 0xfa205cc44f1321 0x28c0178443024a 0x32f2058c0b100f2) (w 0x20ca0d0c6c50312 0x113c03f406980d2 0x208c41087370dbe 0x1d14397802880ff))) (q (q (w 0x1a403f80ab0e82 0xb9405e82330342 0x13a413080030422 0x28c36285ab095a) (w 0xa6058802f00f2 0xfa2034c42d1979 0x6a403480bd01be 0x22ac44d83c314fa)) (q (w 0xbc13080031066 0xa405185ab00f2 0x1d5c2068cbc8053 0xa477788231042) (w 0x28c03c802f0006 0xa3c03940298416 0x12e2017c2610006 0x10b44eb40698006)))) (q (q (q (w 0x24c17385a10226 0x123c2a382a50abe 0x29f4119815b0b0e 0x196c2bb85b10786) (w 0x2f5c4484073876a 0xb2c498800300e6 0x173a03cc029096a 0x5ac18e87b7087e)) (q (w 0x29f425a807902d2 0xa41e98af10786 0x228403988a280f3 0x1a400180790f76) (w 0x24c413082570052 0xa1439640738596 0x2f407b842d0b52 0xc03987830cd2))) (q (q (w 0x29f4119802f04c2 0x242017c0290786 0x20b4327882b015a 0xc3d488291046) (w 0xa41e18a7d04c2 0x43c7f540738466 0xa40b68261015a 0x1e4482811080f3)) (q (w 0x22ac054888a80f3 0x1fc03c846680ff 0x98403983ab00d6 0x8cc01482cb0c02) (w 0xc01782af005e 0x2f540c1402f8486 0x404097802b147a 0x77c0e4838d0b9e))))))) (q (q (q (q (q (q (w 0xbc014826100be 0xa3c54c402b9aea 0xec2c0402f8006 0x18041da865b079e) (w 0xee11980290596 0x1ae414814b1055 0x8cc0ad8159119d 0xf0c015806b14fa)) (q (w 0xc01482cb0c6e 0x1ac44488d30b0e 0xa416586370056 0xcac0f840738006) (w 0x15dc100817d0332 0x248c10382b5056e 0x1ac03981d3030a 0x196c001823302b6))) (q (q (w 0x29f41658637076a 0x16c401580290786 0x1ce11f802a80d7 0xc46782270779) (w 0xa41da865b04c2 0x1e603580730056 0x8cc0e9814b0621 0x1cc035807900ff)) (q (w 0xae16586370056 0xe3c15c82590eed 0xc07c803b157a 0x1ae2d4828704c2) (w 0x51c17e8ad912f1 0x2c04001803880e7 0x16a4142826100e6 0xac01a80290262)))) (q (q (q (w 0x125c31d81028073 0x8cc0ad83810f1a 0x98405e83c314fa 0x31443c787991672) (w 0x24c41308039017a 0xd403584ad0596 0x13c445140398056 0x40408185cf173e)) (q (w 0x2842d0812f081a 0x3e0424b80dd0abe 0x9841c08073017a 0x56c1f286a10262) (w 0xa141e18a7d0466 0x7c46ba84ad0b52 0xd403580290072 0xc53f40398056))) (q (q (w 0x1e6014803900e7 0x196c13080250c71 0x3c44674091876a 0x8cc0ad83b50cb6) (w 0x18dc1a783c314fa 0x2442c389590596 0x16c41658637095a 0xe40158003006a)) (q (w 0x122403c402b8052 0xa416586370056 0x942015c46b0072 0xac1f940398006) (w 0x91203cc0351dde 0x140d4800302ae 0xa41da865b006a 0x3de401580790f3e))))) (q (q (q (q (w 0xd4777802b11b6 0x1601a802b152a 0xd4014802b093d 0xb041554005800a) (w 0x854097402b839e 0x2846a6807980be 0x1f9c68380918322 0xc01482cb0c8e)) (q (w 0x132c07381bc8127 0x20c40498d4d0006 0xc014828f0f06 0x1e4c04887e68127) (w 0x191c04980bf0a26 0x1e0c01482610596 0x208c0018233051e 0x20ac012846b0006))) (q (q (w 0x2224048c0030052 0x123c0d885a88127 0x222446987d31196 0x16c4298803b056e) (w 0x1c340488003051e 0x8cc1e18a7d02b6 0x24403580050052 0x94469406b88d6)) (q (w 0xa4049806b0123 0x2f44b5847c80d7 0x28436f8079041a 0x9843f38d070322) (w 0x24e00180bf0052 0x10fc00c80710231 0x18840e780f30b9e 0x3c3437e87010c16)))) (q (q (q (w 0x1cdc049827f0512 0x161c2d88123017e 0x1ea40ad82cb0c8e 0xe840068c531056) (w 0xa40018b2b0a96 0x141e18a7d0466 0x1bf4786401980d6 0x35141aa82470552)) (q (w 0x85c03c8059103a 0x6440cf80a100de 0x342d887e71a0e 0x2bc416586470b0e) (w 0xa441587a907a6 0x29f4119854b0006 0x24e03580050786 0x3c34380802b0c41))) (q (q (w 0x1d74049824f037e 0x2cac0348c530032 0x1ea441580e91052 0x342d880290006) (w 0x1c3416586010b0e 0xf0c53e823302b6 0xcba00cc00500d6 0x29f4119815b0f8e)) (q (w 0x161c0068ba90786 0xae014800500d6 0xa94034c3830361 0x1c341658601091e) (w 0xf0c53e823302b6 0x10b43f440938506 0x1d2462880bd036a 0xb2c49882610006)))))) (q (q (q (q (q (w 0x345d485a9050a 0x64002806b0b0e 0x1c0435984d08147 0x123c0498f0d02ce) (w 0x9f4141802b0146 0x16c42988ba90b52 0x29f43868587001a 0x8cc03580050786)) (q (w 0x1ec6c7402b8032 0x228c3a587b50ee2 0x1a2049c2850052 0xb2c300848f0546) (w 0x56c1e98af10e1a 0xa0c1e18a7d0466 0x8e011820e80d3 0x1d2401185710edd))) (q (q (w 0x161c2d8853100d2 0x16a4142800500d6 0x9bc11283ee8047 0x5ac3e1872f097e) (w 0xa14049802302ce 0x8cc00c802b0b52 0x29f4165864704c2 0x66235806b0786)) (q (w 0x4c40ce83e30611 0xa400c846b001a 0x20a2006c06b000a 0x9a00cc82b019a) (w 0x3416586370052 0x8c2fa81948047 0x140148261001a 0x28403c400d80d6)))) (q (q (q (w 0xa43f38d070322 0x20c45c680e88047 0xec15d856a804f 0xc1478233004e) (w 0x1cda013c029001a 0x28405280bd10f2 0x8cc1308d0711f2 0x178408683b08057)) (q (w 0x5f405285db0d0e 0xac0df82a118a2 0x15a4275854b0742 0x2cac41987830ace) (w 0x1ea441580e91052 0x1c3416586471262 0x56c2c383d315e2 0xae1e18a7d0466))) (q (q (w 0x3bbc3eb80691199 0xac01dc3ab0b52 0x108a015c5870a62 0x67c0cb806f06aa) (w 0x8c3f38d07103a 0x20ac41984eb0f52 0x8e014800d0006 0x6dc203807102e1)) (q (w 0xc3d4823304c2 0xd441b3832c80d3 0x13440cf80690b6e 0x5f430f85f70d96) (w 0x152c01181bf0542 0x2cac419856909d6 0x20ac41180e91052 0x180432385310f52))))) (q (q (q (q (w 0xf4c578870d0596 0x29f4119815b0b0e 0x34013802b0786 0xec0018029000a) (w 0xa400680050a62 0x2312011c0270b0e 0x8c00c807f0aba 0x3400182cb0c6e)) (q (w 0xcc26740198052 0x7ec4f683928047 0x69405781aa804f 0xe404380bc8057) (w 0xc41188330f06 0xe2201cc00d04c2 0x341308003051e 0x8c01387d88077))) (q (q (w 0x3442f8261034a 0x87400c8005072e 0x3bbc01c803b001a 0x3401c89290072) (w 0x108407a82388033 0x9e4198c711042 0xb2c30083b50e2a 0x20ac00c83e50d42)) (q (w 0xe600680030052 0x16946a281b31a99 0x10340d2802b0066 0x208c01c883118e2) (w 0x1400682610006 0xe62d4802b8032 0xa143a98249075d 0xac00680030072)))) (q (q (q (w 0x660158eef0032 0x2332015c00d0ad5 0xb2c31b8cf90c46 0x3bbc00c8029001a) (w 0xe411f80188073 0x1c5401388228033 0x1a841658601076a 0xa3c3c1883107ca)) (q (w 0xc1da865b077a 0x9e1308029001a 0x9e0138eef0056 0x92c40e821b0775) (w 0xa2c30485f70da2 0x1429882330ac2 0x1c243558019095a 0x1ea432383b50e2a))) (q (q (w 0x18040e9822d104a 0x3400188330596 0xc2ab80e68057 0x1c461a40398032) (w 0x106c20a84450766 0xe444108c71089e 0x1a840158039103a 0xc419882507ca)) (q (w 0xef44188823001a 0x3400183b50cb6 0x9e01382610052 0x9c006888905a5) (w 0x32f42068c70804f 0x1400c80271046 0x2be2015c003001a 0x138a01cc029001a)))))))) (q (q (q (q (q (q (q (w 0x7ec5ac803300b2 0x14013800d1c46 0x3601c802b0032 0x65409882411c45) (w 0x98400c8005001a 0x174a002c029004e 0xaba006c17502de 0xeb43fd40198006)) (q (w 0x822013c0050006 0xa6097811b0962 0x10445f381cd0b05 0x9c0eb812f0052) (w 0xa3c2d5801902be 0x13343c7402b8006 0xa3c00287810f3a 0x1463240398006))) (q (q (w 0x23d44a284ae8077 0x73445288a1132e 0xe402f803b04e6 0x16601583c30e1a) (w 0x82a014c20d0051 0x11ac013406980b2 0xa64364859480d7 0x1ec014874301b6)) (q (w 0xd92037c0031046 0xed438a806f08d6 0x73445288a911ea 0x1a401c806b04e6) (w 0x32c0ee405980b2 0x2012034c9a108b2 0x16ac05e8817052a 0x201c40a801f028e)))) (q (q (q (w 0x75c22c406b800a 0x279c081880480df 0xddc4048807017a 0x14015813104d6) (w 0xae02c84ad0702 0x1c6001828f19fd 0x86c235888f1009 0x1640158807102a)) (q (w 0x195c23e407f800a 0x24e04a80878276 0x82c038805f00fe 0xf6a015c0590056) (w 0x2084327834d07d6 0x139c02cc0031066 0x4da00cc5ab0032 0x208c3c788ab0432))) (q (q (w 0xc01d85ab0032 0x9e2d580268033 0x9c038c15f0269 0x60c06940198032) (w 0x28e0b18c2880ff 0x7c400186310f05 0x88c02680a2814b 0x1214085833d0632)) (q (w 0x13616c81c70006 0xf943508b53173d 0xf4c57883c314fa 0x30342cf40a38752) (w 0x15142af80a30696 0x1d5402683db0752 0x1e5c6a08a550f6a 0x9a43ca87870f1e))))) (q (q (q (q (w 0x641e18a7d014a 0xac0f881c7045e 0x24dc03e404d8076 0xabc02680030c62) (w 0x1772026c04d0006 0xa40b240a5889e 0xc06d833d02a6 0x37941b840a980be)) (q (w 0x4bc6ef80a1018e 0x2a41ed813d125e 0x13402f8a8903e2 0x6601580190076) (w 0x13600180591045 0x168a02cc1d90385 0x9e4202852d0aaa 0x2a672a80cf085a))) (q (q (w 0x2ae02b8d89020d 0x11ac67f84e70099 0x142c05240ad8032 0x20142358ec5102e) (w 0xc3fd8811100e 0x592052c019000a 0x54c01485bb0152 0x82c02f800301b6)) (q (w 0xc9c236830c8053 0x31c138815102ca 0x4bc0f980650042 0x164024803d06be) (w 0x4f4007892f02c2 0x1c4430d80290716 0x294544846b0416 0xc00c80ad00be)))) (q (q (q (w 0x2aec40b400f8056 0x4ec02182308033 0x8c2010c095149e 0x2a24010802980ae) (w 0x3c01d8095149e 0x8401480928043 0xec5448095149e 0x66c40b4021801e)) (q (w 0x82c0434029900a 0x84007803b012a 0x2ac11e81d48057 0xec0108a890056) (w 0x382c1c6400f801e 0xaec09988048043 0x1fec3c085ab102e 0x82c00288070006))) (q (q (w 0x265409c812e8057 0x175c05e87151986 0x7c40a8295177a 0x1400187fb0576) (w 0x6cc05d403d889e 0x17c007803d0b4a 0x3b44038005003e 0x16ac1058817100a)) (q (w 0xae00780050056 0x14007825d0415 0x1ac105403d8056 0x62015c02b007a) (w 0x7c1da809b0cb6 0xc14780050ff6 0x1fec00783810952 0x1fa00cc0050006)))))) (q (q (q (q (q (w 0x3c27281df0cae 0x643c0805f0056 0x1ec3ad403d800a 0x205c16d82130a26) (w 0x1e0400187fb007a 0x201c00288150032 0x26c57c4019800a 0x3c1c0801f0032)) (q (w 0x205200cc0050056 0x1400187fb03b6 0xc01487fa807b 0x1400c846b007a) (w 0xfe200cc005100e 0x4bc19080a101c6 0x1ec65b873501fa 0x20141d4858f0eb6))) (q (q (w 0x51c1ed880713ce 0x1e040d68815003e 0x3c3fd825d051e 0x4c400c80050006) (w 0x86c645401f8056 0x205c00187fb100e 0x201c05c8005102a 0x7c2358805102e)) (q (w 0x1400187fb0032 0x14741994019801e 0x3f7c3ce80470096 0x3c11a83db082a) (w 0xc147879d0032 0x7e001828f0f1e 0x5fc0a28c0701c9 0x51453280e48053)))) (q (q (q (w 0xf74072402b82fe 0x377c4d7859f0b4a 0x68c014838b09fa 0xa60288a89060e) (w 0x15c544802b1ed5 0x1e1c077883e8057 0x3a01ec81b10be 0x3ea015c0190056)) (q (w 0x3f8c060823b011a 0x1d02021c1890b42 0x226c15d8043014e 0x1d4a024c8210f72) (w 0x105c22789a50086 0x44c1d4808b00da 0x322a024ca890092 0x4b4021872d082e))) (q (q (w 0x1243c1879f0f1a 0xc01e802b07b6 0xa402b80510b56 0x3c00c801f045e) (w 0x1abc20980e0807b 0x10c1ed87430752 0x1e3c4d3888b0056 0x2a24001803d1086)) (q (w 0xa402b80510b56 0x3c00c801f045e 0x2bd2015c039003f 0x2c5c529403984e6) (w 0xe2c4a8818f06be 0xb5c212838d0046 0xe6139800f0072 0x3c00181e50015))))) (q (q (q (q (w 0xf600f802b0702 0xf4516809905bd 0x7c139803900ae 0xc0058019045e) (w 0xae1c0802b001e 0xac3c38631107d 0x20c00fc01f15f2 0x3fc04b402b801e)) (q (w 0x54c4ad811d02ca 0x49c072805f01b6 0x1e402082d1026a 0xf600180db0b76) (w 0x265c44580a31145 0x841a5892f0112 0x10613983db0716 0x1042dd81f50079))) (q (q (w 0xac007812b00be 0x1da2015c01f0032 0x22a4455888b06b6 0x64038801e807b) (w 0x17c007802b0652 0xe404d402b803e 0xac117802915f2 0xe0400f805f024e)) (q (w 0xaba00fc019001e 0x7c2358003051e 0x4401980588053 0x422008c00f030e) (w 0x861838021057e 0x52015c2ef0935 0x8f40158023034a 0xae10581ef002e)))) (q (q (q (w 0xac09686310f71 0x82c0f780110042 0x3c00f80291512 0x82c19440218032) (w 0xa602f800f08d6 0x82c10481ef0021 0x840148a890056 0x4600c800f003e)) (q (w 0x1e7c15d89e31505 0x293c06a802f00d2 0x16ac001828f012a 0x6403780190022) (w 0x293c118401f8022 0x6404a801f04e6 0x34c462780b30022 0x4404a801f0262))) (q (q (w 0xcc290401f8032 0x8bc2e983090262 0x254007801f043e 0x440fb80190022) (w 0x9b2007c00f0032 0x20544068eef052e 0x1fec3d288091022 0x462748003000a)) (q (w 0x1e5477782971405 0x1e743bd87910f06 0x66001828f0f32 0x228400fceef0521) (w 0xed437488a5113a 0x861658637069e 0x16a402785b103d5 0x120c0a98157018a))))))) (q (q (q (q (q (q (w 0x1c06b8551023e 0xd401081cd0012 0x13a400c83b50dd2 0x73402d8011001e) (w 0x13a400c80350042 0x4649a800f0022 0x1400cc025101d 0x943cb4021801e)) (q (w 0x233c00f88c48053 0xd3c1da86e91162 0x18ba00fc2cb0c6e 0x256c13b81010456) (w 0x1cc007402b81b6 0x7c469402f8022 0x3c008802f004a 0x1e0c55d80628023))) (q (q (w 0xc14783b50cb6 0x3c16586370ab2 0x16a200fc003051e 0x32dc0a681570a26) (w 0xbe00280030ff6 0x1fec017825b0eb5 0xed432d80050006 0xfdc06480bc805f)) (q (w 0xe3478883210e6a 0x2e2c1da88151986 0xbc40380a107ca 0x1400187fb003e) (w 0x8140e88302805f 0xad415b80670406 0xbc02a85e30f4e 0xed4165865b0c6e)))) (q (q (q (w 0x202400187fb003e 0xbe0078005101a 0xed432d8abb00c1 0x2e5475988368067) (w 0x389c0198e91101e 0x1fec1e9802f15e2 0x4400780050006 0x2184411402f803e)) (q (w 0xda2019c02f0006 0xe6023808915aa 0x196c020c5ab0931 0xcc01c8043876a) (w 0x2762019c01f005e 0x11ec1658637008e 0xce0078033005e 0xafc06d8677013d))) (q (q (w 0x55c15d83fc8093 0xd1c01681490802 0x404567805b071a 0x2400383391522) (w 0x7c01980d70aa2 0xbc16586010022 0x7d41b18b948013 0x1c008801f1c4e)) (q (w 0x16c00483290066 0x260198011003e 0x2494129834b1471 0x205a008c1d3066e) (w 0x1fec2d588051916 0x2054004821b0006 0xbe0028807000a 0x86c2d5800318e1))))) (q (q (q (q (w 0x2eac1d140338012 0x24025c0db16ce 0x1a2c49e404f803e 0xbac1b5865b0cd6) (w 0x18b43a980518532 0x29d41a28f6b0236 0x226c16483a90896 0x12b41c087d71182)) (q (w 0xf6c00f8c690b56 0xcc004821b009e 0x1ab43784057805e 0xa541f3876702ae) (w 0xf6c02b82bb059e 0x2410d801f009e 0x217a019c02f0066 0xcc0098017016e))) (q (q (w 0x7c0048c690b56 0x4e017804f07b6 0x55c4b18e07136d 0x5c5578742802f) (w 0xf445582bb0ac2 0x31a400180131046 0x7c2d5804f07b6 0x4e1c0802f0012)) (q (w 0x6e200bcad50c59 0x5c0f082630d42 0xaec164808f018e 0x22a44708d910752) (w 0x4c44c88310fa6 0xc634804f07b6 0x7c2d584ad0702 0x4e1058009005e)))) (q (q (q (w 0x2bc400840178042 0xb2c1e983db0c6e 0x209441588210206 0x12b400783810006) (w 0x38c5b940218436 0x5540ab80a10e96 0xbe02a86ad023a 0x46c31680510e95)) (q (w 0x112c3b8802f1ed6 0xf6c16483a908a2 0x31a425683810096 0x5c010821b003e) (w 0x213c3e388b10012 0x3c01280131126 0x11ec009800f0122 0x2352010c013001e))) (q (q (w 0x86c63888931916 0x2845b6402f8006 0xce02a8677071a 0xf6c01984711ed5) (w 0x2bc44da8a770022 0xb2c1e98b8b0c6e 0x86c235802f07ca 0x5c0048013001e)) (q (w 0x2a52004c021003e 0x46001882308d6 0x3c00880090121 0xffa004c0210026) (w 0x9c00c40118322 0x72009c00f000a 0x3bbc00bc7d71182 0x3c2d5814f1252)))))) (q (q (q (q (q (w 0x7e58d89a68033 0x18dc12f834f0039 0x53c1da82cb0dd2 0x6438d401d801e) (w 0xa200ec01d001e 0x7600e800f0032 0x20ca010caa50f3d 0x16ac0078003002e)) (q (w 0x5c777804c802f 0x16242e840178b56 0x148c0c585370b36 0xd4422481e5145a) (w 0x103400780131512 0x2400e80030016 0x22c4226400b8702 0x9400780031056))) (q (q (w 0x5ca00bc00f002e 0x16ac09885d3175e 0xe2a014c4d318f6 0x66c3cf402f91d2) (w 0x1e0c004878d0016 0x5c00c878f0006 0x2c23580208017 0x3c00c879703a6)) (q (w 0x2e00b80030f06 0x663c180291251 0x11ac3c680b90f3d 0x1e0c3c7800b0032) (w 0x4c0048003002e 0x3404767400b803a 0x66001894c802f 0x76001807d09e6)))) (q (q (q (w 0x41440240218b56 0x2044748880f0a9a 0x5a014c00f000a 0xb2c31b8029038e) (w 0x740108009001e 0x203c34b8492802f 0x1400187fb100e 0x760108017001e)) (q (w 0xac3168fcd0301 0x3bbc02a83ed1136 0x2a240058b1b0756 0x642508a030822) (w 0x74235800f00fa 0x11c400180170042 0x5e00b801d0016 0x9c4da8345035d))) (q (q (w 0x1f401b80170016 0x6600585ab0006 0x32e439b818d04a9 0xf6c081840d082e) (w 0x20944118a051436 0x11ac25683810006 0x2c00b803b03e2 0x36c5b3401d8012)) (q (w 0xc427688e28043 0xa7c192854502ee 0x130c2af86cf0dc6 0x16942d081f90c96) (w 0x1034207841706c2 0x841ed83a90206 0xe6412f824d0782 0xe0400285a91406))))) (q (q (q (q (w 0x12b40058587001e 0xb2c31b83b50dd2 0x399c00483c314fa 0xec0f8846b0b62) (w 0xb2c31b801d002e 0x3c23d800f0032 0xc00f401d8032 0xdbc28889aa803f)) (q (w 0x17a420781bb049e 0x322c1ce84dd0bba 0x3ee4467844f0576 0x3c1cf889511b6) (w 0x114c000402187b6 0xe742ee834908aa 0x222c45581d30576 0x8445288871146))) (q (q (w 0x7c02a8a1b006a 0x2c2c38005003a 0x3c00c8017095a 0x6004803b1512) (w 0x3c00bc0d10661 0x600580010076 0x36c0ae84870809 0x2c000800f0422)) (q (w 0x6600480131512 0x2d4408b840f0f11 0x293422785c70eae 0x20cc410801907b6) (w 0x13a41c08003104a 0x269200cc20b0b56 0xd147778a89002e 0x3c00580130b56)))) (q (q (q (w 0x10c41140178032 0x17200bc003002e 0x28b40b28a630382 0x11cc59b80770102) (w 0x109406c827702ba 0x3c00180db067a 0x241c0809b1512 0xfea00cc00b08d6)) (q (w 0x26d41bf83430316 0x3154544800f0032 0x4c00583810136 0x5ca007c0010012) (w 0x134c2e98baf18f6 0x42358131001e 0x3e00b80090026 0x66007801715f1))) (q (q (w 0x1eaa00eca890091 0xd0c4d2401f8686 0x642458005003a 0x4c544800f0016) (w 0x7400f8eef0002 0x2c00c848b000a 0xc00080131512 0x64009800b08e2)) (q (w 0x36362800c803b 0x2a240068055005d 0x4c005800f002e 0x24000801d09a6) (w 0x4c005801908e2 0xd02004cd750003 0x6c06d8279012a 0x35c258400b8002))))))))) (q (q (q (q (q (w 0x3e0018314801b 0x102c1a0802d04f1 0x4e00080db084e 0x258c59b803f1ed5) (w 0x472940179c2e 0x7600081b48033 0x7e00180011a9d 0x397200cc01d0031)) (q (w 0x254117813101d6 0x97200ec13f043e 0x134c00e8009000a 0xe4430401d8012) (w 0x40028c4c8043 0x11dc2f18822804f 0x41da865b0d56 0x269a014c0030822))) (q (q (w 0x4a47038ad5008e 0x31c10681570c5a 0x6e00d84ba8057 0x4014858307b6) (w 0x31c01580030822 0x287c3a14029804e 0x164c41188a91156 0x4001865b0d56)) (q (w 0x16ac01483b5005b 0x400d40298032 0x21cc53688ca8037 0xf6c6c784150d32) (w 0x10644c3861d0036 0xae40bd401b8002 0x6c41187690452 0x9c00180c70056)))) (q (q (q (w 0x192017c2cb0c02 0x1c022805303c6 0x860018020800f 0x1c01084691045) (w 0x24001812b005e 0x1e0148019004e 0xac208801b0b05 0xed4003802d018e)) (q (w 0x6400180270052 0x3a440428804800f 0x3bbc40b85ab101e 0x2004406841915ce) (w 0x400280030ff6 0x265c1f088a2800b 0x208c432888b0082 0x2b9c1da865b0006))) (q (q (w 0x258a00dc0010832 0x31c0ff8157022a 0xf6c2d5802d08ee 0x1ac41da80050026) (w 0x6c00180011392 0x4e1bc873c800b 0x6c00280251b1d 0x1600c8001000e)) (q (w 0x30c7b580d108b1 0x1e04a801918d2 0x1c098814303cd 0x1400c8001004e) (w 0x40018d4c800f 0x27641ca80128037 0x474316802d0b56 0x1c00081ff1ed6))))) (q (q (q (q (w 0x64002802718d2 0xb2c31b83b50036 0x41ca800e800b 0x11ea002c01b000a) (w 0x1c00288230086 0x55c00b40058006 0x381c0f48f6a800f 0x3e00c8027001a)) (q (w 0x4e54a800105e5 0x2c5c1db80230029 0x406d800b138e 0x9c006822f003a) (w 0x2e00c80050012 0x21b4381848f195d 0xea422585ab03f2 0x21ac77788630242))) (q (q (w 0x105c1a8839506da 0x5e450381fd1b0e 0x3c00f85870002 0xf6c013800d000e) (w 0x741e18a7d0a82 0x3e00580050032 0x1cf43a0809d0e91 0xf945c58140802b)) (q (w 0x6e04e888a802f 0x5c1ba82bd082e 0x3c10680a1002a 0x2c1ed83e51716) (w 0x4013800d000e 0x2e0028019003a 0x134c0d38e3300e9 0x2406d80d904f2)))) (q (q (q (w 0x64a006c00103fe 0xfd455d836d074a 0x219c1ba83510b5a 0x7c1f28b8b0cb6) (w 0xe541ed8001076a 0x6c450400f8246 0x2845c5800f10ca 0x40ff80d907ca)) (q (w 0x4c2007c00d07b6 0x3400783e9024a 0x9c0028009000e 0x1600580190002) (w 0x9c00280110169 0x2072002c0190016 0x1d8c00180010f6a 0x600283950002))) (q (w 0xc41185710ed1 0x4a000c001000a 0x358c000801f08d6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h92 h95 h109 h112 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2400177 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4038,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2211,Z3339⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1398,(R u63 Z2398 63),Z3684⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2736,Z3847⟩,⟨(R u82 Z903 82),Z1958,Z3015,Z3964⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4069 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1223,Z2242,Z3489⟩,⟨⟨Z512,(R Z4135 u112 112),Z512,Z512⟩,Z1420,(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R (R Z670 u93 93) u109 109),Z1746,Z2783,Z3882⟩,⟨Z941,Z2064,(R (R (R Z3120 u92 92) u123 123) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4085 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1283 u93 93),(R Z2297 u61 61),Z3575⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,(R u29 Z1508 29),(R (R Z2646 u119 119) u123 123),Z3787⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1795,Z2912,(R Z3930 u109 109)⟩,⟨(R u82 Z997 82),(R Z2115 u109 109),(R Z3201 u61 61),Z4004⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4103,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1341,Z2345,Z3617⟩,⟨⟨Z560,Z4167,Z560,Z560⟩,Z1619,Z2693,Z3813⟩,⟨(R (R Z827 u72 72) u112 112),Z1894,Z2966,Z3948⟩,⟨(R Z1071 u93 93),(R u98 Z2161 98),(R u63 Z3270 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,(R (R Z2221 u111 111) u123 123),Z3437⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,Z1402,(R u40 Z2446 40),Z3706⟩,⟨(R u29 Z626 29),(R u98 (R u65 Z1694 65) 98),Z2753,Z3858⟩,⟨(R u82 Z910 82),(R (R Z2006 u104 104) u111 111),Z3085,Z3969⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1234 u72 72),Z2257,Z3496⟩,⟨⟨Z520,(R Z4139 u112 112),Z520,Z520⟩,(R u29 Z1464 29),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R Z694 u16 16),(R Z1768 u36 36),Z2801,Z3886⟩,⟨Z960,Z2076,(R u127 (R u125 Z3151 125) 127),Z3987⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4091,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1293 18),Z2329,Z3582⟩,⟨⟨Z545,Z4155,Z545,Z545⟩,Z1514,Z2656,Z3793⟩,⟨Z755,(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z3934⟩,⟨Z1023,(R u34 Z2122 34),(R u125 Z3211 125),Z4008⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4107,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1363 u31 31) u59 59),Z2374,Z3632⟩,⟨Z568,(R (R (R Z1630 u16 16) u24 24) u31 31),Z2700,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z2972,(R Z3952 u112 112)⟩,⟨(R u18 Z1083 18),Z2172,(R u63 Z3274 63),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1179 u95 95) u119 119),Z2226,Z3458⟩,⟨⟨Z492,(R Z4127 u109 109),Z492,Z492⟩,Z1407,Z2511,Z3721⟩,⟨Z633,(R u98 Z1731 98),Z2762,Z3866⟩,⟨Z917,(R u40 Z2013 40),Z3091,Z3973⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4077,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u29 Z1247 29),Z2269,Z3539⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z720,Z1778,Z2859,Z3921⟩,⟨Z964,Z2086,Z3177,Z3994⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4095,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u18 Z1306 18),Z2333,Z3593⟩,⟨⟨Z550,Z4159,Z550,Z550⟩,Z1540,(R Z2673 u36 36),Z3800⟩,⟨(R (R Z774 u95 95) u111 111),Z1866,(R u125 Z2945 125),Z3938⟩,⟨(R u29 Z1037 29),(R u34 Z2134 34),(R Z3229 u128 128),Z4012⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4111,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1381,(R (R Z2378 u109 109) u112 112),Z3639⟩,⟨Z592,(R (R Z1653 u92 92) u95 95),Z2719,Z3832⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z2990,Z3956⟩,⟨(R u82 Z1109 82),(R Z2191 u59 59),Z3321,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4065,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1212,Z2233,Z3464⟩,⟨⟨(R Z507 u66 66),(R Z4131 u109 109),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1413,Z2538,Z3733⟩,⟨Z640,(R u98 Z1739 98),Z2778,Z3875⟩,⟨Z934,(R u40 Z2025 40),(R Z3096 u59 59),Z3977⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4081,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1264,Z2281,Z3559⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,(R u29 Z1503 29),Z2630,Z3771⟩,⟨Z724,Z1790,(R (R Z2907 u119 119) u128 128),Z3926⟩,⟨Z969,Z2100,Z3197,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z343,Z4099,Z343,Z343⟩,(R u82 Z1331 82),Z2341,Z3613⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,Z1546,Z2681,Z3806⟩,⟨Z806,Z1875,(R u125 Z2956 125),Z3943⟩,⟨Z1052,(R u98 Z2152 98),(R u63 Z3266 63),Z4016⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4115 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z2390 63),Z3651⟩,⟨(R Z614 u92 92),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3840⟩,⟨(R u18 Z891 18),(R u98 Z1948 98),Z2995,Z3960⟩,⟨(R u82 Z1119 82),(R Z2196 u59 59),Z3331,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4039,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1399,(R u63 Z2399 63),Z3686⟩,⟨(R u29 Z621 29),(R u34 (R u1 Z1669 1) 34),(R u125 Z2744 125),Z3848⟩,⟨(R u82 Z906 82),(R (R Z1984 u7 7) u55 55),Z3016,Z3966⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4070 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1226,(R Z2247 u36 36),Z3491⟩,⟨⟨Z515,(R Z4136 u112 112),Z515,Z515⟩,(R u29 Z1452 29),(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨Z671,Z1763,Z2793,Z3883⟩,⟨Z948,Z2065,(R (R Z3121 u92 92) u123 123),Z3982⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4086 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1286 u93 93),(R Z2299 u61 61),Z3577⟩,⟨⟨Z542,Z4152,Z542,Z542⟩,(R u29 Z1509 29),Z2647,Z3789⟩,⟨(R (R Z750 u7 7) u31 31),Z1796,Z2922,(R Z3931 u112 112)⟩,⟨(R u82 Z1000 82),(R Z2116 u109 109),(R u125 Z3208 125),Z4005⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z4104 u109 109),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1343,Z2348,Z3618⟩,⟨Z562,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2696,Z3816⟩,⟨(R (R Z828 u72 72) u112 112),(R Z1903 u109 109),Z2968,Z3949⟩,⟨(R Z1074 u93 93),(R u98 Z2163 98),(R u63 Z3271 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R (R Z2222 u111 111) u123 123),Z3441⟩,⟨⟨Z486,(R (R Z4124 u109 109) u112 112),Z486,Z486⟩,Z1403,(R Z2458 u16 16),Z3716⟩,⟨(R u29 Z628 29),(R u98 (R u65 Z1695 65) 98),Z2755,Z3860⟩,⟨(R u82 Z912 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3086,Z3970⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2258,Z3498⟩,⟨⟨Z522,(R Z4140 u112 112),Z522,Z522⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R (R Z695 u6 6) u16 16),(R Z1769 u36 36),Z2802,Z3918⟩,⟨Z961,Z2077,(R u127 (R u125 Z3152 125) 127),Z3988⟩⟩,⟨⟨⟨Z244,Z4092,Z244,Z244⟩,(R u18 Z1297 18),Z2330,Z3587⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1515,Z2665,Z3794⟩,⟨(R Z771 u95 95),Z1852,(R (R Z2938 u59 59) u61 61),Z3935⟩,⟨(R u29 Z1025 29),(R u34 Z2125 34),(R u125 Z3212 125),Z4009⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1364 u31 31) u59 59),Z2375,Z3633⟩,⟨(R u4 Z573 4),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2706,Z3828⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z2977,Z3953⟩,⟨(R u18 Z1094 18),Z2174,Z3317,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4047,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1180 u95 95) u119 119),Z2227,Z3460⟩,⟨⟨Z497,(R Z4128 u109 109),Z497,Z497⟩,Z1410,Z2512,Z3722⟩,⟨(R u29 Z634 29),(R u98 Z1732 98),Z2767,Z3868⟩,⟨Z922,(R u40 Z2019 40),(R Z3092 u59 59),Z3974⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4078,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u29 Z1248 29),(R Z2270 u112 112),Z3540⟩,⟨⟨Z529,Z4144,Z529,Z529⟩,Z1500,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z721,Z1779,(R (R Z2881 u24 24) u55 55),Z3922⟩,⟨Z965,Z2088,Z3192,Z3995⟩⟩,⟨⟨⟨Z340,Z4096,Z340,Z340⟩,(R u82 Z1319 82),Z2335,Z3594⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,Z1541,Z2678,Z3801⟩,⟨(R (R Z775 u95 95) u111 111),Z1867,Z2946,Z3939⟩,⟨(R u29 Z1038 29),(R u98 Z2145 98),(R u63 Z3235 63),Z4013⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1388 u92 92) u95 95),(R (R Z2379 u109 109) u112 112),Z3641⟩,⟨Z598,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z2991,Z3957⟩,⟨(R u82 Z1113 82),Z2192,Z3325,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4066,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1213,Z2235,Z3465⟩,⟨⟨(R Z509 u66 66),(R Z4132 u109 109),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1414,Z2539,Z3735⟩,⟨Z645,(R u98 Z1740 98),Z2779,Z3879⟩,⟨Z935,(R u40 (R u8 Z2026 8) 40),Z3111,Z3978⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4082,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1265,Z2283,Z3561⟩,⟨⟨Z533,Z4148,Z533,Z533⟩,(R u29 Z1504 29),(R (R Z2641 u119 119) u123 123),Z3773⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1791,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3927⟩,⟨(R u18 Z972 18),Z2106,(R Z3198 u61 61),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z344,Z4100,Z344,Z344⟩,(R u82 Z1332 82),Z2342,Z3614⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,(R Z1548 u93 93),Z2682,Z3808⟩,⟨Z809,Z1877,(R u125 Z2957 125),Z3944⟩,⟨Z1053,(R u98 Z2154 98),(R u63 Z3267 63),Z4017⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1393 u95 95) u123 123),(R u63 Z2392 63),Z3661⟩,⟨(R (R Z615 u68 68) u92 92),Z1659,(R u125 Z2731 125),Z3841⟩,⟨(R u18 Z894 18),(R u98 Z1949 98),Z3003,Z3961⟩,⟨(R u82 Z1120 82),Z2198,Z3333,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4040 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3422⟩,⟨⟨(R u65 Z452 65),Z4121,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1400,(R u63 Z2401 63),Z3697⟩,⟨Z622,(R u98 (R u65 Z1689 65) 98),(R u125 Z2746 125),Z3849⟩,⟨(R u82 Z907 82),Z1997,Z3017,Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1229 u72 72),Z2252,Z3493⟩,⟨⟨Z518,(R Z4137 u112 112),Z518,Z518⟩,(R u29 Z1453 29),(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨Z677,Z1765,Z2794,Z3884⟩,⟨Z950,Z2067,(R (R (R Z3122 u92 92) u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4089,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1287 u93 93),(R Z2300 u61 61),Z3578⟩,⟨⟨Z543,Z4153,Z543,Z543⟩,(R u29 Z1510 29),Z2652,Z3791⟩,⟨Z751,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3932⟩,⟨(R u82 Z1009 82),Z2117,(R u125 Z3209 125),Z4006⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z4105 u112 112),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1344,Z2354,Z3619⟩,⟨Z564,(R (R Z1628 u24 24) u31 31),Z2697,Z3817⟩,⟨(R (R Z829 u72 72) u112 112),Z1905,Z2969,Z3950⟩,⟨Z1076,Z2166,(R u63 Z3272 63),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1161,Z2223,Z3452⟩,⟨⟨Z489,(R Z4125 u109 109),Z489,Z489⟩,Z1404,Z2488,Z3718⟩,⟨(R u29 Z630 29),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2756,Z3861⟩,⟨(R u82 Z914 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3087,(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1236 29),Z2259,Z3536⟩,⟨⟨Z524,Z4141,Z524,Z524⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2594,Z3759⟩,⟨Z709,(R Z1770 u36 36),Z2804,Z3919⟩,⟨Z962,Z2080,(R u127 (R u125 Z3161 125) 127),Z3991⟩⟩,⟨⟨⟨Z293,Z4093,Z293,Z293⟩,(R u18 Z1299 18),Z2331,Z3589⟩,⟨⟨Z547,Z4157,Z547,Z547⟩,Z1538,(R Z2670 u36 36),Z3797⟩,⟨(R Z772 u111 111),Z1854,(R u125 Z2943 125),Z3936⟩,⟨Z1027,(R u34 Z2126 34),Z3221,Z4010⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2376 u109 109) u112 112),Z3635⟩,⟨Z575,(R (R Z1632 u16 16) u24 24),Z2707,Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1916 34) 40),Z2978,Z3954⟩,⟨(R u82 Z1103 82),Z2179,Z3318,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1181 u95 95) u119 119),Z2229,Z3462⟩,⟨⟨Z498,(R Z4129 u109 109),Z498,Z498⟩,Z1411,Z2525,Z3724⟩,⟨(R u29 Z637 29),(R u98 Z1735 98),Z2768,Z3873⟩,⟨Z924,(R u40 (R u8 Z2020 8) 40),(R Z3093 u59 59),Z3975⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4079,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u29 Z1254 29),(R Z2271 u112 112),Z3542⟩,⟨⟨Z530,Z4145,Z530,Z530⟩,(R u29 Z1501 29),(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z722,Z1780,Z2898,Z3923⟩,⟨Z966,Z2093,Z3195,Z3996⟩⟩,⟨⟨⟨Z341,Z4097,Z341,Z341⟩,(R u82 Z1322 82),Z2337,Z3595⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1542,Z2679,Z3803⟩,⟨(R (R Z776 u95 95) u111 111),Z1868,Z2948,Z3940⟩,⟨Z1039,(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4014⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z2385 63),Z3642⟩,⟨Z604,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z2992,Z3958⟩,⟨(R u82 Z1114 82),(R Z2193 u59 59),Z3327,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4067,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,Z2236,Z3467⟩,⟨⟨(R Z510 u66 66),(R Z4133 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1415,(R u34 (R u18 Z2551 18) 34),Z3737⟩,⟨Z646,(R u98 Z1742 98),Z2781,Z3880⟩,⟨Z936,(R u40 (R u8 Z2027 8) 40),(R (R Z3118 u123 123) u128 128),Z3979⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4083 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1277,Z2285,Z3572⟩,⟨⟨Z534,Z4149,Z534,Z534⟩,(R u29 Z1506 29),(R (R Z2642 u119 119) u123 123),Z3774⟩,⟨(R (R Z747 u16 16) u31 31),Z1792,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3928⟩,⟨(R u18 Z974 18),(R Z2111 u109 109),(R Z3199 u61 61),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z345,Z4101,Z345,Z345⟩,(R u82 Z1334 82),Z2343,Z3615⟩,⟨⟨Z558,Z4165,Z558,Z558⟩,(R Z1551 u93 93),Z2690,Z3809⟩,⟨Z815,Z1881,(R Z2962 u123 123),Z3946⟩,⟨Z1065,(R u98 Z2157 98),(R u63 Z3268 63),Z4019⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1395,(R u63 Z2394 63),Z3665⟩,⟨(R (R Z616 u68 68) u92 92),(R u34 (R u1 Z1663 1) 34),(R u125 Z2734 125),Z3842⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),Z3004,Z3962⟩,⟨(R u82 Z1121 82),Z2200,Z3335,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4041 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2220 u123 123),Z3428⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1401,(R u63 Z2402 63),Z3704⟩,⟨(R u29 Z624 29),(R u98 (R u65 Z1692 65) 98),(R Z2749 u119 119),Z3854⟩,⟨(R u82 Z909 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3071,Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1231 u72 72),Z2253,Z3495⟩,⟨⟨Z519,(R Z4138 u112 112),Z519,Z519⟩,(R u29 Z1455 29),(R u98 (R u82 Z2583 82) 98),Z3747⟩,⟨Z681,Z1766,Z2795,Z3885⟩,⟨Z952,Z2070,(R (R Z3123 u92 92) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4090,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,(R Z2302 u61 61),Z3579⟩,⟨⟨Z544,Z4154,Z544,Z544⟩,Z1513,Z2654,Z3792⟩,⟨Z752,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3933⟩,⟨(R (R Z1021 u68 68) u92 92),(R u34 Z2119 34),(R u125 Z3210 125),Z4007⟩⟩,⟨⟨⟨Z406,Z4106,Z406,Z406⟩,Z1349,Z2355,Z3620⟩,⟨Z565,(R (R Z1629 u16 16) u31 31),Z2699,Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1906 34) 40),Z2971,(R Z3951 u109 109)⟩,⟨(R u18 Z1081 18),Z2170,(R u63 Z3273 63),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1177 u95 95) u119 119),Z2224,Z3456⟩,⟨⟨Z491,(R Z4126 u109 109),Z491,Z491⟩,Z1406,Z2499,Z3719⟩,⟨(R u29 Z632 29),(R u98 Z1730 98),Z2757,Z3864⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2010 u111 111) u119 119),Z3089,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z194,Z4076,Z194,Z194⟩,(R u29 Z1242 29),Z2265,Z3538⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z718,Z1777,Z2805,Z3920⟩,⟨Z963,Z2083,(R u125 (R (R Z3175 u93 93) u109 109) 125),Z3992⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4094,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R u18 Z1303 18),Z2332,Z3591⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,Z1539,(R Z2671 u36 36),Z3799⟩,⟨(R (R Z773 u95 95) u111 111),Z1860,(R u125 Z2944 125),Z3937⟩,⟨(R u29 Z1032 29),(R u34 Z2131 34),Z3223,Z4011⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4110,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2377 u109 109) u112 112),Z3637⟩,⟨(R Z588 u16 16),Z1646,Z2710,Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1917 34) 40),Z2989,Z3955⟩,⟨(R u82 Z1107 82),Z2185,Z3319,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1210,Z2230,Z3463⟩,⟨⟨Z501,(R Z4130 u109 109),Z501,Z501⟩,Z1412,Z2537,Z3726⟩,⟨(R u29 Z638 29),(R u98 Z1736 98),Z2776,Z3874⟩,⟨Z926,(R u40 (R u8 Z2021 8) 40),(R Z3094 u59 59),Z3976⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1259,(R Z2275 u112 112),Z3543⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,(R u29 Z1502 29),Z2624,Z3765⟩,⟨Z723,Z1789,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3925⟩,⟨Z967,Z2094,Z3196,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z342,Z4098,Z342,Z342⟩,(R u82 Z1323 82),Z2339,Z3596⟩,⟨⟨Z555,Z4162,Z555,Z555⟩,Z1545,Z2680,Z3805⟩,⟨Z804,Z1872,(R u125 Z2955 125),Z3942⟩,⟨(R u29 Z1043 29),(R u98 Z2151 98),(R u63 Z3265 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4114 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z2388 63),Z3644⟩,⟨(R (R Z612 u68 68) u92 92),(R (R Z1656 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),Z2994,Z3959⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),Z3328,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4068,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1217,Z2239,Z3488⟩,⟨⟨(R Z511 u66 66),(R Z4134 u112 112),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1418,(R u34 (R u18 Z2557 18) 34),Z3738⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 (R Z1745 u66 66) 98),Z2782,Z3881⟩,⟨Z937,(R u40 (R u8 Z2031 8) 40),(R (R (R Z3119 u92 92) u123 123) u128 128),Z3980⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4084 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1282 u93 93),Z2294,Z3574⟩,⟨⟨Z539,Z4150,Z539,Z539⟩,(R u29 Z1507 29),(R (R Z2645 u119 119) u123 123),Z3786⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),Z1794,(R (R Z2911 u104 104) u128 128),Z3929⟩,⟨(R u18 Z985 18),(R Z2112 u109 109),(R Z3200 u61 61),Z4003⟩⟩,⟨⟨⟨Z346,Z4102,Z346,Z346⟩,(R Z1337 u92 92),Z2344,Z3616⟩,⟨⟨Z559,Z4166,Z559,Z559⟩,Z1606,Z2691,Z3810⟩,⟨(R (R Z825 u72 72) u112 112),Z1882,Z2965,Z3947⟩,⟨(R Z1070 u93 93),(R u98 Z2158 98),(R u63 Z3269 63),Z4020⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1397,(R u63 Z2396 63),Z3683⟩,⟨(R (R Z617 u68 68) u92 92),(R u34 (R u1 Z1666 1) 34),(R u125 Z2735 125),Z3845⟩,⟨(R u82 Z902 82),(R Z1955 u104 104),Z3007,Z3963⟩,⟨Z1129,Z2205,Z3337,Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
