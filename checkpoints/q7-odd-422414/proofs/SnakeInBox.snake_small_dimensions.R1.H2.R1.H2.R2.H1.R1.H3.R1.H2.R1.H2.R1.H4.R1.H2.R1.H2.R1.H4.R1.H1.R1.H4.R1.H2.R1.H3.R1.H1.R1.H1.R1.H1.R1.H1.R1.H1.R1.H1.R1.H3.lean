import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1337628 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 56630687883271) (lf 1121531563521802424) (lf 9518817198302440800262)) (node (lf 84628054252200188107210772) (lf 8855446076609906933904) (lf 3408225) (lf 84628054252200188107210772)) (node (lf 100617059360903) (lf 1843297) (lf 119857237147676) (lf 100617059360903)) (node (lf 101717107957927) (lf 1941613) (lf 16644874360) (lf 101717107957927))) (node (node (lf 13355901063) (lf 15638012041) (lf 3162371) (lf 13355901063)) (node (lf 85837127663781805736280076) (lf 16443449557) (lf 3408241) (lf 85837127663781805736280076)) (node (lf 11879686315) (lf 106993846205060452603936802) (lf 1875998) (lf 11879686315)) (node (lf 136901614297269) (lf 1657386792527724592) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1171471) (lf 14027432139) (lf 3195173) (lf 1171471)) (node (lf 18143888220177) (lf 136904298930329) (lf 3219847) (lf 18143888220177)) (node (lf 62125695672337) (lf 1612345848116068390) (lf 1425494) (lf 62125695672337)) (node (lf 139101174472885) (lf 1108019114164240562) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 12013723795) (lf 999913480378695822) (lf 3408207) (lf 12013723795)) (node (lf 1400995) (lf 51133398294557) (lf 15369109520) (lf 1400995)) (node (lf 133602945179827) (lf 9150666052579048063176) (lf 827450) (lf 133602945179827)) (node (lf 106115489988768) (lf 9298276040562678857908) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 1204363) (lf 5973286983) (lf 2072701) (lf 1204363)) (node (lf 6789122479188201341064) (lf 63227757764691) (lf 3514795) (lf 6789122479188201341064)) (node (lf 1384489) (lf 1585320401054597152) (lf 286750) (lf 1384489)) (node (lf 135801968320663) (lf 110016824868412175078228012) (lf 136355548954736) (lf 135801968320663))) (node (node (lf 1138699) (lf 50033081278475) (lf 3482023) (lf 1138699)) (node (lf 8117414157133615939732) (lf 1540279456911474710) (lf 3506545) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 1089997568963535010) (lf 16241279006) (lf 12685025453)) (node (lf 101717107875993) (lf 132506990739632) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 113811198713999) (lf 15906611405) (lf 3162411) (lf 113811198713999)) (node (lf 106113677893785) (lf 1558296054712647706) (lf 3441021) (lf 106113677893785)) (node (lf 132503030849709) (lf 1108013067185733798) (lf 15704899690) (lf 132503030849709)) (node (lf 1135011022027194524) (lf 68727597867093) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 10182981059645553156114) (lf 53331750412305) (lf 3359063) (lf 10182981059645553156114)) (node (lf 1384611) (lf 68725987057693) (lf 138548129792016) (lf 1384611)) (node (lf 7852171315) (lf 9150666052578913616040) (lf 16107044922) (lf 7852171315)) (node (lf 811075) (lf 16577880247) (lf 811075) (lf 811075)))) (node (node (node (lf 4764803079) (lf 14564270279) (lf 1711436585662906428) (lf 4764803079)) (node (lf 50029859676187) (lf 133604958691475) (lf 3424615) (lf 50029859676187)) (node (lf 15637815465) (lf 123710025113761) (lf 475166) (lf 15637815465)) (node (lf 9076626847213796245654) (lf 139104127639725) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10403045515) (lf 129207314800843) (lf 3293461) (lf 10403045515)) (node (lf 10551681742394114621454) (lf 1777753) (lf 3375481) (lf 10551681742394114621454)) (node (lf 97318524510375) (lf 1876195) (lf 475171) (lf 97318524510375)) (node (lf 106115288604825) (lf 1666395641519816786) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 26939175854093) (lf 1504246261309030414) (lf 3547567) (lf 26939175854093)) (node (lf 123708011454617) (lf 8191345281055680184474) (lf 3383707) (lf 123708011454617)) (node (lf 132504104607919) (lf 66527500754985) (lf 16912859260) (lf 132504104607919)) (node (lf 483359) (lf 136905641320629) (lf 483359) (lf 483359))) (node (node (lf 47830836387863) (lf 132505178595533) (lf 3490135) (lf 47830836387863)) (node (lf 1482921) (lf 123709890977997) (lf 11678187544) (lf 1482921)) (node (lf 16443154611) (lf 130307900334251) (lf 128656685744206) (lf 16443154611)) (node (lf 1745101) (lf 1693419988130267224) (lf 1745101) (lf 1745101)))) (node (node (node (lf 10134610055) (lf 15638077641) (lf 139104597278908) (lf 10134610055)) (node (lf 85772310036618) (lf 5704933397) (lf 3359083) (lf 85772310036618)) (node (lf 129204361732267) (lf 1013431976446263456) (lf 704542) (lf 129204361732267)) (node (lf 66524279119897) (lf 9298240007367613317292) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 15944059559947) (lf 981897982156300426) (lf 3440927) (lf 15944059559947)) (node (lf 53328528793629) (lf 66526963769369) (lf 3473785) (lf 53328528793629)) (node (lf 96768768688270) (lf 1892455) (lf 16912769148) (lf 96768768688270)) (node (lf 68723570860061) (lf 1108019665061036210) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7674638256168252850316) (lf 122609573945487) (lf 3293509) (lf 7674638256168252850316)) (node (lf 352291) (lf 1810525) (lf 10939924496) (lf 352291)) (node (lf 132504104607913) (lf 132506789404841) (lf 13825065018) (lf 132504104607913)) (node (lf 106115557171361) (lf 136905641074869) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 83573018345606) (lf 132505178595473) (lf 3473755) (lf 83573018345606)) (node (lf 1026919682631073954) (lf 15101321435) (lf 15369175064) (lf 1026919682631073954)) (node (lf 16443220149) (lf 129758144512170) (lf 16643981398) (lf 16443220149)) (node (lf 56630151028807) (lf 136905775554793) (lf 56630151028807) (lf 56630151028807))))) (node (node (node (node (lf 1138823) (lf 113812943986823) (lf 9187586568371679461560) (lf 1138823)) (node (lf 84628054252200188107210760) (lf 8855446076609772716176) (lf 3440993) (lf 84628054252200188107210760)) (node (lf 127005875364007) (lf 1585320401323098192) (lf 123155772080156) (lf 127005875364007)) (node (lf 101717107859607) (lf 68727060930667) (lf 16913309820) (lf 101717107859607))) (node (node (lf 22541666230281) (lf 1663051) (lf 3187075) (lf 22541666230281)) (node (lf 85837127663781805736230924) (lf 16443482325) (lf 3441009) (lf 85837127663781805736230924)) (node (lf 12684992683) (lf 106994141370980030466244642) (lf 15435874334) (lf 12684992683)) (node (lf 106115288719529) (lf 1657386792259289136) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 43431850270727) (lf 15906480331) (lf 3227941) (lf 43431850270727)) (node (lf 53328528777241) (lf 1008925627771322520) (lf 3375485) (lf 53328528777241)) (node (lf 62125695639569) (lf 1612345298024710182) (lf 15033811040) (lf 62125695639569)) (node (lf 106115557073053) (lf 2007157) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 14161207443) (lf 999912930287337614) (lf 3440975) (lf 14161207443)) (node (lf 1466531) (lf 68725718605853) (lf 131951059927056) (lf 1466531)) (node (lf 133602945163411) (lf 9150666052579048063144) (lf 1876026) (lf 133602945163411)) (node (lf 106115221553312) (lf 16712130803) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 1335435) (lf 4899528713) (lf 68727329366077) (lf 1335435)) (node (lf 7969822190145161576596) (lf 63228026216531) (lf 3539297) (lf 7969822190145161576596)) (node (lf 2751782921) (lf 12986944727638820388896) (lf 1335326) (lf 2751782921)) (node (lf 828762948696850582) (lf 139104396091627) (lf 138554572243056) (lf 828762948696850582))) (node (node (lf 5033287691) (lf 99740291179273090748661770) (lf 3514795) (lf 5033287691)) (node (lf 8117414155484147122316) (lf 12617969311018801217558) (lf 3359091) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 1089999767986790562) (lf 16643981342) (lf 15906250925)) (node (lf 136901614297257) (lf 132506990543024) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 113811198697611) (lf 15906480269) (lf 3309875) (lf 113811198697611)) (node (lf 106113677893777) (lf 1558296054712582170) (lf 3473789) (lf 106113677893777)) (node (lf 106114751783081) (lf 1108012517094375590) (lf 16107552880) (lf 106114751783081)) (node (lf 532539) (lf 68727597867061) (lf 532539) (lf 532539))) (node (node (lf 99516339658901) (lf 62127843434513) (lf 3408215) (lf 99516339658901)) (node (lf 1417379) (lf 68725718556701) (lf 85772107743256) (lf 1417379)) (node (lf 7852204085) (lf 1630362445917470794) (lf 16241279034) (lf 7852204085)) (node (lf 11953940565911115726914) (lf 16577781943) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 4764852231) (lf 15638012103) (lf 1711436585126035516) (lf 4764852231)) (node (lf 50031738724379) (lf 133605361344659) (lf 3457383) (lf 50031738724379)) (node (lf 8560118009301034123400) (lf 123709890896033) (lf 12885426206) (lf 8560118009301034123400)) (node (lf 1107986675685179542) (lf 139104396091565) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 11476787339) (lf 120410416439435) (lf 3522841) (lf 11476787339)) (node (lf 1318945) (lf 66526963769431) (lf 3408249) (lf 1318945)) (node (lf 97318524510351) (lf 1908965) (lf 1335354) (lf 97318524510351)) (node (lf 136902151184537) (lf 1666395641519816754) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 44533509398541) (lf 1504245711217672206) (lf 3178821) (lf 44533509398541)) (node (lf 123708011454609) (lf 999920078253867162) (lf 83572547584016) (lf 123708011454609)) (node (lf 106114751766673) (lf 66528037642313) (lf 12214288438) (lf 106114751766673)) (node (lf 450591) (lf 139104664576181) (lf 450591) (lf 450591))) (node (node (lf 47830433718279) (lf 123709085573321) (lf 3359067) (lf 47830433718279)) (node (lf 1482925) (lf 139103322218715) (lf 10201022488) (lf 1482925)) (node (lf 12685090997) (lf 130307900137643) (lf 131955220676686) (lf 12685090997)) (node (lf 125358554317000) (lf 1693419988130267192) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 11208351879) (lf 14027399305) (lf 139104060407996) (lf 11208351879)) (node (lf 1286173) (lf 14564368595) (lf 3457387) (lf 1286173)) (node (lf 129204361715851) (lf 1013430876934635680) (lf 14630469662) (lf 129204361715851)) (node (lf 66524279021593) (lf 1974385) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 24740957921293) (lf 1053955576194228362) (lf 3473695) (lf 24740957921293)) (node (lf 18144022437905) (lf 136904298930389) (lf 3506553) (lf 18144022437905)) (node (lf 96768768655502) (lf 57731273482311) (lf 12215238710) (lf 96768768655502)) (node (lf 68723570810909) (lf 1108019665060905138) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1812127763) (lf 999913480378728646) (lf 3162443) (lf 1812127763)) (node (lf 417827) (lf 53332555817037) (lf 9664151568) (lf 417827)) (node (lf 1466419) (lf 136904835915977) (lf 704570) (lf 1466419)) (node (lf 106115557105825) (lf 9298276040563618513076) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 100065692762246) (lf 132506252353741) (lf 3539291) (lf 100065692762246)) (node (lf 1368103) (lf 15101321423) (lf 136349643374616) (lf 1368103)) (node (lf 9002857885867424759956) (lf 1062978719843958954) (lf 138553095848026) (lf 9002857885867424759956)) (node (lf 56630687899719) (lf 136905641238713) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1204359) (lf 113263121064070) (lf 1121531562716496056) (lf 1204359)) (node (lf 88520954929301) (lf 1728595) (lf 3473761) (lf 88520954929301)) (node (lf 127005338427527) (lf 1585320401323098144) (lf 136349911810076) (lf 127005338427527)) (node (lf 135802102669479) (lf 68727060930637) (lf 136355146301546) (lf 135802102669479))) (node (node (lf 900803498022609030) (lf 50033081294923) (lf 3293443) (lf 900803498022609030)) (node (lf 121506840682645) (lf 9003002018649834406036) (lf 3457393) (lf 121506840682645)) (node (lf 11611234445) (lf 133606435250403) (lf 15704342558) (lf 11611234445)) (node (lf 106115288719513) (lf 132507057856721) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 43432789811215) (lf 13758980237) (lf 3309861) (lf 43432789811215)) (node (lf 53328528777233) (lf 1794139) (lf 3391869) (lf 53328528777233)) (node (lf 106114751783085) (lf 128108608413863) (lf 1876142) (lf 106114751783085)) (node (lf 139101174472877) (lf 68727597867123) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 14161240211) (lf 1712209) (lf 3457359) (lf 14161240211)) (node (lf 1859747) (lf 68725987057749) (lf 133050571571216) (lf 1859747)) (node (lf 1089970077883973778) (lf 8855486620552901755048) (lf 15435874362) (lf 1089970077883973778)) (node (lf 614467) (lf 16712130743) (lf 614467) (lf 614467)))) (node (node (node (lf 1335443) (lf 5973352521) (lf 1711436585663037532) (lf 1335443)) (node (lf 7969822190145161560200) (lf 50033618214931) (lf 3162467) (lf 7969822190145161560200)) (node (lf 3825606697) (lf 123710025212065) (lf 1425438) (lf 3825606697)) (node (lf 1107986675685277862) (lf 132507057873101) (lf 138555109113976) (lf 1107986675685277862))) (node (node (lf 5033385995) (lf 113813212455051) (lf 3547567) (lf 5033385995)) (node (lf 8117414157133615890572) (lf 1540279456911376406) (lf 3391859) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 827491) (lf 16912449566) (lf 12684992653)) (node (lf 106115288703129) (lf 132506722107568) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 113811198697607) (lf 1504246261309063238) (lf 3211577) (lf 113811198697607)) (node (lf 123708011454621) (lf 1558295504352788506) (lf 3506557) (lf 123708011454621)) (node (lf 97318524493969) (lf 1908841) (lf 16241770610) (lf 97318524493969)) (node (lf 532511) (lf 139104933028083) (lf 532511) (lf 532511))) (node (node (lf 1237015) (lf 62128917192721) (lf 3424599) (lf 1237015)) (node (lf 1482915) (lf 68725718491165) (lf 10200793112) (lf 1482915)) (node (lf 12416622771) (lf 1630362445917470762) (lf 16643981370) (lf 12416622771)) (node (lf 1679561) (lf 1117028513516142774) (lf 1679561) (lf 1679561)))) (node (node (node (lf 4765048839) (lf 13490512009) (lf 139104664527069) (lf 4765048839)) (node (lf 120407060603027) (lf 119860996235410) (lf 3506535) (lf 120407060603027)) (node (lf 1400875) (lf 123709622460577) (lf 548894) (lf 1400875)) (node (lf 1107986125593821334) (lf 8855504637150434525356) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 13624270987) (lf 129206509461643) (lf 3522845) (lf 13624270987)) (node (lf 18144022470681) (lf 53332287348761) (lf 3424633) (lf 18144022470681)) (node (lf 97318524477583) (lf 1941733) (lf 16107462768) (lf 97318524477583)) (node (lf 11584825526706189451290) (lf 1666395641519685682) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 114909770817679) (lf 114912858300559) (lf 3195205) (lf 114909770817679)) (node (lf 1008894837687255184) (lf 999920078253801626) (lf 85771570872336) (lf 1008894837687255184)) (node (lf 132504104607917) (lf 66528037642281) (lf 12885426234) (lf 132504104607917)) (node (lf 1581121) (lf 139104933028053) (lf 1581121) (lf 1581121))) (node (node (lf 100615582834835) (lf 132505178595529) (lf 3391835) (lf 100615582834835)) (node (lf 1876141) (lf 139103322218653) (lf 10201251864) (lf 1876141)) (node (lf 16443187381) (lf 129207851638955) (lf 138552290541646) (lf 16443187381)) (node (lf 1630279) (lf 1693419988130136120) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13355835527) (lf 15638143177) (lf 2023647) (lf 13355835527)) (node (lf 85835946946058649289785356) (lf 16443416787) (lf 3244397) (lf 85835946946058649289785356)) (node (lf 1053936882281627786) (lf 1859683) (lf 15033171998) (lf 1053936882281627786)) (node (lf 94298575369917379513745432) (lf 1657386792527921232) (lf 94298575369917379513745432) (lf 94298575369917379513745432))) (node (node (lf 42333143965709) (lf 7315497035) (lf 3522847) (lf 42333143965709)) (node (lf 53328528793625) (lf 136903762026649) (lf 3539321) (lf 53328528793625)) (node (lf 96218677297294) (lf 1612345848116297798) (lf 1425466) (lf 96218677297294)) (node (lf 68723570745373) (lf 9076897096180008894642) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 10134659219) (lf 936862535504150670) (lf 3244363) (lf 10134659219)) (node (lf 811043) (lf 68725987057755) (lf 113259361976336) (lf 811043)) (node (lf 92484965266054652776169490) (lf 136905372803241) (lf 14630469690) (lf 92484965266054652776169490)) (node (lf 106115490054320) (lf 9150688575524852891828) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1253401) (lf 132506252353737) (lf 3318163) (lf 1253401)) (node (lf 10846928731713944436742) (lf 14967070927) (lf 10469228572) (lf 10846928731713944436742)) (node (lf 1499191) (lf 129758144315562) (lf 136354475212896) (lf 1499191)) (node (lf 56630687948871) (lf 136904835801273) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1335431) (lf 126457260597382) (lf 1121530463204868280) (lf 1335431)) (node (lf 119307817394327) (lf 50033618231379) (lf 3490145) (lf 119307817394327)) (node (lf 8486322021408760414342) (lf 1585320401323032608) (lf 138548935098396) (lf 8486322021408760414342)) (node (lf 100617327796375) (lf 68727060930605) (lf 133057014022256) (lf 100617327796375))) (node (node (lf 900812294115631238) (lf 58829979639883) (lf 3449251) (lf 900812294115631238)) (node (lf 121508719763613) (lf 1540279456911474758) (lf 3482023) (lf 121508719763613)) (node (lf 15906218155) (lf 1053968771944571042) (lf 16107044894) (lf 15906218155)) (node (lf 136902151184567) (lf 132506789224625) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 96216999387271) (lf 15906513101) (lf 3211559) (lf 96216999387271)) (node (lf 53328528744465) (lf 1558296054712647754) (lf 3416479) (lf 53328528744465)) (node (lf 97318524526737) (lf 1108013067185963174) (lf 15436464230) (lf 97318524526737)) (node (lf 139101174472861) (lf 66528306159669) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 29139004497941) (lf 62128917192783) (lf 3490127) (lf 29139004497941)) (node (lf 10773348927599370633250) (lf 68725987057741) (lf 136349106503696) (lf 10773348927599370633250)) (node (lf 3825639475) (lf 9150634525732254580904) (lf 15704342586) (lf 3825639475)) (node (lf 680003) (lf 16577880295) (lf 680003) (lf 680003)))) (node (node (node (lf 89070240874630) (lf 14027399367) (lf 1711436585663037500) (lf 89070240874630)) (node (lf 1269787) (lf 63227757748243) (lf 3359079) (lf 1269787)) (node (lf 15637749927) (lf 123710025179297) (lf 12214255646) (lf 15637749927)) (node (lf 1107986675685277846) (lf 132507057873069) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 13624254603) (lf 129207314784459) (lf 3383707) (lf 13624254603)) (node (lf 2080563215) (lf 1540278906820018198) (lf 3252619) (lf 2080563215)) (node (lf 15906349229) (lf 893029) (lf 1425571) (lf 15906349229)) (node (lf 136902151184565) (lf 64329148555347) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 927820697673220230) (lf 1504246261309063182) (lf 3522875) (lf 927820697673220230)) (node (lf 106113677861009) (lf 999920078253867210) (lf 3539325) (lf 106113677861009)) (node (lf 106114751783057) (lf 66528037642343) (lf 16644423800) (lf 106114751783057)) (node (lf 483383) (lf 136905641320661) (lf 483383) (lf 483383))) (node (node (lf 47830433718291) (lf 123709085573325) (lf 3473751) (lf 47830433718291)) (node (lf 1417385) (lf 123709890978005) (lf 10939990040) (lf 1417385)) (node (lf 12685058227) (lf 1630361895557480490) (lf 16912449594) (lf 12685058227)) (node (lf 1745097) (lf 2039929) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208302727) (lf 14564335817) (lf 139104597409980) (lf 11208302727)) (node (lf 120407060603019) (lf 133055135768722) (lf 3539303) (lf 120407060603019)) (node (lf 10994520700901422022666) (lf 1013431976714764496) (lf 13825064990) (lf 10994520700901422022666)) (node (lf 1515577) (lf 9298226494919463764140) (lf 1515577) (lf 1515577))) (node (node (lf 13624500363) (lf 129207314768011) (lf 3408159) (lf 13624500363)) (node (lf 18144022470673) (lf 66526426882073) (lf 3449251) (lf 18144022470673)) (node (lf 96768768688294) (lf 2007269) (lf 16644333688) (lf 96768768688294)) (node (lf 1548349) (lf 1666395090623021106) (lf 1548349) (lf 1548349))) (node (node (lf 7674638247921714299016) (lf 114912858267791) (lf 3227973) (lf 7674638247921714299016)) (node (lf 319523) (lf 990912328639266970) (lf 9663922192) (lf 319523)) (node (lf 106114751733905) (lf 136905372803303) (lf 548922) (lf 106114751733905)) (node (lf 106115557171377) (lf 139104933028021) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 100615582834823) (lf 132506252353743) (lf 3440987) (lf 100615582834823)) (node (lf 1876149) (lf 9298154428528259072156) (lf 123155503644696) (lf 1876149)) (node (lf 12685058197) (lf 129758144512202) (lf 15033172054) (lf 12685058197)) (node (lf 47834058006599) (lf 1693419987324829752) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 11208417415) (lf 14564270217) (lf 2015454) (lf 11208417415)) (node (lf 85837127663781805736280084) (lf 14832836821) (lf 3375473) (lf 85837127663781805736280084)) (node (lf 1417261) (lf 63229100089443) (lf 827422) (lf 1417261)) (node (lf 106115288719541) (lf 1657386792527921200) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 918828891648401546) (lf 7315628109) (lf 3178789) (lf 918828891648401546)) (node (lf 53328528793617) (lf 136904298930377) (lf 3187075) (lf 53328528793617)) (node (lf 1450033) (lf 1612345848116297766) (lf 12886327360) (lf 1450033)) (node (lf 106115557138589) (lf 1099011914909499570) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 10403111059) (lf 999913480378728590) (lf 3359055) (lf 10403111059)) (node (lf 1368227) (lf 53332555816989) (lf 123154966773776) (lf 1368227)) (node (lf 100617462112403) (lf 132506789159081) (lf 15033172026) (lf 100617462112403)) (node (lf 106115490054304) (lf 9298262528114529304756) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 31337759301653) (lf 8855446076609906966672) (lf 3375457) (lf 31337759301653)) (node (lf 100617059377319) (lf 123160269373646) (lf 10469457948) (lf 100617059377319)) (node (lf 30239992635415) (lf 129207784521898) (lf 16108003440) (lf 30239992635415)) (node (lf 47834057990151) (lf 1121531563521933496) (lf 47834057990151) (lf 47834057990151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123a2c7c21703e5 0x12dc25a459189a2 0x12d425b84a28b27 0x120a2cbc3a30b2b) (w 0xc242ccc4b5096e 0xfc22cec3f50b37 0x1644258459f869e 0x168e13684d68b43)) (q (w 0x39c22c847d0889 0x10a4249445983d6 0x169611882ce8927 0x127a120c2410b1d) (w 0x10b421e458f89a2 0x115c257849c887b 0x167a1c4c1eb0712 0x4040c944578b2e))) (q (q (w 0x31c184449d80ee 0xd141b3459784da 0x5d41f043458426 0x123e2c7848e8b4f) (w 0xd41be458f873a 0x49c20b45a98272 0x71c2aa45ab8246 0x131c24045ad8ade)) (q (w 0x16c618385af898a 0x16ce28981c70a59 0x11922dac489090d 0xb042034465894e) (w 0xccc19b85810366 0x101e0ac81e28367 0x1442233c48908cd 0x134423945b7839e)))) (q (q (q (w 0x130a2dcc47f08e7 0x14cc00745bb88e6 0x16f608181368a67 0x11b2137c26f03e5) (w 0x10e621c846d896e 0x12c4234c4d108d1 0x17061fa82ad0b7f 0x170e0e581d10a25)) (q (w 0x7822e2c46d08c5 0x17260e285c7828a 0x13122e5c46908fd 0x121c18344c5898e) (w 0x51407c442b8856 0x160c29c85510b9b 0x14e40a585508a73 0x154622981ea8a73))) (q (q (w 0x17322c1c3e9083d 0x5440ee45cd8296 0xc9619283788b9f 0xb4a2e8c2fb083d) (w 0x134422f45d385e6 0x1756128847f08bf 0x11ac23ac4c708e9 0x1766232843a8baf)) (q (w 0xab41a0849308dd 0x5e408880f88927 0x4460948401080a 0x176e06f80e30319) (w 0xb041f281b30222 0x3440ef81e307de 0x5bc0c64111834a 0x14340e8853c8367))))) (q (q (q (q (w 0x14f625b84628583 0x176c08181b30b99 0x173608183488367 0x14fe28681cd0a7d) (w 0x5241d58127026d 0xd3c1a045db84ee 0x177e29185270bbb 0xd3c2ef848f0745)) (q (w 0x3a247c5230a4e 0xc7c292452f8a5e 0x123c29545df8a52 0xea410c8366891f) (w 0x52c09d45e18756 0xcdc1ff45e381fe 0x10a425245e58666 0x153a252c3a30853))) (q (q (w 0xdf22f3c5410566 0xe622f4c123025e 0xa0a2f5c335048e 0x1262141c1ef03e2) (w 0x17be25885ed89a2 0xfda255c4d10955 0x109c26444d18962 0xe5a213c4b50822)) (q (w 0x13142594397866a 0x17c625f8420896b 0x17ce0738001087e 0x12b22fac3c50a55) (w 0x87c01344ad898e 0x131e2fa852c843f 0x108621184210001 0xdb2107c20f040d)))) (q (q (q (w 0x1282211c42f0932 0x83c12f442f898a 0x48408e420f84c6 0x126609e813b0243) (w 0x126406f80e10279 0x128613a81f28933 0x1042216c42d089d 0xcc4194444f878a)) (q (w 0xd41bf45f581ca 0x16641fb45f78066 0xfac194430b8616 0x544293432987d2) (w 0x126e253849a8bf3 0x129e09181290271 0x7722fdc3c3082d 0xa8c20d45fd8346))) (q (q (w 0x116e25f845a8547 0x85610a82130225 0x104a2ffc2f3098d 0xe0c1d046018706) (w 0x12de25b84908c07 0xfd215fc2bf03e5 0x46c09e4605856e 0x9be139826e8c0f)) (q (w 0x782277c4ef001d 0x114a304c1e302e6 0x114e0f580010be2 0x7ca074c0e9001d) (w 0x854103427d84fa 0xc9e1988326842b 0x12a22f8c26d0611 0x8c412d460b8912)))))) (q (q (q (q (q (w 0x183e17984188c1b 0x20a308c15f031d 0xdaa011c0230336 0x172c18446138706) (w 0xa1c2294615855a 0xaec15f4287851a 0x9ee13d827c8577 0x9f611380910595)) (q (w 0xafe15c859b07ed 0x2dc275459b869e 0x16e418244d389a6 0x182c24345b98592) (w 0x185e15c83048c17 0x63c30cc0d100f1 0xcf42d083f68c37 0x163c19e461d869e))) (q (q (w 0x11c624484708b1f 0x44a30fc06d0559 0x34429f4025804a 0x14fe132839c8227) (w 0x188612f801d04b5 0x77a311c19703c5 0x1334209462581a2 0x81a243c4870912)) (q (w 0xaa2244c25b0c42 0x1032310c48308da 0xc22206c39d085e 0x69c0c946278166) (w 0x18ae08783648c53 0x5841dd462d880a 0x172c181462f87a2 0x16641f84631855a)))) (q (q (q (w 0x17562ea83088c67 0xde41bb80370471 0x124629e84908473 0x107a29ec1fd0499) (w 0x16fc153463585f2 0x63c00f818c8c6f 0x18ee0d384008c73 0x592193c0e5064d)) (q (w 0xcdc1ee416581c6 0xf7e19b83de87bb 0x472195c0e50655 0x37c083411d81c2) (w 0xd161998344820f 0x169a1edc33707b5 0xcdc1f045a7866e 0xe5619a8394866f))) (q (q (w 0xd821b1c33306c5 0xccc1b243618666 0xda6199836886cb 0xd9a1ccc3350731) (w 0xfac2e643678666 0x486070812087c3 0x8aa194c0e50651 0x36c0ae41e583ca)) (q (w 0x35e06b80fc81b7 0xc8206cc0d9022d 0x37419140fd81ba 0x45e17e85a481bb) (w 0xa1a0aec1d70365 0x109400041b383ce 0x79e21f80e68003 0x39a115c44101cd))))) (q (q (q (q (w 0x111407342878886 0x7ae22a81ea81cf 0x10d2190c4510865 0x12fc246432388a2) (w 0x10ce25f8448884b 0x7aa115c4c10455 0x12bc14341eb8982 0x10c623e8430850f)) (q (w 0x3a000c47d0001 0x3b400740df81be 0x396072800e81db 0x3a070c0e1001d) (w 0x3ac00740e381c6 0x10d6285800e81d7 0x3a21fc535001d 0x136400744418a6e))) (q (q (w 0x1e00380f8801f 0x3e2005c00b01f1 0x7a407e400d801a 0x3760f480dc81f3) (w 0x37207cc32d01f1 0xcc419540dd865a 0x7a6087834481fb 0x167a0aec3eb02b9)) (q (w 0x89c29e432b8c6e 0xd1623a8460865b 0x110e005800701c5 0xf02222c0010895) (w 0xb2a14ec3b9053a 0x24c20984498b76 0x782225c1b905c6 0xb8c13e44518386)))) (q (q (q (w 0xa56031829484fb 0x14ba217c42f081d 0x1156005800d000e 0x6ca23ec2850775) (w 0xd14163448d83ee 0x12fe2dd82c8895f 0x1c416485d70551 0x1042260c28b056e)) (q (w 0x12fe0dc8093097e 0x130226cc46504a5 0x10e4058450b8122 0x14be09383988873) (w 0xfd229ac37706fe 0xb8c2854427884e 0x14de03882a88a17 0x184a29ec3eb083d))) (q (q (w 0xf1418f859f0bde 0x12fe17184be8b4b 0xe161c3838508b1 0xb2222cc2310a69) (w 0x115229ac09105c6 0x3e41d944558a8a 0x10442d7830481f3 0xd2c10983468a8b)) (q (w 0x16ee31083048b5f 0xa5a2e6c1c1082d 0xa9a2f7c2d500ca 0x17bc167461383fa) (w 0x17662ec824e8bdf 0xddc1bf82490a5d 0x18860d381dc8a5f 0xba40dc8487060d))))))) (q (q (q (q (q (q (w 0x25604a82d28c6f 0x18f61eb81a107fd 0x10aa31fc1a10801 0x184a215c4cd04ca) (w 0xf4431f46138516 0x182c18343d187c6 0x37421281e687c7 0x14bc0f885ee81bb)) (q (w 0x116c0f2445988b2 0xe4420b445b8aa2 0x9b406283068a5f 0x116611884588bdf) (w 0xc1c1d0c60b0741 0x16662cc83048c7f 0xc22138c2710941 0x252250c39d0c16))) (q (q (w 0x18cc18440958526 0x190630583a28c67 0xaa2321c26d0be2 0xa2c15346458516) (w 0xb1c2eb82ae8c8f 0x192e1eb84008c93 0x121e17484870609 0xe8613683a10be1)) (q (w 0x115a2a2c2e90a89 0xc7419f4457869e 0xe12326c3b901f6 0xfa327c3cb0792) (w 0x59c07c4245848a 0xe0c2a88385084a 0x103c17282e706a6 0x10441fa83f10b3e)))) (q (q (q (w 0x131423f84ab078a 0x3e624185930902 0x59e1aa819b07ed 0x1012172c0930591) (w 0x18c06f42e787ca 0x117c1284353803e 0x12141a784a486ab 0x129617e860c884b)) (q (w 0xb3a2a8c0470275 0x4da032c2d500ca 0xa6c14a42cf823a 0xc9c1df83ec852b) (w 0xfb623484d08537 0x134616685d7054d 0x6fc0d6c1ad03bd 0x11460a984508baf))) (q (q (w 0x4ea328c1bf03bd 0x16841a046538092 0x43c08345a187ee 0x43e06284fc820f) (w 0x38a143c28708b9 0x178222ec0610032 0x4e20a4c0ef0292 0x18407143a7874e)) (q (w 0x195e08084988cab 0x4f232cc1030325 0xe7a32dc0e101be 0x10041a683c3085e) (w 0x17942c0442f880a 0x10ce21981e68cbb 0x197e00d801d0695 0xe52330c3c30b3d))))) (q (q (q (q (w 0x198e0ee84170256 0x81a25ac4b5081d 0x5bc0b242138426 0xe401d85f28ccb) (w 0xde4121837e8be7 0x199e13583a28487 0xb52250c2670941 0x8be17c822f05e2)) (q (w 0x100a16ac38f06f1 0x15b2178c2170432 0x154c2aa855f0222 0x514003411189e6) (w 0x48c08e44038296 0x32334c1dd026e 0x38409b466b8a42 0x1c06f800b000e))) (q (q (w 0x1c299466d8016 0x10d2337c5630016 0x19ac290800b000e 0x16de2db850e8cd7) (w 0xd161658345049d 0x154a2dcc28b0b71 0x19ba2a9c1d303a2 0x154c2db466f801a)) (q (w 0x19b2339c1a50ce3 0x1124300466d801a 0x12d41f94449844e 0x19cc2e1851087e7) (w 0xe0c1a783f28c03 0xee414e85a687e7 0x18040e68554853b 0xe5a300c6730b86)))) (q (q (q (w 0x19ce1d483ad048e 0xd2a2ccc59907e9 0x16bc102467587d6 0x12fe14584be840b) (w 0xf7233bc591067d 0xe4c0a442a38546 0xa8e15183da87bb 0xf6e134826d0ae5)) (q (w 0x141e16e82df0a0d 0xe8a33cc1010279 0x30c27f43e387c6 0x89c225467b89e6) (w 0x19f613485d48897 0x19fe063826d0b35 0x13fa211c42308fd 0x11e2340c55f05be))) (q (q (w 0x12bc12944d989b2 0x1404174857a84a7 0xf1427244af8a0e 0x136416544e589d2) (w 0x13a6124839489b3 0x11f214dc3e70535 0x7bc17b43e78786 0x13a420c447d83da)) (q (w 0x31c1d044e9882e 0x7c09d43a18572 0x140632a801f8032 0x1074283c193031a) (w 0xb5608c82d48af7 0xffc200821d0c55 0xa840f7862c8d07 0x14a2150c68307be)))))) (q (q (q (q (q (w 0xbe41dd851b097e 0x7b414043df883a 0xacc28c427f84fe 0x4da316c59d0503) (w 0xc1a095c1270256 0xd3c1cf468584ce 0x1a2613d83168d0f 0xb9a345c2b50a31)) (q (w 0x6ae1ae85b70356 0x170a346c3e50b6d 0x1a3420041af835e 0x6ac33583d7035e) (w 0x7042e741ab8a22 0x19ac0d7c2c10b86 0x6ac288835d07fa 0x16dc0cf81ae8357))) (q (q (w 0xe0c2c741af8a22 0x17ac11c85250bbe 0x994293836501de 0xf5429681f1058a) (w 0x7f41a683cf0bea 0x174428b81ef0a32 0xcf211cc52307f2 0x14942ef832d0922)) (q (w 0x464286432d83fa 0xd741d2866b06f6 0xdda11cc3d90472 0x88c11c81f3048e) (w 0x8641328521049a 0x17d41fc85d10a2e 0x5fc0c8850e83e7 0xed4157815b00da)))) (q (q (q (w 0x12dc1a080fb0516 0x118423184ad08da 0x5fc0f9832c82ff 0x994294851903fa) (w 0x148c1fd834d0786 0x5fe1fc85d10a2e 0x13f40d880c309d9 0x5cc2d981c50cd6)) (q (w 0x144c20481e303c2 0x4a6094866a8323 0x14031818f020d 0xbbc0328434820f) (w 0x98c137804b009a 0x8c417d85210c1a 0xacc202852a8363 0x16c420841f38562))) (q (q (w 0x179c2a1423985d2 0x9be300808a84c7 0xbbe2b682b709e5 0xf942a782b70a81) (w 0x14aa196c53b09e2 0x7441dac519056e 0x19c21eac1d109da 0xda21eac3d507ca)) (q (w 0x69c17343f98432 0x78c0bc812885cf 0x14ac0d3840103be 0xac42768519056e) (w 0x4a633883d503a2 0xff615982b709ed 0xff427d82b50af9 0x15dc15c84f487fb))))) (q (q (q (q (w 0x12460d181e288c3 0x19c409484ad8296 0xe9c1b241298b86 0x88c26c43658432) (w 0xff42308578874f 0x13660a784d688c3 0x1472278c1710319 0x13b431a84f58d16)) (q (w 0x77227bc3d503a2 0xf8a27dc145038a 0x4fc0a784d704da 0xf8e2e781dd0a4e) (w 0x13b2019c033026d 0x82412844f589ea 0x10340a18051070a 0x792028c26b0cce))) (q (q (w 0xe8c1c18143050e 0xe0c21741e5881a 0x794106805308b6 0x130c22f82b100a2) (w 0x14620884cb0852 0xeac13d83cf02fd 0xd5c0bc81c9025e 0x14429381510b9e)) (q (w 0xe401d80670532 0x27c17282cb007a 0x130c19184730142 0xb8c0dc8411099e) (w 0x145428485210812 0x74427e80930a3e 0x173a01cc34d0786 0x59201dc1ab038a)))) (q (q (q (w 0xf60c9818d00c2 0xf407f84fb0cd5 0xe429683cd07ae 0x2cc158863b05ce) (w 0x135c066851b09da 0x19c427b84f501a6 0x74409485c307aa 0xf407f866a8073)) (q (w 0x4dc08185e080a3 0x14e0778123025e 0x74427680390769 0x27e02585168073) (w 0x13b401c81a70769 0xb040e886710b86 0x28610d80268073 0xc6418d82f905ed))) (q (q (w 0x9c0f681ef0436 0x5dc137808d00ee 0x53c33581bf0382 0x77c0f1814b028a) (w 0x14aa094c60101a2 0x146411082b305ce 0x9bc0468077004e 0x5140a7866b02ee)) (q (w 0x18040ef81e30296 0x9e15881290a3a 0x5961f282810a55 0x4bc208842b0755) (w 0x5e429681c905d2 0x5442e7803b036e 0x14b20bfc3c309fa 0x5e433584fb0472)))))))) (q (q (q (q (q (q (q (w 0x14b20d5c3c3036e 0x514174866b07ae 0x7960d581dd07c6 0x1440ee83cd0391) (w 0x79407880ef0296 0x18ec0bf852704da 0xacc0f9852b069a 0x135c27e81650a32)) (q (w 0x9c05980cf0192 0x180415881290a3a 0x74428985b70072 0x19aa013c2c10396) (w 0x16a201cc1c3037e 0xcc09d41298236 0xfe125803e8067 0xca20b2c1fd0c29))) (q (q (w 0xbc12241e58662 0x7ce199862a805f 0x175a104c3e50c79 0xf94317420d8192) (w 0x8e600684428437 0xf72122c3e50c75 0x1794341424b81ea 0xa06197838484df)) (q (w 0x5fa143c32f0c9d 0x3d40a4417f87f6 0xa6617e84588293 0x5a406d802d0889) (w 0xb24163805b00e6 0xa2c32283b70762 0x158c337402d863e 0xc002809880b7)))) (q (q (q (w 0x36e17582808133 0x10e02181ff04a1 0x5a601380930b71 0xccc097866d08a9) (w 0x68c0ffc3ad0756 0x19c40f181e10c12 0x7040ee428184ca 0x6e424342c7833e)) (q (w 0xbae093811c85cb 0xbde26185910681 0xbaa172c02705c9 0x177a175c1370066) (w 0x12c42c8833f0772 0x14ac0f783f7066e 0x67c0c2818106ce 0xe40ee8197034e))) (q (q (w 0x40c07f8523064e 0x19c401382eb01f6 0xb9427e834d0582 0xc6e0e883810a5a) (w 0x19b4194c19f03b9 0xe162908039066f 0x4dc1b9857b0911 0x3fc1ac835f0096)) (q (w 0x145c1c285e30346 0x135c18d8269071e 0x19c417284fd0196 0xe041d682810166) (w 0x14b413282c10756 0x84c12d435983a2 0x6420e83eb009e 0x7240b7818b031a))))) (q (q (q (q (w 0x67c336421383ba 0xdcc109435f8346 0x84e09d81370066 0x1a2215dc2bb0489) (w 0x7bc17d84a508fa 0x104c0fe82f68763 0x148434482d90a32 0xe041d6834d03a2)) (q (w 0x131c1ef42f78756 0xee408385190a52 0x4e41b882f7083a 0x8741d88517009e) (w 0xaec0f4836703de 0x14b427e81b9086a 0x3c40b78179071a 0x40407d81dd0392))) (q (q (w 0xd7c10981030a46 0xeb41d5838f0a42 0x41e0e882c10ce2 0x7a620e8079031d) (w 0x17dc0f7c1e5083d 0x2408d813903d2 0x5bc1098101020e 0xe3c1af81dd0392)) (q (w 0xeb40e885210ce2 0xe5a083c2c10756 0xd9c09781e983da 0x107c0c283e503ba) (w 0xb04175810301fe 0x112c28b41ed8ce2 0x74417c82fb0a36 0x13f4083852503da)))) (q (q (q (w 0x147406880d3019a 0xa040e8852d06b2 0x9941d58381075a 0xbac07f866c8503) (w 0xa041c9838b035e 0x74416085210756 0xa062e182650ce2 0x19b40ee816f031d)) (q (w 0x18842f042f786be 0x4e407a8127094e 0xd6609d81030bc6 0xcce19983350751) (w 0x177c1e182850779 0x12dc1a183f5054e 0x3ec0c0859308da 0xe3c1758463064e))) (q (q (w 0xce40fe85e104a2 0x65c2958281004e 0xd7c1ac80410346 0x170c16081d10a42) (w 0x1541d543398ce2 0x48c093804f03c2 0x148c08181370066 0xd7c1ac85170672)) (q (w 0x170c16081d10a42 0x95c1a543398ce2 0x49c0b183ab01fa 0x40c09b81950232) (w 0x14a414883bc84af 0x147431683c3098e 0x14ac290827704e2 0x147417d81ec8523)))))) (q (q (q (q (q (w 0x2cc14883ad0636 0xc9c17581e10302 0x1784125838f025e 0xce4025843504ae) (w 0x68c0cb82810a32 0x744290835f06b2 0x7b633885c30582 0x61416a82eb0bc1)) (q (w 0x1472148c3eb03ca 0x16d418882d58612 0xd341fb84bb083e 0x7841d483ab0166) (w 0x40409b8123024e 0x14ac140802703da 0x68c1af8291032e 0x170c16081d10a42))) (q (q (w 0x16d416a41ed8ce2 0xfdc02784bb0bb6 0xeac059834d00aa 0x48c09381e10752) (w 0x640c181370066 0x65c1af835903da 0x170c1408671004e 0x74429582c10a42)) (q (w 0x48c2de814883db 0x3fc2f042d5825e 0x7bc1bb431b8206 0x4ec027825904aa) (w 0xfa433241ef8066 0x1400c81930316 0x15408e81ef04b3 0xc6c09d81370066)))) (q (q (q (w 0x7be16a85210756 0x34c1d68277009d 0xc241f8851d069a 0x133426485b50b26) (w 0xfa429484c7081e 0x14b412c857b083e 0x4ec01982eb0716 0x2cc2958281004e)) (q (w 0x7740f78381036e 0x170c16081ed03c6 0x13a19cc1d10ce2 0xeb433982770bee) (w 0x13242c983f1069a 0x14a42fa84c7081e 0x4040db852b004e 0x18dc28e80d30206))) (q (q (w 0x148433681af0a5a 0x13f40f783810166 0xb5419c80ff070a 0xa0433882c103ba) (w 0x7442e181ed03c6 0xe36188841e8687 0xeb408381e906cd 0x147406980d10206)) (q (w 0x19b40d7852d0c6e 0x7bc1c080b30a42 0xce407f838509fa 0x19c416081dd05aa) (w 0x7b40f181d10502 0xfa41c641078b86 0x146c309851883d3 0x130c21a806508d2))))) (q (q (q (q (w 0x4e4207811b06e6 0x7a42948343098e 0xc4c18883970a2e 0x1474083824704ee) (w 0x13f40d7852d0c6e 0x40429183850cda 0xe0419c810301fe 0x2cc0db82d503de)) (q (w 0x9c0f681e303ba 0x14842e182810ce2 0xe32083c2c103a2 0x69c0f181af87ca) (w 0x7a62e18671020e 0xaf42ef824106f5 0x6ac1a68245067e 0x3541d485230bea))) (q (q (w 0x3ec081805509fa 0xd640e1812f0246 0x1484028803d01de 0x16440ee83e50582) (w 0x7a428e830908fe 0x2cc140802703a2 0x19c408381a703c6 0x7f428c40518b86)) (q (w 0x9e41a085170357 0xd5c07d80d50a46 0xffc0c68087069a 0x5bc0df82f7048a) (w 0x14407880f302f2 0x1474184847f0b22 0x1484140802703d2 0x7741f282c103a2)))) (q (q (q (w 0x41c0d381e30166 0x107a028c5c30ce2 0x91428e81e9861e 0x14b427e817905ca) (w 0xe04097838503fe 0xeb41d5835d0076 0x7741f282c103a2 0x41c0d381e30166)) (q (w 0x10d201dc5c30ce2 0x14640b181fd013e 0x4040438341031e 0x15409b80d501f6) (w 0x5fc1ac8123048a 0xd5c01c866b0a46 0x16441f2834d06ba 0x6bc28e830908fe))) (q (q (w 0xb040ee803b00a2 0x2cc140802703a2 0x19c408381a703c6 0x103c296409f8b86) (w 0xffc1c083c3079a 0x19340c6417f8752 0x148c0bc816f03db 0x5fc1a68357013e)) (q (w 0x11fc2408591098a 0x1440d7851d0612 0x77405981b70076 0x41c0d383e503c6) (w 0x9c0e882810b86 0x40c0f9403b8ce2 0x5bc1ff82f1031a 0x10d2028c3e502f2))))))) (q (q (q (q (q (q (w 0x63412c809f80c2 0x41e09d80330326 0x24c17184490a49 0x145c027851b0252) (w 0xb0406982fb05f2 0x74401d85270b86 0x151428e8101083e 0xf0c07f803909fa)) (q (w 0xb04083810304de 0x7740db803b07ca 0x19c40d381e30166 0x4bc0e880270b86) (w 0x14b40bc81c9094e 0x3fc1378039079a 0x69c0ee81070206 0xec0e882c10b86))) (q (q (w 0x9ba094c67107ca 0xef20bfc3e50206 0xdb20d7c285063a 0x71433541ef8706) (w 0x40c07f81790542 0x1974160810702fe 0x4a42e181a70c42 0xf941f7803b03a2)) (q (w 0xb7c0b441078ce2 0xf940bf81928253 0xd1c2d7836882d3 0x147431a851a8483) (w 0x16d41278597044e 0xfdc25884bb08be 0x149428b834d04d6 0x135c293852b09da)))) (q (q (q (w 0x74023804d07c2 0x46407e816301c2 0x68c120833106be 0x64c0ca81970c02) (w 0x41c01d802703a2 0x4dc33883eb0b86 0x91e09d80410066 0xc3405985990a39)) (q (w 0x106c20f81e105b2 0x17b41b683830a5a 0xeec1e183f50962 0xec29385c3004e) (w 0x149408381d10a56 0x48c093831d01fa 0x67c33582410232 0x63403181970346))) (q (q (w 0x91c00c865501c2 0x4ec09b8033022a 0xec33881d107d6 0x632123c5c3020e) (w 0x4641af819308ba 0x4dc09d8331064e 0xcc28342818066 0x117c0d582508543)) (q (w 0xd3c13583f70962 0x149c29585230a2e 0x744023804d09ae 0x104083803b004e) (w 0xf02070c19701c2 0x3840b1819500c6 0xcc09b813b0542 0x19c42e182470502))))) (q (q (q (q (w 0xaa414481ea81c3 0x82c06b8519088e 0x9c03680830216 0x74428f8515039e) (w 0x17ec1d94015802a 0x2cc00a819502b6 0x8f41c1852d03c2 0x12ac19f836f06da)) (q (w 0xc8423485910bda 0x18741fb84bd0962 0x14a42ef8525069e 0x149c29584ed0a46) (w 0xec338802703a2 0x18040cb85c3020e 0x91c08c8123024e 0x19ac0708137022a))) (q (q (w 0x19c40e881a3033e 0x6404f40158b86 0x74400a8193031a 0x56019813b0ce2) (w 0x27e15383af0679 0xddc09482310a35 0xe740e3838109fa 0x12143198429098e)) (q (w 0x170c01385f104da 0x744295803b0a4e 0x1b40c540e1820e 0x11b40da864502b6) (w 0x9c23d8477085a 0xd84012410b8ce2 0xb34111825b04e6 0x146c14580930216)))) (q (q (q (w 0x107408a82150362 0x33427e80d1036e 0x96402780e10a3a 0x14ac1a784d70276) (w 0x148c01d8527020e 0xfa42948519048e 0xcc09b8123023a 0x19c40f281dd0166)) (q (w 0x74400a85c303c6 0xa6425f851a8217 0x19ac0e0852d098e 0x147406684fd0216) (w 0x79426b804f01c2 0x4ec12c81e30166 0x170c0ee8123023a 0xfa42948033026e))) (q (q (w 0xd3c33880150a32 0xec29381070a56 0x3860e882470a46 0x7f4085c2670ba9) (w 0x34c28b851d0253 0x148c28c80e10ca6 0x7440f180b30a4e 0x91c2e1803b004e)) (q (w 0x14b2070c13b0082 0x12c42d585ed03de 0xfdc2ef85250546 0xd3c08c8123024e) (w 0x149c29585230cd6 0x41c01d802703a2 0x65c0d1819f022a 0x4dc00a83e901c2)))))) (q (q (q (q (q (w 0x5612385c30ce2 0x7f41a783ed0559 0x56e133816481c3 0x9ac28e80d309ad) (w 0x11340ce41b584ce 0x6ac1a0419d8456 0xd3c07d84b10b22 0xec29381070a56)) (q (w 0x19c400a81030a46 0x46429241ab83a2 0x12429681390706 0x165c18484d70322) (w 0xec29381cb004e 0x174428e419183a2 0x12e4214839d0322 0x13b40c284bb0b6a))) (q (q (w 0x170c0cf866b0c02 0xfdc0d5851701fe 0x148c01d8527069e 0x9c33880150206) (w 0x6460e881070a56 0x12409c812500b1 0x174428e859709ae 0x6ac28b819104ca)) (q (w 0x67c0c284ed0cd6 0x16d407f85c30c02 0xd3c01383f70976 0xec29381070a56) (w 0x19c400a81030a46 0x188c2e181e303a2 0x5ac06e40598b86 0x120c2c9859f01f2)))) (q (q (q (w 0x3e60e0866a81bb 0x14b40b5c4fb03ba 0x7e40868197050e 0x164c2ee83a307ee) (w 0x121424185910852 0xc2431984a108fe 0x2cc07f80fb004e 0x14ac1a785090a2a)) (q (w 0x540818523020e 0x149c02c81b50ce2 0x6460e885c30076 0x207cc4fb01f1) (w 0x39c12682510056 0x1bc039819908ce 0x16840a08143092a 0x7f424785dd0926))) (q (q (w 0x34c27684d70a32 0x6d40c8851d01a2 0x3ec2e180270a2e 0x147c284851500b2) (w 0x148c083852b069e 0x149c33880150206 0x146a000c1d10076 0xb64171808f05a6)) (q (w 0xa9c051809d050a 0x1fc19184710be6 0x125c24a806f00e6 0x145401385dd0926) (w 0x66c1a7851f0a12 0x744296852b0332 0x131c2c1852880df 0x1042039c1d10ce2))))) (q (q (q (q (w 0x12cc262840f01b6 0x1bc0fd80730b3e 0x7740db80f90a5a 0x9c0cb819b0332) (w 0x145405980ff01f6 0x14ac01d85270a12 0x540818523020e 0x13b400082fb0ce2)) (q (w 0x13f406984d701a2 0x74402c85c3019a 0xb8c0d8851a80df 0x6e41f984270a4a) (w 0x7d417d852d00e6 0x14ac1a780270b42 0x61420f407383a2 0x1cc17d80ff02d6))) (q (q (w 0x170c06684fd00de 0x148c083805901f6 0x149c33880150206 0x1be00081d10076) (w 0x98416f82fd0a35 0x135c065804909fa 0xc242f8830504ca 0x168425d81f50b6a)) (q (w 0x2cc01381d107ee 0xbf41304073869e 0x135c16f80490a36 0x17c418281f504ca) (w 0x16442da85dd0612 0x9c0e884b10976 0x11fc06e867680ff 0xb941828383070e)))) (q (q (q (w 0xd3c01381b905d2 0x33c2d183a2811f 0x43424284ed0852 0xba4047830502ce) (w 0x1454059802700fe 0xd3c0e8851f0a12 0x7ec143407f80e6 0x164421485dd073a)) (q (w 0x66c319847f090a 0x135c276826d0b2e 0x1fc27e80cb0192 0x1cc0cb816b0a5a) (w 0x170c013806f0a3a 0x16405980ff01f6 0x14ac1a785090a2a 0x540818523020e))) (q (q (w 0x74401d85270ce2 0x102c06e40018002 0xe8c1ce81410706 0x12142c88429067e) (w 0x165c0cd863308fe 0x32426b84ed04da 0x9c03f84fd0196 0x147c28485150166)) (q (w 0x146200ac34f03a2 0x35a000c1d10002 0x4160403b888e 0x1660af818a8003) (w 0x74413684d90b85 0x1342037c2c10002 0x17fc28d407f8516 0x11c425886470b3e))))))))) (q (q (q (q (q (q (q (q (w 0x84424a8591062e 0x9840fa82070682 0x57c0c580fb026a 0x67c1328027000a) (w 0xbec0a581450cd6 0x53c26b826b0a2e 0x147416080010b86 0x14641f4852900de)) (q (w 0x148c1f2852b069e 0x160e8867107d6 0x8cc11886570869 0x12c21a408f84be) (w 0xbd420c409d809a 0xf0c26384fd0382 0xa2c03f832b0126 0x23c0fa82230a36))) (q (q (w 0x9c04e826104be 0x52c0a2866b04ca 0x135c135851705f6 0xb0400085c3029e) (w 0xfac291806f0a3a 0xf9429583e90a52 0x1fe0e886710a32 0xe041e185cd098d)) (q (w 0x10a4258839f0b3e 0x4fc013846f08d2 0x170c0a581450cd6 0xfa429480010582) (w 0x148c1f2852b069e 0x23e0e8867107d6 0x88c17985a50a59 0x6c412d82d30a4a)))) (q (q (q (w 0xab432281f50a36 0x1b402f8063011e 0x14ac28c807f000a 0xfa41f285230a52) (w 0x994338802707d6 0x135c135851705f6 0xb0400085c3029e 0x107c0e8806f0a3a)) (q (w 0x135c135851705f6 0x1bc2e1851d029e 0x16160800103a2 0x1be291834f0a55) (w 0x10a41f583e50746 0x1464156846f083e 0x9c0e8826103ea 0x14000813f0ce2))) (q (q (w 0x174c263407f80da 0x164c32283f10a36 0xe8c24f84a308d2 0x148c294852b069e) (w 0x6341f583e907ca 0x57c02f80630a32 0x9c03f8135013a 0x19ac0cf8005027e)) (q (w 0x4160814b028a 0x1b42e1867103a2 0x148c212852a80ff 0x13b41f583e50b2e) (w 0x2740af8075031a 0x1409f8027026a 0x19ac0cf814f09ae 0x4160814b028a))))) (q (q (q (q (w 0x23e2e1867103a2 0x13b401c806b0159 0x31406382d909fa 0x146430a86310166) (w 0x98412f81f5005e 0x1b403f851d011e 0x53c26b8005004e 0x170c0a581450cd6)) (q (w 0xbe16081d10002 0x123a03fc3eb0cb1 0x63c07d817104de 0x141cd813f0326) (w 0x514335819f00fe 0x170c0e880010296 0x146a049c6710582 0x11a411885190c8e))) (q (q (w 0x4f424f80370242 0x123c1a780fb0746 0xfa41f285290a56 0x98412f81f50126) (w 0x141cd813f004e 0x67c017807f0a46 0x40a581450cd6 0x74433882c10b86)) (q (w 0x4d402c809c806f 0x19ac0cf802f006e 0x4160814b028a 0xbe2e1867103a2) (w 0x1cc33180150a59 0x9742958235045a 0x7d40ef826f086a 0x4040b7817102be)))) (q (q (q (w 0x24c29180fb026a 0xe6c03f8193031e 0x52c0a2866b033e 0x170c33880010582) (w 0xbc17d851d083a 0xb6c0d9401583a2 0x11a42da82a90606 0x14aa01bc49f0952)) (q (w 0xd341a7852d0412 0x149401b83a30c06 0x8040fd825d046a 0x4fc338802703ea) (w 0x19ac28f8509000a 0xb042e1814b028a 0x146417e851b0002 0x147400a808f00da))) (q (q (w 0xa40e8802f05f6 0xd34104852c806f 0x18c4249848f05ba 0x141cd813f004e) (w 0x170c0a581450cd6 0x40c29180fb0002 0x1660e882c10ce2 0x14a41a7821b0a55)) (q (w 0x11a421486450746 0x13b42cb847f090a 0xdc21a835300ea 0x404081852300b2) (w 0x1409f8671004e 0x514335814f09ae 0x416085c30296 0xbf428d82fb0a3a)))))) (q (q (q (q (q (w 0x1b40e8802f0a32 0x11fc2f84037802a 0x77c32280b308d2 0x6340b0816f0a52) (w 0x146400a806d006e 0xbec17e851d0a36 0x135c013802f083a 0x514335819f029e)) (q (w 0x74400082c10296 0x77a00ac5c30ce2 0xb7c05984fd0072 0x67c01383030612) (w 0xb040a581450cd6 0x170c33881d10002 0x7f41f08522805f 0xfa4049403783ea))) (q (q (w 0xab4323806d0a52 0x10a41d1834d006e 0xbc23f848508d2 0x4fc338802703a2) (w 0x16600282c10002 0x16d4039c62703bd 0x62c254816f013b 0x123c1a780fb0746)) (q (w 0x7f404983e50a56 0x4fc013807f0a46 0x19ac0cf80050736 0x4160814b028a) (w 0x28e2e1867103a2 0x1d403b80970869 0x13b401c806b0152 0x31406382d909fa)))) (q (q (q (w 0x9c30a86310166 0x19ac0a784d70ce2 0xb042e1814b028a 0xe603681d10002) (w 0x5741d1809d0951 0x7f401b8523069a 0x16428d80a30072 0x1484002813f004e)) (q (w 0x52c0a2866b033e 0x19c40e880010582 0xffc29540398b86 0x146202cc34d069e) (w 0x186201cc1d10072 0x6340ef802102be 0x40c0ae807f07c2 0x514335819f0a42))) (q (q (w 0x4160814b00d7 0x25e2e1867103a2 0x5e417381e903bd 0x148c1a780590a56) (w 0x514335819f012e 0x19c400082c10296 0x5428b80390a3a 0x1661a685c303a2)) (q (w 0x1641f583e500dd 0x27a02cc67103a2 0xd8c28c859f006e 0xf9429185290a56) (w 0x19c401383eb07d2 0xb042e1814b0736 0x11a40e880150a2e 0x128c2c9849f0b22))))) (q (q (q (q (w 0x409f80590746 0x187c0494037800a 0x145c013851903fa 0x127c23481d1002a) (w 0x409f80590746 0x1262037c037000a 0x6404c851b045e 0x146403c86450006)) (q (w 0x24e03685210576 0x131c20f830d0831 0x14a4049852b07e2 0x5c40af80d1019a) (w 0x1fc0c681df02c2 0x1bc291810302ba 0x128c2348593006e 0x147402c83a3093e))) (q (q (w 0x9c00a85170072 0x67c2908005027e 0xb040a581450cd6 0x170c33881d10002) (w 0x19c40e8806a802b 0x52c00a839b07f2 0xde2e180010582 0x7040ef83130831)) (q (w 0x14a40b081ec8073 0xfc41e18039098e 0x127c25185910b26 0xdc291834f0746) (w 0x67c002813f004e 0xb040a581450cd6 0x542e186710002 0xcfa01bc1d10a56)))) (q (q (q (w 0x11a42c882a9035e 0xd3c1d18519093e 0x1b407d81030a46 0x9c0b0818f031a) (w 0x19ac0cf8005027e 0x4160814b028a 0x74429585c30ce2 0xcfc1d783f080b3)) (q (w 0x11a42c885930552 0xe8c28c849f0946 0x3ec0818523069e 0x409f8671004e) (w 0x74429580050582 0x9c039406b80da 0x514335819f000a 0x74428e86710296))) (q (q (w 0x1be16080010b86 0x3f401086070869 0xd3c291824107c2 0x1bc24284290746) (w 0x1ac0c6816f02be 0x67c002813f011e 0x14ac33881450cd6 0x9fc28e814b07f2)) (q (w 0x42e1814f006e 0x14a416080150736 0x45c28d406b83a2 0xc0c01785df05b2) (w 0x12a42c885b5067e 0xa5c1a783a3093e 0x63c29180fb02be 0x9c035807f0326))))))) (q (q (q (q (q (q (w 0x19ac0cf8005027e 0x14ac338814b028a 0xa0c13f81d10a3a 0x53c1cd8015006e) (w 0xbe16080010b86 0xf0c08184570a45 0xbc0b08059031a 0x1409f80270a56)) (q (w 0x52c0a2866b033e 0x19c40e880010582 0x21c161402f8b86 0xf641738315042e) (w 0x40c098817f06ca 0x77c0c7818d026a 0xe6c017801500a2 0x52c0a2866b033e))) (q (q (w 0x19c40e880010582 0x182c03740378b86 0x9141a683150746 0x77c01b817107fe) (w 0xe6c09f802f00a2 0x514335819f000a 0x74400082c10296 0xbe00a85c30ce2)) (q (w 0x77c28e80b30be1 0xf0c26381c10072 0x128c2da85930b3e 0x14ac1a783a30952) (w 0xfa41f285230a52 0x67c00a802f07d6 0x5140a584d70cd6 0x9c0e885c3029e)))) (q (q (q (w 0xb04000813f0ce2 0x90c1cc4005800a 0x3432d401586f2 0x5140a584030016) (w 0x2c0068440804f 0xd2a017c581000e 0x17e42e14037840a 0x74400082c1000a)) (q (w 0x161c084868003 0x16a01cc0010a21 0x6fc0e1866901fe 0xc2a028c00103b2) (w 0x2ac1a6826505b2 0xbac09283a90756 0x65c1af8183026e 0x14431085cf0ada))) (q (q (w 0x17c00481510666 0x156c15a80b300ba 0x146000807509e6 0xd7c0c18119026d) (w 0x16b202cc1510666 0x15ac14585bb05ba 0x63408b83e90aba 0x16c2f180ff009e)) (q (w 0x173c0df80a70386 0x754065805100b2 0x2cc0048151003e 0x18c279855b056a) (w 0x403a806d00c2 0xe2c243856e80a3 0x1592030c0010702 0x4ec2ac810302ca))))) (q (q (q (q (w 0x4132805504f2 0x7042b7406b8166 0x173c0db81ff090e 0xe0400080ff0306) (w 0x173a037c1510756 0xbac02c8061036e 0x35403583ab00de 0x157c15a805109fe)) (q (w 0x13cc2ad80b302a2 0x146000807500da 0x46402c838b0425 0xeac1d6813705d6) (w 0x17442ac405982a2 0x6242b2849303fa 0xd3402c80fb0206 0x156c0a8806d075a))) (q (q (w 0x5e42e7406b8002 0xd642f1835f00b6 0xc5413d804f054a 0xccc00082770626) (w 0x7fa037c0d302a2 0xbbc2e7840102f2 0x3fc0c181890562 0x34c037805900d6)) (q (w 0x1d42ad8051019a 0x240a8801f0002 0x1762028c05d00c6 0x19c202cc0b1044e) (w 0x69c16a405180a2 0x78c0f0855306be 0x14ca031c1510666 0x7c00081830066)))) (q (q (q (w 0x7f41aa406b82a2 0xba4183855b08fe 0x427f80b30abe 0x40c2ac85650c32) (w 0x15bc09b82650096 0x70c0ff85330082 0x3bc1ac84fb0246 0x54400f800101e6)) (q (w 0x18c028806b0b9e 0x62430d406f8072 0x7c2998033030e 0x18c028806b02a2) (w 0x1e2039c0010072 0x12047c151003e 0x10042b6831b0566 0x157c04780870ab6))) (q (q (w 0x70427f856f00e6 0x62402d8179037e 0x4299803301fe 0x54400f80b30666) (w 0x14403585cf036e 0x1ec037803900c6 0x18c0a8801f00a2 0x9a415f40058072)) (q (w 0xc2419d8422803f 0x352028c2690cfa 0x15a035c27904ee 0x1ac2ac40578092) (w 0xab41a681fd075a 0x13cc177807107e2 0x121a035c0010ada 0x1ac068855f0566)))))) (q (q (q (q (q (w 0x130c26484690b26 0x156c1e28381081e 0x15bc2b5856d0636 0x7041f483e509fe) (w 0xccc02d82f7037e 0xe403180b302a2 0x40c2b280ff000a 0x1ae0db80010ce2)) (q (w 0x156c0fe82710ab1 0x10441e18245057a 0x12042c884c50682 0x444174830708fe) (w 0x54419981d500fa 0x4081856501f6 0x352037c26507de 0x1541a6806f071a))) (q (q (w 0x15bc1f283a909fe 0xb5409781c303fe 0x1ac079835909f6 0x54400085cf036e) (w 0xe403180b303a6 0x352035c67101fe 0x124a037c0490ba2 0x13cc0fe82ef00e2)) (q (w 0x15941a6855b0002 0x171415540738002 0x7f4177807104a2 0xd4168855b050a) (w 0x13c18883130062 0xeb4132805501aa 0x104279856500e6 0x15aa039c0010ab2)))) (q (q (q (w 0x126c1b5831f053a 0x1574113827d08f2 0x13fc037855900e6 0x15bc300856501f6) (w 0x1be19380010ace 0x167406c83cb0865 0x9a4014835100a2 0x14c42ac804f003e)) (q (w 0x426d80410ac2 0xee42b540518572 0x1ce2b783c3078a 0xcfc04a831f0ad5) (w 0x15742c8834d05fa 0xb6416e84b1075a 0x16742cc83f504ca 0x144025853300e6))) (q (q (w 0x32c066855f0572 0xe3c2b3832700de 0x5242b6856f0702 0x13cc08f83590496) (w 0xd7c0d381850302 0x159403581970c02 0x407d81010206 0x18c05981510666)) (q (w 0x522028c6710072 0x68c1488257024e 0x1ae0a8833306be 0xe9413a80c90049) (w 0xdcc1c5825b0392 0x9541bb40258246 0x854012806f8756 0x7940af811d00b6))))) (q (q (q (q (w 0x64c0c5857b0246 0x14cc03585cf00fe 0x4dc000804d0092 0x960a880330276) (w 0x13fc2af80610755 0x32c069805505de 0x474027855b019e 0x173c0db812304b2)) (q (w 0x4ec09b80b30002 0x14401281510066 0xe403180050ce2 0x157c188853c809b) (w 0xd3402a84db003e 0x49c1d483ab0bc2 0x18041af81a309e6 0x942ac804d032e))) (q (q (w 0x2cc19980010ada 0x19c4002803900c6 0x544028813b026e 0x7c1f28628803f) (w 0x16002867100a2 0x98a00fc1590bf9 0x1662012c32d0226 0xb02026c2b905d2)) (q (w 0x340724005800a 0x14619880070016 0x1861f581030481 0x18e2c583c50b0d) (w 0x1912035c14b03b9 0x640c94073856e 0x85c202407b8036 0x80c12e408f8432)))) (q (q (q (w 0xee115803a8127 0x1ca04ac1030319 0xf9c208409788d2 0x15402740998592) (w 0x2c00684ee80ab 0x27627c800709f2 0x10740d480ff0325 0x28e0af818c813f)) (q (w 0x156a053c3330cd9 0x1c6279851100e2 0x77a007c00b001d 0x107404a40a98382) (w 0x2b60e68038812b 0x316069814f03c1 0x782063c0010ab1 0x7f412840d782a6))) (q (q (w 0x36e081812a81b3 0xe2206ec23706fd 0xb7418340e5847e 0x196118806481f3) (w 0xdfa07dc65f006d 0x11d404c41078236 0x9b407c4099898a 0x5bc0b685ce81f3)) (q (w 0x22400b821e821b 0x5e0b981770116 0x2260b781710831 0x1402045c38b0755) (w 0x40c03f818d0066 0x5d40b984168227 0x486019857a822f 0x49607f8033059d)))))))) (q (q (q (q (q (q (w 0x4ae0b781730319 0x5bc07880170315 0xfe01f80aa802f 0xb5a055c41d0939) (w 0x99c2714135852e 0xb0a09ec3db09ba 0x10041ff829f043a 0x53407f813a8287)) (q (w 0x53620e86388293 0x2c0a9c0df0319 0x19043424159800e 0x34007416b84ce) (w 0x8e40ac400f800e 0x38c0a94159883a 0x3ee20e80fa82a7 0x5b62b883830ae5))) (q (q (w 0x10fa0bac1fd0ac9 0x60e0058007001a 0x38a0c3c12f06f1 0x2fc26a40e382c6) (w 0x70427440bf8172 0x7040d6418981e6 0x56600681588317 0x2fe05f810f09ad)) (q (w 0x140a087c6670ad1 0x1d406f4191816e 0x10740c7818d029a 0x50e0a1841881bf) (w 0x2e605e80b909d5 0x2e427680c309f9 0x30e2bf81828173 0x192a0a6c2b90ad9)))) (q (q (q (w 0x138400741838342 0x5360a684f2801f 0x14120ccc30108c1 0x101a0cdc58d05d2) (w 0x4ac01e41a98346 0x6ae0658450807b 0x136a0d6c1c50a5d 0x15b42b285690cfe)) (q (w 0xe4415181ac835f 0x1a042ae41ad838a 0x6d603a86108363 0x156a0dcc0cf09cd) (w 0x13ca0e5c4f3056a 0x429941af835e 0x13fc1e2804c839b 0x13cc2b7856b0ada))) (q (q (w 0x136000867b0002 0x6b2063c2fb018d 0x6c12c41ad81e6 0x73e19985e08037) (w 0x39200bc173002d 0x401640e5865e 0x44e1f58112805b 0x16a0b9c34f0c85)) (q (w 0x12ac01641d38002 0x185c23f846908e6 0x15b4279855d0362 0x155c2b2856b0a62) (w 0x118400085670ab6 0x55c248402d8602 0x2a60cf80a882af 0x130c27980970ab9))))) (q (q (q (q (w 0x156a04bc44f0002 0xb8c27f41b185de 0x2ec26a41e98aba 0x7ae0d181d28177) (w 0xbe0df81c3005d 0x2ea0f6c4d309d9 0x36205ac1ed016a 0x340e640bb84d6)) (q (w 0x167a003c0070016 0x94005c6870b2a 0x15242a383c50706 0x14e42a6854b0a9e) (w 0x36078813f0296 0x3407781250581 0x360be841f07d6 0x10e2012c4b50b3d))) (q (q (w 0x3340e440d98122 0x7be0a582c0839b 0x1c42ae82dd012d 0x156c2d6856b0abe) (w 0x25e0ea81b70002 0x25c0fcc0010ad9 0x324065804f0532 0x4ec01981c90036)) (q (w 0x3bc07882c101fe 0x7342fa81a303ba 0x77400680ef01e2 0x3629e81a303de) (w 0xb6000802d0abd 0x25e1c183c50015 0x3be0cb8001035d 0x32c0d281970099)))) (q (q (q (w 0x157a077c1a501de 0x3be07781cd8002 0x159426d81730abd 0x157a0b9c0010ad2) (w 0x5cc0f7c55b0566 0x4fc05981ff8002 0x7740a781f903ba 0x3be29e82c101de)) (q (w 0x15a42b282b7012d 0x13cc2ad856f0ad6 0x96a04bc0010ace 0x12e40fa84290a7e) (w 0x167c2e085590446 0xf141a780e10b4a 0x159403882ef0706 0x156c2b7856b0ad2))) (q (q (w 0x7740cb80010ace 0x3440fc8097027e 0xa642ac409781de 0x1914156855d03fa) (w 0xf142cf84b108d2 0x15a42b28071056e 0x13cc2ad856f0ad6 0x38600085f50ada)) (q (w 0x14f407780d1012e 0xacc1c18486812f 0x15bc2b4855f09fe 0x2cc00085670ab6) (w 0x6fc0e181d281df 0xff2077c1b701de 0x16d424385ef0372 0x66c2828413099a)))))) (q (q (q (q (q (w 0xbc2c6857d0166 0x16342c485850706 0xbe0db80ef0af2 0x13fc15983c50a89) (w 0x156c2b7856b0abe 0x3be05981b70002 0x7e407780c901c1 0x25c006853d005e)) (q (w 0xbbc1e28024801b 0x15ac2b485650706 0x962b3855b0ade 0x92017c1d10a4d) (w 0x3840fc81b70002 0x38408982c081c3 0x7640ed800d01a2 0x1342af400d812e))) (q (q (w 0x14006404d8002 0x52c0cf81d2801b 0x67c0ef4097828a 0x184198805102ba) (w 0x1472028c1450296 0x7fc05f84df0322 0x4fc0a7805103f2 0x65c0d2804c81df)) (q (w 0x74a026c0ef03c6 0x25c0ef80ef837e 0x6460a2814b009a 0x7840f181c303d5) (w 0xb0402681910c12 0x3840ef404d801a 0x341608051012e 0x7ec1768452812f)))) (q (q (q (w 0x113c144828f0402 0x11a426282a9055a 0xa42cf84b10966 0x14c427f8533078a) (w 0x15ac2b485610aae 0xa6000855b0ade 0x23618c80a10119 0xa4050c0010ac9)) (q (w 0x1d403b808d0562 0x7240bb801700da 0x6dc0a2814f0296 0x13407781a503be) (w 0xb0402881450296 0x3404b81a503be 0x5c0008110802f 0x7540be809700fa))) (q (q (w 0x9200bc04d0602 0x48c2fa800106f2 0x7e40e481b7025e 0x78430481eb0386) (w 0x3400b81e3034a 0x182405340178a7a 0x960d482c102a2 0x5540f080530581)) (q (w 0x3400b802501ea 0xbc2b4400d8b06 0x157c2f884da802f 0xbe0e185c68053) (w 0x772026c09100b1 0x1942028c1c3028a 0xd3c2504053833e 0x544125833680b3))))) (q (w 0x30426b401f803e 0x1d605a81ed09fa 0x23600081ff0ad9 0x23402d813f058d) (w 0x71c03540978002 0x13ec05980d5012e 0x42af81af032e 0x14f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,59),(2,1974465),(3,125356406571176),(5,36574286196933771584536624),(6,1135043460438958263),(7,810742502202146832),(10,9298240006267967209642),(11,1966192),(13,851281496924872839),(15,5132063720829625326857149241286831),(17,693282995252667918627511648273),(18,1085473625350701216),(19,8412584591307564245134),(20,106393736916012863907643424),(22,41210976791881935649569639446591488032),(23,869290946961080477),(25,96768768655499),(27,9076838540037661704326),(28,30),(29,247604330274300416515931127814),(30,9076888059291121410214),(31,4807475826508591366795195292188810),(33,12322816898391328563207),(38,2170443156859309796560849583915022),(40,869295894897729693),(41,869295345544462493),(42,7711666852854114631814),(43,62871780364736984255660168),(44,299615645646426783814875996192),(45,98967590600762),(48,74962256293718160435437736),(49,9298249016208954138736),(50,8670969634721743102099),(53,869298094524981417),(55,72846488553454369823391887),(56,10201022487),(57,103367622207080622914215958),(58,85772108693537),(61,1107986675684991111),(63,1040432681274695830),(68,139102986346675),(69,1139543212648169648),(70,74962256289213458678153248),(71,1121531561172869304),(73,7674777890850203615367),(74,8523400165938068603055),(75,344406966260206882418434463298598781190176),(76,8458373944670886119360754182750234),(78,810742502202212376),(79,8228072111824878903446),(80,1884262),(81,9076626847213997572243),(83,344406966260206882418434463300247578935440),(84,1139516820879220896),(85,8228076619822955438215),(86,65),(92,85772108308513),(93,100949475365900790123339790),(95,85771571437601),(97,1080962878159519856),(98,1013416031648342161),(99,15101321294),(107,869298093786661009),(108,103668746483508099321872398),(109,1067480117562171565),(110,1058470171944239243),(111,8228076619823156764810),(113,1094475326778589318),(114,307042076882487431396084695084),(115,14905419600110310195234),(116,92918531571846),(117,95117554827398),(118,99515601338502),(124,106390084321065885076029457),(125,8523413698178970861711),(126,16242262243),(131,1058470170803429515),(133,34155733468823776454246414),(134,1085473625216540847),(135,111230030310119060506279953),(137,1040432681274704047),(139,139104060121269),(142,128654404575370),(144,8228076619823022727334),(146,8633900481996647661737),(148,279805582297415733729370046478),(149,1107989424464371878),(154,73148129640482377456369810),(158,1080977169931051089),(161,626472924587570515497180397720),(164,824254950418817166),(166,1116976276981882938),(169,9076626847211648532614),(171,869295344739156113),(172,68916999794653686249390248),(173,279805582297415733729370046486),(174,69823878667341090608521391),(178,255044967790932805512935505942),(179,13872496541112807530521),(180,75264635363083714307678358),(181,34155991763780352463994912),(182,8855491110951476633678),(185,594280740356400303023705161760),(186,1035875748353204282),(191,75264635363083714307678375),(193,9335174032858675601589),(195,1058470169930997930),(196,9335151511563211907253),(197,1139516820744831129),(204,136349643186265),(206,2028399433919380983149711151349784),(213,106114483200145),(214,9335169527061300125869),(216,136349643120698),(217,2028466291749516060052333485178886),(218,9076626847213997465747),(229,83569393999930),(230,1835104),(231,9150670557827942449320),(233,12081004712),(242,16577749175),(243,14315123789751604543522),(244,981870489063104570),(245,869296445190471852),(247,123153423212602),(249,1080992019110232231),(252,2031736),(255,72544035688037146364870688),(262,106115020071065),(263,8486502186836680622214),(269,1121529911972389045),(288,74962477695182193261084838),(290,1121530462130938039),(293,9335169526511208620205),(297,27808651527896491276943374),(311,75264709168105197135134887),(321,1080987070167130256),(330,119861331779735),(333,614092919658015431038170742962),(352,174),(355,1139516820879220912),(371,1121523865061171383),(400,3547417),(402,1094504467595583658),(404,869298094457921712),(409,16175112368),(418,27808651518889292021841934),(431,68915892994512863035252908),(436,1117024664621220008),(458,1080994218401956012),(460,1135039063399170220),(464,36574175493945280184918033),(467,61356379956222994671681550),(488,1121529912375042229),(496,1044962120432017583),(508,1117024664621293736),(528,14351864145614343323654),(532,3481969),(536,3318037),(542,3547423),(548,309519165923766794971609792538),(560,136354475475033),(562,3481935),(564,3383639),(569,3383643),(570,3416411),(582,16617195862012035674647215093927985158),(588,1053938531213361290),(595,103915594293390),(598,869295345141883040),(599,1135026963334570077),(608,299616249518986732073845473305),(626,9298248963432396005392),(628,9335151511563211866284),(632,9076901567341157327014),(637,1139516820946280621),(645,309521584070549423607439925273),(666,12765709898993713274909),(667,12617969311018800898073),(670,15503966391),(674,37783211944479808718897181),(680,792729752825897095),(705,16309272759),(712,3383655),(713,3449209),(716,36574286124867380446691360),(717,299615645461932312132019552281),(723,1135043461982617785),(730,3514721),(735,3088727),(740,1139516820342284448),(741,2892119),(743,1085473625686343855),(753,869295345141883022),(756,129206173802669),(758,3383659),(759,12987016787981905403921),(762,16242229475),(768,1515673),(770,13872496542762007986201),(771,1058442130840731787),(775,1139544861244612796),(784,1121502422705299632),(786,1013416031648415897),(793,36574286156395326617550880),(799,34156139337732942207516704),(801,34155991763778151360233489),(802,12618090910408166268950),(804,27808651550416138681237526),(816,13873054991866326212696),(819,13577312602188029493265),(822,8412526042313250930856),(824,182),(826,1040455772025577638),(828,824254950485901447),(831,36574175471427282584936465),(834,12987016787981905813536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1337628,get4 s1337628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1337628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x83c27d82330239 0x4e420f8101030a 0x32c024802d0276 0x56c2ac80a7029e) (w 0x156c059817d00e2 0x7bc2af85650ad2 0x492016c0010ada 0x13ec0ff8097027e)) (q (w 0x2cc01681a5019e 0x492016c0010ada 0xbcc2ae40b58296 0xe04234841b00e6) (w 0xf0c1f8800b0962 0x7040ee813f09d2 0x15ac27d80b500b6 0xea060c569069e))) (q (q (w 0xab419f80670022 0x164401180810106 0x12c408f832108d2 0x68c1fb8007097a) (w 0x136c0608197033e 0x13fc27980710362 0xb406680d101a6 0x15942b3831f069e)) (q (w 0x15ac2b485610a62 0x42b685630ab6 0x2cc160800d02fa 0x1240a4805a800f) (w 0x56c0ee85590382 0x15942af8071029e 0x4053855b0ad2 0x1c0d684610166)))) (q (q (q (w 0x7aa008c00d0582 0x1c0d68011033e 0x6741fb4011801a 0x120c3198593078e) (w 0x504014834f04da 0x157c26d81ef0212 0x15a42b085310aca 0x25c046856d0ad6)) (q (w 0x33c0ea817d0002 0x6b4059801100fa 0x1062008c007001a 0x11a416c84b10cc2) (w 0xa603980910982 0xf0c20d83810015 0xa42ae860f05e6 0x344279813f03b6))) (q (q (w 0x1ca005c0cd09fe 0xbcc032402981b2 0x13c07480290aba 0x178c01980410036) (w 0x7740e0866d01fe 0x13fc005835f0ac6 0x15a42b284f300e2 0x15b42b1855b0ad6)) (q (w 0x6b405980010072 0xb0406980d1019a 0x1e008800d000e 0x34400380010361) (w 0x7bc2b640078022 0x1e2c180068017 0x2a42e484ad03a5 0x1e160800d000e))))) (q (q (q (q (w 0x4609f814f02e5 0xe2c045806f00a9 0x178c05a80330036 0x7c2fa81a301fe) (w 0xb1c2c1866d004a 0xb040a8824b0666 0x1e29e800d000e 0x372006c1c501ad)) (q (w 0x42ae401b8236 0xa614d83ba803f 0xdb2016c1050aa1 0xee2ba857102da) (w 0x100200cc0190cf1 0x3f202ac1a109e2 0xb409b80370232 0xdd407e402d828e))) (q (q (w 0x1e201bc25d0696 0xda001c0030012 0x1892004c1330262 0x2bc3244037834a) (w 0x6403c406584a6 0x1be000855480cf 0x1cc1e285bf0c09 0x1f62e582ac80e7)) (q (w 0xefc1dd81e50051 0x1be056806e8053 0x14da041c3e50305 0x9c09d408b856e) (w 0x1c4039856c804f 0x65c30081a709e6 0x33425640738002 0xeea046c1590392)))) (q (q (q (w 0x25e20e817902de 0x232053c119030d 0x2362b1805b0346 0x2442b281fd074d) (w 0x13fc0f483250082 0x70c09785e9094e 0x15ac04b808d0232 0x31c01c82850516)) (q (w 0x15742ad86710582 0x2b6000856f05f2 0xc94111817500c9 0x70c09785e903d2) (w 0x196000855d0232 0x2640fe846b055d 0x7a42b2806d0122 0x6fc04a818f09fe))) (q (q (w 0x194046819f02de 0xb040638039083a 0xbe42ae855b0ce2 0x2b40db80010ade) (w 0x13cc285856c80cb 0x6fc06f817f09fe 0x23408d817902de 0x40c2fa80a7002a)) (q (w 0x1942b58073007a 0xb040028039083a 0xbe42ae855b0ce2 0x123200ac0010ade) (w 0x119429a82510086 0x8a421b843b08ea 0x2441a280b1044a 0x158429884ff03d2)))))) (q (q (q (q (q (w 0xf602280010aba 0xbc256805300b5 0x9ac01e4065819a 0x542248566807b) (w 0x142b480c7036e 0xe42ae84ff0122 0xb04338806503d2 0x5617c80010ade)) (q (w 0x1d426d80710079 0x15bc00a8037018a 0x15a4063803905f2 0x19c4032855b000a) (w 0x39200ac0010582 0x199c1ce82e10282 0xf840d9834d0592 0x7d40fb82250452))) (q (q (w 0x944021824f0aca 0x11d421484650176 0x13405884370876 0x42b085310aae) (w 0x2dc022826b0122 0x27c2e4805a806f 0x1b403880d10316 0x34054805a807b)) (q (w 0xdc26d80d302ae 0x13fc00a8409007a 0x15a42ad855d00ca 0x417c82c10ce2) (w 0x3600280c70072 0x191200ac1a300d5 0xde15a83090b96 0xe60dd81bd03cd)))) (q (q (q (w 0x166201ec235020d 0x65c0d280b3029a 0x10e00084fb0b92 0x254022c00b0021) (w 0x173c0b8804d8002 0x2a408b82c70166 0x54000804300b6 0x106c16c84170786)) (q (w 0x3fc0d181208087 0x75c0ac405b8296 0x7040e940658cda 0x10e021805b038a) (w 0x7140e0805b00c9 0xe8404e4065866a 0x53c0d280c3001e 0x19b40ac813f02a2))) (q (q (w 0xdc41208010801f 0x5403b801908c2 0x2a40c982c70166 0x1942e781710312) (w 0x67c20e818d0086 0x1ae09e863e8033 0x640a986070096 0x53c09f80b30702)) (q (w 0x62405480a3058e 0x10c03285cf02e2 0x10740c6808905b2 0x1942e78017033e) (w 0xfa00cc19f0086 0x17c02e817b082a 0x57c0da818f01aa 0x13201fc41d02a6))))) (q (q (q (q (w 0x2a405982490112 0x3c0cf85cf058e 0x19419a8381002a 0xf417f405d8086) (w 0x10641e985f50036 0x29404280d48037 0x63c00d841502f6 0xf4035401b883a)) (q (w 0x58404485f505b2 0x2cc02e83950036 0x173c01f8103027e 0xb1c0a780190202) (w 0x5400780a9033e 0x10c03283350702 0x3c0cf85cf002e 0x19400a8381066a))) (q (q (w 0x19fc279400f8086 0x5c000856509b6 0x5627d81970726 0x15a40a680590ab1) (w 0x5402480010aca 0x49c0d280b30272 0x17240a2839301b6 0x10c1c0800f09f6)) (q (w 0x53c05f400f83f2 0x2e405981a503c6 0x14c01781d2802b 0x2cc25680150033) (w 0x12b400c401b8582 0x16c0e940198582 0x15ac0b0804c807b 0x13cc2ad808b0516)))) (q (q (q (w 0x6fc10681dd0b9e 0x11fc234803d033e 0x42b782dd060a 0xb0400781f90036) (w 0x7742e78010807f 0x67c0b08097012a 0x15ac145855a8023 0x13fc29a82850022)) (q (w 0x11fc239803d007e 0x42b782dd060a 0xb0400781f90036 0x400580010a22) (w 0x39c21880688023 0x2041e483cb051a 0x1c4302808b0046 0x3240cb84db09e6))) (q (q (w 0x26c00c80510356 0xc842988561023e 0x120c2c984690916 0xb74182847f0ab6) (w 0x66160801b0ade 0x7740c080390131 0x129c013842102ce 0x104009802b0ad2)) (q (w 0x1c415680b1000a 0x3d4079841d09e6 0x14c42ab8561028a 0x12c07140138122) (w 0x7740db84a70132 0x15ac00981a50156 0x14d4165828b051a 0xbfc00c84ff0122))))))) (q (q (q (q (q (w 0x10f42408145083a 0x120c2c984690916 0xc1423f84730ab6 0x442b782dd0016) (w 0x3c0fc82c50036 0x4600085110582 0x156400581290ad1 0x10400085650ab6)) (q (w 0x5409784a7039e 0x51402d805103ba 0x1f4182401385fa 0x13cc03880bd03fa) (w 0x15942ad85110ab2 0x2cc01780148033 0x640d280128037 0x7c17e80010016))) (q (q (w 0xec08580168027 0xd341a483a903ea 0x120c2f6859307ee 0xc740cc830508fe) (w 0x45408c8197034a 0x4dc090804101f6 0x4c06d8103004e 0x7e420e801f05fa)) (q (w 0x6c0a280f501e6 0x7c411d4013801e 0xa402f85a705ae 0x10741498163032a) (w 0x9941d5813c802f 0xfdc2c984830612 0x11c00e83e1069a 0x760818121032e)))) (q (q (q (w 0x6ac25780170059 0xb6400e80eb009e 0x1074090803301b6 0x9c0a281370232) (w 0x5e07980f50206 0x6c00b82fd003d 0x51409081a50332 0x166c27940178206)) (q (w 0x15a40cb81a5027a 0x159400280510356 0xba400b82fd09fe 0x6c2b780130aba) (w 0x400781f90022 0x136c02b85588027 0x17bc342808f0442 0x133417385b503e6))) (q (q (w 0xf0c2a284110562 0x14174817f0ad2 0x4b400d856f09fe 0x1440898121036e) (w 0x4c0d3862109f6 0x7340a2841d0002 0x58407e80608027 0x40c04a80550c0e)) (q (w 0x11200bc19f083a 0xca40fc801b8002 0x4340b8816f02d2 0x67c20e818f00fe) (w 0x7e40a8801a803b 0x15640ad855a8037 0x72a00fc0010ad2 0xba40b540238002))))) (q (q (q (q (w 0x15a42b7855909fe 0xb9c106834d0002 0xbf400f82b10046 0x6c0a8813f039a) (w 0x7e059801d00da 0x11cc106853509fd 0x3e401b847f09e6 0x14442ad828b04da)) (q (w 0x15ac2b7855d09b6 0xf42011c0010ad2 0x734011821b052a 0x740a7815100da) (w 0x2cc00d801f0166 0xf5c0438142803f 0x282011c41d0106 0x76c00d8023003e))) (q (q (w 0x7e059801d033e 0x59406780050279 0xbf417485590032 0x15742ad800b09fe) (w 0x4405980010ade 0x7740df80a1039a 0x74036801f058e 0x9ba005c19f0166)) (q (w 0x1074095800b000a 0x67c00f81dd02f2 0x7c41248134800b 0x3f417f837d0732) (w 0x184099804b006a 0x15400b8031001e 0x4c055808701da 0x2cc00e80f1039a)))) (q (q (q (w 0x107408981510146 0x1404a81610206 0x190c031400b833e 0x24c09e863309ca) (w 0x7e4230836907f2 0x136a007c34d039a 0x10a40008559021e 0x2409e8309090a)) (q (w 0xd6c15882c30506 0xdd420b800f048a 0xf8433a834d06e2 0x19c03d80210932) (w 0x3c40e680790006 0x4fc05180f702ba 0x2540b0817102a2 0x53c059801d0016))) (q (q (w 0x14081841d0226 0x9bc00d4001833e 0x54095817902ba 0x14c01281e303be) (w 0x107407b819f0002 0xf2000c1cd0026 0x616080010026 0x107c20e83e5000d)) (q (w 0x1600080068007 0x16002800d000d 0x141f2800d083d 0x140008002800b) (w 0x6f0ce2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h55 h59 h61 h79 h93 h95 h97 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1337628 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1766,(R Z3120 u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨Z588,Z2062,Z3759,Z588⟩,⟨Z960,Z2435,Z3951,Z960⟩,⟨Z1369,Z2753,Z4150,Z1369⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1841 98),Z3317,(R u65 Z129 65)⟩,⟨Z695,(R u98 Z2157 98),Z3827,Z695⟩,⟨(R u82 Z1103 82),Z2511,(R Z3974 u79 79),(R u82 Z1103 82)⟩,⟨Z1424,(R (R Z2883 u55 55) u64 64),Z1424,Z1424⟩⟩,⟨⟨Z300,(R u98 Z1932 98),Z3489,Z300⟩,⟨Z788,Z2268,Z3868,Z788⟩,⟨Z1198,(R (R Z2619 u55 55) u59 59),(R (R Z4023 u23 23) u107 107),Z1198⟩,⟨Z1539,(R Z2964 u125 125),Z1539,Z1539⟩⟩,⟨⟨(R u65 Z446 65),(R Z2009 u119 119),Z3682,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2336,Z3911,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1265,Z2694,(R Z4057 u93 93),Z1265⟩,⟨(R (R Z1656 u95 95) u128 128),Z3017,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1801 34),Z3177,(R u65 Z28 65)⟩,⟨Z612,Z2067,Z3763,Z612⟩,⟨Z970,(R (R Z2460 u47 47) u64 64),(R Z3961 u79 79),Z970⟩,⟨Z1387,Z2778,Z4163,Z1387⟩⟩,⟨⟨Z194,Z1867,Z3335,Z194⟩,⟨Z720,(R (R Z2193 u47 47) u59 59),Z3831,Z720⟩,⟨(R u82 Z1113 82),(R Z2538 u97 97),(R Z3978 u79 79),(R u82 Z1113 82)⟩,⟨Z1428,(R (R Z2907 u119 119) u128 128),Z1428,Z1428⟩⟩,⟨⟨Z336,(R u98 Z1948 98),Z3517,Z336⟩,⟨Z815,(R (R Z2299 u47 47) u61 61),Z3876,Z815⟩,⟨Z1212,(R Z2645 u119 119),(R Z4029 u23 23),Z1212⟩,⟨(R Z1551 u93 93),Z2977,(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩,⟨⟨(R Z484 u2 2),Z2020,Z3716,(R Z484 u2 2)⟩,⟨(R u82 Z901 82),Z2345,Z3917,(R u82 Z901 82)⟩,⟨(R u18 Z1297 18),Z2699,(R Z4061 u93 93),(R u18 Z1297 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u127 Z3057 127),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u98 Z1827 98),(R (R Z3200 u61 61) u64 64),(R u1 Z92 1)⟩,⟨Z622,Z2100,Z3787,Z622⟩,⟨(R u82 Z1009 82),Z2470,(R (R Z3965 u79 79) u93 93),(R u82 Z1009 82)⟩,⟨Z1391,Z2788,Z1391,Z1391⟩⟩,⟨⟨(R u65 Z231 65),Z1892,Z3418,(R u65 Z231 65)⟩,⟨(R Z746 u47 47),Z2223,Z3858,(R Z746 u47 47)⟩,⟨Z1156,(R u98 (R u82 Z2577 82) 98),(R Z3985 u93 93),Z1156⟩,⟨Z1437,(R (R Z2933 u59 59) u61 61),Z1437,Z1437⟩⟩,⟨⟨Z356,(R (R Z1983 u47 47) u55 55),Z3620,Z356⟩,⟨Z822,Z2324,Z3881,Z822⟩,⟨Z1217,Z2656,(R Z4033 u23 23),Z1217⟩,⟨(R u63 (R u31 Z1569 31) 63),Z2995,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨Z519,Z2040,Z3722,Z519⟩,⟨(R u82 Z907 82),Z2357,(R Z3922 u23 23),(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),Z2733,Z4109,(R u82 Z1323 82)⟩,⟨(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1837 98),(R (R Z3226 u125 125) u128 128),(R u65 Z125 65)⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z2126 34),Z3801,(R (R Z665 u79 79) u93 93)⟩,⟨Z1053,(R Z2486 u128 128),(R (R Z3970 u79 79) u107 107),Z1053⟩,⟨Z1410,Z2805,Z1410,Z1410⟩⟩,⟨⟨Z249,(R Z1900 u97 97),Z3463,Z249⟩,⟨Z781,Z2242,Z3862,Z781⟩,⟨(R (R Z1179 u95 95) u119 119),Z2594,Z4016,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1510,(R Z2960 u125 125),Z1510,Z1510⟩⟩,⟨⟨Z403,Z1993,Z3639,Z403⟩,⟨(R u18 (R u1 Z836 1) 18),Z2329,Z3899,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1226,Z2680,(R Z4053 u93 93),Z1226⟩,⟨Z1644,Z3007,Z1644,Z1644⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z2047,Z3738,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u127 Z2411 127),Z3933,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1332 82),(R (R Z2748 u119 119) u125 125),(R Z4122 u107 107),(R u82 Z1332 82)⟩,⟨Z1752,Z3099,Z1752,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1779,Z3121,(R u65 Z24 65)⟩,⟨Z590,Z2063,Z3760,Z590⟩,⟨Z961,(R (R Z2456 u47 47) u64 64),Z3952,Z961⟩,⟨Z1375,Z2755,Z4152,Z1375⟩⟩,⟨⟨Z158,Z1852,Z3318,Z158⟩,⟨Z697,(R u98 Z2160 98),Z3828,Z697⟩,⟨(R u82 Z1107 82),Z2513,(R Z3975 u79 79),(R u82 Z1107 82)⟩,⟨Z1425,(R (R Z2884 u55 55) u64 64),Z1425,Z1425⟩⟩,⟨⟨Z307,(R u98 Z1937 98),Z3491,Z307⟩,⟨Z790,(R Z2271 u107 107),Z3873,Z790⟩,⟨Z1201,(R (R Z2620 u55 55) u59 59),(R Z4025 u23 23),Z1201⟩,⟨Z1540,Z2965,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z447 65),(R Z2010 u119 119),Z3683,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2339,Z3914,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1277,Z2695,(R Z4058 u93 93),Z1277⟩,⟨(R (R Z1657 u95 95) u128 128),(R u127 Z3045 127),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1803 34),Z3195,(R u65 Z29 65)⟩,⟨Z614,Z2076,Z3764,Z614⟩,⟨(R u18 Z973 18),(R Z2461 u64 64),(R Z3962 u79 79),(R u18 Z973 18)⟩,⟨(R Z1388 u95 95),Z2781,Z4164,(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),Z1875,Z3337,(R u1 Z207 1)⟩,⟨Z722,(R Z2194 u59 59),Z3833,Z722⟩,⟨(R u82 Z1115 82),(R Z2539 u97 97),(R Z3979 u79 79),(R u82 Z1115 82)⟩,⟨Z1429,(R (R Z2909 u119 119) u128 128),Z1429,Z1429⟩⟩,⟨⟨Z342,(R u98 Z1950 98),Z3560,Z342⟩,⟨Z817,(R (R Z2300 u47 47) u61 61),Z3877,Z817⟩,⟨Z1213,(R Z2646 u119 119),(R Z4030 u23 23),Z1213⟩,⟨(R u63 (R u31 Z1557 31) 63),Z2978,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨Z497,Z2021,Z3718,Z497⟩,⟨(R u82 Z902 82),Z2348,Z3918,(R u82 Z902 82)⟩,⟨(R u18 Z1303 18),(R (R Z2721 u55 55) u61 61),(R Z4062 u93 93),(R u18 Z1303 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u127 Z3062 127),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1828 98),(R (R Z3201 u61 61) u64 64),(R u1 Z101 1)⟩,⟨Z628,Z2109,Z3789,Z628⟩,⟨Z1021,Z2476,(R Z3966 u79 79),Z1021⟩,⟨(R Z1392 u95 95),Z2794,(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1893,Z3439,(R u65 Z232 65)⟩,⟨Z777,Z2229,Z3859,Z777⟩,⟨Z1158,(R u98 (R u82 Z2583 82) 98),(R Z3986 u93 93),Z1158⟩,⟨Z1439,(R (R Z2934 u59 59) u61 61),Z1439,Z1439⟩⟩,⟨⟨Z369,(R (R Z1984 u47 47) u55 55),Z3632,Z369⟩,⟨Z823,(R Z2325 u125 125),Z3895,Z823⟩,⟨Z1222,Z2664,(R Z4034 u93 93),Z1222⟩,⟨(R u63 (R u31 Z1572 31) 63),Z2998,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z521,Z2042,Z3733,Z521⟩,⟨(R u82 Z910 82),Z2358,(R Z3924 u93 93),(R u82 Z910 82)⟩,⟨(R u82 Z1325 82),Z2736,Z4110,(R u82 Z1325 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3093 u59 59) u64 64),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1838 98),(R (R Z3227 u125 125) u128 128),(R u65 Z126 65)⟩,⟨Z671,(R u98 Z2145 98),Z3806,Z671⟩,⟨Z1065,(R Z2487 u128 128),(R Z3971 u79 79),Z1065⟩,⟨Z1414,Z2859,Z1414,Z1414⟩⟩,⟨⟨Z261,(R Z1901 u97 97),Z3464,Z261⟩,⟨Z782,Z2261,Z3863,Z782⟩,⟨(R (R Z1180 u95 95) u119 119),Z2597,(R Z4017 u23 23),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1519,(R Z2961 u125 125),Z1519,Z1519⟩⟩,⟨⟨(R u1 Z417 1),(R Z2005 u119 119),Z3661,(R u1 Z417 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2331,(R Z3902 u93 93),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,Z2681,(R (R Z4054 u93 93) u107 107),Z1235⟩,⟨Z1646,Z3013,Z1646,Z1646⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z2051,Z3741,(R (R Z564 u79 79) u107 107)⟩,⟨Z917,(R u127 Z2416 127),Z3938,Z917⟩,⟨Z1337,(R Z2749 u119 119),Z4132,Z1337⟩,⟨Z1754,Z3112,Z1754,Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1794 u97 97) u107 107),(R Z3122 u128 128),(R u65 Z25 65)⟩,⟨Z592,Z2064,Z3761,Z592⟩,⟨Z962,(R (R Z2458 u47 47) u64 64),Z3959,Z962⟩,⟨Z1376,Z2767,Z4160,Z1376⟩⟩,⟨⟨(R Z189 u66 66),Z1854,Z3325,(R Z189 u66 66)⟩,⟨Z710,Z2166,Z3829,Z710⟩,⟨(R u82 Z1108 82),Z2525,(R Z3976 u79 79),(R u82 Z1108 82)⟩,⟨Z1426,Z2897,Z1426,Z1426⟩⟩,⟨⟨Z309,(R u98 Z1938 98),Z3495,Z309⟩,⟨Z792,Z2276,Z3874,Z792⟩,⟨Z1210,Z2630,(R Z4027 u23 23),Z1210⟩,⟨Z1541,Z2966,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z450 65),Z2011,Z3684,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2341,Z3915,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1286 u93 93),Z2696,(R Z4059 u93 93),(R Z1286 u93 93)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u127 Z3051 127),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 Z1810 34),(R (R Z3198 u61 61) u64 64),(R u65 Z31 65)⟩,⟨Z617,Z2077,Z3765,Z617⟩,⟨(R u18 Z981 18),Z2465,(R (R Z3963 u23 23) u79 79),(R u18 Z981 18)⟩,⟨(R Z1389 u95 95),Z2782,Z4167,(R Z1389 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),Z1882,Z3339,(R u1 Z212 1)⟩,⟨Z723,(R (R Z2195 u47 47) u59 59),Z3835,Z723⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2551 18) 34),(R Z3980 u79 79),(R u82 Z1119 82)⟩,⟨Z1432,(R (R Z2910 u119 119) u128 128),Z1432,Z1432⟩⟩,⟨⟨Z345,(R (R Z1979 u47 47) u55 55),Z3582,Z345⟩,⟨Z819,(R (R Z2302 u47 47) u61 61),Z3878,Z819⟩,⟨Z1214,Z2647,(R Z4031 u23 23),Z1214⟩,⟨(R u63 (R u31 Z1563 31) 63),Z2992,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨Z512,Z2031,Z3719,Z512⟩,⟨(R u82 Z903 82),Z2349,(R Z3919 u79 79),(R u82 Z903 82)⟩,⟨(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),(R Z4063 u93 93),(R u82 Z1316 82)⟩,⟨(R u98 Z1735 98),(R Z3068 u107 107),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1829 98),Z3220,(R u1 Z104 1)⟩,⟨Z651,(R (R Z2112 u97 97) u107 107),Z3791,Z651⟩,⟨Z1023,Z2479,(R Z3967 u79 79),Z1023⟩,⟨(R Z1393 u95 95),Z2802,(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1894,Z3458,(R u65 Z233 65)⟩,⟨Z778,Z2230,Z3860,Z778⟩,⟨Z1161,(R u98 (R u82 Z2586 82) 98),Z4010,Z1161⟩,⟨(R Z1472 u61 61),(R (R Z2935 u59 59) u61 61),(R Z1472 u61 61),(R Z1472 u61 61)⟩⟩,⟨⟨Z388,Z1988,Z3633,Z388⟩,⟨(R Z825 u79 79),(R Z2326 u125 125),Z3896,(R Z825 u79 79)⟩,⟨Z1223,Z2665,(R Z4050 u93 93),Z1223⟩,⟨Z1606,Z3003,Z1606,Z1606⟩⟩,⟨⟨Z541,Z2043,Z3735,Z541⟩,⟨(R u82 Z912 82),Z2371,(R Z3929 u107 107),(R u82 Z912 82)⟩,⟨(R u82 Z1329 82),Z2745,Z4113,(R u82 Z1329 82)⟩,⟨Z1746,(R (R Z3094 u59 59) u64 64),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1839 98),(R u127 Z3258 127),(R u65 Z127 65)⟩,⟨Z692,(R u98 Z2151 98),Z3813,Z692⟩,⟨(R Z1074 u93 93),Z2488,(R Z3972 u79 79),(R Z1074 u93 93)⟩,⟨Z1415,(R (R Z2880 u55 55) u64 64),Z1415,Z1415⟩⟩,⟨⟨Z262,(R u34 Z1911 34),Z3467,Z262⟩,⟨Z784,Z2265,Z3864,Z784⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R (R Z4018 u23 23) u93 93),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1520,Z2962,Z1520,Z1520⟩⟩,⟨⟨(R u65 Z434 65),(R Z2007 u119 119),Z3665,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2332,Z3906,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1256,Z2691,(R Z4055 u93 93),Z1256⟩,⟨(R (R Z1654 u95 95) u128 128),Z3015,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z565,Z2054,Z3756,Z565⟩,⟨(R Z938 u23 23),(R u127 Z2422 127),(R Z3940 u79 79),(R Z938 u23 23)⟩,⟨Z1341,(R (R Z2750 u119 119) u125 125),Z4139,Z1341⟩,⟨Z1763,Z3117,Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1796 u97 97) u107 107),(R Z3123 u128 128),(R u65 Z26 65)⟩,⟨Z598,Z2065,Z3762,Z598⟩,⟨Z967,(R (R Z2459 u47 47) u64 64),Z3960,Z967⟩,⟨Z1381,Z2768,Z4162,Z1381⟩⟩,⟨⟨(R Z190 u66 66),Z1866,Z3333,(R Z190 u66 66)⟩,⟨Z713,(R (R Z2191 u47 47) u59 59),Z3830,Z713⟩,⟨(R u82 Z1109 82),(R Z2537 u97 97),(R Z3977 u79 79),(R u82 Z1109 82)⟩,⟨Z1427,Z2904,Z1427,Z1427⟩⟩,⟨⟨Z332,(R u98 Z1943 98),Z3500,Z332⟩,⟨Z795,(R (R Z2297 u47 47) u61 61),Z3875,Z795⟩,⟨Z1211,(R Z2642 u119 119),(R Z4028 u23 23),Z1211⟩,⟨Z1542,Z2969,Z1542,Z1542⟩⟩,⟨⟨Z471,Z2019,Z3686,Z471⟩,⟨(R u18 (R Z900 u2 2) 18),Z2343,Z3916,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1290 18),Z2697,(R Z4060 u93 93),(R u18 Z1290 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u127 Z3055 127),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1826 98),(R (R Z3199 u61 61) u64 64),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z618,Z2080,Z3784,Z618⟩,⟨(R u82 Z1000 82),Z2468,(R Z3964 u79 79),(R u82 Z1000 82)⟩,⟨(R Z1390 u95 95),Z2783,(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),Z1886,Z3341,(R u65 Z227 65)⟩,⟨(R u31 Z741 31),(R (R Z2196 u47 47) u59 59),Z3854,(R u31 Z741 31)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2560 18) 34),(R Z3982 u23 23),(R u82 Z1120 82)⟩,⟨Z1433,Z2920,Z1433,Z1433⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1982 u47 47) u55 55),Z3596,(R Z348 u79 79)⟩,⟨Z820,(R Z2323 u125 125),Z3879,Z820⟩,⟨Z1216,Z2652,(R Z4032 u23 23),Z1216⟩,⟨(R u63 (R u31 Z1566 31) 63),Z2994,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z516,Z2039,Z3721,Z516⟩,⟨(R u82 Z906 82),Z2356,Z3921,(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),(R Z4064 u93 93),(R u82 Z1319 82)⟩,⟨(R u98 Z1736 98),Z3071,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1836 98),(R (R Z3225 u125 125) u128 128),(R u65 Z117 65)⟩,⟨Z653,(R (R Z2114 u97 97) u107 107),Z3792,Z653⟩,⟨(R Z1044 u23 23),(R Z2482 u128 128),(R Z3969 u79 79),(R Z1044 u23 23)⟩,⟨Z1394,Z2804,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z239 65),Z1898,Z3462,(R u65 Z239 65)⟩,⟨Z779,Z2233,Z3861,Z779⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),Z4014,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1500,(R (R Z2938 u59 59) u61 61),Z1500,Z1500⟩⟩,⟨⟨Z402,Z1991,Z3635,Z402⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2327 u125 125),(R Z3897 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1225,Z2678,(R Z4051 u93 93),Z1225⟩,⟨Z1643,Z3004,Z1643,Z1643⟩⟩,⟨⟨Z546,Z2045,Z3737,Z546⟩,⟨(R u82 Z914 82),Z2380,Z3931,(R u82 Z914 82)⟩,⟨(R u82 Z1331 82),(R (R Z2747 u119 119) u125 125),(R Z4115 u107 107),(R u82 Z1331 82)⟩,⟨Z1751,(R (R Z3096 u59 59) u64 64),Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1840 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u65 Z128 65)⟩,⟨Z694,(R u98 Z2154 98),Z3826,Z694⟩,⟨Z1076,Z2499,(R Z3973 u79 79),Z1076⟩,⟨Z1421,(R (R Z2881 u55 55) u64 64),Z1421,Z1421⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1922 34),Z3488,(R Z296 u66 66)⟩,⟨Z786,Z2266,Z3866,Z786⟩,⟨Z1182,(R (R Z2616 u55 55) u59 59),(R Z4019 u23 23),Z1182⟩,⟨Z1538,(R Z2963 u125 125),Z1538,Z1538⟩⟩,⟨⟨(R u65 Z443 65),(R Z2008 u119 119),Z3680,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2333,Z3909,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1264,Z2692,(R Z4056 u93 93),Z1264⟩,⟨(R (R Z1655 u95 95) u128 128),Z3016,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z568,Z2061,Z3758,Z568⟩,⟨Z948,(R (R Z2430 u79 79) u107 107),(R Z3945 u93 93),Z948⟩,⟨Z1355,(R (R Z2752 u119 119) u125 125),Z4146,Z1355⟩,⟨Z1764,(R Z3119 u128 128),Z1764,Z1764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
