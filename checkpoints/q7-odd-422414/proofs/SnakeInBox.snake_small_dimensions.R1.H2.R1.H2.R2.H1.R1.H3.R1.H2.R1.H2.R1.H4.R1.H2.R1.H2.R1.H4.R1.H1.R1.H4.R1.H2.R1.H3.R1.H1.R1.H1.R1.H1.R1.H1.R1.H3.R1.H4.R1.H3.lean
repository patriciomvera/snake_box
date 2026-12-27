import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s1876070 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 114363102478534) (lf 3424633) (lf 141838208024582)) (node (lf 14698111123) (lf 53332555816989) (lf 14698111123) (lf 14698111123)) (node (lf 62126769446929) (lf 7584211051) (lf 62126769446929) (lf 62126769446929)) (node (lf 9298010295745849426076) (lf 3482023) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 40133852274697) (lf 123709085573265) (lf 3473791) (lf 40133852274697)) (node (lf 1581209) (lf 139103322218701) (lf 1581209) (lf 1581209)) (node (lf 12685090997) (lf 7852548147) (lf 12685090997) (lf 12685090997)) (node (lf 14228750536) (lf 3440961) (lf 14228750536) (lf 14228750536))) (node (node (lf 13892706443) (lf 14564368595) (lf 1835104) (lf 13892706443)) (node (lf 1482925) (lf 123709823844560) (lf 1482925) (lf 1482925)) (node (lf 34638576115755) (lf 1693423836420833336) (lf 34638576115755) (lf 34638576115755)) (node (lf 50033081294923) (lf 3490135) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 1677910035) (lf 123709622395033) (lf 1677910035) (lf 1677910035)) (node (lf 102815948431499) (lf 15839617226) (lf 102815948431499) (lf 102815948431499)) (node (lf 68723839311917) (lf 909407) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241755211) (lf 3391851) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 9799024774) (lf 1712209) (lf 3187075) (lf 9799024774)) (node (lf 120409073868947) (lf 53332555767837) (lf 120409073868947) (lf 120409073868947)) (node (lf 132503030800529) (lf 7449960527) (lf 132503030800529) (lf 132503030800529)) (node (lf 1581121) (lf 3244315) (lf 1581121) (lf 1581121))) (node (node (lf 5033517067) (lf 123709085524113) (lf 113259361976336) (lf 5033517067)) (node (lf 1843393) (lf 794719) (lf 1843393) (lf 1843393)) (node (lf 1466519) (lf 2007157) (lf 1466519) (lf 1466519)) (node (lf 647239) (lf 3178821) (lf 647239) (lf 647239))) (node (node (lf 14026940559) (lf 16443449557) (lf 105565599039546) (lf 14026940559)) (node (lf 11275657350) (lf 7449894983) (lf 11275657350) (lf 11275657350)) (node (lf 103916399648939) (lf 14020102025498824900700) (lf 103916399648939) (lf 103916399648939)) (node (lf 58829979607051) (lf 3440987) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 1237127) (lf 12765570287955625000986) (lf 1237127) (lf 1237127)) (node (lf 128655344107691) (lf 68727060930667) (lf 128655344107691) (lf 128655344107691)) (node (lf 106115557187765) (lf 1056893) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906480331) (lf 3375473) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 4764917767) (lf 53331750395921) (lf 3416479) (lf 4764917767)) (node (lf 1269903) (lf 123709890977997) (lf 1269903) (lf 1269903)) (node (lf 3959857203) (lf 111225898279995991999184944) (lf 3959857203) (lf 3959857203)) (node (lf 11806492703664705568816) (lf 3211559) (lf 11806492703664705568816) (lf 11806492703664705568816))) (node (node (lf 13624270987) (lf 1728595) (lf 113259898847256) (lf 13624270987)) (node (lf 12953297041) (lf 778319) (lf 12953297041) (lf 12953297041)) (node (lf 4362543129) (lf 8389566549) (lf 4362543129) (lf 4362543129)) (node (lf 1646665) (lf 3359055) (lf 1646665) (lf 1646665))) (node (node (lf 14161207443) (lf 1540282755513466902) (lf 113262583201856) (lf 14161207443)) (node (lf 11879653543) (lf 925801) (lf 11879653543) (lf 11879653543)) (node (lf 103366643826858) (lf 139104127525053) (lf 103366643826858) (lf 103366643826858)) (node (lf 120410282221707) (lf 3408225) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 1269787) (lf 120960977617098) (lf 1269787) (lf 1269787)) (node (lf 7315267629) (lf 139104127639757) (lf 7315267629) (lf 7315267629)) (node (lf 139100906021045) (lf 1056865) (lf 139100906021045) (lf 139100906021045)) (node (lf 44535523139655) (lf 3506545) (lf 44535523139655) (lf 44535523139655)))) (node (node (node (lf 13356032135) (lf 132505178595533) (lf 3359103) (lf 13356032135)) (node (lf 1286289) (lf 139103053766861) (lf 1286289) (lf 1286289)) (node (lf 12550824083) (lf 132506990739632) (lf 12550824083) (lf 12550824083)) (node (lf 178126521466952) (lf 3162431) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1171471) (lf 120410819158163) (lf 1523770) (lf 1171471)) (node (lf 1008911880117485712) (lf 12987084341976450695248) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 12953526441) (lf 16443408564) (lf 12953526441) (lf 12953526441)) (node (lf 14564335817) (lf 3359063) (lf 14564335817) (lf 14564335817))) (node (node (lf 15944596496403) (lf 6510288921) (lf 131955220676686) (lf 15944596496403)) (node (lf 15637881001) (lf 15638003880) (lf 15637881001) (lf 15637881001)) (node (lf 1548349) (lf 139104060407996) (lf 1548349) (lf 1548349)) (node (lf 129207314768011) (lf 3514795) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 12550643867) (lf 1810525) (lf 12550643867) (lf 12550643867)) (node (lf 12685025453) (lf 139104127393965) (lf 12685025453) (lf 12685025453)) (node (lf 139101174472877) (lf 3227907) (lf 139101174472877) (lf 139101174472877)) (node (lf 100949364644900102929465414) (lf 3506547) (lf 100949364644900102929465414) (lf 100949364644900102929465414))))) (node (node (node (node (lf 1138823) (lf 114363102478478) (lf 3449251) (lf 1138823)) (node (lf 12550627467) (lf 51133398294557) (lf 12550627467) (lf 12550627467)) (node (lf 132504104607917) (lf 925807) (lf 132504104607917) (lf 132504104607917)) (node (lf 9298023808193998979228) (lf 3547567) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 110512261177481) (lf 132505178595473) (lf 3506559) (lf 110512261177481)) (node (lf 1843353) (lf 8265136760400524181660) (lf 1843353) (lf 1843353)) (node (lf 16443220149) (lf 203417436569682) (lf 16443220149) (lf 16443220149)) (node (lf 1630279) (lf 3473729) (lf 1630279) (lf 1630279))) (node (node (lf 13892706439) (lf 14832804051) (lf 1917034) (lf 13892706439)) (node (lf 12081004712) (lf 876643) (lf 12081004712) (lf 12081004712)) (node (lf 32439015923739) (lf 1693423835615526968) (lf 32439015923739) (lf 32439015923739)) (node (lf 58829174317131) (lf 3539287) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 1677910023) (lf 119311240331416) (lf 1677910023) (lf 1677910023)) (node (lf 129205167038635) (lf 15839617194) (lf 129205167038635) (lf 129205167038635)) (node (lf 68723839311901) (lf 909375) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241787981) (lf 3441003) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1105927) (lf 62128917192783) (lf 3219847) (lf 1105927)) (node (lf 120409073868939) (lf 68725987057741) (lf 120409073868939) (lf 120409073868939)) (node (lf 132504104607889) (lf 909391) (lf 132504104607889) (lf 132504104607889)) (node (lf 35738222010417) (lf 3178789) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 13624254603) (lf 132505178546321) (lf 1245208) (lf 13624254603)) (node (lf 10537345169) (lf 6510338127) (lf 10537345169) (lf 10537345169)) (node (lf 101167016493206) (lf 1024117) (lf 101167016493206) (lf 101167016493206)) (node (lf 5302181895) (lf 3195205) (lf 5302181895) (lf 5302181895))) (node (node (lf 7674638247921714299016) (lf 16443482325) (lf 128655343566906) (lf 7674638247921714299016)) (node (lf 1384489) (lf 1612349146718289990) (lf 1384489) (lf 1384489)) (node (lf 103916399648923) (lf 14020102025498824900668) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410416455883) (lf 3490139) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 10330573028832560988180) (lf 12765570287405265141786) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128654404575370) (lf 62129722712141) (lf 128654404575370) (lf 128654404575370)) (node (lf 106115557187757) (lf 8658067553) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906513101) (lf 3441009) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 4765048839) (lf 53331750363153) (lf 3441021) (lf 4765048839)) (node (lf 1237135) (lf 139103322218715) (lf 1237135) (lf 1237135)) (node (lf 3959840787) (lf 111225898279995991998988336) (lf 3959840787) (lf 3959840787)) (node (lf 11806492703664571351088) (lf 3162411) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 11476885643) (lf 696403) (lf 123155503644696) (lf 11476885643)) (node (lf 15100747921) (lf 1843297) (lf 15100747921) (lf 15100747921)) (node (lf 3825541145) (lf 139104664330421) (lf 3825541145) (lf 3825541145)) (node (lf 14027399367) (lf 3440975) (lf 14027399367) (lf 14027399367))) (node (node (lf 14161240211) (lf 1540282755513368598) (lf 123158187999296) (lf 14161240211)) (node (lf 12416589993) (lf 860233) (lf 12416589993) (lf 12416589993)) (node (lf 103366643826842) (lf 139104597410012) (lf 103366643826842) (lf 103366643826842)) (node (lf 129207314800843) (lf 3440993) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 50029725442067) (lf 120960977617050) (lf 50029725442067) (lf 50029725442067)) (node (lf 11879686315) (lf 139104127639725) (lf 11879686315) (lf 11879686315)) (node (lf 139100906021037) (lf 1056833) (lf 139100906021037) (lf 139100906021037)) (node (lf 61028331806795) (lf 3359091) (lf 61028331806795) (lf 61028331806795)))) (node (node (node (lf 7305658333200028598407) (lf 123709085573321) (lf 3383707) (lf 7305658333200028598407)) (node (lf 1581213) (lf 139103053766813) (lf 1581213) (lf 1581213)) (node (lf 4094107701) (lf 132506990543024) (lf 4094107701) (lf 4094107701)) (node (lf 1679561) (lf 3350935) (lf 1679561) (lf 1679561))) (node (node (lf 43431850270727) (lf 14631469267) (lf 1572928) (lf 43431850270727)) (node (lf 160532187676712) (lf 12987084341976450662480) (lf 160532187676712) (lf 160532187676712)) (node (lf 12953526425) (lf 7047159865) (lf 12953526425) (lf 12953526425)) (node (lf 15638077641) (lf 3408215) (lf 15638077641) (lf 15638077641))) (node (node (lf 46731190542357) (lf 729113) (lf 131957099724906) (lf 46731190542357)) (node (lf 1400875) (lf 13355938164705535475786) (lf 1400875) (lf 1400875)) (node (lf 35738222026781) (lf 1139544861982818492) (lf 35738222026781) (lf 35738222026781)) (node (lf 981897982156300426) (lf 3359079) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 14698127515) (lf 53332555817045) (lf 14698127515) (lf 14698127515)) (node (lf 15906250925) (lf 1080994218401956012) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472861) (lf 3326211) (lf 139101174472861) (lf 139101174472861)) (node (lf 100949364644900102929465358) (lf 3252619) (lf 100949364644900102929465358) (lf 100949364644900102929465358))))) (node (node (node (node (lf 1204359) (lf 114363102445710) (lf 3506553) (lf 1204359)) (node (lf 14698111115) (lf 51133398229021) (lf 14698111115) (lf 14698111115)) (node (lf 132503030833297) (lf 7584211023) (lf 132503030833297) (lf 132503030833297)) (node (lf 4362592315) (lf 3383707) (lf 4362592315) (lf 4362592315))) (node (node (lf 2885804043) (lf 132506252353741) (lf 3539327) (lf 2885804043)) (node (lf 1581201) (lf 9298154428528259072156) (lf 1581201) (lf 1581201)) (node (lf 1515699) (lf 203417436569650) (lf 1515699) (lf 1515699)) (node (lf 5302198343) (lf 3522881) (lf 5302198343) (lf 5302198343))) (node (node (lf 927820697673220230) (lf 16443416787) (lf 1966192) (lf 927820697673220230)) (node (lf 161630893957126) (lf 7449944163) (lf 161630893957126) (lf 161630893957126)) (node (lf 11584834534455804051482) (lf 2072701) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 58829979639883) (lf 3359067) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1253527) (lf 1794139) (lf 1253527) (lf 1253527)) (node (lf 129205167022219) (lf 15772237994) (lf 129205167022219) (lf 129205167022219)) (node (lf 68723570810909) (lf 778303) (lf 68723570810909) (lf 68723570810909)) (node (lf 14027432139) (lf 3457387) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1543626759) (lf 53331750412305) (lf 3375485) (lf 1543626759)) (node (lf 1286173) (lf 68725987057693) (lf 1286173) (lf 1286173)) (node (lf 864788446778294416) (lf 62129722695761) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 11806492703664705601592) (lf 3309861) (lf 11806492703664705601592) (lf 11806492703664705601592))) (node (node (lf 10403045515) (lf 8265082710607389065360) (lf 102264782405656) (lf 10403045515)) (node (lf 12953297049) (lf 778331) (lf 12953297049) (lf 12953297049)) (node (lf 1515577) (lf 958549) (lf 1515577) (lf 1515577)) (node (lf 113812943986823) (lf 3293509) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 3422740499) (lf 5973368903) (lf 131953878499386) (lf 3422740499)) (node (lf 3288670247) (lf 1612349146718289958) (lf 3288670247) (lf 3288670247)) (node (lf 103916399583387) (lf 14020102025498824769596) (lf 103916399583387) (lf 103916399583387)) (node (lf 129206509478091) (lf 3318163) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 10330573028832560988168) (lf 121510733373595) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1417261) (lf 139104396091627) (lf 1417261) (lf 1417261)) (node (lf 106115557187741) (lf 8658067521) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906611405) (lf 3457393) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11208351879) (lf 62128917192721) (lf 3506557) (lf 11208351879)) (node (lf 10335993998) (lf 123709890977949) (lf 10335993998) (lf 10335993998)) (node (lf 12550840499) (lf 111225898279995991730552880) (lf 12550840499) (lf 12550840499)) (node (lf 12953559217) (lf 3359035) (lf 12953559217) (lf 12953559217))) (node (node (lf 13624369291) (lf 745555) (lf 1277980) (lf 13624369291)) (node (lf 15101075609) (lf 106390194929471084095537232) (lf 15101075609) (lf 15101075609)) (node (lf 12953526453) (lf 16913440980) (lf 12953526453) (lf 12953526453)) (node (lf 14564270279) (lf 3457359) (lf 14564270279) (lf 14564270279))) (node (node (lf 14161436819) (lf 1777753) (lf 128655746220096) (lf 14161436819)) (node (lf 15637815465) (lf 7584161833) (lf 15637815465) (lf 15637815465)) (node (lf 103366643761306) (lf 139104597409980) (lf 103366643761306) (lf 103366643761306)) (node (lf 120410416439435) (lf 3473761) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 50031738724379) (lf 120960977551514) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992683) (lf 139104396091597) (lf 12684992683) (lf 12684992683)) (node (lf 139100906021021) (lf 8657969249) (lf 139100906021021) (lf 139100906021021)) (node (lf 61028331806791) (lf 3391859) (lf 61028331806791) (lf 61028331806791)))) (node (node (node (lf 1122313) (lf 132505178595529) (lf 3408255) (lf 1122313)) (node (lf 1843357) (lf 139103322218709) (lf 1843357) (lf 1843357)) (node (lf 12416622771) (lf 132506722107568) (lf 12416622771) (lf 12416622771)) (node (lf 1745097) (lf 3375425) (lf 1745097) (lf 1745097))) (node (node (lf 9731956871) (lf 14228807826) (lf 1687630) (lf 9731956871)) (node (lf 1417385) (lf 15101305041) (lf 1417385) (lf 1417385)) (node (lf 12416524441) (lf 1693423836420964440) (lf 12416524441) (lf 12416524441)) (node (lf 15638143177) (lf 3424599) (lf 15638143177) (lf 15638143177))) (node (node (lf 954862087519273109) (lf 6510288921) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 58827831861259) (lf 13355938164705535475754) (lf 58827831861259) (lf 58827831861259)) (node (lf 68723839311931) (lf 1056863) (lf 68723839311931) (lf 68723839311931)) (node (lf 1053955576194228362) (lf 3424615) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 120409073885339) (lf 53332555817037) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906349229) (lf 1135037413930401964) (lf 15906349229) (lf 15906349229)) (node (lf 139100905906333) (lf 3350935) (lf 139100905906333) (lf 139100905906333)) (node (lf 100949364644900102929432590) (lf 3375481) (lf 100949364644900102929432590) (lf 100949364644900102929432590))))) (node (node (node (node (lf 1204363) (lf 113813011087502) (lf 3539321) (lf 1204363)) (node (lf 14698373275) (lf 68725718605853) (lf 14698373275) (lf 14698373275)) (node (lf 132504104607913) (lf 909419) (lf 132504104607913) (lf 132504104607913)) (node (lf 174826644299834) (lf 3522841) (lf 174826644299834) (lf 174826644299834))) (node (node (lf 5033287691) (lf 132506252353737) (lf 1179664) (lf 5033287691)) (node (lf 1843345) (lf 6510338139) (lf 1843345) (lf 1843345)) (node (lf 1515671) (lf 203416228479026) (lf 1515671) (lf 1515671)) (node (lf 598087) (lf 3547567) (lf 598087) (lf 598087))) (node (node (lf 11879456911) (lf 14832836821) (lf 2064508) (lf 11879456911)) (node (lf 11342766215) (lf 7047241799) (lf 11342766215) (lf 11342766215)) (node (lf 11584834534455803985946) (lf 68727329366109) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 50033081278475) (lf 3391835) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 1237139) (lf 12765570287955625001034) (lf 1237139) (lf 1237139)) (node (lf 102266125508746) (lf 1941613) (lf 102266125508746) (lf 102266125508746)) (node (lf 68723570745373) (lf 1720445433782452286) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832738507) (lf 3506539) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 4764852231) (lf 62127843434513) (lf 3391869) (lf 4764852231)) (node (lf 14832345243) (lf 123709890978005) (lf 14832345243) (lf 14832345243)) (node (lf 1466419) (lf 111225898279995991999184976) (lf 1466419) (lf 1466419)) (node (lf 11806492703664705601584) (lf 3326245) (lf 11806492703664705601584) (lf 11806492703664705601584))) (node (node (lf 11476787339) (lf 8855378520966094717072) (lf 105563317338136) (lf 11476787339)) (node (lf 15100780697) (lf 6376087631) (lf 15100780697) (lf 15100780697)) (node (lf 3825639449) (lf 958517) (lf 3825639449) (lf 3825639449)) (node (lf 13423403142) (lf 3342661) (lf 13423403142) (lf 13423403142))) (node (node (lf 5570224147) (lf 1540282755513466950) (lf 138550948364346) (lf 5570224147)) (node (lf 7046897705) (lf 1908841) (lf 7046897705) (lf 7046897705)) (node (lf 846779546229620890) (lf 14020102025498287898684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 129207314784459) (lf 3375457) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 12416393367) (lf 120410684874907) (lf 12416393367) (lf 12416393367)) (node (lf 3288703019) (lf 132507057873101) (lf 3288703019) (lf 3288703019)) (node (lf 139101174472891) (lf 1056881) (lf 139101174472891) (lf 139101174472891)) (node (lf 1695823) (lf 3482023) (lf 1695823) (lf 1695823)))) (node (node (node (lf 13355835527) (lf 123709085573325) (lf 3539325) (lf 13355835527)) (node (lf 1286297) (lf 139103053766869) (lf 1286297) (lf 1286297)) (node (lf 12148170899) (lf 132506990739664) (lf 12148170899) (lf 12148170899)) (node (lf 106115490054320) (lf 3522875) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 13624500363) (lf 6107586579) (lf 138548935098396) (lf 13624500363)) (node (lf 15101075601) (lf 12987084341976450695256) (lf 15101075601) (lf 15101075601)) (node (lf 12416622745) (lf 16913440948) (lf 12416622745) (lf 12416622745)) (node (lf 15638012103) (lf 3490127) (lf 15638012103) (lf 15638012103))) (node (node (lf 7748434236364146507923) (lf 794713) (lf 138551351017536) (lf 7748434236364146507923)) (node (lf 12416524425) (lf 132506789159081) (lf 12416524425) (lf 12416524425)) (node (lf 102816283967642) (lf 139104597278908) (lf 102816283967642) (lf 102816283967642)) (node (lf 129206509461643) (lf 3490145) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 10404224881745549475850) (lf 120410617757850) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15906218155) (lf 139104396091565) (lf 15906218155) (lf 15906218155)) (node (lf 139101174472885) (lf 3162371) (lf 139101174472885) (lf 139101174472885)) (node (lf 61028197556295) (lf 3424627) (lf 61028197556295) (lf 61028197556295)))) (node (node (node (lf 13745036271623) (lf 132506252353743) (lf 3441023) (lf 13745036271623)) (node (lf 1253521) (lf 123709890928797) (lf 1253521) (lf 1253521)) (node (lf 12685058227) (lf 1085497268139327664) (lf 12685058227) (lf 12685058227)) (node (lf 1745101) (lf 3408193) (lf 1745101) (lf 1745101))) (node (node (lf 13892722831) (lf 6241820755) (lf 1785946) (lf 13892722831)) (node (lf 1482921) (lf 15101272273) (lf 1482921) (lf 1482921)) (node (lf 1531963) (lf 1693423836420964408) (lf 1531963) (lf 1531963)) (node (lf 1663051) (lf 3473751) (lf 1663051) (lf 1663051))) (node (node (lf 1237015) (lf 123709622493337) (lf 1237015) (lf 1237015)) (node (lf 1342104577746755594) (lf 13355938164155175485482) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 68723570860061) (lf 1056831) (lf 68723570860061) (lf 68723570860061)) (node (lf 1053962173263995018) (lf 3359083) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 12550627475) (lf 68725987057755) (lf 12550627475) (lf 12550627475)) (node (lf 1450033) (lf 1135039063399170220) (lf 1450033) (lf 1450033)) (node (lf 7084401006900703232156) (lf 3449251) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 100949364644899552838074382) (lf 3408249) (lf 100949364644899552838074382) (lf 100949364644899552838074382))))))
set_option maxRecDepth 65536 in
private def p1876070 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117621381010875 0xc5222fc2090405 0xc0c222446188ba 0xf6e20d83da88c7) (w 0xe92232c41b0739 0x100c20043a58706 0xfaa1d0c3a108cf 0x6421f5c4010806)) (q (w 0x100c1e944698202 0xaec236c40108d7 0x11c6168833c88df 0xe161c2841906cd) (w 0x1062239c41b07f9 0xd9c1e784758836 0xe5223cc2bb08ef 0x11d41fe43958836))) (q (q (w 0x9c223dc36708eb 0x106c1f4447d83a6 0x108e211836688ff 0xaea240c1a3040d) (w 0xb442304483842a 0x12160c2843888c3 0x64415d833b0629 0xcee1ce83cf07d2)) (q (w 0x121e1a183eb0621 0xc5a1cac3950739 0x5b4227448985da 0x5d4224416d88ae) (w 0xf420b6c16d02f6 0xf5a0bdc40f0822 0xfbc1da444987b2 0xede1ec83b6876b)))) (q (q (q (w 0x115e2078411073d 0x106c1e2448b831e 0x1032246c3cf078b 0x107c1b3448f878a) (w 0xa8414e81a0883f 0xa640e582748923 0x125615484408927 0x2224bc2170341)) (q (w 0x126e0408499810a 0xef224ec3a10681 0x106c1dc449f8806 0xece24f83b28773) (w 0xf3a14cc2990341 0x104420744a18772 0x2ec1be838e8947 0xe3e0ea827486fb))) (q (q (w 0x252252c05104e5 0x10421e44a7810e 0x12ae03f80088953 0x106c1d844ad8106) (w 0x7f4258c3cf095f 0xf1e20883c68967 0x12de13484b58776 0x10da25cc1af0409)) (q (w 0x106221bc15d02b6 0x11961b3818f08ca 0x58c22344bb82c6 0x6ec16c44bd886a) (w 0x116a25fc31b0632 0x54222dc3070606 0xc72260c169022a 0xfb2261c1b9037a))))) (q (q (q (q (w 0x106c1ef43818702 0xfda1f6c3fd07bf 0x106c1f943f78806 0x9dc0f381dc87e7) (w 0x4640a944c584e6 0x1326069810c898f 0x10041a6837f0825 0x474090815286ff)) (q (w 0xffe25183fe823b 0xe560c683950289 0x54c0ab80f501d5 0x10060208043095a) (w 0xe2c1bbc40906ed 0xfd2265c0bb0002 0xfcc1fe43f58822 0x1002192c325099b))) (q (q (w 0x6cc0d744018232 0x754267c2070406 0x19c00444d18006 0x129404a44d380d2) (w 0x21c13944a58102 0xe0e1c1839689ab 0xb821cbc32b0699 0x17c04a44d783a6)) (q (w 0xb8407b80e689b3 0x13760e984db85ca 0xb92103c1d3040d 0xd0a26fc02f0062) (w 0xbb417144e185a2 0x11fe23f83b089c7 0xe52272c32906a5 0xe561b2835d02b6)))) (q (q (q (w 0x139e194815906ad 0xa62274c2ed06a5 0x92419c4299852e 0xc8c17384e489d7) (w 0xf961f783e489cb 0xf821f7c2e706a5 0x91411e43e18822 0x13be09c819689db)) (q (w 0x13c61ac81230671 0xd62279c21d0409 0x2e227ac15905ce 0xb9c18b44f7807e) (w 0x13ee125835889f3 0x2227ec21f0581 0xd7423444ff8086 0x1174222446986ca))) (q (q (w 0x13861ae84e08a03 0xec21eec40307b9 0x35416c43b188e6 0xd02201c3170636) (w 0x96c1a04473899a 0x139627282da899b 0x80210dc21b092d 0xddc1d44497843e)) (q (w 0x7c1bbc1990002 0x1b402d80590042 0x89c0d0401f80d6 0x166158843c8043) (w 0x10a202dc24906a5 0xac422c406b8562 0x10a6156843e8753 0xfc2011c0230341)))))) (q (q (q (q (q (w 0x74c10043f187b2 0x140e149835688b3 0x11d61b384750681 0x11dc15b45058656) (w 0x99c1e3841c88ef 0x71c1bb450786ce 0xd40ee41c18382 0x6321bbc27304e2)) (q (w 0x632284c36d02c6 0xbf2285c373093a 0x50c193450d83da 0xba416d414385be) (w 0x128415d43018602 0x97c0d0450f84a6 0xb3c18e451184c2 0x4c40c8834301fe))) (q (q (w 0x8611280208a27 0xc7418b80fb0a19 0x97423783428a1b 0xb4101446f85a2) (w 0x123415b402d806a 0xf5a28ac269091b 0x12c40fc43f187e2 0x10841b345178576)) (q (w 0x146614084348843 0xef61de846b056d 0x322235c25d056d 0x10741b340d181a2) (w 0x111c0ba84348a37 0x107228ec27f0502 0x66220ec40f0822 0xf4415b43af875e)))) (q (q (q (w 0x252207c40f0822 0x26c21d44118082 0x1486051842a8a3f 0xf641e0452384b6) (w 0xd9c20e834e8783 0x83c0598426883b 0x11c41f5830e8a4b 0x149e222846305a2)) (q (w 0x10ea294c0a90875 0x5c100452b8a26 0x14b610f80178406 0xf5c1ec8415069d) (w 0x80400b81ae869f 0x1056242852887af 0x11c2297c09d0869 0x9c421f447b88f6))) (q (q (w 0x14ce05182628a63 0xf5a29ac2d10595 0x121421d4537837e 0x86c0e683d68a73) (w 0x12f421d41cd8342 0x9c229ec0a90a77 0x66229fc1cf0522 0x4c421543ad875a)) (q (w 0x150e236833c8a83 0xf2a259c4b30575 0x22c13b43cb87b2 0x1114231847a87b3) (w 0x2d41f4846088f7 0x96c20c842b0836 0x118c222847b06ce 0xb8401b81da8833))))) (q (q (q (q (w 0x118c29a441b85c6 0x21c2424535888a 0x11f414784408a8b 0x111a2a3c4290552) (w 0xb3c18c454986a6 0x1536050842a8a97 0xcf22a7c1a903f1 0x4c42854551859e)) (q (w 0x82411084608aa7 0x14060c485008aab 0x11c227fc04109fd 0xdd4241447186de) (w 0x134602084d08907 0x143a230c30308c1 0xaac28b42a98552 0x143e15385148557))) (q (q (w 0x11ba1b6c36d0975 0xdcc19d446f86e2 0xdee1bd80008677 0x2ea000c3790001) (w 0xe3405d43798716 0x61e1cc81868177 0xd9a0ccc3ab0331 0xe9c1c34367884a)) (q (w 0xe2e2048392870f 0x6620c3c409030d 0xfec00041998816 0xe361e683ac8003) (w 0x11821bdc39b06f5 0x68c100439386de 0xc1c0e2854e8733 0x2f416c831c8737)))) (q (q (q (w 0x142216cc2fd01f6 0x71428343a78262 0xeb609881908757 0xe72019c03301d5) (w 0x72c1eb43cd870a 0x10260b7850287f7 0x7fa1b9c3730a51 0x12d4135440b8766)) (q (w 0x80401881de884b 0x3ec17e4461840a 0x108217ec317063a 0x111422d830107ca) (w 0x117418944218886 0x144a25dc2090442 0x141e21d842b04b6 0xd0a289c02f01d5))) (q (q (w 0x3fc16781910742 0x107228ac31b062e 0x110c222845b05d2 0x145e0b78358883b) (w 0x119622d850108c9 0x10d40ae807d0871 0x155e0988509031a 0x29c04e84bd08c9)) (q (w 0x156e11882728ab3 0xc2c01d81ab03f9 0x28c2a0833e8357 0x12f41a6841308ce) (w 0xb9c1a445418876 0xcac05485408abb 0x9e422282d1088e 0x15060d0829d053e))))))) (q (q (q (q (q (q (w 0x93a247c48f04d1 0x10f421581a904b6 0x99c0df83d70146 0x10341dc83c5046a) (w 0x9e420182e70692 0x111c195828f087e 0xaf42a081a1053a 0xd2422b85088abf)) (q (w 0x10ac21d82e70262 0xd9405180a90806 0x9e415e85410abe 0x111c195829f086a) (w 0x63214ec1a1053a 0x123c1a6429f879a 0x109a15ec15f00ea 0xc25c4457841e))) (q (q (w 0x10f41eb81df0062 0x12e60538426891f 0xb82284c0a7045d 0x9141ab454185ce) (w 0x58c245834c8abf 0xbfa245c32b050e 0xb8417282ff81ee 0xe941d3842a8ac3)) (q (w 0xd3422e84170166 0x10ec14381630916 0xfac1c943a78656 0x10ec09880a70686) (w 0x10ac12d82d10152 0x13d425d43938146 0xe141ce83e9031e 0xe4a245c22108ba)))) (q (q (q (w 0xa7416084450412 0xcac17485268727 0xdfe1bf83408977 0x13d6195828702c6) (w 0xd5c1d281590325 0x11741a18447080e 0x4c405382d109ea 0x27421a80a90876)) (q (w 0x95412f82490856 0xa740d084450726 0x63418483cc8327 0xd5c17681590886) (w 0x14121c9c44706a6 0x13d421a44078616 0x2a421d8131013a 0x158e051842b04b6))) (q (q (w 0x110c2b2c2ed0835 0x93c1df83b50736 0x111c16082090352 0x28c215825b0ac6) (w 0x8d427e843d04ca 0x101e09884068737 0xff40c684e70681 0x139e1e183b9074a)) (q (w 0xefa1cdc29d0735 0xb0c12782db07ca 0x123c11a81c50352 0xd4c17382ed0886) (w 0xa741b18563088e 0xafc124825504ca 0xe4a247c1a10736 0xc8a1c9c131080e))))) (q (q (q (q (w 0xee41f9824f0592 0x14141a083fd0593 0x77a2b3c1310656 0x68c24b82050082) (w 0x111c27382ed049e 0xe4c21e85150ace 0x123c054843b0262 0x92415f842b046a)) (q (w 0x64c1cd825504be 0x64e14e81a104ca 0x135a132c4bb0889 0x149c22182bf85ce) (w 0x96c104832b04ca 0x9d2132c0a30856 0x3f404382fb03a6 0x994223850306a6))) (q (q (w 0xb0411784d5048a 0xa740d08415014e 0x11c41d881f884cb 0x6fc1b1843d0352) (w 0xe6e21e820f04e2 0xb0c23883ed0601 0xe6c23e84430656 0x9c40df84450656)) (q (w 0xc0420484468603 0x10ec20a80a7084e 0x90412482730a8a 0xa740d0826504aa) (w 0x9d2132c193087e 0xed40fc81bf010e 0x1354118824f077e 0x824215825b0352)))) (q (q (q (w 0xb0421e84150146 0x14a2180c36309fa 0xc0412082730a8a 0x10fc14e81a104ca) (w 0x15041a542658326 0x63c0e9839f0946 0x58e195816308ca 0xb020c7c3cd0aad)) (q (w 0x1562180c29d0a12 0x116c054843b0916 0x81a1cdc44508fa 0x3f412782fb0346) (w 0x111c281835309ce 0x10ec22e813102c6 0x28c21580a909fe 0x91411c809d086a))) (q (q (w 0xc04110839b0462 0xa740d082c10a46 0x5c0044163888a 0x10fa016c26f005a) (w 0x58e132819302c6 0x81e215825b0aa5 0xcac04e80a3097a 0x28c103426f868a)) (q (w 0xd641a981590652 0x10ec137844705da 0xa7427e83770152 0x10ac12d8392840f) (w 0x914054843b0146 0x13f421e81a1040e 0x64c21f8163053a 0xcac23d416384ca)))))) (q (q (q (q (q (w 0x9400784ca840f 0xb54089811101de 0x5140a381fb03f2 0xe0c1db830f0626) (w 0xe141b3842307d2 0x5640b782e70872 0x81c223850306a6 0xa7a007c445060a)) (q (w 0x63c223850302b2 0x115c00740258262 0xc14012843b016e 0x1c413881bf087a) (w 0x14a2007c44504e6 0x3c23e845b004a 0x155a007c27304aa 0x2a421d8131093a))) (q (q (w 0xddc27484470656 0xc1c01240b784e6 0x11f422180a90876 0x9cc215800f016e) (w 0x954120825f0492 0x64c21f826502c6 0x10d2007c29d0342 0xe042aa4025874e)) (q (w 0x10ac09884690746 0x109c054843b0146 0x16427e8221088a 0xb6a077c2c106c2) (w 0xcac1ef844707de 0x6342858321073a 0x10ec098815b072a 0x6fc1b083650152)))) (q (q (q (w 0x1ec2218439086a 0x151c2158071010e 0x10a402c827104e6 0x954120825f0492) (w 0xa740d0800f01de 0x3be0988520801f 0x2a421d815d031a 0x4461848385073a)) (q (w 0x111a089c2870579 0x69c1d741458656 0x56e0e98560828f 0x576194832b0a91) (w 0x58e22e83ad0855 0xd020c7c12306b1 0xb041fe81eb02ba 0x10ec15083b90262))) (q (q (w 0x6a40548447049e 0x10ac12d82350ac6 0x10fc21e800f0146 0x7ae17784028327) (w 0xd620fdc4f106a5 0xeaa110c2790a3a 0x7c415a425f8612 0xf1c224824f04ce)) (q (w 0x107c28d8423093e 0x93c0fa82b483e3 0xf241e3849f07a2 0xad4250824e83eb) (w 0x7d413381f303ee 0x16a0f8c23503e2 0x414061405b848e 0x16c0fd41058212))))) (q (q (q (q (w 0x50e0a1826a83e7 0xcea0fac2090805 0x2b4055843b08ba 0xa0412e84350856) (w 0xe1422482b90576 0x2b6182820b0846 0x10d20f8c25703e1 0x10ac0fbc281012e)) (q (w 0x10aa132c1f104ba 0x109c05580b10a56 0x112415d8209041a 0x107c1d284670846) (w 0x7c4140843506ce 0xc2c13280ad088a 0x2b60e284428157 0x6ce0db81b3062d))) (q (q (w 0x6ee18d81bb0631 0x7bc17682f506ed 0x2ec0b0851e83e3 0x33c169811b071a) (w 0xcac282833d0696 0x111c146828b086a 0x9e421f82e703e2 0x8c428d84a308ce)) (q (w 0x107c24f824f047e 0x7e205dc1a90616 0x8b2067c1e303c2 0x67c18b8319020a) (w 0xcf416781fb033a 0xd641a983290246 0x9c01d837a820b 0x8ac0fe81f9084e)))) (q (q (q (w 0xdea01dc3170412 0x7f40fc8027001a 0x3401d81f4801b 0x95c129824f009e) (w 0xb4c1d7830b0352 0x111c195833d059e 0x8fc05d80cf020a 0x127c23383b7049e)) (q (w 0xc2c0d4841f0846 0x9e405582b303de 0x76413a402784ae 0xc1410584788077) (w 0x9e12b8027088a 0x9e013830b08ed 0x9a027c40f0699 0x22c01d402784ae))) (q (q (w 0x55c0b980ea8077 0x6e40de84888157 0x33e1ce81908177 0x41613a80530479) (w 0x67c14881cf0a7e 0x98405b842a8237 0x67401082c104aa 0x11040078207016f)) (q (w 0x153a091c1ef004e 0xc1412d842b0a4a 0x108c1db812302c3 0x6fc05b8445060a) (w 0x110400781ef04e2 0xc2c1c240b7804e 0x10d40af834d081a 0x11041958279052a)))))))) (q (q (q (q (q (q (q (w 0x101c2944123804e 0xb0412a82610856 0x67401384410042 0xedc0b0847a8373) (w 0x6e422283050846 0x8f40298275037e 0x67419a8123016e 0x9c220811b001e)) (q (w 0x7aa05bc4470656 0x9c220800f044a 0x8d4089852e8247 0x9c22080b7087e) (w 0x110205bc4470656 0x2dc22180270222 0xa9205bc439088e 0xb9c18f4111813a))) (q (q (w 0xdb40c580ff0696 0x2d416784350876 0x98c19e8475015e 0x67c19582c104aa) (w 0x107c233800f044a 0x97a089c51b0946 0xa4421f8161846a 0x110c184811304f2)) (q (w 0x9c220800f0246 0x48e08a80c28227 0x40c083826d02a6 0xb9c21d82e10376) (w 0xd341a48159097a 0xa54185851b0946 0x9c22081b904f2 0x2dc22381130656)))) (q (q (q (w 0x10ec1c9842a8317 0xb04054825504c2 0x73e0138441044e 0x11040cd818b0222) (w 0x44c0ce8335004e 0x14f41a64111888e 0xcac0dc8279052a 0x111c08980270882)) (q (w 0x110c184851b0946 0x9e40e7418b8222 0x62c21f823504be 0x67419a81110886) (w 0x93a088c4470226 0x2d429d41138352 0x2be1608263015e 0x9c413a80890479))) (q (q (w 0xba41a580af03ca 0xcac148811b0886 0x226007819f088e 0x67c04485330325) (w 0x9c22081ef001e 0xc1428d84a3016e 0x11ea044c111088a 0x2be19582c104aa)) (q (w 0x2d4215825b040d 0xa541a684bd0876 0x146c25180af04f2 0x106205ac4470656) (w 0x2d410482290656 0x27401240b7888e 0x10fc01384410152 0x9c2208089016e))))) (q (q (q (q (w 0x111c0888445060a 0x89c112800e804b 0x41413840898582 0x7ec082c1e9016f) (w 0x14ca088c19f004a 0x110408dc00f033e 0x3c0888193004e 0x446013844103de)) (q (w 0x14c0c5c1dd04e9 0x64e1bb823d000e 0x63419481590a05 0xd9c1d2813108ea) (w 0xc241948474831b 0x10ac22183930262 0x22412a82610176 0x1104054843b004a))) (q (q (w 0x29c0b14089804e 0xc141b383a50146 0x2a421d8089088a 0x22608880270882) (w 0xa4c21f827902c1 0x9401384410112 0x3be07781908223 0x29c054843b08ba)) (q (w 0xd9c1d280270882 0x110c2b28445060a 0x22415082930222 0x9c220802503de) (w 0xb940f682fe804b 0xd1c16d402785c2 0x9d411881bf0646 0xa3421a807b04e6)))) (q (q (q (w 0x57c1a782b88113 0x6fc2724111851a 0x58613982750462 0x37e1bc838b01bd) (w 0x58e179817d06b1 0x5f60ce819f001d 0xdea010c0210911 0x10e40a180dd046e)) (q (w 0x9f413d8221075e 0x37616d82e705be 0x10d20a1c1190011 0x58e13c828102c6) (w 0x13e2089c2350225 0x103415a83490412 0xd520dcc27f079e 0x5ac0cb41cf85ee))) (q (q (w 0x7760df839882d7 0x7860d1803f0409 0xf1412781dd04cd 0x67c05b41dd8772) (w 0x2da013c15b004e 0xf5a0adc47d0482 0x2da0f1c201036a 0x126c13b40b78396)) (q (w 0x5c0d1824f0462 0x1c404a40178402 0x7c6179835483d7 0x8d40fac48d04cd) (w 0x92c122847c83f3 0x9e0e98026840f 0x7ee0d082f103f5 0x80a0dcc5510371)))))) (q (q (q (q (q (w 0xff40dc4225805e 0x6e611a832b0592 0xb2113c1bf05c1 0x11f413a802d80a6) (w 0x13fc240422983a6 0x9d41188053049e 0xada115c1d308fa 0xc1c23b422d88da)) (q (w 0x5e40bb80c2846f 0x8fe2ae844682ef 0xada122c16f02a1 0x118c23b425f8892) (w 0xc5a132c44104ae 0x8241678489047e 0xff420682b5067a 0xafc21f423f879e))) (q (q (w 0x128c21e81b90692 0x81c27441b987a2 0xb1419142078532 0x684103843f046a) (w 0x111c2448219043a 0x119c19e82cf0372 0x8fc1f9843d07a6 0x9411f8385056e)) (q (w 0x8d411382668373 0x87400b4207878a 0x81c21f81d30532 0xbb421e83cf0772) (w 0xcac22384e9056e 0x9413281b90652 0x110a00bc44104ae 0x110412b8017046e)))) (q (q (q (w 0x6e60df8202802f 0x81e20181e905b1 0xaec1e783b90455 0x9e411482090882) (w 0x866012843d002e 0x22210ec23904e5 0xc1c28d83e107ea 0x9d40e984430586)) (q (w 0x9e4146843500f6 0x110400b827f087e 0x1ee2238025087a 0xb8417181d701cd) (w 0x22617681630442 0xfe20b1c5430575 0x78421342218782 0xaec241824f0412))) (q (q (w 0xe1421183cf0782 0x10f4044844508c6 0x110400b807b004a 0xdea044c43f046a) (w 0x1341d780dd0392 0x93c1938011034e 0xf2c1f083f504a2 0xb0c211851b0782)) (q (w 0x1ec0448443060e 0x110400b827b04fa 0x1102008c43f046a 0x964215801703ee) (w 0x46220843f0022 0x1112026c08109fd 0xb2c167830d062e 0x82410282e70346))))) (q (q (q (q (w 0xf7415d804d05b6 0x146c20f83cf07c2 0x110c18382c3070a 0x9c4139847d037e) (w 0x10f400b82790882 0xb2044c011004a 0xfd415d81610412 0xe1428d83cf07c2)) (q (w 0x37622183070586 0x22406e82190021 0x1ec00b82790882 0x46012843d0022) (w 0x4400bc2570881 0x1ee0cf82fa8023 0x72c249802d04e1 0x120c1f88314805b))) (q (q (w 0x6b41024089842a 0x69e11a825081bb 0x142a0e4c235049d 0x27400841cb8656) (w 0xe1409880ce83c3 0x33e00882610856 0x10ec20684bd072d 0x95411a80a903ba)) (q (w 0x10f4008817d0436 0x111c21f8287004a 0xf5a0eec1e1086a 0xb04152819b03ce) (w 0x440be821b03ba 0x7760f08025087a 0x8040e9845b0169 0x86c148800f036a)))) (q (q (q (w 0x9421e801102fa 0x5f410d80af03ba 0x111c012843d0022 0x6d422c82fc815f) (w 0x5f410d800f037a 0x6f6054810c816b 0x2bc05a8291016d 0x9421e801102fa)) (q (w 0x1340aa40af83ba 0x10e40df80db0406 0x5640af842105ba 0x110c20e82e90586) (w 0x118c28d83e1004e 0x111413c81e1086a 0x10f40be821b0582 0x7740578011004a))) (q (q (w 0x119c283404d888e 0x104c05480a3074a 0x6cc1738349082e 0x5f410d81d30402) (w 0x93419e40b58656 0xfdc23382cb0646 0xc1c161841f07ba 0x2d4221850d059e)) (q (w 0xa44007804d0656 0x77405782c104f2 0x10f4008817d0436 0x7ea026c447004a) (w 0x118c06740af8922 0x2a421d80a708ba 0x5f40578011088a 0x4205ac011009a))))))) (q (q (q (q (q (q (w 0x6d423040b78236 0x86c05a80b70336 0x9421e801102fa 0x3e419c835a816b) (w 0x2a4059810d0182 0xc6c18b80d504c6 0x86c007849105ea 0x10f4008804d02fa)) (q (w 0x2ec23040b3804a 0x2d4059819b036a 0x10f4008817d0436 0x3ba059c04d004a) (w 0x2d60088367074a 0x29c21d845d08c6 0x2de22280110152 0xb8c02380f30379))) (q (q (w 0xb5c0db831b040a 0xb04248802105da 0x1340be821b0166 0x9421e80b70022) (w 0xc1c05a843a8043 0x6dc18e80a901fe 0x2dc010844308c2 0x2cc16084910542)) (q (w 0x9421e817d0436 0x632010c011009a 0x10ac054843b060e 0xb0412a802d0a22) (w 0x8414982290886 0x440be821b009a 0x1102008c025087a 0x44010c37306e2)))) (q (q (q (w 0x961db83e68023 0xada016c0550479 0x13a026c28d069e 0x11b423840b3851a) (w 0x2c42138483016b 0xa3405a82b68163 0xd7c19580b1086a 0xcac1bf40b18022)) (q (w 0x2c422240b586be 0x109a058c4470882 0x9742a640b7814a 0x9da058c4410162) (w 0x143a05dc231010e 0x8d425b40cf8502 0x74c0ad40ef8392 0x9d4029827081f3))) (q (q (w 0x91c120827280a7 0x46e10682aa821b 0x56e0d4840b0225 0x63611a84250225) (w 0x6ce13584b5049d 0xb9417181e903b5 0x6f614c8272836f 0x14604080510129)) (q (w 0x9d2055c0ab02a5 0x76e1ec823d0486 0x13ca0eec3ff0695 0x157c0de41ad835a) (w 0xdfa0dec19d052e 0xd620f0c32b04ba 0x6d40d741f785f2 0x6441d084e0835f))))) (q (q (q (q (w 0xd941ae813104b6 0xb8c0f482e48323 0x7a61078314836b 0x143a0fdc2570a1d) (w 0x92c19c4201846a 0xcfa10cc35906aa 0x28421d4227864a 0x8b611683408457)) (q (w 0x55a11bc4fb0671 0x121406184c701ea 0x4f409b822b024a 0x95c0d484b2826f) (w 0xe41b2836306be 0x10f40518441041a 0x4dc04f842709fe 0xcda037c06f012a))) (q (q (w 0x8d421f4137846e 0x7ec115806f0a8a 0x10d405184410502 0x1514242843f00f2) (w 0x1bc038822b06be 0x33e1af80ce80df 0xd8c1af820d0965 0x854237413d86ca)) (q (w 0x10ac2138441088a 0x8ae176831883f7 0x8b211bc08702a9 0x69a116c36506be) (w 0x7b417d4239877a 0xc420f6c35506ae 0x63c274423f85a2 0x1f4139418f85da)))) (q (q (q (w 0x91e12d842a8483 0x10bc12b80a90865 0x12fa125c18504b6 0x96c219424d81fa) (w 0x67c117425584ae 0x95c229422f833a 0x28c12581850142 0x884193424b8496)) (q (w 0xaa2110c235034e 0xda41cb42618352 0x69e15681a684cb 0x2c2089c2af0225) (w 0xc140f440b1892a 0x9be1b484f483d3 0x6320cdc19b07f5 0xab40d9418d855e))) (q (q (w 0x56e185815a8367 0x7ea138c36b0165 0xdc40b141fb892a 0x72615681c882c7) (w 0x3ba088c36b0221 0xac40ad40ef855a 0x7861b481e082b7 0xd601a826d03bd)) (q (w 0x1362067c235019d 0xd7c09e82a90072 0xd7c03a820083bf 0xa3412f40758496) (w 0xbdc1a18447080a 0x4b409c81350186 0x806125836506be 0x1361b2835f0099)))))) (q (q (q (q (q (w 0xf3c1ef853705b5 0xd941b1835f056e 0x31212fc2c30496 0xf7416682cb0026) (w 0xf5c0df82db07c6 0x97c14481990722 0x110c06582d70586 0x13422382ed02ee)) (q (w 0x10f4100819702b2 0x10d410682110426 0x92c1b184270882 0xb9c18e82cf0136) (w 0x82405280a90636 0x14e2009c13f0a72 0x444223404d827e 0x30a062c2e705ee))) (q (q (w 0xd0a09ac139026a 0x3141e984670a96 0xd7c09681350576 0x134009824b06ca) (w 0x2f412640c5886a 0x1d414c843e8273 0x2fc0c0815d04f2 0x4e409f81bb097e)) (q (w 0x2a422080c5032e 0x4e6026809b086a 0xc9c11882350a61 0xb7416d8141037e) (w 0xbb41a884430586 0xd8c1738111088e 0xaec1e783f307be 0x4461b2835f0496)))) (q (q (q (w 0xc6409c82cf02c5 0xd9406281970222 0x26c21a80130496 0x2a40264013809a) (w 0x2fe05f80c8818b 0x4e06280130881 0x2ce1b2835f0165 0x110421f828100e9)) (q (w 0xd7c1304075886a 0x57c19582708223 0x7ea09cc24b06ca 0x13420a80a1014a) (w 0x14d20a0c013027e 0x111416182eb028e 0xb8401b80e6828f 0xdf40a3844305c6))) (q (q (w 0xc3c18a82e701e2 0x119c1688471065a 0xf541e983db0702 0x4bc10a8483079e) (w 0x110421584270196 0x284052817902ee 0xd8c1af8197082a 0x4fc026824b06ca)) (q (w 0x5040968013088a 0x32c05480b08197 0x111a009c013009a 0x314220804d8272) (w 0x61421d809b086a 0x32e02181ac8163 0x32400481170255 0x32626884d30196))))) (q (q (q (q (w 0xebc26d81c30885 0x3411981bf010a 0x93c15581df00c2 0x10f410681a90222) (w 0x1d414c81b10192 0xf3c25783b90162 0xd8c1af8279056e 0x314220824b06ca)) (q (w 0x4d408380c30136 0x4c08584270206 0x10ec09f80a10856 0x3240d0400d830a) (w 0xd6419982f50326 0x30c0c7813506ae 0x31403a8103020e 0x10ec00981950136))) (q (q (w 0x1104026800d030a 0x10ec04d8435018a 0xb4418a400d830a 0x85424183d50702) (w 0xd7c22080a5084e 0x3fc125836506c6 0x11140c2843b0026 0x61421d80a9001a)) (q (w 0x4e11a81b2801b 0x13600181d7099d 0x54a03ac1c505bd 0x5a406084c10066) (w 0x2c61768516814b 0x5a062c10709dd 0x73a064c2470146 0x8b2073c2f7026e)))) (q (q (q (w 0x89a078c25d051a 0xd7c235410386be 0x96c0d3410786ca 0x86403d83388217) (w 0x3ec10c407b83da 0x5ec13240fb80f6 0x5c40a94117856e 0x4e60068438825f)) (q (w 0xc2c0fe41418022 0x85c0cd41478352 0x57e176831a82bb 0x54c0ab80f50305) (w 0x5a607e818282c7 0x5de21f81130879 0x4ba0bdc3cf0772 0x1da0c0c0c30246))) (q (q (w 0x30a000c0010712 0xb203bc0d501e6 0xa6c1208153037a 0x454052402d80fa) (w 0x4dc0bc81f080fb 0x45a052c17905e6 0x79c01a40d584fe 0x3ce0068186806b)) (q (w 0x29208bc2b1028d 0xdbc11f40a58182 0x39e06080e6826f 0x8e2044c3750111) (w 0x5d40164147854e 0x4de1818136805b 0x76a0bcc2ad0441 0x67c0c540318062))))))))) (q (q (q (q (q (q (q (w 0x616262823d0486 0xc207bc0f70185 0xb1c1914187800e 0xf2423383f7067a) (w 0x62e11a826901de 0x53a0c7c2c302f1 0x2fc095414f821e 0xfac23840bf823e)) (q (w 0x7742384137826e 0x111c123832b05d2 0x51a0cac4450886 0xcac09b419984fe) (w 0x113c226825b05d2 0x3c209bc44b085a 0x110419583790266 0x44079816502ce))) (q (q (w 0x10ac21a832b04e2 0x26c0c484470882 0x2a405082550142 0x33401480de8137) (w 0xf7c16682db05ba 0x121c19783fd07b6 0x43c12d81030686 0x4b409d82450856)) (q (w 0x3b40b582e701ee 0x86407d82c3017a 0x4fc03e844300f6 0xa622282d102de) (w 0xb442208089016d 0x32405480ff088a 0xa40528135032e 0x26c231816f0022)))) (q (q (q (w 0x79c05482a28053 0xd54170833304da 0x1f405882ed011e 0x39c0618123025e) (w 0x26c014816f018a 0x4c40fd40298282 0x1ee21582b30876 0x10fa03ec0290875)) (q (w 0x42c12880830ab6 0x252047c05f09a6 0xfc13c808f095a 0xee4224843d020e) (w 0x11bc1fe84050416 0x10ac098807b0686 0xfe03e82d10052 0x27c22e8089084d))) (q (q (w 0xb441b18029007e 0x5cc0c0403f84ae 0xfc29c407b82aa 0x60201fc4450052) (w 0x4203dc07b01c2 0x50c0a9403f807e 0x94a047c1750113 0xf3c10283b90346)) (q (w 0x95405c82b70446 0x10404a805f00ca 0xada04dc2b30052 0x26c159801702f6) (w 0x26c28c843e8137 0x5e428e814e8137 0x95422182c3028e 0x25401b809700be))))) (q (q (q (q (w 0x1061598041099e 0x109c0d481c50235 0xd8c00b8443087a 0x10404d40a18566) (w 0x2840084041807e 0xfc04d80990082 0x55c09480948083 0x28607284df0137)) (q (w 0x892020c43f0082 0x47405f40a5806e 0x6fc28e81f88163 0x2de0c182ed05c2) (w 0x2f60ac80d502d9 0x4c428e81e1088d 0x23c04b842b017a 0x3d407580b1016e))) (q (q (w 0x95c044815702b2 0xa4004811900ce 0x10fc020813f007e 0x1c0ed40418282) (w 0x23e11b8089006e 0x1460e9804500a1 0x10ac191813108e5 0x9e412080970462)) (q (w 0xcac059804f086a 0x56422184470586 0x4403e8041011e 0x264028800880fb) (w 0x10d401d827304ea 0x56402780b304f2 0x44223808f0656 0xee12b804100fa)))) (q (q (q (w 0xf941fa829702c1 0x12c1df83bb0046 0x2e412982090212 0x17c03281a90222) (w 0x744015809508a2 0x1c0ed803103aa 0xb416183630566 0x13e0a180aa8047)) (q (w 0x1154027802300f5 0x124023815e8047 0x134c0e984a7008a 0xbb427182e101ca) (w 0x741c3806c808f 0x4c4084804b0786 0x10ac05c82530412 0x17c03281a90222))) (q (q (w 0x7540158095087a 0xacc00381db0062 0x8c027807b005a 0xfc0148011008e) (w 0x7612b803b0082 0x502011c19d040d 0x20c255801d803a 0x125200ec141003a)) (q (w 0x644222402b814e 0x4aa016c5010856 0x3f40bf811f0242 0x924011805b0a06) (w 0x814160801904c6 0x32c296821f006a 0xac00184dd005a 0x21c21d809d0146)))))) (q (q (q (q (q (w 0x1a402180a9012a 0x72a00cc059092a 0x10a2011c447097a 0x22c0ed40198032) (w 0xa3c11e402b800e 0xb624a827704ea 0x30407e84eb0a05 0xbea018c29303e6)) (q (w 0xa4c0f9803101f2 0x87201ac49502ba 0x2141c7403b8102 0x86c01d8008807f) (w 0xfc00c80350582 0x41201ac4950526 0x1264016403b833e 0x644218402d80a6))) (q (q (w 0x129405380448083 0xec17d81d90012 0xd401681f30062 0xee00c84950526) (w 0x76400480450949 0x794053822f0326 0xd4016803b0582 0xb600c84950526)) (q (w 0x117409b84370329 0x29c200843b088a 0x129405480a3013a 0x6424a835d0012) (w 0x9e01f802d004e 0xd9412d81310045 0x28c21d842b0047 0x9c14a802d0152)))) (q (q (q (w 0xac40204027892a 0x29c21d806b0202 0xea424a80a90146 0x4aa013c429004e) (w 0x98c26180d10992 0x9cc086823d00aa 0x2a410280910126 0x29c28881af0062)) (q (w 0x87c00c829309fa 0x66013849502ba 0x28c215809d0045 0x125400c80a90876) (w 0x4c413740198852 0x9e09481568047 0xaa00cc01900b1 0x64008402d83aa))) (q (q (w 0xc600c824e8023 0xada01ac0190575 0x64134403b8032 0x10600c8266807f) (w 0x94a023c0190571 0x6413540498032 0x13e00c81fc8097 0x6aa028c01903fd)) (q (w 0x640c540538032 0xa600c802880ab 0x7d200ec0190039 0x12c402740198032) (w 0x25202cc20b006a 0x4940ab405b89ee 0x140c27684d480d7 0xecc089406d8526))))) (q (q (q (q (w 0x2c40b1407b822e 0x15a03ec1190112 0x133202bc23b00ba 0xdc015405d8656) (w 0xe40f5402b81d6 0x3a2040c15b031a 0x79420d402b8056 0x5cc0fb408585c2)) (q (w 0x54c01981508123 0xd425081a68067 0x714040403584b2 0x24615080908103) (w 0x24e221818f087d 0x110412a851d028d 0x83c02740998042 0x2ae1af80288153))) (q (q (w 0x1c403c80cf0869 0x10fc00b800d0872 0xacc0068439010e 0x10fc22f8034802f) (w 0x134c047842b006e 0x25402f806900ca 0x5540a9811909fe 0x3421c835f002e)) (q (w 0x17c02d4035887a 0x10c00e40378132 0xd7c034c065012a 0x5d415980ab006e) (w 0x16a01bc00d0872 0x3421c802d09a6 0xdc21f80690156 0x10e40ba82b306be)))) (q (q (q (w 0x10f401a8017001a 0x68c0df8012802f 0x96c06b801b0406 0x52c06180c70256) (w 0x3421c817102e6 0x3740e6401380e2 0x374007401b8436 0x3421c80330122)) (q (w 0x3e1af817d0436 0x9e40df81e30581 0xfe41e5803f0096 0xb0c007810f064e) (w 0x8d4009801b0886 0x10fc26984ff0012 0x1c4043808300fe 0x5f410d80a30856))) (q (q (w 0x3e006843906be 0x1b4026825b0125 0x13fc04a805f09a6 0x10ac0a9810f0232) (w 0x3c00684390146 0x52427f809a8027 0x6e00684390232 0xce04a80a509a5)) (q (w 0x134c02b82930451 0xcc25484ff0a26 0x5d40b9801b02ae 0x86c007801302e2) (w 0x5c22080a302fa 0x3421c843d06be 0x3240a28054801f 0x10d4223828706be))))))) (q (q (q (q (q (q (w 0x1c4043843f00f2 0x1102009c00d0872 0x66200bc09d04fe 0x6e1af844104aa) (w 0xeec1e381b90081 0x86c11a805f034e 0x91c143835f02fa 0x10fc00d809d086a)) (q (w 0x111c0068439005a 0x19c27f84d300be 0x27400e84408037 0x22408c80b102c6) (w 0x104404a804309fe 0x3421c835f0036 0x10c03e84fe8037 0x25c0328411012a))) (q (q (w 0x3c00980ab0036 0x3e0068439087a 0x2a2009c2570075 0x4f4007401b860a) (w 0x761b8801c805b 0x162019c36900b9 0xc2403a4035860a 0xd61ba8034806f)) (q (w 0xa201dc08b030d 0x1dc18b40298042 0x6d417780850636 0x9402840438aca) (w 0x6a40184025806e 0x10d4011842a8063 0x18c0e380008047 0x51c00c850f00c2)))) (q (q (q (w 0x2742208255046a 0x234007835f001a 0x13a000c0970856 0x70404a81a50072) (w 0xfc020807100e6 0x14c1a68331046a 0xf4425783c50946 0x109c1068047079e)) (q (w 0x194051809f0882 0x12f4007836306be 0x10d414383450876 0x341238022801b) (w 0x400b800d8876 0x7a2000c029001a 0x9ca006c01b08fe 0xec0c240178526))) (q (q (w 0x6e01083408033 0x5f2011c0210685 0x84009403f8042 0x36010800c8027) (w 0x111c0088001087d 0x4c25081c88003 0x6a009c28104ae 0xf404a401b8652)) (q (w 0xf613c80b48043 0xee09c803b094d 0xda020c4a70271 0xde1df843f07ca) (w 0x12406d80e10056 0x20c007805f004e 0x10fa013c4430272 0xb0c013803b0102))))) (q (q (q (q (w 0x28400781a90886 0x7422080a3048e 0xe09c80030106 0x8dc171801702d1) (w 0xa400781ef036e 0x12f401e40178272 0x10ec28184d5088e 0x1112013c1390052)) (q (w 0x10fc021807b041e 0x5c0a480270002 0xfc04e8339047a 0xb40958441022a) (w 0x2542138039002a 0x6a409c81ef0042 0xc00484d3001e 0x10ec2158131048e))) (q (q (w 0x6c1ab40158052 0x5341dc827907fa 0x10fc0db817701de 0x5403880870002) (w 0x7bc21582470262 0x3c0d481390876 0x110200ac0030052 0x10fc21a80130146)) (q (w 0xb42204013812e 0x129c05180390192 0x5404f84270026 0x134c00781a90272) (w 0x6425340138006 0x4e400781ef010e 0x10fc0648080802b 0x134c0098443002a)))) (q (q (q (w 0x1102001c00f0006 0x254022801d014e 0x14003806700fe 0x4e400781ef0006) (w 0x7040d880ae8007 0x29c213801f00c2 0x11041e1803f070e 0x44c1428283038e)) (q (w 0x4b4077818d019e 0x10ac005800f0352 0x91a002c00300de 0x2b2003c00300de) (w 0x10d4003818d000a 0x3c0048001087e 0x1fc043808300e2 0x92002c13900f2))) (q (q (w 0x1e0078363038a 0x3c08082d10019 0xda004c0290876 0x7bc02081770586) (w 0x36c12d8127001e 0x110c001806f0856 0x252005c13901ca 0x2e002800b09a6)) (q (w 0x11141fe82d10045 0x40bb822b0772 0xc096800f03de 0x2425c84408003) (w 0x2ea004c00f006a 0xee40288031037e 0x111c01983fd095e 0x400484450456)))))) (q (q (w 0x38c06180d301b2 0x1bc215812d06c6 0x3c0d481390006 0x131c00c843e8003) (w 0x3ac16180f5000e 0xe406d81ef0886 0x1409c800b005e 0x2003c00f0352)) (w 0x1bc215800704b6 0x47400580390006 0x1ac00280030272 0x4400280030272)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1876070 : (runProg 5 (evenMask 217) (s1876070,get4 s1876070 0) p1876070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h23 h59 h61 h79 h80 h87 h91 h95 h97 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u43 := (R (R (R Z4023 u23 23) u87 87) u107 107)
  have u51 := (R (R (R Z4028 u23 23) u87 87) u115 115)
  have u57 := (R (R (R Z4031 u23 23) u87 87) u121 121)
  have u60 := (R (R (R Z4032 u23 23) u87 87) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s1876070 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2005 u111 111) u119 119),Z3860,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z657 79),Z2333,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1202,(R u63 Z2808 63),Z1202,Z1202⟩,⟨Z1551,Z3335,Z1551,Z1551⟩⟩,⟨⟨Z159,Z2046,Z3884,Z159⟩,⟨(R u80 (R u79 Z809 79) 80),Z2369,(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,⟨(R u82 Z1325 82),(R u57 Z2921 57),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3616,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z2145 98),(R (R Z4025 u23 23) u87 87),(R u79 Z341 79)⟩,⟨(R u82 Z910 82),(R (R Z2482 u111 111) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1458,(R u60 (R Z3094 u59 59) 60),Z1458,Z1458⟩,⟨Z1854,Z3722,Z1854,Z1854⟩⟩,⟨⟨(R u43 Z516 43),Z2267,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1057,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1057,Z1057⟩,⟨Z1515,(R u63 Z3244 63),Z1515,Z1515⟩,⟨(R u34 Z1910 34),Z3803,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2011,Z3866,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z663,Z2342,Z663,Z663⟩,⟨Z1227,(R u63 Z2820 63),Z1227,Z1227⟩,⟨Z1606,Z3445,Z1606,Z1606⟩⟩,⟨⟨(R u1 Z213 1),Z2055,Z3906,(R u1 Z213 1)⟩,⟨(R u80 (R u79 Z813 79) 80),(R u63 (R u43 Z2388 43) 63),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u123 (R u91 Z1383 91) 123),Z2965,(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩,⟨(R u51 (R u43 Z1763 43) 51),Z3632,(R u51 (R u43 Z1763 43) 51),(R u51 (R u43 Z1763 43) 51)⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z2157 98),Z4050,(R u80 Z388 80)⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u51 Z2606 51),(R (R (R Z966 u81 81) u87 87) u115 115),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨Z1478,(R Z3198 u61 61),Z1478,Z1478⟩,⟨Z1872,Z3737,Z1872,Z1872⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z2299 u61 61),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨(R (R Z1071 u81 81) u87 87),Z2755,(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨Z1527,(R u63 (R u60 Z3265 60) 63),Z1527,Z1527⟩,⟨(R u98 Z1937 98),Z3826,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2026,Z3875,(R u1 Z103 1)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2357,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u57 Z1242 57),Z2881,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1631 u16 16),Z3500,(R Z1631 u16 16),(R Z1631 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z2064,Z3928,(R u65 Z233 65)⟩,⟨(R u80 Z817 80),(R u63 (R u43 Z2399 43) 63),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u60 Z1413 60),(R u57 Z2971 57),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨Z1799,Z3680,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z447 65),(R (R u43 Z2193 43) u59 59),Z4067,(R u65 Z447 65)⟩,⟨(R u82 Z997 82),(R u60 (R u51 Z2652 51) 60),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3223,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z1887,Z3759,Z1887,Z1887⟩⟩,⟨⟨Z618,(R (R Z2323 u111 111) u125 125),Z618,Z618⟩,⟨(R u18 Z1089 18),Z2787,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1533,(R u63 (R u60 Z3270 60) 63),Z1533,Z1533⟩,⟨Z1959,Z3831,Z1959,Z1959⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2040,Z3880,(R u65 Z130 65)⟩,⟨(R u80 (R u79 Z805 79) 80),Z2363,(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,⟨(R u91 Z1273 91),(R (R Z2907 u119 119) u128 128),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3606,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z300,Z2097,(R (R Z4018 u23 23) u87 87),Z300⟩,⟨(R u80 Z829 80),(R Z2459 u16 16),(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u91 Z1425 91),(R (R (R Z3015 u114 114) u121 121) u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u98 Z1836 98),Z3716,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z460,(R u43 Z2230 43),Z4110,Z460⟩,⟨(R u82 Z1011 82),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1500,(R (R Z3227 u125 125) u128 128),Z1500,Z1500⟩,⟨Z1898,Z3763,Z1898,Z1898⟩⟩,⟨⟨(R u79 Z647 79),Z2329,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u82 Z1113 82),Z2799,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1541,Z3321,Z1541,Z1541⟩,⟨Z1979,Z3840,Z1979,Z1979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2008 u111 111) u119 119),Z3861,(R u65 Z24 65)⟩,⟨(R u79 Z658 79),Z2336,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1223,(R u63 (R u51 Z2811 51) 63),Z1223,Z1223⟩,⟨Z1552,Z3339,Z1552,Z1552⟩⟩,⟨⟨Z186,Z2047,Z3885,Z186⟩,⟨(R u80 (R u79 Z810 79) 80),Z2377,(R u80 (R u79 Z810 79) 80),(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1332 82),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1746,Z3617,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z2148 98),(R (R Z4029 u23 23) u87 87),(R u79 Z344 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u57 (R u51 Z2499 51) 57),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1464,(R u60 (R Z3096 u59 59) 60),Z1464,Z1464⟩,⟨Z1855,Z3724,Z1855,Z1855⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z2273 u107 107) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1058,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1058,Z1058⟩,⟨Z1516,(R u63 Z3245 63),Z1516,Z1516⟩,⟨(R u34 Z1916 34),Z3805,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨Z88,Z2019,Z3868,Z88⟩,⟨Z664,Z2343,Z664,Z664⟩,⟨Z1228,(R u63 (R u51 Z2823 51) 63),Z1228,Z1228⟩,⟨Z1617,Z3488,Z1617,Z1617⟩⟩,⟨⟨(R u65 Z227 65),Z2056,(R (R Z3922 u23 23) u87 87),(R u65 Z227 65)⟩,⟨(R u80 Z814 80),(R u63 Z2390 63),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R (R u91 Z1388 91) u95 95),(R u60 (R u57 Z2966 57) 60),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u51 Z1765 51),Z3633,(R u51 Z1765 51),(R u51 Z1765 51)⟩⟩,⟨⟨Z402,(R u98 Z2160 98),Z4060,Z402⟩,⟨Z970,(R (R u51 Z2615 51) u59 59),Z970,Z970⟩,⟨Z1479,(R Z3199 u61 61),Z1479,Z1479⟩,⟨Z1880,Z3739,Z1880,Z1880⟩⟩,⟨⟨(R Z588 u16 16),(R Z2302 u61 61),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1072 u81 81) u87 87),Z2756,(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨Z1528,(R u63 Z3267 63),Z1528,Z1528⟩,⟨(R u98 Z1943 98),Z3828,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2029,Z3876,(R u1 Z104 1)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2358,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u57 Z1254 57),Z2883,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z1632 u16 16),Z3517,(R Z1632 u16 16),(R Z1632 u16 16)⟩⟩,⟨⟨(R u65 Z237 65),(R u57 (R u43 Z2067 43) 57),Z3931,(R u65 Z237 65)⟩,⟨(R u80 Z821 80),Z2435,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u60 Z1414 60),Z3010,(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨(R u98 Z1826 98),Z3683,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u43 Z2195 43) u59 59),Z4070,(R u65 Z450 65)⟩,⟨(R u82 Z1007 82),(R u60 (R u51 Z2655 51) 60),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1892,Z3760,Z1892,Z1892⟩⟩,⟨⟨Z625,(R (R Z2325 u111 111) u125 125),Z625,Z625⟩,⟨(R u82 Z1103 82),Z2788,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1535,(R u63 (R u60 Z3271 60) 63),Z1535,Z1535⟩,⟨Z1961,Z3833,Z1961,Z1961⟩⟩⟩,⟨⟨⟨Z139,Z2042,Z3881,Z139⟩,⟨(R u80 (R u79 Z806 79) 80),Z2365,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u18 Z1299 18),(R (R Z2909 u119 119) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1735 98),Z3613,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z307,(R (R (R Z2111 u97 97) u107 107) u121 121),(R (R Z4019 u23 23) u87 87),Z307⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2460 u16 16),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u91 Z1426 91),(R u60 Z3091 60),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z1837 98),Z3718,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z472,(R u60 (R u43 Z2233 43) 60),Z4158,Z472⟩,⟨Z1023,(R Z2721 u61 61),Z1023,Z1023⟩,⟨Z1503,(R Z3229 u128 128),Z1503,Z1503⟩,⟨(R Z1900 u97 97),Z3784,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u79 Z648 79),Z2330,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u82 Z1115 82),(R Z2802 u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1542,Z3327,Z1542,Z1542⟩,⟨Z1982,Z3854,Z1982,Z1982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2009 u111 111) u119 119),Z3863,(R u65 Z25 65)⟩,⟨(R u79 Z659 79),Z2338,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1224,(R u63 Z2814 63),Z1224,Z1224⟩,⟨(R u63 Z1557 63),Z3341,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u1 Z206 1),Z2051,Z3886,(R u1 Z206 1)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2380,(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,⟨(R u123 (R u91 Z1371 91) 123),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩,⟨(R u51 Z1752 51),Z3619,(R u51 Z1752 51),(R u51 Z1752 51)⟩⟩,⟨⟨(R Z349 u87 87),(R u98 Z2151 98),(R (R Z4030 u23 23) u87 87),(R Z349 u87 87)⟩,⟨(R (R (R Z938 u17 17) u23 23) u27 27),(R u51 Z2595 51),(R (R (R Z938 u17 17) u23 23) u27 27),(R (R (R Z938 u17 17) u23 23) u27 27)⟩,⟨(R Z1470 u61 61),Z3177,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z1866,Z3733,Z1866,Z1866⟩⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z2276,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,⟨Z1069,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1069,Z1069⟩,⟨Z1519,(R u63 Z3246 63),Z1519,Z1519⟩,⟨(R u98 Z1932 98),Z3806,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2020,Z3873,(R u1 Z99 1)⟩,⟨Z671,Z2345,Z671,Z671⟩,⟨(R Z1229 u87 87),Z2871,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R Z1629 u16 16),Z3495,(R Z1629 u16 16),(R Z1629 u16 16)⟩⟩,⟨⟨(R u65 Z231 65),Z2059,Z3924,(R u65 Z231 65)⟩,⟨(R u80 Z815 80),(R u63 (R u43 Z2394 43) 63),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1394,(R u60 (R u57 Z2968 57) 60),Z1394,Z1394⟩,⟨Z1779,Z3639,Z1779,Z1779⟩⟩,⟨⟨(R u1 Z420 1),(R u43 Z2172 43),Z4061,(R u1 Z420 1)⟩,⟨(R u18 Z971 18),(R (R u51 Z2616 51) u59 59),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1481,(R Z3200 u61 61),Z1481,Z1481⟩,⟨Z1881,Z3756,Z1881,Z1881⟩⟩,⟨⟨(R Z590 u16 16),Z2311,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1076,Z2781,Z1076,Z1076⟩,⟨Z1529,(R u63 Z3268 63),Z1529,Z1529⟩,⟨(R u98 Z1948 98),Z3829,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2031,Z3878,(R u65 Z126 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2359,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u91 Z1262 91),Z2884,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u80 Z1646 80),Z3589,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨(R u65 Z238 65),(R u57 (R u43 Z2076 43) 57),(R (R Z3943 u23 23) u87 87),(R u65 Z238 65)⟩,⟨(R u80 Z822 80),Z2456,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1421 91),(R (R (R Z3012 u114 114) u121 121) u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u98 Z1827 98),Z3684,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2223,Z4074,(R u65 Z452 65)⟩,⟨(R u82 Z1009 82),(R u60 Z2665 60),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z1893,Z3761,Z1893,Z1893⟩⟩,⟨⟨Z628,(R (R Z2326 u111 111) u125 125),Z628,Z628⟩,⟨(R u82 Z1107 82),Z2793,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1536,(R u63 Z3272 63),Z1536,Z1536⟩,⟨Z1964,Z3835,Z1964,Z1964⟩⟩⟩,⟨⟨⟨Z141,Z2043,Z3882,Z141⟩,⟨(R u80 (R u79 Z807 79) 80),Z2367,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1316 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1736 98),Z3614,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z2114 u97 97) u107 107) u121 121),(R (R Z4022 u23 23) u87 87),(R u79 Z331 79)⟩,⟨(R u82 Z906 82),(R u80 Z2476 80),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u91 Z1428 91),(R u60 (R Z3092 u59 59) 60),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z1839 98),Z3719,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z511 u66 66),(R u60 Z2242 60),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1043,(R Z2722 u61 61),Z1043,Z1043⟩,⟨Z1504,(R u63 Z3235 63),Z1504,Z1504⟩,⟨(R Z1901 u97 97),Z3787,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨Z654,Z2331,Z654,Z654⟩,⟨(R u82 Z1120 82),(R Z2804 u114 114),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1546,Z3328,Z1546,Z1546⟩,⟨Z1983,Z3858,Z1983,Z1983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2010 u111 111) u119 119),Z3864,(R u65 Z28 65)⟩,⟨(R u79 Z660 79),Z2339,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1226,(R u63 (R u51 Z2817 51) 63),Z1226,Z1226⟩,⟨(R (R (R Z1574 u15 15) u23 23) u27 27),Z3439,(R (R (R Z1574 u15 15) u23 23) u27 27),(R (R (R Z1574 u15 15) u23 23) u27 27)⟩⟩,⟨⟨(R u1 Z207 1),Z2054,(R (R Z3900 u23 23) u87 87),(R u1 Z207 1)⟩,⟨(R u80 (R u79 Z812 79) 80),(R u63 Z2385 63),(R u80 (R u79 Z812 79) 80),(R u80 (R u79 Z812 79) 80)⟩,⟨(R u123 (R u91 Z1377 91) 123),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,⟨(R u51 (R u43 Z1754 43) 51),Z3620,(R u51 (R u43 Z1754 43) 51),(R u51 (R u43 Z1754 43) 51)⟩⟩,⟨⟨(R u80 Z387 80),(R u98 Z2154 98),(R (R Z4033 u23 23) u87 87),(R u80 Z387 80)⟩,⟨(R u91 Z951 91),(R u51 Z2597 51),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨(R Z1471 u61 61),Z3194,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z1867,Z3735,Z1867,Z1867⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z2297 u61 61),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R Z1070 u81 81) u87 87),Z2753,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z1520,(R u63 (R (R Z3247 u59 59) u61 61) 63),Z1520,Z1520⟩,⟨(R u98 Z1936 98),Z3808,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2021,Z3874,(R u1 Z101 1)⟩,⟨(R u80 Z701 80),Z2356,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1235,Z2880,Z1235,Z1235⟩,⟨(R Z1630 u16 16),Z3496,(R Z1630 u16 16),(R Z1630 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z2060,Z3925,(R u65 Z232 65)⟩,⟨(R u80 Z816 80),(R u63 Z2396 63),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u60 Z1410 60),(R u60 (R u57 Z2969 57) 60),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R (R (R Z1796 u97 97) u107 107) u115 115),Z3641,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R (R Z1796 u97 97) u107 107) u115 115)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u43 Z2191 43) u59 59),Z4064,(R u1 Z421 1)⟩,⟨(R u18 Z985 18),Z2647,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1494 u95 95),(R Z3201 u61 61),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z1886,Z3758,Z1886,Z1886⟩⟩,⟨⟨(R u80 Z597 80),Z2320,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u18 Z1077 18),Z2782,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1530,(R u63 (R u60 Z3269 60) 63),Z1530,Z1530⟩,⟨Z1958,Z3830,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2039,Z3879,(R u65 Z127 65)⟩,⟨(R u80 (R u79 Z804 79) 80),Z2361,(R u80 (R u79 Z804 79) 80),(R u80 (R u79 Z804 79) 80)⟩,⟨(R u91 Z1264 91),(R (R Z2906 u119 119) u128 128),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3596,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),(R u57 Z2083 57),Z3960,(R u65 Z239 65)⟩,⟨(R u80 Z823 80),(R Z2458 u16 16),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u91 Z1423 91),(R (R (R Z3013 u114 114) u121 121) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z1828 98),Z3686,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z455,(R u60 (R u43 Z2229 43) 60),Z4078,Z455⟩,⟨(R u82 Z1010 82),Z2692,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z1894,Z3762,Z1894,Z1894⟩⟩,⟨⟨(R Z639 u15 15),(R (R Z2328 u111 111) u125 125),(R Z639 u15 15),(R Z639 u15 15)⟩,⟨(R u82 Z1109 82),Z2794,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1539,Z3317,Z1539,Z1539⟩,⟨Z1970,Z3837,Z1970,Z1970⟩⟩⟩,⟨⟨⟨Z146,Z2045,Z3883,Z146⟩,⟨(R u80 (R u79 Z808 79) 80),Z2368,(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1319 82),(R Z2911 u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1739 98),Z3615,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z335 79),(R u34 Z2122 34),(R (R Z4024 u23 23) u87 87),(R u79 Z335 79)⟩,⟨(R u82 Z907 82),(R u80 Z2479 80),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1447,(R u60 (R Z3093 u59 59) 60),Z1447,Z1447⟩,⟨Z1852,Z3721,Z1852,Z1852⟩⟩,⟨⟨Z512,Z2262,Z512,Z512⟩,⟨(R (R Z1044 u17 17) u23 23),(R Z2726 u61 61),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨Z1510,(R u63 Z3236 63),Z1510,Z1510⟩,⟨(R Z1903 u97 97),Z3801,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R u79 Z656 79),Z2332,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1182,(R Z2805 u114 114),Z1182,Z1182⟩,⟨Z1547,Z3333,Z1547,Z1547⟩,⟨Z1984,Z3859,Z1984,Z1984⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1876070 ok1876070)
