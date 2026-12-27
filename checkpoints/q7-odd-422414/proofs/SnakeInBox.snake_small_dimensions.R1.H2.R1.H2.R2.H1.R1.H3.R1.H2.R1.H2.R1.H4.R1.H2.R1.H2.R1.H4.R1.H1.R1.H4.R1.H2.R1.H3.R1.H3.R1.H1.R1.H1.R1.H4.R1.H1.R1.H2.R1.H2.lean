import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051376877596) (lf 90119) (lf 90119)) (lf 1368103) (lf 1504253957890424846) (lf 66528306077785)) (node (node (lf 113809185431691) (lf 123157516910646) (lf 113809185431691) (lf 113809185431691)) (lf 7583703085) (lf 66526426767385) (lf 3178789)) (node (node (lf 12282224791) (lf 16242221170) (lf 12282224791) (lf 12282224791)) (lf 136901614297257) (lf 1941733) (lf 3342681)) (node (lf 18144022454287) (lf 1745097) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 15101173905) (lf 14020102025498287898684)) (node (node (lf 10035244966473436872712) (lf 128655343566906) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 1466419) (lf 14698496154) (lf 3277107)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 12685107379) (lf 127558852591782) (lf 3539297)) (node (lf 53328528793629) (lf 13893165191) (lf 9298240007367613317292) (lf 100065222246416))) (node (node (node (lf 1812062219) (lf 1876003) (lf 1812062219) (lf 1812062219)) (lf 129205167038635) (lf 14698586323) (lf 8657969249)) (node (node (lf 12013723795) (lf 13825253454) (lf 12013723795) (lf 12013723795)) (lf 133602945163411) (lf 68725718491165) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 8389107757) (lf 136904835915977) (lf 3178861)) (node (lf 123705863954589) (lf 50033081278475) (lf 134706483716307) (lf 10200834072))) (node (node (node (lf 9887797121271134789642) (lf 1425475) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992683) (lf 16443416787) (lf 3383707)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 1843360) (lf 3342663)) (node (lf 8043618172539944263818) (lf 1499295) (lf 130307900334283) (lf 3506547)) (node (lf 1400995) (lf 981897982156300426) (lf 112434676543674628493180980) (lf 138548666662936)))) (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (lf 10847144904496058220550) (lf 113813078204559) (lf 1693423836756508760)) (node (node (lf 96217938927759) (lf 128655075131446) (lf 96217938927759) (lf 96217938927759)) (lf 7583703057) (lf 51133398278219) (lf 3309861)) (node (node (lf 48929945346057) (lf 16913309820) (lf 48929945346057) (lf 48929945346057)) (lf 833265998702641304) (lf 57731273482279) (lf 3490139)) (node (lf 10551960966121102950414) (lf 125358554317000) (lf 110016824881924623227781164) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1425443) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 16174882961) (lf 16980476092)) (node (node (lf 6493974569610265067656) (lf 138550948364346) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878454323) (lf 53332555817037) (lf 3408183)) (node (lf 50029859676187) (lf 12550824107) (lf 62129454243913) (lf 3359079)) (node (lf 2214846481) (lf 1646665) (lf 1657395039200673840) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 15704342563) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 133604958691475) (lf 3187075)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 6510338127) (lf 3506497)) (node (lf 102814874558611) (lf 139100906021037) (lf 136904835670185) (lf 3285391)) (node (lf 88521223381137) (lf 99740291179273090748661770) (lf 134156727763122) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 1425509) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 14161600663) (lf 3457297)) (node (node (lf 10256524826167014998022) (lf 128657893703776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 170427993604118) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 86322065875085) (lf 175930450870320) (lf 129758144512202) (lf 3342709)) (node (lf 434221) (lf 6241755211) (lf 136905641320629) (lf 11678220316)))) (node (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 13893214353) (lf 16712106168)) (node (node (lf 113811198697611) (lf 138550679928886) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 12765570287955625001034) (lf 3309863)) (node (node (lf 101715094462613) (lf 136354877866086) (lf 101715094462613) (lf 101715094462613)) (lf 33539064487979) (lf 1612345298024710182) (lf 3342685)) (node (lf 10805829783) (lf 56630151012359) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 12482723875) (lf 40133852274697) (lf 40133852274697)) (lf 15637749897) (lf 1080977173958426768) (lf 25636634718)) (node (node (lf 5570224147) (lf 1876035) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 51133398229021) (lf 3522871)) (node (lf 32437673615379) (lf 1548349) (lf 66528037642313) (lf 3309929)) (node (lf 2214830097) (lf 1646791) (lf 64329148555347) (lf 126453501706256))) (node (node (node (lf 13624254603) (lf 16241279011) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 133605361344659) (lf 3285391)) (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 6375989279) (lf 3195205)) (node (lf 120409073885339) (lf 851282596235411612) (lf 1925227) (lf 3457393)) (node (lf 725166411895472272) (lf 129207314784459) (lf 66528306159701) (lf 123155503644696))) (node (node (node (lf 43431850270731) (lf 16107552880) (lf 43431850270731) (lf 43431850270731)) (lf 11879702699) (lf 1622166) (lf 3244315)) (node (node (lf 87421443301511) (lf 138553498501216) (lf 87421443301511) (lf 87421443301511)) (lf 101717107957911) (lf 1089999767986790562) (lf 3490127)) (node (lf 6936696433977169445004) (lf 581699) (lf 1062978719843958954) (lf 3424633)) (node (lf 1482915) (lf 15906480331) (lf 139104933028053) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 8486322024707295297670) (lf 16175079631) (lf 68727329366109)) (node (node (lf 6420178585566483398790) (lf 123157785346106) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030800529) (lf 120410684874907) (lf 3309867)) (node (node (lf 828750302635278484) (lf 136355146301546) (lf 828750302635278484) (lf 828750302635278484)) (lf 1414163272303001642) (lf 127558852821190) (lf 3440993)) (node (lf 720663361889681550) (lf 127007486189767) (lf 139104396091565) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 14630469667) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 63227623530515) (lf 1056893)) (node (node (lf 10403094675) (lf 16241279043) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 68725987057741) (lf 3506491)) (node (lf 50031738740763) (lf 8389107771) (lf 108807751488355205353373736) (lf 3441003)) (node (lf 6509830169) (lf 50033081294923) (lf 1666395641519816786) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 6241820755) (lf 3449251)) (node (node (lf 1237015) (lf 128657491050586) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 106390194929471084095537184) (lf 3342661)) (node (lf 120409073868947) (lf 1532087) (lf 1630362445917470794) (lf 3359091)) (node (lf 352291) (lf 120410416439435) (lf 68727597867093) (lf 128653061865496))) (node (node (node (lf 43432789794823) (lf 102266795671606) (lf 43432789794823) (lf 43432789794823)) (lf 11745452175) (lf 66526426865689) (lf 3440927)) (node (node (lf 12282175639) (lf 15705350250) (lf 12282175639) (lf 12282175639)) (lf 12282388631) (lf 893029) (lf 3293523)) (node (lf 846763051944411276) (lf 630857) (lf 62129722712141) (lf 3187075)) (node (lf 1482925) (lf 1695823) (lf 9150688575524852891828) (lf 15369207836))))) (node (node (node (node (node (lf 155655) (lf 136349911810076) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 12322848423038629232654) (lf 13872528070710125199448)) (node (node (lf 87420906365063) (lf 12214640694) (lf 87420906365063) (lf 87420906365063)) (lf 62125695672337) (lf 12691792317210304249880) (lf 3195173)) (node (node (lf 12282159239) (lf 16643981413) (lf 12282159239) (lf 12282159239)) (lf 136901614297241) (lf 2007269) (lf 3359067)) (node (lf 17044242358287) (lf 1876169) (lf 68727060930605) (lf 3506557))) (node (node (node (lf 4765048839) (lf 133051511095326) (lf 4765048839) (lf 4765048839)) (lf 7046766601) (lf 16174915729) (lf 16980541676)) (node (node (lf 10035244966473436856328) (lf 131953878499386) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 32439284441139) (lf 120410617757850) (lf 3309875)) (node (node (lf 17044376608787) (lf 136355683172466) (lf 17044376608787) (lf 17044376608787)) (lf 12685107355) (lf 127008761233574) (lf 3162467)) (node (lf 18144022437905) (lf 127007486173319) (lf 1974385) (lf 102264245534736))) (node (node (node (lf 2885804043) (lf 1876131) (lf 2885804043) (lf 2885804043)) (lf 129204227498123) (lf 16309199059) (lf 1056881)) (node (node (lf 14161207443) (lf 15369617486) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 105180088500219139439820828) (lf 3408193)) (node (lf 87421711769747) (lf 8389107741) (lf 136904835915945) (lf 3244397)) (node (lf 88521357598865) (lf 58829174300683) (lf 134706483716275) (lf 10939990040))) (node (node (node (lf 86321394720907) (lf 13825851470) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 14295916693) (lf 3178765)) (node (node (lf 30238247673863) (lf 15033213024) (lf 30238247673863) (lf 30238247673863)) (lf 30239992635415) (lf 1859683) (lf 3162443)) (node (lf 8043618172539877081226) (lf 1433759) (lf 130307900334251) (lf 3539315)) (node (lf 1466531) (lf 1053955576194228362) (lf 112434676557187076642734132) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 11678236702) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 113813011087502) (lf 136905641238713)) (node (node (lf 113810124972175) (lf 131953610063926) (lf 113810124972175) (lf 113810124972175)) (lf 11216124826914660876304) (lf 51133398278171) (lf 3326245)) (node (node (lf 10330573015638421454856) (lf 128658296356966) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1116994424628740264) (lf 1612345848116297798) (lf 3539291)) (node (lf 10551960965571011592206) (lf 1630279) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 11208417415) (lf 1425571) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 16175079569) (lf 139104597409980)) (node (node (lf 1204243) (lf 13825065027) (lf 1204243) (lf 1204243)) (lf 63225475784723) (lf 68725987057755) (lf 3424567)) (node (lf 32437539397651) (lf 12550758555) (lf 62129454243881) (lf 3424615)) (node (lf 53328528793617) (lf 5973286983) (lf 16175177961) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 15704809578) (lf 5033517067) (lf 5033517067)) (lf 6862972516324592599178) (lf 16309248211) (lf 3195139)) (node (node (lf 46732801122323) (lf 133054732320846) (lf 46732801122323) (lf 46732801122323)) (lf 7852171315) (lf 6510338079) (lf 3522881)) (node (lf 120407060603027) (lf 139100906021021) (lf 8855486620552901755048) (lf 3375473)) (node (lf 123705863938201) (lf 99740291233316286277107722) (lf 133605831098546) (lf 10201096216))) (node (node (node (lf 918828891648401546) (lf 1876142) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 1720518) (lf 3162391)) (node (node (lf 10256632912558071889926) (lf 131956428636256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1396146124410372118) (lf 133606435250403) (lf 3408207)) (node (lf 103914386186389) (lf 175930450870304) (lf 129758144512170) (lf 3252619)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 139104664576213) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 113260301500446) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 15101190345) (lf 16712007864)) (node (node (lf 113810124955783) (lf 12482797626) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 12765570287955625000986) (lf 3162411)) (node (node (lf 101715631349911) (lf 138553901154406) (lf 101715631349911) (lf 101715631349911)) (lf 33539064487963) (lf 128108608643271) (lf 3318163)) (node (lf 10805829775) (lf 12027628456416746422278) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 12483584058) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 1080987069563076752) (lf 8658067577)) (node (node (lf 3422773267) (lf 15435874371) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 68725718605853) (lf 3359035)) (node (lf 50029859659795) (lf 4094124085) (lf 66528037642281) (lf 3342697)) (node (lf 6509830173) (lf 15638012103) (lf 64329148555315) (lf 128652524994576))) (node (node (node (lf 10403045515) (lf 16241680498) (lf 10403045515) (lf 10403045515)) (lf 3020251149) (lf 1089990970819895442) (lf 3293443)) (node (node (lf 117108525703317) (lf 14630559834) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 1843297) (lf 3227973)) (node (lf 120407194820755) (lf 1135011022429913260) (lf 59930565173323) (lf 3482023)) (node (lf 1008894837821472912) (lf 120410282221707) (lf 66528306159669) (lf 10201374744))) (node (node (node (lf 17043571204103) (lf 16241770610) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 14094483606) (lf 3293467)) (node (node (lf 100615985504407) (lf 15435874405) (lf 100615985504407) (lf 100615985504407)) (lf 12416639143) (lf 1876069) (lf 3539279)) (node (lf 720662262378037388) (lf 614467) (lf 129207784521898) (lf 3449251)) (node (lf 1417385) (lf 1941709) (lf 139104933028021) (lf 119857237147676)))) (node (node (node (node (lf 2617368583) (lf 15369224222) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 15101190289) (lf 14020102025498824900700)) (node (node (lf 7600770206283894702214) (lf 12483076154) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 797232803100295312) (lf 14698561738) (lf 3326251)) (node (node (lf 828746454143238280) (lf 138554169589866) (lf 828746454143238280) (lf 828746454143238280)) (lf 1414163272303001626) (lf 127558852821158) (lf 3473761)) (node (lf 1318945) (lf 15503794375) (lf 139104127393965) (lf 9663963152))) (node (node (node (lf 110511187435657) (lf 14631067738) (lf 110511187435657) (lf 110511187435657)) (lf 10994520700901422022666) (lf 63228026183699) (lf 8658034801)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 53332555702301) (lf 3522875)) (node (lf 50031738707987) (lf 68723570860061) (lf 136905372803303) (lf 3457387)) (node (lf 6509830161) (lf 58829174317131) (lf 1666395641519816754) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (lf 7315365933) (lf 7852433491) (lf 3482023)) (node (node (lf 17044108140563) (lf 131956025983066) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 12987084341976450695200) (lf 3162439)) (node (lf 120409073868939) (lf 1532079) (lf 1630362445917470762) (lf 3391859)) (node (lf 417827) (lf 129206509461643) (lf 68727597867061) (lf 131951596797976))) (node (node (node (lf 9961593089371192508422) (lf 12214362166) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 792729753094504590) (lf 66526963769417) (lf 3473695)) (node (node (lf 10671546515) (lf 16107044965) (lf 10671546515) (lf 10671546515)) (lf 100617327796375) (lf 958565) (lf 3342675)) (node (lf 846764701413179532) (lf 696393) (lf 62129722712109) (lf 3219847)) (node (lf 1876141) (lf 1504253957890457670) (lf 9298262528114529304756) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 138548935098396) (lf 286739) (lf 286739)) (lf 56628540137479) (lf 13893198023) (lf 1693423836756607080)) (node (node (lf 96216999387271) (lf 15369420854) (lf 96216999387271) (lf 96216999387271)) (lf 3288670225) (lf 12691900403601361141784) (lf 3227941)) (node (node (lf 6715326495144419672198) (lf 16644874360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614280857) (lf 1892455) (lf 3391835)) (node (lf 10551960966121102983190) (lf 1745101) (lf 110016382146554406048989228) (lf 3539325))) (node (node (node (lf 10134560903) (lf 136350046027806) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 16175079625) (lf 139104597409980)) (node (node (lf 9731956877) (lf 133053390143546) (lf 9731956877) (lf 9731956877)) (lf 63225610018867) (lf 120410617757850) (lf 3391797)) (node (node (lf 17044376608779) (lf 138554706460786) (lf 17044376608779) (lf 17044376608779)) (lf 103916399648939) (lf 1908841) (lf 3309923)) (node (lf 2214846489) (lf 15503777927) (lf 1657395039200706664) (lf 9664225296))) (node (node (node (lf 5033287691) (lf 15435874339) (lf 5033287691) (lf 5033287691)) (lf 129205167055019) (lf 14295916691) (lf 1056865)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 105181121517887267174711324) (lf 3440961)) (node (lf 87421711769739) (lf 95509714816837451367415836) (lf 136905372803273) (lf 3309933)) (node (lf 123705863954585) (lf 58829979607051) (lf 134156727894226) (lf 11678187544))) (node (node (node (lf 95118293049483) (lf 14631157850) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 16443416725) (lf 3211535)) (node (node (lf 30238650327059) (lf 15369764960) (lf 30238650327059) (lf 30238650327059)) (lf 170427993702438) (lf 63229100089443) (lf 3195211)) (node (lf 1286173) (lf 102266796621982) (lf 130307900137643) (lf 3277173)) (node (lf 1859747) (lf 1053962173263995018) (lf 139104933028083) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 15101190349) (lf 16712106216)) (node (node (lf 113811198713999) (lf 133053121708086) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 51133398212635) (lf 3162407)) (node (node (lf 88520954929301) (lf 131956831289446) (lf 88520954929301) (lf 88520954929301)) (lf 1116994424628740248) (lf 1612345848116297766) (lf 3178845)) (node (lf 88521357615255) (lf 56630151028807) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 1080987069697327304) (lf 139104597409980)) (node (node (lf 1812127763) (lf 14630469699) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 53332555816989) (lf 3473719)) (node (lf 32437539397643) (lf 102816351084699) (lf 66527500755017) (lf 3457383)) (node (lf 6509830175) (lf 7047028807) (lf 132506990739632) (lf 9664503824))) (node (node (node (lf 9597722763) (lf 16107044899) (lf 9597722763) (lf 9597722763)) (lf 8633913990596238000266) (lf 14698569875) (lf 3227907)) (node (node (lf 29139004497941) (lf 136353267253326) (lf 29139004497941) (lf 29139004497941)) (lf 7852236853) (lf 6376087631) (lf 3547567)) (node (lf 102814874558603) (lf 139100905971869) (lf 9150634525732254580904) (lf 3408241)) (node (lf 123705863938193) (lf 120410416455883) (lf 2007157) (lf 113259898847256))) (node (node (node (lf 1171471) (lf 15436464230) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 1720470) (lf 3211543)) (node (node (lf 87421443301523) (lf 133055940280416) (lf 87421443301523) (lf 87421443301523)) (lf 12416639155) (lf 1053968771944571042) (lf 3440975)) (node (lf 103914386186381) (lf 1441222253529661472) (lf 1062978719843958954) (lf 3375481)) (node (lf 1384611) (lf 7315628109) (lf 139104664576181) (lf 102265050841116)))) (node (node (node (node (lf 89070240874630) (lf 119857371365406) (lf 89070240874630) (lf 89070240874630)) (lf 6715398561535624495238) (lf 16174932169) (lf 136905574121656)) (node (node (lf 113811198697607) (lf 113262180548666) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849681) (lf 12765570287955624935450) (lf 3195179)) (node (node (lf 6789122479188201341064) (lf 131957099724906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064422427) (lf 128108608643239) (lf 3375457)) (node (lf 10671579287) (lf 12027736542807803314182) (lf 130307900154029) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 13825064995) (lf 92918464454791) (lf 92918464454791)) (lf 1400875) (lf 1728595) (lf 8658067569)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 68725987057749) (lf 3391803)) (node (lf 32437673615371) (lf 4094124077) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 2214797329) (lf 1908937) (lf 64329148424243) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 1744981) (lf 3326211)) (node (node (lf 954862087250813074) (lf 15369715802) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154611) (lf 53332555800609) (lf 3260741)) (node (lf 120407194820747) (lf 1135011022429913244) (lf 59930565173291) (lf 3506545)) (node (lf 1335331) (lf 129206375243915) (lf 68727329415253) (lf 15369175064))) (node (node (node (lf 43432789811215) (lf 16644423800) (lf 43432789811215) (lf 43432789811215)) (lf 11879702671) (lf 66526963769429) (lf 3359007)) (node (node (lf 10671562903) (lf 15436914790) (lf 10671562903) (lf 10671562903)) (lf 12416639127) (lf 827491) (lf 3162451)) (node (lf 846764701413228692) (lf 680003) (lf 1941613) (lf 3473785)) (node (lf 1482921) (lf 1679501) (lf 136905641074869) (lf 123155772080156)))) (node (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 16174932113) (lf 14020102025498824900668)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 1080961229026328744) (lf 120410617757850) (lf 3211569)) (node (node (lf 828750302635278472) (lf 133057014022256) (lf 828750302635278472) (lf 828750302635278472)) (lf 1414163272302936090) (lf 1044962122311188646) (lf 3490145)) (node (lf 18144022470681) (lf 13490512007) (lf 8855504637150434525356) (lf 10939924496))) (node (node (node (lf 900812294115631238) (lf 15033172003) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994736873683535806474) (lf 12470404363979179180050) (lf 8658034785)) (node (node (lf 14161191059) (lf 119860592590926) (lf 14161191059) (lf 14161191059)) (lf 133602810945683) (lf 68725987057693) (lf 3277117)) (node (lf 50031738707979) (lf 4094074909) (lf 132506789404873) (lf 3506539)) (node (lf 88521357631641) (lf 58829979623499) (lf 1666395641519685682) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 12215238710) (lf 13624500363) (lf 13624500363)) (lf 7315234829) (lf 6241853525) (lf 3514795)) (node (node (lf 30238247673875) (lf 133055537627226) (lf 30238247673875) (lf 30238247673875)) (lf 16443220149) (lf 12987084341976450662432) (lf 3211591)) (node (lf 6862900449933387776138) (lf 1532063) (lf 1630362445917274154) (lf 3424627)) (node (lf 811043) (lf 129207314768011) (lf 66528305913909) (lf 133051108442136))) (node (node (node (lf 87420906365067) (lf 113261912113206) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 53332287234073) (lf 3490079)) (node (node (lf 12282159251) (lf 16108003440) (lf 12282159251) (lf 12282159251)) (lf 12282290327) (lf 1876195) (lf 3178841)) (node (lf 1302559) (lf 11953940565911115726914) (lf 68726792478797) (lf 3375485)) (node (lf 1876149) (lf 12322848423038629232654) (lf 9298276040562678857908) (lf 128653330300956))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603487262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10846928731713944436742) (lf 13893197967) (lf 1693423836756607064)) (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 7583703081) (lf 1794139) (lf 3260709)) (node (node (lf 1253401) (lf 16912449637) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 57731273482311) (lf 3440987)) (node (lf 10551960966121102983182) (lf 1876181) (lf 110016824868412175078228012) (lf 3359103))) (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 15101141137) (lf 16980541628)) (node (node (lf 10805715085) (lf 136351925076026) (lf 10805715085) (lf 10805715085)) (lf 32439150206995) (lf 53332555817045) (lf 3359031)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (lf 103916399583387) (lf 66528037642343) (lf 3342691)) (node (lf 53328528793625) (lf 1035941177416278150) (lf 1657395039200706608) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 15436374118) (lf 2885902347) (lf 2885902347)) (lf 129204361715851) (lf 133605361361107) (lf 3162371)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 6510338139) (lf 3473729)) (node (lf 120407194837147) (lf 139100906021045) (lf 136905372803241) (lf 3342701)) (node (lf 123705863954577) (lf 99739700883462732043010058) (lf 134156727894194) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 15033811040) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 134154714497172) (lf 3244303)) (node (node (lf 30238650327047) (lf 126458870415456) (lf 30238650327047) (lf 30238650327047)) (lf 170427993702422) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 103914654638235) (lf 4094042145) (lf 129207851638955) (lf 3309941)) (node (lf 368681) (lf 1679437) (lf 136905641320661) (lf 10940022812)))) (node (node (node (node (lf 1204363) (lf 102265185058846) (lf 1204363) (lf 1204363)) (lf 127004935774343) (lf 16174932173) (lf 136905574121656)) (node (node (lf 113810124955787) (lf 136351656640566) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849709) (lf 50033349713947) (lf 3211559)) (node (node (lf 84122774184073) (lf 133056342933606) (lf 84122774184073) (lf 84122774184073)) (lf 1116994424628641944) (lf 1612345848116068390) (lf 3244381)) (node (lf 10805829787) (lf 43435608825863) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 1008919579920498832) (lf 1056863)) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 51133398294557) (lf 3506487)) (node (lf 50031738724379) (lf 846779546229620890) (lf 66527500754985) (lf 3211625)) (node (lf 2214830105) (lf 7047159881) (lf 1990771) (lf 15369109520))) (node (node (node (lf 10403029131) (lf 16107462768) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 16309182611) (lf 3260675)) (node (node (lf 86321931657363) (lf 138552290541646) (lf 86321931657363) (lf 86321931657363)) (lf 11363716799950764785684) (lf 6376087583) (lf 3178821)) (node (lf 120407060603019) (lf 139100905906333) (lf 9150666052578913616040) (lf 3441009)) (node (lf 123705863905425) (lf 129206509478091) (lf 68727597867123) (lf 119856968712216))) (node (node (node (lf 17043571204107) (lf 15704899690) (lf 17043571204107) (lf 17043571204107)) (lf 15906218125) (lf 14094483606) (lf 3375385)) (node (node (lf 10268893331) (lf 136354475212896) (lf 10268893331) (lf 10268893331)) (lf 101717107957927) (lf 1089997568963535010) (lf 3457359)) (node (lf 103914654638229) (lf 175930450772000) (lf 129758144315562) (lf 3408249)) (node (lf 1417379) (lf 1679563) (lf 134706483601589) (lf 10469531676)))) (node (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 13893181585) (lf 2072701)) (node (node (lf 113811198828687) (lf 119859250413626) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833297) (lf 12765570287405265141786) (lf 3244331)) (node (node (lf 720660063086346376) (lf 133056611369066) (lf 720660063086346376) (lf 720660063086346376)) (lf 32439015923739) (lf 128108608413863) (lf 3408225)) (node (lf 10671546511) (lf 13893181639) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 13825761358) (lf 92919001325703) (lf 92919001325703)) (lf 58827831877675) (lf 63228026200147) (lf 8658067553)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 53332555767837) (lf 3440955)) (node (lf 50029859659787) (lf 4094124061) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 53328528744465) (lf 1663051) (lf 63228563054643) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (lf 4094042157) (lf 5973385299) (lf 3350935)) (node (node (lf 954862087519248530) (lf 126458467762266) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685090997) (lf 12987084341976450695256) (lf 3293509)) (node (lf 120409073901723) (lf 1135011022429847708) (lf 58830516477995) (lf 3539313)) (node (lf 319523) (lf 129207314800843) (lf 68727329415221) (lf 126454038577176))) (node (node (node (lf 43432789794827) (lf 16912859260) (lf 43432789794827) (lf 43432789794827)) (lf 11745452199) (lf 53332287332377) (lf 3408159)) (node (node (lf 10268893319) (lf 15704342629) (lf 10268893319) (lf 10268893319)) (lf 101717107859607) (lf 860261) (lf 3277139)) (node (lf 846764701413228684) (lf 811075) (lf 68727060930667) (lf 3539321)) (node (lf 1876137) (lf 15906480269) (lf 9298276040563618513076) (lf 10469810204)))) (node (node (node (node (lf 2617434119) (lf 128653464518686) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 16175079629) (lf 14020102025498824769596)) (node (node (lf 10035244966473436872716) (lf 126456320278586) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 1080961228892078224) (lf 14698561690) (lf 3162419)) (node (node (lf 828750302635262088) (lf 136355548954736) (lf 828750302635262088) (lf 828750302635262088)) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3514795)) (node (lf 2214846493) (lf 15503843527) (lf 9298226494919463764140) (lf 11678122000))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 129204361732267) (lf 12470512450370236071954) (lf 1056889)) (node (node (lf 10403111059) (lf 123159127523406) (lf 10403111059) (lf 10403111059)) (lf 133603213631667) (lf 68725718556701) (lf 3350935)) (node (lf 85231410240267290920763402) (lf 8389107765) (lf 132506789404841) (lf 3539307)) (node (lf 88521357631633) (lf 58829979639883) (lf 1666395090623021106) (lf 86871619387416))) (node (node (node (lf 7453250302387237781643) (lf 12483674170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686315) (lf 7852466261) (lf 3547567)) (node (node (lf 17044108140551) (lf 136354072559706) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 12987084341976316444704) (lf 3293511)) (node (lf 8043618172539944263826) (lf 1499311) (lf 1630361895557480490) (lf 3473779)) (node (lf 1368227) (lf 1053962173398221003) (lf 112434528969722038816768052) (lf 136349643374616))) (node (node (node (lf 96216999387275) (lf 119858981978166) (lf 96216999387275) (lf 96216999387275)) (lf 3288702993) (lf 66526963769369) (lf 3522847)) (node (node (lf 10671546503) (lf 16241279077) (lf 10671546503) (lf 10671546503)) (lf 136901614297269) (lf 1908965) (lf 3211609)) (node (lf 18144022454295) (lf 1679561) (lf 59930564993069) (lf 3391869)) (node (lf 1026919682631073954) (lf 1504253957890457614) (lf 2039929) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161a494c44b08d5 0xa243cf492b89f2 0x16a412c8586925b 0x13241fd492f8b4a) (w 0x24be27c892e9263 0x24ce1b883770a15 0x24d60eb81dd0a19 0x11aa49bc3b10815)) (q (w 0x24b42d449398716 0x24f63c487289277 0x1b0433ac7890ce9 0x23ba4a0c185127f) (w 0x1b024a1c8e70a4e 0x24fc1b649458f12 0x23ac23f87da928f 0x4e40c24949923e))) (q (q (w 0x229c26381ad1297 0x2624a6c8df104a 0x197c365494f80aa 0xdbc32e86c88d97) (w 0x1dcc3b849518cfa 0x18144aac6c512a7 0x2566144836e92af 0x14624adc1391131)) (q (w 0x1dcc38c495d89d6 0x257e26e87718ee2 0x227a4b0c5270c05 0x1c524b1c8d70272) (w 0x259e0c489658cea 0x19744b4c7910c61 0x6244b6c67d12d7 0x19843c3863092df)))) (q (q (q (w 0x1db24b9c76d12e3 0x1e2438a49758f12 0x1c543c4878692ef 0x13744bdc63112f3) (w 0x25fe49e876c92fb 0x260629389610a16 0x1a224c1c7890d65 0xdf40f586d70e26)) (q (w 0x261e4b98606930b 0x1cb24c4c1bb09b9 0x2636288898b8cb6 0x1a9a4c7c97312c1) (w 0xf5c24d497592ea 0x264e114854e9323 0xe224cac7890e95 0x19fa4cbc411082e))) (q (q (w 0x1dac3a149998cbe 0x161e1be85870da6 0x266e318865f0f25 0x1fca4cec3370ffd) (w 0x11c24cfc36b066e 0x4e40c349a181ee 0x24ea4d2c1ad1347 0x132c40a493b8a4e)) (q (w 0x133c40b49a7898e 0x1eaa4d3c9a711a2 0xdba4d4c1ad0352 0xb0c00a49ab8d82) (w 0x1de434f49ad83c6 0x26be1d884708d3f 0x26562d289950e51 0xec41d3840f0711))))) (q (q (q (q (w 0x26ce16882c49363 0x26d613082650c49 0xc644dbc9830d81 0x18dc0d6833906d6) (w 0x1c3c3b586d29373 0x17224ddc4c306fa 0x162c2b449bd8bca 0x2706330877c937f)) (q (w 0x1b244e1c71f0e39 0x271e3a986ee938b 0x205a4e4c639104d 0x19143e849cb8c8a) (w 0x1bc638f86f0939b 0x136a32cc6590d55 0x1e0436146ab92ca 0x27461b689cf8efe))) (q (q (w 0x274e0a5814f0029 0x1c544eac7890e05 0x27663c086b493af 0x191444c49db8cee) (w 0x191431c88f093bb 0x278632288d093bf 0x274e41989d3112d 0x53441dc83b0029)) (q (w 0x5264e981510292 0x520a6c85b0029 0x20cc00a49d3907e 0x278e3c686309067) (w 0x12824cdc99b0d61 0x3c0af49e5879a 0x10341c4415f82c2 0x210e421801482c3)))) (q (q (q (w 0xba24f3c7890d4d 0x2554303497592ea 0x27ae4f386c093d3 0x197435749ed85d2) (w 0x188a4f7c67d05d2 0x19e24f8c5010a06 0x20bc00a49f38cb2 0x27d63c0877e905f)) (q (w 0x1a8232ec65d0cf9 0x194634382b70ca2 0x7fa4fbc6cf06f9 0x1a2a42dc90910b6) (w 0x128232bc1eb0cae 0x30c24f468b87b2 0x27ee2f2861093f3 0x11b24fec4690815))) (q (q (w 0x31400a49ff889a 0x280e2f285c69403 0x1ba2502c4eb0ad5 0x281e38a86e98f12) (w 0x2092504c7810e09 0x107c1c44a0b8c7e 0x184430985f10a8a 0x283e2f2860c941b)) (q (w 0x1004508c9c70cf5 0x18ec32088ee9427 0x191431f88ee942b 0x218c5098188942f) (w 0x13444054a199016 0xf6424d4a1b90c6 0xce419b8804943b 0xdb44a28786943f)))))) (q (q (q (q (q (w 0x28861a189458c62 0x288e40083371149 0x28963f4834310ed 0x289e41284cf11bd) (w 0x2332287c5270a1d 0x622514c82509a2 0x20ac00a495192a2 0x20de41b80149457)) (q (w 0x28b647384cb1039 0x208c517c4e5103d 0x28ce27288e89463 0x28d651884cb11da) (w 0x28de40d84cb11c9 0x20fe41f84cb1011 0x28e63fa812911a1 0x153251dc44508d9))) (q (q (w 0x1e422a6c5ad076a 0x247a33ec67d0e3e 0x1e4650a88eb0c7a 0x285627f85030c1d) (w 0x13c251ec65b0ea1 0x234251fc05b0ade 0x29063fa88f10966 0x290e130826d0add)) (q (w 0x291628083f30b41 0x10ce1c083850865 0xc3239ac7890e69 0x1d72186c30f03ea) (w 0x1ade35b830f8ee6 0x1d62523c3ef07c9 0x273c1b54a498f12 0x187a526c61f1497)))) (q (q (q (w 0x29243a54a4f939e 0x1d6c3c086a894a3 0x1d664e0875894a7 0x137a4e0c3a10815) (w 0x1db430444df8ee2 0x3fc07d80148ee3 0x167e280859e94ab 0x181430d89f50edd)) (q (w 0xdac4db831a8edf 0x29663bc864694af 0x296e0f580070d02 0x181a52ec5d10c0d) (w 0x173c4124a5f88fe 0x1d6e3c0875a94c3 0x16ec531ca5305cd 0x2986530882694cb))) (q (q (w 0x191e3248647000d 0x16f2324c9f50e99 0x54c4e9474d8b9e 0x29a6198836a94cf) (w 0x1aea535c4150711 0x173c30f465f8cbe 0x11fc26f8a5e8d77 0x79427e84ee89bf)) (q (w 0xc6c4c1877c89df 0x16402d857294bf 0x297e52f861e94db 0x102a537c50905c9) (w 0x294c2de4a7187ae 0x16b41da842e94e7 0x1dc6293877094eb 0x15aa53bc5270c11))))) (q (q (q (q (w 0x196c3634a798b16 0x132426588128cb7 0x22fc268881694f7 0x269c1eb8a7b94f6) (w 0x29fe2e6862294fb 0x295e317833714ad 0xdbc32dc65b0ea1 0x2a0e2c586229503)) (q (w 0x1f42542c2af14ad 0x2032543c7bf0996 0x16fa544c8810996 0x18042dc4a8b855e) (w 0x20fe41f8014951b 0xdac547c9eb05cd 0x16e42ba8a7e9523 0x219c265880a9527))) (q (q (w 0x2a5e2e68626952b 0x207a54cc159093d 0x1cea54dc8e90996 0xb74311473b8ea6) (w 0xabc18d4a9d8c52 0x2a862ba8622953f 0xd4239bc7810e6d 0x1dcc39c4aa3828e)) (q (w 0x1ce62dc85590eba 0x1bd23aec65f0631 0x2a9636786f58ef2 0x1b3c371c7790dc5) (w 0x233a1e3c37d078e 0x25c5154aa78b9e 0xf5c25240938126 0x256631789589553)))) (q (q (q (w 0x21c2555c5f10c4d 0x15dc3104aad925a 0x2ac61cb8470955f 0x169a559c44b0949) (w 0x1dcc3954ab58aee 0x2ae61cf840a956f 0x11b24bac9750c09 0x7e414f4abb817e)) (q (w 0x2afe1d08472957b 0x11c41f783b10711 0x184c16d85fa9583 0x10142354ac38c1a) (w 0x2a4e5498558958b 0x1832563c19109c1 0x2b2e2928ac98b9a 0x152a566c2d10611))) (q (q (w 0x2b3e3068611045e 0x146a568c73b0ab9 0x104c0b04ad3842a 0x15cc1328a4482c3) (w 0x1f0c00a4ad58ad2 0x19843be86208f87 0x1c52c86ce8cc3 0xab452d46cf86fa)) (q (w 0x7b400a42a38546 0xab6212838883db 0x296630685031585 0xc6a56bc3310c51) (w 0x12cc3104ad98cbe 0x13b256dc62f0aee 0x1c7c3aa44ed89fa 0x2b76225846c8eab))))))) (q (q (q (q (q (q (w 0x127a56fc3d10941 0x8bc3084ae1888e 0x189c43b422f8c1a 0x194632881ea95c7) (w 0x2b9607e81030029 0xfc413685610b39 0x2b9e31386230b8a 0x172a574c44b0935)) (q (w 0x1e0433b4aeb857e 0xc6c4ed818695db 0x261a577c3390352 0x25ec26c4af18b9e) (w 0x2bd6504878a95e7 0x12ac57bc6310922 0x1b3a57cc4c70c6e 0x14821e0c3b90782))) (q (q (w 0x2bf61da8afb8762 0xc7257fc4eb0b89 0x16c1f14b0193b6 0x622581c49f0936) (w 0xdaa582c2e713e6 0xdaa583c6390686 0x10c24f4c63f13d2 0xe141c084e1039a)) (q (w 0x157c18b85be9613 0x1c0e33087029617 0x281c26b4b0d8922 0x15dc2ac4a0787fe) (w 0x1c165768704961f 0x1d4c576c78f0c61 0xab2589c72d1623 0x4a424a42ad883e)))) (q (q (q (w 0x25ac3844b15877e 0x25964b284dc92d7 0x182258bc1270309 0x2c66293847f12be) (w 0x2c6e1c4844107c1 0x18c258ec4ab0929 0x19f40c34b1f8f16 0x1c7c3b0467d8c62)) (q (w 0xdba590c7090b72 0x16442b44b23925a 0x1c72593c3cf164b 0x14a42d247558eaa) (w 0x7fc2c7854e9653 0xdaa595c5ef0bce 0x266c1734b2d8336 0x2cbe0dd879e9337))) (q (q (w 0x612598cb110ddd 0x162c43b4b3392da 0x2cde03a896e966b 0xb4459cc58f03fd) (w 0x2cee308822f159e 0x18ec3198b3510e1 0x25964b28184966b 0x146a59ec1b30fd1)) (q (w 0x2d061068b3f8a7e 0x1f125a1c42b0f3d 0x5e43f44b45834e 0x186c30e84b30662) (w 0x2d264b6894a968f 0x1fa25a5c80b10be 0x12b443b8b4d8696 0x12ac5718b4f8956))))) (q (q (q (q (w 0x2d463c08b1e95c7 0x2d5630d8b538efe 0x17342f588770956 0x2d662558af296af) (w 0x1e2a5adc1ad1015 0xdf23c5c77f0f02 0x83c59f46d98db2 0x146a59fc1ff0b42)) (q (w 0x7cc5958519005e 0x17142f785eb167e 0x11b259fc38509d6 0x179c5aec5c905f2) (w 0x133c0d38b4a96bf 0x138c2b94b4b9016 0x21c42d089810486 0x2d2c433841910d6))) (q (q (w 0x2cca4c0c86d06b2 0x217c09c84e10336 0x260423f886706b2 0x2b943e2880b099e) (w 0xe2c06c80f90202 0x17342f5846b08da 0x260643a83851056 0x21c42938b130a15)) (q (w 0x2d7c4c08b5c95cb 0x8bc59c8ace9303 0x26cc3084b138576 0x11b40608b131673) (w 0x2d5a589c5e70b92 0x18125a5c575098e 0x142c39487890eda 0x149c132857309c6)))) (q (q (q (w 0x219c20c88710b42 0x17ac235838b1696 0x21b41c2886b0b9a 0x142c4bf86088e53) (w 0x25fe43688710a4e 0xb9c26c89770d4d 0xdac4e7862089b3 0xd7442f83390372)) (q (w 0x21740d684d892ef 0x25fc2c588770956 0x1366150880b098e 0x162c43b84ab12ed) (w 0x136407a87c512fe 0x364235838b0aea 0x265428544d988da 0x15d4438852712ef))) (q (q (w 0x1c5426d497f90da 0x6b417386a70f12 0x162c43b84ab10ba 0x1f1407a880b12fe) (w 0xe2c06c84d908fe 0x138c263846b08da 0x1ca42e482a10b8a 0x20ac4358b1310ea)) (q (w 0xb9a26cc8651302 0x142c39687530d5a 0x21b442e88710a4e 0x11ac1c580d90832) (w 0xa8426c886708da 0x1ca42e285c909c6 0x20ac4c08b1310ea 0x183226cc86510d6)))))) (q (q (q (q (q (w 0xce442f46a78b56 0x1cb6405835d0e53 0x16944bfcb110ea1 0x1e1c19c86609303) (w 0x202c1ae863110be 0x18c43c586208cc3 0x265612489ac8f17 0x11aa4e7cae510d9)) (q (w 0x136626c8ae5874e 0x18c418f865f0f25 0x136624d84d89623 0xe9c06083db0029) (w 0x21c2589c46b08da 0xd74405498f931e 0x20ac58985ca9697 0x2c1a26cc4d90ac2))) (q (q (w 0x1b343584b578d96 0x11ac016846c8d63 0x2d7e4bd84d696bb 0x1dd43024b618956) (w 0x1d462d287510ea6 0x2d7426c4b638a4e 0x2d96013840a89b3 0x202c3c9813915b1)) (q (w 0x217c16283610c62 0x189c198832105a6 0x188256cc2a11056 0x2d9e38e871f0f06) (w 0xb125b4c33b0635 0x26542d081ff1682 0x21725a0c4eb04ca 0xbec10a42eb85d6)))) (q (q (q (w 0x2cae2758b2b0a36 0x146c17c820105d5 0x2cac0f985a10a7e 0x2d1c3bf87810d52) (w 0x2d042b9805100b6 0x11b406c80c1002a 0x21ac59f83850aea 0x11942f785cd1056)) (q (w 0x17ac43b85cb0542 0x219426c84eb0b8a 0x126c02d8a0085d7 0x2cfc2e582eb15c2) (w 0x21ac41584d909d6 0x17242758b3a85d7 0x2cd443a85e70b8a 0xbae435882b05d6))) (q (q (w 0x184a26ccb5d15c9 0xfcc1c4477f8602 0xbae175886b1403 0x202a572c4430711) (w 0x110c5004b2b8356 0x2cee0e787c4966b 0xbae175886b1669 0x184259ac5270a15)) (q (w 0x89c3094b3f85da 0x171a5a0c5430a36 0x83428d42ed85da 0x1b4c1be4b478a86) (w 0x1694324861a8da7 0x2dae0cd84dc8c93 0x264e28c89930a45 0xc7435acb510d69))))) (q (q (q (q (w 0x2db629d860c96a3 0xc625b7c1390e59 0x17943114b718672 0x2dd64b7880a96e7) (w 0x3bc5a2cb451015 0x2956415801514aa 0x1c5426d8411165d 0x12ac31887870f12)) (q (w 0x17945674b77898e 0x13644358b7710ee 0x126a5bbc86b0712 0x2ddc4328b7987a2) (w 0x13625bbc86b0712 0x21ac5bb886702c2 0x2dee1c5846e96ef 0x1c545bec1ad09b5))) (q (q (w 0x1e1e31887870f12 0x2dfe31a8b7310ed 0x2dde175887116ee 0x142a5c0c1390929) (w 0x1e343b9872b1272 0xf3c2b484e30c62 0x131c175886b0712 0x1b5e36b837c8e57)) (q (w 0x17f23b9c4cf0c61 0x1e362e285cb05aa 0x219a5c1c40d09b1 0x149c31d84d90e56) (w 0x21b44388b7710ea 0x2dde0d7836a8e57 0x21ac1c48b830e55 0x10844bf893a8e57)))) (q (q (q (w 0x2de439588649707 0x161a395c86b0712 0x87c29c4b8584b2 0x13625c3c50b0a22) (w 0x21ac1c4872b081e 0x2e2620f88668e57 0x11fc23680ef0f89 0x4a45a6885e9717)) (q (w 0x2a941be4b8d8272 0x92417c8b38954b 0x30458980150ade 0x2ce6415846d16ba) (w 0x8d41948b7110bd 0x1c7c3844b718542 0x17241758b38971f 0x217a59cc72b0bce))) (q (q (w 0x19144334b4b9696 0x2d7458985689723 0x170e175882b0b86 0x9243f4806b02f1) (w 0x217c09081290482 0x187c4a581850662 0x1c7c36687830cfe 0x6ac26d871d0e42)) (q (w 0x137a33fc79f0956 0x202c07a87c50376 0x10742b7879f0cfe 0x3641c589cf080a) (w 0x12ac43a846d08d6 0x19fe4c7886c89bf 0x2ce41c282eb09bd 0x17ac43b84650b9a)))))))) (q (q (q (q (q (q (q (w 0x170c2e584e30e56 0xf5c26c44df89b2 0x137e26f88650936 0x10642b484e3139d) (w 0x11ac26c838b080a 0x21d417584df10ce 0x65424f44df9672 0x134c2638a9510ca)) (q (w 0x126c26788648b87 0x219c56384051016 0x11b423584d90b86 0x2d2a26fc4df0b87) (w 0x119a366c129025e 0x1ad418d471d81a6 0x1e0e31188768d6b 0x273c2a6841d0535))) (q (q (w 0x92412182c503ea 0xe2c58980150ade 0x2d7426c80c105f2 0x21ac415846d08d6) (w 0x172459c887505d6 0x170c26f85c509c6 0x15a402e83e08493 0x17ac311429b8ad6)) (q (w 0x170e319887709bf 0x136a4c7c4ab0f05 0x1dce255877312f2 0x9224bcc97b09b5) (w 0x1cac59c88750b86 0x2cc41fd424985d6 0x18c457a84928b87 0x2bd620d893a8e57)))) (q (q (q (w 0x3160628b5d0029 0x2c4e02e83e1093e 0xb040f9854f15a5 0xe8c4d680150496) (w 0xe142f389931626 0x26b602e85cb0b8a 0xc9619282610495 0x202c50d807515dd)) (q (w 0x10ac0c7885f0f3e 0x127c2708121065a 0xa8402e886307c2 0x17ac4d688770832) (w 0x172c435882b070a 0xfbc1c4432d8b8a 0xcb6435832d135b 0x92450284eb0ad2))) (q (q (w 0x3145704ad385d6 0x1741f085cb1056 0x2dbc58e40c5870a 0x1c7c3be87090c3e) (w 0x217c35986b90f12 0x12ac263832916e2 0x1ae61cf846a8d67 0x13ac2b48a05018a)) (q (w 0x21da062c24905d6 0xf4443286290d66 0x2b4c43380c50712 0xedc2e285cd10d6) (w 0x172c2b4805d064a 0xbac1248a0509d6 0x179443b40c59056 0x219c31e863710ea))))) (q (q (q (q (w 0x17142b480c5065a 0xbac12484eb140a 0x92603a8186818b 0x1002192c4cd1705) (w 0x1d4c23886ef0716 0x18c44b7878f01b2 0x284c0c3432d80ea 0x18ec43a46b380ea)) (q (w 0x1d43cf46ef96fe 0x13843968b2c8e13 0x13b60f284ec8e3f 0x86210ac1df0429) (w 0x140c2fc421983be 0x17ee28185fa8bf3 0x92a278c1e509e1 0x784126424b83c2))) (q (q (w 0x85e0ef8216849b 0xb122fbc5030bed 0x140c2fe42c583c6 0x1676280859c8bfb) (w 0x153a2a5c4ff0a95 0x14042d0454f89fe 0x1e260f189b28b43 0x8f2047c08f0125)) (q (w 0x18ec4b0409383b2 0x14d627b8534847b 0xe522f0c4fb0bc1 0xdcc1e5439586e2) (w 0xf261b983c88797 0x14e229bc4f70a6d 0x13ec2f1453989ee 0x177e27d85de8bc7)))) (q (q (q (w 0xad215bc1db056d 0x75c10342b583b6 0x162627c8588840f 0x10f22c2c4f90b09) (w 0xdd421f443d86ea 0x8ee0ec823a887f 0xe4a104c1d70411 0x774273439386e2)) (q (w 0x13a60ee84e889cf 0x252a3c7c0ef1475 0x131c58e482b899e 0x258626589a49297) (w 0x28fa4d2c641140d 0xdcc1e049b383ca 0x281e2638b588783 0x1aca4b2c4cb12c9))) (q (q (w 0x285450646b389a2 0x284e31c8a20941b 0x2c623b9c4cb0ee5 0x18fc4d54a218c7a) (w 0x286650d8a189477 0x1a329c653000d 0x192c00346558caa 0x193632680068c97)) (q (w 0x7aa003c64f000d 0x1a0c0f5464f8d02 0x1a0e34281ea8d03 0x7aa342c68703d5) (w 0x1a9416741eb8d12 0x1a1e368837c859f 0x18c21bec6d506f9 0x1e0416746318f26)))))) (q (q (q (q (q (w 0x19a63a98668859f 0x1b6a344c7790e45 0x1de433546a58ef2 0x1a363bc868c8cd7) (w 0x1a52349c7790d25 0x1dec37246958ef6 0x192e3bd864a8da3 0x1a1a340c77b0d01)) (q (w 0x1dac32646878ef6 0x1a0e3b586828c9b 0x1a369c76b0da5 0x1d2434240078e92) (w 0xdf63a4837c8d0b 0x1b7a339c7130ce5 0x1c4c37c46d58e26 0x194e38986528db7))) (q (q (w 0x1a6a36bc7130dad 0x1afc32a469b8d7e 0x77e0ef80148cab 0x520f8c1f10029) (w 0x75400a41e583ca 0x7860f0801483ab 0x520f1c1e30029 0x202400a41ef83de)) (q (w 0x1b7e42380148d7f 0x52372c8530029 0x1f9c00a46f9909e 0x1c8e42b80148e27) (w 0x523a4c84b0029 0x340ff40158f3a 0x4600881fe801b 0x139a009c01303fd)))) (q (q (q (w 0xddc27441ff86ee 0x7fe27a81fe89cf 0x13c2273c4f509cd 0x110424d44e989fa) (w 0x1d4e26489a489e3 0x26ca3b5c63b1275 0x18dc503477980b2 0x1dce31b87728ef7)) (q (w 0x1e064358ae50189 0x17043c9c3ef0ad1 0x1f9e31c88768f3b 0x1bbe377841f10e1) (w 0xcb431886cb0e3d 0x1384210819b0f3e 0x202620688628e3f 0xbac31188770e3e))) (q (q (w 0xbac3ce471f8f02 0x1c7e38f80c50f02 0x1c7c3cec4cd1011 0x1e0417586ef0f02) (w 0x1c7e062844b10ca 0x1e0a3c0c63f10e9 0x149c2d285750aee 0x2da2404c71f10de)) (q (w 0x13b42e24847825e 0x1d42427c71f1097 0x106443885270aee 0x21dc43a863309b2) (w 0x213c2e685eb0bce 0x21bc435838910da 0x21ac1c484430e3e 0x4400681e28ea3))))) (q (q (q (q (w 0x107c4048870909f 0x20263ce8aed147a 0x1d42429c33706d5 0x202643688651012) (w 0x21d242bc12f0fd1 0x107c56748099012 0x20243a8893b90d6 0x26962cb86229013)) (q (w 0x18cc31d887710e2 0x26cc49d88749367 0x218a404c7511012 0x107c2068871064a) (w 0x24ee13e836c864b 0x26ce296852f1309 0x21d2503c9710d81 0x1d44432886d064a))) (q (q (w 0x25fe4bf85a6864b 0xc542ae4a3f925a 0x2b8632d85a695a7 0x218c2bb84cd147d) (w 0x108420f840d10e2 0x1d4419285e510ee 0x202438f886f10ca 0x1e042f287e6864b)) (q (w 0x2c4e32986a295cb 0xc964048ae50649 0x126a404c3390635 0xf4c2504ae587de) (w 0x2c76093831a9633 0x112c5724b2d866e 0xc963a8832515cb 0xb9a377c3f30ddd)))) (q (q (q (w 0x11842e547518d62 0x18cc43a4b398b8e 0x2d2e2f585e710ee 0x100e2018a11030d) (w 0x1d2c5acc2890b4d 0x21c43cf857712e2 0x61c4054b698836 0xbe4563810496df)) (q (w 0x13842368b5d021a 0x4362e484670176 0x2c3c03a8b4310e1 0x2b1c39b880b1432) (w 0xe2c06c83fb0dd6 0x21dc0cd846b08da 0xefc08685eb09c2 0x21bc1fc8b0310ca))) (q (q (w 0x138c38f886b0712 0x21dc2bb8b58821b 0x1e7c4b88ad90e96 0x106420d80bb10e2) (w 0x1c7c43785c908ce 0x434431886b0712 0x2c3c39d8aec8177 0x106450cc86f10e2)) (q (w 0x21dc20c8ae695b3 0x219424d83b715b2 0x138c38f886b0176 0x21da05dc10d10c6) (w 0x2ec2f5841916d2 0xe24437810d10c6 0x170a05dc71f10d6 0x21941df846b0716))))))) (q (q (q (q (q (q (w 0x1c7c43788631606 0x43420c8b68821b 0x2ec2e285eb10ee 0x1c7c435838910de) (w 0x436136859c8177 0x2ea56cc6230c4e 0x2ee43583890886 0x13342218b0310c9)) (q (w 0x110c35c4ae790c6 0x1c7c05d8ae71687 0x2ee4358389064a 0x195a573c92d0b4d) (w 0x28941b64b698682 0xe2c4c94b71925a 0x2e0e2f38b6c96ff 0x2e4e19c865b06d9))) (q (q (w 0x1c26215870907fd 0x15625caca3d0b4d 0x1c0c58a4b9789c6 0x185c3f48a250966) (w 0x2e66503836e8e07 0x2cc41ff4b9b925a 0x2b86570836c9663 0x1ca2381c7031015)) (q (w 0x195437d472986b2 0x4c0068a2a973b 0x2ab45cc4b9f8022 0x21c42bb878a9743) (w 0x1cdc2ac478b90de 0x18a419883689747 0x1d2c2d3857710ee 0x21bc49689710d82)))) (q (q (q (w 0x15dc4bf4ba58e3e 0x107c5d2887092ff 0x2e9605d842107e6 0x28aa5d3caad1289) (w 0x10d424f4ba9874a 0x21925d6c1211757 0x2ec5d28ae50f3a 0x21c45c188748177)) (q (w 0x1e023cec6350c66 0x2d2c38f8ad91706 0x21ac1c4879d10ee 0x2ec37783250176) (w 0xc961c583fa8177 0xdaa377cb530c3d 0x2ccc405471f8d96 0x2d2e503836a8f3b))) (q (q (w 0x187c42385b50925 0x2c7c3be89d91412 0x2e96097833b12e2 0x1c0a5d7c93f06d5) (w 0x15d43244703838e 0x1fa423281749763 0x4845c681290c4e 0x2ed623086269767)) (q (w 0xdac2368331144a 0x25c459986c101b2 0x1fa40e3880b0252 0x21ac1c48b090862) (w 0x2cca5dbc4e10336 0x6144054bb981b2 0x2edc20d8b9a9777 0x2e6e43884e10336))))) (q (q (q (q (w 0x2ede2b982650b41 0x3642384bbd8ad2 0x2f061988b4a977f 0x17342dc4bc38c4e) (w 0x2f1e36b8730978b 0xa6a5e4cbc310ed 0x4a433e4bcb8b16 0x72c40587e900ea)) (q (w 0x1d1233ec19b038a 0x2f3e2c28bcd8dae 0xff429a83b9178d 0x19ec4a989c70c0a) (w 0x25440c482850cf2 0x1414563880b00ea 0x11b426c838b01b2 0x1154430886908d6))) (q (q (w 0x218c2d1886b0712 0x2f46215879f0832 0x189c563816f03a1 0x11b45e885cd08ce) (w 0x10ac3cf867d0336 0x21ac1c4841910c6 0x202c03a818882df 0x42c3378ac70cea)) (q (w 0x1064431846d01b2 0x218a085c42b0f3e 0x10ac3cf84190cfa 0x1a0439785348cdf) (w 0x2c1c2598a4e8cfb 0x202c0e087e9144a 0x66c30b85cf065a 0x5bc2308bc2949f)))) (q (q (q (w 0x1e7c0cd8a4f10ee 0x218c43583890856 0x5be05d88730832 0x293e1ac80e110b9) (w 0x1d442f89990312 0x181c39683390eee 0x11845e485cf13d2 0x5bc01884810216)) (q (w 0x10ac3cf866f0f8a 0x21ac1c4841910c6 0x13840cd80bb10e6 0x28aa018c8751736) (w 0x42e2368b5d017e 0x5be24d849f00b6 0x1dde1c4866f8882 0x66c5d04b9b90d6))) (q (q (w 0x2e6c4324ba18836 0x25b412440318062 0x25a4378870892db 0x24b454047099016) (w 0x13840cd81c715ea 0x106443884cf1016 0x11c2540c4cd10c6 0x2a04436839f158e)) (q (w 0x133c40584cd10c6 0xe24018866f10ca 0x2612018c87510d6 0x28aa540c5830b02) (w 0x27a257ac15502a6 0x15dc2d24bc38672 0x2ccc527885e9793 0x1f1409484b3174a)))))) (q (q (q (q (q (w 0x71c0e787e91016 0x13840cd84311612 0x21ac1c480bb10e6 0x2e96196880a949f) (w 0x1e7c43184e10336 0x293e4328a4f0856 0xabc3608983108d 0x1fa442f885d06d6)) (q (w 0x7041ae83610e5a 0x293c423c19b02fa 0x219427080bb10e6 0x164c16b8b9e949f) (w 0x8bc30886230c4e 0x21da5e8c86b0be2 0xe240188bd1149e 0x15dc3814a4f90d6))) (q (q (w 0x218c43884311612 0x1c22381c86b0712 0x21cc2708703108e 0x1c0e43183bf0176) (w 0x188c31386a70219 0xc438188770be2 0x293c437886b0712 0x2e84270470390ca)) (q (w 0x2b62381c7030832 0x293e43b87098be2 0x188a5d0c1210941 0x19bc3814bd38be2) (w 0x126a381c86b0712 0xf5c5de4bd5876e 0xc9e193824a977b 0x11b25ebc43508d9)))) (q (q (q (w 0xce44a24bd985ee 0x2f7632d85a897b7 0x19bc4324bdf86de 0x21ac1c48863099a) (w 0x2f44423887697c3 0xd0c4e88ada908f 0x66c423886f149e 0x202c49681c10fd2)) (q (w 0x106c2708865099e 0xdb2423c41910e2 0x2a3c4ac4a4f97ba 0x2e6c4234a8f855e) (w 0xe24018870317c2 0x1c0e05d887310d6 0x1e0e2e685cf0f05 0x18a2423c19b1645))) (q (q (w 0xb742fc4adb85ba 0x2f760e688469737 0x1242383c30f0e0d 0xefc57b4b219642) (w 0x188c5cd862897c3 0x189c175810c9737 0x21ac1c485eb131e 0xe52086c87316be)) (q (w 0x14c400e86870dba 0x1bc4301893107fe 0x129c4f1896912a6 0xf9c438886110d2) (w 0xefc43a867f0a0a 0xdec21f4be390ca 0x195437086fb072a 0x125400e8041016a))))) (q (q (q (q (w 0x1ba44ea89310922 0x2f8c26b87530e2a 0x21c44148861077e 0x19fc2828865021a) (w 0xf545d4475390ea 0x13ac22785691326 0x1d4c43782eb018a 0x21cc43a886b0cfe)) (q (w 0x19fe4318865021a 0x270c26b83f3131d 0x10d4235475392d2 0x12445f1c38b1753) (w 0x19fc2e6875297cb 0xdb2086c865021a 0x16b413e8423165e 0x165c31483310cff))) (q (q (w 0xd3c125856a8ea7 0x18a43f485c1169e 0x2bda5f3c4ad131e 0x9542c44af7876e) (w 0x2fae2af8be98ab2 0x263c2e28575172d 0x1d4c1c485eb0886 0x180c29284d710d6)) (q (w 0x1b2c4a987371386 0x18c44f18b1f12d2 0x270c4c44753877e 0x19fc21186c90f3e) (w 0x26264358b9e8cff 0xd3c4c4853f0cfd 0x263c31485ed0662 0x19fe25687e90b2e)))) (q (q (q (w 0x1f1439f81b90e3d 0xcc427180d30ab2 0x189c2e284670aea 0xe242f58443131e) (w 0x21ac25687e90cfe 0x27545f283fa8cff 0x1cfe26b87150dd2 0x21ca5cbcaa5087d)) (q (w 0xf542b447538ea6 0x2e7e4c78be70b82 0x15a25f3c5c11505 0xe245cf8be715ee) (w 0xbac06284350886 0x21d4435875310de 0x19fc425475390e6 0x21bc1c483bf0886))) (q (q (w 0x21ac4c78a830b2e 0x21bc1df873e9097 0x26941c48443018a 0x4343a985cd1096) (w 0x21dc432886310d6 0x2d3c314410d90e6 0x1d4e3c189868e7f 0x24c4425c01d0729)) (q (w 0x93c18e49a587fe 0x189c0f5885f0662 0x21a42e685d315c6 0x12242dc4ae39052) (w 0xefc24681ff15c6 0x1b5c36e8725134a 0x149c29985310d0e 0x218443485a50b4e))))))))) (q (q (q (q (q (q (q (q (w 0x18c432f84a70952 0x25a437889e3061e 0x1d4a571c9710e96 0x2bde43a8ae30aea) (w 0xb9429282010a35 0x217442f82af0c12 0x2d3e405836106ba 0x1494192c3250a31)) (q (w 0x2ecc24b85b10c06 0xe24272886d169e 0x21ac2ba85970ab2 0x16bc2a884e9077e) (w 0x1d4e3a98874973f 0x1d4c2c58b9f10dd 0x254c50487370de2 0x278c58f89690d62))) (q (q (w 0x2bdc43888750c62 0x21723a9c86310ce 0x2bde1b0885f055e 0x21dc433875316bd) (w 0x2e7e27285588ea7 0x15d42c5886f077e 0x219c3a9810c9767 0x29a4314410d90ca)) (q (w 0xfec272884a8ea7 0x21bc1df855907fe 0x15d457188710b16 0x1b2c39b86f10ea6) (w 0x21d43188b1f12d2 0x12a426a86870dba 0x11d423d886110d2 0x19543704ae390ea)))) (q (q (q (w 0x10ec0238be7803a 0x125449883ff134a 0x28241df8be10aba 0x25a43788b1f0e6e) (w 0x10ec0208be697db 0x125449883ff134a 0x3d42364be78922 0x1004010818a97df)) (q (w 0xf045f7880b00f2 0x16e421a843b091e 0xee436b872503fe 0x18042938bed17ce) (w 0x20a443088690b4a 0x11fc3e2847508f6 0x278c18786311332 0x25a43788b1f1412))) (q (q (w 0x662010c9710e96 0x124c200812100da 0x2fbc23884350716 0x136c0d6880b01ea) (w 0x11fc3e288630317 0x270c3788b1f1412 0x2e343144bed92d2 0x2fce27185be97e3)) (q (w 0x21944318ae317d9 0x6044054bf590ea 0x12541ff84db17de 0x282437889c3086a) (w 0xefc58f896917c2 0x1f14175886f0303 0x270c0c54bf788fe 0x2c7c4b48a090de2))))) (q (q (q (q (w 0x15a41db84908317 0x314275843517f3 0x2ff60c587c497f7 0x2fb643a8bed10c9) (w 0x269449885070b49 0x1cdc378874b0ab2 0x2ffe58f896912e2 0x15d4175886f077e)) (q (w 0x2f043144c0188f6 0x21cc4388c011783 0x12a434386dd09aa 0x11ec23a886110d2) (w 0x17ac221871c9807 0x281c2cb8752980b 0x1fa46018c050712 0x21cc5f684d5095a))) (q (q (w 0x43423f87c517ea 0x218c43a886710d6 0x1d1a086c87710ca 0xa5c4c44a078cae) (w 0x125a5fac29917db 0x1b744254c039616 0x11ec34383ff07f6 0x30260dc87c4980f)) (q (w 0x186a605c1b906d5 0x173c5aa4c0d93ea 0x15d41758873181f 0x304e29986049823) (w 0x16ec302852703fd 0x1c9460981eb0592 0x187c2c185810dae 0x27d423d84750c36)))) (q (q (q (w 0x2c7c5af830f12a6 0xb9a609c5cf13c6 0x81c1e080ad0166 0x273c2868391043a) (w 0x1c9429384e70b52 0x1a1c36b886d0d1e 0x11d41dc8bfb0926 0x2adc5048a3d08f6)) (q (w 0x2bb45af8af90d62 0x304431889e3163e 0x304c43980c5086a 0x218441484ab10e2) (w 0x2b643a886f10d2 0x173c60985770c35 0x305658f89f50956 0x16e44c38489180d))) (q (q (w 0x1c940f581ff0ba6 0x14cc29882810dae 0x1bc42d285a70a4e 0x28f44f1830f12d2) (w 0x305e25384a915da 0x121c26983f90219 0x21844148875182a 0x24b451d4c1990d2)) (q (w 0x11fc3f487c50392 0x66c26d84dd095a 0xe6c5d485b89837 0x149c300886d03fe) (w 0x1c9449582590b52 0x21a436986d70e86 0x24c260ec3a910c2 0x11d460e83b917ca)))))) (q (q (q (q (q (w 0x2e3c378818110ea 0x20a460a89e3061e 0x306c60c886910c2 0x1f144b489c312e2) (w 0x28f45af802108fe 0x21da010c87515da 0x21844148c1515c6 0xee6010887510d2)) (q (w 0x16bc5cd8575182d 0x270c60d8c190702 0x21dc010897112d2 0x21844148875182a) (w 0x8740f54ae390d2 0x8f428685a90ba6 0x26942bd852709ca 0x278c4a98ab717fe))) (q (q (w 0x2b8c1df8aed147a 0x1a1c36b86dd0772 0xea401084a9094e 0x1bc44e18c1b1832) (w 0x2184434896912e2 0x114a010c8751052 0x8f6238846b0186 0xa6c27783b98736)) (q (w 0x4342c5837f0702 0x1cb24d2c4d310ee 0x2f9630f8ae3835a 0x27d42d789a50b9e) (w 0x16124d2c875163e 0x2ffe30d861f04b6 0x21c41fc89a509b5 0x66c26d49a590de)))) (q (q (q (w 0x16163a18584982b 0x305e1cd853d0a31 0x1f1460a81811349 0x270c010848708fe) (w 0x270c26b887512d2 0x2fbc5ad49a592d2 0x306607c8214982b 0xefc6034c1d8056)) (q (w 0x21a42c58bb310de 0x21dc25384a910c2 0x1d4c43b4c1f8956 0x1cdc60f84d50956) (w 0x18c458f86f10d96 0x21c44d2887512d2 0x2dac0864c1f8042 0x2ecc274886d182e))) (q (q (w 0x121c26983f90b16 0x25a44e188770b5e 0x4341c08b9a96d7 0x137443b84d30336) (w 0x16bc2438b6b07f2 0x2c7c39b89691386 0x8443889a50956 0xe6c28c4021983e)) (q (w 0x21b45b5c4eb134b 0x21bc2d285250a4e 0x2ece5768181147a 0x11fc3e2857517ee) (w 0x18945c6880a97ef 0x10d42e080f50926 0x273c1c5846b08e2 0x282443b84e309d6))))) (q (q (q (q (w 0xa6c0c0886f163e 0x306c437810d06fe 0x25a44b881811386 0x1f1424384d307f2) (w 0x21cc4388bf708fe 0x18125fbc8750042 0x16a410e81eb0bb6 0x21a443685270a1a)) (q (w 0x278c4a98ab71052 0x307e4388aed147a 0x139c60f84eb0535 0x160c2c086d70e4a) (w 0x2b41bf8bb30aea 0x2184434818110de 0x11d423d848707f2 0x11fc3e2802110e6))) (q (q (w 0x2b65fb887110ea 0x21ba5d9c37f0535 0x13ac60b4bf7877e 0xe242118b2e983f) (w 0x308643580c50886 0x11c2611c3b50b59 0x6b44058c2581ea 0x136c61083b1184f)) (q (w 0x21bc43989691386 0x2b423f87c50302 0xbaa056c8750042 0x9f41b74181983e) (w 0xffc42583fa983f 0x30861d289a09097 0x121c2758bb317f5 0x2b60568b5e97f7)))) (q (q (q (w 0x21ba614c4eb0f19 0x301c1cd83bf12ba 0x1694292852710da 0x25a457686f1147a) (w 0x11ec34386dd1802 0x129c254886110d2 0x2fbc3ce4c018aea 0x1e7621a848b0162)) (q (w 0x6f4615c0f50331 0x125c09081331016 0x1b402186550f3a 0x301c1fd83ff0722) (w 0x282439b86f10aba 0x21bc1df8b1f12d2 0x15d460088710b16 0x1fa425588771052))) (q (q (w 0x11ec36c84d5095a 0x129c254886110d2 0x15a23cec47f0f8a 0x1e745e04c0189d6) (w 0x21cc26a84ab10ee 0x1e7605688750042 0xefc4378b6b05d5 0x14c434386dd1096)) (q (w 0x21a42ba85a50a4a 0x24c25b5c86d10c2 0xa6c1db837f16fe 0x2fdc1fc84eb0ad2) (w 0x21ac4368b6b1096 0x1b74438848710ea 0x29dc43088690d0e 0x28f460d810d0752))))))) (q (q (q (q (q (q (w 0x25c44a986f11386 0x21c44f1896915da 0x121c269887507f2 0x2b425584a70952) (w 0x4363ce802110e6 0x19fa5b5c4430b89 0xefc2ac84e3182e 0x21dc2ba818110de)) (q (w 0x17344c341818956 0x1cdc0c0867f931e 0x844398875163e 0x86056810d0f3a) (w 0xfea0c0c5eb16d5 0xefc2ac86090a0e 0x21dc2ba858b10de 0x1cdc4f189530956))) (q (q (w 0x21b44b486f1163e 0x21d408680210cfe 0x11c2010c79d015a 0x17b42e340ad81f2) (w 0x162c2cb8b02821b 0x1e761f483fa8cff 0xe142d68bf5085d 0x180c2928b9b0702)) (q (w 0x18a431185cd05ba 0x6432a498f90ea 0x2dfe20083fb008a 0x2f0624f814716b5) (w 0x26225fac0c31455 0x1c3c2624bf7869a 0x10d42e2470f8da6 0x16e405b843c9837)))) (q (q (q (w 0xf740854c2d8b76 0x15a2617c49b093e 0x2e6a618c58d07a2 0x28aa619c58b0cde) (w 0x126c250844d029e 0xfec02283ca986b 0x112c0b74c378802 0x5bc578887282df)) (q (w 0x30e6010886510ea 0xeec38781b309b9 0x13942dc85590ba2 0xe241d48c1710da) (w 0x13a458184350882 0x15d42c5859710de 0x2184434886b131e 0xc3c269887507f2))) (q (q (w 0x2c7c39b89e312a6 0x30e443b89691386 0x263e2d7802110ca 0x7ac29386d51095) (w 0x6cc38783e90502 0x16942d385330a62 0x261c2e987830aea 0x1bc4414886110d2)) (q (w 0x270c26e8aed147a 0x263c4388a5d12d2 0x30e44f1895310ea 0x5bc439498f8042) (w 0x3dc5a24c3990ca 0x30e252aca5501fe 0x26824c7c021131e 0xf741c48a2b0736))))) (q (q (q (q (w 0x30d25a2c86b07a2 0x21b460383b71842 0x1f1423a886110d2 0x11345154c3988fe) (w 0x30ee1ee8c2f1342 0x11c461d80f71869 0x13944378c370716 0x21a436986e71872)) (q (w 0x1f1423d847510c2 0x1fa425c886508fe 0xc3c3788c2d097a 0x27dc37a89e312d2) (w 0x218443484b90b9e 0xe2261cc47508f6 0x2e6c2748597182e 0xe5261ec86b1866))) (q (q (w 0x1b9c1e58c370002 0x1a1c3698c070dba 0x30d2000c47508f6 0x1e743f4838b1342) (w 0x11345a280010976 0x21844348551185e 0x21b4337847f0f8a 0x3d45dd400190ca)) (q (w 0x155c58843cb81b2 0x2ccc5bf82b30b7e 0x2bd40ad880b10be 0x11c41c583a51456) (w 0x10d422681210796 0x301c1db849b0942 0x20a443088690db2 0x1f1426a847508f6)))) (q (q (q (w 0xc3c318899908fe 0x21b44b486f113c6 0x7ac154823a8aaf 0x10c12785bd0d2a) (w 0x180429986dd0daa 0xffc425855d086a 0xfa458185a50b4e 0x21bc2ab83e707da)) (q (w 0x19bc61e88710002 0xfe4414886910da 0x1cdc4f1830f08f6 0x28f44b486f1163e) (w 0x263c61c887715da 0x8443285af10ea 0x16a41f68b848003 0x1a5629385578b4a))) (q (q (w 0x9841ee8327093d 0x18a42b4856b08c2 0x21c42c58a831736 0x218443485510d2a) (w 0x1414277887710ea 0x1b561c58470864f 0x2dfe2e68a690c4d 0x21a44fb86f5185a)) (q (w 0x15625c2c4e510c2 0x2e12603c3ed07d2 0x278c18786310d96 0x21bc2728c0710de) (w 0x1cdc51e8001064e 0x30e443b8b1f15da 0x11ec01088650b5e 0x21d44c784d508ea)))))) (q (q (q (q (q (w 0x84432816f10e6 0x1952193cb5f0003 0x19bc61e407180e2 0x30a41c080c4931f) (w 0xabc52f4b8590d6 0x56c3f4885f0676 0x21742528121029e 0x2d7451580f907ba)) (q (w 0x11fc3e28b8b08da 0x1d646164a5f8b9e 0x1d1437a81ff17fe 0x1d6636b89f70e4a) (w 0x202c21481ab0f3d 0x1d844e180f509b6 0xe6c27184710b72 0x1d641f38389182e))) (q (q (w 0x154452f84350882 0x11ec430886910d6 0x11fc3e2886508ea 0x1d6628285cf0b46) (w 0x1bd461685531095 0x15f434389f70dba 0xc3c4fa86f10c36 0x21bc4f18b1f12d2)) (q (w 0x218443485050eb2 0x21cc2e7847508f6 0x28ac1ce8c3a8eb3 0x21ac52f844d1636) (w 0xf741e8847f0f8a 0x186c2ba83f90ad2 0x2a9461647618b9e 0x21bc272857d14bf)))) (q (q (q (w 0xc3c4fa861b0ec2 0x21b427789e3163e 0x21a443985cf0eb2 0x11d423d886510c2) (w 0x84432800102de 0x2e723acc875064e 0x16e42dd8c2d016e 0x144401f8601040a)) (q (w 0xe2c515885d0a16 0x11b42358b5d01f2 0x11d441488611716 0x15623b0c47f0f8a) (w 0x1b6432783bb0afe 0x80c01f86550c8e 0x3dc42e8a2b0562 0xe2c1c8847101f2))) (q (q (w 0x18042e9850b0a1a 0x10d422685b90b7e 0x20a443088690ec2 0x1f14432847508f6) (w 0x15fe43684e508fe 0x2adc1878737131e 0x30cc43789e3163e 0x219443a832710e6)) (q (w 0x5bc3ac88770042 0x26923acc02110ca 0x16442d283890a4a 0x2e6a3b0c5690aea) (w 0x16e430085a50aea 0x11045a2876109c6 0x21ac6178435089a 0x21cc43a847f0f8a))))) (q (q (q (q (w 0x24c452a86d4931f 0x15d42b483b707ba 0x21b427785270b4a 0x15446098877131e) (w 0x2194414886110d2 0xc3c43a83270042 0x2bb451e86f113c6 0x44b489c309b6)) (q (w 0x1d66439875910e2 0x11ac1c58bd51261 0x2a9607a8b5a931f 0x24c41db8c351679) (w 0x2194613838b074a 0xc9c23f87c50042 0x25a44e184db0de2 0x21bc2bf88750002))) (q (q (w 0xc9c01088730eb2 0x278c1878ab710ea 0x2aca2bfcb1f0e6e 0xedc3f48759829e) (w 0xe2c40589310342 0x11b42358bef14aa 0x270c26d857f0896 0x219400089690de2)) (q (w 0xc9c23f87c50042 0xdfc2d0400190ea 0x30042b982eb04ca 0x20c0cc402189d6) (w 0x1fa43cf80f1028e 0x6e40d981bb0f8a 0x15ca193c80b0336 0x146a2bfc4a100b2)))) (q (q (q (w 0x18a2559c5230766 0xe9423843238646 0x1aae3558184968b 0x2d6e07b80ef1455) (w 0x4433886b0559 0x45c44b8b8702 0x2e245c580309713 0xc62018c00110ce)) (q (w 0x24b45094b898aaa 0x28945bb4a138fd2 0x6c45b84a258fd2 0x2cea5b8c79f0fd2) (w 0xda2512cb71144a 0x176c2ec8a81050e 0x28922ecc6210c3e 0x16042d245db97ba))) (q (q (w 0x2cee27185b8944b 0x2dc6212841f0e05 0x2dc443885db09c1 0x443386310d96) (w 0xe041d8823c8bb7 0xee61c083b896ef 0x16f25c5c0d917ad 0xedc2504b9d886a)) (q (w 0xfcc1c28b9a97ab 0x4270886697bb 0x304e1f98b9a97ff 0x219c38183850bb6) (w 0x109c51f4c278002 0x2e6c2ba8b7110e2 0xe0400088670bb6 0xa242d44c27984e)))))))) (q (q (q (q (q (q (q (w 0x261e5bf89869867 0x15d43148331174d 0x2ec2ed8427147e 0x21c45ff819b184e) (w 0x600088670062 0x2fd2018cb8b0925 0xffc036819901e2 0x127c25083b707ba)) (q (w 0x6e43f487c5028e 0x2bb44e3819b0366 0x15ac11a83188bb7 0x217c42e8575055e) (w 0x1cb41ae83610cc2 0x198658f89d91016 0x1a5e34186970125 0x21dc51fc72d1695))) (q (q (w 0x2fd607f8b44974f 0xe745ffc0ff08e1 0x309e1ee8b1b1456 0xf7458d83b31585) (w 0x1284337847107a2 0x1f1457a80f5185e 0x202c43581b9064e 0x219c00083f9174e)) (q (w 0x2e9e1158612864f 0x16b42f982671312 0x162c541853b0c52 0x16f42a08ac8985f) (w 0x127c56f84350712 0xc6c19b87e89593 0x2f445648121028e 0x278c58f830f13b2)))) (q (q (q (w 0xd8442f885d055e 0x4405886b06ba 0xe2449d8c229593 0x15a42f8833107a2) (w 0x21ac2c58a830c52 0x2b7c2268c269277 0x309e435849f0942 0x217415783370635)) (q (w 0x30e61ae836110be 0x193461ec2b30b79 0x2b3c02286e70b9a 0xe744988401186e) (w 0x217c23884350716 0x55c07f8b5d0976 0x2bd40a380170fd2 0x1b2c49d84db184e))) (q (q (w 0x18c418789c71386 0x13bc4f18aed12d2 0x20a4430886b1592 0x2194405887307f2) (w 0x92a564c0010aa2 0xf7413081b3169a 0x162c31485690ad6 0x202c2ed8ac8969b)) (q (w 0x6cc26d45db90ca 0x219c2ed83269593 0x167c2d6432790ca 0x12840f9822507de) (w 0xd840178af5042a 0x167e29d85190a36 0x12e42edcbc70a6d 0x137411083af096a))))) (q (q (q (q (w 0x270c2d285a709b6 0x2f1e5768969147a 0xabc18d8bad0b7d 0xd741b0885f10ba) (w 0x276461fc80b0e5a 0x13944f18b1f061e 0x2d9c26d4c4190da 0xb925b3c4bd0676)) (q (w 0x187442e85b30402 0x1cb41b08c3f0a36 0x28f42d285251016 0x196418789d913ea) (w 0x15dc4f18b1f15da 0x42cf886f10e2 0x21bc62088771016 0x13a4432887310ee))) (q (q (w 0xbc10a459f864e 0x1cb61ae8af68b67 0x128421a83b71525 0x16cc28c4a93893e) (w 0x2e242dd45b38a36 0x188c31485cd0662 0x14ec43885a50aea 0x2d0442f85b30a4a)) (q (w 0x28f41ae83610e5a 0x2c7c576830f13b2 0x2bde000887313c6 0x4840a38c390fd1) (w 0xc3c4ec87371526 0x21b427289e3163e 0x21bc274887315ee 0xc9c405859f10ca)))) (q (q (q (w 0x25a44e18ac8864f 0x2b261cd84708b3f 0x14ec5b684611585 0x184c17985b295ef) (w 0x10ba179c51b1682 0x2e262d6822b17da 0xe142fa849b0ac2 0x2b0c3098af70702)) (q (w 0x21ac29d82f316da 0x1dda57bc00107f2 0x16942ba856907a2 0x21ac17985250a82) (w 0x16e430c8b7c97db 0x144c2d2846b086a 0x28f44f1830f0a4a 0x138c4b489c315da))) (q (q (w 0x30e43378ac29873 0x21cc000886b17da 0x21c45768a3d10ee 0x15a257bc86715ee) (w 0x15141c44bed8b1a 0x30c4435866f1586 0xac43234c3989de 0x186442e89f70b7a)) (q (w 0x137426d810308ee 0x10d42268a551456 0x30ec23584710f8a 0xe2c1c8838d00ee) (w 0xedc1ee893107fe 0x169451285750ad2 0x21ac3378ac30a4a 0x21cc414886110d2)))))) (q (q (q (q (q (w 0x13bc61c887110ee 0x28f44e18af710da 0x2bb44b4830f138e 0xc9c433800113c6) (w 0x164125461990ca 0x15a42b98595144b 0x26962a089a48b2b 0x28ac1cd844d08d5)) (q (w 0x21ac1e883dd0712 0x28961958a2495ef 0x30e61c085451585 0xc7261fc33906d5) (w 0xac2904c41824e 0xe245a283a50a82 0x2bde43583d115ee 0x290c621c2d71311))) (q (q (w 0x17343138611045e 0x2bdc3b084e30b72 0x21cc435898f086a 0x1d86617887117a2) (w 0x2bde2c98a430c51 0xc3c4e38a3d0ec1 0x1d8600089e315da 0x24ea617c5910711)) (q (w 0x2f14306493b969a 0x11dc2ab85250a0e 0x10d452a84dd09b6 0x30ec23584710f8a) (w 0xf741fd838b071a 0x15444308869076e 0x2bdc51285728aaf 0xebc4978b28944b)))) (q (q (q (w 0x1b9c37186d30e82 0x11c41c5879d186e 0x61426d80d908ba 0x128409081ad09ba) (w 0x154443088690aae 0x271c4f1830f0c2e 0x270c32e8aed147a 0x1b2c49d887112d2)) (q (w 0x13bc00088650c62 0x219c439876110da 0x155e30c8865064e 0x2f6230ccc1f1845) (w 0x184c28d85b30882 0x1b8e29d8b411586 0x218443481ad178d 0x176a373c5050bfe))) (q (q (w 0x52c24f45db8442 0x28ac497c44d0ec3 0x1b9a49dcc3507a6 0x21ac37188710aee) (w 0xdb2371c00110ee 0x13a437146e78672 0x118458146e390de 0x2b0c3068385169b)) (q (w 0x1dc3234bc790d6 0x2f664b78b330166 0x684004893b0fd1 0x17544fb8bd914aa) (w 0x3642dc85bf07ce 0x19bc23884350712 0xe2c1c8838d08d6 0x30e45e385250a16))))) (q (q (q (q (w 0x20a4430886910d6 0x139443b800107f2 0x21b44f1830f156e 0x21bc43988670dc6) (w 0x175c15485ba978f 0x21a434d86570476 0x175430d45d79052 0x14ac2eb86d9096a)) (q (w 0x156c2d285a7049e 0x15dc1e183bb1652 0x218443488711432 0x25c43be874b09ca) (w 0x2c7c39b89e3061e 0x1b8c4368bc710de 0x219c432887310ee 0xbca2eac557064e))) (q (q (w 0x2b2c28545d78a76 0x11c421a838b0b72 0x48459980d908da 0xc3c55b80011526) (w 0x139458f873713c6 0x175c34dc86d035a 0x310442f46e38002 0x15541a783490fd2)) (q (w 0x17cc19885b91312 0x15d431186290b9a 0x155629285430b4a 0xac11382f70429) (w 0xbca565c4710a3e 0x1d2c4c784350aaa 0xc3c4b486f112e2 0x21c458f89d913c6)))) (q (q (q (w 0x21bc27485d50dc6 0x21cc43283270aae 0x21cc34d800110ce 0x155c437832710ce) (w 0x183a179c8650baa 0x2c92193c5f305fe 0xd1c313455587a2 0x289425045578be6)) (q (w 0x15142d288708bab 0x71c509460f8a4a 0x2b0a34dc19b0382 0x1e7a371c381076a) (w 0x1b8c3818421065a 0x1a6c405819b10d6 0x21dc2708b7110e2 0x8ea196c00105e6))) (q (q (w 0x1a6e32786938d26 0x2d1413084ef0ae1 0x55c57a818d06a2 0x17cc5d2816707a2) (w 0x2b7c31186290f3e 0x13840cd85910842 0xbcc432832d0002 0x2e940c68c26865b)) (q (w 0x1c0c213879f135e 0x13840cd83f9065a 0x2e92196c2f310ca 0xfbc3cf84a1031e) (w 0x2194270819b0842 0xc3c2dc457185e6 0x21b4272898f93c6 0x183430985cd1596))))))) (q (q (q (q (q (w 0x2c0c1da83b1086a 0x21bc27485710e06 0x443983f9065a 0x2542179c86505e6) (w 0x149428c432d80ea 0x1f1421a8bee8ae3 0x28fc27181b90b7e 0xc3c40586610e5a)) (q (w 0x12ac439866193c6 0x2df443b886705e6 0x21dc25589710e2a 0x6124a8c2f310ce) (w 0xbfc30840318062 0x28965a089889427 0x28fe2c9834f0c51 0x2b2e313822f17ed))) (q (q (w 0xe2436085910ea5 0x14840dc839b12e2 0x184c18382270f8a 0x2b2c2f989890a86) (w 0x12b45e887e9147e 0x6e45fe475390d6 0x25c438a84db0336 0x254400082f30ea6)) (q (w 0xc044c4475390ce 0x16942928613064e 0x16b257ac5750b26 0x2df62c58547174e) (w 0x7ac1648a6f0b75 0x1f140dc828106d6 0x1b5c2928613060e 0x2ca42d385a510ba)))) (q (q (q (w 0x2184434857515ea 0x2df4438821b1052 0xc1c01c811c94df 0x202c3e2879f01ea) (w 0x66c0d681b90376 0x29bc314833106d6 0x2b2c2e685f31312 0x129c25687e9147e)) (q (w 0x254400088670952 0x19644b8874b0d82 0x21cc17989e3061e 0xa6a537c75310da) (w 0x162c565c56907de 0x2e961838c0895eb 0x184c2f98ba79312 0x164c2d285250c1a))) (q (q (w 0x11f45e64bc78aea 0x1f141f3892b08ee 0x16940c5838904b2 0x21ac29285490b52) (w 0x1d2c30b886110d2 0x136c0cd8b5f0002 0x62e17989710e2a 0x26240c58ba50c25)) (q (w 0x17c44b8871509b6 0x152a0c5c0010be6 0x1fa2495c4ef1766 0x62c2cf8ba5947e) (w 0x13bc57a88710aa2 0xbcc53783f9090e 0x62e43389510ea6 0x62c306822f1255))))) (q (w 0x2bd443884db178e 0x25c438a874b14de 0x219c4a8875309de 0xbcc243800107f2) (w 0x317 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116988373690204239),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,76171292834334579537559726),(24,856740948849987863269226045466),(56,1012658830855501803807421095942),(71,113810124980367),(73,1342130966025822218),(86,13289054361),(93,133605763907758),(98,1094503916161794222),(133,115460399128714),(134,1139544311555596466),(164,707150362641645626),(166,1134987379708313724),(175,981886983952629915),(176,125359426797775),(183,16309248174),(192,139104530219221),(197,73148683065301691192295503),(234,80273610948643),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,194620672491619),(259,1324087979945549830),(260,1324114368224616454),(266,819750800968704134),(267,1035927981128999046),(268,1035927981531652230),(279,16712106153),(285,1342104577746755594),(286,133055538430150),(292,86441664446133808216096785),(293,837765199746654346),(294,1053944578930204810),(333,8707921672962785788108),(337,16616688732438838669006218255830958086),(342,132506453811412),(346,11289668611578937106450),(347,11289920815357093109778),(354,837769598330101906),(359,15385107008019447037972),(373,1094505017351143598),(374,1099011914909294775),(377,8929007828385638596687),(390,136351858475160),(391,3449203),(401,139104060137627),(402,100953866267527502365319242),(403,1139547610493149365),(406,316941062728620048182270935057),(446,14794739153262386675778),(457,1468216364308684806),(458,1468229558448218118),(476,133056410894537),(480,2028466290842674116885172300431366),(483,2028463814962558657141726528421898),(484,12175328513094859710474),(485,86444616258517399339532314),(513,232756606401022273084432007182),(537,131956429463696),(542,1522266157712302098),(543,1522279351851835410),(620,126457931743432),(623,139104530301141),(627,194621209395299),(628,16242262243),(630,15705358563),(631,16242229475),(632,14698586314),(647,13208413754460270542886),(666,13282160193960348811304),(667,13282196222757367775272),(668,13282196226605859799080),(677,1080992019110232232),(678,74962293209726508034556072),(679,1117024664621220008),(682,1139539913509396685),(683,139104932552885),(696,127008761233513),(703,1058470171944501387),(706,14610325769466728251436),(707,2515288693821595292415957181939756),(708,13429788193594314162220),(714,71032730754029767500349595),(718,1080994218401956012),(720,1135039063399170220),(729,8560329705972183711912),(737,576512434652135494),(746,9335110971468977619118),(747,1121528813870399662),(748,4237577170420660731499775367793933014593404962),(749,2434149150677748508063339809095729),(751,13724918087124272185396),(752,13724936101522781667380),(753,13724936103172250435636),(763,1135043461982863540),(764,1117027414004367540),(765,1135041812513849524),(766,1135043461982617780),(775,111230362932543817203581036),(780,11807001704440171331616),(792,28992077918),(803,14351864145614343323654),(804,38690238436166247409057884),(805,14499438098204019736582),(806,14647012050793696149510),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,3023169),(814,3514655),(815,3547451),(816,4766797098682052293617119696486430),(820,3481873),(821,3186967),(823,14698586286),(825,3318043),(826,3383583),(830,2271889873848535090615370251567138),(831,9335137999114055860430),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(835,14499591248083033849922),(836,3187043),(837,120410416038027),(838,3186983),(841,1751932143837470730),(842,4103511361706986564570592505292030714340507714),(843,262473513392650549699564290058),(845,247605539200120032794440384522),(847,3186995),(850,3187015),(851,136905574195437),(853,316941969976585239749042847766),(856,3547447),(857,2914900833214291722257),(858,4722789854223926706202),(859,3039547),(860,15503868111),(861,114852675792889122835365948),(863,711649014735487006),(869,3547457),(870,95663618760731),(871,2028448957264014187361744988487686),(872,3219787),(873,14647165200672710262850),(874,1228871),(875,14942313105852063088706),(876,15052993570294320398402),(877,3318099),(879,1035908187906162790),(881,1135044011537236169),(882,1089951383434608754),(883,11806492736649853009952),(884,3383631),(887,4722929496601049923644),(888,3514703),(890,3187027),(892,1080944184179867760),(897,1013422079767593088),(898,2842911),(899,3039579),(900,9335174029561348923596),(903,2515266406971510306941989988876316),(905,702641815480746012),(910,1098995421160906905),(911,238052857839648),(913,1116972981198831736),(916,100616991907901),(917,4722789871818260496410),(918,95668182868019),(922,3383659),(923,3416427),(924,35063092006408789468790858),(925,3481963),(927,76473265796096880548749403),(932,1053922586415644778),(934,13651153631026661179442),(936,238047958810646),(938,3023201),(940,1094495119531548811),(941,3416435),(942,1950091627960090666),(944,120410617389203),(949,13577587343758350753895),(951,38690238458685894813352028),(952,15200693644017011581016),(953,563003285842427935),(955,1026941125255561390),(956,8929287106547042967691),(957,563003285842886688),(959,136904768413865),(960,16644423809),(961,1062945177692184691),(963,576514084926357535),(964,837771247731761298),(965,594281947437473454887313047612),(966,76171477315282266889027794),(967,14295441555),(968,136355549806721),(969,129758144512205),(974,12322848430735546228806),(993,684627416971264024),(1011,16912859265),(1028,1414199006430904346),(1045,10551947470165694996502),(1047,819735405792378934),(1049,837749804301860922),(1051,927821796849270862),(1053,981864992377716826),(1055,8264852994036614611039),(1057,125903880405126),(1059,11806699922029626261617),(1061,100957333674376439056121928),(1063,8412526043962317013138),(1065,1441222253462421533),(1067,783712103176822811),(1069,1135006073687965820),(1172,16309248198),(1174,95667176218673),(1175,14698127507),(1176,1504255607157899334),(1177,196819561537603),(1178,196819561537571),(1179,113813011112078),(1180,1720391),(1181,986401030014214278),(1182,3383655),(1183,2629919),(1184,11843233051280771596310),(1185,9150621011627119288416),(1186,576512433376854048),(1187,1292603465826435104),(1188,9150666047626010296409),(1189,12765709902292852490266),(1190,708176663915671796788658708502),(1191,6420237140058287759494),(1193,3449209),(1194,3088705),(1195,1445725857251229800),(1196,1441214009541132305),(1197,8264979067335235330075),(1198,1094503917638443206),(1199,13909421545661928243232),(1200,10551974509357457203214),(1201,8486484160886587252763),(1202,38689205292352794718846998),(1203,13023824671998182866958),(1204,28723642462),(1205,23287824478),(1206,38689094571355955815202833),(1207,4722789838828884639758),(1208,27717009502),(1209,25301090398),(1210,38690090862208706373009430),(1211,38689795678274733222936646),(1212,576514084926357536),(1213,23690477662),(1214,576514084926324768),(1215,4722929494952654913584),(1216,576522881959002206),(1217,3383611),(1218,2028448957264014187371642338213922),(1219,96723400198198910075469856),(1220,98967724851368),(1221,3481959),(1222,1914086473058533414),(1223,4722888963654916227154),(1224,129207314825423),(1225,74962256293719262832951494),(1226,8966176068551625236614),(1227,125358554341521),(1228,3547423),(1229,576512433041326102),(1230,1080949679992578107),(1231,96722109052218387995254816),(1232,13288808583),(1233,86441664500191847218667534),(1234,136904701657289),(1235,123159933337695),(1236,123154966257695),(1237,226507985649696),(1238,125358554308808),(1239,1646742),(1240,8892366596800853368966),(1241,20106703344301110340738612848971055138),(1242,139104596893867),(1243,2629947),(1244,4612122900030191648799),(1245,2028478672963555933725056765018140),(1246,1139547611231568050),(1247,1139543212648317130),(1248,113813010628743),(1249,3514721),(1250,2892097),(1251,3481935),(1252,138549069357086),(1253,123155906568222),(1254,123155503915032),(1255,594280738511653838059383537734),(1256,1715941830799261728),(1257,1008886590141939808),(1258,3383643),(1259,2892123),(1260,3416379),(1261,2580767),(1262,123157785616442),(1263,16913268865),(1264,123159933100122),(1265,28186771550),(1266,120410416455834),(1267,3383607),(1268,544999332492312608),(1269,2629943),(1270,176475307556886),(1271,157783609884694),(1272,2072805),(1273,2547999),(1274,3416445),(1275,14315123807345938333762),(1276,120406859243667),(1277,139104933011640),(1278,950373334385877134),(1279,14698070163),(1280,130307430449352),(1281,1139547611231699122),(1282,1094504467595583658),(1283,13466573562360965169186),(1284,3416411),(1285,136350046101534),(1286,1139547611097473208),(1287,139104933011688),(1288,2744607),(1289,136905573720245),(1290,16711983288),(1291,16644833409),(1292,594281947437473454887581499466),(1293,113261375897695),(1294,120410617798795),(1295,138548934582331),(1296,36574175471427285135130649),(1297,1089973374874959933),(1298,9187519004478174249132),(1299,1117012564959494239),(1300,1117005967889727583),(1301,95667310641286),(1302,1035951070201561183),(1303,8633787858466026315806),(1304,8929278060856559296542),(1305,8634085096041432768608),(1306,73148646171804746002489439),(1307,125909115060319),(1308,8265123215508995563547),(1309,226507515887648),(1310,3481969),(1311,139103992914077),(1312,9298167939323382202461),(1313,129206173802669),(1314,138554573168812),(1315,128657491845258),(1316,3383667),(1317,209465555517472),(1318,4722929496600915443744),(1319,4722875446806169649184),(1320,3039601),(1321,3039543),(1322,783709357552181281),(1323,3505147113872768081946),(1324,1135044011537268948),(1325,2028404384168011861222355525255174),(1326,13872528070710057959509),(1327,61479147849322818512665291973406031938),(1328,9298275992726473170974),(1329,203963098349590),(1330,4280162592937524740118),(1331,67707926288481080732336224),(1332,175934545068064),(1333,1085492868750631116),(1334,129207784136843),(1336,1058466322848465038),(1337,1400683263504826418),(1338,72846488503903778604712080),(1339,13872528070709923864664),(1340,1139543212648317098),(1341,123159128031327),(1342,1058469071358771295),(1343,16980476021),(1344,20771479616325677961960456857401491490),(1345,139104597450987),(1346,34760122461037210319953946),(1347,1008893188150911000),(1348,1008906382693097526),(1349,13651108582383788974135),(1350,111830102944390724457275474),(1351,284760364695188693122531115025),(1352,4722636729087212912662),(1353,916185046192895401651203825762),(1354,123156980547679),(1355,16980082805),(1356,120410617634963),(1357,1053965468711075935),(1358,16980476085),(1359,11585073225236054728730),(1360,16980541549),(1361,66195662330929307807113371),(1362,783710457936224289),(1363,9298086821201158496334),(1364,1058466323049865370),(1365,139104932765884),(1366,131953073455153),(1367,114852675792884724251983932),(1368,13893181590),(1369,127008761258150),(1370,13577380167729594327088),(1371,3449191),(1372,127007486197902),(1373,14094131347),(1374,1080963428250878096),(1375,115462613680263),(1376,125358554308758),(1377,9298280542513307353300),(1378,14094557387),(1379,15100797079),(1380,15503794326),(1381,1062978719844090062),(1382,833265998635532440),(1383,9187577558973267345608),(1384,1914089222441615402),(1385,109411771653769707727052827),(1386,1135039063265132746),(1387,16980475965),(1388,1139544862251368652),(1389,139104664518837),(1390,16309248150),(1391,129207314784410),(1392,4722875449005192904736),(1393,783695061149261857),(1394,16309248205),(1395,13577587343758820515948),(1396,16309248202),(1397,1094498968359362743),(1398,28455207006),(1399,309513421755047010233657466894),(1400,4722929499351238295640),(1401,4722803383716721393696),(1402,9335137998015014060238),(1403,139103993151661),(1404,563003285842837578),(1405,127558852616358),(1406,15503794342),(1407,1099011915513651410),(1408,1292566082363932698),(1409,1053962723422486732),(1410,28411786127989469291397134),(1411,175930249314333),(1412,1080987619922919581),(1413,7505387856700126030729720984199195),(1414,2596457946921700691196017059119164),(1415,13356005721448725102666),(1416,4722789853673566847002),(1417,11326598117525976858630),(1418,856686849419560108616812060701),(1419,86441664356061815668711446),(1420,120410281820299),(1421,68916557171886655438127242),(1422,11584825526706189361181),(1423,27918336094),(1424,287236849347507371761057022026),(1425,11806699912682703560736),(1426,1139539913509281994),(1427,1139539913509298381),(1428,13577380161132188983369),(1429,783713203090890769),(1430,1414162721943052317),(1431,95667176087585),(1432,576512434652135438),(1433,4722789838828884672534),(1434,13208413754460270772294),(1435,38689094571355955815170065),(1436,133605831123122),(1437,1666456664482406482),(1438,95667981393953),(1439,136905573720243),(1440,136904701657257),(1441,133606166667471),(1442,15503376519),(1443,1121523315976364201),(1444,38689094625413994817773590),(1445,70375052902432),(1446,9039958558841304105164),(1447,62480003920864786923007733964240257054),(1448,4722789854223926640666),(1449,25569525854),(1450,4722929496601989464156),(1451,238052656283677),(1452,1657395039200706577),(1453,95667780509834),(1454,1720455),(1455,576514084926357592),(1456,4722929486155689451608),(1457,4722911482203815641191),(1458,932356186828890247),(1459,316950432973853928302009647133),(1460,123617277192007761833295906),(1461,134156727894229),(1462,136905574195431),(1463,86444616281004057234194446),(1464,132506252066944),(1465,139104933011692),(1466,52594102900876092815622158),(1467,16242131145),(1468,129207314825421),(1469,14094090311),(1470,1139547611097555113),(1471,1441290977570365472),(1472,104575551798932479471476767),(1473,1121529914053157077),(1474,76171477315286115515252910),(1475,7302553858654636807934968194465862),(1476,40047780596158938140739508685124305070),(1477,679959),(1478,9334903777290224918555),(1479,3514715),(1480,15033811073),(1481,13614273655873389068320),(1482,1914100217960824880),(1483,282280555201983913344918634514),(1484,70375052804128),(1485,1139547061408858324),(1486,1666447868389384242),(1487,13355960682703672369226),(1488,14698496027),(1489,1878060425422848074),(1490,1139539910019358748),(1491,75262458377061540641382433),(1492,1622099),(1493,14698102867),(1494,14697521179),(1495,157788509012000),(1496,71633577741663380926431324),(1498,139102516830396),(1499,76171182140359338062610634),(1500,5571493222691782254618),(1501,86444616281004057234194454),(1502,76171182131347190535807180),(1503,1622039),(1504,8080619755874579914785),(1505,4612231017759880208416),(1506,1666466560019808338),(1508,13577380167729594327144),(1509,76473450479738995181469900),(1511,2271899778577775247328590166507564),(1512,1139547610694721710),(1513,139104932954325),(1514,14698102859),(1515,1228883),(1517,4722929484504072847392),(1518,139104865894605),(1519,576522881690107936),(1520,38689574254288856049926223),(1521,680007),(1522,940887022852971741893685379105),(1523,31608697288275768628423763933222192532570883244066),(1524,7383693401798483610300883088785451),(1525,901329760961728956335557017674),(1526,1085496717980836042),(1527,14094164121),(1528,9335115446472711331867),(1529,1666456664415027250),(1530,15503450247),(1532,856725842479827993193997885522),(1533,57494040027610030316928122996459798619),(1535,13288857735),(1536,1094504467595583690),(1537,503678057627796674783938580335646133010491),(1538,1139544310682984601),(1539,1630361895557636173),(1540,95667712958497),(1541,1441222256012787737),(1542,15385161086953331720284),(1543,38690238458685345057456220),(1544,4807512968336621043403290703544412),(1545,1139547061408661709),(1546,945851589527871521),(1547,132506655146185),(1548,6420223634207812018310),(1549,134156727894099),(1550,783718705347633303),(1551,175933739761696),(1552,15503401095),(1553,132506990485680),(1554,13288857753),(1556,623996742166823858302160109778),(1557,720663361889706126),(1558,111838108835827811588194388),(1559,9335119983616638746824),(1560,1085496717980950733),(1561,1657395039200673809),(1562,986399380746772614),(1563,827043686533885362014251483206),(1564,9298280542513911333065),(1566,13651113095329265180691),(1567,1441222257891827744),(1569,851282046076944552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167e1c083850e05 0x1c0c28983f30f25 0x8f44358ac30766 0x62c000859f090e) (w 0x2e4c2d4475385e6 0x152c0fa85fa8f27 0x2dc43a9892b959e 0x21ac561823d0766)) (q (w 0x167c00082f3090e 0x66c53447538316 0x1c0c2c884e10c52 0x121c4b886c116ee) (w 0x62e0c5875305e6 0x28642bb85b10c91 0x12ac5f083bf10e2 0x16c6437887305e6))) (q (q (w 0xe34023857d0d9d 0x142c2af85590722 0x16c429d886d09ca 0x2e3c55b87371296) (w 0x278c58f84370876 0x21844348be112d2 0xefc43980011052 0x149417984ab10de)) (q (w 0x15dc5c488708b63 0x17342fa861b0aea 0x18343098381070a 0x21ac4b8877d1586) (w 0x12ac437800107f2 0x219c43b85b105e6 0xd3c4c445b18316 0x1fa43148649869a)))) (q (q (q (w 0xeac5f34753895a 0x16942ba875316be 0x14ec2a188711262 0x441488610a0a) (w 0x14942d88867077e 0x2e3c37889710e96 0xbcc0c5886f12d2 0x10ec32a495190e6)) (q (w 0x1b6442f8c030472 0x21a425484a70e7e 0x15d42af882910c2 0x2ea45f04a698ab2) (w 0xe2c1c8838d14d2 0x254443684e50a16 0x2e3c55b830f0e6e 0x21cc4b489e3163e))) (q (q (w 0xbcc0c5886f077e 0x254629285b110ce 0x176a512c5991449 0x24c42d385a5075a) (w 0x21a42ba8a2510e2 0x176e28285ff10c2 0xe2c3a982270a3d 0x184c2f985db1262)) (q (w 0x147e25384a90c1a 0x21741818c0b0f89 0x17342dd8311055e 0x1cfc42f860d0c26) (w 0x13942ac855f0aea 0xc3c39b851f10da 0x2c7c360874b0de2 0x21cc4b8896913c6))))) (q (q (q (q (w 0x62c43783bf09d2 0x42d8886705e6 0x1bc4192451f92a2 0x21bc1df84e912d2) (w 0xc964a882f30316 0x19cc5c686cd027d 0x217c11d8699065e 0x17342dd82a1062e)) (q (w 0x8d412a80470c1a 0x12542ac855f0242 0x2e3c18787370876 0x25a44f18b1f17c2) (w 0x147c192886d09ca 0x21cc00085b112a2 0xbcc0c5886f077e 0xc5e2bb8980827f))) (q (q (w 0x170c192c38b0479 0x21bc1df813f0b3e 0x4fe17984870316 0x62e06c81011775) (w 0x18b2179c4ad1749 0x1d6c58f451f8c92 0x3141d9846e8b63 0x176e2f48a128b87)) (q (w 0x1f140dc87291499 0x2d042d946738606 0x189c32487e88d9b 0x9b43134729895a) (w 0x1d563aa84da8ea7 0x2cf24a8c5750c49 0xdec29b49818c92 0x3840c2437b8bbe)))) (q (q (q (w 0x28961f8849a9427 0x2fea537cb6110cd 0x2f242d2886f0aea 0x25a4438874b171e) (w 0xfe4292853b12e2 0x219c255813f0002 0x2e5c1d583fa967b 0x15f44a58457016a)) (q (w 0x2fec43783bf17c2 0x18342e6861b0aea 0x25a43be86f1171e 0xfe4430886912e2) (w 0x12ac000813f0b5e 0x29be59e8a6f10ce 0x21bc2768c1b17c1 0xbc44cd885c967b))) (q (q (w 0x17242e182a101b2 0xc1460442f1827e 0x5dc42b45c39312 0x290c120826310be) (w 0x170c131c1210ade 0x124c24883b710af 0x15d40cd82f1086a 0x2f2430784db10de)) (q (w 0x219c25588710a96 0x2e3c4b8874b0e2a 0x149443b8a6f12d2 0xbc6000822f0c22) (w 0xedc26d819b10ad 0xbac21a84930922 0xbc42a28b3d018a 0x409f8611045e)))))) (q (q (q (q (q (w 0x25c438a88670956 0x21dc5378969171e 0x16a41b384da85e3 0x10d42e08bf88c1f) (w 0x136242fc0c510af 0x217c4378be1086a 0x15d430788710a8a 0xbc42e6861b0c3e)) (q (w 0x12ac000813f07f2 0x1df43a5871510ce 0x29bc4b48b8f12e2 0x215a178c8770a4a) (w 0x21bc2ba8969171e 0x1df42e6861b0aee 0x4fc43384ab12e2 0x2dc058899a8c1f))) (q (q (w 0x2e9a42bc457172e 0x124c24883b704c6 0x183c06283a910ae 0x21bc0cd867310ba) (w 0x2d7c2bb858109b6 0x2e3c2d7886110d2 0x15d430985e912d2 0xbc430685cd0c36)) (q (w 0x12ac0008715027e 0x21dc4b8877d10ce 0x217c571861884c7 0x2e5a307c13f0956) (w 0x135c1fd84570756 0x2f842be894b016a 0x21c4307886f077e 0x186c30f857504c6)))) (q (q (q (w 0x2e3c178860d0b9a 0x1b0438a877d0de2 0x2184434897112d2 0x12ac000813f0b5e) (w 0x2192131c86710ee 0x98e09f826302de 0xbc624d83ef1605 0x136c2d2898112a1)) (q (w 0x18922bec7150e96 0x170c4c0860f8b32 0x189c1368c428b87 0x1794117861116e6) (w 0x6000813f04c6 0x211a131c4eb1349 0x25c436084e1084e 0x21c409f80010176))) (q (q (w 0x1462000c00116e2 0x12c1e340bb873e 0x1b40478b6e827f 0x1866132824a878f) (w 0xa2e14586810d39 0x19ce1c085f1159d 0x102a34ec20510b9 0x2d6c1db88478102)) (q (w 0x8f4238843315f2 0x1ae41cf853b086a 0xe2242bc48710ce 0x6b4330485f88c2) (w 0x21cc4b8871509b6 0x1212330c87710ce 0xe4c22a86a50dfa 0x8c1c583ab047a))))) (q (q (q (q (w 0x139437ec50d0a16 0x218c292885710da 0x1f1424385ff10e6 0x18342e68be490af) (w 0x198442b886e92a3 0x254426b89e3156e 0x1c5426d81b910ee 0x219c00089710efa)) (q (w 0xe7c5e8823c8cc3 0xe242028b2490af 0x170a4a8cb77047a 0x17c43398611045e) (w 0x21ac42b84ef12a2 0x11c460e85228b87 0x215e1cf80bb0a86 0x16ec0d6872d1015))) (q (q (w 0x1bf4292860d0b9a 0x13a442b886d09ca 0x17fc43985c310de 0x198443181b90f8a) (w 0x2adc18784d709b6 0x121c4b889e30e2a 0x28aa2e1c8670002 0x253a043c0870102)) (q (w 0x102c2b68027011e 0x10d42228491076e 0x15a22b6c46b08e2 0x2754330c56d080a) (w 0x443184db0e2a 0x1c5c2ba8c0c8dfb 0xd4237ec4db0dfa 0xb2c2f1471785ae)))) (q (q (q (w 0x136a396c5b90b7e 0x1e7c40581ab12ce 0x102c0368087032e 0x364000886307ae) (w 0x1c540dc84da929f 0x13a442b89710f8a 0xe7c2268471129e 0x215e00088630d72)) (q (w 0x195a4b3c4611321 0x1c241c44981850e 0x219442b88669313 0x1b8c3bb48578b86) (w 0x15a42ea83f310d6 0xac432a477787ae 0x1b842df885d007e 0xe4c21a80f914aa))) (q (q (w 0xeac011846b08e2 0x2184285850d0716 0x2a945eb4a6f9052 0x149430685cd0b72) (w 0x135c0dc87c514de 0x1c5455b830f09b6 0x21bc272897113c6 0x219400088630eee)) (q (w 0x2f4c1c4477790e6 0x15f64b8857c954b 0x215c43684ef0eed 0x2e6a2e1c8670b86) (w 0x2c823bbc3890b22 0x102c1db85610f06 0x10cc22284e3010e 0xee421a823d1326))))))) (q (q (q (q (q (q (w 0x21d443586b9073e 0x4431886510e6 0x295423847838b86 0x15d42b4840507b6) (w 0x443184db0b4a 0x2bb451e89691386 0x1e0c43684ef0a4e 0x170c43a886710e2)) (q (w 0xc3c59d856c8f07 0x25a44f18c11171e 0x21dc2e7800110c6 0x10d420e84611506) (w 0xe7c35c83b9047a 0x21cc432800110c6 0xe041cb823c8adb 0x1bf62e786fc90af))) (q (q (w 0x1bf443b858b0cc1 0x6ec26d871513aa 0x1074207879f0712 0x21ac2b684ef10ae) (w 0x2194000886310ea 0x170c433878310e6 0x11c4226894e8adb 0x4431839f0d72)) (q (w 0x149c5d885688cc3 0x173c330886d09de 0x218c1eb887510e6 0x175237ec8710002) (w 0x1bf443b866109de 0x219c000886307ae 0x219a37ec56d0b86 0x303c43b46618cc2)))) (q (q (q (w 0x13bc2b485750b16 0x21cc2e188750cc2 0x4431856d07ae 0x21c219456d8dfa) (w 0xe7c35c823d088a 0x11c45ad87c4810f 0xf3c5f6444588fe 0x6ec5f880308cc3)) (q (w 0x180c2e78877169e 0x443180bb0a4a 0x266435889d512a6 0x135c39087150e32) (w 0x2194439887510ce 0x264c20e879f0b56 0x2ec1da85c3073e 0x4431856d09d2))) (q (q (w 0x2460c403190d6 0x11fc22284710f8a 0x1c6622086b88dfb 0xed44c9840f0712) (w 0x148c11486fd0062 0x219c435839f0176 0x15b427485c310ea 0x2caa018c00110c6)) (q (w 0x107421a879f17de 0x149c30088710b72 0x136c23f87c514de 0x1394000886309ae) (w 0xc3c55b89710e2a 0x21cc43a886d13c6 0x1a1c36e478390de 0x15b40188782929f))))) (q (q (q (q (w 0x2602018c5c310ce 0x80c286456d8502 0xe5c06245c38a5e 0x31422483888f07) (w 0x21ac1d183991456 0x29565af88669303 0x195c399876906f5 0x16942d3822104ae)) (q (w 0xf3c600437b859a 0x98c0c082eb0712 0x1832131c4eb10d6 0xf5c0104a6f8a26) (w 0x25741da899295c7 0x2c861cf886b09d6 0x2be21bdc37b0c35 0x25742a080c5086a))) (q (q (w 0xf3c1ed88651302 0x21dc0108ae3076e 0x1d2c3be837a8043 0x21bc2bb878b12e2) (w 0x16bc41488690042 0x21d443b850510e2 0x11b2010c00110c6 0x1712062c44f01fa)) (q (w 0x11aa1bdc4430bce 0x21ac4cb43cf8f06 0x110c26d8b2f0f07 0x219c0008863079e) (w 0x179c56749818062 0x25ee4bd898095c7 0x1d9429582570d09 0xb342ef85a50b4e)))) (q (q (q (w 0x1d2c3be861b08be 0x21bc2bb89710f16 0x21dc010886d12f6 0x16bc433882910d2) (w 0x8652a88710062 0x8bc30685250af9 0x842f2887110ce 0x202a010c8750062)) (q (w 0xe7c23880f50f0e 0x4431847f0f8a 0x1dac0dd87548afb 0xf3c22187830f3e) (w 0xe4a1e7c00110c6 0x154c4e7850d0046 0x1b7460a84350922 0x136c2d285790d0e))) (q (q (w 0x21b4293886110d2 0x25c43a5871510e2 0x278c55b8969171e 0x21b41e7886f0002) (w 0x1f14438847b08ea 0x5bc432857d08fe 0xc44338a550042 0xc62078a6a8043)) (q (w 0x25e21e7c44f08d9 0x219c20e879f0376 0x86010800110c6 0x21ac35c84430061) (w 0x6ec20e879e8aa7 0x1d5616982c48afb 0x18223b5c2d30c4d 0x1a8415a478392e6)))))) (q (q (q (q (q (w 0x156c594813e8d43 0x2bb450c8737147a 0x218443484e5163e 0x21bc43885770002) (w 0x1e1e29d80ba827f 0x1bf23c5c95f0c05 0xe7c05d85230a7e 0x13bc2ca8bbc8dfb)) (q (w 0xe842058027168a 0xf5c2508c3502a2 0xac49d83888b2b 0x19bc2388523076a) (w 0x4fc436839f0176 0x12d4435859509d2 0x219425e87e90972 0x219c01088770956))) (q (q (w 0x4fe439800110c6 0x219a2cac3a30815 0x20a64b8871509ba 0x1bf63c386fd10e9) (w 0x2194435866f0061 0x218c43380210956 0x4fe09f88770002 0x2afa49dc2390abd)) (q (w 0x52c4058a2b1772 0x287424f8121028e 0x218c25e87e90896 0x12ac432813f0002) (w 0x257e433802110ee 0x1ae2228c4510ec1 0x1d861cf84710186 0x16b44b9c2250a41)))) (q (q (q (w 0x162c31486490a7e 0x25ee23086b88c93 0x92a4c0c4350d71 0x1cfc2b4856b07b6) (w 0x1112179c58b05e6 0x2f44205887507b6 0xe7c11e8649010e 0x11ec34a408790ce)) (q (w 0x21d45e88950888b 0x21c44b8874b088a 0x21c43684ef05e6 0x2184434886b0aa2) (w 0x12b43f484a70c2e 0x218c010886710ca 0xbdc30840878002 0x264c114802b042a))) (q (q (w 0x1bf411e847108c2 0x1ae41dc85230a32 0x1a72179c86b073e 0x122c2368a690316) (w 0x17342dc84350912 0x21d429283af0c1a 0x219c4e7850b0a22 0x1974272895f0042)) (q (w 0x1d6c39b8969171e 0x21b44f18ab7163e 0x149c5d4872c8317 0x1d9c1c980230a1a) (w 0xeac4fb86d70d4a 0x21a4438818b0716 0x12a44af861710c2 0x44338021094e))))) (q (q (q (q (w 0x2adc58f875b09ca 0x147a0c5c86d13c6 0xbde2f8822f0d4e 0x12340c4807314d1) (w 0x36407a83cb1016 0x11ec23f87c508e2 0x1e7c1c482f710ea 0x21ac20e840f082a)) (q (w 0x139443284ad0fd2 0x12245f542f790de 0x1d145c386010b72 0x142c1d786d70e62) (w 0x62c2d182f70716 0x2e3c39b875b156e 0x25a458f89e30cba 0x13a4179886d09ca))) (q (q (w 0x21a4414808710de 0x185c000886310c2 0x21cc25384a912be 0x21e433802110ca) (w 0x2e6a0c5c5cd0b79 0x184a179c3850b2e 0xf2e2a182f7860e 0x14c51580271689)) (q (w 0xf5c22684a10816 0x4431839f1322 0x28ac029840a888b 0xe2401583cd13ca) (w 0xed4337876108e2 0x111427480bb0a46 0x218c043886b073e 0x54c40544458002)))) (q (q (q (w 0x1b409083c7030e 0x218c1eb85d4878f 0x13bc4af80870002 0x2874085451f888a) (w 0xec450086228217 0x12642dc840b0b9a 0x21ac337810b086a 0x139439b8a93078e)) (q (w 0x197458f875b12be 0x21b428f886f12d2 0x218c0438873088a 0x98c59040878002) (w 0x188c0f9859c8217 0x2ec17e85c1042a 0xe2400483b515fa 0x98e22183ef07ca))) (q (q (w 0x102c036819716e9 0x1ae423880d904c6 0x21c085886b073e 0x42e000886312be) (w 0x98e2f2822f0e51 0x218c04385530215 0x1734302410b8002 0x1d2c2d285750c46)) (q (w 0x149c4f1897112a6 0xc4436895f10e2 0x11fc08587c5180a 0x218c435826310ea) (w 0x1fa4043895f0002 0x219c0108865095a 0x5bc043410b9052 0x111c5e040878216)))))))) (q (q (q (q (q (q (q (w 0x1e7c20884170712 0x1fa409f808710d6 0x21940008863097a 0x8443388770956) (w 0x42e43380870376 0x6b4405839f1849 0x219c04381b90f8a 0x21d209fc00110c6)) (q (w 0x21c4435867314ee 0x254c04384d510da 0x104420b838913c6 0x840858867027e) (w 0x2cbc435800110c6 0x218c2be8867010e 0x8643380870002 0x27a2043c3d91455))) (q (q (w 0x25c43b8410b8b9e 0x21ac2cf8160827f 0x6010800110c6 0x38458240218fce) (w 0x4321887082df 0xf1e2f6862484c7 0xab42f885ab0c45 0x1bc439e444590d6)) (q (w 0x17c4222860c8a3f 0x98c3c0886b055a 0x60008b910042 0x10942f886a71549) (w 0x264a010c2ad083e 0x30c0ef426389d6 0xe8423844458056 0xcdc38f87208aa7)))) (q (q (q (w 0x50e0a1882e8afb 0x12922eac5771111 0x102622684730812 0x102a239c4eb0ae5) (w 0x192655f83a10932 0x19be29885331501 0x1faa0a1c1450285 0x196c55a469d8362)) (q (w 0x4c409a86548dfb 0x1cf619f836a8e53 0x1cfe09981370ca5 0x20ba3a2c33306d5) (w 0x3444280130022 0x1e0613985208ee3 0x126a3cfc0910815 0x146a3f3c4a1018e))) (q (q (w 0xce408548298416 0x1dc6442877090d3 0x21b613382690c51 0x21be60084eb176d) (w 0x21c615d85e90b8d 0x5cc0ba826b00d5 0x4a4267818690eb 0x25462268aba90ef)) (q (w 0x28023a8c0d90ea1 0x29ea4afc569135e 0x9f413d49cf8aa6 0x269c27883889433) (w 0x110453d8ac5146e 0x105c4d38a370712 0x20fa208ca7b0822 0x2a4a52ac0fd0206))))) (q (q (q (q (w 0x127a534c7370eb6 0x29de226895192a2 0x20fc23680bf0949 0x29ec23583a1134e) (w 0x2a064d38a7b143a 0x2a041ec8951107d 0x29ec23583a1134e 0x2a0615785ba92a3)) (q (w 0x1692495c92b1585 0x24454a4a5194a2 0x29ec51b80309527 0x2afe4d389510882) (w 0x1d5c590c6cb12b1 0x6ec1448ab5164b 0x9c4e74b2b8c5e 0x1e645958816939f))) (q (q (w 0x2a6c41088270822 0xe5c5004abf957e 0x29f453d8569146e 0xfcc5358a449657) (w 0x13bc2b4857304ca 0x29ec51b844b0882 0x29ea535ca7d134e 0x2afc53589a71322)) (q (w 0x15441f4a6b8a0a 0x2cac4af840b004e 0x112c22084ef0ae6 0x28dc53e849b089a) (w 0x20fa4afc9a714f6 0x273e20589cf1526 0x2a4e4d3844d14f6 0x17342dc8a5305d1)))) (q (q (q (w 0x85c13d4abf8c1a 0x2cbe1a881f304ce 0x2e6c314835f0be6 0x53c54a83f30c46) (w 0x128402c805302b6 0xe841cb883f0712 0x141453d8a371526 0x1104225844d14d6)) (q (w 0x1b0c4ac4a93934e 0x2a6c20a882114d2 0x257c2258a351046 0x6dc24c850514d6) (w 0xf6441f89a1150e 0x11041c48397089a 0x29ec54983cd146e 0x205c2088799134e))) (q (q (w 0x1ae440e441192a2 0x273a4afca7b0822 0x29ec208881d073e 0x273e4d3895f089a) (w 0x13a41c484451565 0x273c53e83cd07b2 0x257c225844108e2 0x20741cf89a7146e)) (q (w 0x11c2208ca7b0822 0x126a4afc46b088a 0xd6c54a49cf879a 0x7cc147854c94d3) (w 0x20fc02984a094d7 0x2a1e238840b004e 0x29ec4d38951089a 0x149456189429527)))))) (q (q (q (q (q (w 0x18bc30b857712ee 0x25442258441146e 0x28b420884cb134e 0x2a541af8a889587) (w 0x1d8c32f831b055e 0x18a42e683310b72 0x112c47684350c46 0x104426589a712a2)) (q (w 0x56c44c8ac311e2 0x2a6c51a84a10242 0x28b4277883f1656 0x2a4c1c5839f0742) (w 0x29ec20783f311d6 0x11041c4844b089a 0x132c51b89a712a2 0xe5c543483f8822))) (q (q (w 0x25442268a7b107e 0x298c2df483f934e 0x10d45348899055e 0x295454480d911da) (w 0x2bf45168a3508e2 0xf341c4839712be 0x29ec1ec8a370882 0x254422584110996)) (q (w 0x104641f8a7d134e 0x10ba41fcb0f11e1 0x18bc548495187de 0x78a516c337134f) (w 0xb541624a358182 0x29562e585c5146f 0x172a4f6c9ed06d5 0xb542e54a638896)))) (q (q (q (w 0x172a534c44b0b8a 0x29a62258a69058a 0x1bf614486fd0dcd 0x27b253dc3e30939) (w 0xd8c20849ed8c5e 0x148c114821494fb 0xe7c2384a878a32 0x2a4653e88649513)) (q (w 0x2a4e19b81b106d9 0x219a4acc1b512b1 0x29f4548ca91098e 0x299e0aa8a66952b) (w 0x219a4d3c2af134d 0xed43094a9b94fa 0x15cc30c85689587 0x132453e88628c33))) (q (q (w 0x3ec3e14b2b9536 0x2cf61cf85229677 0x1042047c08f0821 0x23c5954197832e) (w 0x23c0a98408811f 0x65c2088b2b152a 0x1b940d98a84811f 0x20cc38981e514d2)) (q (w 0x19244314197905e 0x2a6c2648a7d032e 0x51c090835d06c2 0x23c54a819902aa) (w 0x55425041978822 0x102607f8a2b07b2 0xe22252c9fd0949 0x102443146498736))))) (q (q (q (q (w 0x2a5453e8411032e 0x6620cbca9b0992 0x23c0cb815301f6 0x2a1a047ca950822) (w 0x63c2084197873e 0x13942dc4409811e 0x2a5635b85bc93fb 0x253e1b8894f0725)) (q (w 0x129254dc75b0b79 0x29f4548840907b2 0x29f407d80ff1456 0xabc17244a58822) (w 0x128422680869457 0x131c2a9886508da 0x102453e84a510ce 0x13fc05d88f4810f))) (q (q (w 0x13d452d440989fa 0xecc23844a586ee 0x21e0438b2a90cf 0x184411782d70611) (w 0x10440c9808694fb 0x2ed424f4087811e 0x64e29d851a811f 0x28b2208c4e1010d)) (q (w 0x13942dd4a2d855e 0x164c1a486249523 0x1e2416884ff109e 0x324308822f0c1a) (w 0x2cae2f285c70b8a 0xfc62b583f10ae5 0x225440981270fe1 0x208409387fe969f)))) (q (q (q (w 0x163c2b54b5b9146 0x15ac1ad82ea96bf 0xb4442787890482 0x183427f822f0c22) (w 0x9062e385c50192 0xbae31c86431241 0x90630683b50481 0x16925b0c6350b49)) (q (w 0x1d743184b6f8c82 0x194c34c475d8672 0x34372423b8476 0x20ca5b8c9010022) (w 0x4c44e8011001a 0x3400886be96eb 0x2dde40d80131036 0x6c425989d1155d))) (q (q (w 0x13ac29149d18686 0x2e26275851a970f 0x15aa3a9c7530c45 0x17da5c6c23f0b26) (w 0x12b440245f78c52 0x11fc3e74b918956 0x12b43f64b9391be 0x162c2d64ba59132)) (q (w 0x2ec61df83fa974f 0x2e443f984bd11c1 0x2a9e55388ca9767 0x1eda5dbc5cf122d) (w 0x221a5dcc7bb0b9e 0x2ecc5204bbb89ca 0x2ece2bb881e9483 0x2f062368b5d0209))))))) (q (q (q (q (q (q (w 0x2f1e21084270711 0x2f36149828f16ed 0x12825e8c23f16bd 0x2f661ee8bd7829e) (w 0x193a5f2c385085d 0x25ec0184be78d4a 0x162c56d8a8292f7 0x2fae29d85ac95b7)) (q (w 0x1664611828f1015 0x2c0ae849e97db 0x9ec02b809b07c2 0x9845af8a430a2a) (w 0x99c2d6834f0692 0x29ac230841f0c52 0x202c31182ad0be2 0x2cc2521c81b0b32))) (q (q (w 0x257a535c4cd077e 0xfec13d805f0716 0x25a453586f100da 0x57c1ef84cd077e) (w 0x290c40f8b03102a 0x188c23085f11416 0x9ac13082ad083e 0x202c4098349069e)) (q (w 0x206c2cc862904ce 0x205c3228b4a80bf 0x6c4198805f010e 0x18a41a787e30f32) (w 0x25ec2a6405f8b32 0x206c2078aa50c46 0x12b42be84da87bf 0x7cc1ef805e8a9b)))) (q (q (q (w 0x16645f6862904ce 0x19140d9854c80bf 0x127c02d815c87bf 0x1efc3c7854d8936) (w 0x16b4292878b08fe 0x188c23085cd104a 0x19141ef8815154a 0x21c40b83890366)) (q (w 0x1f8c02f842b0846 0xd241a78267101e 0x166440d8bed0c52 0x17cc1a3862480bf) (w 0xf7e18785be868f 0x7422bec5f30c19 0x16c42dd478b8696 0x2ea44c745b19462))) (q (q (w 0x20741c48a310762 0x19142d6851b0b2e 0x13a41568087102e 0x17c4113822b1046) (w 0x8bc30985cd0bca 0x155c5bb854716fa 0xabc2d8497b9036 0xc0428d880d103a)) (q (w 0x2df430984e9044e 0x179441185cd0a8e 0x21c322897b101e 0x8ba2d8c22f09a6) (w 0x206c156897b8be2 0x189a2d8c5b1102e 0x1892521c5f305ae 0x290c30846258b16))))) (q (q (q (q (w 0x16c45bb8b318be6 0x2ea62f986228b63 0x12525f6c3bf1029 0x10a41c44bef877e) (w 0x8f400583a697e3 0x18d418b4bf788a6 0x2fe61a68626862f 0x15841208b3f0b8d)) (q (w 0x13ac176824097f7 0x2ff6255881485db 0x82c162800f0c31 0x26545bb820d841a) (w 0x13ac2e285cb0bd2 0x30265a08b769807 0x5e2605c5430a35 0x146a606c7e30662))) (q (q (w 0x26545bb853f041a 0x30042b9886f04ca 0x304236420d89d6 0xf82608c0c9181f) (w 0xe9435f4c1587de 0x304602e8c111833 0xe9460dc44f0d7d 0x17460885cb183b)) (q (w 0x303c60c4c1189d6 0xe2459c83dd088e 0x206c60883f10736 0x12cc6064c0f89d6) (w 0x25c43be861b0c3a 0x209c2e684650c66 0x16c22181810b8a 0x20541f084cd00a2)))) (q (q (q (w 0x15d41cd8389181e 0x206c608856b07e2 0x20941cf881309d6 0x17142f7820c8c37) (w 0xe1459c84430302 0x91c405420d89d6 0x3036275861b0ae6 0x30741068c2f0f19)) (q (w 0x3004275881b074a 0x8361cd8c0d0c36 0x150c28d802f1805 0x13ac600826516ee) (w 0xe241f883ef041a 0x8342f485e71036 0xbe60e839b09d6 0x186e2e382b90481))) (q (q (w 0x2cfc1624c0389d6 0x13ac2e285c70192 0x2cfc15f8240967f 0x13ac01785c71806) (w 0x26d4502402f841a 0xae45a38b770b26 0x13ac2f28b2b0b8e 0x15ac5fd8572857f)) (q (w 0x13ac106802f0486 0x2acc1778612936b 0x26d42f383890a82 0x2d1c5bb824307e2) (w 0x834017881b0572 0xd6c36642ef89d6 0x26541f883890a82 0x206c2f385e9058a)))))) (q (q (q (q (q (w 0xbc007800909d6 0xbbc12082ef041a 0x1922177c20d09d6 0xbbc59c881b07e2) (w 0x90c60446cd89d6 0xbbc2e385e90d9a 0xbe275820d005e 0x8362c6853d0711)) (q (w 0x8342a7837f10dd 0x171c59c85e90bda 0x30045438b770572 0x2402e82470486) (w 0x13ac29182291036 0x1afa15cc02f12ba 0x171c12580c90426 0xbbe2f488710b8a))) (q (q (w 0xaec35f82130495 0xaee2e285c70192 0x1e3440582131835 0xbbc15d85ef0bda) (w 0x13ac291881b03f2 0x202a15cc2b9005e 0x8a415c8b77047e 0xbc4ae84eb0a46)) (q (w 0xaee3b485e08573 0x162c177c3b50a9d 0x25742918229057e 0x13ac15c856b005e) (w 0x8441ad82c4857f 0x17f42e3880b03f2 0x148c114854f0702 0x16840fc802f12ba)))) (q (q (q (w 0xae42b582bf07e2 0xdec1c4421189d6 0x257440d82110a82 0x13ac15c83f1005e) (w 0x2ddc2f78b6a8423 0x206c1088b5f041a 0xbc4ae85230452 0x84627582b90ad6)) (q (w 0x8345bb82bd1671 0x148c114881b16be 0xae42b5802f12ba 0x98a106c21109d6) (w 0xe22131c3810bce 0x164c131878d0a82 0x32415e85c516ee 0x257429182291036))) (q (q (w 0xae41f8856b005e 0x846106821109d6 0x98e5bb85930bf9 0x98c0fc85ed0b41) (w 0x171c59c83890a82 0x15ac1f8820d0422 0x257429182290572 0xbe40d84eb005e)) (q (w 0xd5a106c2fd08e1 0x2bb2108c35503f2 0x1efa131c4e5131a 0xe1421842b988fe) (w 0xecc26c42bf8702 0xbe451b435588d6 0x110c23685c50182 0xbc41143579672))))) (q (q (q (q (w 0x6760ce8a1286f7 0xece28184ff0c19 0x17be1ac8361101d 0x26a43cc81bb102d) (w 0x1e362c886288d9b 0x15ba438c1270fd5 0x47a4c6c3ef07e6 0x6540b8499581a2)) (q (w 0x3444ca811705ae 0x3b4078882e832b 0x18e437340ed81e6 0x1b9e2678b8081e7) (w 0x213a4cac6351569 0x18cc35d484f8026 0x26a631a8aae8d77 0x2c523bcc4fd0ef1))) (q (q (w 0x134412449b5899a 0x268e26789a28493 0x1cf2509c3831871 0x7742524a378c66) (w 0x2abe32084da894b 0x19ca55ac375172d 0x19045e44673870e 0x1bf632186fc962b)) (q (w 0x28b211dc1d90475 0x6f40ca4a2d835e 0x6f63198af0832b 0x1e4a526c6391499) (w 0x13dc33747938c6a 0x1cf631c873c8cdf 0x27424d9c4f71365 0x190459449d18c86)))) (q (q (q (w 0x2abe2648aae95e3 0x2d9a594c4cd17c1 0x18e45ed4b2b8c6e 0x1d7631c875c967f) (w 0x1a524e8c28913a1 0x199c03d46958c76 0x22745ba46678c9a 0x2ce42fe85c6968f)) (q (w 0x24005815c8bfb 0x2dae1a18a4c96cf 0x13942864b759152 0x2e5e1eb84a09703) (w 0x26162bd85791309 0x159402e82650499 0x13fc28085ac9793 0x146c559854e97b7))) (q (q (w 0x244c29389269567 0x15a402e824a97c3 0x24435f4bfb8ad6 0xfc42d04c03812a) (w 0x149c4914c098ad6 0xd443134c0d921e 0x440098722981f 0x157a608c905001a)) (q (w 0x11842364c19877e 0x307605f81049837 0x17de2cc85f70c1d 0x241448085cf1211) (w 0x4400981e4984f 0x77a617c4fd001a 0x11842fd41df8026 0x24842e7891c8bf7))))))))) (q (q (q (q (q (q (q (q (w 0x30e6128869a986b 0x181235ec6850d79 0x2542ca4c3b8a4e 0x31062258b5c8b2b) (w 0x48e09281230ca9 0x1282092c0df0ca9 0x28f44ca415182a2 0x3024134856a9887)) (q (w 0x18cc5a986ba988b 0x208c017881e96a7 0x311e15782e6805f 0x293a624c3630f89) (w 0x18bc0d883430512 0x2cee07f8b3a949f 0x1f5400880130f85 0xc7a625c7d5001a))) (q (q (w 0x126c0908435152a 0x343a44a958942 0x313647c80130022 0x313e009800d03c1) (w 0x4c008800d106d 0x49c3f94c519186 0x31560c389a318a7 0x315e45f83bf11a1)) (q (w 0x11b2629c13918a5 0x18f44bc4c5981b2 0x4c00689d298b7 0x13c0354c5d8022) (w 0x25f262fc17b02ea 0x4e43f14c618c7a 0x133c4094c63825e 0x4a43f64c65899a)))) (q (q (q (w 0x68c0d387aa98cf 0x31764728c5c8347 0x44009800d0dbd 0x4c5b84c6991ea) (w 0x31ae225849e96e3 0x2bb2201c4d10805 0x28d42364c6d8c6a 0x31c60d2836a98df)) (q (w 0xc6418d80470125 0xfde1fb85a098e7 0x31d607780f703c1 0x31de4ef85f3142d) (w 0x247a14ec22b0539 0xb1263cc6430c7e 0xc1c6284c7b801e 0x18e43104c7d860a))) (q (q (w 0x320625a86d698ff 0x1b625b4c33f16d1 0x15ca641c4b9096a 0x11ec26e4c8587ba) (w 0x320625c8c80990f 0x255a644c01f0411 0x1a3410449578b9a 0xfb42c34c8b8c9e)) (q (w 0x323639d855a8b0f 0x1f9a647c4ab09b5 0x292452f4c9187ae 0x324e22b843e94bf) (w 0x302a64ac1350c8d 0x1a0c2c24c0b8416 0x1a0e18286108b0b 0x31b62bb8c8d18d9))))) (q (q (q (q (w 0x325e26581ad1695 0x16fa64cc19b09c1 0xf442b74c9b887a 0x6a437e4c9d8b1a) (w 0x323e31a8c8e993f 0x9ea650c0e70c8d 0x32961008ca3846a 0x132c09c84ab0d55)) (q (w 0x14fc5d34ca78c6e 0x32ae2cc86289953 0x1382656c06d1945 0x17941174caf8396) (w 0x178e22d85e29963 0x28aa659c68d0c9d 0x17345ce4cb58402 0x32de2e68a82973b))) (q (q (w 0x1ad265cc5e50c4d 0x260c54f4cbb855e 0x18ec61d4cbd8d82 0x14441d68538997f) (w 0x4c464a43ad8a1a 0x328229cc64f0a23 0x1a240ff4c9581ca 0x1b6c21e4ca18c9e)) (q (w 0x330e2f880309983 0x178e2dd85e30b7d 0x195c344876903fe 0x174c2dd4cc58c9e) (w 0x331e39281eb03fe 0x169a664c5eb0c4d 0x138212dc25704b6 0x117c15d4ccb8382)))) (q (q (q (w 0x191464b42bb8cae 0x1a1c37f8484992f 0x97c134856e890b 0x1bfe2118bf084d3) (w 0x17825f8cc311549 0x1786302860908be 0x1622304ca070b11 0x17cc31343eb87d6)) (q (w 0x188c2f882ac940f 0x333e0e784e0999b 0x2012621cc430d8d 0xada400c8010b9e) (w 0x12ac46f4b139626 0x19c40a04cd1924e 0x2cc58941418c9a 0xa141b7464d83b6))) (q (q (w 0xd1635e83448ce3 0x1e40a046bd8592 0x15243094b1380ee 0x99c5f545498712) (w 0x150c2904cd384da 0x1bbe25586ee99ab 0x1a0a627c011189d 0x24045b846838be6)) (q (w 0x335e1ee856e96e3 0x2e605c846501ad 0x1ea206bc3bf1295 0x209a4a5c7bb0956) (w 0xd0c4904bfd97fa 0x4a446d4cd98ffe 0x191c3a04cdb8ffe 0x337e469870e99bb)))))) (q (q (q (q (q (w 0x12de25d84b70db1 0x21da25dc53b0c25 0x12a44bc4ce18cba 0x19e033817699c7) (w 0x213a672cb691905 0x4e443c4ce785aa 0x1a6034817299d3 0x5d2033c34f00cd)) (q (w 0x20da675c0d1069a 0x3aa676c14f0296 0x34408c40eb8cda 0xdc41b984028cdb) (w 0x6cc0dd879699df 0x33ce069811e99e3 0x4400680130e25 0xd3c1a68b4699eb))) (q (q (w 0xc14183885a99ef 0x3400986f899f3 0x9ac0b94cfb8022 0x1e1430f426b86a6) (w 0x4ec09e86528f0b 0xe2c2b88b6e827b 0x152633985488ae3 0x125a4dac4ad1369)) (q (w 0x313a67ec137078a 0x26d43f6425f84be 0x30ec45349b59142 0x209a67fc89f1146) (w 0x2c5a680c8a91346 0x6e43df4d038342 0x3441d4d05835a 0x33ea009c0130022)))) (q (q (q (w 0x23540094cfb91fa 0x1f2423f88a68027 0x6ac0db87be9a0f 0x1e640d38794836f) (w 0x1c145f741b7836e 0xf5c30c4d09830e 0x213e4278a029a17 0x23825fdc58b17f5)) (q (w 0x4e44704d019a02 0x1940bc4d0d9152 0x211e1ed884680cb 0x8f2687c2ef0175) (w 0x34461cf86b908c2 0x77e008800d03bd 0x18a42fc859b1699 0x2e9444b4b4d8c4e))) (q (q (w 0x17e660d85f89a27 0x1fb460dc129112d 0x2ede2bb8bb69a2b 0x345e58b882b0fe5) (w 0x15ca68cc57716a9 0x1fe467a4d1b83c2 0x9be13783f699eb 0x300a05cc2df0171)) (q (w 0x3d459d4097812e 0xfde1a58cf685bf 0x30ca59dc4cd1761 0x132c6814bb18c86) (w 0x30ce2678cfc9807 0x323a264c4c9190d 0xe0c3714c87898e 0x17de0fc85f68707))))) (q (q (q (q (w 0x30e234dc1d90d35 0x13e45e746e383b2 0x161627c8584979f 0x13822c3c4f90b0d) (w 0x22b466f4c398392 0x182627c8608991f 0x1aaa4d8cbdb1361 0x76c15144cb8996)) (q (w 0x1aae0fd86fe8547 0x25b2377c6370ddd 0x190c2ec496d89a2 0x132631e84c88bb3) (w 0x2b6231ec4cd17dd 0x18fc5cc4bef8bd6 0x25fe31a897e9733 0x32aa263c4c70ddd))) (q (q (w 0xe045f246ef869e 0x9961328c4e97cb 0xc62655c57711d1 0x9b46044cdf84aa) (w 0x1a8600386a099ef 0x14362868023129d 0x343a67ec38b177d 0x2ee05d8b3d0452)) (q (w 0x2052114c33b1639 0xb3a19dcc6318a6 0x78460440cd819a 0x3f607e89fe963b) (w 0x2604c1b90f91 0x28dc2b64d0386be 0x32161238c849a1f 0x5c268ec4430b91)))) (q (q (q (w 0x6b43f141718392 0x6b44094d1f8366 0x348e4d783a69a43 0x1afa692c1ad1039) (w 0x7742df4d27835a 0x9842fb4d2983b6 0x261a5fdcbfb14f2 0x1daa4c3c9710d82)) (q (w 0xd8c00042d585aa 0x317e0e98c5e8ed7 0x34ae0dd81b90f29 0x3062389c1b30e25) (w 0x6b440d4d2d89ca 0x303e3a98c0e9a5f 0xe2449583f30c51 0x22f2698c087055a))) (q (q (w 0x3196632881509a2 0x40c2a94d3386c2 0x206c26888c29a6b 0x207426888c49a6f) (w 0x34ee0d287cc9a73 0x34d469ec35f1435 0x208426888c89a6b 0x34d61b08d349a7f)) (q (w 0x350646b84cf1039 0x350e47084cf104d 0x351640d84cf11a9 0x172a5bacb750fd9) (w 0x112c236844b05f2 0x1afc26888369a8f 0x209c26888ce9a93 0x35361ee849a9a97))))))) (q (q (q (q (q (q (w 0x351c27680c503ca 0x2082062cd350896 0x202a6a3c8db099e 0x3472405c865099e) (w 0x149c5ef4d1d8bd6 0x35461af880a9a9f 0x353a6a9c0c50202 0x133c44b4d4f8c5e)) (q (w 0x355e221846c9aab 0x354c6a28d5982c2 0x172a6a9c087018a 0x354a160c2c1089e) (w 0x3160628d3306c2 0x126a699c15b0941 0x5842208ac5958a 0x35246adc0871aa7))) (q (q (w 0x210e07e8d351086 0x357646c84cf103d 0x582421c8431aa1 0x27c450e8d518882) (w 0x9b45a64d5f810e 0x11045cd859d03f2 0x2d365ee859d9606 0x440a7834f00c9)) (q (w 0xc9c3bf81d101aa 0x53c0e84065801e 0xed44c483d30942 0x19cc2708bc700ca) (w 0x21c4f880f9169a 0x2d3606288431abe 0x11c22cecc130b39 0x34d46af8b4d1a46)))) (q (q (q (w 0x327c44e4b4d9086 0x23f440d88f91212 0x21c20d81610f5e 0x2874250844102b6) (w 0x56e42183d9169a 0x232a40dc3d30935 0x28c42728bdd89a2 0x16943a58735161e)) (q (w 0x231a39ac62f0aee 0x208a609c81f09a2 0x10d44fe4bdd97ba 0xedc3a5849b1492) (w 0x149c2e787350b4a 0x2f7460985770c5e 0x327e22084d88e6b 0x1cd451483831256))) (q (q (w 0x352c69f8d391a6e 0x56c0628b4d0e6b 0x314277857e82b7 0x56e421815b07ba) (w 0x66c20d892d1a9d 0xd7c6a38d4109c2 0x56c513808718ca 0x18140da8bb8969b)) (q (w 0x348e293862f1a9e 0x348c30282891771 0x208a691c5270c5e 0x5826afc8dd099e) (w 0x184a6b0c0870ce6 0xe2c4bb852505ea 0x15dc230846d08d6 0x2b3c6b08d431256))))) (q (q (q (q (w 0x18bc6ae84e5169a 0x215c6a28d471a82 0x3140ad8d5f18ca 0x15cc123880a85eb) (w 0x56c63282f507b6 0x31606284ef1086 0x18bc2bb8a5113f9 0xbd61c1843082b7)) (q (w 0x21a062c3610189 0x17ba421c0c50832 0x2c622f7c3591aaa 0xf4c699497782aa) (w 0x2d3664f82ac94a3 0x10944218d3718ca 0x3161b08087018a 0x1d844af81e51679))) (q (q (w 0x113454c4843873e 0x203a699ca511a92 0x2c0a6aac89509a2 0x1334432481b9036) (w 0x13443cc44cd90c6 0x353458148658f4e 0x110407e8d491a9b 0x107c69b8c650712)) (q (w 0x34d40438419084a 0x21c38c81609a6b 0x1c6606285050812 0x66c29085250f25) (w 0x13842f782fd125a 0x351c6a1847106be 0x31469a839f0e32 0xbf60438d3d0836)))) (q (q (q (w 0x2b822f7c7191a79 0x189c49685750662 0x34440cd835f0c46 0x18bc2f78d4709c2) (w 0x34f420d8d35018a 0x58217ec08705fa 0x17be28284091686 0xbf40438d3d018a)) (q (w 0x134443e40c586c2 0x29ea17ec0c5101a 0x1872268c00f017e 0x264a38cc62f1496) (w 0x34dc1bf8d33074a 0x34fc37e8c12925b 0x11045e38865055a 0x66c0438d3705e2))) (q (q (w 0x16f435b8a9e9327 0x18a409085cd0662 0xfbc1f984a10c46 0x1ade15789a50712) (w 0x12841988121153d 0x292e1bf83ef1a62 0xe244d780d9188d 0x1d8c358865f1496)) (q (w 0x1adc69c84e50b7e 0x13844c98d4b0b3a 0x304c17e8bdd055e 0x1104156843509d2) (w 0x1ade69b808705e2 0xe241cd83b50a31 0x34dc04382ad125a 0xe940158522925b)))))) (q (q (q (q (q (w 0x24b417a8d33168a 0xab427486170e6a 0x34dc1788441178e 0x1cd635b8d55010e) (w 0xfbc1f983230941 0xc8e69b89a50712 0x3dc18380370235 0xd2405c81d1001a)) (q (w 0x34c456784a10696 0xab41bf83ef1a66 0x21c69b84e1178e 0x2c843b140378aae) (w 0xed430685cd13fa 0xc8c69c80370712 0x352c270859d0336 0x2f7435b8d550e6a))) (q (q (w 0x34fc21a84e91826 0x11045e38865055a 0xde0438d3705e2 0x127c6a680bf1a91) (w 0x11045ae846d0647 0x34dc043841f055a 0x11b45bc83228d6f 0x8d42b7432396ba)) (q (w 0x1cd61f783f3152a 0xe243b18751135d 0x173c15787350e9a 0x35541ad8a1a8ea3) (w 0x2f745148751125b 0xc8c220843505fa 0x2a3a4c9cd37006e 0xcac5a28d5501b2)))) (q (q (q (w 0x24ac2b7805903c2 0xe0c1f783f315be 0x2f1c432899305ea 0x34fc191844d0882) (w 0x21c270819b0d6e 0xdc17e8bdd1a6e 0x77465042f58c2e 0xa0c27b85270ba6)) (q (w 0x16942de85bf0442 0x1aa451e875b0b4e 0x26bc06c8c470d5a 0x28a45cd87770aea) (w 0x2f1c43285510c5e 0xbf415780871a6e 0x29fc39a428397ba 0x1734539432b87e6))) (q (q (w 0xed406c860d188e 0xa0c1958389135e 0x34fc17e8bdd055e 0xc8c22084350d6e) (w 0xdc69b82f51a96 0xab42ce4037925a 0x254c5bf86048507 0x18bc3ab874f0d96)) (q (w 0xbf6562803685eb 0x23e447a852702b5 0x24244808905184e 0x10d4220816111fa) (w 0x106427480bb05fa 0x5820adc037010e 0x26445de844109fa 0x356a17ec40d0832))))) (q (q (q (q (w 0xdc17e815b0766 0x27c46a9415b810e 0xde043803702b6 0x21fa0adc28917bd) (w 0xbf6062880d099e 0x2ec2bb8b631a81 0x357427484191a8e 0x173c63280870c5e)) (q (w 0xcae01b8d5f144e 0xd6c44b84cf101d 0x210c0488b228b3b 0xe7c238862f004e) (w 0x1812356c19b18ca 0x18bc4af85210a4a 0x138235bcc65073e 0x1adc1ed8ab90d5a))) (q (q (w 0x1d8c52486cb0eda 0x1ae427184350b72 0x289c6af80870176 0x1ade01b8d4718ca) (w 0x133e3d484cf0f31 0x1dd451e85a90512 0x1adc6a085270c0a 0xcac20c841b1a8e)) (q (w 0x21c3178a270b9e 0xdc6a18d5f18ca 0xac08981048657 0x1d8459e84710c22) (w 0x3194062839f1a22 0xabc2ce880a8d6f 0x118423680d914ca 0x350456784e50b9a)))) (q (q (q (w 0x357c6ae84e90d6e 0x35140b0838305fa 0x2ab217ecc65010e 0x2ae42b38bdf1432) (w 0x149428a8105004e 0x11c4308860d0226 0xe7c68887610d6e 0x351c0cd80c50c5e)) (q (w 0x101456a459d98ca 0x13bc567846108d6 0x106c0b082fd0b3a 0xcac1c184e10832) (w 0xdc6a28c65010e 0x24f449c8b3485fb 0x173423086050eda 0x10340b0862f15b2))) (q (q (w 0x35742728d4505fa 0x2ec6a085271abe 0x10646a38a2709d2 0xcae01b8c65010e) (w 0x138419586b71ac1 0x351463284e90832 0xcae01b808705fa 0x210c51e879f15cd)) (q (w 0x2ae435680270d8e 0x11c431185750ac2 0x18bc05d839f1a22 0x138420c8d470836) (w 0x319404382fd0656 0xbd42d246ad806e 0x66c31785690aea 0x350429384ef09c2)))))))) (q (q (q (q (q (q (q (w 0x10646a38a270d5a 0x319404382fd0656 0x1c7c3ab42f5806e 0x189c2ba83310b4a) (w 0x18bc23584610c46 0x149c17a84050336 0x58451386ad1a82 0xbf427084191a8e)) (q (w 0xdc63280871a8a 0xbd42ce8d6085eb 0xcac20c841b09c2 0xdc6328d4505fa) (w 0x2b141784037810e 0xbf601b82f58896 0xdc22589910645 0x106c26742fd85fa))) (q (q (w 0xc8e17e8c65010e 0x18bc270819b02b5 0x289c2938323010e 0x110c35c8d4115c6) (w 0x106420981611a8e 0xdc17e8c651a8a 0x18bc3b74037810e 0xbf60c7803682b7)) (q (w 0x33644f443238942 0xdc0e0819b186a 0xa246a7432b810e 0x223c44387a1099f) (w 0x66c062888b0b3b 0x1ab60438037038e 0x243c3fd8a85113d 0x21c01b81c10336)))) (q (q (q (w 0x13361b184cc8d6f 0x2ee436382891729 0x1c7e31789e906d6 0x1fe41a181af13d1) (w 0x1c7a39ac909184e 0x66c1a189e9176e 0x1d3e0438037038e 0x29742d385d31309)) (q (w 0x28f429985310c0e 0x1b143638bdf12a6 0x241c3dd828912b2 0x249448d88591176) (w 0x66c317832b0e9e 0xcae0438037038e 0x15dc0ff8c2d122d 0x27dc38c86890dea))) (q (q (w 0x1d8627b86010a4e 0x18bc3028bb70b49 0x1d8645a87608edf 0x1dd61448c4312b1) (w 0x20143cb87bd0ffa 0x63424f480b8ffe 0x18045d88bb890cb 0x71c0cd871f0e32)) (q (w 0x11b238fc087006e 0x2c0a432c03710ca 0x1e5a223c385088e 0x17f2496c1af036a) (w 0x2c1a49cc1e303e2 0xd8c01b493d8336 0x245c4e888dc930b 0x20042e78bb9186a))))) (q (q (q (q (w 0x15dc293815a9003 0xd0c66c87fd0ff6 0xf3a0adc801149a 0x56a400c03701f6) (w 0x1ffc49088db0966 0x24e60f289389327 0x1ffc3da81b11325 0x1eec5b587969327)) (q (w 0x200449c49e99772 0x28660f78b1c9273 0x11c250dc35d006d 0x289e01b839b0322) (w 0x187a266c4cd006d 0x28a64908cd9186a 0x30d24f4c9e90f71 0x79450c4a4b899e))) (q (q (w 0x192632489289433 0x24a601b83a117fd 0x18441178acd0b8d 0x7dc1848a1494bb) (w 0x2ec44454a6583fa 0x2b1c2364a738f42 0x29fe5fa803694f7 0x21c547c1c509c1)) (q (w 0x292464d4a95806e 0x20e432a86c10df6 0x4bc096836b115a 0x2a1419b80dd01c6) (w 0x28b631782af145a 0x2e0c566c44309b1 0x17d4184861295ab 0x2b865b68b410a76)))) (q (q (q (w 0x2b9e2f28a7d1971 0x17c453e86a70c59 0x2c7604380c5055a 0x247a485c4cf1215) (w 0x133420d84191326 0x56c48c4993810e 0xa245ef8be10eea 0x18bc496899313d2)) (q (w 0x21c266841b0832 0x17be2f7808682b7 0x2f843ba890b1231 0x242e317828917be) (w 0x21c01b8ac71ab1 0x1eba4f4c4cd125b 0x23e448488fd0eea 0x133420d841913d2))) (q (q (w 0xf408e4775810e 0xc2c07a81c51252 0x24b40fe81f70faa 0x104c20d8037018a) (w 0x1dd62668775010e 0x1ea43dd84b30f2d 0x7044c9815b1216 0x133420d80370336)) (q (w 0x13a405d84e1010e 0x21c26684190eea 0x1e544e887da82b7 0x1ef43f087cf0fb2) (w 0x106401b81c1038a 0x138404384cd0836 0x5820adc08702b6 0x10642068bef13e2)))))) (q (q (q (q (q (w 0x13945164775810e 0x24343ff88a31217 0x31448e888b122a 0x7040cd84cd0832) (w 0x1ada496c087006e 0x235c3fd889f025e 0x1ade04380370382 0x2464401890b114d)) (q (w 0x7040cd8c0d0a4e 0x1adc4968087006e 0x1e5c48587a29327 0x2f7c14487b30f6e) (w 0x106c31786b71326 0xdc0e0819b099a 0x24b42ce892d010e 0x21c266841b018a))) (q (q (w 0x4bc542459d8336 0x1f3c3e387dd0f7a 0x115450d859d0f92 0x10643ba84e90176) (w 0x3140ad8a95099a 0x21c01b81c10336 0x23f426787ae82b7 0x56c0b089050812)) (q (w 0x133420d84190336 0x56e04384e1010e 0x17bc2748363032d 0x13344948037018a) (w 0xa245928994899f 0x118453d80368b3b 0x106420984cf159e 0x56c04383b302c2)))) (q (q (q (w 0xf94205415b899a 0xab422082f0899f 0x1dd6043815b0d6f 0x56c225881b1271) (w 0x37407180708f5f 0xa1411189ed0142 0x1b643988535043e 0x11e430284c10dae)) (q (w 0xcac61a8a290902 0x1b1c4fa89530cd2 0x1f6c49e86c30d8a 0x22dc47d87ff19b2) (w 0x2324445891f109a 0x7040cd862f0eea 0x14140628037038a 0x1c60438a7f0f5e))) (q (q (w 0x71c03886b70f69 0x1c6043803702b6 0x2860ad8c410f5d 0x87e04384251699) (w 0x2dac36084c114bd 0x24f4272848108f2 0x2474486832b186a 0x22dc47d87ff0fb6)) (q (w 0x121c038821f123e 0x7140e0819b02b6 0x1c60508087006e 0x56c03886b71229) (w 0xd8c2d94071810e 0x1bdc61684e511ea 0x1b04240837d1492 0x24f439a84bf0982))))) (q (q (q (q (w 0x309c3fc87d516d6 0x22c448288f91202 0x1c40fb84f309fe 0x7040e280a109d2) (w 0xdc06280870336 0xbc2038c15b090e 0x1042050c15b0896 0x1104432407180e2)) (q (w 0x242449082ad0822 0x1c60ad808700e2 0x229210fc3b108d5 0x88e3db89170dfa) (w 0x16042bb84bf0ec1 0x1d3c38f86bb0a62 0x66c0ad84870ede 0x7140e0880b0686))) (q (q (w 0x168c0438037038e 0x24642ce87b8897f 0x29240cd8223097e 0x254c36189f50d82) (w 0x24f43638a3d0d8a 0x71c0e281c11016 0xd742d18087006e 0x2842088071006e)) (q (w 0xa9419e80cc8447 0x15ec2bc86d90cae 0x28f429986010b4e 0x11e436186c717be) (w 0xcac4ac84810512 0x71c40287e10f76 0x18bc0cd81c1038a 0x246c2d18037010e)))) (q (q (q (w 0x249448388bb10b2 0x249c20880c51122 0x1c603880a10446 0xa0a050c3630e05) (w 0x27c4178844b0882 0x1c60ad808700e2 0x1c60388d5b02b5 0xdc038836310d5)) (q (w 0x10c4570838880e3 0x11b40c6849d07de 0xecc6ad80c509b2 0xdc27081c7152a) (w 0xc8c27040cd810e 0x11041d9838907de 0xbd42748383019a 0x336043807102b6))) (q (q (w 0x88e0438ac7006d 0xc2453f854b0c25 0xb741a881f303de 0x25dc0ab86290c46) (w 0x2b044c484a107e6 0xafc2268223135e 0x71c0668b1d05e2 0x356c54a84e10382)) (q (w 0x31404380710766 0xe22038c15b006e 0x196c1b440cd91fa 0xf74620893882b7) (w 0x88e266807115d2 0x31444587511239 0xa0e0388087055a 0x289c17e8adf0711))))))) (q (q (q (w 0x243a16ec44100e2 0x71c1418d230ea2 0xdac3628953006e 0x10d40cd862f0672) (w 0x21c43282dd0882 0x14242df428380e2 0x247c52782af1456 0x24443dc89231006)) (q (w 0xab416e86ad0506 0x133443284350882 0xdc0e381c10446 0x1b0452489e7010e) (w 0x66c317833906d6 0x97408480a28507 0x14245e782e904fe 0x1bd461681ff1a46))) (q (q (w 0xfb44fb86050d12 0x279c52489530cd2 0x2dd438c84790902 0x42c36086c50d8e) (w 0x22941a18b070b9e 0x226c44987a30fda 0x18bc14188a710f2 0x133424380710aa2)) (w 0x7040cd80c50446 0x28e0438037038e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,981883686357368922),(10,657604719695413264),(16,1139547611097497825),(23,1040418382992457758),(24,132506453704911),(27,1294431),(47,1139543208487010334),(50,2821383227403813891547887805335717634467037323),(51,9334831712004035788945),(52,7563885732483294199953),(56,1917023),(67,1835103),(71,1139531116543705242),(73,1342130966025822218),(75,932341339932188702),(80,1013422079767470208),(81,5111781307296079109801338349543449),(86,13289054361),(92,134700644655253),(93,1117024664487215311),(98,1499231),(102,1080980472493310064),(107,104576695564622343550132250),(117,14462490561363849658374),(118,716156463526002742),(121,1441220604195110944),(126,14698340499),(133,4612231017210124402720),(134,1139544311555596466),(145,123615100178952994481725446),(146,1012654900665982928595003260938),(158,122407096840672632358789126),(159,4722911480553876996184),(160,1825580289944514897476308764278790),(161,6715331001493094449206),(164,707150362641645626),(166,1134987379708313724),(168,120410080764061),(173,202868485750832),(175,981886983952629915),(176,125359426797775),(183,28411786127989469291421710),(184,56825306493165181198278796),(192,139104530219221),(197,1666466560019677234),(201,1121528813870399654),(202,6678437513345541177480),(203,8523413689381267292294),(206,86441664338046867269173273),(209,1008885483583037465),(219,711652313672720417),(222,563016481593081944),(234,80273610948643),(239,1026919682631073959),(240,94018043199622),(241,98416089710726),(242,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,194620672491619),(259,1324087979945549830),(260,1324114368224616454),(262,13289054375),(264,138551150198940),(266,819750800968704134),(267,1035927981128999046),(268,1035927981531652230),(271,1720521),(273,1135043461848350815),(276,11585118260681968443421),(279,16712106153),(285,19949416044135956002979846),(286,133055538430150),(288,9187577560622870315190),(292,10551893412126692425745),(293,837765199746654346),(294,1053944578930204810),(301,1657395039200321581),(303,1026919682966642856),(305,38689869460746878073749542),(306,1067478468093370536),(308,129206173704365),(309,623978908407807981102010941588),(311,138554573168781),(325,277328793864097631546246447120),(333,8707921672962785788108),(334,1080965627274182828),(337,2028404386284037923462673126735878),(342,132506453811412),(346,11289668611578937106450),(347,11289920815357093109778),(348,5829855740962542395422),(349,2515308503280075520234416035397666),(351,131955691208848),(352,133605830877331),(354,837769598330101906),(359,15385107008019447037972),(362,16980025523),(366,8523422703179537850463),(367,87421308977176),(373,16913399937),(374,9187577560622870356153),(375,136355549880488),(377,1139547061408899277),(379,136904768299161),(390,136351858475160),(391,3449203),(395,563012083009781854),(402,133055538430023),(403,1139547610493149365),(406,316941062728620048182270935057),(413,981871590654828571),(418,2515266397298923014271456770277404),(419,1139547610761617589),(426,128108541395150),(427,133605831123130),(445,1058472916629209118),(446,14794739153262386675778),(449,138555177189577),(457,1468216364308684806),(458,1468229558448218118),(470,891425031574052344718489354278),(473,2040037),(476,133056410894537),(480,2028466290842674116885172300431366),(483,1139544312226742453),(484,12175328513094859710474),(485,136904701190297),(487,16308682899),(495,1896078671618916402),(501,13429788193594314154028),(504,129207784546474),(507,1139514620849135674),(513,23879015370781403396653070),(516,15369625702),(520,1310815),(537,131956429463696),(542,1522266157712302098),(543,1522279351851835410),(546,116009685147786),(547,1094503367010066638),(552,133605360902291),(569,1094503917571096746),(578,297135835857880420980431011864),(594,29922832695026112912244742),(603,123314123386407213708361757),(605,136905372786872),(611,563013731606028348),(612,12987052816778052313120),(613,38689205310367193228328982),(614,14631419999),(615,70730204160229230425260170),(616,70730241067229276640829587),(620,126457931743432),(623,139104530301141),(627,194621209395299),(628,16242262243),(630,15705358563),(631,16242229475),(632,14698586314),(646,59485062437019639940388342522091995207),(647,13208413754460270542886),(648,117570471193471488694116358),(655,2974031),(666,13282160193960348811304),(667,13282196222757367775272),(668,16616688732437931716369072554770653190),(676,626472924366146538417979588777),(677,1080992019110232232),(678,8080619762471717273746),(679,1117024664621220008),(681,13892763783),(682,1139539913509396685),(683,139104932552885),(694,15089945614031377539106),(696,111229698818183583327068231),(702,139104932921525),(703,1058470171944501387),(706,277331515939561726010775109666),(707,307042076882487431396084695084),(708,13429788193594314162220),(714,1040445326933483655),(719,123709353738368),(720,1135039063399170220),(728,9335174030106943537182),(729,8560329705972183711912),(737,13208413748962376736809),(746,8633895950355312517174),(747,1121528813870399662),(748,517282369375258677201055587897399556145186),(749,136905506611381),(751,13724918087124272185396),(752,931043344366755122988932988980),(753,921139219441970303187357696050),(759,133606166618207),(763,9335169527061702738093),(764,1117027414004105366),(765,1135041812513841332),(766,9298276039463032750258),(772,307042983687456028022492430370),(775,1139544862318100653),(780,8670987639222433071242),(781,9187577560622870315189),(786,1139544862318485692),(792,28992077918),(798,12765628834750780792858),(803,14351864145614343323654),(804,8966158076695788814540),(805,14499438098204019736582),(806,282270278373146871828672757766),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(814,3514655),(815,3547451),(816,1085496717980852429),(819,193138594659002634868287946758),(820,3481873),(821,3186967),(822,6789217058629136621718),(823,2535600816102142132265419658395682),(824,1441222252254461969),(825,1139547611030405333),(826,3383583),(830,2271889873848535090615370251567138),(831,9335137999114055860430),(832,14499591230488700059682),(833,139104932503705),(834,14794739135668052885538),(835,14499591248083033849922),(836,3187043),(837,120410416038027),(838,3186983),(841,1751932143837470730),(842,500916249596007452945182747866694723108930),(843,262473513392650549699564290058),(845,30225285546889652440727562),(846,819740897712545809),(847,3186995),(848,1338782651207984607975840436797446),(850,3187015),(851,136905574195437),(853,132505379643537),(856,3547447),(857,2914900833214291722257),(858,4722789854223926706202),(860,15503868111),(861,14020088512500852293692),(862,2515266397298923009767857142906908),(863,711649014735487006),(869,3547457),(870,123155906691105),(871,2028448957264014187361744988487686),(872,3219787),(873,14647165200672710262850),(874,1228871),(875,14942313105852063088706),(876,15052993570294320398402),(877,3318099),(879,1035908187906162790),(881,30225396254380090508771338),(882,1089951383434608754),(883,12765561280205473407007),(884,3383631),(887,139104395567261),(888,3514703),(890,3187027),(892,1080944184179867760),(895,132506453704849),(898,2842911),(899,3039579),(900,9335174029561348923596),(903,2515266406971510306941989988876316),(905,5756041752418271895585),(907,851282596570955932),(908,4612208495364166615072),(910,1098995421160906905),(913,1116972981198831736),(916,123615100291544634567647238),(917,4722789871818260496410),(918,921139219441970303187357958226),(923,3416427),(924,35063092006408789468790858),(925,3481963),(926,175930249486368),(927,122407096840658888262115334),(930,1441222253462593568),(932,1053922586415644778),(934,13651153631026661179442),(937,16980541613),(938,851282596369686674),(940,1094495119531548811),(941,3416435),(942,563001634427650090),(949,1302622),(952,819754099772031030),(953,563003285842427935),(955,76473708765686172980248776),(956,1090000867430719627),(957,563003285842886688),(959,136904768413865),(960,1044962120431968431),(961,576527279736995928),(962,15938563409164618137660),(963,1121528813870399695),(964,837771247731761298),(965,76471531802146809119441040),(966,139103993176252),(967,14295441555),(968,136355549806721),(969,4612194982363845230624),(974,12322848430735546228806),(975,932356186829086859),(993,684627416971264024),(1011,14698496147),(1024,16308658271),(1028,1414199006430904346),(1037,1053962723422486667),(1044,1044962122311000233),(1045,10551947470165694996502),(1047,819735405792378934),(1049,837749804301860922),(1051,927821796849270862),(1053,981864992377716826),(1055,896344759033901351275193958474),(1057,127007485673606),(1059,1058459725174284427),(1061,100957333674376439056121928),(1063,626472924476817994559859818664),(1065,1441222253462421533),(1067,133055538389193),(1069,1135006073687965820),(1071,1103507267192979656),(1074,120410617421919),(1075,15638012054),(1076,4612231017210124394528),(1078,16979992749),(1079,76171292834334579537576138),(1080,6715317436811363737627),(1082,61661120465599488792330378),(1083,10551947455322220896270),(1173,623997044361407791260415721672),(1175,14698127507),(1176,1504255607157899334),(1177,196819561537603),(1178,196819561537571),(1179,113813011112078),(1181,13355924648406880313355),(1183,2629919),(1184,11843233051280771596310),(1185,9150621011627119288416),(1186,576512433376854048),(1187,1292603465826435104),(1188,9150666047626010296409),(1189,9298140877039728304144),(1190,708176663915671796788658708502),(1191,30226244894692669781499910),(1192,1008919579853389968),(1193,3449209),(1194,3088705),(1195,1445790179151257704),(1197,8264979067335235330075),(1198,1094503917638443206),(1199,13288923274),(1200,10551974509357457203214),(1201,8486484160886587252763),(1202,38689205292352794718846998),(1203,1103511116020621519),(1204,28723642462),(1205,23287824478),(1206,4722722284834474115089),(1207,4722789838828884639758),(1208,27717009502),(1209,1044962120431968425),(1210,38690090862208706373009430),(1211,120410281861259),(1212,576514084926357536),(1213,139104932765865),(1214,576514084926324768),(1215,563012083009699888),(1216,15503843411),(1217,3383611),(1218,1433695),(1219,9334629028576098975776),(1220,76473745650166571388731592),(1221,3481959),(1222,15772262570),(1223,4722888963654916227154),(1224,129207314825423),(1227,125358554341521),(1228,3547423),(1229,576512433041326102),(1230,1080949679992578107),(1231,96722109052218387995254816),(1232,13288808583),(1233,10551947470165694996494),(1234,136904701657289),(1235,34760122465543010514108438),(1236,14020088508102268911676),(1237,226507985649696),(1238,125358554308808),(1239,1646742),(1240,8892366588003887743110),(1241,2454431560583041301546289728946210),(1242,7018293135022669957784852675117087),(1243,2629947),(1244,4612122900030191648799),(1245,2028478672963555933725056765018140),(1246,1139547611231568050),(1247,1139543212648317130),(1248,113813010628743),(1249,3514721),(1250,2892097),(1251,3481935),(1252,138549069357086),(1253,123155906568222),(1254,123155503915032),(1255,120410617798861),(1257,1008886590141939808),(1258,3383643),(1259,2892123),(1260,3416379),(1261,2580767),(1262,123157785616442),(1263,16913268865),(1264,123159933100122),(1265,28186771550),(1266,120410416455834),(1267,3383607),(1269,2629943),(1271,157783609884694),(1272,2072805),(1273,2547999),(1274,3416445),(1275,14315123807345938333762),(1276,120406859243667),(1277,139104933011640),(1278,13651113095330943262802),(1279,14698070163),(1280,130307430449352),(1281,1139547611231699122),(1282,1094504467595583658),(1283,139104932561077),(1284,3416411),(1285,136350046101534),(1286,1139547611097473208),(1287,139104933011688),(1288,2744607),(1289,1135044011537342665),(1290,16711983288),(1291,16644833409),(1292,9298240006262598221958),(1293,1531999),(1294,120410617798795),(1295,138548934582331),(1296,36574175471427285135130649),(1297,1089973374874959933),(1298,130306826453197),(1301,1396179110363324454),(1303,8633787858466026315806),(1304,8929278060856559296542),(1305,8634085096041432768608),(1306,98416425255046),(1307,1441220608355901472),(1308,8265123215508995563547),(1309,226507515887648),(1310,3481969),(1311,139103992914077),(1312,1135030266030686301),(1313,139104932536501),(1314,138554573168812),(1315,128657491845258),(1316,3383667),(1317,5111766455639248886809134320844817),(1318,563013731270230048),(1320,120410282090635),(1321,3039543),(1322,8966135548799832473746),(1323,3505147113872768081946),(1324,1135044011537268948),(1325,2028404384168011861222355525255174),(1326,9187577560622265974936),(1328,9298275992726473170974),(1329,133605831172274),(1330,136904567079064),(1331,8265127720761850642528),(1332,8966135553747634798738),(1333,576519582283063310),(1334,129207784136843),(1335,1121530463137849543),(1336,1058466322848465038),(1337,13577884602226021564470),(1338,72846488503903778604712080),(1339,1794195),(1340,1139543212648317098),(1342,1121530460318908568),(1344,13651113095330338922551),(1345,139104597450987),(1346,34760122461037210319953946),(1347,8523413684433464967302),(1348,15503843478),(1349,13651108582383788974135),(1350,111830102944390724457275474),(1351,15100797081),(1352,13651113095330943262770),(1353,11806492700365230940177),(1355,16980082805),(1356,120410617634963),(1357,1878064824006098994),(1358,16980476085),(1359,11585073225236054728730),(1360,16980541549),(1361,66195662330929307807113371),(1362,9335174027361922941128),(1363,9298248997517256466510),(1364,1058466323049865370),(1365,139104932765884),(1366,131953073455153),(1367,12987016787981905813536),(1368,13893181590),(1369,9150666051479267508390),(1370,34458075586179676921987090),(1371,3449191),(1372,127007486197902),(1373,14094131347),(1374,1080963428250878096),(1375,616564261504849560192244039702),(1376,125358554308758),(1377,16711753912),(1378,14698561743),(1379,15100797079),(1380,15503794326),(1381,1062978719844090062),(1382,1094501167584100552),(1383,9187577558973267345608),(1384,1914089222441615402),(1385,109411771653769707727052827),(1386,9187573055922254758088),(1387,16980475965),(1388,1139544862251368652),(1389,139104396075189),(1390,16309248150),(1391,129207314784410),(1392,75264524642109967161540760),(1393,75264598469620858676224200),(1394,16309248205),(1395,1139547611231338648),(1396,16309248202),(1397,1094498968359362743),(1398,28455207006),(1399,309513421755047010233657466894),(1400,13577312604388663763017),(1401,4722803383716721393696),(1402,9335137998015014060238),(1403,139103993151661),(1404,563003285842837578),(1405,127558852616358),(1406,15503794342),(1407,1099011915513651410),(1408,1292566082363932698),(1409,1053962723422486732),(1410,28411786127989469291397134),(1411,175930249314333),(1412,1080987619922919581),(1413,7505387856700126030729720984199195),(1414,2596457946921700691196017059119164),(1415,13356005721448725102666),(1416,4722789853673566847002),(1417,14955417426364607916704153666395979791),(1418,13577366650333239771233),(1419,86441664356061815668711446),(1420,120410281820299),(1421,68916557171886655438127242),(1423,27918336094),(1427,1139539913509298381),(1428,4722848418613416312911),(1429,37782916796577927833845789),(1430,1414162721943052317),(1431,38219138714800128892264596842663231622),(1432,16980582581),(1433,4722789838828884672534),(1434,13208413754460270772294),(1435,38689094571355955815170065),(1436,133605831123122),(1437,1504261105521385542),(1438,127008761307302),(1439,563001634427633696),(1440,136904701657257),(1442,15503376519),(1443,837768498281513018),(1444,38689094625413994817773590),(1445,70375052902432),(1447,7600896314770914394139),(1448,4722789854223926640666),(1449,4612231017210527318076),(1450,4722929496601989464156),(1451,238052656283677),(1452,1657395039200706577),(1453,8855274911783164182555),(1454,1720455),(1455,1085496717980573866),(1456,1657393389933265000),(1458,932356186828890247),(1459,837756402579759239),(1460,15089999657227509891106),(1462,136905574195431),(1463,1657386792527921249),(1464,1089970077414260850),(1465,139104933011692),(1467,810742502202261534),(1469,14094090311),(1470,1139547611097555113),(1472,13208386729564038815782),(1473,1121529914053157077),(1474,76171477315286115515252910),(1475,1094503917571063974),(1476,1094503917638443174),(1477,679959),(1478,1139539913509036205),(1479,3514715),(1480,1134992874514653275),(1481,9150566928848098377817),(1483,129207314800794),(1484,66526762106912),(1485,1139547061408858324),(1486,1666466566462398514),(1487,13355960682703672369226),(1488,14698496027),(1489,1878060425422848074),(1490,8264979100320718872634),(1491,1139543212648366256),(1492,139104932954293),(1493,14698102867),(1494,14697521179),(1495,157788509012000),(1497,8633787863964255625246),(1498,139102516830396),(1501,8486321992267675230262),(1502,76171182131347190535807180),(1503,1622039),(1504,945855987910377618),(1505,4612231017759880208416),(1506,1666466560019808338),(1507,125359426797713),(1508,130305752514731),(1509,76473450479738995181469900),(1510,8892141388779454971934),(1511,277331515939597768003812868140),(1512,1085496717980590253),(1513,139104932954325),(1514,14698102859),(1515,120410080518283),(1516,129207314391179),(1517,16175112368),(1519,576522881690107936),(1521,680007),(1522,123159598186640),(1523,12064621012759039246370),(1524,7383693401798483610300883088785451),(1525,1121528814205984944),(1526,8043492043707663343646),(1527,9335147007963584700620),(1528,5132066196709925290091024949665992),(1529,1666456664415027250),(1530,15503450247),(1531,73148498570860252624437448),(1532,139104596959389),(1533,626472622208528154501192302766),(1534,9298140884736309698590),(1536,1094504467595583690),(1537,10551974491763392094230),(1538,1139544310682984601),(1539,1630361895557636173),(1540,837753100084658209),(1541,1121523315976298665),(1543,1139544858627047580),(1544,1116991675178483832),(1546,119860593516682),(1547,132506655146185),(1548,13355924648408021327914),(1549,8043618117555973234715),(1550,6715326496793754263686),(1551,175933739761696),(1552,15503401095),(1553,132506990485680),(1554,13288857753),(1555,1135043461781430389),(1556,623996742166823858302160109778),(1557,720663361889706126),(1558,111838108835827811588194388),(1559,124806650757288),(1560,1085496717980950733),(1561,12765628834200420605963),(1563,827043686533885362014251483206),(1564,123705595469969),(1565,13872528070710125273191),(1566,13651113095329265180691),(1567,1441222257891827744),(1568,16309248135),(1570,9298240006267967250602),(1571,1396179110363324438),(1572,10671554584),(1573,810742502202212376),(1574,1053941280395296874),(1575,1026919682631098536),(1576,927840490828922958),(1577,981870484633411611),(1578,708167594684214036332414230542),(1579,8265123242997524987979),(1580,1720343),(1581,544988887534764064),(1582,1008905284121591904),(1583,4543764887579862523620333416775824),(1584,544988887534731296),(1585,711654509138894875),(1587,6862891406993494630427),(1588,1035926881885814886),(1589,16309248154),(1590,4612194984015730294826),(1591,115460734533766),(1592,1441222253529522201),(1593,94911671576630870917136428),(1594,94018513068170),(1595,134705208270977),(1596,16644964481),(1597,837769598330101899),(1598,9187406391946964574286),(1599,1711436585126035516),(1600,122408351372412926619615298),(1601,123315045737123898500644930),(1602,1058470171944280203),(1603,12987070839973862924320),(1604,1324114368224616471),(1605,252569993078367505851036745734),(1606,1914089222441812010),(1607,539779337260333621221463228444),(1608,129207314800787),(1609,1522279352187379730),(1610,117570471175457090184601610),(1611,6510051359),(1612,1843233),(1614,1085496717511073962),(1615,1035948325114331336),(1617,792729752825872427),(1618,792729751214448679),(1619,37782510941167465194053654),(1620,9335137998015349260457),(1621,8634085101539662078048),(1622,792729752825061391),(1623,15100780697),(1624,139104933011625),(1625,10884029392041627942946),(1626,1396207701423775799),(1627,139104396075125),(1628,139104933011644),(1629,38689869402176441069002778),(1630,11843327642267988451354),(1631,1693419988130340967),(1632,1824007332746125330),(1633,9335174032310597877967),(1634,4125806661722910743014263376384913609589063714),(1635,549957784193497929607120731413282958934050),(1636,139104530112700),(1637,15100797085),(1638,9335174030111239078113),(1639,15100747921),(1640,9298276025712023183453),(1641,1121528813870096557),(1642,1121523314097201318),(1643,1062978719373934731),(1645,8855419025868774957083),(1646,13466420430076284846086),(1647,11585046203638290464813),(1648,15827716260403152658446),(1649,4722803383716654194720),(1650,2535548817784198423396314847182882),(1651,1103507265045233832),(1652,6863008500583537827867),(1653,9334867740801054752921),(1654,8080601732130087682126),(1655,2914887322415409610766),(1656,85771571437601),(1657,7859141725703172726920),(1658,810742502202245148),(1659,76171182140359338062487722),(1660,9298280511173198815356),(1661,1080962878159519856),(1662,581655),(1663,931005871798895159291025457210),(1664,708177872841491411418101317646),(1665,1499230),(1666,86871619936289),(1667,9150422813660022513722),(1668,2170450588126765901213887908495374),(1669,71032730817082911062605962),(1670,9298140900131283918875),(1671,8296297847302072330755097399410720),(1673,8265123232005697019962),(1674,8043618171433854951451),(1675,708167594684214036332414230550),(1676,38690238436166247341867100),(1677,8670987639219748421766),(1678,139104530112690),(1679,86871888371745),(1680,927828391167115297),(1682,1035914782559707169),(1683,5829828728713110102049),(1684,203417369329699),(1685,83572548182049),(1686,109412029908202684592807978),(1687,125904685375521),(1688,616567288062735273147923660895),(1693,927825091356794911),(1702,986403780941152395),(1704,1026944424797167823),(1707,16309198998),(1708,1094500068877787286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc1568a4b03fd 0x10d422087270b7a 0x1b0424f86551492 0x3740718121025a) (w 0xabc4d38a8506d6 0x20144548925066e 0x224442c88bb0f76 0x7040e380a3124e)) (q (w 0xdc043862f0336 0x88c26680710aa2 0x28e04384e1018a 0x295c36c812d0ca9) (w 0x12041f680dd01c6 0x1c644d387f908f2 0x66c0e08bc3149a 0x21042798037010e))) (q (q (w 0x221415783391162 0x227448084e1018a 0x28c4828909184e 0x1d32051c223010e) (w 0x295c52481211756 0x7041b587bd0d82 0x18bc19c84e10336 0xabc3ef8037010e)) (q (w 0x1f243ee80c50f8e 0x133411180a30fc2 0x112c43284e08147 0x34c206ec4cd010e) (w 0x219416e82110882 0xdc27083830382 0x28c06e83b3010e 0x28e01b835d099a)))) (q (q (q (w 0x7f427e82c50bf9 0x21c0c888011ab2 0x21c2708037018a 0x2b8c0b040dd8146) (w 0x3142f780dd14ca 0x21c05184130832 0x15a41218a44818b 0x101427786190ae6)) (q (w 0x26140c88471073e 0x21c20c8071006e 0x1c620880c50146 0x2244445879310f1) (w 0x2a3c50d80708147 0x15a2038c087006e 0x110456040c587e6 0x63c0c888650942))) (q (q (w 0x1c44f880370822 0x18bc0504071899a 0x1c4209840d006e 0x1c64b88037810e) (w 0x246c467863d11c1 0x28601b8b4a810f 0x376014802708e1 0x38e0d4819f0f2d)) (q (w 0x42601b81390925 0xcb20c7c0750f75 0x1f243d1828901c2 0xdc0cd81cb039a) (w 0x20ac38281088423 0x1f440d188168213 0x348445f41a3836e 0x88e0d688e8836f))))) (q (q (q (q (w 0x90e45f81bb0f4d 0x207a12ec1ad1029 0xdc59f42238446 0x18f401b896a8507) (w 0x20540cf87f285bb 0xbd60d287bc85e3 0x1daa17ec03715e5 0x3844a04323806e)) (q (w 0x1eaa195c03718e2 0xcb669587d1036a 0x23421c1c0371a05 0x151c3bf425d84ba) (w 0x12fe14487b28823 0x1712260c3b3159d 0x2082266c60d0a26 0x67c17a44f39766))) (q (q (w 0x13f665588ea85eb 0x237a27fc63f1199 0xe744d045798c7e 0x1fd40cf88168b3b) (w 0x3042e545ef9a3e 0x6122fec46d14aa 0x308a30cc03713de 0xdc4a2462f8b16)) (q (w 0x18e431f89268cb7 0x1efc0d787e28d5b 0x67c40242f585ea 0x1bf631c88e08d6f) (w 0x2d1a381c0371a11 0x2dea14bc2970532 0xdc0004299886a 0x335238cc35b0003)))) (q (q (q (w 0x84c291471f8416 0x13f44784735874a 0xe94107852089fb 0x1d3e01b89e2841f) (w 0x1e623a8c0371731 0x218a3b0c7e30362 0x6b4412476b86b6 0x6b4406476f91de)) (q (w 0xdc39547759102 0x1dfe5f6881e8e57 0x213a3c9c58b0c51 0x38c3b047af985e) (w 0x1d8655388cc81c7 0x1b43fcc20104f5 0xdbc0c482e904fa 0xdc36589990d62))) (q (q (w 0x61601b81849003 0x13720c4c0370311 0xdc0c344dd806e 0x125601b8494830f) (w 0x1242249c0370925 0xdc26d4491806e 0x135e01b84d689b7 0xffa24bc037092d)) (q (w 0xdc20043ff806e 0xff601b83fc8803 0x25ba1fdc03707f5 0xdc582480b806e) (w 0x213e01b8b0c9083 0x6f2432c03715dd 0xdc58b41bd806e 0x22c601b8a2090d7)))))) (q (q (q (q (q (w 0x18c247ac0371335 0xdc58f4631806e 0x241601b896891f3 0x30da485c03715d9) (w 0xdc4254929806e 0x24b601b8b109097 0x1e7249cc0371665 0xdc595479d806e)) (q (w 0x250601b897c927b 0xc5a3aec0370eb9 0xdc1314317806e 0x251601b898e84c7) (w 0x6724acc03712f1 0xdc5aa419d806e 0x25ae01b8c5492d3 0x1ad24b7c03716a5))) (q (q (w 0xdc63046b5806e 0x25e601b8c5a92e3 0x25fa4bec03718d9 0xdc671497f806e) (w 0x263e01b8b50930b 0x5ba4c9c037166d 0xdc65d416f806e 0x4fe01b813e932b)) (q (w 0x345a4cdc0371a31 0xdc3c149a1806e 0x269e01b8b488f07 0x241201bc037130d) (w 0x18e4492498799c2 0x278e353862293a3 0x240401049e98be2 0x18e448949d193a2)))) (q (q (q (w 0x27be31c890893db 0x233a50dc3b30559 0x106456a4a218c72 0x286e4e88a1b0702) (w 0x246a513c28f0001 0x18e43dd4a298c72 0x291609086b2945b 0x292e33b8a090925)) (q (w 0x293e0c2882b18cd 0x2cf252bc0750311 0xe7c1eb84e912be 0x299613d800094bf) (w 0x210a52fc3d914bd 0x266452b4a7b81ba 0x2a1667e840094ff 0x2db425d82db0bf5))) (q (q (w 0x2a560318172951f 0x1b62553cb8b092d 0x100223bc47708fa 0x1ca423b447d8716) (w 0x268c49f8c3e959f 0x18a41f9843095ab 0x2a4c49f818695c7 0xf643724a93824e)) (q (w 0x18442a2885e95db 0x12a426d485f8c26 0x2bce508840095df 0x1952582c127030d) (w 0xa543db4b0d81b6 0x116405a86ce9623 0x1b3e2f88b6c816b 0x1c5258bc58f17d5))))) (q (q (q (q (w 0x21ca26bc4d700e2 0x2c760d6882306c6 0x237258fc9990c61 0x1df42ec4b218272) (w 0xce431880710d96 0x1c436045d98c72 0x23e21b4c3691647 0x32644764b2593ea)) (q (w 0x5140b94b1d963a 0x1c442614b2b80c6 0x2cce31f80368987 0x102a0abc1570941) (w 0x1c1c24b4a47948e 0x16c441247078b7e 0x2cfe1498000966f 0x1622382c705092d))) (q (q (w 0x26640c34b4399ba 0xc8c4e44b498de6 0x2cc1c8823a9697 0x24cc585804704aa) (w 0x30642ac85bf0a16 0x1cdc3ad8ab7092e 0x139437586ed1412 0x1d45a546ed877e)) (q (w 0x28b41df86ed07fe 0x10d44f68a210856 0x183429284410dfa 0x16bc50984d908c2) (w 0xbac15684191436 0x1bb635689df13de 0x1a9c376829b1451 0x13bc26c844108c2)))) (q (q (q (w 0x1ab450d85af1426 0xbac1568419083e 0x295a376c9df13de 0x272237ec07515e6) (w 0x3641c586fd0322 0x1bb4547846d08d6 0x1ab450d85af0336 0x1064510842b145a)) (q (w 0x277c27089df05d6 0xc0c1b081d085d7 0x1bb63228c5c8d5b 0x23aa499c419142d) (w 0x189a4e4c6450c86 0x7ec37649df94fa 0x229a4f6c1fd03ee 0x2e7c48849ef8c7e))) (q (q (w 0x248a510c9191246 0x24cc63c4a298c7e 0x33632180cc9267 0x2472516c64511cd) (w 0x10644f64af38c86 0x2d3632288e89697 0x103c1c48bd305d5 0x1a9c4998b4b082a)) (q (w 0x105420783890be2 0x2d2e17589331696 0x23b25a8cc770c19 0x19144404b538c8a) (w 0x2d8e3218cfa96ab 0x24cc2f886ad0c21 0x103406682eb09c2 0x1ab65a589c90826))))))) (q (q (q (q (q (q (w 0x24cc2f881c513bd 0x103406682eb09c2 0x277e5a589c90826 0x8bc341859319f5) (w 0x228a5b5cad90c46 0x17c45b54b75855e 0x1ab44ef81d105d6 0x103406684e11266)) (q (w 0x2d2c32189c90826 0x17c453e8aaa8d5b 0x277e17589c90396 0xbfc5b18a3f1311) (w 0x1ab4117861113be 0xbac27089330be2 0x104c20680cd070e 0x1852066cb4b1392))) (q (q (w 0x24621c3cc77060a 0x18fc60844138c7e 0x1ab631f87de8c2b 0x236a499c6431145) (w 0x190c41049df8c86 0x107420d89c894fb 0x191445f40cd819a 0xacc3834b4b819a)) (q (w 0x8dc5a147078876 0x4ec3834b438472 0x1bb418087888277 0x280c2e282d10192) (w 0x1eaa168ca1705d6 0x274451447078c8a 0x7dc0fd86148f13 0x18fc447461583fa)))) (q (q (q (w 0x33432188c893a3 0x2dae0e684e09453 0x62a5bcc11313f5 0x59c4998627055e) (w 0x10d44e484e102a2 0x29f20a8c2eb0936 0x2de4238418b86c2 0x336c359838b047a)) (q (w 0x72c53e87b5057e 0x33417581c5199e 0x13840cd864318f2 0xd2c4994b799392) (w 0x74435981790272 0x2f4063832314fa 0xfcc1fa8b7308a6 0xbac4d7846d0862))) (q (q (w 0x277c270819b18f2 0xafc32187b516f2 0x29f205ec9c9019a 0x2f406c86fd158e) (w 0x2724270819b0f6a 0xd245b140bd8c86 0x31e417585570c4e 0xb5c2c98b6293bf)) (q (w 0xbac31386231312 0x17c4308822f18f2 0xbac2138421178e 0x10864e488fd18f2) (w 0x176c180826d16c5 0x27ec5b98cb915ce 0xafc05e838b047a 0x3341758b790842))))) (q (q (q (q (w 0x19205ec64318f2 0x2d8c37c87530c16 0xbac08082ff0206 0x44c47e8bc718f2) (w 0x62a032c9c909c2 0xe2c25081210d66 0x3f403284711582 0x2f1c3da84e10336)) (q (w 0x2f44e4864311fa 0xe2c52284a080cb 0x44c53e84711582 0x66c0328309038a) (w 0x23f45e387b509c2 0x272405e8a430c86 0x1be2032c2eb18f2 0x222a07ec97717ea))) (q (q (w 0x46c4ec80f9153e 0x2d9c124803d0cee 0x24cc07e8a7d03a2 0xd3c1a481210172) (w 0x18a425087e70662 0x152c5b183f307de 0x2b0c57985f30862 0x1944fd86110c26)) (q (w 0x13840cd8c79019a 0x2f1c3da82eb017a 0xf632189c911fa 0x294408d80f703d9) (w 0x12843f383510172 0x10c41f983ef0c52 0xc1c3098ac30462 0x272427080cd0396)))) (q (q (q (w 0xbac11781f303ea 0x26bc571406598f2 0x12840ab818d06a2 0xbac4e484e1019a) (w 0x2e45638ac08173 0x7cc0fa84e103a2 0x272447e8bc700ca 0x36453f86f280cb)) (q (w 0x1d41db8ac107fe 0x40c0a8888a8173 0xe2c33b84710eb6 0x53c359824903da) (w 0x2e425087e70242 0x66c03281c114fa 0x2f1c3da80bd09c2 0x2bcc32189c911fa))) (q (q (w 0xbac01e822f0bca 0x277c38b403d98f2 0x189c3a98611045e 0xbac01e8b090be2) (w 0xf64e48c79019a 0x2db4032c3550c19 0x173427287388173 0x15d460b860d145a)) (q (w 0x283c2748b53169a 0xbac2c583b7142e 0x3f62f88bf6817b 0xb444fd41038c46) (w 0xab208dca1705d6 0x140c15641518a02 0x28841df857882af 0x16ac28e87371606)))))) (q (q (q (q (q (w 0xe2c33b84610aea 0x1bf452b86270c52 0x10ac0e887b90696 0xc8c50580cd055a) (w 0xbcc30a84e10336 0x104c175803d142e 0x27bc174820109d2 0x285c01e8789188e)) (q (w 0x282c4e886ad01c2 0x10ac3c5418b8646 0x27bc0c5858b0c52 0x285c2708789188e) (w 0x282c35680e105d6 0x62e01e89d10646 0x62a0c6cd1d0559 0xb9c150818d0c7e))) (q (q (w 0xbac01e8a170c2a 0x282c4e886ad01c2 0x10ac3dc418b8646 0x285c270819b14ae) (w 0x274435680e1007a 0x197431f83231416 0x11aa0c5c18b0d5e 0x104c0c6ca8308c2)) (q (w 0x271c1ff83bf0463 0x21dc359867b0716 0x13840cd85790252 0xc8c505807505d6) (w 0x285c01e8615055a 0xffc508824885a3 0x127c1db812105ff 0xab416884410936)))) (q (q (q (w 0x1d40e588030336 0x13840e7863f0f72 0x282c50b803d0c2a 0xe2c11842d18646) (w 0x271c1ff8401077e 0x66c50589a30cf6 0xc8c1ac89ef055a 0xb440c5861509c2)) (q (w 0x62e175803d142e 0x18a2118c63f0f71 0x110424f867f02ce 0x8c403a818b0af2) (w 0xb44156842b03a2 0x13841918a0b019a 0xbac01e8a170c2a 0x8c65a483fe8317))) (q (q (w 0x126c24f83b70242 0xc064f486fe85a3 0xc021acc9f10041 0x272c03a870713da) (w 0xf4191818b06b2 0x162c5f8430185d6 0xe2c1db83fc86b3 0x36409084710942)) (q (w 0x26644e38189030e 0x1bb2209c7630ebe 0x10861758753045e 0x28b427289bf1699) (w 0xabc4ee835b0bae 0xbac2dc85bd09c6 0x1082213c18b007a 0xbac313861105ae))))) (q (q (q (q (w 0x2df42728b4c8843 0xd242eb86ed145a 0x62c01e82eb06b6 0x2e2c2de451d89c6) (w 0x2f022bcc8410a97 0x16e418384351532 0x27741a4851d0dda 0xe0c5aa8579055e)) (q (w 0xc0419189cb0826 0x17945a985f30b9a 0x14760c582eb0842 0xd6421a89fd1699) (w 0x15141aa8a2d09de 0xf406686130976 0xc8c4e5841313e2 0x17945a985cd0602))) (q (q (w 0x15e60c582eb0842 0xe2421a80bd084d 0x147431485970cfe 0x17945a985790c16) (w 0x104c21085cd0be2 0xf4066838316aa 0xbac4f883010316 0x273205ec3231396)) (q (w 0xbda209c9cb034a 0x31dc5fc42f78a8e 0x1bbc20982f70dda 0xc8c01e80bd0bde) (w 0x27c401082eb0316 0x860c5803d05d6 0x283c5a08b7d09d1 0x28441fe40bd8a8e)))) (q (q (q (w 0x2d3407083bf0312 0x27341c589e116aa 0x17c4183823d055a 0xc045be822f0c26) (w 0x16c420881f70042 0x151c507832303e6 0x1046175818b007a 0xc8c01e82f70825)) (q (w 0x66c27084110316 0x1bbc37644118822 0x1bbc34186ec8843 0xbac64c85ef0826) (w 0x10440c58323007a 0x19dc2728ba28827 0xefc4d18b530aea 0x2d344ee8cb90c5a))) (q (q (w 0x31dc56d8557069a 0x14ec3778a2d0dda 0xc040c5803d05d6 0xc8c4e584130822) (w 0x1082213c02113c2 0xf4175842716a2 0x2d0a210c4110316 0x15642af8c07126a)) (q (w 0x1cdc55b83910276 0x33bc381840309ca 0x4e45a986770cf2 0x27741df811b12d6) (w 0x2b6c2ab8b4d09da 0xbac30b81f918ee 0x272c20983010b46 0x108401089e10646)))))))) (q (q (q (q (q (q (q (w 0xf429d8a2d0a4a 0x40c26c411b8316 0x46c376859916e6 0x33417585450a76) (w 0x84208818b007a 0x46e3228a388207 0x40c50783250805 0x108408d82eb0316)) (q (w 0x272c20983010042 0x2bdc5a6411b8646 0x17c408d83b7077e 0x27840c582eb0c1a) (w 0x5ba08dc1030042 0x27345aa89dd055e 0x1bb41c383270aae 0x40c5078b530236))) (q (q (w 0x1044180818b05d6 0x40e19189cb0826 0x7ec08dc5991999 0xf40c5810305d6) (w 0x16ac2be8c4c8277 0x27c4666416f8b16 0x17c4353416f82de 0x544175803d0316)) (q (w 0x268a0a8c03d0206 0x55a0fcc1390e0a 0x2e20abcb6d0d9e 0x2f8c20140b9886a) (w 0x5bc1df813903f2 0x104c09d83230b62 0xc0401e81030822 0x8c20fcc2eb0316)))) (q (q (q (w 0x109426c4325877e 0xf408180cd02ae 0x1fb2193c2eb0316 0x3f21a3ccf5068e) (w 0xfdc193862d084a 0x7e41928129068e 0x16c40b7815102ae 0xc8c06682eb0276)) (q (w 0x104c20880210602 0x62c0818a1b0b5e 0xb5c50640fd807a 0x40c0c585f30c4e) (w 0x4a09dc2eb007a 0x3f446a813b0236 0x62c01084110206 0x3332009c2eb007a))) (q (q (w 0x13fc5a582eb1186 0x1a9c0098a29019a 0x230c27f82ad0be2 0x4c5148b4b019a) (w 0xa3c431401385d6 0x2f4628859917d6 0x140c0188b6d0be6 0x26aa010cb6d0d9e)) (q (w 0x4c405403d80e2 0x282066c06d017b 0xcc436680fd8026 0x226442987f48207) (w 0x4c038411b8026 0x268452788968277 0x55e2818cc282a3 0x40a0b7c33101f9))))) (q (q (q (q (w 0x55c313841d0832 0x62e00989588207 0x218a0abc15713c5 0x11ba0fcc15706be) (w 0x142c47a838b01b2 0x1d3c55b860d0a4a 0x16ec2df85cd086a 0x1d3c18788c5055e)) (q (w 0x55c01081f910fa 0x1dac44a42eb8026 0xbae0ab88cb05d6 0x32430783490589) (w 0x17142e3868318fa 0x7e44fd85e514ba 0x139417540c982ae 0x154427680c91196))) (q (q (w 0x3260108157118a 0x55c0648a83118d 0x9f4121865a83f3 0x151c5d382ad0dfe) (w 0x18a4198826118a2 0x29e40fc85f30be2 0x231c2c580131186 0x13ba0fcc1570192)) (q (w 0x231c2c581f916e6 0x8601081570192 0x1d2a064c1a50655 0x90e2d481f980e2) (w 0x24b2175c2890ea1 0x4c47c43018026 0x16fc195c75b064f 0xe1e0098904868f)))) (q (q (q (w 0xabc201c01311e9 0x104e592861c8823 0x1fc2210c0131289 0x2a6c47c4425833e) (w 0x7640ee855e884f 0x13fe009865a88df 0x242a28ec9c71215 0x19741c3454595a2)) (q (w 0x5ca2abc1850a8f 0x4c17e4579819e 0x15f639d890a85fb 0x104e2bb86350825) (w 0xba416480af0ca1 0x1b2c358836b05ca 0xf431882870502 0x176e16486508baf))) (q (q (w 0x19f2305c5cd197d 0xb6c5b6460f8442 0x151230ac53b0c26 0x4c3184545877e) (w 0x19e61df84968c8b 0x267a310cb250c41 0x8dc52d467b8026 0x61c18e80430032)) (q (w 0x2764482865d1272 0x1d417f467d91f2 0x18dc25e895885ff 0x19fe00989408c6f) (w 0x1882356c0130e9d 0x173c4b446218672 0x23241df82fe8d67 0x214a17fc7b5122a)))))) (q (q (q (q (q (w 0x9f401e46ed833e 0x1bf619585ba8de7 0xf22bec57d0abd 0xbc433d47038026) (w 0x4e4451467b912e 0xfb42c2470791b6 0x1ce6009857c8b0b 0x30fa3afc2af1259)) (q (w 0x22d23b5cc4713d6 0x1e261b983770ab2 0x243c10283831119 0x218e199856c8f17) (w 0xa8c2508b211259 0x1b9401f805d00b2 0x9ec11a89970f1e 0x22c413e82810fba))) (q (q (w 0x240447f88b917be 0xd6c452808d163a 0x248c29383631046 0x4c282878b0402) (w 0x1e2e1af888d0406 0x154c07b88b10fb9 0x4843454877963a 0x18664d3861911ba)) (q (w 0x32543278333192d 0x1e3c372803f0c32 0x214447f88b9132e 0x22340098b1d1202) (w 0x208c1ad88a506be 0x1e2c45887dd06c6 0x2c745ef82870502 0x23b449185270026)))) (q (q (q (w 0x106c47688770836 0x260424b46199246 0x200446e870b0272 0xedc2b380d907ae) (w 0x2ec55c8a8909d2 0x23458e8619121e 0x22941af888d0026 0x168c1b1882306b6)) (q (w 0x282421a84968c33 0x20ac09c86770d72 0xedc52f80d911ba 0x23458e8ab91512) (w 0xd8c411835b114a 0x1dcc56288dc8d17 0x19cc260892508c2 0x105c20d899711da))) (q (q (w 0x2a9a372cb1d1202 0x1b92385c82b0272 0x208c2d186190d16 0x107448e461986c6) (w 0x30fa30cc6190d17 0x9842b546e59646 0x15d42d342618c52 0x24943a583310c52)) (q (w 0x2c7414180710cb6 0x23d2141c013114a 0xccc189864f192a 0x23fc45c813506d6) (w 0xc8c4118b1d10a2 0x1dce00980710d82 0xc6c3c5c33303d5 0x39c03b82a30ca6))))) (q (q (q (q (w 0x266449c818701ca 0x1f7600986310cbe 0x22e430c88cb0ee6 0x208c58e885111fe) (w 0x1edc1af888d0646 0xa1c144828110e6 0x268a141c8a50506 0xa0c3454619963e)) (q (w 0x12842268aec8d17 0x2374090846d0aa6 0x266406c89a3030e 0x208c58e86311016) (w 0x193a3b9c0130646 0x60c64a831b0666 0x18c432f82a311ea 0xcd432d42a38026))) (q (q (w 0x1b0433882a304fe 0x1bc039801300e2 0x214447f88b90ee6 0x22341918823163a) (w 0x1edc452800106be 0x1b94492465b8d16 0x1dce009868b963a 0xdac49189571505)) (q (w 0x13bc1988beb1017 0x2e9c53c85250f26 0x9d413c87730b16 0x2c4213ac013163a) (w 0x14940908ba70492 0x17342308605093e 0xc8c4118b1d1506 0x1b144a986c10cea)))) (q (q (q (w 0x1b1438588dc8d8b 0x208c58e86cf1246 0x29e427780130646 0x19d42c5856f076e) (w 0x24044d686c113aa 0x1e02362c58b0ade 0x14f61d8862f0a7a 0x4c58e8c1f174d)) (q (w 0x145460f827a8ee7 0x13bc29e86c50ee6 0x14f60098b1d14f2 0x2fac27783591595) (w 0x202c317858b1202 0x2e9c29287930662 0x4c58e853d04e2 0x4c34582751196))) (q (q (w 0x2c0a13ac001123a 0x4e446e83598882 0x214447f88b90fba 0x232c1918823163a) (w 0x237229ec385111a 0x15142ae812117aa 0x95c1278259063a 0x23e439b86310cbe)) (q (w 0xcc45da846c8a8b 0x30fc1b580d9124a 0x151429e821d05d2 0x1b0448b88cb163a) (w 0x4c31886b100e2 0x95c33e453d911a 0x39438187dd03d2 0x4c3188999030a))))))) (q (q (q (q (q (q (w 0x2c7429e870283d3 0x92421187b68a7b 0x208c00986311332 0x1282211cb1d0646) (w 0x48409c88dd07de 0x108e19188230846 0x208c58e83bf0e15 0xc441b5468b8646)) (q (w 0x1b16009821d05ca 0x26cc0f483bb15a5 0xdc30284750a5e 0xccc47c87370eda) (w 0xdac19886270b9a 0xde00980710d82 0x10a418380d518bd 0x248c42f85f316e2))) (q (q (w 0x288c3778627006e 0x30fc1b589250662 0x2c0c60b844d121e 0x13a4156854511da) (w 0x308c2ba80710d82 0x14f41c4868b11ba 0x9f448e84231202 0x21cc1af888d0e06)) (q (w 0x214458e83231046 0x24145c788b911fe 0x245c00986311332 0x196c465828304ea) (w 0x259c5414037914a 0xf5c2bf40d58062 0x9d605f89f883d3 0x269a141c47d08e1)))) (q (q (q (w 0x2c24216442381c2 0x14f61eb893688fb 0x9222a2cd0709b9 0x205a2bfc289128e) (w 0x196e68287d1034a 0x209a345ca3311cd 0x1c2e40f8821162a 0x23620fcc01303f1)) (q (w 0x118422947739522 0x1ede5fe88168f03 0x1b323eecd2f11c9 0x2562405c19b0152) (w 0xf6c27448518f6e 0x1bf242fcb3d1572 0x1bf6411881d1462 0x1d3a122c2450ad5))) (q (q (w 0xfbc205482392a6 0xda6009836890ef 0x2eba446cd3b1025 0x110424f48a58026) (w 0x2f1c20d83589163 0x996280826486b3 0x2fba45cc5e50b89 0x18e461f48c3870a)) (q (w 0x23560df8b2a9197 0x206a46ec64109b5 0x28746a6481b943a 0x18fe31f867091cb) (w 0xab2268c0c309a1 0x18e456a48ed83ee 0x1a5e0ec869691fb 0x183a47fc19f1525))))) (q (q (q (q (w 0x18e43b5460f89ee 0x18d631a899a8ed7 0x18a2321c64317bd 0xdd405a49018b2e) (w 0x243e0df84e0816b 0x24aa23ec38108f9 0x7645a149178766 0xdb6009836c923b)) (q (w 0x248e0c486750d82 0x1aca09fc63b027d 0x18e431046b38c66 0x190632089408c43) (w 0x280223ec38508f9 0x1704235492b926e 0x12c425786d6925b 0x24ce6298c1a895f))) (q (q (w 0x24f20c7c18f104d 0x5243f649378aee 0x12f624384bd0942 0x133249ecc091131) (w 0x349447344cd8bce 0x124e21a84929283 0x21fa2c6c58d1595 0x21a4a3c7cf01c2)) (q (w 0x5ea043c8271a1a 0x13e0b1815f009e 0x22520afc26b02e9 0x9ae40988bd0272) (w 0x22624a9c1390cf1 0x234444087d10846 0x31ec1254957902e 0x25ac68a81868497)))) (q (q (q (w 0x113c16185ca92cf 0x25a602981628587 0x2e005800f0135 0x17ba04dc1ab12b1) (w 0xf24acc19b02ee 0x250c302496b8512 0x1e463c888eb11de 0x25de40e8c3b1049)) (q (w 0x165c37f83b1085d 0x190448f442f8b5a 0x9b45b9498191de 0x147c1ff426d9972) (w 0x108c3e6451f8ab2 0x204c45e887d112a 0x208414487989337 0x21464288816933f))) (q (q (w 0x22a24d0c4ab119d 0x268e50f87ed0686 0x5e22f6c5ed17f1 0x5d24d5c04d12d2) (w 0x268445e404f809e 0x17ac190862682eb 0x268623583b10712 0x9962b482650ae5)) (q (w 0x24924d6c0130ebd 0xc7418f8339055e 0x1fd40d887aa863b 0xf743ac492599e2) (w 0x13ac5a082648eb3 0x17a62f4861a9393 0x28d405f81e50b95 0x2d741ee846d093e)))))) (q (q (q (q (q (w 0x45a30dcae90896 0xe224e5c0330386 0xfb44dd49cd9202 0x274604b80009377) (w 0x38a4eec34312dd 0x1c6440749df8836 0x278e009890a93c3 0x15dc5b0498b9316)) (q (w 0x25b6009896c93d3 0xb6608e82d9022d 0x225c0948c630fd9 0x292c0c249eb98a6) (w 0x27be19b87f093db 0x23b62c584df11d9 0x1e822bfc1a90afd 0x33a443f49f98352))) (q (q (w 0x28061498ca893fb 0x282e410819f0ffd 0x142a0adc15b0b4d 0x12b40c5450d8a1a) (w 0x28362d78a128b4f 0x2faa130c59304c1 0xb5c3d74a1187e6 0x32e44fd8cb10766)) (q (w 0x110c6378b388767 0x1636618858c8f5f 0x27ee3de81b30fa1 0x27ec0dc81af0fe9) (w 0x2284272889e93f7 0x285e5dd88889427 0xeca50dc0130a39 0x6a4410426d84da)))) (q (q (q (w 0x27e440643b38f6a 0x6a4657879493f3 0xf6c3cf4a1d834a 0x20c0788198943f) (w 0x288609c849681e3 0x23ac474868b107d 0x288e64c85ee907f 0x2af24efc9df0bdd)) (q (w 0x6f440141f583ea 0x7fc5b484129453 0x14cc3a7830f185a 0x1c43b686051876) (w 0x32044fb87250dea 0x12e4514847b1906 0x1f943fb8b91096a 0x173c30b863b0fde))) (q (q (w 0x331a209c7f51006 0x30ec299866f0592 0x160c2e7863b0c0a 0x1acc18785810dae) (w 0x1f943fb874f12de 0x173c31a863b0fde 0x11ec038876d0a67 0x1fd4401863b08ea)) (q (w 0x1fd420984d70826 0x181a209c8030c76 0x18ec41185cf0c76 0x14c430244d79006) (w 0x9143f445318c76 0x115c4a284e31346 0x1db42ba85310a66 0x135c038896f0d66))))) (q (q (q (q (w 0x185c31d86350ffa 0x1e5a122c8030b9e 0x13840cd81cf05d6 0x1fc20e7c8030826) (w 0x1b6420d83e91096 0x28dc2b687970dc2 0x1f943fb836f12d6 0x241437886c10fde)) (q (w 0x1db461d848108f2 0x66c2e7863b00e2 0x6f412287bd09c2 0x73e2098803039e) (w 0x2082122ccf70ad5 0x1b92175c827062e 0x1f40cc44138c72 0x24b460b44d7828a))) (q (q (w 0x2e0c5b683890762 0x64a298cbdb1422 0xe22299c1df185e 0xe04566458190ee) (w 0x87e10f84d88b07 0x22e42e3844f0ea9 0x5540f245e58bca 0x2b7424f80ff01f6)) (q (w 0x6fc26b40ff8896 0x17962f28cb8837f 0xe7e1cf84090b01 0xe7a204c9d70921) (w 0x11aa2c0c6b90886 0x3fc2a6460794de 0x11aa07fc44b14d2 0x17f2266c389099a)))) (q (q (q (w 0xb0a31cc46b0a26 0x18e623586390a26 0x7640ee8c191091 0x23a416e88be8c77) (w 0x614039851085bb 0x6a44b5466f8312 0x1d1429c46e18026 0xde1ad80368a73)) (q (w 0x125a372c1e91a15 0x2e3c09989390162 0xdc4394745920a 0x24e418982e6806f) (w 0x1d5631886b101c2 0x8a611489db1609 0x291a3f4c013131d 0x11da3f7c40b00ba))) (q (q (w 0x2da40504477961a 0xe8404a840a9047 0x1d447e487387ae 0x8b611689729173) (w 0x23d247eca1b1675 0x4c49c80a10626 0x1e0e009878291eb 0x2c2a482ccd306a5)) (q (w 0x127c21a84a1076e 0xaac21c85be925b 0x1d043a186470da6 0x1e52155c5890c12) (w 0xd6c3e2443996d6 0x10642c182ac8b13 0x13840cd80a08c13 0x18cc2c487c90672))))))))) (q (q (q (q (q (q (q (q (w 0xffa050c7e10fbe 0x1efc03a8249091a 0x66c25987bd0382 0xedc2b487d88b13) (w 0x28242c484911652 0x242c47c8999138e 0x10d43e786a70c62 0x110423084ef0f2a)) (q (w 0x1824215821f0026 0x1f843ea84e1055a 0x2d5a050c7cd0142 0x1064050421f8336) (w 0x1f8425989dc8143 0x1f222c4c0370fbe 0x1efc000835b1172 0x1624353c7bd0382))) (q (q (w 0x1e5420c87cd0336 0x2cea2c4c7e10856 0x1624270451d8a3a 0x87c1a187848b13) (w 0x10643e686a70966 0x66c3f0842b0f2a 0x2db42e6801309c2 0x1f0a10fc0a10b12)) (q (w 0x11b45ae88e504ea 0x87c3e783438882 0x87e20f87d5055a 0x1f64223851d0f9d) (w 0x2f02259c6330f9a 0xd5c5758ac70586 0x11ac1c584b309d6 0x2e0c22187df08da)))) (q (q (q (w 0x28420c82ad043e 0xb12050c7d50fc2 0x11b44d080c105f2 0x107c68e844305aa) (w 0x1f54050821f855a 0xbe63ea82ac858b 0x1ef43e4834b0c51 0x147c09481390aea)) (q (w 0x1f6427283bf064a 0x13840cd87cf1796 0xe1416284ef006e 0x1e543df80750fae) (w 0xbe420c87cd0856 0x110416843258142 0x66c3df8075064a 0x1e5420c87cd09c2))) (q (q (w 0x327a192c2f90856 0xd2e17c84190702 0xbe420c838109b1 0x156412a82aa8967) (w 0xe4425880430c7e 0x1b2c187873b071a 0x242c28e8b2914d6 0x13942be86310e9e)) (q (w 0x1d9c39642ab877e 0xaac187838d095e 0x10d43a7851d1652 0x2f2c3ec84e50966) (w 0x1ef4009834b0f9e 0x10ac3ca83251996 0xe1422a84190f9a 0x1f043eb84ef05f2))))) (q (q (q (q (w 0x185c2d187d30f96 0xdc05084e10336 0xba43e342ab858a 0x148c06c81010402) (w 0x18c41c586b108e2 0x4c2a8851d09d2 0x2a0c0c885f88203 0x40608087d915b6)) (q (w 0x2b6c51f8a011895 0x1d453580010fb2 0x1b3c08087bf03a2 0x1f5405084e1055a) (w 0xaac20c87cd058a 0xd0a050c09d0026 0x4063ea82ad083e 0x10ac3ca80a10f9d))) (q (q (w 0xa2421c40a18202 0x1f6c376803d0f7a 0xc8c3df80130142 0x326400980710d82) (w 0x295a01ec7190f92 0x109a038c075150a 0xabc4b789950916 0x2e1c01b40a18b9e)) (q (w 0x129c25489f68203 0x1f446248d048323 0xb1653180368557 0xabc3af8bad084d) (w 0x1e8403a887c85f3 0x1ee403a88cc864b 0xd2e070803c8687 0xda20fc50319cd)))) (q (q (q (w 0x111c01b44398b96 0x122e4de8036888f 0x1912257ca150a91 0xe4428e44b18d62) (w 0x4c1df857d0476 0x1476657834a8967 0x1c0a1e7c3cf006d 0x4c121451f933e)) (q (w 0x152600989928487 0x15f63cc81a50f29 0x15f40da81a90f7d 0x162609c88088afb) (w 0x172e4518b35113d 0xda318c1a1126d 0xae44124633940a 0x112e22580368573))) (q (q (w 0xda15ec2bd006d 0x171401b45c78b8e 0x17262e480368b8b 0x13a2275c4eb006d) (w 0x170401b44e98b5e 0xdbe009836e8b83 0x1372229c5af08a5 0x17ac01b44dd8026)) (q (w 0x180e00986028bd7 0xda302c0130c09 0x112401b44438886 0x113e22780368893) (w 0x18722d2c0130b49 0x4c26d461d8026 0x187e009861e89b7 0xdaa2f3c5e7006d)))))) (q (q (q (q (q (w 0x4c2d4436b8026 0x1a9e2d787788b53 0x2962277c5af09dd 0x4c42746d38b5e) (w 0x1d0e5b980368e5b 0xda3a7c01312c9 0x230c01b44df89be 0x1d9e57280368ebf)) (q (w 0x2e6a3bccc29006d 0x16bc11e47858b5e 0x1e565c18036847b 0xda0c0c181006d) (w 0x301401b479992ba 0x1f0e5c280368f83 0x167a3e2cb39006d 0x300401b459f8026))) (q (q (w 0xee62d783b88fa7 0x1dda3eac5af10ad 0x16bc17947778b5e 0x1146228803685e7) (w 0xda404ca69006d 0x21bc01b42418482 0x215e2d78916909f 0xda131c01304c5)) (q (w 0x280c01b42ed85da 0x22e6620803690df 0x17da265c0130995 0xd5c01b45f78b5e) (w 0x436086803686af 0x1ad2461ca55006d 0x4c63846b58026 0x242e635803691f3)))) (q (q (q (w 0xda48bcadd006d 0x4c2f049379972 0x96e009825a8bc3 0x2612239c473006d) (w 0x4c33849398026 0x25160098cfe8ce3 0x17e24aec0131329 0x2bfc01b45f98b5e)) (q (w 0xb06160803692cb 0x269a4b7c5af17f5 0x356401b49738026 0x32600980c8930b) (w 0xda2fec5fd006d 0x4c400498f95d2 0x192632480369003 0x1d82395c0130e55))) (q (q (w 0x4c10847618b5e 0x264e2d78a8e8423 0x2fda4cac01315dd 0x283c01b499f8b5e) (w 0x17ee2d785fa9343 0x23fa376c0130dd9 0x4c33e48ff8026 0x175e00985d68cfb)) (q (w 0x214a211c0130845 0x2e2401b48538026 0x15160098544934f 0x25d24c3c013130d) (w 0x16bc37e49758026 0x109e00984268dfb 0x15fa42fc5af10bd 0x16bc3c0457f8026))))) (q (q (q (q (w 0x186e30d80368f03 0xda476c8ed006d 0x17b401b49bd9392 0x17a62f480368bdb) (w 0x2d624b5c01312d5 0x4c4bb49c98026 0xc762d7831c92ef 0x266a2d7c0130c31)) (q (w 0x4c42846198026 0x1d663ac803690a3 0xda4abc01312ad 0x4c0ad42c38586) (w 0x1bce00986f282b7 0xda2f2c5e5006d 0x332401b40ff81fe 0xb7600982dc9337))) (q (q (w 0xda04dc0130135 0x160401b44cd899a 0x9b613680368b03 0xda3d7c7af006d) (w 0x4c29c49d79aae 0x14c629880368a73 0xda2c1c583006d 0x4c3aa46398c72)) (q (w 0x1d1600987448eab 0xda411c0131045 0x87c01b46098c12 0x28600980a0843f) (w 0xda009c01305f1 0x26744514037878e 0xf1e19b80fc85f3 0xa36148828d0021)))) (q (q (q (w 0x311a148c9a301f9 0x32324edc6c113ce 0x18724eec9e309ca 0x10d44a94a038672) (w 0x2284131889e940b 0x28562938b80941f 0x286e45186411131 0x13fa514c6411115)) (q (w 0x333c3d04a2d8662 0xd601a80a89463 0x173c35d89bb0c39 0xfbc30d8b029377) (w 0x1faa519c98f0896 0x28c44404a39835e 0x1dd20d8c1b30362 0x15e44174a31999e))) (q (q (w 0x29403e80830286 0x472521cc2b014b 0x3b41b1886d053a 0x34c37f8a43028a) (w 0x8ac08a429d910a 0xd341a780ed0ee2 0x2a414e817b11aa 0x5a44e5417b814a)) (q (w 0x18c07681990286 0x1dc2052c0a502f6 0xe40a1806719d6 0x66c51880a50066) (w 0x19c0d887ea80cf 0x19c51c87c680cf 0x6e45b58880814b 0x19e05280670f8e))))))) (q (q (q (q (q (q (w 0x332c44040a593f2 0x19c3d080a50376 0x19e03387a10d3a 0x2034052c36310b9) (w 0x67e3f5819f02f7 0x45608a80ed0ee9 0x33c41780f10ee9 0x67c031819b02d2)) (q (w 0x67c031819b022a 0x4546798bc6822b 0x4560cf819b110a 0xd4a08fc19b023d) (w 0x5da0d8c26706ba 0x47214ec19f0336 0x6c414e814501da 0x30e408f80d10eea))) (q (q (w 0x19c0cd81150152 0x20c4174115833e 0x30e43ba408380fa 0x47c06780830363) (w 0x20ba08ac115033e 0x45c067816901e2 0x67c031819b01da 0xd4a078c19f0362)) (q (w 0x6540b8811f84ce 0x1f40a280a906ba 0x66c64c877501da 0x444078819f00ce) (w 0x13843ba4111822a 0x56c13485d4828b 0x21e40a38339182a 0x1dd41ae84d70332)))) (q (q (q (w 0x1bfc5e387711116 0x2a413e822b132e 0x4540338891110a 0x45c06982d901e2) (w 0x19e0cf819b0222 0x33c03380830289 0x67c0cd8111022e 0x1dd4044885c80cf)) (q (w 0xc2a041c19f1872 0x30e40cf408985ae 0x43c46a80ec81e3 0x66c3ba81430332) (w 0x20c0338033033e 0x2944fc406781e2 0x6d43d0406780ce 0x19c0d287c68107))) (q (q (w 0x2034487808281db 0x19c3e3819f01da 0x20c0dc88808107 0x2242041c0670f8e) (w 0x3b643c80830826 0x222c5b5896b0f41 0x1bc403840f18106 0x21f4088c3870cba)) (q (w 0x1e8440680830832 0x2960788b6b014a 0x3c633a86e900e1 0x456292853b14e5) (w 0x50e36189f50c39 0x62a0a2c35b0b65 0x25444c7415b8956 0x7ec15680310dfe))))) (q (q (q (q (w 0x137c31482671846 0x4844ae41698b32 0x1aac49280fc82e3 0x18a419882ad0dde) (w 0x1d4c0fd85f10b32 0x6cc2708898832b 0x67e3f680fd0336 0x311c0bf836300bd)) (q (w 0x17dc198895d01fa 0x5a432286b1032a 0xd24198819f0002 0x5a40ca85f7069e) (w 0x1bbc19185ee80bf 0xcdc65e41699932 0x2284097817f90a6 0x3f2097c8d90ffa))) (q (q (w 0x5a42cc819595ae 0x18144aa836a82d3 0x6c613e84fe833f 0x6ce1738c8905c9) (w 0x21e443f85af1019 0x274c0d58014836b 0x9a614a80008357 0x202416280c1122d)) (q (w 0x20bc05f8916853b 0x263c24f805b1172 0x162c3a142d78896 0xd2614a8a108617) (w 0xd4e0a5814f105d 0xd760418a291101 0x12ec5b682db0a65 0x23ba147c293051e)))) (q (q (q (w 0x15dc4ee429399a2 0x1666297860489af 0xcc419c862d1211 0x227407e85010a06) (w 0xdba280cc990e32 0xd8c3ee4503938a 0x216c46580010a02 0x227409d86c113e2)) (q (w 0xd6c0fe81f703f6 0x349c4e941f78002 0x7f620484da83f7 0x38a204c1f70061) (w 0x1c12280c19b02e6 0x2bf42c045b38272 0x20aa2c0c50510be 0x27ac2ab45b38b66))) (q (q (w 0x14c02685008bab 0x14402d8172809b 0x23442d9889880a3 0x14060e5805080a7) (w 0x102a2fbc79f0001 0x72454a40cd819a 0x6c60d8827a8d3b 0xb420583b703f9)) (q (w 0x110c4cb402d804e 0x101c2b941fd83ee 0x2203c1e103ca 0x3dc06184070122) (w 0x25cc38c88328d57 0xf6c35f883b0356 0x36407b86ab0816 0x1aae0fe84690186)))))) (q (q (q (q (q (w 0x188a382c4ab0059 0x17062e087438ac2 0xda3bac6f304f5 0x8cc627810d05a6) (w 0x2e343ba8bc904e2 0x7dc4d0830d0b82 0x225c33789f6806f 0x12e4456883911a6)) (q (w 0x252c32e8d0d0956 0xe1c2ab867f08ba 0x255c01b88510316 0x940fe81a301b2) (w 0xed41d4840b0056 0x11a401388770712 0x414000835b0886 0x7dc06183830d56))) (q (q (w 0x14c4f584ca804b 0x209c3b5880e806f 0x21d45208037101a 0x3641ad816303a6) (w 0x41400481a3086a 0x30c3c08a83076e 0x20545fe802c806f 0xdc000402d902e)) (q (w 0x414013840b0866 0x118c1c280c30706 0xde2348025047a 0x274c0a68ca71065) (w 0x43638c8001143e 0x43441d83db0199 0x2a0c21940cd90a2 0xdc07b86cd019a)))) (q (q (q (w 0x8f4061878101b2 0x169201bc469004a 0x4ec2ba85270e96 0x19cc37c856b0e46) (w 0x1cb2066c1e51506 0xcbc2ba83b70662 0x484419856b0ae6 0x53425589ed0212)) (q (w 0x274c41d8c69019a 0x28d40f781f11086 0x31d435f81ed03ca 0x1e0421a80d901ee) (w 0x11a4012823d0186 0x1f3c5678896819b 0x12e4456883911a6 0x62c33f8d0d0e0a))) (q (q (w 0x14c00b80d90aae 0x102c1db871901b2 0x4140168469004e 0x10d40618383019a) (w 0x14e38c8052805b 0x42633987431679 0x4364688b930cfd 0x341c4b98c471019)) (q (w 0x1ac400080d906b6 0x436086867f0c8a 0x4240868053102d 0x107420583b7005a) (w 0x3640668105004e 0x30c3c08383086a 0xdc2348025047a 0x3dc0fd4025888a))))) (q (q (q (q (w 0x9432d80c3004a 0x962348037108e 0x15ca016ca1f0001 0x9c01681e103ca) (w 0x30c0128a7107ae 0x349c0c4402588d2 0x1b401386bf13a6 0x102c016c0c301b2)) (q (w 0x17dc23483870cba 0x2cc350403788d2 0x16fc58580410596 0x5c05e85570842) (w 0x20bc0418889142e 0x1ab4187882d10f6 0x224a029c3270e6e 0x95411d80cd86b6))) (q (q (w 0x2372084c55f0ab2 0x23a40a08655096e 0xabc08488b5122a 0x16fc27d81db0562) (w 0xc3c09d87150842 0x42619387370d5a 0x4241ad8c471425 0x68c05e85570082)) (q (w 0x1ac406c801701ee 0x1062748b3d0c8a 0x7b40f7829f04f5 0x4029804103c2) (w 0x3641c3865d005a 0xedc24380c3086a 0x11041e683890752 0xdc1ec8445167a)))) (q (q (q (w 0x112c1c1802509d2 0x7dc220803103ee 0xb60fb8441132e 0x17342798ad9104d) (w 0x1cdc20a84210ab2 0x207c40e8327145e 0xe242228b3d005a 0xdc1db83cd07b2)) (q (w 0x10d4225844109d2 0x209a016c1f7004a 0x25da01bcbfd0c6a 0x4ec3b684ed10de) (w 0xde40f8821006e 0xdc020c2a105cd 0x1914358881701b2 0xe0c012802d101a))) (q (q (w 0x36402085c6806f 0x13b401b85cd101a 0x941c186450d62 0x16fc15789e0806f) (w 0xc3c21a8037145e 0xe0c406881d0d5a 0x2a844134037804a 0xc9c39b8af90ab2)) (q (w 0xedc4e8840a8083 0x10d43c08a2f0082 0xc2020c815103e 0x207401b80410886) (w 0xb401284690186 0xe7a018c1f7102e 0x14142228a7b15fa 0x191435882e8806f)))))))) (q (q (q (q (q (q (q (w 0xdc4e885810402 0x203406180d90886 0xbaa01bc0310706 0x1f5440f80bb1312) (w 0x1060fb838509d2 0x188c366876b104d 0x10742d5835b101e 0xac29281970082)) (q (w 0x1e042748b3d0a32 0x20340188037047a 0x11a41c180c301b2 0x25d2018c02d004a) (w 0xde3b588a70b9e 0x10647085b31151 0x14e43f85b310f1 0x188c3668041006e))) (q (q (w 0x16ac3cf835b076e 0x14640cb87870a4a 0x191201bc41d09d2 0x1b34020c0531002) (w 0x2443cf87ef076e 0x107401b821906b6 0x86201bc95f0402 0x14e015835b032e)) (q (w 0x1a7402985ef0ba9 0x10cc040840b00b6 0x257c0158105006e 0xc41c1843501b2) (w 0x9427480c30f02 0xb4234823d08c6 0x66c02885ee8057 0x1fbc1db8041006f)))) (q (q (q (w 0x36400080910f3e 0x8f42318031086a 0xe0c012802d08d2 0x1ab415783de80a3) (w 0x1d2436f883309ca 0xf945b2882f00a7 0xe14061843500a2 0x2cf40168469047a)) (q (w 0xe0c01284e90056 0xedc020402b8e32 0x1b4000879f0fde 0x36438c8435017a) (w 0x11a40188025005a 0x7dc4cb40518706 0x110c02886cd00b7 0x3dc0d140518056))) (q (q (w 0x1b452340818356 0x30c06c8081017a 0xc4012802d08d2 0xac221899700a2) (w 0x6a405e402583ee 0x9c0468097002a 0xae06180d900da 0x11a40158d51148d)) (q (w 0x3542015c1f7004a 0x1034267402d83ee 0x106c04c4031805a 0x11a40158031004e) (w 0x9c203402b804a 0x2002013c02b0186 0x138432280010336 0x36435f81e1105e))))) (q (q (q (q (w 0xc601283830186 0x311464c8a2d0c4d 0x146277827b04fa 0x66c0e8816f02f1) (w 0x14411f806b09c2 0x118423184190836 0x1460fb81610886 0x8b4184861105dd)) (q (w 0x2cf42b3827b03ea 0xd6c0b180510a42 0x106c43b840b14e2 0x7dc0b084610832) (w 0x9c01880f70002 0xe0c06184450056 0x102a013c02508d2 0xae02680e30a02))) (q (q (w 0xac28f835b0081 0x106c0b0841908c6 0x1e7c01683b700ba 0x9c00481050002) (w 0x3641c18469004a 0xc8c0fb80c3086a 0x9e330858c804b 0x582015c1f70711)) (q (w 0x7dc560402d83ee 0x1060fb8b1a8063 0x1de2026c1f70559 0x7dc008405183ee) (w 0x360fb800c8023 0x262202ec1f71549 0x7dc3bb406b83ee 0x25e0fb8bc68103)))) (q (q (q (w 0x261204cc1f7189d 0x7dc32440bb83ee 0x4360fb86fe8213 0x3520a0c1f704bd) (w 0x7dc1ac40d583ee 0x58e0fb81de82c3 0x27320cbc1f71255 0x7dc21741a383ee)) (q (w 0x74e0fb84cc8357 0x18220efc1f70a65 0x7dc10f41ed83ee 0x7c60fb828c83df) (w 0x2a220fac1f7051d 0xfea0fbc6b9004a 0xdcc1b883870de2 0x8660fb88ab03fb))) (q (q (w 0xdac10fc3310f25 0xcc465b819e845b 0x162c2d687930a4a 0xdd41bb8a8a8467) (w 0xdd41b98a208477 0x8ee195823a84bf 0x22aa138c44b1321 0x97c456827107f6)) (q (w 0x278c4e38387171e 0xd8c408837306e2 0x33411d835b1126 0x6ec1b740cd90c2) (w 0x16b413e86450d96 0x1064457841d0f4a 0x1ab455b850b0a4a 0x1cec2ac857506e2)))))) (q (q (q (q (q (w 0x33445a837713c6 0x22ac1b982191166 0x333c3e541fd83fa 0x6b40d287a5115e) (w 0x2b5c1b542198352 0x21841b188110432 0x1b2c39d87890aea 0x2c3c45d864513c6)) (q (w 0x33445a89e30e76 0x7f445b837706e6 0x3341af887a819b 0x7f61c0804c819b) (w 0x127a066c0cd10c1 0x2020c3d10082 0xaa109c1010426 0x9dc1ab83f1076a))) (q (q (w 0x2a1c3cc810106b6 0x402109c21309d6 0xaa080c213041a 0x13ac1f8820d8762) (w 0xbb430842138202 0x84a10cc2130bce 0x20a43e1423b8886 0x1f145af841f0a7e)) (q (w 0x8ec27585c50426 0x514461425f8432 0x11b4559854f05f6 0x18cc12f85a103e6) (w 0x84c3e2838107e2 0x51611d821909d6 0x3c10cc40507c1 0x4041f88473028a)))) (q (q (q (w 0x2c241a8414589d6 0x189c16a8321080a 0x51453c85930bd6 0x18cc23982130f8a) (w 0x303a0a2c10109d6 0x10c40158b6b0bd6 0x167a109c2d50762 0x259422481e1048e)) (q (w 0xe8c1cc802b0bd6 0x162c0a283290426 0x832109c1010b22 0x13ac2c882130f8a) (w 0xb456542138202 0x13ac10984df0477 0x8ee275823a8427 0x8ec1c284050535))) (q (q (w 0x40608084eb0fa6 0x13ac3e2832906ad 0xfcc015423b828a 0x213a12fc23b0202) (w 0x1594109837f009a 0x97c11d81450202 0x1dc09b81868203 0x33406d8124826f)) (q (w 0x5164528184824b 0x84e28582990b7d 0x8ee0c3893f06dd 0x3165de83d70189) (w 0x57212fc4410055 0xaa138c4a10fce 0x110404b428d89e2 0xaa147c00f0a9a))))) (q (q (q (q (w 0x113c0f042998302 0xa7e12f846c8537 0x2372156cb010309 0x62a169c1bb0a06) (w 0xd1425682d586ce 0x214a175c281050e 0x2b2401541af835e 0x11b45a2829a85db)) (q (w 0xfc42c887d307aa 0xa6e275818105da 0x3c22787af00a1 0x232c451405189d6) (w 0x275c17642ef9242 0x784123800085db 0xbb41f88b4500a2 0x17a44de405189d6))) (q (q (w 0x14427582ed07aa 0x7cc12540518536 0x269c15e8277042a 0xb0c16086390872) (w 0x2d1402881e1089e 0x14627582ed07e2 0x14b428583ab0c05 0x7ce5f286d283c3)) (q (w 0x3340c883ab11f9 0xb9c4f98184842b 0x9de4338afa8497 0x3f2107c543041d) (w 0xaf6505829b85f2 0x52c50581590535 0x6b4410415382a6 0x54c226849e82b3)))) (q (q (q (w 0xa6e077846c82a7 0x214a160c4e51229 0x22c0cc42c393b6 0x3bc1e7408b8386) (w 0x1c1c3aa80c88387 0xe0c44587191146 0x13840cd81cb0fb6 0x326191882102a6)) (q (w 0x228c38382af0495 0x41ad82bc85db 0x3062064c3230192 0x316215ec3bf17d2) (w 0x324475874f089e 0x20840d683231042 0xbee06488eb0646 0x32417d829b1291))) (q (q (w 0x12ac26542fb889e 0x122c3ed8921034e 0x11b406c80c101de 0x23ac191882111b6) (w 0xbec0a9844f0192 0x1e06680068183 0x1952064c0cd0ca5 0x33434a41a7819a)) (q (w 0xc26066870e85f7 0x1b5a186c0cd06f9 0x3344fb4321819a 0xcae06686d88653) (w 0x191a197c0cd0d0d 0x3343254351819a 0xd66066873e86af 0x26ca1b8c0cd0e51))))))) (q (q (q (q (q (w 0x3340914373819a 0xdd60668bce8247 0x320a1bbc0cd1901 0x33464a437d819a) (w 0xe6606685108713 0x12da1cfc0cd0b0d 0x33432643a3819a 0xf560668b12876b)) (q (w 0x176209ec0cd0279 0x33448e43db819a 0xf86066867c87bf 0x1212151c0cd0545) (w 0x33433343e5819a 0x10360668538880f 0x12ca20fc0cd0cdd 0x334672442f819a))) (q (q (w 0x64606681908867 0x26ea21cc0cd08ed 0xd8c41040cd819a 0x112604886f886c7) (w 0x27aa239c1651265 0x6842d3447782fa 0x121600789aa8343 0x122e3668a1d01c5)) (q (w 0x18a2259c1270fd1 0x11040cb8a9d165e 0x1640a7835b0936 0x241ec8ab90706) (w 0x220c1f041978122 0xacc40688890106 0x1ad44ae81db0552 0x80410b8a0f0436)))) (q (q (q (w 0x7a40d8838b0012 0x268c090879f09de 0x1644ef835b032e 0x2441ec8ab90706) (w 0xf644c7814f02aa 0x246365836a8013 0x261ec80090941 0x1fac44886311101)) (q (w 0x22820cbc88910f2 0x20d8c91b1196 0x324468d40098012 0x1f9c00481e50012) (w 0x23c40d6882683b7 0x85e1a8832883d3 0x1adc0d68b6b11e1 0x6a43dd421b904e))) (q (q (w 0x2e020d4c8270436 0x1b843d1421b9316 0xf0e1e1893a86b7 0x177406582a7059d) (w 0xd5c19786810666 0xd8a065c2070d1e 0x228c199864f0712 0x1f6a153c84d11f6)) (q (w 0x6b40d288eb1872 0xb3e4108a0b0766 0x47406780330df1 0xdb21b1c1c90232) (w 0x384176436d997a 0xf6602186968767 0x1ac411c86c50545 0x19144d685af0d82))))) (q (q (q (q (w 0x213447d87030276 0xcd407e44b7922a 0xbb407388db096e 0x228a266c8a30e0e) (w 0x1ed2267c70712ba 0xe2401f806f06c6 0x21340c3818501b2 0x213432787070a8e)) (q (w 0x13321b1c2f911f6 0x33ec49b84df947e 0xcc41b18305060e 0x228c19c892105f2) (w 0x1f6c1d9893686c7 0x228c19c892106c6 0xd4432743638662 0x13ce27588c289e3))) (q (q (w 0x2e9a280c1ad101d 0xc0c08c4503852a 0x128e0a584a28607 0x2db417b85f503bd) (w 0x91e1238cd68a23 0xdba28ccb751115 0x38412545338d82 0x14fe02184068a73)) (q (w 0xdaa29cc2af0a71 0x6422a3ca9f136e 0x4dc264854f8712 0x2164483865d1386) (w 0x183c302455f8956 0xcac1e281a68acb 0x24e424a80190876 0x4a44c385570e56)))) (q (q (q (w 0xcaa094c387171e 0xfa40c544958ada 0x159e1c386f107fe 0x741d583510321) (w 0x4cc24683fb07fe 0xd5c0754191826e 0x19fc23a832881d7 0xe1c32e81370712)) (q (w 0xcd410e828a891b 0xdac3a882e50666 0x3dc01982d88b03 0x11340a58aa885b3) (w 0x20140e787fe8297 0x245c077854c839f 0xe6c01545878896 0x167e1fa80a88b1b))) (q (q (w 0x1b32280c5011131 0x1686191819b09c2 0xcc32d8b6b05e9 0x88a019c3230b42) (w 0x18a40d4897f0ade 0x50413e83f307de 0x474115800d04ce 0x1674015859f05b2)) (w 0x34c08682cf01ba 0x196c01980f7022e 0x32640cd86cd0bde 0xd8646))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(3,1805962143481282566),(4,14698537099),(5,927828394523099279),(6,1105953),(8,98967590600843),(9,8080196385067437056042),(10,657604719695413264),(16,139104932995150),(18,14161666199),(19,132506923581645),(21,14228750536),(22,15101231311),(23,1040418382992457758),(24,14228742294),(26,53198971783196262018416775),(27,8265055662617587179553),(30,15100739608),(32,71032472504116885889171594),(38,16175079636),(39,539798683504857145659517730962),(40,129208119640178),(41,4746653355892999837050313785360439),(45,14228775057),(46,1139547610761756872),(47,1139543211574140983),(50,1121530463070601422),(51,100065826226209),(52,7563885732483294199953),(53,9335174029561348849864),(56,12323713114164265476113),(64,9335169523211465982067),(65,12214255649),(67,7018337715373481954060030612308060),(68,1116996623853338792),(69,7637668203529170501777),(71,1139531116543705242),(72,29058629664),(73,1342130966025822218),(75,15101231249),(76,98967590625448),(77,53332488216593),(80,37783396492986988374745143),(81,623994322212017044030004527136),(82,123707273224246),(86,13289054361),(90,2028471242300489109506482273075206),(92,1121530463808766035),(93,123708950888562),(94,17594266599438),(96,1080944732324888602),(98,9298240006267967594703),(100,1823976541990764550),(101,38091735754146744303198525659444054403482143244294),(102,517249969361716922252418954640481151582236),(106,1139543212648259791),(107,104576695564622343550132250),(113,86871888756769),(117,16321753051493542756696070),(118,138550948839478),(120,1860030078961049617),(121,1441220604195110944),(126,491552),(127,8080511673881502826610),(128,1058472921126355058),(129,1139547611097325726),(132,1040451924674576498),(133,4612231017210124402720),(134,16174973073),(136,43432857034769),(138,111230362932560310414999606),(141,11806925115755695177760),(143,1135011022429913265),(145,15089589791726120427526),(146,15089589791725851959306),(148,1282438506385870561152142138621458365651607581),(151,579421831705618386133667209248),(155,10551947481160811274251),(157,413),(158,14942272559708702466054),(159,66528037625944),(160,98967926169768),(161,1445724207648178236),(162,270233571908861974),(164,707150362641645626),(165,1058466322848129171),(166,1134987379708313724),(168,86446239720617418101612566),(169,131956093378672),(171,139104932995279),(172,1080950779504500769),(173,68725987041312),(175,76169189635252962353954964),(176,1053966022561333393),(177,98967590600871),(180,16980517037),(183,1548320),(184,698121168188039223),(186,9298140911124588765262),(189,12214255646),(191,4243016879569929216026),(192,139103389261938),(194,1288047087694594070),(195,1288047087694594062),(196,1288047087694561294),(197,6510313504),(198,1139543212648210630),(199,9297870661063897899023),(200,3724613747799689189566023328765101580881223707),(201,1121528813870399654),(202,16980475936),(203,5111746643765315411758915523100703),(206,10551785325185745502233),(207,544999333566054432),(208,53332421107741),(209,1139543211104600252),(211,1841990940500246534),(213,626470506219332373586554446000),(215,175925820104729),(216,11807051242935553966112),(217,11438305440069153341480),(218,65893320177534707198853134),(219,1008919576832491553),(222,68727597850712),(223,716158662482206859),(225,10268860530),(231,9298276037809067155484),(233,9187518995683692052594),(234,80273610948643),(237,1058466322848497798),(239,9187564043223227007144),(240,113652235457531251960594505),(241,98416089710726),(242,124804368777350),(244,1135030262003892257),(245,14905419600110310195234),(246,132506588029042),(247,139104395993202),(248,810745251450986635),(249,76171514159228618041065587),(250,1121528813869998255),(251,1892559),(252,369),(253,8264852994036614610977),(254,16175079625),(255,194620672491619),(259,1324087979945549830),(260,1324114368224616454),(262,14228750535),(263,136904701190279),(264,4564002723181297032928555589623839),(265,916183833466578105988018880562),(266,960673812940915499691307376719),(267,247613398103517339262421909510),(268,981896882577531018),(269,517972787999858726),(271,139104396075069),(273,1053965468711075873),(276,37781108803955435071840270),(278,1441290985154633760),(279,16712106153),(280,2914918847612801204238),(281,9335137998011657822240),(285,216190376380416014),(286,119860996128883),(288,9187577556224219463794),(289,7584153648),(290,9298240006267967348906),(291,1062978719373975691),(292,10551893412126692425745),(293,2029367045683685834774),(294,1053944578930204810),(301,202317723312173),(302,1008926173902356513),(303,120410684883144),(304,139103993348269),(305,517972787932479526),(306,1058470170803470504),(308,16174686353),(309,8043708259925788049435),(310,16980582514),(311,138554573168781),(312,8080583733674698309770),(314,14698078355),(315,127007083249814),(321,183628508815374),(325,277328793864097631546246447120),(326,120410215104712),(327,68010157864983578440507531),(328,138550948626464),(329,9298276029017134923869),(331,8892168412026620747834),(332,1139534964230520946),(333,14094114963),(334,1017933924792713330),(335,120410215088278),(337,16616546745664767841152857628687286278),(339,39880612835046621321395870992745816074),(341,123155503128600),(342,18136064199188913963876374),(346,11289668611578937106450),(347,11289920815357093109778),(348,9150296712870456139806),(349,2515308503280075520234416035397666),(350,7383693401798483610300884095459404),(351,131955691208848),(352,8855491060922825105507),(353,4243016879569929216022),(354,124259512238194),(360,8080619703639388446734),(361,508960090381221905),(362,53332488462385),(363,120408737988662),(366,70730425516595134570651674),(367,87421308977176),(373,20605326094568736334550798092787392546),(374,4868318102952823195197803130511382),(375,11807051246234088898592),(376,981871590655082529),(377,1139547061341495411),(379,136905372278937),(380,1080966175620202557),(381,61147003124512628533347503401696133192),(382,53332488683552),(383,4868357723079779336615812139311130),(384,32438948806682),(385,9187302795410364612756),(388,307039356319764441765379637276),(389,1139547611097555058),(390,1805998431794724936),(391,3449203),(395,68727060914280),(398,94909974516707936260407322),(400,1824012830304206920),(401,159),(402,7600878292668978028559),(403,416),(404,1747451636638908488),(405,1837523629186318408),(406,123155504037921),(407,1769969634775760968),(413,981871590654828571),(417,9150512881256066441231),(418,2515266397298923014271456770277404),(419,63228495937586),(420,9187564043224904753297),(421,1013393482733314071),(424,1751918947952836614),(425,8080493645739030790198),(426,128108541395150),(427,1769933346462318598),(428,14942272545964605792262),(429,837748703111888927),(430,1080987068085764150),(433,2776769484514542372688365459945816239288614943),(436,491568),(437,21475328032),(438,34758831188952051725107226),(439,21475229728),(440,15089702383366206349318),(441,299613227610234533879222730786),(442,33853944816845430664527916),(443,14942425704640249831496),(445,1058472916629209118),(446,15053106169082507141192),(449,183),(451,428),(452,14351814606019314769930),(457,1468216364308684806),(458,1468229558448218118),(460,14351832620417824284678),(463,37480722275694266527842348),(465,15052993577442286829597),(470,891425031574052344718489354278),(473,4868318102952823195197803130511385),(474,34456525915544701768908806),(476,127008224387187),(480,2028466290842674116885172300431366),(481,13355924648407215857675),(483,3959685149),(484,12175328513094859710474),(485,136904701190297),(487,10067533938),(490,1825612476385536330874805383479311),(492,32040223802813787805122575),(493,309521583996802982460778831906),(495,2515296122368783587787465577086982),(496,145657469609199642671983077534381105168402),(498,36271464338120168576712728),(501,13429788193594314154028),(504,129207784546474),(507,1139514620849135674),(509,183623744045126),(510,1504245711217672206),(511,183623744045070),(512,183623744012302),(513,3691397142),(515,23575307942155871548686342),(516,16174973135),(518,53171148218447224378777976373722177542),(520,63225878470678),(521,8389091360),(527,963203790936997240536834424849),(528,63779392733266),(529,3357573164031870754841),(530,927827290380050463),(531,63779392602162),(535,2170472872860861767495074378301450),(537,309515236545922659105659748386),(540,16617317561419300461217300369379508230),(542,1522266157712302098),(543,1522279351851835410),(545,14295916658),(546,116009685147786),(547,1053962723623813234),(548,72543186917134474973069424),(549,14698569842),(551,14161174642),(552,120407060537458),(553,981901281160478835),(567,199018785882147),(569,981886975428763675),(571,981886983817388059),(574,131955691208861),(578,539798683504848137909903155339),(581,86871082541087),(582,1349331213576606419231832020547063060069867543),(584,1558296054712647754),(585,1558361475721682970),(586,279804675123381625397363220514),(587,1558295504352788506),(593,986403780672331923),(594,29922832695026112912244742),(599,76473745650164370754699433),(600,311),(601,270248416054075421),(603,2676407947229037069992783406548617997326696454),(605,136905372786872),(606,542278794823679445675146977338),(607,1053921485226065969),(608,1121530463741853896),(609,123313975794438577060413468),(611,563013731606028348),(612,12987052816778052313120),(613,3579082699059637731350),(614,4868357726708106335484236563480607),(615,594277112176858300195380060191),(616,8634062628077853401235),(619,4612203994514123972650),(620,126457931743432),(621,193520556802080),(622,193520556769312),(623,344405636585889132083635024762911190155295),(627,194621209395299),(628,15705333875),(629,129208120270962),(630,15705358563),(631,15436898419),(632,247603725516224686323537100806),(633,71032915243979706371031154),(638,9298240005718076661856),(639,4026925088),(640,1008908581716049953),(641,9335137998015416361105),(646,7261360160768999016160686343028808),(647,13208413754460270542886),(648,9187564043225441599641),(652,8855274924974552252467),(654,1013396231512383511),(655,1080950781651451934),(664,1121528813869990002),(665,27649245216),(666,13282160193960348811304),(667,13282196222757367775272),(668,34758794277436860271902745),(670,1058466322848489614),(671,23575640055607891937320966),(674,106394622548901027396403232),(675,4243021385370123370522),(676,355801964828868625),(677,1666395641519423511),(678,8080619762471717273746),(679,16617317571327355649384538369299767306),(681,13892763783),(682,1139539913509396685),(683,17594266632214),(687,583966414772609378673503750622413647503383),(690,62476170260689030679217741644580618274),(691,436892599731879950),(694,15089945614031377539106),(696,111229698818183583327068231),(700,5903665253401217884300),(702,86871620321313),(703,4169319978016350355473),(704,435612939698086789559169020407340656230416),(705,126458133069938),(706,277331515939638287204440408098),(707,8080511660687363350642),(708,11585118278274758623263),(710,127007821758663),(714,1040445326933483655),(716,1693419988130258985),(718,13490135175),(722,202317723697256),(724,202317723664432),(727,409860003831472142),(728,9335174030106943537182),(737,13208413748962376736809),(740,134154512908402),(741,886437612163849164542370693178),(747,282284484801080869710603763744),(749,2312442301262406305528384630046738),(751,13724918087124272185396),(752,113652751979878864227467316),(753,921139219441970303187357696050),(754,9335174021861546049650),(755,136905641074802),(757,139104664330354),(758,139100368904306),(759,123155906789409),(764,1117027409843110003),(765,1135041810433212531),(766,1017928976990388338),(770,206716307144808),(771,1121530463137849554),(773,1693488158186807399),(778,136905372786869),(780,539804123671144490682269941792),(781,15772377202),(782,1711436585663037500),(783,1711436585662906428),(784,68726725247035),(786,1139544862318485692),(791,1139543212648112304),(794,563013732679901276),(795,68725986557981),(797,1630431714076123171),(798,12765628834750780792858),(799,1441218403963764753),(800,62128917250080),(801,62129386684448),(802,432),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(811,15089887040847405711394),(812,3449143),(813,123155906756641),(814,3514655),(815,3547451),(816,1085496717980852429),(820,3481873),(821,3186967),(822,6789217058629136621718),(824,175924612169745),(825,1139547611030405333),(826,3383583),(828,12765628834200420999194),(829,11806898094158065664090),(831,6510280736),(832,14499591230488700059682),(833,139104932503705),(834,14794739135668052885538),(836,3187043),(837,8634112177563386011744),(838,3186983),(841,1751932143837470730),(843,32040223802813787805122570),(845,30225285546889652440727562),(846,5792971277609987088523),(847,3186995),(850,3187015),(851,1062974317032202355),(854,420),(856,3547447),(857,563016481593196636),(858,32989308665882),(861,14020088512500852293692),(862,2515266397298923009767857142906908),(863,711649014735487006),(866,792375319070627035314632597536),(869,3547457),(870,123155906691105),(871,1139547611097522389),(872,3219787),(873,1135044010866016371),(874,1228871),(877,3318099),(879,1035908187906162790),(880,7583555601),(881,30225396254380090508771338),(882,8670987648569691291822),(883,12765561280205473407007),(884,3383631),(886,175925820121117),(887,139104395567261),(888,3514703),(889,1450016),(890,3187027),(892,1080944184179867760),(894,70730646661362233630933022),(897,393248),(899,8855419042361449373723),(900,9335174029561348923596),(901,911200040096166688525550100510),(905,5756041752418271895585),(907,851282596570955932),(908,187),(910,1098995421160906905),(911,1121523314097250473),(913,1116972981198831736),(917,50583642456090),(922,127008761045127),(923,3416427),(924,58830449360938),(926,175930249486368),(930,409868250168680467),(932,1053922586415644778),(934,13651153631026661179442),(936,8120565792),(937,16980541613),(938,2250768519609297657881),(940,1058466319492538482),(941,3416435),(942,68723436568618),(943,1139542662825287794),(944,9298276019114752237646),(947,14698520690),(949,4612203964823819780118),(951,1117015863494377505),(952,819754099772031030),(953,916146359274931756155043266610),(957,563003285842886688),(959,8634058098081557733406),(960,1103501769634365555),(961,8121024600),(962,1139547061006008435),(965,122105197404644304371384354),(966,139103993176252),(967,14295441555),(968,113648177709826071799431264),(969,139104396075196),(970,1121528813870293106),(972,1058473471284658290),(974,1504253408134668358),(987,9298167939323516395550),(992,1139527814250438770),(1002,119860660609139),(1011,14698496147),(1012,32989308600346),(1020,792729753094307879),(1029,67706339863979995392180257),(1037,128657559011467),(1041,15089999657226100555808),(1045,10551947470165694996502),(1047,819735405792378934),(1049,837749804301860922),(1051,927821796849270862),(1053,981864992377716826),(1055,7342856270845887814182767992504394),(1056,2029367045683685801998),(1061,12323893270796898484296),(1064,9298167939323515895838),(1065,175925820129309),(1067,76171514195260713998024819),(1073,123616834470149993273892898),(1074,37781108803954884980383758),(1075,15638012054),(1076,4612231017210124394528),(1077,10551803340134145040406),(1080,6715317436811363737627),(1081,1058466322848276615),(1094,927828394858102817),(1112,14698586266),(1116,14697947250),(1121,8338874179505261527154),(1125,175930249535520),(1138,120410617774219),(1142,9335137998014946549874),(1146,265742616732360726),(1148,175925887229977),(1150,58829979639878),(1151,2176931990524217401358),(1152,139104395829436),(1154,76171514199764861837590708),(1157,14698102898),(1163,14698070130),(1169,2213825479221526577166),(1170,123155772473377),(1172,100957481266341228218777670),(1174,7505387888133931411227947395670043),(1175,14698127507),(1176,1504255607157899334),(1178,196819561537571),(1179,139104932561010),(1180,53332421484576),(1182,1008908581313396769),(1184,1035951070201561121),(1185,9150621011627119288416),(1186,113648177709826069249294394),(1187,8043600154838469697559),(1189,9298140877039728304144),(1190,708176663915671796788658708502),(1191,30226244894692669781499910),(1192,1008919579853389968),(1193,104576031409769848825667615),(1195,554663030920027897868583698464),(1196,8264988108623579283489),(1197,8264979067335235330075),(1198,517946946456313882),(1200,10551974509357457203214),(1201,8486484160886587252763),(1203,86446239720617418101612558),(1204,8043618172539877081231),(1205,7583563793),(1206,355801964828901393),(1207,626472622171607639805522198643),(1208,66526963761184),(1209,409860003831472150),(1212,66526963793952),(1213,139104932765865),(1214,563012083009732650),(1216,9150666047623862616096),(1217,3383611),(1222,15772262570),(1223,14698496114),(1225,9298280541963484291187),(1226,1585320401255899168),(1228,3547423),(1229,139102516641906),(1230,1080949679992578107),(1231,69521278363136448215449715),(1233,138550948626493),(1234,136904701657289),(1236,14020088508102268911676),(1238,517946396431958042),(1239,1646742),(1240,8892366588003887743110),(1242,7018293135022669957784852675117087),(1244,4612122900030191648799),(1247,1139543212648317130),(1248,113813010628743),(1249,3514721),(1252,202317723697169),(1255,120410617798861),(1257,1008886590141939808),(1258,3383643),(1259,14295416946),(1260,3416379),(1266,120410416455834),(1267,3383607),(1268,1657393389933256808),(1271,927827290380279867),(1274,3416445),(1277,123155772538913),(1278,8043618185727237677083),(1279,14698070163),(1280,9335137998015349252265),(1281,1711436585663037499),(1282,104579868404599722252656671),(1283,139104932561077),(1284,3416411),(1286,1135044011469906035),(1287,70730646787462470421659686),(1288,1121528813870227632),(1289,8634112156672665083962),(1290,108203325485551235583762470),(1291,8634112154473641828406),(1292,9298240006262598221958),(1293,8855446063957603205152),(1297,10604478497),(1298,130306826453197),(1299,16174686381),(1301,1396179110363324454),(1303,8633787858466026315806),(1305,14698528882),(1307,1441220608355901472),(1309,226507515887648),(1310,3481969),(1311,139103992914077),(1315,8634058125027579117706),(1316,3383667),(1318,563013731270230048),(1319,86445058993852977741291542),(1321,3039543),(1323,10551893412126692392977),(1328,9298275992726473170974),(1330,96768433111182),(1331,8265127720761850642528),(1334,129207784136843),(1338,72846488503903778604712080),(1339,1794195),(1340,1139543212648317098),(1344,13651113095330338922551),(1345,139104597450987),(1350,111830102944390724457275474),(1355,16980082805),(1358,16980476085),(1359,11585073225236054728730),(1361,66195662330929307807113371),(1365,139104932765884),(1366,131953073455153),(1367,12987016787981905813536),(1368,13893181590),(1370,34458075586179676921987090),(1371,3449191),(1373,14094131347),(1375,616564261504849560192244039702),(1380,15503794326),(1381,1062978719844090062),(1388,1139544862251368652),(1389,139104396075189),(1391,129207314784410),(1392,75264524642109967161540760),(1400,13577312604388663763017),(1402,9335137998015014060238),(1403,139103993151661),(1404,563003285842837578),(1406,15503794342),(1409,1053962723422486732),(1410,10551803340134145040398),(1411,175930249314333),(1415,13356005721448725102666),(1418,13577366650333239771233),(1419,9187564045425672847533),(1420,120410281820299),(1427,1139539913509298381),(1430,1414162721943052317),(1432,16980582581),(1433,139096341807136),(1434,13208413754460270772294),(1435,9335137963375833579550),(1437,1504261105521385542),(1439,16174686377),(1440,136904701657257),(1442,15503376519),(1443,837768498281513018),(1447,7600896314770914394139),(1453,8855274911783164182555),(1454,1720455),(1460,15089999657227509891106),(1461,15100780689),(1462,136905574195431),(1463,1657386792527921249),(1467,810742502202261534),(1477,679959),(1478,1139539913509036205),(1479,3514715),(1481,9150566928848098377817),(1483,129207314800794),(1486,1666466566462398514),(1488,14698496027),(1490,8264979100320718872634),(1491,1139543212648366256),(1492,139104932954293),(1503,1622039),(1506,1666466560019808338),(1510,8892141388779454971934),(1512,1085496717980590253),(1514,14698102859),(1515,120410080518283),(1516,129207314391179),(1523,12064621012759039246370),(1525,1121528814205984944),(1529,1666456664415027250),(1532,139104596959389),(1537,10551974491763392094230),(1539,1630361895557636173),(1541,1121523315976298665),(1547,132506655146185),(1550,6715326496793754263686),(1552,15503401095),(1554,13288857753),(1558,111838108835827811588194388),(1559,124806650757288),(1560,1085496717980950733),(1561,12765628834200420605963),(1564,123705595469969),(1566,13651113095329265180691),(1571,1396179110363324438),(1576,927840490828922958),(1579,8265123242997524987979),(1582,1008905284121591904),(1593,94911671576630870917136428),(1599,1711436585126035516),(1602,1058470171944280203),(1603,12987070839973862924320),(1605,252569993078367505851036745734),(1607,539779337260333621221463228444),(1608,129207314800787),(1609,1522279352187379730),(1611,6510051359),(1612,1843233),(1614,1085496717511073962),(1615,1035948325114331336),(1617,792729752825872427),(1618,792729751214448679),(1619,37782510941167465194053654),(1620,9335137998015349260457),(1622,792729752825061391),(1623,15100780697),(1625,10884029392041627942946),(1626,1396207701423775799),(1631,1693419988130340967),(1632,1824007332746125330),(1634,4125806661722910743014263376384913609589063714),(1635,549957784193497929607120731413282958934050),(1637,15100797085),(1639,15100747921),(1647,11585046203638290464813),(1654,8080601732130087682126),(1660,9298280511173198815356),(1661,1080962878159519856),(1662,581655),(1664,708177872841491411418101317646),(1667,9150422813660022513722),(1670,9298140900131283918875),(1671,8296297847302072330755097399410720),(1673,8265123232005697019962),(1684,203417369329699),(1686,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ea019c44d0945 0x17bc006803317ae 0x3de49785ee81bb 0x2a408ec1f10001) (w 0x344069802b0076 0x18c01b805707a6 0x340cd80f703f6 0x37436685ef0cb6)) (q (w 0x5dc068811e806f 0xda01dc0630d3a 0x3ec4ff40379932 0x66402b84a081bb) (w 0xe2c612405781ea 0xe1c3788bd507fa 0x22c0cc883700da 0x6e400a82ab05be))) (q (q (w 0x37400689d30376 0x5601b8c990336 0x104202bc19b00ad 0xcb40df808b81b2) (w 0x24f41b080831216 0xdc64c801500ae 0x1f438989d2802b 0x27ec49280f50332)) (q (w 0x66c06e800d002a 0x299a00ac0371932 0x540aa81470e26 0x3401b80dd1932) (w 0x45c01c8088802b 0x1edc24840378232 0xefc3758a0912a6 0x15e422940399676)))) (q (q (q (w 0x1aea02bc38507ea 0x197c3be85890f6e 0x173c2de87631492 0x11b40288435055e) (w 0xce4050407d8672 0x1f4077846909e6 0x5412e85010cb6 0x1f619181e90106)) (q (w 0xac216858f0a21 0x34c34e408987e6 0x202a06ec10d0143 0x1a7401d8055021e) (w 0x1a9c06e842d131a 0x18c32d819b1596 0x7ec27986cd0bde 0x1dbc04480ef08d2))) (q (q (w 0xe9c00a838300fa 0x326432d83b1001a 0x31c229403b8646 0x10b41c2805580ae) (w 0xec23680511326 0x196c0cd807d0ede 0xec400683a70bde 0xc8c64c80150706)) (q (w 0xec47e82228077 0x32640db801504ba 0x2b2a01dc38b0646 0x22451f83cb185e) (w 0x140c23e40578d06 0x13ac289878506ca 0x23f411180571596 0xe9c12e81b70716))))) (q (q (q (q (w 0x17bc36683b1001a 0x541918c990cb6 0xfcc2c5842c80af 0xe0c47e822300ae) (w 0x5412e81b70716 0x32641d8803b0646 0xda413e8a648077 0x5cc198896900b2)) (q (w 0x1fc1b24057809e 0x344087811d0152 0x18c32d819b00ae 0xba410086cd0bde) (w 0x1914358808301b2 0x340fd865b015a 0xec1918c9908e2 0xa1c327400d802a))) (q (q (w 0x34077847080af 0xc8c64c865b0076 0x1c740128036801b 0x15d42e681e90c5a) (w 0x11ec2d28cbf07b6 0x1e0c3a5876d09aa 0x1dbc1c185270276 0x196c06986cd0336)) (q (w 0x6b440388190bde 0x130201bc94102b2 0xce4263803b8b9a 0x97401b867303d2) (w 0x179c2e4403783ee 0x3e4181407d8886 0xa8403e895d00ce 0x19cc0f483390b12)))) (q (q (q (w 0x4e42f780d30336 0x196c0fb832713b2 0x120c1d5850e80cf 0x15b413d87010402) (w 0x1fa43c182cb046a 0x23413e83670d6a 0x250c00085a90c0a 0x1db455b80670ede)) (q (w 0x4e409d86ad0e96 0x20f4471881711d6 0x11540fb8941006e 0x41c20e841700b6) (w 0x196c366850104ba 0x560068323002a 0x106c2be8caf01c5 0x36191800d002a))) (q (q (w 0x280a00ac02508d5 0xd7c04140378b9e 0x31c03440678002 0x33c3c7846d0056) (w 0x1c64006406981de 0x1fe1cb802a80fb 0x20e26983230445 0x2262ab8b8b0e55)) (q (w 0x1c544b989950919 0x12342ab408d8276 0x197437884a90322 0x19041c3847b12f2) (w 0x20c47b8849118e 0x1e41b84083922a 0x2b606c89168153 0x74c063c3810211)))))) (q (q (q (q (q (w 0x173c313891a819f 0x14240ff40d18b9a 0x12a41a28c2d1456 0x1b6c19087270746) (w 0xb9a069c1eb0cae 0x10cc06982a50a96 0x212406886050442 0x1d6c09d876d11ee)) (q (w 0x11ec32286b1064e 0x62c12b833108ea 0x4ec360836f01fa 0x6c00e826281a3) (w 0x11c02487388037 0x11e38f8000803b 0x61a024c4eb15e9 0x10cc07e401d803a))) (q (q (w 0x38e37a832881bb 0x2342077c0c90d21 0xc1433640f592b6 0x3e656d8b7681ef) (w 0x23c207dc5cd0841 0x21943dc41078826 0x21e2084c8a7104a 0x32cc0d9410f8826)) (q (w 0x4662098826822f 0x4763f581a110fd 0x1f943fb85811005 0x62c68984ad055e) (w 0x47e32286b10d96 0x47c44b817f0fe5 0x9241af811b023a 0x1914000865d0d96)))) (q (q (q (w 0x5f42f785a3070e 0x474440411f88ee 0x10fc4a987fc823b 0x1bdc68984a7095a) (w 0x4dc08d80070316 0x1cdc32e86cb0c76 0x191407380e51412 0x17bc2ab8327070e)) (q (w 0x47608e847702fa 0x155c0a3c0d900a1 0x1b2c429415588ee 0x47432288970fe6) (w 0x47c0be85ef02aa 0x1e410b411d8706 0x123433f80bd08ea 0x226c41888a70992))) (q (q (w 0x4e409989fd132a 0x197409b89c301ea 0x2a74617411f870e 0x162c57a8a010dde) (w 0x21e4264848c8267 0x270c4ca889b114e 0xe2410a4155870e 0x223c48c81598cfe)) (q (w 0xe1c32e81371206 0x2224502846c82e7 0x13d415e88f682ff 0xe2424681998e82) (w 0x5540b984c902fe 0x4dc4e189950316 0x155c06c83870cba 0xabc2c041a18c76))))) (q (q (q (q (w 0x226447788810353 0x4cc31d81a111c6 0x168c30b811f0492 0xc9c39b8a0907f2) (w 0x1ac436583870cba 0x47608e835f0c8a 0x1324099c3410ac9 0xdac2e78a370e06)) (q (w 0x4e46868831114e 0x1b2c1c389c301ea 0x68609d876d0c8a 0xa4c255855f1121) (w 0x6b61c385570316 0x6ee44c88cb11e1 0x4740d081bf835a 0x191436585a30a0a))) (q (q (w 0x1c42c0411d86be 0x225c46f887f055e 0xd7c08e883911a6 0xe1c378865d0b46) (w 0x1f432286b10d96 0x35c450411d8002 0x55444c40d79132 0xefc3a283508343)) (q (w 0x4dc44188890652 0x6620f8c3870cba 0x13240f8808d0712 0x26540c58173094e) (w 0x155c09b863b1386 0xe1c32e818700f2 0xcc44cd81a28333 0x6643d5836b0852)))) (q (q (q (w 0x47c2ab82490342 0x197430b85a306be 0x18ec32286cb070e 0x47402483270e6e) (w 0x47a024c00107f2 0x1b2c1af81bf06be 0x1f400080490c8a 0x11c41cd81a28093)) (q (w 0x23d419880d91336 0x1914365887f06d6 0x5f412e88970706 0x24208ec11d0092) (w 0x104c47040918672 0x97444b811d037f 0x21e2024c17d0092 0x2dac3d1411d86be))) (q (q (w 0x7ee657834b0a92 0x9241a58ccf0f45 0x21e40fd8477149e 0x41c3865d06be) (w 0x333c1a541fb8092 0x88e4478343042f 0x2cb42c08caf0fed 0x18ec0bf82af0696)) (q (w 0xd7c03a85a3045a 0xd7c111800101b2 0x282439b86b10002 0xc9c32286c113b2) (w 0xfe409d89730b5e 0x292115c1fb0092 0xd7c4b982910a3a 0x1240fd822b0002))))))) (q (q (q (q (q (q (w 0x976215848a8457 0x8ae024817d0456 0xcc431385eb0099 0xa4e37687ea84cf) (w 0x1bdc21f42a1814a 0x18f43a28459000e 0x6c4155c3bf12a6 0x4e42d7807903de)) (q (w 0x1b2c31d813703f6 0x191450487370cba 0x8ac0808327070e 0x1240be825d0092) (w 0x19ec65789468363 0x69465787ce83df 0x23d20d2c17d05e2 0x41af887f03de))) (q (q (w 0x225c0d286450d96 0x1260be80490362 0x8b20d2c3390a8d 0xa8a0d8c6450d96) (w 0x39c19a821d0472 0x151c3a889ad1456 0x231c43e89730b5e 0x20d444a826b119a)) (q (w 0x1914358817d1182 0xe0c0d881f703df 0x232c46741fb8092 0x22a212ec8950457) (w 0x972165c8a7037a 0x7ec32286cb03ee 0xcd43c541fb8092 0xb3e064836b0c7e)))) (q (q (q (w 0x3644cd89af0345 0x21f407e88f50662 0x12444a81fb0706 0x1cc16483b48347) (w 0x2f42ab840300de 0x7dc0d1407381fa 0x7ee20988ce8347 0x68c02482d9912a)) (q (w 0x7dc45e41a383ee 0x10920d1c1a30092 0x5f444681b7195e 0x5f42458049083a) (w 0xa9417540498346 0x68407e840302b6 0x21e444c88a30ea2 0x226c4188895114e))) (q (q (w 0x6de1c4864e8347 0xcd41998043050e 0xc0438185af12e6 0x223c48f82af0d6a) (w 0xb7e09c890310aa 0x234178c47b0cfd 0x114c231804e811b 0x72423683b900d2)) (q (w 0x213447d808c809f 0x1a602482df1116 0x13dc3008c3d0781 0x24c4694839f16de) (w 0x11b41c5843511fa 0x1e406c828108e2 0x1c0c378874b0eb6 0x25cc0c5847b08ea))))) (q (q (q (q (w 0xe1c09d83270b5e 0xb7c30b80690c82 0x1a609c81ad0092 0x8ec169806f0a9d) (w 0x36402787a70512 0x1f3419889ef08f6 0x14e42a3867f0496 0x20d4466887d055e)) (q (w 0x5f403488c91182 0x1241c181a30272 0x6b614382a280d3 0x39c2d7875100ee) (w 0xabc2a3824b066a 0x20f447188ef11d6 0x4e403488bf1102 0x1a61c180490346))) (q (q (w 0x3640d1c331009d 0x100c07e867b0f52 0xabc36582891726 0x21fc32287510c82) (w 0x225c46f88db11a2 0x1240be838300d2 0xd2c5b58a4e80d3 0x1b8432e87a3199e)) (q (w 0xb4e43c88a3070e 0x11b421882bf00a9 0x3640e58ccf0772 0x151c17687db133a) (w 0xb4c09c888b0766 0x15602480690706 0x1eb43a883350359 0x6b619280fd0f36)))) (q (q (q (w 0x6b4667834b0541 0x25cc365807700f2 0x1544b686450b5e 0xe0c169813905be) (w 0x1f3202ac04900d2 0x151c29c89ef195e 0xb4c09c805510fa 0x15603480490706)) (q (w 0x1ea215fcb6b0f51 0x311c3708947199e 0x1914358838310fe 0x1a402a889711b6) (w 0xa2451d40558092 0x1ee45b5880280d3 0xbb633f889885a7 0x1e8a02ac1f700a9))) (q (q (w 0x15217ac6e10836 0x234445405580fa 0x232447583830607 0x236c47d884d1146) (w 0x1ed2196c049123e 0x1d41b0c34b199e 0xe0c2d789731116 0x232445188db065a)) (q (w 0x218c195432d8092 0x100c16482ea86cf 0x226c0d0875101fa 0x56c43c88a71062) (w 0x51c0b943699132 0x254c041417390aa 0x11b431d843503e2 0x11740b984c900a2)))))) (q (q (q (q (q (w 0x1e43208939155e 0x1c544b980d90b5e 0x1461c38b8f0276 0xe2419a833300ad) (w 0x238c44080fd0e06 0x1dc39b8051107a 0xda42d78973064e 0x12402a832d0706)) (q (w 0x231c61984068093 0x51c0728ab5171e 0x24e41c386e10032 0x20d446085af12e6) (w 0x19fc23d8475112a 0x12446688bf10fa 0x12602a832d0706 0x11c4647838b0f39))) (q (q (w 0x11d406c8339066e 0x23d407e86f108f6 0x225c1c386410316 0x237c468887f00a3) (w 0xcb41c18049117a 0x6cc07380ee8093 0xa1c3a285db0806 0x1d441b583bf0502)) (q (w 0x226c45388791142 0x266409b86b10d96 0xc9c39b863b0c8a 0xaac10b888880af) (w 0x25b403c8223035a 0x15c09c85af12e6 0x19144cc81370c76 0xc9c39b8387171e)))) (q (q (q (w 0x1b8415f867a80af 0xcb432286cb02fa 0x333c3d340838092 0x20c02b86190dc2) (w 0xcb402481010706 0x7dc02a850502fa 0x15604a84488093 0x12202bc3c70fd5)) (q (w 0x32bc2be404980fa 0x25625c84da8107 0xac5418461093d 0x30b2077c2f30c5e) (w 0x28dc2c2417383fe 0x27d4360861d0c3e 0x2d1a0d6c6770cea 0x7c6500805f15b6))) (q (q (w 0x26c23d82850865 0x226c1658751192e 0x88e45488a71062 0xaae29a83770e61) (w 0x2111c2231131 0x21e43d1822303e2 0x29d20f8c3830092 0x88e179858b0de6)) (q (w 0x254331825300c1 0x270c1c48319013e 0x1b2409a89830cd2 0x42449186c10d8e) (w 0xabc47f833901e6 0x223c3dc8343124e 0x1863a8817d10aa 0x27e04980c90d31))))) (q (q (q (q (w 0x4c43b589b901ce 0xabc13f8109026a 0x223c3dc8343124e 0x6ca084c17d10aa) (w 0x94e3488cc714a6 0x2d14236844d0299 0x39c12980c9007e 0xa1442080d901ca)) (q (w 0x241c3dd82af04fe 0xafe282889110b2 0x11b42268bd9105d 0x3643f5832d968a) (w 0xa140d68a57160a 0x12441687a104fe 0xce41c185a30aa2 0x94a0d6c5cf03e2))) (q (q (w 0xebc0ec824f06ee 0x42c52684f70442 0x6b4157819f1372 0x141415f83390b9e) (w 0x88c03081090092 0x1862a8838303e2 0x63c0d281830ed5 0x88c0be8061064a)) (q (w 0x7c40fd838303e2 0x27d406640618446 0x336361845d075e 0x8a40858a4d033e) (w 0xce42e782af1196 0x1eac478888100ea 0x18447188ef117e 0x12424381f10446)))) (q (q (q (w 0x32a45a340618706 0x17e02f8adb052e 0x4ca084c751114d 0x3f43b6847b067e) (w 0x173c418813b0596 0xaaa099c8a71152 0x29340cf847b0442 0x4220c7c5cf0216)) (q (w 0x21e444c805f0266 0xe0c2d180490a0a 0x144c235405f80c2 0x28045d38771171a) (w 0x4842a38001052a 0x18a42308331093e 0x10a40158a8315b6 0xff2084c2f30b16))) (q (q (w 0x3241bb8079071e 0xedc2df81ff0e4a 0x154424f84a1086a 0x1ba452489c309b6) (w 0x1b2409081350262 0xabc079836d0d82 0x104c49340f38672 0x1c9437b8172835b)) (q (w 0x132425a8377061a 0x27d44e186bb012a 0x1b0436186c91492 0xce446585cf1106) (w 0x154424385051122 0x2f6402084a082e7 0x8ec656831c8083 0x201413b80410242)))))))) (q (q (q (q (q (q (q (w 0x311c596820101b2 0x1b044f3898305ca 0x28aa0f8c2af06de 0xccc145821d0962) (w 0x216404e85a3066a 0x3241294223920e 0xc6400f821d049e 0x279c4c182e5188e)) (q (w 0x4c4111836b0d82 0xabc2a88505026a 0x27a111c90710b2 0x27640c3831d00ee) (w 0x28ac35786a90cba 0x394073828b043a 0x151c12583350666 0x216448381f10446))) (q (q (w 0xa5404e85a30aa2 0xdf204ec2af0002 0x39c23d84f7034e 0x293409a813103b2) (w 0x26e43b5810b033e 0x27419c85cf034a 0x4240d68173055e 0x1241c1806100be)) (q (w 0x11ec25c80b4813b 0x293409a80e70e9a 0x6943b58a490216 0x233c36082af0672) (w 0x20d412e887d0ec2 0x4240d6809d1182 0x1241c1806100be 0x293409380cc813b)))) (q (q (q (w 0x694465810b033e 0x23c444083390b9e 0x42404e88e311de 0x121c1c1806100be) (w 0x2c4660405f8092 0xb242de82e704a6 0xe7c5b7860101a6 0x1ac43ad8281050e)) (q (w 0x3f423d84750e96 0x191419389790ea2 0x20c444d82ed0276 0xe0c43c8899114e) (w 0x12424385050c2e 0x18602f88a30aa2 0x1c0c3608d0f06f9 0x190409d897908f6))) (q (q (w 0x228c44c80611152 0x17c44d8831114e 0x331419980fc80c3 0xc9c14082870eb6) (w 0x223c48f82af0e06 0xd1a04ec90310aa 0x5c1b8872703fe 0x127c5ec84350df2)) (q (w 0x15440be812116b6 0x1be200bc153109a 0x26743ed8bd91842 0x222c00b85470a72) (w 0x141402481530a32 0x4c4168680802f 0x1e41ca86970dba 0xc242b3879d00ee))))) (q (q (q (q (w 0x180407e86ed0666 0xa1c1cf8b6f09ee 0x1b043a586f10502 0xe1c23d84750e06) (w 0x5c320818b0276 0x121c2828383013a 0x18402f80490aa2 0x33b402040138c2e)) (q (w 0x3643f88b4504ee 0x28ac6238b2d0402 0x5e15789e71306 0x1aa43ad8a971859) (w 0x1a3437a81ff0366 0xcc4199864f0d12 0xdbc1b58281050e 0x19fc23a80170d82))) (q (q (w 0x41af887d055e 0x23244608835119a 0x154424385050026 0x4e030805f0092) (w 0x24840798339031d 0x6b442688fb1116 0x241c1998116802f 0x232c07e82af10b2)) (q (w 0x1ac4140828701da 0x4ec32287510d82 0x14141c181ad002e 0x4c030805f0092) (w 0x4e030801303f6 0xcd41998287022d 0xabc1b58703002f 0x1b0435883831102)))) (q (q (q (w 0x20f4471813b0c8a 0x17c030801311d6 0x186c02440138a0a 0x1e415140138026) (w 0x2f4140828700ee 0xe0c14e405f8e06 0x16540ed406189d6 0x4c05ac3d70002)) (q (w 0x162c3c240138092 0x3074657815c819b 0x2d7423688e504ea 0x1341c28441093e) (w 0xe0c0be80490026 0x27430b81ac81a7 0x111457e409d914e 0x127c018808107ba))) (q (q (w 0x1e8a018c8b10942 0x4840be828f12da 0x57424c8aba8103 0x844018808104e2) (w 0x25a040c17d09c2 0x1bec0ff8c2d08aa 0xcfc2b687a30e4e 0x1c0c37085cf061e)) (q (w 0x20445486ad01fa 0x20c444a88a310f2 0x12400984871136 0x15441c180d3013a) (w 0x333c3cb40818a0a 0xcdc01e896d013b 0x3ce02b85470a72 0x2940e585390079)))))) (q (q (q (q (q (w 0x21f44f78546807b 0x1384090803d01e6 0x151c07640318062 0xf60e789a3024e) (w 0xe94236844d1431 0x2f6420880d908e2 0x124009803d014a 0x12400980810062)) (q (w 0xf52009c38301a6 0x25c3d140318562 0x1240098060807b 0x4e03e8049016a) (w 0x18645389791131 0x36460184110fd5 0x2061c3865d08e2 0x53c24f8b1904bd))) (q (q (w 0x200c1578b2c816b 0x2c0a069c8a7111e 0x13a460b82f304be 0x229c465892681e7) (w 0x1d42084c13b0d82 0x6a2085c8990266 0x4ce4488859120e 0x4ec36081111196)) (q (w 0x42408586ad0cb2 0x12428280f304ba 0xe0c09d86c10b46 0x5bc313410b8026) (w 0xe6c05a872282df 0x1cd42368471089a 0x4069805f01b2 0x2334453888f123e)))) (q (q (q (w 0x197c274890310aa 0xcf42b641738c8a 0x18c1f1418f8746 0x5241f381770942) (w 0x63c3f683090392 0xa1c19884330e6a 0xdac22e80010f46 0x13242a280690ea2)) (q (w 0x22644518a1b00c2 0x121c44d8831112a 0x4ec38a86c109d2 0xccc10e811680c7) (w 0x1d441b58a2b066a 0x213447d888b0a32 0x1ab432c813b0d82 0xb1c27b849482ef))) (q (q (w 0x15d42cd801116de 0x34a401587850416 0x16421a844104f6 0x1b413884a10936) (w 0x24c4200879d076e 0x5f4040838b0736 0xc3c1c386f10e96 0x1c54557845d0d5a)) (q (w 0x166320827d0276 0x2061f685710f39 0x69627b84f916dd 0x185c02c81650611) (w 0x1c54557845d090e 0x4ec3a581a50c82 0x594465830880b3 0x2040d280590522))))) (q (q (q (q (w 0x190422e8a3b0002 0x12424384c9155e 0x1d2c38a86c109d2 0x5dc1c386f10276) (w 0x5a02cc5050026 0x21f464b836f055e 0x1b0402c88c1106a 0x5dc35686590276)) (q (w 0x5c1b540598a0a 0x220400bc751055e 0x5dc02c883d11c6 0x1b0432c817300c6) (w 0x42c1c1813b0d5a 0x1f400980490a0a 0xcac23a84dc80b3 0xe22031c0950992))) (q (q (w 0xca4582886b00ee 0x7dc02c40818612 0x4ec36086ec80b3 0x16451980488217) (w 0x794162405983ee 0x112c228881b03c6 0x5de05688f482e7 0x161a0c4c0e70311)) (q (w 0x2a42ab417382e6 0x3940d340a9817a 0x1320d3c0a901ce 0x3cc02441a9888e) (w 0x2252079c2910026 0x2f42ab88310062 0xd2c0b284110806 0x73e0528caf0063)))) (q (q (q (w 0x164024848701e6 0xfcc0b040f38706 0x4ec3a589c90f46 0xcc4314857505f2) (w 0x16400980f301fa 0x85c3cb41618092 0x1f943fb805f03b7 0x27bc19b80571392)) (q (w 0xbe4314857502c2 0x4ec3a580fd0662 0x15e02c838301e6 0x15c05281cb0061) (w 0x164024848709c2 0x268c1b540318706 0x4ec3608031039e 0xe0c02c8049090e))) (q (q (w 0x16400981a88063 0xf202bc0490062 0x3ce02c88a30dc2 0x1ffc37081db11e9) (w 0x4ec36082930216 0x5de0bb80a482c3 0x1643af80f302c2 0x15c02480310706)) (q (w 0xc15b40f38026 0x1a3434f81b30412 0x28dc1a082870c9e 0x22a43a8836b0bae) (w 0x226c41888a710f2 0x1ab432c80310a0a 0x15c09d86c105de 0xa42001c0f30706))))))) (q (q (q (q (q (q (w 0xc4079800302ee 0x7dc1c180590092 0x2262001c0591932 0xc644b8895136a) (w 0x21e2024c2dd11a1 0x27f40cc40578706 0xe0c43f888110fa 0x2bd4193873700ae)) (q (w 0x168c30b800309de 0x16619b84b280af 0xcc424f81210fd1 0x334541862908c2) (w 0x25bc53c8235023a 0x15c00184ef0b16 0x189c1988c96819b 0x2c0c21a85b90b9a))) (q (q (w 0xc3c1c18881142e 0x15c17980cd0d5a 0x1fdc04640578006 0x42c4f781d90fe6) (w 0x46c0698a9f135a 0x1b0417084770062 0x197c1c38b8f0276 0x93c35e40318c8a)) (q (w 0xdac69685c30806 0x227c50981a10ea2 0x20c444a88a71142 0x1b0417088971136) (w 0x1cdc3568ab70276 0xc40b28003064e 0x33609c81988063 0x1d404d85670101)))) (q (q (q (w 0x1dcc2c084c90ba2 0x20e446988df11ae 0x1c5436082e1019a 0x19641c3865d0276) (w 0x20615786ad061e 0x160204dc1ef1179 0x20f447188ef0492 0xabc04d808101ea)) (q (w 0x4ec36082e10062 0x1ab432c83870cba 0x20600183270e6e 0xcf432b83a309b5) (w 0x174c16485ba819b 0x95c06680d3868a 0x1d441b584c90b86 0x229c44c889f1426))) (q (q (w 0x185c44d8831112a 0x2adc09d87150d82 0x5ba079c6ad061e 0x2c0c21a85bd0b9a) (w 0x3cc15786ad061e 0x15c0d8808105e6 0x15e2d186170006 0x1f5401584050319)) (q (w 0x13bc33089bf07ae 0x1fb2079c0570006 0x20c444d8d130252 0x34a08dc8971132) (w 0x11d423d811b02ca 0x170c1b582570cfe 0x185c1c188790ea2 0x228444c88311136))))) (q (q (q (q (w 0x19143658a13113e 0x1ab41878ab7114e 0xa32069c00301e6 0x4761db811b882a) (w 0xcc431485750ab2 0x1cdc06982f306d6 0x284c32283270d96 0x3cc02b80031142)) (q (w 0x15643a283de81a7 0x25cc2d780190e72 0x10e41d783e48253 0xe2c33f84550a16) (w 0xedc1e2840b0812 0x6455b87370252 0x1ab4193893900da 0x24642d7897309ca))) (q (q (w 0x240c42a88df1222 0x4a20b0c5a30006 0x5de2ac86e707da 0x14b4103868d0651) (w 0x1154131850b0c7e 0x1074204838b0f56 0x5dc1db83bd0816 0x1b400c8ab70e6e)) (q (w 0x1ab41938b8f0d96 0xe1c32285af12e6 0x23a447188ef11ce 0x5de2d1868b11a2) (w 0x25c428584891519 0xedc205838b12f2 0x2adc18787370252 0x1b435683271272)))) (q (q (q (w 0x21fc4448a17036a 0x5dc0b08383110e 0x168c30b800302fa 0x4a606980f300ae) (w 0x26b40368ca30001 0x63609c85af02ef 0x1dcc27286010425 0x804068818d11ae)) (q (w 0x9f406c82e50cfe 0x23d432c8ab7061e 0x58415786ad0ea2 0x3cc02b86170006) (w 0x101a0b0c0d30252 0x8e436082a30c7e 0x4ec00d80e5046e 0x239c2d78973135a))) (q (q (w 0x23a441e88e311de 0x4a40b088d101ea 0x3cc02b83f90006 0x15d40ca412981a6) (w 0xc9c39b811d0ab2 0xc488891909ca 0xe0c444416185e6 0x4844588408832b)) (q (w 0x188c54e85f88333 0xe0c50b85590aea 0x6540cc855701b2 0x129208ec2f3023a) (w 0xedc2ac855d0472 0x34407285750236 0x23d400f821d0c52 0xcc419983351666)))))) (q (q (q (q (q (w 0xabc3a8836b05ca 0x1b0432c8737023a 0xc09d86ad064e 0x34c094816105e6) (w 0x24b208dc05701e6 0x1fe4000411d8242 0x1d44515824d04fa 0x1b41c1888102d2)) (q (w 0xc3c39b811d030e 0x1ab4193865d0cb2 0x46c34588e9070e 0x34c094800902c2) (w 0x15e001805701e6 0xdac4a285d305d5 0x1b043b680d38ea2 0x226445188970276))) (q (q (w 0xc44d8831114e 0x223a079c0570c2e 0x11d417d411b8706 0x222c094caaf0992) (w 0x221c43e888306ba 0x185c08d800106be 0x4ec3a5871500ae 0xb7c46f411b8006)) (q (w 0xe640d2864e82c3 0x32b44d641958e0e 0x7c10e8195030e 0xccc19a820103ae) (w 0xdac172827d11ea 0xabc00081610ea2 0x1b0402b811b05c2 0xe1c32e813b0e96)))) (q (q (q (w 0x1a5a08dc6ad0cb2 0x1d442e9824f0d8a 0xd7c4408791135a 0x23bc45f81370002) (w 0x46c46880f511c6 0x4ec3b686c100ae 0x1ab432c83870cba 0xcd404f411b8006)) (q (w 0x26b44ae80e50086 0x16bc00c8383111e 0x215446f894d0272 0x6561c3865d02fa) (w 0x16dc2da81e10a19 0x1b9c24b8301094e 0x4ec3b680450086 0x1ab455b8387171e))) (q (q (w 0x199436883c88333 0x664203807b0e8a 0x25cc49c80690032 0x27f444585270b5e) (w 0x221c441882d10fe 0x193a0ccc0030276 0x6a609c839911a6 0x8740d48177030d)) (q (w 0xcd410081d7003e 0xb9413e88f50666 0x664157875106d6 0x4ec36081950706) (w 0x1ab432c83870cba 0xa1c1ec417787f2 0x1d444d685d30502 0x16bc1c188810f22))))) (q (q (q (q (w 0x3d447188ef11d6 0x1db408d817711a2 0x154402b80030276 0x1dc0c340f381e6) (w 0xccc32783890732 0xa0414380e701fa 0xd7c447870300be 0x215448188cd0002)) (q (w 0xe1c32e891f114e 0x26b41af888e82ef 0xf5c2b98ba1046a 0x13bc45381770dca) (w 0x11d423d82fa82ef 0x18432081958e96 0x185c451889b0276 0x15c07981770aa2))) (q (q (w 0xa9a0ccc003113e 0xcd41018249026a 0xdac47a8a2b0b02 0xe0c44585190002) (w 0x232442688fb121a 0xe1c32e813b0d82 0x72e00186ad0cb2 0xa1c07383331915)) (q (w 0x17c1b582e50502 0x211444382af0ea2 0x4ec36088c511e6 0x19020e7c6ad0cb2) (w 0xb52094c1a50252 0x19fc23a847b05f6 0x4a4460875106d6 0x72c000835f039e)))) (q (q (q (w 0x3cc0bb85510c2e 0x1d2c38a86c100ae 0x72e00181990276 0x54c02a89c10df1) (w 0x1b9202ac3d70012 0x2e5a0edc4ef06be 0x78e44389ad0242 0x76c0f185270b49)) (q (w 0x15cc2ba823500aa 0x72c37283d70ad2 0x13bc0cc813b0e96 0xc02b80f302ee) (w 0x18ac2ba85a480ab 0x1e441b585cd0662 0x3cc0bb88e70a4e 0x1d2c360805711d6))) (q (q (w 0xc02a813b0eda 0x3ce0b088a680ab 0x15430b803110f1 0x185c040888a8063) (w 0x2a2040c05500ae 0xca419580cb0712 0xf0c2858c070722 0x13940eb8281050e)) (q (w 0x285438184750a4e 0x6943208aaf039e 0x1324018811b0102 0x1c541c1809b01e6) (w 0x1ab455b813b0e96 0x15c02a83270e6e 0x34c44b40318006 0x226c41888a71146))))))))) (q (q (q (q (q (q (q (q (w 0x20609d876d0d82 0x8e420386710545 0x39c07289ad046e 0x253444781390b5e) (w 0x240c42a88df1232 0x197409d86c102fa 0x1334445409b870e 0xedc3a2840681a7)) (q (w 0xfe4523840b007e 0x6c1c580f380da 0x21fc50b81b5166a 0x5f44448887105a) (w 0x34c03486ad156e 0xe0c30b80810136 0x15409d803107f2 0x101a00dc0570006))) (q (q (w 0x6a44d681870472 0x75c07380e501a2 0xa04143867f0666 0x1d441b582e505ce) (w 0x34c034801b055e 0xfe41c180810136 0x4ec36086170062 0x1ab432c83870cba)) (q (w 0x6e001805700aa 0x1d141a884370651 0xf0c4a9838d180e 0x2e3c45f804918ae) (w 0x20f447488d1070e 0x1b84079403191c6 0x28541c580230062 0x239c4758b350b5e)))) (q (q (q (w 0x23a444c883d11de 0x6c34588d101ea 0xc9c39b86ad156e 0x6e001805700aa) (w 0x11d414080cd0611 0x301c3a8836b0b86 0x18443c8a1b0992 0x228c44f8a13112a)) (q (w 0x226c41888a71142 0x2adc09d87150d82 0x69c38840318d5a 0x42c1e18c07098a) (w 0x223c2728aaf08ba 0x246448f88cd1302 0x4ec38a88551222 0xf0c19a82a68093))) (q (q (w 0x139447a80fd0b86 0x232448689151116 0xc9c39b86ad156e 0x32a030c0030002) (w 0x301c14082870046 0x2abc1218b350786 0x220c50b8a150992 0x4ec38a888910fa)) (q (w 0x2adc29389350e6e 0x139410940818d5a 0x26e33f80d901a2 0x149c04082af05ce) (w 0xc40248061039e 0x2adc32c86170706 0xc9c39b86ad061e 0x121c001805700aa))))) (q (q (q (q (w 0x2f9c1c940318036 0x11ec0118281059a 0x170c3a8836b128a 0x21e417685cb142a) (w 0x2284451889f1426 0x1b0444d8831114e 0x1ab455b813b0eda 0x126c1e68ad88093)) (q (w 0x16ec2df85cd086a 0x246444784e5055e 0x186356830f1222 0x23cc4228017110d) (w 0x196409d86c1121a 0x3642a940178d5a 0x54c44586f911ea 0x301c4a740818012))) (q (q (w 0x19fc4bc845508f6 0x2cd401183f900b6 0x220c3d08a17142a 0x1a419387371112) (w 0x1ab455b80170276 0x26c47a40238006 0x2042938023055e 0xe0c0248061002e)) (q (w 0xc3c55b803107f2 0xc02b80550d5a 0x33f42ab40238036 0x239c475811d166a) (w 0x1a2c474889911de 0xc3c39b801b0046 0x1543568327156e 0x208a00dc00300ae)))) (q (q (q (w 0x22542e780630b32 0x20c445388a9113e 0x4ec3b687151136 0x922011c0030036) (w 0x874145864f0732 0xb941998335040a 0x241c42c82af06d6 0x1d4446589131122)) (q (w 0x8c1c1825d035a 0x197409d86c10b46 0x6c3568659070e 0x4ec36081bb0006) (w 0x14bc21940238036 0x11ec1b586050d66 0xf5c2b482cb0aea 0x227c2e7815b112e))) (q (q (w 0x13bc44d88311152 0xc609d876d0d82 0xcd402186c5036d 0x22441b5831d0666) (w 0x34044b983830ea2 0x2384686890710b2 0x197409d86c102fa 0x197c3568659070e)) (q (w 0x1b0446580498c8a 0xe6432740558276 0x18fc13f833301ce 0x4cc1b58c47063a) (w 0xdc48388591122 0x15cc3a88575046a 0x1541eb81db0ad2 0x1b0427781090062)))))) (q (q (q (q (q (w 0x1ab432c813b0efa 0x6ec00186450cbe 0x168c00d813b0d82 0x21cc41940238046) (w 0x1812018c0090296 0x173c09d80378eda 0x228c454889f0a4e 0x21cc50c4055914e)) (q (w 0x12464886e50012 0x1c543a58129119e 0x244c49389210276 0x104c02a855109de) (w 0x8c00d800300aa 0x149c19c819e8093 0x239c47588f10b9e 0x8c024889911de))) (q (q (w 0x62a011c01b0006 0x62a024c6a306ee 0xad41b585c30866 0x7842dd80b70092) (w 0x1db455b830f146e 0x108409d86ad0d96 0x227c50986450b9e 0x226c41888a71152)) (q (w 0x63437d843c8093 0x804072845b0cae 0x16fc2dd8333066a 0x28ac2e1827d0806) (w 0x22443a882af06d6 0x1ac455b830f0706 0x191427286ad0d96 0x249c48388591236)))) (q (q (q (w 0x6c01180491226 0x8c02484130006 0xdf2011c0030036 0x126411857715e2) (w 0x8c02ac1071131 0xffc466401b8036 0x200c5b584190686 0xedc1c380590de2)) (q (w 0x162c53c8569046a 0xfac39c402389de 0x1da42f183110ab6 0xccc19a86570e8e) (w 0x156a02bc6ad061e 0x86a030c23704b2 0x15c1108063843a 0x15e27280fd0e06))) (q (q (w 0x2464040c3270e6e 0x240c00d85a30046 0x229c001891110aa 0x214c1694023924e) (w 0x4ec36088a70dc2 0x6402280c88137 0xc442ab81870e72 0x1da42f182b30626)) (q (w 0xccc19a865703d6 0x1ab418783870cba 0x8c04d891e808b 0x1bc0c340238036) (w 0x37c06d840d0192 0x7ac327828b083e 0x2de5b587ba8137 0x1f84381809b050a))))) (q (q (q (q (w 0x268c1998335195e 0x216448388a90b46 0xe1c32e813b0d82 0xd2c62340cb81fa) (w 0x6c0d880ca819b 0x484047804c81a3 0x32bc03a824912ce 0x23c20c8894811f)) (q (w 0xe1c32e8ccf0f46 0x152420c8b4e81a7 0x170c1a5819d0516 0x1fb419e835f10f2) (w 0xe1c32e85a302fa 0x20c444d86ad156e 0x36e38182570f92 0xd2c1a282c90805))) (q (q (w 0x5941af88790b86 0x226c3568ab701b6 0x95c509889f1062 0x419880d30e06) (w 0x34400d802301fa 0x10643f840d38006 0x32bc6678797011e 0x26c2978062811f)) (q (w 0x1fec3f287f70f7a 0xd7c05240638ffa 0x1b042d180cd00c6 0x19641c3865d0276) (w 0x197404787030d5a 0xccc19a8001070e 0x8c00d8331066e 0x3f4069800301a2)))) (q (q (q (w 0x2512031c01b0196 0x1db4047c331152e 0x3f400180630276 0x1b845b587b08197) (w 0x26a066c90d0ff6 0x213447d87db0a5e 0x189c2e68cbf0c0a 0x4ec3b686c1019a)) (q (w 0xcdc19883870cba 0x26e38183350666 0x32bc17c86e10139 0x27a04dc3370136) (w 0x93c02180190566 0x21ac5828b2d03b2 0x197c1c3865d00b2 0x26c07e40598c8a))) (q (q (w 0x6c00180630046 0x1b8405b40238196 0x6c1b589211346 0x18c011813b0d82) (w 0x1b0446588a68047 0xfa41ff40638276 0x22542ba80750d66 0x2dac20c85ad0f46)) (q (w 0x9f423c852506e6 0x6f430289a30682 0x185c3e480fd0e06 0xe1c378876d0036) (w 0x4ec3608a370b9e 0xc44f88310046 0x27665782908137 0x6c03186170136))))))) (q (q (q (q (q (q (w 0x4ec36088cb0046 0x50c1b5401b8046 0xda065c5750137 0x227c451813b0a4e) (w 0x6c03184130b9e 0xf8200dc0230006 0x155c35a80af0552 0xde3e0805a8047)) (q (w 0x4a468387a3112a 0x6c4383897100d2 0x227c45384771a1a 0x154409d874b0e2a) (w 0x23b404780fc815f 0x22642f68a3f168e 0x1db46868477015e 0xe0c08f408f8276))) (q (q (w 0x2be2698897112a 0x17f40158025135d 0xdac19889011336 0x1b0400d80af0706) (w 0x9600184ed0276 0xbaa057c191155d 0x1d441b58945059a 0x226c68680250e0e)) (q (w 0x1b0444b88a71062 0x6c047813b0eda 0x182c31340258006 0x1c1c07e808f8662) (w 0x1db4012889903da 0xc453889f0276 0x27f2012c01b1a1a 0x80c17240cd8706)))) (q (q (q (w 0xccc18980e70352 0x1d441b588f504ae 0x4ec36081391072 0x235c06686ad0cb2) (w 0xc012813911be 0x94090890a804b 0x26c423840258036 0x275c480802b0b3a)) (q (w 0x38413e83310f92 0xd7c43c875106d6 0x4ec36088a90002 0xaea066c55701b2) (w 0x25141438281059a 0x228c3a880fd027e 0x6c09d876d019a 0x229c418889b004a))) (q (q (w 0x190a066c003113e 0x1da42f040d18512 0x4341a140d38cae 0x108c3ef87c10b5e) (w 0x223c085880311be 0x1f0420489270706 0x108c3ef810b1006 0x249c1c1888f11be)) (q (w 0xa1c14082a281b7 0x233206fc70300ee 0x37c37087b9006e 0x200c3ef80db123e) (w 0x16bc085842301ce 0x237c1c1888f0aae 0x6c4818855124e 0x1ec201bc0cd004a))))) (q (q (q (q (w 0x36e47387d7199e 0x3ce01588670355 0x9f4198890108e2 0x4ec360875106d6) (w 0x134079410989a6 0x9f4198890108e2 0x4ec360875106d6 0x222433c887c81e7)) (q (w 0x604079411b90fe 0x4ec360822d09da 0xc00d855701b2 0xe5c4eb802a81e7) (w 0x47e238840f023b 0x3ca099c06f059d 0x6c2ab80d9023e 0x23ec18188da81e7))) (q (q (w 0x23446b411f909a 0x4a40d28845110e 0x4ec3a58715023e 0x11d423d83668253) (w 0x25c449c80fd0e06 0x232445e88c1106a 0xd8447541298252 0xa8444041439116)) (q (w 0x50c04780da82c3 0xe1c32e876d0492 0x1b041b5855701c2 0x23c46241438276) (w 0x5841b581431192 0x23e09d876d0d82 0x2e3c08f895300a1 0x30cc1514051870e)))) (q (q (q (w 0x22f44608835050e 0xdac12b80511192 0x230c21a811b0ea2 0x2e3c09d86c1079e) (w 0x19740c3801901b2 0x15442768557070e 0xc1c1808f0252 0x33401b80f30036)) (q (w 0x4cc2034051804a 0x30437c80e5007e 0xfe442688fb1116 0x275c02d408f8032) (w 0x46e06c87b10183 0x2cd42718b270531 0xe5c04780690236 0x1b0423885530716))) (q (q (w 0x61c3568ab70276 0x155c06c83870cba 0x3642a9808e8237 0x47e02d87b0811f) (w 0x1ec01f8c331075 0x113c392866509ce 0x11b4190832f086a 0x13d44b8847508f6)) (q (w 0xe2c1f3811f166a 0x154c4d784710056 0x2adc1c38b8f07f2 0x1a406c80190d5a) (w 0x13b40c0808f0276 0xdc079801b0236 0x1b042ab8051019a 0xe1c32e81870276)))))) (q (q (q (q (q (w 0xfe01280030706 0x221c07086e101b5 0x2ec44040698aae 0x101c021830080f7) (w 0x1ec07286e105c6 0xfe4238838b0a1e 0x149c49a801901b2 0xe1c32e8187011e)) (q (w 0x2adc2ab813b0d82 0x1b0404780690d5a 0x19740c385570276 0x1441c1803f070e) (w 0x9400d800301e6 0x23c201fc037019a 0x241c467808d09c2 0x72402d88e110b2))) (q (q (w 0x4cc3f087bb13ae 0x42c07280e1100a 0x1b0406c83831122 0x16bc09d85570032) (w 0xfc483885911c2 0x334012801b006e 0x36400d8916806f 0x960128557006e)) (q (w 0x56c07a403780c6 0x8141ac403f912e 0x1c1c14385d703d6 0x225c1a0803f03da) (w 0xdac44d8831113e 0x28dc4fe87511196 0x268a01fc13b0d82 0x6841b5834b195e)))) (q (q (q (w 0x1b04418889710f2 0x232c01286170276 0xfc2ab813b0d82 0xc1c1801b006e) (w 0x56c44c4051804a 0x232c06c88970176 0xfc2ab805104ba 0xc1c1813b0d82)) (q (w 0xdc00d80250c2e 0xde2558088804b 0x100c05e80b307a9 0x6c4858024807f) (w 0x6c05685570242 0x17ac541401b804a 0x36408e8470804b 0x18e686818500a3))) (q (q (w 0x1532034cab10055 0x3e225800f0eb2 0x4ec320819512f1 0x2361bc82fa80f7) (w 0x13fa00dc07d0035 0x23e5d3827d043e 0x23c059c53b03e5 0x43205dc01b0a76)) (q (w 0x5e2066c60d0be2 0x2414090815f014e 0xb6c232855702a2 0x11b425d8b6d01b2) (w 0x4341c3865d1326 0x2ec06680a78036 0xaa05dc01b0a76 0x289c0b140cd8d9e))))) (q (q (q (q (w 0x28442cb82251752 0x6c0c989a5019a 0x6c05d84e90166 0x2ee367810c8167) (w 0x29e00d80b3014e 0x14c4059c1f50001 0x262053c01b014e 0x1644289856b04c2)) (q (w 0x17cc2f8802b047a 0x6c2a1854102de 0x3ce198878c81b7 0xee4015811b81fa) (w 0x6c06d860d0be2 0x21f4078874a81b7 0x236a08ac1150f42 0x45208ec70705fe))) (q (q (w 0x1dc03c835f0546 0x1e6c1df81390462 0x1e8c3d487a70f5a 0x2ab41438281097e) (w 0x6c292864301a2 0x2cec3d340d1823a 0x1b8437884bf0f52 0x8f41c583870e06)) (q (w 0x474068860d0be2 0x34600d80a701b6 0x62c0ba81111295 0xce42bf40db81a2) (w 0x3d43d588f111d6 0x34406d8899117e 0x68c3e640d1814e 0x108c4ae80d90fe2)))) (q (q (q (w 0x37a06dc9730216 0x17c07ac5af0032 0x1e406f41159102 0x234408a88ea823b) (w 0x226441e88e3117e 0xbe426f8cfa823f 0x1f6c4ae86830796 0x1c1c451888b0766)) (q (w 0x13c3e441298036 0x6141fb80d901c2 0x19743788ba50322 0x21e450d83870316) (w 0x5f444d8831112e 0x1c442b384c48267 0x69c22e81830287 0x234c33f818b00be))) (q (q (w 0x27f409a81391072 0x8fc04c413588e6 0x9ec06f8889153a 0x10d428b8d2912a6) (w 0x169423684710aea 0x1b403c80d904fa 0x90c3a58b8f061e 0xe1c35685af12e6)) (q (w 0x5462a185250276 0x5440afc1f90349 0x364027894682a3 0x257402f87f30662) (w 0x54441c887f0216 0x150c099813502be 0x5461c1861702fa 0x302c07e80f309d1)))))))) (w 0x79c3830266 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,136354945515551),(3,1805962143481282566),(4,14698537099),(5,927828394523099279),(6,1523745),(7,8670956105227069120626),(8,98967590600843),(9,1117021915707818015),(10,13893157015),(11,594280738806770214743078035488),(13,16644522015),(14,86442144147048117584379915),(16,139104932995150),(17,19109822904841900322993826641530314778),(18,1139543212648210546),(19,132506923581645),(21,14228750536),(22,15101231311),(23,1040418382992457758),(24,71032472508611137990008890),(25,120410080518291),(26,53198971783196262018416775),(27,4612122917621169643546),(28,41875225666765681616958568716751650875),(29,1121528264047263861),(30,1013426476873629712),(31,14955417406556660593777863545090957334),(32,8670956116225004118170),(34,1382809556954843590091062144868479267229663263),(35,136904701427881),(36,500916415587232793043177014201484484821024),(38,16175079636),(39,38385880409104717546043189541492367475),(40,113813144616983),(41,4746653355892999837050313785360439),(42,1135030263882711072),(43,492749472769627473792103545274663564492832),(44,34760528289403533395222557),(45,14228775057),(46,1139547610761756872),(47,2292159897098957734867316498489366),(48,13355924648405873598509),(49,47525012556335289243958113809715167263),(50,1121530463070601422),(51,442401),(52,116562125750422),(53,9335174029561348849864),(56,12323713114164265476113),(57,34456525929045055559090193),(61,307045703918259249557938118688),(62,33),(63,116562125750471),(64,20605468108578697137113713463194304544),(65,1013396788114227233),(67,7018337715373481954060030612308060),(68,414381195644887066),(69,83020845899831),(70,61147003124512628533347503401696133197),(71,1139543212648366112),(72,238052656504864),(73,1342130966025822218),(74,1585335794821341216),(75,15101231249),(76,98967590625448),(77,563013732343971872),(78,1135030813638991904),(79,32038157726939636452900870),(80,7859020125214430339211),(81,623994322212017044030004527136),(82,123707273224246),(83,596756922666759280339043221535),(84,123615579906890551083130902),(86,14697775127),(87,32156760635029823946020915162649754534525299580955),(89,136905372786865),(90,120409946300555),(91,1135030811692597264),(92,1121530463808766035),(93,1139547611097522321),(94,17594266599438),(96,113809520992370),(98,9298240006267967594703),(99,1040451924137681010),(100,1823976541990764550),(101,1067421838948663328),(102,9335174030110903337160),(103,9187519000631897063538),(104,4685791281475193783599331457368095),(105,62476231120297846563905700633982074914),(106,1139543212648259791),(107,7018293146508572174869041974296602),(109,172874636907439135278884250434194675500775684387889178),(110,309515236545922659104250413088),(111,18777373877034661764033056755624828934),(113,1526775254897754184),(117,16321753051493542756696070),(118,138550948839478),(119,626472622171607635956560248947),(120,1860030078961049617),(121,12706380457591768414397100730586920167817767560541347032334367),(122,18777373906751267483648785780507402263),(123,9187293788211378331798),(124,76473450479709305011683358),(125,134697892724818),(126,491552),(127,8080511673881502826610),(128,1058472921126355058),(129,1139547611097325726),(131,1135030257842610208),(132,626470505481381511754314162208),(133,3959676957),(134,16174973073),(135,837769594638090272),(136,43432857034769),(138,304923242990224872337365377819828684062751),(139,6287799547125206915428236105416738),(140,1134993971475644446),(141,139103993176096),(142,2292159897098957734867316498489359),(143,4868332967908058817435746164801567),(145,15089589791726120427526),(146,15089589791725851959306),(148,42041703716997032351507843696661102623),(151,579421831705618386133667209248),(154,296757132197665930584187890941610256752667),(155,10551947481160811274251),(157,413),(158,14942272559708702466054),(159,66528037625944),(160,98967926169768),(161,67793143044010040792688822061474480142),(162,270233571908861974),(163,129208119345175),(164,707150362641645626),(165,1058466322848129171),(166,1134987379708313724),(168,12706380457591951180162544225110472297408285581520395739332639),(169,131956093378672),(170,337591016228111690787915248042127814549527),(171,139104932995279),(172,1193225997186932651771756305909334795612250122),(173,68725987041312),(175,7584129121),(177,98967590600871),(180,16980517037),(184,698121168188039223),(185,70730240959116493882179698),(189,12214255646),(191,7018293133813522750213142809591839),(195,1288047087694594062),(196,10551785325735635435527),(197,6510313504),(199,2292159902540378378306198247325725),(201,1121528813870399654),(203,5111746643765315411758915523100703),(206,10551785325185745502233),(210,202317723639905),(211,1012658830597341971164761939978),(215,175925820104729),(216,139104396075040),(217,11438305440069153341480),(223,1135026958905073696),(225,10268860530),(233,9187518995683692052594),(234,80273610948643),(239,9187564043223227007144),(242,124804368777350),(244,1135030262003892257),(245,14905419600110310195234),(246,132506588029042),(250,1121528813869998255),(251,1892559),(253,1135020361030000672),(254,16175079625),(255,194620672491619),(262,14228750535),(263,136904701190279),(264,4564002723181297032928555589623839),(265,916183833466578105988018880562),(266,960673812940915499691307376719),(268,981896882577531018),(277,11807051227535143034912),(278,1441290985154633760),(279,16712106153),(281,9335137998011657822240),(288,9187577556224219463794),(290,9298240006267967348906),(291,1062978719373975691),(301,202317723312173),(304,139103993348269),(306,1058470170803470504),(307,1139543211976310845),(308,16174686353),(309,8043708259925788049435),(310,16980582514),(311,138554573168781),(312,8080583733674698309770),(314,14698078355),(315,127007083249814),(321,183628508815374),(325,277328793864097631546246447120),(328,138550948626464),(333,14094114963),(334,1017933924792713330),(335,120410215088278),(339,39880612835046621321395870992745816074),(342,18136064199188913963876374),(348,9150296712870456139806),(350,7383693401798483610300884095459404),(352,8855491060922825105507),(353,4243016879569929216022),(360,8080619703639388446734),(362,53332488462385),(363,120408737988662),(364,1135020368277913632),(373,20605326094568736334550798092787392546),(376,66526963638304),(378,8301967180554329079839),(379,136905372278937),(382,53332488683552),(388,307039356319764441765379637276),(389,1139547611097555058),(391,3449203),(395,68727060914280),(398,94909974516707936260407322),(400,1824012830304206920),(401,159),(403,416),(405,1837523629186318408),(406,71032915284509902316421174),(407,1769969634775760968),(413,981871590654828571),(420,9187564043224904753297),(421,1013393482733314071),(425,8080493645739030790198),(426,128108541395150),(427,1769933346462318598),(428,14942272545964605792262),(429,837748703111888927),(430,1080987068085764150),(433,2776769484514542372688365459945816239288614943),(437,21475328032),(439,21475229728),(440,15089702383366206349318),(442,33853944816845430664527916),(443,14942425704640249831496),(445,1058472916629209118),(449,183),(451,428),(452,14351814606019314769930),(457,1468216364308684806),(460,14351832620417824284678),(463,37480722275694266527842348),(470,891425031574052344718489354278),(476,127008224387187),(480,2028466290842674116885172300431366),(481,13355924648407215857675),(483,3959685149),(485,136904701190297),(498,36271464338120168576712728),(504,129207784546474),(507,1139514620849135674),(509,183623744045126),(511,183623744045070),(513,3691397142),(516,16174973135),(521,8389091360),(531,63779392602162),(535,2170472872860861767495074378301450),(537,309515236545922659105659748386),(540,16617317561419300461217300369379508230),(542,1522266157712302098),(549,14698569842),(553,981901281160478835),(567,199018785882147),(578,539798683504848137909903155339),(585,1558361475721682970),(599,76473745650164370754699433),(603,2676407947229037069992783406548617997326696454),(605,136905372786872),(606,542278794823679445675146977338),(607,1053921485226065969),(608,1121530463741853896),(609,123313975794438577060413468),(612,12987052816778052313120),(613,3579082699059637731350),(615,594277112176858300195380060191),(616,8634062628077853401235),(619,4612203994514123972650),(620,126457931743432),(621,193520556802080),(628,15705333875),(629,129208120270962),(630,15705358563),(631,15436898419),(632,247603725516224686323537100806),(638,9298240005718076661856),(640,1008908581716049953),(655,1080950781651451934),(664,1121528813869990002),(665,27649245216),(667,13282196222757367775272),(670,1058466322848489614),(671,23575640055607891937320966),(675,4243021385370123370522),(681,13892763783),(682,1139539913509396685),(683,17594266632214),(691,436892599731879950),(694,15089945614031377539106),(705,126458133069938),(708,11585118278274758623263),(710,127007821758663),(718,13490135175),(727,409860003831472142),(728,9335174030106943537182),(737,13208413748962376736809),(751,13724918087124272185396),(753,921139219441970303187357696050),(754,9335174021861546049650),(755,136905641074802),(765,1135041810433212531),(770,206716307144808),(771,1121530463137849554),(778,136905372786869),(781,15772377202),(784,68726725247035),(786,1139544862318485692),(791,1139543212648112304),(794,563013732679901276),(795,68725986557981),(797,1630431714076123171),(800,62128917250080),(802,432),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(812,3449143),(814,3514655),(815,3547451),(821,3186967),(824,175924612169745),(825,1139547611030405333),(831,6510280736),(834,14794739135668052885538),(837,8634112177563386011744),(841,1751932143837470730),(845,30225285546889652440727562),(850,3187015),(854,420),(856,3547447),(863,711649014735487006),(866,792375319070627035314632597536),(869,3547457),(870,123155906691105),(872,3219787),(873,1135044010866016371),(874,1228871),(879,1035908187906162790),(880,7583555601),(881,30225396254380090508771338),(888,3514703),(890,3187027),(892,1080944184179867760),(894,70730646661362233630933022),(897,393248),(899,8855419042361449373723),(900,9335174029561348923596),(901,911200040096166688525550100510),(907,851282596570955932),(908,187),(922,127008761045127),(923,3416427),(924,58830449360938),(926,175930249486368),(930,409868250168680467),(932,1053922586415644778),(934,13651153631026661179442),(936,8120565792),(937,16980541613),(938,2250768519609297657881),(941,3416435),(942,68723436568618),(943,1139542662825287794),(947,14698520690),(952,819754099772031030),(953,916146359274931756155043266610),(957,563003285842886688),(959,8634058098081557733406),(960,1103501769634365555),(966,139103993176252),(969,139104396075196),(970,1121528813870293106),(972,1058473471284658290),(974,1504253408134668358),(987,9298167939323516395550),(992,1139527814250438770),(1002,119860660609139),(1011,14698496147),(1012,32989308600346),(1045,10551947470165694996502),(1047,819735405792378934),(1049,837749804301860922),(1055,7342856270845887814182767992504394),(1061,12323893270796898484296),(1064,9298167939323515895838),(1065,175925820129309),(1067,76171514195260713998024819),(1075,15638012054),(1076,4612231017210124394528),(1080,6715317436811363737627),(1081,1058466322848276615),(1112,14698586266),(1116,14697947250),(1125,175930249535520),(1138,120410617774219),(1146,265742616732360726),(1148,175925887229977),(1152,139104395829436),(1154,76171514199764861837590708),(1163,14698070130),(1172,100957481266341228218777670),(1179,139104932561010),(1189,9298140877039728304144),(1192,1008919579853389968),(1195,554663030920027897868583698464),(1196,8264988108623579283489),(1198,517946946456313882),(1200,10551974509357457203214),(1201,8486484160886587252763),(1205,7583563793),(1209,409860003831472150),(1213,139104932765865),(1214,563012083009732650),(1217,3383611),(1223,14698496114),(1225,9298280541963484291187),(1226,1585320401255899168),(1228,3547423),(1231,69521278363136448215449715),(1233,138550948626493),(1234,136904701657289),(1236,14020088508102268911676),(1238,517946396431958042),(1249,3514721),(1252,202317723697169),(1255,120410617798861),(1257,1008886590141939808),(1258,3383643),(1259,14295416946),(1266,120410416455834),(1267,3383607),(1268,1657393389933256808),(1280,9335137998015349252265),(1283,139104932561077),(1286,1135044011469906035),(1287,70730646787462470421659686),(1288,1121528813870227632),(1289,8634112156672665083962),(1290,108203325485551235583762470),(1291,8634112154473641828406),(1292,9298240006262598221958),(1293,8855446063957603205152),(1297,10604478497),(1298,130306826453197),(1301,1396179110363324454),(1303,8633787858466026315806),(1305,14698528882),(1310,3481969),(1311,139103992914077),(1316,3383667),(1318,563013731270230048),(1328,9298275992726473170974),(1330,96768433111182),(1334,129207784136843),(1338,72846488503903778604712080),(1339,1794195),(1340,1139543212648317098),(1344,13651113095330338922551),(1355,16980082805),(1358,16980476085),(1359,11585073225236054728730),(1361,66195662330929307807113371),(1365,139104932765884),(1367,12987016787981905813536),(1371,3449191),(1375,616564261504849560192244039702),(1380,15503794326),(1388,1139544862251368652),(1391,129207314784410),(1392,75264524642109967161540760),(1400,13577312604388663763017),(1402,9335137998015014060238),(1403,139103993151661),(1404,563003285842837578),(1406,15503794342),(1411,175930249314333),(1415,13356005721448725102666),(1418,13577366650333239771233),(1419,9187564045425672847533),(1420,120410281820299),(1427,1139539913509298381),(1432,16980582581),(1433,139096341807136),(1434,13208413754460270772294),(1435,9335137963375833579550),(1439,16174686377),(1440,136904701657257),(1442,15503376519),(1443,837768498281513018),(1454,1720455),(1460,15089999657227509891106),(1461,15100780689),(1462,136905574195431),(1463,1657386792527921249),(1467,810742502202261534),(1478,1139539913509036205),(1479,3514715),(1483,129207314800794),(1486,1666466566462398514),(1503,1622039),(1506,1666466560019808338),(1510,8892141388779454971934),(1512,1085496717980590253),(1516,129207314391179),(1525,1121528814205984944),(1529,1666456664415027250),(1532,139104596959389),(1539,1630361895557636173),(1541,1121523315976298665),(1547,132506655146185),(1552,15503401095),(1558,111838108835827811588194388),(1559,124806650757288),(1560,1085496717980950733),(1564,123705595469969),(1571,1396179110363324438),(1576,927840490828922958),(1582,1008905284121591904),(1593,94911671576630870917136428),(1599,1711436585126035516),(1602,1058470171944280203),(1603,12987070839973862924320),(1609,1522279352187379730),(1611,6510051359),(1612,1843233),(1614,1085496717511073962),(1615,1035948325114331336),(1617,792729752825872427),(1618,792729751214448679),(1619,37782510941167465194053654),(1623,15100780697),(1626,1396207701423775799),(1637,15100797085),(1647,11585046203638290464813),(1660,9298280511173198815356),(1664,708177872841491411418101317646),(1670,9298140900131283918875),(1684,203417369329699),(1686,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac23680ab0f01 0x34a406f843901b2 0x11b403b8079086a 0x197418780d9030e) (w 0xe1c356867f0aae 0xf9c079813502be 0x54430685f10056 0xe0c09483b90c2e)) (q (w 0x3ae053801b01a2 0x225413580db10f9 0xe0c0be80eb117a 0x45446840d181a2) (w 0x226441e88e3117e 0x36c068836481b7 0x29c1c1817d0252 0x36e143836e81a3))) (q (q (w 0x228c445833912b9 0x22a2075c7071242 0x155a079c89702b6 0x21644488d0d01ea) (w 0x275424940f591c2 0x136c06c871508da 0x45609c84ab194e 0x3cc0af841301e9)) (q (w 0x22f408a88ce81eb 0x47c07580f301ea 0x34605380d10706 0xeac1d789e91251) (w 0xdaa07ac6d1065e 0x1cf41ac81eb04b6 0x1e603c8188822b 0x45406b81470995)))) (q (q (q (w 0x275451e80db00f2 0x1c5438d86cb1332 0x21e425584db0e42 0x20c445488951146) (w 0xe2c01c40d79136 0x246c2368471086a 0x5f44b980d9028e 0x35c0ad88cf02b6)) (q (w 0x104c44b403984da 0x344136803911c2 0x1541c1801b014e 0xe600d80d104da) (w 0xaf412a86930e81 0x1cdc4ca81370ab2 0xc9c38a865d0e72 0x228409d8387077e))) (q (q (w 0x231a02ac8951426 0x231446088350102 0x112040c01b0bfe 0x9f4652404589ca) (w 0xabc381831d05ca 0x1b401b88910002 0x1ab432c85af0272 0x6fc036c6450cbe)) (q (w 0x29e2778af501e6 0xf9433983a9133d 0x155c06c80e108da 0x2654557845d01e6) (w 0x228c43c8a1b015e 0x226c4188897112a 0x197409d87150bfe 0xd8a057c3870de2))))) (q (q (q (q (w 0x26b419983350d8a 0x1b0444584cf0e06 0x6c35686590276 0x2ac1d483c081a3) (w 0x114c4cf83fb1a52 0x11c4236838b086a 0x129c068815f0ce6 0xc3c1c386f10316)) (q (w 0x1b409c80a70d5a 0x16bc00c80d90036 0x10c278406d92e6 0x26b40728333066a) (w 0x20d443e80db153e 0x6403688c11192 0x1b044b985af0272 0x29c322865f0276))) (q (q (w 0x37c09a818680db 0x22f443f88db00f2 0x1974209883911a6 0x2bc03680ab870e) (w 0xe0c01c801b014e 0x44408687a280db 0x34644a8583014f 0x35e088815b0f75)) (q (w 0x43406b81110f51 0x233a06bc58304da 0x9ac1368115806e 0xe40be80d7117a) (w 0x22a206bc06d0036 0x47e44b815b04da 0x2484483885901bd 0x16bc0ad80191122)))) (q (q (q (w 0x4e4136811512e6 0x37c1414115823e 0x17c07386f101b2 0x22f443f88db070e) (w 0x47c08a883911a6 0xe0c00d806d01ae 0x35e30b80f280db 0x1562d1889700aa)) (q (w 0x24c27a82150cfd 0xcd43b486990bc6 0x69c1c480c90666 0xabc4d68a9f01ca) (w 0x5fc09b863b0316 0x36400c80370102 0x17fc09c89730b5e 0xc3c1c38b8f0cba))) (q (q (w 0x1cdc322865f0d5a 0x1542d1801b064e 0x16fc2e680b88103 0x236415784e50ee6) (w 0x15404088d710fe 0x15600d86ad061e 0xcd425b815f01bd 0x2e3c0bf863b153e)) (q (w 0x4e4322865f070e 0x16bc4b9801901b2 0x36c0228a9e8103 0x232441a887d118e) (w 0xdc04088c51182 0x4ec36085ff0272 0x2bc05586450cbe 0x6c193873700aa)))))) (q (q (q (q (q (w 0x11603683830072 0x22a43bd8c9315f1 0x1e400386f704da 0xefc32e8745026e) (w 0x225443c88a1070e 0x4dc0ac40079062 0x233c4838859010e 0x19745c7891b1122)) (q (w 0x17941c38973006e 0x1c09c84ed02fa 0x9b446588e080ab 0x15444b813b0d82) (w 0x6c036804500ab 0x23c201cc3830072 0x3dc4658c5d02d2 0x1eac47581c905ee))) (q (q (w 0x39c03a87f501be 0x16bc08586c101b2 0x22044ab813b12e6 0x20f447188bf11a2) (w 0x5f41c180391132 0x17ec23640398036 0x166c628404596da 0x31a036ca070c52)) (q (w 0x53c58c407586fe 0xfe01f85568103 0x185402280d90c6e 0x4443d180bb1152) (w 0x121c43c88951062 0x284406640878036 0x13a40c98c1704e6 0x23e29d8365011e)))) (q (q (q (w 0xce42e680cb17d5 0x24e4488b6d03ea 0x24c30a808b0089 0x6c0be808f06ca) (w 0x2aac0864087810e 0x1e8c045c0fd0662 0x29d2047c8950222 0x1eca049c58b0aaa)) (q (w 0x1c0c13e809300ae 0x4443d887ad0f36 0x8430b84ef0b46 0x1cdc04785ff0116) (w 0xe41c18087064e 0x29c44a408b8036 0x232c3dd408f993e 0x246a049c13b0d82))) (q (q (w 0x43404940a78826 0x283464f808f0222 0x1b04506808f0456 0x6c043808b0276) (w 0x2afa043c3830072 0x11ac06c8201086a 0x15041cd8ac90a42 0x8bc1fb87168117)) (q (w 0x17c455585930c22 0x262047c02b00ba 0x59c4198279006a 0x1f9c57b815d02da) (w 0x1e341238a9d0ade 0x23c2c883d115be 0xd627184e90116 0x20ca047c555011d))))) (q (q (q (q (w 0x127c250844d07a6 0x1a3c15281b28127 0x3941c483570c9e 0x4840c3855700ee) (w 0x2694047806b0126 0x9f414080350e6a 0x406d80790e06 0x1e8c360865d0cb2)) (q (w 0x44409d83870d5a 0x20c444a88791146 0xe404383831136 0xd600d850502fa) (w 0x1de14480f10a65 0x164c308816b0e2d 0x2aac458844108ce 0x24e015805d0be2))) (q (q (w 0x512055c555134a 0x83c61740af824e 0x28fc13a80b983ca 0x1643f5832d17b2) (w 0x16659884e90aa2 0xcc41a788710045 0x1dc4035859b0c52 0x2ac60589a51112)) (q (w 0xa1c0008b3100b2 0x220c416888b0a66 0x181a011c01b0276 0x16ec2df85cd086a) (w 0x20437c405989c6 0x61a040c1530ffe 0x197403c80df06e2 0x10f469440bb870e)))) (q (q (q (w 0x1c4405d86f5000a 0x2abc22e84c50e1a 0xf9c040815f0c82 0x121c39a89a500d6) (w 0x42c09d87150c2e 0x1ab418782af00b2 0xd3c03640058002 0x302c4d28c5100d6)) (q (w 0x1b42f98bf880db 0x2ac00287f10002 0x8c08582af00b2 0xe0c01a86ad061e) (w 0x1600d8039010e 0x1bec5b785071859 0xc242b6839f0f3a 0x1c0c4298333066a))) (q (q (w 0x8bc1d485cd01fa 0x2e342aa87710056 0x13bc30b84870aa2 0xe1c378874b0d82) (w 0x220c44386ad061e 0x2abc5988673105a 0x8e09d87151116 0xd626084351789)) (q (w 0x494054405989b2 0x1641d4832b07ca 0x222450b8c070786 0x2abc000845d0046) (w 0x21e4416835d1116 0x1c542ff887d1106 0x8e356830f0276 0x1f240c780e1007d))))))) (q (q (q (q (q (q (w 0x12bc18380fd0e06 0x2e342aa83a9168e 0x20c444d8487011e 0x1c544518aaf1662) (w 0x67201fc01b0276 0xcac18483e50246 0x284c60380590752 0x422e803f1142)) (q (w 0x286c4518079155e 0x17fc44d8831112a 0x4ec38a8617090e 0x1ab418783870cba) (w 0x13bc19387370046 0xe41c18087000a 0xe745df403f8036 0x19640a986f9188e))) (q (q (w 0x159c18440598d5a 0x190455780df08ba 0x1c54243805902be 0x197403c810b0276) (w 0x28aa02cc3a9070e 0x1b6356865903ae 0x32142aa80590125 0x50a02cc01b0c2e)) (q (w 0x2abc06f80bb08ba 0x4ec38a815f0c82 0xe1c32e80790216 0x2a602b89148103) (w 0x164040890d11f6 0x185c24385ff0002 0x6c27783270e6e 0x3f43aa87cc80b3)))) (q (q (q (w 0x2cc462884af060e 0x42c3f88a3f0aaa 0x2b645128622818f 0x16ec2df85cd086a) (w 0x31c46384e50197 0xabc0368059118a 0xc3c0438023007e 0xe419387370d5a)) (q (w 0x6c00284ef0706 0x9d447281e4800b 0x8e220846d16ba 0x8c36985410055) (w 0x21465182ac8047 0x2d425081e50242 0x36406180af0fd6 0x28c238846b04fa))) (q (q (w 0x1b4c29285150a26 0x8c1bf838507a2 0x13a443c88910672 0x21f444580770f42) (w 0x321453b8a188047 0x41405083e2807f 0x1104236849d09a2 0x2443ab40598056)) (q (w 0x2163698525162a 0x212048c44d105d 0x65c1a98059070a 0x269439a803f1112) (w 0x1dc3d080010046 0x21f443c88911116 0xe0c00280870072 0x2d12011c17d0036))))) (q (q (q (q (w 0x4840a4855701b2 0x18dc3f6808b0082 0x13a427184871152 0x11b406c88f480b3) (w 0xc3c15785bf086a 0x16602c84e30d5a 0x228418b83af0a6d 0x1cd407a872f007e)) (q (w 0x36c5578001096a 0x22a450d88a3012a 0x141424385ff1136 0x4ec3a587150d82) (w 0x1402c83870de2 0x8c00d8039010e 0x10419c8170807f 0x202020c7ff1242))) (q (q (w 0x10403bc41310b2 0x1060858487134a 0x4ec36088cb1241 0x1b044658080810b) (w 0x25f442c40818276 0x2860ec81dd1092 0xfc02080850102 0x140118059090e)) (q (w 0xb6400d8039010e 0x327c42b4023800a 0x36c55780dd0752 0x226c41888a91146) (w 0xfe09d87150d82 0x121c01f80770109 0x36c024403f81da 0xfc16c40418316)))) (q (q (q (w 0x21c0028023007f 0x8e1c180390036 0xd944c7834912a1 0x12603a844b03a6) (w 0x127c0a480bf01fd 0x112c24389171172 0x1de45c81e480b3 0x1d40a987ff016a)) (q (w 0x2840d280de80eb 0x197403c807505a2 0x4ec1c3810b0e96 0x7ec275826d0896) (w 0xa74136804900b2 0xe0c01c817d05ae 0x33a024c01b0046 0x163202cc44b0ece))) (q (q (w 0x1d623684710882 0x2c4166852b09e1 0xc6c2df85bb0426 0x197c356830f156e) (w 0x38a040c0d90c8a 0x116c4d4843d0972 0x135c3b985bf062a 0xc3c3be82af09ca)) (q (w 0x4e446981310d5a 0x4ec3a5857715e2 0x16ec27d8080810b 0x26b427282510472) (w 0x1ab4187895d055e 0x62a040c55701ce 0x94404f408d811a 0x26b407281d90086)))))) (q (q (q (q (q (w 0x244a00cc01912ba 0x1fa204fc8d7006e 0x1b5450740a38662 0x22540038154815f) (w 0x13b414e88971062 0x4ec3a5808c800f 0xe5c00a8068811b 0x321c45140698056)) (q (w 0xa6a05ac8971152 0x2fcc53640bf889a 0xf7424d84a1086a 0xbf2061c0bf0d7e) (w 0x1c941bb832108ae 0x29843a685bb03fe 0xc3c40c88250992 0x270c41380950d5a))) (q (q (w 0x10d40324095870e 0x3362dd85bf0b9a 0x203c40e82af145e 0x212a067c6ad061e) (w 0x20543bf82150d4a 0x38e40c83870de2 0x190415c88b902e5 0x173451785ba81e3)) (q (w 0x1f540fb84c1103a 0x30a07ac6ad061e 0x1ec40e80c39842 0xc3c4108819104a) (w 0x1ee30b85510d5a 0xabc62380d90425 0x2adc32286b1145e 0x2a0207bc6ad061e)))) (q (q (q (w 0x203c40e8a2f14c2 0x41613c800081ff 0x2088cbcd0001 0x3214000411597a2) (w 0x49643980008247 0x2093c2a70001 0x28040004129848e 0x601880008263)) (q (w 0xc8414082cd03d5 0x36c302836b011a 0x1f423a847b06de 0x4ec09f86c10eda) (w 0x20842938819100e 0x205c412881d0c2e 0x7aa018c5510036 0x8141018335027a))) (q (q (w 0x28ac18c831f058e 0x8cc4f389830222 0x2054366822d0d82 0x206440380d5083a) (w 0x9a4366408d855e 0x1b04090822d01de 0x23457a813b135a 0x203c277856b046a)) (q (w 0x162c00d881d104a 0x434366408d8062 0x4ec360822d004a 0x3f2012c031011a) (w 0xc6413833900fa 0xce43db807d1499 0x94018408d904e 0x96191801b101e))))) (q (q (q (q (w 0xa1c140833301a5 0x4ec3a880fd0eda 0xcdc5b587e28063 0x6c4069c0fd0a3e) (w 0x6c40780250232 0x288c215808281df 0x9464c80ee8107 0x640c340258646)) (q (w 0x18445ce835481df 0x4142b9410d8c26 0xac3ea83d70a7a 0x4162778b270ce6) (w 0xcc449b4111804a 0x94088813381fa 0x203c0028898826b 0x274c2ce87d0826f))) (q (q (w 0x24c02f8a7701c2 0x48c06388e311d6 0x13bc01c80050aaa 0x8ba002c02500da) (w 0x3645bb846d173a 0x1d6c0028c471662 0x9432286b1064e 0x4dc15784ef04c2)) (q (w 0x1f4012826d026a 0x13d42dd40058646 0x1c401e406d89f6 0x183201ec895101e) (w 0x109c2e684c110ce 0x311c06c846d086a 0xc8c339803d055e 0x19143588999000a)))) (q (q (q (w 0x44401283870de2 0x386191880e818f 0x9b40028c99018d 0x40794005804a) (w 0x1b044548b070fda 0x226440780230276 0x3ba063c323000a 0xccc073864f0732)) (q (w 0x325c38188f504ae 0xc3c03686451332 0x36c077c2af0d5a 0x209c42c88f11242) (w 0x154409d86c10826 0x31e19180c7000a 0x15ac122826f12b1 0x1d744ae82350242))) (q (q (w 0x140415781e90672 0xc8c06384ef000a 0x44617a88a2818f 0x48e45182f5018d) (w 0x4d627082110521 0x203c0918139912a 0x48e06380051146 0x340468680190aad)) (q (w 0x19144cc8413104e 0x201414480b68033 0x209c490810b0e06 0x31c00281230826) (w 0x70414840b78646 0x2dc64c80c68247 0x49425e818a816f 0x47a063c3d71152)))))))) (q (q (q (q (q (q (q (w 0x2dc01288990c36 0x52c092814c823f 0x209c08588050012 0x1b040a1c8cb027b) (w 0x3043dd41458276 0x34342ab86e101b2 0x2dc00288271242 0x140a280c19196)) (q (w 0x47e09d86c1023e 0x186c0a2c03910a1 0x47e05b8005023e 0x203c09cc1110271) (w 0x47e08f80051146 0x4ec36080050285 0x17c4674143823e 0x104c42c89071242))) (q (q (w 0x2dc0028143015a 0x47c0028119023e 0x4ec36080c0815b 0x233c03c80de816f) (w 0x216448389211a02 0x266400280b70826 0x464056811f0c8a 0x1f41918005023e)) (q (w 0x268c25e8c7e800b 0x15a42ba8001024a 0x1406a83d71152 0x3ca000c13b0efa) (w 0x1444c800102ae 0x4f2000c4ef004a 0x6420983f90042 0x9400281570aa2)))) (q (q (q (w 0x31a000c3230002 0x9400283f90042 0x9401088a901ae 0x1e644c83f9000a) (w 0x4f468680510aad 0xfe42078021104e 0x1b044658025000a 0xc8c03c80010276)) (q (w 0xdd44c18cde8003 0x107419186cc80a3 0x1420c80050002 0x2264043880e8003) (w 0xcc42f9862480f3 0x18bc18c8b3f0282 0x162c53c805d046a 0x327c015405d9862))) (q (q (w 0x191432f805d141a 0x1e415784ef1862 0x1f40028001004a 0x154400c8078810f) (w 0x14277808715ea 0x66191807d0002 0x203a043ccf90219 0x1da056c32301a2)) (q (w 0xb8414e800f0386 0x23e2007c0190646 0x1b0441387e10eaa 0x3c46580778276) (w 0x4056813b0d82 0x9400283230616 0xe42d8400f8032 0x4007814502d2))))) (q (q (q (q (w 0x1f401280050646 0x6602e8af4801f 0x17657a81fd011d 0x203c047c1c11345) (w 0x10ac3d1807106d6 0x2254277805d09c2 0x1b040078001000a 0x1bc432289990276)) (q (w 0x138202ec025070e 0x21c03b836b011e 0x1ab4187813b0d82 0xabc00c8413055e) (w 0x94322865f00ba 0x13bc08a800f0002 0x1400781ed000a 0x464c800e8003))) (q (q (w 0x1633f88168003 0x382007c1f70001 0x1ec02740198026 0xcdc15c80d90fc6) (w 0x147c20180950662 0x205c40980fd000a 0x400985050aa2 0x3c00c8323055e)) (q (w 0x34c40740198002 0x6419180010026 0x8740eb81168033 0x1c0c51583350666) (w 0x1b432286b101fa 0x9615786ad061e 0x62027ca610119 0xd345bb401980fa)))) (q (q (q (w 0x1760b481310f26 0x1b0415c8a490185 0x209c02788cb10d2 0x205c157882500ba) (w 0x9dc64e829e809f 0xb9418c8201046a 0x36419d89e71306 0x214c16185470d82)) (q (w 0xabc02787e3066e 0x4c407c404f80fa 0xfb4028405d82d2 0x2934360845d0902) (w 0x232c19c88690136 0x1efc02e882714c2 0x20942d18551195e 0x79c6394051855e))) (q (q (w 0x32434886990366 0x279c4c182e5003e 0x151c360812d0256 0x1f8c19b88530586) (w 0x201c282855100a2 0x203c0278083055e 0xc8c00c80010026 0x4c191837a8033)) (q (w 0x24a009c0190002 0x6600080130116 0x9c40198af70171 0x16441e88129153a) (w 0x138c00980010032 0x13e28280248067 0xee401585f10ea5 0x1764bd802a80a3)))))) (q (q (q (q (q (w 0x4c05584e30031 0xee402e40198002 0x99410c852280bb 0x2d04598801102c6) (w 0x2a745a080988023 0x2ac008859107e2 0x2bf4015401184c2 0x184c11782270be2)) (q (w 0x2a8c019402b8a86 0x30bc0158adf0f1a 0x4c0008b310022 0x2bdc1e880188057) (w 0x2cc461740198056 0x4c00c805c8057 0x44015811b0002 0x4603e80010026))) (q (q (w 0x4009801900a2 0x641f78af68033 0x8c40740118022 0xae28080199132) (w 0x1402019c3230031 0xc140ef40518646 0xca02ec4bb0796 0x40078505004a)) (q (w 0x4d4407403380fa 0x141401288a3112a 0x3c01980110002 0x2c41940718646) (w 0x126c5328029090a 0x11c0e885630ac2 0x77c02e8b41044e 0x12ec0598b1717d6)))) (q (q (q (w 0x11942158905009e 0x2db425d82db0da6 0xcc008899309c2 0x4c00780710a76) (w 0x4427081230002 0x3264019400b8066 0x12444c400b8016 0x23ac08e88be8023)) (q (w 0x12405e883d11c6 0xbc0078011028e 0xc8c000800b0aa2 0x3c02c8100801f) (w 0x1f400580010026 0x9c2f3820c801f 0x3c29d82410f32 0x4009800b09d6))) (q (q (w 0x149c07b400185c2 0x209440e880f1042 0x33a005c0010036 0x52007c00b0002) (w 0x11aa008c5530742 0x4e4e7870900fe 0x440048a771065 0x10d42268052802b)) (q (w 0x1043a440278002 0x274c36f86f903aa 0x4ec3a586c1029a 0xbe20980768053) (w 0x9c0098029017e 0x4400a82af00da 0x2c00086ad061e 0x1a2c06540158012))))) (q (q (q (q (w 0x1ab4187800f0046 0x9e000802b055e 0x16fc1dd84590985 0x1a2c41f86210176) (w 0x13f447888eb117e 0xb8401f810b107a 0x1b424383270e6e 0x4356830f055e)) (q (w 0x36c29480dc8053 0x201c413870b0316 0xa440e88171042 0x2c09d874b0d82) (w 0xc3c157806d004e 0x29c000802b0d5a 0x400a802b004e 0x3f41758702802b))) (q (q (w 0x13042e685bb054a 0x20c4356830f0faa 0x228c0008a131136 0x226405a8617112e) (w 0x54005813b0e2a 0xa642480ee804f 0xabc272803b0b75 0x14fa015c6ad061e)) (q (w 0x26b437080e501ce 0x235c4b1882b12c2 0xa432289990056 0x409d86c101b6) (w 0x20e424789ac8067 0xcc0ec8d2908de 0x4ec36080db0052 0xc9c39b86ad061e)))) (q (q (q (w 0x2a448640298002 0x1b41938737109a 0x4356830f055e 0x239c01588e88067) (w 0xcc1fc87d50052 0x3d42ff86170002 0x9c15780150016 0x214686400b8002)) (q (w 0xa600080a10102 0xa60148963013d 0xa4478858911a1 0x197c17080a701d6) (w 0xabc00a80010c8a 0x2c428800b004e 0xe4007400b802a 0x2e03e80150016))) (q (q (w 0x13c2007c0171221 0x81405882810666 0x311c38180fd03ae 0x1b432286b11456) (w 0x36c356830f055e 0x243200ac13b0d82 0xc9c39b884d00ae 0x1ab418782af00da)) (q (w 0x2e191800a802f 0x279421a80fb15b1 0xb8c0574027893e 0x384000855701b2) (w 0x284c06580270242 0x9e00086ad061e 0x203c00d86730079 0xe1c37886451332))))))) (q (q (q (q (q (q (w 0x71c4b587a28053 0x2c27080270052 0xcfc37140279146 0x135c587804b01fa) (w 0x228c06d80271152 0x226c44f8a131142 0xc9c39b813b0d82 0x19cc01640278002)) (q (w 0x2c000881f0036 0x139401240298646 0xd2a019c029005b 0x17c3fe84bf1872) (w 0x207c463810b0e06 0xc3c157806d005a 0xee00081dd0d5a 0x1ff201fc2c11219))) (q (q (w 0x70401687d9035e 0xcc01f803b038a 0x4ec36084e10196 0x2c00086ad061e) (w 0x2982019c027055e 0x274017403b8036 0xc8c01380330016 0x17343ea84c0804f)) (q (w 0x44407040338b76 0x10c1ff40418016 0x16fc21d842f0087 0x1ab418783870de2) (w 0xefc2ac857b1a5a 0x1a6a023c3270e6e 0x15ec02382a50086 0x225469683bf0ab2)))) (q (q (q (w 0x1cdc1c386f10082 0x284c44f889b064e 0x36c01388971142 0x409d86c11146) (w 0x6c20d851e8083 0x10c3ea802a8087 0x2c19180250052 0xea014c041004e)) (q (w 0x9427285bb0066 0xabc05386ad061e 0x1040008029004e 0x2dac25f40298646) (w 0x4ec360836f025e 0xf0c1c9402b8002 0x4fc00a82050756 0x1d942f18a15166a))) (q (q (w 0x2adc32786850d4a 0x36c03683270e6e 0x13942df813b0d82 0xccc15786ad061e) (w 0x34b441a4015866a 0x3f2019c1d91072 0xb840078033002a 0x332007c3270e6e)) (q (w 0xabc356830f09ca 0x185c015800f004a 0x2c01380410052 0xf0c0938c46801f) (w 0xfc03085c306d6 0x245438188c9002e 0x1b0430b800f121a 0x2adc32286b10276))))) (q (q (q (q (w 0x419387370d5a 0xea007c0290082 0x16ec21a85cd00ca 0x1ab4187802d0b7e) (w 0x3c01480a7055e 0x3e19180410002 0x2e0078c990015 0x382007c01b01fd)) (q (w 0x62001c00b0006 0xc8c00ac00b03ee 0xf41c2806a802f 0x26940fb83230002) (w 0x1bc4322899909d2 0xc0058001070e 0x2c2828025002e 0x66c27080508007))) (q (q (w 0xe03e8002802f 0x228c40781390029 0x2c28280250006 0x382001c07d0646) (w 0xc099800b8036 0xbf422f85de802b 0xebc18b40198c6a 0x1da400c84330cfe)) (q (w 0x17fc07e833f16d2 0x226c41888990016 0x228c5b5835a8033 0x6407e89a3101e) (w 0x22a409d86c101b6 0xc00088a11146 0x3f44d18ccb002a 0x4ec36080db0032)))) (q (q (q (w 0x228c00a88a90006 0x5600b80011142 0x201c40c85270061 0x6c191881d104a) (w 0x5e00180150c2e 0x6600d83231041 0x38a00bc07d002e 0x1c0c40982d501e2)) (q (w 0x3f441282f103ee 0x440b881f000a 0xc00b85050036 0x1603e80190646) (w 0x16002800304d9 0x252a00bc323104d 0x1b84044838500b6 0xa7468688e100c6))) (q (q (w 0x2664276800305c2 0x400289210c8a 0x6414e80388033 0x4276800305c2) (w 0x4ec36080151196 0x6400280168033 0x12200cc0150826 0x1400b801903ee)) (q (w 0x5408380150826 0x147a002c07d000a 0x1d7c00d8323012e 0x9b400080050006) (w 0x104c40240038006 0x1400a810b195e 0xc08c802f0006 0x1464c8323002a)))))) (q (q (q (q (q (w 0x193c33580e88007 0x7c00d80fd066a 0x100c32286b105ca 0x16fc058807d055e) (w 0x20742e984e50406 0x2064403881f0dfa 0xb94356830f0806 0x209400086450d62)) (q (w 0x1600582af0036 0x19fa00ac07d009d 0x5400281b908fe 0x6c41288170016) (w 0x2a5c37e40058646 0x407e804f0662 0x326400582af0036 0x100a002c323000a))) (q (q (w 0x1dfc06c855d0622 0x1a44098a330212 0x24043f185750f82 0xcc419b82b90c52) (w 0xc9c07e8b330e6e 0x203c40b881f104a 0x14001801b0002 0x3f2005c07d0646)) (q (w 0xc005800504ce 0x40c024400580fa 0x22640028003101e 0x40c09b400b8646) (w 0x179419180050006 0x1400082e109da 0x3bc474400b8016 0x940eb820300ae)))) (q (q (q (w 0x1cdc32286b11456 0xc3c157806d064e 0x459b80158d5a 0x17fc0b486170b46) (w 0xc8c00580050006 0x417084ed0bca 0x32d428d4017800a 0x14c200cc53b09d2)) (q (w 0x6400fc70304fa 0x19143588001002e 0x2e00280030016 0x3f41988aab0099) (w 0x1f400180050016 0x6c19180fe800b 0x400286ad061e 0x2664037801c8017))) (q (q (w 0xac420140178c8a 0xeb410280c90712 0x2da40f5864f0e66 0x1b041b5833f0682) (w 0x5c3568ab70276 0x107400bc7a30ce2 0x1b042d1880f00f2 0xc00585ff0276)) (q (w 0x284c450889b1062 0x14454889f0002 0x5441340198646 0x168c09d86c11196) (w 0x216402b40158bfe 0x4ec36088cb004a 0xabc03683270e6e 0x5200ec6ad061e))))) (q (q (q (q (w 0x1400180190646 0x2e03e800b0002 0x268c27081cd002d 0x1b0400185a306d6) (w 0x228444d88310276 0x17fc00288a90002 0x284c005880f0036 0x56191889f0002)) (q (w 0x3e0008005001d 0x168c00785ff0039 0xc3c00a80a70006 0xc8c00080050d5a) (w 0xda005c00b1932 0xa740f5889706b2 0x100c17280e7043a 0x191435884ed05c2))) (q (q (w 0x1c0c005889b1062 0x1b041b58341067e 0x1445480010276 0x1cc0728650801f) (w 0x5609d86c10ce2 0x1074101800705d1 0x3c00a87a30516 0xdac381833f0682)) (q (w 0x1b0400585a305c2 0x432286b10276 0x22a444f889b1062 0x38444c8003000a) (w 0xd2c03987a2800f 0x268c2708caf039a 0x4ec360800b06d6 0x1e00380e1000a)))) (q (q (q (w 0x3e002801b0231 0xa744eb840900a9 0x13b417088f501b2 0xc003800b0002) (w 0x1c007800511e2 0x2c20980068017 0x5646588268017 0x1409d86c10016)) (q (w 0x32bc402400b800e 0x1b0408588cb00ee 0x5400380050276 0x1409d86c10016) (w 0x1e03e8323000e 0xc8c00d800f101d 0x284403a400b80fa 0x1c0c174827d01b2))) (q (q (w 0x64c10086450d62 0x1c001800109d2 0x1444c80f30016 0x1f40038505004a) (w 0x1c00f8002801f 0x3e03e800f0016 0x185457081130089 0x13a427084bb009a)) (q (w 0x1c007800b05c2 0x60018001000a 0x2c00087950099 0x60078003000e) (w 0x6c00083831019 0x56c43f40038646 0x1600088811122 0x2e5c55581210145))))))))) (q (q (q (w 0x8d44e487a100b6 0xf5c2b485730aea 0x12003c88b018a 0x4ec3a58007020a) (w 0x13bc001800110f2 0x24400940058706 0x1400080090022 0xd423640078006)) (q (w 0x21fc4b980d90faa 0xc3c50b8879000e 0x203400280030d5a 0xc8c00080ed0002) (w 0xe001826d0706 0x4001810f1121 0x403381f70706 0x1fac1e388788007))) (q (q (w 0x40018005814a 0xe00080670706 0x6c000802101d9 0x40bd800307f2) (w 0x8c44040038706 0xe0c0018001101a 0x203416b8038800f 0x1c1c180030002)) (q (w 0x400240038646 0x1c6400683830006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h104 h107 h108 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3958,(R u1 Z8 1),(R u1 Z8 1)⟩,Z917,(R (R Z1983 u40 40) u55 55),Z3085⟩,⟨⟨Z330,Z4041,Z330,Z330⟩,(R u32 Z1197 32),Z2243,Z3488⟩,⟨⟨(R u107 Z557 107),Z4148,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1429,(R u98 (R u82 Z2586 82) 98),Z3732⟩,⟨Z726,(R u98 Z1736 98),Z2767,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),(R u104 Z2052 104),(R Z3201 u61 61)⟩,⟨⟨(R Z378 u40 40),Z4060,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1235,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3559⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,(R u95 Z1474 95),(R (R Z2645 u119 119) u123 123),Z3764⟩,⟨Z781,(R u107 Z1790 107),Z2805,Z3901⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4002,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1058,(R u107 Z2091 107),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z446 65),Z4106,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1277,Z2349,Z3614⟩,⟨Z643,(R u32 Z1515 32),Z2681,Z3810⟩,⟨Z807,Z1867,Z2946,Z3920⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4020 u23 23),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1107 82),(R u98 Z2151 98),Z3341⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,Z1341,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3651⟩,⟨Z668,(R u127 (R u95 Z1598 95) 127),Z2732,Z3840⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),Z2990,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3962,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z940 u23 23),Z1997,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R u32 Z1202 32),Z2281,Z3495⟩,⟨⟨Z574,Z4152,Z574,Z574⟩,(R Z1441 u96 96),Z2598,Z3739⟩,⟨(R Z749 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2779,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3981 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u104 Z2056 104),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z400,Z4064,Z400,Z400⟩,Z1242,Z2331,Z3574⟩,⟨Z622,(R u95 Z1484 95),Z2653,Z3784⟩,⟨(R u32 Z785 32),Z1799,(R (R Z2884 u40 40) u55 55),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4007,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z2100,Z3318⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),(R u63 Z2390 63),Z3618⟩,⟨Z650,Z1535,Z2693,Z3823⟩,⟨Z814,Z1875,(R (R Z2961 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨Z288,(R Z4026 u23 23),Z288,Z288⟩,(R u82 Z1115 82),(R u107 Z2211 107),Z3395⟩,⟨⟨(R Z534 u43 43),Z4136,(R Z534 u43 43),(R Z534 u43 43)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2513,Z3680⟩,⟨Z702,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R (R Z2747 u119 119) u125 125),Z3849⟩,⟨(R u18 Z894 18),(R u34 Z1910 34),Z2995,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,(R u104 Z2041 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z342,Z4049,Z342,Z342⟩,Z1214,(R Z2297 u61 61),Z3505⟩,⟨⟨Z594,Z4156,Z594,Z594⟩,Z1452,(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨(R u95 Z756 95),Z1765,Z2787,Z3885⟩⟩,⟨⟨⟨Z159,Z3985,Z159,Z159⟩,(R u82 Z1012 82),(R u104 Z2060 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4088,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,Z2338,Z3579⟩,⟨Z630,Z1500,Z2664,Z3799⟩,⟨(R u32 Z791 32),(R u104 (R u98 Z1826 98) 104),Z2920,Z3912⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),Z2109,Z3324⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,(R u82 Z1316 82),(R u63 Z2402 63),Z3633⟩,⟨Z654,(R Z1547 u96 96),Z2700,Z3829⟩,⟨(R Z824 u96 96),Z1886,Z2968,Z3931⟩⟩,⟨⟨⟨Z304,(R Z4030 u23 23),Z304,Z304⟩,(R u95 Z1157 95),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3445⟩,⟨⟨Z543,Z4140,Z543,Z543⟩,Z1370,(R Z2539 u97 97),Z3686⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3860⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z3003,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,Z969,(R u104 Z2045 104),Z3194⟩,⟨⟨Z347,Z4056,Z347,Z347⟩,Z1227,Z2320,Z3524⟩,⟨⟨(R Z614 u108 108),Z4160,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3760⟩,⟨(R Z772 u111 111),Z1778,Z2794,Z3897⟩⟩,⟨⟨⟨Z184,Z3997,Z184,Z184⟩,Z1043,Z2074,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z437 65),Z4097,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,Z2343,Z3595⟩,⟨Z634,(R u32 Z1504 32),Z2673,Z3805⟩,⟨(R u32 Z796 32),Z1854,(R (R Z2933 u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4015,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),(R u34 Z2122 34),Z3333⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R u82 Z1328 82),Z2458,Z3641⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨(R u18 (R u1 Z836 1) 18),Z1893,Z2977,Z3935⟩⟩,⟨⟨⟨Z318,Z4034,Z318,Z318⟩,(R u95 Z1169 95),Z2239,Z3463⟩,⟨⟨(R u107 Z548 107),Z4144,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u95 Z1379 95),(R u34 (R u18 Z2560 18) 34),Z3704⟩,⟨(R Z722 u110 110),(R u34 Z1719 34),Z2756,Z3866⟩,⟨(R u82 Z910 82),Z1958,Z3015,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R Z1984 u55 55),(R Z3092 u59 59)⟩,⟨⟨Z331,Z4042,Z331,Z331⟩,Z1198,(R Z2245 u43 43),Z3489⟩,⟨⟨(R u107 Z558 107),Z4149,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1430,(R u98 (R u82 Z2587 82) 98),Z3733⟩,⟨Z735,(R u98 Z1737 98),Z2768,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z986 18),(R u104 Z2053 104),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z379 u40 40),Z4061,(R Z379 u40 40),(R Z379 u40 40)⟩,Z1236,(R (R Z2327 u110 110) u125 125),Z3560⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,(R u95 Z1476 95),(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨Z782,Z1791,Z2859,Z3902⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4004,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1059,(R u107 Z2093 107),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z447 65),Z4107,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,Z2351,Z3615⟩,⟨Z645,(R u32 Z1516 32),Z2682,Z3813⟩,⟨Z808,Z1868,Z2947,Z3921⟩⟩,⟨⟨⟨Z275,(R Z4022 u23 23),Z275,Z275⟩,(R u82 Z1108 82),(R u98 Z2152 98),Z3372⟩,⟨⟨Z520,Z4133,Z520,Z520⟩,Z1355,Z2488,Z3661⟩,⟨Z670,(R u127 (R u95 Z1599 95) 127),Z2733,Z3841⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),Z2991,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3963 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R (R Z2010 u111 111) u119 119),Z3112⟩,⟨⟨Z335,Z4046,Z335,Z335⟩,(R Z1205 u23 23),Z2283,Z3496⟩,⟨⟨(R Z590 u28 28),Z4153,(R Z590 u28 28),(R Z590 u28 28)⟩,(R Z1442 u96 96),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R Z750 u31 31),Z1746,Z2781,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u104 Z2057 104),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,Z1245,Z2332,Z3575⟩,⟨Z624,(R u95 Z1487 95),Z2654,Z3787⟩,⟨Z786,(R u34 Z1801 34),(R u104 Z2897 104),Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4008,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1070,(R u107 Z2102 107),Z3319⟩,⟨⟨Z469,Z4111,Z469,Z469⟩,(R u18 Z1297 18),(R u63 Z2392 63),Z3619⟩,⟨Z651,Z1536,Z2696,Z3826⟩,⟨Z816,Z1877,(R (R Z2964 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4027 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3422⟩,⟨⟨(R Z536 u43 43),Z4137,(R Z536 u43 43),(R Z536 u43 43)⟩,(R (R Z1367 u31 31) u59 59),Z2525,Z3682⟩,⟨Z703,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z2748 u119 119) u125 125),Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z2997,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u104 Z2042 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z344,Z4051,Z344,Z344⟩,Z1215,(R Z2299 u61 61),Z3517⟩,⟨⟨Z597,Z4157,Z597,Z597⟩,Z1453,Z2623,Z3756⟩,⟨(R u95 Z758 95),(R Z1768 u43 43),Z2788,Z3886⟩⟩,⟨⟨⟨Z172,Z3986,Z172,Z172⟩,Z1021,(R u104 Z2063 104),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,Z2339,Z3589⟩,⟨Z631,(R u32 Z1501 32),Z2665,Z3800⟩,⟨(R u32 Z793 32),(R u98 Z1828 98),Z2921,Z3913⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1082 18),(R Z2115 u97 97),Z3325⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,(R u82 Z1319 82),Z2435,Z3635⟩,⟨Z657,(R Z1548 u96 96),Z2706,Z3830⟩,⟨(R Z828 u96 96),Z1887,Z2969,Z3932⟩⟩,⟨⟨⟨Z305,(R Z4031 u23 23),Z305,Z305⟩,(R u95 Z1160 95),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3447⟩,⟨⟨Z544,Z4141,Z544,Z544⟩,(R u95 Z1372 95),Z2541,Z3688⟩,⟨(R Z719 u110 110),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3861⟩,⟨(R u82 Z906 82),(R u104 (R u98 Z1943 98) 104),Z3004,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3974,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,(R u104 Z2046 104),(R Z3198 u61 61)⟩,⟨⟨Z348,Z4057,Z348,Z348⟩,(R Z1229 u96 96),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3525⟩,⟨⟨(R Z615 u108 108),Z4161,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3761⟩,⟨Z777,(R u107 Z1780 107),Z2799,Z3898⟩⟩,⟨⟨⟨Z185,Z3998,Z185,Z185⟩,(R Z1044 u23 23),Z2083,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z440 65),Z4101,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,Z2344,Z3596⟩,⟨Z637,Z1510,Z2678,Z3806⟩,⟨(R u32 Z797 32),Z1855,(R (R Z2934 u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4016,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3335⟩,⟨⟨Z513,Z4129,Z513,Z513⟩,(R u82 Z1329 82),(R Z2459 u40 40),Z3642⟩,⟨Z664,(R u127 (R u95 Z1594 95) 127),(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,Z2978,Z3936⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4036,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1178 u119 119),Z2240,Z3464⟩,⟨⟨(R u107 Z551 107),Z4145,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1381,(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨(R Z723 u110 110),(R u34 Z1720 34),Z2757,Z3868⟩,⟨(R u82 Z912 82),(R (R Z1979 u40 40) u55 55),Z3016,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z937,(R u104 Z1985 104),(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,(R u32 Z1199 32),(R Z2247 u43 43),Z3491⟩,⟨⟨Z559,Z4150,Z559,Z559⟩,Z1436,Z2594,Z3735⟩,⟨(R Z747 u31 31),(R u98 Z1739 98),Z2776,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3979,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),(R u104 Z2054 104),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u104 Z383 104),Z4062,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1239,(R (R Z2328 u111 111) u125 125),Z3564⟩,⟨⟨Z620,Z4166,Z620,Z620⟩,Z1478,Z2647,Z3773⟩,⟨(R u32 Z783 32),(R u107 Z1792 107),(R (R Z2880 u40 40) u55 55),Z3904⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4005,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1064,(R u107 Z2094 107),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1282,Z2354,Z3616⟩,⟨Z646,Z1525,Z2690,Z3816⟩,⟨Z810,Z1872,(R (R Z2959 u123 123) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z281,(R Z4024 u23 23),Z281,Z281⟩,(R u82 Z1109 82),(R u98 Z2163 98),Z3384⟩,⟨⟨Z524,Z4134,Z524,Z524⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2499,Z3663⟩,⟨Z671,(R (R u95 Z1600 95) u96 96),Z2736,Z3847⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),Z2992,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u104 Z2039 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z336,Z4047,Z336,Z336⟩,Z1211,Z2285,Z3498⟩,⟨⟨Z592,Z4154,Z592,Z592⟩,(R Z1443 u96 96),(R (R Z2616 u55 55) u59 59),Z3742⟩,⟨Z751,Z1752,Z2782,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R u104 Z2058 104),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4083,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2333,Z3577⟩,⟨Z626,Z1490,Z2655,Z3789⟩,⟨(R u32 Z787 32),(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4009,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1074,(R u107 Z2103 107),Z3321⟩,⟨⟨Z471,Z4112,Z471,Z471⟩,(R u18 Z1306 18),(R u63 Z2396 63),Z3620⟩,⟨Z652,Z1545,Z2697,Z3827⟩,⟨Z818,Z1880,Z2965,Z3928⟩⟩,⟨⟨⟨Z300,(R Z4028 u23 23),Z300,Z300⟩,(R u82 Z1120 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3424⟩,⟨⟨Z539,Z4138,Z539,Z539⟩,(R u95 Z1368 95),(R Z2537 u97 97),Z3683⟩,⟨Z705,(R u32 (R Z1630 u31 31) 32),(R Z2749 u119 119),Z3858⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z2998,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3971,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z964,(R u104 Z2043 104),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z345,Z4053,Z345,Z345⟩,Z1218,(R Z2300 u61 61),Z3519⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,Z1455,Z2624,Z3758⟩,⟨(R u95 Z762 95),(R Z1770 u43 43),Z2789,Z3895⟩⟩,⟨⟨⟨Z173,Z3993,Z173,Z173⟩,Z1023,Z2064,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,Z2341,Z3591⟩,⟨Z632,(R u32 Z1502 32),Z2670,Z3801⟩,⟨(R u32 Z794 32),(R u104 (R u98 Z1837 98) 104),Z2922,Z3914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4013,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),Z2117,Z3327⟩,⟨⟨(R Z509 u66 66),Z4126,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1323 82),Z2448,Z3637⟩,⟨Z659,(R Z1549 u96 96),Z2707,Z3831⟩,⟨Z830,Z1888,Z2971,Z3933⟩⟩,⟨⟨⟨Z309,(R Z4032 u23 23),Z309,Z309⟩,(R u95 Z1163 95),Z2235,Z3460⟩,⟨⟨(R u107 Z545 107),Z4142,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u95 Z1373 95),(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨(R Z720 u110 110),(R u34 (R u1 Z1668 1) 34),Z2753,Z3862⟩,⟨(R u82 Z907 82),(R u104 (R u98 Z1944 98) 104),Z3007,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3975,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),(R u104 Z2047 104),(R Z3199 u61 61)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R Z1230 u96 96),(R (R Z2324 u110 110) u111 111),Z3546⟩,⟨⟨(R Z616 u108 108),Z4162,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3762⟩,⟨Z778,(R u107 Z1781 107),Z2802,Z3899⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3999,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1046 u23 23),(R Z2086 u43 43),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1271,Z2345,Z3602⟩,⟨Z638,(R u32 Z1512 32),Z2679,Z3808⟩,⟨Z804,Z1860,(R (R Z2935 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4017 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1095 18),(R u34 Z2128 34),Z3337⟩,⟨⟨Z515,Z4130,Z515,Z515⟩,(R u82 Z1332 82),(R Z2460 u40 40),Z3644⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z2981,Z3937⟩⟩,⟨⟨⟨Z328,Z4038,Z328,Z328⟩,Z1182,Z2241,Z3465⟩,⟨⟨(R u107 Z554 107),Z4146,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u95 Z1384 95),(R u98 (R u82 Z2577 82) 98),Z3725⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),Z2761,Z3873⟩,⟨(R u82 Z914 82),(R Z1980 u40 40),Z3017,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3961,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z938 u23 23),(R u104 Z1988 104),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,(R u32 Z1200 32),Z2276,Z3493⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,Z1440,Z2597,Z3737⟩,⟨(R Z748 u31 31),(R u98 Z1742 98),Z2778,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3980,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u104 Z2055 104),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨(R u104 Z394 104),Z4063,(R u104 Z394 104),(R u104 Z394 104)⟩,Z1241,Z2330,Z3572⟩,⟨⟨Z621,Z4167,Z621,Z621⟩,Z1481,Z2652,Z3774⟩,⟨Z784,(R Z1795 u97 97),(R (R Z2883 u40 40) u55 55),Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4006,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1065,Z2096,Z3317⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u63 Z2385 63),Z3617⟩,⟨Z648,Z1533,Z2691,Z3817⟩,⟨Z812,Z1874,(R (R Z2960 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨Z287,(R Z4025 u23 23),Z287,Z287⟩,(R u82 Z1113 82),(R (R Z2166 u108 108) u110 110),Z3385⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2511,Z3665⟩,⟨Z700,(R u32 Z1620 32),Z2745,Z3848⟩,⟨(R u18 Z890 18),Z1905,Z2994,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3965,(R u65 Z28 65),(R u65 Z28 65)⟩,Z953,(R u104 Z2040 104),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z341,Z4048,Z341,Z341⟩,Z1212,Z2294,Z3500⟩,⟨⟨Z593,Z4155,Z593,Z593⟩,(R Z1445 u96 96),(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨(R u95 Z753 95),Z1753,Z2783,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),(R u104 Z2059 104),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z420 1),Z4085,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,Z2336,Z3578⟩,⟨Z628,(R Z1498 u125 125),Z2656,Z3794⟩,⟨(R u32 Z789 32),(R u34 Z1813 34),Z2912,Z3911⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4010,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),(R u107 Z2106 107),Z3323⟩,⟨⟨Z486,Z4113,Z486,Z486⟩,(R Z1311 u28 28),(R u63 Z2398 63),Z3632⟩,⟨Z653,Z1546,Z2699,Z3828⟩,⟨Z821,Z1881,Z2966,Z3930⟩⟩,⟨⟨⟨Z302,(R Z4029 u23 23),Z302,Z302⟩,(R u82 Z1121 82),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3432⟩,⟨⟨(R u107 Z542 107),Z4139,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1369,(R Z2538 u97 97),Z3684⟩,⟨Z709,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z2750 u119 119) u125 125),Z3859⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1932 98) 104),Z3001,Z3947⟩⟩⟩,⟨⟨⟨⟨Z88,Z3972,Z88,Z88⟩,Z967,(R u104 Z2044 104),Z3177⟩,⟨⟨Z346,Z4055,Z346,Z346⟩,Z1224,(R Z2302 u61 61),Z3521⟩,⟨⟨(R Z613 u108 108),Z4159,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1464,Z2630,Z3759⟩,⟨(R u95 Z767 95),(R u107 Z1777 107),Z2793,Z3896⟩⟩,⟨⟨⟨Z175,Z3994,Z175,Z175⟩,Z1032,Z2070,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,Z2342,Z3593⟩,⟨Z633,(R u32 Z1503 32),Z2671,Z3803⟩,⟨Z795,Z1852,Z2932,Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4014,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1087 18),(R u34 Z2119 34),Z3328⟩,⟨⟨(R Z510 u66 66),Z4127,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1325 82),(R Z2456 u40 40),Z3639⟩,⟨Z660,(R Z1550 u96 96),Z2719,Z3832⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,Z2972,Z3934⟩⟩,⟨⟨⟨Z315,(R Z4033 u23 23),Z315,Z315⟩,(R u95 Z1166 95),Z2236,Z3462⟩,⟨⟨(R u107 Z547 107),Z4143,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1375,(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨(R Z721 u110 110),(R u34 (R u1 Z1669 1) 34),Z2755,Z3864⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),Z3013,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),(R u104 Z2051 104),(R Z3200 u61 61)⟩,⟨⟨(R Z377 u40 40),Z4059,(R Z377 u40 40),(R Z377 u40 40)⟩,(R Z1234 u96 96),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3553⟩,⟨⟨(R Z617 u108 108),Z4163,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1473 u31 31) u61 61),(R Z2644 u123 123),Z3763⟩,⟨(R u32 Z780 32),(R u107 Z1789 107),Z2804,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,Z1053,(R Z2088 u43 43),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z443 65),Z4105,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1274,Z2348,Z3613⟩,⟨Z639,(R u32 Z1513 32),Z2680,Z3809⟩,⟨Z805,Z1866,(R (R Z2938 u59 59) u61 61),Z3919⟩⟩,⟨⟨⟨Z244,(R Z4018 u23 23),Z244,Z244⟩,(R u82 Z1103 82),(R u34 Z2131 34),Z3339⟩,⟨⟨Z517,Z4131,Z517,Z517⟩,(R u82 Z1334 82),(R Z2461 u40 40),Z3649⟩,⟨Z667,(R u127 (R u95 Z1597 95) 127),(R (R Z2726 u55 55) u61 61),Z3839⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1899 u97 97),Z2989,Z3938⟩⟩,⟨⟨⟨Z329,Z4040,Z329,Z329⟩,(R u32 Z1196 32),Z2242,Z3467⟩,⟨⟨(R u107 Z556 107),Z4147,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1424,(R u98 (R u82 Z2583 82) 98),Z3726⟩,⟨Z725,(R u98 Z1735 98),Z2763,Z3874⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1982 u40 40) u55 55),Z3071,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
