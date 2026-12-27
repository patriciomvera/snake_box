import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 95667175669776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528744465) (lf 139101174472877) (lf 6912794663)) (node (node (lf 918828892453732493) (lf 1335350) (lf 918828892453732493) (lf 918828892453732493)) (lf 12416524455) (lf 58829979639883) (lf 1085498367919587536)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 114912858316945) (lf 1711436585126035516)) (node (lf 120407194820755) (lf 30239992635415) (lf 120410684874907) (lf 3408193))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (lf 106113677893777) (lf 106115557171361) (lf 59930564976683)) (node (node (lf 113809185431691) (lf 16644333688) (lf 113809185431691) (lf 113809185431691)) (lf 58827831861259) (lf 1679437) (lf 1126033512673722546)) (node (node (lf 17044108140551) (lf 123159127523406) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783081) (lf 8855446076609906966672) (lf 3219847)) (node (lf 121506840682651) (lf 106115288604825) (lf 139103322218715) (lf 3162451))) (node (node (node (lf 92919001391241) (lf 10469425180) (lf 92919001391241) (lf 92919001391241)) (lf 1859747) (lf 11953940565911115726914) (lf 1941613)) (node (node (lf 7600842263877932630150) (lf 827446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1417261) (lf 1695823) (lf 991335)) (node (node (lf 88520954929301) (lf 136354072559706) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497320592) (lf 1744981) (lf 3391773)) (node (lf 1302559) (lf 103916399648923) (lf 9298167940976811344028) (lf 3162467))) (node (node (node (lf 11476885643) (lf 10603642910) (lf 11476885643) (lf 11476885643)) (lf 56628003282983) (lf 927851487757353094) (lf 8855504637150434525356)) (node (node (lf 7674566190327676371080) (lf 131953878499386) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488486540) (lf 1071971074416623758) (lf 136905574121656)) (node (node (lf 50029725442067) (lf 16644874360) (lf 50029725442067) (lf 50029725442067)) (lf 7852171315) (lf 1622166) (lf 3309867)) (node (lf 18144022470673) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (lf 88521357631633) (lf 9298023808194401697964) (lf 62129454243913)) (node (node (lf 43431850270727) (lf 1597603) (lf 43431850270727) (lf 43431850270727)) (lf 15637815465) (lf 129206509478091) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 14631329882) (lf 14161240211) (lf 14161240211)) (lf 26941189333009) (lf 132506252353743) (lf 139104664395965)) (node (lf 120409073868947) (lf 11437233557518980268054) (lf 1126020867820175514) (lf 3547567))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (lf 123705863905425) (lf 106115490054320) (lf 1630361895557480490)) (node (node (lf 96217938927759) (lf 113261375242286) (lf 96217938927759) (lf 96217938927759)) (lf 102816082665643) (lf 7315628109) (lf 136905641320661)) (node (node (lf 10268893331) (lf 128656685744206) (lf 10268893331) (lf 10268893331)) (lf 132504104607919) (lf 63228026183699) (lf 3350935)) (node (lf 121508719730843) (lf 864792845361676440) (lf 139103053766861) (lf 3359067))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384611) (lf 1679561) (lf 68727060930637)) (node (node (lf 44533509398541) (lf 16107044918) (lf 44533509398541) (lf 44533509398541)) (lf 4094042157) (lf 1504245711217672206) (lf 843831)) (node (node (lf 101715631349911) (lf 128657893703776) (lf 101715631349911) (lf 101715631349911)) (lf 32439284441139) (lf 7852433429) (lf 3408159)) (node (lf 1288047087694561294) (lf 138001260044443) (lf 1843297) (lf 3359083))) (node (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (lf 88859811120682653817520134) (lf 7047159881) (lf 16175194319)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360113478899417102) (lf 53331750412361) (lf 16980598971)) (node (node (lf 50031738740763) (lf 16241279078) (lf 50031738740763) (lf 50031738740763)) (lf 12416622771) (lf 66526963769369) (lf 3506479)) (node (lf 35736342749209) (lf 68723570810909) (lf 860261) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 15369109520) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 9298023808193998979228) (lf 136905372803241)) (node (node (lf 25840603750411) (lf 1876131) (lf 25840603750411) (lf 25840603750411)) (lf 8560118009301034123400) (lf 120410416439435) (lf 134706483716307)) (node (node (lf 86321931657363) (lf 1597542) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 123709085556881) (lf 1139548161054572732)) (node (lf 8043618172539944263818) (lf 66524279136281) (lf 68725987057755) (lf 3342661))) (node (node (node (lf 13356032135) (lf 15369175064) (lf 13356032135) (lf 13356032135)) (lf 8264866511433774596240) (lf 581699) (lf 131407411962059)) (node (node (lf 113810124955787) (lf 138550143057966) (lf 113810124955787) (lf 113810124955787)) (lf 102816082649227) (lf 13758980237) (lf 139104933028053)) (node (node (lf 10671546515) (lf 138552290541646) (lf 10671546515) (lf 10671546515)) (lf 132503030833297) (lf 14295916691) (lf 3383707)) (node (lf 121506572181645) (lf 1116998273120665752) (lf 123709890928797) (lf 3539291))) (node (node (node (lf 2885902347) (lf 10469818396) (lf 2885902347) (lf 2885902347)) (lf 1482921) (lf 1876173) (lf 132507057873101)) (node (node (lf 114908697059465) (lf 105565599039546) (lf 114908697059465) (lf 114908697059465)) (lf 11611234445) (lf 131405666967695) (lf 8120901689)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 92487031319405306755432466) (lf 16443482325) (lf 3178789)) (node (lf 87421577519247) (lf 1126003273486385306) (lf 1585320401054597152) (lf 3309933))) (node (node (node (lf 112709673787531) (lf 10604027934) (lf 112709673787531) (lf 112709673787531)) (lf 95668720124038) (lf 13490512009) (lf 16040714415)) (node (node (lf 3422740499) (lf 123158187999296) (lf 3422740499) (lf 3422740499)) (lf 131403519221931) (lf 62128917192781) (lf 16846250203)) (node (node (lf 102815008792731) (lf 133056611369066) (lf 102815008792731) (lf 102815008792731)) (lf 12416622741) (lf 1558296054712647754) (lf 3359031)) (node (lf 53330676293663) (lf 139101174472891) (lf 1908965) (lf 3473789)))) (node (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 123708011454623) (lf 1441187618913452064) (lf 1117020815994978472)) (node (node (lf 43433863667727) (lf 15704809578) (lf 43433863667727) (lf 43433863667727)) (lf 58827831877675) (lf 8043708269824413548682) (lf 1126034063570518226)) (node (node (lf 954862087250813074) (lf 16241942642) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446929) (lf 132505178546321) (lf 2048238)) (node (lf 85835946946058649289785356) (lf 94300641405253634983526424) (lf 68725987057741) (lf 3408207))) (node (node (node (lf 84122371432583) (lf 136349643374616) (lf 84122371432583) (lf 84122371432583)) (lf 811043) (lf 1630403) (lf 8781713157805590528170)) (node (node (lf 113811198697607) (lf 1597494) (lf 113811198697607) (lf 113811198697607)) (lf 6862972516324592599178) (lf 15906611405) (lf 9150688575524852891828)) (node (node (lf 31337759301653) (lf 14630568026) (lf 31337759301653) (lf 31337759301653)) (lf 132504104607889) (lf 14698569875) (lf 3522833)) (node (lf 8117414157133615939732) (lf 1414163272303001626) (lf 139103053717661) (lf 3473761))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (lf 1876149) (lf 12027736542807803314182) (lf 139104396091597)) (node (node (lf 97316510998665) (lf 123157785346106) (lf 97316510998665) (lf 97316510998665)) (lf 15906250925) (lf 131405532684431) (lf 136905574121656)) (node (node (lf 828750302635262088) (lf 15705350250) (lf 828750302635262088) (lf 828750302635262088)) (lf 837768498751226002) (lf 1720518) (lf 3309861)) (node (lf 87971601760398) (lf 35738222026781) (lf 15101296800) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 131951999451166) (lf 112710479126669) (lf 112710479126669)) (lf 3825606697) (lf 1044949476249747592) (lf 1657386792527921200)) (node (node (lf 5570453523) (lf 128655746220096) (lf 5570453523) (lf 5570453523)) (lf 8781442908838841073806) (lf 62128917192721) (lf 2072701)) (node (node (lf 102814874558603) (lf 136355548954736) (lf 102814874558603) (lf 102814874558603)) (lf 9002857885867424759956) (lf 1558295504352788506) (lf 3506491)) (node (lf 35736342732817) (lf 139100906021021) (lf 7047274567) (lf 83572547584016))))) (node (node (node (node (node (lf 1138823) (lf 9664118800) (lf 1138823) (lf 1138823)) (lf 53330676293657) (lf 139101174472861) (lf 13208337187768711561254)) (node (node (lf 1171471) (lf 12483584058) (lf 1171471) (lf 1171471)) (lf 15637749927) (lf 50033081278475) (lf 1085498367919587504)) (node (node (lf 12013723795) (lf 13825065027) (lf 12013723795) (lf 12013723795)) (lf 35737416622125) (lf 123709085573321) (lf 14020088509751603462204)) (node (lf 102815008776331) (lf 3691405351) (lf 1126020867820241098) (lf 3473729))) (node (node (node (lf 10134560903) (lf 10200989720) (lf 10134560903) (lf 10134560903)) (lf 123705863938193) (lf 106115557105825) (lf 1630362445917470794)) (node (node (lf 87420906365063) (lf 16912769148) (lf 87420906365063) (lf 87420906365063)) (lf 90067113590792198824411146) (lf 5436448843) (lf 2007157)) (node (node (lf 30238650343447) (lf 13825253454) (lf 30238650343447) (lf 30238650343447)) (lf 97318524493969) (lf 8855446076609906933904) (lf 3227907)) (node (lf 86322065875085) (lf 136902151184553) (lf 123709890977949) (lf 3277139))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 434217) (lf 1646787) (lf 68727060930667)) (node (node (lf 7600842271574581174410) (lf 1876022) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288703019) (lf 1504246261309063238) (lf 991287)) (node (node (lf 84122774184073) (lf 138553095848026) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497287824) (lf 5973385299) (lf 3490077)) (node (lf 17044242358287) (lf 103916399583387) (lf 9298167940976811278492) (lf 3539303))) (node (node (node (lf 13624369291) (lf 102265185058846) (lf 13624369291) (lf 13624369291)) (lf 30239724199943) (lf 7047028807) (lf 9298226494919463764140)) (node (node (lf 7674638247921714299016) (lf 133053390143546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 1071970524325265550) (lf 16980599027)) (node (node (lf 50031738724379) (lf 16913309820) (lf 50031738724379) (lf 50031738724379)) (lf 4094107701) (lf 14094483606) (lf 3359023)) (node (lf 35736342749213) (lf 68723839311925) (lf 1053967672365564066) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 113259361976336) (lf 1204363) (lf 1204363)) (lf 106113677910173) (lf 9298023808194401697948) (lf 62129454243881)) (node (node (lf 25840603766799) (lf 13825761358) (lf 25840603766799) (lf 25840603766799)) (lf 12416524425) (lf 113813212455051) (lf 1990771)) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (lf 35737416622097) (lf 123709085573265) (lf 139104127525053)) (node (lf 120409073868939) (lf 1515577) (lf 1126020317460381850) (lf 3178821))) (node (node (node (lf 13355835527) (lf 113259898847256) (lf 13355835527) (lf 13355835527)) (lf 123708011454617) (lf 106115490054304) (lf 131407546245347)) (node (node (lf 113810124972175) (lf 123156980039726) (lf 113810124972175) (lf 113810124972175)) (lf 96218878664843) (lf 14027432139) (lf 136905641320629)) (node (node (lf 87421443301511) (lf 131955220676686) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849681) (lf 12470512450370236071954) (lf 3482023)) (node (lf 103914654638221) (lf 1116998273120764072) (lf 121510733389981) (lf 3391835))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 1417379) (lf 1745097) (lf 68727060930605)) (node (node (lf 82209907429036952849072136) (lf 16241279030) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315365933) (lf 114912858300559) (lf 2039929)) (node (node (lf 101715094462601) (lf 131956428636256) (lf 101715094462601) (lf 101715094462601)) (lf 32439284424723) (lf 14832804051) (lf 3473695)) (node (lf 1288046537603203086) (lf 846779546229620890) (lf 1585320401323098192) (lf 3391851))) (node (node (node (lf 9887797121270329483274) (lf 113260301500446) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96218610196615) (lf 5973286921) (lf 16175194287)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 1360113478899384334) (lf 62128917192783) (lf 16846315755)) (node (node (lf 85231410240267290920763402) (lf 16643981414) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685058227) (lf 12691900403601361141784) (lf 3522863)) (node (lf 53328528793625) (lf 106115557187765) (lf 893029) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 9664512016) (lf 1597587) (lf 1597587)) (lf 123705863954585) (lf 1581121) (lf 136904835670185)) (node (node (lf 43432789794827) (lf 835619) (lf 43432789794827) (lf 43432789794827)) (lf 1400875) (lf 129206509461643) (lf 134706483716275)) (node (node (lf 99516339658901) (lf 15704342595) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 132505178579089) (lf 1139548160517701820)) (node (lf 8043618171440365453450) (lf 35737953542169) (lf 53332555816989) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 10201382936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 319523) (lf 614467) (lf 131407411962027)) (node (node (lf 113811198697611) (lf 12482723894) (lf 113811198697611) (lf 113811198697611)) (lf 129205167055019) (lf 14832771277) (lf 139104933028021)) (node (node (lf 10671546503) (lf 123159932829786) (lf 10671546503) (lf 10671546503)) (lf 106114751733905) (lf 133605361361107) (lf 3326221)) (node (lf 121508719730837) (lf 1531963) (lf 139103322218701) (lf 3318163))) (node (node (node (lf 9597722763) (lf 128653330300956) (lf 9597722763) (lf 9597722763)) (lf 1876137) (lf 1876181) (lf 132507057873069)) (node (node (lf 97317584773263) (lf 13087752250) (lf 97317584773263) (lf 97317584773263)) (lf 15906218155) (lf 131405532717255) (lf 66528306077785)) (node (node (lf 828750302635278484) (lf 835685) (lf 828750302635278484) (lf 828750302635278484)) (lf 133603213615283) (lf 14832803989) (lf 3195173)) (node (lf 720663361889681550) (lf 1126002723126591642) (lf 12986944727638820388896) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 15369224222) (lf 95118293049483) (lf 95118293049483)) (lf 1384489) (lf 15638077641) (lf 1080995317913600174)) (node (node (lf 5570224147) (lf 12885729344) (lf 5570224147) (lf 5570224147)) (lf 96218744414351) (lf 53331750395921) (lf 16846250171)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 16443187381) (lf 12765561280206010400794) (lf 3211577)) (node (lf 18143888220177) (lf 139100906021045) (lf 1941733) (lf 3506557)))) (node (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 1441187618913386528) (lf 9150666052578913616040)) (node (node (lf 81605370723237347941498886) (lf 16107044899) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32438747488267) (lf 8634004080183119200394) (lf 1126034063570518194)) (node (node (lf 954862087519248530) (lf 16644595832) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783085) (lf 132506252353681) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 106115288703129) (lf 68725987057693) (lf 3457359))) (node (node (node (lf 110510650499207) (lf 138548666662936) (lf 110510650499207) (lf 110510650499207)) (lf 1368227) (lf 1663171) (lf 9224444023324234301610)) (node (node (lf 113811198828687) (lf 13825065014) (lf 113811198828687) (lf 113811198828687)) (lf 8633913991695816810658) (lf 14832738445) (lf 9298262528114529304756)) (node (node (lf 48932092846103) (lf 128657491050586) (lf 48932092846103) (lf 48932092846103)) (lf 7084346957107568115856) (lf 16309182611) (lf 3211543)) (node (lf 8117414157133615939724) (lf 1414163272302936090) (lf 139103053652125) (lf 3490145))) (node (node (node (lf 10403045515) (lf 138548935098396) (lf 10403045515) (lf 10403045515)) (lf 1026919682631073954) (lf 13893181639) (lf 139104396091565)) (node (node (lf 114910844559501) (lf 15369453626) (lf 114910844559501) (lf 114910844559501)) (lf 12684992653) (lf 1071971074416656582) (lf 16712106168)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 1089970077883973778) (lf 14094483606) (lf 3326245)) (node (lf 87421510402190) (lf 68723839311931) (lf 15101198496) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 136350046027806) (lf 112711552966797) (lf 112711552966797)) (lf 7046832169) (lf 1663051) (lf 1657386792527724592)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 1071953480082866318) (lf 101553310987325458780586000) (lf 1711436585663037532)) (node (node (lf 120407060603019) (lf 138554572243056) (lf 120407060603019) (lf 120407060603019)) (lf 3825655859) (lf 121510733439179) (lf 3522875)) (node (lf 53328528777233) (lf 106115557138589) (lf 7047274535) (lf 85771570872336))))) (node (node (node (node (node (lf 1204359) (lf 102264245534736) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 139100905906333) (lf 1908841)) (node (node (lf 17043571204107) (lf 12885426211) (lf 17043571204107) (lf 17043571204107)) (lf 12416589993) (lf 58829979607051) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 13826023502) (lf 14161207443) (lf 14161207443)) (lf 26941189365777) (lf 132505178595529) (lf 139105067245789)) (node (lf 120407194820747) (lf 3691405335) (lf 990912328639266970) (lf 3506497))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (lf 123708011454621) (lf 106115288670369) (lf 1630362445917470762)) (node (node (lf 96216999387271) (lf 11677384750) (lf 96216999387271) (lf 96216999387271)) (lf 90068884478223274941366282) (lf 7315529805) (lf 112434528969722038816768052)) (node (node (lf 10256632912558071889926) (lf 15369617486) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 132503030849705) (lf 8855446076609772716176) (lf 3293443)) (node (lf 103914386186389) (lf 136902151184537) (lf 139103053766869) (lf 3342675))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 434221) (lf 1679555) (lf 68726792478797)) (node (node (lf 7600842271574581174406) (lf 835638) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094009387) (lf 1504246261309063182) (lf 942183)) (node (node (lf 101715094462613) (lf 15369764960) (lf 101715094462613) (lf 101715094462613)) (lf 8855301943827363070096) (lf 7852433491) (lf 3522845)) (node (lf 1288047087694594070) (lf 138001394393259) (lf 9298154428528259072156) (lf 3309929))) (node (node (node (lf 13624500363) (lf 105563719991326) (lf 13624500363) (lf 13624500363)) (lf 56628540203047) (lf 5973352521) (lf 9298240007367613317292)) (node (node (lf 7674638256168252850316) (lf 136351925076026) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189349391) (lf 1712209) (lf 16980599019)) (node (node (lf 50029859659795) (lf 15704342630) (lf 50029859659795) (lf 50029859659795)) (lf 7852204085) (lf 53332287332377) (lf 3408175)) (node (lf 53328528793629) (lf 68723839311917) (lf 1089996469384528034) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 119856431841296) (lf 1335435) (lf 1335435)) (lf 123705863954589) (lf 9298023808194401632412) (lf 108807751456828358694338600)) (node (node (lf 43432789811215) (lf 14631067738) (lf 43432789811215) (lf 43432789811215)) (lf 15637881001) (lf 120410282221707) (lf 64329148424243)) (node (node (lf 15944596496403) (lf 1876163) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446959) (lf 132505178595473) (lf 1139548161054703836)) (node (lf 8043492070650799079562) (lf 35737953558553) (lf 1810525) (lf 3195205))) (node (node (node (lf 11208417415) (lf 119856968712216) (lf 11208417415) (lf 11208417415)) (lf 123708011454609) (lf 106115489988768) (lf 130307900334251)) (node (node (lf 113811198713999) (lf 11677777966) (lf 113811198713999) (lf 113811198713999)) (lf 102815948431499) (lf 14832738507) (lf 139104664576213)) (node (node (lf 10671562903) (lf 133054732320846) (lf 10671562903) (lf 10671562903)) (lf 106114751766673) (lf 14698586323) (lf 3514795)) (node (lf 121508719763613) (lf 1116998273120764056) (lf 139103053766813) (lf 3473755))) (node (node (node (lf 1006739467) (lf 123155772080156) (lf 1006739467) (lf 1006739467)) (lf 1482915) (lf 1876169) (lf 110016382146554406048989228)) (node (node (lf 79724190736521) (lf 16643981366) (lf 79724190736521) (lf 79724190736521)) (lf 11879686315) (lf 131405666967751) (lf 8121131097)) (node (node (lf 101715094446217) (lf 133055940280416) (lf 101715094446217) (lf 101715094446217)) (lf 63225878470707) (lf 16443416787) (lf 3490079)) (node (lf 88521357615255) (lf 1126003273486450858) (lf 1585320401323098144) (lf 3457387))) (node (node (node (lf 86321394720907) (lf 119857371365406) (lf 86321394720907) (lf 86321394720907)) (lf 95668787273890) (lf 14027399367) (lf 16040943823)) (node (node (lf 1543675923) (lf 113262583201856) (lf 1543675923) (lf 1543675923)) (lf 1360112928808026126) (lf 53331750412305) (lf 16846315739)) (node (node (lf 87421711769747) (lf 16912449638) (lf 87421711769747) (lf 87421711769747)) (lf 16443154611) (lf 1794139) (lf 3162419)) (node (lf 35736342749201) (lf 106115557187757) (lf 958565) (lf 3391869)))) (node (node (node (node (lf 873787397950750854) (lf 128652524994576) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677910161) (lf 11806208974138999439392) (lf 1117024664621449416)) (node (node (lf 25840603750407) (lf 1335398) (lf 25840603750407) (lf 25840603750407)) (lf 32438747504683) (lf 129207314768011) (lf 134706483585203)) (node (node (lf 117108525703317) (lf 15705071722) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 132506252353737) (lf 1139544861982818492)) (node (lf 8043618172539877081226) (lf 35737953443865) (lf 68725718605853) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 128653061865496) (lf 13745036271623) (lf 13745036271623)) (lf 352291) (lf 680003) (lf 9224444023324234498250)) (node (node (lf 96217938911367) (lf 12885426230) (lf 96217938911367) (lf 96217938911367)) (lf 129204361715851) (lf 15906513101) (lf 136905641074869)) (node (node (lf 711652314142883974) (lf 14630559834) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607913) (lf 133604958691475) (lf 3244303)) (node (lf 6936696433977169445004) (lf 33539064422427) (lf 123709890863261) (lf 3375457))) (node (node (node (lf 10403029131) (lf 131951865233436) (lf 10403029131) (lf 10403029131)) (lf 1482925) (lf 1026937276964864194) (lf 139104127639725)) (node (node (lf 114909770817679) (lf 113262180548666) (lf 114909770817679) (lf 114909770817679)) (lf 12685025453) (lf 113813078204559) (lf 136905641238713)) (node (node (lf 828746454143238280) (lf 1876070) (lf 828746454143238280) (lf 828746454143238280)) (lf 133602810945683) (lf 1098999269653364884) (lf 3227941)) (node (lf 87971601793174) (lf 1548349) (lf 123709890896033) (lf 3375473))) (node (node (node (lf 112710479093899) (lf 10604036126) (lf 112710479093899) (lf 112710479093899)) (lf 3825541159) (lf 14027399305) (lf 1974385)) (node (node (lf 3422773267) (lf 15369502784) (lf 3422773267) (lf 3422773267)) (lf 792729753094504590) (lf 62128917192777) (lf 16846119099)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 12685058197) (lf 1558296054712647706) (lf 3359035)) (node (lf 35736342732825) (lf 103916399599773) (lf 2007269) (lf 3539325)))) (node (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 1441187618644951072) (lf 1925227)) (node (node (lf 87420906365067) (lf 16107462768) (lf 87420906365067) (lf 87420906365067)) (lf 58827831894059) (lf 8634058123378647646346) (lf 1126034063570387122)) (node (node (lf 1237015) (lf 16913031292) (lf 1237015) (lf 1237015)) (lf 97318524526737) (lf 8265082710607389065360) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 136902151184565) (lf 123709890978005) (lf 3490127))) (node (node (node (lf 92919001325703) (lf 86871887822876) (lf 92919001325703) (lf 92919001325703)) (lf 1400995) (lf 1728707) (lf 9224435015574619766954)) (node (node (lf 6420178585566483398790) (lf 14630469686) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8633859947400709554314) (lf 15906480269) (lf 9298276040562678857908)) (node (node (lf 84628054252200188107210772) (lf 131956025983066) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8855301943827497320616) (lf 133605361344659) (lf 3522841)) (node (lf 8117414155484147122316) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3514795))) (node (node (node (lf 11476787339) (lf 10603487262) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 13490512007) (lf 132507057627309)) (node (node (lf 114910844559497) (lf 12483084346) (lf 114910844559497) (lf 114910844559497)) (lf 15906349229) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 32437673631771) (lf 16108003440) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 1720470) (lf 3162407)) (node (lf 1318945) (lf 68723570860085) (lf 123709823778976) (lf 3506545))) (node (node (node (lf 774704907479523466) (lf 138549069316126) (lf 774704907479523466) (lf 774704907479523466)) (lf 3825541129) (lf 50033081294923) (lf 1657386792259289136)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 1071953480082833550) (lf 123709085573325) (lf 1711436585663037500)) (node (node (lf 120409073885339) (lf 136355683172466) (lf 120409073885339) (lf 120409073885339)) (lf 3825655847) (lf 121510733439131) (lf 3350935)) (node (lf 53330676293661) (lf 139101174472885) (lf 6913024071) (lf 86871082516496))))) (node (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 7084401006900703232156) (lf 66528037642343)) (node (node (lf 17043571204103) (lf 12886237248) (lf 17043571204103) (lf 17043571204103)) (lf 11879653513) (lf 99739700883462732043010058) (lf 1085498367650955440)) (node (node (lf 12013756563) (lf 14630469699) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 114912858284177) (lf 139104664527037)) (node (lf 120409073901723) (lf 3691307031) (lf 1126020867820241050) (lf 3522881))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (lf 106113677861009) (lf 869298094524989600) (lf 1630362445917274154)) (node (node (lf 113809185431687) (lf 105564793733166) (lf 113809185431687) (lf 113809185431687)) (lf 90068884532266470469812234) (lf 5436448781) (lf 139104933028083)) (node (node (lf 87421443301523) (lf 13825261646) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783057) (lf 1728595) (lf 3326211)) (node (lf 121506572230805) (lf 136901614182553) (lf 121510733455517) (lf 3211609))) (node (node (node (lf 900812294115631238) (lf 13087506460) (lf 900812294115631238) (lf 900812294115631238)) (lf 10773348927599370633250) (lf 1745091) (lf 68726792478765)) (node (node (lf 26939175854093) (lf 15704342582) (lf 26939175854093) (lf 26939175854093)) (lf 7315234859) (lf 1504246261309030414) (lf 942135)) (node (node (lf 88520954929289) (lf 15033221216) (lf 88520954929289) (lf 88520954929289)) (lf 1466419) (lf 7852466261) (lf 3359007)) (node (lf 1288047087694594062) (lf 102816351084699) (lf 9298167940976408625308) (lf 3342697))) (node (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 56628003266567) (lf 7047094345) (lf 16175194347)) (node (node (lf 7674638256168252850312) (lf 138550948364346) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1360113478899417126) (lf 53331750412365) (lf 16980599003)) (node (node (lf 50029859659787) (lf 16107044966) (lf 50029859659787) (lf 50029859659787)) (lf 7852236853) (lf 53332287234073) (lf 3457327)) (node (lf 18144022437905) (lf 68723839311901) (lf 827491) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 123154966773776) (lf 1597579) (lf 1597579)) (lf 88521357598865) (lf 9298010295745849426076) (lf 136905372803273)) (node (node (lf 43433863553039) (lf 15033720928) (lf 43433863553039) (lf 43433863553039)) (lf 15637749897) (lf 129207314800843) (lf 138005152948435)) (node (node (lf 46731190542357) (lf 835651) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688721) (lf 132506252353741) (lf 1139548161054703804)) (node (lf 8043618172539944263826) (lf 66524816023607) (lf 53332555817037) (lf 3293509))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 7084274890716363292816) (lf 106115221553312) (lf 138004616011947)) (node (node (lf 96217938911371) (lf 131953073193006) (lf 96217938911371) (lf 96217938911371)) (lf 129205167038635) (lf 15906480331) (lf 139104664576181)) (node (node (lf 10268893319) (lf 136353267253326) (lf 10268893319) (lf 10268893319)) (lf 132504104607917) (lf 16309199059) (lf 3547567)) (node (lf 103914386137229) (lf 1116994424494424216) (lf 139103322218709) (lf 3490139))) (node (node (node (lf 1812062219) (lf 15369207836) (lf 1812062219) (lf 1812062219)) (lf 1417385) (lf 1745101) (lf 139104396091627)) (node (node (lf 97316511015049) (lf 16912449590) (lf 97316511015049) (lf 97316511015049)) (lf 12684992683) (lf 114912858267791) (lf 8121131065)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3522847)) (node (lf 88521357582479) (lf 1126003273486450842) (lf 1585320401323032608) (lf 3539307))) (node (node (node (lf 95117487743115) (lf 123155906297886) (lf 95117487743115) (lf 95117487743115)) (lf 92370185240710) (lf 15638012103) (lf 16040943791)) (node (node (lf 1812127763) (lf 119859653066816) (lf 1812127763) (lf 1812127763)) (lf 97318524510351) (lf 62127843434513) (lf 16846315707)) (node (node (lf 87421711769739) (lf 131957099724906) (lf 87421711769739) (lf 87421711769739)) (lf 12685090997) (lf 51133398212635) (lf 3309875)) (node (lf 53328528793617) (lf 106115557187741) (lf 1876195) (lf 3416479)))) (node (node (node (node (lf 1543577607) (lf 131951059927056) (lf 1543577607) (lf 1543577607)) (lf 123705863954577) (lf 1441187618913452080) (lf 1080992018976014504)) (node (node (lf 43432789794823) (lf 15704342563) (lf 43432789794823) (lf 43432789794823)) (lf 58827026571307) (lf 8634058124478226456770) (lf 133605898215603)) (node (node (lf 954848893111279762) (lf 16107724912) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 123709085524113) (lf 2056431)) (node (lf 1286173) (lf 66524816023577) (lf 68725987057749) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 131951596797976) (lf 40133852274697) (lf 40133852274697)) (lf 417827) (lf 811075) (lf 9224444023324234498218)) (node (node (lf 113810124955783) (lf 548918) (lf 113810124955783) (lf 113810124955783)) (lf 129205167022219) (lf 14027432077) (lf 9298276040563618513076)) (node (node (lf 1253401) (lf 15369715802) (lf 1253401) (lf 1253401)) (lf 132503030800529) (lf 16309248211) (lf 3490065)) (node (lf 8117288054694580748428) (lf 1414163272303001642) (lf 139103322218653) (lf 3408225))) (node (node (node (lf 11476770955) (lf 133051376877596) (lf 11476770955) (lf 11476770955)) (lf 1876141) (lf 1630279) (lf 130307900154029)) (node (node (lf 114910844559503) (lf 119859250413626) (lf 114910844559503) (lf 114910844559503)) (lf 11879686285) (lf 131405532717199) (lf 16712106216)) (node (node (lf 828750302635278472) (lf 15704342629) (lf 828750302635278472) (lf 828750302635278472)) (lf 133603213598867) (lf 14161600663) (lf 3260709)) (node (lf 87971601793166) (lf 35738222026805) (lf 15101296848) (lf 3408241))) (node (node (node (lf 95118293082253) (lf 128653464518686) (lf 95118293082253) (lf 95118293082253)) (lf 7046766631) (lf 15638012041) (lf 1657386792527921232)) (node (node (lf 5570256915) (lf 12885737536) (lf 5570256915) (lf 5570256915)) (lf 1071953480082866342) (lf 53331750363153) (lf 9298289549712696230074)) (node (node (lf 120407060603027) (lf 133057014022256) (lf 120407060603027) (lf 120407060603027)) (lf 16443220149) (lf 1558296054712582170) (lf 3391803)) (node (lf 53328528777241) (lf 139100906021037) (lf 7047274595) (lf 3383707)))) (node (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 123705863938201) (lf 11806208974138999439392) (lf 59930565173323)) (node (node (lf 96216999387275) (lf 16241680498) (lf 96216999387275) (lf 96216999387275)) (lf 58827026554891) (lf 8634058124478159274122) (lf 1099011914909499570)) (node (node (lf 17044108140563) (lf 119860592590926) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849709) (lf 8855378520966094717072) (lf 3195139)) (node (lf 103914654638235) (lf 136901614280857) (lf 123709890977997) (lf 3342673))) (node (node (node (lf 110511187370119) (lf 10940022812) (lf 110511187370119) (lf 110511187370119)) (lf 1466531) (lf 1859779) (lf 9224444022773874507946)) (node (node (lf 7600770206283894702214) (lf 15033172022) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8633913990596238000266) (lf 8707854109071898132620) (lf 991347)) (node (node (lf 84628054252200188107210760) (lf 133055537627226) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8855234388183685070992) (lf 8929206032956583854226) (lf 3244315)) (node (lf 8117414157133615890572) (lf 103916399648939) (lf 8265136760400524181660) (lf 3539297))) (node (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (lf 30239724216359) (lf 13893165191) (lf 9298240007368016167084)) (node (node (lf 6493974569610265067656) (lf 128655343566906) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 1071971074416656526) (lf 16712007864)) (node (node (lf 50029859676187) (lf 16242221170) (lf 50029859676187) (lf 50029859676187)) (lf 3825639475) (lf 14094483606) (lf 3244331)) (node (lf 18144022470681) (lf 68723570860077) (lf 1859683) (lf 3539313))) (node (node (node (lf 918828892453707914) (lf 442403) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653543) (lf 58829979623499) (lf 132507057856721)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 1071952929991475342) (lf 132505178595533) (lf 1711436585662906428)) (node (node (lf 102815008776339) (lf 138555109113976) (lf 102815008776339) (lf 102815008776339)) (lf 3825655831) (lf 121510733373595) (lf 3375425)) (node (lf 35736342700049) (lf 106115557073053) (lf 6913024039) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22aa4c0c5370ab1 0x229a455c80f061e 0x201a453c30f0632 0x20064538801061a) (w 0xba2453c4570ab1 0x1fdc3a349838116 0x7144c3c77f130b 0x262e3fb877e9313)) (q (w 0x7124c6c9870835 0x17405e498f82d2 0x264e28084de9323 0x1cbc3c34995815a) (w 0x107439687848f0f 0x56c1e749978e9a 0x266e3fb87629333 0x7244cec9850f69))) (q (q (w 0x1dd63fb8774933f 0x26864b384f91025 0x91c3c787b30eb1 0x262c3b149a38882) (w 0x269624785828ec7 0x13824d3c5370b05 0x1fdc3ea49a9804e 0x140428384549357)) (q (w 0x26b624584548a03 0x1d3a4d7c1070d41 0x1ef439b474f8e5e 0xa4c1e847378fba) (w 0x26ce4cd87d49363 0x1d2a4dac30d0839 0x17424dbc7670fb6 0x15824dcc4f90402)))) (q (q (q (w 0x5a40e349bb825e 0x23124dfc1f1137b 0x25aa4e0c6c10d86 0x25ae4e088cd0d92) (w 0x203a4e1c29d05d1 0x524e2c1f103da 0x24e24e3c23f06ae 0x1f9c3b649c98d82)) (q (w 0xd3e123834f0ea2 0x15823b6c3db082d 0x13fc22a49cb88da 0x273e4db81c6939b) (w 0xd624ccc3d51331 0x1dd43bf49d186d2 0xf6c20c83b713a7 0x8640ec49d583e2))) (q (q (w 0x193e327868093af 0x1c624ecc6a70d39 0x261c0e449db8de2 0xfbc47349dd8836) (w 0xfe446849df9202 0x1eda4efc9df0806 0x176a4f0c7ed0fde 0x1e9c2b549e38a12)) (q (w 0x19c438c456b8e42 0x1e9e09681d48e43 0x75a4f2c12d03b1 0x2bc00a49e78176) (w 0x229445c888113d3 0x24744f488b093d7 0x1cc43f549e99146 0x27be096815093db))))) (q (q (q (q (w 0x1e144f8c7bd0f75 0x1e6a4fac5cf13e7 0xe94370479b8fb6 0x1b862f885f512c2) (w 0x176a4fbc335085d 0x1ef43ce49f98a2a 0xbac263879d8ed2 0x1d1e4f6874693f7)) (q (w 0x1e024f6c99d0b9d 0x1ea24fec7ed0fde 0x28063da89ff8fee 0x1dda501c72d0ef1) (w 0x281e3a48a058fde 0x52501ca030f5d 0x1faa446c909111a 0x247400a490993fe))) (q (q (w 0x221c00a491d9146 0x242c00a488791d6 0x220c00a488f911e 0x140c22a488391a6) (w 0x176c2d985af11a7 0x167c469490b8bb2 0x16cc2d7845491a7 0x282e16c842c9413)) (q (w 0x106a506c4010e26 0x16842ec4a0f93e6 0x1d9e39587669423 0x1e9a509c78305d6) (w 0x2c0c74a158422 0x13f422a418f8322 0x115444880148323 0x10ec21e85829123)))) (q (q (q (w 0x1dc63fb8770942f 0x1c3250cc3470771 0x1f7a50dc5f30bea 0x22ea50ec67d0e5e) (w 0x5250fc92f0d86 0x1daa510c8b91102 0xc6c2164a238e5e 0x1152513c401144b)) (q (w 0x1fbc3f645a98b52 0x28a61d281588fdb 0x1b6a396c72d0e99 0xa0c12d474d8d4e) (w 0x28b605881d69457 0x2ec17d4a2f8306 0x22ec51780149463 0x1c3a440c8b91102))) (q (q (w 0x96a519c5f30bea 0x21ea451c9631146 0x1d6a51ac8610d86 0x1c62394c2470e52) (w 0x2bc0eb475b8dd2 0x28e609381d4946f 0x1aac5154a3b82fe 0x8ec36d86df0bea)) (q (w 0x28f62fa869a9457 0x1ed251fc3f1079d 0x2232520c2eb1336 0x290e0c3818302fe) (w 0x29160c180af03b5 0x291e21c843d0ac5 0x292637982b30c75 0x23fa525c0bb03b5)))))) (q (q (q (q (q (w 0x253a526c8b50d86 0x10a2527c8bf0d86 0x1a9c34d4a518652 0x29560c081d494a7) (w 0x1ed43cbc7f70f2d 0x29663f787aa94af 0x25ea52dc45b09c1 0x1b5a458c8b10652)) (q (w 0x1e6c3a54a5d8d4e 0x2986197842c94bf 0x15ae220856b0f19 0xdd42a981b30235) (w 0x136c02f80bc86eb 0x3ec1ba478d89c2 0x167c0c7806694c7 0x12442c14a65895a))) (q (q (w 0xf6c1ec885a94cf 0x23741ec885094d3 0x215c1ec88e294d7 0x238e4cb81c890af) (w 0x3f42a981a70235 0x2414445801494db 0x17bc2fa86989117 0xbac4db81c8920b)) (q (w 0x29c6298855c94df 0x1a1434184730c31 0x21d40ae885094e7 0x17d436c4a7591ba) (w 0x1cac3ec4a778be2 0x25442ca893294f3 0xb7431d4a7b909a 0x12d43324a7d859e)))) (q (q (q (w 0x1fdc3e44a7f8be6 0xf8414e83ba8fef 0xec412883ac9503 0x93c12a83ae875b) (w 0x2a0e185841c8763 0x1f22542ca130839 0x1f2631286791356 0x1a1c34184b50cc5)) (q (w 0x7524d5c253051a 0x2a260968a87840e 0xca545c2850675 0x27f420c4a8d88be) (w 0x27f437f4a8f8dfe 0x11e614684789523 0xee2549c5f30cc5 0x1c6a54ac41913a6))) (q (q (w 0x43a88a978fce 0xa5c14f8a99848e 0x2a7618086849537 0x106a54fc29d05d9) (w 0x2550c2e90ec6 0x1f5a38dc71d0e36 0xbc270471d8fda 0x2a9616682be9547)) (q (w 0x1dde3bb87ef0ec9 0x20e2553c54b0b8d 0xeea41cc38d071e 0x2aa620c89d393a6) (w 0x10a2136c23b04d9 0x93c1288335081e 0x2ab60c385869557 0x1dea557c50508a9))))) (q (q (q (q (w 0x1904380472f8e5e 0x2ac61f0884a8ef7 0x179612085ef0bc9 0x762559c7750fd5) (w 0x123c2714ab5816e 0x2ae6099888e956f 0x2aee02e805f0c7d 0xbfa395c72b0f05)) (q (w 0x1cac3ec4abd8526 0x18402e81d68e57 0x16962d285a88fb3 0x4140ea45a98b06) (w 0x2b06094855a957f 0xbea561c7db0f99 0xbea562c2cf05aa 0xd341dc427f84fe))) (q (q (w 0x2b1e14e8626869b 0xba23e5c7ef0f95 0x15443894ac99366 0x10ec21e858a9597) (w 0x1e2c3f387a0959b 0x1e2c3f387948f43 0x752243c441090e 0x167446947958432)) (q (w 0x2b3e28485d691a7 0x22be457830b102d 0x22ba568c2e3061a 0x190c38048af9002) (w 0xe461c888fe95a7 0x158247fc67104e1 0x14dc2c54ad588b6 0x190c33d4ad78dda)))) (q (q (q (w 0x2b6e2cf845495b3 0x136a56ec3e11089 0xc42b04adf88b6 0x76a571c02d15c3) (w 0xa2430c4ae58302 0x158a573c6810d0a 0x190454e4ae988be 0x2bae2a58454953b)) (q (w 0x1b5c36f83730d75 0x2b6e2ce8ada8d77 0xd061a1824f0681 0x1b5a1a1c2850751) (w 0x1b7a576c6050d46 0xea2577c38b0c0a 0xa3430b4af186d2 0x1b7a579c6d70db6))) (q (q (w 0xd141428af58512 0x2bde17e82ff0556 0x2be63f88ac30c4d 0x282a0c8c5030321) (w 0x138a505ca7f05ba 0x18d257dc6710176 0x28743b54afd8de6 0x20a441080148ed7)) (q (w 0x176c26685589043 0x10bc1b7842c943b 0x1cc43f5870095ff 0x2c0602480e08e63) (w 0x11040008a970f15 0x43401b80350f17 0x7cc09e813f021e 0xd641b5842a806b))))))) (q (q (q (q (q (q (w 0x19bc2f1403793a2 0xd241a58a98827b 0x1cc1ff81b4827f 0x15742a585d88693) (w 0x92612480148697 0x10b42158285075d 0x2c0e28a8454952f 0x1762582c09d03ad)) (q (w 0x275a583c5db0966 0xf424ebc1d70202 0xb542154b0987da 0xc2c4544b0b885e) (w 0x22a645786691016 0x75a586c6130dad 0x178a587c09d042e 0x283c2e645e38bde))) (q (q (w 0x170422785c2941f 0x170e29b85868b83 0x1572588c7bd0fb9 0x154434c4b138a6e) (w 0x2c5e2998587162b 0x136a58cc2131475 0x1b6a58dc66d091e 0x200a58ec6d7051a)) (q (w 0x2c864528b1f8116 0x1732591c32705f5 0x12b42c3499d933a 0x1fbc3a44b258b16) (w 0x2ca650381c6964f 0x2cae1ed81ed0772 0x161c2c180630935 0x2cbe1f38418965b)))) (q (q (q (w 0x1ea2331c4b90cc5 0x188a398c5710e62 0x8742154b318c86 0x1eae59387aa9667) (w 0x2c9e0b48577131e 0x15da287c50f1605 0x198a581c48102be 0x2cd6343868105b2)) (q (w 0x1f363e687db0f59 0x1f6e24086290ae2 0x1c6259bc15d0389 0x78440e4b398dde) (w 0x1b8c3864b3b8ff2 0x3940108048967b 0x16442bb4b3f81d2 0x9fe13f82fe9683))) (q (q (w 0x16c26f4b438ce2 0x28042e64b4580c6 0x83c0ec4b478aea 0x1eee58887ba9693) (w 0x130a588c17303ad 0x13ac33b4b4b94ae 0x229436488ac969b 0x2d3e199842e915b)) (q (w 0x11025a8c4030855 0x1bac38c47918f22 0x1c625aac66d16a7 0x27f43804b578cda) (w 0x2d6e33f86d696b3 0x15725aec9e10df5 0x136a5afc559005e 0x138a5b0c4df0056))))) (q (q (q (q (w 0x2d8e574845f004e 0x10aa5b2c3e10771 0xcd42144b678456 0x2d7c230855896d3) (w 0x2db6275867a96d7 0x2dbe25c84b50bad 0x2dc633b871d0df5 0x173a5b9c6a71679)) (q (w 0x5a41de4b758f6a 0x2de601c80e096ef 0x15da5bdc2830c2d 0x1e3c2204b7d82d2) (w 0x1a841b686bc8f1f 0x8645834b7f8d32 0x2e0e3338b529703 0x2e162628a570b9d))) (q (q (w 0x2e1e27681ef011a 0x11025c4c6670e31 0x1ef43d744418f42 0x1ebe0c5858a8f43) (w 0x15523d4c98b0f51 0x16bc59e4555822a 0x2e2e1f783ce9317 0x175a5c6cab30dfd)) (q (w 0x2340e34b8f8956 0x2e4e1c6841c9723 0x178a2f2c43f0bc9 0x8ec13845e38482) (w 0x1ae62fa86b884e3 0x14fa1adc23f06b5 0x8f415c453f887a 0xaee11e82ba8573)))) (q (q (q (w 0xaf215fc23d057d 0x10ec24c42bd847a 0x9be11d826e8933 0x1ada230c43908c1) (w 0x8fc1ac46b78bea 0x1af62fa86bc86b3 0x198224ec43b0939 0x10ec24d46618be6)) (q (w 0x125e21d84968937 0x185224fc43b093d 0x17c430b46158be2 0x186e2f8861a8c2f) (w 0x197a332c5f30cc9 0x17c430c465f8be6 0x274611f89d08c33 0x23fa457c413115d))) (q (q (w 0x8f455248ff8476 0x4f6120813c954b 0x1162152c2350549 0x8d415344598862) (w 0x18362f4860c854f 0xd42352c5ed0d49 0x17ac3264351846e 0x14ae21a852a8c9b)) (q (w 0x9a2151c2350545 0x8e42f042698466 0x17860948a708473 0x2652514c22b1451) (w 0x104c45449958ce2 0xde11f80369153 0xd3a58bc6ed162d 0x16d4532434f846e)))))) (q (q (q (q (q (w 0x2a6e11a8a9a94cb 0x257bc0af15ed 0x1c9c00047258e4a 0x1c7e38f80008e4f) (w 0x91a000c7230001 0x1d4c12347238ea2 0x1d4e3aa82468ea3 0x91a3aac757048d)) (q (w 0x1fbc3a042478eb2 0x1d0e3de87428e83 0x1cf239cc7890e71 0x1e243a2473d8f12) (w 0x1d5e3f387c08e8b 0x1c7a3acc7e70eb9 0x1fa43a8471f8fd2 0x63f280008ea3))) (q (q (w 0x1d523a9c7e50ea5 0x1ecc39247558fa6 0x1d763d9878e8e4b 0x1c9a399c77d0e65) (w 0x8ec00a47278efa 0x93612680148477 0x52120c2410029 0x8fc00a423d847a)) (q (w 0x92e1258014847f 0x523bec85f0029 0x227c00a4789912a 0x1ece44e80148f1f) (w 0x523dec83f0029 0x226400a47c19142 0x563ff80148fa7 0x96a003c00704b5)))) (q (q (q (w 0x4412d400d801a 0x96e444825a8023 0x8e62f384370471 0x4f221bc43f0bc5) (w 0x10fc120413d8bde 0x96e486825a8483 0x1df22f1c6f11349 0x24443c445e790d2)) (q (w 0x1e2648c878e8efb 0x1ef23c7c9170f65 0x246c3e047b3908e 0x1f0648a87d28f7b) (w 0x299200ac8090029 0x12b42eb47d38976 0x1e6652c87988fcb 0x15723f3c16316c9))) (q (q (w 0x1b8c38c47e98206 0x1ffe01584608fdf 0x20fe0068007047d 0x1a1242fc3d90831) (w 0x225621288898972 0xaf244cc0610579 0x22761e983cf059e 0x227e37f89990ae9)) (q (w 0x19ea1dac3b50c4d 0x188438148a18e56 0x29643f683bb0aee 0x1eac0e34703940a) (w 0x1bb45c78582921b 0x2c522cfc5370b3e 0x153435049158a96 0x297c0e349178d36))))) (q (q (q (q (w 0x75a48dc4c91233 0x26662bb808302b6 0x138426d805f0939 0x1a1c16c8a92934b) (w 0x1eac2bc4a658d02 0x1c4416e8660962b 0x1ca24c5c98b16cb 0x24242bb4b8f87ca)) (q (w 0xf842ca81630e02 0x75c02981b6972b 0xffc2164b9782de 0x2e6e2ca8b029733) (w 0x1a825ceca790cf5 0x228420d45df8bbe 0x2e7e38e86fc9143 0x1a72594cb290775))) (q (q (w 0x2e8e1a38ba18a4e 0x64a48cc9190989 0x13bc48c4ba5800a 0x149c2ef4ba7811a) (w 0x190c5ca45df868e 0x269e37689a69753 0xc045d5c3d50859 0x2ebe4848574975b)) (q (w 0x2cba5d8c6690e31 0x12043984bb3871a 0x1eac2ba4bb58c86 0x1c043208684976f) (w 0x2ebc37f4bb98602 0x15d25ddc163175f 0x1e6c2644bbd93fe 0x1fd43c3841e977f)))) (q (q (q (w 0x1f9c3468574883f 0xb4c332468d8dfe 0x2f0e08e85609783 0x1f125e2c0290475) (w 0x1d743e84bc78eba 0x1f46165864d8c9a 0x27925e4c0a303b1 0x19244d14bcb8426)) (q (w 0xb5419f46498c96 0x10b2325c42f0856 0x19da4d1c32f07da 0x2d943864bcd8c86) (w 0x1c36358870c96cb 0x2e425e7c5270ab9 0x1a8c36d4bd182d2 0x2f5637f838b17a7))) (q (q (w 0x1a362ca81630d19 0x2f5e0af85950ae9 0x15c422b85270ab1 0x1106220852a97b3) (w 0x11525edc12d0ab9 0x15c25eec5b90b76 0x1ffc0ec4bdf8a4e 0x15525f0c12d0ac2)) (q (w 0x55a2aac6ad0a5e 0x80c20c4be3851e 0x2f9e32186fa97cb 0x15842ac81050a7d) (w 0x2fae379871897d3 0x1a0a5f6c3390859 0x15825f7c68508e6 0x4b40e94bf1825a)))))))) (q (q (q (q (q (q (q (w 0x1ab4297869897e7 0xfec0064bf58dc6 0x2fe619c842e97ef 0x12c40704bfb8442) (w 0x193e333864e97fb 0x17323e3c7290f8d 0x27cc2e64bff93c2 0x5ec56b4c018832)) (q (w 0x30161f883d09807 0xd6a603c3770d79 0x30261e983d106d6 0xf4a605c9ed0389) (w 0x5e41e84c0d80c6 0x1992608c2b7181f 0x2bf631f8afd055e 0x10ac0ab8a6302b1))) (q (q (w 0xfb415783d094c7 0x30562368be89827 0x4745e74c178896 0x306e23d85889833) (w 0x30763a48a5917ad 0x55c0ac80fb0235 0x306660c857481f7 0x1f8a5dbcbb70389)) (q (w 0xe2c20c4c1f8e52 0x16ac2d384549843 0x18fc25c8bc08b4f 0x1a8c36c45ab8c6a) (w 0x1d4c3af82a49783 0x173c4f08700854b 0x11523a9c59b07c2 0xe94217475f8c1e)))) (q (q (q (w 0x30961d2842a9847 0x1062613c3a50dbd 0xf6c20d4c2987b6 0x112c23986ba9857) (w 0x1bec57686768d77 0x1edc3f687b914f2 0x30b635886d695db 0x283a327c50f0c9d)) (q (w 0x1b9438c4a0f87b6 0x30c629e86a0985f 0x173a619c6730e31 0x48c0e24c358f76) (w 0x30e62378b6a986f 0x2f3261dc4b308a9 0xd4c34e4bcd89d6 0xfe42df4c3d8d56))) (q (q (w 0x1b8c3538b730e1e 0x31061f68428987f 0x1a323abc7570e45 0x8240eb468d87c2) (w 0x2ac0eb4c438156 0x311e3368c2e988b 0xae2538c13114e1 0x1ad436d4c4985a6)) (q (w 0x117c4d485608d6b 0x112c3588af29353 0x31362a684549897 0x1c3a627c6b108a9) (w 0x11cc36b4c518caa 0x315633689da98a7 0x1b9c2d2870d08a9 0x315e02e84de8e1b))))) (q (q (q (q (w 0xd3a62cc44b0b7d 0x11ec26f4c5b86be 0x317e180867898bb 0x1a92630c2210855) (w 0x2cca3f0c75d0fc2 0x2f3c2ba4c63874a 0x307e60f86a498cb 0xd9e1b385470fc1)) (q (w 0x137a633c46f09b5 0x1aa434c4c698926 0x1bea636c52f18d7 0x162a1b3c70106ce) (w 0x264a29ec53d0312 0x13fc55749938912 0x14143078a64955f 0x2b7a532c66908aa))) (q (q (w 0x14ec2ae4adf8a0a 0x31c608189d098df 0x75a639c2850d0d 0xd6263ac4e300c6) (w 0x82c2164c7786d6 0xc4418a834e98f3 0x31f61ab83d298f7 0x1a6a575c4ad15d5)) (q (w 0x113c3304c7f868e 0x320e3dd867c9903 0x1562642c1910bb5 0xf3a643c45b0a76) (w 0x4a40a84c89938e 0x32360c885d69917 0x1562501ca030775 0x324629b8c8f88b6)))) (q (q (q (w 0x2c9a649c6b30db5 0x152c5b54c958246 0x32663578710992f 0x1c3a64dc3a30dbd) (w 0x14c03e4c9d85b2 0x327e1bb86d880fb 0x392650c1630ae9 0x41411d42db85b6)) (q (w 0x4cc0ed4ca3805a 0x329e22f8560994b 0x2882507c591141d 0xf9c4204ca982da) (w 0x158c26a858a9957 0xe5c46644d58a72 0x32be15983d2995b 0x32c62c889f51855))) (q (q (w 0x30aa654c16f1951 0xadc1e94cb396b2 0x32de3958ad8996b 0xe5e2b483971801) (w 0xf8c20c83650dfd 0xf6c4e98c2a9973 0x5940b387249977 0x173c5008572997b)) (q (w 0x16d42d884548ae7 0x1062660c5d7197f 0x91a1ebc3d70726 0x2652661c303060e) (w 0xdac1e949958912 0x2882663c3d1198b 0x1c4618011001a 0x332e19582fa9993)))))) (q (q (q (q (q (w 0x3336102830b1961 0xbfa667c0b309c5 0xbfa5a1cb4304de 0x1a7a552c2fd154a) (w 0x8340eb4cd186aa 0x12ac24e4cd382e2 0x335e500857099ab 0x5fc5104cd98b9a)) (q (w 0x295c2624cdb8306 0x33264618cc894af 0xccc66ec3a1085d 0x33861cd842a99bf) (w 0xf3a671c32d1731 0xfec2154ce586ae 0xffc1fd8cc899cf 0xa3c23b8b3e99d3))) (q (q (w 0xa0c1374b3f81d2 0x29c0508a2099d7 0x28844e38c3099db 0x1aac34d4c319172) (w 0x1b4c37d4cef86a6 0x76401585608da7 0x33ce10a842e99e3 0x33d61f683eb1991)) (q (w 0x33de1e881070799 0x288267cc2d50d09 0x332267dc101168a 0x71a67ec39b0742) (w 0x7ec41e4cff82be 0x16a637385a89a03 0xf845408ab315a5 0x117c05384dc9567)))) (q (q (q (w 0x117c05384e09a07 0x156465185609a0b 0x40c013823e9a0f 0x1ebe37a87ae9a13) (w 0x27323b5c76b05d5 0x2b224e6c4db15be 0x1472564cad9053a 0x4c45724d0b8956)) (q (w 0x34364e9841a95cb 0xb54687c36b0821 0x344e081823e9a23 0x162c2c4854b1875) (w 0x9bc12782be9877 0xd6268acaa51686 0x345e350869906da 0x34565a180611a29))) (q (q (w 0x13824d7c53b135d 0x1845524cd599aa 0x191c37e4d1985fe 0x29560988a549a37) (w 0x1a8268ec5370d41 0x347e29b869906da 0x1a82690c2c51531 0x348e29b8d1f06b2)) (q (w 0x30aa604c2b11811 0xbfa65bc319196e 0x2bea692c23d0476 0x329a693c4390876) (w 0x1945a14d298266 0x31d2695c67109be 0x4c44464c758162 0x80c4164d2d8266))))) (q (q (q (q (w 0x34c63bb83ba9a5f 0x34ce1ec81f90835 0xf441e983eb06b5 0x1ddc1db4d358dea) (w 0x18fc62486348eef 0x34de09881d49893 0x30ea69cc1311041 0x30ee27184df08da)) (q (w 0x348a69dc18503ad 0x98454c4d238dda 0x1eec2e9426184ce 0x12e42df426795b2) (w 0x19e22e9c7110e1e 0x1b6c30286a3173e 0x29dc4b04a998dbe 0x116c2598524973f))) (q (q (w 0x2e4a69ec4e309be 0x1d8c1734b93861a 0x34fe24584de8ec7 0x1582620c32f1881) (w 0x199c21b4d4188de 0xea26a2c7191a87 0x1b6c58e836f0842 0xb4c16f80669a8f)) (q (w 0x352e3bb82ec9a93 0x30aa6a6c6f507a1 0x139462e4d4f8616 0x3546132894698bb) (w 0x176c6a9c5b10321 0x584086819a9aab 0x5863078680821b 0xfdc3874d578cd2)))) (q (q (q (w 0xda42f8883f0caa 0x1b6c58e86d713a2 0x1a6c34c843d0216 0x12bc31f4d598d4e) (w 0x2643fe44af8c6e 0x22c4054d5b811e 0x22d26adcd5b10d6 0x357e47b8d5d8d92)) (q (w 0x358645d86c9124d 0x358e45f86c9128d 0x19f427c84eb1015 0x359e277867c9acb) (w 0x35a646486c912cd 0x17426a8cd51117d 0x201a52bc4eb14ae 0x35ae478886503de))) (q (q (w 0x7526b6c5370d31 0x166c2e64d6f82e2 0x35ce09188e29ae3 0x35d633386530c6d) (w 0x77407489c51ad5 0x23c44008d649aef 0x22bc4714d6591f6 0x7243a58a791aca)) (q (w 0x1b2443a4d659aee 0x356c6b28d7790c2 0x35ee03184989af3 0xe940718d5b1ac9) (w 0xe2c125813500b6 0x233a6b2c8ad023a 0x19da6bec96d0d92 0x1b244a389671342))))))) (q (q (q (q (q (q (w 0x23245a688be9aff 0x1d2c53c8d7f1176 0x6fc6ad81dd038e 0x9c0c6811901c6) (w 0x22b46b280031376 0x35966bb85bd02b6 0x175c2ed81a10b89 0x35961b48d649aff)) (q (w 0x35940c18133047d 0x190416e83d11afe 0x35e44564d6593a2 0xea407185d7025a) (w 0xfd41f6805f0b8a 0x359431e82e10932 0x19bc302838b1ab2 0x11bc22584490cda))) (q (q (w 0x47429b847308ee 0xabc6ba8af31a82 0x1b6c1b4883f13a2 0x1a6421e810b163a) (w 0x1c6436b85f10d36 0x18f46bd83d09acb 0x35e615782d905aa 0xb7c31e80590931)) (q (w 0x19b429b8d791aca 0x35d438c8af30892 0xda441f89d1055e 0x10f40858b1d0db6) (w 0x1b5c2f8869b0d32 0x35d623986dc9acb 0x35e6476809910c9 0xa8e15187250ec1)))) (q (q (q (w 0x257c00680070f11 0xc8418d80069af7 0x3400388829b03 0x1bd41e94d8391b6) (w 0x60451c4d85830e 0x362613782f49b0f 0x15dc6c5c7990989 0x2ea62408ba89b1b)) (q (w 0x1c11e823b05ed 0x2f126c7c25b001a 0x2f1617d82f700b6 0xd6a6c1c0111b05) (w 0xd6e1e883cb0dde 0x2f126c8c18307a1 0x446c74d9399ee 0x364e6c983d09b1f))) (q (q (w 0x21cc003800d0bcd 0x2b4a6cac8730022 0xf9c0fc8595083e 0x340088886883f) (w 0xbda6cbc8f5000e 0x12d45494d998cd6 0xbda6cdc6830d0e 0x2d412643c5878a)) (q (w 0x60c4434d9d815e 0xdbc1e64d9f82fe 0xa1414082f69b43 0x36961078bc89b47) (w 0x162c59280bb0935 0x2b2e56586b89b4f 0xf4201fc03f02a1 0x3682562c2a9158a))))) (q (q (q (q (w 0xa0417a4da186d2 0x2b2c35b4da9850a 0x13b427c892a8d6f 0x16442c9885a9597) (w 0x60c0bf888e9b57 0x30d433e4dad91b2 0x1c5c09e869a986b 0x25042b4882c9b5f)) (q (w 0x36ce28786869b63 0x9ba6dac7970989 0xbdc05a8db78502 0x12042614db985f6) (w 0x36f624084c49b77 0x36226dfc16d1a6d 0x5fc69b4dc19b52 0x162c592849a9a6f))) (q (q (w 0x4cc05a81da8937 0x14e46d38ae49b87 0x1bd45668dc3047a 0x369e15982b1030e) (w 0x15c422b8bbf0f59 0xe741d18006977f 0x35360c38d4c9b8b 0x250a672c6ef19c9)) (q (w 0x371e6d5884b0b36 0x60c0eb805d07a1 0x176458385c49b93 0xda61b483ca9b97) (w 0x34260eb8d09079d 0xd6a6e6c6a70e1d 0x1fa1e5c3cb0206 0x12de06f80e7096e)))) (q (q (q (w 0x1dea684cdc91a11 0xfac215477b8fda 0x1c641e482fe9b93 0x1c5c1788da08793) (w 0x373e25c866085e3 0x96a6e8c287029d 0xacc31f4dd38642 0x2e863518ba09bab)) (q (w 0x2afe0058abf0935 0x375e224844b0b89 0x176253dcdc714f5 0xe8c2174dc79bae) (w 0x373e6e787109bb3 0x2d7c09a4ddb8e1e 0x29417a4ddd8aba 0x1152052c32304d6))) (q (q (w 0xbf2135c5110a2e 0x16fa191c027005a 0x2f742598a090b4a 0x1bac2f245118aa2) (w 0x162231cc63b0c72 0x148a6efc49502f6 0x1472290c5210892 0x13ac2e74523889e)) (q (w 0xbf402e82be9bc3 0xa14140824f1b46 0x1a4e34985e48503 0x144638785110e25) (w 0x175a6d1c2850d11 0x1ac458e4de38a1e 0x379e24085769bcb 0x11826f4c51908a9)))))) (q (q (q (q (q (w 0x37ae29f8be9000a 0x1dd4174804f0775 0x18926f6c29d1336 0x288c3d84def853a) (w 0x142c05684de9be3 0x37d633486869be7 0x102e20582550819 0x185a206c6e314a5)) (q (w 0x11cc30d4a538cd2 0x37de29386a08c37 0x15626fcc1090ab9 0x13e461a4c399872) (w 0x37f602e82f69bf7 0x11a617c66f185d 0xfec6ca4dff88ea 0x2cc6954e0187fe))) (q (q (w 0x37f66fe82fc9a57 0x380e19a832f1b29 0x38161d1839d1b29 0xbf26b2c6eb1ac9) (w 0x3492703c2890506 0x18446cd4e098262 0x30de0ef8c369c17 0x371400680110f81)) (q (w 0x38361d1839d12b2 0x383e2ac846f0dbd 0x344a6e6c6e31b99 0x38461e783d10562) (w 0x384e1d283ef0855 0x21ba70ac471008d 0x27164e287fd040a 0x385e19a832f1991)))) (q (q (q (w 0x386646484eb1175 0x386e19683331991 0xcfa70ec5a30bb1 0x22ea70fc50f04d6) (w 0x4ac5104e218132 0x10fc09e4127824e 0x328e21e8ca2827b 0x2dea331c5f30cc5)) (q (w 0x1bcc6094b7b8be2 0x29263378a489827 0x2baa4e2c9c51ad5 0x19c46f94aeb887a) (w 0x34763768d1c9ad7 0x30426f9c21d1c25 0x1bb429e4c118de6 0x31f63778c7c8a7b))) (q (q (w 0x33ba41fc011107d 0x1b8c6ac4cef8dde 0x355e2828d569ab3 0x2cb26d2c12b1b49) (w 0x24145bf4a17942e 0x10d621a8440965b 0x1f82220c4531895 0x19c45a147e18bda)) (q (w 0x2dfe0018d2a9687 0xa8a57ec6f315f9 0x60455f42a3846a 0x2afe1278e0a8303) (w 0x982324c5eb0c91 0x1bbc61842618466 0x262e371898a9863 0x312625c6711a29))))) (q (q (q (q (w 0x2b7a061c0c30006 0x1bb468f40c58cd2 0x20fe12d883e95bf 0x1552602c6e91809) (w 0x2c60445558b72 0xe5e10183969813 0x198220fc319083d 0x1cd404d4d1585a6)) (q (w 0x236c6c1409b8002 0x245c35e869a8e6b 0x347e1f38a8e922f 0x2e92016c02d03b1) (w 0xec42144ba58006 0x360e0188cea9a57 0x86440184f9117d 0x27c42e64e0b842a))) (q (q (w 0x24c4276881a9c27 0x37f416982be9c47 0x11245494e2585ee 0x38a625584989c4f) (w 0x38ae2f885f30d05 0x1862716c4610ac1 0x1fb45694e279c4e 0x7dc4224e2f8f6e)) (q (w 0x21bc11687fc9c63 0x38d60b781d69c67 0x2d4271bc6ed0e31 0x1f1c3064b518416) (w 0x339e1058ce68f8f 0x38e640784ef1241 0x38ee05c80b30bcd 0x38f633880b91545)))) (q (q (q (w 0x199271fce010855 0x1ef2257c637095e 0x2584003800d0022 0x1a74375843692c3) (w 0x632721c69f1c83 0x19ac3ad4e458202 0x391e08081348eb7 0x2f5c724c9090dfd)) (q (w 0xfb41f58d8e9c97 0x393e2408db49c9b 0x32a728c5271871 0x4412047378e6e) (w 0x394e2f78007001a 0x10a272ac66f0e31 0x63272bc3a30642 0x396667b83d100c6))) (q (q (w 0x319a72dc6951bb9 0x2bf2633c61708e6 0x111621f843b088a 0x2d7a57ecd831a0d) (w 0x38bc6f04e5d8a6e 0x397e09087269c5f 0x2b62730c4950f5d 0x18f238ecad30e3a)) (q (w 0x1ba43874e638bca 0x399e02d85e69ccb 0x399235bc6b71cc9 0x1ae26e7c6e91b9e) (w 0x373c37486b71902 0x15fe2bf8e588d6f 0x1b7a35cc6b10db5 0x9c7334c8188e6))))))))) (q (q (q (q (q (q (q (q (w 0x39a6337863e9ccf 0x39ae25782d90c6d 0x1bfa713ce271b35 0x298a5d0c5751742) (w 0x8ac21785d9050e 0x39be115842e9cdb 0x39c6030806515ad 0x1b6a698cd3105d1)) (q (w 0x4cc69c4e738752 0x3400888209ceb 0x39de41880071062 0x1f0273cc6e70e21) (w 0x2564008800d000e 0x44003823c9cf7 0x34003888a9cfb 0x22ea73fc9250022))) (q (q (w 0x2312740c92704ca 0x3a164658e838d8a 0x24fe49f86c51271 0x26f4743c15d1095) (w 0x1ba41e64e89838e 0x35ec3638e169d17 0x17d435386b30022 0x10a41978b690db6)) (q (w 0x10343638d7a96d3 0x2e7c0088e53107e 0x2da41fe84010d96 0x2da41fe84011992) (w 0xa740ae885296d3 0x1d2450283b70772 0x184436f4b9f9d12 0x1b625b4cb691d1b)))) (q (q (q (w 0x12044994e8f8d4e 0x18042634e919242 0x25c436289649d27 0x3a1e0b48e8692e3) (w 0x3a5621e84390ab1 0x1e2474bc6c71991 0x10340068011000e 0x394c2f98789907e)) (q (w 0x2da41d1839d0cb6 0x3a6e2408b269d33 0x1df2745c3f11d15 0xe8c6648e9d8d92) (w 0x332274fcb69073a 0xe741d18ea18d92 0xfc47324ea396d2 0x1c75189549d4b))) (q (q (w 0x2da41d1839d1d3e 0x3a8e36489549d3f 0xe8c6648e9f001a 0x255274fcb69073a) (w 0x3a7c753c0111d42 0x2da65b4839d0746 0x22b274fc26f1bf9 0x1b244b44ea98cd6)) (q (w 0x3a1674289698d8e 0x2da42008eab9b9a 0x1b1c4624b699d32 0xa744634e998d8a) (w 0x164c4464ead9166 0x4400387b3111e 0x1c4474eaf801a 0x1fe2758c00d0022))))) (q (q (q (q (w 0x2332759c1fb03ee 0x232a4bec97d0d8e 0x25f64be86bf0d86 0x3ad60b181691079) (w 0x22ea75bc15f1085 0x203a75cc8c71b7a 0x26f275dc1e703d6 0x5275ec2e9136e)) (q (w 0x25147584ebf801a 0x44003877c9d63 0x25aa760c955001a 0x446bd4ec396d2) (w 0xba43ce84c49af7 0x3b160458ebc8f3b 0x2602763c29d03de 0x11b44c04ec988de))) (q (q (w 0x8fc2488c389d97 0x154472e869d0206 0x2c4c56b8ec908aa 0x1bb42c38b25159a) (w 0x2644cf4ecd8a6e 0x854216499f9bc2 0x3b4601381d49d9f 0x1062769c30d0835)) (q (w 0x183276ac38d03d2 0x29ba13bc5fb04ee 0x22c4714ed78132 0x3440234ed98616) (w 0x17c436b40d188ea 0x200447d4edb8bea 0x9944b24edd95a2 0x3b7e17589c3118e)))) (q (q (q (w 0x232a5accb590ed9 0xcf2770c8c716aa 0x3b8e07280e1050e 0x2cb2772c3270859) (w 0x111e21f843d088e 0x392e1f385951c95 0x10b2665c0a91995 0x84c2ed4ee7865a)) (q (w 0x3bae50185769dd3 0x5a4776c08b038d 0x3bc610c81d69ddf 0x2e3a762c29d1d89) (w 0x34240ea4b8f87c6 0x16642cb87909a13 0x31fe3518c7e9de7 0x9a23bbc77705cd))) (q (q (w 0x6e17382e90036 0x13d433b84690ba1 0x172e36985ca84d3 0x121a369c1711885) (w 0x16442cc859709d6 0x27c45698ad904d2 0x1e0c3c287ed14f2 0x9a6321841b0f02)) (q (w 0x28e2243c06d0369 0x1d6400d4c4382da 0x2a40eb401b8e46 0x3bd62c885ce8eb3) (w 0x116277bc0b305f5 0x2c1222cc7270f26 0x1b44709479382de 0x1b4637f8a8f0fe6)))))) (q (q (q (q (q (w 0x1b4436786cd1801 0x1c0454e841a8d9f 0x2a76180876c8da3 0x300632884890c75) (w 0x2a3a709c50b0bb5 0x16c41354ef983ba 0x359a77dc5db0bb2 0x18842bb4efd8632)) (q (w 0x119421a46218e02 0x149c3518bae9dff 0x3bfe2a18efe975f 0x2e82591c2931645) (w 0x1c625d0c7ed14b2 0xe6c5994f018cd6 0xe7436d4f0387f6 0x13e477a4f058d56))) (q (q (w 0x3c1e13585da9deb 0x106a784c37f0831 0x11943c54f0b8602 0x1342a480ed0032) (w 0x17342e786ff094e 0x6740cd81c7038a 0x1d0c39689f10fd6 0x166c1dc87790eea)) (q (w 0x302a026c3e102ba 0x6d2253c1690b22 0x1eac581454985ae 0x3c360148cea8f17) (w 0x36ca787c5931941 0x9ac2ee4f118c1e 0x1b8c35387109e27 0x3c5e1bd83b89e2b)))) (q (q (q (w 0xe6c5b34f198832 0x33761088cdc96cf 0xe0e1738383076d 0xe0a78dc0991541) (w 0x1dda1c1c99b0eea 0x1dfc3b6837b06fa 0x10aa1c1c3db0706 0x164437f4777873a)) (q (w 0x3c7e18082e89e3b 0x1c92790c6b1155d 0x1a12791c0950122 0x14243434f258cce) (w 0x3ca650485d89e4f 0xba2795c3a50db5 0x5a45d04f2d936e 0x18461d4f2f8b22))) (q (q (w 0x3cba61dc63f1576 0x2df2797c1691432 0xb6431d4f318902 0x9a43134f33859a) (w 0x1fdc14e86431bda 0xf6c186841b0efe 0x1a1c32e875e84d3 0x144c6f4475f8d0a)) (q (w 0xeda6f4c75f0a27 0xd843268ded853a 0x12942a387e1048a 0x1dd43f687010dfe) (w 0x283c3bf878108ca 0x16441ed841b1962 0xedc07a8c5a848b 0x1dc07240f58776))))) (q (q (q (q (w 0xdcc1b7870e8c9b 0x3cde04c89bc9e6b 0xbaa563c481158d 0x26475e4f398bf6) (w 0x3cf611485d89e77 0x6fa698c29d1a61 0x26747774f3f80ee 0xac4607499d8b22)) (q (w 0xf4c1678410981f 0x26dc1764f41879e 0x2e843a449b78392 0x2e605c82fc9e87) (w 0x6f27a2c08b14dd 0x22c4ee4f4780ae 0x3d2e32b863a9e93 0x1a5e34a86971ac9))) (q (q (w 0x3d227a5c2af1e95 0x11dc0234f498616 0x202c27588169e9b 0x25465e4acb9596) (w 0x1644276891e9e9f 0x1a1a7a8c5cd0ba2 0x3d4e2868611066e 0x208a710ce2110c1)) (q (w 0x209a656c839195a 0x7221c8c8390722 0x3473e48398132 0x17cc7324e7d84b6) (w 0xe7c36d4e658bea 0x340c64f558d66 0xfcc7584f578022 0xcdc41f4f5987ee)))) (q (q (q (w 0x24144af43378662 0x35ee4af8d7a9eb7 0x3d76185808f1541 0x3d7e40c838f1005) (w 0x2db27b0cb9d0e95 0x1eec6f04b6d861a 0x1eec5a64f6396da 0xc346bc4b4d9bc2)) (q (w 0x13ac6418de09ecb 0x206c2c8880c9907 0x1a14259851c9ecf 0xe1c1754f6997de) (w 0x25ea7b5c77f1336 0x26d27b6c85507ce 0x204a4f9cde113e6 0x3dc64018f6f8d92))) (q (q (w 0x3dce41f8e7d07a5 0x25022afc4610abd 0x1b0c46749419392 0x1b0c42c49c992fe) (w 0x3dde2c685ce9eeb 0x33327bcc74f19fd 0x333640188cf09da 0x3dee48f81631091)) (q (w 0x23727bec3db1e5d 0xb941dd4f7f8d92 0xb963c287790836 0x1c8a7bacf751081) (w 0x1f4213ec71b04fa 0x1f4637d86ff094a 0x6ea326c3310c99 0x140c64f8180ee))))))) (q (q (q (q (q (q (w 0x26d47b64f838006 0x18444b34f6d8832 0x97612e82650522 0x3afe00380111d7d) (w 0x6527c2c36d107d 0x22ca7c3c003000a 0xdfc76b4f8982d2 0x3dac4714f8b86fa)) (q (w 0x3e3e7c5841d1f1b 0x1182746c3a71d19 0x1cec0924f918006 0x8d411982ec9f27) (w 0x28143bf8f189f2b 0x373278cc749130a 0x246a7cbc655080a 0x382218c4310866))) (q (q (w 0x3a444a4443380da 0x439f816a9237 0x8143fd400181ee 0x1aac36d40f783fa) (w 0x54239fc39f02d7 0xd4c1e74f998aa6 0x3e761cf80069f37 0x3e7e49486431255)) (q (w 0xe3e45d838f125d 0x1eca7d0c11502b1 0x3e8e00680070022 0x3400380110f1d) (w 0x1a0c16e8d9a9f4b 0x1a6c08589d09f4f 0x21127d5c6991f53 0x1b2447b49df93be)))) (q (q (q (w 0x3ebe1fb883e9f5b 0x2df27d8c6ab0db1 0x1b1447e4fb38f32 0x21127dac8f711fb) (w 0xa745bb4fb783ca 0x3ee62c98b0296ef 0x221a7ddc9090df5 0xb3473e4fbd82f2)) (q (w 0x3f0604c89289f7f 0x1ec27e1c15d038d 0x3ee40f28f799ef2 0x2e9a7e2c0991f73) (w 0x20527e3c48102be 0x3f2646f88771dde 0x3f2e20083fd1ca5 0xe8467e86c312c1))) (q (q (w 0x27b467f49618736 0x7bc3fd4fcd8b26 0xff46ed4fcf83ca 0x89c2164fd184aa) (w 0xdde1bb869a9fa7 0x3f5646a89c31251 0x3f5e470829d12dd 0x3f6647389bd10f9)) (q (w 0x270a7bccf791735 0x89c5fc4fdb939e 0x3f3c68087fc97f3 0x352e14e8d4a9a03) (w 0x3f76495830f1015 0x25823bdc77b0d09 0x1b0c4724961874a 0x89c66f48e59166))))) (q (q (q (q (w 0x3f860f0884c9fbf 0x2b4a7e4cfc91275 0xfb47734fe38fd6 0x26760f7899c9fcb) (w 0x3f9e0f881eb104d 0x3fa60f88203103d 0x3fae41186c91065 0x4400680071119)) (q (w 0x7ac0f2881c9fdb 0x207c0fb883c9fdf 0x25747d24fef9fde 0x20ac2b4892e92bb) (w 0x249c362892c9f4b 0x3fb649b8fec925b 0x13b440c85690ff1 0x3e962e685cf1f4a))) (q (q (w 0x3a2a7f8c32d1d9d 0x204475f4ff39cfa 0x207410087fa9feb 0x7dc7d14eb39d66) (w 0x10047f84ff79cee 0x20ec2b4897e9ff3 0x17342c88e228ad3 0x16442b44ffb8ba2)) (q (w 0xce44ae45699f4a 0x15a47fd4ffd865a 0xccc1108dd88ad3 0x3ffe110842e9ff7) (w 0x216c498809919fd 0x7bc100881ea003 0x1ff40f587f8a007 0x23c4065003a006)))) (q (q (q (w 0xc3c1755005923e 0x401649e880d200a 0x3fdc73b81f7109d 0x24c47cf87009fef) (w 0x71c3d58de6a00f 0x462805c15b2013 0x40360da81bb0aa6 0x403e110832d084d)) (q (w 0x3182808c22117d9 0x20fc2064c618806 0xb7c24c863ca027 0x3d4280ac2d100f6) (w 0x15a47b389431b62 0x12b403345699f4a 0x3d467ec89429b63 0x15261ff84250a91))) (q (q (w 0x16f27b3c3ff201d 0x8846714fd98966 0x20340b4880499c7 0x403e0e481c50116) (w 0x2fda80bc3d51e39 0x5ec2c24bf787fe 0x239c14e89748b0b 0x25dc3628966a033)) (q (w 0x1ed42768db492ef 0x327664e8dda9b6b 0x3afa628c40118a1 0x7bc7e788111e06) (w 0x3f3e16c833e9d7f 0x406e10e8bf7084d 0xbaa3abc3dd0ead 0x1f5451187971d26)))))) (q (q (q (q (q (w 0xc3c6b38e938fbe 0x300e24a8c029acf 0x212a80ec7d50cf9 0x2c2280fcb37131e) (w 0x2d3a810c2ad02f2 0x273c1745023844e 0x3e8e4278fa2939f 0x24f2812c30f139d)) (q (w 0x5bc516502795a6 0x1f663ec82b8a053 0x12269dc09d1a75 0x12606f80e508ea) (w 0x24ba530c3ff14c1 0x2faa815c819011e 0x840684beb8cce 0x34605d8e3a8043))) (q (q (w 0x3b726b6c6ed1ad9 0x7447334e3b85c6 0x39d60968e749ccf 0x3ff2766c5f11d99) (w 0x1b946284edd8666 0x30f63778c3c98a3 0x264a665c66b1995 0x19b460049938cda)) (q (w 0x3d2e3798f4a9803 0x1e4a7a9c6691ea5 0xe8473647938412 0x29ce7158a729cdb) (w 0x1aea4c5c5af1315 0x17a43e3444d889a 0x1f1e2258f108d77 0x3d22788c21b1df5)))) (q (q (q (w 0x7b476c4f4983da 0x3f1e0f08fc69db3 0x4fa026c1e50099 0x95c3af413f846e) (w 0x37a612b8de88ebf 0x27922bfc57f07a1 0x82c5884ffd8422 0x399e0808e66a05b)) (q (w 0x275a55bc66d156d 0x1ab44c549d78432 0x262e1ed8b588d5b 0x37a23e3c4430f8d) (w 0x7947e64b598662 0x3f3627684c49bd3 0x39f2291c44b0a45 0x20fc7f9502f85a6))) (q (q (w 0x40c631584369fe7 0x1a62819c2cd0579 0xc3c40a5035887a 0x2ef281bc29d1fae) (w 0x1e4c447503982b6 0x18dc3368498a077 0xfb47f8503d9cc6 0x40fe0b1885a9fe3)) (q (w 0x33fa820c1e70ff5 0x216c045904383c2 0x411643e881b1286 0x410259dcb3b103d) (w 0x2b22820cb3b03be 0x58c559504789de 0x412e16e84aea093 0x413642881631271))))) (q (q (q (q (w 0x1bcc15984451b25 0x389c53944458cde 0x203c7f0886e94e7 0x19bc5a94d019a02) (w 0x2eae1938baa9b27 0x2132512c3ff1449 0xc3c4094e2783be 0x115c5e14fe192ce)) (q (w 0x41464ff8bd6a09f 0x19bc31c82ef09bd 0x359e2778d6685df 0x27fc1dc8ba31941) (w 0x14bc5b54ba38eea 0x371c76585daa0a7 0x415629b8b6a9b8f 0x411a4edc66f13b5))) (q (q (w 0x16545d05047861e 0x21b42ca9048a0af 0x41264318877107a 0xd2e523834b04d5) (w 0x250a824d04910f1 0x21f4498881b1f8e 0x41664bd897510b6 0x33fa82dc52716d5)) (q (w 0x235c42188050116 0x417e297855ca0bb 0x394c2f9883f0d35 0x1c3e3718c510e1e) (w 0x2cec41e81f30ff9 0xa4c1db4b3ba082 0xc86190842ea083 0x164c6f08a011bcd)))) (q (q (q (w 0x2cdc4284a0182c6 0x4174431506190ea 0x418e240879ca0bb 0x38d2832c1010479) (w 0x8f425750679b3a 0x3f9c7f48864895f 0x41ae1008806a0d3 0x3d961738f6505d9)) (q (w 0x18e426f82d914fd 0xad424980b305f6 0x83c51d42b58cde 0x2a60548b48a0db) (w 0x2ffe2c88bff1e39 0x3492837c7930f1d 0x86c24350719a4e 0x21140ba8fbc890f))) (q (q (w 0x367e6cf886503ca 0x2a827dec1711a11 0x20f2839c29307aa 0x1eca83ac18302f2) (w 0x106a83bc17f02e2 0x19b426f47638ec6 0x209a83cc0a10926 0x86c0a7506ba0d6)) (q (w 0x3edc432507b8222 0x41f633884e29f6f 0xf4a83fc21b0369 0x4046fc5081847a) (w 0x7f40f8883ca107 0x7c44354fb79f6e 0x272c230508591da 0x23dc0f88874a10f)))))))) (q (q (q (q (q (q (q (w 0x39a63728e68a113 0x367c0ba81f10bcd 0x10c070508b9f6e 0x17e42fd89faa11b) (w 0x423e236846093f7 0x15e43ccc7991b75 0x14fc2258e2c8af3 0x86c07250918aba)) (q (w 0x315e0328c56a127 0x1b3a84ac66909c5 0x118284bc59107b6 0x1bb42e1509988e2) (w 0x81410187f88b87 0x21dc6f3886aa137 0x60c0fe9076a13b 0x5e48454d9f9b3e))) (q (q (w 0x143483c508b9f6e 0x21140fd8806a13f 0x47441c40f781ee 0x37de1a38df6a143) (w 0x32ea7beca051ef9 0x2ec83850a3853a 0x199431c50718ce2 0x429602f84e08c73)) (q (w 0x642853c6a915e5 0x2d5421b50a9a0be 0x42b62208c8ca157 0x542857c48d0b05) (w 0x10ec26d50b18a9e 0x113428f44398872 0x17c42f98680a167 0x42d633186848be3)))) (q (q (q (w 0xeea85bc46f08c1 0xc3450950b98e5e 0x2c463450bb936a 0x42be8578a1698d3) (w 0x64285ec30d0cf1 0x52409a50bf8a5a 0x4c09a8a46a183 0x1d346eb50c38012)) (q (w 0x32da862c21f0292 0x200c45990c789de 0x232446788bb118e 0x432e0479046a193) (w 0x1fe2684c1871a11 0x4cc5e450cd83f2 0x433e6d383d29793 0x2a2868c1dd0bb5))) (q (q (w 0x7fc3fd50d3825a 0x2dfc69250d583ea 0x43660988c6ea1af 0x12ba866d0cd1039) (w 0x4ac55a44af8496 0x436e18c871c956b 0x12ba86ec45d0ab5 0x15ec2eb44af8482)) (q (w 0x437e1f38ad28af7 0x2a3a870c1ff0029 0x1b7c36b838b0d46 0x2c74578869aa1c7) (w 0xea453b50e58db6 0x2322873c25904a6 0x43a645d88031dfa 0x237c47090df11cd))))) (q (q (q (q (w 0x84c2ec50eb9086 0x43be5ad8714a1db 0x43c62a585510d3d 0x1e3a879c2190bb1) (w 0x176287ac17f0306 0x154457950f7997e 0xac45a150f99db6 0x43f60998cf0a1f7)) (q (w 0x436a87fc46d0ab1 0x4c68b510187ce 0x2b6a881c43f087a 0x60c58751059d96) (w 0x442634a8d64a20f 0x4cc885c0b703b5 0x31266938c48a21b 0x10aa267c4cf0ac1))) (q (q (w 0xdc408d510f9b8a 0x64a888c15102ae 0x15742b0853b1f22 0x176c10681cd1bae) (w 0x64a7c8c6ef0dc6 0x2572538cdcb14e2 0x145c1ed88af0e3a 0x92c3e0891d0a2a)) (q (w 0x220c1248d25049a 0x139409981d11122 0x44560158890a227 0x444c4e5856103b2) (w 0x163453885b102da 0x3baa889c4b30baa 0x2014240829d07b6 0x202c40a880d1036)))) (q (q (q (w 0xc0417d88ad0616 0x433686a90cca22f 0x375c88ccc971b95 0x1c5c889911b82de) (w 0x175437786eb0dc6 0xebc21551139f22 0x4cc124824d110e 0x15821d7c1d91796)) (q (w 0xebc73389cb222a 0x29c42d8816d0352 0x5b625985d50382 0xebe4b9902b1a61) (w 0x231c401808f1a61 0xebe1d786c31176 0x250c80c808f20c5 0x29c64ba881b1262))) (q (q (w 0x22d23ccc7991bcd 0x2acc42c43918722 0x25e64b9897f12f2 0x231c4208ab31191) (w 0x379c4a1497f919e 0x25fa559c9751262 0x5b24bcc9790d86 0x1bbc37191132236)) (q (w 0x15620b6cf910baa 0x11cc23686d70d1e 0x34c482984549a63 0x3e44259816d1db6) (w 0x22b488b90a282db 0x221c3e0891d02c6 0x220c11e87b31a4a 0x73c09881331a5a)))))) (q (q (q (q (q (w 0x1b0c3de4d2583ba 0x14ec0158a211f23 0x34942ae856103b6 0x1bbc37586e30e2e) (w 0x43c2831c2170432 0x4cc851cd130482 0x1b8c0ea8dcb0262 0x2c7412683a8a227)) (q (w 0x14ec347802b0db6 0x34942ae856103b6 0x84c10b821920c6 0x1b8c38b858d2226) (w 0x34960b686ef0dd6 0x2244698cd3112d5 0x176c0ea81310266 0x349410685b10b6a))) (q (q (w 0x381c30c4d2582da 0x1c5c2f88b351bae 0x186637185d50dd6 0x1a140328d490575) (w 0x22b41d78301222e 0x1c5c2c68a690c32 0x175437786eb0dc6 0x250a831c6ef11ca)) (q (w 0xd1c820503fa07e 0x12b41bcc37900ce 0x2c2e281170976 0x125c0408378822f) (w 0x3408b844f0aa6 0x125a08bce07063e 0xb340334379895a 0xa2408b833b05ae)))) (q (q (q (w 0x1fb438086410d0a 0x1a8c3bf87810eea 0x29a481f8a8f0832 0x17c459a83790b1a) (w 0x1c5c656906311ca 0x102c2ea81dd0dd6 0x45e1d686ef0dc6 0x20445682d705f5)) (q (w 0x19c88b84bb075e 0xde42c683bb0526 0x58c7ba408194d2 0x1dfc3ba80811282) (w 0x2382040ca690832 0x20144738843083e 0x2041d6c8d711be 0x73c5268cad022e))) (q (q (w 0x1bbc37586e30e2e 0x86410981dd161e 0x1b8c6eb80031c5a 0x22f465088408103) (w 0x27fc1dd904d0d92 0x29a420a877f0eea 0xebe7bf88b2822f 0xe2c1808293022e)) (q (w 0x12ec36d868500ce 0x1714293868f16de 0x1c5c2c6905316d6 0x1b8c6eb86eb06f2) (w 0x349404085d503ba 0xd12205c6ef02da 0x19c17d827f05ae 0x1056813893a868b))))) (q (q (q (q (w 0xd141558db71455 0x6721a2c00315ee 0x19c429806980d2 0x29a45548293053a) (w 0x214c5698854883f 0x107c81f841502c6 0x105c3c087410fda 0x29a41a288ad115e)) (q (w 0xd1658783ad161e 0x20dc3fc90c71049 0xe3441a883b1056 0x163420590c9068a) (w 0x1bac1bc86ef0e2e 0x84c0ee86e3161e 0x5b469280810432 0x1d1403480668103))) (q (q (w 0x379c77587b10526 0x24040b183e10902 0x23bc42288f911da 0x1b8c2c6808111a2) (w 0x5b437583790dde 0x1a610c81dd1a4a 0xc03481cf1c59 0x446469286e31bae)) (q (w 0x1e72034c6e31bae 0x236c1808481053a 0x38ac49b892512b2 0x1052040c4e50a1e) (w 0x296455983458aea 0x34c428f43ad8fda 0x28dc04188ad0102 0x16c471a85b50bb6)))) (q (q (q (w 0x34945878069041a 0x1bbc375871702da 0x17145b78ae680d3 0x375c2ac80818a96) (w 0x5b638b85f10dc6 0x5b46eb802f08c1 0x15720b6c5d50dc6 0x17c43718dd70102)) (q (w 0x389434240818e2e 0x17540b680808817 0x3a243b688648103 0x1da44cd872d0efe) (w 0x3f046bb416d9dbe 0x5b46bc8117053a 0x250c80c8f3a822f 0xebc08b887d1262))) (q (q (w 0x8bc7ce80be822f 0x22b4552831f0656 0xc041c58425022e 0x149c34786850db6) (w 0x18442e28b6b16de 0x2cd457e808120a6 0x1bac38b858d0be2 0x1b8c6eb80690dde)) (q (w 0x1182040c5d503ba 0x1c5c5528d0715c6 0x1bbc3718dd70dd6 0x28d47438978822f) (w 0x1b8c2c68117115a 0x45e04080690dd6 0x17b43d182790ea9 0x14ac6158cb90586))))))) (q (q (q (q (q (q (w 0x5b620c86ff0a8a 0xeec07c82371566 0x1fb41d6877f0772 0x1d244c28a0514b2) (w 0x29a451a8e871d12 0x1bac37788e50d16 0x9c2b042378dc6 0x8b405f802b8056)) (q (w 0x45c0418237149a 0x1a4377858d11ca 0x24a208bc08103ba 0xa744c2893b1e6e) (w 0x105620d8cbb0efe 0x20dc7eb838d1551 0x1054568830d0452 0x22b48248e8712fe))) (q (q (w 0x1c5c8718afd154a 0x3c2220fca6903ba 0x12043d88b270f0e 0x24c44a1903f1566) (w 0x107c43e88cf12ea 0x240220fc1dd14d2 0x23bc47c88ed1752 0x214a3a0c8fb108a)) (q (w 0xf84424884b1bce 0x1d245028a590776 0x21e23aace87203e 0x21ac43b883d1752) (w 0xa4c3aa476990da 0x10942ae82fb023a 0x2bf411d86df0a76 0x1bac38b8aa515c6)))) (q (q (q (w 0x1f9a11dc1dd0dde 0x255c49d8853027e 0x97c14a829b0862 0x273c7ea89c304c6) (w 0x1d245028e8705d6 0x97e744874b0ece 0xbb43aa83810779 0x28143b3825f206e)) (q (w 0x25fc74487490e96 0x3a1c11d88ad1ab6 0x77437586e30ed2 0x3f1c40d423b8dde) (w 0x8b411d905884bf 0x1bac371841f0e82 0x3e40b6423b8dde 0xeb41dc823502db))) (q (q (w 0x1fb45028a690776 0x3a243a489850efe 0x3d4214ac7691d0e 0xa6e81f8ab30f56) (w 0x2fc1168741052a 0x1a2c11d80830056 0x1bbc0ee86eb0dc6 0x1d3c61b88248477)) (q (w 0xe0640287b10452 0x23840af8fc71606 0x235c46a88df1086 0x45c11d88631166) (w 0x1a4375858d0102 0xa4c88b40818dde 0x28143bf83bb1856 0x22b208bc749130a))))) (q (q (q (q (w 0x45c7448d5b0c32 0x1bbc37587170b1a 0x1b8c5348a351d0e 0x1f4c2e2423b83ba) (w 0x2aa42a5841f8526 0x8ec1148cad1bba 0x1b8c5348a351d0e 0x8ee00586ef03ba)) (q (w 0x1a1416683290575 0x152c2e28b6f0fa6 0x2c2ea822b1bba 0x293411d89c88863) (w 0x1bac37187170862 0x1dfc368423b8dde 0x3a243a489850fda 0x1b8c38b8a69146a))) (q (q (w 0xca46c18dfc8863 0x8b409a80c30ac2 0x2c00187170456 0x2934218829a8c33) (w 0x163411d80830c32 0x17c459a81dd0dde 0x175437586e30e2e 0x158486086da8477)) (q (w 0xa6e5b584610d1e 0x375c14d823b11c9 0xc37780690dc6 0x3d7a11dc0810016) (w 0x1e0420c838f011a 0x4742ae8527075a 0x29a47438117203e 0x149c1d687808537)))) (q (q (q (w 0x8a46568ddd0832 0x1c5c53482370536 0x3a1c37781dd0dc6 0x2ac214dc6eb0ed2) (w 0x10c652c83ad0aea 0x1dd43d087eb0689 0x1fea1a2c3bb0ef2 0xd141f08849011a)) (q (w 0xa4c21887491d12 0x149c2a585c50fa6 0x2934115822d1bba 0x1bbc371858d0536) (w 0x1da4743800b03ba 0x149c6ee429b8dd6 0x1d24115843108c3 0x20c11b8e89149a))) (q (q (w 0x16343b48e870536 0x2c0ee86eb0dc6 0xd1211bc6e31392 0x15842938d83157a) (w 0x407c456811d0aba 0x1da474381171ab6 0x107c1a2411794d2 0x8a46ee85270a96)) (q (w 0x29a414a90e3022e 0x1b8c38b868b0b1a 0x8dc00586ef03ba 0x45e37587691d0e) (w 0x3a246fe8d5b1159 0x1b5c6c18749084a 0x1a3c2b084310db6 0x8b46ee81350a4e)))))) (q (q (q (q (q (w 0x77437187170456 0x1da4743800b0006 0x20c08b429b8dd6 0x163414d8741052a) (w 0x77437586e30d16 0x8a441d4117846e 0x3f1c593881b0246 0x250c42d897b0902)) (q (w 0x21f446789751262 0x1bac371858d022e 0x57c1c0411783ba 0x210c4708fc71736) (w 0x235c46a88df11ce 0x8ec08b88631166 0x1bbc37586e30102 0x78c3fd408180d2))) (q (q (w 0x20488c411783da 0x25aa040c6e31bae 0x17c459a8cbf0c1e 0x1bac37187170baa) (w 0x3a8c46142378102 0x176c14ac50f0477 0x8de04085b1046e 0x21e43fe90c710c9)) (q (w 0x256214dc86b10ee 0xd1649b89251d36 0x23b41c783191315 0xe067cf892b1016) (w 0x120420fc6c312e5 0x25045268b272192 0x1d9c76f43818702 0x356c8078e3b0e96)))) (q (q (q (w 0xea41408431915a 0x11bc36f86d70d56 0x186637786eb0e2e 0x2b8c0138aa50861) (w 0x156429d81350006 0xd1465f83810c32 0x1b8c38b858d023a 0x88c14d821f0dde)) (q (w 0x8dc0ee8081044a 0x32fa14dc6eb00d2 0x25ac76d86d708de 0xa6c2ae85610d1e) (w 0x5a42ba429b8102 0xe0611d8cbe868b 0x20414d85db1a62 0x88c5d3881a8537))) (q (q (w 0x23440d443183ba 0x176c272826b098a 0x15dc3d6879b0862 0x250c4bd848102d2) (w 0x258c43e89751262 0x1b8c2c682370536 0x1a404085b10dd6 0xd12034c6ef075e)) (q (w 0x8de4c780818f56 0x4742938a351282 0x11bc6a0860f0ab2 0x17542f88b35197e) (w 0x379a14dc58d03ba 0x5a4240808d1b16 0x249443989591022 0x1394287851b126e))))) (q (q (q (q (w 0x10c414d85da8863 0x39fa14dc5b10b1a 0x159418f87e106ba 0x91450788ad0ace) (w 0xe2c3428a8f0602 0x1b6c25084b30972 0x30e42a5868f0b7a 0xe5c49790e30c22)) (q (w 0x247c476882b07b6 0x163449089231206 0x1a437187170d16 0x15a452745d58cea) (w 0x15a6615878513e2 0x1064180877b0f01 0x29341ed8cad0ad2 0x20d41ed83968ad3))) (q (q (w 0x18664a488f912e6 0x15a637187170ad1 0x1ec43c38c2b1abd 0x32c2368c4810ae2) (w 0x23e440a875589da 0x1e8e368877b9292 0x1f4e45e86c91271 0x12e434283010f46)) (q (w 0x2096293854b0b7a 0x2cd42b4860f16d6 0x1bac38b858d0be2 0x82c10385d50412) (w 0x77437180690b82 0x236e2918fd88ad3 0x1a42e082090ad2 0x149c81c45698dc6)))) (q (q (q (w 0x4b45ed877f03aa 0xf6c1c785d50832 0x247c40588ed040a 0x1a42b4858d1242) (w 0x5bc7c88ca8871f 0x7640ea853b0056 0x1a122eac12d17b6 0x1ec43208787153a)) (q (w 0xf6c38b85710e62 0x27fc4cc84c8925f 0x2ee43b649578f2e 0xf6c38b877f0fd6) (w 0x149c45389568edb 0x1204656892f0eda 0x175430c8a4d1282 0x17042c6838f0bab))) (q (q (w 0x1a437186eb0ad2 0x7646518aa4871f 0x95419d8d9d20ce 0xcec5f083a88677) (w 0x16f436d84b90d0a 0x30e429d854b0d1e 0x1bbc1c786110c1e 0x2cd42b480690b82)) (q (w 0x1bac37187170be2 0x40ac36188028677 0x1ec451189c3011e 0x231a1c7c4810ae2) (w 0xe3c4a0441f883e 0x149c1c7ca1f083e 0x107e375858d1872 0xe7476086c91c2d)))))))))) (q (q (q (q (q (q (w 0x107c61c868f0db6 0xc0419a8329115a 0xcec53086630d0a 0x2cd42b480690b82) (w 0x1bac37187170be2 0x1bac2ea8a1e8677 0x298419c90b4883f 0x186614e83828bab)) (q (w 0x229e49488ed1176 0x1f044468481125d 0xc0445688a7110e 0xafc1c586851996) (w 0x16f45ac86db0972 0x149c29d854b0d1e 0x1e4c2ea841f1872 0x16342f88b350676))) (q (q (w 0x170437786eb0e2e 0x15a487e86e300d2 0x157409890a28677 0x16f4291854b0f26) (w 0x15a487e833b0966 0xcee37180690b82 0x1e5c4ff8bd91b75 0x7742e7441f8902)) (q (w 0x240410285ce8ad3 0x29c4458492f92a2 0x29843318f690602 0x107c3da8569125e) (w 0x1c5c2c6881b1c46 0x25d44a886750b82 0x24722b4c9431262 0x22c63c990fd21b2)))) (q (q (q (w 0x1bac19d85690412 0x1b8c03485c10dde 0x35844128c388677 0x15a62c685f1166a) (w 0x1b8c0ee86eb0e2e 0x394411b482580d2 0x22ea497c91f0b1a 0x21ac415892f0246)) (q (w 0x1c5c2f88b350676 0x21ba497c6eb0dc6 0x25244178e91192a 0x2df46bb4957917e) (w 0x2f4440a49738902 0x1d3c4ff897310ee 0x255c7d287bf0f6a 0x225436d49579282))) (q (q (w 0x30e42a5868f0b7a 0x1c5c2f88b3500d2 0x24bc4ab86eb0dc6 0x16340ee8825043a) (w 0x1a446d833b0b82 0x15a2412c6eb0dc6 0xcec4e2871711b6 0x15a637586e300d2)) (q (w 0x24a448f8ec71015 0x3af244ac92110d6 0x380c73d8fed053a 0x255a497c3350602) (w 0xfec781842b073a 0x22546ad8a61125e 0x24be1808329115a 0x400c4178ebb10dd))))) (q (q (q (q (w 0x25ce75f8eb092af 0xcd44ab8f031c06 0x29843318685125e 0x17042c688250ad2) (w 0x1c5c03488db0676 0x3f322b4c6eb0dc6 0x206c240808d1f66 0x21f44ba89311286)) (q (w 0x1b8c2c6856912a2 0x15a619d80690dd6 0x209646386c912c9 0xc0441286d10fa5) (w 0x152c2de84b90d0a 0x35842c68c390a4e 0x1c5c2f88b3500d2 0x16f2368c6eb0dc6))) (q (q (w 0x14662598519192e 0x1a437185690da2 0x236e84289208da3 0x24be52781f11499) (w 0x25964a481f111f1 0x35da4bcc1f111dd 0xd14477492f925e 0x1d944cd8a590eda)) (q (w 0x22b46bb80991dbe 0xe2c34283010656 0x1a3c2de86db0972 0x24bc61c85270a96) (w 0x1c5c2c685f1166a 0x236c37185690dd6 0x1b46034833b0da2 0x1b423b6c1690f31)))) (q (q (q (w 0x15a403486e30a32 0x12cc87888908a33 0x394c0068bef107e 0xa342ea8011000e) (w 0x38ac57f86631b36 0xce46718bfb0442 0x1b4637586e30e2e 0x13942de832b1111)) (q (w 0x3cdc2e7854b115a 0x4743a787b50aba 0x2df459387b113fe 0x250c480848103e2) (w 0x254443e89751262 0xcec2b486d10a32 0x170437587170b1a 0x20aa19dc6e300d2))) (q (q (w 0x3bd41c6880b21a6 0x22b43c389f10832 0x401c13487f50fe6 0x247c47688bb07b6) (w 0x248c48189291256 0x38e465b45199242 0x15a6478894b101e 0x2b2c368c41f16e9)) (q (w 0xc643bd45698ad2 0x15a447c896f102a 0x23bc5658cb68ad3 0x24cc49d880d127a) (w 0x107c3da45698ad2 0x223c3e084eb1bc2 0x1e4c87e888d0f1e 0x146628c85690412)))))) (q (q (q (q (q (w 0x248447682051015 0xf6c71c90da8ad3 0x23c44a58949101e 0x81456988168ef7) (w 0x28dc400479987b6 0x23ec4438ad902de 0x7743ea87eb0f32 0x203410288ee8f33)) (q (w 0x43f420f87989123 0x81440a479983ba 0x22443cc88f9125f 0x15a62b4877b1596) (w 0xf6c3bdc41f1fc5 0x221c44787c109d6 0x1e4c445888d0f1e 0x14640ee90fd0ad2))) (q (q (w 0x1704375858d21b2 0x146603486e30676 0xd7c1bf80f1069d 0x263c1dc82790626) (w 0x1d3c3978c2b0832 0xf6c80387f50f0e 0x24ac48f88ed02d2 0x2b4a2b4c86b1246)) (q (w 0x21bc1ed8b7d1212 0x252c49989491d22 0x30a447d479991e2 0x2df43d8837f0f0e) (w 0x13ac43c88c91d36 0x25024c5c4810da2 0x37844ccc64315da 0x262c526c93d09d6)))) (q (q (q (w 0x4745e783ac9317 0x13ac6f08c0b0f6e 0x23e44b7816907b6 0x15a44c588771276) (w 0x1bac3cc86e30d16 0x21e4275877a8ad3 0x1aea3bdc3db03e2 0x9ec23183dd0bf2)) (q (w 0x189c2e58ad30586 0x1ed43f58ad9179a 0x27fc3b68a791586 0x2df427586430f5a) (w 0x1dec43288fb110a 0x25e4436427b8902 0x9ec4b288768b97 0x1e642b488db0b96))) (q (q (w 0xcec375858d0a32 0x22c443e427b80d2 0x77410281f11036 0x25ec48084eb0da2) (w 0x25444ba89311286 0x1704375858d04f6 0x9ee19d86e300d2 0x22b40418fdd1591)) (q (w 0x1e4c51b8e351596 0x24a4495888b02de 0x20c82345199242 0x38d44078569915a) (w 0x223c0b78793146e 0x2b2a35dc94b1292 0x24f23b6c4eb20de 0x1dee2e786d11332))))) (q (q (q (w 0x22b4041830f1dbd 0x1e4c51b8e35102a 0x1dec4b787c102de 0x1db42e787bf1446) (w 0x82c87e85190d76 0xd123bdc6eb21b2 0x1ed42ae89ff0a4e 0x129c458c5cf023a)) (q (w 0x262e1fd877692f3 0x189c0418b231159 0x2b0c40789bd1e6e 0x1ec43d68ba70e9e) (w 0x21bc3218b7d02d2 0x252c49989491d22 0x12ec19380e49333 0x3cdc2de8083115a))) (q (w 0x15743a7854b137a 0x3a6c5be811d0f62 0x13ac56588790442 0x1634368848109ca) (w 0x29362c68a4d0b82 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1683603422718953213516427619811334),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,411078048925814595148352666896638757109794),(16,114910240563337),(21,1171591),(22,752189109372567687),(26,3122240455364105195389349438561857214248787978),(27,869296994677686418),(31,7416311777694326096007),(36,435805674616520401644369838214),(38,2535548817783202240660741470543901),(52,75869061311869230379548866),(62,774704907479539853),(64,10588845479508283187231),(77,1582191371073917348503010435743750),(82,788223404620783751),(84,788217356233130129),(92,8781582520977380917383),(97,927837191354318991),(98,132505044336841),(104,932341339932188702),(122,52174511276858908223245567086349860904),(123,864776900026572833),(125,64079857652130375701569672),(134,703177750965524787600633831443),(139,702640711069343775),(147,716156463526002742),(158,16040878255),(159,2028404386284037923462673126735878),(176,9187564047075276095689),(181,136905506619573),(182,34714232176000836032636528504545024316930510831648),(192,75566497788542398319812755),(199,981886983952629915),(200,8412728724089973891266),(283,27808651527885493341773846),(284,194621209362531),(285,229),(286,873792345753075846),(287,873796743799586950),(288,124804368777350),(290,11419319741546961422224856298497859665496098856992),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(301,107214464712872),(302,5050775606442694630595751628365863),(303,5111523784332404990503234255970333),(304,2089335797133173826439968242941962),(307,2535581007247682056356713288040480),(308,20771479611373918284407259527203119136),(309,8412728724089973784721),(310,11678318759),(311,11275657350),(312,11678310534),(315,1621361843598065703),(317,621519350119245265282830696507),(318,16616688727486171559200521059907477510),(319,1071952929991499918),(320,8781704123665549222057),(330,1085491219483205826),(333,2810221966765849816100599778905817764794179643),(337,163425616307353245215308726278),(338,2150183021712667094620374800023562),(339,10994736881380184383498),(346,9298240006266692165771),(348,837765199746654346),(349,1053944579064430763),(350,1053937981860438154),(351,1053944578930204810),(365,62871116281949232206848142),(370,1059696320886729280101571313679),(375,71335294263840300300902575),(376,8818385942080457679023),(400,869295894897696928),(401,1071953480082710663),(411,8892357563211104788625),(413,621519350857128545627969962043),(416,1080969475564880016),(417,864792845361750168),(418,12765561280206010277919),(420,58337054090517623562469515),(421,8412728722437417648273),(422,11585073225236054728730),(423,282280554095039643588122443794),(424,11289920815357093109778),(428,102266662445202),(429,6936818043812565958802),(435,517249969341432039186687935647780430217282),(436,6936818046562083356826),(442,121508719665298),(443,9224466535821725835442),(444,1053963823470985419),(448,1013431425616593053),(449,37781330205429361757511722),(455,41210814492983768672109845262012645423),(456,1116998270905221177),(459,4464548965583463874585),(470,69291121041790809157195973726378098714),(471,1523770),(472,136351858401432),(474,109411771653769707727052827),(482,75868876682280212182196390),(484,8781492448434473623694),(485,6936818043812565958807),(491,11806208973589042167833),(517,596759038655833440422230089894),(518,1139547611231699122),(522,2609483948682194319512200457959218501728329754),(527,15237492540627860717647),(536,328071086194743354327509935555068635611195),(537,62870046285209169762017416),(538,34458075586179676921987090),(539,1917155),(540,130855844044995),(544,139104932987093),(546,76171182131326297667141807),(547,1135044561695826115),(550,1135044011537080521),(556,252561531298705554139634548742),(560,86871620337747),(572,7674750867052342616200),(579,56825306493165181198278795),(587,1053962173398221003),(588,981897982156300426),(589,75566497788544600430035082),(590,1053962173263995018),(591,1053962173398212746),(595,309514329630138465305336471574),(599,5111786262684194522481567974113414),(603,435806883542358030672054009992),(615,114912857866383),(618,75565944332148403531309199),(640,8412670175645416308881),(647,8892357587952331268290),(648,626473226450018471840713294012),(649,8892357580805304238225),(652,2676407965341675229930957762350898180856070203),(656,1080987069898670224),(657,1008923428546789520),(661,1522279351851835410),(670,1094495119531794579),(671,1089990970819895442),(676,58337496888945382551404692),(682,1139544310682984601),(687,945869184868466822),(692,430846357381558542672345915409),(693,297135835857880420980431011864),(697,240188176272891670371462545434),(700,264946674495093971136369180698),(701,1013430326843277515),(703,619036820284448719183235235996),(706,8117553796212875042955),(719,133605764063437),(722,9335079443522806939842),(723,8412710713539151020189),(724,76472970792326687528386754),(725,623997346519066714172261376202),(736,1135030266232520860),(737,133605428519066),(741,8043645194133748531233),(745,626473226745148367570164220060),(746,41875570517269519063728295760819888273),(751,1126033504149856307),(752,14295441555),(753,1058466873409683663),(754,1982691),(755,711649014735487006),(760,132507124932816),(774,13282196222757367775272),(778,136355549880520),(779,131957033337000),(780,37782879758955350617096239),(781,1117024664621293736),(784,7708172341677700124820318760296474),(796,623994324130717173461563048106),(804,2535581007851665260734022372622370),(805,72542670448848202592682128),(806,72845455256526777952116878),(807,626470506330048875623198916802),(815,1135039063399415980),(816,1080994218401956012),(817,1135037413930541228),(818,1135039063399170220),(838,940939013525403965817992208413),(841,16443531443),(843,1121529913650340019),(850,13724918087124272185396),(854,76473524289237686672859340),(858,136903493353653),(859,5132063721132225743661129644015788),(860,139104932765880),(861,2676407965340742236612704838148410976024256571),(862,1135043461982617780),(871,37783396411922745173442592),(872,32342344757422828942909472),(873,932347937874485393),(880,125907034644600),(897,8458074324795364698291946002014234),(902,626472924218563573681246240962),(903,626471413319574983329378107560),(909,14351864145614343323654),(910,37783101309053563100954672),(911,14499438098204019736582),(912,16778911919),(913,14315123789751604543522),(914,14942159955973048975366),(915,15089733908562725388294),(916,15089887040847405711394),(917,3023169),(918,3514655),(919,3547451),(920,37782916774058281973399612),(921,3350797),(922,837768498281513018),(923,111526358554691710335696904),(924,3547409),(926,3547417),(927,136905506594969),(928,5111761502069282085085689812615227),(929,3514653),(930,3547421),(931,3121439),(934,139104933011640),(935,3547423),(936,14499591230488700059682),(937,37782916796570231252451357),(938,2535541388330057441329611268161553),(939,878975210514106519097813827618),(940,788217906391629969),(941,139104395681967),(942,14942313105852063088706),(943,616566986126356214876518875309),(945,19647258394225192691089440),(947,3481903),(948,4868357726708844398926162876129310),(949,34155991687194967395319822),(950,4868288384233180743340472626978895),(952,3383607),(954,3383611),(955,1121502422705283232),(957,22930016802878456050090288201075043627884435955744),(958,80273610948710),(963,3547457),(964,76473745596118974592286888),(965,86744375574962615928217629),(966,589322330480304826479157575814),(967,1080944184179867760),(968,15052993570294320398402),(969,87421711687819),(970,1013416029702013078),(971,3383631),(972,326709956706777189055988631770224998973499),(973,3481935),(974,24181431311148993462222862),(976,3514715),(977,2609492113133236943756667484653500226481815584),(979,87971601793177),(980,2842945),(981,2842911),(983,986403780672577675),(985,702641815480746012),(989,3023201),(990,1116972981198831736),(992,1053922586415644778),(995,75264524673636264870224048),(996,34156139382775536758947882),(997,3416427),(998,2974043),(1000,517249969260297448407461202620828797698114),(1001,1785946),(1004,6862972516324592582815),(1005,32342381650910976496230442),(1008,297140974714950986839901093940),(1010,123709018448075),(1011,11585118278274758623261),(1012,14094327955),(1014,3416445),(1015,16980533486),(1019,3383659),(1023,113263121064079),(1024,864786795631353905),(1040,684627416971264024),(1042,1917034),(1052,10551893420373096783894),(1055,1026919683100868776),(1067,8929061886975671803965),(1071,11806208973589243494429),(1088,56523185741240115067994166),(1089,837749804301860922),(1091,864771402066083904),(1092,8892402621749313249456),(1093,927821796849270862),(1094,981864992377716826),(1095,1008886590141939808),(1096,8043645186437167136801),(1098,38884462676264129894566962479476637743),(1100,1053937981860438171),(1102,75566497644411818020651146),(1103,63145348132532910933258546447611813970),(1104,34156139261156903793066016),(1105,1135006073687965820),(1107,579418205149380839198089936943),(1108,8818327372738400362545),(1109,8264925050529462878257),(1110,1425454),(1111,1080959577744744497),(1112,240188176272882651624517132311),(1129,68917073748282960456048834),(1133,8265069192108837552161),(1137,19647110820264355939139598),(1138,16644522042),(1150,133053792706624),(1151,131405532422278),(1154,137455262802130),(1156,3121499),(1157,9335079445721024839840),(1158,1562766664964194318),(1162,1126033512673812693),(1163,76171551124784806201032882),(1164,24181431311140196295327758),(1165,8634085152673193787467),(1166,1134987379708313724),(1174,16242032718),(1175,8633724803123037872161),(1183,16242131034),(1184,16644784218),(1195,1008893188151312417),(1198,1080962878159519856),(1200,106115288629401),(1202,8634085138372831223839),(1204,1982519),(1205,248),(1208,16242262122),(1209,4543737650481146651058823999266847),(1211,16242311280),(1212,309514329667081504595340689439),(1214,2031858),(1215,5111761502066994175337067939487770),(1216,16309248198),(1217,11142049619144025038865),(1218,3383583),(1219,2629919),(1220,1445673074652561430),(1221,1121502422235349149),(1222,1292568831210160160),(1223,10551947470165694996502),(1224,6420237140058287759494),(1225,1058459725644046478),(1226,1058459725644292241),(1227,1292568830941724704),(1228,179611063641568765224262679888927860599409597714227232),(1229,3383599),(1230,309514329630174494103362068497),(1231,279803768724178316658479456278),(1232,1080943082252017745),(1233,1085473625619144864),(1234,71939720325196013834436806),(1235,133605428519114),(1236,130855844044935),(1237,623994626362167563072124059817),(1238,68916594069877852527411339),(1239,1126033512673271955),(1240,1126003273486254123),(1241,3023151),(1242,11806425149669892284448),(1243,14206428078128464511811598),(1244,12987016787981636935697),(1245,13288808583),(1246,10551947470165694996494),(1247,86441775180659589822799886),(1248,121),(1249,11142315338119512449038),(1250,1008911880251637793),(1251,8965991420966902775942),(1252,16913465468),(1253,14027399318),(1254,596759038434490537482842063042),(1255,14508844018487257410519054),(1256,102266997989522),(1257,1445688469694529562),(1258,309514328670813196232205615135),(1259,1013416029701955726),(1260,9335178538109382574258),(1261,15772377263),(1262,19647258394216945615552526),(1263,7084400972808057208860),(1264,3121505),(1265,132506252337312),(1266,87971601784974),(1267,932341340871843994),(1268,76168193357941247314985006),(1269,5866722219609307922478),(1270,1292586425543950368),(1271,720663361822556296),(1272,3514721),(1273,279803768724178326555694850080),(1274,1445708812874547232),(1275,1085473625417785504),(1276,132506252288160),(1277,31738103154494604124217358),(1278,3121473),(1279,3383643),(1280,279806791223248854758038175773),(1281,1562782060006162458),(1282,3416379),(1283,2580767),(1284,9335079445721964413122),(1285,9298240007366338158752),(1286,9335178522163108225184),(1287,309514329630174497402702397472),(1288,139103322202272),(1289,1445681871819423758),(1290,106113543651481),(1291,75566497793053148128592076),(1292,1414228693312036890),(1293,139105000005852),(1294,1076484020094230688),(1295,16644685902),(1296,80273610948662),(1297,3547439),(1298,869290946961080477),(1299,1139516820342284448),(1300,9187491964736656015496),(1301,1121529910227468455),(1302,932333094467485835),(1303,932347937941610635),(1304,8781582520977380950175),(1305,139105000005820),(1306,16644292638),(1307,788217906391629963),(1308,720663361889706131),(1309,842261101920067731),(1310,1126033512875180210),(1311,9335178507319298637978),(1312,1589797059895279630),(1313,842260551895662682),(1314,842269348257251467),(1315,1597590),(1316,1062978718233223343),(1317,932341340804694166),(1318,188590712277526689735514727992500641198564460181544992),(1319,16644833376),(1320,1085473625686343855),(1321,1076488417939357864),(1322,120407261962387),(1323,34155733468823776722681870),(1324,3416411),(1325,1071971074416648334),(1326,139104933011688),(1327,2744607),(1328,1085473624679514269),(1329,8154330176473512747144),(1330,5111783787106199801156788100366530),(1331,9224362949183415115915),(1332,1134992872366907451),(1333,837755299443515453),(1334,121508115734677),(1335,14508844000472858901004302),(1336,41875428490876228158322461255531888687),(1337,623996742093050394451981467816),(1338,837756402579324955),(1339,16711983288),(1340,3481969),(1341,1135030266030686301),(1342,9224444022772263788717),(1343,1135039063399211180),(1344,94905289007684416478355482),(1345,11806208971939372072977),(1346,19647110820272602746191886),(1347,716158662750707862),(1348,87421711761561),(1349,7084382987553988771984),(1350,7637699726526800527495),(1351,37783211921949166198521888),(1352,1445724207648047164),(1353,1135037413930401964),(1354,19647258443769736931311642),(1355,9150454358654194024600),(1356,75262421235841874316984368),(1357,2170465435547780508135207559380998),(1359,11142315338119445266446),(1360,19647258394225192691040270),(1361,8781587041617827709063),(1362,71939720181062681064751242),(1363,9298167940976341516444),(1365,76171218835662161023672476),(1366,9224362949183414952095),(1367,8892357580805304344770),(1370,932333094467477639),(1371,1058466322848465038),(1372,8264857500385557954656),(1373,9224444022773874024587),(1375,76171514199768713148104873),(1376,115462009725075),(1377,3481963),(1378,75566645218362758362513550),(1379,109411771653779054783848495),(1381,1080977169931051089),(1382,137453651910810),(1383,132506252443855),(1385,14020088508102268911676),(1386,13893181590),(1387,133605361270938),(1388,13577366650333239574576),(1389,8412728729038447247554),(1390,7084252354570109820987),(1391,133605831172277),(1392,11208409223),(1393,1368199),(1394,120407194755214),(1396,115462613680263),(1397,1026942225236975816),(1398,106696890622551815101317200),(1399,16710967353),(1400,864792845294567576),(1401,1121530463741837512),(1402,136901547139241),(1404,1715930838837313578),(1405,932356186829086879),(1407,106115020226720),(1408,4219236424356049666835867795292294),(1409,104576031414278396255133725),(1410,720663361889640587),(1411,15101173920),(1412,9224241334398806737050),(1413,106115221528736),(1414,136905573867689),(1415,1013397337668722827),(1416,986376289995956366),(1417,16309248150),(1418,1292583126337929242),(1419,1094498968963555482),(1420,1013412731167121555),(1421,1058466322915647686),(1422,16712106153),(1423,648548036309671951),(1424,783705503623798799),(1426,1126020317460406426),(1427,27808651491856696322809878),(1428,18136064199188913963876366),(1429,309504657042854804172140847118),(1430,76171551124784806201295058),(1431,11806479192865420607517),(1432,13356005721448725102666),(1433,869298094524833945),(1434,623994626362167588914137374928),(1435,10551803340134145040406),(1436,16309403835),(1437,711654513233231905),(1438,1139544862452711644),(1439,70427603630808318149271692),(1440,12765709902292852490266),(1441,932341341542793350),(1442,1071971074416271499),(1443,29319845736440270149648410),(1444,716156463458951310),(1445,1589814654229102662),(1446,34156139369260889183739936),(1447,869295894494970001),(1448,1139516820946149533),(1449,16309403883),(1450,16309379279),(1451,16779141327),(1452,75264524673627466696597649),(1453,1121530463809020113),(1454,1589839395724034140),(1455,1720455),(1456,1071971074416656519),(1457,1071972173928284295),(1458,76473782561672416254984396),(1459,1013416031648391321),(1460,139104932995265),(1461,115462546981058),(1462,111225344855148633803726895),(1464,37783212016548400826384464),(1465,1139547611231781084),(1467,94904624852840169098043423),(1468,62870046267194771252543623),(1469,131957033336999),(1470,12765561280205473407007),(1471,114363102257291),(1472,123708817023135),(1473,16309428459),(1474,29319845686895725909377038),(1475,3579082724901046706193),(1476,16779190507),(1477,9224241334399142174874),(1478,1418702609883824188),(1479,123617277192009961460531234),(1480,10551893412126692425745),(1481,96718234826095207838384153),(1482,4612172457219889520669),(1483,8117288055794293702795),(1484,869291496716894365),(1485,104576695564619044209549341),(1486,1914091971287842864),(1487,38884340828257813667862648739894386702),(1488,8458383848191200402402953375744026),(1489,68626466488985379665682959290887020570),(1490,981886983818403975),(1491,34155069322960886986653713),(1493,869290946088542269),(1494,106113609998385),(1495,74054491540395679445123098),(1496,16779190479),(1497,96718677547952975860965401),(1498,309519165923766794971811274812),(1499,27808651527870649867649046),(1501,309520072064724675183499501597),(1502,1860037229746470938),(1503,60147454136610015368790030),(1504,136904768422005),(1505,1622039),(1506,71938244396500788295458962),(1507,13318999627365622546498),(1508,87971601719431),(1509,123705729687694),(1513,16711614581),(1514,14020646961052125724729),(1515,12765709898993713274909),(1517,14094164121),(1518,9335079443521531822237),(1519,1558361475721683018),(1521,8597011493599558443158),(1522,11806353092076122865689),(1523,14020088509751939129436),(1524,133055538430150),(1525,16175161531),(1526,1085473625686147217),(1528,13288857753),(1529,720663361889706126),(1530,139104530219221),(1531,8412584596254762442891),(1532,1085473625417654417),(1534,62871706699349633019265160),(1535,37783211944481459865616416),(1536,9224457533571481575594),(1537,1094503916765421707),(1538,1139516821147566234),(1539,1135043461982617789),(1540,9224462010780681977995),(1541,29319845686869884500394006),(1542,9224286370395415986315),(1543,9224218816400803995787),(1544,1058449279075721355),(1545,1058452027854921882),(1546,1089990970819879113),(1547,133055538405577),(1548,1558296054712188951),(1549,1126020867819782219),(1550,10588994098295986184221),(1551,2434178864865468816020628893401122),(1552,1441253589946695712),(1553,1121502421899804825),(1554,1121502422705111193),(1555,136904768495769),(1556,11806479192865622130720),(1557,11806479192865622065184),(1558,139104932921557),(1559,16980467887),(1560,73450582456301171074187318),(1561,1126031863943119022),(1562,34155991763780352531103776),(1563,10551785325185745502233),(1564,128107199185090),(1565,41543202663665025700566356593236000907),(1566,1121529911972421813),(1567,5132066197314388150353245138157755),(1568,1085473625619234989),(1569,720663362091032723),(1570,932333094467485841),(1571,16980467919),(1572,41543202663664420536603706685876592778),(1573,70729798237268070836060294),(1574,9039931532844889342146),(1575,76473745672681269380055234),(1576,1139544861915488429),(1577,136905573933257),(1578,15772377295),(1579,1071971074416402571),(1580,8265136760399987286172),(1581,282280554205729115229634494482),(1582,1071970520297775179),(1583,1657421977235587176),(1584,1139516820946133137),(1585,1121502422705086617),(1586,1558327940617035802),(1587,8855509140198896779432),(1588,8781708639361280761995),(1589,9224493566767822184658),(1590,1126036812349587669),(1591,16308682899),(1592,102266997989527),(1593,8892402627796627038377),(1594,8781582533071002132619),(1595,103916332540050),(1596,869298093987979421),(1597,2312442302471184555697872650256401),(1598,1094477525197996179),(1599,1126033512672960563),(1600,136903225057464),(1601,34155991763780352463994912),(1602,8412728724089839567008),(1603,133604555956371),(1604,619043469044415206315850285190),(1605,720660062952120456),(1606,8412728728488221728962),(1607,14094557385),(1608,133605361311945),(1609,139104932528309),(1611,995412629463302338),(1612,9335178534809304006837),(1613,136904768495785),(1614,76473782561672416254722225),(1615,1121523863249158325),(1616,12765561280206010277917),(1618,87421510336647),(1619,13892763783),(1620,716158662817660982),(1621,702630265709109302),(1622,136349642924089),(1623,9224430485583491883162),(1624,309514329630138468605683433504),(1625,309517654212968340240143351840),(1626,9224430485583491711115),(1627,309519165923712737481087778833),(1628,114859759342597481028821024),(1629,37781330205425513064038426),(1630,122407096840658888262115334),(1631,8412728729037172129949),(1632,8412728721890346549405),(1633,122105197422654854925770786),(1634,9224223320000834125978),(1635,1126002723327918234),(1636,98967590600758),(1637,1085463728873529489),(1638,5111523776171343925250159546908719),(1639,8781582535272575656075),(1640,9003105606938620502163),(1641,1013412731167154318),(1642,589330188904001239532652576906),(1643,1589821252104241226),(1644,29319845736440270149992480),(1645,842260551895662646),(1646,869291496448450713),(1647,869287647553724561),(1648,869298094323531929),(1649,106114483200145),(1650,1094478076094660755),(1651,869295895300268189),(1652,869298643206905910),(1653,15637733510),(1654,932325396946477110),(1655,1121529913046163637),(1656,87971601760391),(1657,869295894964723857),(1658,869298644482064438),(1659,1126003273486385299),(1660,8892402629995650326701),(1661,71938761044935444219871286),(1662,869296444452053046),(1663,10551947455322220896270),(1664,1008893188419747873),(1665,936862535503716487),(1666,1071971074416189575),(1668,75565944273620302556299423),(1669,8265082710607321956496),(1670,19647258443765338347929626),(1671,9298023808193931870364),(1672,9298023808193931911324),(1673,873796744135131270),(1674,1080994218401956011),(1675,9224466535823135162514),(1676,71939720181062681064857742),(1677,14020088509751536091181),(1678,133605831172274),(1679,37783211921949165929889821),(1680,16616688737389691836617105506075492358),(1681,1094498968963334290),(1683,113812541137055),(1684,13892837511),(1685,9150454358653925695640),(1686,981872140075745370),(1687,8043465016613079097377),(1689,11806208973588706598929),(1690,73148092629886893682802834),(1691,102815075917971),(1692,5866749245605387747352),(1693,986376289995858059),(1694,594283158208386356740013293710),(1695,8781587041621451587723),(1696,15638012054),(1697,16175194339),(1698,16779190499),(1699,1121530460318736536),(1700,8744666513181148037259),(1701,32340979549720044529565710),(1702,986391685037899935),(1703,96718677547955175890878481),(1704,123151745146919),(1705,68917073748277462763585693),(1706,68917073748276362379264157),(1707,1121528814205788361),(1708,1139547611231772898),(1709,927828394320977935),(1710,12885745728),(1711,1572928),(1712,1687630),(1713,1835104),(1714,1121530463943221474),(1715,34155991790794801254899726),(1716,1966192),(1717,1013423729169260689),(1718,134156727894235),(1719,842261101920100502),(1720,12987070831177165439005),(1721,160949132097932079029763121166),(1722,1121530461661241528),(1723,1294366),(1725,1089970077414260850),(1726,2064508),(1727,76170628652456088264343707),(1728,8412584591307564245127),(1729,15637995687),(1730,986391134678106271),(1731,986376289995923603),(1732,6494042137350315819142),(1734,27808651518889292021841934),(1735,71939498793112749145948328),(1736,9224218816400468467851),(1737,16309379247),(1738,810742502202261534),(1739,864790096045736000),(1740,1085464278964977830),(1741,76171219038350535755694252),(1743,58035339139943329654644769),(1744,1126002723596443818),(1745,8892393620597372297385),(1746,87421443252359),(1747,986391134476787871),(1748,833262149740863630),(1749,1134992874514653275),(1750,8264857502583775559738),(1751,9003105614084372316335),(1752,66800715464475091397607563),(1753,596759038582136557562832109744),(1754,13023838208638473871374),(1756,8781483441785578799263),(1757,12322906976431257542726),(1758,12322906976431257542670),(1759,87971601817747),(1760,6826088037025628405894),(1761,96217939001479),(1762,9187505475537685807239),(1763,9298253511567613362332),(1764,869297544769216672),(1765,9298172442926768193692),(1766,1139547611231781052),(1767,76473561182725831608721580),(1768,55617118610871343442477204),(1769,7195099482442733838508),(1770,75566645434563579969233071),(1771,1135028616763613340),(1772,1121502421899878560),(1773,76473782561672416254722220),(1774,115459325362322),(1775,9224430503728185057419),(1776,12987016787981905813536),(1777,8892357587952868163778),(1778,139104932765865),(1779,12765628834750780792858),(1780,3579078221848289452046),(1781,8929206032956583952584),(1782,11585037196439035723823),(1783,13355929156955920621615),(1784,2842927),(1785,1121502422637977753),(1786,1085495067505451184),(1787,1126033512672682035),(1788,10403102867),(1789,34155991763780350383489041),(1790,1071953480082833547),(1791,941344690761965702),(1792,7121294485151041167390),(1793,8892199937224012447774),(1794,9187347845151808798750),(1796,589318098059168901528709841030),(1797,7121168379410651947062),(1798,9187532497135450030186),(1799,136903292166328),(1800,619028659481759488027248484486),(1801,123708950970513),(1802,896308694488260742),(1803,1085473625149415478),(1804,1080977166776803382),(1805,869293696008462390),(1806,123709756276893),(1807,4624946526731039330177480918401192),(1808,927828388281180175),(1810,71939831077705953421156518),(1811,8264843959342521901081),(1812,981899631557959818),(1813,132507124932784),(1814,113263120662662),(1815,309519165923789313519502458912),(1816,7084252339176946802713),(1817,7121168378859754864656),(1818,720663362090942603),(1819,16309403867),(1820,8265069165717538734161),(1821,1080969473349263407),(1822,936862533691826311),(1823,58337459954917691727519774),(1824,1099011914976608434),(1825,134156727763122),(1826,8043492070650799120522),(1827,711653963477475462),(1828,1562817797959680060),(1829,37783211917454912755327005),(1830,589328374592853540312551121064),(1831,15237492540077366697998),(1833,124806650757288),(1834,16779141295),(1835,1121502422705234089),(1836,619035913590084008211354206364),(1837,9039999069244026454162),(1838,16309248135),(1839,1012654900665982928595003260938),(1840,1058466323049701515),(1841,9224462037722743783594),(1842,139103590383803),(1843,85222285762590),(1844,9335110971467836547242),(1845,623997346519066714172261015722),(1846,123708011520153),(1847,1013416031379914905),(1848,133605361016971),(1849,9187577532581632344216),(1850,87421308977176),(1851,810742502202212376),(1852,1139544860909068476),(1853,1053941280395296874),(1854,1026919682631098536),(1855,927840490828922958),(1856,113254932537383),(1857,942134),(1858,242),(1859,981870484633411611),(1860,86446239585456102966550542),(1861,1139516821147631786),(1862,136905372278937),(1863,1139547611231748280),(1864,8265123242997524987979),(1865,111527207249060129654824974),(1866,195),(1867,98967590600819),(1868,115),(1869,264946977058585753522872246294),(1870,80273610948663),(1871,8781442908838706634886),(1872,98967590600807),(1874,1139544861982597307),(1875,98967590600851),(1876,16175194158),(1877,139104932954300),(1878,1053944571010342955),(1879,564568365803622983227350941789),(1880,1008905284121591904),(1881,702645114417979425),(1882,711654509138894875),(1883,6862891406993494630427),(1884,100953939941839588544659470),(1886,225322920576877649162462814222),(1888,98967590600806),(1889,16980517057),(1890,264946673646399610962649014289),(1892,133606300934345),(1893,133605361328329),(1894,133606300934298),(1895,869298093987979409),(1896,720663361889624199),(1897,11806425149670160719904),(1898,11806208974138932191257),(1899,23878056036510077672480790),(1900,2398328957001978265617),(1901,2040037),(1902,869293696008462448),(1903,11142887295272188502030),(1904,113807104753718),(1905,4868293345967603203088656224075916),(1906,869298093920878737),(1907,869298093786661009),(1908,123709018071193),(1909,27808651491857247890653210),(1910,10551749296938616569873),(1911,86441553675605619815735313),(1912,1013416029702013070),(1913,123315045737123898500644930),(1914,106390084321065885076029457),(1915,8781582520977380950155),(1916,48663876447975390342250552),(1917,8412728714191080497297),(1918,13577312602188029632529),(1919,34458075608697675394416658),(1920,16779190447),(1921,106115020071065),(1922,136905506693301),(1923,8412728724088966873233),(1925,1441249191900184608),(1926,15637733519),(1927,12765583798204147130397),(1928,8412728714190879137937),(1929,68917073743775511530963089),(1930,1139547611231649980),(1931,11584825526706659319834),(1932,86742825904327642453377050),(1933,195614173465484308626752667679),(1934,14020088509750865256508),(1935,1360184397399408654),(1936,626472924550663518751311913154),(1937,122406174417886809864421391),(1938,1085497268340654256),(1939,8892402627797768069296),(1940,9335079445720555077792),(1941,136905573802137),(1942,1292559484488859662),(1943,69292378575947752997978706248991203359),(1944,104576031414278396255363103),(1945,9224444022772263690413),(1946,1139548160517415093),(1947,86441553765684210439553055),(1948,11142306355109513519118),(1950,123709823328401),(1951,66497856833787026402869393),(1952,623997344747949569275357003930),(1953,5821670599716483247289810708561946),(1954,14508844000472858901004305),(1955,66497856824778177679360139),(1956,2398346971400487747601),(1957,8781708637711678005421),(1958,1049431081818857606),(1959,1002758937318736161087940681743),(1961,1121528812259319953),(1962,139104932503705),(1963,564566551012904980684949651611),(1964,9335061411529963667552),(1965,137454323122290),(1966,23878683284360327426474001),(1968,1292595222710714416),(1969,279807093454708262015361998880),(1970,747778050492341194612722188326),(1971,869295894763380881),(1973,11843057419692470886414),(1974,792357796324418850233786949664),(1975,9664126992),(1976,1179664),(1977,75566276283484032883556506),(1978,16644276252),(1979,1585388571379499040),(1980,309517351944682983435171766286),(1981,8043708243427744768027),(1982,8458383848189244921429799096246303),(1984,66497856833787026402918545),(1985,981871590655615111),(1986,1103507265045233832),(1987,981886983952621703),(1988,837719562094108699),(1989,23878388113937700028153887),(1990,6510814431904284138174343830298638),(1991,195614173281016867888986054670),(1993,14462490561363849658374),(1994,166029410197518),(1995,9335174031210683146397),(1996,8154420235271450837128),(1997,9224466514930870689946),(1999,8855491110951476633678),(2000,7859141725703172726920),(2001,810742502202245148),(2003,76171219038350535755800752),(2004,75566866831521262106788025),(2005,9224471048769685110969),(2006,12885426231),(2007,76472970657206052846985384),(2008,1121529913448792245),(2010,16241918016),(2011,864778000343506977),(2012,32342344752912628957028366),(2013,1562817797959811164),(2014,75565021909394467746734237),(2015,1026919682966642856),(2017,10551803340134145040398),(2018,32342344752912630030786589),(2019,34156102417216046910119953),(2020,5801348568476083368658189708288032),(2021,1139535513248047272),(2023,8855504605810728960144),(2024,76473782561672416254763189),(2025,869298093987930257),(2029,264937001834009812461609500686),(2031,106114214731921),(2032,1080943082251624495),(2034,869297544030847121),(2035,864774697848676383),(2036,711652310518341665),(2037,1245208),(2038,981883686357368922),(2039,711654513232846881),(2040,869297544030838929),(2041,76472970675220451356410024),(2042,810742502202146832),(2043,54408008319310178454085665),(2044,1139516820207952017),(2045,1121502421430018193),(2046,106113543643278),(2047,869295894964707473),(2048,5801393130689613225708247631265823),(2050,747788327321254800621033611302),(2051,940910601039015841510602686524),(2052,264946977058585738679398121486),(2053,383793754338753357110657146894),(2054,465519862336850895076083253388),(2056,1085473625686122641),(2057,626472924476817994559859818664),(2058,5071184301043734251195342676664458),(2059,14020376745076094410843),(2060,9298212957725321977899),(2061,564558995374124356240726499467),(2062,1855545175863590960),(2063,86446239585456102966550550),(2064,9224241334398806630539),(2065,869295894494912657),(2066,279788655306547048443858264078),(2068,932333094467510411),(2070,986394431937814670),(2071,1067478468093370536),(2072,16040960227),(2073,1053939631262097546),(2074,1126034063570518211),(2077,67705712670180088998838368),(2078,5071201635227226074951005039313034),(2079,9298140883638609731611),(2081,10551947454772330766350),(2082,708177872841365309530366246959),(2085,5111786262684194531511312586350762),(2086,981870487519322139),(2087,581655),(2088,15237573604870793191453),(2089,1094491821265453250),(2090,1094495119800336578),(2091,8458383848191200402402401539301402),(2093,113263121023059),(2094,5801308944722386652897029327806496),(2095,16309198998),(2096,86444025976190899132301334),(2098,7158106901357872103558),(2100,864778000075071521),(2101,7084234350619175419937),(2102,842260551761551505),(2104,7637740263871517638790),(2105,57128054056024804384047118),(2106,842258351797813276),(2107,6899798441129537486876),(2108,1058460275534078091),(2109,55616380669045303061651592),(2110,932356186829086862),(2111,56825306493165181198278796),(2112,619028659444825455937773977734),(2113,1269907),(2115,941365585173987462),(2116,864777996719628321),(2117,58035339135439730027274273),(2118,62871558931738411075223692),(2119,114912791158918),(2120,8929206029653954936966),(2121,62870636581023926715531404),(2122,1085481323207377038),(2123,37783396411922195417620512),(2124,113263053447302),(2125,684626314707607585),(2126,856725236946700783730016108570),(2127,1085496716705276043),(2128,10552217697139460145183),(2130,8781587041621317828747),(2131,9187573055373505634504),(2132,73450656270311162935525526),(2133,16309313743),(2134,626472924366137529570531336386),(2135,75566497793053148128592011),(2136,7859263322892843270280),(2137,623997044361407779714067169424),(2139,128106930692230),(2140,1950091627960025114),(2141,34154552733070276633559054),(2142,13577312604388730609711),(2143,68917073739271363154796738),(2145,13087522968),(2146,5050921698178590426475167734767767),(2148,5111761502068839273129533849911328),(2149,37783101309046414865981457),(2150,702645114417717281),(2151,75565944242089606801252506),(2152,15101198369),(2154,702640711069343769),(2155,589322330480286812629598584966),(2156,16308756627),(2158,115462211027079),(2159,114852565058373786924490781),(2160,44131105699797613446176793),(2162,75567051303474945685192856),(2163,136904567160984),(2164,111230030769521959713120310),(2165,7707939643711617683618049972248634),(2166,123709823377561),(2167,76473745668184817652080828),(2168,1094498969097773234),(2169,123709823656095),(2170,8855279415932480438384),(2171,8412728717491897106589),(2172,1121528263443390664),(2173,7637794315862870679686),(2174,10738720903),(2175,14094573769),(2176,309519165923766788923356061713),(2177,137455262523578),(2178,73450656270317760810721474),(2179,1013412731167056011),(2180,9187573052624592330931),(2181,932332544376094855),(2182,113810125045895),(2183,75264044855606371400548487),(2184,64078972100324597892792456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec4b784eb12f1 0x35844cc8a4d10ee 0x1bac38b858d0ef6 0x14623bdc6e30b82) (w 0x146637590d921fa 0x25e602083a114c5 0x202c7818ce31cfe 0x21ac0f581ef1056)) (q (w 0x14660ee89210a32 0x205c0968201106d 0x1e3c0b7879303aa 0x2eb4569478f83ba) (w 0x1f543f5867b1333 0x15a44064a4d8c86 0x5bc3c98e35146e 0x43f4526841f111a))) (q (q (w 0x4b410088348ad3 0x5bc3c981d5102a 0x1db43c785690f82 0x77486c90fd0d76) (w 0x2eac45645698dd6 0x29345638ad31c72 0x1eb44ff8ac30fd6 0x3a44437864316fa)) (q (w 0x1aee4a589331292 0x3b743b6c961085d 0x20dc40b8f0319c6 0x77443c81eb03de) (w 0x13ac20f8a4c8f1f 0x2d3a20fc1dd0f1e 0x338c7f6878f92c2 0x7bc416880d1e06)))) (q (q (q (w 0x77420f886d03d6 0x338c4bc8e7a883f 0x7bc41a88151e06 0x1aec20f887703d6) (w 0x1dec0ee85190ad2 0x1b8c2e086eb0b1a 0x27a41878a70883f 0x24743c98e351036)) (q (w 0x1bac37190d921fa 0x1e3c45145198dde 0x20ec40d8f0319c6 0x146443e81eb03de) (w 0x25ec27586d103ba 0x25444ba89311286 0x163419d827b083e 0x1b8c03485c10dd6))) (q (q (w 0x3baa034c6ef075e 0x219213dc4811d6a 0xcee422882703be 0x207220fc29d1159) (w 0xf84775451983d2 0x1aee240856982c6 0x1b467f582031abd 0x99a3bdcd2f11dd)) (q (w 0x99e50788fb09d6 0x256c2a28647183d 0x3c7438082791136 0xf6c65c8c2915a6) (w 0x2b4c32183b48f1f 0x15c4133878f11f6 0x1efc3c38de70902 0x1fb43da87f713fe))))) (q (q (q (q (w 0x1e72133c5cd0f6e 0xe7467343b5811e 0x24f479888788f1f 0x1fb44cc8ad88f3b) (w 0x205e3dc87b714f2 0x2e6a4bcc1331a25 0x237c42190eb1212 0x7a4475499991ce)) (q (w 0x1a674a806893d3 0x4343f386c918f5 0x1d143978d3307ae 0x149c65087b10f0e) (w 0x2dac493882b1016 0x372c0ee8213042e 0x16346eb884920a6 0xf6c48f89230d16))) (q (q (w 0x8344fc4a0f9262 0x325c2e24a4d997e 0x23b2538cdd71702 0x24945268a71141e) (w 0x15a47ae87fa941f 0x2a761ed8481053a 0x2aa62ed851b1019 0x353a558cea90e31)) (q (w 0x214c40a8ca10f52 0xa7435d4a9d953a 0x2a7654e88f9108a 0x203414e83db1eb9) (w 0x2a74559c93b11de 0x77410b8b6b0a4e 0x283c2c690531b96 0x375c0348f01115a)))) (q (q (q (w 0x12045348eea953b 0x250c480903f2032 0x283c2c68a9d12ea 0xecc0348f01115a) (w 0x352c2ff8954953b 0x20441a387db011e 0x245c14e852707b6 0x241476d88f50a36)) (q (w 0x17bc49b895912c6 0x83452685db04b2 0x22b4507858d153a 0x293212cc0691e02) (w 0x2e2412c8a710476 0x416c650425980d2 0x22b454087790f42 0x21247bd89291e02))) (q (q (w 0x9ea3edc931123e 0xd1c7a1427b853a 0x2640f18b9f1e6e 0x3ad413d887710a6) (w 0x375c3ed8ab107b6 0x241612c858d00d2 0xf8449bc27b1561 0x1f6c48288f9108a)) (q (w 0x163403482591bae 0x2a045038e88920b 0x2ac44acce870132 0x24ec477884b03c6) (w 0x375c3ed890510da 0x24162c6806904b2 0x3f2479b8a811079 0x15d43d8874f0e5e)))))) (q (q (q (q (q (w 0x7741168b6b0a4e 0xecc75a90531b96 0x22b42c68dd70fb6 0x96403489051e02) (w 0x7740f08aa8920b 0x21b449d884b12b2 0x1f6c78088ad120a 0x163403482591bae)) (q (w 0x25d45348936920b 0x8b421649378b1a 0x270c82283d50602 0x3c04456827b0132) (w 0x288c3a789371202 0x21f481f8de70f62 0x1f6c48289751286 0x375c12c80690b1a))) (q (q (w 0x32ea13dc0691712 0x23b40b4829d1152 0x24c448f886b1252 0x5a43fe47db915a) (w 0x12041ed8eeb1eba 0x1eac5be4905853a 0x12044828865137a 0xf6c18584148f57)) (q (w 0x21dc47c881502d2 0x10565598d5b0f56 0x406440d830b1d79 0x10544a1887d1202) (w 0x8941118d5b0fb6 0x19ac2ed88ad03ba 0xecc2c6829b0862 0x48c4c4429b8b62)))) (q (q (q (w 0x28645d044319daa 0x9645c4829a8f57 0x91212cc27b00d2 0x20ac40583970616) (w 0x240c49182070412 0x1a438c427b87b6 0x91684b82448537 0x1e4c072802b1115)) (q (w 0x16f425984bb1152 0x17040348d43122a 0x16f21cbc30121b2 0xa6a3edc4490896) (w 0x163413d8245072e 0x24842e086750d16 0x247c481892304b2 0x9ee0348f01115a))) (q (q (w 0x77438c8397114d 0x1a478088ad04f6 0x3dc213dc8ed04b2 0x3d721cbc7a30616) (w 0xe5c49d880d053a 0x16341048b6b0a4e 0x9ec12c87db0b82 0xf6c0348f01115a)) (q (w 0x18a42ef85708f47 0x1dd4240829d1bda 0x9122efc7f713fe 0x17b42ef89491226) (w 0x1dfc3c087ed0dfe 0x17b61ed868b1856 0x22b2314c02b0181 0x4b47164397872e))))) (q (q (q (q (w 0xe5c0728b3f0056 0x19d42f683010d12 0x22321cbcf01115a 0x20343c98d2d19e2) (w 0xe5c49d829d1eba 0x149c25984b90976 0x350c48a8b6b0b7a 0x17042c687a30536)) (q (w 0x9ec12c90d90fb6 0xf6c0348f01115a 0x17b64978948872f 0x1a8c09690e512d5) (w 0x1fac0ad86ff03aa 0x120414e85df1dd6 0x20d46d287c08f47 0x25242f682030f26))) (q (q (w 0x163414d8d430f46 0x9ec12c90d90b82 0xf6c0348f01115a 0xe0a13dc39703ba) (w 0x1ffc07243838602 0x16f425984bb0706 0x2f6c2b0854b117a 0x1dec448829d025a)) (q (w 0x77413d89331276 0x22b412c87db072e 0x173a13dc0691e02 0x13b404783839b6a) (w 0x9ee13d8d5e872f 0x426c41781ff101d 0x7640b786288bdb 0xa6a314c12d03aa)))) (q (q (q (w 0x9ee13d877b8cce 0x2bfa314c2070c51 0xdc1c789170602 0xe3e21b83b3115a) (w 0xe5a19ac3351bb1 0x3ac400a84810402 0x3473b8fed1cf6 0x1e3c19a8e7f000e)) (q (w 0x298486c8629071e 0x2e0c78088ad0416 0x6a43d38b3e871f 0xe3c19c8ecf0d12) (w 0x16f422884b30976 0x10dc5b589150a4e 0x82c5308b830cc6 0x1704034858d04f6))) (q (q (w 0x6a66be82590fb6 0x23b4405830b1129 0x3c0213dc9c5082a 0x9ec456838f80d2) (w 0x9ee2c682590352 0x27fc7be891b16f9 0x30ac3bf87811aee 0x12cc25c86850602)) (q (w 0x163421b89150b7a 0x105612c81a900d2 0x1e843a782e51379 0xb960b483450f62) (w 0x18a6614872f01e9 0xc0c2b8877f0f62 0xa742ef86c9060e 0x21dc43a82450902))))))) (q (q (q (q (q (q (w 0x21bc438886710d6 0x2dac456852705ca 0x1a2c2c684150cd6 0x6a43ed867500d2) (w 0x3c6a122c3db04b2 0xc0419588ad053a 0xd941b089d485cb 0x1bfc27485470fc2)) (q (w 0x1efc3fa85cf0b9a 0x1e1c314436187b6 0xc1c18186c906c2 0x22b414e80991542) (w 0x12e417286850cd6 0x24542de84a10966 0x247c36784371272 0x241c49a886d1276))) (q (q (w 0x16341ed82451266 0x9640d480690d16 0x1b341b3424584f6 0xcac34286410df6) (w 0x139427384e90cd6 0x3cdc2e785cd115a 0x27fc3a787b50fd6 0x23e40b48de70f62)) (q (w 0x23b447488f110ca 0x163412288f311de 0x9ec12c81a90d16 0x120414e8eea848b) (w 0x22b46bb896502d2 0x16341ed829b0cd6 0x9640d4824511b6 0x172c499427b9abe)))) (q (q (q (w 0x6a412c824504f6 0x1e043ba87aa848b 0x194c6ca427b8efe 0x199c34386850c22) (w 0x1a45c482448537 0x13b44f68b90848b 0x149c52c834485cb 0x22b479b8b6b0e92)) (q (w 0x22221b2cf0106c3 0x280c1a244158966 0x38140b545cb82d2 0x35da0b5c32f1c06) (w 0x404440145df8352 0x8842ea462999d2 0x2e44456880f0cd6 0x379c3d8874f1e6e))) (q (q (w 0x5a42c689211292 0x22b404c8fda8bab 0xc0419c8329102a 0x2060408f368d9b) (w 0x1b3420a866b06c1 0x16342ea8d6105ca 0x12cc0b487db0b82 0x1aac3648ec086c3)) (q (w 0x14ec31480370d36 0x7bc5b5833514c2 0x16f41b081dd1ac6 0x177c4b58437122a) (w 0x1f6c2e083b300d2 0x3ac21b0c24504b2 0x6a451a45d595fe 0xa6c67185228bbf))))) (q (q (q (q (w 0x154436d839d1c0a 0x177c0b584150b7a 0x199c12281a90b82 0x358a14dc25906c2) (w 0x8847b8436184b2 0x3b0419c8afe8bbf 0x298431486c91026 0xb942ef8629866a)) (q (w 0x18a2366c1690b1a 0x1b3636681dd03de 0xa6c4b583611ac2 0x91612c82450b82) (w 0xa6e00281030abd 0x8843448c23167d 0x12ec25c84b30672 0x91612287d286c3))) (q (q (w 0x163448081f106c9 0x9644a887db00d2 0x250c0d4887d1262 0xa6c4e84365848a) (w 0x157e12289c88537 0x9644a886cd0b81 0x91443e89431262 0x6a62af83650352)) (q (w 0x154434e829b0db5 0xf6c80342458a96 0x31fc37f425991da 0x145c2ed429b8772) (w 0x37822afc20d06cb 0x14ec1ac46cd8f6e 0x83462985da8d9f 0x434461447a395e6)))) (q (q (q (w 0x201a3d5c38b08e6 0x1ffe47d88f11dea 0x205635587a72019 0xeb41dd816d0771) (w 0x37843df87b70e5e 0x10d20b6cde113c2 0x15c42e783ad89d2 0x1dfc3c289ff13e2)) (q (w 0x32e413c8c1e90e3 0x151c4388c291856 0x1914323848104ce 0xeb2322c7010dfe) (w 0x15c42e7854309ce 0x1fac3f989ff13e2 0x99e24082670c8a 0x99c39780f10771))) (q (q (w 0x7c43d88749131e 0x21e43ce81691efa 0x99e345889b12b6 0x5a40f8827b02d9) (w 0x225c4b788f910ee 0xe34547416d8d16 0x85c3518feb2192 0x372c57981dd0426)) (q (w 0xecc2c68dd70e82 0x120441243ad9db6 0x1bfc3f589ff0ae2 0xeb43d186a30c8b) (w 0x10dc48a8d170a4e 0x35840d480690b1a 0xecc4b58edb21b2 0x32846158844875b)))))) (q (q (q (q (q (w 0x22b43c389ff1c76 0x85c33787f50fd6 0x372c2d586ff03ba 0x149c57586910d46) (w 0x375c5b58af3214e 0x3b6c0d480690b1a 0x18f2323c3ad12d6 0x5bc23d881500ae)) (q (w 0x9242b884090cca 0x1a441d489ff049e 0x2fc409987eb0a4e 0x11b44e586ff0ab2) (w 0x176c35186ab1902 0x16d465f820d0f46 0x1a42c683ad0c8e 0x25ac76d90d90352))) (q (q (w 0xf6c6af43ad8766 0xd121d6c3ad0813 0x2bcc29386a31c92 0x16346eb876916d6) (w 0x37dc1a246479db6 0x5a439789ff0772 0x96443587f50fd6 0x1cbc3f5829a84b3)) (q (w 0x5a414dc7b113fe 0x1a82332c8790f3a 0x1d062ae8e0f18e2 0xd12332cbb50cc9) (w 0x199443b81690536 0x32fc12c87410a4e 0x1a42c684370c8e 0x25ac76d81a90766)))) (q (q (q (w 0x1a8c7254259875a 0x21245b58af30a4e 0x1b5a14dcedb1bae 0x263a323c6db0f56) (w 0x156408e846d21a2 0x27fc1a285270aba 0x1bfc3fa87eb0e9e 0x32fc32386658d46)) (q (w 0x21ac0b4827b0536 0x6a4034858d11da 0xa6e1d6896b1db6 0x3ad45b58baf15e5) (w 0x1da676d858d1bae 0x88c43c8efd0ff9 0x9ec2ed8a7902d2 0x191c30284730f06))) (q (q (w 0x3be42ed46478dae 0x1564707846d0716 0xe2c64085da8f3b 0xc34615841703ba) (w 0x11ec2d5866f115a 0x1a441a2857110f2 0x1e1c4ff879d0a4e 0x1a8c37f87f50fd6)) (q (w 0x3b6c65f858d0c8e 0x176c0ee8236882f 0x30e4239811d0a4e 0x199436b46479a82) (w 0x32fc20b88650c8e 0x163412c829b0ed2 0x25ac76d81a900d2 0x3eec6f34259875a))))) (q (q (q (q (w 0x102412c429b8c86 0x8244578c2a84b3 0xb3c3ec43ad83ba 0x1a442d5866f102a) (w 0x8241d687fe882f 0x18f4337841703ba 0x56c24088250b56 0x27fc4f885750ae2)) (q (w 0x1fd43f587f30f0e 0x163435186910dfe 0x1a457985270766 0x114486c896b0352) (w 0x16f425684bb0972 0x1f6c6b08b6b0a96 0xeb620482590b82 0x86c0a981b101c9))) (q (q (w 0x4ec40584e51056 0xe2c1808083023a 0x263c2e68ef50b9e 0x1edc6148c2b137e) (w 0x5a47be827b0e92 0x23b443588db07b6 0x9ee2c689211256 0x36ec31185fd2111)) (q (w 0x2bb43cb87f71bc2 0x2b4c32184eb0fd6 0x1e640b6848104ce 0x17ec33e416d8d96) (w 0x13ac4568f65061a 0x21e4437866f0526 0xd142d5863d10ea 0x2dac2c685270d22)))) (q (q (q (w 0x12b451189ff14f2 0x1fd43f587f10972 0x1a8c2a886ff0b7a 0x170413d816d0fb6) (w 0x6a44b58259075a 0x2bca0b6c58d00d2 0x25ac0b682679db6 0x5b60d482590fb6)) (q (w 0x96656989091bcd 0x5b6204816d1abd 0x1a46eb82451b95 0x30402b841684f7) (w 0x3bc4412866f0c7a 0x35840ad847b0902 0x16344ff85750ae2 0x149c10c87190766))) (q (q (w 0x190c4ae43ad8d22 0xe8c3398a251c1a 0x92c0b785488813 0x10b4204866f1c3e) (w 0x1fac37f86fb07aa 0x15640998119075a 0x272c35183a3074a 0x1e8c1358c8108da)) (q (w 0x9ec2d8878f197e 0x163410c85db1416 0x436476d81a90766 0x1a44b5816d0e32) (w 0x209420b863c875b 0x15c46b0815b0902 0xecc2c689ff0aea 0x18f220bc6910a4e)))))))) (q (q (q (q (q (q (q (w 0x10b41d184091f7e 0x1bfc37d83d50856 0x12e425d84170fd6 0x1a8c2de869115d6) (w 0x1e3c133824516d6 0xeb42e087db0416 0x1a42c690d90e32 0x5b476d81a90766)) (q (w 0x42e43fa43ad92d6 0x105e5028f2e8813 0x48c4cf45fd8e92 0xe74367464783d6) (w 0x199636d86990d36 0x212442a829b10a5 0x163475a876907c2 0x37142a48b988d9f))) (q (q (w 0x14ec09a81191f0e 0x32043a089cb074a 0x1b3c1128cbf0bb6 0x245433286a30d56) (w 0x3b6c1d98069086e 0x6a41d6896b02da 0x11cc11285da8a93 0x3b6c57986d71bae)) (q (w 0x207409188408d9f 0x149c41e82370e83 0x2dac1f081dd0456 0x16346eb876904f6) (w 0x25ac0b683ad0766 0xffc806427b8352 0xc7c38dc5202a 0x156429d8691026a)))) (q (q (q (w 0x320423689cb074a 0x9ec1128cbf0bb6 0x1a42a486cf0d56 0x5b476d81a90766) (w 0x3bd213dc3ad12d6 0x3e7c4058acb15da 0xd122a4c9211256 0x1da64358f9f1f76)) (q (w 0x5a4412829b1ad1 0x35da3b4c7691aee 0x2066b081dd0102 0xf545118f1f0859) (w 0xd142e580990f62 0x22b46b080811aee 0x18f431a82930cde 0x2dac29386910ed2))) (q (q (w 0x3762040c2670d46 0x2023b4c3a315ea 0x91422a84b9095a 0x16341d6827b0fb6) (w 0x3b6c0d483b300d2 0x2063e9896b02da 0x22b20b6c02b16f1 0x2046be41a98cde)) (q (w 0x9160f185188103 0x18ea13dc7eb1e39 0x3a8476043ad8572 0x3fec6718ec08a33) (w 0xc823ccc8130f1e 0x11b45f843218742 0x247c11b886a8f3b 0x145c11485da8f57))))) (q (q (q (q (w 0x1ffe22e89ba8fb3 0x202e0b183d91dd5 0x23c442681e310dd 0x40c35048159f6e) (w 0xbf242ac55d1a2e 0x44464548718656 0x22462248c589113 0x10dc2ed90c521c9)) (q (w 0x3b6c50484731a82 0x30e244ac6a70dae 0xecc03484371f52 0x25ac35386d70e9a) (w 0x18ac79a48978102 0x18ae6ac83a90fde 0x11cc6a085db218a 0x1b5c76d8a09114f))) (q (q (w 0x22a63a686a7163a 0xdbc3338a7d080d 0x22442e9826715d6 0x3b6c35383b31152) (w 0x23c2454c54b0e9a 0x18aa457c5ed20d6 0x8dc437462b97e2 0x30bc45648db9266)) (q (w 0x21e4476c9f311d3 0xe2c11b87ab10ca 0x23b449e47ab823a 0x236c3d5891f11de) (w 0x394a3d5c11d0716 0x41a41cf8d591f2e 0x350431587ab1ac6 0x16dc5ee860f08de)))) (q (q (q (w 0x225c61c85271152 0x3b6c3a680690b1a 0x25ac35386d7163a 0x48c4db462b8102) (w 0x225e0f080148f57 0x1ed21b2c22d06c9 0x88477248a99c9e 0x23b6628843691b7)) (q (w 0x2c74332839d1ca6 0x18ac4b586a70e9a 0x20604083b300d2 0x3762315c1631745) (w 0x3a5404046658666 0x23ce5d087808103 0x25d443e878b2001 0x1fe23c5c93110b6))) (q (q (w 0x7d40fc8821220e 0x41d458790d491f3 0x70447c881d0f66 0x207c0fa883c91f3) (w 0x76405190cc91f7 0x23e669b88f90266 0x91619d824511f5 0x407219dc15f186d)) (q (w 0x20344cd84ef061e 0x23ee49e891f200a 0x1a8c36d838b165d 0x27fc3c387eb0dfe) (w 0x12041f385710f62 0x237c473884311a2 0x200a481c8d711aa 0x201c40d87fb1766)))))) (q (q (q (q (q (w 0x209424084c9011e 0x1e1c3cd8d611fd6 0x15843d887ad08ae 0x3d040ad81cd0aea) (w 0x85c45690e50d2a 0x149c0ee8f010426 0x13223fdc43719de 0x1d3c3cd8839209e)) (q (w 0x12042b887b10f5a 0x35dc6b088250132 0x414c6e581dd0ff6 0x3c044568b6b0a4e) (w 0x2dac29389030fa6 0x2048298dcb03ba 0x1704034896b0b1a 0x307482e47fb9bae))) (q (q (w 0x235c473884310c6 0x21245eb886a9207 0x214c5eb88769093 0x21262b888490902) (w 0x365414983ed05c1 0x1a24132861105da 0x5ae0b5887510c2 0x5ac67f87410391)) (q (w 0x21243d88a230e9e 0x1f4c21b8cef0f16 0x8ac4568d5b1206 0x1fec7808a71045a) (w 0x12ec0ee8b6b0a4e 0x143c2e28dcb0972 0x204034858d20a6 0x25ac2e08edb1bae)))) (q (q (q (w 0x23444cc886282d7 0x13bc880474191aa 0x234447088050f17 0x235446f88e71086) (w 0x214e4fe8ed28ff7 0x1bec6b486431049 0x27fc3f58d7d10c7 0x1fec7a0815b0aea)) (q (w 0x93c6c447fb842e 0xf3420882d511ab 0x3e0c0c6805b00c2 0x1a8c3fd87411e82) (w 0x30cc5b5852704ce 0x14ec13386950d56 0x4e468f474196d6 0x85c416886d038a))) (q (q (w 0x66c3c5880d0452 0x1d3c3a28f4102b6 0x24f486f83e70fea 0x235c42588ef1276) (w 0x1a543a0891f1286 0x99c5b586a30d56 0x204034858d03ba 0x5ac2e0896b1bae)) (q (w 0x1d0676d90a68273 0x1e2e4ff87eb10c5 0x97c43e47fb9092 0x24c442d897512f6) (w 0x1a8c29387d30ff6 0x2e04116826716d6 0x1d042e28dcb0272 0x25ac6eb858d02d6))))) (q (q (q (q (w 0x1a45c481398b82 0x204c132880282d7 0xf9c7ae876304bf 0x1d8e36488508e83) (w 0x357c3a087fb9082 0x284a3a0ce3b1ac2 0x206c1328b93011e 0x25b44bd88cf1076)) (q (w 0x38ec3a089311202 0x22b40ee8213042e 0x2a4476947418b82 0x203672583e710f2) (w 0x20ee15b818d1e81 0x210c468880d11cd 0x16343a0883b11ae 0xa4c0ee808100d2))) (q (q (w 0x33fc6bb4741915a 0x203637f87f50e9e 0x21e4464825d0f55 0x20343fd425d906e) (w 0x22f413288fa8f57 0x1eae6ad87ab1272 0x21f440d815f2049 0x9743d5894310b6)) (q (w 0x108c36f8605051e 0x39f41e78dc507aa 0xadc157818d047a 0x8b41158d5b1206) (w 0xa4c45687411702 0x1a4431a863d0cde 0x99c35186ab0d2a 0x372c25c81dd02d6)))) (q (q (q (w 0x149c29d8aeb0b8a 0x3b6c09c8b6b192e 0x16346eb85c112d6 0x19a09cc08100d2) (w 0x12041cb416b815e 0xd4c154883e831b 0x1d063f48ddc84bb 0x23d5cc0f1911)) (q (w 0x15c46f3804f0112 0x1ed43cb89ff098a 0x1ff424084ed0b9e 0x643b886710ba) (w 0x2261e8825d079d 0x2efa12ec9c71139 0x1fa62ae85610a4e 0xf3a3fdc081075d))) (q (q (w 0x6b410f8ce51cb6 0x183c4fc8d7f0dae 0x3b6c65f850f149a 0x405c1e7480d8b6a) (w 0x2dac87286950d46 0x15c44ff87eb1afa 0x10dc6b188250902 0x1f6c2c68d6120b6)) (q (w 0x2a2421b8915101a 0x25ac3fd813902e2 0x1d3c850481b80d2 0x15c404c87b10fd2) (w 0x2094240905b1aee 0x163445688379ac2 0x25ac3fd880d0fb6 0x1a421b89150272))))))) (q (q (q (q (q (q (w 0x357241dc38f1036 0x358c8448d7703e2 0x1fec406883b1093 0x10dc48a813912d6) (w 0x2a2240dc81b00d2 0x206c3e9483b82e2 0xfbc1058fbc9037 0x89428785da9097)) (q (w 0x22b44ab883690b7 0x1f6c6f9858d1096 0xebc40685bd06c2 0x2041c78437122a) (w 0x206c09c896b00d2 0x5c40b543618fa6 0x5d411e83cc82d7 0x303c3d58175938e))) (q (q (w 0x25bc3238834871f 0x1eae6f3909d118e 0xed2406c85315a5 0x252c40784811c72) (w 0x5e40ba43b59292 0x20e240dc25d02eb 0xdf400d48358246 0x3b4c2f483630596)) (q (w 0xc3464189f31ec6 0xe1c75c401b8466 0x20de4f88de08597 0xed22a4c5491261) (w 0x20e21dac94b1156 0x1d3c3cb82ed0596 0x173c3df87b51446 0x2b2c165cd5b0002)))) (q (q (q (w 0x7741108549076a 0xa4c02b8353201a 0x206c1e88ce5079e 0x37cc1f7819702ea) (w 0x3f948874175915a 0x20ac0f585490442 0xfbc490892510d6 0xa4c1da45499be6)) (q (w 0xfbc0d0822107a2 0xf444ab900a876b 0x10ac6e282cd19c6 0x21bc04c83b5085a) (w 0xfbc2c689451292 0xa4c16543b59be6 0x68411083d11596 0xfbc0cb858d03ba))) (q (q (w 0x255c0e380008597 0x2b6445140019ab6 0x3b747f284eb1c1a 0x1eb43a78a790002) (w 0xa1418087ab0f62 0x40cc1e84001873a 0x10b4215800102b6 0xc2a483b50596)) (q (w 0xfbc0cb858d02ea 0x642588ad1be6 0x370a0bac1711949 0x1e2c2ba42cb82e2) (w 0x1a8c34a83cf02b6 0x2d7c4dd852721ca 0xed621b838f08ba 0x156435185270c89))))) (q (q (q (q (w 0x176c239846d0dae 0x16341da83d5035a 0x30cc6be8edb197e 0x25ac04083af1ac2) (w 0xed6034813906c2 0xe3a2a4c2b10479 0x1c6421686731b02 0x3b6c1da83ef044a)) (q (w 0x4e41b083af19de 0x10dc4b580690102 0x2dac34a8266876b 0x5ae158816a8c8b) (w 0x6b44e38d372101 0x5c4165838f02d6 0x173c2fc908882d7 0x1e6c3da8dbb0cee))) (q (q (w 0x27fc32184eb14f2 0x12042b88d690f5a 0x35f42938d63104a 0x1f6c1bc816b16d6) (w 0x24542de8d610976 0x2041d783b5086e 0x163409c836100d2 0x5ae1b080691866)) (q (w 0x2241bcc1a10859 0xfbc1c78e571b02 0x16f4228816b0002 0x2041d78cef076a) (w 0x10dc48a83610272 0x63e9896b00d2 0x12b452440819b26 0x7c46f0416b8972)))) (q (q (q (w 0x22ec46488bf10c2 0x114422985bc86c3 0x88c3298a8a871f 0x27e40b087c70dbe) (w 0x3b6c333850f0c1e 0xadc34a83d282c3 0x9c23680c10ab2 0x1e8c2ed855f03aa)) (q (w 0x32fc106817119a6 0x44246ee43b59db6 0xf4467283cf0c66 0x1c640d681a1043e) (w 0x357c76c8f708977 0x272c1c5811d1aee 0x12ec2ed826b1902 0x22b476d8cbf0b62))) (q (q (w 0x3b6c65f8161076a 0x25ac3fd80810b62 0x58603481390002 0xb3431e86930799) (w 0x1b3c70f849905b2 0x1da4608842d0bb6 0x5841f7822510b6 0x16c400087fb0102)) (q (w 0x3b6c03481390b6a 0x1fb444f408192d6 0x422400d416194b2 0x35a43648f65128e) (w 0x1e043b287b706c2 0x357c6b08d7d02c2 0x8f4139802b02ea 0xa4c15b82af1cfa)))))) (q (q (q (q (q (w 0x1a8c35586910c7a 0x99c32285270a76 0x994464401b96d6 0x163400d416192ce) (w 0xe344f9401b915a 0x1dec00d41758406 0x12e41c7896b0272 0x16f43fd816b095a)) (q (w 0x2043ed8069192e 0x1da4003401b8002 0xf3c11e82af0342 0x191429d86ab079a) (w 0x30445c48b6b04ce 0x4e400d87fb07de 0x1a400087db12d6 0x39ca000c081071e))) (q (q (w 0x152c2a88c3d163a 0x600087d28037 0x20628b82170bb5 0x4e6046831911c5) (w 0x5ae41e81f90ff9 0x21821b0c12d1691 0x2e1a1c7c8bf03e2 0xa143a643b58902)) (q (w 0x1a9c78082668933 0x44b588951122 0x368c74744bb80d2 0x10dc206883f0c22) (w 0x157c33987ee8abf 0x1c2c1f983f70966 0x439c00d85d30b7e 0x25ac44a86a70ff6)))) (q (q (q (w 0x6e25d80690002 0x325c2068faf0ba5 0x1a9c3fd8069086e 0x12ee448800112d6) (w 0x12ea2afce532025 0x3b6c3a68b1d073e 0x1a9c03488950036 0x229a00dc00112d6)) (q (w 0x28243a686d7163a 0x35642f786a700d2 0x12ee000896b0036 0x16d633386110d01) (w 0xfcc1fb8b1d1ca5 0x12ec4488c970ba6 0x356435387fb00d2 0x6e000896b0036))) (q (q (w 0x28247c181351a81 0x224413344bb8432 0x301467b842d0976 0xe94387902f193a) (w 0x1d3436b8b1d073a 0x2da41f88ea51466 0x1a9c3fd80690036 0x6d200dc00112d6)) (q (w 0x5140a4823f02f2 0x43941ab8d410ffe 0x373c21b82df081a 0xfe436b860f0e9a) (w 0x368472942df8d4e 0xb7c6ac86550c5a 0x2f74353874d161a 0x301216fc3f91466))))) (q (q (q (q (w 0x1c3c8178c9d06f2 0x1b5c30782df073a 0x28cc5ee874d161a 0x16e42db83f9187e) (w 0x25ac353801b0b76 0x600080690ff6 0x200dcc210e99 0x45c0b540019d2a)) (q (w 0x2dac64b8dea80d3 0x1afc46641178002 0xb7e56d811682d7 0x326a1bcc2fb1159) (w 0xe7435a43f98c22 0x16ee21f90348977 0x2dcc353865908aa 0x21122dfc6e31436))) (q (q (w 0x16542b445f9841a 0x194c79986848ad3 0x1b6c578869c8c5b 0x1a22319c6a90a96) (w 0x183c50443438686 0x1a9c2dd8edb0dae 0xf8446e45bb8dc6 0xa4137464590a2)) (q (w 0xe8c1ce8d8e8053 0x366478682fa8cb3 0x7144c78eb68cef 0x45c33484148d13) (w 0x45e74a8de30b8a 0x722349cf571ee5 0x22c0e446b5811a 0xc347c689b48d9f)))) (q (q (q (w 0x1c3e04c830d1f16 0x55c32580cf1845 0xe9409682111ffa 0xe141bf8a948c97) (w 0x1e2e7b5841c8ef7 0x6da3d1d04f098d 0xc644ee47ab80da 0x168460b47c7811a)) (q (w 0x15942b387908ff7 0x20f61b983a89037 0x214e28190f90321 0x10d242dc0a109c1) (w 0x12a433d44358a86 0x13c43da87d50b9e 0x1b6c3078c4c8953 0x163c2e7485d8dbe))) (q (q (w 0x350430b486389ce 0x21b679681c890cf 0x5c13e48778116 0x7c13a8d20802f) (w 0xbac17480ef00a2 0x1d3c51181c9038e 0x144393427586c6 0xbac17480ef003e)) (q (w 0x26144cd8839038e 0x196c67c401f8132 0x1c1e38386d684fb 0x1c9e0b8820903a9) (w 0x1e1c20e82750835 0x21f64b488ca84eb 0x54244ac9cb08a9 0x32d244fc5d914da))))))))) (q (q (q (q (q (q (q (q (w 0x10ca453c1830de6 0x5bc0db44338142 0x98c09f48cb80da 0x28143b38b7705da) (w 0x1d243a583050612 0xa740458eef1d8a 0x98e1c68418827f 0x752176c3e71da5)) (q (w 0xc3c4c148df8422 0x15fe2bf8e6291c3 0x41f247dc20d1add 0x16542fc490399aa) (w 0x1bcc65745f991e2 0x17e62c885f8920b 0xac4562827f0019 0x242652c8570920f))) (q (q (w 0x76a1c1c4ed0705 0x4c444343c98792 0x344446a49138266 0x1bd486748d59a1e) (w 0x5a40af89de9237 0x24861b78710923f 0x203c4a48ec510dd 0x18441428df49247)) (q (w 0x1a62494c6df124b 0x32b41c8492b8dc6 0x16dc11185d88723 0x85c0408f28925f) (w 0x24d610685d89263 0x30e436b49378b6e 0x24f64fc8f289277 0x250e0b48b151379)))) (q (q (q (w 0x1e6c2eb84e50989 0x71c804874b0b1a 0x3a5c6bd49498902 0x196c49286b312a3) (w 0x297434086df0dae 0x1b146bd49598cd2 0x1e26729878892bb 0x184433485f10cb6)) (q (w 0x17c43c4496392b2 0x1e2633489590c22 0x3aaa4b2c54b17b5 0x19a44b1878904fa) (w 0x1e2676f83ae84fb 0x174a2d2c5a51cf1 0x3c543198bdd1412 0xdbc2d28e850dc6))) (q (q (w 0x9f43598f550db6 0x17c44ac860f0c22 0x281c1dd427d8cd2 0x18ce6ab870c8b4b) (w 0x9f6334843904f9 0x23443da8ba311f9 0x23c41fb891f0b9e 0x365c47b88ef108a)) (q (w 0xf544e286f910ca 0x23be362894c8873 0x251c42688d90c56 0x27c42e78f591266) (w 0x10e420c877f0f0a 0x251a21cc3d5138a 0x1e144f885cf11de 0x23f620c8fb491df))))) (q (q (q (q (w 0x1ac421c86e311de 0x139476d8aaf0e1a 0x14244e284ff0a0a 0xf5413e8e950a1a) (w 0x1c1e33f87068873 0x365c75889f50831 0xf542728439080a 0x142428689c50e0e)) (q (w 0x10144a8443984fa 0x38ac3868692923f 0x101c20d86e90602 0x13fc28286691b2e) (w 0xf542868509138a 0x1ae635c8aae880f 0x1e1c48f840704ae 0x3a5427285cf0f7e))) (q (q (w 0x142428689c50e0e 0x251435c44078e9a 0x142421c838b080e 0x29aa203c27d1d2a) (w 0x23f47da88570d8a 0x1ba436d88ef0716 0x2abc2888dcd0d62 0x141427282570cb6)) (q (w 0x3a542868509138a 0x20fc73e83cc8873 0x6a288c6e91cca 0x144439a895d07b2) (w 0x3e8c2e787bf0f0e 0x10e46cb8ec11d62 0x143428489c509ca 0x297433f8dcc8037)))) (q (q (q (w 0x2f7435890ee8873 0x6c76d8505155e 0x6e13e8e95080e 0x6c1298de5155d) (w 0x235a00dc27d1d2a 0xdbc36d44078d12 0x407c20345058d66 0x141421c8e84880f)) (q (w 0x3c8200dc27d0036 0x2dcc74244398bea 0x14162c68eaf0cb6 0x2c7428284050a31) (w 0x2d6c319440586de 0x1b6c28484ff080a 0x163474a843921de 0x6e13e801b1db6))) (q (q (w 0x9f65d886e31d09 0x368436d44059ac2 0x7a421844398d66 0x143433486848863) (w 0x1446247858a8a0b 0xd6a28cc6f51a11 0x3b44669463387de 0x27e487b467f82e2)) (q (w 0x1ac6781835a8d13 0xf4235cc5910b99 0xdbc64f470787de 0x1e2e1bf878a8e1b) (w 0x3ec242bc0991f1d 0x20f436f48ef873a 0xa417b483d8dae 0x84c485402985f6)))))) (q (q (q (q (q (w 0x247e2c88de091fb 0x2822499c4f90b9d 0x39f24a2cf3d0fb2 0x376c1b686b71cae) (w 0x1c5c1e2436d8552 0x9543598dda878b 0x1a2610f86888d67 0x1ade1e788990799)) (q (w 0x1bbc3338d4306ee 0x22d21bbc35304aa 0x2b6c2ec4899a1d2 0x10ac1428fbe929b) (w 0x9fc1374951885a 0x32a40ea427f85fe 0x257628a8ada92b3 0x217a4b1c2df0bad))) (q (q (w 0x92419e485f83c6 0x3f9c478433d8496 0x25d629b8e8492df 0x198e16e870b0cc5) (w 0xcea173c30d05cd 0x1b1443e433b983a 0x25ee05583608e17 0x71a395c72b16d9)) (q (w 0x260e04584f91ec2 0x2ff24c4c48f1875 0x1cac76949998956 0x270e1c68d728e57) (w 0x15824eac2b71b21 0x26426449df804a 0x1b3e0f686ce8993 0x162a4f0c22701d1)))) (q (q (q (w 0x2e422c4c589154e 0x1f1a4f9c319131a 0x19bc6ea47c783da 0x251c0f5883293f3) (w 0x7a44b7483390ea 0x25be834882f10de 0x27f620d89fd1e39 0xaf2501c30d15b1)) (q (w 0x14fa15ec0e305a2 0xb8c6194a078a9a 0xade15b857e9417 0xf422bfc2ad05c1) (w 0x281c36d4a0f80ae 0x1dfc76988f69427 0x286641c89850e16 0x132250dc1dd0bb1))) (q (q (w 0x252a264c83914be 0x302a524cacb1c72 0x122526c8751342 0xed2024c00300de) (w 0x255c7a2406f8b22 0x297e0e0880f1156 0x131a536cedb1e0d 0xc9c21744c789de)) (q (w 0x19642144a71845a 0x10a617d8e4d0552 0x2ec4f3810103b1 0x9c0598a2094fb) (w 0x138c25584e09503 0x2a2e08e8c0a8957 0x246a51ece531479 0x19ac343491b830e))))) (q (q (q (q (w 0x19a44e64a918c22 0x2a562f9902e939b 0x1e3251eca3d1cf9 0xe842134a9d90b6) (w 0x7844034aa18666 0x1a6034884510ca 0x2ab2422c18320ed 0x1a9c4954aa78dea)) (q (w 0x28c63388a309257 0xdda288c6f10a21 0x1bcc4ea43778cd6 0x27e637989f893ab) (w 0x1ab2550c2271541 0x19c466746ad889e 0x2ab63368c689553 0x3c9a559c6f11bbd))) (q (q (w 0x8244654abd8cd2 0x81e1038c429197 0x42ba33fc2190cfd 0x1bbc0444a6794ce) (w 0x1aee2ca86ba8113 0x384a316c6670c59 0x7a44e14ac58452 0x12612780489387)) (q (w 0x2daa2f8c5f11669 0x3a5461c4ac79d2a 0x2b2e22590a69593 0x23e2172c1ef05c9) (w 0x19ac33b48f983ba 0x240e33889028cef 0xa9221cc6e90871 0x10f442e42a5846a)))) (q (q (q (w 0x2626336898890bb 0x102a54ec0031539 0x1bbc12e440b8cd6 0x241e0c1890684bb) (w 0xada16fce9505bd 0xc3c4c142b79822 0xdb6159836c9307 0x2b2a568c2171c25)) (q (w 0x7b409c445388a6 0x262600789888273 0x359a483c0af120d 0x275415b4acb811e) (w 0xdb6374836c856f 0x22c185898d038d 0xe841cd8006931b 0x21de185887695cf))) (q (q (w 0x22b2543c173150d 0x394a518c3011462 0x34121f9c3f707e6 0x8744a84af58a02) (w 0xf7c68d4af79e06 0x2bf611285d887bf 0x17cc4af80011679 0xff464c495f8bea)) (q (w 0xfc47328ff2961b 0x14e029900c9647 0x1d4a18dc31b1ba5 0x2cd627587538c86) (w 0x204c428859b05c9 0x2cf64b68a7510ea 0x3bda59fcc710d39 0x389c4174b498ce2))))))) (q (q (q (q (q (q (w 0x1ccc3c84b4f9fde 0xa64150810f00d6 0x1ae1dd819b033a 0x106a087c90d0ae9) (w 0x17f44df419b91e6 0x48c45e45fd87b6 0x1540df4733905a 0x28920c7c195031e)) (q (w 0xd5c3504195843a 0xed43e9482d8a76 0x35846bb88251ee2 0x127e02f849e876b) (w 0x1df4479c6c91441 0x3c5416e8b72921b 0x56c10d8f80937f 0x2db61bf8c2896b7))) (q (q (w 0x25aa5b7c12920f5 0x86c4444b758dbe 0x2de6293833a96ef 0x239a5bec52717ad) (w 0x29a6534884307ce 0x1c820c7c18f0371 0x3c0c6804b878dde 0x2e6e1ed8cb29733)) (q (w 0x18d631a8a950c7d 0x2a56334850918ad 0x203a022c04501f5 0x3dc42688f103f2) (w 0x41c128835881ef 0x154436e869d0c2e 0x169c22a85890a66 0x123c2d5843f0bde)))) (q (q (q (w 0x41942ae40fb8cda 0x2d8462b853715ae 0x3ec25c84b30c76 0x19b424785ab087e) (w 0x41e1928a9081f7 0x3592192c6510b69 0x90435045898d56 0x15742c38d130202)) (q (w 0x269c29b8b5f092a 0x16262c486348b57 0x17342e884e91de5 0x34742d5843689d3) (w 0x161c0ad83b9068e 0x16d629b86ed1222 0x12540818e5d047d 0xee40ad8ad71626))) (q (q (w 0x1a6434e8437068e 0x16d42c686ff0d46 0x281437689110a6e 0xb0c15244958fda) (w 0x1461dc83b700a2 0x116c55790a50189 0x102438042a58cd2 0x21a444b87b28813)) (q (w 0x16d6004800f0026 0x21cc40881e1109d 0x1b822e8c5b51216 0x78c41888f51382) (w 0x16dc439884f03be 0xc8412d89448dbb 0x96e77283fd144e 0x39c074809f00fd))))) (q (q (q (q (w 0x20a473b826b0516 0x29c451383fd04b6 0x16bc2db8ee5064e 0x23ac783407f8b66) (w 0x16bc0f181df00fe 0x211c783407f8dba 0x1b742d785b700fe 0x1fc4348f0680ff)) (q (w 0x2d9a03fc5af0dba 0x7847d1409f87fa 0x27c6ca8ff504b7 0x2cec0348a270642) (w 0x365203fc5b700fe 0xe6c213409f84b6 0xcfc04f825b87fa 0x282204fc0691676))) (q (q (w 0x94412983a1008a 0x3fd2022c5af0b6e 0x2cec19f809f04b6 0x305c2ed409f80d2) (w 0x95c50485a10002 0x17440348045013e 0x1fc2db8b3b0b6a 0x200c7e388c6808b)) (q (w 0x2daa03fc8c91082 0x113c27e84491bd6 0x1c4c2eb86e30dce 0x186a04fc2d505b2) (w 0x95c1278473189e 0x96e001890284a7 0xcfe12b8c1708a9 0x94c19f8c2d12f9)))) (q (q (q (w 0x1b8c3738715013e 0xb5416c87130bae 0x14242a68ac6813f 0x95c04f8de30a2a) (w 0xb5416c85d70e2a 0x11bc5f4409f9d2a 0x16bc12b8e951412 0x168416a82d91b9a)) (q (w 0x1ea45814253813e 0x214447b8875083a 0x286219fc70b125a 0x25dc47b887514d6) (w 0x424408e870b125a 0x19bc00582b7115a 0x16dc3278637207a 0x17942d085b30b5e))) (q (q (w 0xadc19f8970856f 0x168449f85b70b1a 0xadc774883c856f 0x11742ed81dd084a) (w 0x2824236838b08b6 0x1c1474a8be90dbe 0xc046e682530dae 0xb5416c8257049e)) (q (w 0x27c2d085af059a 0x94e000897c813f 0x95e0ab837102a1 0x235c0af8eb51085) (w 0x27c54b42b79d0e 0x27e12a8401085a 0x2a5a16ac6a71639 0x7b44f9433f8806)))))) (q (q (q (q (q (w 0x22d40f688028803 0x11be7c488bc884b 0x24822d9c2d50abd 0x2b5c00045d186e6) (w 0xf441a989508c37 0x3722327c6ef079e 0x129431146dd873a 0x1cdc33e44a38946)) (q (w 0x157a235c46908d6 0x1d3416a8edb06de 0x274c42f436f9e2a 0x7b44c644a587b2) (w 0x10c60b484308dc3 0x209a382cfab0db5 0x1c2e40e882f03fa 0x174a39bc1f51099))) (q (q (w 0x27441e8857d0342 0x24ac206854b0216 0x10b474289bf0d4e 0x40c438b83a90762) (w 0xb4c12782550b92 0x96a16cc2dd05b2 0x2ec17f8b430062 0x96e5c683ba8063)) (q (w 0x2b6a16ec9c71209 0x26fc1b742ff8fb2 0xec61f58f9a86df 0x15f64118c631081) (w 0x1162142c2851d81 0x15c400e804f0a52 0x27fc6de84c31bce 0x3d3200ec4810f2e)))) (q (q (q (w 0x1094430404f851e 0x342c2598582884b 0x116676585370a3a 0x4ae051812b03a5) (w 0x5ce0b98ed11621 0x130e185808b04e9 0x214215ed0330579 0x2a8a294c96d07ce)) (q (w 0x12e40dd47a9804e 0x18ea03dc07b05c2 0x203e336849318ae 0x204608281010a21) (w 0x207600180b321f5 0x21742a6848b1399 0x20c60078a770ab2 0xd2e76d834b0bb5))) (q (q (w 0x23d443981e3109d 0x213e0f187b2909b 0x122c0388c5700cd 0x221a038c0a1168a) (w 0x1f644a6484f909e 0x18de82586368fb3 0xe6242fc0011829 0x1c943b986bf0242)) (q (w 0xd7c1238751069e 0xf5c092434f81e2 0x1c6c38f87230e76 0xc5445b887f1182) (w 0x2afc4b541258622 0xbe445d8ca704de 0xd3c5958083011a 0x1be430e82930542))))) (q (q (q (q (w 0xf6c4c688ad0cd6 0x47445b887f1182 0xbe618883150602 0x22fc3e986a31e39) (w 0x25ac3448d230db6 0x66442084371d0a 0x3ac08f80ed1046 0x21404380c7024a)) (q (w 0x1cb43bf87eb038e 0xeec3bc87750e86 0xf6c30e83b305f2 0x2161c588b91186) (w 0xd3c38f83951f25 0x71c1dc808701e2 0xa8414c89850eea 0x21420d8cbb0efe))) (q (q (w 0x22dc43f88c107b6 0x21e6538b42810b 0xeec45d80830526 0x26143ba8b91038e) (w 0xf6c4c688ad0efe 0x21446440c7823a 0x31c61584190632 0x2afc014408587b6)) (q (w 0x187437c866b0526 0xc0418c88c912d6 0x28143bf83bb1856 0x2140e28749130a) (w 0x2161ed898d115a 0x21478c877b0389 0x4c43de408587b6 0x38dc43e40c78266)))) (q (q (q (w 0x5bc04e81d281db 0x241c1588cc4824b 0x175c52441999c22 0x9dc175429989ca) (w 0x52175c30f0cfa 0x4c40998e750402 0xbac234867c85f3 0xf6c78c4315861e)) (q (w 0x21d45ed8fea869f 0xd7e36481e503ee 0x7741af85db128d 0x351442a43998d92) (w 0x21f41d985370dda 0x31c472143d78d8e 0x157455786a90db6 0x1c7e59f86da88d3))) (q (q (w 0x105460083251f7d 0x1c7c35486ab08aa 0x23da192c6690dd6 0xc7c19788ad0c32) (w 0x1a7a18fc3010d92 0x105230cc6db18e2 0x1aac22a8ec1063e 0x17c430886190d52)) (q (w 0x25b41928825086e 0x15642ae840508b6 0x423486690982 0x1b244aa891107ae) (w 0x1b1c43e83b312d6 0x11a63758c00864b 0x22b41a28df10f11 0x20c05880b310ea)))))))) (q (q (q (q (q (q (w 0x2bac20a84df0602 0xa9462b845508d2 0x14bc55789a90efa 0x19a419285270a76) (w 0x16341eb87d30002 0x25541d986c710fa 0x4fa192c6c91222 0x209443a88ad03de)) (q (w 0x11a43e980b10166 0x269c26f8f71128e 0x122c03885d718ae 0x243c363887d09fe) (w 0x19a419286c912a6 0x1c7c2ae413f8096 0x11542f8c52f0d52 0x1bac24980c50e4b))) (q (q (w 0x1aa430c855c818b 0x186621b8a650a5e 0x21f409f8405018a 0x24444aa83b30d8e) (w 0x316260896b0d92 0x4fe26084050c31 0x11544d48c870ef9 0x4fc37585f1155e)) (q (w 0x1866334891112aa 0x18b434282ef0571 0x1bac23484890ca2 0x334215cc4ff0cd2) (w 0x249436c42ef8a76 0xbbe1778ec10c22 0x19a4488831f0ebd 0x113c2df896d09fe)))) (q (q (q (w 0xae44128449064a 0x25ac06286c90c32 0xc7e363887d0766 0x1aac76086111251) (w 0x26a43be831f05de 0x186427f82b9086e 0x21f43648669018a 0x3164b583b30d8e)) (q (w 0x1b7c34386ab0509 0xa164888ac91276 0xbbe3088c730dbd 0x17342b285670fc1) (w 0x1284547878513e2 0x11547f586d117ca 0x183c1c5839f07b6 0x3c1436b86db11ee))) (q (q (w 0xbbc760835d0d56 0x14dc29787d30b22 0x243c4aa86c3050a 0x175c4a380c51222) (w 0x1b1c43e836f12da 0xa16364896b064a 0x23dc4ff83db04f5 0x164424083f90ae2)) (q (w 0x1a8c35587d31d82 0x215438285270a6e 0x1c5c3338d43104a 0x21f41b7896d050a) (w 0x31449383b30d8e 0x25ac19285d7128e 0x1e64428427b8d92 0x80441986d1050b))))) (q (q (q (q (w 0x1b244a3896b0732 0x18a4428431f9fd6 0x3fac10086d103ee 0xd760ee896b0d92) (w 0x1df21ccc32f1845 0x214432681250056 0x23dc10281fd1026 0x43641ae812d0732)) (q (w 0x25ac363887d0d92 0x3d9c409439f83ba 0x7940f783a510a2 0xe7c43a88332112) (w 0x25ac19285d7128e 0x2cf21cfc27b0d92 0x2c2c5fc8211043a 0x25ac3648927074a))) (q (q (w 0xd3c1c29060889f 0xecc4288a75009a 0x21d44498953121e 0x1dc849404d8d92) (w 0x71c40980830662 0x21d4493834f1722 0x31422788f7009a 0x26fc4b6839f0766)) (q (w 0x251c363887d04f6 0x1b244b583250bae 0x5a42e187d2809b 0x1b2443a804d02b6) (w 0x13619286c710fa 0xcc60ad8a892099 0x1e1c3978f171851 0x164419885750f62)))) (q (q (q (w 0x2f6c58985270fa6 0x23dc1ed804d025a 0x251c06283b3089e 0x9ec4df896d0bae) (w 0x1b1c43e896b064a 0x2a3a026c39f0d92 0xf6c1c683a917a6 0x25b412782550826)) (q (w 0x25ac192827b137e 0xe7c36486c710fa 0x1aa198c04d1fd6 0x13b43cc88510c8a) (w 0x17342e788630ace 0x27fc3a2872f0f6a 0x2e0c4128de70f62 0xecc2c8833111ee))) (q (q (w 0x3144938953121e 0x26fc4b685d7128e 0x21f44b5832504f6 0x3fac1cf86c90d8e) (w 0xffc63c406b809a 0x23dc197806b209a 0xf5c3e985910662 0x1b1c43e89bf12da)) (q (w 0x25ac19285d7128e 0x18b2035c27b0d92 0x2c9c412847b0dd6 0x1ac43a81231d36) (w 0x3fac1eb87d30b22 0x26fc4b6839f009a 0x21f42eb894704f6 0x249c192896b0d8e)))))) (q (q (q (q (w 0x2b1a026c6c9018a 0x143c28a806b8a5e 0x1ae225806a84f7 0x3b02198d0ff158d) (w 0x23dc78283f90732 0x1b240ee820506ba 0xd764b586c710fa 0x15c42408b831049)) (q (w 0xd742e787b513fe 0x25b42c883310a4e 0x1394493832506de 0x144c7b8827b128e) (w 0x21f44b580c500d6 0x24444aa804d0d8e 0xf6c13143258d92 0x1f4c376845884c7))) (q (q (w 0x9ec0358513064a 0x255448880c5009a 0x136363887d0d92 0x186c6f0847b1695) (w 0x436409481771066 0x29742e38c030efa 0x2b2422b858d0892 0x260472e85ab158e)) (q (w 0x215427584371626 0x1346b483b3124e 0x14dc376891112d6 0x1b244a386c710fa) (w 0x12cc5a2877c818b 0x19b42f185111022 0x2154648843708aa 0x24444aa8b131cba)))) (q (q (q (w 0x3140bbc5370dda 0x1b24363887d0766 0x31c407d85e2818b 0x31b4589869d086e) (w 0x112c354844100d6 0x25ac02683b3018a 0x1b1c43e85370dda 0x1d2410c9060818b)) (q (w 0x191468f849511ee 0x16342d181dd10a2 0x25b42d585db0716 0x1a9c21b83311c1e) (w 0x5dc22a811d0d46 0x114c2ae871f10aa 0x1bb429b80c50b3e 0x1341d986c710fa))) (w 0x1b24488895512d6 0x19142ca8bba818b 0x7dc3b310a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,16616688727486171559200523809223426057),(13,9335174030109292626078),(14,562165579976300144974562315531499812175906),(15,8377647825138995449960361045000223),(16,114910240563337),(20,1071953480082866344),(21,1171591),(22,752189109372567687),(24,71939720325195461930860703),(26,3122240455364105195389349438561857214248787978),(27,869296994677686418),(31,7416311777694326096007),(34,626470203729609513507920936993),(36,53199119357152700186869899),(38,16173719607),(39,128102769434758),(40,52174349017582079009859655311515041832),(41,3813538712263482532463274011779211),(52,864778000343892001),(53,16309199054),(55,37782879903088132489469969),(56,8781587041621451612299),(61,507612242114560930430376452250),(62,774704907479539853),(63,594281946773462707135102500895),(64,123708548309137),(66,309517350985362219609727647761),(67,932341341542858894),(68,73450656103665879947215002),(77,1582191371073917348503010435743750),(79,9335065917327674704024),(82,788223404620783751),(84,788217356233130129),(92,8781582520977380917383),(97,927837191354318991),(98,14697324599),(99,1116980128896860280),(104,932341339932188702),(118,15973703794),(122,52174511276858908223245567086349860904),(123,1008911880117420065),(125,47152719173462603177017403),(131,1121528812326477993),(134,703177750965524787600633831443),(135,27808651527870649867649038),(139,5111763976136230234895521380958364),(146,5903674262249538723979),(147,716156463526002742),(149,5903674260600472608903),(156,34155069282441684479819793),(158,16040878255),(159,5050921703014773365318898576539834),(176,131948911910951),(181,16643940406),(182,7674566194725924208775),(185,986376289995956359),(186,279803768724178326555627741209),(192,75566497788542398319812755),(198,264948488252807814148411097105),(199,4462669911486872350414054800654482),(200,8412728724089973891266),(202,869290946961055897),(204,340321916078682831602156223465171247521926),(205,340322745831888852551484192427410242928666),(212,16040943662),(259,87421711753363),(283,27808651527885493341773846),(284,194621209362531),(285,229),(286,873792345753075846),(287,873796743799586950),(288,124804368777350),(290,864778000343957537),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(297,136354274689230),(299,815239503753166984),(300,309519165923766794971609792538),(301,37783211921946417352228890),(302,601709588411321238805166506118),(303,79167991635984),(304,2089335797133173826439968242941962),(305,96718677547955176427749401),(307,136905574187208),(308,20771479611373918284407259527203119136),(309,8412728724089973784721),(310,11678318759),(311,11275657350),(312,11678310534),(314,71946493676246668789299004826024402958),(315,1621361843598065703),(317,73451135899176674493317314),(318,16980517071),(319,1071952929991278726),(320,8781704123665549222057),(322,9187347830853458952208),(330,1085491219483205826),(332,1080984870673580113),(333,309520072839559989372977274906),(337,163425616307353245215308726278),(338,72846193301955953278075019),(339,10994736881380184383498),(346,9298240006266692165771),(347,8043618172539943247899),(348,73451135930691976011661450),(349,1053944579064430763),(350,579418808948415062281202778248),(351,1053944578930204810),(357,842269348257308807),(362,139104933011625),(364,76473376701747356589293665),(365,62871116281949232206848142),(366,601709890642776143012215996550),(367,1026944424931344584),(370,3579082724898160984081),(371,11142342363015744405542),(373,61151790221315500427210358911792193550),(374,96718677764131256539545629),(375,1121528814340014249),(376,8818385942080457679023),(380,5866744738157469376545),(383,68917073748282959448973457),(394,61151790221315500427250895706485039118),(397,878308042290372783),(399,8265087215303037214753),(400,869290946692645017),(401,1071953480082710663),(408,14094573774),(410,1121528811319795872),(411,8892357563211104788625),(413,37782289539703984942719001),(414,594269858843580798572375916678),(415,76473708544979550105477272),(416,1080969475564880016),(417,596758434119136660111943434392),(418,12765561280206010277919),(420,58337054090517623562469515),(421,1121520013012025489),(422,11585073225236054728730),(423,86745039536134485736423450),(424,11289920815357093109778),(428,102266662445202),(429,6936818043812565958802),(431,945809251753009181),(432,87421443252366),(434,123708548587665),(435,517249969341432039186687935647780430217282),(436,6936818046562083356826),(438,42041744304102182934816051328898687147),(439,139104933011676),(442,121508719665298),(443,1094507216642728117),(444,1071953479747092526),(448,1013431425616593053),(449,29319845682389374684241934),(455,1008893182312103969),(456,136352327991353),(459,29319845682389375690997777),(470,5071191731706911683804820590133386),(471,1523770),(472,9224466517679649759386),(474,70730204155700338406203484),(482,9261116808147917725862),(484,71937986137575208193802382),(485,6936818043812565958807),(495,14020088509751536082989),(505,1139535512979595432),(512,34155069282443883503108113),(514,16980516942),(515,86446239720617418101612566),(516,37782916774041237999403034),(517,72846414644858892733243558),(518,1139547611231699122),(522,1085498366912733360),(523,8458383848189244921429798760701983),(527,95664692748331),(530,864777999537848353),(532,5050909319683858780089931485479054),(536,27505460743210812892766233),(537,62871780292669494613074056),(538,34458075608697675058839570),(539,1917155),(540,1139547607473234090),(546,76171182131326297667141807),(547,1135044561695826115),(550,1135044011537080521),(553,136905507078357),(560,86871620337747),(565,279801350429790208583092281358),(567,981886976972283931),(572,7674750867052342616200),(579,56825306493165181198278795),(587,1053962173398221003),(588,1139547611231297705),(589,75566497788544600430035082),(590,1053962173263995018),(591,1053962173398212751),(593,1630361895557537869),(594,19647221536763092773609498),(595,309514329630138465305336471574),(596,15200626076826045120544),(597,1071970524526592142),(599,5111786262684194522481567974113414),(603,435806883542358030672054009992),(605,136903493427381),(609,8782530966338704681682979587874833),(611,12322933991431280402446),(612,23879015370789649801011222),(615,114912857866383),(618,75565944332148403531309199),(628,8276094665860160089353458796740640),(640,8412670175645416308881),(642,1085497266461343889),(648,1058466323049865370),(649,8892357580805304238225),(652,8080547705979137163423),(656,1080987069898670224),(657,1008923428546789520),(660,1134992874849968189),(661,1522279351851835410),(670,1094495119531794579),(671,1089990970819895442),(676,7158178969948368552070),(682,1139544310682984601),(687,76473745663674068514472104),(692,4612095886679368613917),(693,297135835857880420980431011864),(697,240188176272891670371462545434),(700,264946674495093971136369180698),(701,1013430326843277515),(702,9187347846793156329496),(703,71333560175304735051579531),(706,8117553796212875042955),(708,619045284241150753857628356776),(719,133605764063437),(722,1292566082363932698),(723,8412710713539151020189),(724,76472970792326687528386754),(725,9224466540771608846530),(729,9335174031210213441708),(730,878288799226003489),(733,9335174031211086225629),(736,1135030266232520860),(741,27808651527886044909617183),(744,1139548159443673269),(745,626473226745148367570164220060),(746,67706967134359789363265632),(751,106113677893648),(752,14295441555),(754,1982691),(755,711649014735487006),(758,1008889889078911009),(760,1126036812349481146),(764,58034379909235001332031552),(766,5071204077554521241971179336753166),(774,13282196222757367775272),(778,136355549880520),(779,131957033337000),(781,1094496219311980698),(784,7708172341677700124820318760296474),(789,8377254210081223103721064366563357),(793,58337570689430827004280978),(794,75566645434563579969175720),(795,623997346519066714172261114026),(796,623994324130717173461563048106),(802,837755300987322429),(803,279803768724178321057532600345),(804,2535581007851665260734022372622370),(805,75264487577456443579949209),(807,73450656126184428645122202),(812,616566079062971041391935086764),(815,1135039063399415980),(816,1080994218401956012),(817,130307833176253),(818,1121502421430042769),(827,1085495615113519274),(831,8301904130712389525639),(836,8892357587951122882713),(838,940939013525403965817992208413),(841,5071166967464188801415526418202780),(843,1121529913650340019),(850,13724918087124272185396),(854,9335147007963584798933),(856,477901681577526655508297228434),(857,76473782584190414391574709),(858,10551893412126692392977),(859,75566497648920365718945964),(860,12987070831177367224352),(861,37782879876059936313393181),(862,1135043461982617780),(870,15348200029416728420384),(871,10551830369978246414353),(872,105563317608481),(873,932347937874485393),(878,1121502422638174368),(880,2398346971400487780369),(897,8458074324795364698291946002014234),(898,9224493567318718955706),(899,9224241334398605303962),(901,8265006121922442043416),(902,136904768463029),(903,34155069282441135797829663),(909,14351864145614343323654),(910,37783101309053563100954672),(912,16778911919),(913,14315123789751604543522),(914,619045284241105700817179525306),(915,842260552030011537),(916,15089887040847405711394),(917,279807093454649707523289243680),(919,3547451),(920,37782916774058281973399612),(921,981868287690530839),(922,837768498281513018),(923,8264843959344669401113),(924,3547409),(926,3547417),(927,136905506594969),(928,115460734697624),(929,3514653),(930,3547421),(931,3121439),(934,139104933011640),(935,3547423),(937,309519165923789306921090285597),(938,2535541388330057441329611268161553),(939,878975210514106519097813827618),(940,788217906391629969),(941,139104395681967),(942,14942313105852063088706),(943,616566986126356214876518875309),(945,10469433372),(947,3481903),(948,136902151053472),(949,34155991687194967395319822),(950,869291496649785497),(952,3383607),(954,3383611),(955,1121502422705283232),(958,80273610948710),(963,3547457),(965,19647073926784454924361742),(966,589322330480304826479157575814),(967,1121502422235340957),(968,15052993570294320398402),(969,87421711687819),(970,1013416029702013078),(971,3383631),(973,3481935),(974,114912455286937),(976,3514715),(977,1504246261308645390),(979,87971601793177),(980,1071971074416238727),(981,66496823744058005491163275),(983,986403780672577675),(985,702641815480746012),(989,3023201),(992,1053922586415644778),(995,34155069282443883503075345),(996,34156139382775536758947882),(997,3416427),(998,2974043),(1000,517249969260297448407461202620828797698114),(1001,1785946),(1004,68917073739262014017183889),(1005,1135030266232520905),(1010,123709018448075),(1011,11585118278274758623261),(1012,5534437603311664840718),(1014,3416445),(1015,16980533486),(1019,3383659),(1021,9335142496116747673801),(1023,13490135175),(1024,864786795631353905),(1029,27808651491859996669722653),(1030,309519165923766780676683456544),(1031,9224435015573411848331),(1032,1058466322848080019),(1034,1008911880251736097),(1035,874044004309795995606527475792),(1037,123314123386405014953541657),(1038,113812004266123),(1040,684627416971264024),(1042,1917034),(1046,1126033512673534099),(1048,75264672261088106744578187),(1049,1008893188150968353),(1050,86441110935733452277014553),(1051,15827815375333176762400),(1052,10551893420373096783894),(1053,102815008792729),(1054,1121523863450353816),(1055,1026919683100868776),(1058,842260551895662620),(1060,123158188507169),(1061,9224245841297908424861),(1062,1031429878388588577),(1063,58034195383254618657267743),(1065,616566683526024983688022450370),(1066,1126033512673722554),(1067,23878683261842879380979743),(1069,8781587041620981850251),(1070,9187564041576040202424),(1071,8154442781860648566985),(1075,131957033074838),(1078,14508844018487257410486286),(1080,8892402596457726746766),(1083,19646778751849431402987537),(1086,1982578),(1088,56523185741240115067994166),(1089,837749804301860922),(1091,864771402066083904),(1092,720662262310920328),(1093,927821796849270862),(1094,981864992377716826),(1095,1008886590141939808),(1096,1008927827197239452),(1098,8412670175645214982294),(1100,111230030769548350676860982),(1102,75566497644411818020651146),(1103,68008718901850589315121288),(1104,34156139261156903793066016),(1105,1135006073687965820),(1107,1058448728715944075),(1108,13023883251232220504078),(1109,8264925050529462878257),(1110,1425454),(1111,1008911879848984609),(1112,240188176272882651624517132311),(1125,8117283551094550700171),(1129,68917073748282960456048834),(1130,5111642646223656232253288860467334),(1133,869298093920854161),(1135,869282149592932502),(1136,11142342353119804121105),(1137,19647110820264355939139598),(1138,16644522042),(1140,16980467758),(1142,1139544861378617517),(1143,1121529913448865973),(1145,80273610948711),(1148,68008977151764571309482017),(1149,1013412731167154326),(1150,76472970819346635487961241),(1151,131405532422278),(1153,70730204160225930346872970),(1155,619041959141514777595122802827),(1156,1878051628255952970),(1157,9335079445721024839840),(1158,9799024774),(1161,864778549764112448),(1162,1126033512673812693),(1163,76171551124784806201032882),(1164,24181431311140196295327758),(1165,986391134678147231),(1166,1134987379708313724),(1167,106390084321065885076414496),(1169,38884462527692584542482336373040078880),(1173,1139547611231699154),(1175,139103321694353),(1176,9335079445720152137873),(1177,12987016787981905428497),(1178,123709823377565),(1179,139103321710749),(1181,1121530461728391362),(1182,9335137994166656057504),(1184,16644784218),(1185,27506087995559712257204238),(1186,9335079445720152088721),(1188,557105359801759038414996586510),(1192,8412584595705812050080),(1195,1008893188151312417),(1196,5903674262249538633782),(1198,72846193360510446223368386),(1199,1139536614437535858),(1200,106115288629401),(1201,8412728721890749251778),(1202,121510330359961),(1204,1982519),(1205,248),(1207,1008911880251703329),(1209,4543737650481146651058823999266847),(1210,1794259),(1212,873796744672108682),(1213,113810125037713),(1214,2031858),(1215,5111761502066994175337067939487770),(1216,16309248198),(1217,279807093454505574191325200401),(1218,3383583),(1219,2629919),(1220,75566534722573941461344395),(1221,1121502422235349149),(1222,19647258389713345988214801),(1223,10551947470165694996502),(1224,6420237140058287759494),(1225,1058459725644046478),(1226,1058459725644292241),(1227,1292568830941724704),(1228,7564079388915934544008),(1229,3383599),(1230,309514329630174494103362068497),(1231,279803768724178316658479456278),(1232,1080943082252017745),(1233,1085473625619144864),(1234,71939720325196013834436806),(1235,133605428519114),(1236,130855844044935),(1237,623994626362167563072124059817),(1238,68916594069877852527411339),(1239,1126033512673271955),(1240,1126003273486254123),(1241,3023151),(1242,11806425149669892284448),(1243,14206428078128464511811598),(1244,12987016787981636935697),(1245,13288808583),(1246,10551947470165694996494),(1248,121),(1249,2398324453952106733582),(1250,1008911880251637793),(1251,8965991420966902775942),(1252,16913465468),(1253,14027399318),(1254,72846193301955953345216706),(1255,14508844018487257410519054),(1256,102266997989522),(1258,1058449279075737739),(1259,1013416029701955726),(1260,9335178538109382574258),(1261,15772377263),(1262,19647258394216945615552526),(1263,10067452039),(1264,62871263855890825760309384),(1265,132506252337312),(1266,87971601784974),(1267,932341340871843994),(1268,878307482668359705),(1269,5866722219609307922478),(1270,1292586425543950368),(1271,720663361822556296),(1272,3514721),(1274,1445708812874547232),(1275,1085473625417785504),(1276,1058470170803527855),(1277,31738103154494604124217358),(1278,309520072249192106574746091552),(1279,3383643),(1280,279806791223248854758038175773),(1281,111225787599529898595065903),(1282,3416379),(1283,1103514964244193426),(1284,9335079445721964413122),(1285,1126031863943118895),(1286,9335178522163108225184),(1287,9224218816399394578571),(1288,139103322202272),(1289,9187568539678109270162),(1290,106113543651481),(1291,75566497793053148128592076),(1293,15101296673),(1294,1076484020094230688),(1295,16644685902),(1296,80273610948662),(1297,3547439),(1298,869290946961080477),(1300,9187491964736656015496),(1301,1121529910227468455),(1302,932333094467485835),(1303,932347937941610635),(1304,932338592024764462),(1305,139105000005820),(1306,16644292638),(1307,788217906391629963),(1308,720663361889706131),(1309,842261101920067731),(1310,75566829654279947266908328),(1311,9335178507319298637978),(1312,1589797059895279630),(1313,842260551895662682),(1314,842269348257251467),(1315,1597590),(1316,1080987069696835665),(1317,932341340804694166),(1318,4868169537453908160731639007363094),(1319,16644833376),(1320,1085473625686343855),(1321,1076488417939357864),(1322,120407261962387),(1323,34155733468823776722681870),(1324,3416411),(1325,1071971074416648334),(1326,139104933011688),(1327,37221913397625977273618626792856477718),(1328,1085473624679514269),(1329,8154330176473512747144),(1330,5111783787106199801156788100366530),(1331,9224426000128558121099),(1332,1135009371148263485),(1334,9187491975184768041105),(1335,14508844000472858901004302),(1337,623996742093050394451981467816),(1339,16711983288),(1340,3481969),(1341,1135030266030686301),(1342,932341340871843987),(1343,1135039063399211180),(1344,7637740259473471168566),(1345,11806208971939372072977),(1346,19647110820272602746191886),(1347,986375740105891990),(1348,87421711761561),(1349,45640528773177699329105946),(1350,7637699726526800527495),(1351,37783211921949166198521888),(1353,1135037413930401964),(1354,1085491219147350155),(1356,75262421235841874316984368),(1357,2170465435547780508135207559380998),(1358,71938761044959085263569035),(1359,11142315338119445266446),(1360,869298093518168209),(1362,71939720181062681064751242),(1363,990912328639144095),(1364,932356186829086859),(1365,76171218835662161023672476),(1366,1058460275534192779),(1367,8892357580805304344770),(1368,16779190318),(1369,1058466873409249419),(1370,932333094467477639),(1371,1058466322848465038),(1372,8264857500385557954656),(1373,9224444022773874024587),(1374,1085495068646301872),(1375,76171514199768713148104873),(1376,115462009725075),(1377,3481963),(1378,123708950913169),(1379,14094549192),(1380,15638085838),(1381,4169432591649756012561),(1382,137453651910810),(1383,132506252443855),(1384,123708950962321),(1385,14020088508102268911676),(1386,13893181590),(1387,133605361270938),(1388,13577366650333239574576),(1389,8412728729038447247554),(1390,7084252354570109820987),(1391,133605831172277),(1392,11208409223),(1393,1368199),(1394,120407194755214),(1395,8412584594056007590023),(1396,115462613680263),(1397,1026942225236975816),(1398,106696890622551815101317200),(1399,16710967353),(1400,864792845294567576),(1401,1121530463741837512),(1402,71939498937244980926881927),(1403,8412584595705207955609),(1404,1715930838837313578),(1405,932356186829086879),(1406,123709823656093),(1407,106115020226720),(1408,4219236424356049666835867795292294),(1410,720663361889640587),(1411,15101173920),(1412,9224241334398806737050),(1413,106115221528736),(1414,9335178534809304047797),(1415,1013397337668722827),(1417,16309248150),(1418,1292583126337929242),(1419,1094498968963555482),(1420,1013412731167121555),(1421,1058466322915647686),(1422,16712106153),(1423,648548036309671951),(1424,783705503623798799),(1425,9334921798841533825192),(1426,1126020317460406426),(1427,27808651491856696322809878),(1428,18136064199188913963876366),(1430,76171551124784806201295058),(1431,11806479192865420607517),(1432,13356005721448725102666),(1433,869298094524833945),(1434,309519165923789306371334471709),(1435,10551803340134145040406),(1436,16309403835),(1437,711654513233231905),(1440,12765709902292852490266),(1441,932341341542793350),(1442,1071971074416271499),(1443,29319845736440270149648410),(1444,932341891634380939),(1445,1589814654229102662),(1446,34156139369260889183739936),(1447,8264852999535111446559),(1448,1139516820946149533),(1449,16309403883),(1450,16309379279),(1451,16779141327),(1452,75264524673627466696597649),(1453,66497856833785376866967579),(1454,1589839395724034140),(1455,1720455),(1456,1071971074416656519),(1457,1071972173928284295),(1458,76473782561672416254984396),(1460,139104932995265),(1462,96718677547955176427749399),(1463,6789108968389117878408),(1464,37783212016548400826384464),(1465,1139547611231781084),(1466,1900728),(1467,707149264002883720),(1468,63775449080547921094746137),(1469,131957033336999),(1470,12766097227253968789533),(1471,114363102257291),(1472,123708817023135),(1473,16309428459),(1474,29319845686895725909377038),(1475,133604555841711),(1476,16779190507),(1477,9224241334399142174874),(1479,123617277192009961460531234),(1481,96718234826095207838384153),(1482,4612172457219889520669),(1483,8117288055794293702795),(1484,67706967156870089911959585),(1485,37782916774043986778521632),(1486,1914091971287842864),(1488,8458383848191200402402953375744026),(1490,981886983818403975),(1491,34155069322960886986653713),(1496,16779190479),(1499,27808651527870649867649046),(1502,1860037229746470938),(1504,136904768422005),(1505,1622039),(1506,71938244396500788295458962),(1507,13318999627365622546498),(1508,87971601719431),(1509,123705729687694),(1514,14020646961052125724729),(1517,14094164121),(1518,9335079443521531822237),(1519,1558361475721683018),(1521,8597011493599558443158),(1523,14020088509751939129436),(1524,133055538430150),(1525,16175161531),(1526,1085473625686147217),(1529,720663361889706126),(1530,139104530219221),(1531,8412584596254762442891),(1532,1085473625417654417),(1535,37783211944481459865616416),(1536,9224457533571481575594),(1537,1094503916765421707),(1538,1139516821147566234),(1539,1135043461982617789),(1540,9224462010780681977995),(1541,29319845686869884500394006),(1542,9224286370395415986315),(1544,1058449279075721355),(1545,1058452027854921882),(1547,133055538405577),(1548,1558296054712188951),(1549,1126020867819782219),(1553,1121502421899804825),(1554,1121502422705111193),(1555,136904768495769),(1556,11806479192865622130720),(1557,11806479192865622065184),(1560,73450582456301171074187318),(1562,34155991763780352531103776),(1563,10551785325185745502233),(1568,1085473625619234989),(1570,932333094467485841),(1571,16980467919),(1572,41543202663664420536603706685876592778),(1573,70729798237268070836060294),(1577,136905573933257),(1578,15772377295),(1579,1071971074416402571),(1581,282280554205729115229634494482),(1582,1071970520297775179),(1583,1657421977235587176),(1584,1139516820946133137),(1586,1558327940617035802),(1587,8855509140198896779432),(1589,9224493566767822184658),(1590,1126036812349587669),(1591,16308682899),(1594,8781582533071002132619),(1595,103916332540050),(1596,869298093987979421),(1598,1094477525197996179),(1600,136903225057464),(1602,8412728724089839567008),(1603,133604555956371),(1606,8412728728488221728962),(1607,14094557385),(1608,133605361311945),(1609,139104932528309),(1619,13892763783),(1620,716158662817660982),(1621,702630265709109302),(1622,136349642924089),(1624,309514329630138468605683433504),(1627,309519165923712737481087778833),(1628,114859759342597481028821024),(1630,122407096840658888262115334),(1631,8412728729037172129949),(1632,8412728721890346549405),(1633,122105197422654854925770786),(1635,1126002723327918234),(1636,98967590600758),(1637,1085463728873529489),(1638,5111523776171343925250159546908719),(1641,1013412731167154318),(1643,1589821252104241226),(1644,29319845736440270149992480),(1645,842260551895662646),(1646,869291496448450713),(1647,869287647553724561),(1648,869298094323531929),(1649,106114483200145),(1650,1094478076094660755),(1652,869298643206905910),(1653,15637733510),(1654,932325396946477110),(1655,1121529913046163637),(1656,87971601760391),(1657,869295894964723857),(1658,869298644482064438),(1661,71938761044935444219871286),(1662,869296444452053046),(1664,1008893188419747873),(1665,936862535503716487),(1666,1071971074416189575),(1670,19647258443765338347929626),(1672,9298023808193931911324),(1673,873796744135131270),(1674,1080994218401956011),(1676,71939720181062681064857742),(1678,133605831172274),(1679,37783211921949165929889821),(1681,1094498968963334290),(1683,113812541137055),(1684,13892837511),(1685,9150454358653925695640),(1690,73148092629886893682802834),(1691,102815075917971),(1692,5866749245605387747352),(1693,986376289995858059),(1694,594283158208386356740013293710),(1695,8781587041621451587723),(1697,16175194339),(1699,1121530460318736536),(1700,8744666513181148037259),(1702,986391685037899935),(1704,123151745146919),(1705,68917073748277462763585693),(1706,68917073748276362379264157),(1708,1139547611231772898),(1709,927828394320977935),(1711,1572928),(1712,1687630),(1713,1835104),(1714,1121530463943221474),(1716,1966192),(1717,1013423729169260689),(1718,134156727894235),(1720,12987070831177165439005),(1722,1121530461661241528),(1723,1294366),(1726,2064508),(1729,15637995687),(1730,986391134678106271),(1731,986376289995923603),(1734,27808651518889292021841934),(1735,71939498793112749145948328),(1737,16309379247),(1738,810742502202261534),(1741,76171219038350535755694252),(1743,58035339139943329654644769),(1746,87421443252359),(1747,986391134476787871),(1748,833262149740863630),(1749,1134992874514653275),(1750,8264857502583775559738),(1751,9003105614084372316335),(1752,66800715464475091397607563),(1753,596759038582136557562832109744),(1756,8781483441785578799263),(1757,12322906976431257542726),(1758,12322906976431257542670),(1759,87971601817747),(1760,6826088037025628405894),(1761,96217939001479),(1762,9187505475537685807239),(1763,9298253511567613362332),(1765,9298172442926768193692),(1766,1139547611231781052),(1767,76473561182725831608721580),(1768,55617118610871343442477204),(1771,1135028616763613340),(1772,1121502421899878560),(1773,76473782561672416254722220),(1774,115459325362322),(1776,12987016787981905813536),(1777,8892357587952868163778),(1779,12765628834750780792858),(1780,3579078221848289452046),(1782,11585037196439035723823),(1783,13355929156955920621615),(1785,1121502422637977753),(1788,10403102867),(1789,34155991763780350383489041),(1790,1071953480082833547),(1791,941344690761965702),(1792,7121294485151041167390),(1794,9187347845151808798750),(1796,589318098059168901528709841030),(1797,7121168379410651947062),(1799,136903292166328),(1801,123708950970513),(1802,896308694488260742),(1803,1085473625149415478),(1804,1080977166776803382),(1805,869293696008462390),(1806,123709756276893),(1808,927828388281180175),(1810,71939831077705953421156518),(1812,981899631557959818),(1813,132507124932784),(1815,309519165923789313519502458912),(1816,7084252339176946802713),(1817,7121168378859754864656),(1818,720663362090942603),(1821,1080969473349263407),(1822,936862533691826311),(1823,58337459954917691727519774),(1824,1099011914976608434),(1826,8043492070650799120522),(1827,711653963477475462),(1829,37783211917454912755327005),(1830,589328374592853540312551121064),(1833,124806650757288),(1834,16779141295),(1835,1121502422705234089),(1836,619035913590084008211354206364),(1838,16309248135),(1839,1012654900665982928595003260938),(1840,1058466323049701515),(1843,85222285762590),(1844,9335110971467836547242),(1845,623997346519066714172261015722),(1846,123708011520153),(1847,1013416031379914905),(1848,133605361016971),(1850,87421308977176),(1851,810742502202212376),(1853,1053941280395296874),(1854,1026919682631098536),(1856,113254932537383),(1857,942134),(1858,242),(1861,1139516821147631786),(1862,136905372278937),(1865,111527207249060129654824974),(1866,195),(1868,115),(1870,80273610948663),(1871,8781442908838706634886),(1874,1139544861982597307),(1875,98967590600851),(1876,16175194158),(1878,1053944571010342955),(1880,1008905284121591904),(1881,702645114417979425),(1886,225322920576877649162462814222),(1888,98967590600806),(1889,16980517057),(1890,264946673646399610962649014289),(1892,133606300934345),(1893,133605361328329),(1894,133606300934298),(1895,869298093987979409),(1897,11806425149670160719904),(1898,11806208974138932191257),(1899,23878056036510077672480790),(1900,2398328957001978265617),(1901,2040037),(1904,113807104753718),(1905,4868293345967603203088656224075916),(1906,869298093920878737),(1907,869298093786661009),(1908,123709018071193),(1910,10551749296938616569873),(1912,1013416029702013070),(1914,106390084321065885076029457),(1917,8412728714191080497297),(1919,34458075608697675394416658),(1920,16779190447),(1921,106115020071065),(1922,136905506693301),(1925,1441249191900184608),(1927,12765583798204147130397),(1928,8412728714190879137937),(1929,68917073743775511530963089),(1930,1139547611231649980),(1934,14020088509750865256508),(1937,122406174417886809864421391),(1938,1085497268340654256),(1941,136905573802137),(1947,86441553765684210439553055),(1948,11142306355109513519118),(1950,123709823328401),(1951,66497856833787026402869393),(1952,623997344747949569275357003930),(1954,14508844000472858901004305),(1955,66497856824778177679360139),(1956,2398346971400487747601),(1957,8781708637711678005421),(1959,1002758937318736161087940681743),(1961,1121528812259319953),(1965,137454323122290),(1969,279807093454708262015361998880),(1971,869295894763380881),(1974,792357796324418850233786949664),(1975,9664126992),(1976,1179664),(1978,16644276252),(1979,1585388571379499040),(1980,309517351944682983435171766286),(1985,981871590655615111),(1986,1103507265045233832),(1987,981886983952621703),(1989,23878388113937700028153887),(1994,166029410197518),(1996,8154420235271450837128),(2000,7859141725703172726920),(2001,810742502202245148),(2003,76171219038350535755800752),(2006,12885426231),(2012,32342344752912628957028366),(2017,10551803340134145040398),(2018,32342344752912630030786589),(2021,1139535513248047272),(2023,8855504605810728960144),(2024,76473782561672416254763189),(2025,869298093987930257),(2031,106114214731921),(2032,1080943082251624495),(2034,869297544030847121),(2036,711652310518341665),(2037,1245208),(2038,981883686357368922),(2039,711654513232846881),(2040,869297544030838929),(2042,810742502202146832),(2043,54408008319310178454085665),(2044,1139516820207952017),(2045,1121502421430018193),(2046,106113543643278),(2047,869295894964707473),(2052,264946977058585738679398121486),(2056,1085473625686122641),(2061,564558995374124356240726499467),(2064,9224241334398806630539),(2065,869295894494912657),(2068,932333094467510411),(2070,986394431937814670),(2072,16040960227),(2077,67705712670180088998838368),(2081,10551947454772330766350),(2086,981870487519322139),(2088,15237573604870793191453),(2090,1094495119800336578),(2091,8458383848191200402402401539301402),(2095,16309198998),(2102,842260551761551505),(2104,7637740263871517638790),(2105,57128054056024804384047118),(2108,1058460275534078091),(2111,56825306493165181198278796),(2113,1269907),(2115,941365585173987462),(2116,864777996719628321),(2117,58035339135439730027274273),(2118,62871558931738411075223692),(2119,114912791158918),(2122,1085481323207377038),(2124,113263053447302),(2127,1085496716705276043),(2132,73450656270311162935525526),(2133,16309313743),(2134,626472924366137529570531336386),(2136,7859263322892843270280),(2137,623997044361407779714067169424),(2139,128106930692230),(2141,34154552733070276633559054),(2142,13577312604388730609711),(2143,68917073739271363154796738),(2145,13087522968),(2146,5050921698178590426475167734767767),(2149,37783101309046414865981457),(2155,589322330480286812629598584966),(2156,16308756627),(2158,115462211027079),(2159,114852565058373786924490781),(2160,44131105699797613446176793),(2163,136904567160984),(2166,123709823377561),(2168,1094498969097773234),(2169,123709823656095),(2170,8855279415932480438384),(2171,8412728717491897106589),(2177,137455262523578),(2178,73450656270317760810721474),(2181,932332544376094855),(2182,113810125045895),(2184,64078972100324597892792456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d447b813910e9 0x1b5c35180fb15fa 0x272c239838b023a 0x1f4c0268d691902) (w 0x149c1b7896d124e 0x175c1358f710662 0x1ac48880c50002 0x2554363887d12d6)) (q (w 0xf6c21841398d92 0x87c47b88751fd6 0x1a8c07d8afd041a 0xcc4293813915e6) (w 0x255402685d70bb2 0x41b7896d0fa6 0x25ac363887d018a 0x2a2436841398d92))) (q (q (w 0x27c42ba8de102b6 0x1bfc3f587f313fe 0x35a436488f707b6 0x3143e98591009a) (w 0x2a847b38ec082ef 0x20cc84483d5074a 0x1ed43f58de11e3a 0xd1417289ff1026)) (q (w 0x251c2c8887502d2 0xb5c08c81be85cb 0x1da42158ec1074a 0x5da192c20b18f2) (w 0xffc76041778d46 0x5dc10583250ed2 0x1346b482e521b2 0x25b403589270fa6)))) (q (q (q (w 0x251c062800106de 0x1aac35186c90272 0x5de4b586c710fa 0x3c7447b83d50649) (w 0x1edc3c387ed04c6 0x3dc41008de10f7e 0x1df47f581191196 0x1346b490d917b6)) (q (w 0x251c2c8806b124e 0xdbc4b687d30272 0x1a8c36480c50002 0x149c5af896b0d56) (w 0x98e363887d02ee 0x129c4198c272111 0x2b2408e826310ea 0x1f4c0bb85270aba))) (q (q (w 0x314000836f12da 0x13ac4b586c710fa 0x1346b48139128e 0x20da0bbc6c9124e) (w 0x1bfc29387f306be 0x5dc428864501f6 0x1346b483b30d46 0x4e44a38591124e)) (q (w 0x41b7896d0fa6 0x25ac363887d018a 0x3cac47b41778d92 0x37840fb81fd1fd6) (w 0x2094375862b0f6a 0x2144322904d04b2 0xecc363887d0d92 0x16444b5804d1ad2))))) (q (q (q (q (w 0xc92131c0c50fa6 0x2b241ff88330a76 0x1b6c36b8ec1074a 0xb960358f05163a) (w 0x204c0928da50ef9 0x1b4410290d9025a 0x77417288f72112 0x4e44a3817704c6)) (q (w 0x314000836f12da 0x249c4b586c710fa 0xdec02842e58d92 0x32e47698ad3062e) (w 0x35a41ed8cb10832 0x16443648953009a 0x21d2028c0c50fa6 0x149c29d8345064a))) (q (q (w 0x1b5c7608ac907fe 0x14447b8f05163a 0x1e1c39789ff0fda 0x37843df87b50f6e) (w 0x16440bb826305ca 0x25b409c894709d6 0x1f4c0268d6906de 0x31400086c9124e)) (q (w 0x1b1c43e896b00d6 0x1a6c29d8c7680a3 0x4e635386e31256 0x1441d990ab0e09) (w 0x1b1c43e86a70dc6 0x2db44c7417792d6 0x5a420b834f0f02 0x1b1c43e88752112)))) (q (q (q (w 0x23dc1ed80c50fa6 0x98e364817712da 0x319c4d48493095d 0x321c23984370cda) (w 0x99c3828b1d0dae 0x1341d986c710fa 0x144364891112d6 0x48c4c742e582ee)) (q (w 0x116c23989a4862f 0x1bac13386d70892 0x1b1c43e82e50e2e 0x144062896b009a) (w 0x1df40588d3e85cb 0x26cc4704325a1b2 0x3dc47f0829d0cf2 0x1445bf8071115a))) (q (q (w 0x1b240bb896d0c86 0xc7a1aec04d1ad2 0xc5c40981dd14da 0x35a4511874f11c2) (w 0x21d406287d3009a 0x156422d8455064a 0x24444aa896b0d52 0x1c5c172868f16be)) (q (w 0xa747f586c900a2 0x1b1c43e86eb104a 0xf7c3ab823886bf 0x1f3c3fa8def0dfa) (w 0x4a417b88ad06be 0x21d41ae877d057e 0x224c4a983b3064a 0x2d7c2ae87170d46)))))) (q (q (q (q (q (w 0x25b437588250c86 0x1aa422a8d6902ee 0x1b24488895512d6 0x9cc1278b7b0c0a) (w 0x156422d86170512 0x1b1c43e82e50d1e 0x251a11cc04d00a2 0x13940c88b710b22)) (q (w 0x24444aa86050472 0x1a8c02880c50fa6 0x190c4b582e50d52 0x1b1c43e86eb104a) (w 0x35a4364817712da 0xe947f54239809a 0x173c102820111ee 0x251c7b8859115da))) (q (q (w 0x25ac27281910a02 0xbde364891112aa 0x263c18f83a52111 0x16445f387f50e9e) (w 0x25ac0268d69128e 0x5dc4b680c50fa6 0x1b2443a82e50d46 0x2f9c3a38b36863f)) (q (w 0x2c1c2c6885103ba 0x21d418f8c8d1982 0x8e436f82f7064a 0x190c08e845b08aa) (w 0x20942ae855916be 0x35a438b86eb0d1e 0x1f4c4888955009a 0x5dc4b68051018a)))) (q (q (q (w 0xb9435486a30d92 0x8e6363887d12d6 0x41347f58c3710e9 0x8941d2821910a2) (w 0x1e1c3a78c2911ee 0x7741c586fb0fea 0x32342ed86df0b1a 0x144062891112aa)) (q (w 0x1a8c364817712da 0x21f44b582e50d52 0x85416d42f78d8e 0xcb443a8ecf0156) (w 0xe8c7f58ec1062e 0x173c47b89a1074a 0x1aac028804d1852 0x25ac363887d05ca))) (q (q (w 0x25b406287d30b22 0xb6e1c586c902ee 0x1b4410081f70509 0xa164b586c91fd6) (w 0x3ec40981250ef9 0x1584293820508be 0xe940968bdb11ee 0x1b1c43e90d9050a)) (q (w 0x14406287d312d6 0x1a8c364817712da 0x20ca07dc1dd05ca 0xb6c07d8263074a) (w 0x1e1c11c896b0dbe 0x1fcc4f887f50e9e 0xbdc4a385910df6 0xb9435180c50fa6))))) (q (q (q (q (w 0x3ee364817712da 0x190c131cb571049 0x1440268d6901f6 0x8e4364817712da) (w 0x122412783ac81f7 0x1df464384550c2e 0x19b44078e551352 0xecc3208643104a)) (q (w 0x24444aa804d1ad2 0x1b240bb896d00a2 0x8e4363887d0d52 0xb6e172896b01f6) (w 0x11540e580831325 0x2154707811d086e 0x27fc1a285270aba 0x1fd43f589a10e9e))) (q (q (w 0x5a416d86fb16e2 0x1346b483b310ea 0x1a8c028891112aa 0x8e4363887d0d52) (w 0x25ac07d86d50c0a 0x3143e9859105ca 0x72e364817712da 0x268453c8c5f19e5)) (q (w 0xb6c37d8b710fe2 0x1814351804d1ad2 0xb944b580fb0daa 0x25b406287d30b22) (w 0xbde0e586c902ee 0x22b43388d2921ad 0x2a644d0830d0156 0x24444b58d6916e2)))) (q (q (q (w 0x1b1c43e90d90d92 0x2ab44d4877c863f 0xc7c32188250cda 0x436417b88f707b6) (w 0x1b1c43e85910396 0x3143e9804d1ad2 0x1b240bb896d00a2 0x3ec36a86050d46)) (q (w 0x66a07dc2e512d6 0x3dc4322904d0632 0x85c106835911ee 0x35a41d990d90432) (w 0x25b406287d3009a 0x163411c86ab02ee 0x244402886a9191a 0x251c2ed81dd12aa))) (q (q (w 0xb944b586c901f6 0x263a0cdc6c710fa 0xf6c1a78a8f06fe 0x1a8c364817712da) (w 0x3143e9816905ca 0x1fd43a783168397 0xb6c11586fb1fd6 0x66c43a81cb11ee)) (q (w 0x32342ed858d03ba 0x24444aa80fb128e 0x25b402880c50fa6 0x1aa435186c902ee) (w 0x1b1c43e896b05ca 0x7bc4588a4c81f7 0x1394026887502d2 0x251c2c885011ee2))))))) (q (q (q (q (q (q (w 0xb9435480fb0322 0x2444363887d12d6 0x3143e9805112aa 0x66e364817712da) (w 0x1edc3f68be704c5 0x1a8c0268d690b9e 0x251c2c884e50472 0xb9435480fb0322)) (q (w 0x2444363887d12d6 0x3143e9805112aa 0x316364817712da 0x23dc09684cf1ff9) (w 0x66c0628205050a 0x64428089471ee2 0x1b24488895501f6 0x25ac17286a900a2))) (q (q (w 0x1a7a028c6c710fa 0x1f425f40c586b2 0x4e478a407d893e 0x27410a804881f7) (w 0xfec1ff80108093 0x4e610b87588023 0x39320bbcae10791 0x82c5d2419b8846)) (q (w 0x72e09981d903b6 0x19da11cc20b1b7d 0xaa40144263859e 0xa163358d9b049e) (w 0xa452882a90cb1 0x38ac4b58abf0336 0x363a0cdc6f90cd6 0x10bc57f89a3051a)))) (q (q (q (w 0x66c146c66b1c56 0x37f20cdc6f9050a 0xb3c15f8a730506 0x3e9c0cd866b0cee) (w 0xa1637c866b14a2 0xa415f80031d3d 0x3e9c1428abf04c6 0x66c33586f914a2)) (q (w 0xb6e2b681ca850b 0xed4289806b1d09 0x329c2b68d630b22 0xbcc004832305b6) (w 0x1a140cd828104de 0x38ac32c867705a6 0x6f216dc66b050a 0x148c28e8119082a))) (q (q (w 0x2d405c8f870462 0x2e606a866b000a 0x4fc21e80130189 0x2fc27f8f010dee) (w 0x38ac0cd856d0df2 0x10dc142839d0cd6 0x42dc2b040bf81aa 0x2e405f80bb039e)) (q (w 0x254434282db154a 0x98c15582d305a2 0x196436a839d0cee 0x38ac2b6860f074a) (w 0x2e6142819b0cd6 0x176a05fc2231df5 0x1112062c5d912ba 0xacc33786371cd6))))) (q (q (q (q (w 0x1ba451f40d58de6 0x66e143842e827f 0x6f61878a411265 0x4042111c77712a1) (w 0x2dc0e5423187de 0x72e3c382ec816f 0x2e12131c1b102b1 0x162c2c3847b0b1a)) (q (w 0x1ed47bb8582850b 0x71c48c898508f6 0x5a142c28502b6 0x32e41f280ef02ce) (w 0x106c0e481c70196 0x1d3c39c87ed1506 0x173c3df87b70f0e 0x5e045830b0b22))) (q (q (w 0x1382065c22b0bb1 0x19ac34382fd1b06 0xb4611585da81df 0xb6e35a808d0f45) (w 0x3c2a029c05303ad 0x19043d886850f0e 0x16545ca81630aee 0x34ac6cd42e587b6)) (q (w 0xbb633583291f4e 0xcc217bcb5310f9 0x2b3c2eb8de30a5e 0xa9622582a485fb) (w 0x15442a58e4121e1 0xf6c5ea8c28862f 0x4f46b68000863f 0x10e45914323970e)))) (q (q (q (w 0xfc41118769013e 0x88e8828000813f 0x12cc85987fb0a3d 0x16cc4768704864b) (w 0xd3e78286e30d4e 0x20821aec52f12d1 0xd7e3c98bc91b7e 0x1c2a1bdcd5910f9)) (q (w 0x20bc7f4841306be 0x21f21afc1dd0bda 0x2e0c43e43859a3a 0xe7e20b887c8733) (w 0x236401808d1175 0xeb621f843b13f1 0x22fc45e818d1149 0xed646388031176))) (q (q (w 0x21ec40c81ef129d 0xf5e76d82de8793 0x3e121efc6ef10f9 0x48c7f543f98bea) (w 0x7842d28fc28827 0x137a20ac08b02ba 0x21f220bc6690a12 0x1fbc43e44318d42)) (q (w 0x1106765887c8873 0x111637186af1fa1 0x112e4eb81931de1 0x110e21e8443158d) (w 0x113e0008ec915b5 0x3e9a22cc9d910f9 0x21f2146c42d051a 0x1a6c43e4469922e)))))) (q (q (q (q (q (w 0x126c0858d84892b 0x31f443e449f8dea 0x143e637887c899f 0x384c3ec80011e79) (w 0x1452291c87d0a2b 0x21340ee85159d2a 0x15b640a824500d2 0x1fe22bbc35f104d)) (q (w 0x207a2c1c7fd03d2 0x160e2c181ff03da 0xee60b483db0771 0x161624885a70b09) (w 0x97e12f808f1d01 0x8b425d8e9514d9 0x162e1ce8c928977 0x21f229bc53710f9))) (q (q (w 0xd4c43e45bf8dda 0xd561aa887c86a7 0x21f22e1c6ab10f9 0x1a7443e45e38d32) (w 0x17d634f887c8bdb 0x21f2308c6eb10f9 0x1a4443e4619938e 0x14fe345853e8c53)) (q (w 0x21f2315c6e310f9 0x14bc43e462d8d4e 0x14ce299887c8a5f 0x21f229ac53510f9) (w 0x1a5443e453b8a76 0x1936347887c8c6f 0x21f2347c6a910f9 0x28ac43e435786ae)))) (q (q (q (w 0x1a5656b887c8d23 0x21f22f2c68b0bc9 0x2cb443e4699962e 0x1a7659c887c8d37) (w 0x21f234fcb7310f9 0x167c43e46a18d5a 0x1a9e3458be88b3f 0x21f2354cbf510f9)) (q (w 0x245443e45558aaa 0x1ab6636887c8d57 0x1132357c98110f9 0x1a2c60b444d8d16) (w 0x14f629e887c8d6b 0x21f2368cc8710f9 0x2d5443e46d59922 0x1bae691887c8dc7))) (q (q (w 0x21f2376cadf10f9 0x33bc43e46ef9aca 0x1be63458d348def 0x21f237dc68b1811) (w 0x339443e47059862 0x1036206887c8e17 0x21f238fcdaf10f9 0x35b443e472d9cba)) (q (w 0x1cee6e6887c8e73 0x21f2223c44710f9 0x3b3443e47479ce2 0x1d5e589887c8ea3) (w 0x21f23accf1510f9 0x2e8443e474d8e9a 0x1dde345897c8ee7 0x21f23bdcd9310f9))))) (q (q (q (q (w 0x371c43e4789a0aa 0x114e229887c8f33 0x21f23d1c68b2165 0x431443e47bda152) (w 0x1f664d7887c8f9f 0x21f2000c00110f9 0x269c43e47e190aa 0x226044887c8fdf)) (q (w 0x21f23f8d10310f9 0x1a5c43e47f3a1b2 0x97612e887c8d2f 0x21f224cc49910f9) (w 0x297443e47f99256 0x16ee2dd887c8ff7 0x21f23fecf0510f9 0xddc43e481591de))) (q (q (w 0xdb6345836c86ef 0x21f2417c68b1425 0x28f443e4833a0ae 0x21363458a06906f) (w 0x21f242acc6b10f9 0x157c43e4863970e 0x16ce2d9887c8abf 0x21f22d5c5ab10f9)) (q (w 0x2c3443e461b8c36 0x193e327887c90e7 0x21f216ac2d510f9 0x20b443e48979806) (w 0x17f62fe887c905b 0x21f22c4c58910f9 0xec443e40fb81f6 0x9ee13d887c8763)))) (q (q (q (w 0x21f21b7c36f10f9 0xb7443e45f18be2 0x22c682f887c85bb 0x21f215cc2b910f9) (w 0xbf443e406b80d6 0xc5e18b887c85fb 0x21f2191c32310f9 0x1a2c19242238446)) (q (w 0xd3e1a7887c864b 0x21f2345c72510f9 0x113c43e4445888a 0x15b62b6887c889f) (w 0x21f2392c73f10f9 0xbfc79e45158a2a 0x5de099817685ff 0x15e239fc7cd0c4d))) (q (q (w 0x1f4c4128d610902 0x149c2bcc56108ae 0x3a64000855d0532 0x4cc0ec815b042e) (w 0x19bc338866b016a 0x15e23e6cdc3030e 0x19bc0998a4902b6 0x19c43358dc3030e)) (q (w 0x15e65af85270f9a 0x373c206884d16bd 0x1a8c14d484d800a 0x20946b08d7d0e3e) (w 0x29ec74c87d31ad2 0x2134338866f0cd6 0x56c00482a90786 0xf0e337866b027a)))))))) (q (q (q (q (q (q (q (w 0xc74433870d000d 0xf0c17a83cd014a 0x1c5c6e181870596 0x439c3e68ae30cd6) (w 0x25ac05a81d9042a 0xb2e09985790152 0xfe400382f10db1 0xbd4052831d10ce)) (q (w 0x370c87382cb078e 0x8540548ae30cd6 0x2d409981d90af2 0x2d40bb40a592d6) (w 0x3a2c06a40a5814a 0x2f1411f82410652 0xacc337817f0306 0x179416e40a9875a))) (q (q (w 0x19bc1d685ef120e 0xacc37980a9198e 0x2d45f580d4816b 0x29415980a9180a) (w 0x19ac194828c8153 0xa0c1e28f00816b 0xca47158e4d1f4e 0x26aa06ac0a90cd6)) (q (w 0x2ec28e4177849e 0xbb425a8429089a 0x86471586870d06 0x5dc05a8211042a) (w 0xca433580d514a2 0xaa433b40b58152 0x19ac1948e2b0cb2 0x5dc04480b50eee)))) (q (q (q (w 0x38ac05480d514a2 0x2263ad866b0652 0xac41b68e950c31 0x30141f88a33027e) (w 0x2d604480a50dd2 0xf7c385854907a1 0x19c440e8e0881ab 0x29469380bb1496)) (q (w 0x1be437d849e827f 0xa0e0548da70dea 0x17642ed87a30445 0x4e45c08edb1d2a) (w 0x34dc48641398432 0xace0528a37051b 0x1e5c00e84631b75 0x173c32187b5169a))) (q (q (w 0x22f446488c7119e 0x22dc43f88bf1176 0xa0c53d86c50d8e 0x292410581dd0152) (w 0x25ac09c82b3042a 0x2a9a00ec089016a 0x14dc11f848d0b8e 0x29448d8acd0d2a)) (q (w 0x20dc1e9428387be 0x351c36f86370c26 0x29dc1ef84551c1e 0x152434882f48597) (w 0x108c32f82cb00fa 0x29406a83ed0842 0x41d885210422 0x1ac21b882d0506))))) (q (q (q (q (w 0x85400e83df0416 0x2244b581390566 0x4fc74a80b50152 0x2943638cda803b) (w 0x111c126407d803a 0xf7c12084450dee 0xf1c6e084268113 0x10c40e881cd0782)) (q (w 0x90421e831b148e 0x1f41ef8f010112 0x2a400e817f0306 0x165414d4089814a) (w 0x3a2c24a891d0d46 0x43d40448549047e 0x222c03e83df1e02 0x290c12087c120e2))) (q (q (w 0x56c0bf8183108a 0x7605280a9003a 0x2940bf8e9d19b5 0x14dc24d407d8306) (w 0x1b1c3f9877c8113 0x1fca054c0a50d92 0x2a405aca211d32 0x1c2419140a9814a)) (q (w 0x3d6c0d6819911aa 0x740528537154e 0x28dc52280af001e 0xac41e883d30df6) (w 0x17e206ac07d0152 0x35a438e86431142 0xc044128d7d0fa6 0x33ac5ba413983ba)))) (q (q (q (w 0x346d4813905ea 0x3c0424b8a4908a2 0x6ac1fa80670e42 0x7446a8793041a) (w 0x3546638a37015e 0xac41e883d507a6 0x29403e80a91caa 0x36a43a6896a803b)) (q (w 0x1bec390895f001a 0xfdc05780d5198e 0x2a415883d1003a 0x29413f401d80fa) (w 0x2bc158801d0e2e 0x1847a3401d8152 0x37f46758d9a80fb 0x29600187170652))) (q (q (w 0xc0440182050ea9 0x22d47128871117e 0x22ec052826f12c6 0x17cc38b804d119e) (w 0xafc02e800f0006 0xf7c15d81070892 0x197c4b58a93096a 0x18bc74c82d30c56)) (q (w 0x29674c83df075e 0x29446b804d1179 0xf7c2df862b0cbe 0x296169862f1d32) (w 0x315c15f8e9907bd 0x18bc0528a9309fe 0x29413e82d30e2e 0x1ba462b82be8153)))))) (q (q (q (q (q (w 0x2a468a865f096a 0x1c5c31782d3014a 0x2a61158412814b 0x40ea057c20306bd) (w 0x1b1c42040d59792 0x41e3158feb03ee 0x237c02d8df90325 0x1b9c3748ffd025a)) (q (w 0x21040f28861020e 0x1e4c5e48a20820f 0x80443088031b7e 0x4fe0ee813983d6) (w 0x65c315857d0eed 0x41e083813f0806 0x1e4c6d2812712b1 0xe3c4018841027f))) (q (q (w 0x22d410280af03fa 0x2be2e481dd020e 0x41e2018f3f19f9 0x65e6c38d3b1441) (w 0x14620ccc9451005 0xf9c45988b50432 0x73645c83d507c2 0x7c44118c251169)) (q (w 0x77461141d183d6 0x11540a289ca83e3 0x1c4c21384b5020e 0x18ac43985551c36) (w 0x1ddc20188b91186 0x208c401840303a2 0x7ac0f788b51082 0x286c45f838f03ca)))) (q (q (q (w 0x217a0e8c1dd10c2 0x16b42dc8bdd0a02 0x7940f788411006 0x218446188b9117e) (w 0x24f44a2804484ff 0x230c45c81dd04fe 0x156c07f9110808b 0x16bc236847513de)) (q (w 0x3fe09689371412 0xa2c0108ffd1169 0x154c7cc81fd02a6 0x1e745ee84551082) (w 0x11409680ff117e 0x12cc46188b903ba 0x21040fb88be808b 0x22e44618bdd1412))) (q (q (w 0x8e43c98a2081ff 0x200c42082399792 0x8040fb8861116a 0x9fe0ee81eb0406) (w 0x77c401808110c1 0x22fc2db884103e6 0x20641180ff04fe 0x33cc21583fd1c35)) (q (w 0x22fa07fcff919fa 0x7f40fc81998332 0x66213fc8b91186 0x22e446181e503c2) (w 0x7ec2ed88be8333 0x218407f8803008a 0x77413f88b50332 0x1b0446242838102))))) (q (q (q (q (w 0xe94159c8cd0537 0x218445a8b510597 0x22fc04081ef040a 0xb4e14188410b6e) (w 0x2ddc09287ff1441 0x49a092c043025a 0xbb60e980e100da 0x230c45c812517b9)) (q (w 0x1dc02289e0824b 0x10ac1cd8cfd1c36 0x4941c788b50806 0x16dc16988030086) (w 0x204141884117ba 0x1160ee88b91186 0x53403b81d113c1 0xe6c0838cfd1c36))) (q (q (w 0xe3c45a84030856 0x230c4a2804503ba 0x369465440819172 0x77409f8080820f) (w 0x22d407f88608103 0x204420827f0332 0x24c445f408183ba 0x21040ef81f710c2)) (q (w 0x20441188b91186 0x1b9425e866081ff 0xdc43888715037e 0x3b3c5f68e1b06e6) (w 0x4962018ff916a2 0x22d41018efb117d 0x77445c88c3024a 0x3fc0408823008a)))) (q (q (q (w 0x7ac49788be824b 0x208c07f812510c2 0x176445f40818102 0x49643081ef01ff) (w 0x204401804503ba 0x33f40578a0c827f 0x2bf445f82011046 0x200c02281dd16a2)) (q (w 0x22fa057c13f0102 0x2bc45a8205126e 0x2be0408803027e 0x218409fd0ed117d) (w 0x7cc0f081fb1046 0x20440180af1082 0x2f6c4114045808a 0x21040f2886103ee))) (q (q (w 0x49c51088df0212 0x200c0fb88231b4a 0x22fc0f2886103f6 0x2747fe40819082) (w 0x200c0f288610102 0x22fc0fb882303f6 0xc9c325896a8103 0x64a057c3390666)) (q (w 0x3ff43f987a7013a 0x3374767877719ea 0x36940cb80af03e2 0x7dc07f40af83ba) (w 0x21040ee80af1046 0x7ec09f882281ff 0x210407f880303e6 0x22fc79e880281ff))))))) (q (q (q (q (q (q (w 0x77c0f281e11046 0x3fe42080ff10c2 0x562040c0811081 0x37619680dd19fa) (w 0x28c51081310695 0x332456d80490896 0x176c6ec851719ea 0x20407f88b91186)) (q (w 0x3b3c0ee8aff015e 0x176c35f82228093 0x20407f88b91186 0x2b440ee8049119a) (w 0x12ec4b540498102 0x12604080491c36 0x200c0f98bcb1045 0x2be42080810092))) (q (q (w 0x65e0ee85db0101 0xe6c096889f0f4d 0x65c736802114c6 0x200c0f98823015e) (w 0x210407f81dd0092 0xe940b540218102 0x9ac2a980dd1cde 0x22e446185230bb6)) (q (w 0x78440180ff03ba 0x210404081df1046 0x372a010c02110c2 0x22e417f8f3d12ca) (w 0x78c43081f51046 0x7e440181dd008a 0x8445a81fd117e 0x1772010c8c31082)))) (q (q (q (w 0x7740ac404984c6 0xbb41c788b48103 0x20408981a31c36 0x77407080e70092) (w 0x4ac1c740498042 0x4442138a21116a 0x1b40ee81af0346 0x36c0ee81590042)) (q (w 0x2bc7d0826a815f 0x840ee88b91186 0x41c0ee8bf2815f 0x44c70d88b5071e) (w 0x2bc06f8f110102 0x77445c88c30092 0x28c51040498042 0x10bc45a4081813a))) (q (q (w 0x35c0888081071e 0x7740108f110092 0x288204ec8c31172 0x2be02d8101004e) (w 0x2760ee809d02b1 0x9c0108b6f1441 0x35e02481dd029e 0x16c0db8e990c35)) (q (w 0x35c03680a100be 0x35e024802103ba 0x22d406dcefb071d 0x288403680e91c36) (w 0x77445c88c3004e 0x4440408113013a 0x55c024802101ae 0x4ac510404983ba))))) (q (q (q (q (w 0x49c0a881110346 0x276010806d03ba 0x35e08a81b11e25 0x1b409781291441) (w 0x22e401080d702a2 0x2741c781dd1186 0x8403b8cfd116a 0x230c77d409d8092)) (q (w 0x35e01081dd1172 0x35c1c78793024d 0x2bc0da40d78042 0xe8470d8ce901be) (w 0x51401081dd0736 0x2bc06b88b4815f 0xe3a057c09d0092 0x230c070826b03b2))) (q (q (w 0x54408a809d1172 0x35e01081dd015e 0x230c06b808101b5 0x2bc0a881111172) (w 0x37a06bc02103ba 0x35c45a8e1b0056 0x774057809d04ae 0x16c03d889481b7)) (q (w 0x37c06d8a2100ba 0x33f470d8ce901d2 0x44406b88b50742 0x2bc0a88257022a) (w 0x22e44618049013a 0x6da024c02103ba 0x2043ab81110002 0x1afc45a838f025a)))) (q (q (q (w 0x27601081dd19d2 0x1154510805d00f5 0x230c0da81150222 0x1ee01081dd1172) (w 0x22d41c780ab0139 0x8403d8ce9013b 0xfec04e407b919a 0x1ec664811320fe)) (q (w 0x288203dc8cd0042 0x10c03d805b2106 0x33406780410072 0x32a451c407b8092) (w 0x7c445a838f0102 0xe401081dd00f6 0x230c7888049019e 0x3c4203dc0211172))) (q (q (w 0x27646180211172 0x22d41c78ca917e5 0xe401081dd19d2 0x27403d80490082) (w 0x50c2438126815f 0x840ee8ca903a6 0x2bc03d80490072 0x22d40a5842a819b)) (q (w 0x77404e80cd071e 0x386a067c049015e 0x22c428080e51e06 0x77403d8e990002) (w 0x274066838f116a 0x10c46180210b4e 0x1ee06788b90092 0x1ec03b8cfd02a5)))))) (q (q (q (q (q (w 0xe3c45a802103ba 0x1ee067809d019a 0x44c0a68e1b084d 0x109a067c02103ba) (w 0x6fc03b80d919fa 0xe3c45a80cf00f6 0x12404e80af019a 0x53a024c02103ba)) (q (w 0x33745cb8287024e 0x7742158ce9024a 0x1ee02488030042 0x6fc16b8c790249) (w 0x77403d8cfd07fe 0x1ee02488030042 0x109404ec205027d 0x124401807b116a))) (q (q (w 0x3ba423a89ee80f7 0x109410288bf197e 0x77445c88c3116a 0x1ec02488030042) (w 0x11d451482b2815f 0x12405785210a3e 0x33f2066c07b0966 0x147423a815914c2)) (q (w 0x840ee80cd0d12 0x230c45c80af0092 0x3372066c07b0966 0x3c0c5308cc91c2e) (w 0x278c45f81ef10c2 0x49a067c02103ba 0x21840a8902d0162 0x14940f784750fb6)))) (q (q (q (w 0x8402281dd117e 0x354c40180cf0966 0x8445c88c3019a 0x336057807b0092) (w 0x2ad46548a2d1441 0x218410381dd019f 0x33416888bf03de 0x2bc01080491006)) (q (w 0x3660b787a681af 0x22fc0f7886103ba 0x8405780cd05a2 0x206dc0491006) (w 0x36c0938a871d32 0x22fc0f7886101ae 0x1ec05780cd05a2 0x1ee02488030042))) (q (q (w 0x1ec0d282cb0855 0x8409381dd03aa 0x2bc04e88b4815f 0x77409381d5034e) (w 0x8403d80491006 0x27601081dd01b2 0x19c0b4847b1b19 0x6541ad80c31166)) (q (w 0x168c6648af7117a 0x16340d981b1034e 0x44c0ee85d91cda 0x1094046807b0222) (w 0x22fc34488c909de 0x8404e886103de 0x200c45d88c31172 0x9b401940af8092))))) (q (q (q (q (w 0x5141d081950186 0x10ac236847519fa 0x17642ed81b3197e 0x7bc45f842503ba) (w 0x230c45c809d10c2 0x2bc51080491006 0xce010807b0222 0x77445c88c31909)) (q (w 0xcc010807b022a 0x7bc0678860813b 0x444019809d117e 0x774024880300f6) (w 0x230c05f40338042 0x113487b40499172 0x204ec5db00f7 0x3362d180af9aaa))) (q (q (w 0x230c45c809d0bb2 0x1160ee80450042 0x168c28186bf0001 0x17642ed88cd197e) (w 0x77445c88c3008a 0x149c2f140458042 0x11409c88be813b 0xcc411802103ba)) (q (w 0x8946aa8afc8043 0x33e2978190808b 0x176206bc20d1c39 0x83445c80d7015e) (w 0x24dc03d40af9186 0x8344b585db015e 0x176203dc8b91186 0x1e5c16d40af9aaa)))) (q (q (q (w 0x1fb437e40d7930a 0x190c61583db0f02 0x84351862d119e 0x22f45e1898e81b3) (w 0x323465f85a308b6 0x30ac3bf8453130a 0x8445c88c30632 0x200c74c807b10c2)) (q (w 0x42b206dc8c90092 0x22d406d88cf0b6e 0x22cc45c88c3008a 0x13142d18c1a81b7) (w 0x5a43088797117a 0x1004463877f02b6 0x841ed8cb71856 0x13bc74c807b10c2))) (q (q (w 0x16dc1b740dd8632 0x200c74c80dd119e 0x2bf445a40dd8092 0x2184024808d01ba) (w 0x206ec8bb00f6 0x36c06e80df8b46 0x36e4598e991192 0x22e446180df05f9)) (q (w 0x39e06d80dd9d32 0x3304177860f1079 0x3a628486690d12 0x230c06d80e7008a) (w 0x33206dc96b1172 0x33646188b91d32 0x1762073c0df0bb1 0x3a406e40cd819a))))))))) (q (q (q (q (q (q (q (q (w 0x89445c88c312d6 0x114c64640dd819a 0x25ac06e88b91186 0x26c443b40e99d32) (w 0x6b40d0845b1786 0x22e446180e9197e 0x200c03d88610042 0x33411288b50092)) (q (w 0x3a641ef8721114a 0x2bbc44c40db81b6 0x35c3bf87d5083a 0x1ec430802112d6) (w 0x33411288b50632 0x232406d88bb09de 0x126024880301ba 0x88403dc3ef0c9d))) (q (q (w 0x1cec1fb88dc819b 0x1b24363865b12d6 0x7e400a404d809a 0x36e1558b4881af) (w 0x3761cd83a10019 0x3a644781e50f65 0x3fe44781ef0029 0x36fc3c98bc9110d)) (q (w 0x4960988ab8820f 0x1cda093c6c70041 0x38c4478412b8406 0x21ba095c5770256) (w 0x7ec7d141399fde 0x40c3ab413f9fea 0x5ae375814d870a 0x2324401833701c5)))) (q (q (q (w 0x65646184eb09da 0x840ca8b4b0b9d 0x73454788b4832b 0xe2c0a48ddd0432) (w 0x233c34d86df0bb6 0x22fc02485a11082 0x22ec02f8059032a 0x1b54510845708e2)) (q (w 0x11ec220872d0d5e 0x1a5459284550b1a 0x843a886990b0e 0x1bb429b85bf1172) (w 0xe141ab87390d46 0x3984461843702d6 0x14dc3ab872d1442 0x6560b5838506ae))) (q (q (w 0x5ac0c5872d0e09 0x4043ab4195832a 0x161c031872d1442 0x65e29b85bf0fde) (w 0x6142728c0b10c1 0x19b40ad8a2119f6 0x10dc45f85111022 0x22e401086d515b6)) (q (w 0x16340ca85371186 0x1d5c08e872d032e 0xbfc26388028333 0x267c3a588bf0f36) (w 0x21846ee8e21166e 0x225c0c288b31082 0x186c0808a211cc2 0x232445284370c62))))) (q (q (q (q (w 0x22ec0768d43027a 0x1d5c22b811d0332 0x65c2c6872d0d5e 0x22e40108537032a) (w 0xf40a741019186 0x29a456e8900807b 0x6563f5831e830b 0xb1c15341978f0e)) (q (w 0x6862c68de08333 0x3b04058802711e5 0x2c4125824d0492 0x68e082843d004e) (w 0x27320d3ccd70b9d 0x73611d82a5135a 0x746050850109b9 0x74e4c781691629))) (q (q (w 0x7660ee85db12dd 0x1eaa0e8c23b03a1 0x29a446841e18436 0x8ec03d4185830a) (w 0x139423d81a680f7 0x9c01787a909c6 0x2bd442d890c805f 0x155c082843d0a02)) (q (w 0x69e11d852f0cda 0x29bc3a58b9d02c1 0x7bc7b741618392 0xce04181610066) (w 0x21ec13286070ed5 0xcc430887510f2 0x238c6bb40338106 0xe944e28e3b1abe)))) (q (q (q (w 0x12d422a8d750716 0x2aec0e6863b0c52 0x2f43c689910926 0x1844297866d115a) (w 0x78e11d8083087a 0x11ec3a485911211 0x157c31f81c9123a 0x92c447888d01fe)) (q (w 0x2cc11e82490482 0x4744b581e301a2 0x155c0828527087a 0x4bc0d386110cda) (w 0x174a068c23b0106 0x8ec7e580dd2036 0x584019886e83e3 0x19040f889c51c76))) (q (q (w 0x22b40f184e514fe 0x136c31d86291f9e 0x2aec0e680b300ba 0x94412a824d0926) (w 0x41408e808301a2 0x69c308852f0cda 0xce21e8557025e 0x138c068c4931219)) (q (w 0x155c082812f0066 0x354452f40338cda 0x164401741e39296 0x7c63368438805f) (w 0x7c43e9802f1af9 0x69c4ab85271ac6 0x41401981350cda 0xce10e81b6805f)))))) (q (q (q (q (q (w 0xba0d3c0ff0bcd 0x17944c4402f9d32 0x18fa0dbc23b0de2 0x9c0db823d0482) (w 0x14dc55b848f0de2 0x41421e866d005e 0x74c459402f8aae 0x13e40b041b7917a)) (q (w 0x35f47a286431aa2 0x22b41b7830f0116 0x20744b58d69104a 0x4740bc81e11ee2) (w 0x14bc0e68d77005e 0xc09a843d0aae 0x24ca0b0ce99020a 0x29ec4c28d510f6a))) (q (q (w 0xdbc18781c914de 0x3dc44b58d690116 0x34420f0c81d115a 0x89c606863716ca) (w 0x396402180e101c6 0x122c032805908aa 0x10f428080a103a2 0x10e0f0823b07be)) (q (w 0xbc4ba811d02c2 0x3a6429781cd1aee 0xc09a843d0aae 0x73402140e3820a) (w 0x3dc2021c43d0a5e 0xf541f78d5f1e92 0x283c0dd4161915a 0x5e41ef881d02c2)))) (q (q (q (w 0x784280843283c3 0x38c0a081430086 0xbc2ab843d023a 0x3a642978d7712ea) (w 0x8ec0828003026a 0x86c8468aea8087 0x140405081d100da 0xf42071c23b087a)) (q (w 0x137440e806502c2 0x1fec4b5414182f2 0x12cc22a85bd08e6 0xf7c21e852f0282) (w 0x24cc6a841418476 0x1ed45378f711ad2 0x22b438389851c76 0x20c059805d0392))) (q (q (w 0x7340bc80e30282 0x16341ef843d0a5e 0x25ac316826681c7 0x10c07185c11122) (w 0x7346bb8975023a 0x10f42ab8e990a5e 0x10e0828003026a 0x1f4a071cbb70fa5)) (q (w 0x50629383af046e 0x25d43e941e18b1a 0x252c455892283e3 0x35f41b7896a83eb) (w 0x2aa445681f50b22 0x239a0fac1d308f6 0x2364472859106de 0x7d423d81d083f3))))) (q (q (q (q (w 0x149c0f881f903a6 0x50421e852f039a 0x35dc74c804303c2 0x4742ab802f12ea) (w 0x16484684548087 0x28605081d10916 0x34041f781790c9d 0x50611d81dd138a)) (q (w 0x28611d85010141 0x5040f0c051075d 0x10c0ee80210142 0x41421e8003026a) (w 0x10e74c852f0aae 0x28607f812f12ad 0x16340a0c36f1af9 0x7d60f08a2083e3))) (q (q (w 0x8ec3348aaf0f51 0xbac2b28bc683f3 0x268425489b908d6 0x251c4a9890f1fc2) (w 0x163c5e341fb8f6a 0x159418a88c1116e 0x13e436489330ace 0x35a40fd81e31372)) (q (w 0x29e43b387b503f2 0x22c0e4874b130a 0x3fac4e087d31ee2 0x9c0978903115a) (w 0x10f408e80a1121a 0xbc4ba8557020a 0x3a6429780431aee 0xf340cf8f828143)))) (q (q (q (w 0x99c0db863707a6 0x67e293896b0d92 0xf4c31b826712d5 0x56c58a81c4836f) (w 0x24e40e988dd036e 0x12742248999033e 0x38f415e871708f6 0x9c57a81f91a06)) (q (w 0x25d4293811d0046 0x14040218d77005e 0x3a64297843d0142 0x10c082890d0476) (w 0x6fc6308c06833f 0x50c0a58495184e 0x4d468980e914a6 0x3940118287067a))) (q (q (w 0x112425884ad1332 0x137438b8669093a 0x25d42ab810509c2 0xbc02184371aee) (w 0x14bc21e80a10a02 0x8ec0cf81dd1d32 0x3a40138e9c81d3 0x67c0108043020a)) (q (w 0x3a4056890281d3 0xbc4ba80430142 0x3a74540402f8aae 0x1382021c105004e) (w 0x19c40218903217e 0x8ec0178557087a 0x6442bd84dc8087 0x28611d843d0a5a))))))) (q (q (q (q (q (q (w 0x3a626e87e50939 0x6440cfce990a5d 0x10f405080e9036f 0x2b1405e40e98476) (w 0x10c0748027026a 0x10e0178557020a 0x391429f82dd1105 0x87c2a58943017a)) (q (w 0x176c2eb81dd0452 0x2c6c26d888d08f6 0x4d404185570a4e 0x10c33680270bce) (w 0x3a621e8105005e 0x132c05e8e690c71 0x3a4285850909fa 0x9c11e824b0482))) (q (q (w 0x19b40178105087a 0x6dc27040e98086 0x10f4021866d01d2 0x10e11d802f0aae) (w 0x32c2ed854b0321 0x32e11d843d0456 0x93c15b84110d6d 0x18dc6bb861701c6)) (q (w 0x14fc3e787250e9a 0x152c36d86df12ea 0x77410f81490b1a 0x175c38b866d0cd2) (w 0x149c08e8a9d0bb6 0xc09a80cb0aae 0x25ac01781050086 0x20bc0a485d881c7)))) (q (q (q (w 0x644296852f0a96 0xbc21e896b01c6 0x4140218003026a 0x1b6c3bb40e38476) (w 0x14bc2a685d90292 0x1384281819115d6 0x38c33880b31552 0xbc0218003026a)) (q (w 0x8ec082843d0aae 0x8ec21e80ce805f 0x155c63a40439d32 0xb54578874c8167) (w 0x12b42e2896b081a 0x137405084370a7e 0x86410681cf0a96 0x4b42ab85db0bae))) (q (q (w 0x286021802f020a 0x155c2ed81cf09c1 0xbc02180a10cda 0x2862a682668087) (w 0x358a067c35d0399 0x17c74e40e38086 0xd7455740e989c2 0x10f4099855701d2)) (q (w 0x8ec334802f020a 0x164420288ce81d3 0x28c20dbc7a10ae2 0x6dc3c2841d1506) (w 0x138445e850d1006 0x2884058849100ca 0x149c26081330aae 0x19a423d802f020a))))) (q (q (q (q (w 0x2082074c0e301d2 0x1b6c4188a21071a 0xe2c1c881330aae 0x3a6017810501d2) (w 0x10f42ab80cf1225 0x33e07488b5005e 0x3a609981051219 0x1eec77a41b7805e)) (q (w 0x1fec6be81cd95b2 0x14042398f711002 0x8ec74c896b09ca 0x190434f8d7c83a7) (w 0x15c433d8ad90b1a 0x1ed43dc89ff14f2 0x7c20f1ce9912d6 0x13e40f185cf1dea))) (q (q (w 0x3a644b58f711002 0xf541e8818483c7 0x36ac6be86430e62 0x25ac3c9889106de) (w 0x1c5c0f18e990fa6 0x11545a181d309c2 0x1f4c6b48e990a5e 0x18c2458065104a)) (q (w 0x6dc05884910926 0x149c21e81330aae 0x38c23d8043005e 0x25aa067c23b019e) (w 0x138422a84730dae 0x1c5c21e81cf0956 0xbc2ab86a70c9a 0x31d40fa40e38476)))) (q (q (q (w 0x41438b83df01c6 0xbc2ab86a70266 0x17dc32240e392ea 0x2b0c1e886790c46) (w 0x1cc43d683d514f2 0x35f453d86430ae2 0x3dc4456836f061e 0x2d0c4b587d31ad2)) (q (w 0x75c1058215104a 0x75c22a820b1122 0x2c4031848b00ca 0x1a9c0718bb1121a) (w 0x10c0828527087a 0x25d42ab813308f6 0x67c11d802f019e 0xbc082813301a2))) (q (q (w 0x3a92067c02f025a 0x1bdc2d983a905b2 0x8ec316874d05aa 0x35f43a6840d13a2) (w 0x3dc41878d63039a 0x35a4096852f03a2 0x10dc41287d312d6 0x425426e866d09ca)) (q (w 0x41421e80b109c6 0x2bec45689750086 0x3a401780cf0aae 0x2ca067ce99005e) (w 0xbc0db80cf03ba 0xbe41248b008167 0x12c40968133024a 0x75c031849d0892)))))) (q (q (q (q (q (w 0xbc082843d09ae 0x19b406781dd0086 0x68c26e40d18166 0x34601780d10aae) (w 0x1372071c1a3005d 0x75a071c0e30aae 0x34407184d70b02 0x2cc06781dd005e)) (q (w 0x141c050850081a3 0x358c759823b087a 0x19a4021812d12d6 0xbc05980cf01a2) (w 0x10c0b7890c8087 0x34426881d70266 0xbc06781dd0166 0xab4771402f820a))) (q (q (w 0x2714036804380ce 0x5e40ee8e3500f6 0x86c06680428143 0x10e11d817900da) (w 0x35241fa80730afd 0x37ec7b8406d82f2 0x1814039cd631ad2 0x2f740a286bd0dbe)) (q (w 0x6ec0da858d0aa6 0x8ec0bc8067077e 0x58442a8a348167 0x15c03a83d108aa) (w 0x47403d8e3b0166 0x10c41a985e3115a 0x15e11d8179086e 0x1d425f858d00e5)))) (q (q (q (w 0x1fe442a865f08aa 0x20fc14886050c2a 0x8741a08e3b00da 0x10c02b8149028e) (w 0x2841a988ad1bba 0x2d7c74a84310c32 0x10e11d84370fc2 0x35f402bc4f90399)) (q (w 0x35a441287d31ee2 0x46403e406d9ac6 0xefc03686a917ba 0x8ec3698353086e) (w 0x19c0d583d080e7 0x212c3698e3b00e6 0x284021812d03ae 0x1f84218861902f2))) (q (q (w 0x19c44568e950e2e 0x1364269866d086e 0x23fc2ac845b099a 0x10e74c802f16be) (w 0x8ec1f78af70d61 0x3c647858480e7 0xbc647407b8476 0x1ec021871880fb)) (q (w 0x8ec0078045005e 0x22cc25388ce8087 0x218401088bf117a 0x10e5d8804280f7) (w 0x6fc197805b1a79 0x37416b832d036a 0x874599842d028a 0x10dc2fa40a18476))))) (q (q (q (q (w 0xdc74c80b38c22 0x45435e83ef019f 0x10bc3b4828702b2 0x100c1ff80dd001a) (w 0x10c38b8f030142 0x4d40078045043a 0x10e11d8003005e 0x11542a881150065)) (q (w 0x1cc2ac845b019e 0x1f82019c23b043a 0x3c01987071d32 0x19402c848b00c6) (w 0x10c2498437026a 0x562019c003005e 0x8740cd40438336 0x16600181350296))) (q (q (w 0x2031c23b17ed 0x18c59940738a7e 0x4d40a580590143 0xd2406e40598006) (w 0x4d410e805902b2 0x2c2a02cc23b0006 0x36c40dd40cf843a 0x309c4b5407580ea)) (q (w 0x109c067800d0512 0x1640898145043a 0x33e11d8003026a 0x25aa068c28916e9) (w 0x9c406882910c26 0x19a068c0630006 0x19e559848d0576 0x115403381e100f5)))) (q (q (q (w 0x30c2ec8a4901a2 0x100c10e800f023a 0xc8411d83ef07fe 0x50c0a28033043a) (w 0x18c0018135022a 0x16406781af0366 0x51406780632046 0x166001813500b2)) (q (w 0x18c0d280dd0085 0x10e11d821d07fe 0x63a033c23b017d 0x8740a283a504a6) (w 0x164021817902f6 0x2ccc00181350066 0xc09a80590086 0x10e1d089f68067))) (q (q (w 0x298406e4059843a 0x87401980590142 0xce11d8003026a 0x1660978e950495) (w 0x642050c23b08a9 0x8ec00640bf8476 0x1e11d8006801b 0x169a061c23b14c9)) (q (w 0x8ec41f40cf8476 0x38e11d85a881a3 0x234a074c23b04d5 0x8ec55741058476) (w 0x50e11d8dc48233 0x363a0a2c23b1b65 0x8ec73e41478476 0x58611d87bc8297)))))))) (q (q (q (q (q (q (w 0x144a0bdc23b1215 0x8ec34941858476 0x64611d8930831f 0x45a0cfc23b05bd) (w 0x8ec42e41178476 0x6ae11d86888347 0x14020d7c23b11f9 0x8ec4c441b38476)) (q (w 0x6ee11d8ae6836f 0x193a0e6c23b0b65 0x8ec64641cf8476 0x4611d801083a3) (w 0x3120e9c23b04f5 0x8ec1a740c58476 0x7c611d82fc83c7 0x113a04fc23b013d))) (q (q (w 0x8ec29141f98476 0x7f611d868a83f7 0x214a102c23b0a29 0x8ec11142078476) (w 0x11611d8044843b 0x332057c23b015d 0x8ec06e40cd8476 0x10bc140814681bb)) (q (w 0x2e3c20c414795fe 0x2ce05985ec8447 0x15720a3ca25028d 0x1b2448742259516) (w 0x94634780a08477 0x38a129c11d0ead 0x38e29b848f0daa 0x8962c684e50449)))) (q (q (q (w 0x22da12ac0010bad 0x1224050423b8476 0x9ae2e38a1684c7 0x24e0498167038d) (w 0x9c611d811f1cbd 0xdba13dc0e90bad 0x614342427f8002 0xa0e4cb81c68503)) (q (w 0x7a441a89871da9 0x4cc098891c83d3 0x19a42868d048523 0xaae167814a854b) (w 0x2192156c5a50389 0x160c413880703ce 0x21a44f488288567 0x16445ae86b88577))) (q (q (w 0x7247a781c4857b 0x40445e42c78476 0x222414581528597 0x3d2145c111043e) (w 0x1cbc20d841904f2 0x4a42ae42cf8f0e 0xb4e36387f285a3 0xb662c889f51851)) (q (w 0x147a16dc21f015d 0x320434780e9017e 0xe9479585db160e 0x18ac22c42dd8456) (w 0xbae11d8a9a85bf 0x1d7201ac23b0069 0x8ec3c842ed8476 0xbc611d871a85df))))) (q (q (q (q (w 0x192217ac23b06cd 0x8ec65e42f98476 0xa8e11d82a285fb 0x9a2130c23b04c1) (w 0x8ec79142698476 0xc5611d87d085ff 0x206a13ac23b04e9 0x8ec00f431b8476)) (q (w 0xc7611d856a803f 0x13a204dc23b0135 0x8ec00b431f8476 0x8ee11d84c2802f) (w 0x22b2190c1330f29 0x1bc40db432390c6 0xcbe0e08b4e836f 0x20b215bc1c1056d))) (q (q (w 0xf7c1d8433787be 0xce0058032867b 0x422a09cc32f0271 0x1424103432f9b3e) (w 0x7be0f78982840f 0x16221a0c6110b55 0x14240e943498c22 0x14e005805283a7)) (q (w 0x1a52127c24f04dd 0x32dc401426f9d32 0x231c45a88b3119e 0x51c207434f9192) (w 0x51e1938ee515fe 0x232445f89331005 0x9be248826e86af 0x4020bbc1771555)))) (q (q (q (w 0x6dc2f2835b83c2 0x5aa0dbc26f0316 0x9bc0c5835d9d32 0xd720dbc1b7086e) (w 0x14dc2c3426f886e 0x1844218435f8b7e 0x194440782b886cf 0x27ec33e42b989fe)) (q (w 0x4142ed436d9d26 0xb0c62d41058bb2 0x1dec45642c384f2 0x276351809c86e3) (w 0x219a1b9c31b0d71 0x1c8a1c7c7fb05aa 0xb483842f185e2 0x5661d38158805b))) (q (q (w 0xa121c8ce530c69 0x3a5411e428589d6 0x16444f689bc8737 0xafc1278aa48753) (w 0xafe32880a0849f 0x95e097803904ad 0xeb64ab8ce31c09 0x17b21d8cffb1c7d)) (q (w 0xec21aac3550b86 0xeb64ab8fef075a 0x210c7f886dd1fed 0x18ca1d8c1dd0cca) (w 0x338c0a5873502e2 0x7dc1d8878f1b7e 0x7de0ee896b0cca 0x3dc40fb80510041)))))) (q (q (q (w 0x7ac4b583ad0402 0x7ae7f585c903ba 0x2d4431585d1067d 0x3566df80d483ef) (w 0x223a100c1eb1ac5 0xecc69b8dad160a 0x399c6fc433f9792 0x64e0e0844b0326)) (q (w 0x9041d6c6c702d5 0xec601081dd14aa 0x2b4436380df21e5 0x80401083b10326) (w 0x43ca0c9c1dd1792 0x1b1c05583b18002 0x75c0988241075a 0x80401081930f2a))) (q (q (w 0x25e2055c1dd1792 0x36143ca8193959a 0x17621e0c1870dea 0x2b4436383c38002) (w 0x2f2469b839b0782 0x80401081dd0156 0x43cc36380008157 0x7740558d3b15a2)) (w 0x55c2010042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(3,98967590600839),(6,98967590600843),(8,869298643206906003),(10,657604719695413264),(11,170157800778035604002375252347094693044241),(13,9335174030109292626078),(14,12550791327),(15,1022662088029581465168818470943),(16,442401),(20,1071953480082866344),(21,1171591),(22,512560072930688757814973808778),(23,14161666199),(24,71939720325195461930860703),(25,869281600038428811),(26,381132868086438619460925216840931942211594),(27,869296994677686418),(30,55616823422429918951276679),(31,7416311777694326096007),(33,1085473624411078809),(34,1013423728632537245),(36,15100780598),(38,139104395567159),(39,128102769434758),(40,483383),(41,465519862336859903924739702923),(43,309519165923789312967666040849),(44,779206858309255306),(49,869298643206905995),(51,123708078530705),(52,864778000343892001),(53,14295875698),(54,623994323983093688968673624096),(55,37782879903088132489469969),(56,8781587041621451612299),(57,8154442781860782784658),(58,507612241893141447603477659787),(61,623989487689348250317785317398),(62,13893181591),(63,594281946773462707135102500895),(64,716152614832693302),(66,309517350985362219609727647761),(67,932341341542858894),(68,75566497788542397916987506),(70,927820691699654671),(73,10551947481160811274251),(77,193132550029904561722414415878),(78,1126024159509233747),(79,76473745582590034237980824),(80,116561924391106),(82,16846266539),(84,8301904116411758010391),(85,869282149458649121),(87,1013423728632266909),(89,134154512908402),(90,87420436529206),(91,8043712767375585828999),(92,41377110008946353176264323359732375643),(95,1013426478418354370),(97,623997044324487271618218393794),(98,1085491219952844960),(99,1116980128896860280),(101,1013425928528208025),(102,7121285471904203939954),(103,995415927595483293),(104,98968060395688),(106,8264862008383970091104),(107,44131105699797613446176797),(108,5050926616387071076996054195290160),(109,932341891634405515),(110,869296444452053131),(111,1013431426018943090),(113,9335110967619881549938),(115,1013423176594727026),(116,1013426478418247825),(118,15973703794),(119,8892267506061763010702),(122,52174511276858908223245567086349860904),(123,1008911880117420065),(125,9335174021863827783794),(127,67705232996282978609143839),(128,14697775158),(130,1013430326574727328),(131,7084270387666558787648),(134,703177750965524787600633831443),(135,27808651527870649867649038),(139,623994625882480174406655410332),(140,1085484072456282306),(146,1008893737839968352),(147,942113),(149,1008911880117485601),(156,1008893188419813409),(158,16040878255),(159,54408008319310177917214753),(160,136903962624114),(161,1121502422503882887),(162,72846562326919316359364784),(163,5111756550308202516279567416819857),(165,98967590625448),(166,124259511984242),(172,9187239745015581409416),(176,8301976199303892484210),(181,124259512303730),(182,7674566194725924208775),(185,986376289995956359),(186,279803768724178326555627741209),(187,5111763979158876712721135143559324),(189,1139534414675984544),(192,75566497788542398319812755),(194,1085484072456175761),(198,264948488252807814148411097105),(199,619035912999752160809158164636),(200,1139534413803282577),(201,75565944206050363012472970),(202,1020159315623764066093530308640),(203,1072180602567601174110311768096),(204,10994750418568285085706),(205,869295894494969993),(207,123709890871496),(208,12987503185538090393632),(209,1121528812528042168),(211,67705675727151245697269793),(212,16040943662),(213,1085491218274820249),(215,9335065925025665376409),(217,954878033860771985),(219,14698537099),(221,869296444452053127),(222,279803768724034196522601160718),(229,130870832168244530724995101),(230,1139547607003398258),(231,7121289991996908454002),(232,1013430876666192066),(233,1085491219281756274),(236,936854286213775393),(240,1523767),(241,1139547607875928178),(244,23878683284364725808521241),(245,106113073422369),(247,34156139337708199907377169),(248,1085491220019953778),(250,102264380407942),(251,5132063714481399408555423127765106),(252,8597196169774670299250),(253,8301908619468207169650),(254,75567051123307318942842994),(256,123158255566881),(258,1013397887357427826),(259,9187491980133577384130),(270,8302030243599738224754),(273,8296297847301297351307029624668192),(274,66800900107524870496313370),(280,1085473625619013777),(283,27808651527885493341773846),(284,7121163875813977890870),(285,1072086299564918101250582765585),(286,873792345753075846),(287,873796743799586950),(288,124804368777350),(290,864778000343957537),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(295,589330187723265486031221244038),(296,9187582042779671871602),(297,14697775127),(298,1013429776886120562),(299,815239503753126023),(300,309519165923766794971609792538),(301,37783211921946417352228890),(302,579414578187675272741955616882),(303,927820691229958159),(304,255045873156951779398740230154),(305,8670924591577570017474),(307,136905574187208),(308,2535581007247792759326507889188896),(309,41875753049049409226161079966559207580),(310,11678318759),(311,15705268410),(312,15089589791725851959306),(314,8782530966035846037480816169443342),(315,1621361843598065703),(317,1013430876666085521),(318,16980517071),(319,1139547609553813618),(320,72846562344926566835159185),(321,19647110820264355939172366),(322,5071144682122899533368505380626446),(325,8301796027828255506579),(326,842261101919944838),(328,1134994527406342268),(330,1085491219483205826),(332,1080984870673580113),(333,991286),(337,17531121683048928624328710),(338,132505043869831),(339,10994736881380184383498),(341,103915929821352),(342,18136064199188913963876374),(345,864778000075456545),(346,9298240006266692165771),(347,981886983817388059),(348,75566756115017577067397234),(349,878307491057958945),(350,37783211994024354503131168),(351,8892398125846535667906),(353,282280554205729115229970063378),(355,1002817873374779577945752330262),(357,7651147830),(359,71946777714161043026866710741162213408),(360,14094114963),(361,10671513655),(362,139104932405362),(364,309514329630138468605683499040),(365,1013423728632242329),(366,75264487721582628449755250),(367,1139547609016713330),(370,40047821101527098401009962182148096029),(371,11142342363015744405542),(373,264949393471234821048244518918),(374,1824012830304206920),(375,1837523629186318408),(376,247603725516224686323537100806),(378,63140865398124028221031242144504447048),(379,15973834866),(380,309519165997517732022256468002),(382,14942272545964605792262),(383,14942074387581001416719),(394,63140865388219903370051416335550390344),(395,121510330515570),(397,15052993577442018426905),(398,36271464338120168576712728),(399,1010265462141132823407404638240),(400,1013416029702013063),(401,113812003766318),(402,616566683415326498249984049267),(407,7084391982655930638369),(408,14094573774),(410,1121528811319795872),(411,124257364500594),(413,37782289539703984942719001),(414,869297544567668850),(415,8264983606123799126112),(416,1058466873409552498),(417,596758434119136660111943434392),(418,12765561280206010277919),(420,75264413979659922675400818),(421,1121520013012025489),(422,11585073225236054728730),(423,5111761502068322764295470989099040),(424,11289920815357093109778),(425,102816485367922),(426,9224493548622859886706),(427,106394327572128235501568032),(428,102266662445202),(429,14698365042),(430,15168397498),(431,120960977158258),(432,87421443252366),(434,123708548587665),(435,1058470171340324978),(436,6936818046562083356826),(438,34155954793723862473629710),(439,139104932823154),(440,15771516974),(441,8276094665860160089355107862577177),(442,121508719665298),(443,1085498914386649202),(444,1071953479747092526),(445,1139547610694828146),(448,1013431425616593053),(449,29319845682389374684241934),(450,124259512238194),(455,1139547611029749874),(456,75566645434550384353181864),(459,29319845682389375690997777),(460,16175161458),(461,94018043199622),(463,8458383812525527414428616496734239),(468,309514329630138465305336471566),(470,124259512303671),(471,1523770),(472,8302016731150715969650),(474,4746638510286148740827976139456544),(476,94905288935630121780789279),(480,68010157896524719690342538),(481,1013429776751526002),(484,9150593953747551846433),(485,6936818043812565958807),(491,1121520017106125000),(495,16845856882),(505,1139535512979595432),(514,16980516942),(515,86446239720617418101612566),(516,37782916774041237999403034),(517,72846414644858892733243558),(518,1139547610090455154),(521,83566574952471),(522,18136064221712409658892305),(523,1085491219147604110),(527,95664692748331),(536,1126024165750882418),(538,34458075608697675058839570),(539,1917155),(540,16980492402),(545,1687747),(546,9335133493863415980146),(553,136905305530482),(560,86871620337747),(564,76171551124775457265172594),(567,981886976972283931),(572,7674750867052342616200),(586,1126034062429274226),(588,1139547606802047090),(593,1630361895557537869),(594,19647221536763092773609498),(595,309514329630138465305336471574),(596,15200626076826045120544),(599,5111786262684194522481567974113414),(603,435806883542358030672054009992),(611,12322933991431280402446),(612,23879015370789649801011222),(615,842266599142613106),(618,75565944332148403531309199),(642,1085497266461343889),(647,10067533938),(660,1134992874849968189),(661,1522279351851835410),(663,14295916658),(665,120410819158130),(666,117112149532786),(667,14698569842),(669,14161174642),(670,986399381619105906),(692,4612095886679368613917),(694,864778000343646241),(697,240188176272891670371462545434),(699,1008911879848075288),(709,139104932602037),(719,123709756645490),(725,9224430503728185360498),(730,878288799226003489),(733,9335174030110500823154),(735,16846119026),(741,27808651527886044909617183),(745,626473226745148367570164220060),(746,67706967134359789363265632),(751,106113677893648),(752,14295441555),(753,1126034062429536370),(754,1859699),(755,711649014735487006),(760,1126036810335993970),(762,1099002567986659442),(766,5070911920380703888286072912994318),(774,13282196222757367775272),(776,16846250098),(779,131957033337000),(780,7158178972145177116786),(781,995408780903792754),(784,7708172341677700124820318760296474),(788,134705409843314),(789,16980598898),(790,139104933027954),(795,134704335839346),(803,279803768724178321057532600345),(805,75264487577456443579949209),(817,130307833176253),(818,1121502421430042769),(827,1085495615113519274),(831,8301904130712389525639),(838,940939013525403965817992208413),(839,136905641074802),(842,120410080493682),(843,1121525513992953970),(846,15973441650),(847,1139547610761887858),(848,9335133493865563725938),(850,13724918087124272185396),(853,1126024166489366642),(854,1126036811208630386),(855,14698463346),(857,76473782584190414391574709),(858,119860794826867),(859,75566497648920365718945964),(860,12987070831177367224352),(861,37782879876059936313393181),(862,1135043461982617780),(870,15348200029416728420384),(871,10551830369978246414353),(872,113812943560818),(873,932347937874485393),(878,1121502422638174368),(880,2398346971400487780369),(881,15772278898),(886,124259512262770),(887,1121530463406276722),(891,1121520564580032626),(892,66195809909379998344691827),(897,8458074324795364698291946002014234),(903,34155069282441135797829663),(912,16778911919),(914,136901345615986),(915,842260552030011537),(916,15089887040847405711394),(917,279807093454649707523289243680),(918,14697947250),(919,3547451),(921,981868287690530839),(922,837768498281513018),(924,134155586986098),(925,1139547610761625714),(926,3547417),(927,1562808451506716714),(928,115460734697624),(929,3514653),(930,3547421),(931,120407999996018),(935,3547423),(936,128107802738802),(937,309519165923789306921090285597),(939,14698070130),(940,1139547609687883890),(943,616566986126356214876518875309),(945,10469433372),(947,3481903),(950,869291496649785497),(952,3383607),(953,8458383828544200429253820173221914),(954,3383611),(957,15772016754),(958,80273610948710),(963,3547457),(964,986401581515161714),(965,19647073926784454924361742),(966,589322330480304826479157575814),(969,87421711687819),(971,3383631),(972,9298172433577429663858),(976,3514715),(980,1071971074416238727),(983,986403780672577675),(985,702641815480746012),(995,34155069282443883503075345),(996,34156139382775536758947882),(997,3416427),(1001,1785946),(1004,1126024162059640946),(1011,11585118278274758623261),(1012,5534437603311664840718),(1014,3416445),(1016,137452041224306),(1017,10671513714),(1019,3383659),(1020,1139547610090717298),(1022,136902151151730),(1023,13490135175),(1029,27808651491859996669722653),(1030,309519165923766780676683456544),(1031,9224435015573411848331),(1034,1121523863517569138),(1035,874044004309795995606527475792),(1042,1917034),(1049,8458383828544200429253268336779290),(1052,10551893420373096783894),(1053,102815008792729),(1060,123158188507169),(1061,9224245841297908424861),(1063,58034195383254618657267743),(1066,9224493557421100908658),(1067,23878683261842879380979743),(1075,131957033074838),(1078,14508844018487257410486286),(1088,56523185741240115067994166),(1091,864771402066083904),(1092,720662262310920328),(1094,981864992377716826),(1095,1008886590141939808),(1102,75566497644411818020651146),(1105,1135006073687965820),(1107,1058448728715944075),(1108,13023883251232220504078),(1109,8264925050529462878257),(1110,1425454),(1111,1008911879848984609),(1112,14295416946),(1133,869298093920854161),(1137,19647110820264355939139598),(1140,16980467758),(1148,68008977151764571309482017),(1149,1013412731167154326),(1158,9799024774),(1167,106390084321065885076414496),(1181,1121530461728391362),(1184,16644784218),(1188,557105359801759038414996586510),(1195,1008893188151312417),(1200,106115288629401),(1205,248),(1207,1008911880251703329),(1209,4543737650481146651058823999266847),(1210,1794259),(1213,113810125037713),(1215,5111761502066994175337067939487770),(1218,3383583),(1221,1121502422235349149),(1222,19647258389713345988214801),(1223,10551947470165694996502),(1225,1058459725644046478),(1226,1058459725644292241),(1229,3383599),(1230,309514329630174494103362068497),(1232,1080943082252017745),(1233,1085473625619144864),(1236,130855844044935),(1242,11806425149669892284448),(1243,14206428078128464511811598),(1245,13288808583),(1246,10551947470165694996494),(1248,121),(1249,2398324453952106733582),(1250,1008911880251637793),(1252,16913465468),(1255,14508844018487257410519054),(1258,1058449279075737739),(1261,15772377263),(1262,19647258394216945615552526),(1263,10067452039),(1265,132506252337312),(1266,87971601784974),(1267,932341340871843994),(1269,5866722219609307922478),(1272,3514721),(1278,309520072249192106574746091552),(1279,3383643),(1280,279806791223248854758038175773),(1281,111225787599529898595065903),(1282,3416379),(1285,1126031863943118895),(1286,9335178522163108225184),(1288,139103322202272),(1290,106113543651481),(1294,1076484020094230688),(1295,16644685902),(1296,80273610948662),(1297,3547439),(1303,932347937941610635),(1309,842261101920067731),(1315,1597590),(1316,1080987069696835665),(1319,16644833376),(1323,34155733468823776722681870),(1324,3416411),(1325,1071971074416648334),(1331,9224426000128558121099),(1335,14508844000472858901004302),(1340,3481969),(1341,1135030266030686301),(1342,932341340871843987),(1346,19647110820272602746191886),(1350,7637699726526800527495),(1351,37783211921949166198521888),(1354,1085491219147350155),(1359,11142315338119445266446),(1360,869298093518168209),(1366,1058460275534192779),(1368,16779190318),(1370,932333094467477639),(1374,1085495068646301872),(1375,76171514199768713148104873),(1376,115462009725075),(1378,123708950913169),(1379,14094549192),(1380,15638085838),(1381,4169432591649756012561),(1385,14020088508102268911676),(1386,13893181590),(1388,13577366650333239574576),(1394,120407194755214),(1396,115462613680263),(1398,106696890622551815101317200),(1404,1715930838837313578),(1406,123709823656093),(1407,106115020226720),(1411,15101173920),(1412,9224241334398806737050),(1415,1013397337668722827),(1420,1013412731167121555),(1422,16712106153),(1423,648548036309671951),(1424,783705503623798799),(1425,9334921798841533825192),(1426,1126020317460406426),(1427,27808651491856696322809878),(1428,18136064199188913963876366),(1431,11806479192865420607517),(1432,13356005721448725102666),(1433,869298094524833945),(1434,309519165923789306371334471709),(1437,711654513233231905),(1440,12765709902292852490266),(1441,932341341542793350),(1442,1071971074416271499),(1443,29319845736440270149648410),(1448,1139516820946149533),(1452,75264524673627466696597649),(1453,66497856833785376866967579),(1455,1720455),(1456,1071971074416656519),(1457,1071972173928284295),(1460,139104932995265),(1464,37783212016548400826384464),(1467,707149264002883720),(1468,63775449080547921094746137),(1470,12766097227253968789533),(1476,16779190507),(1477,9224241334399142174874),(1479,123617277192009961460531234),(1481,96718234826095207838384153),(1482,4612172457219889520669),(1484,67706967156870089911959585),(1485,37782916774043986778521632),(1490,981886983818403975),(1491,34155069322960886986653713),(1496,16779190479),(1499,27808651527870649867649046),(1502,1860037229746470938),(1504,136904768422005),(1508,87971601719431),(1509,123705729687694),(1517,14094164121),(1519,1558361475721683018),(1521,8597011493599558443158),(1523,14020088509751939129436),(1532,1085473625417654417),(1535,37783211944481459865616416),(1536,9224457533571481575594),(1538,1139516821147566234),(1541,29319845686869884500394006),(1544,1058449279075721355),(1545,1058452027854921882),(1548,1558296054712188951),(1555,136904768495769),(1556,11806479192865622130720),(1557,11806479192865622065184),(1562,34155991763780352531103776),(1568,1085473625619234989),(1570,932333094467485841),(1571,16980467919),(1572,41543202663664420536603706685876592778),(1573,70729798237268070836060294),(1577,136905573933257),(1578,15772377295),(1579,1071971074416402571),(1582,1071970520297775179),(1586,1558327940617035802),(1595,103916332540050),(1619,13892763783),(1621,702630265709109302),(1622,136349642924089),(1624,309514329630138468605683433504),(1633,122105197422654854925770786),(1636,98967590600758),(1637,1085463728873529489),(1638,5111523776171343925250159546908719),(1641,1013412731167154318),(1644,29319845736440270149992480),(1646,869291496448450713),(1647,869287647553724561),(1648,869298094323531929),(1649,106114483200145),(1652,869298643206905910),(1654,932325396946477110),(1656,87971601760391),(1664,1008893188419747873),(1666,1071971074416189575),(1670,19647258443765338347929626),(1673,873796744135131270),(1676,71939720181062681064857742),(1679,37783211921949165929889821),(1684,13892837511),(1691,102815075917971),(1692,5866749245605387747352),(1695,8781587041621451587723),(1697,16175194339),(1702,986391685037899935),(1709,927828394320977935),(1711,1572928),(1712,1687630),(1713,1835104),(1716,1966192),(1717,1013423729169260689),(1720,12987070831177165439005),(1723,1294366),(1726,2064508),(1730,986391134678106271),(1738,810742502202261534),(1746,87421443252359),(1756,8781483441785578799263),(1758,12322906976431257542670),(1759,87971601817747),(1765,9298172442926768193692),(1768,55617118610871343442477204),(1771,1135028616763613340),(1772,1121502421899878560),(1773,76473782561672416254722220),(1774,115459325362322),(1776,12987016787981905813536),(1779,12765628834750780792858),(1780,3579078221848289452046),(1782,11585037196439035723823),(1785,1121502422637977753),(1791,941344690761965702),(1792,7121294485151041167390),(1797,7121168379410651947062),(1799,136903292166328),(1801,123708950970513),(1802,896308694488260742),(1804,1080977166776803382),(1805,869293696008462390),(1806,123709756276893),(1808,927828388281180175),(1812,981899631557959818),(1815,309519165923789313519502458912),(1817,7121168378859754864656),(1821,1080969473349263407),(1827,711653963477475462),(1829,37783211917454912755327005),(1833,124806650757288),(1834,16779141295),(1835,1121502422705234089),(1840,1058466323049701515),(1850,87421308977176),(1851,810742502202212376),(1853,1053941280395296874),(1857,942134),(1862,136905372278937),(1866,195),(1868,115),(1870,80273610948663),(1875,98967590600851),(1876,16175194158),(1878,1053944571010342955),(1880,1008905284121591904),(1886,225322920576877649162462814222),(1888,98967590600806),(1889,16980517057),(1890,264946673646399610962649014289),(1897,11806425149670160719904),(1899,23878056036510077672480790),(1900,2398328957001978265617),(1904,113807104753718),(1905,4868293345967603203088656224075916),(1907,869298093786661009),(1910,10551749296938616569873),(1919,34458075608697675394416658),(1927,12765583798204147130397),(1934,14020088509750865256508),(1938,1085497268340654256),(1947,86441553765684210439553055),(1948,11142306355109513519118),(1952,623997344747949569275357003930),(1956,2398346971400487747601),(1957,8781708637711678005421),(1961,1121528812259319953),(1969,279807093454708262015361998880),(1974,792357796324418850233786949664),(1975,9664126992),(1976,1179664),(1978,16644276252),(1980,309517351944682983435171766286),(1985,981871590655615111),(1987,981886983952621703),(1989,23878388113937700028153887),(1994,166029410197518),(2001,810742502202245148),(2006,12885426231),(2012,32342344752912628957028366),(2018,32342344752912630030786589),(2021,1139535513248047272),(2025,869298093987930257),(2031,106114214731921),(2032,1080943082251624495),(2034,869297544030847121),(2037,1245208),(2038,981883686357368922),(2046,106113543643278),(2047,869295894964707473),(2052,264946977058585738679398121486),(2064,9224241334398806630539),(2068,932333094467510411),(2070,986394431937814670),(2072,16040960227),(2081,10551947454772330766350),(2088,15237573604870793191453),(2102,842260551761551505),(2104,7637740263871517638790),(2105,57128054056024804384047118),(2108,1058460275534078091),(2115,941365585173987462),(2119,114912791158918),(2124,113263053447302),(2127,1085496716705276043),(2136,7859263322892843270280),(2141,34154552733070276633559054),(2142,13577312604388730609711),(2145,13087522968),(2149,37783101309046414865981457),(2158,115462211027079),(2159,114852565058373786924490781),(2160,44131105699797613446176793),(2166,123709823377561),(2169,123709823656095),(2181,932332544376094855),(2182,113810125045895),(2184,64078972100324597892792456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14440281f31085 0x2ac7f5802102de 0x80430d90f282df 0x5bc0eb805f0162) (w 0x5be01086c703ba 0xe02132c2651fc1 0x1d8a1e2c5a30d6a 0x3fac0108f6f03e6)) (q (w 0x31a1fcc0ab07ef 0x11b4192855b0d7e 0x37c2d1829500e6 0x2bf42ed85b10702) (w 0xfe46df8e95008a 0x2ac10081dd02de 0x5be3618020818f 0x61c190839b0781))) (q (q (w 0x17c37c861a8643 0x176419081b700ba 0xc8669b818703ae 0x7ce42c81f31031) (w 0x27c1038dd707ad 0x3fac0f990f30bb6 0x80406383210156 0x14a04fc16f03ba)) (q (w 0x10ac060805d06d2 0x5c41f7867f008a 0x8040ee809f19a6 0x3a5406380ab05c6) (w 0x176c1e280de80a7 0x3a54093821c813f 0x80487981dd0bb6 0x312c15a90708157)))) (q (q (q (w 0x2dc53e80bb13ce 0x2ac4f1817b020a 0x22b400e820103ba 0x2022029ce9500a6) (w 0x1752055c86903ce 0x31e0f581dd19c6 0x77421783a3149d 0x19a063c0c703d6)) (q (w 0x19a063c0c71d2a 0x262c527416fa186 0xccc196816f1d62 0x14c0f581dd018e) (w 0x17641b2819e818f 0x384c363821c82df 0x8442385d90bb6 0x4e40ee8d7703be))) (q (q (w 0x31e0298feb018e 0x2ac02281dd013d 0x31c4ab8b3b1fd6 0x31c4ab85d900a6) (w 0x37a029c1dd00a6 0x11404fc3810d6a 0x3a542ec85a30bb6 0x1c641ef80368157)) (q (w 0x32c50e8129062e 0x176410e8161017e 0x16d409380c78bb6 0x2ae0ee80530156) (w 0x14c05586c70409 0x922055c02103ba 0x14a065c12f0066 0x228a06fc1dd19be))))) (q (q (q (q (w 0x14a09cc3fb07fe 0x107c73d41619fa6 0x125438b8611028e 0x1fac1a68f1d0d46) (w 0x172c3d889ff0e5e 0x1cd40b48e53068a 0x5841ff876c828f 0x820b0c05303ba)) (q (w 0x2cca0cfce53075a 0x584196805312c2 0x39ec14e825a83bf 0x149c2fa83670d46) (w 0x5a42c88127028e 0x394c758819f1fda 0x4463b81390e6a 0xfbc20183fb1c02))) (q (q (w 0xcb445681df07aa 0x77406f8161064e 0x3ac206fc0ab0042 0x4e67d18d9503ca) (w 0x51e88890b10ab9 0x7745508ee70271 0x58606f80ab00a6 0x8209ccfdf0271)) (q (w 0xfb409c419f83c2 0x2ac06f8053033e 0x1b1c39240df82c2 0x4e6029802112d6) (w 0x2ac5cc80df81be 0x3fc434416180a6 0x4e004800f0026 0x4bc0dd803d000d)))) (q (q (q (w 0x4a401981a6807b 0x2ac06f8d0100a6 0xe844b98e0081ff 0x5420efcd0107fe) (w 0x109a0f2c12f13be 0x79e1d0814f050e 0x79c4448e151581 0x79407f81a70212)) (q (w 0x7740dc81bf00aa 0x2ac06f8d0100a6 0x4261d0819a80ab 0x37c68080550022) (w 0x460ee80530156 0x69c03180dd0335 0x1541ff803d0022 0x58405580df1a02))) (q (q (w 0x53a008c1dd00a6 0xf407f801103be 0x14c0ee805507fe 0x58405580df1a02) (w 0xfe097803e8023 0x54402ac4710ac1 0x774067803f01fe 0x37c0098d0100a6)) (q (w 0x11a008c0110156 0x14c0ee80550212 0xf22023c0ff01be 0x53c1d280558d86) (w 0x840ee80ff008e 0x11e05580df00a6 0x6d47c38df300a9 0xffc008802105ae)))))) (q (q (q (q (q (w 0x34040ee8161007a 0x14c02380ab01be 0x11c01e83ff085a 0x14c0ee8d0102c2) (w 0x69a008c0ab01be 0x2f8a01ec007001a 0x11e61383a50196 0x55c2b08025009d)) (q (w 0x13c0198058809f 0xe946138047007a 0x4440b0801303ba 0x37c68080530022) (w 0x82009c0ab0023 0x2ac06f801300aa 0x33741d08dd08027 0x3a74019c0fd1d4e))) (q (q (w 0x27945e48a1500b6 0xb4c125403d825a 0x291c50a805b007a 0xf609689e51792) (w 0x11e120823f08d1 0x54a027c02b13c9 0x4fc4b08b33034a 0x16c0198249111e)) (q (w 0xf40638a1513ca 0x4c027812d148e 0xce0ee802100a6 0x13c01987f30495) (w 0x28540ee89e500b6 0x14c009812d148e 0x4e01086c70272 0xce09981dd19e1)))) (q (q (q (w 0x284003845d08f1 0xf6004807900ee 0x5b2027c02b01c1 0x1ffc1c0405383ba) (w 0x77402989c50bba 0x14e01980090026 0x17741c0803b009d 0x774029896f0566)) (q (w 0xee01980090026 0x13e019801303b1 0x17741c081b1007d 0x45401e403f8012) (w 0xe412b815702a2 0x13c097803f138a 0xcc00981dd0076 0x4bc01c81468077))) (q (q (w 0x77401d824500d2 0xee01980050026 0xf612280670565 0x8e01280230ac1) (w 0xcc00480130079 0xe0403990dc804b 0x45405f85d90b46 0x54401d8009000a)) (q (w 0x8c0ee8025025e 0x774012812f028e 0x2122002c023000a 0xcc00280098026) (w 0x2bc04f85d8800b 0x2f6c0ff8d388047 0x3c4758809148e 0x960028013087a))))) (q (q (q (q (w 0x54c020824d0755 0x2f6c2a790b10a62 0xd2c002801301d2 0x176c0968a4703ba) (w 0x332c456403383ba 0x4c093856c8077 0x22241458dfe807f 0x10600281dd0252)) (q (w 0x179c00a81ed110d 0x14e34780b2809f 0xbc2ac40558a5e 0x18e03e8ad480b3) (w 0xf203bc0ad1159 0x1ca4177403d8576 0x27e094850e80fb 0x176a055c32b1159))) (q (q (w 0x3a540ee85e101d2 0x179c033884e8167 0x140098e950166 0x1042ed40b38012) (w 0x7740598069009e 0xf400480050026 0x8a01ec0090026 0x7742ed803f1c3a)) (q (w 0x2601e800f0012 0x4b41fb86c701cd 0x60c0ea8021161e 0xf600481dd033e) (w 0x92c0ff8bcb1ced 0x54060824d0492 0x34dc443801d004a 0x4c0ee819f0012)))) (q (q (q (w 0xcc0044015800a 0x9403388f8804b 0x67c0048d37110e 0x3a54002801303ba) (w 0x176a00ac03d002a 0x438473a40238046 0x28bc44388fb0da6 0x67c0048d37002a)) (q (w 0xce002801303ba 0x23e43d9802501ad 0x5451788870066 0x2469b80050026) (w 0x75200ac1dd033e 0x3dc096833f065e 0x1400981dd0256 0x1600a819f0012))) (q (q (w 0x22bc06a8203020d 0x54002883b0aee 0x774009819f0012 0x1bd40c98d84800b) (w 0x4cc104828c8013 0x11a009c7930e4e 0x36fc0fa4015849a 0x4c3c982091792)) (q (w 0x960978ae88027 0xce0de837d0069 0x215201ac2a91159 0x1224128403d8a66) (w 0x1061a38832807f 0x2322027c7ed21bd 0x22cc42088c7166a 0x16642e740699176))))))) (q (q (q (q (q (q (w 0xc6c18f40b389ce 0x2cc1c987290197 0x8fc1208384819f 0x8cc173889a81ab) (w 0x3762c9880a81af 0x173c2e684650629 0x39e02488be81bf 0x3a60d98a5b0141)) (q (w 0x8fa07bc1191689 0x3f62df843114ce 0x30a461580f10585 0x28143bf83b90776) (w 0x5a41ed8749130a 0x1d2452c8c6481e3 0x116c13140ff8b22 0x42656a80a0820f))) (q (q (w 0x2c9a088c7211159 0x4562c884a718ba 0x49e5118f9504e9 0x1a1c328860f03f9) (w 0x4a633386111e4a 0xe62095c30d06d9 0xe7c36641399d32 0x35a46be83db0b22)) (q (w 0x1844000836f1ac2 0x3a6409c87d3075e 0x27fc0cb413f92d6 0x12042c88b410f62) (w 0x5a44128d611afa 0x10dc00080fb075e 0x25ac09f8e990fa6 0x18b449d40fb9ac6)))) (q (q (q (w 0x68c564413f8a6e 0x17941ae41478dbe 0x152c2e2414f81f6 0x15742ec8b070046) (w 0x8e74a811d0152 0x15842ac853b0269 0x54667488da8153 0x21020a9c68f0db5)) (q (w 0x10dc0b540e781ce 0xe7470d842c82c3 0xf544b582210856 0x25fc0f784091006) (w 0xa7446785910c86 0x22f445f88ad104a 0x5a6464826f08de 0x1fe4206853b06b1))) (q (q (w 0x5a4222896b02d7 0x5a60f08e99086e 0x329c17d80db049d 0x23466483010ce2) (w 0x219c0a8881500da 0xf541f08e571082 0x20c4b588c50d8a 0x233c23780ff137a)) (q (w 0x9bc45e81691ac6 0xa4c0438d6081b7 0x20c06d84091c5e 0x164423780ff137a) (w 0x9bc45e81691ac6 0x232441288cf0c86 0x1ed417a86b8810f 0x261427a84f10fda))))) (q (q (q (q (w 0x71403d80db8e92 0x16443218087023a 0x358c41281c1119e 0x11bc45e88c91182) (w 0x270446286c504de 0x546222816a810f 0x2314362896b010e 0x21e00281e1086e)) (q (w 0x5a60438e990ef5 0x3a20b6c10108dd 0xea40a041939326 0x70470c8e210002) (w 0x35f20a0c96b117a 0x65e4b580ff071e 0x71c40180830325 0x50433681971dda))) (q (q (w 0x184445c896b0be2 0x5b408088bd023a 0x5a445f8e99115a 0x33b20c9c1e1010e) (w 0xd5c11b843501d6 0x45435c84f109ea 0x704467807b0b22 0x22f446488bf1182)) (q (w 0x41e4682823e80f7 0x1634112810306ae 0xbc03d836f05be 0x22f40a081970cda) (w 0x25ac4c281010f6a 0x3a640b68193038a 0x21c0f088b9117e 0x1ee0028169115a)))) (q (q (q (w 0xa405c80a50d05 0x1c645b48abf119e 0x78408088bd12d6 0x1ec194866b1d32) (w 0x143405680ee810f 0x3a640f0816c814b 0x13cc27b807c815b 0xc14184854307ba)) (q (w 0x26740878b290752 0xa744018b211d8a 0x164443f88c1115a 0x11ec39f8b4080fb) (w 0x143428284df0c82 0x2e60418e210cd2 0x2a7c07c848504c1 0x29643b383bd1682))) (q (q (w 0x1d2c16483dd140a 0x3af40878b290e92 0x1f419c80b9137a 0x2da445e88cf0b22) (w 0x2304056896b06ba 0x22b414e81e1118a 0x70421b8825010e 0x358c03d813900f6)) (q (w 0x1f630782be80f7 0x1ee1d7800500f5 0x28422d80590211 0x21e74c86e280b3) (w 0x157452c8b7d1af9 0x3cdc4b5874903c6 0x22ec3088e55115a 0x78402488bd1082)))))) (q (q (q (q (q (w 0x1ec08e8e9904a6 0xd6a056c087075e 0x1a5c3b940b99d32 0xcc43a483e10b2a) (w 0x175c4c78d7d1082 0x78c024846f0002 0x18444b580510fa6 0x21c05680b91d32)) (q (w 0x282028c3af00f6 0x2b6031855d0a5e 0x74c12a40eb823a 0x14600280508207) (w 0x19da084c04500f5 0x102c55e80ef05e6 0x1ec28480510652 0x27fc60c840681df))) (q (q (w 0x2f9c38187eb0e92 0x35f4351859507c2 0x18c0f182671082 0x35a41d788250fa6) (w 0x14474c896b03c2 0x1405c8109056e 0x1ec0f080488213 0x4240b7807a821f)) (q (w 0x22f403f88ba8283 0x1440a0807f83c2 0x50608781090172 0x1ec0a0822d00fd) (w 0x2e4087810900a2 0x1ec28d85da80ff 0x2344a4410980fe 0x78446388bd1176)))) (q (q (q (w 0x43c15b8109011b 0x1ec05c807f13c6 0x35f2084c00500a2 0x25ac20a8b6907c2) (w 0x22cc42088031d5a 0x14407788ad03c2 0x424116810f00fe 0x774116808d00f6)) (q (w 0x2e408782b70212 0x22e2028c05100f6 0x3462028c05103c2 0x279c05d8a7d005a) (w 0x19c421c402d8ce2 0x42c01b407b915a 0xb203fc40d0ff2 0x19c44f3803100c2))) (q (q (w 0x23662a826e80c3 0x3be420816312fd 0x3bc8148dbf1441 0x1fc45688cf0b22) (w 0x2dc371843700c2 0x21844598e9912d6 0x15a084c8bd00a2 0x42445f410b861e)) (q (w 0x2dc3f98a208213 0x3da05bc05110c2 0x2c401b81d700aa 0x3a644b580b70016) (w 0x424334805110c2 0x22b2005c1e1011a 0x14e4168403793b6 0x19ac6dc842e811b))))) (q (q (q (q (w 0xaac21640b78652 0x2de19480b715fe 0x3de5a883a103ed 0x1cec7e584991bb1) (w 0x1fe38c807f2062 0x1fc4b541098c56 0xc3c0478f3880ff 0x1043f3410f9596)) (q (w 0x8e4420816307c2 0x288c397810f1006 0x39543df87b7115a 0x40445e85911bc2) (w 0x1844462807f119e 0x22fc45988c91d32 0x144430800b1176 0x3322020c13903c2))) (q (q (w 0x28345008f7501ee 0x4240808001117a 0x22ec459862b088a 0x2324412805110c2) (w 0x432c401407f917e 0x40b40b989eb0102 0x20645d85bf0302 0x22f42c888171bc1)) (q (w 0x1fc46780690102 0x22fc45988c91c32 0x209402888611176 0x2102040cec300ff) (w 0xed475682390d76 0x25ac19a80b7115a 0x233c13788bd0b22 0x209474c807f0102)))) (q (q (q (w 0x22cc45f88bb0082 0x14400581e110c2 0xca40bb80288017 0xa4c14e88ad0cd6) (w 0x3c21d8c488053 0x1b940bd866d087e 0x176419281e2801f 0x86422185db0322)) (q (w 0x3e10c800f0083 0x1e62020c17b0081 0x1bc42d587890b46 0x206171826c80ff) (w 0x2f205bc2e30181 0xac445640bd85c6 0x2ee05d88ac8183 0x22b207bc2e30ce5))) (q (q (w 0xb8c45541098ce2 0x5a6171878c8283 0x22b209ec13d1159 0x2d0c456416f932a) (w 0x5de6b588ac82e7 0x3b8a0bdce571159 0x3954456418185c6 0x64e171889c8323)) (q (w 0x192a0cbc2e304b9 0xb8c35b419b85c6 0xc601888ac833f 0x22b200ec01d1159) (w 0x29445641a5849e 0xb601688ac814b 0xb2030c0611159 0xa6a016c061036e)))))))) (q (q (q (q (q (q (q (w 0xc3c1b6406183c2 0x23345b488c51192 0x22ec276808f00c2 0x200c45f88e9188e) (w 0x8445c800b042a 0x784463805110c2 0x232408788c480c3 0x288c37880371712)) (q (w 0x8427685cf0f7e 0x233c2cd8c551176 0x82c42088bf00c2 0x22e400582151006) (w 0x231c02888610042 0x23c1b6406183c2 0x386445d830f034f 0x2e2462388c51192))) (q (q (w 0x231a0d8c6e511d2 0x20ca0dac1e1010e 0x1f9c34683470c22 0x1edc39789ff0fda) (w 0x13b42e787bf0f6a 0x233c1f081b51176 0x22f40b185930362 0x22fc45988c700c2)) (q (w 0x854401820b1082 0x218401088b90016 0x9ba030c1e100a2 0x5420d8c0610c3a) (w 0x10dc4b58e9916d2 0x1d4a0a8c0610c3a 0x82c42080211c16 0x35c477f85ce836b)))) (q (q (q (w 0x1e844f8810d1e1e 0xeec23f87790e86 0x230474c80290ad2 0xf8430e82111046) (w 0x82c42081630b36 0x18446781b51192 0x22fc01088b90016 0x784459805110c2)) (q (w 0x7840a881b1117a 0x18645c807e8017 0x2c028800f10c1 0x3a0a007c1e112d6) (w 0x1841d8407f83c2 0x3c03f82f70cda 0x1440f088610432 0x1b1417b400f8016))) (q (q (w 0x784462800f0cce 0x86445c8040801f 0x25ac005805110c2 0x165412c404183c2) (w 0x22ec0b088bd02c6 0x210445983e10d8a 0x232402088cf0092 0x784462800f118e)) (q (w 0x165407740618016 0x184082802d117a 0x22e44598041119e 0x218410c80491082) (w 0x3c005805103c2 0xa435d88bc8083 0x2da406288bb119e 0x3c463804113c6))))) (q (q (q (q (w 0x210445c88b312d6 0x78443082190092 0x204a005c00b00a2 0x4fc000400f8026) (w 0x834057402986de 0x1fc42f880588083 0x26ea028c6110572 0x1dfc0ca406188be)) (q (w 0x20c08a407f8eea 0x2ac05240af8bfa 0x1ea45d2910a814b 0xa0403e86868157) (w 0xfc1a4407d830a 0xdac359403f8dde 0x1a7a062c40d02d6 0x1e1432089f10342))) (q (q (w 0x3d8a077ced30e56 0x1d6439d858d0c82 0xf2077c0ef07aa 0x6940b9403d8b7e) (w 0xbc1c741058212 0x1ee74c807a805f 0x1edc1ab816f0159 0x2bc2c8839f023a)) (q (w 0x4243088101117a 0x218445f88b91d32 0x22cc03d88cf07b6 0x2b60f0800b116a) (w 0x26c1dc80f90689 0xa8400c872f13fe 0x10244de87f50fd6 0x164404280f115a6)))) (q (q (q (w 0x190c45e846f022a 0x2b421b88c706ba 0x21fc74c81090982 0x218445f88c91182) (w 0x22cc03d88cf07b6 0x660f0800b116a 0xc6427c8cb10595 0x233c00c80771006)) (q (w 0x22cc46488bf00f6 0x3a640f0800b116a 0x1de14980f48033 0x1c0418982cf0fe9) (w 0xf6c32185911736 0x18ac7708293119e 0x1c6437188bd0062 0x230446488bf01da))) (q (q (w 0x78400588b51166 0x6600c8e990212 0x2c40184f9069d 0x6204dc1e11192) (w 0x11ec0bb4019800a 0x9bc3e98b951006 0x10e44678643010a 0x124420810902ba)) (q (w 0x22cc46488c71d32 0x64043800b116a 0x190c5cd40ad83c2 0x200c46785950632) (w 0x3b410b862b117a 0x2b4430802d0e32 0x12446388411d32 0x2c45a88b31192)))))) (q (q (q (q (q (w 0x21c00c810903c2 0x5b40424019800a 0x200c74c8439119e 0x22d400c8109014a) (w 0x78446388b30016 0x15408c402d810e 0xedc082834718ae 0x22e42c8807f1a52)) (q (w 0x22cc46783db117a 0x25ac149800b116a 0x18ac07680310176 0xb443087191d32) (w 0x42400c808703c2 0x2a540558104810b 0x21445f85090092 0x2ec74c80ed0062))) (q (q (w 0x4240f0802d10c2 0xb9200cc0870032 0x12420b884108f6 0x14d4029402d8a12) (w 0x6600280188063 0x3a64029c62b0189 0x784467896b086e 0x22d404388c704d2)) (q (w 0x2c01088c11166 0x21600c81e11192 0x57468680871d59 0x22fc024884107b2) (w 0x22d4464830d010a 0x78443080211166 0xeea042c00b0032 0x22f4237859100fe)))) (q (q (q (w 0x1c6446785bf07b6 0x2c45a8e830872 0x25ac33480211166 0x78404380191d5a) (w 0x78474186e2814b 0x47c1c982f08157 0xc0c18380950122 0x343459482ad094a)) (q (w 0x2b1441180ab1d5a 0xf640ae898d1006 0x29445f80491082 0x23040108861010a) (w 0x2c45a88b310fe 0x1fe2042c01903c2 0x2ae21b80a5805e 0xb9c2fd85ff0f91))) (q (q (w 0xbd42e640ad861a 0x13c44f887ed015f 0x30d43ee87d709ea 0x3cc2ba40bb8cf2) (w 0xbfc4c289ff058e 0x2ba04ac09505fa 0x2be3da87eb0952 0x233a062c53b06a9)) (q (w 0x2324463826900a6 0x22d445988c1117e 0x25ac00c81e10016 0x14e04384371d32) (w 0x1464b58e9900a1 0x15406181191a7d 0x1fc74c8ded068e 0x2c40db88bd0b22))))) (q (q (q (q (w 0xf6c46388b90cd2 0x9f469480b5119e 0x22d445988bf00a2 0x21400c81e10016) (w 0x99a028c96b00a6 0x231c18680d900c6 0x2c45a88b31192 0x25ac74c801903c2)) (q (w 0x2c40164019810e 0x101445e8a21119e 0x22cc0808d290fe6 0x19a40f0800b116a) (w 0x6402880850982 0x3ea00cc0051d32 0xb645a88610202 0x2c45a814f10c1))) (q (q (w 0xb2028c01903c2 0x14400c81e10016 0x26c0098068805b 0xb400c81e1119e) (w 0x78445c8028805b 0xdc401680518032 0x233a016ce9912d6 0x22f44b58cb101de)) (q (w 0x22ec70c8101061a 0x78400588b51166 0x23240168e990032 0xb60f088bf03c2) (w 0x14e229800104f5 0xa641a740699006 0xdc4000805100a6 0xb40f0800b1172)))) (q (q (q (w 0x25ac05c8e990032 0x25ac087806880a3 0x1dfc4cd86c50172 0x231442083d91da6) (w 0x22e446480491176 0x78400588b51166 0xb60288019005a 0x14629b83310bad)) (q (w 0x22d2016c0050059 0x402034c1e10016 0x640f080fb029e 0xd6c081406980d2) (w 0x640f088c50d8a 0x7ea034c069005a 0x1a443040858452 0x2cc065406983c2))) (q (q (w 0x1a600280688137 0xde2058c2ed1985 0xc0413c831100ee 0xe0c16c8cb10106) (w 0x1fc009880309da 0x1204467859107b6 0xdc455888c70c56 0x25ac01680691d52)) (q (w 0x22cc00588b51d32 0x6445d80211182 0x78405c88bd117e 0xa40098ccc80ef) (w 0x22d44b58e9900d2 0x6445d88b30016 0x78405c88bd117e 0x1394094407780ee))))))) (q (q (q (q (q (q (w 0x1edc61585cf0602 0x1f9c1a388330f02 0x184401488cf00fe 0x3a644b5802d0032) (w 0x8400588b507b2 0x22f40b188bf0b26 0x1dc42088b30172 0x324401407f83c2)) (q (w 0xec20d819d0b9e 0x3ab43c387450f6a 0x3743d889ff0526 0x1fc46384811bce) (w 0x2e445e859302c6 0x22fc03b884107b2 0x2c45a8069005a 0x6445d80211166))) (q (q (w 0x64081400b83c2 0x2e4016800b1d32 0xecc005c0190886 0xfc40bd8b228033) (w 0x2a010c00b0b16 0xfac005402d86a6 0x1a6157800a8077 0x2a03bc6190015)) (q (w 0x624005407f8316 0x2d60be800a8167 0x2a05cc1870015 0xf1c00540c98306) (w 0x3660bc800a8197 0x2a06ec1710015 0xfbc00540ef82fe 0x3ce1e6800a81e3)))) (q (q (q (w 0x2a07ac3d10015 0xf4c00540f9879e 0x41600c82a681f7 0x2a086c01906a1) (w 0xf7c00541158dea 0xd601a800a8253 0x2a060c0c10015 0xfb4005414f87e2)) (q (w 0x5761df800a82a3 0x2a0b0c3f50015 0x220400541639476 0x5b658c800a82d7) (w 0x2a0b7c69d0015 0x304400541719346 0x5de29e800a82e7 0x2a0bccc130015))) (q (q (w 0x1ebc005417d899e 0x60e37b800a82ff 0xa8a0c2cc050015 0x353400541878032) (w 0x62e584800a8313 0x2a0cace610015 0x3d2c005419d9be6 0x696620800a8343)) (q (w 0x2a0d8cfe50015 0x3d0400541b5a0da 0x70641d800a8373 0x2a0e9c84b0015) (w 0x65c00541938326 0x63e0c7800a832f 0x2a0ecc8a70015 0x67c00541dd9716))))) (q (q (q (q (w 0x77e1bb800a833f 0x2a0f0c9d50015 0x73c00541e387e6 0x79619b800a839f) (w 0x2a0f3c2310015 0xc8c00541eb867a 0x7be36e800a83db 0x2a066c0cd0015)) (q (w 0x640cc41f38796 0x666369800a8033 0x2a00ec01d0015 0x408400541f5945e) (w 0x26004800a83ef 0x2e0848e9901d9 0x4541c280cb0111 0x10340ae8dda8197))) (q (q (w 0x2c06540ed8c5a 0x3a6401b84370182 0x1bb45af80468213 0x11e08a8537029a) (w 0x2c74c813f12d5 0x1af43558a66827f 0x1ce429b8115008e 0x11c40ac41fb8dda)) (q (w 0x5840d686af01a2 0x4d41ba826b0142 0x1d5c1af8b250006 0x14dc08a80f50112) (w 0x1fc396807681eb 0x1bb40fd803d01ea 0xdc21b814d070a 0x4fc00581091d32)))) (q (q (q (w 0x61401a80208017 0x1ec74c827e8043 0x61a01bc00b12d6 0x3a640f6407b858a) (w 0x42674c837081eb 0x189c04b816500f5 0x1fdc0498dbd1682 0x1ed43a7879713fe)) (q (w 0x16442e78e2f0f7e 0x1f4c27586430902 0x35a46b088251afa 0xdc07a8d770212) (w 0x2e6b180050016 0x3a6401bc1291561 0x3b2005c01d0016 0x161a03dc037006a))) (q (q (w 0x24e08a859d0a66 0x210446783e70835 0x1bf204bc8b50092 0x1f4c321848115f2) (w 0x35a46b088251afa 0x57424a86a30196 0x3040a5817b07aa 0x4440f58293006a)) (q (w 0x4f40948191006e 0x383c563403582de 0x18dc6ee40c18a6e 0x3ec0c580d1163a) (w 0x8416e803502fa 0x3a64094803703d6 0x3772010c00b12d6 0x1f6401b82dd12ea)))))) (q (q (q (q (q (w 0x4a4005816f027a 0xd674c802112d6 0x3e0c72390870151 0xd400085d715fa) (w 0x4a401b811105ba 0x2c4b580211d32 0xd614786168043 0x8742ed81490e81)) (q (w 0x14dc3ab83850182 0x4a408880cb80a2 0x25ac74c816f027a 0x5f403940ed8016) (w 0x1ec3fc86a106de 0x6a40948111006e 0x99a039c16f027a 0x1f1c47b407b98a6))) (q (q (w 0x104c6b086c91ee2 0x6e41ea8049043e 0xcc403d863701f2 0x35a402985d90bae) (w 0xdc01081290002 0x4f40c181290222 0x3a64076807302de 0x866bb800b12d6)) (q (w 0x14c2408ba71ee1 0x35a46b088250fa6 0x3b40108d7702b6 0xdc0b781110352) (w 0x2c4b58e990252 0x2a32005c01d000a 0x7601c8fdf0102 0x8611a80d71109)))) (q (q (q (w 0xc0c18380cf0445 0x1dfc3da80378136 0x26424087e880e7 0x17ac85e895a8103) (w 0xf9c40640cf8bd2 0x282c00540d78b36 0x3d626a8ae481db 0x4540db8d130325)) (q (w 0x54400641098016 0x1740ea81ef03e6 0x75a006c1d7066a 0x2f2202ec2150146) (w 0x3d411f40a3842a 0x4540db81090326 0x311207ad10d0016 0x84455a4109842a))) (q (q (w 0x45674c80288223 0x423c054413592d6 0xe3445d40a98bae 0x20e46b0413d9056) (w 0x4fe4da877f130a 0x358c7f5801f0135 0x1dfc1868d611afa 0x35dc4da878513e2)) (q (w 0x266c53c8021019e 0x357c4da877f0f06 0x35a44b7800b026a 0x231470c836c803f) (w 0xc3404c8f8b1ac6 0x8609e800b1ad2 0x26e40f838d10c1 0x25bc00f8d5f0042))))) (q (q (q (q (w 0x208c01b88ce803f 0x1ca010c8c1117e 0x35f46b18feb12a6 0x1ed47ca80210d92) (w 0x1d2c4c287670efe 0x8604c88e31072 0xc04185807d1005 0x7a01bc6670016)) (q (w 0x2cbc420401f8272 0x51203ec8cf0092 0xc0433381f103f2 0x2c09f88e31ad2) (w 0x41443bf40cf9d32 0x1f43e985271082 0x104c129855d0092 0x35f403580cf023a))) (q (q (w 0x358474c800b0132 0x35dc00f8d5f026a 0x21042938e4a819f 0x1f4c02486a31592) (w 0x3041c686db0dbe 0xe2c09a8d7d1fd6 0x357c0678cad1d32 0x357c067809b003e)) (q (w 0x48c010401f800a 0x1cc76b4021871a 0x20e426489850c02 0x1cc08e808080e7) (w 0x23143e985910902 0x8443f88c10202 0x20946be8d631fd6 0x4d46b08e990016)))) (q (q (q (w 0x35dc6af896f003e 0x3dc403385288043 0xe3436481e91db2 0x2102033c00b0826) (w 0x40402488bd1ef2 0x26403388c7119e 0x357c6b08e990016 0x8400f8feb026a)) (q (w 0x3b200fcd77000a 0xdba010ce990252 0x22033ce990b76 0x1d5c0ca81330736) (w 0x2605c85370fe6 0xa44510859102e9 0x4cc092888d1cea 0x247c3e940738262))) (q (q (w 0x1e144f88d631afa 0x1cc0f083d51da6 0x20c8394073800a 0x2c0ed80f901f6) (w 0x157434b8e990252 0x357c6b4830d000a 0x20674c801f0016 0x5d43df81cb1081)) (q (w 0x358c7f58d7d1bc2 0x1cc04080dd14f6 0x35a40028d5f0016 0x3a6400f80090052) (w 0x75a039c96b1ac2 0x17c1358189035a 0xd7c0448b2500ca 0x4a405c85370d2a))))))))) (q (q (q (q (q (q (q (q (w 0x196039802080bf 0x178a007c00f0a51 0x1dfc35189ff17be 0xe5c0078419151e) (w 0x1b241c684810b22 0x20947f58d7d0fa6 0x1474c81290016 0x27fc5ef893a80e7)) (q (w 0x2cbc68f877f0d46 0x27f2040c591000a 0x51c35184a10162 0x142b285670db6) (w 0x336404e8bfe8137 0x2041c583930136 0x200c009884107ce 0x22f42408591072e))) (q (q (w 0x23044638823119e 0x350c005807310fe 0x17c00281290e32 0x3a641cc802900d6) (w 0x357c00f8d631ac2 0x1d1c044401380ca 0x19609480b90312 0x22009c01312d5)) (q (w 0xba2039c01f1d32 0x18f414982e704be 0x19ec0ec86411c52 0x266c53c86970c52) (w 0x1dfc3c1807b0662 0x2e4c18685d70532 0x3fac6b480530002 0x4c1cc8d5f0252)))) (q (q (q (w 0x1cc74c801f0016 0xa640d3407b800a 0x2c02980011006 0x231446488bb1d32) (w 0x1cc03d88c9061a 0x357c74c800b0732 0x3dc039c96b0026 0x3a6409487190016)) (q (w 0x1d44331834280f7 0x2e402880c100ca 0xa54094871903be 0x2e4039809300f6) (w 0x25ac0098e99003e 0x14674c8102803f 0x4e00f801300f6 0x138200fce990dc6))) (q (q (w 0x19633684df020e 0x7c21b80a50025 0x4c13e896b1d32 0x12bc29b8b6280e7) (w 0x19b403dc48f02ee 0x6dc74c80730252 0x7946ee40818026 0x24e74c80898a6e)) (q (w 0x2ec2040c081086e 0x20474c809b8252 0x1d0402a40818026 0x264c074809d8a5e) (w 0x3b6404188130163 0x2c364838d1386 0x30674c8feb0cda 0x238c40180830161))))) (q (q (q (q (w 0x19b474c800b1db2 0x1efc2548372819f 0x277413a8985171e 0x2c7a074c30d0392) (w 0x3a6400580830162 0xf9c07340b18cda 0xe5405889dd01d2 0x30443f88c1019e)) (q (w 0xc346be8feb0fa6 0x6417440e78016 0xbf44cd90bd0ec2 0xa0c3bf85fb02ce) (w 0x3b6186841d2176 0x8bc038853b095d 0x372c075855d1352 0x22fc22980bf0092))) (q (q (w 0x1f7c076813b0d72 0x231405882750f7e 0x484091887f1182 0x4743998d7d1fd6) (w 0x204039812901ce 0xc34009866d0c3a 0x2c6af8e991ad2 0x90c08640719aee)) (q (w 0x119c13b860d0712 0x42f40b2876f0f8a 0x29e40e282c715b2 0x1dfc3c189850ee2) (w 0x1b241c68b931126 0x2c1868e990246 0x15bc40640e78c86 0x182c1238b3107c6)))) (q (q (q (w 0x2b485e82970bee 0x1fdc53c81c5058e 0x1dfc3c189851336 0x182405740eb8c86) (w 0x164407480bb012a 0xe4c1f288bf048e 0x107420d8097072a 0x2c1868e9901d6)) (q (w 0x3a6460887f0c86 0xf8c27d85970c41 0x1e7c177808b0386 0x9c42518a8505d6) (w 0x18242fb85fb0c16 0x2b456c90bd053e 0x27fc3fb87ed14f2 0x1dfc3c087831336))) (q (q (w 0x484321830d083a 0x17dc85e40eb823e 0x266c3e587d50c4a 0xe4c17580ad0eca) (w 0x48408f80eb072a 0x21fc46088c501d2 0x3fac3e9864301ce 0x4c26088251afa)) (q (w 0x35a40388d770016 0x20436580731abe 0x2b65ac8ec080e3 0x60c3568b591991) (w 0x394a073ce990252 0x79406280310ebe 0x3043be80770602 0x1b243348129213e)))))) (q (q (q (q (q (w 0x3dc42868f53054a 0x3fac091838d1db2 0x2b2018ce990016 0xc421b81830d5a) (w 0xe3476c8f711ea6 0x4a400586c90246 0xc674c8feb0cd2 0x1f8c2c886a501bd)) (q (w 0xf8c5c788bf0a82 0x106403e8307006e 0x19d4365800b019e 0x187474c88c110fe) (w 0x1ed43bf87490fda 0x1f605881c9130a 0x2840d186d11bb9 0x21b41c582931802))) (q (q (w 0x2c4094800b00fa 0x1f674c809d006e 0x4142c883e50e01 0x12417488bf0032) (w 0x1dfc42087611336 0x10740b3815f05fa 0x49c3fa887f0506 0x34c08b40199182)) (q (w 0x1244f18063045e 0x6409d86b9117e 0x49c3df807d0242 0x18740588065006e) (w 0x35f404e81190016 0xc446087d31fd6 0x1c46af80730102 0x39a00cce990026)))) (q (q (q (w 0x22fa01bc6691ea6 0x1dfc04b806386e6 0x3d244c28395171e 0x230443f86cf1db2) (w 0x124031407d8616 0x59c0af82711082 0xbaa031c8c110fe 0xa0c4e78363072a)) (q (w 0x48408f8063131a 0x8ec18587bf00fa 0x128401b8f71163e 0x6421b88c70186) (w 0x1f4c018887f1182 0x1cc0058d7d1fd6 0x2746af80710102 0x25ac6bb8e990026))) (q (q (w 0x2ec40554019800a 0x65a018ce990252 0x2c05c81b7221a 0x6400f80639d32) (w 0x3c40640718026 0x35f46b180570b22 0x1f4c00f88250062 0x2ec46b4830d00e2)) (q (w 0x3a6409480130032 0x2032007c00b1abe 0x1042eb85290b1a 0x29e450184e5001e) (w 0x2c3648b930f06 0x3fac6af80311afa 0x4a400c8bb11ad2 0x3a64009801f104a))))) (q (q (q (q (w 0x664655880c801f 0x35f46b1806d0b22 0x1f4c00f88250062 0x2ec46b4830d00e2) (w 0x3a6409480130032 0x66007800b1abe 0x21043c0858d009d 0x12405f80970bae)) (q (w 0x1ab4186800f0032 0xc46be8d69104a 0x7c21b8bb11abe 0x3a6400981290016) (w 0xa12007c00512d6 0x21d449389470132 0x4e74c81290016 0x391c30d863103c9))) (q (q (w 0x1d5c39683411bba 0x4a00cce990a6e 0x14dc1cc8d690d92 0x1a5c3a040139d32) (w 0x358c2c88646803f 0x2c6b08d7d0fa6 0x3a641cc8d69026a 0x4e7f58d770026)) (q (w 0xc3c07885df0859 0x37a41b688410602 0x40445f88bd1c32 0x218471088bb118a) (w 0xe646b4800b0026 0x26da009ce99001e 0x8e011886d04ca 0x21ac43a8acb1c65)))) (q (q (q (w 0x231456588028063 0x181401880231176 0x3ec0a182930dbe 0x17646ad8f8302f2) (w 0x40298afd0152 0x2c09a8019003e 0x4a400987190b92 0x3a6400783991ad2)) (q (w 0x79c428401392d6 0x1b240378f791ee2 0x2246be87d31ac6 0x4a438c80f7026a) (w 0x2c04c84371d32 0x660078013104a 0x1c6407b808900a1 0x10dc0058e990252))) (q (q (w 0x35840098019003f 0x3dc40f388408033 0x8e165806f1ef2 0x231c011801f117d) (w 0x6471088bb119e 0x3c38c80f7026a 0x4c0058e990252 0x19a405240139aee)) (q (w 0x3a6421c866d086e 0x214200cc01312d6 0x2edc19d815b019a 0x16447b884610246) (w 0x24c43a89390216 0x35a46b186c903ca 0x2c4128d7d1fd6 0x10dc0948bb10032))))))) (q (q (q (q (q (q (w 0x3c0098e990dc6 0x21445bc8938803f 0x7940498ddd10ea 0x1146be8feb0d92) (w 0x1b8c21b8019003e 0x7e00780131d32 0x24c6ee8b7d1179 0x21044308e9903ca)) (q (w 0x33442040238092 0x302a018c15b02be 0x1062c881c501b6 0x14ac278847f0ae5) (w 0x1163d285650636 0xaf45a385450a55 0x24413887a5008a 0x47408f80ff038e))) (q (q (w 0x16447b880310082 0x21fc74c800b0216 0x200a018c6431182 0x57c116874f1dda) (w 0x8c4208dcb0f62 0x22f401888bf0092 0x231c464809d0126 0x7c4308823119e)) (q (w 0x1b2c5d886e3086e 0x3c74c81290016 0x1ea009c0190026 0x19b474c8129036e) (w 0x4e009896a8033 0x204a00fc08f0379 0x20c04781d7042a 0x8e493896714ae)))) (q (q (q (w 0x166c02e83971025 0x249c428896d0efa 0x21c00483b08063 0x1bfa022c00f1d32) (w 0x2c7417c86a307d2 0x1fb42b2856715da 0x1bfa027c2730f6e 0x37641ea82891782)) (q (w 0xca029c3a3039e 0x14c10a8f71011e 0x13c011847d0906 0x2c0bc81eb1d82) (w 0x224c4a984eb0732 0x4a40e986c910a2 0x1edc3f687bf0e7a 0x3a640438d611bc2))) (q (q (w 0x115c04784c68047 0x28c09985631ee2 0x3bc2ba877d0a4e 0x3dc2019c15b0192) (w 0xe1c029801f042a 0x5e40f580231d82 0x1e5c4ff87ed0066 0x1f4c6f087b50f6e)) (q (w 0x35f47f586c91ac6 0x246b48a7b1ac2 0x4c0e9800b0052 0x4a40078399010e) (w 0x2ab4257401f9d32 0x25aa011c4e50fe6 0x1ce42e9401f803e 0x4a4356814f0c5a))))) (q (q (q (q (w 0x2e407a805e8053 0x85400640339d32 0x12041cb80311ee2 0x20946b086c90fa6) (w 0x1ab40198a7b03ca 0x4c0e984370052 0x4a4007871901ee 0x3600f800b1d32)) (q (w 0x120405183971ee1 0x358436487d30efa 0x2c412800d0192 0x1ab40198a7b03ca) (w 0x74c00f84370052 0x3a6400781290026 0x3f84036400d9ac6 0xc600581090d92))) (q (q (w 0x1df408580a31ee1 0x3246be86c90fa6 0x79400588250062 0x358c74c8d69086e) (w 0xa4019800d1762 0x4a400981d30d5a 0x7c21b800f1d32 0x2fc10e400d92d6)) (q (w 0x4a42ed86ad21e6 0x11421b82191d32 0x4c006896b001e 0x19940f78cc8801b) (w 0x43c7b882150362 0x1efc51188c50016 0x232404388bb1bc2 0x40445e85930732)))) (q (q (q (w 0x3a6409481d31082 0x3c009800d12d6 0x6c43328cc8803f 0x63445d4031842a) (w 0x200c0858d691762 0x60c01488cf0062 0x40445e85930016 0x4a40e98841117e)) (q (w 0x209421b896b1d32 0x3c45f8013003e 0x81c879401f801a 0x86474c85db0762) (w 0x3a64006810112d6 0x360078013003e 0x3e016803b033d 0x1cea006c0050019))) (q (q (w 0xb540e681e30caa 0x4e0068e990e4a 0x35200fc4770069 0x1cb429b808d032a) (w 0x62014ce99001a 0xdea00cce9901c6 0x3582009ce990026 0x2c7d6802d8e1e)) (q (w 0x386409540319ad2 0x22d445d8e21118a 0x2c6b48d630062 0x2ddc48640319aee) (w 0x19042948b61101e 0x2ec4fe84e51342 0x254c2c8830d186a 0x35f436487d311ee)))))) (q (q (q (q (q (w 0x19b400586cb0252 0x3a6402c84891ad2 0x2ddc5104033801a 0x2d8440788031082) (w 0x139427c864107ce 0xc3461a80bb13fa 0x1f4c46088b50b22 0xa46b180331afa)) (q (w 0x35a4009800b0d96 0x181422482670d46 0xe441d386df003e 0x4a4392866d0342) (w 0x3a6422980590912 0x238a018c00d0062 0x25aa019ca6f06fa 0x1dc02a40318062))) (q (q (w 0x18ec03080590926 0x4a403486531802 0xd674c8667001a 0x35a2018c1390061) (w 0x2f2016c00b005a 0x26a425c8229101e 0x74402c8dcb00ca 0xb433682db017e)) (q (w 0x3a64094800b08a6 0x394a016c00d0026 0x1446eb803f006a 0x6ac33381f11d1a) (w 0x4c74c8725005a 0x357c0188029001a 0x176c28d8452805b 0x263440182291b96)))) (q (q (q (w 0x124420815f07ce 0x357c01688bd119e 0x3a6400580290026 0x32016c031001a) (w 0x25aa018ce99013e 0xb60028d77005a 0x10dc74c862d0e71 0x5fc25685c6806b)) (q (w 0x2341c2807701fa 0xf4006872d0a6e 0xd421b803f9d32 0x1642648d60806b) (w 0x1a54592845708f6 0x2c09485370d5e 0x94c74c8437007a 0xb474c8035016a))) (q (q (w 0x1fe4017827e806b 0x1d4486402f9d32 0x39407082cd0072 0x104041815b0302) (w 0x35a418680310066 0x3410d800b1d32 0x2ef43bf404180f2 0x2a144da85270386)) (q (w 0x4741c3837f0aba 0x1640d983d50082 0x35844a98851101a 0x1b2432180d70b22) (w 0x1f4c0368d7d10ae 0x1ab418688251ac6 0x2c74c81291ad2 0x1b2c21b802f1abe))))) (q (q (q (q (w 0x732020c02d006a 0x11674c8183009a 0x2d643348fc51ac1 0x14a40af86e11ee2) (w 0x3dc2026c00b10a2 0x264037900916b6 0x3a6400580011ac2 0x5843e98591001a)) (q (w 0xce3c58032809f 0x2d641808f710116 0x13c33481190ebe 0x35f43648ec1009a) (w 0x357c4128d630fa6 0x340948e8d0d5a 0x11474c81830016 0xd401684370082))) (q (q (w 0x266c04a8f388083 0x182430580af048e 0x203405d83e307ca 0xc3446785910c86) (w 0x1b2c74c88c9005e 0x2c45e88c110fe 0x6c13f4045918a 0x3ee4420401b9d32)) (q (w 0x2c71088bb009e 0x984301404d917a 0x15c41f181650c3e 0x151c2a186ff0aea) (w 0x181435c831d05ea 0x1efc3e187f509ee 0x1a0402584570f62 0x28840b4823b002e)))) (q (q (q (w 0x26a440184a10cba 0x19a401b80590232 0x1ab466482c1009a 0x233c2c880311d1a) (w 0x23140c180450036 0x22fc46388bd086e 0x10443f88c1116a 0x4dc094800b006a)) (q (w 0x3a64365802d001a 0x5e002896b1aee 0xba00dce9906dd 0x25ac033801b0b42) (w 0x6e00b802d086e 0x5c0068e990109 0x167c02c80ca8063 0x10dc00b8e99007a))) (q (q (w 0x2614821402d805a 0x12404b88410efe 0x1f4c045830b0066 0xc46af802d1ee2) (w 0x25ac005801b002e 0xba00bc0051aee 0x4c21b80f700c6 0x3a64094800b0e32)) (q (w 0x4442009c96b002e 0x70403585612132 0x36941078e99025a 0x12ba00dc00d036a) (w 0x6d400d866d03ea 0x3a64094820f1b4a 0x1b7a016c017001a 0x18143c38f6d0716)))))))) (q (q (q (q (q (w 0x2c2e78c350f7e 0x358c00680170382 0x340e0800914f6 0xb471d8e99002e) (w 0x266af800b0026 0x35a4009802d1492 0x246948022805b 0x3a6400980170252)) (q (w 0x25ac6b4802d0cda 0x344bd801a8013 0x24010401b802e 0x24009806c8043) (w 0x4e005801b1c76 0x2400980630041 0x4e4004c005002e 0x1f4c0c68d608027))) (q (q (w 0x29ec6b18f71104a 0x3409681c10eae 0x45474c800b0036 0x26c4b580170026) (w 0x260028e990012 0x6bc5088e990785 0x3400b80090426 0x43b410e85da8027)) (q (w 0x2400682131d32 0x374208401b802e 0x92c12680fb01e6 0x2ad40fa8077047a) (w 0x3a6409480130036 0x5c004821302da 0x1d1c0c24009801a 0x4e0048e9900fe)))) (q (q (q (w 0xe142ae812f00ed 0x3a6400685370026 0x2ec4017896a8027 0x21c21b80130252) (w 0x394a009ce99026a 0x2c7ef81b1001e 0x241138e990252 0x9c0ab400f801a)) (q (w 0x3ffc25b4017801a 0x6ec0038333002e 0x2411380030072 0xec6704003801a) (w 0x340ce803e802f 0x2401484370026 0xa474c843703f6 0x6c40c7401b8026))) (q (q (w 0x4a40ce866503de 0x3400482271d32 0x6c400b818e8043 0x89c74c81291fbe) (w 0x6c00bc00d0012 0x1a432b82e08047 0x6fc0898003065a 0x1ffc45880a100f2)) (q (w 0x3c40b98015025e 0x4a404f80010046 0x8400682271d32 0x600480130036) (w 0x1ed433e85cf0281 0x7243a5898514f2 0x181400f8155023a 0x35a436f87fd0236))))) (q (q (w 0x674524800b013e 0x2400683a502a6 0x4453d8d771d32 0x4c004800d033a) (w 0xe0058d5b0036 0x609c800112d6 0x4600d802112d5 0x287c4a088a9123d)) (q (w 0x4c6b48a4f1392 0x356c00088250036 0xc0088a490016 0x3a340c740038022) (w 0x6741d28183034a 0x10dc00d800d0252 0x474c80090006 0xc00512d6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123159128326302),(3,98967590600839),(4,1589440),(5,1589294),(6,1589400),(7,128658095751313),(9,2072770),(10,623997346814016412033836171378),(11,981891381999141009),(12,1080993117883719874),(14,512565512580323145889268949039),(16,1121516167003095185),(18,115462613704839),(21,1171591),(31,623997044066196832387140698268),(33,1085473624411078809),(35,76171477238716123273314418),(59,873796743262683250),(67,1925327),(89,14698111123),(91,7600707155339020124207),(99,8301908637610618855538),(100,10671579275),(104,98968060395688),(108,10537361547),(120,12953559197),(136,932351236409335943),(148,2056306),(177,87971601784979),(181,5903674256201150480438),(184,132504104575136),(203,70729318477786623937232943),(205,75264487577453144441036847),(206,136902150955161),(219,14698537099),(238,1126006021661368474),(239,132507191648370),(242,15167807602),(245,106115020046450),(250,113810192195723),(251,1126006021325824139),(288,124804368777350),(292,873791246241448070),(432,87421443252366),(450,124259512238194),(539,1917155),(667,14698569842),(881,15772278898),(1042,1917034),(1200,106115288629401),(1205,248),(1290,106113543651481),(1341,1135030266030686301),(1360,869298093518168209),(1464,37783212016548400826384464),(1496,16779190479),(1532,1085473625417654417),(1713,1835104),(1716,1966192),(1726,2064508),(1746,87421443252359),(1866,195),(1868,115),(1870,80273610948663),(1976,1179664),(2046,106113543643278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x16c124819b0029 0x4a40058361142a 0x369410881631d32 0x40098009001a) (w 0x32401580b68007 0x340058a151ffa 0xe00180090002 0xc0b8896117f1)) (q (w 0x400680090422 0x77c00380b6800b 0x28547fe87190192 0x10c74c81290016) (w 0x24006821102e2 0x60008003000a 0x340ce800f007d 0x11a001c0130012))) (q (q (w 0x3a6400c8003086e 0xe00081b70026 0x1b8c0004005802e 0x3440ee40079d32) (w 0x4a406c81f703d6 0x72007c0091d32 0x3c00a812f014e 0x2a84003843703ca)) (q (w 0x4a4005800501e2 0x4c004800d1d32 0xe00180210002 0x65c1c280b30481) (w 0x9474c800b00ee 0x3474c85370032 0x3dc2002c001036e 0x1a8c5b88d6309f2)))) (q (q (w 0x1b6c6be86430c0a 0xc0098d690dbe 0x21c412800d074a 0x1453d80090002) (w 0x25aa001c96b0026 0x240068003033a 0x3a6409480011762 0x7d474e816a8007)) (q (w 0xc108811102c6 0x2400680010982 0x411580c68003 0x3a54004800d1d32) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h91 h95 h107 h108 h111 h115 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3900,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z795,Z1541,(R u59 Z2614 59)⟩,⟨⟨(R Z299 u66 66),(R Z3984 u91 91),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z998 82),Z1866,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,Z2041,(R (R Z3201 u61 61) u64 64)⟩,⟨Z657,Z1355,Z2320,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3921,(R u65 Z115 65),(R u65 Z115 65)⟩,Z817,Z1644,Z2710⟩,⟨⟨Z330,Z4014,Z330,Z330⟩,Z1043,Z1905,(R Z2964 u123 123)⟩,⟨⟨Z517,Z4105,Z517,Z517⟩,Z1213,Z2061,Z3320⟩,⟨Z701,Z1437,Z2358,Z3697⟩⟩,⟨⟨⟨Z184,(R Z3944 u91 91),Z184,Z184⟩,(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2753⟩,⟨⟨Z349,(R Z4042 u91 91),Z349,Z349⟩,Z1076,Z1958,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z592,Z4131,Z592,Z592⟩,Z1232,Z2117,Z3452⟩,⟨Z724,Z1479,Z2378,Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3964 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,Z924,(R Z1795 u115 115),Z2802⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,Z1126,(R Z2009 u111 111),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z625,Z4150,Z625,Z625⟩,(R u18 Z1297 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3524⟩,⟨Z779,Z1510,Z2512,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,Z805,Z1548,Z2653⟩,⟨⟨Z307,Z3992,Z307,Z307⟩,(R u82 Z1009 82),Z1881,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1188,Z2045,Z3222⟩,⟨Z663,(R Z1362 u31 31),(R Z2326 u111 111),Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3927,(R u65 Z126 65),(R u65 Z126 65)⟩,Z821,(R (R Z1654 u95 95) u128 128),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,Z1051,(R u34 Z1922 34),Z2994⟩,⟨⟨(R u107 Z542 107),Z4109,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1217,Z2083,Z3328⟩,⟨Z707,(R Z1441 u91 91),Z2363,Z3733⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z901 82),(R u98 Z1735 98),Z2767⟩,⟨⟨Z369,(R Z4046 u91 91),Z369,Z369⟩,(R u18 Z1087 18),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z597,Z4136,Z597,Z597⟩,Z1236,(R u34 Z2137 34),Z3462⟩,⟨(R (R Z749 u31 31) u47 47),Z1493,Z2435,Z3801⟩⟩,⟨⟨⟨Z247,Z3968,Z247,Z247⟩,Z941,(R u34 Z1813 34),(R u127 Z2840 127)⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,(R (R Z1153 u31 31) u55 55),Z2016,(R u127 Z3154 127)⟩,⟨⟨Z634,(R Z4155 u115 115),Z634,Z634⟩,(R u82 Z1316 82),Z2242,Z3542⟩,⟨Z783,Z1519,(R u34 (R u18 Z2557 18) 34),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,Z1552,Z2691⟩,⟨⟨Z314,Z4004,Z314,Z314⟩,Z1021,Z1893,Z2946⟩,⟨⟨Z486,(R Z4092 u115 115),Z486,Z486⟩,Z1196,Z2052,(R Z3226 u128 128)⟩,⟨Z668,Z1404,Z2332,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,Z825,(R u34 (R u1 Z1663 1) 34),Z2738⟩,⟨⟨Z341,Z4033,Z341,Z341⟩,Z1063,(R u98 Z1938 98),Z3003⟩,⟨⟨(R u107 Z551 107),Z4113,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1224,(R u107 Z2094 107),Z3341⟩,⟨Z715,(R Z1445 u91 91),Z2368,Z3741⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3955 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z907 82),(R u98 Z1740 98),Z2782⟩,⟨⟨Z386,Z4050,Z386,Z386⟩,(R u82 Z1108 82),Z1994,(R u59 Z3081 59)⟩,⟨⟨(R Z613 u108 108),Z4140,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1260,(R u98 Z2160 98),Z3488⟩,⟨Z761,(R Z1497 u95 95),(R (R Z2460 u47 47) u64 64),Z3816⟩⟩,⟨⟨⟨Z277,Z3973,Z277,Z277⟩,(R (R Z969 u91 91) u115 115),(R u98 Z1829 98),(R u127 Z2852 127)⟩,⟨⟨(R u1 Z420 1),Z4070,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1159,Z2025,(R u127 Z3164 127)⟩,⟨⟨Z647,Z4159,Z647,Z647⟩,(R u82 Z1328 82),(R (R Z2297 u47 47) u61 61),Z3572⟩,⟨Z787,Z1530,(R u98 (R u82 Z2583 82) 98),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,Z813,(R (R Z1629 u31 31) u64 64),(R Z2697 u115 115)⟩,⟨⟨Z320,Z4008,Z320,Z320⟩,Z1032,Z1900,(R Z2959 u123 123)⟩,⟨⟨(R Z509 u66 66),Z4098,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1202,Z2056,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z692,Z1418,Z2343,Z3682⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1689 65) 98),Z2749⟩,⟨⟨Z345,(R Z4037 u91 91),Z345,Z345⟩,Z1070,(R u98 Z1948 98),Z3015⟩,⟨⟨Z568,(R Z4127 u115 115),Z568,Z568⟩,Z1228,(R u107 Z2103 107),Z3399⟩,⟨Z720,(R (R Z1470 u31 31) u61 61),Z2374,Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3959,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z914 82),(R Z1770 u43 43),Z2793⟩,⟨⟨Z391,Z4056,Z391,Z391⟩,(R u82 Z1115 82),Z2003,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z617 u108 108),Z4144,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1282 u91 91),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3495⟩,⟨(R (R Z775 u95 95) u111 111),Z1503,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3829⟩⟩,⟨⟨⟨Z288,Z3977,Z288,Z288⟩,(R u18 Z981 18),(R Z1850 u108 108),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4074,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1178,Z2031,Z3177⟩,⟨⟨Z652,Z4163,Z652,Z652⟩,Z1337,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z791,Z1536,(R u59 Z2602 59),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3901 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z796,Z1542,(R Z2617 u55 55)⟩,⟨⟨Z300,Z3986,Z300,Z300⟩,(R u82 Z1000 82),Z1867,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1184,Z2042,(R Z3202 u61 61)⟩,⟨Z658,(R u59 Z1356 59),(R Z2323 u111 111),Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3923 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z818,Z1646,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,Z1044,(R u34 Z1906 34),Z2965⟩,⟨⟨Z518,Z4106,Z518,Z518⟩,Z1214,Z2062,Z3321⟩,⟨Z702,Z1438,Z2359,Z3703⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,(R u18 Z891 18),(R u98 Z1730 98),Z2755⟩,⟨⟨Z350,(R Z4043 u91 91),Z350,Z350⟩,(R u18 Z1077 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z593,Z4132,Z593,Z593⟩,Z1233,(R u34 Z2119 34),Z3456⟩,⟨Z735,Z1481,Z2379,Z3792⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3965,(R u65 Z238 65),(R u65 Z238 65)⟩,Z934,(R u34 Z1802 34),Z2804⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,Z1129,(R Z2010 u111 111),(R u127 Z3151 127)⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,(R u18 Z1299 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3536⟩,⟨Z780,Z1513,(R Z2537 u115 115),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3906,(R u65 Z28 65),(R u65 Z28 65)⟩,Z806,Z1549,Z2654⟩,⟨⟨Z308,Z3994,Z308,Z308⟩,(R u82 Z1010 82),Z1882,Z2912⟩,⟨⟨(R u65 Z452 65),Z4086,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1190,Z2046,Z3223⟩,⟨Z664,Z1394,(R Z2328 u111 111),Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z822,(R (R Z1655 u95 95) u128 128),Z2727⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,Z1052,(R u98 Z1932 98),Z2995⟩,⟨⟨Z543,Z4110,Z543,Z543⟩,Z1218,(R Z2088 u43 43),Z3335⟩,⟨Z711,(R Z1442 u91 91),Z2364,Z3735⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,(R u82 Z902 82),(R u98 Z1736 98),Z2768⟩,⟨⟨Z378,(R Z4047 u91 91),Z378,Z378⟩,(R u18 Z1094 18),Z1988,Z3071⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,Z1247,(R u98 Z2148 98),Z3464⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1494 u95 95),(R (R Z2456 u47 47) u64 64),Z3803⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3969,(R Z270 u2 2),(R Z270 u2 2)⟩,Z949,(R u34 Z1814 34),(R u127 Z2841 127)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,(R (R Z1154 u31 31) u55 55),Z2019,(R u127 Z3161 127)⟩,⟨⟨Z639,(R Z4156 u115 115),Z639,Z639⟩,(R u82 Z1319 82),(R Z2247 u43 43),Z3543⟩,⟨Z784,Z1527,(R u34 (R u18 Z2560 18) 34),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3912 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,Z810,Z1606,Z2693⟩,⟨⟨Z315,(R Z4005 u115 115),Z315,Z315⟩,Z1023,Z1894,Z2947⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,Z1197,Z2053,(R Z3227 u128 128)⟩,⟨Z669,Z1406,Z2333,Z3651⟩⟩,⟨⟨⟨Z139,(R Z3934 u115 115),Z139,Z139⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),Z2739⟩,⟨⟨Z342,(R Z4034 u91 91),Z342,Z342⟩,Z1064,(R u98 Z1942 98),Z3004⟩,⟨⟨(R u107 Z556 107),Z4124,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1225,Z2096,Z3380⟩,⟨Z716,Z1447,Z2369,Z3756⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3956,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z909 82),(R u98 Z1742 98),Z2783⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R u82 Z1109 82),Z1996,Z3085⟩,⟨⟨(R Z614 u108 108),(R Z4141 u115 115),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1268,(R u98 Z2161 98),Z3489⟩,⟨(R Z772 u111 111),(R Z1499 u95 95),(R Z2461 u64 64),Z3823⟩⟩,⟨⟨⟨Z281,Z3974,Z281,Z281⟩,Z970,(R u98 Z1837 98),(R Z2855 u115 115)⟩,⟨⟨(R u1 Z421 1),Z4071,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1167,Z2026,(R u127 Z3165 127)⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,(R u82 Z1329 82),(R Z2298 u47 47),Z3582⟩,⟨Z788,Z1533,(R u98 (R u82 Z2586 82) 98),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,(R (R Z1630 u31 31) u64 64),Z2699⟩,⟨⟨Z323,Z4009,Z323,Z323⟩,Z1037,Z1901,(R Z2960 u123 123)⟩,⟨⟨(R Z510 u66 66),Z4100,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1210,Z2057,Z3317⟩,⟨Z694,Z1432,Z2345,Z3684⟩⟩,⟨⟨⟨Z174,Z3939,Z174,Z174⟩,(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1692 65) 98),Z2750⟩,⟨⟨Z346,(R Z4038 u91 91),Z346,Z346⟩,Z1071,(R u98 Z1949 98),Z3016⟩,⟨⟨Z575,Z4128,Z575,Z575⟩,Z1229,(R u107 Z2106 107),Z3424⟩,⟨Z721,(R (R Z1471 u31 31) u61 61),Z2375,Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3960,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R Z916 u66 66) 82),(R u107 Z1777 107),Z2794⟩,⟨⟨Z395,Z4058,Z395,Z395⟩,(R u82 Z1119 82),(R Z2005 u111 111),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,(R Z1285 u91 91),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3496⟩,⟨(R (R Z776 u95 95) u111 111),Z1504,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3830⟩⟩,⟨⟨⟨Z293,Z3979,Z293,Z293⟩,(R u18 Z983 18),Z1852,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1179 u95 95),Z2033,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,(R u59 Z1345 59),Z2307,Z3596⟩,⟨Z792,Z1538,(R u59 Z2603 59),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,Z1546,Z2647⟩,⟨⟨Z302,Z3987,Z302,Z302⟩,(R u82 Z1007 82),Z1872,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4080,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1185,Z2043,Z3209⟩,⟨Z659,(R u59 Z1357 59),(R Z2324 u111 111),Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,Z819,Z1649,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z332,(R Z4017 u91 91),Z332,Z332⟩,Z1046,(R u34 Z1917 34),Z2989⟩,⟨⟨(R Z536 u43 43),Z4107,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1215,Z2063,Z3325⟩,⟨Z703,Z1439,Z2361,Z3706⟩⟩,⟨⟨⟨Z187,Z3946,Z187,Z187⟩,(R u18 Z894 18),(R u98 Z1731 98),Z2761⟩,⟨⟨Z351,(R (R Z4044 u91 91) u115 115),Z351,Z351⟩,(R u18 Z1081 18),(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z594,Z4134,Z594,Z594⟩,Z1234,(R u34 Z2125 34),Z3458⟩,⟨(R (R Z747 u31 31) u47 47),Z1482,Z2380,Z3799⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3966,(R u65 Z239 65),(R u65 Z239 65)⟩,Z935,(R u34 Z1810 34),Z2805⟩,⟨⟨Z403,Z4063,Z403,Z403⟩,Z1132,Z2011,(R u127 Z3152 127)⟩,⟨⟨Z631,(R Z4153 u115 115),Z631,Z631⟩,(R u18 Z1303 18),Z2236,Z3538⟩,⟨Z781,Z1515,(R Z2538 u115 115),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3908,(R u65 Z29 65),(R u65 Z29 65)⟩,Z807,Z1550,Z2671⟩,⟨⟨Z309,Z3998,Z309,Z309⟩,(R u82 Z1011 82),Z1887,Z2922⟩,⟨⟨Z460,Z4090,Z460,Z460⟩,Z1191,Z2047,(R Z3224 u128 128)⟩,⟨Z666,Z1400,Z2329,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,Z823,(R (R Z1656 u95 95) u128 128),Z2733⟩,⟨⟨Z336,(R Z4028 u115 115),Z336,Z336⟩,Z1057,(R u98 Z1936 98),Z2997⟩,⟨⟨(R u107 Z545 107),Z4111,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1222,(R u107 Z2091 107),Z3337⟩,⟨Z713,(R Z1443 u91 91),Z2365,Z3738⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3952,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z903 82),(R u98 Z1737 98),Z2776⟩,⟨⟨Z380,(R Z4048 u91 91),Z380,Z380⟩,(R u82 Z1103 82),Z1990,(R u59 Z3074 59)⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,Z1248,(R u98 Z2151 98),Z3465⟩,⟨Z751,(R Z1495 u95 95),(R (R Z2458 u47 47) u64 64),Z3806⟩⟩,⟨⟨⟨Z275,Z3971,Z275,Z275⟩,(R (R Z965 u91 91) u115 115),(R u98 Z1826 98),(R u127 Z2846 127)⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1155 u31 31) u55 55),Z2020,(R u127 Z3162 127)⟩,⟨⟨Z645,(R Z4157 u115 115),Z645,Z645⟩,(R u82 Z1323 82),Z2276,Z3553⟩,⟨Z785,Z1528,(R u34 (R u18 Z2561 18) 34),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3913,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z811,(R Z1627 u31 31),(R Z2694 u115 115)⟩,⟨⟨Z317,(R Z4006 u115 115),Z317,Z317⟩,Z1025,Z1898,Z2948⟩,⟨⟨Z498,Z4094,Z498,Z498⟩,Z1199,Z2054,(R Z3229 u128 128)⟩,⟨Z670,Z1411,Z2339,Z3661⟩⟩,⟨⟨⟨Z146,Z3935,Z146,Z146⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),Z2747⟩,⟨⟨Z343,(R Z4035 u91 91),Z343,Z343⟩,Z1065,(R u98 Z1943 98),Z3007⟩,⟨⟨(R Z559 u91 91),Z4125,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1226,Z2100,Z3385⟩,⟨Z718,Z1455,Z2370,Z3758⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3957,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z910 82),(R u98 (R Z1745 u66 66) 98),Z2788⟩,⟨⟨Z388,Z4053,Z388,Z388⟩,(R u82 Z1113 82),Z1997,Z3112⟩,⟨⟨(R Z615 u108 108),(R Z4142 u115 115),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1271,(R Z2166 u108 108),Z3491⟩,⟨(R (R Z773 u95 95) u111 111),Z1500,Z2476,Z3826⟩⟩,⟨⟨⟨Z282,(R Z3975 u115 115),Z282,Z282⟩,(R u18 Z972 18),(R u98 Z1838 98),Z2859⟩,⟨⟨(R u1 Z423 1),Z4072,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1176 u95 95),Z2028,(R u127 Z3166 127)⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨Z789,Z1534,(R u98 (R u82 Z2587 82) 98),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,(R (R Z1631 u31 31) u64 64),Z2700⟩,⟨⟨Z328,Z4010,Z328,Z328⟩,Z1038,Z1903,(R Z2961 u123 123)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,Z1211,Z2059,Z3318⟩,⟨Z695,Z1433,Z2356,Z3686⟩⟩,⟨⟨⟨Z175,Z3940,Z175,Z175⟩,(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1694 65) 98),Z2751⟩,⟨⟨Z347,(R Z4040 u91 91),Z347,Z347⟩,Z1072,(R u98 Z1950 98),Z3017⟩,⟨⟨Z588,Z4129,Z588,Z588⟩,Z1230,Z2109,Z3439⟩,⟨Z722,(R (R Z1473 u31 31) u61 61),Z2376,Z3763⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3961,(R u65 Z232 65),(R u65 Z232 65)⟩,Z917,(R u107 Z1781 107),Z2795⟩,⟨⟨Z398,(R Z4059 u115 115),Z398,Z398⟩,(R u82 Z1120 82),(R Z2006 u111 111),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,Z1288,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3498⟩,⟨Z777,Z1507,(R (R Z2487 u108 108) u128 128),Z3831⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3980,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z984 18),Z1854,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1180 u95 95),Z2039,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z654,Z4165,Z654,Z654⟩,(R u59 Z1350 59),Z2309,Z3613⟩,⟨Z793,Z1539,(R u59 Z2608 59),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,Z1547,Z2652⟩,⟨⟨Z305,Z3988,Z305,Z305⟩,(R u82 Z1008 82),Z1874,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,Z2044,Z3221⟩,⟨Z660,(R u59 Z1361 59),(R Z2325 u111 111),Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3925,(R u65 Z125 65),(R u65 Z125 65)⟩,Z820,(R Z1653 u95 95),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z333,Z4019,Z333,Z333⟩,Z1048,(R u34 Z1918 34),Z2992⟩,⟨⟨Z539,(R Z4108 u115 115),Z539,Z539⟩,Z1216,Z2064,Z3327⟩,⟨Z704,Z1440,Z2362,Z3726⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3948,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1732 98),Z2762⟩,⟨⟨Z356,(R Z4045 u91 91),Z356,Z356⟩,(R u18 Z1083 18),(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z596,(R Z4135 u115 115),Z596,Z596⟩,Z1235,(R u34 Z2131 34),Z3460⟩,⟨(R (R Z748 u31 31) u47 47),Z1490,Z2381,Z3800⟩⟩,⟨⟨⟨Z244,Z3967,Z244,Z244⟩,Z936,(R u34 Z1811 34),(R u127 Z2834 127)⟩,⟨⟨Z404,Z4064,Z404,Z404⟩,(R (R Z1151 u31 31) u55 55),Z2013,(R u127 Z3153 127)⟩,⟨⟨Z633,(R Z4154 u115 115),Z633,Z633⟩,(R u18 Z1306 18),Z2241,Z3540⟩,⟨Z782,Z1516,(R u34 (R u18 Z2551 18) 34),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3909,(R u65 Z30 65),(R u65 Z30 65)⟩,Z808,Z1551,Z2690⟩,⟨⟨Z310,Z4000,Z310,Z310⟩,(R u82 Z1012 82),Z1892,Z2944⟩,⟨⟨Z472,(R Z4091 u115 115),Z472,Z472⟩,Z1192,Z2051,(R Z3225 u128 128)⟩,⟨Z667,Z1401,Z2331,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,Z824,(R (R Z1657 u95 95) u128 128),Z2735⟩,⟨⟨Z340,Z4030,Z340,Z340⟩,Z1058,(R u98 Z1937 98),Z2998⟩,⟨⟨(R u107 Z547 107),Z4112,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1223,(R u107 Z2093 107),Z3339⟩,⟨Z714,(R Z1444 u91 91),Z2367,Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3954,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z906 82),(R u98 Z1739 98),Z2781⟩,⟨⟨Z385,(R Z4049 u91 91),Z385,Z385⟩,(R u82 Z1107 82),Z1991,(R u59 Z3075 59)⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,Z1259,(R u98 Z2152 98),Z3467⟩,⟨Z755,(R Z1496 u95 95),(R (R Z2459 u47 47) u64 64),Z3809⟩⟩,⟨⟨⟨Z276,Z3972,Z276,Z276⟩,(R (R Z967 u91 91) u115 115),(R u98 Z1828 98),(R u127 Z2847 127)⟩,⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1158,Z2021,(R u127 Z3163 127)⟩,⟨⟨Z646,Z4158,Z646,Z646⟩,(R u82 Z1325 82),Z2285,Z3560⟩,⟨Z786,Z1529,(R u98 (R u82 Z2577 82) 98),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3914,(R u1 Z90 1),(R u1 Z90 1)⟩,Z812,(R (R Z1628 u31 31) u64 64),(R Z2696 u115 115)⟩,⟨⟨Z318,Z4007,Z318,Z318⟩,Z1027,Z1899,Z2958⟩,⟨⟨(R Z507 u66 66),Z4096,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1200,Z2055,(R u127 Z3254 127)⟩,⟨Z671,Z1413,Z2341,Z3680⟩⟩,⟨⟨⟨Z159,Z3936,Z159,Z159⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),Z2748⟩,⟨⟨Z344,(R Z4036 u91 91),Z344,Z344⟩,Z1069,(R u98 Z1944 98),Z3013⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,Z1227,(R u107 Z2102 107),Z3397⟩,⟨Z719,(R (R Z1469 u31 31) u61 61),Z2371,Z3759⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3958,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z912 82),Z1746,Z2789⟩,⟨⟨Z389,Z4055,Z389,Z389⟩,(R u82 Z1114 82),Z2000,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z616 u108 108),Z4143,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1280,(R u107 Z2211 107),Z3493⟩,⟨(R (R Z774 u95 95) u111 111),Z1501,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3827⟩⟩,⟨⟨⟨Z287,Z3976,Z287,Z287⟩,(R u18 Z974 18),(R u98 Z1841 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4073 u115 115),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1177 u95 95),Z2029,Z3175⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨Z790,Z1535,(R u59 Z2596 59),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,Z816,(R Z1632 u64 64),Z2706⟩,⟨⟨Z329,Z4012,Z329,Z329⟩,Z1039,Z1904,(R Z2962 u123 123)⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,Z1212,Z2060,Z3319⟩,⟨Z700,Z1436,Z2357,Z3696⟩⟩,⟨⟨⟨Z176,Z3942,Z176,Z176⟩,(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1695 65) 98),Z2752⟩,⟨⟨Z348,(R Z4041 u91 91),Z348,Z348⟩,Z1074,Z1955,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z590,Z4130,Z590,Z590⟩,Z1231,Z2115,Z3445⟩,⟨Z723,Z1478,Z2377,Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3962,(R u65 Z233 65),(R u65 Z233 65)⟩,Z922,(R u107 Z1790 107),Z2801⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,(R u82 Z1121 82),(R Z2008 u111 111),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,(R u18 Z1290 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3521⟩,⟨Z778,Z1509,Z2488,Z3832⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3983 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z997 82),Z1860,Z2897⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1181 u95 95),Z2040,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z656,Z4167,Z656,Z656⟩,(R u59 Z1351 59),Z2311,Z3614⟩,⟨Z794,Z1540,(R u59 Z2609 59),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
