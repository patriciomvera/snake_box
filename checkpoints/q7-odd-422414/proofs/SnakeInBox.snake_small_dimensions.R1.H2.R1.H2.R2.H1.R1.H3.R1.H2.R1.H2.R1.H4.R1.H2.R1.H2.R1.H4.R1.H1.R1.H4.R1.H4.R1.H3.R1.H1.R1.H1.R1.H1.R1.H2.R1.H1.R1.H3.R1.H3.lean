import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 576496490592567352) (lf 4722911483303528562744) (lf 9518817198302440800262)) (node (lf 12282159239) (lf 131405666967751) (lf 2056431) (lf 12282159239)) (node (lf 15906218155) (lf 16711885015) (lf 11678277678) (lf 15906218155)) (node (lf 65424633258023) (lf 7449927759) (lf 16241279040) (lf 65424633258023))) (node (node (lf 13355901063) (lf 1876169) (lf 8389615707) (lf 13355901063)) (node (lf 319523) (lf 132505178595533) (lf 11677319184) (lf 319523)) (node (lf 131403519221927) (lf 6376054863) (lf 16912769148) (lf 131403519221927)) (node (lf 66524816023607) (lf 132506789224625) (lf 15369617486) (lf 66524816023607))) (node (node (lf 13691363466) (lf 14564270279) (lf 4722929499900524331068) (lf 13691363466)) (node (lf 1368103) (lf 1089988771796639938) (lf 1335320) (lf 1368103)) (node (lf 35737416572945) (lf 4353927054535982366758) (lf 12214337590) (lf 35737416572945)) (node (lf 103916399648923) (lf 1126034063570518194) (lf 1876058) (lf 103916399648923))) (node (node (lf 10403111059) (lf 113263322349706) (lf 1056891) (lf 10403111059)) (node (lf 12416524425) (lf 4353854988144777674774) (lf 1335324) (lf 12416524425)) (node (lf 133603213631667) (lf 68727060930667) (lf 12482986042) (lf 133603213631667)) (node (lf 35738221977629) (lf 9298276040563618513076) (lf 16107044966) (lf 35738221977629)))) (node (node (node (lf 1597575) (lf 614467) (lf 136905641238745) (lf 1597575)) (node (lf 963870385950048390) (lf 131405532717199) (lf 8658067521) (lf 963870385950048390)) (node (lf 12684992653) (lf 1117012018962530504) (lf 1597603) (lf 12684992653)) (node (lf 4353710854812276670486) (lf 16175194287) (lf 14362001475) (lf 4353710854812276670486))) (node (node (lf 13423149193) (lf 1026937276964864194) (lf 8255332411) (lf 13423149193)) (node (lf 1859747) (lf 16174948557) (lf 1597456) (lf 1859747)) (node (lf 131403384971407) (lf 1777873) (lf 13087653934) (lf 131403384971407)) (node (lf 136901614297257) (lf 1085498367650955440) (lf 133054732320846) (lf 136901614297257))) (node (node (lf 43431850270727) (lf 14027399305) (lf 139105067180253) (lf 43431850270727)) (node (lf 100617059377319) (lf 1744981) (lf 524312) (lf 100617059377319)) (node (lf 97318457409704) (lf 136905372803273) (lf 12214550582) (lf 97318457409704)) (node (lf 138001260109995) (lf 1126033512673722546) (lf 16241279066) (lf 138001260109995))) (node (node (lf 14161240211) (lf 14832771277) (lf 1056831) (lf 14161240211)) (node (lf 58827831894059) (lf 119311441649815) (lf 524316) (lf 58827831894059)) (node (lf 8929043885775664726162) (lf 139104127393965) (lf 131953878499386) (lf 8929043885775664726162)) (node (lf 103916332548268) (lf 8121147507) (lf 16107044970) (lf 103916332548268)))) (node (node (node (lf 1335443) (lf 1728707) (lf 136905574121688) (lf 1335443)) (node (lf 12550627475) (lf 1071971074416656526) (lf 3162371) (lf 12550627475)) (node (lf 1433647) (lf 4501428942383386017818) (lf 1335386) (lf 1433647)) (node (lf 100617327796375) (lf 4722875450107926216784) (lf 1597542) (lf 100617327796375))) (node (node (lf 10403045515) (lf 118211393167559) (lf 16980599027) (lf 10403045515)) (node (lf 1482915) (lf 50033618231379) (lf 1875984) (lf 1482915)) (node (lf 1071953480082866318) (lf 125359560868002) (lf 15369355310) (lf 1071953480082866318)) (node (lf 136351858458792) (lf 4501537042520553046066) (lf 14362124374) (lf 136351858458792))) (node (node (lf 113811198697611) (lf 8560262142083443769480) (lf 139104664527037) (lf 113811198697611)) (node (lf 783718705347707014) (lf 14832836821) (lf 737304) (lf 783718705347707014)) (node (lf 1466419) (lf 1117020815994978472) (lf 131953610063926) (lf 1466419)) (node (lf 1126003273486450858) (lf 139104933028083) (lf 868453) (lf 1126003273486450858))) (node (node (lf 14228299922) (lf 1695823) (lf 1007679) (lf 14228299922)) (node (lf 102815948431499) (lf 118761685926038) (lf 737308) (lf 102815948431499)) (node (lf 16443154611) (lf 1957999) (lf 1597504) (lf 16443154611)) (node (lf 4362592315) (lf 7986896999) (lf 133057014022256) (lf 4362592315)))) (node (node (node (lf 10134610055) (lf 1679555) (lf 1121530463204868280) (lf 10134610055)) (node (lf 1269903) (lf 44535523155985) (lf 3187075) (lf 1269903)) (node (lf 4058562945234340462606) (lf 16980353229) (lf 16107462768) (lf 4058562945234340462606)) (node (lf 101167352037526) (lf 132507192107217) (lf 16644595832) (lf 101167352037526))) (node (node (lf 13624369291) (lf 927851487757353094) (lf 2072701) (lf 13624369291)) (node (lf 1482925) (lf 133605092925651) (lf 16241278992) (lf 1482925)) (node (lf 35737416622097) (lf 2007269) (lf 133052584837166) (lf 35737416622097)) (node (lf 4501284810151336165402) (lf 138005152948403) (lf 131955757547606) (lf 4501284810151336165402))) (node (node (lf 13892968591) (lf 50033081278475) (lf 1139548161054703804) (lf 13892968591)) (node (lf 12416524455) (lf 9003002018649834406036) (lf 16107044888) (lf 12416524455)) (node (lf 133602945179827) (lf 4501501009324950700074) (lf 12482773050) (lf 133602945179827)) (node (lf 1548349) (lf 139104664576181) (lf 16242221170) (lf 1548349))) (node (node (lf 47832447000599) (lf 4058707078016750108686) (lf 909407) (lf 47832447000599)) (node (lf 837764100167843978) (lf 66526426882073) (lf 16107044892) (lf 837764100167843978)) (node (lf 12685058197) (lf 7584210991) (lf 1876032) (lf 12685058197)) (node (lf 4228341807) (lf 7986798647) (lf 138554706460786) (lf 4228341807))))) (node (node (node (node (lf 1138823) (lf 576496490592567344) (lf 4722911483303528431672) (lf 1138823)) (node (lf 14429642887) (lf 114912858267791) (lf 2048238) (lf 14429642887)) (node (lf 12685025453) (lf 136903762043081) (lf 12215148598) (lf 12685025453)) (node (lf 4353710855362368127014) (lf 7449927727) (lf 16643981376) (lf 4353710855362368127014))) (node (node (lf 13356032135) (lf 1745101) (lf 8389615675) (lf 13356032135)) (node (lf 1368227) (lf 14027448521) (lf 12214255632) (lf 1368227)) (node (lf 131403519221903) (lf 14832836817) (lf 100067235512366) (lf 131403519221903)) (node (lf 66524279136281) (lf 1085498367919587536) (lf 13825261646) (lf 66524279136281))) (node (node (lf 13691617421) (lf 15638012103) (lf 139105067245805) (lf 13691617421)) (node (lf 56628003282983) (lf 963886882651390098) (lf 11677319192) (lf 56628003282983)) (node (lf 62126769446929) (lf 4353927053985891008550) (lf 13087719478) (lf 62126769446929)) (node (lf 103916399583387) (lf 1126034063570387122) (lf 835674) (lf 103916399583387))) (node (node (lf 12013723795) (lf 14027432139) (lf 1056887) (lf 12013723795)) (node (lf 15637881001) (lf 4353854987594686316566) (lf 11677319196) (lf 15637881001)) (node (lf 133602945163411) (lf 139104396091597) (lf 15369453626) (lf 133602945163411)) (node (lf 68723839311901) (lf 9150688575524852891828) (lf 16241279078) (lf 68723839311901)))) (node (node (node (lf 1204363) (lf 680003) (lf 136905641238713) (lf 1204363)) (node (lf 1269787) (lf 131405532684431) (lf 8658034801) (lf 1269787)) (node (lf 15906349229) (lf 4501428942933745877066) (lf 13825761358) (lf 15906349229)) (node (lf 101717107957927) (lf 16040714415) (lf 14362894422) (lf 101717107957927))) (node (node (lf 9597722763) (lf 1630279) (lf 8255266907) (lf 9597722763)) (node (lf 10773348927599370633250) (lf 16174948553) (lf 13825064976) (lf 10773348927599370633250)) (node (lf 131403384938639) (lf 14765719760) (lf 113261375242286) (lf 131403384938639)) (node (lf 101717040857256) (lf 1085497268139327664) (lf 136353267253326) (lf 101717040857256))) (node (node (lf 43433863553039) (lf 15638143177) (lf 139105067180221) (lf 43433863553039)) (node (lf 96218610196615) (lf 14564368595) (lf 1597464) (lf 96218610196615)) (node (lf 131953275027628) (lf 136905372803241) (lf 15369420854) (lf 131953275027628)) (node (lf 138001260109979) (lf 2007157) (lf 16643981402) (lf 138001260109979))) (node (node (lf 14161436819) (lf 15906513101) (lf 1007735) (lf 14161436819)) (node (lf 58827026554891) (lf 118211661586583) (lf 1597468) (lf 58827026554891)) (node (lf 8929061900174174208146) (lf 1135039063399366828) (lf 133053390143546) (lf 8929061900174174208146)) (node (lf 138551150198964) (lf 8121147495) (lf 16241279082) (lf 138551150198964)))) (node (node (node (lf 1597587) (lf 1859779) (lf 136905574121656) (lf 1597587)) (node (lf 12550627467) (lf 1071971074416623758) (lf 3187075) (lf 12550627467)) (node (lf 4058562945784431853606) (lf 1810525) (lf 1335398) (lf 4058562945784431853606)) (node (lf 828762948696850582) (lf 4722875450107926216752) (lf 1597546) (lf 828762948696850582))) (node (node (lf 11476787339) (lf 113812943986823) (lf 16980598971) (lf 11476787339)) (node (lf 1417385) (lf 63228026216531) (lf 835600) (lf 1417385)) (node (lf 1071953480082833550) (lf 1876195) (lf 11677777966) (lf 1071953480082833550)) (node (lf 1531963) (lf 4501537042520552914994) (lf 15369683030) (lf 1531963))) (node (node (lf 11745222791) (lf 1663051) (lf 139104664395965) (lf 11745222791)) (node (lf 819747502366670982) (lf 16443449557) (lf 1875992) (lf 819747502366670982)) (node (lf 63225878470707) (lf 9150666052578913616040) (lf 133053121708086) (lf 63225878470707)) (node (lf 1126003273486450842) (lf 136905641320661) (lf 1876074) (lf 1126003273486450842))) (node (node (lf 14228553877) (lf 4058707078566841499718) (lf 974959) (lf 14228553877)) (node (lf 102816082649227) (lf 118761685827734) (lf 1875996) (lf 102816082649227)) (node (lf 12685090997) (lf 7584211051) (lf 13825065024) (lf 12685090997)) (node (lf 4362592311) (lf 7986896983) (lf 136355548954736) (lf 4362592311)))) (node (node (node (lf 11208351879) (lf 1745091) (lf 2056315) (lf 11208351879)) (node (lf 1237135) (lf 44535523123217) (lf 196624) (lf 1237135)) (node (lf 97318524510375) (lf 138553297895628) (lf 16241279011) (lf 97318524510375)) (node (lf 100617260679318) (lf 132507192074449) (lf 16913031292) (lf 100617260679318))) (node (node (lf 13624500363) (lf 963880284776317062) (lf 4722929499901061333084) (lf 13624500363)) (node (lf 1876141) (lf 118211795902611) (lf 16643981328) (lf 1876141)) (node (lf 62126769446959) (lf 65427989127207) (lf 136351119769646) (lf 62126769446959)) (node (lf 4501275802401721630746) (lf 134706483585203) (lf 133055269191766) (lf 4501275802401721630746))) (node (node (lf 927837190347636870) (lf 113813212455051) (lf 1139548161054572732) (lf 927837190347636870)) (node (lf 15637749927) (lf 1761367) (lf 16241279000) (lf 15637749927)) (node (lf 133603213615283) (lf 4501501009324950503466) (lf 13087752250) (lf 133603213615283)) (node (lf 35738222026781) (lf 139104933028053) (lf 16644874360) (lf 35738222026781))) (node (node (lf 12282159251) (lf 114912858300615) (lf 909375) (lf 12282159251)) (node (lf 837765199679471754) (lf 14564384981) (lf 16241279004) (lf 837765199679471754)) (node (lf 16443220149) (lf 7449960551) (lf 835648) (lf 16443220149)) (node (lf 4228309039) (lf 7986667575) (lf 138555109113976) (lf 4228309039))))) (node (node (node (node (lf 1204359) (lf 576496490592534576) (lf 4464643554372395663416) (lf 1204359)) (node (lf 14429905047) (lf 131405532717255) (lf 8658067577) (lf 14429905047)) (node (lf 11879686285) (lf 16711885013) (lf 12483584058) (lf 11879686285)) (node (lf 4353710855362368126998) (lf 7449731119) (lf 16912449600) (lf 4353710855362368126998))) (node (node (lf 7305658333200028598407) (lf 1876173) (lf 8255332459) (lf 7305658333200028598407)) (node (lf 1400995) (lf 132505178595529) (lf 12482723856) (lf 1400995)) (node (lf 96218744414351) (lf 1810649) (lf 102266258800686) (lf 96218744414351)) (node (lf 66524816023577) (lf 1085498367919587504) (lf 13825294414) (lf 66524816023577))) (node (node (lf 1171471) (lf 14564335817) (lf 139105067245789) (lf 1171471)) (node (lf 56628540203047) (lf 1089987672217763986) (lf 12214255640) (lf 56628540203047)) (node (lf 132503030849709) (lf 1908841) (lf 113261912113206) (lf 132503030849709)) (node (lf 138001394393243) (lf 1099011914909499570) (lf 868442) (lf 138001394393243))) (node (node (lf 14161207443) (lf 14832738507) (lf 1056879) (lf 14161207443)) (node (lf 1400875) (lf 119311441748167) (lf 12214255644) (lf 1400875)) (node (lf 133603213598867) (lf 139104396091565) (lf 12483084346) (lf 133603213598867)) (node (lf 139100906021045) (lf 9298262528114529304756) (lf 16643981414) (lf 139100906021045)))) (node (node (node (lf 1335435) (lf 1630403) (lf 136905641107641) (lf 1335435)) (node (lf 50029725442059) (lf 1071971074416656582) (lf 8658034753) (lf 50029725442059)) (node (lf 15906218125) (lf 4501428942933745877018) (lf 14362001443) (lf 15906218125)) (node (lf 101717107957911) (lf 131957436039342) (lf 1597530) (lf 101717107957911))) (node (node (lf 10403029131) (lf 56630687948871) (lf 8255266875) (lf 10403029131)) (node (lf 1384611) (lf 1080978823360118984) (lf 14362001424) (lf 1384611)) (node (lf 792729753094504590) (lf 1859683) (lf 117659421818926) (lf 792729753094504590)) (node (lf 136351858475188) (lf 1990771) (lf 138552290541646) (lf 136351858475188))) (node (node (lf 11745222795) (lf 14564270217) (lf 139105067049149) (lf 11745222795)) (node (lf 100616656707719) (lf 14832804051) (lf 13825064984) (lf 100616656707719)) (node (lf 131953275027624) (lf 136904835670185) (lf 12214648886) (lf 131953275027624)) (node (lf 138001260044443) (lf 68727597867123) (lf 16912449626) (lf 138001260044443))) (node (node (lf 7748434236364146507923) (lf 15906611405) (lf 1007727) (lf 7748434236364146507923)) (node (lf 102816082665643) (lf 118761685926086) (lf 13825064988) (lf 102816082665643)) (node (lf 12416622771) (lf 1080994217999302828) (lf 136351925076026) (lf 12416622771)) (node (lf 138551150198956) (lf 8121147479) (lf 16643981418) (lf 138551150198956)))) (node (node (node (lf 873787397950750854) (lf 11953940565911115726914) (lf 136905573990584) (lf 873787397950750854)) (node (lf 102264984453258) (lf 1071970524325265550) (lf 3178789) (lf 102264984453258)) (node (lf 4058562945784431853582) (lf 68725718605853) (lf 868387) (lf 4058562945784431853582)) (node (lf 101167352135846) (lf 4722875450107926020144) (lf 16107724912) (lf 101167352135846))) (node (node (lf 13624270987) (lf 118210990497927) (lf 16846315707) (lf 13624270987)) (node (lf 1482921) (lf 50033618214931) (lf 868368) (lf 1482921)) (node (lf 1071952929991475342) (lf 1908965) (lf 11677810734) (lf 1071952929991475342)) (node (lf 4501284810151336230954) (lf 4501537041969656250418) (lf 14362132566) (lf 4501284810151336230954))) (node (node (lf 13892706439) (lf 50033081294923) (lf 139104127525053) (lf 13892706439)) (node (lf 819750800901554310) (lf 14564368533) (lf 835608) (lf 819750800901554310)) (node (lf 102816619602099) (lf 59930565173323) (lf 136351656640566) (lf 102816619602099)) (node (lf 1126003273486385306) (lf 136905641320629) (lf 16108003440) (lf 1126003273486385306))) (node (node (lf 1237015) (lf 4058707078566841499662) (lf 974943) (lf 1237015)) (node (lf 837765199746654370) (lf 118211594469526) (lf 835612) (lf 837765199746654370)) (node (lf 12416622741) (lf 7584211047) (lf 14362001472) (lf 12416622741)) (node (lf 4362592303) (lf 7986896951) (lf 138554572243056) (lf 4362592303)))) (node (node (node (lf 13355835527) (lf 1679561) (lf 8389615731) (lf 13355835527)) (node (lf 10403111055) (lf 62127843434513) (lf 229392) (lf 10403111055)) (node (lf 97318524510351) (lf 6376087639) (lf 16241680498) (lf 97318524510351)) (node (lf 1515577) (lf 132507191877809) (lf 117661569302606) (lf 1515577))) (node (node (lf 7453250302387237781643) (lf 963883583311200390) (lf 4722929499901061333052) (lf 7453250302387237781643)) (node (lf 1876149) (lf 133604958691475) (lf 16912449552) (lf 1876149)) (node (lf 62125695688721) (lf 4353927054535982596166) (lf 138550143057966) (lf 62125695688721)) (node (lf 4501284809600976371738) (lf 138005018468531) (lf 136353804124246) (lf 4501284809600976371738))) (node (node (lf 1204243) (lf 113263389532354) (lf 1139548160517701820) (lf 1204243)) (node (lf 12416589993) (lf 4353854988144777773126) (lf 16643981336) (lf 12416589993)) (node (lf 133602810945683) (lf 4501501008774590709802) (lf 113262180548666) (lf 133602810945683)) (node (lf 68723839311931) (lf 139104933028021) (lf 16913309820) (lf 68723839311931))) (node (node (lf 14429642899) (lf 131405666967755) (lf 778303) (lf 14429642899)) (node (lf 11879686315) (lf 136903762043093) (lf 16643981340) (lf 11879686315)) (node (lf 9002857885867424759956) (lf 7449960527) (lf 868416) (lf 9002857885867424759956)) (node (lf 292768064666533936) (lf 2039929) (lf 292768064666533936) (lf 292768064666533936))))) (node (node (node (node (lf 1335431) (lf 576496490458316848) (lf 4722911483302723125304) (lf 1335431)) (node (lf 118209782145159) (lf 113813078204559) (lf 8658067569) (lf 118209782145159)) (node (lf 15906250925) (lf 16711885001) (lf 1335360) (lf 15906250925)) (node (lf 4353710855362368028694) (lf 16175194319) (lf 13826023502) (lf 4353710855362368028694))) (node (node (lf 11275411590) (lf 1876181) (lf 8255332443) (lf 11275411590)) (node (lf 1466531) (lf 16174948559) (lf 524304) (lf 1466531)) (node (lf 131403384971431) (lf 1810641) (lf 11677466670) (lf 131403384971431)) (node (lf 136901614297269) (lf 1085498367919390896) (lf 131955220676686) (lf 136901614297269))) (node (node (lf 43431850270731) (lf 15638077641) (lf 139105067245757) (lf 43431850270731)) (node (lf 56628003266567) (lf 1089988771729391762) (lf 12482723864) (lf 56628003266567)) (node (lf 132503030849705) (lf 66528037642343) (lf 117659958689846) (lf 132503030849705)) (node (lf 102816351084699) (lf 9224471048769685307570) (lf 16107044954) (lf 102816351084699))) (node (node (lf 12013756563) (lf 15906480331) (lf 1056863) (lf 12013756563)) (node (lf 58827026571307) (lf 119311441748119) (lf 12482723868) (lf 58827026571307)) (node (lf 6863008549520194945170) (lf 132507057627309) (lf 12483117114) (lf 6863008549520194945170)) (node (lf 139100906021037) (lf 9298276040562678857908) (lf 16912449638) (lf 139100906021037)))) (node (node (node (lf 1597579) (lf 1663171) (lf 136904835801273) (lf 1597579)) (node (lf 50031738724379) (lf 936862535504150670) (lf 8657969217) (lf 50031738724379)) (node (lf 8707709976289488486540) (lf 4501428942933745811482) (lf 14362632278) (lf 8707709976289488486540)) (node (lf 101717107859607) (lf 1974385) (lf 1876163) (lf 101717107859607))) (node (node (lf 13624254603) (lf 56630151012359) (lf 8255135803) (lf 13624254603)) (node (lf 1417379) (lf 1728595) (lf 737296) (lf 1417379)) (node (lf 1071953480082866342) (lf 63229100089443) (lf 11677679662) (lf 1071953480082866342)) (node (lf 136351858475176) (lf 4501537042520553046098) (lf 14362034262) (lf 136351858475176))) (node (node (lf 13892706443) (lf 15638012041) (lf 139104664527069) (lf 13892706443)) (node (lf 100617059360903) (lf 16443416787) (lf 14362001432) (lf 100617059360903)) (node (lf 131953275011240) (lf 1080992018976014504) (lf 12214681654) (lf 131953275011240)) (node (lf 846779546229620890) (lf 68727329415221) (lf 1876070) (lf 846779546229620890))) (node (node (lf 12080816274) (lf 8707854109071898132620) (lf 1007711) (lf 12080816274)) (node (lf 96218878664843) (lf 972895731106496662) (lf 14362001436) (lf 96218878664843)) (node (lf 12685058227) (lf 1135037413527748780) (lf 138550948364346) (lf 12685058227)) (node (lf 138551150149804) (lf 8121147447) (lf 16912449642) (lf 138551150149804)))) (node (node (node (lf 9597689991) (lf 1646787) (lf 136904768684216) (lf 9597689991)) (node (lf 1269911) (lf 1712209) (lf 3178821) (lf 1269911)) (node (lf 4058562945784431820814) (lf 16980353237) (lf 1335402) (lf 4058562945784431820814)) (node (lf 101167352135830) (lf 4722875450107657584688) (lf 16241942642) (lf 101167352135830))) (node (node (lf 11476885643) (lf 118211393151111) (lf 138555311407290) (lf 11476885643)) (node (lf 1876137) (lf 63228026183699) (lf 16107044880) (lf 1876137)) (node (lf 1450033) (lf 1941733) (lf 131953073193006) (lf 1450033)) (node (lf 4501284810151336230938) (lf 138005152948435) (lf 14362165334) (lf 4501284810151336230938))) (node (node (lf 113811198697607) (lf 58829979639883) (lf 1139548161054703836) (lf 113811198697607)) (node (lf 11879653543) (lf 16443482325) (lf 868376) (lf 11879653543)) (node (lf 100617462112403) (lf 4501501009324950700106) (lf 138550679928886) (lf 100617462112403)) (node (lf 1126002723126591642) (lf 139104664576213) (lf 16241279077) (lf 1126002723126591642))) (node (node (lf 47830433718279) (lf 4058707078566841466894) (lf 974911) (lf 47830433718279)) (node (lf 783720904639398026) (lf 1777753) (lf 868380) (lf 783720904639398026)) (node (lf 16443187381) (lf 7584211023) (lf 737344) (lf 16443187381)) (node (lf 4228341815) (lf 7986798679) (lf 136355683172466) (lf 4228341815)))) (node (node (node (lf 11208417415) (lf 1745097) (lf 8389615723) (lf 11208417415)) (node (lf 10335993998) (lf 14027448525) (lf 1335312) (lf 10335993998)) (node (lf 97318524477583) (lf 6376087631) (lf 16644333688) (lf 97318524477583)) (node (lf 35737953558553) (lf 132507057856721) (lf 13825163342) (lf 35737953558553))) (node (node (lf 11543879818) (lf 14027399367) (lf 4722929499901061201980) (lf 11543879818)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 229400) (lf 1026919682631073954)) (node (lf 35737416605713) (lf 4353927054535982596134) (lf 102266795671606) (lf 35737416605713)) (node (lf 103916399648939) (lf 1126034063570518226) (lf 138552827412566) (lf 103916399648939))) (node (node (lf 12013707411) (lf 112163810721930) (lf 1139544861982818492) (lf 12013707411)) (node (lf 15637815465) (lf 4353854988144777773078) (lf 16912449560) (lf 15637815465)) (node (lf 102816619585683) (lf 1941613) (lf 117660227125306) (lf 102816619585683)) (node (lf 68723570860061) (lf 136905641074869) (lf 868454) (lf 68723570860061))) (node (node (lf 118209782145171) (lf 114912858300559) (lf 4722915986902753198142) (lf 118209782145171)) (node (lf 12684992683) (lf 14564384969) (lf 16912449564) (lf 12684992683)) (node (lf 1499191) (lf 7449960495) (lf 16107044928) (lf 1499191)) (node (lf 4722659250934311747632) (lf 4722911483303528562776) (lf 4722659250934311747632) (lf 4722659250934311747632))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f609e81430a4d 0x17f4250813b094d 0xdd41bb85a28943 0x17fe12282288bfb) (w 0x180614a823f0521 0xe5a301c3eb0679 0xde429946058942 0xe0c29b46078bc2)) (q (w 0x812303c60706ea 0x3141a146098272 0x18360a182048c17 0x183e1a383eb07fd) (w 0x18460fa81f30a45 0xe5a309c1a50409 0x3640cb46158286 0x7cc0d081828c2f))) (q (q (w 0x186e060833e8c33 0xa4a30ec19d032d 0x98c2ff461f8032 0x52311c2930c43) (w 0x8c411b822904b6 0x189e14b83968c4b 0x149a314c13b0409 0x10b42b0462b83f2)) (q (w 0x7cc29f462d8856 0xfb42da462f83e2 0xdec2f0463187d6 0xfdc2de463386e6) (w 0xa52318c6310bca 0xfbc2a646238c46 0xfe42f2463587d6 0x18d631a86378aaa)))) (q (q (q (w 0x452302c3470c09 0x7c4292463981d2 0x59400a463b83ea 0x21404f463d814e) (w 0x190612183508c7f 0xf9a321c1dd03fd 0x9ac1d2464582ee 0xbca323c4810752)) (q (w 0xd02324c23f048a 0x192e1f5837b068e 0x1214326c347080d 0xa84114464f87d6) (w 0x59a328c23f0472 0x40422c465382da 0xa9c1d1465581fe 0x196616586208caf))) (q (q (w 0x196e2c5850f0029 0x197629180590a89 0x140c32fc04d0029 0x14f2330c5230a86) (w 0x197e290859b0cbe 0x15ba331c1f10405 0x52332c5610842 0x16fa288c58d0a22)) (q (w 0x52333c5cd063a 0x52334c5210b36 0x52335c5710a0e 0x8a2282c55b0a0a) (w 0x167a336c319062e 0x16ba337c52f00b2 0x1162338c31f0642 0x2f419b833903d2))))) (q (q (q (q (w 0xe2c24146738176 0x15cc1c585268ceb 0x19e614f82288cef 0x152233dc5790ae6) (w 0x170233ec547063a 0x115a33fc5b3063a 0x1512340c3370672 0x52341c5ab07de)) (q (w 0x16f2281c5430a06 0x1a162ba85470342 0x10fa343c0db017d 0x143c05f4689883a) (w 0xce422c450f8b66 0x148405f468b866e 0xf4420a45218bba 0x1a3e21984828d1b))) (q (q (w 0x105c19c83d50d0d 0xf02343c0a3082a 0x1a4e19986918672 0x19aa34ac03303ad) (w 0x1342954697809e 0x29c0cd4699809e 0x244288469b8146 0x13404f469d8126)) (q (w 0x15ca350c0930d3f 0x84417a46978d2e 0x7ec29346a3841a 0x15cc2a080590d4b) (w 0x7d40f9865c8d4f 0x24400a46a78d4e 0x16404f46a98126 0x15041f785828d57)))) (q (q (q (w 0x1abe1e883c08d5b 0x1ac624484850b05 0x19b411482a90655 0x105420b83db0692) (w 0x1ad624685bc8d67 0x1ade2d682a70be9 0x160a35cc3d10821 0x8ea35dc48b091e)) (q (w 0x10bc2e246bd841a 0x1652316c62d0ace 0xa4235fc59106ea 0x8a4028825b053e) (w 0xa4a360c38b002a 0x1b0e028838b0476 0x1b162f182b30b85 0x1b1e0ee81db09fd))) (q (q (w 0x13d2364c41d08fd 0x4d2365c56503b6 0xacc2c046cd81e6 0x14f2367c4350aee) (w 0x52368c4e303c6 0x15da369c5010a52 0x5236ac575063a 0x5234dc6a30d36)) (q (w 0xefa285c5870a16 0x4c236bc3330672 0x1b6e02886d981e6 0xbc236ec3670745) (w 0x28c06846df8576 0xe9412383508dc3 0xdd42f446e3874e 0xfc42dd46e586f6)))))) (q (q (q (q (q (w 0xce420946e787ee 0x57c0cb46e9866a 0x91412583a88dd7 0x1bbe03c81868ddb) (w 0x802378c3cd0805 0x3a40dc46f383c6 0x2d40d646f583be 0x119c30441ad835e)) (q (w 0xbe420141af88fa 0xd841a383908def 0x1bee00280948df3 0x12ba37ec0dd0291) (w 0xd8421d46ff835e 0x1c0e0a883b08e03 0x1c16041807d0029 0x1be2383c33706dd))) (q (q (w 0x6e2384c47908ce 0x5cc0e9470b83be 0x3a408c470d82da 0x124208cc47d08f2) (w 0x424a84998932 0x3041a1470f8156 0x1c4e09c81168e23 0x11f423c81390229)) (q (w 0x124c24880008e2b 0x124e11f86bc8923 0xa4a38bc3610881 0x68c0c347198042) (w 0x1c760cf81868e37 0x124e14a84930521 0x3e2377c19f0ddd 0x4dc101471f81fa)))) (q (q (q (w 0x1c8e0ec82008e43 0x4cc392c1370409 0x67c0d084dc8e4f 0x1cae197835c8e53) (w 0x1cb62b680e90a75 0x100a397c0c5030d 0xa9411447318346 0x11bc0a981bc8e67)) (q (w 0x77c21f473588fa 0x1ce60d082048e6f 0x119c39dc1db0401 0x54c0c1473d88fa) (w 0x1cfe16983e28307 0x4623a0c0c5022d 0x1d40c34119818a 0x11740bd84568e87))) (q (q (w 0x3fc08181308e8b 0x1d2606b81308e8f 0xdc09a474b81a6 0x115c0bd83e28e9b) (w 0xcbc305474f88ba 0x1d460bf86848c17 0x6ba3a9c2a50525 0xb5c22e47558342)) (q (w 0x1d661e685ac8eaf 0x1b4a3adc2a70655 0x74a3aec05500b2 0x119c306475f8e46) (w 0x4e425b476188fa 0x44409d84b78a6e 0x12de25084b68ec7 0x1d9623a84670c99))))) (q (q (q (q (w 0xe5c2c183450821 0x3a408947678c0a 0x1dae25083948ed3 0x16123b6c4a1022d) (w 0x12843b4476f86c2 0x1dc60d185828ed3 0x15fa3b9c38b01a9 0x7c04f476d8eda)) (q (w 0xb54039477580aa 0x3da3bbc06d02ea 0x5cc21b81cf024a 0x6c403482bf0172) (w 0x1fc0cb82f501b2 0xcac24180150602 0x9fc1438289006a 0x8c417d82288ef3))) (q (q (w 0x10da3bdc2f505e2 0x191419883c50d52 0xa1418082fb0906 0x5403482f505e2) (w 0x1de40cb809f0072 0x21428385790ae2 0xc7c2bb47798daa 0xbd23bfc5730efb)) (q (w 0x19c035809f050e 0x1a5c01c809e8f03 0x2143bc87810cd6 0x1de636a877f04e2) (w 0x1e0e17f823105e5 0xb34195827b05e5 0x1e0c3bd82290596 0x5cc0bb845e84f7)))) (q (q (q (w 0x1e040cb80d90362 0xcac3bc80150602 0xa7c132826704b6 0x141c2bc857104f6) (w 0x1de636a877f010a 0x65c1e081770361 0xcc43ba809502c2 0x141c1498481058a)) (q (w 0x33400d80050006 0xbd416583010c42 0x7c36a802305e6 0x15cc2bc85710ef2) (w 0x192433d47798efa 0x1de42b88271051e 0xbcc17a82cb0036 0x1dfc00f86d50046))) (q (q (w 0x1e1e1b083948f0b 0x1db23c4c32505e1 0x120c06b80db0c8e 0x16414585270dc2) (w 0x11f423c809f008a 0x15e43bd87850182 0x1df42b982f50ae2 0x1b823b6c6d5010a)) (q (w 0x16403386178c2e 0x1e2e04285730d2e 0x1da62bf87690af9 0xa441c3838b0cee) (w 0x1db435485590f16 0x11f423c877b053e 0x30428385790ae2 0x1df42b987850ef2))))))) (q (q (q (q (q (q (w 0x1da23b6c6d5010a 0xae433d8291070e 0x2d406c819702d6 0x11f423c85270dc2) (w 0x15cc3c187790182 0x15c428386a90ab2 0x1e143b680690d2e 0x1da636a80850efa)) (q (w 0x2e40d8816b032d 0xa9c1a7814f0822 0xa4417d82b9059e 0x3241c586c10262) (w 0x1e0c3bc85790ed2 0x15c428386a90ae6 0x1a434b866b006e 0x2143be87850eda))) (q (q (w 0x36406846c18daa 0x1a5c02c806b032e 0x2143b686c1013e 0x15cc3c286d50a0e) (w 0xa8c33d40d18efa 0x13a233dc5730ae2 0xd1c20046c183be 0x160c1e581a30ed3)) (q (w 0x36c037841705b2 0x15ec06980b501b2 0x119c3bd807d0992 0x141c2bc857108ea) (w 0x1b5417d80d10a82 0x1de601b87488edb 0xa9c2bf83270ed9 0x1db614f82710cf6)))) (q (q (q (w 0x1db400f802305dd 0x9c436a867b05f6 0x7c01182f48edb 0x1e2e16882288f0b) (w 0x1e36134864905e2 0x1e3e02c838b0521 0x344283879181aa 0x8c14747938eda)) (q (w 0x1db43c987958036 0x8c4146476d8efe 0x1e3c02a80d48f27 0xc7c2b9867b0522) (w 0x120406885070aee 0x15cc02a86968f2f 0x34c3bc809e8d2f 0x8c175866b01aa))) (q (q (w 0xc7c2b98697052a 0x12043cb82bb0aee 0x1db406886d50a0e 0x1de63b984828edb) (w 0x7c3cbc02305e5 0xc7c2b987790f33 0x1b5428382fb0aee 0x1e423b6c76d01a2)) (q (w 0x141c2b9867b0f2a 0x1db63be876d01a2 0x3e239ac7350b01 0xec382809f0d52) (w 0x1b5428385710262 0x34c05980d70eda 0x8c068850701aa 0x1d2e3a580d48ef3))))) (q (q (q (q (w 0xf2c1e684110b05 0x105c32585828f23 0xe2406c857d0afe 0x35406982410486) (w 0x1de4142857b0472 0x34406085070ae2 0x192e011822b0eda 0x1db432582870efd)) (q (w 0x35402c877e8c97 0xbba06ac0d10a0e 0xa4c33d82bb05f6 0x15dc18f85730ee6) (w 0x192c06886d50e0a 0x15c4283801501aa 0x1de605c814e85df 0x35406885070e95))) (q (q (w 0x1dcc3b682ef0076 0x344283877d0ae6 0x1e1432c82f281ab 0x1db436a85790ae2) (w 0xbbe06a801f0c96 0x13242c181a30ec9 0x15fc17b83010cb3 0xa4c1c382f30af6)) (q (w 0x3442a086d505de 0x35400f801b0c96 0x4d429340d18efe 0xe9c06f835081ab) (w 0x11bc38542ef8746 0xd7c1ad464b88fa 0x1a417a85748e17 0x1d2e2bb8095063a)))) (q (q (q (w 0x1cd42a0476d8072 0x19c241819b0862 0x22c0688285012a 0x1db413085590072) (w 0x8a239ac0390ae2 0x4d23b6c2fb05fe 0x40c0f447738716 0x149c3b982608f37)) (q (w 0x15c439a80e501d2 0x15642be803901a2 0x68c0cc85408e6b 0x15c41304773833a) (w 0x3a406a479d8072 0x1d2c142864b01ca 0xe404580d10f3a 0x161427485590afa))) (q (q (w 0x8dc17a40d58e6a 0x1cd63b2857e850b 0xa4c3b983870af6 0xc0431284c90b06) (w 0x15d4195809105ee 0xc74111826504c6 0x3543ce857704be 0x34428385790ae2)) (q (w 0x8fc11440d58072 0x1d2e19582f304c6 0x1e7623e84750e35 0x27a3cfc3070451) (w 0xf341d740d581aa 0x156421985850f43 0x15042bd832f0232 0xabc15f819b0b02)))))) (q (q (q (q (q (w 0x160c24182f50f02 0x994195857d0602 0x114068847508de 0x15d4144827f050e) (w 0x149c1388697063a 0x15d413d80d500b2 0x15e42b88577063a 0x9fe395857a81ab)) (q (w 0x1612144c0b30361 0xd7c21d47818de2 0x35606a877e8f47 0xa3c14f876d05e5) (w 0xc0432c85408eff 0xcac0cd857f05ee 0x19ec146857b070e 0x1a5c068806b0576))) (q (q (w 0x35418e85750efe 0xc7c2b985710af2 0xc742ba82f50aee 0xb3411446598aee) (w 0x9a417a86490eff 0x1e9632c85790ae2 0x160c2c287730c9d 0x1db418083190992)) (q (w 0xe1c179857f05ee 0x15cc3d2828d0af6 0x35406885790ae2 0x196636a877d0cb2) (w 0x104420b817707c9 0x192e074864a8f4b 0x160c23a84670805 0x15f404786f48f4f)))) (q (q (q (w 0xf342c084350ab2 0x149c23e846f0f4e 0x13a418f85730f1e 0x5440de46f58b06) (w 0x3a408c85410336 0x10cc2ac857d011e 0xa2c24186f50b0a 0x196423e846f008a)) (q (w 0x15cc2bd878f0a4e 0x1dcc27480d5063e 0x46606884c90b06 0x46414883870e69) (w 0xc0426485830ee6 0x15ec068832b05ee 0xc742ba831f0ae6 0x15fa08cc0d50aee))) (q (q (w 0x45c09b813d074e 0xbc4166822904da 0x149c23e8479064a 0x15c42bc80d50f1e) (w 0x46425380450f06 0x15cc145831d0aea 0x4f632c8577063e 0x15040cd806b0f11)) (q (w 0x34434b813d018a 0x15cc2bd878f0a4e 0x15dc18e8575063e 0x13a209ec11901aa) (w 0x1aa42be85590c96 0x161409e809f0116 0x8dc29381190cda 0x15cc2ba878f0f06))))) (q (q (q (q (w 0x15c42bb831f063a 0x196406a85070af2 0x534059814a81ab 0x11e423387668233) (w 0x15ec2bf82970942 0x141c00a8037026a 0x196414082830ae2 0x27c06a82a701a2)) (q (w 0xbec3bd82bb059e 0x19ec2bc8571046e 0x15cc14f86590506 0x3563be86d501aa) (w 0x6aa09ec0c5067d 0x1d43ce414b81ba 0xd020a6c0c501aa 0x5342c18411068a))) (q (q (w 0x4d416b8527018a 0x11d4148803b0c4a 0x2142a080d108f2 0x1c1403e86970992) (w 0x15ec11580d50a0e 0x15c42bc831f0ae6 0x105a0a6c5770656 0x61c1a0819d068a)) (q (w 0x61e23e847908ea 0x160c0dec3470725 0x15f42508361030e 0xe2c1c380c50afe) (w 0x19b42c2814d0cee 0x119c11582310af6 0x150403a857908f2 0x3542b8832b010a)))) (q (q (q (w 0x5362bb831f0ae6 0x6aa141c0c50f39 0xf041a6862582da 0x160c1e88411082a) (w 0x8a4198857b0506 0x120433b82c50636 0xa3c14982cd04ca 0x15e4195814d05da)) (q (w 0x141c2b8857300ea 0x150403e831f0d2e 0x3542bb84c9010a 0x1db412d828e829b) (w 0x15cc2bc814d05d2 0x1a5c28385710e0a 0x3542bb807d063e 0x1054071834e829b))) (q (q (w 0xa0c2c1864b8822 0x4d429386598af6 0x3442bc803b04fa 0xa9c15180d500ea) (w 0xa5432c867684fb 0x15e417682cf04fa 0x141c2b8870500ea 0x2142a0807d0d2e)) (q (w 0xbec15180d50992 0x15cc0a682a70cf6 0x61a13ec577063e 0x105a0c3c0d500ea) (w 0x3bc0a780dd01be 0x61a32cc133026a 0x34432c8527018a 0x4cc09b8396830f)))))))) (q (q (q (q (q (q (q (w 0x160c1a382830a4e 0x34423c8467030e 0x132434b80d500ea 0x15cc153857f052e) (w 0x8ac140857b063e 0x53433d82fb04fa 0x214382807d0a82 0x15c42bb831f0ae6)) (q (w 0xd5a068c0d50a0e 0x34436a40d5865a 0x536151867881a3 0x61e1c580590529) (w 0x9f61c382a70519 0x16640d187650b21 0xbdc18085430996 0x83435182ed010a))) (q (q (w 0xc742c5827d0b2a 0x196a141c20d0b1a 0x66a283c511063a 0x130400a46798c2e) (w 0x84414144c18996 0xc7c2e04283841e 0xf2c20146d58b42 0x125a382c3c30deb)) (q (w 0x610a80010932 0x856229817b07cd 0x125e2d5831f0b95 0x142a056c0ad0029) (w 0x8a224cc511063e 0xce43d247358556 0xc7c2a247678822 0xc7c268477d8a92)))) (q (q (q (w 0x5840cd4789899a 0x167c18e859c8f3b 0xd1c1cb47a78ce2 0x12040b081d68f53) (w 0x1eb61e5843e8f57 0x8a43d7c2d308ad 0x1ec624082a90732 0x1ece2af831d0ac1)) (q (w 0x1ed62d7808f09dd 0x1ede23e84670409 0xe1c25581390a55 0xc742e147b9896e) (w 0xc7429747bb8b6a 0xc7426847bd8a5a 0xc5422047bf899e 0x11bc23383610f83))) (q (q (w 0x1f161a684108f87 0x1f1e2dc831d0b8d 0xefa198c3330661 0x76c33147c985ae) (w 0x1aa429284e30f97 0x14d2280c5010a52 0x38c20a46a98856 0x10ac2e347cd8822)) (q (w 0x10d40b083c88f9f 0x1f4e1f4847e8fa3 0x23eac2b30619 0xbc212ac25504b2) (w 0x122437942598602 0x5c41dd83e28de7 0x1f6624682008faf 0x1d3a1b7c26d06dd))))) (q (q (q (q (w 0xac4000474f8902 0xc143cf4001856a 0xad615487348563 0xea41d1810706dd) (w 0x1cd612b835c86df 0x1e7e0b8817b03a1 0x115a3edc4350905 0x1d2409a47dd8862)) (q (w 0xa423efc38b0e93 0x11fa3f0c0390062 0x128410247e3870a 0x1f9e1f5847e8fcb) (w 0xf023f4c6070a66 0x108429747eb82c2 0x1fbe03a82e08fdb 0xb823f8c0d70dc1))) (q (q (w 0x183c29b47f3845a 0x180e1a386028c1f 0x10423fac04f013d 0x108423f47f7873e) (w 0x1fee18f847e8ff3 0x9ca307c60f0a65 0x1bcc27147fd845a 0x77c04781b68fff)) (q (w 0x84178480189c6 0x74146480385da 0x201e15388058522 0xbb2404c6d10fb1) (w 0x8ea405c8030472 0x66211dc28d100a 0x11fa406c0230042 0xc04325480f87ee)))) (q (q (q (w 0x204e180832a9023 0x11fc40ac63b0a4d 0x206600f86e0902f 0x206240dc195032e) (w 0x20660ca8197016a 0xb7240ec2cf0c95 0x9ac195481f845a 0xac440e482184da)) (q (w 0x1fdc19548238452 0x209e14e8390904b 0x1042414c065032d 0x22c186482b859e) (w 0x20be1e887dc905b 0x149a418c40d032d 0x36c1a748338da2 0xf9a41bc417106b))) (q (q (w 0x20e61df83c902e2 0xffa41dc1a50401 0xffe1a383eb0916 0x202a41ec80f0a59) (w 0x122423f483f8602 0x210e10185269083 0xc3a422c22d0679 0x202a423c42f011e)) (q (w 0x584308484985f6 0x214308484b8c76 0x213e18b87dc909b 0x121429e885187ae) (w 0x215633687dc90a7 0x1f6242bc2f70c1d 0x212c2934859834a 0x14ea42ec47f10b7)))))) (q (q (q (q (q (w 0xc7c42e485f8c1e 0x8c0cd485d87d6 0x218e115827690c3 0x66a432c19f0409) (w 0xa5c3024867819a 0xcc6054833090d3 0xb0a0b5c0a702d5 0xce41f142c38422)) (q (w 0xf9619c83e487c7 0x5a211ec20d0479 0x8441624169814e 0x3d605280f4858b) (w 0x3da07cc0a501f1 0x84416040f7814a 0xb1e10882c68583 0x1902069c0a301a5))) (q (q (w 0x83411c4641866a 0xf8619c83e08473 0x19120b3c0a702cd 0xce41f346458672) (w 0x3ee05280fa87cf 0xdb212fc20f04bd 0x83c12e436d866e 0x986107826084bb)) (q (w 0xd3a310c20f0c41 0xcd41a9434f866a 0xdae19b836a86a7 0x194a1a8c33506a1) (w 0x13c3ae4653814e 0x1cfe19c873e8ebb 0x1f5a38fc0a50e3d 0xb5c10a47d78672)))) (q (q (q (w 0x1b6e1c586da842b 0x190a328c20d0ca1 0x1a8c3c6464383e2 0x1dce0d287728f1b) (w 0x1b0a302c3750c09 0x1a8c3bd46c3801e 0x82610482548ef7 0xc2a12ac3230f61)) (q (w 0x82c00047b18842 0x1ace37486b28003 0x196213dc6a304f5 0x12540554659809a) (w 0x28e05180148157 0x52058c0b10029 0x29400a40a98152 0x29e0538014814b))) (q (q (w 0x52057c0af0029 0x147400a44958a26 0x146628c80148a27 0x52270c4e10029) (w 0x145c00a451d8a3e 0x5624f80148a2f 0x2fa003c007017d 0x4405f400d801a)) (q (w 0x2fe28480be8023 0x190224fc2130661 0xb3c3eb450981b6 0x85619c82148a3f) (w 0x2fa054c2130151 0xe1c40340bf8b1e 0x12562c884948b1f 0x1462289c5970a25))))) (q (q (q (q (w 0x13ac27045198b2a 0x14762cc851c89c3 0x5228bc5930a2d 0x122432140158952) (w 0x18661f786188953 0x1b0a302c48b0c09 0xaac12a46418006 0x190e308852684ab)) (q (w 0x14ea361c2650655 0x8ac14647d78fce 0x1ff612b87fc900f 0x10ac1bd87bd08fd) (w 0xfac29a886b8a5e 0x202a436c4850a66 0x216c43682ed0502 0xb5c195853d0a76))) (q (q (w 0xefc16983d707a6 0x120429483310792 0x1ff61bd87fc90db 0x10ac437c37b08fd) (w 0x14b41fb88718a6a 0x14a429882290572 0xe6429b48738a66 0x1042429c8530916)) (q (w 0x14ec41188758736 0xf0442d887310a6 0xb2c16787bd0656 0x120443682cd0572) (w 0x14a429882290662 0x1ff429548538a5e 0xea2436c297054e 0x1c1c08380b306a2)))) (q (q (q (w 0x205a43cc2ef10ef 0x14d4297842b06f6 0x14cc29683f70f7a 0x7dc042852290f7) (w 0x14d4215880090fb 0x634329487f82a2 0xbc443e887e9103 0x14c4114887b05f6)) (q (w 0x10c429e83c50a5e 0xcc41df84350a4a 0x1224293487b8a52 0x10c429e887b10fb) (w 0x21ee2948331077e 0x21aa43fc7db1029 0x14f4242853307d6 0x1d6c37c853690d7))) (q (q (w 0xa5c43f886b1016 0x14f429d832b090a 0xb4c1eb83d305ae 0x8a4299837b10f6) (w 0x214c29a85290a62 0x21ae21884828df3 0x208a43dc4850a7a 0x21cc43d853b10da)) (q (w 0x14bc299832b10fe 0xb2c16688530a6a 0x1be415c87bd0a5a 0x1be629485310452) (w 0x216c1e0848110fd 0x66a429c5290662 0x1c05348738036 0xfac438487b801a))))))) (q (q (q (q (q (q (w 0x138c0d2873c90e3 0x1494261847f0a4e 0x14a419883bf086a 0x14d4297842b06f6) (w 0x220e29983eb10a6 0x120c3dc8501013d 0xbac11b852b0eba 0xcac2938265051e)) (q (w 0xc7c295829f0eba 0x11fa280c06b10e2 0x193c29e48858856 0xe1c42a81a50a6e) (w 0xa3c14982670a4e 0x221418f852b0eba 0xbdc17283290986 0xf0403582c30a02))) (q (q (w 0xdec29483310a62 0x14bc37c82230a6a 0x220c29983eb10a6 0x21c6438853a8a03) (w 0xb9417582650e95 0xa7c3ae82930522 0xc7c3de852b057e 0x220c280848110e2)) (q (w 0x14cc29885290a76 0x214c29786f90446 0x14f440085248a03 0xf14218843502a2) (w 0x10ac2948331077e 0x1d2e42985350a5e 0x14ac400c2570615 0xc4c2158483070e)))) (q (q (q (w 0xa42438c2a90656 0xc7c295875d070e 0xabc1e0806b10e2 0x21c6154832b04ca) (w 0x149409b81df1085 0x21c42408435074e 0x9b433684e30a7a 0x14c432582a90656)) (q (w 0x14d437c85290662 0x14b43de880e9087 0x1d2c421880f8602 0x10ac299837b0a02) (w 0x140642985350a5e 0x14f23a5c26d074d 0x214e218884390fa 0xd8c42a4871877e))) (q (q (w 0x1214245853d0a6e 0x210a42ac5310a52 0x192c154832b0cda 0x215429d85290a62) (w 0xf02441c6f90a02 0xc04161806b10a6 0x21c442a853b1106 0x88c29483310a02)) (q (w 0x217429545018df2 0x20e418c832b053e 0x14ec11185310792 0xc4c39b84e290a7) (w 0x1cde29e85350856 0xa7c295831f0fd1 0x149439b832b0552 0x1204218843510fe))))) (q (q (q (q (w 0xdec294833110a6 0x14d421586f90a66 0xe323f4c53b0796 0x183a429c2a9053e) (w 0x1fec29548558552 0xd8c17783870ff7 0x20e442d885510ae 0x14a419885310792)) (q (w 0x10ac37c822306f6 0x14ec1f583cb0a6a 0x14043f482f70a66 0x524323485d8a5e) (w 0x2d405c835110ae 0x1fa442e843107ce 0x14bc37c82230a76 0x149a3f4c5010796))) (q (q (w 0xc4c271843f03c6 0xf2c29a852f0856 0x14043f483d10a7a 0x21c63fe852c90bb) (w 0xa7c295880b063e 0x14cc42e832b052e 0x1be429485350a5e 0xf2442d880f10bb)) (q (w 0x14cc1bd85290662 0x1fa429a852f0856 0x65404087f090b7 0xfdc40b487f832e) (w 0x2174180852d0f7a 0xdec3f4885b086a 0x14d4297842b0a66 0x2e401b80f68fd3)))) (q (q (q (w 0x8541f381d303a2 0x19433c48178cda 0x3fc0f7485b800a 0x22c3d581d310bb) (w 0x19b440b83d5061a 0x2054321832b0626 0x14bc21585310a52 0x11f41dd82af0a6a)) (q (w 0xedc111848310a6 0x220e37c85010fd2 0x66c0bb80d90361 0x190c18482e7032e) (w 0x74c07f80f68c87 0x2c034888783ae 0x190c18082c3102a 0xedc37c82231106))) (q (q (w 0x190e28087e90776 0x205e2948531102d 0x19b440b87370a49 0x14bc11185310a52) (w 0x1cde1dd83b70796 0x1cdc195829f0ff5 0x14cc1bd853b07d6 0x1fa429a852f0856)) (q (w 0x1cde37c86430a02 0x10ac3fdc833087d 0xc4c29e85350a5e 0x20ce0ee8662902f) (w 0x205c19588530905 0xf2c37c873707a2 0x1cde28087e9076e 0xb941c3875d0525)))))) (q (q (q (q (q (w 0xc7c3de852b057e 0xfac42a8857110a 0x1be4299837b0a76 0x1fa41e585350a5e) (w 0x1cdc17b86430a02 0xdec3218737101e 0x14d4297842b0a66 0x14ec24685268c87)) (q (w 0x1be41e888428df3 0x1fa612b83108e6f 0x140628087370c85 0x1f22321c36305dd) (w 0xb3c1e44737859a 0xdf444247c98782 0x205e1be847e901f 0xa4c146803504bd))) (q (q (w 0xea408387069087 0x42c1b648538746 0x213c42bc45b10ab 0x222618a87b09107) (w 0x222e295831f0a5d 0x1daa446c6d10881 0x1b44101476b852e 0x1f060ef87c0911f)) (q (w 0x2a240bc8170a69 0xb0a448c08100f6 0x1ac161489380ca 0x225e0f18202912b) (w 0x11fa44cc725074d 0x1c369489b87de 0xf0a44ec00d0022 0x1cec292489f855e)))) (q (q (q (w 0x58c03d81969143 0x22960a8861c9147 0x1f62453c42d08fd 0xeba454c45d03b2) (w 0x21b429a48ab865e 0x14cc294880b0a5a 0x22b6153852b063e 0xa9c295831f10d9)) (q (w 0x109c18987fa90db 0x140429c83cd0a5e 0x14c411483170a7a 0xe1c24147fb8a52) (w 0x1fee3fd853a915f 0x192a458c7010a69 0x14c411482d705a2 0x1ec2459c7fb0a52))) (q (q (w 0xcbc42248b584ae 0xe1c29a852b116f 0x1bcc1f8847b0906 0x20fa45cc19d0a4e) (w 0xd1445c852d115e 0x140429c84150822 0x138c18b853d059a 0xb5c16888b30a66)) (q (w 0x1fec29485310452 0xebc1aa843a9167 0xbe426143558616 0x22e6047830c8877) (w 0xd8429e888d0a4d 0x14f418985370a6a 0xdec422488d884e 0x22f635e82929177))))) (q (q (q (q (w 0x97c45fc0350006 0x14ac461c23b1183 0x14d4197886d1176 0x14b41f9888d0a66) (w 0x140429c852f062e 0x1fec20883450902 0x8a416888b305ae 0x11fa446c5290a62)) (q (w 0xddc1c848b3884e 0xcbc1bd833c8723 0x8ac29983f10a6a 0x14e4166888d05da) (w 0x1fec20883450a02 0x14c411482d105ae 0x5441d947fb8a52 0x23160f1843e911b))) (q (q (w 0x231e1e68427062a 0x2326040807b0da5 0xa5c29b86050a65 0x181629d87fb0656) (w 0x232e1e683151161 0x28a307c3cd0c1d 0xfa437848cd8036 0x149c467c1a50de3)) (q (w 0x1f4e21387d291a3 0x14f422d81d9040d 0x149c0d284a10de2 0x1c8c22d48d38a6e) (w 0x235e0d2864c91ab 0xbdc16988d30985 0x14a429882290c0a 0x140429c853b0ff6)))) (q (q (q (w 0x234e1e583ae8c0b 0x234626182f911a1 0x10ec16e822d0a65 0x1d6c29583e90566) (w 0x115c3d0853c8877 0x202c19782af059e 0x120c1cc85350a66 0x14e421383e90a52)) (q (w 0x1e86195875b0a02 0x14b23ffc1a50ffd 0x14c4114843b0f42 0x140429c87fb0a52) (w 0x1e86159881e8877 0x207e001804f1179 0x1e8429583871185 0x140429c83e90a66))) (q (q (w 0xbec296832905ee 0x14a429882290876 0xb7221dc53b0c0a 0x109423f4605855e) (w 0x236e0ce820491b3 0x14ba46ec42908fd 0x21a4195443b8876 0x14ac3ad853708f2)) (q (w 0x21a62978533063e 0x10f246fc1a50ec1 0xbec3de48e186c2 0x8a421d886990d2) (w 0x14ec3fd85290a62 0x149440a873a8877 0x138c378853d0866 0x149c26182f9034a))))))))) (q (q (q (q (q (q (q (q (w 0x239612b827291c7 0x10cc29e48e786fa 0x2392468c81511a2 0x213417985350456) (w 0x10cc45048e588f6 0x69447287ff0a7a 0x14ac29384e30986 0x238c296832b052e)) (q (w 0x14e43fd853b0876 0x106c46547ff8a02 0x138c40a84330a7a 0x128426181a5040a) (w 0x1ffc3ad85370a4e 0x1fec28085390a76 0x138a3ffc52f0876 0x14f421985250e76))) (q (q (w 0x234429381a5119e 0xbdc17d852d0986 0x14a429882290ffe 0x10ec28085390a76) (w 0x14c443482288877 0x10ec29d87fb0a52 0x104416788ac8877 0xcac24182ad0736)) (q (w 0x14a42988229060a 0x14b415983ae8e77 0x192c176832f0796 0x120c14085331046) (w 0x14e439d875b0656 0x8a418287fb0a02 0x11dc23885290a62 0x1cee29a852f0876)))) (q (q (q (w 0x11fa3ffc39b1055 0x140429c84270e76 0x14ca411c52b06fa 0x14e4411886987e2) (w 0x208e29785350a02 0x14cc450c3f108fd 0x181c29c8427115b 0x1d6c280873b0a5e)) (q (w 0x10ec18287fb1046 0x1cee29485310452 0xf6c411c85708ad 0x14ca465c53d10af) (w 0x2394296486d90da 0xab429a852710da 0x14a42988229060a 0x22b2436c52b052e))) (q (q (w 0x14e4456c53506fa 0x21b4295841b0a02 0x14c411483050656 0x10ec39d87fb0a52) (w 0x1dae1b0876a90db 0x205421985350a7a 0x181c3b548cf88f6 0x149a3b5c5370a6a)) (q (w 0xf6c20a819d0fca 0x14dc467876b0a7a 0x1cec195886d0eb6 0x14c411483050ff6) (w 0x1cee297843b0a52 0x232c3b5c1e30f85 0x14bc29384e30a6a 0x1f0e182875b0a6e))))) (q (q (q (q (w 0x14943f2c1db0405 0x12843e1888f0866 0x14dc23e84e30a4e 0x1cec44583050eb6) (w 0x14c411487fb0876 0x1ac42d443b8a52 0xf8a3e1c2c50e77 0x109c18547fb82f6)) (q (w 0x223e00e82f490db 0x1fee22b87fb08b9 0x200244ec5311139 0xabc18548cb855e) (w 0x1fec16887ae919f 0xbb403282c48f5f 0x8fc1d148d185e6 0xae41df48e38486))) (q (q (w 0x14ca472c43107ae 0x205e29d881707d6 0xffa474c3d90781 0x79c07b43ff8796) (w 0x1eac3ed48eb83ae 0x23b60ce82008f57 0x20661f386451031 0x1aa640b86a90a5d)) (q (w 0x75440bc16f02d1 0x8d411448ef83ae 0x23ce033819691e3 0x10ea41dc6d11075) (w 0x23d619582ab0552 0x23de10f823f11a1 0x227247cc1610329 0x12dc10248fb83ce)))) (q (q (q (w 0x23fe04182f291fb 0x115a480c23505e5 0x5b40b5490386c6 0x218a482c19b0332) (w 0x218e04f82f3008a 0x8a2310c2cb0c41 0xbf411449078692 0xb5c3d249098606)) (q (w 0xb4413485fe9217 0x87c1a487a48bff 0xf740d38412921b 0xf740f2845a921f) (w 0x75403381689223 0x228429c491383a2 0x22ce45985389143 0x105248ac15f0335))) (q (q (w 0x5ec1f24917834e 0x246e0d484169233 0x10ea48ec0fd0291 0x204a48fc21f0446) (w 0xf92490c26304ca 0x22b2491c34f016a 0x22b629c852f084e 0xf023d0c3f10f41)) (q (w 0xf5448b48319062 0x24961c68482922f 0xe42493c10b08b5 0x5840e9439186c2) (w 0xf540ad83c29253 0x181630283be9257 0x23ea496c36508b1 0xc6c40948fb82e6)))))) (q (q (q (q (q (w 0xefc44a83c0925f 0x91c10e892e912b 0x22b4354891f0a02 0x20f62998377107a) (w 0x20f2497c1611035 0x14f241ec53d0fda 0x20f420883cb1162 0x1aa44568501060e)) (q (w 0x11fa3f6c53d0fda 0x634291883d87f2 0x14dc18d88f49163 0xc1c10e891f0fda) (w 0x1fb635488ad0a02 0x14f4297831509c5 0x9c449247ed8fda 0xf4420883490862))) (q (q (w 0x22b428083070fda 0x94c40346a98d52 0x14ca3f6c2dd0616 0xb72403c53506f6) (w 0x90411d48ad8566 0x99c22b48f5851a 0x21a64348538924b 0x14cc498c32f0679)) (q (w 0xbca499c28d0456 0x192a30fc2370c3e 0x22ca49ac21f07b6 0x1b82434c869100e) (w 0xf6c11448b38696 0x215e42b8228926f 0x14ba437c42510dd 0x18c0e9486990d2)))) (q (q (q (w 0x1b2630386c89273 0x24ee10f823111a1 0x1a2249ec0330521 0x9943c5493f879a) (w 0xafc03f82f09283 0x251613383a29287 0x214a399c2a10e65 0xe1c11482a50692)) (q (w 0x25260278290928f 0xa943c9494b84b6 0x253615f82f08f27 0x21da4a7c2311085) (w 0x5bc0b3487784ce 0x25164a2885292a3 0x75a43bc87705dd 0x90c429495382ca))) (q (q (w 0xa9410e83871086 0x1dfe132877e92ab 0xb124abc1510769 0xd8c3fd49598596) (w 0x9ac42a495b8446 0x21a242ac45b08ae 0xf4442f495d90d6 0x88c1b6485f8796)) (q (w 0x258615982de92bf 0x1cc24b1c63108fd 0x9044214731879a 0x14ec177860e92cb) (w 0x14ac48f814d0602 0xbdc29485310d52 0xacc1f987ec8c1f 0x1e8c30747ed8a5a))))) (q (q (q (q (w 0xc0417f853b079a 0x14f42978315083a 0x53417b87ed09c6 0x14c4354852b123e) (w 0x14bc18a841d0a52 0x14f2307c4e30a7a 0x1b2629983f10d92 0xd1429a88071265)) (q (w 0x14cc1f886c90746 0xcac18d82651042 0x14c448f814d0c1e 0x183e354852b0a52) (w 0x14ec261883b0a4d 0x53418d832b060e 0x14c4354852b123e 0x14e4280821d0a52))) (q (q (w 0xdc4450460f8c1e 0x183c29a841f0a66 0xc6c19546c98a7a 0x8743f6c3070f47) (w 0x247c0a686c90a02 0x1aa429585290a62 0x107c29983710fae 0x183e29e860f0a6a)) (q (w 0x2252364c21d12c9 0xbdc17f833110be 0x183c218891f0a52 0x183a403c8690a02) (w 0x22c43c1483b92ba 0xf4420a88950782 0x14043078431123e 0x14cc1b8880710d2)))) (q (q (q (w 0x14d421585290662 0x14bc354852b1076 0x14d4299842b0fae 0x1f5e297883b06e2) (w 0x1f5a364c3870d91 0x14ac4348431115e 0x1052307c60f0d52 0x21f430746a987ba)) (q (w 0x149a403c53d0faf 0x217e307883b891e 0x14da434c7a10a65 0x21a429c487d90be) (w 0xc1c18085010a5a 0x113c208486985ee 0x22c61a483a31143 0x14a4434832b0cda))) (q (q (w 0x24ce295852f0a62 0x1be24aec6f90c1d 0x21f4403860f1266 0x5ac43082389267) (w 0x202c04282bb05e6 0x14d40b981ab10e2 0x117c22b84330d66 0xa5c295839f0696)) (q (w 0x14cc18b82ab0a02 0x14c429482b507b6 0x14a415a83db0822 0xca437c88618a62) (w 0x14bc403887d1266 0xacc43648718c1e 0x14ac434895c90fb 0x2140d548698a5e))))))) (q (q (q (q (q (q (w 0xabc159852d05e2 0x14e41d580dd10da 0x95c1e883dd089e 0x1acc1a485350822) (w 0x19b4189885f0a6e 0x21a419585290a62 0x14bc29587d70a7a 0x14da42fc60f0df2)) (q (w 0x14a412a883b9076 0x1f5c29e860f0a62 0x954430883a84ab 0x217c29787d70a7a) (w 0x183c37c860f10e2 0x8a413683a284ab 0x117c08181488faf 0x217e1d180df0812))) (q (q (w 0x14dc1c38363074e 0x19b414f8527091e 0x14c429483070562 0x1be440382550c1e) (w 0xe1c45848618c1e 0x954293848f0a6e 0xcac29485310cda 0x1be4403860f10c2)) (q (w 0xa9c41d46f98c1e 0x95612a860f0df2 0xe8a307c29f0561 0x1be61b184570812) (w 0x104a403c2d307c9 0x1ec0b5483b82f6 0xe52430c1950332 0xd62434c47b08d2)))) (q (q (q (w 0x194051487181ca 0x8dc17948b1803e 0x2576215854e9267 0x15524b2c0f303a9) (w 0xdc0524967834a 0x25ae0f1855692d3 0x8dc17982cb0c45 0xdcc3c3496d850a)) (q (w 0x1c5e20f87168f0f 0x2372390c7210261 0x5bc0eb48dd87e2 0x34281496f83aa) (w 0x13924b8c54b0022 0x25c24b5c31912d6 0xb2c1df4971800e 0x514098497385a6))) (q (q (w 0x20c03e850292eb 0x25e616582c292ef 0x25ee2a883730a9d 0x25f63ef80d30269) (w 0x4d24bfc16f08b5 0xf124c0c1330e3e 0x10cc22e498382ba 0x153c1bd854c930b)) (q (w 0x262602c8292930f 0x97a449c2cb1125 0x244281498b84c6 0x152c4b8498d8126) (w 0x263e0b281d292e3 0xf024c8c0db01a5 0x3da4c9c15b07aa 0x7424cac1d10126))))) (q (q (q (q (w 0xe9a4cbc1d500ce 0x9b417749998206 0x25861f989609337 0xa24cec257061d) (w 0x3a41ac402981c2 0x242e4858410933f 0x248e3d289230c95 0x268617688b105e5)) (q (w 0xd7238ec0c50e39 0x51437149a381d2 0x67c0d749a58166 0x1c560748714934f) (w 0x119c4d4c19f0401 0x5bc0f749ab88fa 0x26aa4d7c103135b 0x67c0c249ab83b6))) (q (q (w 0x26ce4ac82f29363 0x29a4dac237050a 0x2cc07c49b780c6 0x26e64c0897d01a6) (w 0xf241df817102cd 0x25f401b89b89377 0x262e4c582929373 0xcbc1a149bd830e)) (q (w 0xa4c31082f2937f 0x188611b8285030e 0xbc44e0c2410471 0x3cc47749c385ea) (w 0x11d423e89b0938b 0x271e0a188329363 0x6224e4c3890261 0x28c09a49cb8182)))) (q (q (q (w 0x83c0c349cd814a 0x20c31049cf841a 0x34a310c38b00b2 0xec4be49d181b2) (w 0x21924e9c38b0522 0x14424eac47d08ce 0xa424ebc08300fa 0x276632882ef04ce)) (q (w 0xbca4edc1390f95 0xa1611b82850596 0x2d406c816b032d 0xbd24eec9050dc2) (w 0x30c38749df9366 0x1b1c10040c3818e 0x105c1a28392818f 0x1c3e09d88648727))) (q (q (w 0xcfa4f0c0c50681 0xe8c2ea49e3865e 0xbca4f2c335066e 0x279e1d188e30496) (w 0x27a6125824305e5 0x1f9623e84670fc9 0x10543e681730355 0x2466229891893d7)) (q (w 0xf24f6c0e90369 0x2702086c101021a 0x270617a82f1003a 0x27be4ee801b1209) (w 0x253a4f8c40908ad 0x196a4f9c21d0c92 0x74a4fac08100f6 0x2c04448eb91d6)))))) (q (q (q (q (q (w 0x27d404f49f78006 0x27ee233866293f3 0x6640ca8081136d 0x27fe0f187d893fb) (w 0x1d4a500c1e309dd 0xa4a3a9c3870466 0xe1c15288530486 0x281615286bc9407)) (q (w 0x34425789a70f7d 0x1c6e03c871a940f 0x281a504c43308ad 0x4e41014a07863a) (w 0x13c406881db1417 0x65c0af87b3095e 0x283623e846700f6 0xf94507c36908b9))) (q (q (w 0x104c19283050562 0xd141a385cb082e 0x1f1c197833f0b1a 0x1c24183870b8a) (w 0x72c0e081550b92 0x1eec0cb8095125e 0x144400f8775019a 0x15244fe80c1141a)) (q (w 0x19fc23a8479140e 0x44418e858d0f4e 0x281e30985ca8eeb 0x141a506c609095d) (w 0x1732508c08100f6 0x97a509c5c9079a 0x28340684a1584ca 0x11f42338775033a)))) (q (q (q (w 0x1af41474775863a 0xac41838a0d84b6 0x1e9c02780030cfe 0x10c44278894942f) (w 0x119c46d484f87a2 0xc74257813908fa 0xd2445e4a1981a2 0x1bfa45ec387054e)) (q (w 0x1af250dc0d1063a 0x43c0064a1d8486 0xd34227845307ba 0xec01782290636) (w 0x105416b828f04b6 0x13c33f8a170656 0x189c0018a1d0f4e 0x119c45e87c70232))) (q (q (w 0x13c001858d08f2 0x6942e583450f4e 0x1efc3ba81111436 0x34418e84af0272) (w 0xca450b46279432 0x1dd418e858d082e 0x4e450386271432 0x119c06884af0f7e)) (q (w 0x1af2313c31d08fa 0x11f437947758482 0x284433e819f117b 0xc7427880d10f7e) (w 0x10cc4d587b2942f 0x1efc068831d09e2 0x19f450b86670906 0x1e9c3de838b1422))))) (q (q (q (q (w 0x8c3934a178c4e 0x67c4d587b30d3a 0x344278847d08ce 0x1e9c1c582930f7e) (w 0xc743378a17013e 0x1c9e31387bd0ce2 0x4d450cc1c70335 0xa4c34e80231437)) (q (w 0x80250fc09f0716 0x76c23e84670c3a 0x19c27880d10f66 0x1c9c2a48a1f012a) (w 0x19bc50b809f0f4e 0x189c3de8671063a 0xbe446b87c68c3b 0xc6c22485cb11c6))) (q (q (w 0x9041958483082e 0x19043dd8a1d043e 0x27c09a89f7031e 0xc01c825b0076) (w 0x119c14882930c3a 0xe2c338866f08ea 0xc743d386270f7a 0x184a30ec7bf01a2)) (q (w 0x105a309c47d08ce 0xd3c30985cb11b6 0x119c4ea85490192 0x1efc31387bd08fa) (w 0x1f1c0a183290546 0x12bc3d3861d054e 0x105a393c0d1063a 0x37c06e87b38652)))) (q (q (q (w 0xa9c09a80fd029e 0xe2c39381330c3a 0x189c33787a70f7a 0x50c5038671063a) (w 0x1efc30e82a70f8e 0x119c18e80d1095e 0xec230ec7a708fa 0xf443f543b1865e)) (q (w 0xd241d146278866 0x1852393c3870ce3 0xddc2478615853a 0x236e11682768f77) (w 0x15024eac29d072d 0x17d2308c6110d4a 0x1c28946a5891e 0x1412503c5d9001a))) (q (q (w 0x285e2b1800d000e 0x287e00680070a21 0x4ba510c0d30259 0x3400380a50146) (w 0xc44664a23817e 0x285a466c131025e 0x265c4664a258022 0x288e0088a22944f)) (q (w 0x289e0768a2703a9 0xb12514c2b30765 0xa743c34a2b859a 0x78c18a8716945b) (w 0x28c62348716945f 0x1c00680110cd5 0x5144664a338af2 0x11a45164a358712)))))))) (q (q (q (q (q (q (q (w 0x26961c489a4945b 0x28de1e087c90c89 0x4ba51cc0530cd5 0x9ac3834a3b8712) (w 0x15da51ec3a50752 0x19c0cd4a3f84ae 0x28e60268a389483 0x4cc07780530149)) (q (w 0x290e0a28a3b0712 0x11c43ce83b30b01 0x11c41d74a4588ee 0x1643704a4788ee) (w 0x24c3354a498036 0x18ac2ac4a4b8122 0x15dc15985748c57 0x15ec1168574949b))) (q (q (w 0x29460b981d0949f 0x294e06e80d9025d 0x11f423d825704f1 0xabc1e4858094ab) (w 0x29661168a5494af 0xf0252dc1e71225 0xb3416143318662 0x1d5e3ab83e294bb)) (q (w 0x15d452fc7fd0aed 0x298e029809e94c3 0x2996076874703a9 0x4b2528c16d14a1) (w 0xf82533c0dd01b2 0xd1c30a43e18eae 0x158c00846158ad2 0x4940cd47578122)))) (q (q (q (w 0x29ae18081b094d3 0x27663bd82fb13b1 0x69c2b688d70ad2 0x158c26385650eae) (w 0x36423b846903e2 0x66c11c838b05ee 0xbd4178824100ce 0x27623abc08500d2)) (q (w 0xbc412082390716 0x19342bf48d785ea 0x69c2c188d713b3 0x1d5c2bd85791466) (w 0x3640ce847708d2 0x66c03482f105ee 0x29aa3abc08500ce 0x66c06c87570172))) (q (q (w 0x1a6c03482f100ce 0x1a6c0338679010a 0x19e23abc099010a 0x120419848d7810a) (w 0x10c43e085848663 0x5dc1af83310906 0xca41928a6b04de 0x214351847108d2)) (q (w 0x1db4274818b01b2 0x21435182cb058a 0x6c2536c5770af2 0x10c41e0817707a2) (w 0x11dc1a1832d0f46 0x87c11f82c508f6 0xbcc1158239043a 0x2c2ac857b14da))))) (q (q (q (q (w 0x3043ab802d0072 0x2140c589c301b2 0x204c35c831a94db 0xcc443587a294df) (w 0xb1453781b102ee 0x87410f823f13d2 0x2c35182f30472 0x2140c589c301b2)) (q (w 0x95c44447a38eae 0x120c21885670ade 0xb1453581770662 0x15842ae87a30596) (w 0xabc53681f109ce 0x2c351847d1386 0x62c06c80850eae 0x6c440e814c8f47))) (q (q (w 0xbc40a780b90176 0x18044668329054e 0x235c3d1838b0fc2 0xe401b800b0d46) (w 0x36404287570062 0x18ec31547a38316 0x20444f484108c57 0x6c42bc881d94d6)) (q (w 0x1164517856e9113 0x159c2b48103020e 0x7c42738561142e 0xe2c4e183bb1112) (w 0x4d409684810712 0x24140b6862b14ce 0xc401b87a30336 0x21423487570016)))) (q (q (q (w 0x104422287a48eaf 0x8e447b89e90656 0x1e8e0d88a6b05e6 0x36415d82bf0ac6) (w 0x1ac0cd812b0906 0x13434d80591382 0x22263ab863f010a 0xea250bc9e906a1)) (q (w 0x285c30a8a6d856a 0x22240d385590ada 0x158c351847b08d2 0xaec2b284a50aba) (w 0x66c08f812b01b2 0x1a6c02c89c100d6 0x1d5c31f8085009a 0x222614e82768c2b))) (q (q (w 0x2762538c45f086d 0x4ac08f8a1714da 0x15ec035819b01b2 0xbec18085831382) (w 0x67423b846905ee 0x18fc02c85790d46 0xc324ecc1f1010a 0x11f4238832b0626)) (q (w 0x15dc11c88f7011e 0xbc41798943055e 0x18540f884e913b2 0x18fc02c804d0d36) (w 0x185631580850eae 0x6c4067816d0335 0x25404f47578c56 0x14315805313b3)))))) (q (q (q (q (q (w 0x185604286150006 0x1d36026874d013d 0x18bc2ac81f70a81 0x29ce1c589c2942f) (w 0x4c4097805313a1 0x29d615f89c293a3 0x5253bc615142d 0x73a53cc053009a)) (q (w 0x299c0d5816d02e6 0x1e1401189b294f7 0x120421a813514fb 0x7cc2514a7f94a2) (w 0x5cc3d14a81894e 0x73c0eb82bb057e 0x66c06c81251382 0xbc23d1c00502be))) (q (q (w 0x20c53147778eee 0x2a0e094848294c7 0x298c052807d013e 0x1dda542ca7701e6) (w 0x29403e8a850392 0x1dde53b80f314c6 0xc04542c7cd0355 0x29dc21983e5035a)) (q (w 0x15f40f9854e950f 0x15fc14e83909513 0x8e21c8c4690b0a 0xc0420882f313d2) (w 0x1f454381ad02ee 0x4a40cd848300b2 0x1ac03e809f024a 0x2943bb82bf0576)))) (q (q (q (w 0x1dde53b80f314c6 0x150c543c0850d35 0x1ddc009866b03e6 0x1dde53b80f314c6) (w 0x1a6c33581f31319 0xabc3f44a8b8122 0x18841788545151b 0x2a242a585490602)) (q (w 0x2a3e23e8471035a 0x19da548c0cf0335 0x120c1788577151a 0x2a24547830103e6) (w 0x11c45458a91035a 0x22c079811108fa 0x1ddc0e381cd012e 0x93401441ad94ee))) (q (q (w 0x1982014c2f3004a 0x4440298a3903e6 0x13431f8a7a849b 0x29fc54547778126) (w 0x5b40b981cf012e 0x1ddc1268a670356 0xb1253dca77035a 0x8d4178834f1056)) (q (w 0xa453581b10712 0x29fc5338161026a 0x1a6c0298a91019e 0x6b43bb8a7b010a) (w 0x1644e0477794ee 0x29dc048882b813e 0x7ba53dc77700fa 0x294c0d587a30176))))) (q (q (q (q (w 0x73c240843302e6 0x16453d806b03ae 0x1ddc048807d013e 0x8a23bbca77035a) (w 0x1437047a38576 0x7d444e4a7b81b2 0x6c3704a7f9466 0x71606c81c5013e)) (q (w 0x29f60498a7d0d35 0x21453d81c5039e 0x10d43bb86110316 0xc0417941c594ee) (w 0x24434d802314f7 0x29440eb81b10126 0x29dc06c818b038a 0x7163bb8611010a))) (q (q (w 0x7434d804f0471 0x87c16582f3151b 0x27c48a879d058a 0x2140cd8a770382) (w 0x2a32547c7770c22 0x2a3c17882f50482 0x29dc48a81c1013e 0x1ddc30880850336)) (q (w 0x2a3e11c82f2951b 0x2a4e162821f0596 0x2a56001804f1382 0x15400e89b31381) (w 0x1e7454a869b152f 0x29dc04281c5122a 0x120a54ac7770c22 0xe6c3c84a998396)))) (q (q (q (w 0xcac2c282ad148a 0x7d42c08a9908b6 0xb9411182cf123e 0x11a41578a2b058a) (w 0x8dc0cd81cb02a2 0x2454049869b046a 0x1e4630880850f3a 0x11a42c087810b05)) (q (w 0x1bc429c478188ee 0x11a40fa853b0a7a 0xc9439f845b0f02 0x1e44178883f05ee) (w 0x1a6c0148237046a 0x2a5431f80930396 0x24543ce86a3033a 0x2140cd816d14ee))) (q (q (w 0x71454687770c22 0xcc00e869a8053 0x1a6c3c2819a838b 0x71431f8093038e) (w 0x27023c0c08505ea 0x245404f80d91492 0x1e0604287810122 0xa43c0815f10b5)) (q (w 0x1e4653b87770c22 0x6c165879d0589 0xcc0e2869b05e6 0xa43c08085013e) (w 0x1e4453b87770c22 0x6c405c80f6838b 0x216c24f883090b7 0x8c17982cb058a))))))) (q (q (q (q (q (q (w 0x71c34d819b01b2 0x1e440e28093039a 0x184404280290f02 0x27a014c77714ee) (w 0x1dde17981c5803a 0x7123c0c16903a5 0x1c343c041c58106 0x1e4621a898e8f03)) (q (w 0x1f4418c15f0cf1 0x1d663ac85a890b7 0x263e25e83cd0971 0x291623b84690805) (w 0x1cc24efc43513bd 0x1cc617c847708d2 0x29de2a381fb0a59 0x26f2546c3d108b1))) (q (q (w 0x73409a4a958716 0x9b41b64a998906 0x2a7622d84591537 0x2a7e2bd81f30a99) (w 0x25c651981f312e1 0x2a8627281f309d1 0x15da44fc3cb113d 0x155a551c54903e6)) (q (w 0x2982552c58503e6 0x2a0c0eb4a6188fa 0x87410f831a954f 0x2a6e54d845a9553) (w 0x209e1a38361104d 0x2aae00c801f0265 0x104c20a824b1069 0xb4c10f8836955b)))) (q (q (q (w 0xe5a41bcaad07ca 0x46c0ca439786f2 0x4cc01980f88237 0x3640598a53155f) (w 0xd241d54ab181ba 0x2ad618f87d29567 0xeaa45cc42f1171 0xad41954ab786a2)) (q (w 0x2aee1f8833c9573 0x234455ec0050471 0xc4c21f4abf858a 0x2b0e1c383a89583) (w 0x7ae0f580b903d9 0x8ec35e82651085 0x10c435741ed8902 0x15b417c84c68d5f))) (q (q (w 0x2b1e02c82ac958b 0x15021a9c24706a5 0x14720fbc1f703e2 0x92564c4c105f2) (w 0x2b2e0298081019e 0x15f2566c0a313f9 0x1ac0b54a6194c2 0x2b460b883bb159f)) (q (w 0xc540ef8a310af9 0x28c62bb85850afe 0x27c07783d1146a 0x6cc51c80a302d6) (w 0x28d60b881f10ae2 0x2b4e2b9822d0681 0x28d4033809f00b2 0x3040678a330af6))))) (q (q (q (q (w 0x11dc0cb819902e2 0x21a256ac1f108f6 0x28b42c2486986c2 0x15fc2be8677026e) (w 0x290c09a812d07a2 0x7e40d9819102d6 0x1ec33580ef0ae2 0x20d2516c1f10102)) (q (w 0x20d61958ab9048e 0xf4c2c281df1582 0x15e4238846907a2 0x7c41e584e90ae2) (w 0x19dc14e8a609583 0x111435984830afe 0x10542b882d707ca 0xd3c1d089c895af))) (q (q (w 0x2b5c19549c9848e 0x6542bd8ac11392 0x7e451980ef145a 0x1ec335809b094e) (w 0x105c1a28ad50102 0x7c42ba84e9082a 0x20d41898688945b 0x16042c2819503be)) (q (w 0x245c1ee817107be 0x15c42bc8469145a 0x10541e581f109d2 0xf441c843df882e) (w 0x1ec0b5857d0cee 0x6640ca89fd0cb2 0xf7c05a80c90696 0x6cc20a8417068a)))) (q (q (q (w 0x7c4253857103f2 0x19dc09b89d48723 0x3bc2bf8659025a 0x1ec040866b1486) (w 0x69c51984a70ae2 0xefa1efc3450352 0x1d34161849f0902 0x90c1278acb0cd6)) (q (w 0x290c482834f043e 0xf7c0cd809f00ce 0x6a40d38a330ae2 0xd14498424f8816) (w 0x8b40b185810afa 0x16404d85730336 0x6cc2bd824f1472 0x7e423d847708d2))) (q (q (w 0x93e1c881f10aea 0x7c42c083cb148d 0xf7c159857687bf 0x15ec2c0857d065e) (w 0xab21efc1f10822 0xcac344c21f0446 0x1ff23a6c90b0f4a 0xf7c2ba47a588fa)) (q (w 0x23842bf43df83e2 0x11c423483890afa 0x1964335483583e2 0x66c03d80811486) (w 0x77c41a84830772 0xf2c1ef83d10b0a 0x13a42b8824f0822 0xe440d481a71466)))))) (w 0x24f83e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(20,14429921343),(81,873790146729820294),(82,873792345753075846),(83,873796743799586950),(84,124804368777350),(85,14315123789751604543522),(86,873791246241448070),(87,873793445264703622),(88,873797843311214726),(95,107214464712872),(97,17115838850114959986196219847254360074),(99,9297735509640206573624),(104,778304),(105,100066833784966),(106,8375371309099063795786),(122,102266259734699),(123,95669055742090),(124,102266125508746),(125,102266259726474),(134,8744666513181148037259),(140,16107577518),(141,6789226075725338370219),(158,35667370430758769427669039),(165,101717040857265),(166,1026937277300465858),(179,837769598330101906),(180,1089971177462849682),(181,1089973376486105234),(193,35667554709024130099240998),(195,113813011087535),(214,968375636455678015),(215,427877702486581265),(222,38690090848701209583083568),(226,118210855911559),(245,16912982202),(246,621512700768937932344320868486),(251,12214329403),(260,2028466290842674116885172300431366),(266,136355885326525),(284,113263121064070),(285,71938982410396519087276226),(286,117661570228358),(294,819751349247926335),(295,616559429454409285373102907451),(298,95663820357678),(300,136903627784342),(302,13826097355),(303,13691871370),(304,13826089098),(317,8412683685344585539734),(318,132505044336838),(319,36876480744837930874830890),(321,13893132383),(322,968391031765778567),(324,136351858458797),(344,1121521666105114818),(346,1085492868750647490),(352,133055269994707),(353,117661972979858),(354,133055135768722),(355,133055269986450),(375,74962293218737005824442568),(408,1099011915781783730),(423,131957033337000),(424,136355079848104),(425,1117024664621293736),(426,174245343525700793161629064354865668120658),(437,138554573168812),(438,131957301805228),(439,76171219038349435975999696),(456,616559429454413793371380768827),(457,616559428347356908882406244400),(459,4722875446807511826479),(472,36876591452328371157786674),(496,75567014414489848808702132),(497,1117027414004367540),(498,1135041812513849524),(499,1135043461982617780),(511,1103448436743397464),(541,918844286824349742),(584,14351864145614343323654),(585,8781614063219014484102),(586,80273610948710),(587,136353267253343),(588,927821796849270879),(591,227),(592,11677868081),(596,562985691509096496),(603,131953072807985),(608,80273610948632),(624,80273610948636),(640,133604085973038),(641,819735405792378934),(642,837749804301860922),(643,963850593868234847),(644,136355079839911),(645,927821796849270862),(647,963869287847886934),(648,80273610948698),(649,1089951383434608754),(651,80273610948714),(652,1080944184179867760),(654,1116972981198831736),(655,136355885244595),(656,1135006073687965820),(711,132505044336775),(766,13825351791),(767,1026942225639678146),(768,1071970524325290126),(769,4464621033075656900678),(770,5071206589102670872947441657372742),(771,16107552879),(772,4722659250934043238417),(773,292188609947429303470743019567),(774,4722875425365827190801),(775,9187505488733436240066),(776,12215238719),(777,544987786076618777),(778,968376186882678847),(779,6752310067380087865478),(780,544971292731129894),(781,6161744005855139651682),(782,14362075223),(783,8781623074816718921863),(784,1026938926433427591),(785,589328375478400849638631948430),(786,101717040849064),(787,9335174031210079281335),(788,4722875425365827190831),(789,12483674175),(790,1523835),(791,102266795728959),(792,16644751479),(793,16107036779),(794,16644489335),(795,136351656640631),(796,33249407921889691860066318),(797,102266258858047),(798,8965991420966902775942),(799,118209782169742),(800,7896143326083057836171),(801,626472622171621151705392586952),(802,1135043461982617785),(803,1130536013192077488),(804,118211527385238),(805,9187577558973133029576),(806,38690090871220856651710520),(807,4612231016111619637304),(808,8892357580805304279174),(809,837771247731761298),(810,1139548161054187691),(811,1085498367919587535),(813,963850593868234838),(814,819733752497750062),(815,9297816617319285096494),(816,6715272446999947296814),(817,576496490458341424),(818,138550948356154),(819,138552827412575),(820,1134987379708313724),(821,80273610948672),(822,1139536064882999490),(823,78621121822766),(824,9187564047075276095689),(825,139105000005818),(826,16778911919),(827,131396874534958),(828,824256600021844102),(829,116562258935872),(830,117659958763574),(831,15369683039),(832,139105000005852),(833,1117005969500332110),(834,1117010367546572857),(835,9187573042176412975271),(836,131955691233486),(837,139105000005820),(838,1139547611231617208),(839,16980492475),(840,1126033512875180210),(841,137455262802098),(842,9224214307851964899467),(843,80273946034240),(844,78624410157102),(845,7932924192900087103622),(846,102814740168794),(847,96217603424395),(848,102816082477195),(849,14430003350),(850,1135039056150757441),(851,100065155334207),(852,1139547609419415733),(853,113811198787734),(854,136351656632384),(855,1139547611231699122),(856,16644055165),(857,9335174030109896622264),(858,1117010363989803073),(859,1135022013384884302),(860,1139547611231748312),(861,16644055153),(862,117661167575174),(863,16107724911),(864,68723772203067),(865,118761216123083),(866,133047752777811),(867,138542827675707),(868,1085486821168242889),(869,102261427019837),(870,8781492448434473517195),(871,1130506316646342720),(872,1135002767971557422),(873,783706608773414958),(874,15369617503),(875,137455262802130),(876,8781492448984833310859),(877,932347939015483531),(878,8892402627796627202221),(879,972895731307430035),(880,95668787273862),(881,74962293218737005824180392),(882,16107036775),(883,133055269232743),(884,16711983288),(885,842274297670189203),(886,1085498366644265136),(887,35666521704868450446655513),(888,4722929499351238246456),(889,562985691710423069),(890,9039481123398356762680),(891,38690090871222504845148185),(892,5132068675008039981027970424373453),(893,102264984387719),(894,101716705263788),(895,427891446985981999),(896,38690238463189494776291420),(897,6604483882421530288226),(898,5071204103247183447985966744797240),(899,138554371571884),(900,37783396483988588099002448),(901,8744306190573187448874),(902,1126002723596443802),(903,38689795484596856280178713),(904,6161744005855072501830),(905,33247858395380902516629518),(906,32342270848831749764554766),(907,4722929494952654897212),(908,8781587041617827709063),(909,36574359866791184122036249),(910,292184981509560804576304766998),(911,102266461053066),(912,589312355476981717459817447484),(913,851250702679785528),(914,797207507151339576),(915,9187564045973885411529),(916,136343804387383),(917,36876480744837932821069866),(918,9150422825756194070571),(919,35667111987164711735386134),(920,37783396492984789552783385),(921,8892357580805304344770),(922,36876296263881448235851818),(923,1126033512673812693),(924,4722911454162846146608),(925,116010759078035),(926,427877702687981597),(927,1117027414004408500),(928,33249260347934903160397838),(929,5571448169104933314598),(930,1139548160517701813),(931,1071960626908471438),(932,1071952929991499918),(933,8892402621749313249456),(934,623997044361407792359927382222),(935,626472622208519147851827871956),(936,1117010361103884343),(937,1085481323139809415),(938,4464539943540130963473),(939,614074481362280254979976519743),(940,9298248997517256466510),(941,132505916866767),(942,113809252540462),(943,619026543492491636319801819192),(944,508958989057720337),(945,131945757810735),(946,4464621029226829250616),(947,9298280542513307254996),(948,38690090871222506590363704),(949,37783101309055213106634781),(950,1026940026482163906),(951,1134969235820077120),(952,1116927895785627673),(953,747680009636225049),(954,119311374540934),(955,972895727348007047),(956,131953543487656),(957,8412683686994054316182),(958,113261912252470),(959,8412710709141305884866),(960,619043166591594869076782170258),(961,118211393167510),(962,118211594215559),(963,4722929494952654798896),(964,13825204248),(965,8412710712439907877058),(966,8412710711340798976150),(967,114363102478511),(968,1094478076094660755),(969,8892402618450711232713),(970,936862535503896711),(971,972895728220422279),(972,118761685573767),(973,103916332548273),(974,1094477526070509718),(975,1126034609567867050),(976,34760417766588171598618703),(977,68916704768357243050016915),(978,32342566113845914806902847),(979,14362984543),(980,38690090848701209247350832),(981,1094477526070542490),(982,9039481125597648486460),(983,76473782579687914410311897),(984,4612109407376003186762),(985,136904768626872),(986,117653516017691),(987,52231164854320),(988,1076455973688188977),(989,508963937799643153),(990,117659421892654),(991,14362075160),(992,38690238463185095252992029),(993,1089987672217673902),(994,1121530462131003561),(995,131955757547615),(996,1126033512673747122),(997,576496490391142429),(998,136905573990569),(999,131949650641003),(1000,1094498968359362743),(1001,38690090857708407898202174),(1002,36876480672772091640733722),(1003,4888650044064862661540323073261762),(1004,544971293200973880),(1005,16309403835),(1006,1139544862452711644),(1007,932341341543014542),(1008,1071971074416271499),(1009,38690127764698557099524143),(1010,427877702687916061),(1011,38690127778218153685532734),(1012,36876185524866361928048666),(1013,9224471048769685119159),(1014,9298280526019022127305),(1015,5571448186699267104838),(1016,97318457368710),(1017,35667112131297494145032214),(1018,113809789468811),(1019,9187577559523492823249),(1020,38690238445171796456726590),(1021,76473782579687914410311892),(1022,32342566127358913182040143),(1023,75264524678133266622603473),(1024,36876185524866912287866959),(1025,118761685926023),(1026,1071971074416656519),(1027,1135041812513890484),(1028,76168746647630582131392558),(1029,7969961829224957935810),(1030,109413756493959),(1031,38689980141206372327481406),(1032,9187577558973133021384),(1033,136903963369680),(1034,102266258841646),(1035,1089975025887764626),(1036,76171477324280667164786862),(1037,828762948696916136),(1038,5050924178592399061688015171944598),(1039,8781614063769106317451),(1040,15906570445),(1041,9335178535360402260172),(1042,9187577559523492856024),(1043,2596457950851410662291953634893841),(1044,950360688727310483),(1045,968389380350886038),(1046,5719040153687721467986),(1047,1139547611231781084),(1048,6899906537966760255622),(1049,576529476142719024),(1051,623997044361407790157951041703),(1052,623997346814237133501460283602),(1053,1121523863249158325),(1054,38690127728674708889518135),(1055,9187446938089788342466),(1056,37783433399996382318174270),(1057,1071971074416672966),(1058,35667370430758769427931215),(1059,3468402267055859392541),(1060,7933059333878284091586),(1061,1094473127419191359),(1062,968369587530244159),(1063,9335174031210750689494),(1064,139104530301141),(1065,9298244511517264969932),(1066,9335178535360402260177),(1067,5132068675008003042503825859084482),(1068,544971293200973849),(1069,7932942225442417565830),(1070,138551150149803),(1071,42041886283448312476192938104110588078),(1072,8929061902373466046630),(1073,534855082416361340200658010191),(1074,4722659250933976137753),(1075,824256599686299783),(1076,4612194984014522081328),(1077,16980533486),(1078,4243174525901812154442),(1079,38689980177242316977455166),(1080,6309335972843594014818),(1081,824256598411174023),(1082,9187577559523627040977),(1083,623996742093050391155594322120),(1084,623996742093050391155594330312),(1085,68915929865480813025755282),(1086,4243174525901812195402),(1087,828762948696940718),(1088,837771247530205330),(1089,626473226745233948058249240780),(1090,38689980154724318236598334),(1091,9224214307853307166858),(1092,34156213111191290666688526),(1093,113261375381550),(1094,6604483882421530288210),(1095,968389378673074311),(1096,124806851911818),(1097,119311374639255),(1098,9224471048769685340372),(1099,4722929468561355571229),(1100,596759038729620384823781081144),(1101,38690127778218153081290807),(1102,810743601982406702),(1103,1126033509451735123),(1104,9335174027911947329752),(1105,133603012305043),(1106,100615380738099),(1107,38689980154724318236360763),(1108,626473226449982394656121929784),(1109,36876591452328371157786706),(1110,35667554853156912508887110),(1111,16779190479),(1112,950366185211486346),(1113,9187564044322335940742),(1114,37782879889577884168896591),(1115,292188609947429304022713688143),(1116,3468402267056396263453),(1117,35667259750294327170621519),(1118,563002184586166301),(1119,71938982410396519154385035),(1120,71938982410396519221518536),(1121,71938982410396519221493954),(1122,38690238463189493366661149),(1123,38690238458685343916367901),(1124,824254399454986286),(1125,63775338472162517446254671),(1126,71938244396500788295458962),(1127,7785075489943191248970),(1128,1089989871509602502),(1129,9039454100151123853394),(1130,626473226745130303683765452856),(1131,968374537145401478),(1132,38689980177243966513332286),(1133,33249260492067685570043918),(1134,38689869474257676955795515),(1135,4464621024826768957457),(1137,1085498367919333575),(1138,1139544311555875029),(1139,3948026620171965292614),(1140,9335178534809706602674),(1141,76473782304933148607332490),(1142,833236304170303548),(1143,75566792792319196128297106),(1144,68916704772860842610278535),(1145,828762947153215635),(1146,71939093117883109200183490),(1147,1089989871509577929),(1148,1094477526137757862),(1149,76471531802160004332847150),(1150,8855220852088854003768),(1151,118761685827719),(1152,972895730502123655),(1153,9335178535360469369037),(1154,8929061901822569136274),(1155,75264524651118265860980930),(1156,9187505488733838868674),(1157,76171514204269013838307544),(1158,76171514204273961640591561),(1159,1139547610493149365),(1160,9335178538107838881973),(1161,75566792796825545340256426),(1162,842273746773524627),(1163,1121529912375042229),(1164,1103514964445528253),(1165,1121523865061089449),(1166,97318457401512),(1167,117109666349102),(1168,136903627743435),(1169,623997044361407790160098787528),(1170,9335178535359059960011),(1171,9335178535360200933549),(1172,9224466514930870706330),(1173,9224493566766748229813),(1174,9335178535360469106861),(1175,8965959894120512471208),(1176,35667554925223303713710150),(1177,972895730904776839),(1178,9335174029560946294997),(1179,76473745672681269380055234),(1180,9224218816399394660499),(1181,1089989871509561545),(1182,8781587041621250498699),(1183,4722929499351238279228),(1184,8412710712439840768194),(1185,1094493471136735379),(1186,9298244511517264969931),(1187,623997044324460250020454170818),(1188,1071971074416656523),(1189,1071971074416681099),(1190,1094493471136465043),(1191,8781618567368733720777),(1192,851282596369686674),(1193,9224466514379973804179),(1194,138554640031945),(1195,6604483882421463040082),(1196,133055471313042),(1197,76473782579687914745856205),(1198,100063813263414),(1199,131957301878956),(1200,4243174525351855054870),(1201,74961296599098386415337534),(1202,9224218816400803971211),(1203,9150404751430072582169),(1204,873792346357121158),(1205,8154384218563153469494),(1206,589328375404591348195609657479),(1207,1126002723327918234),(1208,819754099772031039),(1209,1126033512673779925),(1210,8892402596458196713614),(1211,968373985577353270),(1212,119311374639250),(1213,131953610055734),(1214,71938724038868302507917446),(1215,9335178535359059763379),(1216,8781487944834846146698),(1217,9003105606938620502163),(1218,1139540462862303419),(1219,12214722614),(1220,1071971074416623791),(1221,8781582535822331199626),(1222,842273196279382070),(1223,1135040155125456912),(1224,128105319817350),(1225,9224493566767821971637),(1226,75564800543957036742049947),(1227,1126003273486385299),(1228,8892402629995650326701),(1229,614091106047857519068523897032),(1230,36876185524866912287842330),(1231,36876296268389996135145519),(1232,7969961822627082592394),(1233,36876296263881447094837295),(1234,9150670557827808223405),(1235,3505174138220317974545),(1236,4722659250934311739417),(1237,3505174140419878133785),(1238,138551150141612),(1239,138551150141617),(1240,3505174138220519301142),(1241,8929192521607073153170),(1242,8929192519404828639367),(1243,873796744135131270),(1244,589322027474014614681579274374),(1245,75566829861463123251609746),(1246,8781582533072008626314),(1247,35667554925223303646330918),(1248,968389382431228047),(1249,968389382431228038),(1250,619043166554678857431788961931),(1251,4722929494949836054545),(1252,8597124086889448800398),(1253,6161743979463571816470),(1254,71938244391981243870298246),(1255,13893132463),(1256,8781483445084180832426),(1257,62871780391758581818548358),(1259,118207634554970),(1260,837752003862053002),(1261,4722659249284171669521),(1262,73146875099734884410867846),(1263,9261233907786281304210),(1264,35667370430758767548620847),(1265,35667554925223303713710118),(1266,130857253339248),(1267,72846562344928217042329750),(1268,128107534688406),(1269,1121530462130905270),(1270,36876185380734129878220847),(1271,73146875099734884410867855),(1272,76473782584188215301472473),(1273,1071974922707345558),(1274,963870935705796694),(1275,117659959222411),(1276,7896030706951422820438),(1277,427877702755115056),(1278,873799495061913738),(1279,4612230989720588845085),(1280,963839045505916989),(1281,9298244494472955633806),(1282,8892294528761119432838),(1283,8929034874177625145458),(1284,1139544861982818491),(1285,4722659250934311673873),(1286,529901208594638112773968584838),(1287,9335178522163913654445),(1288,963870935705796703),(1289,1135040155125456986),(1290,14832722058),(1291,12483739711),(1292,6899906536318566621334),(1293,589315982734204546948254580878),(1294,128107467563142),(1295,8412526040113757700186),(1296,55012618834602977764950150),(1297,71939498793112749145948328),(1298,8412553066109837049914),(1299,619041957887140688030858600621),(1300,36876591452328370083913778),(1301,133055739748498),(1303,38690238422652148850892829),(1304,9298239912248783364125),(1305,98967590600768),(1306,2776776283681671356561254510998185096199495709),(1307,76171551124784806201073842),(1308,96217066496064),(1309,1085464278964977830),(1310,9298244511517264707756),(1311,58829174300736),(1312,824250001677009043),(1314,544999332492337208),(1316,113810729132175),(1317,102814740168768),(1318,117655462371392),(1319,117653046353984),(1320,1126002723596443818),(1321,1071958427885191337),(1322,3948013102775342194702),(1323,9224389948234747502656),(1324,32342566113845914739662862),(1325,626473226671194738295756398762),(1326,121510397894802),(1327,32342566127356713689014336),(1328,7895670378295074488383),(1329,118209245298823),(1330,75566645218362758362513550),(1331,833262149740863630),(1332,6752310067930112114831),(1333,977399329055998120),(1334,72846562326920965626806448),(1335,616567590367923111554600009932),(1336,75869098281926817935229114),(1337,8818512056613516525702),(1338,8966086007002491936902),(1339,963870387493060671),(1340,96217066496016),(1341,136903627686038),(1342,599227965676834873488121708690),(1343,810743601982406719),(1344,12214329360),(1345,137450698924175),(1346,9187577545776107536564),(1347,968374534997622918),(1348,12214681663),(1349,64986662584710300389392447),(1350,9335178538109382787260),(1351,7969961827025531617414),(1352,824256600088952967),(1353,73147945137009541317279878),(1354,932353986262057098),(1355,8929192488068478787719),(1356,8781492448434473623694),(1357,76473782561672416456048812),(1358,9335178535360401997996),(1359,12214648895),(1360,12214329372),(1361,12214550591),(1362,138550679928895),(1363,9224214307853374275727),(1364,16913244361),(1365,1071953480082710663),(1366,9187577558973132767399),(1367,71937949248595609076981926),(1368,1071958978312134825),(1369,9187564045973885362352),(1370,38690090857708407696777278),(1371,74962293209714411527602344),(1372,8892357585203820658882),(1373,4243246590093725286470),(1374,113263121064083),(1375,73147982048515389874880712),(1377,1085495067505451184),(1378,1116994968142667834),(1379,8855378519866314449039),(1380,9150242661980829327447),(1382,7158165463545855164550),(1383,1089987120784113843),(1384,134704335896755),(1385,510066963556007432027128725542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f21efc1f11461 0xf7c0a283a506be 0x11c4234858503be 0x19ea1efc3cb03e2) (w 0x15f42bb82970f4a 0xf7c22283db0656 0x7c42bd85750816 0x61c2b946598906)) (q (w 0x15f44f18580906b 0x7c423d84770862 0x91c153834e91c3 0x287456980590526) (w 0x11dc32c8411068a 0x13a42c1857508f6 0x19660f8857b0182 0x15f42bf829d14bd))) (q (q (w 0x15ec32c83890cee 0x69c519824f019e 0x160c25383910352 0x11f417b857505f2) (w 0x7c426481f703f2 0x19dc3f4857c849f 0x53c3ad823893ab 0x5ac16280b9043e)) (q (w 0x120c46683bd1456 0xdc045857713aa 0x33c51c869b0c7e 0x664157806b0192) (w 0x185417982f1032e 0xbdc2b8824f010a 0x7c423e84710366 0xd02127c1f703f2)))) (q (q (q (w 0x95c2f746158182 0x28b634d865a93ab 0x28c617682431015 0x4ba521c49f0791) (w 0x93c3154a478066 0x1444e9424f8366 0x291e523813293a7 0x297e06f80db0265)) (q (w 0x3cc04f807d1399 0x28b2560c1351532 0x21431f80930122 0x28744e482929597) (w 0x280e10e8a029393 0x3cc056807d013d 0x2b2c4be80d3039a 0x16424184371582))) (q (q (w 0x41c22f89cf0716 0xb3c0a782b90e8e 0xa7c193814d0ef6 0xe2c4e782db054e) (w 0x97c30041cd80b2 0xd2c51e4ac1843a 0x123c0a1839495a7 0x2b5e121841695ab)) (q (w 0x10c45464ad985da 0x1bae03d86ea951b 0x26fa36cc04d0db1 0x11dc1a14adb845a) (w 0x7cc2a2434388f6 0x11f423887e895bb 0x165c159859315bf 0x273c2c3898d0fa2))))) (q (q (q (q (w 0x2a432d81f30422 0x2445258a8b0146 0x2a2e04580930d3a 0x11dc4df4ae1813e) (w 0x273c2854ae388f6 0xe2c56e4ae58146 0x26da56ec1110cee 0x2b9e0e981d501e6)) (q (w 0x2ba62a381f30ae9 0x187231cc37f0c71 0x844458461d85b6 0x224e17388929163) (w 0x28aa48cc2d71231 0x10cc4884a2b80d2 0x27d604289f49223 0x1dfa4a0c20f1281))) (q (q (w 0x1224419477f8422 0x1e1e24387869067 0x21ea4a9c43512a5 0x10d44c9487b8022) (w 0xa9615287269327 0x1c5a393c485127d 0xc744b04717890e 0x9361268610927f)) (q (w 0x1ff24b0c0871521 0x91447b47fd863e 0x1e8618f87a091ef 0x22b2486c2211219) (w 0x9143644aeb87e6 0x27e631f89f88d93 0x2b624cfc42d133d 0x1b5c41c4ad98606)))) (q (q (q (w 0x1bc624286f09073 0x24d23e0c4230f81 0xe2c4be4935844e 0x274e00189d292fb) (w 0x1c3a4e3c48f138d 0x1ba4556470f83e6 0x2b4e0598ad2955b 0x10fa463c485118d)) (q (w 0xc741884aed8912 0x2bc618e830a95df 0x2192579c1f50229 0x244b6486583e6) (w 0x28605080c292db 0x28ba061c3890905 0xdf455a4a2f891e 0x2bde19082dc95eb))) (q (q (w 0x26e2441c4311105 0x7d431449b98716 0x27261c589c88c53 0xe4a44cc48d1131) (w 0xe1c3c94393890e 0x21ee05f887a8f27 0x24ea575c31d15d5 0xdfc4cf4af98606)) (q (w 0x269605d89a4933f 0x1c3a4e2c00b1389 0xdf439a470f891e 0x203e18f880e95f7) (w 0x26f2456c31d1159 0xfc44374afd80b2 0x21f618e887c90df 0x29ba314c48f0c51)))))) (q (q (q (q (q (w 0x1f7c4e44a6f8602 0x23661f988d89393 0x97a1b6c10106d9 0x158c5124aff8072) (w 0x1f241f383c0944b 0x223e00c888e87cf 0x2bb2580c0cf1209 0xdd43014b0383c6)) (q (w 0x1bee00186fa8c07 0x8c4c84b05813e 0x2c2608080f8960f 0x1e3c0988b0b8076) (w 0x291c5844b0d80b2 0x8743834b09825e 0x3c009866a961f 0x30447084829623))) (q (q (w 0xea41a281f10af6 0xe2414b83a71612 0x5f2470c1b30c56 0xd44038840903d6) (w 0x88c410818f0322 0x1c1c519809f043a 0x1340988101006e 0x1c658480c90016)) (q (w 0x55c1a881a7032d 0x5f63838a33043a 0xac44d086590721 0x15e41a8823907fa) (w 0x18ac0678b110192 0xe460fb81f10366 0x13a42c081df0e4d 0x160c0d883131146)))) (q (q (q (w 0x87c12583491572 0x5f405c83670722 0x2c44038866b00f6 0x2c3458480c9019e) (w 0xa5c0fb83a9074e 0x6cc31583890af2 0x1c60f888e10b0a 0x1642b987a10aed)) (q (w 0xd1419f417d813e 0x15ec23d84770723 0x3042be832f074a 0x23862bd83890266) (w 0x2c361e28069013d 0x58c0d883a50816 0x1602589c07b1146 0x2e40808b1311c2))) (q (q (w 0x4c406480f9093e 0x18ac1c481f10266 0x23860fb800b0366 0x11f423d88db0af5) (w 0x1642b9804500e2 0x7c40d9862b11c2 0x27c02c89c280e3 0xa40cb806b00ce)) (q (w 0x1403d80710aea 0x6cc31581f703e2 0x8b43f7809e80e3 0x15ec127847d08ee) (w 0x19ac01b863f0aea 0xe240988133019e 0x18ac0388a3903ee 0x61a470c1f10366))))) (q (q (q (q (w 0x15ca502c78f140a 0xec31f8a0511c2 0x4c4067866b006e 0xe240388a390266) (w 0x7dc0f881b30c56 0x11f423b82e080e3 0x2c4e0b7819691c3 0x65c34d806b1385)) (q (w 0xcdc1d24b158052 0x8b457b4b17866a 0x16b411685e695ef 0x2c6e00c81989633) (w 0x15d2587cb0f06a1 0xa42bd88db91b6 0xf540778a32963b 0x3240678aad0cd6))) (q (q (w 0x228c51c81330262 0x18ac1ef84e8963f 0xf221efc1f10366 0xf7c5194b2180d2) (w 0x102c1e881a9034e 0x1c40d9862b163e 0x22221efc1f703e2 0x1642b984a7045a)) (q (w 0x58c0cd4889808a 0x4cc51c8b2380f6 0x11f423d8888964b 0x22260d9862b03e2) (w 0x3bc24f8b0d0cd5 0x63c1ef88890262 0x6a42ba8a330316 0x15fc58f8029034e)))) (q (q (q (w 0x2c942bd80cf00e2 0x7c40fb81b30c56 0x11ec58e819687bf 0x28e403d804508fa) (w 0x15cc253829d03ee 0x7c40d9862b00b2 0x15d4444857a961b 0x15ec4e08a609113)) (q (w 0x15cc253829d00f6 0x2c3403581f700b2 0x6cc3158a390afe 0x15f2586c07103e2) (w 0x22c2bb82b315be 0x8b43f781f1013e 0x1604127847d08ee 0x7c4586857b07be))) (q (q (w 0x18fc01b8b1487bf 0x9c41ef8575010a 0x4cc067813103e2 0x6cc31581f7161a) (w 0x2c7656086bc87bf 0x65c0d68b1f95fa 0x27c01b866b00ce 0x6cc31581f7019e)) (q (w 0xec24941ad83e2 0x6b403d80850cd6 0x4c40f883df0ae6 0x7dc5868133019e) (w 0x16020d6c1b30c56 0x7ac2bb83d10f42 0x5f42c041eb8af6 0x5f651c816300ce))))))) (q (q (q (q (q (q (w 0x33c53943df825a 0xa40cb819915a2 0x7dc12781eb0aea 0x7e433b81b30c56) (w 0x6620f5c1ad03e2 0xacc56f4b0d955a 0xf0404585810aee 0x7dc095818b013e)) (q (w 0x15d42be849f0902 0x19dc0d9862b0052 0x66a592c1f103f2 0x28cc07f8b2507be) (w 0xa40d381a90aea 0x1c412781eb161a 0x6cc315857b03ee 0x5aa0f5c1f1035a))) (q (q (w 0x5f404f80670c0a 0x2c942ba819b045a 0x11dc5868029034e 0x12040fb824f08fa) (w 0x127c0fc867700e2 0x6b40d9862b0af6 0x11c40dd43df83e2 0x5ac54685850d82)) (q (w 0x22c03380e50202 0x28cc0be809f025a 0x69c0d481510aea 0x93c0cc819b0052) (w 0x6cc315857b03ee 0x13a20ddc1eb03e2 0x5c443d8067146a 0x7dc06780c90af2)))) (q (q (q (w 0x7ae0f881b30c56 0x15d43d08a5715dd 0x95c0f581970052 0x4ac04f808b0aee) (w 0x93c23883df0376 0x7e433b848103ee 0x18ac2be857b093e 0x6ee0f881ad0366)) (q (w 0x11ec139829d094d 0x15d20f5c22d08fa 0x9ce03a80850fe6 0x6b433b857b0376) (w 0x93c0fc847d08ee 0x19da0d6c1f703e2 0x7c42be81f9147e 0xabc1ff83be8377))) (q (q (w 0x15dc3d08aef0b02 0x160c12784710116 0x19dc2bd849f0902 0x6ee0dd81f103f2) (w 0x93c23e84770fdd 0x7e433b857b045a 0x5f40cd43df83e2 0x6ec1ef809f0256)) (q (w 0x18ac2bd81f7049e 0x15da0bec1f10366 0x29cc04582af0fd2 0x66409580cf013e) (w 0x5f42ba8029010a 0x11f423886770afa 0x6cc31581f703f2 0x2c44053417d83e2))))) (q (q (q (q (w 0x4cc09880cf006e 0x15ea0ddc0671472 0x11a40cb819d0c9a 0x6ec2c1824f08ee) (w 0x6b4038857f02fa 0x7c40fb81b30c56 0xffe1298aee8377 0x19ac302c0371199)) (q (w 0x6ec040807b1622 0x5f40d9862b03ee 0x6b403881f10afe 0x8ac11688348377) (w 0x4c401d857b11c2 0x1ec2ba8a390cd6 0x93c03a8081010a 0x5f40d9862b03ee))) (q (q (w 0x6b403881f10afe 0x6b60dd809f02fb 0x11ec2bd8b1511b5 0x15cc14e81f708fa) (w 0x7c40d9862b0d56 0x114029804d094e 0x18ac0dd817d035a 0x1c40f881b30afe)) (q (w 0x5f603d80a480e3 0x6b623b84690c99 0x6ee23e84770fe5 0xa54300863f0d79) (w 0x270a326c03b006e 0x1fbe06780851366 0x1fbc11c821f0589 0xb34156832a8fdf)))) (q (q (q (w 0x1d4a3f9c21f0446 0x127c44a475380aa 0x7e40f88526906b 0x27f406780a291b7) (w 0x6cc04087569367 0x2044e6475783ee 0xff432c4a3580f6 0x1af405c82410362)) (q (w 0x66c06c8029029e 0x2540028067032e 0x273c4c48a350d56 0xa7433b857300b2) (w 0x7c40fc81b3094e 0xe3c46d807103ee 0x23842ba4659852e 0x8ac355863f00ea))) (q (q (w 0x19dc2b989890fc2 0x93c0fc84a7053a 0x13414b81f703e2 0x2bba32cc65911b6) (w 0x15c38c4a3f8566 0x444e64a578716 0x33c0408192964b 0x34008851c964f)) (q (w 0x1612594c5db000e 0x2cb62be8b2b8f0e 0x33c0408905151a 0x4dc0fb81b30cd6) (w 0x1c408381030cb2 0x4d2597c1f111b6 0x7dc04f818f07be 0x7c4014857511b6)))))) (q (q (q (q (q (w 0xacc56f857287bf 0xe42bb84930afa 0x2cbc00183df0116 0x28e407e80290aea) (w 0x40c546858111b6 0x7dc0d38a33020e 0x2cb40f8807101ba 0x7c40388659026e)) (q (w 0x15f4546876e87bf 0x6cc1ef8121120a 0x28cc083810311b6 0x7c406e81f7034e) (w 0x4dc23d8659072a 0x19da1efc46900e2 0xf7c0c7813514c2 0x236c0fc8a390af6))) (q (q (w 0x28cc07e80290cb2 0x7c406e81f7034e 0x290404f43df80e2 0x48e03d81230242) (w 0x260401481f11111 0xf7c09181b30016 0x1dbe46d81f700e2 0x22262be86590ff9)) (q (w 0x2c7c2b94a4183e2 0x47c2bd85771482 0x1400581230ede 0xa42c1857507be) (w 0x236c03881f703e2 0xf7e03d88f28247 0x1644d98a350d56 0x7343f0476f939e)))) (q (q (q (w 0x19343ef80850c7e 0x7363b780590006 0x210c45f8241082d 0x124c4e4825b0f66) (w 0x1dbc001864d039a 0x7e433b857300b2 0x15e446d807103ee 0x2b4455641cd83e2)) (q (w 0x65c0cc80cf1386 0x236c0fb81b3010a 0x22242ba41f9871e 0x15dc0e6827103f2) (w 0x160c0f8857b03e2 0x1a8a091c12303e2 0x736004865b13ea 0x15ea0fcc49f0789))) (q (q (w 0x7c423d84690f52 0x48c32c8071026e 0x16ec1e685be8247 0x1d5c03d80b08c9b) (w 0x27f40b681a70336 0x51c0a28a3303ee 0x1c446d81230afe 0x10c4474465983e2)) (q (w 0x8b412788e08eaf 0x15ec0fb863f0aea 0x1d404f47a983e2 0x28142b987a98f52) (w 0x18fc091857f11b6 0x15fa3d9c1f103ee 0x222609181f1054e 0x1d5c44489550c81))))) (q (q (q (q (w 0x5145198ae30b02 0x236c091857f028e 0x2622470c1f100e2 0x15cc470822b054e) (w 0x4d406081910f52 0x28d401d857d093e 0x7dc31f87b3013e 0x236c091857f0af6)) (q (w 0x65a3d4c1f11622 0x55c58f87b38052 0x22243f089cd146a 0x51451981f70ae6) (w 0x236c091857f028e 0x1ea40f88b1100e2 0x228c0bb81f89113 0x11dc45648e182ae))) (q (q (w 0x1a447048ad849e 0x15dc11688ad0b02 0x7dc4e68b150aea 0x51c0a28a330af6) (w 0x1c446d81230afe 0x9c43d481f11622 0xabc57748e19112 0x15f424f8257078a)) (q (w 0x65c3d981770aea 0x28cc0fb847102b2 0x48c2bf8147028a 0x23a60f8807111b6) (w 0x236c0fb87ef058d 0x22b611688ac8fdf 0x1fbc45689c30ae9 0x4d42bb88e90b02)))) (q (q (q (w 0x236c470800b006e 0x1ea404581f10af6 0x2224139888904e2 0x7dc127847d08ee) (w 0x66a127c1f10af6 0x28e408f807b02ae 0x51451981f7049e 0x236c091857f028e)) (q (w 0x1962038c1f100e2 0x1c40018009019e 0x15fa038c8db03ee 0x1c41c4812303e2) (w 0xb3c178407191b6 0x7c612b835a8247 0x1c9a0fbc3890d1d 0x10d40e8424f862a))) (q (q (w 0x19660b08a3684e7 0x1ea61b283e11259 0x6ea3f7c3cb1489 0x35c47c488985f2) (w 0x10408748ad925e 0x4b40c581d091b7 0x2a2470c1310902 0xccc003800d0022)) (q (w 0x23ce0aa887a91d3 0x16a2497c0110145 0xed2520c4b9053a 0xf342f84a45865e) (w 0x11dc1714a618bea 0xb5c4914ae388fa 0x23d4106828c9623 0x2cb618a871691eb)))))))) (q (q (q (q (q (q (q (w 0x9ca597c1e30e2d 0x7c0cb427382c2 0x65a598c16111f2 0x7e00f80cd11e6) (w 0xf84599c43308b1 0x147c515845a87c3 0x1a8c120878a966b 0xd623c5c2f105ea)) (q (w 0x2cde1b0847b08e2 0x7421acc32f06b1 0xbe449f4b398e06 0x10cc54d8b329677) (w 0xf844af83e29537 0x5dc4afca9b0866 0x2c6e00d8b1a967b 0x9161238245082d))) (q (q (w 0xf9259fc233051d 0x4d25a0c16102aa 0x1840cb4b43819e 0xf825a2c15f039e) (w 0x28f25a3c95f020e 0x1fc0cb4b0f961e 0xc3444f843e9693 0x104c4038416913f)) (q (w 0x121c1e6843c9697 0xb3c4014b4d86c2 0x74a403c80707ca 0x10525a7c43303ca) (w 0x119c5054b518356 0x282e26481e308fa 0x2bfc12f863f13a5 0x130c02c878f04ca)))) (q (q (q (w 0x1efc24d84bf1416 0x67434687289417 0x1e0c04284c50f6e 0x9c41c587b91276) (w 0x2d4e3df82ff0992 0x2d4c149809b05e5 0x137c336823105fe 0x132c26987bf1416)) (q (w 0x1302265c789064e 0x145a505c07b0102 0x174c008800d000e 0x4400380a496a7) (w 0x5cc06c80bf16ab 0x142a5abc19b032e 0x1684008800d000e 0x2d6e03881b896b3))) (q (q (w 0x2d761c1837f0bbd 0x22ea40ac81504a9 0x18e25afc3f1065e 0xcbc4cf4b6180e2) (w 0x2d8e3d08564933f 0x115a5b2c42d0371 0xad25b3c4110646 0x2d9c19c8b6987b6)) (q (w 0x2d9e1d283ab0902 0x10441ed844f1571 0xfe4062818296d7 0x3ec46d418383f6) (w 0x2db602585a891b7 0x2dbe21484250acd 0xd025b8c3f90bc5 0x6121a0c0c507f2))))) (q (q (q (q (w 0x153a0a9c15307ea 0x4c25b9c53f01d2 0xc00d8b7581f2 0x1c24a4b7781a6) (w 0x2de62e7800d0022 0x1792503c011140d 0x6da5bdc555018a 0x56c3ab4b7d80e2)) (q (w 0x2e06169864496ff 0x26ca5c1c0c50e35 0xcd42084b8580f6 0x95c2ef4b878672) (w 0x2e2613b8275045a 0x1d8e3b184a10afd 0x18e42a780c50bbd 0x1a940ff4639822e))) (q (q (w 0xdfc2d24b8b8952 0x17ca5c7c385171b 0x20e25c8c48f091a 0x2e4e10982110436) (w 0x2e5636c86eb1365 0x9da5cbca4713f9 0xa225ccc22d0702 0x10bc18742898172)) (q (w 0x2e7621385ae9737 0x27e25cfc0510261 0x4dc4194a6994d2 0xd3c15483a69743) (w 0x104c20a82b1060e 0x2e9603882009747 0x143a5d3c1dd0912 0x11fa5d4c147028a)))) (q (q (q (w 0x12241004bab80e2 0xd5e12b8356975b 0x2bf25d7c08b0d55 0x4d44be80030046) (w 0xf243e482c29763 0x2ed60cf84ce9767 0x15d42a3855f174e 0x16dc1bd85b4974f)) (q (w 0x2cb60ef8b2c976f 0x26425dcc48d08fd 0x53419549918036 0x2ef61b182b09777) (w 0x7f25dfc34914d9 0x4dc2678bc1833e 0x76c2a380711787 0x2f162ba855f09de))) (q (q (w 0x2e925e3c1430cc5 0x13bc0ed8547176a 0x7a25e4c5750abe 0x2e8c0b989d101fe) (w 0x112c22383a50696 0x116a223c3890186 0xe9a225c43107a2 0x20925b4c45f16d2)) (q (w 0x2da422183630562 0x16e41c484470906 0x16cc246848f0b7a 0x15d45d385bf0b16) (w 0x229a223cbc9178a 0x2372412c5b707f2 0x1f2c27748a786f6 0x4dc2ba855f16d3)))))) (q (q (q (q (q (w 0x13bc0ed8ba49747 0x1a1634285750abe 0x2efc5e2cbc70b71 0x13bc0ed858b0b66) (w 0x16d43d38824978f 0x12b45e383710716 0x2e8c342866d062e 0x157c038858b0b66)) (q (w 0x15d45d385bf0a8e 0x76c5e14685888e 0xc5c1c484ef177e 0x123c2de85b90cda) (w 0x162c2d98685091a 0x16fc2a3855f00e2 0x111e2238575174e 0x2ac21cac3770729))) (q (q (w 0x10b45d546858712 0x2e8e09d8832904b 0x6d25d3c3830b69 0x108c03881130302) (w 0x9b4114411383ba 0x1e9a0c0c3a70dda 0x4e42564bc3870e 0x6d603881b4978f)) (q (w 0x215a5e4c2970f0d 0x10c410f82230e6e 0x2f360ed84ee9797 0xea20c0c2d10301) (w 0x1c40fe4bcf854e 0x2ed45e6852d178e 0x111c2a3855f0aea 0x2ed612b8b9a888f)))) (q (q (q (w 0x143a4b1c07112c5 0x241a5e8c1a70352 0x241e1d383a906ce 0x2f4e0c888930789) (w 0x28ea46ec07111b9 0x11fa5eaca4701f2 0xfa42dd4bd78dce 0x2f6e0ac875697b3)) (q (w 0x22525eec253051d 0x5cc0ca4bcb9796 0x6942674bdf82de 0x77424480710402) (w 0x16fc2de85750abe 0x2f8e5e3883297c3 0x2f4a5f2c7b50abd 0x143c343809f07aa))) (q (q (w 0x13409880ef006e 0x228c5cb89b30192 0x80409b819d093e 0x162c24184371066) (w 0x16fc0ee848900e2 0x111c5f085750abe 0x2e5e5f1852c8d0f 0x16fc2ba855f0d0e)) (q (w 0x229e03888a68d0f 0x157c0388bb708fd 0x16f41f48575091a 0x21ac2af85bb0852) (w 0x229c2da4bd38d0e 0x16dc2af886b0b76 0x1ed40dc4be18d0e 0xd945b347b5979a))))) (q (q (q (q (w 0xd144878ba90a1e 0x3242da832f067e 0x27d219fc58b0182 0x54409a819b009a) (w 0x2f940dc81b701ca 0x21ac2dd833f179a 0x10bc223857500e2 0x1a1c2d785b70abe)) (q (w 0x14b407487b4836f 0x119424785b9036e 0x10bc2db8be108c6 0x15d42af80710b5e) (w 0x2f4435941b797a6 0x16cc1b183650562 0x127c42741b98b16 0x162c2d98bca867f))) (q (q (w 0x32443047b587a2 0x6945e68200909f 0x15d42af8071099e 0x21860db85bd08ce) (w 0xa9c1d3813713f5 0x157c2ba8bcd0372 0x1e9c343844710c2 0x2f342568bc5036e)) (q (w 0x6dc23385750abe 0x1a1e1c48b96836f 0x16dc1b087c109dd 0x16bc34385b90912) (w 0x15d42af85bf036e 0x12341b889628d0f 0x10bc0db85750b7a 0x2f5a430c55f0b5e)))) (q (q (q (w 0x16e43da85b5091e 0x1c43dac389093e 0x16bc21783710902 0x3a439585ba92c7) (w 0x16d42db833f04ae 0x111c1c381b90b3a 0x10bc34381b706e2 0x2da20dcc55f0b5e)) (q (w 0x14b40dc85b9091e 0x15d42af886112c6 0x1ed20dcc687036e 0x14b219fc3710902) (w 0x6e4430833f178e 0x157c03885af085e 0x6e634381b70aea 0x27ea19fc04b15e5))) (q (q (w 0x6e42ba855f179a 0x14b41c587a68d0f 0x1a1c5e185b90276 0x6de2ba81b70372) (w 0x6e627d83cd09fd 0x177a343c1f308fd 0x1712319c6330dca 0x7ba372c41f0842)) (q (w 0x10742e4472b8206 0xfb41f985f68f6b 0x258e09c873890c3 0x75a579c075127d) (w 0x236242ec1d310ba 0x108444f4b6786fe 0xdcc1b08ad4913f 0x1ed621087b495ab))))))) (q (q (q (q (q (q (w 0x17325b4c34d082d 0x4d25cbc5f9084e 0x1ed45cb4bc380ae 0x16841c085ce8f6b) (w 0x2f1616b8b40972f 0x15325e3c9190829 0x2e325e5c3fb07ee 0x13123f1c47f0fc6)) (q (w 0x13224b3c72912ce 0x952394c7290ee2 0x7d426147718fc6 0x345aa47e38992) (w 0xf4444a4b55817e 0x109c21585ea971b 0x2f461158aea979b 0x2f4e2d284250b51))) (q (q (w 0x1692503c5d9140d 0x15f25ebc59f0856 0x4e419f4be1910a 0x15cc02584a697c7) (w 0x1b4c0fa866a97cb 0x14e43d0853297cf 0x17d25f4c52f0a56 0x16ea5f5c4f903c6)) (q (w 0x8b44f04bed883a 0x167c04784ec93c3 0x76c0478b7c97df 0x108e21185cc97e3) (w 0x13f24f8c36313e1 0x17225f9c4e507de 0x2f365e685c5084a 0x2fd600688f3169d)))) (q (q (q (w 0x108a5fbc3db0829 0x1cb42f64423885e 0x2fe600182388e5b 0x16f25fdc1db0939) (w 0x17a2430c86117b2 0x17ba5ecc5f5083e 0x1b9637285cd0856 0x15223e7c7cf0bd1)) (q (w 0x4c24a495d92ba 0x6842d54bfd801e 0xfe42a34bff8a8a 0x178a5e5cbcb0b6a) (w 0x1b9e37385b507e6 0x1462600c0930145 0x300e00680070022 0x194a1dac2b30769))) (q (q (w 0x30161df83c100d6 0x2912603c2b312ad 0x10ac2bb4c0987e6 0x1ab6356847e9817) (w 0x2f421dac32f0769 0x3f45aa4c0d85ee 0xfd41f8854c981f 0x30445b885529823)) (q (w 0x304e31a847e96e3 0x15942b487690ad9 0x172c1f78548982b 0x17b421585ca982f) (w 0x177c21585c29833 0x30760bd83c09837 0x307e29f842d0a9d 0x30862b480e90bd1))))) (q (q (q (q (w 0x1992611c3f10bbd 0xfbc2f944238846 0xfe426a46658aa2 0x4450f44c5898a) (w 0x300e2ea8c02943f 0x287a4cec42b1339 0x69c3544a1f8b82 0x309e1f6850e984b)) (q (w 0x30a62df83f70bcd 0x30ae2bd83f10b01 0x1e72616c87b0d5d 0x8c4e14c2f8032) (w 0x15b2618c19905ea 0x178a619c56507d6 0x17da61ac3e907d6 0x10dc2414c3787e2))) (q (q (w 0x15bc07485ee9873 0x30d461b85e49877 0xfa61f485f2986b 0xfc42f04c378be2) (w 0x16a261fc5f1187b 0x19e2620c5a307e2 0x24ba621c87b000e 0x24be00680bf000e)) (q (w 0xf443468893077d 0xf445564c458862 0x1cfc09183e2988f 0x31261f585ce8247) (w 0x312e2ef83f70b6d 0x16e2626c7170b8d 0x172a627c5e107ee 0x17b2628c5c307d6)))) (q (q (q (w 0x1544ec4c5387d6 0x14124ecc0050006 0xabc45c4c559756 0x12ec02585aa98af) (w 0x2db65b684b898b3 0x255257fc26515fd 0x2143d949558862 0x2b7656e86108f67)) (q (w 0x7323b1c1110ec5 0xb6c56541cd801e 0x1fae21a87ea9597 0x24aa5b2c07116c9) (w 0xc845cc492b886a 0x239e18f88e68643 0x2bea5ccc38b1785 0xe2c57e4afb8856))) (q (q (w 0x6f624581bc95fb 0x27b2304c1f50c11 0x2c5c371442d885a 0x220e18b88828dc7) (w 0x1962475c43311d5 0x21458a4659886a 0x1dbe1c5876e93db 0x1ea2589c1731625)) (q (w 0xb2c3f947a98172 0x1c6e1f7871a8fe7 0x2d5a1f0c43307c1 0x1c45c54b1581fe) (w 0x2e2e10f8bbe96af 0x258a089c4730225 0xe145f1496383ea 0x27861c089e0977f)))))) (q (q (q (q (q (w 0x45245dc3f71175 0x1c431c4bc3870a 0x7fe0fa81fe8c73 0x1ce218ec31d1711) (w 0x2ec483473983e6 0x6260fd8188920f 0x20da0fdc4251811 0x10cc5a348378dd2)) (q (w 0x73600981cc968f 0x54a4c4c38b1311 0xdd40de415380e2 0x267618f899c837b) (w 0x220a216c0710859 0x85c5c5488387ae 0x258e24689629713 0x18e24f0c3f713c1))) (q (q (w 0x123439c463996ba 0x60658b81808e73 0x2c7a5a6c41f1699 0x1eb43254b1f8716) (w 0x5f6040817c8f5b 0x29f25c5c04f014d 0x144184a7d810a 0x30260808b5497c7)) (q (w 0x24462dc49f1765 0x309e6138b2898bb 0x2b3e0cb8acf1861 0x6f21aac41d06a9) (w 0x8441df4c5f86be 0x318e1b081bc98c3 0x13fa2afcac50abd 0xc542734ac5811e)))) (q (q (q (w 0x8b42e14c658ac2 0x31a6170893f18cf 0x31ae2db82f909ad 0x31b627a808f0b85) (w 0x169a637c15f014d 0x17f62fe85e10702 0x31c62da82f909a9 0x31ce2f5837b0bc5)) (q (w 0x31d62f7837b0bcd 0x2f52371cb0f0dc5 0xe2451e86e301b6 0x159c1bd8564961f) (w 0x13d41bd84f697ab 0x170c1bd85c498ef 0x17c420e85f498f3 0x33c0268aca883b))) (q (q (w 0xa40af81991366 0xb6c0e680850f66 0x31f608e829098f7 0x168a427c0b5109d) (w 0xa041954c7f86fa 0x2abe557812e9903 0x267262fcc5f08b9 0x57c5a44c83811e)) (q (w 0x321e0768b54990b 0x2d22644c0c9148d 0x6943144c8b82c6 0x323e03d8914991b) (w 0xf9c47c81270f3d 0x58424f83310cb2 0x1e72093c4351726 0x1462198c1610c2e))))) (q (q (q (q (w 0x14da30bc6eb0d42 0x73a29bc57f03ea 0x79c5fa4c9183b2 0x2732649c43303aa) (w 0x58462d4c95939e 0x302e605857c992f 0x2fd664980f117e9 0x7540e9815f0149)) (q (w 0x32660b08bb29927 0x326e049809109c1 0x3276282842f0a21 0xf0a64fc38b0529) (w 0x127c3e84ca18572 0x329632482389947 0x15f42bb87e90ae5 0x329e3d58c348fd3))) (q (q (w 0x1aaa654c04d0c7d 0x10c45c04cab80f6 0x14725c0c3c9078a 0x16a2656c0910126) (w 0xa840214caf845a 0x24f601d893c8087 0x32c624a837b0a2d 0x15ec2c0886f0af9)) (q (w 0x32d61c487da9967 0x24fc1708caf0bc5 0x2a4e54989c2995f 0x8a265bc6970c7d) (w 0x51c64446438c86 0x58c39d83c89913 0x89413382ee9973 0x32ee421828d043a)))) (q (q (q (w 0x32f611182a10c85 0xe240a380c9025d 0x25964b28c92997f 0x33062bd88ab0af9) (w 0x23aa661c09b1469 0x1ac4144cc5814e 0x331e39d89dc9053 0x2d6a0b8c17112fd)) (q (w 0x293c2b9497f83b6 0x31fe63f85de949f 0x16925f6cbed0b7d 0x31fe63f837b0702) (w 0x124a664c3890cf1 0x1602665c0390062 0x15f42bd8559133e 0x2e065c08b48933f))) (q (q (w 0x2df2590c0671641 0x225a452c201114a 0x225e09d847d08ce 0x2cfa64cc4351931) (w 0xcac3368b3f95fe 0x33360048935029a 0x66c20689250f29 0x7c4fe4795832e)) (q (w 0x116c22e840d06d2 0xc9415887950382 0x1dac2df8ccd0652 0x2424183870f8e) (w 0x13bc06885af0cfe 0x284402a81b70b6e 0x1e5630e87a70006 0x8c492c98b0529))))))))) (q (q (q (q (q (q (q (q (w 0x12040e5898b8336 0x1540db8795199b 0x187400187a71422 0x120c43a88108f2b) (w 0xb140e58813059e 0x1bec3ce819b1456 0xbcc5c38023046a 0x1e54043830105e2)) (q (w 0x1544fc4795800a 0x18743ca80030f4e 0xbcc00e89f890eb 0x187443a80870602) (w 0x276a3cac0030f2a 0x1b1c4fd487588ce 0x15b430984c693b7 0x119c3e584fc93f3))) (q (q (w 0x126c43a84be93f7 0x21d64fc89fb0c26 0x21d429d86130985 0x19645984613896e) (w 0x15c1c5898090eb 0x37464349f9819e 0x1eea643c133026a 0x32f443b4ccf868e)) (q (w 0x1d4c153838704be 0x2446f87c70b1e 0x12b43ca85bd0cfe 0xc3d380d10f7e) (w 0x72c0cd47538c3a 0xbcc15c88f099a3 0x23c6004876d1006 0xa243ab80cd1885)))) (q (q (q (w 0x2cc40b088750f3a 0x154310863f0df6 0x310e3a980870f2a 0x1d4c669c6fb0c7d) (w 0x171c32785cc99ab 0x16b432785a699af 0x168a66bccd7063e 0x335a66cc5c3063e)) (q (w 0x1e2417b801b0ee6 0x334a66bc01d05e6 0xe344358cd710ea 0x125c24f8753010e) (w 0x334a66bccd90f2a 0x335c06780530f3a 0x127c3a980871886 0x26d600289b49887))) (q (q (w 0x21c00289ef19a9 0x1dcc1024cd38ea6 0x119c31f8a7d0f12 0x1e5424b800508fa) (w 0x12dc3a98087136a 0x2a5a3b9ccd301a2 0x299c0034a97800a 0x25841448155038e)) (q (w 0x18fc66a87731366 0x140018c43152e 0x1d4c04387950012 0x26d43f58cd48ee7) (w 0x1dcc19c86d500aa 0x1dce3a98087093e 0x310e2e3831f0b4d 0x1a669c3871975))))) (q (q (q (q (w 0x21d414480cd07b2 0x3354598879d0fd6 0x21d63a980870f2a 0x1ee466bc31f095d) (w 0x14043db8cdb8272 0x2c6c0ce80d1043a 0x6c0cd83bd0906 0x23c424f8875111e)) (q (w 0x21d40298753010e 0x97c2c74875893e 0x223e00182250daa 0x1d663ac831f1425) (w 0x16a42d688c709d9 0x200c59a86ff063e 0x24233876d0876 0x1d6420146ff892e))) (q (q (w 0xeac401836305ee 0x1bfc11182a9058a 0x37465f8025046a 0x70443d80e301c2) (w 0x6740aa81cb038e 0x3444fe819b0512 0x125c31f8cd514fa 0x223c43a89b5152e)) (q (w 0x14001847508ce 0x1d4c04387950012 0x1b1c21644038ee6 0xe2c02c8c948dff) (w 0x1d6607981d68ea7 0x127c03d8c99036d 0xcc40db47738c3a 0x6da3cac4030cea)))) (q (q (q (w 0x1e9c3b98795086a 0xd3448d47738c3a 0x1e561eb8ca0869b 0x20e243ac0350525) (w 0x120a447c14d1026 0xf4c40848f19902 0x2cd604287729427 0x1dea640c66d0655)) (q (w 0x325614f814d0572 0xf1418082fb0c89 0x58c15f89431916 0x58c15f83c89943) (w 0x2ec0f48a9c99ab 0x1dac2b74cdd8cda 0x15a42b084e70ace 0xeec1958cdd13b6))) (q (q (w 0x19e425b82e502b2 0x1e0c351878f051e 0x18fc01c8acb01a2 0x1dcc66a8a2d009e) (w 0x337659a84030c3a 0xc9c19488f105e5 0x27ee4fd856c91e3 0x135436581a503fd)) (q (w 0x15a43f284f883ff 0xd7c4fd81ff037a 0x1dec180832504de 0x140425b86d705e2) (w 0xb4478878f19ba 0x13c31f8acb0072 0x100c2338cd5145a 0x1dcc59a87830c3a)))))) (q (q (q (q (q (w 0x177236bc49f01a2 0x175427985d3145e 0x1f840688c950b82 0x3284516804f0c7e) (w 0x1b5c2408431093e 0x2cd4351861d0806 0x2fec25246d78ee6 0x1a843f2c2010ec2)) (q (w 0x23c623e8467071a 0x125c3c481a50ec9 0x310c66c82f70602 0x27ee36b80d10ee6) (w 0x29bc24b81a511e1 0x310c241832b0996 0x270c15f8a2d0572 0x27a410e80d10c3a))) (q (q (w 0x1b5c4fd82f30472 0x23c659a87730806 0x192411c89fb05e5 0x100c59a877311e2) (w 0x207414448f18dae 0xdc098814f0172 0x65c026869f1562 0x10d41de83b70cf2)) (q (w 0xafc51688f10902 0x2cd436b86d51386 0x1b5e201861d0ee6 0x1dea40ec15f11d5) (w 0x1dee3c180130f46 0x66a3d1c6750e75 0x329417946158c2a 0x9e013825091d7)))) (q (q (q (w 0x24ea478c301170d 0x534640493b85fe 0x83c14649fb926a 0x119c21e4a6f841a) (w 0x1c242ee443d88de 0xbb2384c5d50ba6 0x2b3259ac211041a 0x2b605880ad0362)) (q (w 0x1ef25fdcb2f01a1 0x1f1c33a80d1191a 0x323630e87bf0b7a 0x3234652c433036d) (w 0x28045a64c8d8c3a 0x1b5c2dd87c701a2 0x199c30e85bd0b6e 0xca45064a01991a))) (q (q (w 0x27ea506c2b1060e 0x16fc5fa8a0d069a 0x6dc04984ef0ed6 0x16bc33f840301a2) (w 0x13c2db858b0f8e 0x20c21a6ca010c3a 0x196c0db80911956 0x18741a689f50806)) (q (w 0xa2c033863e869b 0x120c33a82f50cf2 0xa2e04284030f46 0x100c655885b0c25) (w 0x2dd2309c34d01a2 0x1640648289029e 0x19c1ef86790336 0xa2c24086130122))))) (q (q (q (q (w 0xd3404284030d36 0x192c16789228517 0xc045c382f113f6 0x18740e680850516) (w 0xa2e36b834d1276 0xb1408382cf14e1 0x2334178814f0206 0xe2c19483270906)) (q (w 0xdc4ee878f0fbe 0x13c31f8acb0072 0x2140e6828b0016 0x187436b8403069a) (w 0x11f423387e48517 0x248a1efc433069b 0x184e180874d13d2 0x6c40b981cf0699))) (q (q (w 0x34424183df0c26 0x18fc09580c9024a 0x20a4034819b033a 0x2a4c15d806b0e76) (w 0x1e9c62180851386 0x100c36b828b0daa 0x190a1efc8af0517 0x2512309c2fb05fe)) (q (w 0x21e236bc877066a 0x184a3a6c853066a 0x184e1c382a70602 0x8c4177826d0e99) (w 0xf7a3a6c3871976 0x214a3d1c61d194a 0x32ec50e86bd043a 0xa2c1538403070e)))) (q (q (q (w 0x284441847df8f46 0x1dd412d89890a0e 0xa9c20182b111ea 0x162c33f828b070e) (w 0x7b2283c7df0c3a 0x10dc283875b121a 0x1dcc14582a70806 0xf7c3d1861d0b16)) (q (w 0xcdc1d143df8fbe 0x184c6404507866a 0x1dce15383870a0e 0x29c42d8ca1086d) (w 0x1e3c1488679009e 0x1db41778267093e 0x141c45784030602 0x1e0c3b982a7070e))) (q (q (w 0xf7c16d81cd010a 0x1cec5c547a38516 0x1dfc3c782910cf2 0x141c3d1875b05e2) (w 0xb6c04281cd0f06 0x100c153838707be 0x1e8e3d383df8516 0x1f7e2ae831f0ac1)) (q (w 0x14044818cdb13b6 0x1cec28f8a930fd6 0x12041c4849f1992 0xbfc20180851386) (w 0xb6c0e686d50eda 0xf7c3d188130656 0x16b228fc28b01a2 0x2c3a3f2c5cd063e))))))) (q (q (q (q (q (q (w 0x10dc1de86790e4a 0x2144e1847d08ce 0x125c3c481a50806 0xbbc1b3848301a2) (w 0xbec28f86430eda 0xb6c0e688130daa 0x1e8c145832b05fe 0x494648472587be)) (q (w 0x216c48a815f0fb2 0x1c9456589df0132 0x3440d2851f0906 0xcac24b82e50f12) (w 0x2144e1847d1026 0x147e1ef87a30806 0x1c96276873d0ab9 0x12bc0748cdb067d))) (q (q (w 0xc7c2e285610a5e 0x104424b81a50e4a 0x1e2417982390486 0x2a4c19883bb064a) (w 0xe24664873b01a2 0x2144e1828b08f2 0x147c1ef87a30806 0x19b422489e6867f)) (q (w 0xbcc55482388e4b 0xbfc4cd876c9053 0x120c39288290602 0x73436a851f067e) (w 0xf7c1458403010a 0x1db219fc7a305b6 0x2140e682f30daa 0xcfc15582a90472)))) (q (q (q (w 0xa2c1ef87a305b6 0x2c0c333428b8806 0x6dc21a84330c9a 0x187423784ef01a2) (w 0x9b42248852867f 0x100e66b84aa87bf 0x2b2c0b080930d29 0x13b418f84f08a3f)) (q (w 0x184c1068cba863f 0xb3c1764613870e 0x193624082811046 0x53206ac0d512e5) (w 0x223a34ac29f1106 0x127c3098cbb05ca 0x1c9617d8813070e 0xbfc2ed85990451))) (q (q (w 0x225c29147a38602 0xa2c2a8855709ca 0x214e3dc82049053 0x19b243bc3011669) (w 0x119c20048798462 0x192a200c34708ea 0x1c5429f44759622 0x19842a784a30e2b)) (q (w 0x198602280d10516 0x153c25187150a45 0x179a38ac0d10516 0x1272447c4f513fe) (w 0x11f40d784bd13fe 0x6bc25d489781a2 0x14fa44bc0d1112e 0x248e2ab84a3138e))))) (q (q (q (q (w 0x2fac3ec493b8aa2 0x1d963b280d108fa 0x1f923ecc04b16c1 0x12624b9c47d13fe) (w 0x1266004800f0026 0x11f41b1874f1131 0x1d84621474f81a2 0xbec4b9874f1337)) (q (w 0x100c18f849701a2 0x1db4145877d0e52 0x1f923a7c6d50932 0x3444b9c47d0de6) (w 0xd8c45449db863e 0x34423e89db0862 0x12643b6874f1336 0x1b5424b84030e52))) (q (q (w 0x1d3e14580d10efa 0xc7a454c28b0ef9 0x19b44ed49dd917a 0x125c0d186d50932) (w 0x1d3e3a788a90996 0x22a6068828b12cd 0xa2c3be81a113b9 0x276e3f280d1092e)) (q (w 0x1b543a784991902 0x28bc2a8474f8f4e 0x1e3c47e49e789ca 0x119c11282650e9a) (w 0xa2c4b3874f08fa 0x15244f3854e93f7 0xf1403a81511362 0xb3416b874d05e2)))) (q (q (q (w 0x27ec18d849f044e 0x1d3c14583250996 0x6843b084bc9363 0x1d342fa828b0aae) (w 0x3443a789b10bba 0x12c43b085d49363 0x259c59a866d0ee6 0x279e068828b064a)) (q (w 0xa2c23e89670de5 0x17cc5fd84fc93f7 0x176c2fd85ed0e9a 0x279c189874f1362) (w 0x258c24e49b18e9e 0x1404022871513f6 0x99c21a878f0522 0x11f41c388990e4a))) (q (q (w 0x1db414580d112ce 0x1d3c14189b10656 0x1c964fd80d08e2b 0x1c9427c864f09e9) (w 0xa2c068896705ee 0x193e4d8832b0e2a 0x99c3c789a70a79 0x34423e83871132)) (q (w 0xa2c2ab82830eda 0x1c5625e832b09be 0x1c5444cc7610be9 0x259c3a7864f097a) (w 0x193e14589b101a2 0x28bc2ea83870a0d 0x17042e985dd09e6 0x17ec4fd84fc8e2b)))))) (q (q (q (q (q (w 0x3443a787150c9e 0x184c33a88fc8c9f 0x259c32784310d02 0x119c4d8832b01a2) (w 0x184e3a7828b08fa 0x29842f58a2f0b91 0x13d20dcc1b9079a 0x2bb40f18beb0802)) (q (w 0x12f20dcc46f0372 0xc4c3a681b91132 0x100614580d112ce 0x1b5c3c788971011) (w 0x259c3a7847d070e 0x223c3b2828b01a2 0x259c200832b05ee 0x1d3c145847d01a2))) (q (q (w 0x1c9427e44018c26 0x342200c4010bf6 0x10063a784010e2a 0x273435580911371) (w 0x26244e9823705d2 0xa0c145838b00b2 0x3443b9896711fa 0xa2c23e84671902)) (q (w 0x184e200874f0506 0x134c25888df01a1 0x184c2ed87730baa 0x10063a782830802) (w 0x184e27c89fb0be9 0x6e2327c07d1299 0x13e42fa85c7062a 0x12f4581849c8373)))) (q (q (q (w 0x1dea38ac46f131e 0x27ec2df474d80fa 0x19fc277858b1902 0x1d3e06884010c3a) (w 0x100430e872509dd 0x1f844fb809e8e4b 0xa2c421825f050e 0xc2416988d4850f)) (q (w 0x34423e84470866 0x1c94333866d0ea2 0xa2c33e858b0cfe 0x1d3c200861d08ce) (w 0x2344471899a85a7 0xbfc10f84310892 0x222a184c4030f4e 0x1d544454401835e))) (q (q (w 0x2aa418484828e4b 0xbfc45480d10656 0x2d92184c7a705a6 0x76c0748bbf17de) (w 0x266c1c484008e9f 0x34418484030803 0x26c3c143099152 0xb4c18482310526)) (q (w 0x6be0d787bc8ea3 0x120a3aac7610f8d 0x1d442de8313067e 0x26240d7433f8c3a) (w 0x34419f832b0482 0x1efc0d18309095a 0x16f4145867d05a6 0x214a0d7c61d0ea2))))) (q (q (q (q (w 0xe2c138847d08ce 0x6bc06889670612 0x26ac2b441af8516 0xc2638a84ba85a7) (w 0x26a219fc1e30879 0x1e243f2877d03c6 0xa2c23e8467063e 0x194c1e2443d81a2)) (q (w 0x194e1e982b9082a 0x13c33089a70029 0x24843c782910a02 0x34414586530636) (w 0x127c32784cb1552 0xc940d7843d0c3e 0x1edc06846618fb6 0x13943b585508e2b))) (q (q (w 0x1c540cf85490a9e 0x1d4626580d10516 0x18223b2c23711fd 0x1d442ab84bd033e) (w 0xe1c1c587b90a02 0x34414584670cc2 0x132c554843d04e2 0x22bc51787c68cc3)) (q (w 0x111c27784350b6e 0x1984333c5af0cce 0x187421e80d10516 0x198440986668cc3) (w 0x6bc068828b0c3a 0x18941e0443d887a 0xe4a330c4150f9a 0x67c2a7855106c2)))) (q (q (q (w 0xa2c23c8715033a 0x6ac374439381a2 0x26a223cc0bd016e 0x127c330466783b2) (w 0x6bc1e8828b064a 0x20d238ac43d0862 0x1c54409832b060a 0x6bc21e83d10862)) (q (w 0x67c4b9831e887b 0x344265828b0efa 0x111420084828e2b 0x19b446882430822) (w 0x1e9c0cf8715062e 0x1b5424c84030efa 0x132c19280d10516 0x128c3dd85508803))) (q (q (w 0x10040d747158a8a 0x204c3d34401887a 0x97a200c1af0802 0xa2c3c789d31242) (w 0x22f40684751835e 0x127430484e28ee7 0x182429e477b88ce 0x119c3bd8773097a)) (q (w 0xf2c462477381a2 0x67c20a855709ca 0x119c3a88773033a 0x132c18980d108de) (w 0xa0c21e8af91902 0xa2c0d784790802 0x994143443d864a 0x22bc2198aa90476)))))))) (q (q (q (q (q (q (q (w 0x111c200858b070e 0x1d54145861d087a 0x10f433e84ad033e 0x187426580d10516) (w 0x15a4597856e850f 0x13ba21ec4e70ace 0x19f40cf861d117a 0xa1c40987bf0516)) (q (w 0x23f2265c0d1035e 0x11f42338675115e 0x10cc145867d033e 0x1efc22384cb0b7e) (w 0x1004068828b0c3a 0x6be0d782871026 0x1f7a143c46f1605 0xc9c0d744019356))) (q (q (w 0x120c219840088df 0x1c94145877d0712 0xc7c3c480d113b6 0x125c145877d0806) (w 0x3443948760863f 0x310c145877d0806 0xae441f431f863e 0x3440cf89dc8803)) (q (w 0x125e145877d0f12 0x132e1e889eb0895 0x27ac392c7f708bd 0x6bc14582b507b6) (w 0x67c24b87e51336 0xc043c4840301a2 0x126436a87a7063e 0xc7e237828b0efa)))) (q (q (q (w 0xc7c15381b90be5 0x183418441b9835e 0x11f423389670372 0x259c3b043098516) (w 0xd3430944038516 0x6bc18f82a70fb6 0xa04068828b12ce 0x5343b682b905da)) (q (w 0xc7c14181af053e 0x176c38485ce869b 0xc7c1538297069a 0xc5424e434d835e) (w 0xc2420184af097a 0xd3414589670372 0xb4c27c41b981a2 0xc7c153828b0aa2))) (q (q (w 0x26ac2524309835e 0x119c1028143093a 0x128a1a6c30908fa 0xc241a6855511be) (w 0x1cf425f43098516 0x19343478309098e 0x259c18f82a7053e 0xca4145846f0372)) (q (w 0x237c26941b9835e 0x5342ed85d50962 0xa0c0d782a70372 0x1eda0dcc0d1063e) (w 0x50c145867d0342 0xa9c3e3861d095a 0x16f4068831f035e 0x14620dcc61d0372))))) (q (q (q (q (w 0x2042184c0910126 0x34418a82870796 0x2e1c15382a309f2 0x2042143c301035e) (w 0xd361808b8705ae 0x1adc42b843305a5 0x171c26c828709f2 0xa7c138828b0aa2)) (q (w 0x2e1c0a6834d01a2 0x6bc15382a30506 0xa1e0dc8301063e 0xb4e0a18bc9035d) (w 0x344233886509bd 0xb4c1c984d6869b 0xa1c0688143069a 0xc7c0dc8301054e))) (q (q (w 0xd8419f42d3835e 0xb4c25a84bd093a 0x192c1e5828701a2 0xa9c1808b870546) (w 0xa1e0dc81af063e 0x140c169c0f312f9 0xa2c21b82871052 0x34414f874d0eca)) (q (w 0xbc4241809b1426 0x192c16782ed0502 0x2e1c0a682a70546 0xc7c0dc83010506) (w 0x2e1c0a68935035e 0xc7c15383010506 0x342140c1b9035e 0xa9c3e384ef0ed6)))) (q (q (q (w 0x16bc2db81af063e 0x215a068c61d0502 0x3442df866d0866 0xa0433f858b088e) (w 0xa7c15382a30372 0x6bc145861d063e 0x17542ca822881a3 0x84400989ba835f)) (q (w 0x1bcc27341b98426 0xa0e02a809e8503 0x252143c06b03ad 0xbcc15f828b97f2) (w 0x10c404b8aa905e2 0x1ac42b7431f886a 0xcfe0fe82050d8e 0x12d42578bb50949))) (q (q (w 0x4c412a81390956 0x153a1a6c0d1026e 0x31645b0439387de 0x34444d44038bda) (w 0x153c3ec84a288cf 0x1f642d6446f8a8a 0x119c24285ef097a 0x100e5c7840308de)) (q (w 0x159a233c0d108fd 0x11be2b0855d133a 0x17d223ec7290a81 0x173224bc48b090a) (w 0x12662f785ad133a 0x19a4047834d1065 0x141405284e10cd6 0x26c03e808313ae)))))) (q (q (q (q (q (w 0xfbc244880e8963 0x19ac28b86690a3a 0x7428585110a06 0xbc4179809f057e) (w 0x10c42408a170962 0x1ddc34d44d3886a 0x134c309c0851286 0x1f3405881aa89a7)) (q (w 0xafc1db801d082a 0x12c417882f3013e 0x120418984d3142e 0xc7c30984350862) (w 0xcfe09b833e8963 0x134e1938821074e 0xbb4284833f148d 0x10d4269831b059a))) (q (q (w 0xc9c240850706de 0x43407a433f8862 0x4dc1a683a70076 0xc4c19f82550806) (w 0x10d421884810836 0xc4c23780d1064e 0x1732086c435142e 0x99412e433f958a)) (q (w 0xcfc358820084bb 0xa042b7434d8d8e 0x10c44b3810d069a 0x15ca086c435142e) (w 0x15dc274857d1906 0x2e4406342818ab2 0x139c5178568818f 0xd362b085670ade)))) (q (q (q (w 0xa044b3810d018e 0xc4c042809b142e 0x7f2063c4350862 0x31c547410d8d8e) (w 0x31e2188aa90006 0x15bc2b283f91081 0x67409b810d0a7e 0xedc4108415074e)) (q (w 0x100463f880b0636 0x10c455484810836 0xc7c25880c7064e 0x31e0688435142e) (w 0x4c43a48105029d 0x31342e24105807a 0x2d6c5d6833e821b 0x416363810501ca))) (q (q (w 0x1b1c08284b716ad 0x131a082ca17069a 0x137c26c849b138e 0x31c49d8105033e) (w 0x97421a84810836 0xa0418f84b10862 0x2a3a063c4350626 0x2aa400180c70136)) (q (w 0x2a3a063c4b10862 0x12c400180c7010a 0x2f0a063c4311552 0x2c241d3410581d2) (w 0x7400c82f2833f 0xc7e19f84988503 0x15dc2be8b2d0b09 0x802201c57f09d2))))) (q (q (q (q (w 0x121c2f9446f92ce 0x31fc6094499890a 0x12de1f7880e8963 0x134e2d583eb0b45) (w 0x14262a083f90af5 0x8e2309c0d11001 0x21431f82f30502 0x152441e85c28473)) (q (w 0x193606886ac8c3b 0x2672063c325018d 0x344423467d8116 0x15dc0ee810c8cff) (w 0xe4e1c985ec821b 0x3152356c083136d 0x1214042850307de 0x2cd435187a306fa))) (q (q (w 0x8642c3859b0b26 0x2410d800f0026 0x106c2188435018e 0x315c40540c781a2) (w 0x167c1898aa909da 0x1c43fc448581a2 0x2efc24e46a381a2 0x1b5612b80e90cfe)) (q (w 0x1b54379c8b909ed 0x320c27446d581a2 0x2efa36ac6d50afa 0x15dc257870981d2) (w 0x202c15786d50b8a 0x30c40a84850626 0x34455481b3018e 0x15cc1be857c890b)))) (q (q (q (w 0x17141be859e8dab 0x1d360688baa8e7b 0xbc23a5c2690e95 0xfe42a44751919e) (w 0x1d861a5891a8eab 0x344038849908fd 0x1d9606888b48933 0xbcc554828b0471)) (q (w 0xfac2bd428b810a 0xa2c31a476b8b06 0x1cdc41c82bf0932 0x6cc21180c7093e) (w 0x17f423f4499890a 0x12142fe84988ee7 0x12142fe86a28933 0x168c1fc85448d47))) (q (q (w 0x177c1fc854e8eef 0xc4c55487ac8ef7 0x2e1c24281b30846 0x77428444998932) (w 0x6cc327828b0932 0x18c44044998d46 0x192e5c3864a8a13 0x1a8e24384890afd)) (q (w 0x154224cc4850932 0x4323bec5e107f2 0x43624c84850626 0x193c145883d0aad) (w 0xddc0d9842300e2 0x179c2fa848f0b5a 0x344242810d0b0a 0x203c2e9410d864a))))))) (q (q (q (q (q (w 0xdde1f585e08517 0x155a242c7550b85 0x3a45b2449987f2 0x13b42d281db0eab) (w 0x1bca3c4c57317de 0x1bce0688071101e 0x193c17880851375 0x12cc09c81fe8f4f)) (q (w 0x2efc25d41ff8bca 0x20540ff83eb0e5a 0x7fe3b580d10366 0x13c42e2874f095d) (w 0xabc0ff86f30aee 0x1e24189849f0f4e 0x6cc06380c3102a 0x134c41246f381a2))) (q (q (w 0x1cb606885fd0b4a 0x3440d9862d1755 0x76c1f584fc8e9f 0x34418647898d96) (w 0x1a7c0458c51061b 0x2141798235015a 0xabc3a7863503fe 0x18b4396849f0f4e)) (q (w 0x1bcc2fe864f0366 0x6cc339866d0626 0x177a0ffc10d018e 0x12342d546f398a6) (w 0x23c5da472d8ae6 0x34424684fd0bda 0x1d3c45c84e88e9f 0x12342bb47ad81a2)))) (q (q (q (w 0xabc3d347b78b96 0x6cc189849f0f5a 0x1aec5c8857e8f4f 0x1cb43d387b68d77) (w 0xbca0ffc0c703fe 0x8e4042809517f2 0x26ec03183c88f4f 0xddc2f947ad85e2)) (q (w 0x1e260d9878886ef 0x24023dccc490bb5 0x63433047bd810e 0x19b44f4849f0782) (w 0xf442088b870d1a 0x31c08681ff0f7f 0x1f1e24f83be83ff 0x19b23d6c49f0f59))) (q (q (w 0x31c33987df85fe 0x43608681ff0366 0x2e4a0ffc28b0b41 0x7340dc428b90ee) (w 0x31c16d81b3021a 0x34430884b0821b 0x17ec24685848373 0x18ac40744b18d62)) (q (w 0x30cc17783890ce7 0x894258855d0ace 0x1f9613682690d63 0x1fe63f581611031) (w 0x127c17783890372 0x20263088c128373 0x2aa408681b90fc9 0x9a411286e50962))))) (q (w 0x202a0dcc31b04da 0x6e655481b9059a 0x2022358c26d0d61 0x127c17783890ff2) (w 0x89413686b118fe 0x6e416883230636 0x1b942588aa9021a 0x1b981a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(15,68915671629080378624761991),(19,70125667467947571359842438),(20,14429921343),(33,1085482423054336141),(56,516155),(80,2089335797133173826439968242941962),(81,873790146729820294),(82,873792345753075846),(83,873796743799586950),(84,124804368777350),(85,14315123789751604543522),(86,9150458859502760444038),(87,873793445264703622),(88,873797843311214726),(95,107214464712872),(97,16779190447),(99,1130537111965589710),(104,95),(105,100066833784966),(106,5071204105364094877369081720037450),(122,102266259734699),(123,95669055742090),(124,102266125508746),(125,102266259726474),(130,32341680539510592244146190),(134,1094496219915993147),(137,309520977762821076142776508458),(140,16107577518),(141,6789226075725338370219),(145,9150688575523980214422),(147,76171477315288311585497263),(158,35667370430758769427669039),(165,101717040857265),(166,1026937277300465858),(169,517946396499173398),(179,837769598330101906),(180,1089971177462849682),(181,1089973376486105234),(184,1139548159443640499),(190,873798944500670602),(192,72846562277375322143342768),(193,4243215040154167599151),(195,113813011087535),(196,4353679326865904680982),(207,72846562218811482409656486),(214,4464621029226359283768),(215,1080980472493310064),(218,549472143847866410),(219,14362820694),(220,5111781311830842363097036631851099),(221,3800425643785434161174),(222,544997684567400496),(226,118210855911559),(230,13087727702),(245,34155954825249061610192959),(246,621512700768937932344320868486),(248,36876296268389995665547306),(251,139104395681967),(252,134156727763122),(253,4243233078744013488178),(255,8449536597658876731454),(260,2028466290842674116885172300431366),(266,136355885326525),(284,7969961827025531887770),(285,71938982410396519087276226),(286,117661570228358),(290,136903225057464),(294,100065357193279),(295,4612231017210325729309),(298,95663820357678),(300,136903627784342),(302,14832746699),(303,13691871370),(304,13826089098),(313,1094478076094898346),(317,8412683685344585539734),(318,132505044336838),(319,36876480744837930874830890),(320,118761685377159),(321,113809789468807),(322,968391031765778567),(323,9224322399191897948307),(324,16644513965),(325,1135044561360052419),(338,1121528814205788361),(344,1121521666105114818),(346,1085492868750647490),(352,133055269994707),(353,117661972979858),(354,133055135768722),(355,133055269986450),(361,62568811067091976142807174),(375,74962293218737005824442568),(388,1080966725309087856),(390,549489738181656602),(398,4058693571616317235214),(399,1135020364117278779),(400,463918595744325646),(408,8965959893570152480902),(415,138546787082267),(416,4058752127206894788655),(417,463924642387058726),(422,1135039059975479354),(423,131957033337000),(424,136355079848104),(425,1117024664621293736),(426,21270183525948022788615549289702842450),(427,36876296268389996135407695),(428,36876480744838482845556778),(437,138554573168812),(438,131957301805227),(439,76171219038349435975999696),(443,136355548946544),(456,8596714223584733315110),(457,136351656632426),(458,4722875449006535335984),(459,4722875446807511826479),(472,36876591452328371157786674),(474,302093037140544497380322107442),(495,75868987583448527729828048),(496,76473708765686720051503284),(497,1117027414004367540),(498,1135041812513849524),(499,76171551124784806201032882),(500,1117024656970113136),(511,7489927583114235363354),(512,75264598357021520666624194),(513,138554571751483),(526,1135040163111460976),(529,16912957563),(534,481918149437308975),(541,918844286824349742),(542,9298239979320938864698),(547,117660227911766),(549,1139547611231649980),(563,576527830432464958),(567,9150404786065225793596),(570,623997044361407790160434364616),(572,16711983286),(574,136351656181817),(578,12214788186),(584,14351864145614343323654),(585,8781614063219014484102),(586,80273610948710),(587,138554572284025),(588,1135007169977966695),(591,227),(592,11677868081),(596,562985691509096496),(600,16913465473),(603,38690090821669164511903799),(608,80273610948632),(610,12214788120),(613,9335174031209676865718),(617,136353267245134),(624,80273610948636),(640,133604085973038),(641,819735405792378934),(642,837749804301860922),(643,132507124932816),(644,102266997989527),(645,927821796849270862),(647,963869287847886934),(648,80273610948698),(649,1089951383434608754),(651,80273610948714),(652,1080944184179867760),(654,1116972981198831736),(655,75566829811910882765136006),(656,1135006073687965820),(667,131953073193023),(687,1117010367815032890),(711,132505044336775),(766,16107815023),(767,1026942225639678146),(768,1071970524325290126),(769,544997684231815238),(770,71938244396500787288752267),(771,16107552879),(772,576496490189807633),(773,292188609947429303470743019567),(774,4722875425365827190801),(775,9187505488733436240066),(776,12215238719),(777,4501487489728901693519),(778,453139857111976738960368787526),(779,594267742928275589939755794544),(780,544971292731129894),(781,6161744005855139651682),(782,55010847708448131082043454),(783,8781623074816718921863),(784,1026938926433427591),(785,589328375478400849638631948430),(786,101717040849064),(787,9335174031210079281335),(788,62126769504303),(789,12483674175),(790,1523835),(791,102266795728959),(792,16644751479),(793,1966191),(794,16644489335),(795,136351656640631),(796,819687570996060174),(797,102266258858047),(798,8965991420966902775942),(799,118209782169742),(800,7896143326083057836171),(801,5132063720829920474772775296893122),(802,1135043461982617785),(803,1130536013192077488),(804,118211527385238),(805,1121530463741739208),(806,74960116007477669003788350),(807,133605160050835),(808,8892357580805304279174),(809,5050921698480637400433887798542482),(810,1139548161054187691),(811,1085498367919587535),(812,76171477315281164759933111),(813,963850593868234838),(814,819733752497750062),(815,9297816617319285096494),(816,75567051303474945685389494),(817,576496490458341424),(818,1117024661198004336),(819,6973445756352803037209),(820,1134987379708313724),(821,80273610948672),(822,1139536064882999490),(823,78621121822766),(824,9187564047075276095689),(825,56221470655543538218655823),(826,16778911919),(827,131396874534958),(828,824256600021844102),(829,116562258935872),(830,698116772289273935),(831,414381198463688733),(832,139105000005852),(833,1117005969500332110),(834,1085469777194246313),(835,38690127764707354199203895),(836,131955691233486),(837,139105000005820),(838,1139547611231617208),(839,16980492475),(840,1126033512875180210),(841,137455262802098),(842,76473524289234387064185026),(843,80273946034240),(844,78624410157102),(845,7932924192900087103622),(846,102814740168794),(847,96217603424395),(848,102816082477195),(849,16107184253),(850,1135039056150757441),(851,100065155334207),(852,1139547609419415733),(853,113811198787734),(854,968380584526274698),(855,1139547611231699122),(857,9335174030109896622264),(858,1117010363989803073),(859,1135022013384884302),(860,1139547611231748312),(861,16644964481),(862,117661167575174),(863,16107724911),(864,68723772203067),(865,118761216123083),(866,133047752777811),(867,138542827675707),(868,132505715466441),(869,102261427019837),(870,8781492448434473517195),(871,1130506316646342720),(872,1135002767971557422),(873,783706608773414958),(874,13825335360),(875,76171477306280563984392392),(876,1071959527463968907),(877,932347939015483531),(878,8892402627796627202221),(879,972895731307430035),(880,95668787273862),(881,76171477306280561836654760),(882,2064507),(883,16242098295),(884,16711983288),(885,102816686727315),(886,1085498366644265136),(887,35666521704868450446655513),(888,563016481593032760),(889,16643973226),(890,9039481123398356762680),(891,38690090871222504845148185),(892,5132068675008039981027970424373453),(893,12483518599),(894,101716705263788),(895,9297640934047830392879),(896,38690238463189494776291420),(897,6604483882421530288226),(898,5071204103247183447985966744797240),(899,138554371571884),(900,3947959051882494025745),(901,8744306190573187448874),(902,1126002723596443802),(903,508942495712141337),(904,6161744005855072501830),(905,33247858395380902516629518),(906,8855364996966361079862),(907,563012083009683516),(908,8781587041617827709063),(909,4464503913093844484121),(910,292184981509560804576304766998),(911,102266461053066),(912,589312355476981717459817447484),(913,851250702679785528),(914,626472924513770026206316077244),(915,563016481593065532),(916,16643465271),(917,138551150149809),(918,136353267327054),(919,35667111987164711735386134),(920,37783396492984789552783385),(921,8892357580805304344770),(922,36876296263881448235851818),(923,1126033512673812693),(924,66524816007216),(925,116010759078035),(926,13825335386),(927,1117027414004408500),(928,33249260347934903160397838),(929,5571448169104933314598),(930,1139548160517701813),(931,1071960626908471438),(932,1071952929991499918),(933,1085498366912733360),(934,576527830432464955),(935,74958160490459224695382075),(936,534855082268661278025188073546),(937,932341339932147846),(938,481918149437284378),(939,1139544311555596466),(940,9224214307853374275723),(941,132505916866767),(942,113809252540462),(943,619026543492491636319801819192),(944,1121528812863414441),(945,16106528815),(946,4612167954171159003215),(947,9298280542513307254996),(948,38690090871222506590363704),(949,16643973184),(950,1026940026482163906),(951,932346290217803914),(952,62266099753618883853664318),(953,72543149811963949249970238),(954,119311374540934),(955,113261912449102),(956,131953543487656),(957,12214788202),(958,131953610121328),(959,1026942225236975816),(960,619043166591594869076782170258),(961,118211393167510),(962,118211594215559),(963,563012083009585200),(964,1116958132892311611),(965,8412710711340798935190),(966,8412710711340798976150),(967,114363102478511),(968,1094478076094660755),(969,1085485721589465289),(970,9335178534808968667314),(971,972895728220422279),(972,118761685573767),(973,103916332548273),(974,1094477526070509718),(975,1126034609567867050),(976,4243215057748501389391),(977,977399330868134008),(978,32342566113845914806902847),(979,65289927286993157426176146),(980,76473782579687914745594029),(981,1094477526070542490),(982,75566829816429877367619766),(983,76473782579687914410311897),(984,4612109407376003186762),(985,118209782366271),(986,16913416315),(987,16644055130),(988,16644874359),(989,508963937799643153),(990,972895730502393991),(991,626473226929701378349715873986),(992,4722929492202801815581),(993,1089987672217673902),(994,1121530462131003561),(995,137455330025682),(996,1126033512673747122),(997,576496490391142429),(998,136905573990569),(999,16107135088),(1000,1094498968359362743),(1001,38690090857708407898202174),(1002,36876480672772091640733722),(1003,4888650044064862661540323073261762),(1004,3947959048583220944913),(1005,16309403835),(1006,1139544862452711644),(1007,9335079443522672844994),(1008,1071971074416271499),(1009,11677458456),(1011,38690127778218153685532734),(1012,7600608049205424422938),(1013,1099011914909311159),(1014,9298280526019022127305),(1015,1103448435065348152),(1016,97318457368710),(1017,131955691249870),(1018,113809789468811),(1019,9187577559523492823249),(1020,623996742166783315457401610414),(1021,76473782579687914410311892),(1022,3948067152569081397327),(1023,75264524678133266622603473),(1024,36876185524866912287866959),(1025,118761685926023),(1026,1071971074416656519),(1027,9298262528113656627335),(1029,7969961829224957935810),(1030,109413756493959),(1031,4722897966455654572094),(1032,9187577558973133021384),(1033,136903963369680),(1034,102266259095598),(1035,1089975025887764626),(1037,828762948696916136),(1038,76471457997163262328856714),(1039,8781614063769106317451),(1040,15906570445),(1041,9335178535360402260172),(1042,4722897968105995878459),(1043,2596457950851410662291953634893841),(1045,968389380350886038),(1046,5719040153687721467986),(1047,1139547611231781084),(1048,6899906537966760255622),(1049,68723839295536),(1050,1126034063570419924),(1051,76171514204273408931692711),(1052,76171551124784806201295058),(1053,1121523863249158325),(1055,9187446938089788342466),(1057,1071971074416672966),(1058,35667370430758769427931215),(1060,7933059333878284091586),(1061,1094473127419191359),(1062,968369587530244159),(1063,8929061902373466005673),(1064,139104530301141),(1066,9335178535360402260177),(1068,544971293200973849),(1069,7932942225442417565830),(1070,9298285015872874889370),(1071,42041886283448312476192938104110588078),(1072,136355683942519),(1073,534855082416361340200658010191),(1075,824256599686299783),(1076,4612194984014522081328),(1077,16980533486),(1078,4243174525901812154442),(1079,4722884455657577889854),(1080,6309335972843594014818),(1081,824256598411174023),(1082,8781587041621317828747),(1084,76472970801336635897733314),(1085,1026919683100868776),(1086,517964540790104138),(1087,828762948696940718),(1089,1139544312495382732),(1090,38689980154724318236598334),(1091,9224214307853307166858),(1092,36573806464478319221088278),(1094,6604483882421530288210),(1096,124806851911818),(1097,14564352151),(1098,9224471048769685340372),(1102,810743601982406702),(1103,41543303934557652608089443189505097754),(1104,9335174027911947329752),(1105,133603012305043),(1106,3712052378170168827655000110358554),(1107,4722884455657577889851),(1109,36876591452328371157786706),(1110,8965959894120512495790),(1111,16779190479),(1112,116009685147786),(1113,9187564044322335940742),(1115,292188609947429304022713688143),(1116,3468402267056396263453),(1117,3948071662766516789327),(1119,71938982410396519154385035),(1120,71938982410396519221518536),(1121,71938982410396519221493954),(1123,4612231017210325770269),(1124,824254399454986286),(1125,63775338472162517446254671),(1126,71938244396500788295458962),(1127,7785075489943191248970),(1128,1089989871509602502),(1129,9039454100151123853394),(1131,968374537145401478),(1132,38689869474259875979255870),(1133,584369360696313373854480572554),(1134,4722884457306845331515),(1136,465521978879489530049099808910),(1137,1085498367919333575),(1138,1139544311555875029),(1139,481935193277063238),(1140,124806650757288),(1141,7969961828675201712262),(1142,833236304170303548),(1143,75566792792319196128297106),(1144,16711983319),(1145,8412557571359201657000),(1146,8781627577866590478538),(1147,133055337078985),(1148,1094477526137757862),(1149,76471531802160004332847150),(1153,9335178535360469369037),(1154,8929061901822569136274),(1155,616566986126356214876518875309),(1156,9187505488733838868674),(1157,76171514204269013838307544),(1158,9298280542513911234761),(1159,1139547610493149365),(1160,1139547609687875765),(1161,75566792796825545340256426),(1162,842273746773524627),(1163,1121529912375042229),(1164,134706416558269),(1166,97318457401512),(1167,117109666349102),(1168,136903627743435),(1169,9297996782743446888502),(1170,1071970524056371338),(1171,9335178535360200933549),(1172,9224466514930870706330),(1173,1121529911972421813),(1174,9335178535360469106861),(1175,1026919682631073959),(1176,35667554925223303713710150),(1177,972895730904776839),(1178,1139547611030290645),(1179,76473745672681269380055234),(1180,9224218816399394660499),(1182,1071971074416402571),(1183,517963990832963606),(1184,1026942225639629000),(1185,1094493471136735379),(1186,9298244511517264969931),(1187,623997044324460250020454170818),(1188,1071971074416656523),(1189,1071971074416681099),(1191,8781618567368733720777),(1192,851282596369686674),(1193,1094477525197996179),(1194,1130537113307701449),(1195,6604483882421463040082),(1196,133055471313042),(1197,76473782579687914745856205),(1198,12214820918),(1199,626472622208523625060424384684),(1200,968374537145409671),(1201,544971292731105297),(1202,619028659481759492426704306310),(1203,136351656190009),(1204,873792346357121158),(1205,8154384218563153469494),(1206,71939498950755776856178823),(1207,1126002723327918234),(1208,819754099772031039),(1210,8892402596458196713614),(1211,968373985577353270),(1212,119311374639250),(1213,131953610055734),(1214,7637771797866612899974),(1215,4501298320399321505818),(1216,8781487944834846146698),(1217,9003105606938620502163),(1218,1139540462862303419),(1219,12214722614),(1220,114363102445743),(1221,589322027363316122096044687495),(1222,842273196279382070),(1224,128105319817359),(1225,1121529913046163637),(1226,75564800543957036742049947),(1227,1126003273486385299),(1228,8892402629995650326701),(1230,481935743771074586),(1231,1089973371653324847),(1232,7969961822627082592394),(1233,36876296263881447094837295),(1234,1117025214578155693),(1236,4722659250934311739417),(1238,138551150141612),(1239,138551150141617),(1241,7158165463547801387146),(1242,1089989321216409735),(1243,873796744135131270),(1246,8781582533072008626314),(1247,35667554925223303646330918),(1248,968389382431228047),(1249,968389382431228038),(1250,75566792792319196463841419),(1251,563012080190840849),(1252,70427825131357038657519750),(1253,6161743979463571816470),(1254,71938244391981243870298246),(1255,13893132463),(1256,8781483445084180832426),(1257,936862534161784971),(1258,1134975281925840971),(1260,113811936952455),(1263,9261233907786281304210),(1264,3837386685927263756335),(1265,35667554925223303713710118),(1266,130857253339248),(1268,128107534688406),(1270,7933027793832921579583),(1271,73146875099734884410867855),(1272,626473226929692377747799351501),(1273,1071974922707345558),(1274,100615448510550),(1275,117659959222411),(1276,7637789816663504404615),(1278,873799495061913738),(1281,1135039611141693582),(1282,8892294527661272064134),(1283,1089970077414260850),(1284,1139544861982818491),(1285,100615448510488),(1287,9335178522163913654445),(1289,75264598469619758292181192),(1290,14832722058),(1292,6899906536318566621334),(1293,589315982734204546948254580878),(1294,128107467563142),(1295,98967590600794),(1296,55012618834602977764950150),(1297,71939498793112749145948328),(1298,837768498281513018),(1299,619041957887140688030858600621),(1300,36876591452328370083913778),(1301,133055739748507),(1302,6752183951195412414550),(1303,4612194984015260295197),(1304,8597155634079757615298),(1305,98967590600768),(1306,71938244428025984411877514),(1307,76171551124784806201073842),(1308,96217066496064),(1309,1085464278964977830),(1310,9298244511517264707756),(1311,4501523517975896342554),(1312,1089984367172657233),(1313,137455262646450),(1314,36876591447820373215297586),(1315,1071953480082833547),(1316,113810729132175),(1317,102814740168768),(1318,117655462371392),(1319,117661569179712),(1320,1126002723596443818),(1321,1071958427885191337),(1322,3948013102775342194702),(1323,936862533691826311),(1324,32342566113845914739662862),(1325,626473226671194738295756398762),(1326,121510397894802),(1327,1071984816164249742),(1329,118209245298823),(1330,75566645218362758362513550),(1331,833262149740863630),(1332,453139858034552657618440110166),(1333,977399329055998120),(1334,72846562326920965626806448),(1335,130855844044995),(1337,8818512056613516525702),(1338,8966086007002491936902),(1339,963870387493060671),(1340,96217066496016),(1341,136903627686038),(1342,73147945028910507017592978),(1343,810743601982406719),(1344,12214329360),(1345,137450698924175),(1346,9187577545776107536564),(1347,968374534997622918),(1348,12214681663),(1349,56523739179596072250032191),(1350,1139547611231781052),(1352,824256600088952967),(1353,8929192518855072825478),(1354,932353986262057098),(1355,1089989317391147143),(1356,8781492448434473623694),(1357,9335151511560124850348),(1358,9335178535360401997996),(1359,12214648895),(1360,12214329372),(1361,12214550591),(1362,138550679928895),(1363,9224214307853374275727),(1364,16913244361),(1365,1071953480082710663),(1366,1121530463741477031),(1367,8781487945385206186150),(1368,1071958978312134825),(1369,9187564045973885362352),(1370,38690090857708407696777278),(1371,74962293209714411527602344),(1372,8892357585203820658882),(1373,4243246590093725286470),(1374,113263121064083),(1375,73147982048515389874880712),(1376,1071970524257697930),(1377,1085495067505451184),(1379,8855378519866314449039),(1380,9150242661980829327447),(1382,7158165463545855164550),(1383,599227966377824668435694911638),(1384,134704335896755),(1385,9298280541963953766569),(1386,4612194984014522097681),(1387,1121515067961565368),(1388,1121514518809747640),(1389,292188609947429303471884066854),(1390,131403853971519),(1391,3948013104425213616154),(1392,56523739179593322934091839),(1393,391858252256108566),(1394,6457112607209724887118),(1395,619028659481759488027248484486),(1396,117659958689855),(1397,517963990832963654),(1399,4501415429385480650778),(1400,4501419935184466886730),(1401,680106771759169623),(1402,38690090857706758429335614),(1403,4353895520541424107599),(1404,1121529362552316105),(1405,481939042305957930),(1406,113812742463626),(1407,14832722075),(1408,73146875099735434166681735),(1410,102264648876167),(1411,128106460790951),(1412,8781717634463827353766),(1413,130305752514731),(1414,9187577558970179969174),(1417,103916131229846),(1418,68915745411550324989280394),(1419,132507124932784),(1420,1135020364117237831),(1421,101167351849095),(1422,71938982405888517386354822),(1423,7896138804887351804038),(1424,1126033512673271955),(1425,133602945056915),(1426,39549157744366023161490262293113553030),(1427,828762948696924295),(1428,1116991675178483832),(1429,9297667978736748199984),(1431,4612194984015327404061),(1432,1094477526137757831),(1433,1139544861982556347),(1434,14497276099),(1435,4612194984015730040874),(1436,5071067922891243418443183568085090),(1437,4464630029828476837910),(1438,5132063722038993922369994127515820),(1439,66800826311598559263309959),(1440,9298262511619103187123),(1441,8781474434036232470663),(1442,6936818046012461760659),(1443,626472622208523625060424384689),(1444,968375087236792467),(1445,9298280542513306992820),(1447,1139513522210095258),(1448,9187577545775906193576),(1449,98967590600810),(1450,1026919682631098536),(1452,927840490828922958),(1453,549472143847800858),(1454,909359),(1455,4243233079294843084879),(1456,481917598943272974),(1457,56219293773093160262164538),(1458,481918149437243418),(1459,38689869460741929801596975),(1460,1121515067961442473),(1461,626472924403071553963424415938),(1462,1089984367172116495),(1463,12483256435),(1464,16241836151),(1465,837769589873303595),(1467,589315680465860663692112494759),(1468,98967590600806),(1469,1116992771199459367),(1470,549472143847866394),(1471,1139544311555645621),(1472,5030639288877022623496438497558675),(1473,299617156619161784526542594073),(1474,7158165463547801428106),(1475,16711983320),(1476,9187564047074739167408),(1477,7637825843259553996934),(1478,76473782584192063122358484),(1479,13825335343),(1482,71938244446045332871446703),(1483,15369617519),(1484,932341341542989959),(1485,3468402267055859392538),(1486,117655999504470),(1487,8781582520977380950155),(1488,97315168198715),(1489,563012080190840879),(1490,576496490458341432),(1491,117655193960495),(1492,8892294512816187367510),(1495,113811198754843),(1496,8781582524275915833486),(1497,9224466535823403532434),(1499,14362206294),(1500,36876702141797263018041406),(1501,8412706208291061620930),(1502,76473745654671820283650242),(1503,355820107844632593),(1504,2398355985748178894873),(1506,9298262516566905512115),(1507,9187568541327712297144),(1509,14362787959),(1510,1982587),(1511,1085498367650947248),(1512,896279553872953431),(1513,133054732394574),(1514,12483158074),(1515,13825433678),(1516,138554572234864),(1517,1139544311555612853),(1518,936862535235256395),(1519,103916131229862),(1520,38689980154717171209470014),(1521,842273747310395539),(1522,113253993013263),(1523,783706608773414975),(1524,8929151968862079213614),(1526,1135040161366630486),(1528,4501415417289309044765),(1529,136351656632348),(1530,76472970648196653763477643),(1531,1139547609419653304),(1534,13087326310),(1535,9150512902143969075257),(1536,7158178965549248299142),(1537,1080962878159519856),(1538,75566866831521260429058230),(1539,54103931964796625224425559),(1540,1067478468093370536),(1541,1007680),(1542,977390528264626263),(1543,1026919682966642856),(1544,12214788211),(1546,614090801897490815151675752504),(1547,136351656632410),(1548,16644006008),(1549,1007718),(1550,9224466535821725835442),(1551,102266796204086),(1552,1080966172666880043),(1553,7986897002),(1554,1139547609419407541),(1555,9150548929847785488503),(1556,138552827412599),(1557,16241320000),(1558,626472924476817994559859818664),(1559,8965959893569615552647),(1560,7933045820878902190230),(1561,136351925067834),(1562,16644980855),(1563,1117025764601946224),(1564,138554707394746),(1565,1135009369000632363),(1566,131949382230128),(1567,133057014063216),(1568,133054732361806),(1570,9335174031210079256727),(1571,9335174031211018780839),(1573,14362271850),(1575,131955757604976),(1580,1117005965338992655),(1581,1126033511868154002),(1582,9224466529224521826459),(1583,626473225859542469112561983536),(1584,1126034063570518211),(1585,4612231016111888195632),(1586,102262970753082),(1587,49483862368327),(1588,35667554853155263174270998),(1589,117655865213017),(1590,6845587483),(1591,7158178974346951868550),(1592,117655865180249),(1593,16241279087),(1594,16912449647),(1595,909340),(1596,909402),(1597,968376736504209471),(1598,71938761044961284488290475),(1599,1687663),(1600,9335079440773289672898),(1601,3948017612972643278877),(1602,968376736571383955),(1603,589328374371474593181169139854),(1604,8892402600856377434251),(1605,1094492919300546707),(1607,102816619479187),(1609,619028659481759492425294889094),(1610,73450656225275166661820566),(1611,9224466529224521867410),(1612,8966135550998922846354),(1613,102814740168732),(1614,837749804301860987),(1615,932356186829086862),(1617,133604757168311),(1619,9150427334306979594359),(1620,968374536943911051),(1621,932345739924947091),(1622,1116995522328051832),(1623,599225243047689196247785857046),(1624,80273610948719),(1625,1089941484876595262),(1626,133606837543087),(1627,7932924195099109867584),(1628,9224466535821323124883),(1629,9150670558925977936070),(1630,5132063720829920474770026316497090),(1631,1085468127255675049),(1632,4501537042520552915008),(1633,8781523978030515675274),(1634,626456299680519723188659241094),(1635,73147797450454318183530630),(1637,8781614063215860342918),(1638,5091397374216867697299875068723335),(1639,4464621029225755320337),(1640,9261107798748968476822),(1641,1117025212699369670),(1642,9224466535823470682259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a92136c43d0ab1 0x11bc56e8a890eca 0x1a1c4b5443d8962 0x3442588313087a) (w 0x15ec41384a6887b 0x15cc2c1857f0afa 0x49c31a843d0b0a 0x17f42588483071a)) (q (w 0x1f6c09387f8887b 0x20e4157843c824f 0x9b418d86e5093e 0xc4c063810d0372) (w 0x10f616688488373 0xcc20dccaa90372 0x11fa343c79d0f2e 0x170c09383eb1546))) (q (q (w 0x12c4554849f087a 0x1b942e5810d0ac2 0x6e42cf85c506fa 0x20042b3412781a2) (w 0x34437285610aba 0x1ac6416885c8373 0xabc18086610776 0x34424f87659326)) (q (w 0x184430e883f0dca 0x3440618c7f0dca 0x217404b86868c3b 0x30c4c9861d02c2) (w 0x127c41f82af0372 0x49c189810d0602 0x9e230ecaa9018e 0x15f425382570096)))) (q (q (q (w 0x1d92343c0d10ae6 0x12242bb476581a2 0x58435847978b9a 0x264c30e87970eca) (w 0x43406383130372 0x20fc157849f0dca 0x6e606881271552 0x28b230ecb2f0ad1)) (q (w 0x1d9616d80850a3e 0x15dc2e28b2f0b8d 0x9b23f2c5cd09e2 0xabc37280d10d62) (w 0x192c1dd83d5107e 0xc4c3f2883f0602 0x49c554810d018e 0x3443a841278372))) (q (q (w 0x159c61986728373 0x344185426d8aba 0xf24401863c8617 0x1a8c35285848ce7) (w 0x1a9607980a48d47 0x1ac62f080c50aa1 0xb5c49587cd16a1 0x18b44654751859a)) (q (w 0x158418987ad0ace 0x31c06885630fbe 0x1eb6086855d024e 0x15140f980c30ee1) (w 0x15140f9877301a2 0x2f5c2b9872d0d06 0x7fa3b8c0d1018e 0x17042ed8579091a))))) (q (q (q (q (w 0x258c21584b483ff 0x3445f080d108fe 0x15dc4b184ae8ee7 0x12ea3b9cb8f0ee6) (w 0x1ca43b985830c12 0x30c308863504aa 0x6e23b9c0d1018e 0x15ec12b80c50e86)) (q (w 0x316438947e58afa 0x1f942468b7b0976 0x118431a8b8f0e52 0x1dc43b987b70e27) (w 0x18d40ff87df04aa 0xc4c06380c30c22 0x2ee20ffc0d1024e 0x15542a785410856))) (q (q (w 0x2e3c31a81ff0a92 0x31c061861104aa 0x24c57341ff81a2 0xefc4018673042a) (w 0x183425a46738f16 0x183425747738bd2 0x18363b9880f0b8e 0x18342bb880f0af9)) (q (w 0x1dc40ff86bb0e52 0x22142a7460d8c6a 0x1aec2fe860d0a92 0x1836068863503fe) (w 0x7cc2bc88cf0ce5 0x95c23883190626 0xd1c38a467381a2 0x155438ac5410aa2)))) (q (q (q (w 0x184454f83250ce6 0x127c3068a891546 0x49c063877103fe 0x306423f41ff8f5a) (w 0x344442447f81a2 0x135c21584d08c1b 0x1ca618087be8ce7 0x30b23a8c2d10ea1)) (q (w 0x31c394477191d2 0x9b2394c12703fe 0x15b42ac848d0186 0x1dce46787c684db) (w 0x3442ae856704ae 0xf2c6198c148f5b 0x123426381a50f5a 0xc4c136856d0ab2))) (q (q (w 0x4342b0862d018e 0x9cc3de896884db 0x85433687df1252 0x85666a87eb0672) (w 0x1eb6068842b1001 0x49c063849f0429 0x9ca10ac26d0e52 0x1dca136c929006e)) (q (w 0x95c31683d10626 0x8542ae85610ace 0x34408680c7024e 0x1ef644981968ee7) (w 0x8543b9849f0c4d 0x164a10ac1270e52 0x15c40f9848d096e 0x3c00987d10a06)))))) (q (q (q (q (q (w 0x166410982110012 0x156c14583bf07a2 0x84c108858d0b0e 0x31e063810d042a) (w 0x31c405843d157d 0x16ac1be85ec821b 0x16b41be85ee842b 0x258403f80a48517)) (q (w 0x34416e443d8336 0xc3e068830e85bb 0xb8a170c0d105c1 0x34416f42e381a2) (w 0xc46068831085bf 0x9da13ac0d104e9 0x34413c427781a2 0x12de06887b084f3))) (q (q (w 0x1f4a394c0d110d9 0x344431477381a2 0x1f4e06888dc8f63 0x22e212ac0d104a9) (w 0x34443747e581a2 0x200606888d88ff3 0x2052404c0d11049 0x3445cd481581a2)) (q (w 0x209606888a69033 0x2d9a413c0d1113d 0x3443f3482981a2 0x1f5606887d48fcf) (w 0xd52416c0d118d1 0x344659435581a2 0x1fa606887e89073 0x2d0a068c0d1195d)))) (q (q (q (w 0x124000483d8032 0x1ff413c8299008e 0x2302000c22d04ae 0xa9c1d3823b04ce) (w 0x17e42448580808f 0x17642cb866d0093 0x21061b180488533 0x1dbe3b78b070269)) (q (w 0x1c7c0a48afd00b2 0x1be422f84330206 0x22fc2c084890bf2 0xd2c204840f11ea) (w 0xac442083a3074e 0x176414c875b1026 0xa6615383870b2e 0xd2448688a10eb5))) (q (q (w 0xa9c14c83070ce2 0x3745034299870e 0x41c208841707ba 0xc1c5c486710692) (w 0x5cc50348418bb2 0xf6c3e6841508b6 0x17641b183650452 0x165c64048478b2e)) (q (w 0x65c2a948498bb2 0x5bc068807500f2 0x103c22f8103140e 0xe9c2e4834b0812) (w 0xac41b184db0746 0x204c2dd884905ee 0x176423188410cda 0x210602482990b2e))))) (q (q (q (q (w 0xc04409890d0219 0x115a424c5970b76 0x952423c3db108e 0x214e022804b0262) (w 0x95c50380ff04ea 0xe8422f85c902e6 0x10443e684150fee 0x119433683db0bd6)) (q (w 0xa5c14c85a908d2 0xad418284b90556 0x12442085970bb2 0x21065b0856a8093) (w 0x210442bc67d03a9 0x37450380fd16da 0x246422783ab026e 0x1724359841102ee))) (q (q (w 0x19b419283270692 0x120414c85a90626 0x17e41c485390bd6 0x165c02485810912) (w 0x95c13c48418bb2 0x2196116846510c7 0x204c2dd8b6d0b92 0x17ac14c85a9073a)) (q (w 0x1241c485390bc6 0x2ef41d542999082 0x211a1cec2b51572 0xac2423c21f060a) (w 0x211c55c839d13e2 0x12242fc88410532 0x165c02484810b02 0x84c63040498bb2)))) (q (q (q (w 0xf441b182290427 0xa662188681105e 0x15d2420c46305bd 0xb7a436c5bf0912) (w 0x1502437c54100f2 0x137a43bc5570912 0x15ea440c4c90912 0xb72442c5e70912)) (q (w 0xc0441a488b88c6 0x1ef63de83c4911f 0x225e2ee84890af1 0x22662cd84890ae1) (w 0x5b41e282af05b9 0xe8c08380dd1466 0xbdc231840f14da 0x226415a830110da))) (q (q (w 0xc5433f489b912e 0x227e03c82e08cff 0x1a1c28048a788c6 0x56443d8907028a) (w 0xd2c45385410f7a 0x1194527889b0826 0xc04436830705ee 0x225c44c82b50f2e)) (q (w 0x226e24f84890992 0x29c58d880d0525 0xb82406c7bd02c6 0x522454c4630456) (w 0x1402b81670172 0x1404062818882cf 0x19ac0ae8011028a 0x1504231815102ce))))))) (q (q (q (q (q (q (w 0xf1415782de82cf 0x1e4454829302ce 0xd2c207880d0a82 0x23d402388bf128a) (w 0x118c24f88851136 0xc04436830705ee 0x132444b8899056a 0x59e21a84810912)) (q (w 0xf14157833f15dd 0xd9c290816d093e 0x118420780dd0746 0x10d42b7886d0902) (w 0x1e5c2f785ad04ae 0x140402588648313 0x5642908145097a 0x2c6445385570f7a))) (q (q (w 0x104c1a585e7093e 0x21b418382f70312 0x226415887970602 0x16b426f85ef112e) (w 0xcfe0ac87bc8313 0xd0412a8b77033d 0x127c58c833f10ee 0xd1420785e70a42)) (q (w 0x11941d48ad3120e 0x12040c4889908d2 0x59c15a830110da 0x223c21a88971132) (w 0x5220c4c3070532 0x18e4280419f9312 0xa4c022819f028a 0x203443b80791152)))) (q (q (q (w 0x251409b834b081e 0x127c47a8047117e 0x59c26f856f0312 0x21b444b8899056a) (w 0xbdc4478481086a 0x59e18382990602 0x221443b80c50ddd 0x35c28081950b0a)) (q (w 0xe8c1b38521028e 0x137c15a82b114da 0x11a4231859b0b7e 0x15ca0c4c3070602) (w 0x140425388f50fb2 0x28cc15a8147128a 0x4dc44c857d0ab2 0x1b74158419f947a))) (q (q (w 0x67c2408899056a 0x10d41dc81890912 0xc1c14c83010902 0x103420483d50672) (w 0x95c33f416782ce 0x1f443cb85590313 0xb7403c82af0a82 0x15cc2be846305c2)) (q (w 0x122452784e90912 0x4520cfc86d093e 0xcfe23484651876 0x32e419f89790fa1) (w 0x12f409c88a70aae 0xbdc0cf85851632 0x12f20cfc86d093e 0x2f9424485ad0096))))) (q (q (q (q (w 0x1404440819f067f 0xc0424183870712 0x59e0b383070532 0xaac15a82991131) (w 0x59c1958167170e 0x67e116827882cf 0xee62d684890ae5 0xcaa26fc2af05c5)) (q (w 0xb62280c167060a 0x1ba0bac17509be 0x137e16c83c500be 0xef417180750c29) (w 0x120c24f84df055e 0xd142328463122e 0x221411683d30822 0x1e40ba44df860a))) (q (q (w 0x220426f88770356 0xe6c20a87cd08c6 0xee4442822d0822 0x14043fb882f10da) (w 0x86c3ad840107a6 0x1240b38305043e 0x52e0a583aa82cf 0x21dc4f08345082e)) (q (w 0x77c21641758772 0x16142be84e90ab2 0x17bc37f856e83bf 0x1f440a881df0912) (w 0x5d465c82c31766 0x21b4442846904aa 0x59c39b889507aa 0x1cdc11488210092)))) (q (q (q (w 0x120c1c3849f0712 0x59c44c88970092 0x94c11d857282eb 0x28520efc67f1906) (w 0x12040f6823b0006 0x13a40ef85588437 0x77e44c85850afa 0x77c244831f0add)) (q (w 0x5d424084350436 0x22640b383130092 0x12242f741758f2e 0x59c554817483bf) (w 0x49a0bac167064a 0x59c44c8175115e 0x23c5ad421b8092 0x10d42b78c3b0d8e))) (q (q (w 0x1e5c02484610436 0x1dfc176421b8912 0x127c329431f84fa 0x30c04284350803) (w 0x248413d831b0c9e 0xc0427f821b04aa 0x225c0ba8049024e 0x11a424481671132)) (q (w 0x13fc10d82550f1e 0x12409384690912 0x86e0b3889902ea 0x9c4148864f0d2d) (w 0x2143a88400885b 0x248413d831b0c9e 0x49c1c3821b085a 0x59c02481750602)))))) (q (q (q (q (q (w 0x59c19388971132 0x9e11e8026824f 0x12f20bac0850102 0x5c128421b8912) (w 0xc5c41a4017803a 0x19b211ec43107a2 0xc045c384110692 0x10c41e88213047a)) (q (w 0x1240b381270427 0x8f603c884082cf 0x4c213dc22d114d 0x16da200ca3b1322) (w 0xcaa216c257063a 0xc543f244df978e 0x4341c3874a8a03 0x185659a8ab90636))) (q (q (w 0x2bc231cc3150f59 0x2a5a329c2b304ae 0x1eec25c467f8032 0x1bbe2198a5a8dbb) (w 0x6e237fc17f16e1 0x16a42f5825702ea 0x19b415283490b92 0x11ac2ec88130626)) (q (w 0x1acc0d38a0706ca 0x1b9c18087610b2e 0x1e9a3a8c6ff0aa6 0x20fc42382bb0866) (w 0xa9c15582b5064e 0xc042cb85d90ea2 0x1d4637f85530dce 0x8e43d38a7d19a1)))) (q (q (q (w 0x10441cd8483010a 0xad441f82bb059e 0x154c2cb85d9054e 0xc043a8890d0dfe) (w 0x1e3c3e147ad8dce 0x214178877f059a 0x1eb442488130f87 0xfdc1808751121a)) (q (w 0x154c2ec85e30dce 0x19b423a47518dfe 0xb1223ac5970bb2 0x1a416247ad859e) (w 0x2044167814d0472 0x1d442cb85d90c92 0x1bfc2a9808505e2 0x16a211cc6e70602))) (q (q (w 0x28ac3c18a410f62 0xbc411c881308ea 0x11cc3738301010a 0x1bfc2a987510be2) (w 0x55c5a44239986a 0x1b7e03f86de88eb 0x66237fc0871265 0x27a41a74751810a)) (q (w 0x1f661c489748f63 0x2662406c4331289 0x1cec4e1484186ca 0xde4233473b800a) (w 0x21260298132908f 0x1f62432c37108cd 0x2f34233488f809a 0x181600586049137))))) (q (q (q (q (w 0x374129858f029d 0x3b40e38b2715de 0x292c0678b990266 0x15dc23886ab0116) (w 0x1c42ac8c7b0aea 0x11c4578458f80b2 0x22d61168ae29153 0x11c404f808b0fd1)) (q (w 0x11413c48b980ea 0x9c423d88b904f3 0x22d645a822d04ae 0x29f2439c8730cf1) (w 0x1840eb48b99662 0xacc17148bd82be 0x232e17c82e0918b 0x209a467c07505c5))) (q (q (w 0xacc45a4827862a 0xa44021803c91ab 0x33c0af80a28087 0x15f246cc199032e) (w 0x1b3c2bb88dd916a 0x2372367c0710ab2 0x4b246fc5730566 0x2c7c46f48fd935e)) (q (w 0x15dc30882db0af6 0x23fe18a84e891bf 0x290a46fc8df0b01 0x2c00288df086a) (w 0x1ec04d806500c6 0xd52031c0710ab2 0xacc185435591fe 0x15f412b847111bf)))) (q (q (q (w 0x22a612b88a89203 0x25c40a387010afd 0x11c42348a651556 0x156447f80970c22) (w 0x7ac2bf491980e2 0x56c1e589190712 0x10d412b83c9077e 0x156447f88a9055e)) (q (w 0x15ec031824d00e2 0x24042c0849f0c22 0x15cc2bb857d11fe 0x18c335802115fa) (w 0x11f437b41eb8c22 0xefc1e583d10b06 0x10cc264847708d2 0x1c42ac81eb0b0a))) (q (q (w 0x160446a857a83d7 0xabc45a46f78afa 0x1bdc2be81eb0af6 0x843088afd0ae6) (w 0x127c03185770cd6 0x4d43a480d283d7 0x7aa454c4810def 0x320f5c2db13ee)) (q (w 0x22d60798a650e92 0x1562480c435192d 0x15ca48cc0710fb6 0x120c2bd84930d9e) (w 0x26c0f5808105b6 0x15f446a85769237 0x23fc185492b8b02 0x120c499c4330b0a)))))))) (q (q (q (q (q (q (q (w 0x94c038855908e2 0x24642c082b31236 0x24ac2bd49198aee 0x1eac03186971237) (w 0x15640f580811496 0x19ec26f492b80e2 0xbe41c38583126a 0x235449f857305ee)) (q (w 0x1d42bb81ef0af6 0x16040ea857d0992 0x75c0aa818d0f56 0x20452589190902) (w 0x2cc038855903d6 0xacc47f84b691ab 0x42401e82530aee 0x23545fa88f30b0a))) (q (q (w 0x75c0ea85811256 0x19ac52585790f56 0x15640f580630102 0xf648c848100e2) (w 0x160c17b83cb0f99 0x11c459d893f075e 0x2fd4264807508ee 0x15dc1598b370b0a)) (q (w 0x24042c0857b065e 0x3941c3857f05b6 0x19ac2be8919007a 0x204525857900c6) (w 0x426038855903d6 0x15cc25bc3ad1235 0x1cd2495c10911ab 0x11ec2388bb3065a)))) (q (q (q (w 0x15cc07284810afa 0x24ac2c081610212 0x18c0f58919007a 0x15dc038855905b6) (w 0x18e54c809e807b 0x1504398868f0b09 0x15641c584c90b1e 0x15dc159803d00e2)) (q (w 0x7044338a7e8213 0x161462f81e703ca 0xf4525876318c6 0x1c42ac857d0a4e) (w 0x15fc08486110af6 0x12dc2b98483070e 0x1a5c0af887283d7 0x15640f5809f0b1f))) (q (q (w 0x424308803d00e2 0xd52084c4b70ae6 0x15dc159847708d2 0x4242198585079a) (w 0x42603885590afa 0xe2c54c80231379 0x1aac02c8a4b03d7 0x1c42ac86a111aa)) (q (w 0x262c2b94355807a 0x24c24186cf0396 0x156401e809f1496 0x94c18843cd80e2) (w 0x2f4414744b788e2 0xa7c19582f7096e 0x27c04585770566 0x24d459544b7807a))))) (q (q (q (q (w 0xac41958297029a 0x15f42bf8763096e 0x149c2b88579070e 0xd54308857b079a) (w 0x15ca084c1090b06 0x15dc159810911ba 0x237434b41098af6 0x15ec084887302be)) (q (w 0xacc01e80710ab2 0x4261aa86110aee 0xd56160807300d9 0x10d416d8c5d013d) (w 0xf4038855902c2 0x18440b08872879b 0xf3425bc0710ab2 0x1ff21e6c03d0c22))) (q (q (w 0x15f42bf8527853a 0xf3406184a70af6 0x4242c084350aee 0x2eca1e6c0710ab2) (w 0x127c0118b99038e 0x24421a82db137a 0x4242c080990126 0xf342b9861115ba)) (q (w 0x325c03885591496 0x156421a82db0122 0x1b3e084858100e2 0x1b3c35584b7013d) (w 0x4242c083cd0ae6 0x3645194109807a 0x24a40cb80ff02e6 0x10d40b0879d0f56)))) (q (q (q (w 0x29521e6c0710ab2 0xb6c3558573149e 0x27c022857d0aee 0x246c2c744b7807a) (w 0x1c42ac809f096e 0x15ca25bc03d079a 0x12dc30886ab1236 0x2a0c4a9458f807a)) (q (w 0x12dc30886cf849a 0x1c42ac858f086a 0x325a01ec03d013e 0x10d401e809105b6) (w 0x15da25bc0710ab2 0x22c0848313133a 0xa422c7c57d007a 0x2bfc2b98add064e))) (q (q (w 0x12dc048824d0212 0x163c01e80710ab2 0x163e57f828e896f 0x22c25b87d50b01) (w 0x15dc0848313007a 0x22e40cc403d88e2 0xa44c486110213 0x12de11b80830122)) (q (w 0x15cc25b82850cf5 0x1c42ac8a4b0106 0x1fa2142c03d0aea 0x22c23882f5055e) (w 0x292c041828504e2 0x1c42ac803d0aea 0x20c04881088e63 0x22c23887e88213)))))) (q (q (q (q (q (w 0xe24031473584e2 0x20fc2c186030afe 0x16041978735055e 0x8ac13880830ae2) (w 0x8c2be857b046a 0x42430880990e62 0xf42ba80291496 0x8d614280710ab2)) (q (w 0x30c2bf829d11cd 0xa142538577086a 0x424308857d0456 0x156452587310052) (w 0x8d401e857500e2 0x2141e68a92846b 0x321465b82711636 0x15d411a863f0052))) (q (q (w 0xa160388559007a 0x15d4041807d0cd5 0x8d455343cd807a 0xa1403885590c22) (w 0x27c35382571266 0x8d42be857708e2 0xabc0388559050a 0x3cc45481d68e63)) (q (w 0xf36041809b079a 0xf42ba82350e62 0x1c42ac82850c22 0x15d411a83cc8e63) (w 0x15641428611007a 0x8ac43143cd80e2 0x27c17a80450d4e 0x11ec2be8731079a)))) (q (q (q (w 0xa1401e8575046a 0x8d441543cd8aee 0xa14308803d0aea 0x26c04188a88d4f) (w 0x15d41e686ad01e6 0x1c42ac8571007a 0x2882398c2850c22 0x1cd64d689af0166)) (q (w 0xf442c1847d0ed1 0x15ec1df83cb0e6a 0x2b9c4e2857f093e 0x1ab407987310186) (w 0x15c435380830136 0x15d411a847708d2 0x18440388559007a 0xcaa353c3cd050a))) (q (q (w 0x1a341c581ff10aa 0x5bc39a83bb116a 0x3cc0618ae7138a 0x20c35682e70e62) (w 0x1a9c035824d013e 0x8d41428611079a 0x15d401485710af2 0xf60388559007a)) (q (w 0x15ea0ffc42708cd 0x95c51f42359156 0x118c23083ae849b 0x6dc488850e850b) (w 0x109e5af8592879b 0x2872353c2570621 0x188e311809f0042 0x26c0cc823d10ed))))) (q (q (q (q (w 0xbdc04586231492 0xd2c2078881060a 0x226415882a9128a 0x225c3cb82b3070e) (w 0x1a8c093830110da 0x1e5c15983110962 0x21b4093846104a6 0x8ec35184b10602)) (q (w 0xac415483070602 0xe1c44b84b11132 0xacc44546238d46 0x21b417b81270f2e) (w 0x2c6435184b10602 0x12c4311830110da 0x103c45989fc8c47 0xa4c4a2825b00aa))) (q (q (w 0xaa41c3898904fa 0x1e42a08a4f0553 0x118c16e893f0456 0x225c44c82b105ee) (w 0xacc31184891102 0x1a8c093830110da 0x1d6a244c7970962 0x49c1d688971216)) (q (w 0x188e35184890962 0x8ec3cb825311bd 0x1d6c18986230692 0x226423082a7070e) (w 0x122425886a3024e 0x1f94274462390da 0x77e0ef857c8d5b 0x2c9210dc21b094d)))) (q (q (q (w 0x239a398c00d000e 0x242c1958797052e 0x8b424483ad112e 0x221443686230772) (w 0x12c4351812703be 0x1fa41a288ba8fd3 0xee444281df065e 0x1a8c093886d0c46)) (q (w 0x1ffc19546238962 0xe1c405810d1572 0x10dc07980a28fd3 0x4cc06188530f32) (w 0x11a4022833f04aa 0x49c1d6890d0fd2 0xaec15383b90436 0xad416784110742))) (q (q (w 0x12c431188971132 0x95c13a86a30912 0x1e5c1dc829708ca 0x49c1d6890d107e) (w 0x188c44c86a3054e 0x95210dc4890962 0x86c0ef42bb8306 0x2c44e9825483bf)) (q (w 0x1f443b81ab0682 0x221423484650f86 0x187c485834b068a 0x43418f822b0fd2) (w 0xeb448688971132 0xb3417886a3024e 0x77c19582d7082a 0x86e24484b10c46))))))) (q (q (q (q (q (q (w 0x6ac05c80590df9 0x2e402c814885af 0xb5a0a4c41507ca 0x248414881490f86) (w 0x43410d86150452 0x242c1a588990fd2 0x243444b81df0656 0x122409383ad0c46)) (q (w 0x19b2086c6a30962 0x1d6c2838319129e 0xe1c59a810d054e 0x1464247866a824f) (w 0x187c149828d006a 0xd617682f300ca 0xd424087bf11a1 0x1aec5c3814d0656))) (q (q (w 0xcac43c810d166a 0x49c35d8b87029a 0x43201acb35021a 0xd409386bb126a) (w 0x190a093c301006b 0xbfc1c3850714de 0x49c35d82a705f6 0x156201ac10d006a)) (q (w 0x32ea093c56d091a 0x141c537866d11c6 0x1aec3ad8387054e 0x12342fb4149821a) (w 0xacc1e381df8b02 0x1f9427e421b855e 0x1edc18986ad091a 0x1602146c6bb0eb6)))) (q (q (q (w 0x6cc0db82b3112a 0x13f216bc7b7093e 0x54416b848d17e2 0x6cc0db828d0436) (w 0x127c3db831708c2 0x86e35d810d0eb6 0x752146ccad03a9 0x49c146848d1496)) (q (w 0x115422780350436 0x52442182330892 0x4343ad866d0632 0xe1c153850714de) (w 0x474560421b8d76 0x2f3c10d893d01ee 0x5241b288430486 0x141c53783190cda))) (q (q (w 0x1aec153875b070e 0x31f407b4149821a 0x86e07e893d04be 0xa361c583870231) (w 0xb5e33d848f035d 0xc6410d82a70546 0x86e138810d062e 0xb5a18fc3db0821)) (q (w 0x297c06e841907b6 0x53c151829f023a 0x86c19582a70232 0x9c408680fd051a) (w 0x3fc5aa421b8292 0xa3620a81730f9a 0xf6c18b836d08be 0xa8c14f82d7044e))))) (q (q (q (q (w 0x117a19fc271021a 0xcfa1a0c36501fe 0x8ea19fc149054e 0x24f41b1834904be) (w 0xe1c1d38ac314de 0x17c424785808773 0xf962088148878f 0x123c2dc82b30b8d)) (q (w 0x22ac2f04489949a 0x12c623184610bd2 0x1224258848f1981 0x1ae41e383e50796) (w 0x210c12f8805143a 0xc642318461127a 0x86c19f83b90656 0xf9608680350292))) (q (q (w 0x2a7420a817316a9 0xebc1e587c50caa 0x15f42bd866d065e 0x43423184610ae2) (w 0x12c65c384810656 0x2a7420a81731805 0x234c24087c50caa 0x6bc2f485e1065e)) (q (w 0x118424484b1091e 0xcac18c831708c6 0x2e341e344b1821a 0x127c1f284810962) (w 0xcfc1dc832b062e 0x43401a81490436 0xe1c15385068437 0xd2c06e8ac2867f)))) (q (q (q (w 0xd8c1a488c28773 0xe1c53783a71586 0xa941a488a087cb 0x29bc19f875b0cda) (w 0x524152c2a7070e 0x1b0c12f433f821a 0xbc50e828e8963 0x43c46d80030056)) (q (w 0x105426f8417089e 0xae346832b0632 0x113c087802d0081 0x10cc0f381d5082a) (w 0x86c01a81190056 0x52419f832b0632 0x2b5c336402b821a 0xac1c58a6f1086))) (q (q (w 0x52405d832b0632 0x123c519402b821a 0x2da40d7402f9806 0x2da43364615891e) (w 0xbc05b86150ae2 0x52418c83170056 0x1aa419f832b021a 0x952015c10d0292)) (q (w 0x17844c486158e5e 0x154403c84110486 0x118c1ee81a709b2 0xac0ce814908d2) (w 0xc640d780350b72 0x434195848f062e 0x12241714623867e 0x1ae403c822b078e)))))) (q (q (q (q (q (w 0x154426c825184a2 0x300c0d480e101c6 0x123c2dc81af0c46 0xc5c0a4803508c6) (w 0x43419f832b0632 0x94426446238056 0x52423180e101c6 0x19b401a85750056)) (q (w 0xcac2bc810d0ae2 0x120454e40e1867e 0x15ec4e8861484a3 0x67410d846908c6) (w 0x1e412885410056 0x53c1ee81730992 0x5242a080e1005e 0x43401a85750056))) (q (q (w 0x28ca070c33f0c46 0x188c07081a70352 0x163a070c02b0292 0x267c4cb81d50d2e) (w 0x120422c889506be 0x127c4c4884304aa 0x9c423484110486 0x4341958319062e)) (q (w 0xf1c244823484a3 0x118412883cb07a2 0x19b410d803508c6 0x15f407080bb0ae2) (w 0x524086833f0656 0x20640228bdc846b 0x19dc250808f16c2 0x120c33a85590486)))) (q (q (q (w 0x114c22681e70822 0x524138857d046a 0x13a42bb857f0626 0x2ec08685710cda) (w 0x8d619f832b01c2 0x22c2b481e703a9 0xf1c244830d0fca 0xc4c01a8461112a)) (q (w 0x43427c85c7062e 0x12044214251891e 0x1044121849f04a2 0x6bc070821b0292) (w 0xc5c18c8235091e 0x94619f810d0656 0xb45fa87e50ad1 0x19d408c810f0082))) (q (q (w 0x114c1e384890356 0x9441e8844f088a 0x8d424785c709f2 0x38405c80b30176) (w 0xcac18983190056 0x86c0a48035021a 0x24d40a4402b867e 0xa8c14f82d7021a)) (q (w 0xae19f82710056 0x1aea070c3b9082d 0x12342be4119860e 0x123451941498bda) (w 0x1b2408c41ab9652 0x123433541198056 0x29bc11d421b8a3a 0x8ee1c382a7046b))))) (q (q (q (q (w 0x8ea128c431077d 0xb5a11dc119006a 0xc1e13882d7853e 0x123c2bc85710451) (w 0x6a4437433f835e 0x1aec2318173005e 0x1194231813c889b 0x15045798198827b)) (q (w 0x2ab42098345027a 0x116c22b8369089a 0x15ec08683190d76 0xacc19788d30566) (w 0x15f424f8b8d078e 0x23d42bd84810cee 0xbdc138846308c2 0xc1419f810d060e))) (q (q (w 0x15dc01a85750232 0x1aec015848f0992 0x76c5b2413d8476 0x15a461084f9011e) (w 0x30342dc43698bd2 0x154403c893e889b 0x2640278cc5103a 0xda4226828f00aa)) (q (w 0x127c12a8b8d078e 0x136447a84810716 0x4f42bf85b90b8e 0xc14183833f0432) (w 0x434234823b0d76 0x46401582f7006a 0x8ee1978284827b 0x17842f482858566)))) (q (q (q (w 0xc1e24785b90b8e 0x15dc2bd82850af9 0x115c1e583070aea 0xcfc1e3826704ca) (w 0x1aec24f8305171a 0xd40868481070e 0xa1609e81190056 0x115c21989a30ab1)) (q (w 0xacc19783af0796 0xac4133882f078e 0x434232846308c2 0xd42ba820f04a6) (w 0x4f42bc89410aee 0xf92183c1190056 0x434150836310be 0xac41b4c02b006a))) (q (q (w 0x15ec142820f060e 0xac09e85791282 0x2302183c1110232 0x1aec226ccbd054e) (w 0xd408683070943 0xa1409e820f0232 0x845d743078af2 0x11844c4877515de)) (q (w 0xf1c30ac2b30b1f 0x183c1588267105e 0x15d41078253021a 0x4f44a08577006a) (w 0xc1c12a81190056 0x188e23485790afa 0x94c153861502cd 0x4f42bb80350aea))))))))) (q (q (q (q (q (q (q (q (w 0x15f418382550056 0x15e4250862308d2 0x83c08c8035021a 0x1132183c285027a) (w 0xd408686bb0bb6 0xa1409e820f0232 0x1852226c307091a 0x5140a383cd04a6)) (q (w 0xac09e894107ca 0xd4086844d0232 0x19bc3b78988879b 0x10cc207871f079a) (w 0xda437c83a30222 0x22fc138816707ca 0x4644a08035050a 0xac1588267021a))) (q (q (w 0xda609e820f089a 0xd741e58a091841 0xacc2f48255075e 0xf1c159832f0b1e) (w 0x16e42e385e10bd2 0xac4133882f06d2 0x119423184611282 0x46401a810d08d2)) (q (w 0x123c09e820f04a6 0x2794226802b060e 0xd6183848f050a 0xc1401a82a705ad) (w 0x113408c802b04e2 0x13f424684e88057 0x123c2ac4035811e 0x123c2e341198ad2)))) (q (q (q (w 0x123c2dc413d8aee 0x1ad42ba42858aea 0x1194230835685af 0x1c0c43f4307865e) (w 0x164c158814886af 0x161c158872c86bb 0x1240ef43698056 0x17942c882b08093)) (q (w 0x86a1d7c57b091a 0x86e004800f0026 0x3521e6c7a105ad 0x1edc12b846508c2) (w 0x21441af835d06d2 0x43411382230862 0x1e42a040d5860a 0x1e42aa435d8992))) (q (q (w 0xd761ae848d09ba 0xb5c1b487a1075d 0x35402482f705f6 0x88c11383050f6e) (w 0xf964b3847c81ab 0x87417f83cd075d 0x120428387b70c86 0x35419482f7021a)) (q (w 0x86c015872d0092 0xb5c3d087b6879b 0x1cb417b876d075e 0x6aa226c21b0056) (w 0x11f605e80b70176 0x1502250c31912b5 0x113227ec555091a 0x4341e6847d0942))))) (q (q (q (q (w 0x1e845fe43cd8092 0xac4004858b0b1a 0xc0402482f706d2 0xc4c3294369879a) (w 0x1a042d985d30b82 0x43423083690b42 0xf3418080490056 0x1e40cc8544889b)) (q (w 0x1d45ac84cd01ae 0x1e40cc854c8b1f 0x1e845bc84d501ae 0x118c06880750b1e) (w 0x11a45e0458f8056 0x16cc1ab85468b67 0x16d42ba85b7065e 0x118c230858f099e))) (q (q (w 0x16ba1abc1370712 0x66403a859f105a 0x89443f887b01ae 0x229c2a445478206) (w 0x40c1ab854709a2 0x864204839d03b2 0x240c1e5840d044a 0x117419486f90712)) (q (w 0x4341b183190e8a 0x1241e68301089a 0x118c01582f701aa 0xac2cf4547845a) (w 0x40c1ab85af0a8e 0x1241e5840d03b2 0x240c204839d05ee 0xd8c3a2845d0df2)))) (q (q (q (w 0xc6419482250432 0xf34180810d089a 0x40c1ab85c301aa 0x102420681d9073a) (w 0x240c3a2845d0796 0x86418c83630df2 0xbdc086844d044a 0xc0402480d50652)) (q (w 0x31b41884357879a 0x177c2b286c504ae 0xac23085a30b86 0x1e8449885c4873b) (w 0x11362328463045a 0x15122a3c61b17bd 0xacc1978547047a 0x11342cf85a5099a))) (q (q (w 0x8f6015846508c6 0x8f45ac87a1143d 0x102422f8841073a 0xe9c1d1834501be) (w 0x6dc1b4831906c6 0xd5c24084330a0e 0x43402483cd0602 0x12619482f70056)) (q (w 0x76409380350ea9 0xd5e09c84ba847b 0xf94202858303fa 0xbdc231823d11f2) (w 0x7643ee83cb0292 0x38c1a2843108ba 0xe2412a835101b6 0x86c06a83290c86)))))) (q (q (q (q (q (w 0xeb40b3824b08fa 0x1edc234810d0092 0x8f602483ad02ce 0x92e2f2848d0af5) (w 0x92c232874109f9 0xe2412a802b17ca 0xe8c1d5813708d2 0xeb40b38329047a)) (q (w 0x37406b87510092 0x59c22e81030356 0x1242188745075a 0xca411e83ab021a) (w 0x150445681e886d3 0xda416b8a4f114e 0xe2417b802b0992 0x40c0d580dd0746))) (q (q (w 0x1d141d6816708ba 0xeac08680490862 0x49a1b4c329047a 0x4dc456839d96c2) (w 0x45a1e6c46904aa 0x123462c83cd16f6 0x9540d580dd06d2 0xeac1c481370206)) (q (w 0x1d1422e823d0746 0x10c4015846908ca 0x59c0a48329021a 0xeba11ec049075a) (w 0xac39682f704f6 0x11f43b682d709fa 0x1241d681670436 0xda60158c5884f7)))) (q (q (q (w 0xeb40b3827b09b9 0xd5c2c1427b8092 0xd5e02483ad02ce 0xb7415787d10739) (w 0xd5c24f824b045a 0xbdc231836904f6 0xb5c0a4802b0e5a 0x43411e83630eda)) (q (w 0xeb40b3821b08fa 0x9ee23482550092 0xac23286870f6d 0x1234527846904aa) (w 0xd8c3b6802b04f6 0x86c23e810d047a 0x9ee02483ad02ce 0xf0c1578af70495))) (q (q (w 0x51c0d583d902e2 0xb5c13d83890dda 0xd941b1876d0452 0x35417b8463047a) (w 0xac396810d0862 0xeb40b3847d0436 0x1782024c3250092 0xacc16f40d5891e)) (q (w 0x35606a857a8357 0xf1c11ec4311719 0xbdc24f80d50f42 0x1aec1828301050a) (w 0x12409e810d0092 0x15cc24785a684f7 0x12413d82dd8056 0x9ee473857c8093))))) (q (q (q (q (w 0x234411582970aee 0x124195802b0d12 0x1aec024810d0996 0x8ac14e827a86af) (w 0xc5c06388d1094e 0x15fc024802b021a 0x2af4162427b8aee 0xbc419f8821105e)) (q (w 0x21434482f30c92 0x43413d832b06ae 0x9ee35d80490056 0xa7406a87fd0af9) (w 0x9ec142857f094e 0x95c2f4427b8aee 0xd5e11680d4867f 0xd5c1b4c8e70bd1))) (q (q (w 0xcac14b827b091e 0xda21cec13d0092 0x4f4024832b052e 0xba1b4c27b091e) (w 0x132c48b81a90216 0x2344346882f0896 0x16e434483690456 0x1aec015810d073a)) (q (w 0x124195827b091e 0xcb419e80d4805f 0x10c435c8b8d068a 0xc5c35d846508c6) (w 0x356086802f0092 0x17a4196c2570e51 0x9ec247813d0626 0xbc06a83c70912)))) (q (q (q (w 0xc2a06ac28506ae 0x4f41898461067e 0x4f613d848f005e 0x15443c081530231) (w 0x1d4042807d012e 0x67409e82af0f16 0x104420b8453088a 0x31c1e388d10486)) (q (w 0x19b418b831901aa 0x123c2ca85d5005e 0xac08686bb04f6 0x113c0a5402f8092) (w 0x1acc20883dd01ab 0x12408683130e9e 0x23dc518832b005e 0x466024802b1016))) (q (q (w 0x14fc263871d0ac9 0x11a412a84630232 0x46602482f100ea 0x1240db82f1010a) (w 0x4f601780c3075a 0x2b6420884530f01 0x52c38984fc8297 0x88455c80970626)) (q (w 0x28c4042807d043e 0x12401582f11016 0x11a40618255075a 0x7f20a5c02f021a) (w 0x3ac07380a103c2 0x4e40258115022e 0x16d435984ad033a 0x52c16b85b10b6e))))))) (q (q (q (q (q (q (w 0x1240868465027a 0xadc159820b055e 0x11a401780c304aa 0xbc06181188143) (w 0x52c02482f1010a 0xeb415780a109de 0x2cd42c540a18566 0x15f4305857a81cf)) (q (w 0x11a412a846508c6 0x150402482ed0456 0x2842ba82f1010a 0xbc02480c301ce) (w 0x1042050c2b3055e 0x238c40540eb9462 0xac08680eb0886 0x45602482ed0902))) (q (q (w 0x13f409383e502a5 0xbc403a8085022a 0x28421980e7036e 0xabc0178049021a) (w 0x102c06a40a18566 0x2e1c35982b51572 0x4341ed83dd0092 0x4343598a8501ab)) (q (w 0x2cd440541158092 0xac06a80ea8233 0x1241788085166a 0x10c41e887c6827b) (w 0x118401a830e8297 0x6120a9c14904ae 0x1f4427e83e506ba 0xf240a88153024e)))) (q (q (q (w 0x10c42348463093e 0x2ae406382d70626 0xbc024810d10a2 0x77c015821b08fa) (w 0xbc15780a102ce 0x17c0b8806e82a7 0xc5c1eb82d90786 0x10c441a405f8862)) (q (w 0x2ae422782db021a 0x54c02481df00be 0x59c10d847d021a 0x17e01782af0142) (w 0x31c195839910d5 0x77c0a9805f05ae 0xac08680a102ce 0x171202fc02f0092))) (q (q (w 0x170c1a285af116e 0x2ae41ed841101d6 0x2ce437d40a1970e 0x5d400b832f013e) (w 0xeac013891d0b86 0x11143b080c3027a 0xf2c06a8453089e 0xc9c1a484110b8a)) (q (w 0x11845c380a10cda 0x124015846508c6 0x17c3db8167021a 0x17c2c6802f055e) (w 0x28655f82c080bf 0x19b42c986130b19 0xd241cf832b0626 0x1a3c2b240d5866e))))) (q (q (q (q (w 0xcac1cc831118da 0xd7c12b83071142 0xbc02f816701aa 0x3ae230810d0092) (w 0x17c06a88a11571 0xbc19b858d08c2 0xc7c075810d0092 0x124017805f01aa)) (q (w 0x2daa075c461021a 0x35419b80eb0b26 0x434024802f00be 0x1ff42c940d588c2) (w 0x2ae42c880e70b1a 0xcac14b84110672 0xcb42c940eb863e 0x17c11d41538b1a))) (q (q (w 0x6161e5802f02ce 0x11840c286130b85 0x7420c2c31300be 0x7862318461111a) (w 0x17140f087e50acd 0x37448e818509ee 0x30c0a982b50756 0xc7c0b3805f082e)) (q (w 0x111419c83cb0626 0xbc06a80eb08a6 0x124208810d0092 0x2aec197859281d7) (w 0x1acc2c880e7045a 0x164a0a9c3450816 0x1644073822d1262 0x1bc16382d8830b)))) (q (q (q (w 0x118c45b406f8f4e 0x214c18e420b88ca 0x119410584b30b86 0x214c190420b88d2) (w 0x6dc10585df096a 0x7a41a0806f0dbe 0xe842198173022a 0x2ae422b845f052e)) (q (w 0x10540c2866d0656 0xeb4015846908c6 0x54c1a48335068a 0xbc0b380d501d6) (w 0x456232810d0092 0x19b42c8842701cd 0x54c08a848108ae 0x3ac1a283350692))) (q (q (w 0x434232816701aa 0x52206ac02f0092 0x17c23083130c26 0x120a075c0d50f6e) (w 0x3ac19584570732 0x3ae0868049005e 0xf2c12588ab0291 0x17c231846101d6)) (q (w 0x1ff416b40eb81aa 0x2ae414b88e50f6e 0xbc23e821b0656 0x3ac0ef810d0092) (w 0x127c06a81490496 0x95c57882d6805f 0xbc18987b7018e 0x17c01584610292)))))) (q (q (q (q (q (w 0xbe06a80eb03be 0x5243db80350d4d 0x3540178433024e 0xbe086846100be) (w 0x1aca01ac8a10755 0xf74195872502e6 0x151420082ba80bf 0x19c04f40d58b46)) (q (w 0x2c002805b0cf2 0x186c51d40eb80f6 0x67406a806f01d6 0x2d64359855d0682) (w 0xd2c1cd83a10866 0x118c18f8457068a 0x17c1d6846908ca 0x1694197832b0556))) (q (q (w 0x161c55c85a307b6 0x59c024810d0b42 0xbc16e802b0e5a 0x35609c81fc80df) (w 0x35412a887114a5 0xe645ac8419033a 0x1bc1af8365073e 0x168c2d281d9065e)) (q (w 0x17c1ed84ab0e4a 0x1194230832b1572 0x1cb40b3857308d2 0xb7401585870b42) (w 0x17e0868049005e 0xc9c1c488a10ce1 0x161c02f866d0692 0x1cb408685a10092)))) (q (q (q (w 0x1be01782dd0056 0x2d642ae80fd0ddd 0x67406e83dd0306 0x1bc12a86b30822) (w 0xc9c01a84690a8a 0xeb402f866d0692 0x1242c3872d02ce 0x168c08682dd0b42)) (q (w 0x2c12037c02b005e 0x9c159801703c2 0x3ac162813d0b3a 0x111407e814502ea) (w 0x10445ac83cb08a6 0xeb40378761121e 0xd42cf831702ce 0x161c3368349064e))) (q (q (w 0xac396805f0b42 0x434024802f05ba 0x9e0498bf4802f 0x119a015cb5d08cd) (w 0x21f42b0402f802e 0x109423340358ad6 0x17e5e6802e8093 0x2412037c61104a9)) (q (w 0x119a06ac0050102 0x16a2075c52b03ea 0x10c42ae8c7f0fa6 0x1572086c5a30866) (w 0x24b40ec81e7174a 0x2d6420a819d021a 0x119a086c761184a 0x289a08ac0710852))))) (q (q (q (q (w 0x79c0758389028a 0x16a463f81150aba 0x2d6408683d11882 0x2f4c2c38761184a) (w 0x5c2b9810d07a2 0x31fc3a640eb854a 0x3ac20d84330aba 0x5c08683d11882)) (q (w 0x119a075c2a50ae6 0x45620d810d98fe 0x7cc08a83d10cc1 0x3ac2a287770ae6) (w 0x119a08ac017054a 0x15143bb857303e6 0x31fc00b82a501d6 0x4545e940eb854a))) (q (q (w 0x3ae15280eb093e 0x119a08acbff0ae5 0x79c5074127890e 0x52600b8800827b) (w 0x119a0a9c42d04e9 0x10d449441678dce 0x60e189870082eb 0x20ea0c2c05703d5)) (q (w 0x107c09341df82e6 0x7865e58466824f 0x16da0f5c60d0b5d 0x7820fec5af0c1a) (w 0xdd40fe41e194ee 0x2ba400b8bcb0b6a 0x116c1ed814c83fb 0xdcc093420b8656)))) (q (q (q (w 0x7f40fb85b8824f 0x2edc233421b888e 0x2fb45e5801715d2 0x2e9c0f0821b8436) (w 0x16ec5ce821b0a5a 0x86e1bf846683c3 0x111c65a801703c1 0x7aa0f0c1fd0b72)) (q (w 0x2ba429685b706fe 0x7860f08bcb002e 0x86a0f5c99503a5 0x30740f541fd883e) (w 0x56c05c8435093e 0x8ee3b6875a8437 0x2502125c99d0a9d 0x9d614882930482))) (q (q (w 0x9ee20884451551 0x10cc2ca830912c9 0x79c6014285819e 0xa16064828503ca) (w 0x65a15dc63308cd 0x17544798c0302e6 0x33c18442c18192 0x107461f82ba85af)) (q (w 0x169c52c85c685b3 0x27c35585b9008a 0x1eac2f482d918f6 0xb0407f801705ae) (w 0x185a142c2850bc2 0x33c07681cf0316 0x49404f42c1850a 0x175416088f3039e)))))))) (q (q (q (q (q (w 0x33c18482850192 0x17a2160c199050b 0x40c60140498092 0xb5e0b9812f14a6) (w 0x5442f08a450bd1 0x171c159847708e2 0x1e742f88c7b0b72 0xb66142819b050a)) (q (w 0x5541428053190d 0x57c28c85d50582 0xdc402442dd8d42 0x1e742f88c3705ba) (w 0x12600b82d9050a 0x17f42128c3f08cd 0xb643ce85f10bd2 0x300c0768b99002e))) (q (q (w 0x55416080490352 0xa14350815f0a32 0x1d62024c2850336 0x1ec04085190612) (w 0x120436c42858092 0x1ec04082850a32 0x63460180dd0092 0x53c52342c18092)) (q (w 0xb7603d804885b3 0x2c40798031039d 0x6342ca801905ba 0x2942018c1730092) (w 0x2d407982d90902 0xb6624081348163 0xc4058817d14a2 0x1240c785950582)))) (q (q (q (w 0xb5c04e81ce8063 0x63c2ea8481190e 0x3b405c8049031a 0x1240c682850062) (w 0xbe40d585c68063 0x1d404284d90b72 0x30dc2f880490be6 0x73a058c28502c2)) (q (w 0x20f409a81910612 0x2d1428c804d0092 0x6ae024883d0062 0x6ac0ec824f09f1) (w 0x10d42fa85f10b8e 0x17cc05884810866 0x6ae4588ca28163 0x5f2127c0f311f2))) (q (q (w 0x1654058828581e6 0x16545c240b18092 0x2ab2160c0310092 0x73c5fa883702f6) (w 0x1242ea81910192 0xc243d580b10062 0xb5e16080f30006 0x105c17b893f0b8d)) (q (w 0x7540818c0301be 0x4d409681550902 0x1eac2f882d7032a 0x214184804d0b72) (w 0x2c4018804900ea 0xc616080f30006 0x1262f7831509ed 0x8e2058c2f9113d))))) (q (q (w 0x18449c40df87e2 0x244c01c89fc80c3 0x17fc0c042c183aa 0xb5e0a2887a8303) (w 0xb760aa8cbf1476 0xc1e24181c90269 0xcbc2c683f3180d 0x144c5e684950a2e)) (w 0x57c053830982c2 0x31193ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,149742021958992351863936548954799769665553),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(11,129),(15,68915671629080378624761991),(19,9335079424828693086347),(20,14429921343),(21,576527830432071727),(23,67078129041470),(24,1080966727188471920),(26,8929061851789487849530),(30,524351),(33,4888650036508116837557582724972683),(35,72846562245844626656739504),(36,138545579401307),(47,133048826708030),(48,1126003273486229651),(49,8781492448434473582734),(55,12215238702),(56,516155),(80,8929197025757329211592),(81,873790146729820294),(82,873792345753075846),(83,873796743799586950),(84,124804368777350),(85,14315123789751604543522),(86,9150458859502760444038),(87,873793445264703622),(88,4464643538427195088921),(95,107214464712872),(97,16779190447),(99,133605495595214),(104,73147612676718223120064534),(105,100066833784966),(106,1089973376687325319),(111,16241320039),(112,75264524646608068895432873),(115,14497112150),(117,1139547611097399374),(122,102266259734699),(123,95669055742090),(124,102266125508746),(125,102266259726474),(130,32341680539510592244146190),(132,7932942225992777425031),(134,927811900170747966),(137,309520977762821076142776508458),(138,1117005969499996217),(140,972895731106562248),(141,6789226075725338370219),(145,9150688575523980214422),(147,563014832191529022),(158,9335178522163913646253),(164,517974437468495934),(165,139104933011666),(166,1026937277300465858),(169,7895701909539847266318),(179,8929187972372612628542),(180,1089971177462849682),(181,1089973376486105234),(184,1139548159443640499),(186,1094478076094898330),(190,873798944500670602),(192,72846562308902719162171568),(193,66797874463208162963890283),(194,7637794315863743086727),(195,113813011087535),(196,4612167953620597694493),(207,4058747614811778531342),(213,8965959893569682727050),(214,4464621029226359283768),(215,1080980472493310064),(218,549472143847866410),(219,14362820694),(220,65289927034748691030958154),(221,3800425643785434161174),(222,544997684567400496),(226,118210855911559),(230,13087727702),(239,136904768463029),(240,14362787926),(245,9224218816401005461676),(246,621512700768937932344320868486),(248,36876296268389995665547306),(251,139104395681967),(252,134156727763122),(253,4243233078744013488178),(254,4722929497701433720879),(255,4722897970854976249918),(260,2028466290842674116885172300431366),(261,5132068675007560284615060988903612),(265,1139547611231822045),(266,136353267253359),(269,133603213615278),(282,8781614063769106333896),(284,16241320050),(285,72846193337989148746285250),(286,9335174031210079502548),(290,136903225057464),(293,6715029224029075980314),(294,36876480731318336772235290),(295,73449143452635238231269527),(296,1139544862452629714),(298,11677450286),(300,136903627784342),(302,14832746699),(303,13691871370),(304,13826089098),(310,9224466514930870706315),(313,1094478076094898346),(314,71939498977782876071387278),(315,495439944778039310),(316,644075225155715142),(317,9261387048867591815369),(318,132505044336838),(319,36876480744837930874830890),(320,118761685377159),(321,113809789468807),(322,7158178974346683703447),(323,9224322399191897948307),(324,16644513965),(325,138552290541679),(326,9187577552375257735339),(332,76473745663681218024734920),(338,1139547611097399503),(340,5111783787105572517278840906072247),(344,1121521666105114818),(346,1085492868750647490),(349,1080934287501344830),(352,41543283714065000521420313004850102438),(353,117661972979858),(354,133055135768722),(355,133055269986450),(361,62568811067091976142807174),(363,72846193157825370428661928),(364,1130499725147291790),(366,596756014607177867081553363110),(367,531473140380483606),(368,531473140380385302),(369,531472590289027094),(375,74962293218737005824442568),(387,8781492450634100949134),(388,482853139355679846709182120023),(389,549489738181656650),(390,549489738181656602),(391,549489738181591066),(392,6899906540715606360198),(399,1139547610493419733),(400,463918595744325646),(408,8965959893570152480902),(417,463924642387058726),(422,1135039059975479354),(423,131957033337000),(424,136355079848104),(425,1117024664621293736),(426,599227664367703668764670345363),(428,36876480744838482845556778),(437,138554573168812),(438,131957301805227),(439,76171219038349435975999696),(443,136355548946544),(456,8596714223584733315110),(457,136351656632426),(458,4722875449006535335984),(459,4722875446807511826479),(472,36876591452328371157786674),(474,302093037140544497380322107442),(476,9187564030580655333545),(495,75868987583448527729828048),(496,76473708765686720051503284),(497,1117027414004367540),(498,16644489273),(499,76171551124784806201032882),(500,1117024656970113136),(511,7489927583114235363354),(513,138554571751483),(529,16912957563),(541,918844286824349742),(542,532372856547274895651708911754),(549,1139547611231649980),(563,576527830432464958),(567,9150404786065225793596),(570,968375087236817043),(572,16711983286),(575,9150161587290858438718),(578,12214788186),(584,14351864145614343323654),(585,8781614063219014484102),(586,80273610948710),(587,138554572284025),(588,1135007169977966695),(591,227),(592,9335178537559559905485),(596,562985691509096496),(600,118761216106634),(603,64987437582168918919798847),(608,80273610948632),(610,12214788120),(613,9335174031209676865718),(617,136353267245134),(623,9187568538578396356792),(624,80273610948636),(640,562999986703786013),(641,819735405792378934),(642,837749804301860922),(643,132507124932816),(644,102266997989527),(645,927821796849270862),(647,963869287847886934),(648,80273610948698),(649,1089951383434608754),(651,80273610948714),(652,1080944184179867760),(654,1116972981198831736),(655,75566829811910882765136006),(656,1135006073687965820),(659,34156102471265843266838545),(667,131953073193023),(687,1117010367815032890),(766,16107815023),(767,1026942225639678146),(768,1071970524325290126),(769,544997684231815238),(770,8781523974182225010827),(771,16107552879),(772,576496490189807633),(775,9187505488733436240066),(776,12215238719),(777,4501487489728901693519),(780,544971292731129894),(781,6161744005855139651682),(782,594267438519762566377617440797),(783,8781623074816718921863),(784,1026938926433427591),(786,101717040849064),(787,9335174031210079281335),(788,62126769504303),(789,12483674175),(790,1523835),(791,102266795728959),(792,16644751479),(793,1966191),(794,16644489335),(795,136351656640631),(796,4612167953620799184925),(797,102266258858047),(798,8965991420966902775942),(799,118209782169742),(800,7896143326083057836171),(801,5132063720829920474772775296893122),(802,1135043461982617785),(803,1130536013192077488),(805,1121530463741739208),(806,74960116007477669003788350),(807,133605160050835),(808,8892357580805304279174),(809,36876480731318886796550223),(811,1085498367919587535),(812,76171477315281164759933111),(813,963850593868234838),(814,819733752497750062),(815,9297816617319285096494),(817,576496490458341424),(818,1117024661198004336),(819,6973445756352803037209),(820,1134987379708313724),(821,80273610948672),(822,1139536064882999490),(825,1007640),(826,16778911919),(828,824256600021844102),(830,698116772289273935),(831,133055336538247),(832,139105000005852),(833,1117005969500332110),(834,1085469777194246313),(836,131955691233486),(837,139105000005820),(838,1139547611231617208),(839,16980492475),(840,1126033512875180210),(841,137455262802098),(842,76473524289234387064185026),(843,80273946034240),(844,78624410157102),(845,7932924192900087103622),(846,102814740168794),(847,96217603424395),(848,102816082477195),(850,7158178969948368552070),(851,4501487489178541875226),(853,113811198787734),(855,1139547611231699122),(856,1080963973643624487),(857,9335174030109896622264),(859,1135022013384884302),(862,117661167575174),(863,16107724911),(864,68723772203067),(866,133047752777811),(867,138542827675707),(869,102261427019837),(870,8781492448434473517195),(871,619043468786133761089082613823),(872,1135002767971557422),(873,783706608773414958),(874,13825335360),(875,76171477306280563984392392),(876,1071959527463968907),(877,932347939015483531),(878,8928737604162330157121),(879,972895731307700371),(880,95668787273862),(881,76171477306280561836654760),(882,2064507),(883,16242098295),(884,16711983288),(885,102816686727315),(887,76473487157030168680571050),(888,563016481593032760),(889,16643973226),(890,9039481123398356762680),(891,8781469930436605100166),(893,12483518599),(895,972895730905047175),(898,5071204103247183447985966744797240),(899,138554371571884),(900,3947959051882494025745),(901,8744306190573187448874),(902,1126002723596443802),(903,508942495712141337),(904,6161744005855072501830),(906,8855364996967502241846),(907,563012083009683516),(908,8781587041617827709063),(909,4464503913093844484121),(912,589312355476981717459817447484),(913,851250702679785528),(915,563016481593065532),(916,517964540790063178),(917,138551150149809),(920,589328374629706489465985630350),(921,8892357580805304344770),(922,623978908260229533159916683398),(923,1126033512673812693),(924,66524816007216),(925,7933027793835337629843),(926,13825335386),(927,1117027414004408500),(929,5571448169104933314598),(931,1071960626908471438),(932,1071952929991499918),(933,1085498366912733360),(934,576527830432464955),(937,932341339932147846),(939,1139544311555596466),(941,132505916866767),(942,113809252540462),(943,619026543492491636319801819192),(944,1121528812863414441),(945,16106528815),(946,75566829811910882765193350),(947,9298280542513307254996),(948,38690090871222506590363704),(949,16643973184),(950,1026940026482163906),(952,76473745663674068514472104),(953,4722911481653858361406),(954,119311374540934),(955,113261912449102),(956,131953543487656),(957,12214788202),(958,131953610121328),(959,1026942225236975816),(961,118211393167510),(962,118211594215559),(963,563012083009585200),(964,1116958132892311611),(965,8412710711340798935190),(966,8412710711340798976150),(967,114363102478511),(968,1094478076094660755),(969,1085485721589465289),(970,9335178534808968667314),(973,103916332548273),(974,1094477526070509718),(975,1126034609567867050),(976,4243215057748501389391),(977,977399330868134008),(978,32342566113845914806902847),(980,76473782579687914745594029),(981,1094477526070542490),(982,134706416476306),(983,76473782579687914410311897),(984,1080992018103337110),(985,118209782366271),(986,16913416315),(988,16644874359),(989,508963937799643153),(990,73753441132045027646038194),(992,4722929492202801815581),(996,1126033512673747122),(997,576496490391142429),(998,136905573990569),(999,16107135088),(1000,1094498968359362743),(1002,4501523518525920698394),(1003,4888650044064862661540323073261762),(1004,1085463729074946190),(1005,16309403835),(1006,1139544862452711644),(1007,9335079443522672844994),(1008,1071971074416271499),(1009,11677458456),(1011,4722915988552020713534),(1013,1099011914909311159),(1014,9298280526019022127305),(1015,1103448435065348152),(1016,97318457368710),(1017,131955691249870),(1018,113809789468811),(1019,9187577559523492823249),(1020,576523981403512894),(1021,76473782579687914410311892),(1022,3948067152569081397327),(1025,118761685926023),(1026,1071971074416656519),(1027,9298262528113656627335),(1028,576525630872313915),(1030,75868987583445777339998395),(1031,4722897966455654572094),(1032,9187577558973133021384),(1033,136903963369680),(1034,12483674158),(1035,1089975025887764626),(1037,828762948696916136),(1039,8781614063769106317451),(1040,15906570445),(1041,9335178535360402260172),(1042,576523981403512891),(1043,5071204093573932203134266942660634),(1044,4722884455656503885871),(1046,4353949563736952528918),(1047,1139547611231781084),(1048,6899906537966760255622),(1049,68723839295536),(1052,133049497419838),(1055,9187446938089788342466),(1057,1071971074416672966),(1058,35667370430758769427931215),(1059,4722915986902954262575),(1060,1071953480082833543),(1061,1094473127419191359),(1062,968369587530244159),(1063,8929061902373466005673),(1067,619026846056059979354845438031),(1068,544971293200973849),(1069,7932942225442417565830),(1070,9298285015872874889370),(1072,136355683942519),(1074,1076430687873974334),(1075,824256599686299783),(1076,4612194984014522081328),(1077,16980533486),(1082,8781587041621317828747),(1084,76472970801336635897733314),(1085,1026919683100868776),(1086,517964540790104138),(1087,828762948696940718),(1089,1139544312495382732),(1091,9224214307853307166858),(1092,36573806464478319221088278),(1094,6604483882421530288210),(1095,1085463729074946187),(1096,124806851911818),(1097,14564352151),(1098,9224471048769685340372),(1101,1089941486487584830),(1102,810743601982406702),(1105,133603012305043),(1106,3712052378170168827655000110358554),(1111,16779190479),(1112,116009685147786),(1118,9224214310601817776275),(1119,71938982410396519154385035),(1122,4353949565386219896854),(1123,4612231017210325770269),(1124,824254399454986286),(1125,4464643538427194843158),(1126,71938244396500788295458962),(1127,680108420758126662),(1128,1089989871509602502),(1131,968374537145401478),(1132,58639802162356030840946826),(1136,465521978879489530049099808910),(1137,1085498367919333575),(1139,481935193277063238),(1140,124806650757288),(1141,7969961828675201712262),(1142,833236304170303548),(1143,75566792792319196128297106),(1144,16711983319),(1145,8412557571359201657000),(1147,133055337078985),(1148,1094477526137757862),(1149,76471531802160004332847150),(1150,76169300311222052193616014),(1151,68725718605888),(1152,1094492369746059410),(1153,9335178535360469369037),(1155,616566986126356214876518875309),(1156,9187505488733838868674),(1159,1139547610493149365),(1161,75566792796825545340256426),(1162,842273746773524627),(1163,1121529912375042229),(1167,117109666349102),(1169,9297996782743446888502),(1170,1071970524056371338),(1171,9335178535360200933549),(1174,9335178535360469106861),(1175,1026919682631073959),(1178,1139547611030290645),(1179,76473745672681269380055234),(1182,1071971074416402571),(1183,517963990832963606),(1185,1094493471136735379),(1186,9298244511517264969931),(1187,623997044324460250020454170818),(1188,1071971074416656523),(1189,1071971074416681099),(1192,851282596369686674),(1194,1130537113307701449),(1195,6604483882421463040082),(1196,133055471313042),(1198,12214820918),(1199,626472622208523625060424384684),(1200,968374537145409671),(1202,619028659481759492426704306310),(1206,71939498950755776856178823),(1207,1126002723327918234),(1208,819754099772031039),(1211,968373985577353270),(1212,119311374639250),(1213,131953610055734),(1214,7637771797866612899974),(1215,4501298320399321505818),(1216,8781487944834846146698),(1217,9003105606938620502163),(1218,1139540462862303419),(1219,12214722614),(1220,114363102445743),(1222,842273196279382070),(1227,1126003273486385299),(1230,481935743771074586),(1232,7969961822627082592394),(1234,1117025214578155693),(1236,4722659250934311739417),(1241,7158165463547801387146),(1242,1089989321216409735),(1243,873796744135131270),(1247,35667554925223303646330918),(1248,968389382431228047),(1249,968389382431228038),(1250,75566792792319196463841419),(1251,563012080190840849),(1252,70427825131357038657519750),(1253,6161743979463571816470),(1254,71938244391981243870298246),(1255,13893132463),(1258,1134975281925840971),(1260,113811936952455),(1263,9261233907786281304210),(1265,35667554925223303713710118),(1270,7933027793832921579583),(1271,73146875099734884410867855),(1273,1071974922707345558),(1274,100615448510550),(1275,117659959222411),(1276,7637789816663504404615),(1278,873799495061913738),(1281,1135039611141693582),(1282,8892294527661272064134),(1283,1089970077414260850),(1285,100615448510488),(1289,75264598469619758292181192),(1292,6899906536318566621334),(1293,589315982734204546948254580878),(1294,128107467563142),(1297,71939498793112749145948328),(1298,837768498281513018),(1300,36876591452328370083913778),(1302,6752183951195412414550),(1303,4612194984015260295197),(1305,98967590600768),(1306,71938244428025984411877514),(1307,76171551124784806201073842),(1308,96217066496064),(1310,9298244511517264707756),(1311,4501523517975896342554),(1315,1071953480082833547),(1317,102814740168768),(1323,936862533691826311),(1326,121510397894802),(1329,118209245298823),(1331,833262149740863630),(1332,453139858034552657618440110166),(1333,977399329055998120),(1337,8818512056613516525702),(1338,8966086007002491936902),(1340,96217066496016),(1341,136903627686038),(1342,73147945028910507017592978),(1343,810743601982406719),(1344,12214329360),(1347,968374534997622918),(1348,12214681663),(1349,56523739179596072250032191),(1350,1139547611231781052),(1352,824256600088952967),(1353,8929192518855072825478),(1354,932353986262057098),(1356,8781492448434473623694),(1357,9335151511560124850348),(1359,12214648895),(1360,12214329372),(1361,12214550591),(1362,138550679928895),(1364,16913244361),(1365,1071953480082710663),(1367,8781487945385206186150),(1368,1071958978312134825),(1369,9187564045973885362352),(1370,38690090857708407696777278),(1371,74962293209714411527602344),(1372,8892357585203820658882),(1379,8855378519866314449039),(1380,9150242661980829327447),(1382,7158165463545855164550),(1383,599227966377824668435694911638),(1384,134704335896755),(1386,4612194984014522097681),(1389,292188609947429303471884066854),(1391,3948013104425213616154),(1392,56523739179593322934091839),(1393,391858252256108566),(1394,6457112607209724887118),(1395,619028659481759488027248484486),(1397,517963990832963654),(1400,4501419935184466886730),(1401,680106771759169623),(1402,38690090857706758429335614),(1404,1121529362552316105),(1405,481939042305957930),(1406,113812742463626),(1407,14832722075),(1408,73146875099735434166681735),(1411,128106460790951),(1412,8781717634463827353766),(1413,130305752514731),(1414,9187577558970179969174),(1417,103916131229846),(1418,68915745411550324989280394),(1419,132507124932784),(1420,1135020364117237831),(1421,101167351849095),(1422,71938982405888517386354822),(1423,7896138804887351804038),(1424,1126033512673271955),(1425,133602945056915),(1427,828762948696924295),(1431,4612194984015327404061),(1432,1094477526137757831),(1433,1139544861982556347),(1434,14497276099),(1437,4464630029828476837910),(1438,5132063722038993922369994127515820),(1439,66800826311598559263309959),(1440,9298262511619103187123),(1443,626472622208523625060424384689),(1445,9298280542513306992820),(1447,1139513522210095258),(1449,98967590600810),(1450,1026919682631098536),(1452,927840490828922958),(1454,909359),(1455,4243233079294843084879),(1457,56219293773093160262164538),(1463,12483256435),(1465,837769589873303595),(1468,98967590600806),(1470,549472143847866394),(1471,1139544311555645621),(1472,5030639288877022623496438497558675),(1473,299617156619161784526542594073),(1475,16711983320),(1477,7637825843259553996934),(1479,13825335343),(1482,71938244446045332871446703),(1483,15369617519),(1484,932341341542989959),(1487,8781582520977380950155),(1488,97315168198715),(1489,563012080190840879),(1492,8892294512816187367510),(1496,8781582524275915833486),(1497,9224466535823403532434),(1501,8412706208291061620930),(1503,355820107844632593),(1506,9298262516566905512115),(1509,14362787959),(1510,1982587),(1514,12483158074),(1515,13825433678),(1516,138554572234864),(1517,1139544311555612853),(1521,842273747310395539),(1523,783706608773414975),(1524,8929151968862079213614),(1529,136351656632348),(1530,76472970648196653763477643),(1531,1139547609419653304),(1536,7158178965549248299142),(1538,75566866831521260429058230),(1540,1067478468093370536),(1541,1007680),(1543,1026919682966642856),(1544,12214788211),(1547,136351656632410),(1548,16644006008),(1549,1007718),(1551,102266796204086),(1553,7986897002),(1554,1139547609419407541),(1555,9150548929847785488503),(1556,138552827412599),(1557,16241320000),(1559,8965959893569615552647),(1560,7933045820878902190230),(1561,136351925067834),(1562,16644980855),(1564,138554707394746),(1566,131949382230128),(1568,133054732361806),(1570,9335174031210079256727),(1571,9335174031211018780839),(1573,14362271850),(1575,131955757604976),(1581,1126033511868154002),(1586,102262970753082),(1587,49483862368327),(1589,117655865213017),(1590,6845587483),(1591,7158178974346951868550),(1592,117655865180249),(1593,16241279087),(1594,16912449647),(1595,909340),(1596,909402),(1597,968376736504209471),(1599,1687663),(1602,968376736571383955),(1603,589328374371474593181169139854),(1604,8892402600856377434251),(1605,1094492919300546707),(1607,102816619479187),(1609,619028659481759492425294889094),(1610,73450656225275166661820566),(1612,8966135550998922846354),(1613,102814740168732),(1614,837749804301860987),(1615,932356186829086862),(1617,133604757168311),(1619,9150427334306979594359),(1620,968374536943911051),(1621,932345739924947091),(1622,1116995522328051832),(1624,80273610948719),(1628,9224466535821323124883),(1631,1085468127255675049),(1633,8781523978030515675274),(1634,626456299680519723188659241094),(1635,73147797450454318183530630),(1637,8781614063215860342918),(1638,5091397374216867697299875068723335),(1639,4464621029225755320337),(1641,1117025212699369670),(1642,9224466535823470682259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167218ec60708cd 0x16a42d285a3076a 0xc9e3738bcd0b3e 0x2312196c3f30471) (w 0x183c49a433d845a 0x10cc09e433f829a 0x204188413d8632 0xd0607982dc8623)) (q (w 0x17121abc01702cd 0x14ba1aec5c90762 0xda629c852d127e 0x119c0fac1f50079) (w 0xaa463f836906ff 0x5c373800f0452 0x1d418282f70f6a 0x28740c883410692))) (q (q (w 0x2d2c18880850006 0x5840c681550dd2 0x247c63f837e8553 0x10545e28b410eb6) (w 0x1b9c00b87b50552 0x634374834102c2 0xaa618880850322 0x2f341b48b5d06fd)) (q (w 0x1d8400b82f70dce 0xd0404282a9004e 0x63403a81610dd2 0xb02154c3110322) (w 0x5c1bf42c18076 0xaa43198bcd0683 0xd2604281610dce 0xe66027838b0d99)))) (q (q (q (w 0xaa41cdc6330681 0x2145e683690dce 0x1d40c883110732 0x1204160439d82c2) (w 0x3c149828f09be 0x105c0a68a1d009e 0x9542988469123e 0x5841ce82f70692)) (q (w 0x3c001818d02aa 0x6441888399010a 0x178c49f85c28583 0x20b449f859e8623) (w 0x34606885c88693 0x1eec256439d8692 0x16d21cfc5750b3a 0x2f342dd85b70762))) (q (q (w 0xacc1ae43af8dce 0x3441aecbcd0766 0xf2c37383af0622 0x34620b841305ee) (w 0x17842d187bb0965 0xf2c1ae43118af6 0xebe0b0832d02a2 0xebc20a82f70739)) (q (w 0x3441a28311065a 0x63415482c1010a 0xc460a8816100ea 0x16a42f886dd0b01) (w 0xb0406883450622 0x1d40c682a9010a 0x16e2188c15102c2 0x3441a28311073e))))) (q (q (q (q (w 0x1d40b081510582 0x34604282a9031a 0x43a154c32d0b39 0xc145fb42c181e2) (w 0xe765c783408623 0x119a086c4230219 0xacc0fd439f986a 0x2d521d8c5bd075f)) (q (w 0x245a1d9c0d90e1a 0x69c0ac83d50f7a 0xf0e01082d2876b 0x4cc36d8aab15c9) (w 0x27321e3c38b00b2 0x15ba1e6c091030a 0x7cc01e43d78f0e 0x704433889c87b3))) (q (q (w 0x1c429281e503ce 0x117459f843a87b7 0x7440f58101027a 0x53403885250866) (w 0x14c42948469123e 0xf6c29a832f12ae 0x1b4c25b852d0566 0x24429788c90eba)) (q (w 0x14e423b84710126 0x14a4234891f029a 0x1c429285330a62 0x14ec17c836887b7) (w 0x18fc03a80d10a5a 0xda60af875d013e 0x149421984c303a6 0x14921eec3db00e2)))) (q (q (q (w 0x23121b4c07106d2 0xec147852f0456 0x11dc04f80751192 0xd52200c52d0a72) (w 0x100434c875d1192 0x7941b487b303ae 0x130c0a683db07ba 0x14c42958469123e)) (q (w 0x1c429284330a52 0x127c65c890086d3 0x14940b087b30866 0x316a1b4c36900e2) (w 0x14b21edc1610f66 0xc5423889b50faa 0x138c1ed85390a7a 0x14bc04988c90da6))) (q (q (w 0x1494291808b0122 0x1b4c3ae8ccd00e2 0x149404980911192 0x1d721edc52300e2) (w 0xf7604f80551062 0x10ec29d814d0fd9 0x14c42348b3b123e 0x14bc21a85390a52)) (q (w 0x96c261852d00ea 0x1d7424080850926 0xf7404088c900f6 0xa321eec0710a4a) (w 0x74c0eb885d02f6 0xbdc17c853b01a2 0x1c4292852f15e6 0x14b426183dd0a62)))))) (q (q (q (q (q (w 0x14e2146c523010a 0x1ec042828d1202 0xa3629180710a4a 0x324c0af8b1310b9) (w 0x1fd404f80550eba 0x14a40388525051a 0xda41ed852307ba 0x7d41ec85230a56)) (q (w 0x1a840c2898c851b 0x1d1c0a741858d56 0x2cbc2a84369839e 0x1f40f043db854e) (w 0x94c1e1887d0a06 0xf6c3c7898914ae 0x6142a084e5062a 0x10cc2a985570a92))) (q (q (w 0xe2c241854f086a 0x1c429f85450cba 0x616146811107b2 0x190455482410655) (w 0x273c120c085146a 0xf0e4c4838b00b2 0x1aac1edc08b061d 0x94c21c84710786)) (q (w 0x28645cc43c38f1e 0x1584355869d019e 0xf0c12083dd80e2 0x10e41c58059139e) (w 0x1ecc58f42419312 0x28d435589cd00ce 0xf0e02c89cf0716 0x71c0a780dd164d)))) (q (q (q (w 0x2e64099898101da 0xe2c51a86ab019e 0xf0e1e18059139e 0xda2200c61d0acd) (w 0x3cc1cc87490322 0xda635083c70126 0xa9c1e1800b0802 0x1640c280710482)) (q (w 0x90601e828d0716 0x2c1c5805906d1 0x159c56a856886d3 0xa5c1538369094a) (w 0xf40c2828d00e2 0x1dd43ad83688733 0x26241ee80850ac2 0x61403880030732))) (q (q (w 0xf721ccc313051a 0x273c0c28399146a 0xc54146838b00b2 0x280c45f42418482) (w 0x139c1b482a7140a 0x1c40408085146a 0x10e41c58059139e 0xe6614681850482)) (q (w 0x24427080cf1531 0xe6435584e70d42 0xe2c02c80710482 0xf32120c28d030a) (w 0x164355838b139e 0xf0e37d86aa8733 0x6dc24982b307fd 0x273403385610f66))))) (q (q (q (q (w 0x15bc435856b0786 0x273c23880710732 0x1aac04580590716 0x1ecc05c816a8733) (w 0xa9c35e814f10d6 0x15bc0c386010e92 0xe430280370fc2 0xe64001800b0d42)) (q (w 0x1644e780710d56 0xac420b40398716 0x63c59d856d029f 0x96c09a89c90ac2) (w 0x20403a84930076 0x1644e7838b146a 0x2140db84c70ac6 0x15bc43580710ad6))) (q (q (w 0x5ae1c5803900e2 0xa9c021880d0ce9 0x3cc1b481451392 0x28d40b580930db2) (w 0x90401c8081010a 0xe2c02c89cf030a 0xc6654039851a 0x27340678a1a8087)) (q (w 0x1c42ae85870122 0x27c01c828d030a 0x169c1c883a482d7 0x16b42cf810b145e) (w 0xcbc276803d16b2 0x75c2d481730866 0x47c09287ab039e 0x11ec23b80c10192)))) (q (q (q (w 0x157414685a5030a 0xcaa120c03900e2 0x87c3d783a5158e 0x9040cd43698446) (w 0x2440af86eb0b46 0x61403880390aba 0xe40b580530a16 0x2454285416b851a)) (q (w 0xc9a120c0530256 0x33c3ce819b02a2 0x90404f80910a16 0x1c42ae8c7b02d6) (w 0x1a8401c8185051a 0x1c401c855d051a 0x16ac17c834882d7 0x4d424081d701a2))) (q (q (w 0x1d463d859d08ee 0x24c3d585a9099a 0x1a64038855d01e6 0x5ac040807b0a16) (w 0xe41468111030a 0xbe420a85aa864f 0x2d640bd893f05ee 0x73c24087470b3e)) (q (w 0x3240c8818f03ae 0x3cc3d585a9064e 0x142c26686990126 0x5ac03a808100f6) (w 0xe42ae8c7b0b3a 0x1c41468111030a 0x5ae17487748073 0x2aba0bdc03908cd))))))) (q (q (q (q (q (q (w 0xa4a0c2ca230192 0x662131c29504c6 0x102c144428d81a2 0x9cc0808c0f0756) (w 0x2cc40d84350782 0x102c1f3429582c2 0x42c0f381030756 0xf04059881b052a)) (q (w 0xeaa14ac161086a 0x6a407183e708a2 0x7ba06ec3c101ba 0x21fc06d83ab08a2) (w 0x7ac5ac80dd11f2 0xf04061821b052a 0x10d424f87c9056a 0xe1c2c385a102c2))) (q (q (w 0x5c0bd40db8fb6 0x8c010879c81bb 0x86e00d8c2e83df 0xa5645e80ff00c1) (w 0x3fc1d988e90d21 0x3640b084350f56 0x8443e842e982e6 0x184054c0a50152)) (q (w 0x328a030c43504e6 0xba40ba432780ca 0x5d60b081970336 0xc9c0ba849f1641) (w 0x10340d842e9886a 0xba41c68c990dfe 0x5dc0cd80d90fb6 0x5840cb84350782)))) (q (q (q (w 0x5d417480db1802 0x127c3e882110336 0x33c60040db82c2 0x127c3e8821101b6) (w 0xba40b0819b02ea 0xba4042890081b7 0xdc402f40db81b6 0xc9e01c80db0dce)) (q (w 0xea21a4c0b90ddd 0xa340ca43998712 0xe661a58398851b 0x3341d9c1a90519) (w 0xa9648482a4819b 0x2f340bb849f0fd5 0x5dc127819682ef 0x2f3420d827303d6))) (q (q (w 0x79437241778172 0x2ae41c6417782ee 0x114c06d87db04e2 0x164c2e986e51126) (w 0x127c3e483c102ea 0x328c0e18bcd0836 0x118447641e5979a 0x24c28b424f88e2)) (q (w 0x93c5988197117a 0x106c0f287ab0afa 0x1b920f2c1d9179a 0x23e40648b5303ce) (w 0x93e0f28177179a 0x299c096810316a5 0x24428b821b019e 0x2f340e1824f0126))))) (q (q (q (q (w 0x1eaa10dc1e502ee 0x79410d8175050a 0x1e720f2c593179a 0x3b45a980c902fa) (w 0x106c13681770b26 0x86e5e681e504e6 0x5dc3728a8d0361 0x86c0f581010166)) (q (w 0x2f340f282730836 0x2cc4030819682ef 0x106c0f2826d02ee 0x9b40304177979a) (w 0x6ae0d58bcc80c3 0xcc24f863f1765 0x2c20d80610386 0x2cc447c81970356))) (q (q (w 0x1a743d541ab979a 0x10ac5e68b310356 0xcdc60441ab82ee 0x1184100857683cb) (w 0x6740bb842b08e2 0x2f34040806103b2 0x6c2030c1ab0836 0x1b9424f8b7f0d5e)) (q (w 0x6ac030879d01b2 0xbdc16f4061979a 0x186030862c82ef 0x32220d5c2fb0f45) (w 0x10d4136421b8712 0x9461e88250849f 0x2052136c2231105 0x10c43ca428591f6)))) (q (q (q (w 0xf1e002885a8787 0x26821e6c0ef111d 0xc28f43dd966a 0xc16182831e87cf) (w 0xdba0c0cb170301 0x141c177431f8a0e 0xdbe3d2803885df 0xe20ddc1bb0071)) (q (w 0xf441c43ff9112 0x101610f8a128803 0x41220cc4350ec9 0xfcc0ff410580e2) (w 0x2fe05f873083ff 0x2c7a20ecadf0071 0x122c203441f80b2 0x9061c58240880f))) (q (q (w 0x2212c0170c99 0x125c23340018702 0x10a603888a4884f 0x1fea023c387008d) (w 0x5c101436986d2 0x5ae010816a8407 0x10021f3c43507cd 0x89c2024401802e)) (q (w 0x10b60488a7c880b 0x902221c07f0e75 0xf42124241809a 0x111e24f86ae884b) (w 0x257433989a91815 0x118420d81d303b2 0x306a226c06108e2 0x8ac57e8bd7045a)))))) (q (q (q (q (q (w 0x111c60c82f905c2 0x2f3404986e508d6 0x1146030895d00f2 0x302a229c42b0a2d) (w 0x11f60e884658cce 0x113622684510ce5 0x68c16f82af0e09 0x4045468c1905f2)) (q (w 0x118420d81c301ee 0x1e42268bcd08d6 0x24c339806112ba 0x118420d847d0dca) (w 0x19cc030895d08e2 0x1e423281d280f3 0x118420d867312ba 0x1a7203cc06108e2))) (q (q (w 0x4b20e1c09108a6 0x18b216fc0530196 0x10ac2c9407980f2 0x1a54195444d8b1a) (w 0x27cc32144518eb6 0x2572229c3870e66 0x1da2232c0610342 0x7aa23ec46b08c2)) (q (w 0x1b9420d898506ca 0x30c22980c70e46 0x1184041847d0f9e 0x1a4c37283c308e2) (w 0x11941fe8bcd0836 0x18b4030807903c2 0x70c0eb41eb9836 0x1d7a1e1c41b014a)))) (q (q (q (w 0x106c0f583c30126 0x18b4232847108c2 0xf241e58211057e 0x78420d849f0782) (w 0x302c5e6806100f2 0x1e42238c1880f3 0x1f7203ccbcd0dca 0xce419b85d9018e)) (q (w 0x9dc63385ae83d7 0x584316415382a6 0xe2c5cf406180c2 0x5c60b8887a84ef) (w 0xf0e26381a50ad9 0x115a229c08b0d4d 0x5941e44465924e 0x27542e6447d857e))) (q (q (w 0x122624c85e6890f 0x122e29f83f90ac9 0x42e225810b105d 0x1b1c27381e30add) (w 0xb5e0a382d6891b 0x1a0455c89030ed9 0x764180846e891f 0x115c22d8c0b1042)) (q (w 0x1b9423884611046 0xe2c314889c88af 0x2dc05d85790346 0x1db40d586731086) (w 0x257410882e50646 0xb9637283190f9e 0x306a191c4350ce9 0x105460c40c5818a))))) (q (q (q (q (w 0x302c3148619033a 0xb94062807902a2 0x1e40ad80c70776 0x1f3c030895d0c5a) (w 0x39c43c82ec818b 0x123c22b415b85b6 0x584226841b0776 0x2f3431680790dca)) (q (w 0xb9437a83be85cb 0x11ac230841b093e 0x19cc0d182fb05ee 0x2f3403c816112ba) (w 0x1f7c1808c190c5a 0x174a0d1c44d0dca 0x31217dc5c10856 0x8c412a8843070e))) (q (q (w 0x19b4191814d02b6 0x11c40638319062e 0x1b945e6862d089a 0x462062c2fb0346) (w 0xcac191c2ed047e 0xae417243bf88a2 0x11340d180c5077e 0x31617d8bcd0dca)) (q (w 0x68e16885ff0fad 0xb462e0842f0ac5 0x101a172c1470731 0x21d43c942fb868e) (w 0xe661c382310e66 0x2bea198cb310661 0xf7c1d143bf81ca 0x10341e243df8902)))) (q (q (q (w 0x2e044a181631916 0x250c0b182bf093e 0x10ae1ba85ce880f 0xc6418b866d035e) (w 0x2b9c5ea41af8d7e 0x954187808f0d56 0x2d7463c8c7715fe 0x8cc47184550892)) (q (w 0x97415385070cda 0x11b41b8847b0626 0x8ce3198253041a 0x181c0d780590c01) (w 0x97611983710bfa 0xa9c5ae878f04a9 0x31fc12e823308f6 0x31fc15388428467))) (q (q (w 0x97611983710632 0x181c0d782a31311 0x6be119825d0bfa 0x1592082c1050bbd) (w 0x1c42b3856106de 0x8ce0db86e708ce 0x261400b80a1107e 0xf8c10e82970836)) (q (w 0x2e4218845f0446 0x1174195829f0bfa 0xd4a050c103020e 0x2ec0598247126e) (w 0x8a447b8232848f 0x8ce00b82970176 0xc141388c3502f5 0x5c31982330d12)))))))) (q (q (q (q (q (q (q (w 0x117c4c280a1048e 0x117419584310836 0xe7a050c103020e 0x20545c780170c56) (w 0xe840a282a7060a 0x261405d80a11572 0x117419584310836 0xba050c103020e)) (q (w 0x4c00780091962 0x156c0738071065a 0x261420d84310142 0x286081810708ba) (w 0x16441a78b5f01d5 0x85c2cb859301ce 0xe40ff417b868a 0x184c05081af002e))) (q (q (w 0x2a340508313179a 0x8ce1598103020e 0x23c2b3843303a9 0x13dc18682478116) (w 0x2f3407e82b30466 0xc4c0818107151a 0x6bc0a442338142 0x52605082330b8a)) (q (w 0xcbc0a488450071 0xd1411985c50b86 0x2a3419680a1035e 0x215a0a4c103020e) (w 0x1c401c856b0866 0xcb402f4233951a 0x41c54680a1035e 0x17242f582330206)))) (q (q (q (w 0x41c54680fd0292 0x17e05083130206 0xa320a4c8d10b75 0x2ccc197840b0c36) (w 0x16d42db86e703c2 0x23441a28a8d036e 0x19b4121805f0292 0x2ec05981af02f6)) (q (w 0x40c0838a8d062e 0x95c2f5405f8142 0x5c40485ea8293 0x2a3405081af065a) (w 0x7520bdc103020e 0x119c01c814907b6 0x5ec2b5832d002e 0x2f3418980fd035e))) (q (q (w 0x165c336827b0b92 0x2ec0818107151a 0xc3a0a4c0a100be 0x2194241417b811e) (w 0x2842088445179a 0x40c0838a8d065a 0x8ce02f801700e2 0x7440a8835d0b85)) (q (w 0x11141e580fd0ac2 0x2a3419680a10822 0x97602f8103020e 0xc341858257048d) (w 0x120c1b884670072 0x3f412e82b3002e 0x10442228bcd0626 0x41c546832d0142))))) (q (q (q (q (w 0x2232123c05f0206 0x139c27881d10566 0xf2c5e680fd048e 0x28402f8411088a) (w 0x40c0838a8d065a 0x8120a4c1490466 0x16da119c575002e 0x6741198039133a)) (q (w 0x16bc0ea84170116 0x3f409b8149036e 0x17c20884450626 0x15ea07ec0a10206) (w 0x5c01780df040a 0x67401481af179a 0x2a3402f80fd082e 0x2840818107026e))) (q (q (w 0x13cc275866c80bf 0x37e1e887cc8143 0x208a07ecc0b0849 0x40e10e821f07c6) (w 0x16742cf8a290b51 0x28a42cb4149979a 0xaa40a442058b16 0x82e158820a8293)) (q (w 0x81637382050b19 0x920a4c1490416 0x8fc12480af0316 0x2641568217048a) (w 0x81415840258656 0x9c0a48271004a 0x2ec05987ad04b2 0x2f3423283cb027a)))) (q (q (q (w 0x7540a8899706ca 0x117408081d101a2 0x10ea012c43303ce 0x19d434440af86fe) (w 0x21845e68017015e 0x11741b28103027a 0x1cfc19583e303ce 0x2e42198465004a)) (q (w 0x2bc04b8122815f 0x75423280b9004a 0x79c219845d0202 0x10cc22e83650c66) (w 0x2f341ab402583ce 0x9c401c8025035e 0x2bc042878a815f 0xc5c162813d0176))) (q (q (w 0x10cc08081e7132e 0x1b8414640af804a 0x2cc158840d0012 0x56c0b341038176) (w 0xe45e68be30f5a 0x5c01281af04e2 0x116433a81030176 0x79c05c80af07c2)) (q (w 0xc9a091c13d0866 0x48c14a87ad02b6 0x116424186750206 0x2ec05c80af07c2) (w 0x9c401281e7027a 0x17c16040af8866 0x2ec007802d0562 0xa32016c1e7027a)))))) (q (q (q (q (q (w 0x43c02f8121081a 0x3b40ea802d0082 0xf8422c8483071a 0x79c09e84330172) (w 0xa741ca402d815e 0x28e41208a790286 0xe340188b0d11c2 0x74400b80d10906)) (q (w 0xa740a94041932e 0x2384022824114f2 0x161c4078592821f 0x33c0958ae10b1a) (w 0x1e2c08781991366 0x43e61a80170176 0x43c0c8809d0259 0x2762fe838d0062))) (q (q (w 0x120a087c7a10a5d 0x7444cb8041013a 0x265c162802703aa 0x113c0838101062e) (w 0x94057802d06be 0x2ec219813d03ce 0xad4559402d8166 0x7fa020c3170cda)) (q (w 0x2cd42cb858b17ce 0x2400780130b1a 0x30c081805f0082 0x1ea41b2892d035e) (w 0x5c05d8025005a 0x960f3813d0866 0x2a454682891661 0x9cc12782e90202)))) (q (q (q (w 0x18c2012c1e7004a 0x29d2016cc3514ea 0x5cc3b84041800a 0x112c34680df170e) (w 0x3a40898466813b 0x40e6028414815f 0x42c225862703d1 0xcbc2b2410797b6)) (q (w 0x1645d841138ace 0x48e3f087f48243 0xf400b86d508cd 0x57c46b8cab1856) (w 0x6c0428175179a 0x2ad42c1412b8c7e 0x95c47f81b90602 0x160401e80170aee))) (q (q (w 0x5261c28bcd0afa 0x4ac33587f51525 0x18fc04281750036 0x6a457a85828257) (w 0x5243358585004e 0x15e400b85770cfe 0x9542be8581010a 0x66434b803d1472)) (q (w 0x5d431f812b122a 0x1dac233412b810a 0x2720a4c03d002e 0x1c2c1b4409d8216) (w 0x4a408e80e3062e 0x75c0d8835501ca 0x1bc42f38433169e 0x11ec23883fd18e2))))) (q (q (q (q (w 0x1bac0ce815f18f6 0x95c0ba85e3013e 0x14cc04885df0072 0x1c42b28a9f03ea) (w 0x9431c85e681c7 0x17940d481a716f2 0x16d401c82b301c6 0x178c37584f518f6)) (q (w 0x14cc04885df02ea 0x1c42b28a9f03ea 0x14cc35084950b86 0x38e038856503ea) (w 0x170c36284530bbd 0x33c029879d013e 0x16d401c847101c6 0x15940fa853318f6))) (q (q (w 0xa0a071ca9f00e2 0x36c373410b8102 0xe415d415384e2 0x9c406d8bcd002e) (w 0xe4015415b82a6 0x95406d8bcd002e 0xae0a982710072 0x2a5401083070335)) (q (w 0xe1c0158057019e 0x2f32015c00302b6 0x994402406180c2 0x2e8c2f3415384d2) (w 0x6dc62783f70aca 0x59e0028b0082b7 0x42a0d7c3010dfd 0xac0028003012a)))) (q (q (q (w 0x1c62085c1af0057 0x1544b641af8032 0x82e3998cd2840b 0x7a2119c00313f1) (w 0x5d211fc45b08ca 0x1f445d9806900ca 0x144169406982c2 0xe141a042418006)) (q (w 0x91e05a8778848b 0x92603d808109c1 0x7e2127c2971025 0x1ccc1e984150a12) (w 0x15ea0fcc5ff0f1a 0x514057c255015e 0x11ac239847708c6 0xf1212ec13707f2))) (q (q (w 0x1d2a134c4150a12 0xf541148b7904ba 0xc7c1a5826907a6 0x8c42f3877b093e) (w 0x9c417682f101d6 0x164406381f9070e 0x6cc31a83f90b9e 0xfec0f083f50472)) (q (w 0x5745c5422982fe 0xf142f3825d16f2 0x9d43bd849f04a2 0x54c0c081b303f2) (w 0x68c204834b1212 0x8e406383870b22 0xc0c1fc85cf07ea 0x18d411483fb03c2))))))) (q (q (q (q (q (q (w 0x242430f415d82fe 0x1dfc4a4415382a6 0x1ccc0a984950732 0xe1c0ae82bf0572) (w 0x8e41fd81e1018e 0xfe42c885cf07ea 0x252a0a9c17f0c6a 0xbc20aec3870542)) (q (w 0x251c15c83d304d2 0x60648480eb093e 0x8e41fd81e102ba 0x16442e781b307ea) (w 0x9c40bf863507f2 0x173c138818082bb 0x6bc10241818b22 0xfec0f083f90b9e))) (q (q (w 0xafc4c141a382fe 0xd2c1dc841283f3 0x2ba0fcc1f916f2 0x2de432382e5026e) (w 0x118c0fc83d50812 0x179c235847308ee 0x1dec10e82230532 0x22bc0d18495093e)) (q (w 0x18d40c082a102a6 0x7841fa82390366 0x5741c3817f07f6 0x97448340af87f2) (w 0x179c15083870b22 0x8740a982230532 0x18d41fc81810ef6 0x8e41fd81e10366)))) (q (q (q (w 0x382102c17f07ea 0x2bc1ea8b790696 0x68c24a820503f2 0x5740c082a1093e) (w 0xfec0f083f9070e 0x18d40d983f50472 0x204c0f040af82fe 0x5fc31a815307f6)) (q (w 0xaac15c811881c3 0x16440708301056a 0x18d405783f90b9e 0xfec0f083f50472) (w 0x140427a40af82fe 0x12144098323055e 0x784063809d0bce 0x18d41fa823907f6))) (q (q (w 0x78418083f902fe 0x3860bf863507f6 0x9441e082bf12a1 0x40a0a9c3d10862) (w 0x10c41e88301093e 0xfd411c83fb03c2 0x40e0bf86350366 0x10144088aa91775)) (q (w 0x8e41fd81e10602 0x173c31a80af07ea 0x40c070817f0b22 0x60c5dd415d87f2) (w 0x1df423584630ef6 0x3842c885cf015e 0xf2c1fc81030bce 0x5fc31a815d07a6))))) (q (q (q (q (w 0x18d418083f50472 0x3860bf83fb03c2 0x1272081c1530895 0x1a20a9c4af0312) (w 0x14e40b084350f66 0x27a0aec1f50c56 0x1b1431c41818102 0xe42da84f50bbe)) (q (w 0x27a0c1c43518f6 0x20d1c47b04f2 0x146c25c87fd0536 0x95c57882b30bae) (w 0x60c18a84350842 0x11dc46740018072 0xc820fcc039045a 0x2b8c03b82090536))) (q (q (w 0x73c0b983550592 0x1740af8915024a 0x11402984b50a2e 0x7e4350809f11b2) (w 0x17442f582b315e2 0x8b400085930a2a 0x10d463d80390842 0xe2000c3150306)) (q (w 0x8bc1a1405d8c72 0x4bc05580c10922 0x4dc0a0808d079e 0x1084103899d087e) (w 0x16c40f1848108d2 0x16ec197850d0b12 0xf418a8183086a 0x1de01c8c7b0b6e)))) (q (q (q (w 0x3cc0e4817d14d1 0x1dc09f8206811b 0x162c04681e308d2 0x77a03bcc7b007a) (w 0x55406081cf0722 0x2e542de8ba9051a 0xc403b819d034a 0x120423d8477165e)) (q (w 0xadc197803d062a 0x16ec0c185b700ba 0x31ec2c5808d086a 0x1de63d84ad099e) (w 0xe426d865309ad 0x23418a84be811b 0x8b40d1408d8842 0x233c055c03904ae))) (q (q (w 0x427b84fb0566 0xe423b822d011a 0x13ba000c183086a 0x663d800100ee) (w 0x24c64d82491521 0x66c0678a8a80ef 0x95c43e89f4811b 0x23404085170a26)) (q (w 0x24c0e58077062a 0xe421a80010122 0x144c159805c8003 0x22444fa80690a2e) (w 0x20403d800118f6 0x75c0c888fc80bb 0x134079809312ca 0x92203bc081001e)))))) (q (q (q (q (q (w 0x421c807700ba 0x144c1d7851680bb 0x5440af84950cb6 0x74c05e8b1480ef) (w 0x5d403b81d710ba 0x1dc046413f98f6 0x31ec09f8a8b0f3a 0x602e80010872)) (q (w 0x4dc0cc819d040d 0x11a404681c7025a 0x14c067803d03c6 0x14c04f805d0002) (w 0x13da000c05d0002 0x13d463d84ef0156 0x13ec12684f680ef 0x22c64d80cf0f3a))) (q (q (w 0x1a8400084ef00ee 0xe42108c7b00ba 0xc5412580388003 0xf40f9808b1542) (w 0x1b3c04f405d8002 0xabc3944077886a 0x27c05581e11382 0x1dc2a9854f04ae)) (q (w 0x153401c827100ba 0x2a8418a803d03e6 0x1cd4573405d8002 0x3cc37b848103ae) (w 0xf40f985430006 0xf203bc09b012e 0x25dc0f0413f965e 0x30c21a855310fa)))) (q (q (q (w 0x153c12b813f0aa2 0x2a8418a805d00ee 0x7cc21c80390002 0x1fbc1e24001807a) (w 0xabc2af856d0786 0x2bc401a83b502b2 0x6dc10d83cd017e 0x1084042809b1986)) (q (w 0x1c42ad85630c5e 0x19f434f40358712 0x267401c405d8072 0x1dc045809e80ef) (w 0x27b40cf81b680ef 0x17403b804500a6 0x1594138847b006a 0x40388c650c5e))) (q (q (w 0x127c01c8257007a 0xd438b8568806b 0x4246807118ca 0x42b3803d0872) (w 0x30c4296400180e2 0xe413882af0566 0x14b40fd8534806b 0x2f8c58d81511526)) (q (w 0x9c404f8035032e 0x7d4299806f0072 0x14b201ac3ad0c56 0x11dc03a884d067a) (w 0x7d401e85330072 0x2ac29a40458002 0x11401a80290a5a 0xd600081f50a66))))) (q (q (q (q (w 0x1bc022c49f02b9 0x401a805d83ea 0x212c21a8826806b 0x1b4427184690a72) (w 0x18ac01a808b007a 0x1de0fa80010872 0x1f5429680290211 0x24404986d300ee)) (q (w 0x138c18a80350116 0x18ac0fa806f0842 0x19fc31f40018002 0x14b404283c71526) (w 0x7d4037803904e2 0xd602e83ad0c56 0x1472037c63f0c61 0x4233405180a2))) (q (q (w 0x172400085f880ef 0x2594084c4330157 0x7cc2a981810b2e 0x2454289413f8b02) (w 0x66a0a0c6a115c2 0x154c07980c902fa 0x16040fa81f30a72 0x3fc0558b4f16aa)) (q (w 0x165c2ec81d303ae 0x3fe038856b0212 0x154c4b28053027d 0x16040fa81f30a72) (w 0x6fc038856b0b2e 0x3fc038856b0212 0x14c026851282bb 0x17dc1ff84da82e7)))) (q (q (q (w 0x299c0a0828d00ea 0x16ec2f181730302 0x154c63d815f0192 0x7d450381f30a72) (w 0x7540b781e70b02 0x1c42b5810902ba 0x1a055c0ab01fe 0x4b45a380cd004a)) (q (w 0x55400080cf0bf2 0x154c2e4851302e6 0x7d40f980930a72 0x19c0e381c10b02) (w 0xe3c038856b0bb2 0x20404640678156 0x24429c85530a26 0x16040fa81f30126))) (q (q (w 0x2ae05580710ad6 0x33c16e406780ce 0x7d40f985390aa6 0x2440e385130b02) (w 0x1c42b585d90126 0x3fe05580670be2 0xb5c09f81bf0261 0x17640af815502e6)) (q (w 0x3fc05580710ad6 0x19e03385f10712 0x19c2a981f30b01 0x19c0fa853880cf) (w 0x3b4012834880cf 0x257c06483b28157 0x10cc0e8879f11e6 0xec54a40ff9536))))))))) (q (q (q (q (q (q (q (q (w 0x8e40174109993e 0x19e6398bcd00ce 0x4c610e836305dd 0x5ea095ca4b0255) (w 0xae4191413f862a 0x5063ad832b1572 0xb6c14083c71459 0x5be1b9880882bb)) (q (w 0x172a0b9cb3d1535 0xb8c15984d105f2 0x10d4033417b85c2 0x6461d68c388307) (w 0x67e1c382a70521 0x161a0d1c3c900cd 0x6fe106820f04fa 0x82a0e4c86b00cd))) (q (q (w 0x72e1a8821f0486 0x4620e8c44700cd 0x8454a41198602 0x7e62ed862083bf) (w 0x1c820fdc635005d 0x76413880390716 0x81602c80170b06 0x119c2f2837b0bd9)) (q (w 0x5c03082710072 0x1644e581348413 0x155413880390716 0x8140e781510412) (w 0x2e640118a94840b 0x47c54a420b80ae 0x16641c58091119a 0x25f410280230006)))) (q (q (q (w 0x2444668209023e 0x8262cc838b040a 0x8245cc80510269 0x1461c582050122) (w 0x24402c809f00ea 0x826105851c840b 0x82402880750d41 0x329c31b4051840a)) (q (w 0x7e4318420580a2 0x1460288205195a 0x258428e807f0059 0x18d461a863102c2) (w 0x18dc65380510126 0x14410a847f005b 0x42e5407f802e 0xf6403f41f98bf6))) (q (q (w 0x60203fc7ab0aaa 0x1fc40b818180a6 0x1dc2e54205800a 0x106c104c4330bf6) (w 0x854016820503aa 0x172a102c01700a2 0x17942f689c30762 0x54403f806700a2)) (q (w 0x14740358599136e 0x8b40bd4205840a 0x32a435085bd00ea 0xb402885ab138a) (w 0x1fc10280670bca 0x5ec21981f882f7 0x5ec016889a82f7 0x5c03f8051042a))))) (q (q (q (q (w 0x1de00b807682f7 0x5ec0eb80790411 0x5c0168051042a 0x1e431e8bcc805b) (w 0x19a028c00b000a 0x42b740418082 0x5ee201855880f3 0x19a0acc15900cd)) (q (w 0xf1403341f98782 0x82631e8066840b 0x5a2103c017040d 0xeb41624169875a) (w 0x83621880668417 0x19a107c3d100cd 0xaf403342158572 0x8a61d682c6843b))) (q (q (w 0x19a117c2bf00cd 0xef403342398776 0x9261db80668487 0x10da125c0170881) (w 0x584033424d875a 0x9761e9806682c3 0x19a0b2c16500cd 0x5c100416382c6)) (q (w 0x9a600b86628403 0x19a139c3ad0ecd 0x1f6c03342758fa2 0x9ee3ce806684f3) (w 0x203a136c26d00cd 0x228c033427d802e 0xa5600b874c8513 0x1f0214cc73700cd)))) (q (q (q (w 0x5c3b9429b802e 0xaa644a8066853f 0x2be2155c94300cd 0x255403342ad875a) (w 0xae61d689c4856f 0x27ba15dc0170f95 0x5c1cb42bd875a 0xb0600b87f8857f)) (q (w 0x19a162c79100cd 0x1abc03342c7946e 0xb4e32c80668593 0x19a16bcb3100cd) (w 0x23e403342e38fd6 0xc0e3ab806685df 0x19a182c3ad100d 0x5c412430796fe))) (q (q (w 0xc365ed80668617 0x1822187c0171051 0xeb45f44317802e 0xc7e1d688608633) (w 0x1f9a190c3ad0dcd 0xeb461a4323802e 0xcb61d68ace864f 0x19a1a1c3ad1881)) (q (w 0x311c0334349988a 0xd461d6884e869f 0x10021a9c3ad0859 0x33540334355875a) (w 0xd7600b842886af 0x19a1b2c3ad198d 0xeb44da43699916 0xdfe64a806686df)))))) (q (q (q (q (q (w 0x19a1c7c3ad1525 0x31c033439187ce 0xe5620c8066818f 0x19a1cbc4cb00cd) (w 0xeb406a43998c9e 0xe7e1d684a081ab 0x19a0ffc01703fd 0xeb448943a18f56)) (q (w 0x8f611e80668763 0x19a128c25100cd 0x5c0fe42138426 0x36e06d806683fb) (w 0x19a1d9c3ad1799 0x2a403343b788a2 0x5d60ba80668153 0x25621dcc3ad11dd))) (q (q (w 0x5c08643bb875a 0xba61748066821b 0x19a1dac3b500cd 0x37c03341ef83de) (w 0xef6203806681bf 0x19a1e0c47d00cd 0x40c03343318662 0xf1600b88468207)) (q (w 0x59a18ec0170639 0x2740334167875a 0x41e0838066813b 0x226a034c06900cd) (w 0x19a1e4c017075a 0xeb405543cb9646 0x3fe1d680fe8157 0x5ba0a0c14100cd)))) (q (q (q (w 0xeb40b94017802e 0x52e0a5806682df 0x18b2033c07f00cd 0xfc4017405180a2) (w 0x18c01189de80ff 0x18e04180050906 0x5ce55180011549 0x4f43b643ad805e)) (q (w 0xeb418381eb125e 0x1e141dd83010c6a 0x33c01180cb07ba 0xdc400480050006) (w 0x32e062838b093e 0xe454486a71545 0x22c1808635005e 0xc1e15780c506e2))) (q (q (w 0xe454488e71545 0x8ac31a8297005e 0xc1c17983970656 0x143f9820b018e) (w 0x3141c5838906e2 0x154214bc08314c6 0xf40f98555037a 0xb7c09b802f153e)) (q (w 0x18d40d181c702e2 0x180c2a841718d02 0xf419781f30aaa 0x5c40178a89153e) (w 0x4f401f826f06be 0xca431a86810eda 0x200c12c822b064a 0x1204004829705ea))))) (q (q (q (q (w 0x3141c4849f06e2 0x298c001838b04c2 0x1a2c07f413d8106 0x258401281c1038e) (w 0x20c531813d04f6 0x4f606583890902 0x1ec453584110361 0x5b40e3830514ce)) (q (w 0x298c0cc827b12c2 0x14c04180cb0712 0x1cac1d84171827a 0x82a0d1c12d048e) (w 0x9bc0d541bd8fe6 0x200c1928329084e 0x3b401f836b037a 0x12040028c110346))) (q (q (w 0x984062838906e2 0x5cc06580030716 0xfe09e805302e2 0x32e0b980c503f5) (w 0x12143bd88e70eed 0x93c179822b005e 0xfc06380cb0602 0x20c09e817102e6)) (q (w 0xfe062838b06e2 0x18a065c371005d 0xba01fc03f00a6 0x17f4017406398fe) (w 0x15240008556827b 0x171400085ee82e3 0x1de1be80768347 0xf6424a83f9005d)))) (q (q (q (w 0x145c285837d131a 0x24454387530386 0xba0dec093007e 0x142c1ec81c386fa) (w 0xfc28b803f0ea6 0x6f43558c7e8457 0x8ac1ec802f00fa 0xb540bc80728457)) (q (w 0x29ca036c2f100da 0x1ce2418129050e 0x594162822f00d9 0xfd424a806d80fa) (w 0x6f401f822b07f2 0x59654385028253 0x1f404f803f00e5 0x70c32e4073837a))) (q (q (w 0x30440de809f0222 0x1cc219854f02e6 0x1ce03e81bd00da 0x4940e781d90401) (w 0x31ec0af8915033a 0x27c0398c850256 0xfc094816500fa 0x1cd2039c0c5037a)) (q (w 0x3cc0ea81d7009a 0xfc0de80731952 0x7cc38a8a9e8253 0x19c31a80fd005e) (w 0x127c0068a670692 0x31433a81eb0bfa 0x1340fb896f0572 0x4a40f38ca90d42))))))) (q (q (q (q (q (q (w 0x6f403980f303aa 0x120401f86f680cf 0x3cc6548067009a 0x159a01fc1bd00e6) (w 0x1a7a033c55d06fa 0x9f42a240738e86 0xd0c63f80dc81fb 0x7c41ac85c28253)) (q (w 0x31fc072841b06be 0xba094c41b0252 0x31fc61184330346 0x159a095c1290836) (w 0x4a4611812b052a 0x14ba094c41b18fe 0x4ae29e82550002 0x1e603880790ac1))) (q (q (w 0x159c2ae806703e1 0x81431f82c282e7 0x88c322800b093e 0x2ac40f2816d0e0e) (w 0xcc07a820d0902 0x60c08080f9006e 0x624274416d8252 0x9f20bcc57d0ae6)) (q (w 0xc5402484ed17e6 0x5b40bc848d0496 0x60c106807902e6 0x106c1af80e50252) (w 0x16b4243835a8093 0x106c024828b0bde 0x4a410680e506be 0x106c19185c28093)))) (q (q (q (w 0x834024873d00f2 0xba0b6c1290306 0x56408d4173982e 0x120410d81e50dc6) (w 0xdac0c180f501f2 0x5ca08dc101041a 0x83403c841b0e7a 0x4a40b6811b0306)) (q (w 0x3f607e854e82e7 0x11cc1c981f10d05 0x4dc25486d4837b 0x1ce06080728387) (w 0xa2c0c181c300cd 0x291a033c129041a 0xbc07e806700e6 0xd7c240841b037a))) (q (q (w 0x3e401b80f501ca 0x60c10680790202 0x5cc094816d0236 0x45413e857c806f) (w 0x83403c80fd0342 0xdc0ce811b0306 0xd7c20d81bd0252 0xdc0ce811b01ca)) (q (w 0x305c14a40678252 0x46c033873d0ac2 0x60c20d8037033a 0x12408d40378252) (w 0x172c13e80af0aaa 0xdc2d585ed0ada 0x83403c810106d6 0xed201bc1290306))))) (q (q (q (q (w 0x2e845844049893e 0x2bc2ab80d30a82 0x12407c80030902 0x60c07a82e503ca) (w 0xdac01b870704d6 0x122c0948101041a 0x3d417281e50092 0xdc383826b0306)) (q (w 0x4a4080820d06d6 0x60c03c841b00c6 0x3da01bc129041a 0x99c49e829100b2) (w 0x40424087070542 0x23c4bf4063806e 0x13dc16084f480cf 0xbc0338bd480e7))) (q (q (w 0x170a033c35500e6 0xc9c03385c50582 0x3c0198493054a 0xd8c07c8b0b0006) (w 0x106c0318433041a 0x40407283370902 0x18e01b82710072 0x9ac219893d01f1)) (q (w 0xdc031836d06d6 0xe201bc4810202 0x372031c07116c6 0x20cc2ab406784e2) (w 0x31c0a04073841e 0xc045e540af8602 0x327414a40dd8c6a 0x286050845e81eb)))) (q (q (q (w 0xf2207ec0ef04ed 0x95c28541019822 0x24434e8a3f0a2e 0x161208ac3b30116) (w 0x168208dc48d0d82 0xdec01741298cae 0x1a041898af082db 0xacc12b85dd0866)) (q (w 0x143c2e985c10002 0x29fc2b182e318f6 0x1c4238803912e2 0x2f405b83390666) (w 0xc840b641738176 0x2f401f85d316f2 0xb8c1d980bb016e 0x9520b6c3330672))) (q (q (w 0x143c0b9816d061e 0xb8c05b80bd0176 0x5b62e983330672 0x8942ed81ab04e5) (w 0x78c3938335044e 0x14840b684f3062a 0x2ec05e80b71466 0xccc19c82e30b82)) (q (w 0xb8c14f85c082db 0x120c1b881730666 0x6860b684330672 0x6842ed81ab170d) (w 0x7fc28741a1844a 0x10cc24183710342 0xce419982e302da 0x5cc05d80bd016e)))))) (q (q (q (q (q (w 0x5cc017416d8b82 0x5cc1008a328343 0x67405b80bd0176 0x2842ee41bd8dd2) (w 0x8840ec81dd03b6 0x158c0de83370672 0x2f405d8a3302da 0x5cc06540a1816e)) (q (w 0x68621581a08197 0xe8c1538b97005d 0xcd406581a10baa 0x309c065c173066e) (w 0x2ec0b682d10142 0x1ee2050c0b7017a 0xb4405080cb11e2 0x4a42ea40a182da))) (q (q (w 0xcd41b883750702 0x31415440b7866e 0xccc017829f0836 0x5cc2e082270672) (w 0x152c23c85db07de 0x2dc2e740a18142 0x21c0b340a18142 0x2ee043836e816f)) (q (w 0xf12033c06100cd 0x2f62b4856507e2 0x32e08d848d0ab1 0x4d208dc6e5005d) (w 0x38424541298212 0x5ce32581fa82db 0x1bda0d0c4b1051d 0xbac4e681870076)))) (q (q (q (w 0xe2c10880650106 0x61e032822900b2 0x85404489f703bd 0x5340328059030e) (w 0xeda0c3c0a10422 0x2f2c303811b0142 0xb2c16682710072 0x53410a82a7030e)) (q (w 0x5ca08dc0a10422 0xecc30382710072 0xb2c16782a70546 0x46c0c38211029a) (w 0x194044411b8142 0x9c401c81fa8113 0x37c312834882e7 0x31418d81730592))) (q (q (w 0x127c105837104ca 0x26c1668293051e 0x19417382eb0656 0x5dc0d040df8236) (w 0xc02a80211796 0x1d406f81e10112 0xcaa044c11b055e 0x224042806514ba)) (q (w 0x224042806512f2 0x192c037802e81bf 0x18413880390c66 0x26c04b82cb059e) (w 0x37c151814d054e 0x1be05082110112 0x2261fb815b0af5 0xb0c10f82cf0c95))))) (q (q (q (q (w 0x652032c0651126 0x2d741a040df833a 0x53624f82048237 0x19420adc20b018d) (w 0x28433641738142 0x61e050876c82ef 0x20420d0c0a10569 0x28415841bd8142)) (q (w 0x4605080108387 0x1a006c0a10019 0x2844a340078142 0x77e0508908839f) (w 0x25b20f2c0a10c41 0x28439941eb8142 0x7ce05088f283e3 0x2d5200fc0a1003d))) (q (q (w 0x2845fa41fb8142 0x82e050837e83ff 0x2fa10fc0a1190d 0x28401340bf8142) (w 0x6160508184804f 0xb72110c0a1125d 0x28419f42238142 0x89e05082a4844b)) (q (w 0x5020a7c0a1029d 0x28407f41418142 0x72e05081ca81ff 0x8ea057c0a1015d) (w 0x7c14640a18142 0x77a00fc0b9034e 0x83c106809d1206 0x8ae13881788453)))) (q (q (q (w 0x8ac11dc1c90b09 0xe1412b80e904fe 0x9c4088838d085e 0x91621782448457) (w 0x6dc114c0c70451 0x15c4122876b07ee 0x9fc2bd82710366 0x10bc1c2825701d2)) (q (w 0x5e42c240e98456 0x1a074c27101d2 0xc42b44007819a 0x6ea018c0710a6e) (w 0xacc20e41798abe 0x8ae03a82e08377 0x91623d84770e21 0x1c42b683c305f5))) (q (q (w 0x15ba123c03d08ee 0x18c2b0424b90d2 0x55c1c7406380e2 0x1ecc0148167065a) (w 0x14fc01c8271010a 0xf431d83d900e2 0x59e038855e82af 0x26c28280ef0259)) (q (w 0xf64038853f00f6 0xeba04dc03d0c76 0x35404d819b02a2 0x9141ec80710a7e) (w 0xe417b822d00be 0x309451285670226 0xbdc0b3856100f2 0x14fc0ab81b700c6)))))))) (q (q (q (q (q (q (w 0x17e038856507b2 0x28941e6834f00f1 0xa244d9819702b2 0x1c429f805f0ab6) (w 0x18e01e863b07b2 0x18ec1c481c900f1 0x333c2b6409b807a 0x12942b2803d0072)) (q (w 0x14fc02f809b0062 0x1e206ac3d900e2 0x127c031818b0592 0x1c429f805f01aa) (w 0xd3c125406387b2 0xa740a18063031e 0x129401c809b0062 0x14fc02f80d50ace))) (q (q (w 0x18e038803d07b2 0xc414e81430495 0x159c25280390136 0x1c429f805f007a) (w 0x9b411e411387b2 0x26c042811302af 0x14fc02f80d5093e 0xf5a089c3d900e2)) (q (w 0x44c0cc802902ae 0x3542b3849f00c6 0x26c0188143053a 0x14fc01c805f094a) (w 0x17e01e83d900e2 0x6a41a8814b00f1 0x18ec1ec853f00be 0x6da031c071007a)))) (q (q (q (w 0x66403a808502f2 0xf6429f805f0192 0x1e6038803d0c76 0x86c1c488490149) (w 0x17c064855b197e 0x18ec1ec80710a7e 0x91c2b2409b807a 0xf6429f81a90abe)) (q (w 0xc4014807100be 0x3561ec80710a7e 0x18e2b2806300f1 0x18a089c07101aa) (w 0x18ec089868500e2 0x64a031c05f007a 0x26c0be806b0d0a 0x156c65f821b028e))) (q (q (w 0x1c429f805f0192 0x18c01e863b07b2 0x26c06a80788137 0x664042806480f3) (w 0x17c064856500f2 0x1c429f803d0c76 0x18c04d80d507b2 0xcc41a9803480bf)) (q (w 0xb6c042803f0332 0x26fc29a403580be 0x14b4116847b08ee 0xe40fa8533006a) (w 0x232c3f140638182 0xa340cc853b00ea 0x8b402f847700c6 0x7d429980350a5a))))) (q (q (q (q (w 0x162a02ec05d0072 0x23640cb80090612 0x17437580350d42 0x2b6c13a406380be) (w 0x22c44fa84950a2e 0x1bac01c847b08ee 0x17c24f80c10102 0x26fc2f3406580c6)) (q (w 0x11dc00085bf1632 0x1c601c827108f6 0x1c42e18adb0b5d 0x3cc01383a10346) (w 0xe423d847700ca 0x324060803500be 0x10742c9402780ba 0x27d44d982750566))) (q (q (w 0x24c34e88911162 0x17437580270116 0x9e031808100be 0x27d450583ff0929) (w 0x1d43758093195a 0x17c14680630102 0x24fc2c64065804e 0x1bac4db89f51592)) (q (w 0xa34031808100ea 0x9c0ca805f05de 0xffc3dd849a80e3 0x1e601e8039068e) (w 0x1e426a81a5040d 0x1e60ec8137007a 0x1e42da8ccf0959 0xb4240803115ce)))) (q (q (q (w 0x13409a812d0446 0x194038800f01e6 0xe4013828d032a 0x17401a805f007a) (w 0x9e031808100ea 0x19a4219833d00d1 0x204448869d0002 0xa401c847700ea)) (q (w 0x17c0488093004e 0x24c1388114805b 0x1a01ac03900be 0x31ac01285ed184a) (w 0x9c014805f0346 0x22c0dd8aeb05ee 0x17601c8035045a 0x50c09983890061))) (q (q (w 0x33c029803d026e 0x17c0f9819a80c7 0x87c1c4816e80cb 0x9403280b5019a) (w 0x81c0ec81e30b9a 0x67401e84af00c6 0x17c0678053004e 0xb401a805d09e2)) (q (w 0xd40b0808c806b 0x1a016c05f005a 0x9429d8007803e 0x1f8c02f81f505f2) (w 0x14bc022801f8f42 0xe40168be70256 0x17c048809303ea 0xd604080e2805b)))))) (q (q (q (q (w 0x17c04880930929 0x4d2016c02d006a 0x3fa01ac039077e 0x2340e381c10156) (w 0x16d419780350712 0x413d85bf0b6e 0x27d42d78053019e 0x244016852d0cb6)) (q (w 0xa402f81f50126 0xd60c0802d804e 0x2b8401ec9150cb5 0x14b401a805f0d42) (w 0x116013802903ea 0x63435282d903ad 0x17c022807b031e 0x14b401a858b005a))) (q (q (w 0x116013802903ea 0x1344fa80350079 0xa40fa852d008a 0x16fa01ec02700be) (w 0x75c2d784330002 0x1140268c6f005a 0x14b401a805f0b16 0x176013802903ea)) (q (w 0x11402e81250079 0x9c01481f50a5a 0xd41e580a88053 0x144201ec05f01e6) (w 0x145c24a832f15f6 0xe2022c0e50072 0x323c022405d95f6 0xf402f80f3006a)))) (q (q (w 0x1160008510807b 0xbe4013819d0359 0xc640ba40638052 0xb402f803904e2) (w 0x8b411581f50052 0xe423b82f90a66 0xf40fa87e30052 0x6a40d3800c80cb)) (w 0x7d407880650a76 0x19601e802700be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8389353535),(3,1121499123834781831),(6,98967590600843),(8,98967590600851),(10,80273610948624),(11,64878770217019),(15,42040547478499371897209867776327016511),(18,139100771770541),(19,12349530175),(20,12281626687),(21,117661637206151),(22,12282191935),(23,67078129041470),(24,131953677172799),(26,100617059098687),(27,16846266539),(28,639039),(30,824254950553206847),(31,14429937839),(32,968387179649851506),(33,1071974372951154827),(34,657601420892020799),(35,8892294527661138002096),(36,136901480063090),(40,13020323963),(46,481939042305826858),(47,1523775),(48,1499259),(49,6752053328661927419929),(50,824252751194185791),(51,113811735363694),(52,9224389968030856568946),(54,968376734557823090),(55,14161666199),(57,616568192985699061862599409712),(59,4612235522460294537295),(63,549502383840616510),(68,76171182036749601416601647),(78,1139547609688113266),(80,8892321553657418580162),(81,873790146729820294),(82,873792345753075846),(83,873796743799586950),(84,56524034345510701504708722),(86,9150458859502760444038),(87,9187564034428878995570),(88,4464643538427195088921),(91,7932937721842857205875),(93,968387731620159603),(94,72542411915175551054594095),(95,8781460923237484789902),(97,16779190447),(98,1761403),(99,121510464962674),(101,16912957501),(104,1121499123834839191),(105,100066833784966),(109,102816619053134),(110,14564114551),(111,100617260679225),(112,7986438199),(113,10067165247),(115,14497112150),(116,3948013102774939508783),(117,1139547611097399374),(122,56220437682920203588845627),(123,95669055742090),(124,102266125508746),(125,102266259726474),(126,932341891634405515),(128,100063276548158),(129,626472923849592661209804882034),(130,3763491607846125428750),(131,9335174021863827759218),(132,932353986262294670),(133,136903090692231),(134,1135020368278241342),(135,52592516368292468266491950),(140,1121514518809788616),(141,8188248111),(144,1071970522982899882),(145,1071971074416230539),(147,563014832191529022),(148,8781582533072008822926),(149,16912859182),(152,9335169526511745761485),(158,1080977168454828094),(159,4612235507614672707613),(160,8892321554207711182962),(164,136347630026816),(165,139104932741234),(166,134154512908402),(167,1121523864255873208),(169,563008782595481616),(171,9335174029560812060786),(173,8154429271061900673170),(174,534855083633995103041322344586),(176,102816619585650),(177,100617327632498),(178,968354193495605302),(180,819754100241612915),(181,14564253847),(182,102266796171319),(184,138550679429174),(185,1085484072456216710),(186,842273745968218226),(187,139103053611202),(189,138554572750912),(190,873798944500670602),(193,16845856882),(194,71937949280123555516113068),(195,119311441690818),(196,4612167953620597694493),(200,138554438533235),(207,132505044336782),(208,132505379938498),(209,16912302143),(213,119311441690744),(215,1071971074416238727),(218,549472143847866410),(219,14362820694),(220,65289927034748691030958154),(222,1121530463741731016),(223,16174833742),(225,136903761952962),(226,118210855911559),(228,16980492402),(229,9150670556177131651240),(230,13087727702),(231,76171514199754417685233858),(232,139104932479090),(239,1121515618656944322),(240,14362787926),(242,118211392954503),(245,8781618566815152193671),(246,621512700768937932344320868486),(247,896319142465953906),(248,1085484072456282306),(249,842273747646120104),(250,516143),(251,139104395681967),(252,1126034062429274226),(253,98967590625448),(254,563014831788507183),(255,9334894775043940892811),(256,35738289143864),(257,35738289143856),(258,1099002567986659442),(260,7158178972145177116786),(261,7933041317829701451890),(262,16980598898),(263,139104933027954),(265,1139547611097440370),(266,118211795902578),(269,1085468127255666827),(270,117112149532786),(272,98967590600871),(273,72844680538322124993282214),(274,9335174029559671152834),(275,76473745654659724246352066),(276,76473745654659724179161202),(279,118211661160562),(281,932347389729431687),(282,8781614063769106333896),(284,134704335839346),(285,130850206138432),(286,9335174021863425343602),(287,9335178535359059804340),(288,932347939418136715),(289,138002870722674),(292,138005152686194),(294,138555310948467),(296,1139547610090717298),(298,11677450286),(300,136903627784342),(302,136905641074802),(303,13691871370),(305,1071970524526592142),(308,35738154917936),(310,139104328786034),(316,15973441650),(317,842273746773524594),(320,118761685377159),(321,113809789468807),(322,9334903783343110029358),(324,101167351881842),(325,138552290541679),(326,1121499123901980838),(330,67078129041467),(332,1126024166489366642),(333,563009333156601885),(340,9224471039423031181426),(341,972895729294139506),(342,1121514518608420979),(347,1130536011514323058),(349,35738087718941),(350,56221802904120042653343859),(351,508963937866612783),(355,76171551124775457600716914),(356,1139547610090455154),(361,76171477238698530483658866),(363,842274297670066290),(369,1099002566443196530),(370,1121528812326477993),(372,102816619323506),(385,1139534962686836850),(389,63229100089403),(390,1139534962821079154),(392,139104932765880),(395,35737886384145),(398,1080959576268783678),(399,136353804116083),(400,14362271859),(403,16643973235),(416,67078129041455),(417,113257684557902),(422,1135039059975479354),(424,6863017558368448749683),(427,9224389968580343652466),(430,55313890820066290302410778),(434,63777699997721508306796659),(436,968375087236538482),(443,136355548946544),(455,7933027775691516592243),(456,968376736503914610),(458,7932942225440538411122),(460,118761685409906),(461,131949583581231),(462,113257885909039),(463,9335178537559492501619),(464,842273747041992818),(473,1007731),(476,75564763627946491797192819),(477,119311172780147),(478,118209782112370),(480,9224389968580612087922),(482,549504033309048879),(483,968376736504201363),(484,64878904459326),(486,132502896615563),(492,516151),(494,972895730300936330),(495,1130536013192208592),(498,16644489273),(500,1117024656970113136),(527,963884131455942790),(529,16912957563),(542,532372856547274895651708911754),(545,968387181864665235),(550,1597563),(570,968375087236817043),(578,12214788186),(580,138550679928951),(585,8781614063219014484102),(586,80273610948710),(591,227),(608,80273610948632),(610,12214788120),(617,136353267245134),(641,819735405792378934),(642,837749804301860922),(645,927821796849270862),(648,80273610948698),(651,80273610948714),(652,1080944184179867760),(656,1135006073687965820),(659,34156102471265843266838545),(766,16107815023),(771,16107552879),(776,12215238719),(788,62126769504303),(790,1523835),(792,16644751479),(793,1966191),(794,16644489335),(799,118209782169742),(813,963850593868234838),(815,9297816617319285096494),(818,1117024661198004336),(820,1134987379708313724),(825,1007640),(826,16778911919),(828,824256600021844102),(839,16980492475),(845,7932924192900087103622),(846,102814740168794),(848,102816082477195),(853,113811198787734),(856,1080963973643624487),(857,9335174030109896622264),(859,1135022013384884302),(869,102261427019837),(875,76171477306280563984392392),(879,972895731307700371),(882,2064507),(889,16643973226),(893,12483518599),(900,3947959051882494025745),(903,508942495712141337),(909,4464503913093844484121),(924,66524816007216),(937,932341339932147846),(941,132505916866767),(945,16106528815),(949,16643973184),(954,119311374540934),(958,131953610121328),(961,118211393167510),(964,1116958132892311611),(967,114363102478511),(973,103916332548273),(999,16107135088),(1004,1085463729074946190),(1008,1071971074416271499),(1009,11677458456),(1016,97318457368710),(1018,113809789468811),(1019,9187577559523492823249),(1033,136903963369680),(1039,8781614063769106317451),(1049,68723839295536),(1057,1071971074416672966),(1068,544971293200973849),(1070,9298285015872874889370),(1091,9224214307853307166858),(1111,16779190479),(1123,4612231017210325770269),(1124,824254399454986286),(1141,7969961828675201712262),(1153,9335178535360469369037),(1155,616566986126356214876518875309),(1159,1139547610493149365),(1162,842273746773524627),(1169,9297996782743446888502),(1170,1071970524056371338),(1182,1071971074416402571),(1186,9298244511517264969931),(1198,12214820918),(1200,968374537145409671),(1212,119311374639250),(1213,131953610055734),(1214,7637771797866612899974),(1216,8781487944834846146698),(1219,12214722614),(1220,114363102445743),(1230,481935743771074586),(1234,1117025214578155693),(1241,7158165463547801387146),(1249,968389382431228038),(1251,563012080190840849),(1252,70427825131357038657519750),(1255,13893132463),(1260,113811936952455),(1265,35667554925223303713710118),(1278,873799495061913738),(1281,1135039611141693582),(1282,8892294527661272064134),(1294,128107467563142),(1310,9298244511517264707756),(1315,1071953480082833547),(1317,102814740168768),(1326,121510397894802),(1329,118209245298823),(1341,136903627686038),(1343,810743601982406719),(1344,12214329360),(1347,968374534997622918),(1348,12214681663),(1354,932353986262057098),(1356,8781492448434473623694),(1359,12214648895),(1371,74962293209714411527602344),(1382,7158165463545855164550),(1384,134704335896755),(1389,292188609947429303471884066854),(1392,56523739179593322934091839),(1406,113812742463626),(1411,128106460790951),(1422,71938982405888517386354822),(1454,909359),(1463,12483256435),(1465,837769589873303595),(1470,549472143847866394),(1473,299617156619161784526542594073),(1479,13825335343),(1503,355820107844632593),(1509,14362787959),(1515,13825433678),(1516,138554572234864),(1544,12214788211),(1548,16644006008),(1549,1007718),(1551,102266796204086),(1553,7986897002),(1556,138552827412599),(1561,136351925067834),(1566,131949382230128),(1573,14362271850),(1575,131955757604976),(1590,6845587483),(1591,7158178974346951868550),(1594,16912449647),(1599,1687663),(1607,102816619479187),(1613,102814740168732),(1620,968374536943911051),(1622,1116995522328051832),(1631,1085468127255675049),(1634,626456299680519723188659241094),(1641,1117025212699369670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7d403288c9013d 0x14ba032c03d005a 0x39429a832f00ba 0x19401988c902ea) (w 0xb402f803d03ea 0xce01e81f50a66 0x14bc0ff801f1989 0xb402f80390256)) (q (w 0x2cc0fa85290052 0x7e016805f0742 0x6a429d82f9021d 0x66c0aa801f14fe) (w 0xe840148039122a 0x1f8c02f802d0066 0x7e0fa8533004e 0x7d40eb84330255))) (q (q (w 0x63400f403d80be 0x9c0168033007a 0x16640d481f2803f 0x1254334806303ce) (w 0x31bc26085110002 0x63411186a10062 0x9c0eb81d502be 0xd4016805f0066)) (q (w 0x11432f4001803e 0x4d40268c8f03ea 0xd400084810866 0x602f8033003e) (w 0x10cc0d18adb01c5 0xd4570812503ae 0xa401c847b08ee 0x63c0ba818b0182)))) (q (q (q (w 0xb402f80270002 0x10cc14281d2803f 0x364016805f03ea 0x7c01380010316) (w 0x60fa801f0256 0x152401c85271501 0x2a7c2a88a8903c2 0xfc1ec817103ee)) (q (w 0x602f80010c22 0x9e63f801f805e 0x19e2014c0010201 0x409e402d8222) (w 0xce319801e8063 0x10bc3198c3d003d 0x1df401740358b8e 0x10bc3198035077a))) (q (q (w 0xba01ac0010b8e 0x171c2178633189e 0x10201ac001006a 0xc0c0d8403980f6) (w 0x8bc12c403d8592 0x1062a883f50cca 0x17ca022c0011705 0x76426c81d110b2)) (q (w 0x15a4048843303a6 0x18cc1e48001006a 0x2f64017404d8002 0x15fc0008633009a) (w 0xbc1e48208805f 0x18cc0058013000a 0xbe00080350ad2 0xfec1f982e90aa1))))) (q (q (q (q (w 0x13601a85690b72 0x27c1f4830102b9 0x1f401f806d0082 0x15a4048800b009a) (w 0xc72017c02f006a 0x408b40358002 0x13600082028083 0x95202ec0010401)) (q (w 0x438d405f8002 0x196000812680c7 0x432036c00103f9 0x41e240718002) (w 0x1e600083c880eb 0x2f203fc00100fd 0x90401a40018002 0xc63be8030811b))) (q (q (w 0x7a01ac77d0069 0x1f3c00f409b818a 0xddc3e780328157 0x8dc01840b58602) (w 0xc205ec7cf03de 0x232018c7cf072a 0xc413880db0efa 0xbc3e780bd0a32)) (q (w 0xd2018c0b505e6 0xc0108019152a 0x9c406d80310f9e 0x146424f83c08033) (w 0x9c406d81830482 0x36c3e780350032 0x1df4055401984e2 0xc404280190bfa)))) (q (q (q (w 0xc60bf816c8033 0x297201ac18300d1 0xfb4058406982b6 0x2ae1f889e2811b) (w 0x892022c3eb0089 0xc8400f40b1854e 0x2f605980d2816b 0x3362a889230a81)) (q (w 0x33e5238b071479 0x1e2069cc11003d 0x7a06acc1116ba 0x18b400f40e396de) (w 0x30a40438a7a81e3 0x120c121825881ff 0x40601180870336 0x42c08080ff00e1))) (q (q (w 0x8540b9407184f2 0x7c1fb85bf05e6 0x103c20580ab040a 0x106c1d383a5068a) (w 0x31d42f385ef0186 0x6c0c780c1093e 0x514097818b0fb2 0xe240d381a90a42)) (q (w 0x8543fb89068037 0xd9c0ef82f10492 0x166c097801b031e 0x16fc1c484890186) (w 0x179c1f585fb07ee 0x103c155401b828a 0xdc07783a50cd2 0x6a429081450036)))))) (q (q (q (q (q (w 0x16fc1c480710186 0x179c1f585fb07ee 0xf34006401b8912 0x6c1b48acd0436) (w 0x166c1c480710092 0x17ec24483f70b7e 0x10200dc5e707d6 0xb4a020c2bf0676)) (q (w 0x172038c56f093e 0x103417940ab833a 0x127c0f782e3006a 0x5d404980910cd2) (w 0x2172060c1b300e2 0x1ec04086690126 0x69c06081610306 0x12f2038c1b300e2))) (q (q (w 0x394079805f177e 0xb5c334809303ae 0x60c06d80710512 0x32a038c58502c2) (w 0x25c1ae407b8126 0x108c2c2807b0116 0x1f8203dc0930ade 0xdf414583730d6e)) (q (w 0x155a04bc5ef06e2 0x108c2b7801f01c2 0x1ee04b807b0126 0x25e21183b300e1) (w 0x25c63a801b003d 0x15bc15d84fe8037 0x17c25e85850272 0x7aa00dc0710036)))) (q (q (q (w 0x113400f4071810e 0x17c1c18078810f 0x21a04bc49507e2 0x140c1fc805f0706) (w 0x25c05280fb0152 0x3d42824087892a 0x21c4e780a4812f 0x2a60e68542810f)) (q (w 0x21e05280870b0d 0xfac32d81190b31 0x1254108821707ee 0x3e405e89808183) (w 0xfdc1fc80a8817b 0xe0400f84950153 0x2942268495010e 0x21e21e89610026))) (q (q (w 0x39a052c3b30739 0x38610c82db0356 0x39e17983bb05e9 0x39a077c031003d) (w 0x9740a640f5800a 0xbb207fc21501f7 0x4063c1823100de 0x17a086c37b003d)) (q (w 0x3b402f410f828a 0x1e618f807881db 0x17a089c7d900bd 0xc84078411585ca) (w 0x153c0328550822f 0x176065805c80cb 0x155a08cc97b003d 0x153a093c8330e72))))) (q (q (q (q (w 0x4a2086c54d021a 0xe2402f41298716 0x4b631a801e8257 0x67a097c23300bd) (w 0xa9c50183870dae 0x30e061805e8267 0x34a09cc1a708e9 0x6a41a8413d8c5a)) (q (w 0x51631680328287 0x43208ccc1f0231 0x1e3c02f410d983e 0x236116808c828f) (w 0x512077c62d01dd 0x32402f40318062 0x15e02b805e8193 0x16a029c05300bd))) (q (q (w 0x44407b405b8222 0x4d609a805e81ef 0x181a079c0f300bd 0x49402f414d8222) (w 0x47e08f805e824b 0x17a02cc05900bd 0x4441c6411d823a 0x5661c5805e82ab)) (q (w 0x17a0adc97d00bd 0x2bf402f415d83ca 0x59e4d2805e82bf 0x17a0b6c1110579) (w 0x2a6402f416f939e 0x5ce355805e82e3 0x17a0bac9b300bd 0x262402f41798cea)))) (q (q (q (w 0x62e502805e8303 0x17a0c9c41f00bd 0x4441e341959392 0x68e08883648333) (w 0x17a0d2ccbf00bd 0x86c02f41ab9952 0x6c6350805e835b 0x221a0d9c1110fe1)) (q (w 0x21c02f41bb8222 0x4460888442810f 0x17a05fc0bf00bd 0xf3402f41c1952a) (w 0x6160c2805e838f 0x17a090c12100bd 0x298c02f41d18482 0x426084805e83a7))) (q (q (w 0x17a07ec0fd00bd 0xfc02f41d58ea6 0x33e067805e807f 0x17a05ec0bd00bd) (w 0x4a402f41438286 0x17e05b805e8253 0x432020c04b0081 0x6bc4ec40b78c6a)) (q (w 0x6be0bb832a821b 0x484086803b0179 0xdc40bf8059028e 0x3bc63f82a716ba) (w 0x43c48340318062 0xc9c01940ef8256 0xc431a8118821b 0x56405e815a8233))))))) (q (q (q (q (q (q (w 0x56407e8184817b 0x1fe316807e81fb 0x1941b0829b0909 0x13940ac81c90aae) (w 0x154460f854f01a6 0x34e01886330a7e 0x43606980610219 0xc0415680b1035d)) (q (w 0x2c605a83fd01c2 0x34c08680610c66 0x702070c179049a 0x48a086c159163a) (w 0xef404281d50416 0x18c20a3c16f02b2 0x6540c7801f029e 0xec12d8173026a))) (q (q (w 0x51c24981930086 0x4bc070805902de 0x18cc0ac80d300c2 0x153c185853e8087) (w 0x33a069c0310a9a 0x59c09380f9026e 0xc429f85410aaa 0x24f407f81f0819f)) (q (w 0x5740da80bd02a2 0x307c2a1801f1796 0x14fc2ab81dd130e 0xdc06780e50a82) (w 0x83409080590212 0x10c018848301a6 0x94c09f403782b2 0x88205ec19f09ca)))) (q (q (q (w 0x4a40898195121e 0x124c08687750076 0xee021812f02b2 0x2fc12d81390d35) (w 0x98c077829102d6 0xec11382fd0542 0xee097804302b2 0xe8c24184490eb5)) (q (w 0x6b409181cb02d6 0x67c0c0813104be 0xdc0218159054e 0x5640c8816f00b2) (w 0x93401d80ea817f 0x5bc05f80c30286 0xdc021827100b2 0x3408780fc8077))) (q (q (w 0x3ea05fc043035a 0x45400840c3843a 0x58c06181f101de 0x4ca061c0490026) (w 0x1640ac80430392 0x75402480be819f 0xec067810b0186 0xd0201bc0370086)) (q (w 0x5340188635183e 0x5340a4403b806e 0x10e01d8061006e 0xdc01d80610735) (w 0x4ec3c482688077 0xec05fc3771866 0x4b201dc0370086 0xdc018854d0706))))) (q (q (q (q (w 0x10c0188c1e8087 0xdc5ae80670087 0x594027813280cf 0xc9c31881c9077a) (w 0xec1c3803100ce 0x18c403340c38086 0x10c061805500e2 0x161201dc03b070e)) (q (w 0xde409e404380da 0x19e01b80310aa2 0x601b862d0001 0x1b64bc8a5d0139) (w 0xaa403787830379 0x834136849f04a2 0x18b414a406f841e 0x33e5ae80f08187))) (q (q (w 0x3fc10a818d05e1 0x73c0ef825d082a 0x15404181ea81c3 0x15341c1813c81cb) (w 0x48a07cc0370062 0x7340b280e10542 0xe1c16d8085077a 0x33c01b40e18216)) (q (w 0xdc0a680c2819f 0x68c17840018002 0x30e1908301010a 0xdc033810b0002) (w 0x4040de40018076 0x1cc00b8bcb01ba 0x14fc2a8854f0276 0x401b80310a82)))) (q (q (q (w 0x8e40de40178076 0x2140808259005a 0x3c2016c10b0602 0x1bc01681b70112) (w 0xdc0a68001002e 0x30c06740018076 0xec01b80f90216 0x155c02780bc802f)) (q (w 0xe6407585490a06 0x7c5e580dd01ca 0xc429f854d0706 0x9c41c3862d006e) (w 0xb600b80010076 0x1d6c0d9840f13f9 0x207c0f68047128a 0x72415b80e1046a))) (q (q (w 0x5c016810b0906 0x41c381bf054e 0xec01b82710062 0x139409d82ba8003) (w 0xc42a0853f0aa2 0xb6042838e802f 0xd7201bc00100be 0x127c081403b8116)) (q (w 0x1b2023c001018e 0x52c24f81f900d6 0x1fa027c20d041e 0xd7202fc0010bfa) (w 0xc840428c6d0d96 0x15342bd856501e2 0x42fe803100be 0x2540e9405f8c5a)))))) (q (q (q (q (q (w 0x19e16d81cd015a 0x66c0cb80c90079 0x834186823f15a2 0x1ce4e3815280d7) (w 0x270c039806b00f5 0x1bcc03380030356 0x31c04283bd093e 0x18c43b583771866)) (q (w 0x408c814509a6 0x544164406b80be 0x18b40328b7d0aae 0x14fc2a084e503b6) (w 0x11c06640658062 0x127c04780651796 0xc429f854909ca 0x1a2023c06b00be))) (q (q (w 0x9b4083815706ae 0x19624f820d0296 0x5ec06580ab02e9 0x17c023800100ca) (w 0xd340bd406980d6 0x214475881280f7 0x313a03fc301018e 0x30a41fb85a300e6)) (q (w 0xc03f81b71896 0x4032807b02f6 0x17c0358047028a 0xfdc03985a28113) (w 0xbc0db8c4b1852 0x1ec04480690072 0x11c000806502f6 0xbe0a2806b00be)))) (q (q (q (w 0x2400780130181 0xbe0008145005e 0x2fc3b54017802e 0x10201cc145005e) (w 0x15742b284a5053a 0x1bec0e240418002 0xc0404282f300fe 0x41f883f7036e)) (q (w 0x1040258104808f 0x12cc2fe802f0ec6 0x51401c80470b46 0x11c2f08001002e) (w 0x5e00b81450072 0x15142518b73177d 0xbe00080310a82 0x38a01cc0010739))) (q (q (w 0x106193800118fe 0x1b7c00881a101dd 0x5c01b83010272 0x45c02080d30286) (w 0x4f2008c00118fe 0xde0008011171e 0xe631680390021 0x1b2c0b6803b0c7d)) (q (w 0x214088857b0aca 0x401c832107e2 0x4601b80110c5a 0x9a01bc031016d) (w 0xe601b80610002 0x3a403b812b0475 0x15642b985770afa 0x10603080170002))))) (q (q (q (q (w 0x2ada025c061003d 0x11740f4879b0166 0x5c106830d06c6 0x19c01d81aa80bf) (w 0x1e2404283bd08d6 0x18c4008876b1866 0x54c38480370072 0x61c17f805f0036)) (q (w 0x18c406381410652 0x1bcc269876b1866 0x401b849f0072 0x155a01bc011002e) (w 0x18b409581c9027e 0x153c12b84e50a7e 0xc400085450a92 0xbe01780170022))) (q (q (w 0x8f201cc06d04a1 0x83c11f849f0532 0x1240008229041a 0xbc00b80370022) (w 0x71c0d6800c8077 0x17e1448174801b 0x1594032c047003d 0xbc01b8c7f0c5a)) (q (w 0x11c2bd40678002 0xdc01780110082 0x17c0ce805c8083 0x1040e48049001a) (w 0xdc008802f0256 0x62427a400d802e 0x1942d185c30bbe 0x2e3c316801b00ce)))) (q (q (q (w 0x44006802f0002 0x3600b80370076 0x16441fb8381012d 0x2a1c0db80010b0e) (w 0x150c004800f0026 0x1a3c000c031001a 0x3604980008013 0x2007c0910001)) (q (w 0x75c00040118866 0x5e0c180008027 0x200dc1610001 0x3cc000402f81da) (w 0xde34e80008063 0x201dc2790001 0x5c4000404184f6 0x1265258000808f))) (q (q (w 0x202ec1f30001 0x664000405f85c6 0x19e0d8800080cb 0x2034ccad0001) (w 0x6ec000406b9936 0x1ce06d800080db 0x203dc28d0001 0xee4000407f81a2)) (q (w 0x23e0f780008113 0x2012c0250001 0xd4000409183a2 0x24e1c88000806b) (w 0x201fc03f0001 0x1c000409598de 0x600c8000800f 0x564015805700e1)))))))) (q (q (q (q (q (q (w 0x6a4064807a8033 0xce030803280af 0xecc06280510071 0x7ec0d3807a8073) (w 0xbe02b802f024a 0x8c010804702e5 0x164048815f021a 0x9c011c03f02b2)) (q (w 0xdc03b850a808f 0x27a028c00f001a 0x1b92029c08100a6 0x2f2c02340398072) (w 0x19c04a4071807e 0x5f404f406780fe 0xd2017c031005e 0x8c40bb4077893e))) (q (q (w 0xa9c1cf80a11086 0x78c026407f8022 0x1362a084e50aae 0x2f5c4ae808d0ce5) (w 0x1c4046cc191836 0x8e011803f03c2 0x8c24f8039008d 0xca011c03f1796)) (q (w 0x49409940398642 0x1cc0ac808700fe 0x64018809504e2 0x4741d440478046) (w 0xc4023810d143a 0x334c011801902b2 0x5ac0cd4031854e 0xf7c099875b023e)))) (q (q (q (w 0x43c02e80130022 0xc40d281cb0752 0xa9c0ac802319a6 0x9402e80128063) (w 0xcc01140478022 0x64a019c03f0c62 0x66006803f0032 0x1840198031004d)) (q (w 0xc601f86310046 0xecc00cc019004d 0xcc095803b0062 0x9e01f80230c62) (w 0x8c24f80390069 0x19c0114031807e 0x6544a24033804e 0xfc02c818b054e))) (q (q (w 0xd4190804a8073 0xe463f803f093e 0xcc01880130902 0x14c0178057008e) (w 0xc8400c80270046 0xfc24f8061006a 0x6608d80138046 0x8e1d9839b0025)) (q (w 0x3da013c3630755 0x1b404481690172 0xc62408924805f 0x2143fa8065150d) (w 0x2ec01540338026 0x20c0e280e68057 0xecc05a4035800a 0x8601080308073))))) (q (q (q (q (w 0xd0c611899d0b85 0xfcc052403187e2 0x16c04f403b83c2 0x4c5c78028807f) (w 0x2c03e803e8053 0x9c0e1400b805a 0x1acc1a580d70342 0x6a40aa807b0622)) (q (w 0x1e2013c0130012 0x2e3c01c402d971e 0xa40058013007f 0x354009400b8026) (w 0x4c5ae8038808f 0x2e00580470066 0x2a019c3010501 0x841414035806a))) (q (q (w 0x4c017803b00aa 0xd400580050006 0xa0c019803e8007 0x3d2002c081013e) (w 0xb4040809f003a 0xc0408283000a 0xc5a001c0130016 0x16051801501be)) (q (w 0x9402e80070092 0xc007800d004e 0xc2003c0290026 0x145c3348051062a) (w 0x34045803700d6 0xc00383b3001e 0x95c18a81b88017 0x170c27a85e70602)))) (q (q (q (w 0xfc419083431846 0x1c0058081014a 0x1e00983b30052 0x1602480a70009) (w 0xc007800d0026 0x1c19380a48017 0x2d7405840078026 0x5600383b30026)) (q (w 0x67a00ecc110045 0x341cf809904be 0x4600880070006 0x2e00e802b0015) (w 0x4600380150022 0x4c023810b0009 0xc003800f001a 0x2e0058006800b))) (q (q (w 0x1a200ac0550265 0x1ac0248669118e 0x340058015006e 0x440038003001e) (w 0x5540094003800a 0x1600180170906 0x84c48181c30139 0x1e0018017041e)) (q (w 0x4c5c786350135 0x3600180ae8017 0x345e586e50739 0x160098005000e) (w 0x23400f40078016 0x4c5c7800703c2 0xf2002c0050c6a 0x1040cb849f01b2)))))) (q (q (q (q (w 0xc002801b010a 0x1e001800500ee 0x17c163840d07b9 0x3c051849f011e) (w 0x2140368041032e 0x6c00b80130126 0x1400380770006 0xc0e440058006)) (q (w 0x17cc3588062800f 0x160a005c55109b2 0x13242a0857b008a 0x360f083e50c52) (w 0x3e001806f0009 0x3c31a80c500e9 0x9c403980130002 0x1a000c003000a))) (q (q (w 0x140008007870e 0x4001804e8003 0x3c006800a801f 0x1cc00081e10026) (w 0x6001800504e2 0x600080070009 0x1ba003c70f0025 0x260018009070e)) (q (w 0x15ec1fc857d0086 0xc13880730a82 0x62005c0050026 0x3600280090dca) (w 0x1df426280070015 0x1cc0068017115e 0x134001800504e2 0x24006877d0276)))) (q (q (w 0x5c00988af0016 0xc002827100e6 0x600086e4800f 0x1c00086350235) (w 0x4c001827100e6 0xe2268001800a 0x7a002c0a90001 0x142c840078006)) (q (w 0xdf4001801f0002 0xe00085930b0e 0x16441c18005000d 0x5bc00140058002) (w 0x50002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h112 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1629 u16 16) u160 160),(R Z3093 u188 188),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z555 79),Z1990,(R u127 Z3254 127),(R u79 Z555 79)⟩,⟨(R u82 Z1109 82),(R u112 Z2255 112),Z3982,(R u82 Z1109 82)⟩,⟨Z1356,(R u63 Z2823 63),(R Z4076 u96 96),Z1356⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1737 98),(R u63 Z3127 63),(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2040,(R Z3900 u72 72),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1162,(R u63 Z2399 63),Z4016,Z1162⟩,⟨Z1401,Z2904,Z4107,Z1401⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u98 Z1827 98),(R Z3201 u190 190),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z917,(R Z2111 u109 109),(R Z3921 u76 76),Z917⟩,⟨Z1199,(R Z2619 u179 179),(R Z4035 u96 96),Z1199⟩,⟨Z1479,(R Z2960 u123 123),(R Z4126 u109 109),Z1479⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1904 u109 109) u117 117),(R u63 Z3232 63),(R u65 Z443 65)⟩,⟨(R u82 Z1010 82),(R Z2195 u171 171),(R Z3942 u78 78),(R u82 Z1010 82)⟩,⟨Z1274,Z2755,(R Z4055 u109 109),Z1274⟩,⟨Z1512,Z3013,(R Z4154 u115 115),Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1666 1) 34),Z3111,(R u65 Z27 65)⟩,⟨(R Z562 u76 76),Z2000,(R u63 Z3268 63),(R Z562 u76 76)⟩,⟨(R u82 Z1119 82),(R Z2273 u76 76),Z3992,(R u82 Z1119 82)⟩,⟨(R Z1367 u155 155),(R u127 Z2841 127),Z4081,(R Z1367 u155 155)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u98 (R Z1745 u66 66) 98),(R u63 Z3137 63),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2051 112),(R Z3905 u72 72),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1171,(R u112 (R u80 Z2479 80) 112),Z4021,Z1171⟩,⟨Z1429,(R Z2910 u128 128),Z4111,Z1429⟩⟩,⟨⟨Z307,(R u98 Z1838 98),Z3211,Z307⟩,⟨Z948,Z2117,(R (R Z3925 u76 76) u96 96),Z948⟩,⟨(R (R Z1229 u72 72) u96 96),Z2690,(R Z4040 u109 109),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1491,(R Z2964 u123 123),(R Z4130 u109 109),Z1491⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1942 98),(R u63 Z3236 63),(R u65 Z450 65)⟩,⟨Z1038,Z2205,(R (R Z3946 u78 78) u96 96),Z1038⟩,⟨Z1285,Z2799,Z4061,Z1285⟩,⟨(R (R Z1547 u78 78) u96 96),(R u63 Z3019 63),(R Z4158 u117 117),(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 (R u65 Z1694 65) 98),(R (R Z3118 u123 123) u128 128),(R u65 Z31 65)⟩,⟨(R u79 Z656 79),(R Z2008 u111 111),Z3317,(R u79 Z656 79)⟩,⟨Z1129,(R Z2302 u173 173),(R Z3998 u109 109),Z1129⟩,⟨Z1381,(R Z2880 u184 184),(R Z4092 u115 115),Z1381⟩⟩,⟨⟨(R u65 Z231 65),Z1777,(R u127 Z3151 127),(R u65 Z231 65)⟩,⟨(R u82 Z903 82),Z2065,(R Z3911 u72 72),(R u82 Z903 82)⟩,⟨(R Z1179 u95 95),(R (R Z2537 u115 115) u117 117),Z4027,(R Z1179 u95 95)⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z2934 u185 185),Z4116,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z342,Z1850,Z3221,Z342⟩,⟨(R Z966 u115 115),(R u98 Z2154 98),(R (R Z3930 u76 76) u109 109),(R Z966 u115 115)⟩,⟨Z1235,(R Z2697 u115 115),Z4046,Z1235⟩,⟨(R Z1495 u95 95),Z2992,(R Z4143 u117 117),(R Z1495 u95 95)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1958,(R u63 Z3240 63),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨Z1057,(R (R Z2219 u111 111) u123 123),(R (R Z3951 u78 78) u109 109),Z1057⟩,⟨(R u82 Z1323 82),Z2806,(R Z4066 u96 96),(R u82 Z1323 82)⟩,⟨(R u63 Z1557 63),(R u63 Z3029 63),Z4162,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1731 98),(R Z3123 u128 128),(R u65 Z125 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2015,Z3866,(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1155 u151 151),(R u112 Z2369 112),Z4010,(R Z1155 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2888,Z4100,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1795 u115 115),Z3177,(R u65 Z238 65)⟩,⟨(R u82 Z910 82),Z2093,(R Z3915 u72 72),(R u82 Z910 82)⟩,⟨Z1190,(R u98 (R u82 Z2587 82) 98),Z4031,Z1190⟩,⟨(R Z1471 u157 157),Z2945,Z4120,(R Z1471 u157 157)⟩⟩,⟨⟨(R u79 Z346 79),Z1867,(R Z3225 u128 128),(R u79 Z346 79)⟩,⟨(R u82 Z998 82),Z2166,(R Z3936 u76 76),(R u82 Z998 82)⟩,⟨Z1265,(R Z2722 u181 181),(R Z4050 u96 96),Z1265⟩,⟨Z1500,Z2998,Z4148,Z1500⟩⟩,⟨⟨Z522,(R Z1984 u167 167),(R u63 Z3244 63),Z522⟩,⟨(R Z1074 u117 117),Z2233,(R Z3957 u78 78),(R Z1074 u117 117)⟩,⟨(R u82 Z1331 82),(R u63 Z2815 63),(R Z4072 u96 96),(R u82 Z1331 82)⟩,⟨(R u63 Z1568 63),(R u63 Z3036 63),Z4166,(R u63 Z1568 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1630 u16 16) u160 160),(R Z3094 u188 188),(R u65 Z24 65)⟩,⟨(R u79 Z556 79),Z1991,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u79 Z556 79)⟩,⟨(R u82 Z1113 82),Z2257,Z3984,(R u82 Z1113 82)⟩,⟨(R Z1363 u155 155),(R u63 Z2824 63),(R Z4077 u96 96),(R Z1363 u155 155)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1739 98),(R u63 Z3128 63),(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2042 112),(R Z3901 u72 72),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1165,(R u112 Z2472 112),Z4017,Z1165⟩,⟨Z1404,(R Z2906 u128 128),(R Z4108 u115 115),Z1404⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u98 Z1828 98),Z3208,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨Z924,(R Z2112 u109 109),(R Z3922 u76 76),Z924⟩,⟨Z1202,(R Z2620 u179 179),Z4037,Z1202⟩,⟨Z1481,(R Z2961 u123 123),(R (R Z4127 u109 109) u115 115),Z1481⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1932 98),(R u63 Z3233 63),(R u65 Z446 65)⟩,⟨(R u82 Z1011 82),(R Z2196 u171 171),(R Z3943 u78 78),(R u82 Z1011 82)⟩,⟨Z1277,Z2793,Z4058,Z1277⟩,⟨Z1516,Z3015,(R Z4155 u115 115),Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1668 1) 34),Z3112,(R u65 Z28 65)⟩,⟨Z618,Z2003,(R u63 Z3269 63),Z618⟩,⟨(R u82 Z1120 82),(R Z2297 u173 173),Z3994,(R u82 Z1120 82)⟩,⟨Z1369,(R u127 Z2852 127),Z4082,Z1369⟩⟩,⟨⟨(R u65 Z221 65),Z1746,(R u63 Z3138 63),(R u65 Z221 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2054 112),(R Z3906 u72 72),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1174,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4022,Z1174⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z2911 u128 128),Z4112,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z310,(R u98 Z1839 98),Z3212,Z310⟩,⟨Z949,(R u98 Z2145 98),(R Z3927 u76 76),Z949⟩,⟨(R (R Z1232 u72 72) u96 96),Z2691,Z4043,(R (R Z1232 u72 72) u96 96)⟩,⟨Z1492,Z2965,(R Z4131 u109 109),Z1492⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1943 98),(R u63 Z3237 63),(R u65 Z452 65)⟩,⟨Z1039,Z2211,(R Z3948 u78 78),Z1039⟩,⟨Z1286,(R Z2801 u117 117),Z4062,Z1286⟩,⟨(R (R Z1549 u78 78) u96 96),(R u63 Z3023 63),(R Z4159 u117 117),(R (R Z1549 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3119 u123 123) u128 128),(R u65 Z32 65)⟩,⟨(R u79 Z658 79),(R Z2009 u111 111),Z3318,(R u79 Z658 79)⟩,⟨(R Z1151 u151 151),Z2329,(R Z4006 u115 115),(R Z1151 u151 151)⟩,⟨(R Z1388 u95 95),(R Z2881 u184 184),(R Z4094 u117 117),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1779,(R u127 Z3154 127),(R u65 Z232 65)⟩,⟨(R u82 Z906 82),Z2076,(R (R Z3912 u72 72) u115 115),(R u82 Z906 82)⟩,⟨(R Z1180 u95 95),(R u98 (R u82 Z2577 82) 98),(R Z4028 u115 115),(R Z1180 u95 95)⟩,⟨Z1447,(R Z2935 u185 185),Z4117,Z1447⟩⟩,⟨⟨(R u79 Z343 79),Z1852,Z3222,(R u79 Z343 79)⟩,⟨(R Z967 u115 115),(R u98 Z2157 98),(R Z3933 u76 76),(R Z967 u115 115)⟩,⟨Z1248,Z2699,Z4047,Z1248⟩,⟨(R Z1496 u95 95),Z2994,(R Z4144 u117 117),(R Z1496 u95 95)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z1979 u167 167),(R u63 Z3241 63),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z1063,(R (R Z2221 u111 111) u123 123),(R Z3954 u78 78),Z1063⟩,⟨(R u82 Z1325 82),(R u63 Z2808 63),(R Z4067 u96 96),(R u82 Z1325 82)⟩,⟨(R u63 Z1560 63),(R u63 Z3030 63),Z4163,(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1732 98),Z3124,(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2018,(R (R Z3895 u72 72) u76 76),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1156,(R (R Z2380 u78 78) u109 109),Z4011,Z1156⟩,⟨(R (R Z1393 u95 95) u123 123),Z2891,Z4102,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1796 u115 115),(R Z3198 u190 190),(R u65 Z239 65)⟩,⟨(R u82 Z912 82),Z2094,(R Z3916 u72 72),(R u82 Z912 82)⟩,⟨Z1191,Z2603,Z4032,Z1191⟩,⟨(R Z1472 u157 157),Z2948,Z4121,(R Z1472 u157 157)⟩⟩,⟨⟨(R Z349 u72 72),Z1882,(R Z3226 u128 128),(R Z349 u72 72)⟩,⟨(R u82 Z1000 82),Z2170,(R Z3937 u76 76),(R u82 Z1000 82)⟩,⟨Z1268,(R Z2724 u181 181),Z4052,Z1268⟩,⟨Z1503,Z3003,Z4150,Z1503⟩⟩,⟨⟨(R u79 Z550 79),Z1985,(R u63 Z3245 63),(R u79 Z550 79)⟩,⟨(R Z1075 u117 117),(R u112 Z2250 112),(R Z3958 u78 78),(R Z1075 u117 117)⟩,⟨(R u82 Z1332 82),(R u63 Z2817 63),(R (R Z4073 u96 96) u115 115),(R u82 Z1332 82)⟩,⟨(R u63 Z1571 63),(R u63 Z3037 63),Z4167,(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1631 u16 16) u160 160),(R Z3095 u188 188),(R u65 Z25 65)⟩,⟨(R u79 Z557 79),Z1996,(R u63 Z3265 63),(R u79 Z557 79)⟩,⟨(R u82 Z1114 82),(R u112 Z2261 112),Z3986,(R u82 Z1114 82)⟩,⟨(R Z1364 u155 155),(R u63 Z2826 63),(R Z4078 u96 96),(R Z1364 u155 155)⟩⟩,⟨⟨Z139,(R u98 Z1740 98),(R u63 Z3135 63),Z139⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,(R Z3902 u72 72),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1167,(R u112 (R u80 Z2474 80) 112),Z4018,Z1167⟩,⟨Z1413,(R Z2907 u128 128),(R Z4109 u117 117),Z1413⟩⟩,⟨⟨Z300,(R u98 Z1836 98),Z3209,Z300⟩,⟨Z935,(R Z2115 u109 109),(R Z3923 u76 76),Z935⟩,⟨Z1212,Z2647,Z4038,Z1212⟩,⟨Z1483,(R Z2962 u123 123),(R (R Z4128 u109 109) u117 117),Z1483⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1936 98),(R u63 Z3234 63),(R u65 Z447 65)⟩,⟨Z1023,Z2198,(R Z3944 u78 78),Z1023⟩,⟨Z1280,Z2794,(R Z4059 u115 115),Z1280⟩,⟨Z1533,Z3016,(R Z4156 u115 115),Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 (R u65 Z1689 65) 98),Z3113,(R u65 Z29 65)⟩,⟨Z627,(R Z2005 u111 111),(R u63 Z3271 63),Z627⟩,⟨(R u82 Z1121 82),(R Z2299 u173 173),Z3995,(R u82 Z1121 82)⟩,⟨Z1370,(R (R Z2855 u115 115) u117 117),(R Z4084 u109 109),Z1370⟩⟩,⟨⟨(R u65 Z225 65),Z1763,(R u63 Z3139 63),(R u65 Z225 65)⟩,⟨(R u82 Z901 82),(R Z2060 u72 72),(R Z3907 u72 72),(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),Z2488,Z4023,(R Z1176 u95 95)⟩,⟨(R (R Z1443 u76 76) u96 96),Z2912,Z4113,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1840 98),Z3213,(R u79 Z340 79)⟩,⟨Z951,(R u98 Z2148 98),(R Z3928 u76 76),Z951⟩,⟨(R (R Z1233 u72 72) u96 96),Z2693,(R Z4044 u115 115),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1493,Z2966,(R Z4132 u109 109),Z1493⟩⟩,⟨⟨Z455,(R u98 Z1948 98),(R u63 Z3238 63),Z455⟩,⟨Z1051,(R (R Z2217 u111 111) u123 123),(R Z3949 u78 78),Z1051⟩,⟨(R u82 Z1316 82),(R Z2802 u117 117),Z4063,(R u82 Z1316 82)⟩,⟨(R (R Z1550 u78 78) u96 96),(R u63 Z3024 63),(R Z4160 u117 117),(R (R Z1550 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 (R Z1729 u2 2) 34),(R (R Z3120 u123 123) u128 128),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z669 u78 78) u109 109),(R Z2010 u111 111),Z3488,(R (R Z669 u78 78) u109 109)⟩,⟨(R Z1153 u151 151),Z2339,(R Z4007 u117 117),(R Z1153 u151 151)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2883 u184 184),Z4096,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),Z1781,(R u127 Z3163 127),(R u65 Z233 65)⟩,⟨(R u82 Z907 82),Z2077,(R (R Z3913 u72 72) u117 117),(R u82 Z907 82)⟩,⟨(R Z1181 u95 95),(R u98 (R u82 Z2583 82) 98),(R Z4029 u117 117),(R Z1181 u95 95)⟩,⟨(R Z1469 u157 157),(R Z2938 u185 185),(R Z4118 u115 115),(R Z1469 u157 157)⟩⟩,⟨⟨(R u79 Z344 79),Z1854,Z3223,(R u79 Z344 79)⟩,⟨(R Z969 u115 115),(R u98 Z2158 98),(R (R Z3934 u76 76) u115 115),(R Z969 u115 115)⟩,⟨Z1262,Z2706,Z4048,Z1262⟩,⟨(R Z1497 u95 95),Z2995,Z4146,(R Z1497 u95 95)⟩⟩,⟨⟨Z512,(R Z1982 u167 167),(R u63 Z3242 63),Z512⟩,⟨(R Z1071 u117 117),(R (R Z2222 u111 111) u123 123),(R (R Z3955 u78 78) u115 115),(R Z1071 u117 117)⟩,⟨(R u82 Z1328 82),(R u63 Z2811 63),(R Z4068 u96 96),(R u82 Z1328 82)⟩,⟨(R u63 Z1562 63),(R u63 Z3031 63),Z4164,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1735 98),(R u63 Z3125 63),(R u65 Z127 65)⟩,⟨(R u79 Z761 79),Z2021,(R (R Z3896 u72 72) u78 78),(R u79 Z761 79)⟩,⟨Z1158,(R u63 Z2394 63),Z4012,Z1158⟩,⟨Z1394,Z2895,Z4103,Z1394⟩⟩,⟨⟨Z244,(R Z1798 u115 115),(R Z3199 u190 190),Z244⟩,⟨(R u82 Z914 82),Z2100,(R Z3917 u72 72),(R u82 Z914 82)⟩,⟨Z1192,(R Z2615 u179 179),Z4033,Z1192⟩,⟨(R Z1473 u157 157),Z2957,Z4122,(R Z1473 u157 157)⟩⟩,⟨⟨Z406,(R (R Z1899 u109 109) u117 117),(R Z3227 u128 128),Z406⟩,⟨(R u82 Z1007 82),(R Z2191 u171 171),(R Z3938 u76 76),(R u82 Z1007 82)⟩,⟨Z1271,(R Z2726 u181 181),Z4053,Z1271⟩,⟨Z1504,Z3004,Z4152,Z1504⟩⟩,⟨⟨(R u79 Z551 79),Z1987,(R u63 Z3246 63),(R u79 Z551 79)⟩,⟨(R u82 Z1103 82),Z2252,(R Z3959 u78 78),(R u82 Z1103 82)⟩,⟨Z1337,(R u63 Z2820 63),(R (R Z4074 u96 96) u117 117),Z1337⟩,⟨(R (R Z1627 u16 16) u160 160),Z3071,(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1632 u16 16) u160 160),(R Z3096 u188 188),(R u65 Z26 65)⟩,⟨Z558,Z1997,(R u63 Z3266 63),Z558⟩,⟨(R u82 Z1115 82),(R u112 Z2266 112),(R Z3988 u96 96),(R u82 Z1115 82)⟩,⟨(R Z1366 u155 155),(R u127 Z2840 127),Z4080,(R Z1366 u155 155)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 Z1742 98),(R u63 Z3136 63),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2045 112),(R (R Z3903 u72 72) u96 96),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1168,(R u112 (R u80 Z2476 80) 112),(R Z4019 u96 96),Z1168⟩,⟨Z1424,(R Z2909 u128 128),Z4110,Z1424⟩⟩,⟨⟨Z304,(R u98 Z1837 98),Z3210,Z304⟩,⟨Z936,(R Z2116 u109 109),(R Z3924 u76 76),Z936⟩,⟨Z1215,Z2652,Z4039,Z1215⟩,⟨Z1490,Z2963,(R Z4129 u109 109),Z1490⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1937 98),(R u63 Z3235 63),(R u65 Z449 65)⟩,⟨Z1027,Z2200,(R Z3945 u78 78),Z1027⟩,⟨Z1282,Z2795,(R Z4060 u117 117),Z1282⟩,⟨Z1535,Z3017,(R Z4157 u115 115),Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1692 65) 98),Z3117,(R u65 Z30 65)⟩,⟨Z628,(R Z2006 u111 111),(R u63 Z3273 63),Z628⟩,⟨Z1126,(R Z2300 u173 173),Z3996,Z1126⟩,⟨Z1375,Z2859,Z4090,Z1375⟩⟩,⟨⟨(R u65 Z227 65),Z1765,(R u63 Z3140 63),(R u65 Z227 65)⟩,⟨(R u82 Z902 82),Z2064,(R (R Z3908 u72 72) u109 109),(R u82 Z902 82)⟩,⟨(R Z1177 u95 95),Z2499,(R Z4024 u109 109),(R Z1177 u95 95)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z2933 u185 185),(R Z4114 u109 109),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1841 98),Z3220,(R u79 Z341 79)⟩,⟨Z960,(R u98 Z2151 98),(R Z3929 u76 76),Z960⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z2696 u115 115),(R Z4045 u117 117),(R (R Z1234 u72 72) u96 96)⟩,⟨(R Z1494 u95 95),Z2972,(R Z4142 u115 115),(R Z1494 u95 95)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1955,(R u63 Z3239 63),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z1052,(R Z2218 u111 111),(R Z3950 u78 78),Z1052⟩,⟨(R u82 Z1319 82),(R Z2804 u117 117),Z4064,(R u82 Z1319 82)⟩,⟨(R (R Z1552 u78 78) u96 96),(R u63 Z3025 63),(R Z4161 u117 117),(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1730 98),(R (R Z3122 u123 123) u128 128),(R u65 Z115 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2011,Z3632,(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1154 u151 151),(R u112 Z2367 112),(R Z4008 u117 117),(R Z1154 u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2884 u184 184),Z4098,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),Z1790,(R (R Z3175 u109 109) u117 117),(R u65 Z237 65)⟩,⟨(R u82 Z909 82),Z2083,(R Z3914 u72 72),(R u82 Z909 82)⟩,⟨Z1182,(R u98 (R u82 Z2586 82) 98),Z4030,Z1182⟩,⟨(R Z1470 u157 157),Z2944,(R Z4119 u117 117),(R Z1470 u157 157)⟩⟩,⟨⟨Z345,Z1866,(R Z3224 u128 128),Z345⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),(R (R Z3935 u76 76) u117 117),(R u82 Z997 82)⟩,⟨Z1264,(R Z2721 u181 181),Z4049,Z1264⟩,⟨(R Z1499 u95 95),Z2997,Z4147,(R Z1499 u95 95)⟩⟩,⟨⟨Z521,(R Z1983 u167 167),(R u63 Z3243 63),Z521⟩,⟨(R Z1072 u117 117),Z2223,(R (R Z3956 u78 78) u117 117),(R Z1072 u117 117)⟩,⟨(R u82 Z1329 82),(R u63 Z2814 63),(R (R Z4069 u96 96) u109 109),(R u82 Z1329 82)⟩,⟨(R u63 Z1566 63),(R u63 Z3035 63),Z4165,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1736 98),(R u63 Z3126 63),(R u65 Z128 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u112 Z2039 112),(R Z3899 u72 72),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1161,(R u63 Z2396 63),Z4014,Z1161⟩,⟨Z1400,Z2897,(R Z4104 u109 109),Z1400⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u98 Z1826 98),(R Z3200 u190 190),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,(R (R Z3918 u76 76) u78 78),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1196,(R Z2616 u179 179),Z4034,Z1196⟩,⟨Z1478,(R Z2959 u123 123),Z4123,Z1478⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1903 u109 109) u117 117),(R Z3229 u128 128),(R u65 Z440 65)⟩,⟨(R u82 Z1009 82),(R Z2193 u171 171),(R Z3939 u76 76),(R u82 Z1009 82)⟩,⟨Z1273,Z2753,Z4054,Z1273⟩,⟨Z1510,Z3007,(R (R Z4153 u115 115) u117 117),Z1510⟩⟩,⟨⟨Z554,Z1988,(R (R u63 Z3247 63) u191 191),Z554⟩,⟨(R u82 Z1107 82),(R u112 Z2254 112),(R Z3960 u78 78),(R u82 Z1107 82)⟩,⟨Z1341,(R u63 Z2821 63),(R Z4075 u96 96),Z1341⟩,⟨(R Z1628 u160 160),(R Z3092 u188 188),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
