import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103366643826842) (lf 7584211051) (lf 141838208024582)) (node (lf 10403111059) (lf 6241755211) (lf 8255266875) (lf 10403111059)) (node (lf 53330676293657) (lf 14832836821) (lf 1277980) (lf 53330676293657)) (node (lf 1450033) (lf 15034138830) (lf 133055940280416) (lf 1450033))) (node (node (lf 84122371432583) (lf 4722659249834531618848) (lf 132506722107568) (lf 84122371432583)) (node (lf 100615582834823) (lf 495439944778039310) (lf 8658034801) (lf 100615582834823)) (node (lf 19596214316) (lf 14430036119) (lf 1884262) (lf 19596214316)) (node (lf 1466419) (lf 194620672491619) (lf 1466419) (lf 1466419))) (node (node (lf 13624500363) (lf 12027736546106405347334) (lf 66528306159701) (lf 13624500363)) (node (lf 119309428072601) (lf 114912858316945) (lf 3293509) (lf 119309428072601)) (node (lf 1908903) (lf 119311441666201) (lf 131953610063926) (lf 1908903)) (node (lf 101717107957911) (lf 127008761233574) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 927820697673220230) (lf 15638012103) (lf 2039929) (lf 927820697673220230)) (node (lf 103914654638235) (lf 8855446076609906966672) (lf 128652524994576) (lf 103914654638235)) (node (lf 102266259726474) (lf 67075712827418) (lf 128655746220096) (lf 102266259726474)) (node (lf 16711622839) (lf 4501501009324950700074) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 9799024774) (lf 35738222026781) (lf 7449960551) (lf 9799024774)) (node (lf 14161240211) (lf 15906480331) (lf 16443482301) (lf 14161240211)) (node (lf 123705863938201) (lf 14832803989) (lf 113260167282716) (lf 123705863938201)) (node (lf 62126769446929) (lf 576514084792041504) (lf 133056342933606) (lf 62126769446929))) (node (node (lf 110511187435657) (lf 106115490054304) (lf 4501537042520553046066) (lf 110511187435657)) (node (lf 118209782145159) (lf 114912858267791) (lf 8657969217) (lf 118209782145159)) (node (lf 11745419399) (lf 48934106603545) (lf 2031736) (lf 11745419399)) (node (lf 102816619585683) (lf 16242262243) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 112159850864778) (lf 118210990497927) (lf 16712114389) (lf 112159850864778)) (node (lf 7969822186296669536392) (lf 123709085573265) (lf 3318163) (lf 7969822186296669536392)) (node (lf 1515657) (lf 136903762026649) (lf 113262180548666) (lf 1515657)) (node (lf 101167352037526) (lf 132506789404873) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 2951695242168969052168) (lf 15638143177) (lf 4722911483302723125304) (lf 2951695242168969052168)) (node (lf 103914654638229) (lf 7718232147) (lf 85772107743256) (lf 103914654638229)) (node (lf 1433647) (lf 6510321693) (lf 126457662455886) (lf 1433647)) (node (lf 136902151184537) (lf 130307900137643) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 13355786375) (lf 12685107357) (lf 7449927727) (lf 13355786375)) (node (lf 116558434312338) (lf 14027432077) (lf 16376365244) (lf 116558434312338)) (node (lf 106113677861009) (lf 531473140380483606) (lf 136349911810076) (lf 106113677861009)) (node (lf 106114751783057) (lf 15101305041) (lf 136355146301546) (lf 106114751783057))) (node (node (lf 10403029131) (lf 1679561) (lf 134706483716275) (lf 10403029131)) (node (lf 963870386017198214) (lf 936862535504150670) (lf 3293443) (lf 963870386017198214)) (node (lf 15503515783) (lf 48934106505241) (lf 128654538260526) (lf 15503515783)) (node (lf 102266796662930) (lf 4353927054535982596134) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 96216999387275) (lf 127008023044231) (lf 8121147479) (lf 96216999387275)) (node (lf 3959660571) (lf 132505178579089) (lf 83572547584016) (lf 3959660571)) (node (lf 1400875) (lf 136903761928345) (lf 128655343566906) (lf 1400875)) (node (lf 66524816023607) (lf 15638257865) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 7674638247921714299016) (lf 1663051) (lf 136905574121688) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 117661972979858) (lf 105563317338136) (lf 8117414157133615890572)) (node (lf 495422350444249102) (lf 15101305037) (lf 123159664394326) (lf 495422350444249102)) (node (lf 549472143847866410) (lf 129758144315562) (lf 549472143847866410) (lf 549472143847866410)))) (node (node (node (lf 11208417415) (lf 576496490458316848) (lf 132507057660081) (lf 11208417415)) (node (lf 47830433718279) (lf 8707854109071898132620) (lf 1007735) (lf 47830433718279)) (node (lf 1008894837687255184) (lf 14564384967) (lf 1572928) (lf 1008894837687255184)) (node (lf 16174817457) (lf 15101206689) (lf 16174817457) (lf 16174817457))) (node (node (lf 11476787339) (lf 1630279) (lf 134156727894194) (lf 11476787339)) (node (lf 48932092846089) (lf 62127843434513) (lf 3309861) (lf 48932092846089)) (node (lf 127005875298439) (lf 119311441764505) (lf 117659958689846) (lf 127005875298439)) (node (lf 531455546046693414) (lf 127558852821190) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 113811198713999) (lf 1035945575865442438) (lf 7986896951) (lf 113811198713999)) (node (lf 102814874558603) (lf 132506252353681) (lf 102264245534736) (lf 102814874558603)) (node (lf 102816082649227) (lf 8255152203) (lf 113262583201856) (lf 102816082649227)) (node (lf 12953526455) (lf 16712016073) (lf 12953526455) (lf 12953526455))) (node (node (lf 10134659219) (lf 129206509478091) (lf 8255332459) (lf 10134659219)) (node (lf 35736342732817) (lf 14564368595) (lf 126454038577176) (lf 35736342732817)) (node (lf 96768768688294) (lf 1008927826794610844) (lf 136353804124246) (lf 96768768688294)) (node (lf 103916399648923) (lf 16175177963) (lf 103916399648923) (lf 103916399648923))))) (node (node (node (node (lf 1138823) (lf 103366643761306) (lf 7584211047) (lf 1138823)) (node (lf 12013723795) (lf 6241787981) (lf 1007675) (lf 12013723795)) (node (lf 53330676293649) (lf 16443449557) (lf 100066027552796) (lf 53330676293649)) (node (lf 35737416622097) (lf 1843297) (lf 136354475212896) (lf 35737416622097))) (node (node (lf 10268778631) (lf 106115557105825) (lf 1085497268139327664) (lf 10268778631)) (node (lf 118207768879239) (lf 495439394686681102) (lf 8658034785) (lf 118207768879239)) (node (lf 1368103) (lf 972895731106496662) (lf 1917034) (lf 1368103)) (node (lf 32439284441139) (lf 133606435250403) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 86321394720907) (lf 127007486189767) (lf 16712114419) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 123709085573321) (lf 3342661) (lf 6789122479188201341064)) (node (lf 1515697) (lf 136903762043033) (lf 133053121708086) (lf 1515697)) (node (lf 100617327796375) (lf 1908841) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 927837190414786698) (lf 13490512009) (lf 4722911483303528562776) (lf 927837190414786698)) (node (lf 121506840682651) (lf 8855446076609906933904) (lf 131951059927056) (lf 121506840682651)) (node (lf 128654538793098) (lf 1810525) (lf 131954281152576) (lf 128654538793098)) (node (lf 136901614297241) (lf 4501501009324950503466) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1543626759) (lf 11658617006051033448476) (lf 7449960527) (lf 1543626759)) (node (lf 14161436819) (lf 13758980237) (lf 15906611389) (lf 14161436819)) (node (lf 106113677893777) (lf 16443416725) (lf 123155772080156) (lf 106113677893777)) (node (lf 12953460911) (lf 576514084523606048) (lf 136354877866086) (lf 12953460911))) (node (node (lf 13490069641) (lf 106115489988768) (lf 4501537042520552914994) (lf 13490069641)) (node (lf 819738705199775878) (lf 14027448463) (lf 8657838145) (lf 819738705199775878)) (node (lf 15503581351) (lf 66526963769431) (lf 102266258800686) (lf 15503581351)) (node (lf 133603213631667) (lf 1892455) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112160656171146) (lf 127007083520135) (lf 136355885498580) (lf 112160656171146)) (node (lf 7969822190145161576584) (lf 132505178595473) (lf 3309923) (lf 7969822190145161576584)) (node (lf 1908921) (lf 136904298930377) (lf 117660227125306) (lf 1908921)) (node (lf 100617260679318) (lf 16175145191) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 114909770817679) (lf 14564270217) (lf 136905641238745) (lf 114909770817679)) (node (lf 121508719763613) (lf 133605092925651) (lf 1245208) (lf 121508719763613)) (node (lf 61026184060967) (lf 6241755165) (lf 128656685744206) (lf 61026184060967)) (node (lf 16711622809) (lf 129207851638955) (lf 16711622809) (lf 16711622809)))) (node (node (node (lf 10134610055) (lf 12953559197) (lf 7449731119) (lf 10134610055)) (node (lf 116558702747794) (lf 15906611405) (lf 15839494332) (lf 116558702747794)) (node (lf 123705863905425) (lf 531473140380385302) (lf 1425454) (lf 123705863905425)) (node (lf 132504104607919) (lf 15101304993) (lf 133057014022256) (lf 132504104607919))) (node (node (lf 11476770955) (lf 1745097) (lf 134706483585203) (lf 11476770955)) (node (lf 963870385950048390) (lf 1712209) (lf 3326211) (lf 963870385950048390)) (node (lf 100617059360903) (lf 66526426882073) (lf 131953073193006) (lf 100617059360903)) (node (lf 133053122240658) (lf 4353927054535982366758) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 113809185431691) (lf 963883583378350214) (lf 8121147447) (lf 113809185431691)) (node (lf 3959644179) (lf 132506252353737) (lf 85771570872336) (lf 3959644179)) (node (lf 58827831877675) (lf 9150593986187843240136) (lf 131953878499386) (lf 58827831877675)) (node (lf 66524279136281) (lf 136905372803273) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 7674638256168252850316) (lf 5302231115) (lf 136905574121656) (lf 7674638256168252850316)) (node (lf 1318945) (lf 133055135768722) (lf 113259898847256) (lf 1318945)) (node (lf 495421800352890894) (lf 15101304989) (lf 126458199326806) (lf 495421800352890894)) (node (lf 549472143847866394) (lf 1062978719843958954) (lf 549472143847866394) (lf 549472143847866394)))) (node (node (node (lf 13355901063) (lf 576496490458316832) (lf 132506990739664) (lf 13355901063)) (node (lf 47832447000599) (lf 1695823) (lf 1007727) (lf 47832447000599)) (node (lf 1008911880453062808) (lf 14564384919) (lf 1687630) (lf 1008911880453062808)) (node (lf 16174686353) (lf 1013430876934635680) (lf 16174686353) (lf 16174686353))) (node (node (lf 13624270987) (lf 47834058006599) (lf 134156727763122) (lf 13624270987)) (node (lf 88520954929289) (lf 62128917192721) (lf 3277117) (lf 88520954929289)) (node (lf 1450151) (lf 123709622509769) (lf 123157516910646) (lf 1450151)) (node (lf 531455546046693398) (lf 127558852821158) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 113811198697611) (lf 5436416071) (lf 7986798679) (lf 113811198697611)) (node (lf 85772310036618) (lf 8855446076609906966728) (lf 105562780467216) (lf 85772310036618)) (node (lf 129205167055019) (lf 67076383981642) (lf 117660629778496) (lf 129205167055019)) (node (lf 106115288719513) (lf 1117024664621465800) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10403094675) (lf 129206509461643) (lf 1007731) (lf 10403094675)) (node (lf 53328528777233) (lf 14832804051) (lf 128653061865496) (lf 53328528777233)) (node (lf 96768768688270) (lf 1843415) (lf 126458870415456) (lf 96768768688270)) (node (lf 103916399583387) (lf 15906726093) (lf 103916399583387) (lf 103916399583387))))) (node (node (node (node (lf 1204359) (lf 102816283967642) (lf 7584211023) (lf 1204359)) (node (lf 14161207443) (lf 14027432139) (lf 16443613405) (lf 14161207443)) (node (lf 88521223381137) (lf 14564368533) (lf 102265050841116) (lf 88521223381137)) (node (lf 62126769446959) (lf 576514084792107088) (lf 128658296356966) (lf 62126769446959))) (node (node (lf 13490004103) (lf 106115288670369) (lf 1990771) (lf 13490004103)) (node (lf 118209782161559) (lf 14027448523) (lf 8658034753) (lf 118209782161559)) (node (lf 56628540203047) (lf 1777753) (lf 1966192) (lf 56628540203047)) (node (lf 32439284424723) (lf 15705358563) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 112710479126669) (lf 113812943986823) (lf 136905641320661) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 132505178595529) (lf 3162439) (lf 7969714099905612644488)) (node (lf 1450121) (lf 136904298930389) (lf 136351656640566) (lf 1450121)) (node (lf 101167352135846) (lf 66528037642343) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 927837190414786694) (lf 14564335817) (lf 4722911483303528562744) (lf 927837190414786694)) (node (lf 121506572230805) (lf 8855446076609772716176) (lf 133050571571216) (lf 121506572230805)) (node (lf 128655344099466) (lf 6510321749) (lf 136352327729216) (lf 128655344099466)) (node (lf 12953526425) (lf 4501501008774590709802) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 4764917767) (lf 106115557187741) (lf 7449960495) (lf 4764917767)) (node (lf 86321931657363) (lf 14832771277) (lf 16376496348) (lf 86321931657363)) (node (lf 123705863938193) (lf 1761367) (lf 131951865233436) (lf 123705863938193)) (node (lf 11879702673) (lf 4722803382616941264928) (lf 131957099724906) (lf 11879702673))) (node (node (lf 13490135177) (lf 106115221553312) (lf 4501537041969656250418) (lf 13490135177)) (node (lf 963853893275631750) (lf 13893197967) (lf 3162371) (lf 963853893275631750)) (node (lf 12282290311) (lf 53332287348761) (lf 105564793733166) (lf 12282290311)) (node (lf 133602945163411) (lf 61029808136231) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1171471) (lf 127008023109831) (lf 8121147507) (lf 1171471)) (node (lf 7969822190145161560200) (lf 132506252353741) (lf 3285391) (lf 7969822190145161560200)) (node (lf 1908873) (lf 123709622395033) (lf 123157785346106) (lf 1908873)) (node (lf 1515577) (lf 136904835915977) (lf 1515577) (lf 1515577))) (node (node (lf 6493974569610265067656) (lf 15638012041) (lf 136905641238713) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 133604958691475) (lf 100065759117336) (lf 8117414157133615939732)) (node (lf 495422350444281894) (lf 12839366271999003951132) (lf 131955220676686) (lf 495422350444281894)) (node (lf 1116998273120780440) (lf 129758144512202) (lf 1116998273120780440) (lf 1116998273120780440)))) (node (node (node (lf 11208351879) (lf 105565801365660) (lf 1974385) (lf 11208351879)) (node (lf 1237015) (lf 14832738445) (lf 1056891) (lf 1237015)) (node (lf 123708011454617) (lf 531472590289027094) (lf 1490998) (lf 123708011454617)) (node (lf 132503030849681) (lf 15101272273) (lf 136355548954736) (lf 132503030849681))) (node (node (lf 13624254603) (lf 1745101) (lf 133605898215603) (lf 13624254603)) (node (lf 1253401) (lf 62128917192783) (lf 3178789) (lf 1253401)) (node (lf 127005875364007) (lf 66526963769369) (lf 105565330604086) (lf 127005875364007)) (node (lf 133053390676114) (lf 4353927053985891008550) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 96216999387271) (lf 1035941177416278150) (lf 7986896999) (lf 96216999387271)) (node (lf 3959644171) (lf 123709085524113) (lf 1179664) (lf 3959644171)) (node (lf 58827831894059) (lf 8265118743802991411352) (lf 133053390143546) (lf 58827831894059)) (node (lf 66524816023605) (lf 16712081641) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 7674638256168252850312) (lf 7181295691) (lf 136905573990584) (lf 7674638256168252850312)) (node (lf 35736342732825) (lf 133055269986450) (lf 117657945423896) (lf 35736342732825)) (node (lf 96218744414351) (lf 14832803997) (lf 131955757547606) (lf 96218744414351)) (node (lf 549472143847800858) (lf 129207784521898) (lf 549472143847800858) (lf 549472143847800858)))) (node (node (node (lf 13356032135) (lf 576496490458251296) (lf 132506990739632) (lf 13356032135)) (node (lf 100615582834835) (lf 495439944778072134) (lf 974959) (lf 100615582834835)) (node (lf 1008911880453062800) (lf 14430134471) (lf 1753174) (lf 1008911880453062800)) (node (lf 132504104607889) (lf 1859683) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 11476885643) (lf 56630687948871) (lf 133605831098546) (lf 11476885643)) (node (lf 119307817394327) (lf 123709085573325) (lf 3350935) (lf 119307817394327)) (node (lf 1515687) (lf 136904298930391) (lf 126456051843126) (lf 1515687)) (node (lf 531455546046595094) (lf 1044962122311188646) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 113811198697607) (lf 14027399367) (lf 7986798647) (lf 113811198697607)) (node (lf 1286173) (lf 8265082710607389065360) (lf 113259361976336) (lf 1286173)) (node (lf 129204361715851) (lf 67076383981594) (lf 123158187999296) (lf 129204361715851)) (node (lf 136902151184567) (lf 1925227) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 12013707411) (lf 113263389532298) (lf 8255332411) (lf 12013707411)) (node (lf 53330676293661) (lf 16443416787) (lf 131951596797976) (lf 53330676293661)) (node (lf 96768768655502) (lf 1843407) (lf 128657893703776) (lf 96768768655502)) (node (lf 102816351084699) (lf 16175177933) (lf 102816351084699) (lf 102816351084699))))) (node (node (node (node (lf 1204363) (lf 1548349) (lf 7584210991) (lf 1204363)) (node (lf 12013756563) (lf 14832738507) (lf 16443613373) (lf 12013756563)) (node (lf 106113677893785) (lf 16443482325) (lf 105563585773596) (lf 106113677893785)) (node (lf 62125695688721) (lf 576514084792107040) (lf 131956831289446) (lf 62125695688721))) (node (node (lf 10268844169) (lf 106115490054320) (lf 4501537042520553046098) (lf 10268844169)) (node (lf 118209782145171) (lf 14027448519) (lf 8657969249) (lf 118209782145171)) (node (lf 12282355879) (lf 66526426882133) (lf 1982578) (lf 12282355879)) (node (lf 63225878470707) (lf 16242229475) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 85771571798154) (lf 127008023060679) (lf 16443662549) (lf 85771571798154)) (node (lf 7969822190145161576596) (lf 114912858284177) (lf 3178845) (lf 7969822190145161576596)) (node (lf 1908913) (lf 123709622493337) (lf 105565599039546) (lf 1908913)) (node (lf 101167352135830) (lf 136905372803303) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 927837190347636870) (lf 15638077641) (lf 4722911483303528431672) (lf 927837190347636870)) (node (lf 103914386186381) (lf 1728595) (lf 136349106503696) (lf 103914386186381)) (node (lf 4094009387) (lf 6510321741) (lf 123159127523406) (lf 4094009387)) (node (lf 16711688377) (lf 130307900334251) (lf 16711688377) (lf 16711688377)))) (node (node (node (lf 10134560903) (lf 12953559227) (lf 7449927759) (lf 10134560903)) (node (lf 117108525703317) (lf 15906513101) (lf 16376496316) (lf 117108525703317)) (node (lf 123708011454621) (lf 531473140380483654) (lf 133051376877596) (lf 123708011454621)) (node (lf 16174686383) (lf 15101305049) (lf 133056611369066) (lf 16174686383))) (node (node (lf 9597722763) (lf 178126521466952) (lf 134706483716307) (lf 9597722763)) (node (lf 963870386017198226) (lf 13893165199) (lf 3187075) (lf 963870386017198226)) (node (lf 15503646887) (lf 66526426882121) (lf 126455514972206) (lf 15503646887)) (node (lf 133603213598867) (lf 4353927054535982596166) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 43433863553039) (lf 127007486173319) (lf 8121147495) (lf 43433863553039)) (node (lf 1269787) (lf 123709085556881) (lf 3187075) (lf 1269787)) (node (lf 1044936280432230536) (lf 136904298930329) (lf 126456320278586) (lf 1044936280432230536)) (node (lf 35737953558553) (lf 16712016103) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7674566190327676371080) (lf 8560262142083443769480) (lf 136905641107641) (lf 7674566190327676371080)) (node (lf 8117414155484147122316) (lf 133605092909203) (lf 102264782405656) (lf 8117414155484147122316)) (node (lf 495422350444281870) (lf 15101305045) (lf 136353267253326) (lf 495422350444281870)) (node (lf 1531963) (lf 129758144512170) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355835527) (lf 1581121) (lf 62129856716849) (lf 13355835527)) (node (lf 47830433718291) (lf 15906480269) (lf 1056879) (lf 47830433718291)) (node (lf 123708011454609) (lf 14564384979) (lf 1523770) (lf 123708011454609)) (node (lf 12953460881) (lf 15101272225) (lf 136355683172466) (lf 12953460881))) (node (node (lf 10403045515) (lf 14228750536) (lf 134156727894226) (lf 10403045515)) (node (lf 48932092846103) (lf 53331750412305) (lf 3260709) (lf 48932092846103)) (node (lf 127005338427527) (lf 136903762043093) (lf 113261912113206) (lf 127005338427527)) (node (lf 1499191) (lf 128108608643271) (lf 1499191) (lf 1499191))) (node (node (lf 113809185431687) (lf 1035945575462789254) (lf 7986896983) (lf 113809185431687)) (node (lf 102814874558611) (lf 132505178546321) (lf 95667175669776) (lf 102814874558611)) (node (lf 58827831861259) (lf 9150593986187708924056) (lf 136351925076026) (lf 58827831861259)) (node (lf 66524816023577) (lf 16175145161) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 7674638256168252833928) (lf 5302214667) (lf 136904768684216) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 7852499029) (lf 123155503644696) (lf 53328528777241)) (node (lf 792729753094504590) (lf 14832738461) (lf 133055269191766) (lf 792729753094504590)) (node (lf 103916399648939) (lf 1941613) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 7305658333200028598407) (lf 576496490189815840) (lf 132506990543024) (lf 7305658333200028598407)) (node (lf 118207768879251) (lf 495439944778072078) (lf 70376932425838) (lf 118207768879251)) (node (lf 1008911880453030032) (lf 14430134423) (lf 1835104) (lf 1008911880453030032)) (node (lf 1080969475564880016) (lf 63229100089443) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 13624369291) (lf 47834057990151) (lf 2007157) (lf 13624369291)) (node (lf 101715631349909) (lf 132505178595533) (lf 3178821) (lf 101715631349909)) (node (lf 1368201) (lf 136903762043081) (lf 128655075131446) (lf 1368201)) (node (lf 531454995955236886) (lf 127558852591782) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 783705509597364358) (lf 14564270279) (lf 7986667575) (lf 783705509597364358)) (node (lf 88521223397525) (lf 8855378520966094717072) (lf 123154966773776) (lf 88521223397525)) (node (lf 129205167022219) (lf 67076383916058) (lf 126456722931776) (lf 129205167022219)) (node (lf 12416639129) (lf 4501501009324950700106) (lf 12416639129) (lf 12416639129))) (node (node (lf 14161191059) (lf 128656552321162) (lf 1007723) (lf 14161191059)) (node (lf 53328528744465) (lf 14295916693) (lf 136349643374616) (lf 53328528744465)) (node (lf 96218677297294) (lf 1761487) (lf 131956428636256) (lf 96218677297294)) (node (lf 103366643826858) (lf 131957302051020) (lf 103366643826858) (lf 103366643826858))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16660c381890a59 0x166426b818509b5 0x100c202856889af 0x166e13282368b33) (w 0x14ba2cec44f075d 0x14ca2cfc587080e 0x167e2cf84030822 0x13e22d0c183043d)) (q (w 0xcd427e45a3866a 0x17a2d2c5950afe 0x168c2bd45a78072 0xe8c1dc45a38b16) (w 0x16ae1a082368b53 0x13522d6c483093d 0x71a2d7c5250576 0x16ce0e585b1827a))) (q (q (w 0x127a2dac1ad0011 0x6e22dbc44f0806 0xb1c11b45b983a2 0x56c0bf42c78582) (w 0x16f6092816c8b77 0xfb22dfc2b30715 0x5440b645c1885e 0x17160c2821e8b87)) (q (w 0x145a2e3c3690a19 0x15ca2e4c51302b6 0x161a2e5c44f08a2 0x15e22e6c4010812) (w 0x172e2e5858b08b6 0x173e228845f0a89 0x173c2bc84530a71 0x113c229853c8ba3)))) (q (q (q (w 0x151422e858a8ba7 0x5540b7458b8ba6 0x155c195838a8ba7 0x222eac54b0a9a) (w 0xf141d945d7835e 0x176e1e284688bb3 0x17760bd803b07e1 0x11da2efc3f90835)) (q (w 0x110c21d45e18686 0x17961fc83ec8bc7 0x179e10982110a8d 0x14622f4c1990459) (w 0x41c2f5c51f0956 0xdbc11b45ed8212 0xce42d545ef86e2 0xaf615e82368673))) (q (q (w 0x14da2d5c1a103e5 0x14722f8c56f08a6 0x5c22f9c51508be 0x12fc11745f5880e) (w 0x152c2288556897f 0x147422885288bef 0x145422985288bf3 0x1494202851a8bf7)) (q (w 0x56402d817e8bfb 0x180601b817e8bff 0x11da301c44308e9 0x83c10046058282) (w 0x80401e81fe8c0f 0x182e0ad81788c13 0xfc2306c3fd0835 0x114c2c1460f82b6))))) (q (q (q (q (w 0xb4c2f746118a76 0x110c23846138a4a 0x147c25185288c2b 0x128425385828c2f) (w 0x157425185648c33 0x12ac25285828c37 0xf2c1df461b8c36 0x51c23b461d8256)) (q (w 0x11fc24185508c3f 0x188e150851a8c43 0x189629284010a45 0x146a313c135077d) (w 0x1622314c521081e 0x102c291462b85d2 0x17fc004462d8a36 0x104c2ac45ff8a2e))) (q (q (w 0x1804101452d8a5a 0x394049460182b2 0x148a072c07b0612 0x15f2184c527073e) (w 0x5640bd462f873e 0x18ce0a084208c63 0x18d620484030b19 0x15da31bc18b02f9)) (q (w 0x165231cc45b08aa 0x186630c857f0946 0x18ee04e81a9038d 0x18f613282690841) (w 0x18fe2c6840d0a65 0x18fc20384010a61 0x8cc11a82e48c7f 0x5440d081fe8c83)))) (q (q (q (w 0x12d426784ac8c87 0x24a25ac1210002 0x12b40004305860a 0xcd41c644ad895e) (w 0x12be0e981bc871b 0x6ea322c1810439 0x81c10d46478342 0x192e09181bc8c93)) (q (w 0x13fa326c181043d 0x119a327c1cf03a2 0xb1411b465183a6 0xf401f83f4858b) (w 0xe401d83f48ca7 0x195e09281708cab 0x6e232cc1d1043d 0x82410d465b824a))) (q (q (w 0x197e0ad817a8cbb 0x1232330c2070921 0x74428c466387f2 0x199e026816e8ccb) (w 0xd8c334c43f0921 0x19b609d817a8cd7 0xffa337c1d9044d 0x6340be44198832)) (q (w 0x19ce1e4841a8ce3 0x124233ac1a10371 0x9840a74677841e 0x60c271467984c6) (w 0x5a40c2867b8a66 0x19ee26b867a8cfb 0x107a33fc1d30ac9 0x8da340c41b028e)))))) (q (q (q (q (q (w 0x52c23a46838696 0xb0c15e468588e2 0x68c0d284b4857b 0x8ac0a18228834b) (w 0xb4e16982368587 0x72a25ac39d0871 0x6ac10246878356 0x1a2e0c084228d13)) (q (w 0x11c2346c3030919 0xac11b468f87b2 0x1a4e12f82528d23 0x16ca34ac2bb0715) (w 0xc1c21b46978356 0x1a6e24a821a8d33 0x125434ec32d070d 0xf6419f8470892b))) (q (q (w 0x1a860d5843c8d3f 0x1a8e133825d077d 0x86a352c4330895 0x12a424f46a7894a) (w 0x1aae0cc841c8d53 0x1ab620282b5053d 0x8da357c1070451 0x1a0a358c34d068e)) (q (w 0xb341694683868a 0x1ace13a83e485a7 0x11a61e2833508d1 0x127a336c66d02fd) (w 0x113c24f46b58826 0x9e41fd83ec8d6f 0x1aee0d584388d73 0xee435ec1410781)))) (q (q (q (w 0x1b0604d83128d7f 0x111622283370d09 0xeea361c369070d 0x10da362c12f0796) (w 0xcd41c346c7888e 0x1b2e0cb822c8d93 0xe1a366c3c3075d 0x8f418946cf86c6)) (q (w 0x1b4e0f286ca8da3 0x72236ac1cd0d4d 0x28409686d783be 0x1b6e10686ae8db3) (w 0x4b434346dd83ca 0x130e261822e8dbf 0x1672370c2130d5d 0x40410d459d878a))) (q (q (w 0x1b9615983888dc7 0x8b2373c15f0bad 0x8f414e46e983ca 0x1bb60f184748dd7) (w 0x89a328c3330ca1 0x95c15846ef8332 0x1b3423b425786fe 0x1bc615a83848d9b)) (q (w 0xc3a379c3fb046d 0xccc18746f5847a 0x1be60f081c68def 0x11da37dc1430391) (w 0x1bf61e783bb027a 0x1bfe1e7812f0775 0x1c061dd801d04a5 0x93c1e047038772))))) (q (q (q (q (w 0x1c1e0fb81b08e0b 0xe2a238c3c708e1 0x110c24647098202 0x1c362cf849e8e17) (w 0x118a117c4c1045d 0x13061e2844f0942 0x8a2387c3d50835 0xc941c34711872e)) (q (w 0x120c068835e8e27 0x1c5e18086848e2b 0xfbc1f6804104f9 0x111c1b7848c8e33) (w 0x1c762f7848c8e37 0xa8238fc3c70835 0x73c10f47218472 0x71c00c81c48e47))) (q (q (w 0x1c9e03e80928e4b 0x1a5233dc2170cf5 0x12ac1c34729894e 0x11a625184688e57) (w 0x2396c32d0d81 0x12cc00044b18962 0x12ce25b81208003 0x1312090c4b90241)) (q (w 0x133425944b7899e 0x12c626484b08967 0x2117c4c9045d 0xbf43524001897a) (w 0x106614784188973 0x11a225ec4530b71 0x117c3964469889e 0xcbc193822e898b)))) (q (q (q (w 0x102413a86ea845f 0xcbe204849e864f 0x127a264c6610435 0x9d41ad44cd88fe) (w 0x16e6149841e899f 0x58a330c3fd0d01 0xf406d46a5807a 0x812396c2010dd7)) (q (w 0xbec34c472f82c6 0x10e417e843c8d33 0x1cce20584cc8e63 0xbc239ac1d70435) (w 0x4e40e447378116 0x1cee0a581c88e73 0x8a2326c64d083d 0x1a940ff473d83ca))) (q (q (w 0x4bc34346a58402 0x1d06229849e8e7f 0x12d23a1c0cf06c1 0x191421044b58342) (w 0x83c2494645878e 0x1d1e240849e8e8b 0x1d2605380a90011 0xd723a5c13b0389)) (q (w 0x11ec24f474d81a2 0x1d4610884908e9f 0x223a9c405093d 0x76c2f44755802a) (w 0x1bd617486f48eaf 0x87a3acc479093d 0x9d414e475b839a 0xba4213475d8816))))))) (q (q (q (q (q (q (w 0x1d8622486848ebf 0x115c24f4763868a 0x11241ff848c8ecb 0x1da60ed86ae8ecf) (w 0x1caa3b5c44b0919 0xa14340476d81fa 0x8da3b7c71907da 0x124c3b8c37506ee)) (q (w 0x1b5e09786d68ee7 0x1dac346c3010d19 0x91c1e483b88eeb 0x1de60ce822a8eef) (w 0x106a3bdc2310e31 0x10723bec26104ba 0x10823bfc41f04ce 0xff411b4781833a))) (q (q (w 0xc4c00582a28f07 0xe8c1f6400b847e 0x1e161e885a8847f 0x1e1e22382eb086d) (w 0xe2c10e82b30d15 0xa0c140829c8d17 0xa0e145806e8503 0x322145c1df038d)) (q (w 0x10fc26047898e4e 0xf0413083ba8f17 0x1e3615a838a84c3 0x8023c7c20f0405) (w 0x8023c8c4910866 0x198a3c9c43b0912 0x1c622e0c3f90b82 0x1e561d1823f050e)))) (q (q (q (w 0x8da3cbc431091d 0x9a42ef47998492 0x74c234479b84ca 0x1e1612387848f3b) (w 0x80a3cfc5b10d0d 0x1e8e0af87a181b2 0x7123d2c3a1084d 0xf242ef47a78356)) (q (w 0x103c205852f0a62 0x33403c80928a5f 0x1c9c3c945318196 0x6c06d82f1018a) (w 0x9bc12c8003000a 0xa7a014c2330052 0x14bc299479384ea 0x73410d452f880a))) (q (q (w 0x191637286448a67 0x72a3d4c2b50711 0xc941c547ab836a 0xcfc19b82368f5b) (w 0xd441a48236866f 0xc04146859a8f5f 0x1ec60a184768b37 0x21c0d947b3883a)) (q (w 0x1d923dac1ff0406 0x6a40e547b788f6 0x109c1ce86fc8f73 0x1ef60f084768f77) (w 0xf543d947bf879e 0x9c06547b387f2 0x1f0e16985de8f83 0x1bd23e2c3190771))))) (q (q (q (q (w 0x40439546f588aa 0x1f2622186848f8f 0x80239cc0a10e71 0x1cdc21c47cb8356) (w 0xba41874737886e 0x1f3e13c82368f9b 0xcba3b3c767046d 0x34120432f88f2)) (q (w 0x1daa006c311061e 0x8b2120c23707f6 0x8cc1bc476b8232 0x1cf6107873c8fa3) (w 0x8da15fc2bf0589 0xb161fc879b0d1a 0xd4a3cdc1430841 0x1aaa3e9c231046a))) (q (q (w 0x6bc10247d58796 0x1f6609c87048faf 0x1f6e09c824f077d 0xeea3eec13b077d) (w 0x7ac23b47df8276 0x198411b47e1879e 0x1f8e11a83fe8cc3 0x8023f2c2e90621)) (q (w 0x17bc12047e78bae 0x1fa60d081c48483 0x89a3f5c4850e6d 0x6640f38473090e) (w 0x1234235841a8fdb 0x1fb435547ef87fa 0xaec1c447ed87aa 0x6404280088fe3)))) (q (q (q (w 0x1fd623f853e8fe7 0x15123fbc1590405 0xda41c447f983ae 0x1ff60ad82048ff7) (w 0xe2a3ffc3350e51 0x1b242764801865a 0x20160c2821c9007 0x124a3b6c3690ed9)) (q (w 0xbe421b480786de 0x1540be43038606 0x202e0ca817a9013 0x30a406c3a30605) (w 0xbe4178480f823a 0x18361e3860c9023 0x5fa409c12b0775 0xf2c210481582ca))) (q (q (w 0x20660ca817c902f 0xfd41f7828904f9 0x20760d782009037 0x207e10880d701d9) (w 0x7fa410c12b02f1 0x1a02411c203010e 0x115c3f248258526 0x209e13a835e8fcb)) (q (w 0xf82414c0fb0a01 0x48c0b843e182aa 0x20b61ce83e49057 0xf92325c64b0781) (w 0xa1416e482f82aa 0x20ce04180089063 0x72241ac1b10879 0x91c35f4837826a)))))) (q (q (q (q (q (w 0x20ee12883c09073 0xefa41ec16107e9 0xa4c1bc483f84d2 0x210e248848f1083) (w 0x1c8a422c43903f2 0x4941d94847830a 0x7c60aa81f08767 0x212600a80170781)) (q (w 0x8da425c14b0841 0x48c0b6484d8c7a 0x1fa609187e8909f 0xfca257c09b095d) (w 0x123424782870e0e 0xcdc39b43f387f6 0x10e421b808b07e6 0x110c34283030886))) (q (q (w 0xfbc14483f487e7 0x1c1e02784d48513 0x129c3c648518a36 0x21560a1847290a7) (w 0x1d5242bc8230011 0x1d560bd8179006e 0x10aa42cc2031046 0xc1c225485b85d2)) (q (w 0xe2242ec493091e 0x93c00f485f856e 0x218e130825290c3 0xeea432c3a30781) (w 0x4f40bc48678746 0x8e41e048698286 0x21b617d82f090d7 0x5de0a1813d02ed)))) (q (q (q (w 0x21be15b82bb0ad9 0x1082438c4690ac5 0xae4150487385a6 0x21de234855290eb) (w 0x14162a683690a09 0x72a43cc3f90839 0x110c247487b8266 0xa8602782a090fb)) (q (w 0x1b403a82910095 0x32c18280c28523 0x21fe14983fe860b 0x206a440c07b0185) (w 0x56c1fa488382b6 0x221e0ad8868910b 0x10ea444c1e70459 0x1242445c81d0112))) (q (q (w 0x8aa43fc48f10fe 0x4a4404488d841e 0x22460ac8009111f 0x5ec02a80510011) (w 0xb5411b48919122 0x640be42cf859e 0x225641988938026 0xb4a44bc1c9038a)) (q (w 0x201e255851f100e 0x1dc414685ef06f1 0x4d42904899860e 0x226e20684090a26) (w 0xb8a44ec14108e5 0xbca170c2e10462 0x8cc1c083230886 0xe403080050026))))) (q (q (q (q (w 0x604434813d02fa 0x11bc26a81830a26 0x107414782dd04ba 0xb8e0c082e108da) (w 0x1e4423f82750e85 0xcac28e832305ce 0x594030801308ce 0x5f42908039089e)) (q (w 0x148c434813d0c3a 0x21e42898485090e 0x13540c081830efe 0x112c21f84ab0a36) (w 0x87a179c4610466 0x1e4628f87438956 0x107244fc23505b9 0xb741fe88a18296))) (q (q (w 0x99c17948a385c2 0x1e440c088a304ca 0x228a179c51f05c2 0x124c10382210302) (w 0x97416e83fd051a 0x147c25582e105e6 0x14a417187908443 0x78c28a42218442)) (q (w 0xb8e28e85f908be 0xbce0be803902c9 0x1e460a1813d10d2 0x149a451c20f044d) (w 0x4ec21048a588f6 0x123c44c8492914f 0x1d36241874c9133 0x1462454c4ab093d)))) (q (q (q (w 0x108a455c4eb0f8e 0x11dc24288ad8286 0x17bc309834b0d1e 0x1b9220ac3d5082a) (w 0x13ac21188070202 0x79c0f581430a32 0x1a1423b84850912 0x105428f836307aa)) (q (w 0x79c0f588aa8847 0xc9420a851f06c6 0x184e255838a882b 0x105423984850835) (w 0x10561ea84230b36 0x1b8a211c1e71145 0x1464275868f8956 0x7340f381eb040e))) (q (q (w 0x1b8e1ea84730922 0xeb409183bb0a41 0x26c24f81bd0626 0x11e428e84eb039e) (w 0x148c1d483370f5e 0x149c19283f907fa 0x1072403c5150956 0x140407e821d0302)) (q (w 0x201c24982070422 0x3f434548078956 0x124c10382110a02 0xc24214468b8956) (w 0x71429081a11157 0x11e4426813b0776 0xfe41fe85230752 0xc94345852707aa)))))))) (q (q (q (q (q (q (q (w 0x1124403846f087e 0xf5420a86e30886 0x4bc18d81c88d17 0x1164290851d0a2a) (w 0x228a403c45508ae 0x1a2c28c884d8332 0x110c2378527100e 0x1fba345c4150dc6)) (q (w 0x1a2c28f8683059a 0xb5c110468b882a 0x10841fe82bf046e 0x21cc28f8101083a) (w 0x7ac0a1851909d6 0x11dc22481cd03ce 0xf5434586850443 0x1a141ea82208d17))) (q (q (w 0x1b8e174842c8443 0x14623f7c4ab0e45 0x11cc0e681e70d1e 0x1ebc34184eb0a3e) (w 0x1244246820707fa 0x102418483e08d1f 0xfdc0c785210a26 0x106c21088a70776)) (q (w 0x120434784430752 0xf8628b85df0a46 0xb4c28f81030c25 0x135428c84730892) (w 0xc940cd81990286 0x1c2220dc3e10566 0x11cc0f385190956 0x8dc275851f0892)))) (q (q (q (w 0x10741fe87af0d06 0x99415983250836 0xf54110868b07c2 0xb5c11b4221882a) (w 0x10561bf85fc87c3 0x106e134825f0b51 0x184e1d186ff07e5 0x8fa345c3cf0775)) (q (w 0x127a347c27907f6 0xfe429284a1080e 0x57428b85130906 0x9ec11f83f50dce) (w 0xe8c39882ed0012 0xeec0a3817c84f7 0x8dc13d86c685db 0x184c29485f90d1e))) (q (q (w 0xe8c126824f0486 0x14a425085ac8487 0xf2c1298525082a 0x58409583bb04c2) (w 0x145c02082430746 0x9ee3ca8492849b 0x140d685fb0499 0x7439d81b0849b)) (q (w 0x92c12887030036 0x90c020824d0012 0x7dc13d424d8746 0x9361f48243049a) (w 0x1056129800505e1 0x1a3e12882ef0011 0x1cc4347877b0829 0xfa4020824d087a))))) (q (q (q (q (w 0xa8a126c2430746 0x195401a80710e0e 0x4ac289827d04e2 0x9841fc85fd0276) (w 0x146c11c825d04c6 0x93414483ef0486 0x1e1c12944158746 0x105411b827d0006)) (q (w 0x90c1d1824d0512 0x1bcc1d18786849b 0x13aa20ac24d047e 0xb9c17f80c90dee) (w 0x203422384370296 0x94c008801b0de6 0x105428e85f90e06 0x14a412182390746))) (q (q (w 0x1c217fc24d047e 0x5cc0b688510302 0x57401985130826 0xfd40a8851b0caa) (w 0x90c131825d049a 0xe8c17f82610246 0x32432884ea8067 0x6bc21e87f300fe)) (q (w 0x4bc0958515107a 0xfe429284a1027a 0x1cdc21f83a3047e 0x14742fc80330012) (w 0x91c125826304c2 0x93417f823304be 0xce30983a30a52 0x16a2121c3630925)))) (q (q (q (w 0xce1d180330d7a 0xc9419584770a51 0xcac19984f68497 0x13fc1968582849b) (w 0xcd427a424d849a 0x76411642ff8ae2 0x8d416f44158316 0xbfc2bc42df8466)) (q (w 0xda43a6424d849a 0x13d63f884d485ff 0x89a01cc03902f1 0x20c0da46138316) (w 0x49c347c1c9038a 0x1b1e0c5822c8d7b 0x32a37bc1270391 0x1772383c0230146))) (q (q (w 0xe40be45dd82ba 0x1c2614b80488073 0x3b407884930062 0x1dee01985268e77) (w 0x113c22687f18a42 0x51c0a0817c900f 0xc9423b824c907b 0x22be09583a4914f)) (q (w 0x22c60f4820d0451 0x22ce26a81030a3d 0x174a45ac3fb0925 0x3f410e45d3881a) (w 0x85610a8492916f 0x22e6118823506a9 0x1b4a45dc8b30a31 0x41c45848bd8222)))))) (q (q (q (q (q (w 0x14be209852e9163 0x1f3243dc0a910f5 0x128c1c648bf88ae 0x1ea625387a8871b) (w 0x1d4a328c45f0ca1 0x128c39a4753894e 0x2306251838a8e6b 0x19322eac6190ba9)) (q (w 0x114c325464d894a 0x18c00180648c97 0x2bc00280b080c7 0x2be0d7888a80cb) (w 0x1aca058c4a9108d 0x40439a48478816 0xcbe22a832e8e6b 0x1912445c4a90b89))) (q (q (w 0x115c3ac46458956 0x8f415b82a08eb3 0x1eae09987aa8543 0x1c022cec4030b39) (w 0x5e22d4c5a90746 0x230e093870185e6 0x11da462c0130391 0x110c44e48c787aa)) (q (w 0x2326044843c913b 0x582465c0f70a0d 0x1061f783ed0082 0x11ca466c13b0d1d) (w 0xae42b348cf878e 0xba41b044df89be 0x234e3f2852691a3 0x15c2431c8630781)))) (q (q (q (w 0x36a2b8c5810fca 0x49c01c45818102 0x235e14b804a91ab 0x5e246cc0370f1d) (w 0x20410048db824e 0x237e1fc874491bb 0x71a337c1990cdd 0x1406d48e1814a)) (q (w 0x12ce25984ba91c7 0x36a25dc1e70c25 0xfe4118203007e 0x1492411c15b10b1) (w 0x6ac0ff48e58f52 0x1e9c00c81c691cf 0x9d429148e98356 0x20401b800891d7))) (q (q (w 0xccc3f248ed8026 0x21743f1844a91df 0x9441df444b90fe 0x62c45147e3874a) (w 0x1124180847491e3 0x22ae455852091e7 0x46247ac3d908ed 0xf6411b48f7832e)) (q (w 0x231600a88c491f3 0x23ee133826508ed 0x1a4a122c2450561 0xd3c05648fd8636) (w 0x240604081c691ff 0x1352481c6550b75 0x4d40e24187830e 0x241e09d88a2920b))))) (q (q (q (q (w 0x146a484c4030a41 0xcac1c3490b847a 0x243e0198522921b 0x45411649118a4e) (w 0x77c37b491383ca 0x10841fe82dc8def 0x10342c24915883a 0x121c35549178822)) (q (w 0x1aae37783d508e6 0xf8a377c44308e5 0xf8e2408155081a 0x7fa48cc2750acd) (w 0x83c247491b841e 0x11f423c8550923b 0x247e25183888aa3 0x3ee07d80f709a1))) (q (q (w 0x3c407680310091 0x2486068850081e3 0x14aa491c2cb0841 0x4ec0bf452b8d6a) (w 0xec421f84b4924b 0x221d8c465097a 0x15da25ac09f0146 0x158a493c45908be)) (q (w 0x15aa26bc67d09ae 0x1ba33ec413081a 0x8aa494c073028a 0x6ac21d492b8322) (w 0x155c0ad8590925b 0x5f2497c48308fe 0x40c10e49318252 0x24ce212868e8207)))) (q (q (q (w 0x22382c1370e09 0x98411b493581ae 0x24de0e6888a84c3 0x18c249cc15d02f5) (w 0x2124431463180a2 0x24ee0a8884e9093 0x1a2a40ac05d1029 0x1cc4178468b8256)) (q (w 0x41c374493d887a 0xbce17988208dd3 0x7d2374c18b0dd1 0x48c25e493f82a2) (w 0x250e1e588789283 0x127a4a2c1410e01 0x12a410f4947894a 0x252e0a383ba9293))) (q (q (w 0x11da4a6c3250e51 0x7ac1fe83d50f5e 0x25461e98872929f 0x12424a9c43f0cc5) (w 0x21e43c849558886 0xf3c37749578296 0x256e208849e92b3 0x107c31e8293046d)) (q (w 0x5ae0b5821892bb 0x6c24afc3a307e5 0xfe442e408b8116 0x258e223849092c3) (w 0x9824b2c3f9083d 0x2572130c3a3088e 0xb441f0495d8602 0x259e255821c87c3))))))) (q (q (q (q (q (q (w 0x20dc0e280391129 0xaac0be4895826a 0x255e0c7895692d3 0x49c44bc039112d) (w 0x15de226857692d7 0x1bba4b6c09d0011 0x49c0be496f828e 0x19ce16b867292e3)) (q (w 0x1082130c3fb04c1 0x1bfa4b9c3c905ae 0x6144b349758752 0x19ce339877292cf) (w 0x16123b9c3d7046d 0x86a2e6c5cd0c6a 0x744281463583a2 0x114422b85968a07))) (q (q (w 0x1c2638480ee8b2f 0x225a4bbc1830cb1 0x5643d049798266 0x248e1e589228f43) (w 0x15023acc40d0eb1 0xf54210497b87aa 0x1494019890892fb 0x12cc10549098c4a)) (q (w 0x162439c80088417 0x19b2259c45b08ae 0x19ec10e497f80b6 0x260e3d485409303) (w 0x150e22f84570a85 0x18a24c2c7a90b19 0x14924c3c62d0066 0x104420385210c8a)))) (q (q (q (w 0x223e0c6888e8c8b 0xeea4c4c05d02fd 0x10042b6498b8862 0xad427144018816) (w 0x72226ec86f09ba 0xf3c1df44e38282 0x3ac071820090df 0x117c22d853c81d7)) (q (w 0x73e0e7869a8a7b 0x11cc180826906a9 0x66c210469b88ea 0x15024c6c2cb07aa) (w 0x13b24c7c53710a6 0x13c23fcc64f0ff2 0x13aa327c64f0cfe 0x6344b8467f8136))) (q (q (w 0x49c37d817c92e3 0x38c4aa81b29323 0x13924c9c21101ae 0x1f240d9485b90b6) (w 0xfec0244995810e 0x1c046816301de 0x1264aa84930366 0x1dc40f583d90495)) (q (w 0x84408282030092 0x1c9c04180c881df 0x1a1430184490366 0x3ba125c02703d6) (w 0x92c08e40ef9326 0x2112077c32501de 0x149c22186ef076e 0x95c15882390f9a))))) (q (q (q (q (w 0xc02987af0582 0xfc1a883490182 0x264c4ca80db023a 0x3060fe81f9010e) (w 0x21f20fcc4430e6d 0x12212bc9551082 0x41410882030d9e 0x1b0c28042c181e6)) (q (w 0x3cc06082c10d9f 0x117c28a40c181de 0x11da060c51f0182 0xfec3d781eb11f2) (w 0x124c248844902c6 0x84407581ff0c12 0x9c0f580c881df 0x36c04082c180f6))) (q (q (w 0x1f3619282010c12 0x210623d847f0b1d 0xe9c2cf83ef093e 0x263434287e1090e) (w 0x1f3c1f6484583f6 0x23e604980c88f9f 0x58c00180070166 0x121c1d383d90f9e)) (q (w 0x1a143f084770892 0x2114102802703d6 0xc941bf87cd0f92 0x1f343e485428f9b) (w 0x1b3c28f47cd864a 0x304077811d0f9a 0x11ec21540c181e6 0x11d421f852705d2)))) (q (q (q (w 0x6ac0f1832501df 0x1622367c0c10342 0x1b3c22d84570f7e 0x1b3e06081ab064a) (w 0x1f361c582bb10b5 0x12cc2c487a312e9 0x78c31d845b08ae 0x1f3429244b38356)) (q (w 0x124c24883fd087e 0x3bc1a887af0ee2 0x12cc28f852708f6 0x3cc0d081ab0d9e) (w 0x41410880c103c6 0x71405e860486a3 0x78c1a880bd838e 0x1c4c07741c78182))) (q (q (w 0x1404293836908ae 0x3cc0d081ab0a3e 0x2f40e380c103c6 0x124a05ec0c103c6) (w 0x3063b8823707fa 0x12ac253898d0ac5 0x12a44c6857e838f 0x17b408e81c70aba)) (q (w 0x104432b40bd817a 0xdfc05e851c838f 0xd46152864c817b 0x12ce294897709a9) (w 0x1b3e28c86578a2a 0x2f430d80f3020a 0xcac36147cd8a26 0x1f34422c5290a02)))))) (q (q (q (q (q (w 0x1f3605e861b01e6 0xe1c1b186690855 0x19a619582e908f6 0x103429283f90a45) (w 0x19a4293485b880e 0x165c07982110a52 0x25d611c88be8cd3 0x1f340d586691089)) (q (w 0x2f430d80f30342 0x1f3619587288cd3 0x139627287290b25 0x13924bbc1d10b89) (w 0x14a4195885b0e9e 0xfe41f3893d0b2e 0x182424980d702c6 0x3ac108820103fe))) (q (q (w 0x139628980f3020a 0x1d3e165819b12c9 0x101c20685250a46 0x13940798844931b) (w 0x2f430d837f0cd2 0x139623f857c817b 0x147a334c74f0afd 0x2f61bf851d017a)) (q (w 0x1072024c0490401 0x14923a7c3d50336 0x14923c6c3250f1a 0xe024cac221100a) (w 0x26661868997817a 0x1cdc1d283fb0f5d 0x1a143778349079e 0x15b24cdc44303d6)))) (q (q (q (w 0x104c33e840707f2 0x267e26e8388933b 0x1d3a4d0c47f0ad5 0x101c2b6474f929e) (w 0xf5c210494f8826 0x8cc31e88f89347 0x1ccc29148f9922a 0x269e26b816e934b)) (q (w 0x1c9a390c7210645 0xdc06d49a98616 0x217e42f84d49357 0x82a4d6c2550645) (w 0x124101416782ce 0xfe44d340498422 0x264c0ff86a502a2 0x217c1b184930092))) (q (q (w 0x2144108851b0826 0x144c05e80f3023a 0x82e36785128093 0x8740b781d502cd) (w 0x82a0b3c1830b42 0x1582024c04901e6 0x13c14f82750f66 0x136c2b18343056e)) (q (w 0x12ac253855b0ab2 0x2f402484970c36 0x12628f85131332 0xb02027c1eb0c05) (w 0x182410080db013e 0x14620eac3430496 0x17841ea8525100a 0xe040ea820703d6))))) (q (q (q (q (w 0x158a0eac10501e6 0x75425584a70e9e 0xb444b241d58a3e 0x123c18383790336) (w 0x11fc29183f90926 0x7442e28525093e 0x104c28a85290bf6 0x82e30d85190a26)) (q (w 0x92e28a86350a51 0x186c10582070a32 0x4140ea851b0417 0x2f407985130092) (w 0x75627185e08093 0x78c05e8381014a 0x20ac0e4429f8092 0x7bc0b384d48583))) (q (q (w 0x146c20980dd10a2 0x186c07985290a26 0x59e05e811d053e 0x124414584b90e41) (w 0xe241c58363064a 0x14b426d82b70bce 0x21440b3855d0ab2 0x2f40f780f3023a)) (q (w 0x29414f861b0a26 0x7220b3c049132e 0x125e0ef819b0c66 0x247c15982b50a4a) (w 0x147c294850106d2 0xa7c05e80f30a36 0x4140248997014a 0x884292404982ce)))) (q (q (q (w 0x127c0b3c407017b 0x145428b845f0906 0x1474289811d0bda 0x191424f429f8092) (w 0x120c10483690956 0x1454280851708be 0x3cc14f81050a3e 0xa7e024851d0a26)) (q (w 0x2f21d9c23d0765 0x186c32b44b9830a 0x136e14f851301e6 0x145428b82090c69) (w 0x41430d85010a52 0x124079829f09b6 0x12428b429f8a32 0x14b64a6860289b7))) (q (q (w 0x2f429687650a4d 0x149a296c0f309aa 0x127c19284570c06 0x14b408285010eda) (w 0x1482296c48302ce 0x78c296455b9222 0x144c28e829f09b6 0x4bc34744db8a3e)) (q (w 0x1786310849e8a5b 0x124c10386d50a59 0x148c019838706c6 0x1044206885b0a42) (w 0x127c2f3c5290656 0x3cc28b85f90906 0xa7c024851d0a26 0x104c2d6429f89b6))))))))) (q (q (q (q (q (q (q (q (w 0xa7e14f851e89b7 0x147a2f6c13b0839 0x20c214fc29f0956 0xfe41f889650efe) (w 0xa7e14f85188c67 0x75605281e303a9 0x87c09181cd0391 0x1714292417182e2)) (q (w 0x180c22181cd08e2 0x127c29084590a4e 0x60c20984ab038e 0x17140ea85148b8b) (w 0xdfc28d84830686 0x5c22e2c5170a26 0x2940c184130956 0x171429486590a2a))) (q (q (w 0x3cc26a88510306 0xdfc28d851f0956 0x5c614f80490a26 0x14041b487a90179) (w 0x23822e2c37f0a36 0x92c10d81cd0b56 0x140449082090b8a 0x12ac2418171020a)) (q (w 0x124079851f0a2e 0x95a024c519053e 0x220b8c6030692 0x4e4430425791d2) (w 0xa7e01080a100ae 0x238a06cc0d91269 0xe8c31f45ab8006 0x504347459f8b3e)))) (q (q (q (w 0x7222e2c4770c06 0x1f242c9463f827e 0x239c49d86868c8b 0x19660ef87c08caf) (w 0x7fa367c4131151 0x12944bb45c38b86 0x1c860cd89228dab 0x1c9630487250011)) (q (w 0xba4215866b06b9 0x1d3e25488048cd7 0x5540f887e902e5 0x7c6168833882e7) (w 0x125a3b2c3430fc1 0x7c6052865903e2 0x125e0a5813d0775 0x15ea098c1311075))) (q (q (w 0x12ac39946598d6e 0x1f064cd887c8edb 0xefa3f4c4cd0a45 0x1f841e7832512ea) (w 0x5b409181250a42 0x1f0429387b502a2 0x13323e0c51d02ce 0x20c622f882b881a)) (q (w 0x4942e181d10ce9 0x117c01985210822 0x14822e1c5230a3a 0x104442d85250ce6) (w 0x11ec24f8673880e 0x140441885c30a4e 0x7443a180fd1166 0x147422f87c10a52))))) (q (q (q (q (w 0x9ec2b445c38956 0x9ee2098411133a 0x170e28a85c30a25 0x21f41fd87af0d09) (w 0x170c28b46758886 0x1f060d585268b87 0x18ec28e84570e4a 0x15dc2bc483183c6)) (q (w 0xa4c24845778b2e 0x1ebc215843f091e 0x149c0d080ef05d2 0x78c31d87250356) (w 0x123e0d586a481df 0x15e633581a10515 0x5442cbc84f0391 0x15e4067820303be))) (q (q (w 0x149a2bcc7e5012a 0x12ac291848f0eb2 0x11ec077466b8a3a 0x18ec39281ab0a4e) (w 0x3be28e883103c6 0xa2c31dc0a112d9 0xa2e47381ab02be 0x217442d847b0af1)) (q (w 0x17e4195828b0a4e 0x147433580ef0a52 0x3be2e185170a26 0xdfc28d876d0a45) (w 0x17ec3b285208af3 0x14542bc85c388ba 0x12f4321816c8af3 0x117422c87f082db)))) (q (q (q (w 0x14840a885bc897b 0xd0c33a87e10f6a 0x14541bf851b0826 0x190e25e86ce8b7b) (w 0xcc290812502d9 0x14a4321847b0a4e 0x145c28a85790b7a 0x5b61bf851b0826)) (q (w 0x15e622686570a4d 0xd0c0f1863f0195 0x15e436745bd814a 0x148c23f85bd0a52) (w 0xdfc28d84130a2e 0x201c24f4579814a 0x149c23d85bd0a52 0x104c0b685790516))) (q (q (w 0x3bc1bf85170a36 0x3be02485130956 0x117c255882b0a45 0x231a0b6c5150a3a) (w 0xb5c44c457983d6 0x13540b6896507f2 0x60c0c281810a4a 0x127a0b6c51301de)) (q (w 0x11fc2c645bd8cfa 0xfe413388988c7f 0x1b8a133c87912ca 0x11e436285210612) (w 0x6840d585270752 0x2582184c5230d4a 0x12e42fc83090516 0x61428e85170a4a)))))) (q (q (q (q (q (w 0x5b6077851302da 0x17ec13384130fd1 0x14940c084ab0972 0x7c41bf851b030a) (w 0x60c0b6852509aa 0x12428980ef030a 0x40e255810281df 0x15ba0b6c5030a21)) (q (w 0x862133c53703a2 0x23c066416d82da 0x15cc22e85388517 0x13c29443098a7a) (w 0x11ec192832b0a4e 0xda4203849f0e56 0x1474280852501fa 0x22dc280404f8956))) (q (q (w 0x1f2428744798956 0x12ac322880501fa 0x844027450388f6 0x22dc255816c809f) (w 0xda43d4416d8956 0x14a407e86348a1f 0x144625585150a02 0x884108820702d9)) (q (w 0x148a027c513009e 0xbc46b416d88fe 0x14f620f807700ea 0x12e410382110a21) (w 0x3bc28b8513009e 0x7ac1e78472809f 0x144649384b98886 0x144429c84b90a85)))) (q (q (q (w 0x13e02783090ba2 0xd0c1108503093d 0xdfc28d84130956 0x13540c181028973) (w 0x140407e84b90416 0xdfc28d82070422 0x145c28a85c30a26 0x2652027c0ef009e)) (q (w 0x40e28080fd0956 0x135401385bf0a79 0x6040c281830a4a 0x40c294832b08f2) (w 0x12ac28e850101fa 0x1242898211040e 0x32a081c51701de 0x77c0e4813f0e26))) (q (q (w 0x84428080fd06d2 0x12ac08180a50a2e 0x13e02780ef0092 0x18e42b984570b11) (w 0x14844ac852681df 0x17e4171845b08ae 0x113c29041038a3a 0x19d4293420b8a52)) (q (w 0x1d1c24f852308fa 0x12ca23cc4ab02ce 0x145425586731176 0x12ce25585ac88fb) (w 0x3f432e447d88fa 0x14a40e8847d0a02 0x144c255851508f2 0x3f42844479809e))))) (q (q (q (q (w 0x12e60d386e288fb 0x3f445986730a01 0x12cc25581670bce 0x13c0f7851d0a26) (w 0x5ac0dc447988f2 0x22ca0b5c1d1034e 0x5ac28a85e7131a 0x148c29480330a4e)) (q (w 0x10340b3851b0a42 0x7bc25584130822 0x147423c84b3040e 0x10e20b3c513009e) (w 0x146a045c4370116 0x12ac0b3837f09b6 0x40c0b3c04f0a26 0x110c416808a8207))) (q (q (w 0x148c293815504ea 0x14542fd84bd08b2 0x146c24c849d03de 0x7c426a416b86fe) (w 0x7c60c281830a4a 0x77c0aa80a50b2d 0x201c291849d03e2 0x5ac0ea816b0a52)) (q (w 0x144c02781670206 0x35425840498092 0x40e1ea86ee809f 0x5441fb879703fd) (w 0xe741d483e507be 0x5ae1fc876e82cf 0x13a024c0490a3d 0xfec3e7404f81a6)))) (q (q (q (w 0x1b9c14440d3846e 0x7c6091886a83ab 0x11ca024c0490a31 0xda428342898862) (w 0xee4192897487bf 0x116622c851488f3 0x21042de44b38a4e 0x136e2de8512897b)) (q (w 0x15442aa84810b1d 0x141e3f685248a07 0x1aba288c1970455 0x12f229cc21303ca) (w 0x228a25ec5130966 0x141c30b453d83ca 0x12425e8507894e 0x150e0f2884c897b))) (q (q (w 0x22a25ec4bd0a3d 0x19f42f045518886 0xe942a8858b0a26 0x162c24f4555897a) (w 0x161415084e08ae7 0x153c15084d88b13 0x1552150c5890902 0x12f41d285510c2e)) (q (w 0x15460f285e889b3 0x7a44ac45558092 0x16242fd84da8b13 0x136626c84bd0092) (w 0x8b426dc1470fbd 0x12042c8458983ca 0x7a4301458f8aae 0x163e192832b0b1e))))))) (q (q (q (q (q (q (w 0x124283862109b1 0x141e23f859089b3 0xd6635683590f51 0x26822cbc47f0b09) (w 0x19f424f863f06b2 0x162c289885101e6 0x4442a188a312de 0x12425e84d90e7a)) (q (w 0x21fc21884da86b3 0x83c45183590d4a 0x12425e84d90a86 0x61e0c3852486b3) (w 0xd6602481e506b1 0x18640f488b102e1 0x136410783590a86 0x15220b8c4bd0092))) (q (q (w 0x5c428f41e98a56 0x16f42e985f682e3 0x214430c85230c42 0x72434780a50dde) (w 0x1d5c36981470276 0xd660ed822d0302 0x15dc0f4c17303d1 0x1e2447044bd8a26)) (q (w 0x185c25e44d9814a 0x2454119863d09b2 0x19f43478141027e 0x44442887ed0a46) (w 0x81c370851306b2 0x5c402481db044e 0xf2c05d814e897b 0x7a205dc12f0dae)))) (q (q (q (w 0x23e20f4c5130b96 0x7240d68141027e 0x7a226dc0a511c2 0x19f425e84db0c2e) (w 0x44442887ed0a46 0x89c05d82070dc2 0x1240ed851306b2 0xa842a541e982e2)) (q (w 0x140c24084db0a92 0x148c33e80bb03d2 0x1b8428983590222 0x664024817103b6) (w 0x1eb42e240bb8092 0x5cc2ea41e981e6 0x5ce02481db0a26 0x12042a5858f0715))) (q (q (w 0x148c33e81730a06 0x13740f4820701e6 0xd6408888510176 0x5c402481db0a26) (w 0x1f43c381b482e7 0xe2c19280c909b2 0x724097813f074a 0x13740b980a511c2)) (q (w 0xd6407981110176 0x144c0b881db0dc2 0x129c29241738092 0x5ce05d8173036b) (w 0x7a643f84431199 0x148c28985d30ba9 0x5cc11381e90302 0x44442880bb09ba))))) (q (q (q (q (w 0x1240ed835901e6 0xb0205dc51302e2 0x214433e80bb014a 0x60428983590222) (w 0x5c40ed8173044e 0x20a426a40bb8092 0xb04052838082e7 0x8a40c0811110a2)) (q (w 0x144c33e820f1146 0x2ec024817103b6 0x1b4c02440bb8a3e 0x76e3fd850082e3) (w 0x6d4370817309ba 0x147c024855502e2 0x120c49081f482e3 0x89c0a882070a2e))) (q (q (w 0x41c05d81990c66 0x2ee02481710222 0x145a0f4c3690a01 0x3cc0ed42a18906) (w 0x12408884dd020e 0x147c0b880bb036a 0x12205dc04903ca 0x122088c0bb0a86)) (q (w 0x14020b8c0bb041e 0x147c28d85250a1e 0x76e11480f30db6 0x14a426a87cd0a39) (w 0x5c40ed42c18a4a 0x12405d811103ca 0x446150849e8177 0x5cc280836909e9)))) (q (q (q (w 0x22f40f286e10a4a 0x1243f681b50fda 0x14740b9884482e3 0x1b8445e861706fe) (w 0x5c405d804903ca 0x2ee1bf82c08093 0x36a024c0490a3d 0x12420b8c2010c12)) (q (w 0x4042b141b58d36 0x40427541db89fa 0x150422985948583 0x12063e286fc86b3) (w 0x135225ec10b0a21 0x8a4292810b0d2a 0x147419681dd0d56 0x13661bf821309d6))) (q (q (w 0x84c25e866f0175 0xe0c0b4804909b2 0x2ec07982c28177 0x1bbc34740bb8426) (w 0x8a225ec12f079e 0x1a7226cc22711ee 0x12428e84eb03d2 0xe0c05d837f02d2)) (q (w 0x13ac07b850083d3 0x12405d81e909b7 0x1f5205dc38302d2 0x67408c41e987f2) (w 0x8a227ac229044e 0x143e079850383b2 0x15ba05dc0bb0a31 0x1362288c4f3066a)))))) (q (q (q (q (q (w 0x11fc41344d98092 0x14a419a86c28a57 0x152627581dd0a87 0x13aa26cc38309b1) (w 0x5a402485010a86 0x1e342e245438706 0x136410785430d56 0x12428d85010a92)) (q (w 0x12426d838302d2 0x155a26cc38302d2 0xcd42684543866a 0xe2428882b709ce) (w 0x1ffc29444d1870e 0x139e0e4831b08ee 0x51c27388a70e51 0x13ac0cc85250276))) (q (q (w 0x135411383830092 0x76410982290216 0x84c287816909b2 0x2ee05d851909b2) (w 0x3ec27480ff09a5 0x136603e809081f7 0x2222273c54309dd 0x1692274c1970216)) (q (w 0xe1c1c48511056a 0x3fc275450f8706 0x7642f440ff89aa 0x13cc07b85088a87) (w 0x13f407b850c8a93 0x152e3d4856281ef 0x2ea2aac10b0ef1 0xf641aa458f842e)))) (q (q (q (w 0x169637786030606 0x153a2dec0130d0d 0x23f22e1c55710ee 0x4bc4a545d38036) (w 0x179e22b851c8bab 0x17a627e832d0ae9 0xaee26982bb0a19 0x135a2e1c5c309dd)) (q (w 0xf3c24044d782d2 0x17de23f88468903 0x12ba301c08311b9 0x8cc4a844af88a6) (w 0x17160f085c48c67 0x12f21d9c40f0765 0x9ec33e44bd83c2 0x12e623d84b884f7))) (q (q (w 0x59a233c4a308cd 0x116c1d9416787ba 0x12e622f84b88767 0x134a31ac233113d) (w 0x242c29044d386d2 0x115e22b85268c73 0x233411646438a3a 0x182e093860a8c8b)) (q (w 0x15b232bc1a90011 0x16662cc8587081e 0x159a32ec89b0a45 0x1302335c57b081e) (w 0x5cc28f46738656 0x119405c846282e7 0x1a61e282b900d2 0x14b205cc5b70af5))))) (q (q (q (q (w 0x62c44a42b983b2 0x102c2b4446383b2 0x14a4260852088cb 0x1a428d44c18a4a) (w 0x14a429084eb09aa 0x1a642881870a4a 0x14b62a984030a9d 0x140a2a7c0d10a55)) (q (w 0x14449c4503841e 0x19d60eb888a8b6f 0x11a234ac2c10a31 0xad43ae446983ae) (w 0x6a42d887b88d3b 0x49c0bb87a68b63 0x6ac0ac8205006e 0x13bc0eb85c282ef))) (q (q (w 0x158623f85608b87 0x30a355c6570401 0x10ea082c08d020a 0x105c10f42eb85d6) (w 0x140220bc49f0716 0x1aaa356c51901fa 0x63c46a46af8422 0x1b3e0c788da8d87)) (q (w 0x322355c7f70d55 0x1612131c25f04c6 0x1a44137446588ca 0x103c2b5458587ae) (w 0x148a232c4650812 0x3c2348c5210812 0x21c46440f1823e 0x148c295851a823f)))) (q (q (q (w 0x1b5e3c584908da7 0x19d6292867509d5 0x1c7236dc14302f9 0x1ef2370c23107f6) (w 0x111c17546e387b2 0x1c4e177843c85d7 0x19fc28e41ad835a 0x1c763fc821e8cff)) (q (w 0x14fa392c1590cd9 0x193c29a453f88a6 0x1004202858c8c9f 0x148c490852a8e57) (w 0x1cf64d2851a8a57 0x1d5e2b7844f0ad1 0x160a3acc45d0e65 0x147a3aec53b0e82))) (q (q (w 0x3fc28f44d189a2 0x14fe29f859081ff 0x16e22c8c0550b69 0xa3441245b5851a) (w 0x1404189ac8b73 0x1db61ea87bc8ecb 0x1006200872b0ad5 0x153e2c6854f0a19)) (q (w 0x61c0e3858f0a29 0x22220e3c5210a3e 0x161a2b5c1e70c3e 0x133c291458d889e) (w 0x187e3a98524899f 0x1782363c1e50d8d 0x24841ae45e183de 0x142c48c87148e57)))))))) (q (q (q (q (q (q (q (w 0x1ab428f47158afa 0x1e2630d873c8edf 0x1243c6c0a50ded 0x82439a84f30f2f) (w 0x15642b785090be2 0x1e2428f852b06f6 0x1e5a284c37b06c6 0xdec3c4452b86f6)) (q (w 0xe1c29585108f13 0xdec1b185670be2 0xe7441785128f2f 0x91c1e487770c4e) (w 0x148c2fd877104ea 0x147c1b188e5093a 0x189e1bd861b0f2e 0x82a2c6c58d0b29))) (q (q (w 0x188428487890c4e 0xdec28f450983de 0x1a5429585fa8c4f 0x142628487890c4e) (w 0xde23bfc3f90efd 0x1e541d182930f0e 0x1e5e11887d08f13 0x1eb628d82b50a49)) (q (w 0xd8c1fc86e50d01 0x1b943d683888dcb 0x189c1c1861b06c6 0x6543bf46e58a12) (w 0x1f36105849e8f8b 0x14ac3e7c4850115 0x1f323e8c7950746 0x1243e287d10b32)))) (q (q (q (w 0x8dc31386950542 0x22ec3b7837706ea 0x1424372837b0c36 0x12ac2b1450983de) (w 0x1f2428446e5894e 0x7bc310872a8f8b 0x17de0aa85f68e57 0x1f462b384a30add)) (q (w 0x1f7e29484a10a49 0x1cf22cec59d0a41 0x1fde30b87f18bf6 0x1d940d847ff86f6) (w 0x16e41bc82fb05d6 0x1e5c0f787ff0f12 0x18643f8476586f6 0x1ffe30c85ac8fe3))) (q (q (w 0x162c1bd87890b32 0x20161bd87f10f12 0x41c26847658eca 0x64c11580f30216) (w 0x1d94109837b06c6 0x121421d41078f8a 0x2ac04187d5100f 0x91c19183bf0032)) (q (w 0xf261bd80490792 0x1214041877d0645 0xe9421b8835087a 0x146a3bec7710792) (w 0x41c3be82e7099e 0x18843b287c506c6 0x41e1bd861703de 0x133e079892b01fd))))) (q (q (q (q (w 0x17823bec6190a1e 0x41c2fd84010c32 0x6643bf410786f6 0xd8c3be851e8bc3) (w 0x17841bd86e90fab 0x1ffa412c2130ee2 0xe8c3e747ff929e 0x144c3ff858b0f2a)) (q (w 0x17841bd81ef104a 0x1d9408387cf8ee2 0x118c1d241078f8a 0x64c2da83790d32) (w 0x185c2c7446386f6 0x118c28985b58a3e 0xe3428f446386f6 0x7ca1c6c4eb0a52))) (q (q (w 0xe3234cc4831242 0x18d42a188bd01e6 0xfe434083790566 0xdec1b184630b72) (w 0x147c26d850e871b 0x1e341b1837b0c32 0x144c05d851e88c7 0x186410b84630ecb)) (q (w 0x1f14083838d06f6 0x41c109866e871b 0x1dc2231c7c5071a 0x1da43ea45e18bc2) (w 0xe34109837b020e 0x85c3b284630f8a 0x118c30c81070f8a 0x42c495410786f6)))) (q (q (q (w 0xe344cf851e871b 0x84c3b48363099e 0x1f24083438d8c32 0xcee19d85ee820f) (w 0x13ca231c47d0ab1 0x143223ec5590f8e 0x118c3a9856301fa 0x106c05c40fd870e)) (q (w 0x17c437883588173 0xd8c19d87148a1b 0xdcc28f433b820e 0x16e4162433b8676) (w 0x120c3c486588cdf 0x15fc20286190b06 0xcec1bd85670cde 0x2e43b84659820e))) (q (q (w 0x19bc30c857f0cb2 0x41c19d837b0b06 0x64c4ae40b98906 0x1e5c1ab85090092) (w 0x41c1808379051a 0x1fc219dc0b90706 0xd5c19d80490f1a 0xe0c08383010f2e)) (q (w 0x1de407f433b8172 0xc941b1838701e6 0x41c30b83830426 0x142419d80b90706) (w 0x41c19d83770672 0x143430f851a8cb3 0x14361c186190906 0x143405d877d0a25)))))) (q (q (q (q (q (w 0x84c19c86590c32 0xc941b1833b06ee 0xe0c2848217020e 0x1e34402433b8172) (w 0xde41ab85b90092 0xe0c08383010f2e 0xe34289450d8172 0xb1430c87cf0176)) (q (w 0xe0c19d850d06ee 0x142410b81070172 0xcee19e87148173 0xe9421b82e70e55) (w 0xa3422183630e3e 0xcf418083790526 0x76a1c6c1070172 0xe1c1c28463056a))) (q (q (w 0xd0c192838d0dca 0xd8c08380b90676 0xe362a4838683b7 0xe1c1c282b501ed) (w 0x153c2b640f7871a 0x76c3f680f7094e 0xd0c19283630676 0xcfc3b881070172)) (q (w 0x24fa07bc1070172 0x81c24183f11242 0xde44218293050e 0x2e4221833d0602) (w 0xcfc3b880f7020e 0x140205cc1070172 0x3de28c84eb01ea 0x41e42884d702dd)))) (q (q (q (w 0x1f9a05cc0b90a2d 0x60438e41db8f42 0x159c288847c8677 0xe1609b8808867f) (w 0x1a1a1c6c5d70e5d 0x24d2231c1390152 0x11f647387cb007a 0x15f42bd87590a75)) (q (w 0x14263fc821889af 0x1a1a1acc85306b1 0x1436496812f063e 0xf02288c12b10dd) (w 0x76a2a4c251026e 0x21622a7c7a1126a 0x187e10d8181040e 0x24b21d8c1d10761))) (q (q (w 0x150217dc2fb060e 0x1a1232cc587024a 0xf141d84307860e 0x1a7c3b8466f824a) (w 0x186c2fd89a48de3 0x175a38ac51b06f6 0x186c399472b8072 0x1d4e30d84d68e5f)) (q (w 0x1d4e3a987331309 0x13523acc37b0f11 0x15b207cc50101f2 0x160a133c2671116) (w 0x1d9636a856d8f52 0x16da3b4c9830a75 0x183c31a827d032a 0x1b23bcc3f90d02))))) (q (q (q (q (w 0x53413e80350076 0x12443c83f10236 0xbac3bc819b03ee 0x1a0444c83790c6a) (w 0xd63cb83f90b72 0x56c0e8861f043d 0x1d94292403b8a52 0x186c1b1803b0a26)) (q (w 0xd8c28d80350ed2 0x1dbc1bd87150172 0xd42a5403b86f6 0x1dbc2ae855906c6) (w 0xdec38a80b90076 0x160c36a857e806b 0x152e2b685948077 0x114c2bd866f0afd))) (q (q (w 0x15241e887e288a7 0xf46108854f026e 0x60c4b984cd09c1 0x1fe410f867d0302) (w 0x14fc13a81668307 0x19f43bb81830932 0x59c287803a82cf 0x1514401853a8077)) (q (w 0x144c024833f0076 0xee30d821107a2 0xacc0b3c38909ad 0xd8c1eb818f0842) (w 0x162c28d861b0ea6 0xd41b987710076 0x1cba0c1c3630172 0x12419f85230b16)))) (q (q (q (w 0xdcc1b1803b0306 0xee01a80b90ee2 0x60e108888f0a9d 0x12410fc2c10a3d) (w 0xdcc01d88bb0306 0x1c7201dc0350172 0xb8445d826f0682 0x6040c68147028a)) (q (w 0x183c42c824907f2 0x186c108815b0a9e 0x1dfc0c087228307 0x99e29b826709e6) (w 0x114a19dc33b0efd 0xcec3b4854b0a1e 0x1e1410f827b04ce 0x9f40c185130092))) (q (q (w 0xddc1b1803b0f46 0x8443b883730c36 0xd628c80350172 0x143a01dc47f09f5) (w 0x1cb448d41838c32 0x23ac14e421f841e 0x5f4289867d0a36 0xefc159806b0472)) (q (w 0x8941e5813d0f02 0xb0c10784f50232 0x143a035c37b041e 0x1864161851f01e6) (w 0xd4107836300d6 0x147a035c37b0172 0x3cc33086190a1e 0x1e1c1bc82c3051a))))))) (q (q (q (q (q (q (w 0x83c1b1806b074a 0xdec3cb80b9006a 0x1240c5853c80d7 0xdec05c803500d6) (w 0xdec1b1816680d7 0xf5c21082b30c2e 0xf4426781930a36 0x83c035877106f6)) (q (w 0x18f2112c0b9006a 0x3ac21a83c90332 0x59c28d42678eee 0xf5c21082b30c2e) (w 0xb0c07982670332 0x1dc41bd8363044a 0x2e401a820f00d6 0x3cc08584d082cf))) (q (q (w 0xd8c0b386190586 0xd4107806b06f6 0x2e403586dd0172 0x2264340406b806a) (w 0x62c42c416787f2 0x26b2112c20f02b6 0xd5c2d582ef0c06 0x83c1758201043e)) (q (w 0xa4c16d807084cf 0x36c01883f1006e 0x1e5c107878f007e 0x10c41f3891c8063) (w 0xa1c14983ec807f 0xc2038c78706f2 0x4640cb88a30292 0x99c0d782c3007e)))) (q (q (q (w 0xdec0388797041e 0x1d640b382250092 0x2e401a820f0f2e 0xb0a018c06b06f6) (w 0x7a038c20f01d6 0xc5c18f826f0282 0xfc38c8485086e 0x42c3c782e100c6)) (q (w 0xb0c124802501c6 0xddc1bd80710bae 0x83c3d185e10ee2 0xd40358031044a) (w 0x50c4b740258172 0xd618083068063 0xfe37280fb133d 0x1ae1ea88ad0ddd))) (q (q (w 0x52403b803f0a3d 0x46c1e786ef0286 0x1a1418b8437074a 0x122c146829500d6) (w 0xd8c01a884306f2 0x1a1201ac37b0886 0x9422180350686 0x1a1418b85e2806b)) (q (w 0x122c14383f103ee 0xdec221884306f2 0x110c05c80350e2e 0xcdc3424035804a) (w 0x2e401a891d0526 0x110c37880250886 0x1bac4734025804a 0x6b435d84890f96))))) (q (q (q (q (w 0x1f2c01e88e6806b 0x5dc3a48686807b 0x1224286403f826a 0x36a035c1ab0c12) (w 0x1ac1c6873f014e 0xd201fc463007e 0x9405c803f074a 0xf443d8162806b)) (q (w 0xd4108847d11ce 0xd601280b90356 0xfc40af87490d2d 0xbec1bc8293050e) (w 0x1b7a01fc37b004a 0xfc108847d0152 0x9601280350172 0xd2c31983d30f61))) (q (q (w 0xff43b08236806b 0xff4387403f8e1e 0xd601a803f0d06 0xd601a876305a5) (w 0x145201fc7830e15 0x8e4189406b8cfe 0x2e60dd851480e3 0x5e2071c39708e9)) (q (w 0x83c3da40eb8282 0x466166860c81f7 0x2b20d6c1430d79 0x11c2124c003000e) (w 0x1ac41cd42678892 0x101c354427b8226 0xe3c37185ee84fb 0xa3602d8008850f)))) (q (q (q (w 0xba418a42959312 0xb6e05d855c853b 0x6fe0df81f10629 0x7c61ea88550841) (w 0x198217dc2e905fd 0xb361188235059a 0x234217fc7730f85 0xd4294430784ea)) (q (w 0x14642548525094a 0xe5434243138bd6 0x884294433b83e2 0xd061ea879a867f) (w 0x144a1a1c06b0629 0x26c29a437787c6 0x1fe4327437989e2 0xf26169871e871b))) (q (q (w 0xea21e8c3c70e05 0xf5430a86fd0f66 0x99e13383c888a7 0xd061ea834108ed) (w 0xafa1e4c313093d 0x15f21a0c3410ec2 0xfe444c44098812 0xfb4142871888c7)) (q (w 0x11fe0f0896a88e3 0x1faa244c1171119 0xdec1be879506de 0xc9436b44998746) (w 0x35c49e44a98736 0x206c0958902899b 0x133e0ad837d0746 0x146a268c84905d9)))))) (q (q (q (q (q (w 0x1b8434144d786fa 0x13d6388847689c3 0x95a270c4e108e9 0x1cf212bc1ab1202) (w 0x107a286c3130c86 0x8403a450f8596 0x1641c0402180aa 0x11416880768a6f)) (q (w 0x4ec4c58472808b 0x5c12942d18286 0x152602483548a7f 0x1222a5c3cf0c29) (w 0x252c4104559822a 0x26222b6c15b0256 0xaa41de45b9826e 0xf2c095817d0842))) (q (q (w 0xa9c21042a9831e 0x2bc43645e18282 0x1e0a057c6770876 0x50c17c841d0c7a) (w 0xf5437786150876 0x1a8c29f45eb8886 0x14fe457861d02fa 0x146c29183070a4d)) (q (w 0x18361c6821a860f 0xf2210ac3f90429 0x84c161461b842e 0x18ce1d1881a8c3f) (w 0x49c0c581d9112d 0x1b4419286cc8c6b 0x14421cfc23d073e 0x127a2e9c7bf0ba6)))) (q (q (q (w 0x5ba327c3130c4a 0xccc360416f830e 0x99613282e48cdf 0x12a172c4550a4d) (w 0xbe03a8077005e 0x177a141c2850505 0x16ea142c965028e 0x177e0ad817b0276)) (q (w 0x14441083a71105 0x177c0ad818d00b2 0x21e04389aa8cff 0xd1e1a3834d0481) (w 0x17a1a6c3e90561 0x108c0cb85a711b2 0x7dc0bc405f8026 0x70c02f818b0976))) (q (q (w 0xfa6077849e80bf 0x12ee18d88ff0a91 0x17342d3c8a5093d 0x1754189818f01de) (w 0x16ec4bc86370752 0x2a446281c30356 0x67a2eac1c10cae 0x147a19fc461067e)) (q (w 0x129c28f458f8b1e 0x144c2c786c18a4a 0xcfc366c7ed0b1f 0x1b56189870c867f) (w 0x229419f81970336 0xcfe0778269029e 0xcfa0b7c85102dd 0x70c0d58269077e))))) (q (q (q (q (w 0x175400d800f0152 0x70447a86570382 0xcfc34188f4867f 0x148a19fc1c10462) (w 0x149c28e8521073e 0x51c27a439f81de 0xe7a27ac20f1146 0xe9a36fc3a90dfe)) (q (w 0x124c0fb83ef10de 0x1384224823707f6 0x135c289894f0dbe 0x70c04a85ef006a) (w 0xdf40e0801b0152 0xcfc2ea86570356 0x1b7e34a851e806b 0x1b2e07980ff0d96))) (q (q (w 0xd5423a843f1155 0xacc158827f046a 0x2540d085710716 0x1b2c19f801b118a) (w 0xd41c081c10142 0x195c05480ef114a 0x1aa42f446e38356 0x245c07780bb0eda)) (q (w 0x15ea05dc325114a 0x10fc21480bb0c5e 0x684371832508ea 0x3bc0e080a1006a) (w 0x6ac45286570152 0x175436683128177 0x2ec2934429806a 0xaea05dc1ab0852)))) (q (q (q (w 0x15c41c5838706d2 0x46c46b82a51252 0xc4c0fb821107ea 0x19dc248848d064a) (w 0x23cc22484750cc6 0x2541c083a701a6 0x284365833f118a 0x2a40d580bb0382)) (q (w 0x175428980350cae 0x195c00d81c310de 0x2ee1cf851a806b 0x2b2069c3130b4d) (w 0x12ea08dc3370f5e 0x18ac18842bb846a 0x1f942ba43378da2 0x1a6c11a8766867f))) (q (q (w 0x5fa1cfc46b0a92 0xfd601a81590386 0x147c28082b50ff5 0xc4c35582110a36) (w 0xc1fa803700be 0x1b2c1108525006a 0xc056837b0382 0x17e28981a9006a)) (q (w 0xe9c2cc89030175 0x70c04a81ab0ba6 0x17c05281c10442 0xaea02fc513006a) (w 0x296001811b0462 0x229424f82e50a41 0x1efc0a388a30626 0x88402f894f0356)))))))))) (q (q (q (q (q (w 0x5a405281c108ee 0x17e0d4803500be 0x15fa052c3210781 0x22ea08dc4dd09be) (w 0x2b2036c0f300da 0x180415dc04906fe 0x210445542e58006 0xdf417243f58a4e)) (q (w 0x6a40e1803500be 0x7dc4bf82ba8387 0x17c1be80030386 0xf2201ac1a9006a) (w 0x180c004405f81de 0x70e1bf80248353 0xb9609d80310d1d 0x16d43f686350b1d))) (q (q (w 0x11d2214c6350a26 0x1a0c23b446b8862 0x12ee26b842888eb 0x1a1a26ec0350391) (w 0x16f226fc01d0036 0x1dcc4394015802a 0x137626e81c48a93 0x6a2096c12d03c2)) (q (w 0x86c28c403d807a 0x3e607c85188353 0x10da2bac4290625 0x15d416d458f8886) (w 0x169e202887485b7 0xaea2dac4030bb1 0x116c36842bb86fa 0xd1e1a783468b7b)))) (q (q (q (w 0x1ada083c94f020d 0x8cc2c244a18942 0xb461e582d08467 0x3f220bc4ab082d) (w 0x1f7c03440fd8626 0xec625283b080d3 0xa205dc4650175 0x113c2da4025804a)) (q (w 0x128620384a08053 0x1a2119c2d70465 0x11741d840698416 0xca419884c285af) (w 0xec602e89308663 0xe921edc23107b5 0x494257445d879e 0x2be10780ae894b))) (q (q (w 0x7a255c46709c9 0x199428a458580c6 0xe640cc89648b6b 0xf8c28b45d38852) (w 0x76431a88a30a26 0x12ec13a841f07ee 0xe642e985230332 0x228c08843e38852)) (q (w 0x12ec14d85fd03b2 0xf8c3ef837b0bf2 0xcc0b641118852 0x1b5c290849f114a) (w 0xa6c2fe81110446 0x17e41c984bb0a4a 0x1f7c1bd851d0666 0x454275852907c6))))) (w 0x18e401441118852 0x147429485250a42 0x53 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(5,35667370358692378021806087),(6,807172572689278726433099333704),(10,1094477526070321287),(16,62870636662092568835793031),(18,22199143316502619494665345939691455377325937598609),(20,9150666050928706699302),(23,62871669684264296399380616),(24,16712097969),(25,16309379303),(26,1121499123834839191),(28,96768768655499),(29,128653062004760),(30,8965964399369407094918),(31,9187573055922724569288),(32,1062978719843827886),(34,72845344589573134576918664),(36,15033811097),(39,222655064268806),(47,8929260077250348269678),(49,113261375783055),(50,117659959230615),(52,5030631862445306618696731761958944),(53,117659959230487),(54,67706930240855147390500897),(56,896281202939060246),(67,98416760938639),(69,1099011914909302966),(82,1040455773166289047),(87,9003105600340409934002),(88,4169256924873861890073),(92,819720007125975062),(93,616567288210318234036769062934),(94,2039920),(96,1085484071852146845),(105,133053792829550),(108,102814874558598),(113,1121530462734844065),(114,14832328853),(117,128104917229738),(119,133056343752823),(120,4543804506497560939118584090755216),(123,105563586494497),(124,105563586428961),(125,1089977225246589098),(126,4868288394206781753577828749377624),(127,123155504037921),(129,136905507086520),(130,55616380669045303061651592),(131,8855365002466603425834),(136,136352395354273),(140,1121528813870391501),(141,1080987069696835665),(143,133605830647955),(144,27112407084),(150,136901748514951),(152,127008761372807),(179,132506923368636),(181,132506923581646),(182,1917051),(183,8855364976076042657834),(184,846779546229506194),(185,123155772473377),(187,1094477526070583435),(193,614090803299794664214959456288),(195,131951059410991),(210,2176963526717731848198),(212,864761501226303520),(214,1089973376687415471),(218,75264635291042613279785112),(223,571996606812477373198469840918),(225,16309264599),(227,594280740356620992052514381838),(231,4538191809097368862745),(234,73450914529229594131062918),(237,73449180359629785277874310),(244,132506923622593),(248,136905574195408),(252,1121529913046384852),(261,16644882551),(266,8892389110399601426588),(271,869297544366358674),(272,2040049),(274,129205569806511),(279,1824024375511933004),(281,8892303533211192443025),(287,1094504467595583690),(288,9150675060877478756552),(289,15839232093),(290,7674777890850203615367),(292,117657945956491),(293,9150404786065225777184),(294,1117015867252736089),(299,8965959894120512315530),(304,9039999101135031689382),(305,7416487435122425118868),(306,8855446081008154804368),(307,9187564045975429062872),(317,8302025739450220486801),(318,549504033309073455),(320,495447091603677254),(321,7564079388915934544008),(322,16175161552),(323,136904298963127),(324,9187573050975391776947),(325,65289853400915678606860424),(326,932341339932188806),(328,53198639723788536736989320),(330,7637740269920173834383),(334,531487983787360278),(335,8523328107792261324935),(336,1523835),(340,1085494518957596847),(348,1089998116370202807),(349,932340790511943814),(350,123709286916303),(351,132505379938511),(352,83569393803297),(353,12953551008),(354,132506923507916),(355,116562259992721),(358,16175079629),(359,123709286916241),(360,9187573055923462496433),(361,132506252378321),(363,601675433157490283340068479014),(365,1008911881928704047),(367,1080981022584717456),(368,1080987069898670224),(369,117660160565367),(370,1121498574146166961),(373,133605092925618),(374,1040455770481934478),(377,8634116660276386717862),(381,517967289300508701),(383,1085496717913784524),(385,133605831155925),(386,55616491363022193669849224),(387,8929278087246113333274),(388,126458199982199),(393,1572993),(403,481941790816600143),(407,70376462573671),(408,1837517582073692185),(411,73148498120432111843926038),(412,119311441690777),(413,136905574195425),(415,8855400988930277572630),(416,136905372664015),(417,64684246648837511509065798),(419,1090000317541195929),(422,71637525718743957326094478),(424,596758433196776899387612135456),(428,614090801749876318618602037280),(443,783685715971620923),(444,7084369463005371957271),(450,1040428282691068039),(454,1116998272919207993),(463,338961119039789052106358838853116840231064),(472,113811266068615),(473,3837386685927263756335),(484,105561304514670),(488,75264524642109967228846280),(493,1117024664621465805),(495,864776896872423488),(496,132505379938449),(500,8929260077246053302382),(505,1121529913650462902),(506,8929278100439984668722),(512,131957100494959),(516,1053965465556934752),(522,106115154436256),(523,302093037066712476841127903264),(524,130307833077937),(525,1094503917571219657),(529,136902151200944),(532,15033966775),(546,136905506873557),(549,1117025764602888380),(553,136905372786904),(555,16241320023),(556,12214788211),(558,136904903041251),(561,1085496716839944380),(562,128658297176175),(563,4464643554371925901368),(564,4464621029226963279897),(565,9187573048225874510003),(568,1062978719844016334),(570,1121523865665241272),(572,8560329705974532038743),(574,8965964399369407144070),(575,136901480022191),(576,136904701657303),(580,1013416031581241489),(583,8966171565502290649262),(586,4538335941879778246681),(587,15503999161),(588,1094503917571285213),(592,549505682576826415),(594,4464575984431777832985),(596,557139516273192227671385186407),(597,579423642769900430453006598200),(598,213856219643910),(599,544983387358937113),(600,222652312666118),(601,16241836151),(602,118207768879242),(603,3187015),(604,517967839056322615),(605,12953509966),(606,136904701329591),(607,213310893555784),(608,1117024664419205208),(609,224306009833544),(610,436896997308817433),(612,9003001970261389410336),(614,73450582433783175621877915),(615,8966176092743968186543),(616,8523413693231168610470),(617,702640713217318928),(619,1843278),(620,116560246276245),(621,85772108308513),(622,1121499123901980838),(623,1094484123408851079),(624,1121530463406268600),(625,128105454166166),(626,128657893843040),(627,9150422813660022513722),(628,136902150955153),(634,1121520015226921144),(641,106115422937248),(642,1008908581582118970),(643,136355146326136),(644,74960116115567355575631920),(646,1089999767047094464),(647,1085497266461343889),(648,136904701427887),(661,14429905049),(662,1080990366889271354),(663,936859235089506383),(664,65289816507427531120648328),(665,833236304170287136),(667,1008923976020402319),(668,12953297049),(670,106115422879897),(671,4888640140242279998579472374038703),(673,132504104657056),(676,1085491219483164848),(677,136905507004632),(679,8965964399368870273158),(680,132504104468633),(682,1085473625686122641),(684,106114550341785),(685,7651278950),(688,128655746359360),(693,136903694753952),(694,1058472921193210031),(696,8929233055646141317142),(697,9150620988538381877358),(698,15033884801),(699,136355683942519),(700,136905372663961),(704,85772310077578),(706,510091144433862215064691474567),(708,1040455771689844889),(709,136354878374007),(710,1117024664419229808),(711,136905506963666),(712,73448995856160250357997706),(715,128658296496230),(716,131956832059503),(717,14832836817),(718,1035894442332799046),(719,1094506666081501295),(720,4722659247634904252433),(721,9150621011629736509529),(722,75264598406567164418392216),(723,508950193299922958),(724,73450914556265487358607560),(725,10470252679),(726,70376663924795),(727,131951059804241),(728,102816619348115),(729,12282380438),(730,105565331071033),(731,1058442681200550027),(732,1040445325121503367),(733,1058448728514674830),(734,463919145969901590),(735,941322697374892064),(736,8966203116540420317386),(737,5030631862444568748921137721253946),(738,136903694696631),(739,1080949679992873053),(740,129204092354606),(741,136354878636151),(742,131957100691567),(743,136351656632407),(744,136353804632183),(747,1094477525801844870),(749,38690090871220856651710520),(750,1062978716488294539),(751,129205167054990),(752,1085481323005870247),(753,136905506832562),(754,132506923581642),(755,14362271859),(757,136905507086514),(758,132506990739623),(759,15101305032),(760,1117005969500332110),(761,14362787959),(762,508933149326360590),(763,481939041500487727),(764,16644751479),(765,16644489335),(766,16107815023),(767,7637740267719808303162),(768,846779546028261515),(769,103366643605651),(770,136903694680231),(771,106115422896282),(772,103366643826827),(773,1058448729051627695),(774,614076294640189578897095360544),(775,1062978718233223343),(776,1117015865104982112),(777,106115490054319),(778,136905507012824),(779,16644833409),(780,136355549806721),(781,67078129041473),(782,132506654916783),(783,12953321629),(784,15704998011),(785,927802001747132430),(786,16108044399),(787,1761376),(788,15436726383),(790,15705161839),(792,842269899086766219),(793,8966176092742692978826),(795,106114617491598),(796,126457662332999),(797,100615582834826),(798,132505715417264),(799,131957099815024),(800,1080987070167130256),(801,16242098295),(802,8929093428670436401312),(803,806209208243904534),(804,851250702679736352),(805,69823804902845401987997718),(806,72846488431799445993488416),(807,1080992566315270262),(808,4722911482202070376473),(809,129207784136843),(810,129207784038539),(812,8855473083357954695207),(813,4353895502947090317359),(814,128655142740079),(815,1058448728581857422),(816,132505379930312),(817,134156593750236),(819,644075223075119146),(820,8670978634769205428320),(821,1035951073422860384),(822,11745443982),(823,4464643538427195088921),(824,96218408689806),(825,4464634545523806445655),(826,8855121769048761032736),(827,134155184119995),(828,905332938857906342),(829,1080959577744744497),(830,128656685785135),(831,1090000314990715025),(832,16175169744),(833,136904298930380),(834,16712106200),(835,1094477526070509718),(836,1094477526070542490),(837,136904701657263),(838,15839469781),(839,1089973376754573478),(840,15705358447),(841,977398780709625990),(842,105563317608481),(843,133603213631638),(844,85765933981746),(846,508965588275159110),(847,136905573982409),(848,1094498968359362743),(849,127007620407462),(850,1053945679448522926),(851,544971293066723360),(854,105563586043937),(855,6899906528621179781254),(856,123709622419609),(857,4501501008774590750762),(858,576527830432210991),(859,576527830633791591),(860,129207784562893),(861,1099011914909311159),(862,1089973376754573487),(863,15503999174),(864,16107962497),(865,132503433502859),(866,132506655146167),(867,106114617442457),(868,4722911471757045268505),(871,132503433502890),(873,128656685629466),(874,8855473088859674198134),(876,12282175623),(877,101716570980494),(878,106115422724249),(879,123158188458017),(880,134156191015117),(883,8966176068551625236614),(884,106114617417881),(886,1121530462130856089),(887,136905507012792),(889,130307900211400),(890,517970587902730319),(891,100617059246230),(892,136901480038550),(893,100617193570454),(896,1053944579198673062),(897,8560329705974331457736),(898,1040455772629491847),(899,7969961814928219381895),(900,586850076478031976435410927754),(901,136905507045596),(905,1094498968694833299),(908,1062978719843991756),(909,133606502310101),(910,74960116115567355575533600),(912,132506654990481),(914,102816082411659),(915,116560246309013),(916,508960090112655377),(917,73449143430113391803678854),(920,133605831123122),(921,70376663900239),(922,544988885588344857),(923,1099011914909532372),(924,1040432681274515591),(925,8117414157133615890576),(926,128656685924470),(928,576527830633791543),(929,436884901741330464),(930,129757137608891),(931,576525630872313915),(932,118209782145162),(933,101167352135857),(934,50583038287901),(935,508942496047685664),(936,134155184070813),(938,792729753094414482),(939,1117019165250478158),(941,833236304170188832),(942,74961665777177539824697440),(943,4501537042520553046103),(947,9187559541275551695048),(949,67706967170390784600113296),(951,123158188490785),(954,1117025764334338265),(955,1085494518957662409),(957,15772475506),(959,132506923376816),(963,133605831139541),(965,1103448436743397464),(968,128655344214191),(969,495454788252196878),(972,968390481809039495),(974,4464621029226963197977),(975,1094477526070608022),(976,846779546028187787),(977,1058449279075721355),(978,876498424405501562999670620242),(979,1094477526137757862),(980,508960090381475872),(981,73146875099735434166681735),(982,131955220553809),(983,136903761952921),(986,1089974476467519658),(987,70376462598231),(988,842273746773524627),(989,616563962999745065610640253010),(990,136904768684215),(992,102816619585650),(993,1085496718383653076),(996,16712098008),(997,1094478076094898330),(998,1117019160016011374),(1000,1117015866715676750),(1001,1117015867454570701),(1003,1094477525197996179),(1004,1040455772629557383),(1005,1044962121035997319),(1006,127558852591793),(1007,16644964481),(1008,136904701575321),(1009,8634121186418619629703),(1010,63227824889878),(1012,128651451351150),(1014,16712081601),(1015,3578961114515223347225),(1017,116009685147786),(1018,128655075270710),(1019,1117021365482406070),(1020,1116992773347090489),(1022,1058448728716075162),(1024,4722803379867624931353),(1027,1094505016411701426),(1029,1085463728873414798),(1030,1094503917571219669),(1031,4543735175809403536546901261418632),(1032,119311374639250),(1033,127558852821167),(1034,70729798237268071574225031),(1035,132506654998704),(1036,1085463728604979342),(1037,1058470171071824010),(1038,1094478076094660755),(1039,8117409653533988520083),(1040,127005405601962),(1041,1058449279075877039),(1049,98416425255046),(1050,8966135548799832473746),(1051,1040432681274695830),(1052,127008761372873),(1054,15637799054),(1055,1040450824424702118),(1056,16242262139),(1057,1099001468609331356),(1060,8523413693231168536719),(1061,132505111306416),(1064,113259361722383),(1065,508960090113040416),(1067,846779545692487814),(1068,846779546095444138),(1069,15905710127),(1070,136355684122812),(1073,8523413693231168536710),(1074,1094503917571063974),(1075,1094503917638443174),(1076,12416573610),(1078,121510397894802),(1080,594269251760900024081905549337),(1081,1085495068646342832),(1084,132506923630768),(1086,136905507045564),(1087,134156526633148),(1088,55616491358518594042486920),(1089,8670987641421523443850),(1090,1058470170803527855),(1091,129205167136943),(1093,508942495779250208),(1095,11745239175),(1096,842269899086774417),(1097,96768768532615),(1098,1040432681274704047),(1099,828762948562706598),(1102,136905506619559),(1104,132506990354608),(1105,106115422945456),(1106,1982587),(1111,128658095595687),(1113,123154966519841),(1114,129207381893308),(1116,1008925627905581208),(1117,123158188392481),(1118,12953264273),(1119,63227824889926),(1120,544988887132012576),(1121,1053944579668443311),(1125,7084252339176946802713),(1127,1121530463808970936),(1129,133046813253654),(1131,130302598029450),(1135,1085496717578084539),(1139,1094478076094898346),(1140,1094477526137757831),(1142,10403111055),(1143,544998782669103126),(1144,106115422945455),(1149,136903225057464),(1154,1040432681274720431),(1155,106115422945447),(1156,16309420143),(1158,4722911471757045719072),(1159,16309346410),(1161,123708011577497),(1168,10469466139),(1170,97318524502158),(1172,936836693155233932),(1173,869298093920878737),(1174,1099011913835569335),(1175,1116988926331936888),(1176,96768768458887),(1177,837770698042949747),(1179,833228057832972320),(1182,1094498968627724434),(1184,752167662586880050),(1185,132506923622576),(1186,1053970418393022639),(1187,549505682912428097),(1188,508942495779258400),(1191,131955220668463),(1193,132506923532405),(1194,136905506914492),(1195,132503634911407),(1197,576527830432407599),(1199,1121529913650503862),(1201,133605428469948),(1202,132506923434160),(1203,4169401045560368422944),(1204,941366133386502310),(1206,824242854582894726),(1207,136905506619569),(1208,100617059180686),(1213,1121524412534620214),(1214,136905372598448),(1216,72541969292404120854429728),(1219,16309141615),(1220,932341341542989959),(1223,72543150055144583219036192),(1224,100617059221646),(1230,130305953226799),(1232,128656685883470),(1233,132505111437488),(1234,128651451351119),(1236,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a111c4150a25 0x44428143e38222 0x10540888644882b 0x1ad425d41d983b2) (w 0x1f7c2fc84150c42 0x140e214837b07c6 0x149448784a10a41 0x10541f185290542)) (q (w 0x88c28183dd03b2 0x241c26e41118222 0xb920ecc11103ba 0xae2111c11103ba) (w 0x76429083cf0dde 0x38a0ecc11103ba 0x4440ee868f0886 0x76437a851c81c7))) (q (q (w 0x227419e83250a4e 0x8b407181410f7a 0x12ec08881dd1146 0x88c09d84dc81c7) (w 0x10a408881dd01c6 0x148422d851c81c7 0x185c36485288223 0x147c3d480bd0a3e)) (q (w 0x147c28083690a36 0xdfc275851f09b6 0x19542ef41d986f6 0xdfc4c341dd9106) (w 0x175c17582368447 0x944380803907fa 0x1874095841d048e 0x3da123c3cb031e)))) (q (q (q (w 0x80a15cc0f301da 0x322172c81b0ca6 0x4400b801d0db6 0x2162008c0a30646) (w 0xcf60ac86010276 0xf8e27781d70aad 0x1a5426d820d0585 0x51c395420d81e6)) (q (w 0xeea20ac12b1026 0x10a61fe83cb0bda 0x268422dc33510a5 0x128601d85070c7e) (w 0x1e1c0ea8839046d 0xcd43a0898e83ab 0x1a7427e44bb8a52 0x153a277c4fb09e6))) (q (q (w 0x12ec27744f38422 0x186425086bf0472 0x6ac111837b06fe 0x1ddc214823689f7) (w 0x8343c381d509f6 0x105402441d58902 0xdec28f837b03aa 0x74c4aa852883ab)) (q (w 0x4c40ea41b98372 0x10f418e86be8263 0xf02098c13103a7 0xbbc18e81b1025e) (w 0x7220eac1d30262 0x29624b812f014a 0x12ec079822d0d29 0x1864310875d09de))))) (q (q (q (q (w 0x5340648033082b 0xeec22183cb028e 0xc640a583c10472 0xdec1bf83bb0782) (w 0x20d4041807d0446 0x10dc0e98131014a 0xf2c2f641d383aa 0x10a63bb823707fa)) (q (w 0x58411c86330829 0x4ec09583b90092 0x74c21484970282 0x88c1bd837f0886) (w 0x20d400384370f0e 0x29609881d5014a 0x4c64d487130125 0x58617781af0879))) (q (q (w 0x1820e9c13b0df5 0x1c4a0eac005000e 0x76a1dcc09100fa 0x1cca0edc0e901be) (w 0x127a20ac58b0c2e 0x162c31084150fa2 0xdfc111837b0a46 0x1056052808b0886)) (q (w 0x2942ba86210f99 0x268a214c37b0446 0x1712240c23707c2 0x10a42c784bb862e) (w 0x148c3d687928853 0x15ca277c51b0a3e 0x10a420a44fb8c32 0x10a62da8528882b)))) (q (q (q (w 0x15042b181d10b29 0x29415084fa8a07 0x176a27dc37b0446 0x154c2a383e309ce) (w 0xf8e07186190b5a 0x15a42c385a310a5 0x38c28f869507c6 0xad42d1838a87c7)) (q (w 0xf8c2c68757089e 0x38c30c851f0d2a 0xdfc0b5852b0a52 0x29411184fb06f6) (w 0xad61bf841502d6 0xad42c784bb07e5 0xc5c34242b5882a 0x13fa1f1c4430b1e))) (q (q (w 0x15142ca85650162 0x31c013811c8163 0x76402488690192 0x19dc10881f70126) (w 0x70c1bd84390922 0xc7c15a81610f0e 0xdc4928754818f 0x1cf201bc20501b6)) (q (w 0xdec02481dd0626 0x87a1f9c37f056a 0xad40b083f30dba 0x13c210fc0c70866) (w 0x15742af856510e2 0x8dc11980f087e7 0x116c29240f187fa 0x146c28f852909d6)))))) (q (q (q (q (q (w 0x8cc106851e8467 0x836108849301e2 0x14a4275879d0a49 0x105628f85210a2a) (w 0x62c09d81450b09 0x146c30b89a4889f 0x89c0a5841510f2 0x834161810b089e)) (q (w 0x76410886090012 0xdec2c5821f0772 0xdfc05287870386 0xc7c1f182b502c2) (w 0x1e7c0638433063a 0xad418f80c70866 0xf8412e82dc818f 0x83620e842107fa))) (q (q (w 0x7dc0f688690091 0x1caa10fc4930e8a 0xdec02480bf0022 0xb9205fc43d056a) (w 0x95411883ff02be 0x2fc20a425d8006 0x1a841f180a506f6 0x8ac0f640bf856a)) (q (w 0x5c36d80bf0092 0xdec106825d0bae 0xf8c1bf80a50f0e 0x121c15a86a1087a) (w 0xdec20a40bf886e 0x1fda0f6c3e3014a 0xdec05181ed02d6 0xf8c15a86a106fe)))) (q (q (q (w 0x58400480bf0646 0x12405541ed856a 0xc8c0f680030c02 0x52c10f8487017e) (w 0x70c1bd8143027a 0x10dc21e83e302c2 0x2fe15a80c70d42 0x6340a2811d0a61)) (q (w 0x180401c8211041e 0x58400441ed8092 0x14408e422b856a 0x844107817b0a62) (w 0x7b419e813b027e 0x124051822b02b2 0x2fc15a878706f6 0x7b610881d88147))) (q (q (w 0x160407883db07fd 0x15fa078c1630406 0x222c29241639116 0x7f415c82dd87e6) (w 0x124c078816b05ca 0x53c1c6851303da 0x70c1bd88a302fa 0x2941f1843d06fe)) (q (w 0x1e1c1dc8321017e 0x3c00980190006 0x31c35080a30156 0x58a078c2b502c2) (w 0x7f415c83f30e86 0x2941bd816b05ca 0x1e1c1dc82b506fe 0xe340e185130302))))) (q (q (q (q (w 0x1284272431d87c6 0x24a407983db893e 0x8dc3308297033e 0xc4c18e841904de) (w 0xdfc3c3822306f6 0x124c05283e30b16 0x21440e3419f8386 0x67c0cc81970c32)) (q (w 0x2941f1837f06f6 0x2ac00780130642 0xad40b086a10146 0x10f428980f1028e) (w 0x28c15a81ed018e 0x67e07f83da801f 0x18dc0c7818d0626 0x4c078800f03ba))) (q (q (w 0xdec05180ab0032 0x162c0b0837f0446 0xf8c15a80c70d42 0x6340cf400f814a) (w 0x9742eb80171262 0xc4c24981dd0b16 0x8dc1eb820c8147 0x28a055c3fd031e)) (q (w 0x7b424980ab0c26 0xdfc11181c306f6 0xf8c15a86a1087a 0x3c19180bf014a) (w 0x13b2051c787018e 0x127a078c4f90cb6 0x4940dc419f8fea 0xe34078819f0a42)))) (q (q (q (w 0x1b9a078c58b0626 0x1e1c17283fb0f32 0x70c24982b506fe 0x89c0cc8414833f) (w 0x144c0f6819f01e2 0x88c0e1837b0146 0xad4350843d0342 0xc8c05f80a507c6)) (q (w 0x1d0a051c0c7001e 0x139428387f503a2 0x3cc0c0849f0ac2 0x7400b870702fa) (w 0x124c055825d0bae 0x1a842c582230386 0x23c418981dd014a 0xc8c1bd80a30092))) (q (q (w 0x31c21e80bf001e 0x1e1c1bf82b507c6 0x98c0088254803b 0x12400e82110262) (w 0x2fc00783230146 0x1e1c1bd80c7086e 0x3e15a837f014a 0x5ec09f8051101d)) (q (w 0x634407401182f2 0x4a4115401d828a 0xc6c00e81790022 0x1e1c1088131041e) (w 0x10dc243821f03ee 0x3c18b843d0d42 0xdec0e182b507c6 0xdec10881d90092))))))) (q (q (q (q (q (q (w 0xcf406d4011856a 0x28e255849e803b 0x15bc2c188530b29 0x47406181cd0146) (w 0x7c19c805507fa 0x1dbc11580230252 0xc94111837b0626 0x162c21f83190636)) (q (w 0x7740e1849307c6 0x1e1c21b813106fe 0x1a8400e820302b2 0x2940b0800f062e) (w 0x184a00ec2b50022 0x134277405583ca 0x4a400f833907fa 0x743d0822b0046))) (q (q (w 0xc6c111837b00aa 0x44249800f0632 0xdfc15a81dd0386 0xffc0c7863c803b) (w 0x77400e83570462 0xad43c3837b06fe 0x44249800f07c6 0x119c058401d8386)) (q (w 0xfcc0b1838d0b16 0x144c024838d0572 0x18c08581d880ab 0xb0c113813d003e) (w 0xb9437381fd00aa 0xc941bf863d07fe 0x10dc21f83190636 0x124c05282b50d42)))) (q (q (q (w 0xc5c21e81c30022 0xd5c13582310772 0xf8c3c3801d0092 0x7a02ac00f06f6) (w 0xb940a886e70cce 0x4ec0c0851307fe 0xb140cc80f080c7 0x8c4135805500c6)) (q (w 0x74024851306ae 0x1a840d080110926 0xc5c18d8319087a 0x88c0e1837b001e) (w 0xad41bf80a50f0e 0x18841e4400f87c6 0x17ec4a385288023 0x243a00ec2a10a32))) (q (q (w 0x15628d85170bee 0x25c43a485910395 0x1c2c00e4063824e 0x70c0bc815b07ce) (w 0x16dc00780630446 0x27c08240a3831a 0x14941e282d6813f 0x145428c85210a52)) (q (w 0x1bbc43c81230446 0xe8c0518141027a 0x6342db8063001e 0x10841f380ea80c7) (w 0x10a44a440a3883e 0x1a7c37940a58a32 0x2ae221870b088a 0x13542928189014a))))) (q (q (q (q (w 0xdec45d81c30a32 0x2ae0e180aa814b 0x1e9a052c0630149 0x2c6093860b0286) (w 0x11fc0e281470511 0x1f3205fc12703c2 0xe8c18982230906 0x170c2ab40c7801e)) (q (w 0x147c05f8519018e 0xe8c052852b0162 0x2282052c37b001e 0x49c367889707ce) (w 0x88c24f40bf831e 0x230449740c78626 0x31c2e08323064a 0x147c1bd88bb0386))) (q (q (w 0xfac0308893002e 0xdfc0bc803902fa 0x31e1d1858b06f6 0x2fc063814110f1) (w 0x18c00780a5031e 0x63c05180ab0566 0x6a2031c00f014a 0x81c1c686df0626)) (q (w 0x12443c83d702ce 0x198a052c06306f6 0x52c0e280c78862 0x3c0e188790282) (w 0x31c3a540a5814a 0x142428c40c78286 0xfe424982070626 0x70c0528181018e)))) (q (q (q (w 0x18c1bd8049001e 0xe3416e40a58156 0x144c00783a30156 0xdec03180490dbe) (w 0x11a429440c7814a 0x147c290852509d6 0x12400783a30156 0xdec06382db014a)) (q (w 0x1322031c0630a26 0x144c0e682db0626 0x1a1c0e484311186 0x4bc0e181d30396) (w 0x1b7c0078063074a 0x1492052c37b0a56 0xb6c248820712ce 0x71428984310a3e))) (q (q (w 0xf2c0a3814b0072 0x2941908749077e 0xdec295812f0dbe 0x3c03183a50386) (w 0xe941ce8054814b 0x1561bf8063001e 0xf3c288831908ed 0x1542898791003a)) (q (w 0x3c03183a50446 0x17c424f4055814a 0xe404f8008818f 0x1b7c0c68385004e) (w 0x4ac1bd88bb0ede 0x3c642985c681d7 0x3c6078835901f9 0x3c430889470b05)))))) (q (q (q (q (q (w 0xc8c19280c70a32 0x5b4177809f076e 0xe140138009029e 0xc4c111837b06fe) (w 0xe425a80eb014a 0x3c03183a50256 0x3c608e8304818f 0x184207ec38b0acd)) (q (w 0x214c31f410586b2 0x3f408283c909ca 0x80207ec11b0626 0x32406f843501d2) (w 0x3f419287070646 0x754128802301e2 0x5f425a80c700c2 0x88c1bd837f0072))) (q (q (w 0x3ac0958055014a 0x31e0078063074a 0x32c06481db0239 0xefc3f183210632) (w 0x31c0a38145031a 0xe94095805506f6 0xf7a063c00f00c6 0x147c18981830e3a)) (q (w 0x6040a387e309e6 0x3ac0958055014a 0x31c0078063074a 0x762064c37f06f6) (w 0x224c191842f0ea2 0xe40be806104a2 0x1540e1837f0192 0x3c03183a50256)))) (q (q (q (w 0x13cc0ec40c9818e 0xe9402a818d070a 0x156063800f00c6 0x154064832501f9) (w 0x88c1bd837f01d6 0x3c03183a5014a 0x146c359890e80ab 0x21a40a8816d018f)) (q (w 0xe74111837f00aa 0x1560078063074a 0xe9428883190a95 0x156007805500c6) (w 0x61428a87ef09d5 0xdec36f851f0a32 0x15402485130a4a 0x1a9202ac37b014a))) (q (q (w 0x8443a880c98862 0x91c02481c303b2 0x18c00783a500aa 0xb4431e40df86f6) (w 0x11142f58453007e 0x37c11181c3003a 0x3c1d280a500aa 0x83c064401d80c6)) (q (w 0x554063403f8cee 0xfc310890f0a2e 0xdfc1d282470a26 0x3c1ce82230386) (w 0x84c2314055803a 0x18e0cc82850efe 0x111c0a583e10ed5 0xa14331887900c6))))) (q (q (q (q (w 0x740cc81c306f6 0xe2c28f406380aa 0x5c19183250c2e 0x10bc41e84b500c2) (w 0xfe433188790bba 0x5cc3f681c306fe 0x28c15986e9117a 0x3c02a837b0092)) (q (w 0x5e00e819900c6 0x1561d288af05e5 0x19e409183b50a41 0xce419182370472) (w 0x123414c842f088e 0xf9c1f584b5008e 0xe7411181c302ba 0xdfc45e82e10dd2))) (q (q (w 0xe8c055858b002e 0x62c0f288a300aa 0x38c007837b0092 0xc7c1314047803a) (w 0x24c19c843b04de 0xbac1fd8487046e 0x75403081b10bba 0x5ec0a0813f0252)) (q (w 0x228c02a804702f2 0x62c37482e1044e 0xdfc02488bd03ca 0x74071800f06f6) (w 0x84c0ec400f802e 0x18e0c58054808f 0x255416180f30465 0x70c1bd837f008e)))) (q (q (q (w 0x3e0078017003a 0x20cc0ae829502fd 0x20dc4828135013a 0x4ac0c7814e802f) (w 0x11e0168530803b 0x28e07986c71175 0x14a2052c18f12f9 0x1a62055c4eb03ae)) (q (w 0x11f2063c5010412 0x17d2064c21111d2 0xb3c15e818710a2 0x28c07f40df8a4a) (w 0x83c10880f68147 0x3a4411816c81d3 0x23b444040eb831a 0x21a444888a50fae))) (q (q (w 0x3cc0b4865f0b92 0x9c15081ef031a 0x3ae15080eb02da 0x3b4100830b09b1) (w 0x3b406b889081db 0x1b7c07b83730ea2 0x63407980e91256 0x7ec46b849281fb)) (q (w 0xe3c1ca886900ee 0x20403d80c50186 0x1de003802701ae 0x1ee411881d0a19) (w 0x1f40fb88690185 0x218c31c40838106 0x5d41f2839d0546 0x54428e851b009a)))))))) (q (q (q (q (q (q (q (w 0x30c10882908187 0x814291862d04ea 0x1dc03d80830ffa 0xdec4478891000e) (w 0x634489837d0a36 0x16439e4077804e 0x314259859b00ea 0x180c27986af103e)) (q (w 0x1e8400280d7011a 0x1dbc44882111046 0x1dc013818d0626 0x14f407980eb01fa) (w 0x16f203bc18d01fa 0x13ac28e806b0666 0xd2c1e6861480f7 0x20e08885f90bde))) (q (q (w 0xe6a046c39d08e1 0x148a061c34b11f6 0xf0c19383af011a 0xdf423b851b0c72) (w 0xacc18681110a42 0x22fc05b8314811b 0xe940fc40b785d2 0x1a0c45f83fb0a4e)) (q (w 0x3ae28e8325068a 0x85c18987b70a4d 0x41603d852881fb 0x79435880470bdd) (w 0x11e1b8836f06e6 0x149c0a8880707e1 0x1b4c0fa81a104e2 0x31c1af82e705d2)))) (q (q (q (w 0xa843a680d10412 0xd8c28085170a32 0xdec1be851d018f 0x121438c40d186e6) (w 0xf0c1d7839d0e6e 0x9431c85210222 0xdc41b783730932 0x14741c783930722)) (q (w 0xdf44c385ef06f6 0x5b4041849e804b 0xdec1be8987004a 0x65401740258626) (w 0x115c24f85fd0a5e 0x146c2f78025114a 0xdec1be80d10a3a 0xe4c1c8837106e6))) (q (q (w 0x180c0b840258626 0x80c04381fe805f 0x1c9c07282008107 0x70405c4087818a) (w 0x21c04a802f0342 0x192429882e3039a 0x3e41898531039a 0xdf428e80c70a32)) (q (w 0xe3c1c9836f06f6 0x17ba012c373004a 0xe4c0238025005a 0xb63ef849e804b) (w 0x83c34082a10bfa 0x17cc2b582c30916 0xe3c1be839101c6 0x190a023c37b0726))))) (q (q (q (q (w 0x17f407e408786f6 0x147428c873d05fe 0xdbc1bd837d010e 0x21e023831306e2) (w 0xbfc05886750a25 0x14a4063837106de 0x9407b8519050e 0xdcc023837b0a3a)) (q (w 0x11c189873d06fa 0xf6430a40c586fa 0x34603d8520818f 0x14a4062873d0932) (w 0xc4c1c780c70bf2 0x146c1bd8025008e 0x9604385ef06fa 0x4bc17880850d0d))) (q (q (w 0x73c01d4047925a 0x5c201dc5610fea 0xc1a017c02f0b62 0xe9c0b54087914a) (w 0xb3c13d40c588ca 0x144c0958260818f 0x1082072c4130b32 0xf2c409818f0a7e)) (q (w 0x3f633e84650a26 0x17e2085c2d904f5 0x1d1c08dc5f3097a 0x49e28b8987121e) (w 0xdf42fe82150c59 0x115c30d4129804a 0x4a4189851d024e 0xdf41bd85190542)))) (q (q (q (w 0x49c088861a824f 0x1464150837b0252 0x46e08d8110824f 0x17f431681e90c51) (w 0x4c608a85888253 0x38c098806b037d 0x69c1bd851d05d2 0x4c41ce84b88263)) (q (w 0x149c1bd851d0236 0x4c607185150a2e 0x1474174811b0685 0xb7c298413f86f6) (w 0x22f40f28913028a 0x4fc1a381150736 0x18e429380e3004a 0xdec28e81270262))) (q (q (w 0xe9c183816b06fa 0xdec28e837d0262 0x145c49081270542 0x4fe16982848263) (w 0x144a0a7c3f90e36 0xf1403d86c70766 0xe641ca856b0a52 0x14541bd851b0a3a)) (q (w 0x1ee292837d01c6 0x1ac4294878b0dc1 0x4541cd8325069e 0x14940198521004a) (w 0xc942de4155829e 0x1ac1be851b0a3a 0x14840a7807b02aa 0x5661bd80e30066)))))) (q (q (q (q (q (w 0x5540ac87c90209 0x146c071837b00f6 0x53c019852106fa 0xfdc031837680f7) (w 0x145c071848d0116 0x8bc00540638a46 0x1b4c09081a506d6 0x7d40d1815702a6)) (q (w 0x145c28e820703e6 0x14541bd811b0542 0x148c13a812901c6 0x2e294837d0a36) (w 0x1f7c0cc83fd0a91 0x46c1be851b0e66 0x94249852306f6 0x18c22184470016))) (q (q (w 0x4c403d852304ea 0x140428d85171242 0x2e093802506fa 0x104031c12b09a1) (w 0x1a0c3e440418746 0x4160cc881680f7 0xbdc19486f50f49 0x12c426384cb06da)) (q (w 0xd741398277095a 0x26404b82e906c2 0x110425e85288243 0xe8411d84270986) (w 0xba437a88bf0a42 0x6842d941278662 0xa0411e83a1085a 0x132c093827306b6)))) (q (q (q (w 0x48406a804f0002 0x146c00580dd0706 0x25c04a82e906fa 0xdec28e84eb0132) (w 0x146c22b88a50e66 0x38c189852706fa 0x144a000c37b0a3a 0x18b4209816b017e)) (q (w 0x18e2027c51b0bfa 0x23bc18a8529097a 0x149c174804f0002 0xdf422b851509d6) (w 0xf22000c37b0a3a 0x46c28a898701c6 0x41bd837d0542 0x13e087861e8003))) (q (q (w 0x166428983a300c5 0x18e2468663133a 0x135c2cc80e50081 0xdf41bd802500c6) (w 0xdf40318447027e 0x1002020c02506f6 0xdf4020806381fa 0x117c008404186f6)) (q (w 0x1c2c1fd807a8023 0x1c6c17f407b804a 0x34426b409787f2 0x6dc008807b0a52) (w 0x4005804f0082 0x44019837b0a3a 0x4005804f0082 0x1942008c37b0a3a))))) (q (q (q (q (w 0x14a42fe862d12a6 0xdf418980d309d6 0x1474000845f004a 0x2c027801106f6) (w 0x16641f388488067 0x1e444ab886902fa 0x34c0a1899d0a26 0x26628e845f027a)) (q (w 0x124c01984490de5 0x117c06940bf804a 0x10041e8846481a3 0xdf405f83a901a2) (w 0x44000837b0a3a 0x2fe0058033009e 0xf4c1e6859901a1 0x26405f823108ea))) (q (q (w 0x1474012837d0926 0x13c008800106f6 0x17f205fc0330016 0x1a0c13340d586fa) (w 0x34406a80c50232 0x14741be80bf090e 0x13c008800106f6 0x31205fc00b0066)) (q (w 0x123404c80d5119e 0xcc0278025017e 0xdec00080110016 0x4402780d306fa) (w 0xdec28e800108be 0x14e4000c5170016 0x46c24f40118016 0x44189837b0542)))) (q (q (q (w 0xa2a020c0410067 0x1f0c3ba8143028a 0x3f41e583f91286 0xdec1be8033018a) (w 0x2c0008109004a 0x52c1df40338082 0x223c06682530133 0x90404782df004e)) (q (w 0xd1c095839b0d46 0x10042cc894f0a26 0x424012837b06fa 0xcc020800b0002) (w 0x4418988a5093e 0xdec28e804108ae 0x8dc0f580c28023 0xd3c1cd8493051e))) (q (q (w 0x112400580010212 0xce00880250922 0xe9a020c4870d09 0x23205fc4710fc2) (w 0xd3c1cd81eb0fc2 0xdf402080bf0802 0x94008834f0736 0x2c01980010212)) (q (w 0xd3c2bc837b0a3a 0xd3c3e480010022 0x17a000c0010022 0x1f842bc84f50b32) (w 0x41bd837d03d6 0x138c23b400b914a 0x7fc3da803503c2 0xf542cc83e88023))))))) (q (q (q (q (q (q (w 0x2294019c477079e 0x1f438440358626 0xd40f081b3000e 0x1a140fe80ed021a) (w 0x144c0ad8086806b 0x1cec1cc8421020e 0x4108802506fa 0xb3c1cd404182a2)) (q (w 0x50c28e8041021a 0x35c04880cf08da 0x124c00880350402 0x8441be837b009e) (w 0x1a1422487c90016 0xc4c01980250002 0x22941bd837d009e 0x22d405d40118f92))) (q (q (w 0xce2248487046e 0x146431c80b70435 0x124c10384eb0a4e 0x137428e806b0066) (w 0xf3c1ec814101de 0x941bd837d0296 0xce07b83130002 0x115c29386390539)) (q (w 0xd417487ba806b 0x1a1421f88a50a4e 0xdec28e837d08ae 0xdec01987bd00d6) (w 0x443e4800b0d0a 0x460f384f48017 0xf22019c6f30801 0x234c03d803b0be6)))) (q (q (q (w 0x1ac10380e90066 0x1234248833b0a3a 0xdec1be846f03c2 0xc940008011004a) (w 0xd61a58345069e 0x7e437784e108b9 0xcda01dc37b0886 0x3bc26e851d00d6)) (q (w 0x1472020c3cf0282 0x3aa027c0ef066e 0xdec1be851d0c72 0x1a0c1fd83a880bf) (w 0xd2c1be805f0e06 0xd41a2803b0082 0xdec0008325069e 0x22943af852680bf))) (q (q (w 0x1c0c1ce851d08ae 0xc941a780410696 0x7dc1f783f480f7 0x25403586f90342) (w 0x1ec1d380ef009e 0x11cc21f805f0926 0x941bd837d0082 0xec1a783250002)) (q (w 0x2c26b8345006a 0x250a005c0010022 0x31407e8011831e 0x104c289837b06fa) (w 0xd61be85fd09ae 0x8e429285a709a9 0x4ac4108147077e 0x7742ef83a7009a))))) (q (q (q (q (w 0x9ba01dc15b0cfe 0xb54015806f072e 0x15dc01a80d28057 0x3ea020c37b0016) (w 0x13e000804101c6 0xb0c289811702dd 0x13c0a88041041e 0xd4000837d0076)) (q (w 0x83c225403b89ae 0x2c000803b0082 0x89c1cc884a8077 0xf2401d81990586) (w 0xdec0058577114a 0x42c07c403b806a 0x83c1e4404181ee 0x15dc45280010076))) (q (q (w 0xd6005803506f6 0x25c1be80fd0791 0x4107837b006a 0x174436285ca8077) (w 0x25c0b6803a809f 0xdec005804f006a 0x13e07e849e8077 0x6ac09785330389)) (q (w 0x14640b6804f0ba2 0x25c020803b074a 0xd4005837b06fa 0xc4c0128211040e) (w 0xee1668001041e 0x1e9a020c4df04a5 0xa2027c12f0132 0x14cc0e280298246)))) (q (q (q (w 0xdf40d58041009e 0x140a020c23106f6 0x17e189821b0e9e 0xc4c01d80410495) (w 0x2c01a8207041e 0x212414140418002 0x16a411f83a30282 0x5b41e4406f8462)) (q (w 0x9c079806f00f7 0x130420980f701f2 0xdec26b837d0a26 0xb3c1cd832500ee) (w 0x17e402080f301f2 0x84401a800b06f6 0x8d401d8001041e 0x1464012848d087e))) (q (q (w 0x1fa2020c001041e 0x1cdc1d280470ba2 0x1041fd84870066 0xdec1be8231046a) (w 0x83c18980350016 0x1e9a019c03b0002 0x16ac05681df0052 0xe8c1f380850d12)) (q (w 0x6ac35d85b3125a 0x1672014c37b06fa 0xe7429285290c72 0x17c28984cf03ba) (w 0xffc014851d06fa 0x83c01d84870066 0x2c01a82070422 0x10ea020c37b0002)))))) (q (q (q (q (q (w 0x5e42eb80cb0fe6 0x56c318888f10d2 0x6040c28513004e 0x1ac429284290432) (w 0x10407980f701f2 0x2c24383ff0052 0xc4c1088207006a 0xcc01d8001041e)) (q (w 0x3dc06380f88053 0x2c2fc87e88083 0xec1be840106f6 0x11e000820f0626) (w 0x540a5802b00d1 0x17c36c88e909be 0x16ac02587fd0a26 0x14ca00ac37d0006))) (q (q (w 0xac33d405f8626 0x17c3d38141043a 0x16cc124804b00ce 0xc4c1bd837d0162) (w 0x5412c83130c1a 0xda00ac37d06f6 0x26040ad85df03aa 0xe8c2188015018e)) (q (w 0x10411b80470e32 0xa4246871b087e 0x81c01a800b06fa 0x83c18980250422) (w 0x1464019803b0002 0x122200ac001041e 0x1d02014c001032e 0x89c0a588730fbe)))) (q (q (q (w 0xeec034402b8a52 0xfc28980f3022a 0x6640c5813b0452 0x5b40158143028e) (w 0x111c21f800b06fa 0xd400a84910052 0x18c28a80250002 0xae071837b06fa)) (q (w 0x3cc08a890f00d1 0x237c11285130586 0xdf4014802b07ba 0x54248843f0016) (w 0xa60128001006a 0x73421482570f95 0xba015c5251116 0x104015402f8356))) (q (q (w 0x49406f84a88067 0xac28a852101e6 0x144c294890f0a4a 0xf741fc815f02b6) (w 0x124422380290a32 0x2c01a80150926 0x1f2a015c0250002 0xcc01581ab099a)) (q (w 0x57c0ad83e70a26 0x1244223800b06f6 0xa428c8001006a 0x5424983fb07f2) (w 0x10c4172402b804a 0x41be802b03fe 0xd401280150922 0xdec2e8807a804b))))) (q (q (q (q (w 0xa4012837d00c6 0x22005c37b0016 0x50c4494029911e 0x123c01780c908fa) (w 0x9400581ab0b66 0x60008035002a 0x2e294833309d5 0x258a00ac1e30e71)) (q (w 0x3d4285402586ea 0xbe19583108057 0x2292019c5d70ff9 0x106c11b4035801e) (w 0xcb43944037901a 0xfe07185188077 0x2302020c0e30dbd 0xdf416d40478656))) (q (q (w 0x5240e4404b81c6 0x38c36a405f803e 0x19e07188ba80c7 0x93c3ec804f0751) (w 0x135405585a0809f 0x38c18985130092 0x4b41be8067007e 0x1ca40c7852480d3)) (q (w 0x934474857109aa 0x38c189875b012a 0x4cc0be89910302 0x1bc05086f680df) (w 0xfc096806900ba 0x1492033c37d00ce 0x1482034c49f080e 0xc4c452806f92b6)))) (q (q (q (w 0x1ca03dc5cb01c6 0x36c07080e70286 0xac41f5868911ce 0x23a402b80050006) (w 0xe2c0b1407d89be 0xe9403e82b30596 0x73449e8041049a 0x23a40d5837d0092)) (q (w 0x1401f80e30626 0x144a03ec51300ce 0x164a03dc07d00f6 0x15dc13e8721067e) (w 0x13c1268865114a 0xa7c02f809506fa 0x144c03d8139049e 0x25c40338057007e))) (q (q (w 0x4b4027c06700ae 0x50c37781ac80af 0x4cc0be8057028e 0x19e024805f80ba) (w 0x15c150805f00c5 0x1ee1e387da80c7 0x20541cf407d8a4a 0xf340a5837d0e72)) (q (w 0x1ec1bf80570fb6 0x93c09c88650006 0x4e423581c4810f 0xfc49b80870fb2) (w 0x19c020805f0a26 0x1061be807d06fe 0x115c02f80690a25 0x15c15080410a3a))))))))) (q (q (q (q (q (q (q (q (w 0x38c189807b06fe 0x19e00287aa8083 0x38c18980ef00dd 0x144c02b82a10082) (w 0xdfc0f0810300be 0xdfc088806280bf 0xa12020c05f0082 0xdfc027405f854a)) (q (w 0x1a5a027c0410542 0x1a8449e8063810a 0x2042d840698356 0x14a405586a680df) (w 0x144c02586df0886 0x1f2c3fe809d040e 0x38c496806f0d2e 0x18c0d5816d06fa))) (q (q (w 0x1a5c0bb82ba8097 0x2294027804b0012 0x16c392404b8542 0x16e13683be809f) (w 0x149a031c0a100cd 0xcd420b4067801e 0x6400985ba80df 0x1f60a387dc80f7)) (q (w 0x1082040c18f1129 0xd9c25f4087928a 0xb0427b408d86ca 0x13fc3f684fc8123) (w 0x188a04bc4a3094e 0x83430e84650c72 0x108443982b3057e 0x147405784470296)))) (q (q (q (w 0x7f40268227001e 0x136107882310b2 0x38c2e886250059 0x1340b6822703ce) (w 0xb6007820f1046 0xb430381a10171 0x89c0f385d1039a 0x3c071806b041e)) (q (w 0x83c113813d02fa 0x62c107822703ca 0xb60008380801f 0x52c09e89690841) (w 0x56c225820f044e 0x62c07184230f6a 0x3e016820f001e 0x1354275803b0a49))) (q (q (w 0xec000851e8077 0x1fb410782c301e6 0xee21181970a3a 0x145429484a50a41) (w 0xec007851309d6 0x1502026c0e30a3a 0x145204cc4fd0136 0x191c35240a181c6)) (q (w 0x2ba05bc943015f 0x1c41de40af839a 0x219c3da885d07ce 0x89c09e814b015e) (w 0x1ac071820f032e 0x3c28e8117049a 0x134071803b0ba2 0x73405b40718142))))) (q (q (q (q (w 0x3c1078199044e 0x13405080e30ba2 0x16fc08240af8076 0x2bc04d84f7012e) (w 0x13401d851d049a 0x13600080f30142 0x14a428f85af1181 0x1ca42698386812f)) (q (w 0x1c407980968137 0x13401d8001049a 0x8a201dc20f0586 0x3c10781e50ab2) (w 0x1fb430b400f8076 0x10f4293403b8626 0x1b04000803a809b 0x178c293403b8002))) (q (q (w 0x25e01d849e80e3 0x332050c0010edd 0x24427840af8296 0x136c27480fe8123) (w 0x63444a40b78706 0x2ee29b80488173 0x149a05fc03b0e81 0x10dc29340c38872)) (q (w 0x31e21d8526818b 0x149a064c3a30a4d 0x10941d440cf8bae 0x34e01d838a81a3) (w 0x149a06ac03b070d 0x111c29340d78886 0x37e21282f481bb 0x149a070c03b0711)))) (q (q (q (w 0xec10d40e5835e 0x3a621283a681cf 0x149a075c6870a4d 0xc0c29340ed8e62) (w 0x3de01d832e81eb 0x149a07cc81d0a4d 0x21f429340fb8f4e 0x40e377852681fb)) (q (w 0x149a082c9550a4d 0x257c2934107927a 0x42e48485268213 0x149a086c03b0495) (w 0x10942bb410f8b3e 0x3be21280ee8223 0x1ada045c08b0a4d 0x169429341158076))) (q (q (w 0x46644e8526822f 0x149a08dc4250d79 0xc4293411f823e 0x4860fc85268063) (w 0x2432091c03b1001 0x109445241258076 0xf601e8526824f 0xfd2094c4251081)) (q (w 0x13cc293412d884a 0x4c63e48526825f 0x149a058c0b10a4d 0xdc2934025804a) (w 0x18e2128062806f 0x149a019c0330a4d 0xec04d406980d2 0x26e4b785268077)))))) (q (q (q (q (q (w 0x4b629084550259 0x144a099c127012d 0xda40924139881a 0x153428280d4827f) (w 0x53e18480968293 0x20620a8c32501a5 0x20fa0a9c0490176 0x404015415584be)) (q (w 0xac465855c8057 0x136c28f402b8122 0x24c03f804c8123 0x32026c30b1352) (w 0x10c004400d85d2 0x860ca802100e6 0x16e4382815b01a1 0x22ec029800880ff))) (q (q (w 0x18ec020800a80a7 0x17e4188400b8012 0x924056800b0082 0x21428e82e7012a) (w 0x14a42fc802e8017 0x2c376851f0a3a 0xdf440882f105fa 0xdfc04282e7012a)) (q (w 0x14a4055806e8017 0x106204857a805f 0x1be16481130735 0x24e158837d0c81) (w 0x262403d83eb0115 0x24c13f80010092 0x6c00c800300ca 0x37c00580b30026)))) (q (q (q (w 0x21417882fd046a 0x1240c788928007 0x2cc032800306fa 0x122001c0850016) (w 0x21b4001806f111e 0x21405980651022 0x39a001c37f0016 0x40c0e681eb0056)) (q (w 0x15741038211079e 0xefc09b812e8017 0x8dc12f80970272 0xc04149884308ba) (w 0x3c005810501fa 0x147422f857d01ae 0x2e08484e50a76 0x144c09c84110ab5))) (q (q (w 0x2ac03180168027 0x73423085190b6a 0x14a419281308033 0x147c2d7804701a6) (w 0x3c150401b8a3a 0x18e03b88b28057 0x5f2037c0c90ad9 0x47c06d4077831e)) (q (w 0x1de095807680f7 0x8b2042c0670701 0x24e07981e70136 0x24c04ac0010dbd) (w 0x2ec02980608127 0x12401c817d1126 0x33406580790002 0x181423b814d028e))))) (q (q (q (q (w 0x7ac07980670ad6 0xb1c03a40398126 0x28c0c6802700b2 0xd3c02480f3010a) (w 0xe604980390692 0x1240f5883d0205 0xaac052801a80a7 0x19c01c80530176)) (q (w 0x6e0008049010a 0xbe403881a10d31 0xf64103814906aa 0x26c4518213064a) (w 0x4c406b8103036a 0x6c00081e70072 0x1174081405380ce 0x34c0054061822e))) (q (q (w 0xa9c34980050362 0x1d9c03881f10566 0x5541aa830105f2 0xc9401c8497077e) (w 0x78406b81311172 0x4030813d0296 0x482005c0670036 0xe92030c06701ea)) (q (w 0x2e09880610016 0x157427883df0929 0x25c150875101ce 0x21a428e8309021e) (w 0x14c01c81cd03c2 0x22e406b8037058a 0xf9c033801b0002 0x81c030800b0d1a)))) (q (q (q (w 0x1d60988301020a 0x1d3c27e81cf12f5 0xe415087c10a32 0xc04082820700a6) (w 0x5e4289810300e2 0xb1401880750232 0x19c00d80011172 0x2c030868d07ce)) (q (w 0x149203cc13105f2 0x1e40a782db0e9e 0x4640bc8513021e 0x4141f3820700ea) (w 0x14c01c83010d1a 0xb1401b803100c2 0x6c00088b90016 0x6f2018c13100ce))) (q (q (w 0x18632c85410132 0x6ec17381a100e1 0x222c1bc85350622 0x19c184851d00c2) (w 0x1c6085809680c3 0x18428988870542 0x40c0e681e10612 0xdc018835504d2)) (q (w 0xc9445c800b058a 0x6c01c80670262 0x772005c0530002 0x6e44285df055a) (w 0x19ba018c14109b9 0x17ec327403788a2 0x14e2fe80968073 0x8b2030c0ef012d))))))) (q (q (q (q (q (q (w 0x1552033c1931096 0x5f402c85fd0426 0x4ac31440758322 0x1494165806680f3) (w 0x1e409585210806 0x1b7c07f809100ea 0x19e05a838301e6 0x1494165819d12c9)) (q (w 0x1b7c07f85230a36 0x101c2098139016a 0x19e1c180670a26 0xe0c07f80f30aa1) (w 0x1e607986c680eb 0x101c289838301fe 0xe0c45d80750a4a 0xb14057887880eb))) (q (q (w 0x9c3568045011e 0x3cc34a83831176 0x9c0228481031e 0x63c45d86950d5a) (w 0x1352022c38301e6 0x38415b87ad0336 0xdec28f837f0a36 0x50c09d8932811f)) (q (w 0x140412180918422 0x4b2049c51f06d2 0x241df81a10f46 0x2a419081c51266) (w 0x74c09d8147014e 0x10fc1bd837f010a 0xda428080910922 0xd8c1bf80850a3e)))) (q (q (q (w 0x23e0a1837b011e 0x5140a3801d0a25 0x18a42fe84130286 0x2140478459012e) (w 0xdec1bf851b006a 0x18b44a185fc803b 0x54428f408f8c52 0xc42e2409186f6)) (q (w 0x7843d6809108ee 0xdec28f837f0442 0x14a422689468063 0xd41bf80850062) (w 0x116404b403186f6 0x7404780310123 0xdfc1bd8085006a 0x21407180908063))) (q (q (w 0x18a44a1862c811f 0x38c22c8053011e 0xdfc04280310a32 0x7600e837b006a) (w 0x25a018c44d012d 0xa445d40538416 0x9c03640298092 0x1dbc45d804300a2)) (q (w 0x12400e88bb031a 0x7407986c706f6 0x122028c37b0092 0x9c04f406d80f2) (w 0x22ec3b780510052 0x9e00e837b00da 0x102c29280450a45 0x1b4018851b080a))))) (q (q (q (q (w 0x189c0248085006a 0xa61bf837b003a 0x9c01481eb0a51 0x13ac03380be804f) (w 0x2dc07185150a52 0x7431380270dbe 0x3c00ec37b006a 0x13ac196851c804f)) (q (w 0x741c04029803a 0xa6014851e8063 0xd600e81110265 0x25a014c0010051) (w 0x251c28c404588a2 0x1e600e851c80a3 0x48c1fc82b30c99 0x24601487e4811f))) (q (q (w 0x24e1fc80931285 0x24c068865d0781 0xba4092830f0472 0x17941fc83508127) (w 0xe0404980e90d22 0x14940718519003a 0x126c28c802f03ae 0x74088852901c6)) (q (w 0xbe014803500f2 0x17fa048c09100f1 0x148c32e81390f72 0x24e00e805703de) (w 0x242017c02f0a3d 0x26600e809180d6 0x24204dc00f0a31 0x147a017c01d005e)))) (q (q (q (w 0xbe01a802f00ce 0x742fc80510a51 0x38c01780850096 0x4c3c88080806b) (w 0x127420b877b0a4a 0x12e24d81d70052 0x1a44028c1d7011d 0x105c00e851d0a4a)) (q (w 0x12c24d81d7093a 0xd4294803f0052 0x81c01e403f805e 0x15c02880930e6a) (w 0x21428e810b003a 0x38c01f8519003a 0x147c01780350a52 0x25a01ac0e30dbe))) (q (q (w 0x7428e85cf0542 0x324325403d806a 0x21e4155883c807f 0xeb4257404b92ca) (w 0x14543bd8521006e 0xbc294801d0a3a 0x1a4201bc03d006a 0x8e431280130c3a)) (q (w 0x7428e8515098a 0xdc01e8035005e 0x8e401f84148027 0x14a428a8051098a) (w 0x7428e802f00d6 0x25a01bc0350ff2 0x11201ec5cf0a0e 0x7428e803d02da)))))) (q (q (q (q (q (w 0x30201ec037006a 0x4dc127801f00b6 0x844097802500ba 0x216c289401f8a02) (w 0xacc085864d003e 0x354348836901a6 0xa404280650a52 0x1fe4009801d005e)) (q (w 0x7e01e8037006a 0x7c009801d0135 0xac36f40138a3e 0xd428e85cf012e) (w 0x147c0098067003a 0x177a009c4eb0002 0xb200fc885055a 0x12dc0464025803a))) (q (q (w 0x34c45f825b001a 0xa6c1be851f01aa 0xeac28e85e7004a 0x182006c029003a) (w 0x100c05e4025803a 0x3423d8521004a 0x254009800b0026 0x2c0718098801b)) (q (w 0x25a006c00d0026 0x32009c01d0bce 0x49c00940298fc2 0xae02c89708027) (w 0x1f424683e71041 0x22fc2138239087e 0x1e8442b402d873a 0x145c2e4807f0422)))) (q (q (q (w 0x44292402f82d2 0xbc0f78019082e 0x12406a83690a02 0x4c24e849b001a) (w 0x147419580310a32 0x1892008c51f003a 0x14a400880d10552 0xc4009800d0092)) (q (w 0x78c00a80168023 0xa40084015801a 0xfec01683ec802f 0x1ebc06a827906c6) (w 0x340248017064a 0x147c009849d0936 0x7428e803105d2 0xf1c23c40178022))) (q (q (w 0x5c06886250682 0x74018851d0022 0x17841a640118026 0xb2c0a9850f1016) (w 0x12402c801d032a 0x25041764017801a 0x14540d384b9073a 0x18c28b85290056)) (q (w 0x3402480590a32 0x4428e80311176 0x12e428e4019803a 0x5600a8515003a) (w 0x6400a839d0d15 0x146403185170062 0x56008800d0092 0x5ec039804302c9))))) (q (q (q (q (w 0x18b40ca82cb00b2 0x146403180150c4a 0x44079876f1176 0x4600680490026) (w 0x3a4018805f0bc9 0xcac29440138022 0x340ef811a802b 0x105c2924019803e)) (q (w 0x54014c5190852 0x1e4093801d01de 0x3a401880130032 0x5600680490022) (w 0x74077852d012d 0x10fc342402b824e 0x3bc28a81a70856 0xba400c8127003a))) (q (q (w 0x44074803100f2 0x1eba00cc00d0092 0x4c01580190d72 0x3400880e90062) (w 0xc400f851f002a 0x44074800d0092 0x7400880608027 0x21a00ac0130252)) (q (w 0x1a4400a4019831e 0x1482009c0130022 0x56291801101ee 0xb2c010800702c9) (w 0x92003c00d1016 0x149200fc011024e 0x103c201851b002e 0x4400f80750a42)))) (q (q (q (w 0x19a200ac0150026 0x7c020866b0806 0x4c00a857b1176 0x32008c0010022) (w 0xbec280401380da 0x147428f86e90a2e 0x34024801d0022 0x400e8011001e)) (q (w 0x340ef8080801f 0x1b64361896c8023 0x187200ac00d0dee 0xafa00fc077055e) (w 0x15400c808b01ba 0x66007818f0096 0x340248017000d 0x2e42d78046800f))) (q (q (w 0x34024801103be 0x14a428f801d0a3a 0x4400f80288023 0x3c042800d0092) (w 0x14a419585f90542 0x4628f801d0a3a 0x5400bc10b0229 0x3c15085290a42)) (q (w 0x4429080170032 0x3c042800d0092 0x1c2008c5290542 0x28445d80bb000e) (w 0x342fc801101e6 0xa840078085003a 0x1402003c00f0016 0x147c3748529027e)))))))) (q (q (q (q (w 0x7428e800d0092 0x3c00580070026 0x1b6c04e828c800f 0x4d402b80fb01d6) (w 0x46007800d003a 0x124007801f0109 0x2ec3384013801a 0x560068049003a)) (q (w 0x214008806f0071 0x4c0068049000e 0xcac01d4011801e 0x54008863f0a0e) (w 0x1bc00e851d0256 0x4c0068049000e 0xec2008c00f0142 0x44097824f00fa))) (q (q (w 0x34024800f010a 0x3c0054011800e 0x2c41d240118022 0x4e007801d00d2) (w 0x183c0448487018d 0x20c0048033019e 0x56c2ef805d055a 0x56027800f074a)) (q (w 0x30c15f84870d01 0x2407280f901da 0x3c027818f0762 0x9fc1328244802f) (w 0x3343e980f506a6 0x3c400180c5009a 0x223c0118143023a 0x7400483b100ba)))) (q (q (q (w 0x3c003801b010a 0x432001c00d0092 0x5c00180f9040e 0x4c027801500f6) (w 0x3c04280a10a32 0x44003800d0092 0xca001c00f0016 0xe942ef805d01b2)) (q (w 0x18fc33985068027 0x21fc21f80530b2e 0x7dc2e6801d0a3a 0xec402e818f0cda) (w 0x2c00e81070012 0x21402780130036 0x3c00380110006 0x4ba004c00d0092))) (q (w 0xc0078009000a 0x147c0068049000e 0x8007004e 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h79 h84 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1496 u95 95) u125 125),(R u63 Z2808 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R u34 Z1910 34),(R u63 Z3139 63),(R u65 Z443 65)⟩,⟨Z796,(R u98 Z2154 98),(R (R Z3940 u15 15) u79 79),Z796⟩,⟨Z1182,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4138,Z1182⟩⟩,⟨⟨Z172,(R Z1632 u160 160),(R (R Z2910 u119 119) u128 128),Z172⟩,⟨Z546,(R (R Z1983 u47 47) u167 167),(R u63 Z3269 63),Z546⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R u111 Z2214 111),(R (R Z3975 u15 15) u79 79),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1235,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R Z1769 u33 33),Z2968,(R u65 Z239 65)⟩,⟨Z610,Z2041,Z3639,Z610⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2258,Z4046,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1370,(R (R Z2646 u119 119) u123 123),Z1370,Z1370⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1828 98),Z3071,(R Z348 u79 79)⟩,⟨Z700,Z2061,Z3913,Z700⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R u45 Z2302 45) u47 47) u173 173),Z4074,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1429 84),(R Z2722 u181 181),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1503,(R u63 Z2817 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),(R u98 Z1937 98),(R u126 Z3222 126),(R u65 Z450 65)⟩,⟨Z816,(R u98 Z2161 98),Z3949,Z816⟩,⟨Z1202,(R (R Z2459 u47 47) u176 176),Z4155,Z1202⟩⟩,⟨⟨Z185,(R (R Z1655 u95 95) u128 128),(R Z2934 u185 185),Z185⟩,⟨Z558,Z1991,(R u63 Z3273 63),Z558⟩,⟨(R u84 Z949 84),Z2227,(R (R Z3979 u15 15) u79 79),(R u84 Z949 84)⟩,⟨Z1273,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1273,Z1273⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1781,(R u126 Z3003 126),(R (R Z296 u66 66) u86 86)⟩,⟨Z615,Z2046,Z3756,Z615⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2265,Z4053,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2679,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u136 136),(R u98 Z1839 98),(R Z3096 u188 188),(R Z378 u136 136)⟩,⟨Z709,(R u45 Z2076 45),Z3918,Z709⟩,⟨Z1129,(R u45 Z2333 45),Z4108,Z1129⟩,⟨Z1439,Z2736,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 Z1536 126),(R u63 Z2824 63),(R u65 Z118 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1944 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R (R Z509 u66 66) u90 90)⟩,⟨Z820,(R (R Z2193 u47 47) u171 171),Z3959,Z820⟩,⟨Z1216,(R u111 Z2463 111),Z4160,Z1216⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1735 98),Z2947,(R u65 Z225 65)⟩,⟨(R Z563 u79 79),(R Z2007 u119 119),Z3325,(R Z563 u79 79)⟩,⟨(R u84 Z953 84),Z2232,Z4029,(R u84 Z953 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2616 u179 179),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z329,Z1792,(R u63 Z3024 63),Z329⟩,⟨(R u45 Z628 45),Z2053,Z3895,(R u45 Z628 45)⟩,⟨Z1023,Z2269,Z4060,Z1023⟩,⟨Z1401,(R u84 Z2683 84),Z1401,Z1401⟩⟩,⟨⟨Z402,Z1852,(R (R Z3118 u123 123) u128 128),Z402⟩,⟨Z723,(R (R Z2112 u97 97) u109 109),Z3925,Z723⟩,⟨(R (R Z1154 u31 31) u151 151),(R u126 Z2369 126),Z4115,(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1469 u31 31) u157 157),(R (R Z2750 u119 119) u125 125),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1628 u31 31) u160 160),Z2901,(R u65 Z128 65)⟩,⟨Z521,Z1955,(R u63 Z3237 63),Z521⟩,⟨(R Z825 u79 79),(R u111 Z2201 111),(R (R Z3966 u15 15) u79 79),(R Z825 u79 79)⟩,⟨(R u84 Z1226 84),(R u111 Z2470 111),(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u65 Z232 65),Z1746,(R (R Z2960 u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z585,Z2021,Z3495,Z585⟩,⟨Z963,Z2253,Z4039,Z963⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2641 u119 119) u123 123),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z336,(R Z1798 u97 97),(R u63 Z3031 63),Z336⟩,⟨Z652,Z2057,Z3902,Z652⟩,⟨Z1063,(R u45 Z2284 45),Z4067,Z1063⟩,⟨(R u84 Z1425 84),(R u84 Z2693 84),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u65 Z434 65),Z1881,(R u63 Z3135 63),(R u65 Z434 65)⟩,⟨Z791,(R u98 Z2145 98),Z3934,Z791⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2377 u109 109),Z4122,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1479,(R u126 Z2781 126),Z1479,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1497 u95 95) u125 125),(R u63 Z2811 63),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R u34 Z1916 34),(R u63 (R u45 Z3140 45) 63),(R u65 Z446 65)⟩,⟨Z797,(R u98 Z2157 98),Z3944,Z797⟩,⟨Z1190,Z2435,Z4139,Z1190⟩⟩,⟨⟨(R u84 Z175 84),Z1646,(R Z2911 u128 128),(R u84 Z175 84)⟩,⟨Z547,(R (R Z1984 u47 47) u167 167),(R u63 Z3270 63),Z547⟩,⟨Z917,(R Z2220 u123 123),(R (R Z3976 u15 15) u79 79),Z917⟩,⟨Z1236,Z2525,Z1236,Z1236⟩⟩,⟨⟨Z275,Z1778,(R u126 Z2992 126),Z275⟩,⟨Z612,Z2042,Z3641,Z612⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2259,Z4047,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1381,Z2647,Z1381,Z1381⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1829 98),(R Z3092 u188 188),(R Z350 u79 79)⟩,⟨Z701,Z2062,Z3914,Z701⟩,⟨(R (R Z1072 u81 81) u86 86),Z2329,Z4075,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1430,(R Z2724 u181 181),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1525 u62 62),(R u63 Z2820 63),(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R u98 Z1938 98),(R u126 Z3223 126),(R u65 Z452 65)⟩,⟨Z817,(R u98 Z2163 98),Z3952,Z817⟩,⟨(R u84 Z1213 84),(R (R Z2460 u47 47) u176 176),Z4156,(R u84 Z1213 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1656 u95 95) u128 128),(R Z2935 u185 185),(R u84 Z186 84)⟩,⟨(R Z559 u79 79),(R u111 Z1993 111),(R u63 Z3274 63),(R Z559 u79 79)⟩,⟨(R u84 Z950 84),Z2229,Z4018,(R u84 Z950 84)⟩,⟨Z1274,Z2594,Z1274,Z1274⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1782,(R (R Z3015 u90 90) u114 114),(R (R Z298 u66 66) u86 86)⟩,⟨Z616,Z2047,Z3773,Z616⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2266,Z4054,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u84 Z2680 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z388,(R u98 Z1840 98),Z3111,Z388⟩,⟨Z713,Z2093,(R (R Z3919 u15 15) u79 79),Z713⟩,⟨Z1136,(R u45 Z2338 45),Z4109,Z1136⟩,⟨(R u84 Z1440 84),Z2745,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z1542 126),(R u63 Z2826 63),(R u65 Z125 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1948 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R (R Z510 u66 66) u90 90)⟩,⟨Z821,(R (R Z2195 u47 47) u171 171),(R (R Z3963 u15 15) u79 79),Z821⟩,⟨Z1217,(R u111 Z2465 111),Z4162,Z1217⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),Z2948,(R u65 Z226 65)⟩,⟨(R Z564 u79 79),Z2011,Z3327,(R Z564 u79 79)⟩,⟨Z960,Z2233,Z4030,Z960⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2619 u179 179),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z330,(R Z1794 u97 97),(R u63 Z3025 63),Z330⟩,⟨(R u45 Z637 45),Z2054,Z3896,(R u45 Z637 45)⟩,⟨Z1032,Z2270,Z4061,Z1032⟩,⟨Z1404,Z2690,Z1404,Z1404⟩⟩,⟨⟨Z403,(R u45 Z1854 45),(R (R Z3119 u123 123) u128 128),Z403⟩,⟨Z777,(R (R Z2115 u97 97) u109 109),Z3928,Z777⟩,⟨(R (R Z1155 u31 31) u151 151),(R u126 Z2371 126),Z4118,(R (R Z1155 u31 31) u151 151)⟩,⟨(R (R Z1470 u31 31) u157 157),(R Z2751 u125 125),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1629 u31 31) u160 160),(R (R Z2906 u119 119) u128 128),(R u65 Z129 65)⟩,⟨Z522,Z1958,(R u63 Z3238 63),Z522⟩,⟨(R Z826 u79 79),(R u111 Z2203 111),(R (R Z3969 u15 15) u79 79),(R Z826 u79 79)⟩,⟨(R u84 Z1227 84),(R Z2487 u128 128),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1751,(R (R Z2961 u123 123) u125 125),(R u65 Z233 65)⟩,⟨Z596,Z2031,Z3602,Z596⟩,⟨(R u84 (R u82 Z997 82) 84),Z2254,Z4041,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1364 u31 31) u155 155),(R (R Z2642 u119 119) u123 123),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z342,(R u34 Z1800 34),(R u63 Z3035 63),Z342⟩,⟨(R (R Z666 u79 79) u109 109),Z2058,Z3903,(R (R Z666 u79 79) u109 109)⟩,⟨Z1064,(R (R (R u45 Z2297 45) u47 47) u173 173),Z4068,Z1064⟩,⟨Z1426,(R Z2694 u114 114),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z437 65),Z1894,(R u63 (R u45 Z3136 45) 63),(R u65 Z437 65)⟩,⟨Z792,(R u98 Z2148 98),Z3935,Z792⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u111 Z2414 111) 127),Z4135,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1481,(R u126 Z2787 126),Z1481,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1499 u95 95) u125 125),(R u63 Z2814 63),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u98 Z1932 98),(R u126 Z3220 126),(R u65 Z447 65)⟩,⟨Z814,(R u98 Z2158 98),Z3945,Z814⟩,⟨Z1191,(R (R Z2456 u47 47) u176 176),Z4153,Z1191⟩⟩,⟨⟨(R u84 Z177 84),Z1649,Z2912,(R u84 Z177 84)⟩,⟨Z548,(R u111 Z1986 111),(R u63 Z3271 63),Z548⟩,⟨Z935,Z2223,(R (R Z3977 u15 15) u79 79),Z935⟩,⟨Z1247,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1247,Z1247⟩⟩,⟨⟨Z288,Z1779,Z2994,Z288⟩,⟨Z613,Z2043,Z3642,Z613⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2261,Z4048,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2652,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1836 98),(R Z3093 u188 188),(R Z351 u79 79)⟩,⟨Z704,Z2063,Z3915,Z704⟩,⟨(R (R Z1074 u81 81) u86 86),(R u45 Z2330 45),Z4077,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u84 Z1437 84),(R Z2726 u181 181),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1529,(R u63 Z2821 63),(R u1 Z103 1)⟩,⟨Z486,(R u98 Z1942 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z486⟩,⟨Z818,Z2170,Z3957,Z818⟩,⟨(R u84 Z1214 84),(R Z2461 u176 176),Z4158,(R u84 Z1214 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1657 u95 95) u128 128),(R Z2938 u185 185),(R u84 Z187 84)⟩,⟨(R Z560 u79 79),(R u111 Z1999 111),Z3317,(R Z560 u79 79)⟩,⟨(R u84 Z951 84),Z2230,Z4019,(R u84 Z951 84)⟩,⟨Z1277,Z2613,Z1277,Z1277⟩⟩,⟨⟨Z300,Z1789,(R u63 Z3019 63),Z300⟩,⟨Z617,Z2051,Z3823,Z617⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2267,Z4056,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1394,Z2681,Z1394,Z1394⟩⟩,⟨⟨Z400,(R u98 Z1841 98),Z3112,Z400⟩,⟨Z720,Z2100,Z3923,Z720⟩,⟨(R (R Z1151 u31 31) u151 151),(R Z2355 u62 62),Z4110,(R (R Z1151 u31 31) u151 151)⟩,⟨(R Z1443 u90 90),(R (R Z2747 u119 119) u125 125),(R Z1443 u90 90),(R Z1443 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1547 u86 86) u90 90),Z2859,(R u65 Z126 65)⟩,⟨Z512,(R u98 Z1949 98),(R u63 Z3232 63),Z512⟩,⟨Z822,(R (R Z2196 u47 47) u171 171),(R (R Z3964 u15 15) u79 79),Z822⟩,⟨Z1218,(R u111 Z2466 111),Z4163,Z1218⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1739 98),Z2958,(R u65 Z227 65)⟩,⟨Z565,Z2019,Z3488,Z565⟩,⟨Z961,Z2242,Z4035,Z961⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2620 u179 179),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z332,(R Z1795 u97 97),(R u63 Z3029 63),Z332⟩,⟨(R u45 Z638 45),Z2055,(R (R Z3897 u15 15) u79 79),(R u45 Z638 45)⟩,⟨Z1038,Z2271,Z4062,Z1038⟩,⟨Z1407,(R u84 Z2691 84),Z1407,Z1407⟩⟩,⟨⟨Z404,(R u45 Z1866 45),(R (R Z3120 u123 123) u128 128),Z404⟩,⟨Z789,(R (R Z2116 u97 97) u109 109),Z3929,Z789⟩,⟨Z1167,(R u126 Z2374 126),Z4120,Z1167⟩,⟨(R (R Z1471 u31 31) u157 157),(R (R Z2752 u119 119) u125 125),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1630 u31 31) u160 160),(R (R Z2907 u119 119) u128 128),(R u65 Z130 65)⟩,⟨Z541,(R (R Z1979 u47 47) u167 167),(R u63 Z3241 63),Z541⟩,⟨(R Z827 u79 79),(R u111 Z2207 111),(R (R Z3970 u15 15) u79 79),(R Z827 u79 79)⟩,⟨Z1228,Z2488,Z1228,Z1228⟩⟩,⟨⟨(R u65 Z237 65),Z1763,(R (R Z2964 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z598,Z2039,Z3613,Z598⟩,⟨(R u84 (R u82 Z998 82) 84),Z2255,Z4044,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R Z2643 u119 119),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨Z345,(R u98 Z1826 98),(R u63 Z3036 63),Z345⟩,⟨Z671,Z2059,Z3906,Z671⟩,⟨Z1065,(R (R (R u45 Z2299 45) u47 47) u173 173),Z4070,Z1065⟩,⟨Z1427,Z2700,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1900 u97 97) u109 109),(R u63 Z3137 63),(R u65 Z440 65)⟩,⟨Z793,(R u98 Z2151 98),Z3936,Z793⟩,⟨(R (R Z1180 u95 95) u119 119),(R u127 (R u111 Z2416 111) 127),Z4136,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1490,(R u126 Z2793 126),Z1490,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1500,(R u63 Z2815 63),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R u98 Z1936 98),(R u126 Z3221 126),(R u65 Z449 65)⟩,⟨Z815,(R u98 Z2160 98),Z3946,Z815⟩,⟨Z1192,(R (R Z2458 u47 47) u176 176),Z4154,Z1192⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1654 u95 95) u128 128),(R Z2933 u185 185),(R u84 Z184 84)⟩,⟨Z554,(R u111 Z1989 111),(R u63 Z3272 63),Z554⟩,⟨(R u84 Z948 84),Z2226,(R (R Z3978 u15 15) u79 79),(R u84 Z948 84)⟩,⟨Z1248,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1248,Z1248⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1780,(R u126 Z2997 126),(R (R Z294 u66 66) u86 86)⟩,⟨Z614,Z2044,Z3742,Z614⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2262,Z4050,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2678,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1837 98),(R Z3094 u188 188),(R Z352 u79 79)⟩,⟨Z705,Z2064,Z3916,Z705⟩,⟨(R u18 Z1081 18),(R u45 Z2331 45),Z4105,(R u18 Z1081 18)⟩,⟨(R u84 Z1438 84),Z2733,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 Z1530 126),(R u63 Z2823 63),(R u65 Z116 65)⟩,⟨Z498,(R u98 Z1943 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z498⟩,⟨Z819,(R (R Z2191 u47 47) u171 171),Z3958,Z819⟩,⟨(R u84 Z1215 84),(R u111 Z2462 111),Z4159,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z221 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2946,(R u65 Z221 65)⟩,⟨(R Z561 u79 79),(R u111 Z2002 111),Z3318,(R Z561 u79 79)⟩,⟨(R u84 Z952 84),Z2231,Z4028,(R u84 Z952 84)⟩,⟨Z1280,(R Z2615 u179 179),Z1280,Z1280⟩⟩,⟨⟨Z310,Z1791,(R u63 Z3023 63),Z310⟩,⟨Z618,Z2052,Z3866,Z618⟩,⟨(R u84 Z1021 84),Z2268,Z4059,(R u84 Z1021 84)⟩,⟨Z1400,(R u84 Z2682 84),Z1400,Z1400⟩⟩,⟨⟨Z401,Z1850,Z3113,Z401⟩,⟨Z722,Z2106,Z3924,Z722⟩,⟨(R (R Z1153 u31 31) u151 151),(R u126 Z2367 126),Z4112,(R (R Z1153 u31 31) u151 151)⟩,⟨Z1447,(R (R Z2748 u119 119) u125 125),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1606,Z2869,(R u65 Z127 65)⟩,⟨Z516,(R u98 Z1950 98),(R u63 Z3234 63),Z516⟩,⟨Z823,(R u111 Z2197 111),(R (R Z3965 u15 15) u79 79),Z823⟩,⟨(R u84 Z1225 84),(R u111 Z2468 111),Z4165,(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2959 u123 123) u125 125),(R u65 Z231 65)⟩,⟨Z575,Z2020,Z3493,Z575⟩,⟨Z962,Z2252,Z4038,Z962⟩,⟨Z1341,Z2623,Z1341,Z1341⟩⟩,⟨⟨Z333,(R Z1796 u97 97),(R u63 Z3030 63),Z333⟩,⟨Z650,Z2056,Z3900,Z650⟩,⟨Z1043,Z2275,Z4063,Z1043⟩,⟨Z1413,(R u84 Z2692 84),Z1413,Z1413⟩⟩,⟨⟨Z405,(R u45 Z1867 45),(R (R Z3122 u123 123) u128 128),Z405⟩,⟨Z790,(R u34 Z2134 34),Z3931,Z790⟩,⟨(R Z1176 u95 95),(R u126 Z2375 126),Z4121,(R Z1176 u95 95)⟩,⟨Z1478,Z2753,Z1478,Z1478⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1631 u31 31) u160 160),(R (R Z2909 u119 119) u128 128),Z139⟩,⟨Z542,(R (R Z1982 u47 47) u167 167),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z542⟩,⟨(R Z828 u79 79),(R u111 Z2209 111),(R (R Z3972 u15 15) u79 79),(R Z828 u79 79)⟩,⟨(R Z1232 u86 86),Z2499,(R Z1232 u86 86),(R Z1232 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1764,Z2965,(R u65 Z238 65)⟩,⟨Z603,Z2040,Z3632,Z603⟩,⟨(R u84 (R u82 Z999 82) 84),Z2257,Z4045,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z2645 u119 119) u123 123),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1827 98),(R u63 Z3037 63),(R Z347 u79 79)⟩,⟨Z698,Z2060,Z3909,Z698⟩,⟨Z1069,(R (R (R u45 Z2300 45) u47 47) u173 173),Z4073,Z1069⟩,⟨(R u84 Z1428 84),(R Z2721 u181 181),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1903 u97 97) u109 109),(R u63 (R u45 Z3138 45) 63),(R u65 Z441 65)⟩,⟨Z795,(R u98 Z2152 98),Z3938,Z795⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 (R u111 Z2425 111) 127),Z4137,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2802 u86 86) u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
