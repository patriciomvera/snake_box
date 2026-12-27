import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992653) (lf 121510733439131) (lf 105563317338136)) (node (lf 114908697059469) (lf 136901614280857) (lf 132506789404873) (lf 12483674170)) (node (lf 828750302635262088) (lf 1646665) (lf 2007157) (lf 16107044942)) (node (lf 106113677893777) (lf 63227757764691) (lf 3187075) (lf 106113677893777))) (node (node (lf 13355786375) (lf 97318524526737) (lf 121510666338508) (lf 10469621788)) (node (lf 5570256915) (lf 1548349) (lf 130307900334251) (lf 639030)) (node (lf 120409073885339) (lf 129207314784459) (lf 7986896983) (lf 133055537627226)) (node (lf 1417385) (lf 133605361344659) (lf 3326259) (lf 1417385))) (node (node (lf 2885902347) (lf 133602810945683) (lf 4722803383716452892704) (lf 117658348077086)) (node (lf 954862087250813074) (lf 1532079) (lf 131957302050988) (lf 12483076154)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 16712007864) (lf 133056611369066)) (node (lf 3825606697) (lf 48934106488855) (lf 3342675) (lf 3825606697))) (node (node (lf 918828892453707914) (lf 65424767508503) (lf 4353927054535982366758) (lf 12886237248)) (node (lf 118208171532423) (lf 1679561) (lf 1085497268139327664) (lf 136352327729216)) (node (lf 35736342749209) (lf 1712209) (lf 1056887) (lf 35736342749209)) (node (lf 129205167055019) (lf 53332287348761) (lf 11678122000) (lf 129205167055019)))) (node (node (node (lf 1204363) (lf 11879702699) (lf 120960977551514) (lf 10201333784)) (node (lf 114910844559501) (lf 864792845361676440) (lf 136905372803273) (lf 14362722390)) (node (lf 50031738724379) (lf 5973286921) (lf 8121131061) (lf 14362083414)) (node (lf 352291) (lf 63228026183699) (lf 3293455) (lf 352291))) (node (node (lf 11208417415) (lf 132503030849681) (lf 6510338127) (lf 126454307012636)) (node (lf 12013707411) (lf 4094124061) (lf 129758144512170) (lf 827446)) (node (lf 120409073868947) (lf 119860459298954) (lf 7986667575) (lf 16107044960)) (node (lf 1368103) (lf 1744981) (lf 3227973) (lf 1368103))) (node (node (lf 10403045515) (lf 12416622771) (lf 106994141352965631956762658) (lf 126454441230366)) (node (lf 47830836387863) (lf 1581121) (lf 7584211047) (lf 133053390143546)) (node (lf 17044242358287) (lf 44535523139655) (lf 1007675) (lf 136355683172466)) (node (lf 12416524455) (lf 4353854988144777773078) (lf 3342691) (lf 12416524455))) (node (node (lf 43432789811215) (lf 531455546046595094) (lf 128108608413863) (lf 14630469667)) (node (lf 3246879176145877778452) (lf 1630279) (lf 1990771) (lf 786499)) (node (lf 53330676293663) (lf 53331750412305) (lf 974959) (lf 53330676293663)) (node (lf 1417261) (lf 53332287332377) (lf 9664225296) (lf 1417261)))) (node (node (node (lf 1006706695) (lf 792729753094504590) (lf 53332555817037) (lf 133051108442136)) (node (lf 7674638247921714299016) (lf 549472143847866394) (lf 1117020816129196200) (lf 15436464230)) (node (lf 50031738740763) (lf 13490512009) (lf 136905641074869) (lf 131955757547606)) (node (lf 1400995) (lf 120410953392339) (lf 3260709) (lf 1400995))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 6376087583) (lf 136349911810076)) (node (lf 14161207443) (lf 103916399665309) (lf 7584194667) (lf 16241279030)) (node (lf 8043618172539944263818) (lf 6241787981) (lf 4722911483303528562776) (lf 16107044965)) (node (lf 127005338443943) (lf 6241820693) (lf 3342663) (lf 127005338443943))) (node (node (lf 13624369291) (lf 12685090997) (lf 133056343859362) (lf 136350046027806)) (node (lf 30238650327047) (lf 576496490458251296) (lf 7449927759) (lf 117660629778496)) (node (lf 423355959239426062) (lf 44535523106831) (lf 8255266875) (lf 423355959239426062)) (node (lf 15637881001) (lf 14430126278) (lf 3285391) (lf 15637881001))) (node (node (lf 87420906365067) (lf 35737953558569) (lf 127558852591782) (lf 15704809578)) (node (lf 101715631349911) (lf 98531217821732469624815622) (lf 4501537041969656250418) (lf 16241279043)) (node (lf 53330676293661) (lf 62128917192721) (lf 1056865) (lf 53330676293661)) (node (lf 7315365933) (lf 103972048106303450790821912) (lf 9664462864) (lf 7315365933)))) (node (node (node (lf 2617434119) (lf 35737416572945) (lf 6510321741) (lf 10469425180)) (node (lf 1204243) (lf 12550824091) (lf 4501501009324950700074) (lf 16644423800)) (node (lf 102814874558611) (lf 50033081294923) (lf 8121147495) (lf 14630559834)) (node (lf 10773348927599370633250) (lf 120410819158163) (lf 3309863) (lf 10773348927599370633250))) (node (node (lf 900812294115631238) (lf 1466419) (lf 53332555800657) (lf 102265185058846)) (node (lf 7748434236364146507923) (lf 864795044787683500) (lf 132507057873069) (lf 12482887738)) (node (lf 103914386137229) (lf 13758980237) (lf 16712106216) (lf 131956831289446)) (node (lf 1035920284480454790) (lf 16443416725) (lf 3244369) (lf 1035920284480454790))) (node (node (lf 95118293049483) (lf 16443154581) (lf 893029) (lf 1335350)) (node (lf 87421443301511) (lf 614467) (lf 62129722499121) (lf 126456722931776)) (node (lf 1318945) (lf 4058707078566841499718) (lf 576527830298230844) (lf 1318945)) (node (lf 10994736873683535806474) (lf 53332287348821) (lf 3219847) (lf 10994736873683535806474))) (node (node (lf 96217938927759) (lf 66524816023605) (lf 66527500755017) (lf 16241680498)) (node (lf 720660063086346376) (lf 127008023044231) (lf 134156727894226) (lf 786510)) (node (lf 88521357631641) (lf 131955422757064) (lf 8657969249) (lf 88521357631641)) (node (lf 15906218155) (lf 4501428942933745877018) (lf 86871619387416) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 120960977617098) (lf 10201186328)) (node (lf 114909770817679) (lf 106115288604825) (lf 132506789404841) (lf 12886327360)) (node (lf 1269787) (lf 5436416071) (lf 8121131123) (lf 16241279054)) (node (lf 106113677861009) (lf 63228026200147) (lf 3293443) (lf 106113677861009))) (node (node (lf 10134610055) (lf 132503030849709) (lf 121510263619740) (lf 117658213859356)) (node (lf 5570453523) (lf 35738222026805) (lf 130307900137643) (lf 14362001462)) (node (lf 120407194820755) (lf 120410282221707) (lf 7986896951) (lf 136354072559706)) (node (lf 1482921) (lf 981902380739747986) (lf 3350935) (lf 1482921))) (node (node (lf 5033385995) (lf 133603213598867) (lf 1859683) (lf 119857371365406)) (node (lf 954862087519248530) (lf 1532063) (lf 130307833036972) (lf 126456320278586)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 1007731) (lf 136355146301546)) (node (lf 7046832169) (lf 65426915254295) (lf 3211609) (lf 7046832169))) (node (node (lf 1171471) (lf 65424633258007) (lf 4353927053985891008550) (lf 639011)) (node (lf 711652314142883974) (lf 1745097) (lf 132506990543024) (lf 639043)) (node (lf 53328528793625) (lf 53331750412365) (lf 1056879) (lf 53328528793625)) (node (lf 129204361715851) (lf 66526426882121) (lf 9664118800) (lf 129204361715851)))) (node (node (node (lf 1335435) (lf 11879702695) (lf 120410617757850) (lf 126454038577176)) (node (lf 114910844559497) (lf 1531963) (lf 136905372803241) (lf 14631157850)) (node (lf 32437673615379) (lf 3837319128084159971336) (lf 136905641320661) (lf 14362124374)) (node (lf 417827) (lf 102157552558725185994768402) (lf 3178789) (lf 417827))) (node (node (lf 13355901063) (lf 106114751766673) (lf 6510338079) (lf 128653330300956)) (node (lf 14161191059) (lf 4362575925) (lf 129758144315562) (lf 15435874358)) (node (lf 120409073868939) (lf 128656552321162) (lf 2039929) (lf 16241279072)) (node (lf 10846928731713944436742) (lf 5973385299) (lf 3260741) (lf 10846928731713944436742))) (node (node (lf 11476787339) (lf 12685058227) (lf 106994141370980030466244642) (lf 128653464518686)) (node (lf 47832447000599) (lf 35738222010417) (lf 7584211023) (lf 136351925076026)) (node (lf 52228882915351) (lf 61028331806795) (lf 8255332443) (lf 52228882915351)) (node (lf 15637749927) (lf 4353854988144777674774) (lf 3211625) (lf 15637749927))) (node (node (lf 43432789794827) (lf 531454995955236886) (lf 127008828350631) (lf 14631067738)) (node (lf 3246879176145877778440) (lf 47834058006599) (lf 4501537042520553046098) (lf 15435874371)) (node (lf 53328528777241) (lf 62127843434513) (lf 576527830432464990) (lf 53328528777241)) (node (lf 3288703019) (lf 66526963769417) (lf 9664315408) (lf 3288703019)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 6510321755) (lf 136349643374616)) (node (lf 7674638256168252850316) (lf 549472143847800858) (lf 1117024664621220008) (lf 15704899690)) (node (lf 87421711769747) (lf 15638077641) (lf 134706416484532) (lf 133055269191766)) (node (lf 1466531) (lf 133605092925651) (lf 3309861) (lf 1466531))) (node (node (lf 92919001325703) (lf 132503030800529) (lf 6376054863) (lf 10940039198)) (node (lf 12013756563) (lf 103916399599773) (lf 7315742797) (lf 16643981366)) (node (lf 8043618172539877081226) (lf 14027432139) (lf 4722911483303528562744) (lf 16241279077)) (node (lf 127004935774343) (lf 14832804051) (lf 3162443) (lf 127004935774343))) (node (node (lf 13624500363) (lf 12416622741) (lf 133056612294818) (lf 1425443)) (node (lf 47832447049751) (lf 576496490189815840) (lf 13503521126143666995278) (lf 119859653066816)) (node (lf 423355409148067854) (lf 61028331806735) (lf 8255135803) (lf 423355409148067854)) (node (lf 1400875) (lf 118211594469526) (lf 3309935) (lf 1400875))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 127008761233574) (lf 16107044899)) (node (lf 101715094462601) (lf 127008023060679) (lf 134706483716307) (lf 16643981379)) (node (lf 53328528744465) (lf 101553901283135817486237712) (lf 1056833) (lf 53328528744465)) (node (lf 11879686315) (lf 1794139) (lf 126453501706256) (lf 11879686315)))) (node (node (node (lf 2582715319200744800263) (lf 62126769446953) (lf 6510321693) (lf 102265050841116)) (node (lf 1812111379) (lf 12550758555) (lf 4501501009324950503466) (lf 12482723894)) (node (lf 120407060603027) (lf 58829979639883) (lf 8121147479) (lf 126458467762266)) (node (lf 1384611) (lf 133605361377491) (lf 3244331) (lf 1384611))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 4722803383716721393744) (lf 105563719991326)) (node (lf 86321931657363) (lf 1581243) (lf 130307900154029) (lf 117660227125306)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 136905574121656) (lf 133056342933606)) (node (lf 3288670247) (lf 1098999269653364884) (lf 3162451) (lf 3288670247))) (node (node (lf 95118293082253) (lf 31339772796951) (lf 1892455) (lf 12482723875)) (node (lf 118208171548823) (lf 680003) (lf 132507057856721) (lf 128655746220096)) (node (lf 35736342749213) (lf 4058707078566841499662) (lf 576527830298099772) (lf 35736342749213)) (node (lf 129204361732267) (lf 66526426882133) (lf 83572547584016) (lf 129204361732267))) (node (node (lf 96217938911367) (lf 66524816023577) (lf 66527500754985) (lf 16643981347)) (node (lf 828750302635278484) (lf 126458200129735) (lf 134156727894194) (lf 827470)) (node (lf 88521357631633) (lf 114912656949392) (lf 8657969217) (lf 88521357631633)) (node (lf 12685025453) (lf 4501428942933745811482) (lf 11678187544) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 990912328639266970) (lf 117657945423896)) (node (lf 97316510998665) (lf 136902151184537) (lf 136904835915977) (lf 1425475)) (node (lf 32437673631771) (lf 5973286983) (lf 7852679253) (lf 16643981390)) (node (lf 864779649745649816) (lf 63228026216531) (lf 3326211) (lf 864779649745649816))) (node (node (lf 11208351879) (lf 97318524493969) (lf 6510338139) (lf 119857237147676)) (node (lf 10134659219) (lf 35738222026781) (lf 129207851638955) (lf 14630469686)) (node (lf 120407194820747) (lf 129206375243915) (lf 7986798679) (lf 15435874400)) (node (lf 1482925) (lf 1089988771796639890) (lf 3178821) (lf 1482925))) (node (node (lf 10403029131) (lf 837768498751226002) (lf 63229100089443) (lf 10603986974)) (node (lf 1237015) (lf 1433759) (lf 131957301805228) (lf 128655343566906)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 1007723) (lf 133057014022256)) (node (lf 7046897705) (lf 65426780905495) (lf 3318163) (lf 7046897705))) (node (node (lf 17043571204107) (lf 531455546046693414) (lf 128108608643271) (lf 14362001443)) (node (lf 963857191810515078) (lf 1745101) (lf 132506722107568) (lf 14362001475)) (node (lf 35736342749201) (lf 53331750412361) (lf 1007735) (lf 35736342749201)) (node (lf 129205167022219) (lf 66526426882073) (lf 102264245534736) (lf 129205167022219)))) (node (node (node (lf 1335443) (lf 11745452199) (lf 1810525) (lf 128653061865496)) (node (lf 6493974569610265067656) (lf 33539064422427) (lf 132506789159081) (lf 1425504)) (node (lf 32437673615371) (lf 14027399367) (lf 136905641320629) (lf 126458199326806)) (node (lf 811043) (lf 102158438002440724053245970) (lf 3195173) (lf 811043))) (node (node (lf 13356032135) (lf 132504104607917) (lf 6376087639) (lf 131951865233436)) (node (lf 10403111059) (lf 4362575917) (lf 129207784521898) (lf 15704342582)) (node (lf 6862900449933387776138) (lf 1679437) (lf 66528440393785) (lf 16643981408)) (node (lf 10847144904496058220550) (lf 6241820755) (lf 3293509) (lf 10847144904496058220550))) (node (node (lf 13624270987) (lf 12148170901) (lf 133606435250403) (lf 131951999451166)) (node (lf 30238650327059) (lf 576496490458316848) (lf 7449960551) (lf 12885450816)) (node (lf 423355959239458838) (lf 44535523139599) (lf 8255332411) (lf 423355959239458838)) (node (lf 12416589993) (lf 4353854987594686316566) (lf 3309929) (lf 12416589993))) (node (node (lf 43432789794823) (lf 1515577) (lf 127558852821190) (lf 1335392)) (node (lf 84122774184073) (lf 56630687948871) (lf 4501537042520553046066) (lf 15704342595)) (node (lf 35736342732817) (lf 53331750395921) (lf 1056889) (lf 35736342732817)) (node (lf 4094042157) (lf 53332287234073) (lf 117657408552976) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 35737416605713) (lf 6241869853) (lf 86871887822876)) (node (lf 7674638256168252850312) (lf 549471593488007194) (lf 1925227) (lf 16107552880)) (node (lf 87421711769739) (lf 1044949476249747592) (lf 136355885252788) (lf 136353804124246)) (node (lf 1859747) (lf 118211795902611) (lf 3326245) (lf 1859747))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 6376054815) (lf 11678236702)) (node (lf 14161240211) (lf 106115557138589) (lf 110016382146554406048989228) (lf 105565599039546)) (node (lf 88521223397525) (lf 14832738507) (lf 4722911483303528431672) (lf 16643981413)) (node (lf 127005338427527) (lf 16443416787) (lf 3244363) (lf 127005338427527))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 827491) (lf 1425571)) (node (lf 87421443301523) (lf 869298094524989600) (lf 1974385) (lf 12885688384)) (node (lf 10671579287) (lf 61028197556239) (lf 8255348797) (lf 10671579287)) (node (lf 58827831877675) (lf 14430126230) (lf 3252619) (lf 58827831877675))) (node (node (lf 87420906365063) (lf 66524816023607) (lf 1908841) (lf 16107462768)) (node (lf 101715094446217) (lf 118210990497927) (lf 134706483716275) (lf 14362001486)) (node (lf 53330676293657) (lf 132505178579089) (lf 8658034785) (lf 53330676293657)) (node (lf 12684992683) (lf 51133398278171) (lf 131951059927056) (lf 12684992683)))) (node (node (node (lf 10134560903) (lf 62126769446929) (lf 121510733455517) (lf 105563585773596)) (node (lf 3422740499) (lf 102816351084699) (lf 4501501008774590709802) (lf 12885426230)) (node (lf 102814874558603) (lf 50033081278475) (lf 8121147447) (lf 128657491050586)) (node (lf 1417379) (lf 120410953375891) (lf 3309867) (lf 1417379))) (node (node (lf 1812062219) (lf 92487031319405306755432466) (lf 4722803383716721393696) (lf 10603749406)) (node (lf 99516339658901) (lf 1581231) (lf 132507057627309) (lf 119859250413626)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 16712106168) (lf 136354877866086)) (node (lf 3825541159) (lf 1761367) (lf 3277139) (lf 3825541159))) (node (node (lf 112710479126669) (lf 31339772698647) (lf 4353927054535982596166) (lf 12483584058)) (node (lf 118207768879239) (lf 811075) (lf 132506990739664) (lf 131954281152576)) (node (lf 53328528793629) (lf 4058707078566841466894) (lf 576527829761228860) (lf 53328528793629)) (node (lf 129205167038635) (lf 53332287348809) (lf 85771570872336) (lf 129205167038635))) (node (node (lf 1187857) (lf 106115288703129) (lf 108807456308923179341512744) (lf 16644333688)) (node (lf 828746454143238280) (lf 117661167575174) (lf 134156727763122) (lf 15435874382)) (node (lf 88521357598865) (lf 1728595) (lf 8657838145) (lf 88521357598865)) (node (lf 11879686285) (lf 4501428942383386017818) (lf 10200989720) (lf 11879686285))))) (node (node (node (node (lf 1335431) (lf 8707709976289488486540) (lf 120960977617050) (lf 119856968712216)) (node (lf 114909770817677) (lf 136901614182553) (lf 136904835915945) (lf 1425486)) (node (lf 50029859676187) (lf 5436416009) (lf 8121131093) (lf 119861129461846)) (node (lf 319523) (lf 50033618214931) (lf 3350935) (lf 319523))) (node (node (lf 13355835527) (lf 132503030849705) (lf 6510338135) (lf 10469769244)) (node (lf 10403094675) (lf 4362575931) (lf 129758144512202) (lf 786486)) (node (lf 120409073901723) (lf 129207314768011) (lf 7986798647) (lf 15704342624)) (node (lf 98967590600866) (lf 1089990970819895442) (lf 3195205) (lf 98967590600866))) (node (node (lf 13624254603) (lf 1482805) (lf 106993846205060452603936802) (lf 10604027934)) (node (lf 30238650343447) (lf 105565599940766) (lf 7584211051) (lf 131953878499386)) (node (lf 1302559) (lf 8707854109071898132620) (lf 1007707) (lf 136355548954736)) (node (lf 11879653543) (lf 4353854988144777773126) (lf 3309923) (lf 11879653543))) (node (node (lf 17043571204103) (lf 531455546046693398) (lf 128108608643239) (lf 14362632278)) (node (lf 1253401) (lf 14228750536) (lf 1085497268139327664) (lf 14630469699)) (node (lf 53328528793617) (lf 62128917192783) (lf 1007727) (lf 53328528793617)) (node (lf 6862972516324592599178) (lf 66526963769429) (lf 105562780467216) (lf 6862972516324592599178)))) (node (node (node (lf 89070240874630) (lf 11745452175) (lf 53332555817045) (lf 131951596797976)) (node (lf 7674566190327676371080) (lf 549472143847866410) (lf 1080992019110232232) (lf 1425509)) (node (lf 50029859659787) (lf 15638012103) (lf 134706483601589) (lf 128657222615126)) (node (lf 1368227) (lf 102158438020455122562727954) (lf 3227941) (lf 1368227))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 6376087631) (lf 133051376877596)) (node (lf 12013723795) (lf 4362575901) (lf 1941613) (lf 16107044918)) (node (lf 8043618172539944263826) (lf 6241755211) (lf 66528305946681) (lf 15435874405)) (node (lf 96218610196615) (lf 6241853525) (lf 3342661) (lf 96218610196615))) (node (node (lf 11476885643) (lf 16443154611) (lf 128658297348258) (lf 133051511095326)) (node (lf 47830836371475) (lf 576496490458316832) (lf 7449960527) (lf 12885540928)) (node (lf 423355959239458830) (lf 61028331806791) (lf 8255266907) (lf 423355959239458830)) (node (lf 15637815465) (lf 118211661586583) (lf 3244397) (lf 15637815465))) (node (node (lf 9961376916589078724614) (lf 35737953558581) (lf 127558852821158) (lf 15436374118)) (node (lf 101715094462613) (lf 47834057990151) (lf 4501537042520552914994) (lf 16107044931)) (node (lf 53328528777233) (lf 53331750363153) (lf 1056881) (lf 53328528777233)) (node (lf 7315267629) (lf 66526963769369) (lf 119856431841296) (lf 7315267629)))) (node (node (node (lf 4764852231) (lf 62126769446957) (lf 6510321749) (lf 11678220316)) (node (lf 7674638256168252833928) (lf 12550824107) (lf 4501501009324950700106) (lf 16241770610)) (node (lf 120407194837147) (lf 1663051) (lf 8121147507) (lf 14630518874)) (node (lf 368681) (lf 133605361361107) (lf 3260711) (lf 368681))) (node (node (lf 110511187435657) (lf 7084346957107568115856) (lf 6375989279) (lf 10603642910)) (node (lf 14161436819) (lf 106115557073053) (lf 132507057873101) (lf 12482797626)) (node (lf 86322065875085) (lf 15906480331) (lf 4722911483302723125304) (lf 128658296356966)) (node (lf 783718705347707014) (lf 16443482325) (lf 3342667) (lf 783718705347707014))) (node (node (lf 86321394720907) (lf 16443220149) (lf 860261) (lf 442403)) (node (lf 118207768879251) (lf 581699) (lf 62129856946225) (lf 12885729344)) (node (lf 720663361889681550) (lf 61028197523471) (lf 576527830298230876) (lf 720663361889681550)) (node (lf 58827831861259) (lf 14430027926) (lf 3187075) (lf 58827831861259))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 66528037642343) (lf 16241279011)) (node (lf 6789122479188201341064) (lf 127007083520135) (lf 134706483585203) (lf 14630469710)) (node (lf 53330676293649) (lf 132505178546321) (lf 8658034753) (lf 53330676293649)) (node (lf 11611234445) (lf 4501428942933745877066) (lf 133050571571216) (lf 11611234445)))) (node (node (node (lf 11208302727) (lf 11216124826914660876304) (lf 121510733389981) (lf 10469531676)) (node (lf 5570224147) (lf 846779546229620890) (lf 130307900334283) (lf 548918)) (node (lf 120407060603019) (lf 99740291233316286277107722) (lf 7986896999) (lf 131956025983066)) (node (lf 1482915) (lf 133605092909203) (lf 3211569) (lf 1482915))) (node (node (lf 5033287691) (lf 133603213615283) (lf 4722803383716721328160) (lf 10603839518)) (node (lf 117108525703317) (lf 1581215) (lf 131957302051020) (lf 12483035194)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 136905574121656) (lf 131957099724906)) (node (lf 2751782921) (lf 48934106587159) (lf 3293523) (lf 2751782921))) (node (node (lf 112711552966797) (lf 65424767508519) (lf 4353927054535982596134) (lf 12885426211)) (node (lf 118208171532435) (lf 11953940565911115726914) (lf 132506990739632) (lf 133053792796736)) (node (lf 18144022437905) (lf 4058707078016750108686) (lf 1056891) (lf 18144022437905)) (node (lf 129204227498123) (lf 66526963769431) (lf 86871082516496) (lf 129204227498123))) (node (node (lf 44532435656719) (lf 136902151184565) (lf 136905372803303) (lf 1425462)) (node (lf 828750302635278472) (lf 126457260597382) (lf 133605831098546) (lf 15704342606)) (node (lf 88521223381137) (lf 50033618231379) (lf 3162371) (lf 88521223381137)) (node (lf 15906250925) (lf 121510733439179) (lf 102264782405656) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd623a5c39b07a1 0x1d361b384cb0852 0x1d3e26484cb0df9 0x11723a8c2e907a1) (w 0x132434a47538a32 0x4440a647558d22 0x1ca41f7860e8eaf 0x9d429947598e8e)) (q (w 0x1d7608886be8eb7 0x14c23afc44d08d9 0x11023b0c4770a32 0x9923b1c1690856) (w 0x72c249476584ea 0x1da617483c68ecf 0x18e23b5c2a50c59 0x14c23b6c63503c2))) (q (q (w 0x3741eb476f88ea 0x153c2a886bc8ee3 0x146428d870c8ee7 0x1cf429287148eeb) (w 0x4440a747758eea 0x1a223bcc1690eef 0x1aca3bdc6990a36 0x1a8a3bec51b0a52)) (q (w 0x1dfe3be87150a3a 0x1e0628c851d0d55 0x1e0435985270e79 0x5a40b285f08f03) (w 0x64c121800e82cb 0xb3615382cc8f07 0xf5a3c2c2550a29 0x31c0a84787861a)))) (q (q (q (w 0x924122478982c6 0x1e3615382ce8f17 0x18d23c7c57102d2 0x190a3c8c2bf057a) (w 0x47c0074793885a 0x151c35e47958236 0x19ae335800e8f2f 0x3a330c661001d)) (q (w 0x1974007466d8cda 0x4c4004812e8cbb 0x18fc21a86f4825f 0x10dc21986408263) (w 0x8e414841318262 0x1c1428e86a08f33 0x1b44294869c8f37 0x196632c800e8f3b))) (q (q (w 0x1b4435182750e29 0x1a8c1ef86b28f3f 0xa1408047a18d4e 0x1b5413a872c8f47) (w 0x146c39647a58d4e 0x150c2ad47a78e12 0x199e33381a68f53 0x1b2a3d5c5a505bd)) (q (w 0x19423d6c6bb0a36 0x19423d7c6410a36 0x18fa3d8c6370a3a 0x1b3a3d9c64d0996) (w 0x16523dac6dd0996 0x101a2c3c1990b0e 0xe741ea45958162 0x7860f084aa8f6f))))) (q (q (q (q (w 0x1ee637085170dbd 0x1eee34e851d0dc1 0x1ef6353851d0e59 0x12a23dfc0b3001d) (w 0x109c21f47c1889a 0x15cc2b686e08f87 0x1f1e1c283f88f8b 0x1f26388847f0e19)) (q (w 0x1f2e348847f0d29 0x1dcc36285530e39 0x1a1c21b86348ee7 0x1e4e3c986408f9b) (w 0x1e4c21a84310e0d 0x1924268863e8f27 0x18fc267864a8f9f 0x18bc15286c88fa3))) (q (q (w 0x1f5632a800e8fa7 0x1f5e37a84d10e19 0x13923ecc39507a9 0x114a3edc1c70396) (w 0x1a623eec0510956 0xc523efc68907be 0x8ec14847e18902 0x126625884988fc7)) (q (w 0x137c3f2c33d0985 0x73411b47e789ca 0x1fa61c882e6846f 0xc523f5c23b09d9) (w 0x175c2bf47ed83a2 0x664000858b0fdf 0x1fce28186508fe3 0x23fac2a90f51)))) (q (q (q (w 0x15722bfc5810afe 0x14042ac45818962 0x1fe628184ee8fef 0xb423fdc23b051d) (w 0x6a413447fd8426 0x200610982d28fff 0x184e13982750c25 0x200e33f82750d05)) (q (w 0x1142402c2770a69 0x1442564451832a 0x12bc2ac4807809e 0x202e257855c9013) (w 0x18fa406c27505a5 0x1912407c4290856 0x203e40786f9086e 0x18ea408c23b04c9))) (q (q (w 0x8ec278481384ea 0x205e06b83d2902b 0x24240cc23b04cd 0x12bc26e481b844a) (w 0x16ee2eb85ba903b 0x175c2d9481f8b4a 0x175e13b86e08b67 0x1872410c39b0815)) (q (w 0xb41e948238552 0x2b41ea43d38052 0x140c29c86e0904b 0x73c24848278a02) (w 0x101a248c4dd09c6 0x12bc2ab4829866a 0x150412a85129057 0x744247482d8a72)))))) (q (q (q (q (q (w 0x11ba417c5390a7a 0x1fbc2d24831836e 0x14522d2c2df0002 0x66c00747ef84ae) (w 0x20ce280855a8337 0x20d634384330d11 0x20de344842d0d15 0x20e633f82730bf5)) (q (w 0xf5241dc4150ab9 0xedc27c483d8736 0x21061cb8407107f 0x74629c81d10a79) (w 0xa42414c8290815 0x145c2b54843854e 0x10942b8856a908b 0x1f1e2a987c6908f))) (q (q (w 0xc6618c831d0b49 0xcaa18ec44d09f1 0x2126203840300a2 0x130a425c577059d) (w 0xf3c1dd484d8682 0x132c1b3835a909f 0x131c258849690a3 0x11fc27248538a8a)) (q (w 0x215e08883fa90ab 0x21661c3837f0b49 0x139426e81ff1099 0x216e034814e909b) (w 0xca242ec1050299 0xfea42fc2e70722 0x15aa430c5470826 0x12e424948638a32)))) (q (q (q (w 0x2196287850b034e 0x542433c36106b1 0x12e40d3486980d2 0x14f40e8882f0492) (w 0x21b606983ca90d7 0x11ba437c0d30299 0xd9422048718906 0x21d6209843c90e7)) (q (w 0x185a43bc47508b9 0x50c30b487982ba 0x155c2ac84150542 0x21f6209855690f7) (w 0x1a4443fc4d10ad5 0x16be2d782de9103 0x532441c5490ad5 0x21e6081812110f2))) (q (q (w 0x69c26281b310e1 0x11b4016846e90e3 0x143c43881a110ca 0x2216172844d09f2) (w 0x1a543aa84770ea5 0x1404257887c88ef 0x11dc348487d8a8e 0x221e0ba82ce88ef)) (q (w 0x1e443414889854e 0x22361b0843e9117 0x223e34182a70d01 0x21fa448c5470ad5) (w 0x7943c14893885e 0x10bc2688890912b 0x1a2434886870a4a 0x225e34582ff07a2))))) (q (q (q (q (w 0x79a44cc44308b9 0x15aa44dc2450012 0xaa4148489d8a4a 0x3c09586810a92) (w 0x185c08182390166 0xedc27e86550f2a 0x1e5644b840b0806 0x18d244bc2ff07a1)) (q (w 0x21fc343489f8586 0x1a4428586990a32 0x127c27c868b0a8e 0x1442a3887a9143) (w 0x20dc450487b808e 0xc9c3df84069143 0x13fc1db88971142 0x1e5424f865509f2))) (q (q (w 0xf4401583d48f2b 0x228e0ba843c9143 0x1a4444ec89d0d11 0x22843458547106e) (w 0x44442148378f2a 0x229e1368532914b 0x18d43c882c3111d 0x22a62688686911f)) (q (w 0x1a0241bc691106e 0x22b614c88ab9106 0x22a434684270a4a 0x228427e86890d22) (w 0x1e542058403076e 0x20d445648a9906e 0x142c26888a10eea 0x13e427f88410d0e)))) (q (q (q (w 0x1a4441b88a9093e 0xa740f347758f2a 0x20de44a82448f2b 0x3c41b887b0959) (w 0x221425783d5015e 0xee428785010caa 0x113427c84ff076e 0x219441848378eea)) (q (w 0x11b2418c44d0342 0x13140d3848305fa 0xb9434588371062 0x13e42878655110a) (w 0x1efa418c775089a 0x20c4420840300a2 0x221427c84ff076e 0x1dd632a8775089a))) (q (q (w 0x13e427e844d10d5 0x1dd42b686990a16 0x228444b47758caa 0x20c628085568f7f) (w 0x1a5441bc56f0ad5 0x1a4433f85270eaa 0x21ae212854710cb 0x21aa43dc5270ad5)) (q (w 0x22163ba82e7096e 0x1a32431c8630d31 0x13c3ca4885910a 0x2214201868a8f2b) (w 0x1dd41738341066e 0x225e1b3843a910b 0x11bc01688951135 0x69c28a848708da))))))) (q (q (q (q (q (q (w 0x13e427f84ad049e 0xcdc25d8885089a 0x1dd632a877505ce 0xfe2442c2a7051d) (w 0x21ac346489b8222 0x22a617683c690d7 0x151c2b888930d0d 0xe4c34886890a4a)) (q (w 0x1dd443584b705ce 0x10941fb486b8d1a 0x22b621383c69127 0xb9c25b842710c9) (w 0x1a2c1cd8689072e 0x2196346877510d6 0x185c20d815d087d 0x1a0409381210c6a))) (q (q (w 0x1a1c1b388650a92 0x1a541cd8689084e 0xd0419b8409096e 0x1a2c1cb82e70ae2) (w 0x2196346877510d6 0x1a1a435c31707ed 0xc5c25648af912e 0xb9426283f703f2)) (q (w 0x11bc0e485409163 0xa5c3c548b3890e 0x69c28684fb0a7a 0x12ec25686551166) (w 0x69a45ac2e7066e 0xed428682e70976 0x22e60f384ac916f 0x102245dc5290cfd)))) (q (q (q (w 0xd0425d84ad0f2a 0x11341cb82e7066e 0x16a62d482de8f2b 0x2dc432844d1169) (w 0x21f427d88b10eea 0x11341be84250826 0x1a343ba854710ca 0x11bc0d9800e90fb)) (q (w 0x12b42048487009e 0x13ec19b8341116e 0xe5c1d0879505ce 0x1dd432a887d0d16) (w 0x22ba0d9c865089a 0x6da3cac413084a 0x124c236846f05f2 0x195414b824490fb))) (q (q (w 0x20c427d887d0346 0x104c3ca87df073e 0xb9c19b84ad0a8e 0x11343ba84af0caa) (w 0x1e560d9869510ca 0x21f6237802d05f9 0x1da423948af88da 0x1f7c45784930396)) (q (w 0x1e541c986890ef6 0x2194226877506fa 0x11ca3cac4250366 0x22b23b3c46d0ece) (w 0xe6c344877b0fbe 0x1dd41be87950d16 0x11340d9876705d2 0x14e20d9c68d10ca))))) (q (q (q (q (w 0xca445c479588fe 0xbf40db8472915b 0x69c11f88ad0006 0x13ec22688af0906) (w 0xb9c1cb8393076a 0x19540d984b9096e 0x6ce432844d0eea 0x11fc17383b50a71)) (q (w 0x15bc34a84b7115b 0x21940d9856d0d32 0x104c44941b38eea 0x1d5444847758a8e) (w 0x59c0bb888a90cb 0x1a0408882949127 0x224e44985e09163 0x109c348852510c9))) (q (q (w 0xc404748658d12 0x18d40698878916b 0x15ac2a48681024e 0x109c432868b1052) (w 0x1a24292875505ce 0x1efc346867f0d22 0x218a3aac6950ade 0x16b416f48638a8e)) (q (w 0x13fc12785148b5b 0x5d4445486589f2 0x1efc44e487982c6 0x1a4426885470ae2) (w 0x222e3468687085e 0xfbc1ea80d70bf5 0x22de2ba843a913b 0xcec0f381f309c5)))) (q (q (q (w 0x20a4201829b009e 0xa6e19084ab0caa 0x1a2a40fc81f05bd 0xb9c3aa888b0536) (w 0x8d42f0429b8366 0x1d560b481670d06 0x102a445c0d304cd 0x21dc29c48b98256)) (q (w 0x1344176852510ef 0x1a443df86890d0e 0x102c14e88aa917b 0xbb43a648ab8956) (w 0x13e422188bc917f 0x215a45ec29b0a16 0x4241fd48578aa6 0x124434a48c18aa6))) (q (q (w 0x1f7c45b876106c2 0x1a440d984130f7e 0x1d8628088bd0d32 0x1a54433c8670921) (w 0x134434482ed0e9a 0x100c18b86870f7e 0x22f40d987610d16 0x1a3414d83b70d22)) (q (w 0x1d863df88348537 0xa5c458429b8536 0xa3a41ac23903a6 0xa5c41a8681111e) (w 0xa5e2a3823903a6 0x20d634884d110c5 0x1a1a1ddc0bf0775 0x11da41ac8bd106a)))))) (q (q (q (q (q (w 0xbb4455831710ce 0x1a4434c851909a2 0x1a2c34387bf0d12 0x13f445e81b3106a) (w 0x1d8414d84f90886 0x129c02983288537 0x34c33f47618952 0x1a642b6829a906b)) (q (w 0x5740a6429b917a 0x2cc14e824490c7 0x14c32a8329080e 0x13fc12782e5076e) (w 0x1f7c3b7486789f2 0x228434c877b115e 0x195442080b3001e 0x13e428584ff0a02))) (q (q (w 0x1a3417280530652 0x6cc22684a70f82 0xba43a646558536 0xc8414b868a8edf) (w 0x13fc253865505ce 0x6cc14d87c1089a 0x195623f84dc852f 0xccc432856f0d2a)) (q (w 0x1a32433c86705ce 0x219c14b48ab8ae2 0xa6c22687c1094e 0x65422742978366) (w 0x6de0c781b68537 0x79a227c19508a5 0x63c0dc41e78322 0x9160c982448373)))) (q (q (q (w 0x1fba229c1930f15 0x6240ec478b876e 0x115e22b847c83b3 0xbc223ec57d0ec5) (w 0xb6418f42f185ae 0x62e0c5823c863f 0x12d20d5c1870355 0xb6c1c7423d88b2)) (q (w 0xe2e16d838a871f 0x6b21c6c2db0719 0x6342244187830e 0x111e0c68446835b) (w 0x1e22224c18d0895 0x35c3ec444b8856 0x12d6218875688b3 0x1de23b1c42510c1))) (q (q (w 0x151c42347798856 0x1f660ca87dc8f13 0xc623eec4270795 0x15f421e431985b2) (w 0x211e2a488428fdf 0x216a430c4290881 0x109443a4437886e 0x216616d885890b7)) (q (w 0x1172433c42b0299 0x14a443648758992 0x22c6294856a90db 0x2438c00710e1) (w 0x161400045838b06 0x16162c581988003 0x6622c5c58d0331 0x16440cc458d8b1e))))) (q (q (q (q (w 0x6662c981988b1f 0xb7a2c8c5a705bd 0x174c26942df8b56 0x162e2ec858a89a7) (w 0x16322c8c5d90b21 0x17542d4458d8baa 0x165e2e885968b27 0xb7a2c7c5d10b1d)) (q (w 0x17142c442df8ba2 0x169e2e285be8b13 0x16b22c1c5c50b05 0x168c2d045a98b8a) (w 0x62d180008b43 0x3a0c7c18f001d 0x654007419f833e 0x6460c8800e832b))) (q (q (w 0x3a0c9c193001d 0x18cc007419d833a 0x16ae337800e8b47 0x3a2d6c679001d) (w 0x19f400745bf8cea 0x3e338800e8b8b 0x69a003c007034d 0x340d3400b8016)) (q (w 0x69e16e81ac801b 0x11220d6c2dd088d 0x11540d3444785ba 0x6b622a81ac834f) (w 0xb32223c455088d 0x14743b242cd8ae6 0x174621a886e8893 0x215a2e9c42910a1)))) (q (q (q (w 0x13c3ec45d58862 0x18ce0b384368bb3 0x21b2337c57110b5 0x10b43e34671886a) (w 0x64c17c83a28ceb 0x1c0c94679816e 0x153c2b5467d8016 0xe8c05b84fa8ecb)) (q (w 0x1f661a084e28f8f 0xb42146c28d0935 0x149c33f4851854e 0x216e088829090af) (w 0x18d2436c0d30791 0xecc41f48b7886e 0x13ec1da84fe907f 0x1d962678764917b))) (q (q (w 0x19fa461c4cf0ad5 0x1dec2b548c58a3a 0x13940ff84c2918f 0x9ec16744c389ba) (w 0x232e12582449193 0x161a429c44310a5 0xaa441d48cd855a 0x233e28587949077)) (q (w 0x138a3b4c37d0ed1 0x42e048019002 0x3400387d491a3 0xdf427e48d38016) (w 0x235e23f884c91ab 0x1ff623f87fd09c9 0x1e4246cc0d302a1 0xe2418c4835906a)))))))) (q (q (q (q (q (q (q (w 0x152c1fc83fb11b7 0x132c2b548dd885e 0x238622184ea91bf 0x238e33f85230ad5) (w 0x23962ae84af09c5 0x13123fac7f50d01 0x23a625688e783f2 0x1a42475c0c507ad)) (q (w 0xdf41e348a99152 0x228405687d491db 0x101c02888ef87aa 0x23ce1c888f18806) (w 0x23d634c851711bd 0xd6247bc4b10ab1 0x1f5247cc4cf0636 0x212a47dc1250246))) (q (q (w 0x237c34a48fd854e 0x2406291867e91ff 0x240e13685010a79 0x23fa482c8c30d25) (w 0x129a483c699118a 0xd2421d486b90d6 0xbc2484c3c707ee 0x71422b42f1802e)) (q (w 0x242e2a588c2838b 0xf52486c3851211 0xdf4435490f81b6 0x1244435c297089a) (w 0x244611788d28923 0xfdc174837d07a1 0x2c41d349138e9a 0xbcc48ac3d707a2)))) (q (q (q (w 0xb5423a88a6922f 0x5a43aa868309be 0x1ea425782a1111e 0x1a6428b85030aae) (w 0x1ea40f8823c914f 0x173c28181f18aae 0x229c21f83630b26 0xfac34a86850d1e)) (q (w 0x237211ec69907ce 0x41c0a6814f0026 0x5fc0be86170c6a 0x56421f83690bc2) (w 0x11b2453c6530d1e 0x246617988dd8902 0x17ec45388c30479 0x145c1f583e707de))) (q (q (w 0x207211ec69911ea 0x140c298855708ea 0x8f421d83610a2e 0x8f647a86950d32) (w 0x7c240ec44309d9 0x8f20f8c5930b9e 0xbcc236423d8826 0x229e17983d68b9f)) (q (w 0xe3247ac44d1231 0x13443c4491b8142 0x1a5c0d988f50d22 0x137248ec8c30d26) (w 0x224a48fc30f061a 0x12441c982e706ea 0xc4c26f4893852e 0x36c1eb492189c6))))) (q (q (q (q (w 0x247c49087550c6a 0xab40cc47559126 0x117c16982d1037a 0x234c2238683048e) (w 0x171c11782350d22 0x23d41098475091a 0x138c26e85a90bc2 0xd841b183690922)) (q (w 0x1a143478755087e 0x230c34986970ca6 0xfac1f383ef0bf6 0x8f43ef8907123a) (w 0x96407e41bd8d32 0x7c11f84fb0f0a 0x120c23981e711a6 0x137417c80dd03e6))) (q (q (w 0xccc1cf87d509c6 0x1d8414b832505ca 0x1f0422688f5094e 0x24740de84d10d22) (w 0x1f7c1f988c30d26 0xfbc2fd823d0d2e 0x6ca0dec9070d32 0xe4c1ea424791ea)) (q (w 0x1d8c48d83f688bf 0xd6c17883589127 0xb7c2de889285e3 0x1a1434785570966) (w 0x23140de49078636 0xbe43b841bd8d32 0x24760de88969237 0x1a0c491c23509c9)))) (q (q (q (w 0x11d423d8199055a 0x224c22383490ea6 0x16a42f085bd0b8e 0xd841b1836905be) (w 0x157421d85090a0e 0x1a4418084d10aae 0x1a3c24a82470366 0xef434b86530d0a)) (q (w 0x12420ccc905095e 0x6f40cc843b06c2 0x1a5411e86970d32 0x1d5441c4247923a) (w 0x8d423a86830a6e 0x178434c892109ba 0x10f421d836106d2 0x1a540cc8697048e))) (q (q (w 0x1a6411e81bd123a 0x11344324199920a 0xfec01e835e846b 0x118c00c83190afe) (w 0x1eac2e384470796 0xe1c21d83630b52 0x1344176890906fe 0xc0411a8691048f)) (q (w 0x1a3c24a81b305c6 0x8f434b86530d0a 0x664344890906fa 0x4c1af4349837a) (w 0x2164177c2ef0796 0x10ec020836506c6 0x133c18d83fb0936 0x1a3c25783490d26)))))) (q (q (q (q (q (w 0x66434489090ca6 0x11343484349837a 0xb841808761048e 0x1a143478495052e) (w 0xdf434b83f30ca6 0xbb40d342479212 0xf4020835f093a 0x1eac2e382ef0afe)) (q (w 0x10ec1b283630b52 0x1a4c267831b07f6 0xe1c1bf8349048e 0x1a3c0cc86891212) (w 0x6f411e86530d0a 0x129a0ccc699118a 0x104c0cc41a7889a 0x4412e81aa8333))) (q (q (w 0xd742308537037e 0xb7c1b284790616 0x1344342868f0b2e 0x16f4422838e8357) (w 0xcbc1ac41ab8356 0x4c00041bd8662 0x4e1ae8359007e 0xeb404f81bd0355)) (q (w 0x134417683c70796 0x1dec34481990d32 0x27c1c741ab8fbe 0x17020dec3c70796) (w 0xf2c04f838f0026 0x12043af409f878e 0x23b443241bf8366 0x6cc0df82e305d2)))) (q (q (q (w 0x11343ef877b0d12 0x6f211ec4cf0d26 0x91e1a78365103e 0x16f414b830105bd) (w 0x1a3c1e381bd06fa 0xa5a12ec6970d0a 0x1f5216fc2e7072e 0x1d7c1d082ef85ee)) (q (w 0xb7c171848110ca 0x1f040d380530642 0x133c349844d047a 0x14c40e28534847b) (w 0x1a3c0e2c5910b96 0x140c20c84d50d0a 0x5a441a86828617 0x110420381170c6a))) (q (q (w 0xf2c1be87df0d12 0x1f7c3bd8689078e 0x1034185836505d6 0x1a5c3ef877b0d12) (w 0x8f420d86170d32 0x6ac34888c70d16 0x1dec47f84170332 0x13ac051838a8357)) (q (w 0x140c0e240a389da 0xe6c47a8296847b 0x101c19388ee8617 0xc8425343498806) (w 0xf4c238437f896e 0xc9c08d87d505f2 0x13821c3c403080e 0x18cc0f985e106ea))))) (q (q (q (q (w 0x45c090863503ce 0x12ac204804f0206 0xe4417384b70642 0xc042988475070e) (w 0x10642818617047a 0x1034342868f0836 0x133c349830b0d2e 0x134434884cb0d2a)) (q (w 0x66434c84170d16 0x47c3ea43018356 0xe1e2018409073a 0xd741ac803f063d) (w 0xce619c808e87a7 0x23c2180c3010ad5 0x145c34b84638736 0x6ac20686990602))) (q (q (w 0x1dc2180c1990d16 0xc9c17387d505e6 0x246c1c344798642 0xd24479839d08f2) (w 0x134426786910d26 0x1dc41ce87d4870f 0x15aa23cc3270692 0x1a2c20d8617070e)) (q (w 0x6ac1f785fb081a 0x145c34c83010332 0x10340d584630d2e 0x6ae0cc868b0d32) (w 0xd8c11e8381078d 0x10ec268834f06ca 0x211434c86850d1e 0x1dec46f86890d32)))) (q (q (q (w 0x13440e2423d8356 0x8d20e2c36306ca 0xd3c0e283a911da 0x7142838246838b) (w 0x1a64342868f06c6 0x237c26786930d12 0x1a4411e86970ef6 0xb7a0e2c19909a2)) (q (w 0x12040d3823d8642 0x10ea123c75f037e 0x1dec2b581ab038a 0x11d44918802838b) (w 0xda42f085310a6a 0x10ec281869506c2 0x133c349830b0d2e 0x1a2c34a84d10d22))) (q (q (w 0x47c21143018d32 0xbcc1e8430b9042 0x237c180856a869f 0x7160cc81c50356) (w 0xb3a180c2a70ab5 0xb8c14b438182d2 0xd3c14b4387846a 0x1a6446281c4869f)) (q (w 0x4ac3fa8616838b 0x1f54193840b023e 0x11ee281889d1142 0xcb417388e11231) (w 0x11ec1be839103e2 0xfac342868f092a 0x140c26a868b07ce 0x11e2248c697120a))))))) (q (q (q (q (q (q (w 0xffc42f87d505ea 0xfbc2fd847b073a 0x12bc25383270642 0x28a23cc5030aae) (w 0x1a4c22284b3103e 0x1a44228855708f2 0x1a3c34b85030922 0xf7c1f5868b0d0a)) (q (w 0xb8c18540a387ce 0xe6c14b832705c2 0x22843ea89050617 0x28c1cd8463113a) (w 0x66434587df0356 0x28e47f8699038a 0x28a0ccc11f1041 0x227a051c699118a))) (q (q (w 0x150c34b41ab88fa 0x79417741c58146 0x11340d384ad0366 0xc9c17782de888b) (w 0xe8434084450642 0x91e12383870a92 0x6ae15d81ab0d05 0x6cc0fc82e10989)) (q (w 0xbbe22681a7095a 0x2cc222c24f0489 0x113427f840709f2 0x45c03a815688f3) (w 0x17ec30b85e101b2 0x56443c817102ee 0x11ee3c886830c6a 0xdf433f886d0882)))) (q (q (q (w 0x13c256449188f2 0x12443ea83270812 0x159422684790742 0x1a541b381ab06ce) (w 0x1f7c34480a3048e 0x6fc17741ab838a 0xe1c1ff8769034e 0x11ba0dfc7df0d12)) (q (w 0x6aa123c473061e 0x7140518565037e 0x6fe1b384408357 0x28c0d585450d25) (w 0xe1e3a686948357 0x19fa23cc5490d01 0x185c31a815d10de 0x101c0818121024e))) (q (q (w 0x49e051868908f2 0x5a4400836110c1 0xb0c34188030c6a 0x1a64432849f0576) (w 0x225c34a829705c6 0x48420587df081a 0xa5c17082e30846 0x49c0e285450d26)) (q (w 0x23b405185490d02 0x15940d5869105da 0x49e3ef86890146 0x49c0d5c5470d15) (w 0xcd43b041278146 0xf5a23cc44d034e 0x118c0e2449185f2 0x247c1e8449b824e))))) (q (q (q (q (w 0x12ce0828862893b 0x1272275c2bb0d05 0x108c0908821093e 0xa5c17082e310ca) (w 0x4861cd85450d26 0x2194221875108ed 0x1a4c14b834f05c6 0x4841cd86990a8a)) (q (w 0x126c2a48681038a 0x28c0d581270146 0x102405a83a48147 0xca400483a28243) (w 0x6ae297855a824f 0x245a0e2c75f0d21 0x28c34643a585c6 0x11de16186808147))) (q (q (w 0x22b224dc41b087d 0x127620384090642 0x8ec24e81030521 0x21fc348888f0cfe) (w 0x20b224ec0a30a42 0x1274283c2e30912 0x18d423b80a30d2e 0x127634b852111fe)) (q (w 0x223c284c26d059d 0x14043c8853d0d06 0xf7421f836303e2 0x1a3c26a843d07b2) (w 0x7c624a80a30d0a 0x7c434a83670f85 0x185c20e882c83e3 0x11fc3c8868302e2)))) (q (q (q (w 0x107c20e82e68a5f 0x28c29788808a63 0x1a5c20681f10a42 0x14c4242882c83e3) (w 0x5c42cbc617083a 0x239a2e5c7910d06 0x185e25384ad0682 0x148424e81f111fd)) (q (w 0x1ff20f8c68d0d2e 0x166c0ec449d911a 0x9bc0f586998b1a 0xb3c16880410382) (w 0x19fc11d828f0522 0x1a0c44782c30d02 0x1a5c329868f0f22 0x12423a8c4950c6a))) (q (q (w 0xc3c41640e181c2 0xf5c190832710be 0x36c1a4840911e6 0x21e423d85fb11f6) (w 0xd2605187510c6a 0x19fc291849d1101 0x28c3c8888f0d06 0xd9c21f447b8d2e)) (q (w 0x103423d86950ea3 0x1a340f886890692 0x1a4428f887e88f7 0x14be34b80a30a5e) (w 0x1d4e348851f11bd 0x11ec29786950b96 0x28c0f886890692 0x1eaa0f8c68d0d2e)))))) (q (q (q (q (q (w 0xcbc1a4c3d30b66 0x134445f83dd05da 0x1a2a23dc3af06ce 0x133c47141f183e2) (w 0x7c60f886970d26 0x11bc236802d036d 0x7c42a684768a5f 0x20b20f8c6970c6a)) (q (w 0x11de23f8795076a 0xdea2d9c8b30a5d 0x137c26e81cd1222 0x1444201849f0b97) (w 0x150423b82e305ca 0x11fc2d98795105a 0x134426586910d2a 0x122417347558146))) (q (q (w 0x1a2c3aa856a8ed3 0x12ec02781e68eab 0x1d523bdc4a7095a 0x173a3aac6971202) (w 0xf6421d45cf890a 0xedc4164791882e 0x28c3e1c47f0f2a 0x1f0c34847d59102)) (q (w 0x1a5c05187d50a3e 0x10fc0ae85968fab 0x1f5434a8367081a 0x1a543a9868d0146) (w 0x7c43aa86970faa 0x73446941f18d16 0x48609084028b2f 0x101a3a9c2850a81)))) (q (q (q (w 0x7c448247558236 0x1a5c2a186971202 0xb8c189882c83e3 0xa1c25c88d28fab) (w 0x20b42a085110b96 0x1a5423f87950a0e 0x1f7e26884cb0d22 0x1a54172847f1059)) (q (w 0x134426587df0d22 0xf842fd80a30f12 0x152c2908413121a 0x1f7e346869703e2) (w 0x1444172882b0b95 0x1e5441685410a02 0x1a4434a83a508fe 0x1a242b584d10996))) (q (q (w 0x152c34684130fbe 0x28c0f883f30d2e 0x144a1d2c6971202 0x132c3e545cb84ae) (w 0x242c0f847cb89a2 0x24041d286930d2e 0xe0c46d41f18d2e 0xe963e5856a8707)) (q (w 0x159424281b310d5 0xd8427147df8826 0xa5c18783d08feb 0x20062b283f68ffb) (w 0x1f7c401c8570d21 0x16ca3efc0a303e2 0x20ae348881f889a 0x28c3ef867f0a4e))))) (q (q (q (q (w 0xe6c3fe47df83e2 0x121411e82ee8ffb 0x1494348847f047b 0x200a177c7fd0d12) (w 0x13fa1a7c39b069e 0x149441548358742 0x1a2c177834f0d12 0x7c434680a30fbe)) (q (w 0x248c451868285df 0xd9c1b486950bc2 0x1fba1a7c43b06c2 0x8bc27347df82ea) (w 0xa9c24e44e7897a 0x20061be88008fdf 0x20ae209831b1225 0x1efa41cc1110ec5))) (q (q (w 0x11fc24484131002 0x1594051882b0d2a 0x20aa400c6930636 0x12f4469482b8aca) (w 0x17ec26184dd050e 0x28c21d834f06c2 0xfa4483434f8826 0x104c0f884e907da)) (q (w 0x130c27385e0908b 0x5a421f836106d2 0x1a0c279890f0c6a 0xa1c142852f11a6) (w 0x1a441a788450bf6 0x14341de84130aca 0x140441586950a82 0x7c434988010a72)))) (q (q (q (w 0x1a221a7c8570146 0x1a341a784e79176 0xcdc201434f85de 0x12c441848018682) (w 0x11fc232869509f2 0x1034349830f0f7e 0x20c429c482b87a2 0x20c62588463081a)) (q (w 0x235c422c33b05cd 0x14e4285880305e6 0xf4441588310d2a 0x1a4c2b284630736) (w 0x1a2c05181f109ce 0x28a177c2ef069e 0xd3e1778547074a 0xdf419081a71151))) (q (q (w 0x1a2c14b81b305be 0x27e3c8809e874b 0x15aa273c28111a5 0x200e2a3879185de) (w 0x20ae348881f0d25 0xd3c40184d1099e 0x7121a7c0a303e2 0x20aa0e2c2e905da)) (q (w 0x1f2e26884cf0f96 0x1e460f880a30f22 0x9742da83dd0b25 0x1a3c24a81c507a6) (w 0x972401c4e90d0a 0x13a40e288030872 0x5dc0b4806e838b 0x118421f8589002a))))))))) (q (q (q (q (q (q (q (q (w 0xfc43a84470b8e 0xbb41b388bf06ba 0x135411e869109d6 0x1a2423a87cb09d2) (w 0x1be349868b0ffa 0x17ec0ee84e70a79 0xc841f084ab09e6 0xe9414b81b306fe)) (q (w 0x1a24245848905be 0x27a0d9c68b0ffa 0x1bc34882ed08f6 0x6cc34a823d06ce) (w 0x1a1434787fd0d12 0x1a2c3e584e90ca6 0x152434085450d26 0x127c48f838680df))) (q (q (w 0xba441084ff062e 0xa5c1e888ef0f06 0x118c1cd830b1142 0x16c046409f8d1a) (w 0x10fc0b4889e8367 0x17ec3a9868306ce 0x27c344889707c2 0x151434985490d02)) (q (w 0xd3c3c8806f0d16 0x28c0f8868d05de 0x139425c8596847b 0x5dc45b425d89ba) (w 0xa7c2f082c30206 0x137c27a81fb045e 0x234c25c81dd0952 0x17ec3a982870d06)))) (q (q (q (w 0x9741b0843b07c2 0x1a5429c85410a1a 0x1a2c04f8689047a 0x152434085450d26) (w 0xbbc1a7879100de 0x27e05181f10d1a 0x106420b87cb0389 0x27c20684630d12)) (q (w 0x1bc2a286930d16 0x1a34177834f0f22 0x13e2037c1f10146 0x11342e7409f8f8e) (w 0x71625b82e68147 0x167a0f8c1f903cd 0xb9a10fc21f0b16 0x14c4204423d876a))) (q (q (w 0xa5e28187a884bb 0xa7e10b821b0b0d 0xf5216fc50b09f1 0x11fc40f42ef873e) (w 0xd3e05784528617 0x1d521c3c1cd09c9 0xa1c2a043a58742 0x1bc3434439890e)) (q (w 0x11861c283c880df 0x1ba231c4e90a0d 0x11343b3406f9156 0xa4058818e88f7) (w 0x1ab426786a089cf 0x44e089865889d7 0x17f213dc27b0d65 0xfbc337458781b6))))) (q (q (q (q (w 0x1e841f785868b13 0x113425645878d66 0x44e08a81128b17 0x1a6a2cbc21d05a1) (w 0x15142c0459f8a92 0x42c08680008b03 0x9e415582ce8bc3 0x34005865884f3)) (q (w 0x13443504653800e 0x18ce08886328cdf 0x100a340c25101ed 0x11ba347c409016a) (w 0x12bc3fa46918362 0xadc15a86528d27 0x50405381448d2b 0x1d560e581b8814f))) (q (q (w 0x1e460d3844d11d1 0x1ea632c87831069 0x1f1e11f850d09f5 0xfea230c52108c1) (w 0xa0c32947cb8636 0x209420347f584fa 0xf4427383d68ffb 0x1ffe3ff84729007)) (q (w 0x64a40fc33306f5 0xecc4224825815e 0x13e2415c40b0812 0x13fa418c4ff088a) (w 0x93c27f48358736 0x13fa422c39b09f2 0x215e1cd8845048a 0x203a42cc21d10a1)))) (q (q (q (w 0x72c0db480f858a 0x181a430c46d08e6 0xe64173486382ea 0x21ae18985408733) (w 0x129a346c80f0d19 0xb9a0f8c4ad03e2 0x203c343486d914e 0xb9a343c68d0852)) (q (w 0x1fdc29e468d85e6 0xb7422a87f0901f 0x94013847288ab 0x1fc623f846e804b) (w 0x12b2437c48909b9 0x220a43ac4a9066e 0x1f3403748798ade 0x6fe2bc81be8f9b))) (q (q (w 0x21fe06985290791 0x1b5431d81670bcd 0x1934082862c9103 0x12e4254488d8d8e) (w 0x1a942948706911f 0xb0c16087cc9127 0x13e405b8453112f 0x1a1c037445389f6)) (q (w 0x114e229853c913b 0x16b2442c5491109 0x197244fc00b000e 0x228e006800b000e) (w 0x34003800b0b45 0x13ec45e8784914f 0x22ae1b4843e9153 0x1d8a456c24705f9)))))) (q (q (q (q (q (w 0x113423948b78636 0x1b6417686d09177 0x231e226846e918b 0x181a469c3b30745) (w 0xcaa46dc72307de 0x2352470c40b1052 0x228407148d58a02 0x136c1bc48e387aa)) (q (w 0x229a26dc33d0626 0x76c44748e783f2 0x23b608f840891d3 0xb941bd48ef864e) (w 0x11b418687da91e3 0x3e2246c48d08de 0x22f417348f3806e 0x18e4321837f047e))) (q (q (w 0x15242a3864b0c9e 0x137a47dc5450a86 0x14409648ff88fe 0x1f7e34387de9203) (w 0x18da443c57d110d 0xddc17349058a46 0x242623f8648920f 0xe9c48a800505fd)) (q (w 0x243620986429217 0x6c4122800903e1 0x143444a88a71223 0x245e22684f909fe) (w 0x11ba48ec8b3114d 0x24442374923890e 0x7e444a88a70906 0x11340d384ad0f22)))) (q (q (q (w 0x80c0a186149223 0x12bc262883b040a 0x124c29749258a8e 0x24a61ea82fc924f) (w 0x229c0f381b1048e 0x24a2495c053089a 0x6840ed852f061e 0x2dc12080af1256)) (q (w 0x2192495c44d000a 0x19e619482e50cf2 0x912496c44d00a6 0xb9c1cb84f90a1e) (w 0x168c17b892d0642 0x24ae029844d1256 0x1134190884105cd 0x1e0c14e82f70cf2))) (q (q (w 0xa76029844d1256 0x19e617e80050745 0x24ae17c839f0b45 0x24b617383210cf1) (w 0xbdc3b083a10b45 0x22f4495892d05c2 0x128c029829d09fe 0xc9c2d1429d889a)) (q (w 0x49e093892f8742 0xb8c17982f710ca 0x24c6226829d10ea 0x24a600280af1251) (w 0x22bc0d0888f0925 0x24a42d182f910e2 0xc9c1cb84f90a1e 0x24c417388bd0952))))) (q (q (q (q (w 0x24a6226829d10ea 0x249431c82c10a5d 0x12a4453888f0926 0x113443a82e7107e) (w 0x18d2492c6510ada 0x1314241846f0362 0x143c1dc89250342 0x14417e839309f2)) (q (w 0x24a432183290006 0x12a443a893105ce 0x244214ec44d053a 0x22f41c984f90a1e) (w 0x249a488c44d05ca 0x91427d49258346 0xb9c25b89250a2a 0x78c0f282fd1222))) (q (q (w 0x12b40d380030012 0x2192492c44d053a 0x113417c892b1222 0x19e44324911853a) (w 0x222431d4679889a 0x17e415e82770c8a 0x18e40f3863701fa 0x15b411f8249049a)) (q (w 0x12b40d381f910e2 0x19e422688bd05ca 0x244417e80210056 0x19e614e8651124a) (w 0xe5c27c850f10e1 0xf8c2c9488985ca 0xf4c1e385b507b6 0xdf404885df06d6)))) (q (q (q (w 0x1ecc2498865039e 0xdfc1a2833d0c9a 0x8444482e7065a 0x1ebc45782fd004a) (w 0x191c31e86410262 0x194431f82e9092a 0xa7425681a703f2 0x9633c83f3089a)) (q (w 0x94410804f1221 0x113414e84ad0cf2 0x12b40f18634804b 0x219214ec44d053a) (w 0x201431b432d8742 0x2ac07e85f907ca 0x21943c2856d09ce 0x168c196809f0a02))) (q (q (w 0x91c32087af053a 0xb8c17982f70622 0x962268651004a 0x69c25681f91239) (w 0x113417082f7024e 0x27e012850d0a16 0x21d40d3848711cd 0x27c173892d115e)) (q (w 0x1434285844d1256 0xb448b409f804a 0x7e4453848708de 0xa76012844d034e) (w 0x18fc174874d0c89 0xccc19b86550c9a 0xb9c43a829d062e 0x1134012850d0a16))))))) (q (q (q (q (q (q (w 0x19343d98836853b 0x11340d0852f11d2 0x18dc294891d0a92 0x190409887830c72) (w 0xa7424282f305ee 0x1134286809f09fe 0x2dc122409f804a 0x113404f8452853b)) (q (w 0xb042d9409f804a 0x225443a82e7090a 0x1134285850d048a 0x9404f80090006) (w 0xcb6012844d08a6 0x21d417382f3024d 0x13fc04f8003095a 0x49e226832d117a))) (q (q (w 0x143409381df1239 0x9404f832d09f6 0x12041734025889a 0xb843c8409f896e) (w 0x2182093c09f0926 0x94226800303c6 0x2dc0da85a283bf 0x1f1c27c84fb03ce)) (q (w 0x6d40f3432d8a1a 0x13ec05b823f0b46 0x143c093436b89f2 0x128c453832d06d6) (w 0x113423981cb03f2 0x49e0ef80250ebe 0x79c15d875b0c75 0x15b4280875f08ea)))) (q (q (q (w 0xdac3d886370ca2 0x11cc0ef81a5065a 0x19121edc44d004a 0x1e4c2a483f70826) (w 0x168c497839f0c86 0xdf41ed81b50eda 0xcb41b5850f10ca 0x942268473034a)) (q (w 0x49c0d3831703be 0xdae0028860865b 0x229c0ed83b50746 0x11cc3af81cb065a) (w 0xc84401844d004a 0x22f428a848505ce 0x69c0ef829d09f6 0xcb445381dd024e))) (q (q (w 0x1d7c22684730396 0xdac1224127804a 0x77c09384fe83bf 0xcb445381db03ba) (w 0x1d7c22684730396 0xb041224127804a 0x145427d8635034a 0x11cc0e5849305c6)) (q (w 0x13140d280250ebe 0x113409384a910ea 0xb9c285845283bb 0x21d4012875f090a) (w 0x7760ee844d024e 0x17e413b80cb0ffd 0x2184014801f01fa 0x77e320863708e6))))) (q (q (q (q (w 0x168c02380510285 0x20ec30a81df036a 0x18e41c983970c86 0x92412684f90f62) (w 0x15b447d823f0496 0x229c41f88bd0a1e 0x1204447809f0ca2 0x11cc0e581dd08fe)) (q (w 0x12bc25680250ebe 0x77622681270952 0x27c45382411179 0x1d7c23981cb111e) (w 0x113409384a9004a 0x142c23d41df83ba 0x1214173423f85c6 0x13e411f8865053b))) (q (q (w 0x21d4012875f016e 0x77c0ee844d024e 0x14540d284c4816f 0x13ec45e82e7090a) (w 0x12a443a81df016e 0x1134012875f024e 0x2de0288132804b 0x18e2093c1310ad5)) (q (w 0x12c440741dd8a92 0x15c42b986d483bf 0x180c1f086f4847f 0xf4418787be865b) (w 0x1ec4293890886d7 0x2bc22243db8c6e 0x22f41c983d509f2 0xf96012864e87c7)))) (q (q (q (w 0xc3c2a044458c92 0x5dc322447b87a2 0x1a820b2c1650bbe 0xb9a243c6af06ce) (w 0xaf433f44a38a22 0x8ac11886528b67 0x18d619e84aa8b6b 0xa42323c1670d4d)) (q (w 0x15241548679820a 0x1db605e81008eb7 0x191e15f86470c6d 0x4ea3c9c2810ed9) (w 0x1db407c825102aa 0x36432c4155817a 0xedc2e547af81aa 0x5960b288808b97))) (q (q (w 0x19f23e3c57310a1 0x15b414b467d801a 0x16062b78580852f 0x11823ffc43510fd) (w 0x10c43bb442d885a 0x9e62b682788863 0x6fa21ac43511b1 0x63422a41bf8852)) (q (w 0x11562bc8750831b 0x552230c57b10b1 0x15e446f415582f2 0x15ee2b9855a8af3) (w 0x10fa3a8c5751191 0x131c41b4777884a 0x10ce21983c69007 0x1152402c5750881)))))) (q (q (q (q (q (w 0x10a42bc44558852 0x1d9621787648af3 0x1d4224dc5710935 0x1514401475182ea) (w 0x1fbe2be87ee9007 0x13ea24ec57d0939 0x101a407c8bd0a2a 0x113443e4837881a)) (q (w 0x11a43aa483b8ebe 0xbb42194469805a 0x11bc12384928867 0x129c02981e68eab) (w 0x21d426248518952 0x22b423948598952 0x21fe281871290fb 0x652440c3ff07a1))) (q (q (w 0x2226003800b001a 0x144a447c00d031d 0xe6c27c4513876a 0x229e1cd88a0912b) (w 0x22e2456c41b08a9 0x20cc29e48b9864e 0x20de1be88369193 0x23561fc88d50ab5)) (q (w 0x236632780250c95 0x208246fc54309d9 0xa52473c04f00a6 0x3a14ac4090206) (w 0x23ee006800b000e 0x242600680070321 0x1892488c48b0a81 0x11fc2974917820a)))) (q (q (q (w 0x1be418d8716923b 0x249e2a687e2924b 0x175248bc111122d 0x149c39d49298636) (w 0x34c06386049257 0x8ec2918266925b 0x4240888614925f 0x17f406486a29263)) (q (w 0x58c2f840c9925a 0x1c2d5415f82be 0x227a496c00b001a 0xc3c3a5489f801a) (w 0x24d6186874a9267 0xf5249bc0d304d1 0x5841674939904a 0x1040ec493b84e6))) (q (q (w 0x38a0ecc28f0522 0x38e00480030502 0x1c4a49ec47f0a81 0x15aa49fc5230a52) (w 0x2412249418d0e 0x8140ff80929287 0x251620b85a8840b 0x16ba466c2ab1199)) (q (w 0x12b24a3c419082e 0xfac4394949864e 0x251620c894490e7 0x640ec8197030d) (w 0x61e40c823b1022 0x4ea04ec09d0315 0x21fc3f5418b80ae 0x1c320cbc5490e26))))) (q (q (q (q (w 0x1fae293893f089a 0x188a0ecc59b03b1 0x104c20d8707074a 0x16340ec441b881a) (w 0x1636263887883b3 0xb3a2cdc8c30de9 0x15942ad452d8a5a 0x1f5c2b5452d8a5a)) (q (w 0x21fe086857e9023 0x1c4a461c2130f8d 0x14f43cf47fb8ff6 0x252e368878f04da) (w 0xa9c38a879f1095 0x248a4a6c6d102d2 0x253e22689238362 0xa9c4a8c573059d))) (q (q (w 0x15cc2a4881092a7 0x253c38685270856 0x252c4a6850d0cce 0x1c3c0ed86d10d46) (w 0xa9c2a486a30ff6 0x1812408c1d30da2 0x1c22302c6a31276 0x1f9a408c6411022)) (q (w 0x1f243f3c8ff03f2 0x166a4a5c45b0e22 0x1b4409885730a92 0x1264104894a8b37) (w 0xa6c2cd85690efe 0x74c2a484fb0886 0x126635d8811092a 0x252c11382230ccd)))) (q (q (q (w 0x166c40846678e22 0x15cc441459b8d76 0x23dc33341318262 0x1dfc293850d0e1a) (w 0x1a8c24c85010b36 0x1b4415385730a92 0x1fec35d8811092a 0xa9c2a486a303a6)) (q (w 0x13ea24cc6bb0da2 0x1f0422684af0fee 0x166e15385730a92 0x1b442cd87d70261) (w 0x199e2a489408b37 0x166c38747f78ae6 0x12a428088088b37 0x166c3bf87eb08a6))) (q (q (w 0xa9c2b985490d46 0x1722254c70f0da2 0x65c00c81ad0bc2 0x1b9422488190522) (w 0x24fc15385490cca 0x1c543cf87130476 0x61a0cbc6a30da2 0x1042c185990b3a)) (q (w 0xa3c1488019019a 0x1b9411d82651032 0x1c4c15385490cca 0x663eb845b127e) (w 0x61e25b83210955 0x15043e484cb0de9 0x116c0cb801904da 0x6635186d10fae)))))))) (q (q (q (q (q (q (q (w 0x52e40c814b0521 0x5a43e381eb03b1 0x19943858709110a 0x49a0cbc2a70a92) (w 0x1b442b985490032 0x12a4351893f0c82 0x76626786f4824f 0x1a8c38685270261)) (q (w 0x1c22098c1d90da2 0x190415385730702 0x24f40ef871084cb 0x9b415385730a92) (w 0x1b4409882650f3e 0x16f41c54127824e 0x13b4278858f0a0a 0xa440ea810b0222))) (q (q (w 0x4c61538549110a 0x15242b5823b0295 0x190436882a70ae6 0x52e3518713127e) (w 0x344135801502a1 0x75c0ea810b031a 0x2214148813102d2 0x199438586870e12)) (q (w 0x5611d82a70a92 0x49e35d8499024d 0xe8a098c1690e11 0x254a0c6c4ff117a) (w 0xb1409341d584ea 0x4442a48290824f 0x77e33c862283af 0x996286827f0a79)))) (q (q (q (w 0xb42093c2bd024d 0xa9c2b982130262 0x9fe32086bb0da2 0x12043af830d09c9) (w 0x40c1bf884105ce 0x1c3c3888847089a 0x1bd43eb84cf0996 0xa9c11c81d70e0e)) (q (w 0x3921c5c6bb0da2 0x92407d876d003a 0xe2a00ec241049a 0x9fe093864104fe) (w 0x1aec13f81d90031 0x3442bf40198c82 0x344033815083b3 0x85413785850afe))) (q (q (w 0x15cc3e383810432 0x211c085810d054e 0x5fc34387090bda 0x1a8c332870b0dca) (w 0x56435d81270472 0xa9c2b98604842b 0x9fc10a81de84ff 0xa9c09382390a92)) (q (w 0x85635d86410da2 0x1b421c5c261059d 0xa9c0eb44998fee 0x106c00e824483af) (w 0x190421586bb0fde 0x118623086ba8837 0xe9407c80370a61 0x7412280af0152))))) (q (q (q (q (w 0x75c38384610bda 0x1aec09382390c82 0x7420d8710803b 0x12643bf85270e1a) (w 0x1aec10a81270d46 0x15240ef86d10032 0x1b4415381270472 0x4c438486bb0c82)) (q (w 0x1aec13f86410da2 0x65a00ec6410da2 0x52c138826f002a 0x6400e8713127e) (w 0x49c11c86a30c82 0x5616286bb0da2 0x5200cc42b0ead 0x15dc4064015857a))) (q (q (w 0x49e2be82d0803b 0x19e20a5c2871221 0x15cc2844197854a 0x1a220efc2a703af) (w 0x42c43f4015802a 0x76606681d8842b 0x190213fc57d0701 0xa8449342a58192)) (q (w 0x104c08888d48703 0x152408887990a92 0x16442e183f08837 0x7cc0ff84aa87e3) (w 0x139425e876888c3 0xdd4483449989c6 0x24a25ec4990953 0xddc27244ed80b6)))) (q (q (q (w 0x103422a45058902 0x7160e284e28a13 0x1c0a2bbc275059d 0x1c722bec741099e) (w 0x1c822bfc5450a8e 0x104c391458f8a86 0xac415986528b23 0xace1be87fe8563)) (q (w 0x166616b82db0799 0x163a25dc4bb0955 0x150c3a045478a8e 0x943e7458f8a8a) (w 0x14042bd40258fa2 0x1676294888a8b37 0x16f62f788ab0ded 0x170e10181fb11fd))) (q (q (w 0xbae17583dd0fb9 0x172626784c70e01 0x10f41b883df0e8d 0x14943554371887e) (w 0x8cc27245ed8a52 0x184c13d85fc8c0b 0x184c2eb860084f7 0x32406585f88baf)) (q (w 0x133c3064613877a 0x2c48446238c06 0xefe1df83f88ccb 0x19e611782330cf9) (w 0xefe21e83bf0299 0x192a37ac3270955 0x104c3bb47098eca 0x1c5620985ee8e17)))))) (q (q (q (q (q (w 0x15de31b85770ca1 0xefe0888553077d 0x18c23a0c1050ba1 0x1a923abc6190a3a) (w 0x13b23bbc70701a6 0x23344a344ed845e 0x93e127867c8f3f 0x4f23e4c5490d8d)) (q (w 0x29c05b47d780ba 0x2fc09e40b7868e 0x120c27247eb883a 0x2de05b81408fef) (w 0x17760b881770bb9 0x111629385230889 0xe0e1fd838307f1 0x1fee140850d0a79))) (q (q (w 0x1ffe37f84b10e01 0x202635082750e09 0x17b438685270d45 0x1c00685be8bdb) (w 0x45400745bf8016 0x2036209871c8d47 0x80615c82010279 0x15aa408c81f0ca9)) (q (w 0x143429d48198f76 0x211e0ae861c8a77 0x199243fc54d0d69 0x73e0e781f383e6) (w 0x2c00685230b59 0x193a441c653000e 0x147c3554885920a 0x24ac358488b8a46)))) (q (q (q (w 0x147435248cd9116 0x15443a148d58e46 0x154431c48f78d96 0x6dc3aa49078c96) (w 0x242633e818c8eab 0x15aa488c5490d89 0x15243cb492b8afe 0x111622286368f2f)) (q (w 0x252e31c85530c85 0x1b22451c5491145 0x1b2a2a1c5490a86 0x18024a6c69b0a3a) (w 0x17e24a7c16902c6 0x1d1a4aac16902ea 0x182a4abc6af0a3a 0x24224acc5fd0a4e))) (q (q (w 0x1f2a484c00d1112 0xfbc365454f8a9e 0x162c0fc81a68f97 0x1f2e3e585fe92b7) (w 0x17e60b381730bf1 0x17e42ef81630bb5 0x1c1c292871a8bb7 0x17e61f0860a8bbf)) (q (w 0xb52383c7ff0ab9 0x24423ffc1810456 0x40c43349118a8a 0x1ffe15b87fe92bb) (w 0x1cea4afc33b0841 0x1d224b0c5170a32 0xda42fb49638a3e 0x258c39e49658e06))))) (q (q (q (q (w 0x11543a2496192c2 0x7960f284ac92c7 0x223e0058007111d 0x259e35c85530ded) (w 0xb9419086170241 0x183c1f0871092d3 0x25b62c0871e92d7 0x130425f833d0409)) (q (w 0x12fe21788f8840b 0x24da215c42b0965 0x10a443944b38a52 0x13062ba85348853) (w 0x14b21b8c42706e1 0x153414a44278ac2 0xe0e2a58382852b 0x10a220dc4250835))) (q (q (w 0x10bc2a744258aea 0x12f611784bc8853 0xe0a296c37f12d1 0x15c420d4383885e) (w 0x10be17188f08837 0xa4a2a7c1f90cc9 0x12c439348738206 0x1b0c17686b891e3)) (q (w 0x17942a985ee91f3 0x18a4084871a926f 0x1aec1ef86be8213 0x1ce426887008d77) (w 0x25a62b5874f8e9e 0x25be39284d10df1 0x101a475c2e911d5 0xe6c20149718736)))) (q (q (q (w 0x25d61be87be92e7 0x1b1a4bbc4cf0df9 0xf7c39449798a9a 0x1b2a4bdc7470e22) (w 0x154439346bb8d76 0x2174314497d8d7e 0x64442c497f8c92 0x253c4aa863a9303)) (q (w 0x1ad40ba85fe9307 0x62e0bf818a930b 0x19ae32e85530cd5 0x2522423c8470c75) (w 0x5fc09d494983c6 0x1ad42a986d2930f 0x5c40b486149313 0x5a431f4615908e))) (q (q (w 0x5a432448478d9e 0x5a42d1498b8db2 0x5a44c445a38cc2 0x1b1c2a9871e931b) (w 0x26460bf8092931f 0x6540cf8193101d 0x1b0c26886b88327 0x231646286ce9327)) (q (w 0x23e24bbc9770e6d 0x134437f48f98a92 0x13fa266c977099a 0x252a4bbc0b3016a) (w 0x20fc210494b931a 0x18740b785e6931b 0xa9c20d416f8bba 0x179e19184028bbb))))))) (q (q (q (q (q (q (w 0x4824cac3910f7d 0xbfa4cbc2e5066e 0x179c424430f861e 0x212419384028bcf) (w 0xbe401484729333 0x8ec3fc499b8922 0x2676063892e8ff3 0x214a152c6130549)) (q (w 0x7c0db4613862e 0x11c418a87db0416 0x13f200fc48109ca 0xf5429e820b869e) (w 0x214e06f82ee8fb7 0x26060ca819d1301 0x23c04a81fd00c1 0x267e346874a80c3))) (q (q (w 0x1efa2cdc59b0a71 0xa242a049a18726 0x1e54459847f0a22 0x269618683d09347) (w 0x1ab24d3c2730f19 0x175c34e49a98a3a 0x1724265873e8baf 0x26b600e86ca9357)) (q (w 0xf5a4b6c96d0e39 0xb3a013c0270046 0x15bc3a349af84f6 0xa9c2bb456d8ada) (w 0x190c384863e9363 0x226e343889a8e13 0x226a4d9c51d0ec9 0x162436a49b586fa)))) (q (q (q (w 0x26ba2c4c6e10c02 0x162611f8589054e 0x1b4c30388db0fbd 0x1b622c4c5890e2e) (w 0x257a3efc69d0a4e 0x175432248db885e 0x19124d7c727124a 0x57e2ed860902be)) (q (w 0x1e3a2edc9b10c75 0x211c37c49b184ea 0x26de1ed856a908f 0x26e639381690db5) (w 0x1c224ddc1690da5 0xa9c38343db87b6 0x17aa383c23f0d9e 0x17ae37c86cf02ee))) (q (q (w 0x1c262f781770da5 0x19324d7c9af0e2d 0x26ec32149bd9252 0x26fe4dc864a9377) (w 0x15aa460c6871181 0x2706343856d11aa 0x1f7a43cc68710f1 0x1b4a4e1c95902ea)) (q (w 0x1a1c21e486390c6 0x1b4c153896c938b 0x26a64d4874292db 0x10a24dec9bd0e3d) (w 0x1152146c31b051a 0x1a1c448442982d2 0x1a9413a878c9123 0x272639189c78ae6))))) (q (q (q (q (w 0x272e34382c500dd 0x273617082e30841 0x1e52455c6871155 0x1eec3c449cf8a1a) (w 0xd0446184e293a3 0x20c24e9c4210676 0xf441ea846501ae 0x1e5c20689b493ab)) (q (w 0x27543df49b58516 0x10342ed8589136a 0x59411f89cd0516 0x226c1ed45899396) (w 0x162446b87bf06fa 0x8fc4e6828b0f2e 0x236c20689cb109a 0xf6c2de871687b7))) (q (q (w 0x272c0b2823f081a 0x133c36d43db8d0e 0x133c37b45898d9e 0x177437c45bd8e3a) (w 0x133c2ee872691b7 0x96012858911b6 0x10343e3821311c9 0xa9c11f828b0f2e)) (q (w 0x176c11c885a91b7 0xecc1db88cf09fa 0x1e5c46d833b0842 0x176e153823f0516) (w 0x176c14d883f13a5 0x6ac13f45db9396 0x1f320d5c687087a 0xcec1a084e30452)))) (q (q (q (w 0x1fbc14d883f0842 0x1c5c32181ab0e46 0x1e5c20682a70bb6 0xf6c11f89cb0516) (w 0x24a436d443d8d0e 0x10f436986cf0c76 0x213221ec9cb081a 0x22422edc687136e)) (q (w 0xcec21088cf0f62 0x272c14587970bb6 0x24a44dc45db847e 0x8a416347b1881a) (w 0xcec1a084e310b7 0x176c14d883f0842 0x211c1ed828b0f62 0x1c5a1edc9cb087a))) (q (q (w 0x10f41ed85db9376 0x942de43db9396 0x2632012c9cb07b6 0xf6e23c844d0682) (w 0x202a21ec79909f9 0x11e61458797081a 0x111632284450f11 0x10841d983b70879)) (q (w 0x1e5c46184e30676 0x11e408882a70516 0x9411f89cb088a 0x1114012443d854e) (w 0x149c35344459396 0x5a444884798e4a 0xf6c11f843d088a 0x25d444d443d804a)))))) (q (q (q (q (q (w 0x27341458797081a 0x272c21e863b07b6 0x9b4464443d804a 0xcec3ec444584fe) (w 0x6ac22287228f33 0x190c36989bb054e 0x1e5c206843d0e2e 0x6ae11f89cb0516)) (q (w 0x10f636784d10db1 0x111637b84d10e35 0x1f3c4b7843d0bba 0x272c01283db0356) (w 0x235c467895e804b 0x17761d987be8357 0x1ec619a84610f31 0x1f364e582bd0f99))) (q (q (w 0x149c3524025804a 0x202e2b688908fb3 0x230e37085190db1 0x17262e489ab0dfd) (w 0x16044d4480b9016 0xa9c20688c992ae 0x25b440587bb1016 0x1bfa405c025081a)) (q (w 0x235e34387011006 0x1cfa46dc8791379 0x236c39388e58af2 0xa2c3cb88d7057e) (w 0x12c414648d78b92 0x23244ab89a9051b 0x1e5c20688d70f36 0x202c01285c90516)))) (q (q (q (w 0xa2c3cb85c91382 0x1d3c448480b804a 0x202c1ed89689193 0xa2c3cb80250ada) (w 0x202c1ed87810d0e 0x202e038800e8adb 0xf6c01285c91121 0x1b6a448c0251192)) (q (w 0xa9c36786dd051a 0x16062c089bc851b 0x1cfc36d84290c95 0x272c4d787070b02) (w 0x1e5c20683db051a 0x22442b480250516 0x1bf429386a0851b 0x1cdc29386ac8853))) (q (q (w 0x1c1e15387de8b03 0x1e5c417840d1065 0x27342b680250516 0xa344488707051a) (w 0x15bc2b986dc851b 0x13e2146c025051a 0xa3227cc53908ca 0x149c357428d8f9a)) (q (w 0x149c2f1456d8e72 0x10341ed896c8e0f 0x10fa39bc28d004a 0x15be343871f0ade) (w 0xbfc39cc0271169 0x1c2443180db07ae 0xd0c2b781591376 0x1efc1d984210676))))) (q (q (q (q (w 0xd9c4e68737081a 0xa3438f86f70e2e 0x244a012c7cd004a 0x10fa146c31b0d0e) (w 0x23c439443438d0e 0x1bdc1b3871e8adf 0x1cde3ec871a8e13 0x7a1fcc68707f1)) (q (w 0xbd43b8401f85e6 0x1f6619d84dc8e7f 0x1b54313815b0c89 0x2bc27f415b8c2a) (w 0x1c9a3efc3d51062 0x532417c6f9099e 0x8a4282414d8d0e 0x2ec06b80f88a0b))) (q (q (w 0x218e2a9889a9067 0x1b72448c0730b45 0x1f1440c476b8ed6 0x15cc36947c58d0e) (w 0x226e16086bc9033 0x1a6c4d981ab0d95 0x9435c86c5047e 0x6ae012889b0582)) (q (w 0xf520a7c687029d 0x6ac03748b58766 0x10a42b541ab8d0e 0x15ae343823f099a) (w 0x232634384cd1255 0xc6c4ba868707ed 0x15fc2b588c90b02 0x6ac4e6840d047e)))) (q (w 0x1a94343887a87ef 0x13341fb871b1032 0x6ae3e6857f0356 0xfde17c81b508e5) (w 0x1b14363828d0d7d 0x28d8d72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,67959012582317134502898406325194252306),(10,14362820694),(12,3579078210303484485654),(14,544971292731113504),(15,1085494518219407561),(18,1094496220117393467),(19,14429577351),(48,515044717463179285298995609736),(55,1425502),(78,11289920815357093109783),(79,8892398125847945208020),(81,9187573052624927908041),(83,8117414157133615882380),(91,321263112565330333312722423503567937839244),(100,117657944973335),(112,127008022716551),(113,9187311814154826997899),(132,8486484144393913065499),(137,716158662817660982),(144,8929215044004330766538),(147,436884902009765920),(151,981886983952629915),(152,963817603619627039),(165,136905372278937),(166,17594266632214),(167,17594266632206),(170,6678437513345541177480),(173,105563720744993),(175,86871620321313),(178,105563720646689),(183,864776900026572833),(195,1085496717511073962),(197,56825306493165181198278795),(198,8966135553199758000274),(199,91819019944070),(200,94018043199622),(201,1117026308049682566),(202,124804368777350),(203,4501298320399858393117),(204,8966104026352293486731),(205,92918531571846),(206,95117554827398),(207,99515601338502),(211,1094504467595583690),(213,8966203115990731669719),(214,194620672491619),(217,53199119357155448965939336),(219,95668787273862),(220,126455112851590),(222,6855746634341390205314186816946246),(223,508960090113040416),(226,8892389106002628772016),(231,128105185681579),(232,16712106153),(234,544971292999606304),(235,101709188136992),(236,117570471175457090184601610),(238,102265185591326),(239,101709188128800),(240,1062978718233223343),(242,1058470170803527819),(243,837765199746654346),(248,8670987639222433071242),(249,98967926169768),(256,4462605538907061055616509398958228),(258,8855504637145870639246),(261,9003105598140916899991),(266,117570471193471488694116358),(271,277328793864097631546246447120),(282,9150679564477508780242),(283,7084382987553988771984),(286,134704336044232),(287,1572993),(290,102266662445202),(291,127008761258150),(295,134702188298408),(302,986399382491603098),(306,136905506693301),(316,66524815990816),(317,136349642924089),(319,436884902009831455),(326,594281948950367676060482101306),(330,66499000662499239999717418),(331,66528171753532),(333,15705358563),(334,1121524415823773900),(335,123616834470152191827386402),(338,963857191876878359),(344,851283145185796150),(345,950307905725718559),(358,35738087784496),(367,1121529913046376658),(373,4353868498393367126038),(375,133605092409491),(376,6612337908430164117279736798462024),(384,4722915985802033373243),(389,9187573055923731357870),(391,128108541304966),(396,2028466290842674116885172300431366),(398,1099011915513651410),(399,12175328519691929477130),(406,963853889651286094),(412,62871706699349633019265160),(417,576514084792041504),(420,1226685282260015467361762109561884892551757890),(423,102266997989527),(437,128108541436114),(440,614090799757528876717321748497),(447,1085496717980950733),(448,851243555451494426),(449,2332724720236450689190755142156294),(451,1085495067505270953),(453,38690016845524641283047447),(454,12470512451469814947858),(455,12470512453668838203410),(460,986404330562715795),(466,1094495670428213395),(477,9003002017000365203609),(479,2596388618048186549767325564010527),(489,6693467548053696636604553487810630),(493,1094503917571252442),(497,1094498968695120058),(498,1058472916629209118),(504,2434136767347830231678982132613144),(507,1040455773166362759),(508,549489738181656602),(525,8965554519018503102495),(530,544988886527975456),(531,4464648044775266025504),(532,15436013646),(533,436881601528569878),(534,517963990832963606),(535,14295900304),(536,409860003831472142),(537,4353895520541424107599),(538,391843406298734606),(539,355801964828901393),(540,136904701190297),(542,126456723005504),(546,126458467835994),(547,194621209395299),(548,544971292731129894),(549,436879402505281550),(551,16242262243),(552,16242229475),(553,136905574211810),(554,508960090381475872),(555,13282160193960348811304),(556,118211795427475),(559,133605092925590),(560,129206173704365),(561,136905372541043),(564,15637995687),(571,1121529364297343187),(572,15436013664),(573,1121514518809747640),(574,436897547735801887),(579,131947905556534),(582,1085494518957547689),(584,127008022642823),(588,9187564032779745624237),(589,436900846270414877),(590,5050916748227246663339448310661152),(593,1121531011081502901),(596,132505379938449),(601,391843957598109727),(602,409860003831472150),(605,1058458625931321514),(606,1121528812594897041),(607,481935193277063238),(608,4464643554371925901368),(609,1085496168627699916),(614,15705358447),(617,14905473675745592918094),(621,15906709713),(627,116009685147786),(629,15704383542),(630,72845455256526777952116878),(636,9187577560622601748679),(642,1085494517279613073),(643,136905439977673),(644,995357646566055968),(649,134706416476340),(662,8929282601847367581901),(663,1044962122310992040),(664,121510733349021),(669,1121529913448792245),(673,16241868923),(675,16242131067),(679,130304208887976),(694,131956831346800),(695,131957099700320),(699,74959230563730791508213790),(700,549504033309335631),(701,549502932388159548),(702,133056611369071),(703,15705260155),(704,128658296463466),(705,14942159955973048975366),(706,14315123789751604543522),(707,9150301215920327696438),(708,128655746261056),(709,1094503917571096746),(710,531486885618106427),(711,16242262139),(712,1117012562409168989),(713,14647165200672710262850),(714,990912324880752787),(715,4722875425365692776465),(716,531476438915244054),(717,9187523450897290502204),(718,391843957598208031),(719,12483256374),(720,3350835),(721,58034269170230913495998497),(722,2028448957264014187361744988487686),(723,3318099),(724,14942313105852063088706),(725,1035908187906162790),(726,1089951383434608754),(727,15052993570294320398402),(729,1581110),(730,869293696008462390),(733,3187027),(734,128657491091546),(735,1080962878159519856),(737,1121528813870096557),(738,1116972981198831736),(740,16108044399),(741,134706416558269),(743,1121523315976626377),(744,391843406298734618),(745,508960089509019662),(746,414381198463688735),(747,1116998270905221177),(748,1090000867430719627),(749,981890282486972449),(750,1035949424760234184),(751,1035947775424913498),(752,123615100291544634567647238),(755,1053963273782313099),(757,105562780581921),(758,15436791927),(764,8486186877131357364311),(770,1085495067505139857),(777,124808193777771),(778,864778000343506977),(779,1080993118353596618),(785,128653061906456),(793,3579078221300412702737),(794,1058460825156141226),(803,106106496229393),(809,98967590600758),(810,1121528814205984976),(812,80273610948662),(814,837749804301860922),(816,864771402066083904),(818,98967590625448),(819,70376663924795),(821,8043618165941666365563),(822,80273610948704),(823,7449927734),(824,396364600662482975),(826,4243165518152532975642),(828,1085466478256726161),(830,98968060395688),(832,57128423418805974448898184),(835,95),(838,1040449725651321031),(839,120960977551507),(840,1044962122311000233),(841,132502963200081),(842,869298643206905910),(844,262473513392650549699564290058),(849,70728027219221609805037674),(861,1117010367815032890),(890,1062978719373934731),(899,79172823998480),(900,1080983763846643793),(901,576514084724932640),(906,981863890114289680),(923,126458467901530),(924,64987437370481044064665735),(927,118210990121095),(928,3209999211442194341917),(933,133605361377478),(934,508960089509019718),(935,16108011631),(936,544988885588344857),(937,136904768495769),(938,74962256293718159831400582),(939,136349911801884),(940,1117024659184681049),(941,32438948716573),(942,837722313356206107),(943,1094503917638443206),(944,1062978719844090060),(945,53332421459994),(946,576525630670856271),(947,9150666051479267770566),(948,1121528814004502732),(949,8855301932278463569979),(950,6789217058629136621704),(951,896278454763905098),(952,118210788794503),(953,128657491705979),(954,53332421525578),(955,981902372550991895),(956,3579078213603831308302),(957,71032730754029767500349595),(958,16643973207),(959,16644751479),(960,16644882551),(961,1094477525801844870),(962,136355885252793),(963,118211527385238),(964,64878568808539),(965,136355885326525),(966,576496490391207968),(967,436884901942722591),(968,8966198612941531087050),(969,9187293788211378331784),(970,136905574195431),(971,14631256187),(972,132505983885488),(973,16643973198),(974,117660630048832),(975,2028481148842970340628111674376226),(976,136353803870262),(977,9187347831406638301320),(978,136352327532601),(979,136353804116064),(980,73450582456301171074187318),(981,14315123807345938333762),(982,1117010367815278650),(983,716156463526002742),(984,1085496717645291693),(985,131951999442974),(986,131954281144384),(987,120410952876179),(988,1117025761380720704),(989,136352327721024),(990,16643973216),(991,126458267320520),(992,1094504467595583658),(993,1121529364297343197),(994,1116998268892332096),(995,35738087718944),(996,131953878589552),(997,9150422813660022513722),(998,193),(999,126454441304094),(1000,128653464559646),(1001,8929061886975671803965),(1002,136905439715529),(1003,66498483964537087903039633),(1004,1085497268139434189),(1005,9187577560621528006842),(1006,4353868498943659786262),(1007,1094498968695095482),(1008,8892371089404626256008),(1009,4501523500931586908186),(1010,130307833077932),(1011,75264524655624065786445995),(1012,986406530055766216),(1013,66196547657538609962229900),(1014,7674750867052342616200),(1015,5050916748227246663339448310652960),(1016,1121528813870399654),(1017,1116979576859156510),(1018,869296444452053046),(1019,1085494517749383337),(1020,36876702141800010991755319),(1021,136905506594969),(1022,990912328974876819),(1023,869295894763380881),(1024,130306826453197),(1025,64878770217054),(1026,4464548966684519170080),(1027,129207784136843),(1028,136344676868153),(1029,70728027169676516144496746),(1030,1053962166686457949),(1031,1117026313418735794),(1032,75264524664630713406521488),(1033,7084261359569871495198),(1034,36876591447815424003498039),(1035,968389381894381715),(1037,62870599741574576577020040),(1038,8375371313497647243314),(1039,114912589840528),(1040,1094495120404332698),(1041,864776894657568827),(1042,98416425255046),(1043,1044940674518900800),(1044,120410617782426),(1045,986403230916870298),(1046,136905439903956),(1047,15704383584),(1048,1094498968359354514),(1049,7932820613957418115208),(1050,1094498968963571890),(1051,120406858768467),(1052,436899196600541215),(1053,8966176093294126874824),(1054,133605361377430),(1055,133605831188693),(1056,1094498968963555482),(1057,549474892626935834),(1058,1094498968963571893),(1059,105563720106017),(1060,1053963273782313164),(1061,544971293066723360),(1062,1085496168627806416),(1063,73752592532275843088703636),(1064,8707921672960638042284),(1065,133605092483219),(1066,1121528813870252208),(1067,8966135553749580988562),(1068,1080993118353195178),(1069,8892195436922919960721),(1070,3468253615829677219862),(1071,7933050323380293140618),(1072,1040455772025503878),(1073,414381199000559647),(1074,1117026313418997970),(1075,436866758121570326),(1076,3468343687822224572433),(1077,136903225057464),(1078,1040449725651320982),(1079,1121528814205796553),(1080,71637378225854510466957447),(1081,698125016478736426),(1082,129207784546474),(1083,75264634813603872468910150),(1084,64878770241595),(1085,4722915982504236924983),(1086,1040455773099180166),(1087,864793391291850816),(1088,995415928602190022),(1089,1089970077414260855),(1090,133051511136286),(1091,436884902009831449),(1092,124806650757288),(1093,15436013683),(1094,8855274911783164182555),(1095,98967590600871),(1096,3894655970672827581642032573849633),(1097,119861129699418),(1098,1099011914909573335),(1099,187),(1100,8375353294700285845574),(1101,119858512216122),(1102,174),(1103,1089970077414260850),(1104,14430126215),(1105,837768498281513083),(1106,4501415417289309044767),(1107,133605361377415),(1108,1117026313418776754),(1109,4722803382616336891921),(1110,508960089508675613),(1111,1044962122311319752),(1112,4722915982503632887863),(1113,136904701657257),(1114,121510465020054),(1115,481938492550144026),(1116,1058466323049701515),(1117,1094503917571063974),(1118,133605831123122),(1119,4169428084752130891850),(1120,414381198463688733),(1121,1117019164310954048),(1122,1035945574924869696),(1123,1094503917638443174),(1125,103916332540050),(1126,16242229367),(1127,1121529914053157077),(1128,12507189738243388162054),(1129,995415378779332754),(1130,136354072551514),(1132,1040418382992457758),(1134,1085494518957547718),(1135,531488535422451762),(1136,1053962723422060682),(1137,968389379210018962),(1138,72544182802608279392100431),(1139,1094495120404078731),(1140,1085496717980590253),(1141,14428987415),(1142,990912328102027403),(1143,1058466873409249419),(1145,7416311777694326096017),(1146,8966203116541158547657),(1147,1117021362931589240),(1148,1035930177131700295),(1149,1053941280395296874),(1150,544971292999614496),(1151,1121528814205984944),(1152,7490215850328657715346),(1153,16711065657),(1154,86869405491230),(1155,1053944577990287390),(1156,8966099522201434030248),(1157,73148498570861901959028936),(1158,981871586695684126),(1159,118211594150041),(1160,15704998011),(1162,1089990971021230278),(1163,981870484633411611),(1164,1085494518957662409),(1165,127008022667399),(1166,9187564043226314031272),(1167,132506990485703),(1168,132506990485680),(1169,1121523315976298665),(1170,119853948862539),(1171,517946946456313882),(1172,3948017612972643278879),(1174,1035926881885814886),(1175,517946396499173398),(1176,711654509138894875),(1177,1094502817254269129),(1178,1094495120404390089),(1179,981886983012835344),(1180,968389380619190406),(1181,4722659249834464370713),(1182,136905372786872),(1183,133055269232695),(1184,70376932425838),(1185,102266662445195),(1186,14942313113000029519938),(1187,15052993577442286829634),(1188,1058470171944280203),(1189,65893541556477994853998625),(1190,136351925067834),(1191,864774697848676383),(1192,35738154893344),(1193,35738087784480),(1194,711652310518341665),(1195,136355548946544),(1196,126454038716440),(1197,1094503917571096749),(1198,698111270704111638),(1200,136355684073591),(1201,73148867037304135663345696),(1202,1089950282312065105),(1203,119859250683982),(1205,8855401009271242760281),(1207,15435948128),(1208,1094495670428688538),(1209,1094495670428688586),(1211,133605830647955),(1212,1080966173405634672),(1213,1117024663345430617),(1214,128655343706208),(1215,569500176396993274146376122390),(1216,1080993112984207494),(1217,864778000075071521),(1218,7084387477404552478753),(1219,56825306493165181198278796),(1220,981890284366291008),(1221,8486367051903113371681),(1223,1080983769819603056),(1224,62870636581023926715531404),(1225,126456320352314),(1226,1035948325248606408),(1227,8929291605748087439565),(1228,990912328639283339),(1229,127008761372807),(1230,4243016880121228550169),(1231,8966158071747718054092),(1232,1094501167718375624),(1233,75264524642109967161622680),(1234,118211594559689),(1235,4722659249284708565017),(1238,74960263297668294092652576),(1240,4464548950739654205471),(1245,8043645194133748531233),(1247,1053947876525031457),(1249,8486367048605719339041),(1250,576514084792107040),(1251,8043325401174662144032),(1252,9150566894761090179104),(1253,159),(1254,14832845001),(1255,1121529914053157045),(1256,9150449812168042569792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa322b5c103029d 0x6ac01282c1081a 0x226c0d5c89d0afe 0x6ae0d5868b004a) (w 0x7861a0833503c1 0x264c361887b0d35 0x6ac1ed80250f2e 0x1ba012c687047e)) (q (w 0x94343842103c2 0x6ac4e683db0bba 0x1a1c43440258f9a 0x1cb40b4865080df) (w 0x1a9c0b486368357 0x47608e813a83c3 0x943df85dd1215 0x14742918748851b))) (q (q (w 0x1ac428b86b287b7 0x133c3a1457f87b6 0xd2c21f468b8e0a 0xd2e34383fb0d0e) (w 0x84c03181a90421 0x1a1c169815104d2 0x5463438150887f 0x11021e3c687078d)) (q (w 0x1a1c0a944418d0e 0xfee34383fa82a7 0xf2a21dc6870875 0x1a1c1e643cb8d0e) (w 0xf2634383c8879b 0xd6a1fec68707f9 0x1a1c1ae435b8d0e 0xd66343835886bb)))) (q (q (q (w 0x21721afc68706bd 0x1a1c45848198d0e 0xf4e34383d290bb 0x4a178c68705e1) (w 0x1a1c0de40138d0e 0x1fbe34387ee837b 0x127224dc6870935 0x1a1c1a4449d8d0e)) (q (w 0x200e34388028693 0x1632402c6871009 0x1a1c1df458d8d0e 0x16663438598877f) (w 0x53a343c68712fd 0xa9431b4869820a 0xdf41e340c98192 0x105620a88c0854b))) (q (q (w 0x138a24cc22d0931 0x1b0a43dc4b908c2 0xd6a44dc6290552 0xbb41e548b1862e) (w 0x2326162864e9183 0x206246bc2e906b9 0x158431787d30716 0x984037438b8d92)) (q (w 0x5fc2fb821d05a6 0xb1416088850716 0x23342b0893d0e8a 0x1f3436f83db0e06) (w 0x235c1eb47d382b2 0x235e49f87030ad2 0x235a46dc2c10d91 0x2594442870300d2))))) (q (q (q (q (w 0x5fc0bc872b0bee 0x1b7c160838a91af 0x235c46488f18f9a 0x1a5c0ac87d301e2) (w 0x1f4e475835c81e3 0x7d42d680490421 0x232609e8145016a 0x3d42d680730119)) (q (w 0x10341a140ab8156 0x17dc02d80ab1192 0x11a41698213043a 0x3c42b088f10a72) (w 0x1f3436f889d06ce 0xa1c441826d0e06 0x233423b874507b6 0x144c4e5888507b6))) (q (q (w 0xf5c24885130a7a 0xf6c466893f07aa 0x3ec12c853c8157 0x3c41ed80ab0502) (w 0x8762b082ce8157 0x18bc36480590239 0x87415082af054e 0xa0414380ef1106)) (q (w 0x1f3436f83db04da 0x37406b85ad01e2 0x236a02cc93f0156 0x1bc2fb411d854e) (w 0x3c409d8057043b 0x1c0c4e58885018a 0x2ac06e80d70b5a 0x15c09e4259927e)))) (q (q (q (w 0x121401c8531059f 0x1c8412c82570a7e 0x31416086c90032 0x2ac06e80d70b5a) (w 0x272c44288cd113a 0x3c43b680bd0346 0x25741ed893f00b2 0x2ac06289cb110a)) (q (w 0x96645687028073 0x1c0c466893d12c5 0x220a234c3db00b2 0x3b40468221044a) (w 0x144e02b8073027a 0x47c28985970bed 0x11a420684130e42 0x47412c862f0072))) (q (q (w 0x16449e8745113a 0x2ac06b80dd0b5a 0xf6c49f88cd0ac2 0x1cac07887cd0dbe) (w 0x16616286968073 0x16444281690e55 0xe63e686df0072 0x20c04080a711c5)) (q (w 0xb04108838b0572 0xa2425c84a10362 0x268c28883b5089e 0xb9c3ca893d076e) (w 0x8a447f84e5067a 0x24fc1ed847f0a0a 0xe430881610592 0x2064668885113a)))))) (q (q (q (q (q (w 0x20e1f483ed0b5d 0xa7c055c2a311b5 0x5842b082d281e3 0x20c078893a823b) (w 0x47444e85610cee 0xe430882730e56 0xbc2041c7330de2 0x15a42d88455065e)) (q (w 0x2ac49d40f186ce 0x3c414f889d0ac2 0x47433b852902c2 0x1844139872b0e8a) (w 0x1ccc29387030072 0x184439583ed0106 0xd9c22087450072 0x1c0c2b080810e8a))) (q (q (w 0x1cac01c861102c2 0x1c0c0b0821d110a 0xe43088885018e 0x2063e686de8073) (w 0x53201cc0590072 0x122411e40838206 0x227a055c5410a7a 0xd0a078c2e70a22)) (q (w 0xde208ec3630822 0x2842d241b18666 0x26c2d2421d875a 0x80c0a0409b8762) (w 0x19540ff8854847b 0xa2625c88fe84b3 0x193a01cc0390d61 0x23a02cc16900b2)))) (q (q (q (w 0xe44a0429f8952 0x3b405f829e8547 0x15d41ef843a853f 0x16602c808085e3) (w 0x2502151c5730545 0x45409e438b8996 0x16439543b180ae 0xed60d1849280b3)) (q (w 0x25021edc36106b1 0xc6c1fe43e98a96 0xa1c140866487db 0xe1e245838688d3) (w 0x1502249c23b0b39 0x9ec2eb4387870e 0x144e493869c84f7 0xca22a5c06906b5))) (q (q (w 0x11fc45743298012 0x165e11f89408aeb 0x167625383330ec1 0x11b22d2c54d1281) (w 0x1b3a2d6c8af061a 0xb0c32045b19012 0x18463bf89408baf 0x190603b80310129)) (q (w 0x4c609885d70029 0x4c436882bb0029 0x4dc01180f88263 0x175e0188097012a) (w 0x1ab233bc0bb0279 0x14e2368c70f0a52 0x9dc26046df88ca 0x1c3e13a884a8de3))))) (q (q (q (q (w 0xa6627b8299080d 0xecc20080b50745 0x5416086888803 0xf641ee85ae89ef) (w 0x165e16485968d13 0x2012399c2970d65 0x15242ae480986d2 0xdbc3d54883854e)) (q (w 0x2404203436d86da 0x9d435a436f8806 0x16421a48858d96 0x1b1a21ac6b10c9e) (w 0x1b5244fc71f0222 0x148c4a048af929e 0xb7424b86ec9193 0xeac1c7449785b2))) (q (q (w 0x712466c3cb079a 0xf7c4e241c58952 0xa8c265870291af 0x23a443a80f08547) (w 0x150429e84510916 0x9d43a48507127a 0x1e34078c6b104da 0x83c164823f00b2)) (q (w 0xba406983cc841f 0xdf442f84730e26 0x97420384a50642 0x1cec390862f0a62) (w 0x13440818111020a 0x193c01c89410526 0x8340e987031396 0x1fa2082c6b103c6)))) (q (q (q (w 0x1c8438983d5030e 0x1bc2188435018a 0x272c327805900d2 0xc5c41c872a8a0f) (w 0x11ac1c884ad0e42 0x1c4c06283d707aa 0x8440d484b304d2 0x141c2fb8229038a)) (q (w 0x272c327810501e2 0x1cec153820f0d62 0xb2411f894109a2 0x7a078c7030072) (w 0x10d406287130f0e 0x14142fb806900de 0x2504268873b01e2 0x272c32780590072))) (q (q (w 0x1c0c3a282c9047e 0x15f44a0401f913a 0xb2411f82a3003e 0x7e04086c90072) (w 0x7e00f85490d91 0x165202cc3330671 0x5fc4794081815a 0x4162af834281e3)) (q (w 0x110208cc1190275 0x58c30541c587be 0x22ba107c6490e4a 0x260c304864502c2) (w 0x271441b83c882c3 0xce619986348547 0x6c221ac90d0c89 0x2340b241b18626))))))) (q (q (q (q (q (q (w 0x1524361431382b2 0x141e2a987168967 0x12f21dfc413077d 0x6d4123457d919e) (w 0x17de39f82e68b2b 0x182e35a85510db5 0x18be118828305a9 0x18ba15dc2bb1221)) (q (w 0x5ec1d841838306 0x18be1a089968763 0xfa22eec2e30bb9 0x62434c43e98a42) (w 0x18d629083ca8313 0x23022ebc17f0bad 0xb6c10e464f8a4a 0xd2e2b1834a843b))) (q (q (w 0xb4214fc17f053d 0x220a168c2c9047e 0x9f400345638ae6 0x151435645738506) (w 0x21542be87e48d33 0x225c488457d91fe 0x1bb42a886b68d63 0x1c0e40986368d93)) (q (w 0x1c4e35781bf0d4d 0xf4209ac13501f9 0x152435f472189e6 0x17c4492854a8e57) (w 0x152e39386f90c8a 0x149422e88f91281 0x1cee4c286be8a4b 0x137227cc50b09f1)))) (q (q (q (w 0x12dc2ce84e3039e 0x1140a241cf90ea 0x4fa022c133025e 0x14744a0412f8402) (w 0x1bdc08886b88403 0x4441f647458c7e 0x1c1e38385f287db 0x13fa3a4c94303cd)) (q (w 0x4ca3c6c39f0486 0x5040ad41338092 0x6ac37047e582b2 0x26604c88308357) (w 0x1d1a3f4c8850d35 0x204e35786dd04ea 0x1b0a3acc7590981 0x2e2361c69b0a4e))) (q (q (w 0xabc30d40b981ae 0x11409f42af854e 0x20de20986f6808b 0x1cf638284d10e79) (w 0x153e253854f0959 0x132636e84c90db1 0x17aa41cc4b91145 0x23e4395810506b2)) (q (w 0xc5c1b08935002a 0x7fc23087c109ba 0x73445181f3045e 0x1e5c24485430ace) (w 0x152439d41059222 0x227416281dc8bd7 0x1814451473b80d2 0x122417184bd06ee))))) (q (q (q (q (w 0x179445586b8897b 0x2482302c55f0a92 0x150408282871072 0x244424486050bd6) (w 0x1812082c4bd0e56 0x41415f875302be 0x1224206872b097a 0x57e2868538820b)) (q (w 0x4162a18489020a 0x142c21183410fb1 0x1e5c2a185390a62 0xb9c3d888a28c0b) (w 0x24442a1850b0a1a 0x523ecc6050916 0x79c47385258a4a 0xdfc0c384430412))) (q (q (w 0x159c2af87990f62 0x181423f84b308ea 0x4143cb85431222 0xd3c1ea852483cf) (w 0xe5c16f84fd0886 0x157c29e81e705ce 0x11fc25984750ace 0x150c3ec87970c0a)) (q (w 0x5b42f84105820a 0x5b60b786270daa 0x2620b7c5490bfd 0x15941e688cd06fa) (w 0x169c44c854309d2 0x117204cc5650ace 0x159c04c85c7088e 0xfcc2a2854309d2)))) (q (q (q (w 0x152436040998f2e 0x23e404c84b283cf 0x542b2859f01a6 0x121449989cb03ba) (w 0x2663cb854308ea 0x110c226845d0965 0xd3e48885650ace 0x111e36e83670d9d)) (q (w 0x149647c874b0029 0x1e5c2a182e90ebe 0xc9c0cc45a79222 0x17c62a486b88333) (w 0x1f2204cc0990a81 0x18162f8872b08aa 0x57435a82bf03b9 0x14c430d860502e2))) (q (q (w 0x414206872b0a92 0x5ba04cc0990f2e 0x1c44c04605850a 0x3bc05d815700ea) (w 0xba42924627822e 0x11542f845258f2e 0x1cac08287c9081a 0x181630286b48f33)) (q (w 0x6ca0b5c17102d6 0x3540fd865d00e2 0x16c07c813b01b2 0x179445180370c4e) (w 0x17ac0bb82870502 0x14c408b82bf0d6a 0x1e640ac816b0c36 0x15244888797020a)))))) (q (q (q (q (q (w 0x18120b5c0990e56 0x1ae2143c16902c6 0x5ac0ee828708aa 0x1f24206872b0132) (w 0x12f204cc549020a 0x4162a1848902be 0x153a0afc3670d8d 0xf1a0b5c44d1166)) (q (w 0x11d41a7428785d2 0x12f62868452869f 0x17922a7c3670f91 0x65427f46058a92) (w 0xf542038825015a 0x25cc1cd88a1064e 0x5445f872a8c4f 0x2642f883170c4e))) (q (q (w 0x150c3cb89110966 0x12ce4888543089a 0x12cc3e483db10dd 0x159c27e850b05ce) (w 0x127c2f88321062e 0x1e5c488844d0a4a 0xd3c29c43db8a86 0x113429283db09ea)) (q (w 0x153a1edc9110a86 0x1cec302872b020a 0xc5c2b3835906be 0x12142d341058be2) (w 0x2444313801511f2 0x4142a180990f2e 0xf6c16f810585ce 0x1e5c48883210a86)))) (q (q (q (w 0xf6c1cb810487b7 0x1e5c48883210a86 0x15941528402820b 0x5439583e1020a) (w 0x2643cb89110c4e 0x5aa152c16f0a86 0x5447c844d097a 0x2643cb89110c4e)) (q (w 0x6421edc1050a86 0x201c3bd8473036a 0x1d7c23f858b0f22 0x1a3c29284b3889a) (w 0xa9417481050812 0x150c04c87971222 0x67e0cf88a2854b 0x228c286824d09f5))) (q (q (w 0x248c010802b01fa 0x201c0f8819108d2 0x11344ad858b0966 0x102415289110a86) (w 0x26408287970d1e 0x11a405584c48043 0xb8425380fd83f2 0xa94488862705f6)) (q (w 0x150c04c81050806 0x14ea126c0210f2e 0xbee2a188a3091e 0x1ee06c807b005d) (w 0x18c034881b0c09 0x31409a80fe891f 0x774096848f02a6 0xbec0d7803300f6))))) (q (q (q (q (w 0xb8419e837f068a 0x7c40fc80fd08d2 0xa94488824d094e 0x100c20481030d1e) (w 0x17c43cb8099020a 0xd3c29f40338042 0x41420184f307b6 0x1ee2a187970132)) (q (w 0x11a407ec1db1139 0xa94488803300f6 0xc40be80f88067 0xcbc16c8348825b) (w 0xf641b4834306b2 0x1814395816d07ba 0x77408b80c3025a 0xf1c1e680c501a6))) (q (q (w 0x15142b285670abe 0x189c00a83f303ce 0x1a3c20483db1222 0x414201839706fa) (w 0x17c43cb85430132 0xa942cf82850502 0x244401984ad00f6 0x6740cf4033820a)) (q (w 0x1e5c34780330336 0x150a019c099020a 0x84203dc2a50ff6 0x2c0dc889d08c2) (w 0xc010891100f6 0x10240198049009e 0xe08287970132 0xc25684f303a1)))) (q (q (q (w 0x10242018033009e 0x150c04c87971222 0xd944a34003820a 0xa6a010c9c50882) (w 0x15242cd40338c4e 0x7ac0c4407b854e 0x106148828f0082 0x46204cc2bd02c1)) (q (w 0xc40d940c38176 0x131c362410580ee 0x94c07c41198d8e 0x734006412d81fe) (w 0x41c498861a826b 0xd1a083c9170d7a 0x2084012416d809a 0x23fc19e885482fb))) (q (q (w 0x66e22689768313 0x67e1c989391179 0x1ad20d7c37f039d 0x1a74063892f0582) (w 0x26a0d9c60104f6 0x6cc44e409b860e 0x35c06e86608367 0x7464618940839f)) (q (w 0x7420edc0ad1079 0x71c48e41d1847e 0x100a0e3c7f111fe 0xe6c1bd881f0676) (w 0x71437041e7926a 0x3640ab41c5847e 0xf7c40240d980ea 0x14f41dc82e683d7)))))))) (q (q (q (q (q (q (q (w 0xd040a041f190d6 0x1afa02fc05f040e 0x13642b141f98a0e 0x1892103c7c70686) (w 0x132c310424d8aa6 0x15c426b855c84a7 0x232c3c584fc84f7 0x4540388156851f)) (q (w 0x14744e58650854b 0xc34390891885f7 0xb9c05184c305ce 0x11fc0c488cf0f2a) (w 0x223c44487f08147 0x88c11682c6860f 0x24f44e781cd060e 0xe429484f70146))) (q (q (w 0x8b64e5828b0a46 0x1ef21a2c26112a5 0x14742b283f90b22 0xf8c432837d11aa) (w 0x148c01c852909ee 0x194446a81110516 0xd26116851d1396 0xe6c42b8977080d)) (q (w 0xe429484f70692 0x101a1a4c28b0a46 0x17120edc39b03b6 0xe6c2f381db114e) (w 0x113428e852909ee 0x24a20edc5230072 0x1c1432887bd0b22 0x148c01c844d0e86)))) (q (q (q (w 0xd240ed88d50a3a 0x1ef20edc22d1396 0xbcc29887570856 0x194441e874b018a) (w 0x8b40ed80251396 0xe429484f70a3a 0x7fc09a41db8a46 0x66443784e50b56)) (q (w 0x95445387df0536 0x14c4244847b0a72 0xb8c21141358736 0x4d41cd87bf05c2) (w 0x76c3c085270516 0x148c01c852909ee 0x4d449a87be826b 0xe429484f70736))) (q (q (w 0x192209ac1db0a46 0x4d4012422d90c6 0x148c01c852909ee 0xe4c28587da826b) (w 0x122c1c3434985ce 0xa9c4438958869f 0x14f436c826d0502 0xd3c496850d04ca)) (q (w 0x1e0429180390e4a 0x270a132c1db0a4e 0x9c2d54387857e 0x17cc31484ed054a) (w 0xafc36c817702e2 0x149c429838701b6 0x148c01c852909ee 0x1ffc2f9438782b2))))) (q (q (q (q (w 0x5740b382850c52 0xe1c324820f1316 0x149c0ed87810e4a 0xe4c24c438784ca) (w 0x148c01c875306d6 0xf1e29484f70f02 0x18a43ad82630d0d 0x2642131c5270c92)) (q (w 0x17cc031822f00b6 0x192437e8437029e 0x149c132838704c6 0x25c439b426383b6) (w 0x192413181030222 0xe429484f70a4e 0x98e09a81db0a46 0x1ec0ab8027061d))) (q (q (w 0xf5c081810902f2 0x1cdc20983f901b6 0x36c487883d06fa 0x15941e386d904c6) (w 0x99429484f70e4a 0x149c29180390f02 0x15844d3407b83b6 0x76c03d8959070e)) (q (w 0x42615f86d880f7 0x1ee0ed852700f6 0x13dc1cd80330fbd 0xa2c29180390a52) (w 0x21ea019c13503b6 0x24a42ea8581062e 0x1cdc209807b0c92 0x1bf439282650066)))) (q (q (q (w 0x2682019c52703b6 0x18cc37e407b85c6 0x1ec25487070e4a 0x14a427b85230072) (w 0x4d60ed85270066 0x4220bcc9a50f7d 0x104c1a1852702ee 0x1c1c39283610ac2)) (q (w 0x148c01c807b0952 0x1924019852909ee 0x4260ed8527026a 0x12a408481e70e6d) (w 0x13dc0ed803300f6 0xce29180390a52 0x214c06b820f08a9 0xb8421181990b56))) (q (q (w 0x229c31387bf081a 0x1bf43ef829b107a 0xe6c019856d0516 0x148c01c852909ee) (w 0x13dc03d85270e4a 0x42629180390a52 0x4d639284130459 0x15942b083010db1)) (q (w 0x42439b84130a4e 0x1cdc09a82bf0a02 0x4d629387250212 0xec4383817308a9) (w 0x243c2d589590182 0x1bf4019856d10a6 0x1cdc392841300f6 0x14342938109004a)))))) (q (q (q (q (q (w 0x4d41be88a10f02 0x148c01c852909ee 0x83c3a9898a8073 0x31401c86490032) (w 0x4d41be83d506d6 0x14a427b81090e6e 0xe629387250f02 0x140401c889b0ab5)) (q (w 0x104c14585650ac2 0x149c08487370e4a 0xa1415f820e8073 0x272c4c540c18a7a) (w 0x1e0439280390182 0x1c9420984550a4e 0x1bf439b80330ada 0xa9201cc1090a4e))) (q (q (w 0x1b7c1e840c182f6 0x4d6105853e8213 0x5ce17384f907a1 0x5ee1e884650fbd) (w 0xf440bd84650f19 0x76e2fc872482f7 0x852105c5710e15 0x19e0a8814d00ce)) (q (w 0x102a00fc2c1003d 0x1a5a107c56b1162 0x11fc2d6401f803e 0x11fc3f3422d84b2) (w 0xb2411f893a84c7 0x180c265860e84cb 0x1a43e9806e854b 0x249c1fa84ee8603)))) (q (q (q (w 0x1474281823b052e 0xb142fd42978a92 0xe1e45d801e861f 0xf1e20784110f55) (w 0xc3e304830f12a9 0x7a1edc4af0ac5 0x106c00f43f5906a 0x178c03486a087f3)) (q (w 0x183c06586ae80d3 0x102e27f801e8197 0x8fa208c2bf0c6d 0x106e308823f8f9a) (w 0x1d9221bc23f1281 0xbbc00f4461847e 0x11a611f866685df 0x11ee12c89cf060d))) (q (q (w 0xe2a187c30f0c01 0xa9c493438b847e 0x8d4287831c8917 0x8ec1378040891f) (w 0xd5c3ee40418382 0x8fc464435782a2 0x12b63e0801e8933 0x12f2259c23f0b49)) (q (w 0x8fc10044c3889a 0xe6e1cd801e8403 0x7a120c241003d 0x13f400f44d789f6) (w 0x1136226801e89b3 0x113a277c783003d 0x13cc00f444f89d2 0xb4e11f82d289e7))))) (q (q (q (q (w 0x11021d3c4e9074d 0x8fc4e24441847e 0x13e611f853489eb 0x14ca27dc23f0a6d) (w 0xe4c00f44fd847e 0xe5e1cb801e8727 0x7a1d0c3a1003d 0x8fc2ab439f873e)) (q (w 0x141e11f855c89ff 0xd0a286c23f0ab1 0x8fc21d4343847e 0x143e11f855a8877) (w 0x7a285c50b003d 0x13a43dc42438486 0x14ce27485d88a4b 0x114229ac821003d))) (q (q (w 0x13a4416445189d2 0x14e6420801e8a6f 0x7a29dc23f10b9 0x13a448a4235846a) (w 0x1516467801e8a7f 0x7a2a7c8f5003d 0x20fc00f45578ebe 0x156e45e801e8ab3)) (q (w 0x7a2aec4e90f85 0x69c00f430b8616 0x157e3a5801e834f 0x1f52090c4e90241) (w 0xe9400f456189d2 0x158e42b801e874b 0x7a2b5c845003d 0x1e4400f445388a6)))) (q (q (q (w 0x16463d4801e8ae3 0x7a2cdc4e90b95 0x203c00f45a59152 0x16ae41d801e8b4f) (w 0x7a2e5c8a7003d 0xf8c00f45d9912a 0x17c6418801e87c7 0x7a2f9c8e7003d)) (q (w 0x20f400f45f9926a 0x6360c6801e8bf7 0x15da2c5c58b003d 0x8fc1b84577847e) (w 0x1806274896086e3 0x150a18ec31d003d 0x13a4296454389d2 0x1816274862e8a5b))) (q (q (w 0x15fa0c9c193003d 0x9400f457f89d2 0x18264b9801e804b 0x7a21fc23f087d) (w 0x267c00f4611939e 0x11de27484768c43 0xfa208ec23f0239 0x242400f43e9847e)) (q (w 0x18a6463801e8c4b 0x235a14cc299003d 0x8fc151462f847e 0xefe11f83be8547) (w 0x151a2bec57d003d 0x13a42c7454789d2 0xb7e16f801e89d3 0x7a2c7c627003d))))))) (q (q (q (q (q (q (w 0x5ac00f417d82fa 0x12f625e801e82d7 0x7a010c23f0041 0x1e3400f41998332) (w 0x66e0cd801e8c4f 0x81a147c28f003d 0x5cc00f4207847e 0x4d609a801e82e7)) (q (w 0x7a0cfc19f003d 0x79c00f423f88be 0x28e051801e83cf 0x7a03dc07b003d) (w 0xd2400f417b82f6 0x117e23d801e8693 0x7a23dc7fb003d 0x130c00f448f891e))) (q (q (w 0x130e3b586c6803f 0x10da319c517086d 0xe6c470451f8a3e 0x894110800a8c93) (w 0x1ae426786c48443 0x19762bf8436844b 0x192a333c521086d 0x54a315c62b02ba)) (q (w 0x222c21b464b80da 0x18dc15f869c8d0f 0x10460ae84108d2f 0x1a5a36cc5b30d39) (w 0x1eba0bac16302ea 0x1a5e0ab808f00ae 0x104630c84110d4d 0x104434e81710d4d)))) (q (q (q (w 0x78436c44118c32 0x56407b87af0dbf 0x1a5c0f0869c8dfb 0x1bf405e81370b6a) (w 0x564047809500ae 0x3640f046978822 0x2ec16a86590d3a 0x15c0ac8139026e)) (q (w 0x2240ac81010822 0x1bf60ac81008113 0x1c1e0fd82c30571 0x7c427b82f10d65) (w 0x55c206833b01b6 0xd8420881590282 0x4543d780fe83e3 0x1a740f0870703e2))) (q (q (w 0x1a9c37e80bd0b6a 0x56434b8089011a 0x1d432c40898822 0x2ec36f807580e2) (w 0x1962044c4110112 0x7c602480ad0046 0x2260ac80890201 0x2ec09b80d90cb1)) (q (w 0x15c0ac87af01f2 0x1fd434e81e10822 0x366044841100b6 0x261c09bc1fb0571) (w 0x45404682c302aa 0xb240f087af00e2 0x3bc06c841102b2 0x7c409d40718112))))) (q (q (q (q (w 0xa0c2da8695011a 0x3bc208815904fa 0x3bc038869c81df 0x1a6a038c0d90112) (w 0x84c0f082c3059a 0x364044826d011a 0x1d40f040ef82b2 0x1c407c80bb01de)) (q (w 0x19fa03ac41102b2 0x16d404487f5020a 0x1c409680750d3a 0x13da077c41102b2) (w 0xb9c206878705e2 0x12c024805f0282 0xd8435380ef0cb2 0x1acc34a8097011a))) (q (q (w 0xa1414187f50b6a 0x2fc05d80750d3a 0x36403880f9025a 0x17e20881590112) (w 0x1a740f080790cfd 0xcec04940718b66 0x142c32982e703f6 0x232c26c828f04ae)) (q (w 0x166c29e873280eb 0x103429888d300ea 0x1ebc06a83b100ae 0x55c07980ed01b6) (w 0xac434e81e10226 0x10440ac82a10d2a 0x17c01a8031006e 0x62c3d7407580e2)))) (q (q (q (w 0x564089815701da 0x1c402f80310822 0x178a02fc6df00ea 0x1a9a038c05f0c8e) (w 0x178c038869d02ee 0x5d4353405f80be 0x254c02fc05f0bfa 0x134421b40718d36)) (q (w 0x1e6160867e80eb 0x1a82044c1df1279 0x253206ac6af0996 0xc21b40d98066) (w 0x3ce28084fc81df 0x26240fc8177126d 0x44e2678436820b 0x1ad430d81710d7d))) (q (q (w 0x55648f88dc822b 0xb4a0abc27509f9 0xc408041758426 0x2bc2fd41778ae6) (w 0x2420c5c56307ea 0xda435785e30cf2 0x1a9c02f834306ce 0xc44350804d008e)) (q (w 0x17e42e5855f0cb2 0x14d441482e7081a 0x15ac1cd8539080e 0xa6c0c583f50486) (w 0xfd414c85d88123 0x22e404841e18316 0x20a42e586210cb2 0x62c1fa82430736)))))) (q (q (q (q (q (w 0x4ac2e585908123 0x1564048412b8316 0x17ea048c1e10256 0x172c32c812b815a) (w 0xe6c304840700a2 0x18dc40c861883c3 0x22e409281990d36 0x172c02f80ad0cb2)) (q (w 0x4961cd85fb018a 0x1d343c0886f0d5d 0x19fc160859f086e 0x1aac268817905d2) (w 0x157c22682ff0d42 0x14d4048849f062e 0x1a9c1cd85cb024a 0x1a64206850e824b))) (q (q (w 0xbcc29886190552 0x7842af80910536 0x18dc2c384f482f3 0x136409a82390eb6) (w 0x17c34d81790a02 0x11942fd840d0736 0xbcc35385310c32 0x7842af80910536)) (q (w 0x115203cc079024a 0xfc2db831f065e 0x195c3a6835d0026 0x12541f9805f0d3e) (w 0x194a01fc3670996 0x1fc4116893d0392 0x16ec0de40918c22 0xcc420b81258f56)))) (q (q (q (w 0x1aa431784250882 0x13dc1f9805f0d3e 0x1acc3bf87a100f2 0x24603c844d0122) (w 0x7ac21283630249 0x1a7c35486b30f42 0x1e427b83f300be 0x142c2218876824b)) (q (w 0xea41cb812505be 0x1a41ae417989a2 0x11d426e836106ea 0xdfc25b844308ba) (w 0xeb421941bd89a2 0x1acc3d081250c5e 0x49603c84f700be 0x1d4c2a081df0d39))) (q (q (w 0xb9c092848900be 0x51c0648179037a 0x1abc04886ab0bda 0x1e427b80cf007e) (w 0x1a6a01fc6a70d36 0xf1435784cb10f2 0x24601f807909ee 0x93c00288e910c1)) (q (w 0xe5c2ad831d0be2 0x2441bf848105ce 0x11341c385570396 0xfc17482ed0d56) (w 0x62201fc07909ee 0x132c36340918452 0x17c38986a0824b 0xcb437c41798f42))))) (q (q (q (q (w 0x1e5412a8306837b 0x7261138223127a 0x208a0e5c4630ae9 0x9b427d41df855e) (w 0x7ae26584b283c3 0x4f20f8c5a30cd9 0xb3a023c04700a2 0x5a436e405182fe)) (q (w 0x90e4888436844f 0x1ad20e2c1c50da9 0x10da0efc1df055e 0x19c3d5424f8f2e) (w 0x1b9c33487190d7a 0xebc38a84130832 0x56a147c3430882 0x1b0a023c159008e))) (q (q (w 0x6434d42998072 0x18dc02f86a70d4a 0xabe1d380248553 0x482158c299086d) (w 0x1692090c2e50642 0xcec42642b98492 0xb3601984368593 0xeac05088d1071d)) (q (w 0x1b4176864f079a 0x2860a8814d007a 0xcc4074809b01d5 0x3a606985988137) (w 0x1b241ac8693092d 0x125416c82d70582 0x195437942cf899e 0xd8403f84af003a)))) (q (q (q (w 0xb5c1af8359092e 0x1f34366849505b2 0x8a42f486b1099e 0x1fe24a82cf0426) (w 0x2272109c2c30c79 0x3a203fc6e300fe 0x104c43140e98a52 0x11340c586e7059f)) (q (w 0x205416086b705b6 0xcc16d82dd0a92 0x1bb437482c10d6e 0x3a437242df80fe) (w 0x153440a40e985be 0x163a16ec2db05ba 0xdfc2ec82e7076e 0x1a1216fc44d0a9e))) (q (q (w 0x84e10980e981d2 0x12dc0d781a510a1 0x153c16283e305ce 0x1bb422680e90c7a) (w 0x187a176c21300fe 0x14e40a186e7082a 0x91405480b30ab2 0x7dc0d785a705ce)) (q (w 0x71c42881a503ea 0x113416c84ad02aa 0x1bb416282130d6e 0x2a6074863d00fe) (w 0x19f4430848d05f9 0x12dc22685a710e2 0x1dd437341558972 0x14bc04f83970dd2))))))))) (q (q (q (q (q (q (q (q (w 0xc2c0aa81a3091e 0xb6c16c82c50152 0x1bb422680e90c7a 0xb7203fc2ed00fe) (w 0x1ada03fc07f0a46 0x3a431e807f0586 0x1bac293846880ff 0x2a616086b700fe)) (q (w 0x1bac05484d10dc5 0x11d4079407f80fe 0x1fe03f86848153 0xb6416b874d0dd1) (w 0x1fe03f86ef0dc6 0x62a074c553086d 0x69a079c44d0582 0x1fc34f415587b6))) (q (q (w 0x11340d1852e80ff 0x43c0a741a5848a 0x120423841c780d6 0xbe424884e710be) (w 0x61403041f79142 0x61645a842080c3 0x84e22083dd051d 0x1d3a147c74f01dd)) (q (w 0x2a426b42d7869e 0x6a4358844d0c52 0x147413382690472 0xe7c0cf82348153) (w 0x6920cfc44d0012 0x1d520d2c245076a 0x78c0d285a70346 0xe4c43682e110ea)))) (q (q (q (w 0x67c4c0844d0be2 0x8fc43641a38922 0xcdc0f281a2834b 0x69422684b71302) (w 0x14c0d38491033e 0x21d4248819f0322 0x5aa029c44d034a 0x11340d28325097a)) (q (w 0x6843a4405380a6 0x18a4120820d036e 0xe7c313817b0816 0x21d424880530322) (w 0x10da029c44d034a 0x76c386416b8b12 0x67e217853682f7 0xbe41c341a190aa))) (q (q (w 0x10ea014c4910052 0x130c4a841a386c2 0x174438841a58dba 0xaf40cb86dc836f) (w 0x46c31681230c9a 0x4a4363823b12f2 0x1d3c24c41978d5e 0x76e357812912f2)) (q (w 0x1934081812b036d 0x4ae0ed86af0246 0x18b4326815d0e51 0x48c08d812b02bb) (w 0x69412d82908257 0x1ac426186c7029a 0x22740cb86af0336 0x193409481030f9a))))) (q (q (q (q (w 0x48c08d815d0256 0x20a4226832a8247 0x1c441d0818b0a6a 0x2435785290a46) (w 0x148c35741298246 0x4a6094856c8257 0x1abc29486490e21 0x13bc1d0840b089a)) (q (w 0x48c00480050256 0x1ca2002c1290ada 0x1d1c13b87470eb2 0x58c39441298c1e) (w 0x3bc094412b8c9a 0x14041db86210e9e 0x17ec06b80af09b2 0x48c2038829000a))) (q (q (w 0x25ac15141298742 0x1c4409180050196 0xdb2065c6af0252 0x16fa033c07f00ce) (w 0x1e4c08081cd03fa 0x5fc01b8095011e 0x14c405d80670bea 0xd841ec8063111a)) (q (w 0xd0c27a8151029a 0x1b1c20687310ce6 0x272c32680d30c9a 0x48c20387290196) (w 0x1abc09487110742 0x1b7401b87a280cf 0x2ec0b381690bea 0x4ac298860f0e52)))) (q (q (q (w 0x5644e5864d02ba 0xe84091840700ce 0x2bc3c284d880cf 0x2ec0c080f10202) (w 0x4ac15140af806e 0xdc2065c64d01a6 0x183c05785f502ce 0x1420e85310196)) (q (w 0xe840918407081a 0x25ec39487110c9a 0x57440c40058252 0x1b1c00280af8c5a) (w 0x4a4388864d01a6 0x144d886dc800b 0x1d1c363864d0e52 0x1635780671396))) (q (q (w 0x1b7432681690e51 0x1644b800480cf 0x2672057c0af0c99 0x35c1ea40cb84e6) (w 0x101c09083988247 0xd4c22041298a62 0x35c177412b82a2 0x13641db851482bb)) (q (w 0x71c03283728303 0xf1c2c981d90b72 0x160a032c07f081e 0x1fc000419780fe) (w 0x69603f85a88003 0x16ba0dbc07f0f55 0x1fc00941c780fe 0x76e03f85e08027)))))) (q (q (q (q (q (w 0x251a0f2c07f1289 0x1fc0ec41fd80fe 0x85603f821483b3 0x1a2211fc07f07e1) (w 0x1fc010424180fe 0x91603f879e8043 0x26a050c07f0141 0x274134407f80fe)) (q (w 0x2760a381068137 0x234a083c16700dd 0x146c1e44167855e 0x99e300843684b7) (w 0x100a139c5130d69 0x17a13bc55d08ee 0x62c2f642918932 0x150c24c42af9116))) (q (q (w 0x5441a883ca857b 0xb6e2a3851e85b3 0x87618183310439 0x68623f81c90341) (w 0x10da16ec7b3086d 0x249c36342ed8f9e 0x43c03f42ef913e 0x112c27a84410022)) (q (w 0x31c0b180eb029a 0xb1404c401187de 0x59203fc89d01ce 0x1f3404cc89d058a) (w 0x39e22685f0818f 0x2242075c2270c99 0x209c46f407780ee 0x15a40b486b50476)))) (q (q (q (w 0xb04226844300be 0x1dc0f1821108ce 0x227426580eb0452 0x58e4e580c7108e) (w 0x18ec31c823b1085 0x127c02a810302c6 0x159c226846709be 0x78c02f82110582)) (q (w 0x8a403b861500ae 0x132c07580c7113a 0x11b202ac9cb108e 0x1544a4859d09b6) (w 0x56430a80570126 0x132c075822900ee 0x31c4e58847113a 0x1034150850680ab))) (q (q (w 0x1674028813b095e 0x1542358949100e 0x84404984a9017e 0x5642d181e300ae) (w 0x185403f830f0ace 0x132c075822900ee 0x272c423889d018e 0x3dc1ef81e080ab)) (q (w 0x4c401581ab08ea 0xfdc23987f108de 0x12a405f80310ad2 0x1fc18781590c82) (w 0x8a402a81b50c2a 0x227406384cb01d6 0x96a015c9cb108e 0x58e298840306fa))))) (q (q (q (q (w 0xf7c0b1842d1375 0x1dc40178131018a 0x137c47f84650356 0xac22684a50942) (w 0x19040da83770422 0x8a403b80550062 0x211c265889d01d6 0x1fc18780c702b2)) (q (w 0x18e2015c9cb0c2a 0x168a017c6b502d2 0x564049864100ae 0x59403b86151306) (w 0x52c288830680ab 0x12a402a40778f2a 0xd9c107405582ca 0x58e26882da8297))) (q (q (w 0x1b3a0dac1e30de9 0x78615381110696 0x78e37b84cb0e3d 0x1bc42ff420f8826) (w 0x542113c6cb0f96 0xd0c0db835303b2 0x4761f583e7023a 0xd8c1ad832f0685)) (q (w 0x76611987f6836f 0x96e0a7806d0705 0xb0636981110d69 0x5340a7806504b5) (w 0x1961b1836506ce 0x96e06e80310259 0x17a02ac22900a9 0xa2c15e42c5924e)))) (q (q (q (w 0xb6e280850c8517 0x92612a824909b1 0x17a12ac2fb086d 0xcfc04642018402) (w 0xbd43f64095812a 0x17402d82e7000e 0x5940ac8738800f 0x1f340b089cb0f9a)) (q (w 0x1f340b042f19396 0x2fc00342f59396 0xc412d80ff01f2 0xbc417a80dd02ca) (w 0x56c4e587cd02b2 0x1c92003c9cb0f9a 0xbc35f42f19316 0x31c0188160805f))) (q (q (w 0x10da17ac9cb0f9a 0x149c02f42f98b92 0x12ac4df42fd9006 0x124417882fd0607) (w 0x7340f9833d00b2 0xb9c04a825b01fe 0x12a403380270e7e 0xbd406e80f9017e)) (q (w 0x594003815b02c2 0x1e4e581590f9a 0x1012013c94b03f1 0x7c202cc39d0236) (w 0x56c003805911da 0x12a418a40598f9a 0x25bc394848105e6 0xdc01784b30996))))))) (q (q (q (q (q (q (w 0x1f34423816502c2 0x3ac02a889c812b 0xbc04a84b30996 0x10743e6884702ca) (w 0x47c02c817d0a62 0x1f340ad800703e2 0x154291805e80ab 0x1c0f8811f02fa)) (q (w 0x15602c87cd02b6 0x35c05d80f10a61 0x56c0b0805900aa 0x4da02ac7cd02ca) (w 0x15c0288141017a 0x234186888100b3 0x1fac1738037011e 0x56402b804d0646))) (q (q (w 0x1f340b2815b02c2 0x14c401b8832809b 0x4fc125812e812b 0x2ec1ce80b9012a) (w 0x1c0ac804d03e2 0x1f340b2815b02c2 0x47c08d81f0809b 0x1f340ad8055009a)) (q (w 0x37c3db404d800e 0x1364e5804c80ab 0xe9a04ac2a7052d 0xb9419d833f0cee) (w 0x37e25f89be8173 0xf54029837d0ff1 0x25407340f98a3a 0x58407c80d7079e)))) (q (q (q (w 0x17c02685db005e 0x1da04ac7cd1396 0xcf417383790972 0x157405f805081f3) (w 0x3b4189411f8952 0xce402880590096 0x14cc08f83790676 0x15c0b081590b3a)) (q (w 0x7c4073816502b6 0x6ac07c80d7079e 0x1c17f804d012a 0x272c3e68161061a) (w 0x2e405a83a68097 0x14c23b837905ca 0x2540d5804b07aa 0xbfc0ad816102b2))) (q (q (w 0x1f34026830d000e 0x176c1b080df1396 0x272c3e68847009a 0xa843f1404b85d2) (w 0x17c1c983b3008a 0x1ca414f81110952 0x1cc1eb83d10c8a 0xbc44df889d0056)) (q (w 0x56426584d1099e 0x1342ed802f02c2 0x7c402b804b108e 0x272c0b2815b000e) (w 0xe4c1e840958f9a 0x12a407cc28b0173 0x47e3e6816500be 0x88404580e30ed9))))) (q (q (q (q (w 0x6e425689be8117 0x13c1fe82110636 0xde409e833d0206 0x23401a803701da) (w 0x5840ac80730116 0x5940ad8057108e 0x38e04a84368117 0x14740d5808b1139)) (q (w 0x176c29f816701c6 0x25408f805f009a 0xf5c017800703e2 0x1f344e583d106fa) (w 0xbc04a80f90096 0x1f344e5804b00be 0x22c06b83d68117 0x1f344e581610096))) (q (q (w 0x22e0d380de8097 0x1f3436e84cb0521 0xb9c199833d0116 0xd84174830d05fe) (w 0x12c02688470bb6 0x1c4e581650952 0xb3c017408b8f9a 0x12c31d86d50bb6)) (q (w 0xdf402687cd1396 0x112045c08b07a2 0x56c0ac8009051a 0x2564e587cd009a) (w 0x2540f88395102d 0x1c17f82730542 0xb8c31d804d0582 0x1f340ad8161017e)))) (q (q (q (w 0x192c18c40959396 0x6ac062838907d6 0x61443183fb0876 0x1f342ed840d0aba) (w 0xa843e6827281bf 0x1341608159008a 0x1f344e5815b0c76 0x197c36a802f01be)) (q (w 0x18ec02682c10dae 0x162206fc9cb0f9a 0x116406f40e38056 0xea41728847012a) (w 0x1f340ad8161017e 0x142c4e840959396 0x11641dd87bf01c6 0xde404a80250726))) (q (q (w 0x1b5404582e305ca 0x5840ad85db0096 0xd844e5804d0f9a 0x211c0b182f08097) (w 0x1344e587cd0117 0x6ac28c8074812b 0x272c42387cd05e2 0x88444e40df8f9a)) (q (w 0x2f4076c0ed012e 0xa2c02f40f980ae 0xbc4012884709a2 0x2d43eb411f8f9a) (w 0x2ec22c83d505ce 0x4cc049414181ae 0x15c0228051026e 0x3e60ac80f882c7)))))) (q (q (q (q (q (w 0x25c047813300b1 0x3e41eb82ff0622 0x5740f8805702c6 0x1c08f809508f6) (w 0xbc0b2815b009a 0x272c0ac804b02c2 0xc0a02cc0df0f9a 0x7d402f852308c2)) (q (w 0x2d409d8251001a 0x20cc1ea80fb006a 0x176c05d80d702b2 0x272c3e68847009a) (w 0x1741a08335004a 0x50422c804d05ce 0x2ec06b815901e2 0x56c4e587cd02ca))) (q (q (w 0xb12006c9cb0f9a 0xbc15385db0222 0x1f344e5804d004a 0xae01587d080bb) (w 0x191401589050f11 0x9400685db00ba 0x1f344e58059009a 0x17629284368057)) (q (w 0xac36a80e30521 0x1f34026800d004a 0xe2c423402b80b2 0x17c29189cb0f9a) (w 0x19e4e587cd00ce 0x13b427181330479 0x40c1c04095845e 0x2a05ac13d008a)))) (q (q (q (w 0x25405a80bd03b2 0xbc025815900ce 0x1c00681f100ae 0x1f344e5816502b6) (w 0x17c02c804d0056 0x25642780b880cf 0xd1c10282291139 0x94407d809505ce)) (q (w 0xdc0fd800b04ae 0x23c049858b006a 0x11c0228133009e 0x1340258159027a) (w 0x340f8805700b2 0x272c0b2815b000e 0x116033802b0f9a 0x15c025815901d9))) (q (q (w 0x594003800d03e2 0x1f340ad8045017a 0x73407f40479396 0x24a027c035012e) (w 0x2c09b820302da 0xf5c17982e7009e 0x1640258159008e 0x1c00681f100ae)) (q (w 0x2fc05e802b02ca 0x272c3e6815b008a 0xb9c0ff80b6808f 0x24c01a80370016) (w 0x11c3f28133011e 0xac02280bd017e 0x56c0b281f100ae 0x13400387cd02b2))))) (q (q (q (q (w 0x584006804b1396 0x17aa005c7cd1396 0x452006c00b0f9a 0x57433580c1049a) (w 0x26240fc8171020a 0x2c00387cd0bf6 0x2c2a1800d01b6 0x1c2a4802e800f)) (q (w 0x1e44b87cd0016 0x6542a1818b0cd5 0x26fc16189108017 0x272c4df400d8576) (w 0x11605d81008057 0x8e011880b01c9 0x11e25488e50dfd 0x11401180f7017e))) (q (q (w 0x1b44006808d012e 0xa0c1188035000e 0xac15b82b511f6 0x4e4080402382b2) (w 0x23ec14180350046 0xac0ac82b5056e 0xb54042876c8047 0x56402d88fb04fa)) (q (w 0xd601580230306 0x5dc07d86a301c9 0x23ec05e89870ffe 0x60c00381590ffe) (w 0x11601a802b0046 0x24c2eb8049001d 0x261c0a2840d0346 0x1d0c1ef803502b2)))) (q (q (q (w 0x8ac0038131050a 0x60c022827d11f6 0x25a007c02b0046 0x3c05f80f5008e) (w 0x11413e88fb0456 0x1c368800d02b2 0xd401580230306 0x9f433a8180801b)) (q (w 0x40c200840d050a 0x2b438e80fb130e 0x261c362811b0166 0x3405d80c3014e) (w 0x4c40ac8023006a 0x1832006c02b000e 0x36063800d00fe 0x3431582bf0055))) (q (q (w 0x3e08182a2801b 0x1882011c06d03b5 0xf04009402b85c6 0x13440bd4013819e) (w 0x116111889c806b 0x1b4a023c52101dd 0x28438d404987d2 0x171a025c6690bbe)) (q (w 0x6cc31d404d834a 0x16616c8440809f 0x872033c0a9086d 0x13d422086fb0cc6) (w 0x54401e801700b2 0x5e31a83c9029a 0x10201ec75d0e2d 0x1fe49780418596)))))))) (q (q (q (q (q (q (q (w 0x21635088090bc5 0x1ae2046c56906ad 0x23e06986bb0256 0x1f1a049c27b024d) (w 0x19bc355407f80fe 0x25e0698066812b 0x1ca439385291005 0x134435540a18d4e)) (q (w 0x1e8404286b2814f 0x13ac0ea8224810b 0x15da059c5890d16 0xfc35040b5854e) (w 0x1a40a8403f81a6 0x2e61e18440816f 0x6dc22080130481 0x1aa42f1806906d2))) (q (q (w 0x4c2009c0d30cae 0x12bc27f40bf8a76 0xd0c1a683fa8183 0x31e0ea86a68187) (w 0x104c21340cf8e5a 0x1eec35982a70f7a 0x36e12780d9129a 0x6342c588750651)) (q (w 0x2294149823903a6 0x9c10081aa81bf 0x1b4a06dc14701b6 0x36c2ed86bd1392) (w 0x20341a540db828e 0x43c08e40ed905e 0x140c209834b0982 0x196c365869b0fd2)))) (q (q (q (w 0x15a42b386bf0d82 0x3d6209834a81e3 0x1a9a07bc1110ace 0x3de08880f70916) (w 0x44407b80f50da9 0x3c606d856701e2 0x34c1fe835502a5 0xbc1c2811100be)) (q (w 0x51c07880070262 0x52078c0db0ace 0xa7a047c6bf011e 0x1794039805100ae) (w 0x31406b81070326 0x23c01280530052 0x40c04e80110bfe 0x1a6c3f484130696))) (q (q (w 0x1b0432d86cb0d8a 0x227426785670d7e 0x1a9a008c0db01e2 0x52012c56701ea) (w 0xa606280d300a6 0x15e0888051829a 0x15c267856701d9 0x3c40088111004a)) (q (w 0x2c4096401181b6 0x8d41d18691111e 0xb8c2408247006e 0x392012c44d11d2) (w 0x40407d80310162 0x189424780bd0572 0x23a401285ab0906 0x5640b089bf089a))))) (q (q (q (q (w 0x440b2815b000e 0x2274267814701e2 0x271c35e401181b6 0x51c2ed40258e46) (w 0x4600886d3004a 0x1ae438281d50d41 0x249c35040258d9e 0x440124073854e)) (q (w 0x2740a38846813b 0x20dc10340118022 0xe2c363409d8e02 0x36e2bf80bd8d72) (w 0x1aba072c4cb0b2d 0x151c06d81110916 0x151c2bf838b0022 0x4406d811100e6))) (q (q (w 0x18cc39140738a8e 0x151c008807303c6 0x17c3d2849280e7 0x5a40988147005e) (w 0xe2c36740db800e 0x1cc29286dd0a8e 0x444ab40738022 0x10dc02b85c881db)) (q (w 0x263c36380ed0d5e 0x15e03980110e3e 0xfb2076c4b51299 0x1ac00085c1071a) (w 0xc6c2ea835b081e 0xa406880cd0e86 0x15a433d86b301da 0x1ef41b3877d0aca)))) (q (q (q (w 0xf5a076c94d0f36 0xc6c25a80c50ede 0x12d406280530d5a 0x1dfc4a680ed0a3a) (w 0x14e46a87bd0f36 0x3b63b980290151 0x1b2c34d87e90716 0x14c26580e900e6)) (q (w 0x1722074c07300ae 0x259c350843700a2 0x14c0a380e90e8a 0x146008807300ae) (w 0x1a9413a80ed0b2d 0x14c02881e30e46 0x14602b80730022 0x1f12029c119086d))) (q (q (w 0x1b744c486cf0996 0x1ca2028c01100a2 0x51c42380270716 0x144003877f0022) (w 0xe2a013c05102d2 0x1b3c00381310a36 0x1b8400886dd1312 0xd0a008c051004e)) (q (w 0xd0a013c3630832 0x14626083eb048a 0x15ec22b81e50b99 0xb4c10c805102ae) (w 0x150c28184c107d6 0x196c360857f08b6 0xda43f4869b0d96 0x13542f286bf0d72)))))) (q (q (q (q (q (w 0x42c068819680a3 0x1e3c2a6804080af 0x1962039c7350d66 0xbcc1ce853111de) (w 0x2141eb849107aa 0x1bc43480c50c32 0x26c402880110bc6 0x125402887c700e6)) (q (w 0x122c0a4892e80df 0x1cc037806904ea 0x1be24a80510f8e 0x24bc269810d00ad) (w 0x1a842d884370916 0x125422d806f0cc6 0x1442a6857f09aa 0xd0a028c051019e))) (q (q (w 0x70c27e405783fa 0x1b0403e84d5043e 0x212c15682ab0cb6 0x1a6c3f48503135a) (w 0x1be028857f0d96 0x1e3c2a684950081 0x1ce35987350f8e 0x1b41a981db00ad)) (q (w 0x87c0f7850c80af 0x9e43e389530382 0x1aa432b82a70a06 0x1bc03989b10a9a) (w 0x33c26a805100fa 0x145c1c5405180de 0x1b1c35c85430d96 0xe2c3a3406f80a2)))) (q (q (q (w 0x23f2039c57f0a9a 0x15fc0f580731026 0x146012806f00a2 0x1fa401f808f00cd) (w 0xb7c00a87ad0d36 0x19e36580510022 0x227407986bb0881 0x1afc03386c706ce)) (q (w 0x1742033c0510022 0x1acc234815100ae 0x15e17587350cf6 0x1dfc02b83df00b1) (w 0x440c58015007e 0x1460338051089a 0x14439680c700cd 0x1ae42d8895280a3))) (q (q (w 0x207448c405180a2 0x140c3ad861d0a62 0x1ad434e823b10fe 0x61c2fb866080af) (w 0xa5430e81d311de 0x1a3c20183910eb6 0x1494370801100ae 0x15e35a869d0476)) (q (w 0x541ef80d3002d 0x1a740278057002f 0x149436a86e1028e 0xe74330405780a2) (w 0x5c0e781f707aa 0xc84193869d009e 0x440a3852500ae 0x5e02886d50dc2))))) (q (q (q (q (w 0x146c1ef803f00b1 0x4400b82df002a 0x14436786d50dc2 0x21fc24c869c802f) (w 0x1b3c00b86dd0996 0x71400a404f80a2 0x111c027844d0316 0x14436a8011002e)) (q (w 0xe5c0cd80e6802f 0x165a027c44d0a72 0x5a028c2750152 0xffc0aa405781b6) (w 0x56c206841d046a 0x12a417b87e080b3 0x11341bf804f05ce 0x16543b340318062))) (q (q (w 0xdf41e682e9058e 0x19b4018803f01ce 0x4402c88ef074a 0x56c01781610262) (w 0x5a43d3814702ca 0x15c2268017000e 0xfe28d84b28063 0x1a0c11480c109c1)) (q (w 0x3ac281848106ee 0x146c20685310af2 0x4c436a814702ca 0x1a0202bc6cf000e) (w 0x4bc09f80b1006e 0x46c05d84070252 0x4c40ac803f01c6 0x1b540b28161000e)))) (q (q (q (w 0x51c0ad854300ae 0x5c01886b50dc2 0xa1c2ab403f8022 0xffc0d38571013e) (w 0x107420f823506fa 0x1c09883df0a36 0xacc07340578dc2 0x1c09883df00be)) (q (w 0x1b5402b83a50dc2 0x4401f803102b6 0xc0200bc147002e 0x13a432e403186d2) (w 0x26c4275403f802e 0xfc345882f044a 0xf9c010403f802e 0x860138425038e))) (q (q (w 0x13a401f858900b9 0x3642cb4027802e 0x5c34586b311ee 0xd9c24d8630807f) (w 0x179c45085c480af 0x15c284839b074a 0x394382872d0efe 0x44382803f0e8e)) (q (w 0x23dc0a381ab004e 0x3142fd403f802e 0x168404d844880af 0x7b410f80210376) (w 0x7413f80310556 0x1ae432d86c109aa 0x5200ec69b044a 0x1fa44a6801d012e))))))) (q (q (w 0xfc00b82250d36 0x14742cb401d804e 0x75403c40218d62 0x146069805080b3) (w 0x2cc00b89110835 0x5c008801d00b2 0x165a00ec03f004e 0x744be882f0f7a)) (q (w 0x8403c401d802e 0x1dfc02881788043 0x9c0088021002a 0x5c00e85c9007e) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1841990940500246534),(1,16711630971),(2,1080984316958097520),(3,1761313),(5,7932937701499409055867),(6,128649974784033),(7,542253404097739906864235372566),(8,74961924076662450043486239),(9,356559980353289128373343477783),(10,14362820694),(11,9150643533478849101855),(12,3579078210303484485654),(15,1121525515335147634),(17,123615579906890551015989263),(18,1116998273187037216),(20,71032915135853724371771415),(21,8523382168583398826098),(23,864793393640194081),(24,64983821524875130953785361),(25,132499137585207),(26,8486466127796984553551),(28,126451823632439),(30,981886979790856219),(32,2474738729894763290553621693259825),(34,16174686381),(35,1121498569515057239),(36,8043645170495120924736),(37,38219726973982721930944437940302110742),(38,1598832848935682120),(39,8671010166568230797426),(41,8855491099956159103034),(42,120410952949907),(43,120410952581143),(47,442401),(48,34564065977383691047795050085079924872),(50,156546506101198065766588267816342144671770),(52,79168461332495),(56,102258943918134),(58,67078128984143),(59,9187564043225441599641),(60,120410952581174),(61,126458267345010),(63,2474738729894763290553621558853654),(64,120960977133715),(65,85214298890262),(68,9187564043215508561952),(69,8486484164188880920609),(70,274852008419498889358411554838),(72,9187564043224904753297),(73,302091525835650984458844602400),(74,15435948086),(76,12886081569),(78,72543592394185937017856032),(80,131957099593815),(81,9187564043225575850098),(83,126451286925366),(85,1121528812528042168),(87,8855148809891132956694),(90,9150296665039149727774),(91,648548035303038998),(92,4390761986540853002263),(94,1080966173338550330),(95,963837397849006113),(97,302086689431369222394378141711),(100,117658348617751),(101,4243043903368260214809),(106,16107036726),(111,21468381342019552398240725293194734314760419139610),(112,127008022716551),(114,549504033309188161),(117,8855301933377975492641),(119,136901680873582),(121,8671010166568364925042),(122,36876333112329750284861466),(126,15772000427),(131,436892596644790289),(132,9187577554025263587538),(137,67078129016911),(140,1080992565912526906),(144,8670960626972396986483),(145,118211594100883),(146,1080966172600033338),(152,14362001441),(154,75264635327069211141005426),(165,4442367672172428807261992662589454),(166,17594266632214),(167,17594266632206),(168,17594266599438),(173,105563720744993),(174,118207768846450),(175,8855274878243026100282),(176,105563720712225),(178,105563720646689),(181,1053947874109210688),(183,102264782938136),(185,75264155635162102235725938),(186,97311141593120),(195,1085496717511073962),(196,1121528813870227632),(197,1017933926738903154),(199,91819019944070),(200,94018043199622),(202,124804368777350),(204,8670956121169920614514),(205,1058472916428152946),(206,95117554827398),(207,1121523864591007859),(208,9187564043222891233395),(214,194620672491619),(215,1085496717980836020),(216,131957033410763),(218,1062978719373975691),(222,117657945448526),(223,508960090113040416),(227,1837523629186318408),(228,1121528813869998255),(229,9187564043226314358899),(232,9150620994035537264704),(235,101709188136992),(237,15089702383366206349318),(238,102265185591326),(239,105565599793213),(240,31903946627661635020573937464189911071),(241,131956025974874),(243,986406529921056882),(261,53332421509152),(263,1080983764786225245),(265,4422025850815586880216863391080470),(266,14351832620417824284678),(271,277328793864097631546246447120),(274,128655343607866),(275,614074480144502383548507308087),(278,9187564043226314358957),(283,7084382987553988771984),(287,297135835857889432578000748568),(288,15052993577442018517068),(289,128655343665262),(291,127008761258150),(292,115461137539186),(297,85769491177500),(298,1116959785179602974),(300,1121528813870252205),(302,986399382491603098),(305,9187564044875917033643),(306,292766964819157017),(307,1117019159613300846),(315,9187564043225844498547),(317,36876406962359739313782833),(324,9187564045425672847533),(327,1121528264047149174),(332,126456320417847),(333,15705358563),(334,1121524415823773900),(338,131951596789784),(340,981886983951794198),(343,1035952173807517815),(344,1035930177064779831),(350,102262299803703),(352,8043645209524696244251),(356,1085496168627806413),(358,1085434587788042295),(360,35738154827808),(363,1121522765012476015),(365,134698362568764),(366,1080950780175761438),(374,1035914783902056478),(375,594277112176858300195380060191),(376,1035933478015516705),(380,131957099806838),(381,136347428249630),(384,64983821448313937288486929),(387,9187564043223227007144),(417,53332488618016),(418,4390617855957936635927),(420,9187446934790850691186),(421,302090920856209824533436432410),(423,136905372598441),(437,128108541436114),(439,66499000698567076326113426),(447,1085496717980950733),(453,67078129066063),(461,120410953375858),(464,120410684416114),(479,3579078225698459222047),(489,817073675299505495314382028870),(498,1058472916629209118),(500,63229301317719),(507,1040455773166362759),(508,4206294548001438785567),(517,124258908258418),(532,15436013646),(533,436881601528569878),(536,409860003831472142),(538,119857371389982),(539,8188248174),(540,136904701190297),(542,126456723005504),(543,3549842615918109361077195423080470),(544,53332220182560),(546,126458467835994),(547,1080969470195408960),(550,129208120270962),(551,15705333875),(552,15436898419),(553,136905574072434),(554,508960090381475872),(559,9187564043225106022514),(561,136905372541043),(564,7919747131),(571,1121528813870276723),(572,15436013664),(574,436897547735801887),(579,131947905556534),(581,517949695235383322),(588,67077927714871),(590,616566985867583820107105140768),(593,1121531011081502901),(596,132505379938449),(602,409860003831472150),(605,1058458625931321514),(612,1080990367291924544),(614,15705358447),(627,116009685147786),(633,134705409843314),(635,1753174),(636,545000433883217976),(642,1085494517279613073),(645,136905641074802),(646,67077994807356),(662,8670987648570161209459),(664,121510733349021),(666,986406529451376754),(667,136904768651379),(669,67077591982135),(673,12483256435),(674,1121528813870293106),(677,70730203939519857429315664),(683,1058473471284658290),(686,1121528813870358643),(687,120410953269362),(688,136903225057395),(695,131957099700320),(700,549504033309335631),(702,75264524655623512339390578),(704,128658296463466),(706,14315123789751604543522),(708,128655746261056),(709,1058472919582457970),(710,64878770217019),(714,1040455772226838663),(715,67078129041473),(725,8671014676764995158130),(726,1044962122311319761),(728,136352327385145),(734,128657491091546),(737,1121528813870096557),(740,16108044399),(741,120410952753266),(743,1121523315976626377),(744,391843406298734618),(745,508960089509019662),(749,981890282486972449),(750,126458670014677),(758,15436791927),(760,1017928976990093426),(761,986406527370879090),(765,120410952876146),(768,136354877857907),(770,1067473522573025395),(772,990912328974811250),(773,1053947878404218944),(777,124808193777771),(779,1080993118353596618),(784,8523382168583935721586),(785,128653061906456),(788,1058473471284396146),(794,517962341498273814),(800,62870636662092568835793031),(810,1121528814205984976),(818,98967590625448),(819,67077927714903),(824,396364600662482975),(835,126452025417838),(838,1040449725651321031),(839,120960977551507),(861,1117010367815032890),(865,126456320417850),(876,524342),(897,864777997994369054),(900,1080983763846643793),(903,544971293066715168),(917,12483256416),(923,126458467901530),(926,136354877866095),(928,3209999211442194341917),(936,544988885588344857),(944,1062978719844090060),(945,53332421459994),(948,1121528814004502732),(955,981902372550991895),(956,3579078213603831308302),(959,16644751479),(960,16644882551),(967,436884901942722591),(970,136905574195431),(971,14631256187),(974,117660630048832),(985,131951999442974),(986,131954281144384),(989,136352327721024),(995,35738087718944),(998,193),(999,126454441304094),(1000,128653464559646),(1015,616566985867583820107105132576),(1016,1121528813870399654),(1017,1116979576859156510),(1022,990912328974876819),(1024,130306826453197),(1025,7919771755),(1027,129207784136843),(1032,75264524664630713406521488),(1036,265729972281516054),(1044,120410617782426),(1045,986403230916870298),(1047,15704383584),(1059,105563720106017),(1060,1053963273782313164),(1063,73752592532275843088703636),(1066,1121528813870252208),(1068,1080993118353195178),(1069,8892195436922919960721),(1075,436866758121570326),(1081,698125016478736426),(1082,129207784546474),(1084,64878770241595),(1086,1040455773099180166),(1087,864793391291850816),(1092,124806650757288),(1095,98967590600871),(1097,119861129699418),(1099,187),(1102,174),(1103,8855419042361449373723),(1104,14430126215),(1106,4501415417289309044767),(1110,508960089508675613),(1113,136904701657257),(1115,481938492550144026),(1122,1035945574924869696),(1132,1040418382992457758),(1143,1058466873409249419),(1151,1121528814205984944),(1153,16711065657),(1155,1053944577990287390),(1160,15704998011),(1165,127008022667399),(1169,1121523315976298665),(1175,517946396499173398),(1182,136905372786872),(1188,1058470171944280203),(1192,35738154893344),(1193,35738087784480),(1198,698111270704111638),(1207,15435948128),(1216,1080993112984207494),(1225,126456320352314),(1226,1035948325248606408),(1228,990912328639283339),(1229,127008761372807),(1247,1053947876525031457),(1253,159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x211c3bf85510225 0x44003802f137e 0x532008c017028e 0x8c0a6400f801e) (w 0x334000401d82a2 0x5aa000c01d01a2 0x4400b87bb0c16 0x762bc86dc8023)) (q (w 0x1ad436d858d0db9 0x8e00882668043 0x44410a87190b09 0xfe2e88014804f) (w 0x1aaa011c5430045 0x9415384d10e1e 0x4401189930e7a 0x8c43f84368047))) (q (q (w 0x8c21e80110c02 0x1e0421b40238022 0xe2c37c40258022 0x1e5c01240518e52) (w 0x3740ae800a80b3 0x89c2aa87508017 0x1afc21b800b02de 0xc9c34d86cb0f02)) (q (w 0x62c2fd85350536 0x40c01180590022 0x1afc35d800e8017 0x164005801501a6) (w 0x2e34d80110f02 0x1640118057029a 0x11a434d800b007e 0x264c005c0110f02)))) (q (q (q (w 0x29c2d8400f8022 0xa9c1fc402384ea 0x1cf40118952807f 0x2e007800b0022) (w 0xdbc0c385dd0845 0xe6c00485f30332 0x1b3c06184308013 0x440e8400f8826)) (q (w 0x2c35a85490016 0x2e008800b087a 0x2c01281690e55 0x2c008816912de) (w 0xf7c338805e8047 0x231409886e10daa 0x2c0118011000e 0xf5406282a88017))) (q (q (w 0x148c290801508ee 0x2c077800b028e 0x24f40e482368023 0x11fc2d6822d10aa) (w 0x22cc25c888e8047 0x113431481af0ec2 0x117a012c47f003e 0x1660058057869e)) (q (w 0x24f413681750145 0x1c4069821280bb 0x24f4136805d002a 0x51c02c83610a96) (w 0x960058011004a 0x2c0a3885b10a9 0x15142544059804a 0x2c008802500b2))))) (q (q (q (q (w 0x9633380148023 0x19202cc5230b2d 0x227c38086730e62 0x148c072405d8e12) (w 0x19637c87290d4e 0xd9c35c823b1149 0x176243870900ba 0x17410580590d49)) (q (w 0x44005800300ca 0x1760af86b880b3 0x392032c2650c05 0xd343b140679126) (w 0x17404e81110ef2 0x1c6105806f8e12 0xc14184806d0035 0x9bc12f823f004e))) (q (q (w 0x11f4153895304ca 0xd0c20c8417029a 0x394168821b042e 0x19a400580030a56) (w 0x1af4153871f0e32 0x9844a8401b877a 0x6c014871d1006 0x1af4153871f0d4a)) (q (w 0x1c437b871f00ce 0x4402c800300de 0xd14401401b8016 0x1a9c25a80290e4e) (w 0x6c35f87170e52 0xd22008c01100b2 0x138c27284b70912 0x1a1a013c4a90037)))) (q (q (q (w 0x166008800b0006 0x10da013c229004d 0x1de2033c0030d86 0x1a621b803900d2) (w 0x9c03480310bdd 0x12a018c00300f6 0xc400a83bf0eee 0xc421484368063)) (q (w 0xc0a382c700ce 0xc602c800b0022 0x12e35e805d0415 0x39438f405d807e) (w 0xc402e86f70e6e 0x44005800300b2 0x160445b84288063 0xc21b80670222))) (q (q (w 0x16439b843680b3 0x4400580310006 0xc423c84368063 0xc600580030022) (w 0x1662ae8477080d 0xaa02ec6170811 0x2e40a8402b85c2 0x76c120844080cf)) (q (w 0xf0c0df406980da 0x115420c806910ce 0x1a6c001849880d3 0x224005406d8016) (w 0x2ac1b5406d80da 0xabc21b406f8a82 0xc4036807188a2 0x652036c00b0006)))))) (q (q (q (q (q (w 0x22841db80811332 0x1ce1c8810907aa 0x1ce039829d0a6d 0x10ac30c808304b9) (w 0x14dc23283d7018a 0x1cc17082e50642 0x18203ec44f0d36 0x20a401d853106f2)) (q (w 0x18c05680d7080e 0x26041ce814b07aa 0x143201dc1471292 0x12c415389531206) (w 0x248c1fb803b0d5a 0x178c44e807d0b9e 0x1a6c35784870602 0x1b401880030d42))) (q (q (w 0x2c00184990016 0x1c40058003004a 0x96018800b0006 0x200430480911021) (w 0x11fc0b982c9058e 0x62c226802b0736 0x18844ae88288057 0x31423281350a16)) (q (w 0x62c1cd85fb0abe 0x1862e581948077 0x157c23282db0269 0xa9c1cd80030bf6) (w 0x9401d803080c7 0x16ac2be40718016 0x1f623f82290a0a 0x4e3508013016d)))) (q (q (q (w 0x7241368263087d 0x11340698529127a 0xb1c03e80230026 0x540058025028e) (w 0x1aa4034401380e2 0x19c34d86af0cae 0x19e3508487002a 0x1a62f8819b080d)) (q (w 0x14ec0018067086d 0xc03880150026 0x17b407740138016 0xe44346401580f2) (w 0x14f2033c3d507ae 0x132c39440718a16 0x49435c40798df2 0x13602681ac8103))) (q (q (w 0x1c9a042c007017d 0x139c07f400d801a 0x9a411c826d0816 0x91c01b81a904d6) (w 0x1134193832105ce 0x53c02185d2806f 0xe74091404380d6 0x23e1ce87fc80d7)) (q (w 0x6f2048c0030561 0x7741764035806a 0x26e106889c812f 0x227204ec2091139) (w 0x190444e409f9292 0x29e2ca889c8147 0x2272054c1c91139 0x68444e40ab81e6))))) (q (q (q (q (w 0x2c60da889c815b 0x227203ec07d1139 0x1c0984027804e 0x2c14c80968167) (w 0x21e204bc9cb0f9a 0x1f3435a86dd0992 0x74c43940b78532 0x2d605a863a8173)) (q (w 0x176a048c091012d 0xa3a05dc0b307d2 0x150205fc0970532 0x1b2038c0710ed2) (w 0x1f3435a86391326 0x118c4ca82e680db 0x1fe37d807e8183 0x1043e340c3892a))) (q (q (w 0x125406184d10e5e 0x30427b80d3125e 0x10f43e7845106fe 0xa643e6806d086e) (w 0x10605f80970006 0x1d61788075108d 0xc14c87cd0082 0xb040074041812e)) (q (w 0x1f3436a863b0da6 0x1f3c4528444801f 0x1b411d800f0932 0x2fc02080970006) (w 0x272c3e680410116 0x240ae8060801f 0x40c41540098316 0xc8404e814d09c6)))) (q (q (q (w 0x1061708187096e 0x34c02081d700e1 0x272c3e7800909ee 0x25c00780bf054e) (w 0x2444c987cd087a 0x61c124806e8013 0x6c022809d1112 0xe6c01381e705ae)) (q (w 0x19200dc07b0316 0x13dc01a80c9011a 0x25bc15380090036 0x1f3c4c987cd087a) (w 0x2fc00789cb0122 0xfc2224009812e 0x10f44c987cf0012 0x272c3e6809112de))) (q (q (w 0x1f344e58075001e 0x2604b80030532 0x13e2007c9cb0c71 0x2d405983df0fe6) (w 0x194438182fb0c8a 0x1f3400480170c72 0x272c1f2401b9396 0x2400d87cd002e)) (q (w 0x6e29180ef002f 0x21f2013c047002d 0x1c0b281610146 0x1e3c30e403582b2) (w 0x213c13688190a62 0x14f44c080c5014a 0xb9c04f899b00ce 0x18d41f082a4807f))))))) (q (q (q (q (q (q (w 0x13dc069853d0502 0x1e404087b3007e 0xb9c28880350036 0x11cc12381b105d2) (w 0x26c04e866508de 0x131425389cb1166 0x2400b87cd10b2 0x23c403818e806b)) (q (w 0x72c016855d00b2 0xd423f87f108da 0x642016c009002e 0x185c34788071336) (w 0xc8443a852d00ba 0xb6004802d06fe 0x1ad435f80250c71 0x246c0ca40358f9a))) (q (q (w 0x1214251403f80d6 0x10e42a0853d1112 0x32c4a882a504da 0x1ed43d982a702d2) (w 0x1f344e580790102 0x6c0048017005a 0x1f3401780348083 0x11e24f8276808b)) (q (w 0xb9c44485110f29 0x23fc2b0837b0466 0x5c01680410caa 0x5c02080470012) (w 0xa92020c02d0012 0x1ed43d980cb007e 0x1f3400d89cb0102 0x94c057403f8012)))) (q (q (q (w 0x2043d980d30e82 0x107c4e5815b004e 0x2c401f84f70242 0x9e020802d0f9a) (w 0x13c411d89cb0069 0xd629180170006 0xd4040848b0f69 0x1c1be84090206)) (q (w 0x9c30288010682 0xc8401684430f9a 0x10419082770082 0xba013c009002e) (w 0x12c35f402d9396 0x78404982ee805f 0x1e43da87b3041e 0xc3e6801b03c6))) (q (q (w 0xbe4e5802f002e 0xd63e687b50091 0x2ec03c81690f65 0x272c05987cd006a) (w 0x4fa01ac027005e 0x21541dc8143010e 0xb9c0548795015a 0x14da01fc4630aba)) (q (w 0xa8423f803f05ca 0x1f34209849d03be 0x24022834b0206 0x1ad401a80170006) (w 0x1afc20986b90f9a 0xfe4e580270d7a 0x1b4c36782c101e9 0x1063e6863b0daa))))) (q (q (q (q (w 0x11623f80770a6d 0x11e32180cb0c0e 0x1912024c4130fdd 0x1040238049114a) (w 0xd401380030036 0xfc11d80170012 0x1140b0401b9396 0xd43e6801b1396)) (q (w 0xc1a00dc0170012 0x9e49e84390502 0x16dc0e3830507a5 0x60218000806b) (w 0xfe02a80e10339 0x13dc27883dd0099 0x45c203803f06fa 0x23bc01a80010c76))) (q (q (w 0x18741d7840d0832 0x1ed445681bf0686 0x1b5436e86cf088e 0x116c24a865f0dae) (w 0x611d83f30a46 0x27c19384bb00e5 0xa94035891b033a 0x12644e587b30196)) (q (w 0x148c05e800101fa 0x2400b80030036 0x148c02840358f9a 0x34c265807e807f) (w 0x1f1c083821e8083 0x10433987310e02 0x34c4a8826f04e2 0x1eca020c2a7092a)))) (q (q (q (w 0x7a424c80411396 0x401f803509ee 0xc00d8523017a 0xbc3e68009002e) (w 0xa24117819e8003 0x4017c47f04b2 0x600d8009002e 0xc3e687b5086d)) (q (w 0xb7201ac523002e 0x14429181691396 0x148c00b8003006a 0x2400b802f0002) (w 0x1f3401640018036 0x1afc04080128037 0x11a2016c7cd0d6a 0x6436980ab0f3a))) (q (q (w 0x165a00cc6d50f6a 0x172017c0170006 0x1201ac3210106 0x1a420687c704f6) (w 0xb9c05389810742 0xbc03c82a7006a 0x2ac04f84f70a52 0x642268003009e)) (q (w 0x125446c8029005a 0x1f340048001002e 0x4425a81e2800b 0xa43e68019000a) (w 0x424a88d9005a 0x1b52002c9cb0012 0x2cc2948003003a 0x1f3400b8005108e)))))) (q (q (q (q (q (w 0x162c05c805c8023 0x564226804f006e 0x2cc29480090002 0x6600b8003000a) (w 0x642ed803d01bd 0xa40088169054e 0x1f3446c816502c2 0x1c2268003092a)) (q (w 0x6c00480170002 0x15a002c9cb000a 0x6bc28582e7061a 0x11fc00f84530aae) (w 0x5c000844d000a 0x131c36d40018012 0x172415e40058dba 0x272c07540098002))) (q (q (w 0x4600684c70e52 0x3a00bc00100a5 0x1f3400b80030016 0x272c01686388007) (w 0x90a001c0030d86 0x46400180b30a52 0x2c12a40038002 0x417c40178f9a)) (q (w 0x663e6800b05f6 0x2c00c89cb120d 0x21200cc0010f9a 0x401040118022) (w 0xb0445b401b8f9a 0x18ec367803b0da6 0x2dc00d89cb0f3a 0x436d80190012)))) (q (q (q (w 0x10da00dc7cd0daa 0x244400d80070f3a 0x163e68001000a 0x172400dc0010485) (w 0x1f34009401d8002 0x742b480bf000a 0x62c3098608803f 0x18fc22a840d086a)) (q (w 0x2fc004801f11b2 0x7429484f71396 0x7c009864c803f 0x2fc00e85691396) (w 0x62a00ec0050f9a 0xe4322803100c6 0x200c26384f71396 0x1ca4393856f0142))) (q (q (w 0xc00487cd003a 0xe00280190002 0x448887cd0021 0x244400b40038006) (w 0x133404840058002 0xb3435a40098002 0x448880030f9a 0x1afc009800e8023)) (q (w 0x243e6801b0066 0x262007c0110006 0xaf4007800700fa 0x1400180090f9a) (w 0x2c4e587d0800b 0x1e00080050f9a 0x16c1dc817f0289 0x1e5405685370b86))))) (q (q (q (w 0xdba007c47f004e 0x188c035800f08ee 0x1c22780cb0396 0x16243e880030012) (w 0x1400082250f9a 0x13cc0c48848801f 0x1f401187950152 0x16f4206800f0056)) (q (w 0x20bc11280490fde 0xc00087cd0b12 0x272c00380050012 0x133c4e588468007) (w 0x43e68003001a 0xe31b8001800a 0x1b62002c7cd0016 0x35401240078002))) (q (q (w 0x1f3434e86370d4e 0x4c00a40098002 0x1a9c06a800b0062 0x43e6869d0c6e) (w 0x402f89cb0012 0x1a9c01280148013 0x2e00087cd0062 0x1c00580010129)) (q (w 0x1a6a001c003000a 0x224003400b8002 0xc00280090016 0x225c4e5800100be) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h62 h91 h95 h97 h103 h108 h112 h114 h126 h184
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1119 82),Z2309,Z3925⟩,⟨Z383,Z1436,Z2679,(R Z4018 u23 23)⟩,⟨(R Z617 u108 108),Z1799,Z2965,(R Z4110 u103 103)⟩,⟨Z817,Z2067,Z3318,Z817⟩⟩,⟨⟨(R u65 Z118 65),Z1211,(R (R Z2376 u112 112) u126 126),(R Z3949 u103 103)⟩,⟨(R u1 Z424 1),Z1500,Z2733,(R (R Z4038 u91 91) u103 103)⟩,⟨Z654,Z1886,(R u63 Z3030 63),Z4130⟩,⟨(R u82 Z906 82),Z2109,Z3561,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1271,(R Z2460 u176 176),Z3970⟩,⟨(R Z509 u66 66),(R u127 (R u95 Z1594 95) 127),(R (R Z2801 u114 114) u126 126),Z4057⟩,⟨Z721,(R u98 Z1948 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4159⟩,⟨(R u18 Z981 18),Z2179,Z3706,(R u18 Z981 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1351,(R Z2619 u179 179),Z3988⟩,⟨Z556,(R u98 Z1735 98),(R Z2908 u119 119),Z4077⟩,⟨Z783,Z2011,(R u63 Z3233 63),Z783⟩,⟨Z1064,Z2230,(R Z3900 u23 23),Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1157 95),(R (R Z2326 u111 111) u125 125),(R Z3931 u112 112)⟩,⟨Z395,(R Z1441 u91 91),Z2690,(R Z4023 u23 23)⟩,⟨Z628,(R u34 Z1814 34),(R u62 Z2978 62),(R Z4115 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2083,Z3388,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1218,(R u63 Z2390 63),Z3955⟩,⟨(R u65 Z440 65),(R u62 Z1510 62),(R (R Z2748 u119 119) u125 125),(R Z4042 u91 91)⟩,⟨Z663,(R (R Z1900 u97 97) u103 103),(R u63 Z3037 63),(R Z4137 u112 112)⟩,⟨Z917,Z2117,Z3635,Z917⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2512,Z3975⟩,⟨Z519,Z1606,(R u63 Z2811 63),Z4062⟩,⟨Z735,Z1959,(R u63 (R u62 Z3128 62) 63),Z4165⟩,⟨(R u82 Z998 82),(R Z2193 u171 171),Z3774,(R u82 Z998 82)⟩⟩,⟨⟨Z309,(R (R Z1366 u31 31) u155 155),Z2630,Z3997⟩,⟨(R Z588 u140 140),Z1746,Z2912,(R Z4085 u112 112)⟩,⟨Z787,Z2020,(R u63 Z3241 63),Z787⟩,⟨Z1076,Z2236,Z3904,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1178 u119 119),Z2331,Z3937⟩,⟨Z402,(R (R Z1470 u31 31) u157 157),(R Z2697 u114 114),(R Z4028 u23 23)⟩,⟨Z634,(R u98 Z1829 98),Z3007,Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,Z3493,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z172,Z1225,(R u63 Z2398 63),Z3959⟩,⟨(R u65 Z447 65),Z1532,(R u62 Z2755 62),(R Z4047 u91 91)⟩,⟨Z668,(R u34 Z1916 34),(R Z3092 u188 188),Z4145⟩,⟨Z950,(R u34 Z2135 34),Z3651,Z950⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),(R (R Z2538 u97 97) u114 114),Z3979⟩,⟨Z529,(R (R Z1630 u31 31) u160 160),(R u63 Z2823 63),Z4068⟩,⟨(R (R Z749 u31 31) u143 143),Z1965,(R u63 Z3139 63),(R (R Z749 u31 31) u143 143)⟩,⟨(R u82 Z1011 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3823,(R u82 Z1011 82)⟩⟩,⟨⟨Z328,Z1399,(R (R Z2645 u119 119) u123 123),Z4008⟩,⟨Z597,Z1770,(R Z2938 u185 185),Z4097⟩,⟨Z793,Z2031,(R u63 (R u62 Z3267 62) 63),Z793⟩,⟨(R u18 Z1094 18),Z2247,(R Z3909 u112 112),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1199,(R u62 Z2343 62),(R Z3944 u91 91)⟩,⟨Z406,(R u95 Z1485 95),(R Z2722 u181 181),(R Z4032 u23 23)⟩,⟨Z650,Z1854,(R u63 Z3023 63),Z4125⟩,⟨(R u18 (R Z900 u2 2) 18),Z2097,Z3505,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1235,Z2446,Z3965⟩,⟨Z455,(R Z1548 u126 126),Z2783,(R Z4053 u103 103)⟩,⟨Z714,(R u98 Z1938 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4154⟩,⟨(R Z967 u91 91),(R u98 Z2163 98),Z3691,(R Z967 u91 91)⟩⟩,⟨⟨Z281,(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),(R Z3984 u91 91)⟩,⟨Z543,(R u34 (R u1 Z1666 1) 34),Z2875,Z4073⟩,⟨Z777,(R Z1979 u167 167),(R (R u62 Z3199 62) u190 190),Z777⟩,⟨(R Z1046 u23 23),Z2224,Z3868,(R Z1046 u23 23)⟩⟩,⟨⟨Z334,Z1407,Z2655,Z4012⟩,⟨(R Z613 u108 108),Z1792,(R (R Z2959 u123 123) u125 125),(R (R Z4105 u103 103) u112 112)⟩,⟨Z804,(R (R Z2058 u103 103) u112 112),(R u63 Z3272 63),Z804⟩,⟨(R u82 Z1109 82),(R Z2299 u173 173),Z3919,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),(R (R Z2323 u111 111) u125 125),(R Z3928 u103 103)⟩,⟨Z388,Z1437,Z2680,(R Z4019 u23 23)⟩,⟨Z618,(R u34 Z1800 34),(R u62 Z2966 62),(R Z4111 u103 103)⟩,⟨Z820,Z2070,Z3325,Z820⟩⟩,⟨⟨(R u65 Z125 65),Z1212,(R (R Z2381 u112 112) u126 126),Z3950⟩,⟨(R u1 Z426 1),Z1501,Z2736,(R Z4039 u91 91)⟩,⟨Z657,Z1887,(R u63 Z3031 63),Z4131⟩,⟨(R u82 Z907 82),(R Z2112 u97 97),Z3613,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2488,Z3971⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1595 95) 127),(R (R Z2804 u114 114) u126 126),Z4059⟩,⟨Z722,(R u98 Z1949 98),(R u63 (R u62 Z3125 62) 63),Z4160⟩,⟨(R u18 Z983 18),Z2180,Z3726,(R u18 Z983 18)⟩⟩,⟨⟨Z300,Z1357,(R Z2620 u179 179),(R Z3993 u103 103)⟩,⟨(R Z559 u91 91),(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨Z784,Z2013,(R u63 Z3234 63),Z784⟩,⟨Z1065,Z2231,(R Z3901 u91 91),Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1160 95),(R (R Z2328 u111 111) u125 125),Z3934⟩,⟨Z398,Z1447,Z2691,(R Z4024 u23 23)⟩,⟨Z630,(R Z1824 u164 164),Z2994,Z4116⟩,⟨(R u18 (R u1 Z838 1) 18),Z2086,Z3488,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u63 Z2392 63),Z3956⟩,⟨(R u65 Z441 65),(R u62 Z1513 62),(R (R Z2750 u119 119) u125 125),(R Z4044 u91 91)⟩,⟨Z664,(R (R Z1901 u97 97) u103 103),Z3071,(R Z4138 u112 112)⟩,⟨(R Z938 u23 23),(R u34 Z2119 34),Z3637,(R Z938 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),Z2513,Z3976⟩,⟨Z522,Z1617,(R u63 Z2814 63),Z4063⟩,⟨Z737,Z1961,(R u63 Z3136 63),Z737⟩,⟨(R u82 Z1000 82),(R Z2195 u171 171),Z3794,(R u82 Z1000 82)⟩⟩,⟨⟨Z315,(R (R Z1367 u31 31) u155 155),Z2636,Z3998⟩,⟨(R Z590 u140 140),Z1751,(R Z2933 u185 185),Z4091⟩,⟨Z790,Z2021,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z790⟩,⟨(R u18 Z1077 18),Z2240,(R Z3906 u103 103),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,(R u62 Z2332 62),Z3938⟩,⟨Z403,(R (R Z1471 u31 31) u157 157),(R Z2699 u114 114),(R Z4029 u23 23)⟩,⟨Z645,(R u98 Z1837 98),(R (R Z3016 u114 114) u126 126),Z4121⟩,⟨(R u82 (R u65 Z864 65) 82),Z2093,Z3495,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z175,Z1227,(R u63 Z2399 63),Z3962⟩,⟨(R u65 Z449 65),Z1534,(R u62 Z2761 62),(R Z4048 u91 91)⟩,⟨Z670,(R u98 Z1932 98),(R Z3093 u188 188),Z4147⟩,⟨Z953,(R u98 Z2148 98),Z3661,Z953⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R (R Z2539 u97 97) u114 114),(R Z3981 u23 23)⟩,⟨Z531,(R (R Z1631 u31 31) u160 160),(R Z2829 u23 23),Z4069⟩,⟨(R (R Z750 u31 31) u143 143),Z1968,(R u63 Z3140 63),(R (R Z750 u31 31) u143 143)⟩,⟨Z1023,(R (R Z2218 u108 108) u111 111),Z3824,Z1023⟩⟩,⟨⟨Z329,Z1400,(R (R Z2646 u119 119) u123 123),Z4009⟩,⟨Z599,Z1780,Z2946,Z4099⟩,⟨Z795,Z2034,(R u63 (R u62 Z3268 62) 63),Z795⟩,⟨(R u82 Z1103 82),Z2276,Z3912,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1200,(R u62 Z2345 62),Z3945⟩,⟨(R u1 Z411 1),(R u95 Z1487 95),(R Z2724 u181 181),(R Z4034 u91 91)⟩,⟨Z651,Z1866,(R u63 Z3024 63),Z4127⟩,⟨(R u82 Z901 82),Z2102,Z3521,(R u82 Z901 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R Z2456 u176 176),Z3966⟩,⟨Z486,(R u127 (R u95 Z1583 95) 127),Z2789,Z4054⟩,⟨Z718,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z4155⟩,⟨(R u18 Z971 18),(R Z2166 u108 108),Z3697,(R u18 Z971 18)⟩⟩,⟨⟨Z287,Z1344,Z2594,Z3985⟩,⟨Z545,(R u34 (R u1 Z1668 1) 34),Z2897,Z4074⟩,⟨Z780,(R Z1982 u167 167),(R (R u62 Z3200 62) u190 190),Z780⟩,⟨Z1053,Z2226,Z3895,Z1053⟩⟩,⟨⟨Z343,Z1413,Z2656,Z4013⟩,⟨(R Z614 u108 108),(R (R Z1793 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),(R Z4106 u103 103)⟩,⟨Z805,(R (R Z2059 u103 103) u112 112),(R u63 Z3273 63),Z805⟩,⟨(R u82 Z1113 82),(R Z2300 u173 173),(R Z3922 u23 23),(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),(R Z2324 u111 111),Z3929⟩,⟨Z391,Z1439,Z2681,(R Z4020 u23 23)⟩,⟨Z621,(R u34 Z1801 34),(R u62 Z2971 62),(R Z4112 u103 103)⟩,⟨(R Z826 u112 112),Z2076,Z3327,(R Z826 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R u63 Z2385 63),Z3951⟩,⟨(R u65 Z434 65),Z1503,Z2745,(R Z4040 u91 91)⟩,⟨Z659,Z1888,(R u63 Z3035 63),(R Z4135 u112 112)⟩,⟨(R u82 Z910 82),(R Z2114 u97 97),Z3632,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u91 91),Z2499,(R Z3972 u112 112)⟩,⟨Z512,(R u127 (R u95 Z1599 95) 127),(R (R Z2805 u114 114) u126 126),Z4060⟩,⟨Z723,(R u98 Z1950 98),(R u63 (R u62 Z3126 62) 63),Z4162⟩,⟨(R u18 Z985 18),Z2190,Z3756,(R u18 Z985 18)⟩⟩,⟨⟨Z302,(R (R Z1363 u31 31) u155 155),Z2623,Z3995⟩,⟨(R Z564 u91 91),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z4081⟩,⟨Z785,Z2016,(R u63 Z3237 63),Z785⟩,⟨Z1069,Z2233,Z3902,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1166 95),Z2329,Z3935⟩,⟨Z400,Z1455,Z2692,(R (R Z4025 u23 23) u112 112)⟩,⟨Z632,(R u98 Z1826 98),Z2995,Z4118⟩,⟨(R u18 (R u1 Z840 1) 18),Z2088,Z3489,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1223,(R u63 Z2394 63),Z3957⟩,⟨(R u65 Z443 65),(R u62 Z1515 62),(R (R Z2752 u119 119) u125 125),(R Z4045 u91 91)⟩,⟨Z665,Z1905,Z3075,(R Z4139 u112 112)⟩,⟨(R Z940 u23 23),(R u34 Z2122 34),Z3639,(R Z940 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),Z2525,Z3977⟩,⟨Z524,(R (R Z1628 u31 31) u160 160),(R u63 Z2817 63),Z4065⟩,⟨(R (R Z747 u31 31) u143 143),Z1962,(R u63 Z3137 63),(R (R Z747 u31 31) u143 143)⟩,⟨(R u82 Z1007 82),(R Z2196 u171 171),Z3799,(R u82 Z1007 82)⟩⟩,⟨⟨Z318,Z1394,(R (R Z2641 u119 119) u123 123),(R Z4000 u112 112)⟩,⟨Z593,Z1763,(R Z2934 u185 185),Z4093⟩,⟨Z791,Z2026,(R u63 (R u62 Z3265 62) 63),Z791⟩,⟨(R u18 Z1087 18),Z2241,Z3907,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1196,(R u62 Z2339 62),Z3940⟩,⟨Z404,(R (R Z1473 u31 31) u157 157),Z2700,(R Z4030 u23 23)⟩,⟨Z646,(R Z1850 u108 108),(R (R Z3017 u114 114) u126 126),Z4122⟩,⟨(R u82 (R u65 Z866 65) 82),Z2094,Z3496,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z184,Z1228,(R u63 Z2401 63),(R Z3963 u23 23)⟩,⟨(R u65 Z450 65),Z1538,Z2776,Z4050⟩,⟨Z698,(R u98 Z1936 98),(R Z3094 u188 188),Z4149⟩,⟨Z962,(R u98 Z2151 98),Z3665,Z962⟩⟩,⟨⟨Z244,(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),(R Z3982 u23 23)⟩,⟨Z539,(R Z1658 u128 128),Z2859,(R Z4070 u112 112)⟩,⟨(R u95 Z762 95),Z1974,(R u62 Z3184 62),(R u95 Z762 95)⟩,⟨Z1032,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3854,Z1032⟩⟩,⟨⟨Z331,Z1401,Z2647,Z4010⟩,⟨Z605,Z1781,Z2947,(R Z4103 u103 103)⟩,⟨Z796,Z2053,(R u63 Z3270 63),Z796⟩,⟨(R u82 Z1107 82),Z2283,Z3914,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1202,Z2362,Z3946⟩,⟨(R u1 Z420 1),Z1490,(R Z2726 u181 181),(R Z4035 u91 91)⟩,⟨Z652,Z1867,(R u63 Z3025 63),Z4128⟩,⟨(R u82 Z902 82),Z2103,Z3524,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1260,(R Z2458 u176 176),Z3967⟩,⟨Z497,(R u127 (R u95 Z1588 95) 127),Z2795,Z4055⟩,⟨Z719,(R u98 Z1943 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4156⟩,⟨(R u18 Z972 18),Z2170,Z3703,(R u18 Z972 18)⟩⟩,⟨⟨Z288,Z1349,(R Z2615 u179 179),Z3986⟩,⟨Z547,(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z4075⟩,⟨Z781,(R Z1983 u167 167),(R (R u62 Z3201 62) u190 190),Z781⟩,⟨Z1058,Z2228,Z3896,Z1058⟩⟩,⟨⟨Z353,Z1432,Z2670,Z4014⟩,⟨(R Z615 u108 108),(R (R Z1794 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),(R Z4108 u103 103)⟩,⟨Z808,Z2064,(R u63 Z3274 63),Z808⟩,⟨(R u82 Z1114 82),(R Z2302 u173 173),(R Z3923 u91 91),(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1126,(R (R Z2325 u111 111) u125 125),Z3930⟩,⟨Z394,Z1440,Z2682,(R (R Z4022 u23 23) u103 103)⟩,⟨Z622,(R u34 Z1812 34),(R u62 Z2977 62),Z4114⟩,⟨(R u18 (R u1 Z833 1) 18),Z2077,Z3328,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1215,(R u63 Z2388 63),(R Z3952 u112 112)⟩,⟨(R u65 Z437 65),(R u62 Z1504 62),(R (R Z2747 u119 119) u125 125),(R (R Z4041 u91 91) u112 112)⟩,⟨Z660,Z1898,(R u63 Z3036 63),(R Z4136 u112 112)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2115 u97 97),Z3633,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z227 65),Z1288,Z2511,Z3973⟩,⟨Z518,(R u95 (R Z1600 u91 91) 95),(R u63 Z2808 63),Z4061⟩,⟨Z724,Z1955,(R u63 (R u62 Z3127 62) 63),Z4163⟩,⟨(R u82 Z997 82),(R Z2191 u171 171),Z3773,(R u82 Z997 82)⟩⟩,⟨⟨Z305,(R (R Z1364 u31 31) u155 155),Z2624,Z3996⟩,⟨Z565,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2911 u128 128),Z4083⟩,⟨Z786,Z2019,(R u63 Z3238 63),Z786⟩,⟨Z1070,Z2235,Z3903,Z1070⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 Z1169 95),Z2330,Z3936⟩,⟨Z401,(R (R Z1469 u31 31) u157 157),(R Z2696 u114 114),(R Z4026 u23 23)⟩,⟨Z633,(R u98 Z1828 98),Z3001,Z4119⟩,⟨(R u82 (R u65 Z859 65) 82),Z2089,Z3491,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z139,Z1224,(R u63 Z2396 63),Z3958⟩,⟨(R u65 Z446 65),(R u62 Z1516 62),Z2753,(R Z4046 u91 91)⟩,⟨Z667,(R u34 Z1910 34),Z3087,Z4141⟩,⟨Z949,(R u34 Z2128 34),Z3641,Z949⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R (R Z2537 u97 97) u114 114),Z3978⟩,⟨Z525,(R (R Z1629 u31 31) u160 160),(R u63 Z2820 63),(R Z4067 u103 103)⟩,⟨(R (R Z748 u31 31) u143 143),Z1964,(R u63 Z3138 63),(R (R Z748 u31 31) u143 143)⟩,⟨(R u82 Z1009 82),Z2211,Z3813,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z321 u23 23),Z1395,(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨Z594,Z1764,(R Z2935 u185 185),Z4095⟩,⟨Z792,Z2029,(R u63 (R u62 Z3266 62) 63),Z792⟩,⟨(R u18 Z1089 18),Z2242,Z3908,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1197,(R u62 Z2341 62),(R Z3943 u23 23)⟩,⟨Z405,(R u95 Z1484 95),(R Z2721 u181 181),(R Z4031 u23 23)⟩,⟨Z648,Z1852,(R u63 Z3019 63),(R Z4124 u112 112)⟩,⟨(R u18 Z890 18),Z2096,Z3503,(R u18 Z890 18)⟩⟩,⟨⟨Z185,Z1229,(R u63 Z2402 63),(R Z3964 u91 91)⟩,⟨(R u65 Z452 65),Z1540,Z2782,Z4051⟩,⟨Z702,(R u98 Z1937 98),(R Z3096 u188 188),Z4153⟩,⟨(R Z964 u91 91),(R u98 Z2160 98),Z3670,(R Z964 u91 91)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),(R Z3983 u91 91)⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),Z2863,Z4071⟩,⟨(R Z772 u111 111),Z1977,(R (R u62 Z3198 62) u190 190),(R Z772 u111 111)⟩,⟨Z1043,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3866,Z1043⟩⟩,⟨⟨Z332,Z1404,Z2652,Z4011⟩,⟨Z612,Z1782,Z2948,(R Z4104 u103 103)⟩,⟨Z797,Z2056,(R u63 Z3271 63),Z797⟩,⟨(R u82 Z1108 82),(R Z2297 u173 173),Z3915,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1205 u23 23),Z2364,Z3947⟩,⟨(R u1 Z421 1),(R Z1498 u125 125),Z2732,(R Z4036 u91 91)⟩,⟨Z653,Z1877,(R u63 Z3029 63),Z4129⟩,⟨(R u82 Z903 82),Z2106,Z3546,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1268,(R Z2459 u176 176),(R Z3969 u103 103)⟩,⟨Z498,(R u127 (R u95 Z1589 95) 127),(R (R Z2800 u114 114) u126 126),(R Z4056 u112 112)⟩,⟨Z720,(R u98 Z1944 98),(R (R Z3121 u108 108) u123 123),Z4158⟩,⟨(R u18 Z973 18),Z2174,Z3704,(R u18 Z973 18)⟩⟩,⟨⟨Z293,Z1350,(R Z2616 u179 179),Z3987⟩,⟨Z551,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),Z4076⟩,⟨Z782,(R Z1984 u167 167),(R u63 Z3232 63),Z782⟩,⟨Z1059,Z2229,Z3897,Z1059⟩⟩,⟨⟨Z362,Z1433,Z2678,(R (R Z4017 u23 23) u91 91)⟩,⟨(R Z616 u108 108),(R (R Z1795 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),(R Z4109 u103 103)⟩,⟨Z814,Z2065,Z3317,Z814⟩,⟨(R u82 Z1115 82),Z2307,Z3924,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
