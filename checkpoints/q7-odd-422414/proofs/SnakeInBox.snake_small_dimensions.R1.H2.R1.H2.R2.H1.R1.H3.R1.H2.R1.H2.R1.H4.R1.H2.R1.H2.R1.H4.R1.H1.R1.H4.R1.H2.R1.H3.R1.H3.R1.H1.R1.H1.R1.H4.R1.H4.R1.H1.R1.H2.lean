import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 1482805) (lf 1810525) (lf 3277173)) (node (lf 13892837519) (lf 68723570860061) (lf 130307900334283) (lf 126456320278586)) (node (lf 84122774184073) (lf 58829979639883) (lf 14020102025498287898684) (lf 84122774184073)) (node (lf 10805829789) (lf 63228026183699) (lf 3473723) (lf 10805829789))) (node (node (lf 11208351879) (lf 31339772796951) (lf 6376087631) (lf 3383707)) (node (lf 5570224147) (lf 12483739806) (lf 15906480301) (lf 1917034)) (node (lf 50031738707987) (lf 1053962173398221003) (lf 3195139) (lf 50031738707987)) (node (lf 126455112851590) (lf 6241820755) (lf 3342667) (lf 126455112851590))) (node (node (lf 2885902347) (lf 8120639513) (lf 57731273252903) (lf 138548666662936)) (node (lf 99516339658901) (lf 56630687899719) (lf 134156727763122) (lf 99516339658901)) (node (lf 6862900449933387776138) (lf 15906513101) (lf 3522841) (lf 6862900449933387776138)) (node (lf 128655344107691) (lf 1540282755446259734) (lf 3490139) (lf 128655344107691))) (node (node (lf 11611119757) (lf 1414163272303001626) (lf 16712016103) (lf 126454441230366)) (node (lf 84023517546404981246148614) (lf 1035941177416278150) (lf 139104664330421) (lf 84023517546404981246148614)) (node (lf 17044242358287) (lf 184723389907016) (lf 3309867) (lf 17044242358287)) (node (lf 32439284424723) (lf 136353804877976) (lf 3309929) (lf 32439284424723)))) (node (node (node (lf 1204363) (lf 7852204085) (lf 12839352759550854397980) (lf 3424633)) (node (lf 9597722761) (lf 103916399665309) (lf 129758144512170) (lf 1687630)) (node (lf 6789122479188201341064) (lf 12175328513094859710474) (lf 139104597409980) (lf 6789122479188201341064)) (node (lf 1417385) (lf 133605092925651) (lf 3350935) (lf 1417385))) (node (node (lf 13356032135) (lf 1396146674501828630) (lf 6375989279) (lf 3506559)) (node (lf 10403094675) (lf 466977) (lf 1933520) (lf 128658296356966)) (node (lf 87421711769739) (lf 1053962173398212746) (lf 3293443) (lf 87421711769739)) (node (lf 1044936279962468488) (lf 14832804051) (lf 3162451) (lf 1044936279962468488))) (node (node (lf 11476770955) (lf 101717107875993) (lf 1612345848116068390) (lf 113260167282716)) (node (lf 17044108140563) (lf 56630687883271) (lf 68727597867123) (lf 17044108140563)) (node (lf 86322065875085) (lf 1695823) (lf 3473695) (lf 86322065875085)) (node (lf 12684992653) (lf 14430036119) (lf 3318163) (lf 12684992653))) (node (node (lf 2080497675) (lf 12685107371) (lf 136904835915945) (lf 102266795671606)) (node (lf 87421443301511) (lf 7047094345) (lf 1135043461982617780) (lf 87421443301511)) (node (lf 10551960965571011592206) (lf 14027448521) (lf 3277107) (lf 10551960965571011592206)) (node (lf 11289668611578937106450) (lf 1794139) (lf 3457387) (lf 11289668611578937106450)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 139103053766861) (lf 3187075)) (node (lf 114358739894408) (lf 139100906021021) (lf 200118431989836) (lf 138552290541646)) (node (lf 32437673631771) (lf 113813212455051) (lf 1139544861982818492) (lf 32437673631771)) (node (lf 3691307015) (lf 133605361377491) (lf 3547567) (lf 3691307015))) (node (node (lf 92919001325703) (lf 828762948696850582) (lf 194621209362531) (lf 102264782405656)) (node (lf 12013723795) (lf 178126521466952) (lf 64329148424243) (lf 138554169589866)) (node (lf 102814874558603) (lf 7315497035) (lf 3482023) (lf 102814874558603)) (node (lf 7181000715) (lf 2007253) (lf 3424599) (lf 7181000715))) (node (node (lf 13624270987) (lf 136901614182553) (lf 127558852821190) (lf 136349911810076)) (node (lf 47832447000599) (lf 113812943986823) (lf 139104933028083) (lf 47832447000599)) (node (lf 8117288054694580748428) (lf 12322848423588720590862) (lf 3195173) (lf 8117288054694580748428)) (node (lf 352271) (lf 14430150809) (lf 3342691) (lf 352271))) (node (node (lf 43432789794823) (lf 12550824091) (lf 136904835670185) (lf 1490998)) (node (lf 118209782161559) (lf 13490512009) (lf 1693423836756607032) (lf 118209782161559)) (node (lf 10671579287) (lf 1728595) (lf 3424567) (lf 10671579287)) (node (lf 133603213615283) (lf 12765570287955625000986) (lf 3244397) (lf 133603213615283)))) (node (node (node (lf 4764917767) (lf 12685058197) (lf 139103053652125) (lf 3416479)) (node (lf 1204243) (lf 1135011022429913260) (lf 15906726061) (lf 128657491050586)) (node (lf 50029859659795) (lf 129207314800843) (lf 1056893) (lf 50029859659795)) (node (lf 100616656707719) (lf 981902380739747986) (lf 3342661) (lf 100616656707719))) (node (node (lf 1138699) (lf 8120639543) (lf 16242229475) (lf 1245208)) (node (lf 14161436819) (lf 14228750536) (lf 1666395641519685682) (lf 14161436819)) (node (lf 120407194820747) (lf 14832738507) (lf 3211535) (lf 120407194820747)) (node (lf 129205167038635) (lf 1761367) (lf 3359067) (lf 129205167038635))) (node (node (lf 7453250302387237781643) (lf 33539064487979) (lf 1908841) (lf 113260301500446)) (node (lf 30238650327047) (lf 118211393151111) (lf 139104664576181) (lf 30238650327047)) (node (lf 1302559) (lf 114363102478478) (lf 3326245) (lf 1302559)) (node (lf 32439284441139) (lf 16711852185) (lf 3457383) (lf 32439284441139))) (node (node (lf 10671480971) (lf 4094124085) (lf 1630362445917470794) (lf 138550679928886)) (node (lf 118209782145159) (lf 1908937) (lf 136905574121656) (lf 118209782145159)) (node (lf 1318945) (lf 63227623530515) (lf 3211577) (lf 1318945)) (node (lf 837769598330101906) (lf 990912328639266970) (lf 3482023) (lf 837769598330101906))))) (node (node (node (node (lf 141838208024582) (lf 3825639475) (lf 68725718605909) (lf 3342709)) (node (lf 113810124955787) (lf 8389107765) (lf 130307900334251) (lf 128655343566906)) (node (lf 10268893321) (lf 50033081278475) (lf 139104664395965) (lf 10268893321)) (node (lf 10805829785) (lf 12470404365078758055954) (lf 3506491) (lf 10805829785))) (node (node (lf 13355835527) (lf 31339772698647) (lf 6376087583) (lf 3408255)) (node (lf 3422773267) (lf 499769) (lf 1135037413930401964) (lf 1982578)) (node (lf 50031738707979) (lf 981897982156300426) (lf 3227907) (lf 50031738707979)) (node (lf 12416524455) (lf 7852433491) (lf 3457359) (lf 12416524455))) (node (node (lf 5033385995) (lf 11511308765289750364184) (lf 56631493189671) (lf 86871887822876)) (node (lf 117108525703317) (lf 56630687948871) (lf 1099011914909499570) (lf 117108525703317)) (node (lf 8043618171440365453450) (lf 14027432077) (lf 3244315) (lf 8043618171440365453450)) (node (lf 128654404575370) (lf 12617996332616565440534) (lf 3178845) (lf 128654404575370))) (node (node (lf 13758603405) (lf 1414163272302936090) (lf 15638257865) (lf 128653464518686)) (node (lf 87421443301523) (lf 1035945575462789254) (lf 1135043461982863540) (lf 87421443301523)) (node (lf 10551960966121102983190) (lf 14027448525) (lf 3457327) (lf 10551960966121102983190)) (node (lf 63225878470707) (lf 1117010369560772760) (lf 3342697) (lf 63225878470707)))) (node (node (node (lf 9799024774) (lf 4094074901) (lf 12839492372788570325020) (lf 3449251)) (node (lf 14026924173) (lf 139100906021045) (lf 129758144315562) (lf 126457662455886)) (node (lf 1269787) (lf 12175328519691929477130) (lf 139104597278908) (lf 1269787)) (node (lf 1482925) (lf 118211795902611) (lf 3375425) (lf 1482925))) (node (node (lf 7305658333200028598407) (lf 1396146674501730326) (lf 1859683) (lf 3539327)) (node (lf 12013707411) (lf 1056825) (lf 1900752) (lf 136354877866086)) (node (lf 120407194837147) (lf 1679437) (lf 3326211) (lf 120407194837147)) (node (lf 1400875) (lf 16443416787) (lf 3293523) (lf 1400875))) (node (node (lf 13624254603) (lf 136901614297257) (lf 1612345298024710182) (lf 1277980)) (node (lf 30238247673875) (lf 12027664488512367419398) (lf 66528306159669) (lf 30238247673875)) (node (lf 103914386186381) (lf 43435743043599) (lf 3490079) (lf 103914386186381)) (node (lf 15906349229) (lf 118211661586583) (lf 3514795) (lf 15906349229))) (node (node (lf 43432789794827) (lf 12685107355) (lf 16712016073) (lf 113261912113206)) (node (lf 118208171548823) (lf 14027399367) (lf 2039929) (lf 118208171548823)) (node (lf 10805829787) (lf 1712335) (lf 3309875) (lf 10805829787)) (node (lf 11289920813158069854226) (lf 51133398278219) (lf 3506539) (lf 11289920813158069854226)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 121510733389981) (lf 3219847)) (node (lf 114359947870348) (lf 139100905971869) (lf 200119438647372) (lf 1753174)) (node (lf 50029859676187) (lf 129207314784459) (lf 1056863) (lf 50029859676187)) (node (lf 6912663591) (lf 120410953375891) (lf 3178821) (lf 6912663591))) (node (node (lf 11342651529) (lf 1515577) (lf 194621209395299) (lf 113259898847256)) (node (lf 14161207443) (lf 1679561) (lf 63228563054643) (lf 138555109113976)) (node (lf 120407060603019) (lf 7315529805) (lf 3514795) (lf 120407060603019)) (node (lf 58827831861259) (lf 1745045) (lf 3473751) (lf 58827831861259))) (node (node (lf 11476885643) (lf 833265998702641304) (lf 127558852821158) (lf 138548935098396)) (node (lf 30238650327059) (lf 127008023060679) (lf 136905641320661) (lf 30238650327059)) (node (lf 8117414157133615939732) (lf 12322848423038629232654) (lf 3227941) (lf 8117414157133615939732)) (node (lf 319503) (lf 16711868617) (lf 3359079) (lf 319503))) (node (node (lf 5301723143) (lf 12550758555) (lf 1117020816129196200) (lf 126456051843126)) (node (lf 118208171532435) (lf 1712329) (lf 1693423836756508728) (lf 118208171532435)) (node (lf 10671579279) (lf 50033618231379) (lf 3473719) (lf 10671579279)) (node (lf 133602810945683) (lf 12765570287955624935450) (lf 3309933) (lf 133602810945683)))) (node (node (node (lf 4765048839) (lf 16443220149) (lf 1135028616763703500) (lf 3441021)) (node (lf 1812111379) (lf 1532087) (lf 139104127639757) (lf 136354072559706)) (node (lf 32437673615371) (lf 120410416439435) (lf 1056889) (lf 32437673615371)) (node (lf 127005875314855) (lf 1089988771796639890) (lf 3211591) (lf 127005875314855))) (node (node (lf 1812062219) (lf 66524279136281) (lf 16242262243) (lf 126454038577176)) (node (lf 7748434236364146507923) (lf 1630279) (lf 1666395090623021106) (lf 7748434236364146507923)) (node (lf 120409073901723) (lf 15906480331) (lf 3211543) (lf 120409073901723)) (node (lf 129204227498123) (lf 47834326425623) (lf 3391835) (lf 129204227498123))) (node (node (lf 10537246859) (lf 33539064487963) (lf 66527500755017) (lf 117658348077086)) (node (lf 47830836371463) (lf 127007486173319) (lf 134706483601589) (lf 47830836371463)) (node (lf 18144022454295) (lf 114363102445710) (lf 3211559) (lf 18144022454295)) (node (lf 63225610018867) (lf 16711753881) (lf 3539303) (lf 63225610018867))) (node (node (lf 13892706443) (lf 4094124061) (lf 1630362445917470762) (lf 113262180548666)) (node (lf 7895918115861830975622) (lf 1646729) (lf 2072701) (lf 7895918115861830975622)) (node (lf 2214846493) (lf 63228026216531) (lf 3359035) (lf 2214846493)) (node (lf 1089973376620331187) (lf 120960977617050) (lf 3359091) (lf 1089973376620331187))))) (node (node (node (node (lf 1138823) (lf 4094074931) (lf 68725718605901) (lf 3252619)) (node (lf 113810124955783) (lf 8389107741) (lf 130307900137643) (lf 136351925076026)) (node (lf 10268876937) (lf 58829174300683) (lf 139104127525053) (lf 10268876937)) (node (lf 10805813401) (lf 12470512451469814947858) (lf 3522875) (lf 10805813401))) (node (node (lf 11208417415) (lf 30239992635415) (lf 6376054863) (lf 3441023)) (node (lf 5570256915) (lf 4094107681) (lf 15839592656) (lf 2031736)) (node (lf 85232590957988797898440714) (lf 1053955576194228362) (lf 3260675) (lf 85232590957988797898440714)) (node (lf 15637749927) (lf 7852499029) (lf 3490127) (lf 15637749927))) (node (node (lf 5033517067) (lf 101717107974297) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 954862087250813074) (lf 47834057990151) (lf 133605831098546) (lf 954862087250813074)) (node (lf 8043618172539877081226) (lf 15906611405) (lf 3408159) (lf 8043618172539877081226)) (node (lf 12684992683) (lf 14430134471) (lf 3244381) (lf 12684992683))) (node (node (lf 918828892453707914) (lf 1414162721943142426) (lf 15638257833) (lf 136350046027806)) (node (lf 100615582834835) (lf 1646665) (lf 1117027414004367540) (lf 100615582834835)) (node (lf 10551960966121102983182) (lf 14027448525) (lf 3522863) (lf 10551960966121102983182)) (node (lf 63225610002451) (lf 136353804779672) (lf 3391851) (lf 63225610002451)))) (node (node (node (lf 1105927) (lf 7852236853) (lf 139103053766869) (lf 3506553)) (node (lf 87970460827784) (lf 103916399599773) (lf 129207784521898) (lf 128656685744206)) (node (lf 17044376608787) (lf 120410416455883) (lf 139104060407996) (lf 17044376608787)) (node (lf 12081004712) (lf 133605361361107) (lf 3440961) (lf 12081004712))) (node (node (lf 10268778631) (lf 1396146124410372118) (lf 63229100089443) (lf 86871619387416)) (node (lf 14161191059) (lf 1441222253529727008) (lf 15839592656) (lf 138553901154406)) (node (lf 102814874558611) (lf 5436448843) (lf 3350935) (lf 102814874558611)) (node (lf 3959775243) (lf 14295916693) (lf 3342675) (lf 3959775243))) (node (node (lf 10403045515) (lf 136901614297241) (lf 128108608643271) (lf 126454307012636)) (node (lf 30238650343447) (lf 118211393167559) (lf 68727329415221) (lf 30238650343447)) (node (lf 121508719730843) (lf 12322848423588720623686) (lf 3522847) (lf 121508719730843)) (node (lf 15906218125) (lf 118211594469526) (lf 3162467) (lf 15906218125))) (node (node (lf 5301723147) (lf 103916399583387) (lf 16712016041) (lf 117659958689846)) (node (lf 100615582834823) (lf 1646791) (lf 1693423836756607080) (lf 100615582834823)) (node (lf 10805829783) (lf 1712333) (lf 3359031) (lf 10805829783)) (node (lf 11289920815357093109778) (lf 51133398278171) (lf 3539307) (lf 11289920815357093109778)))) (node (node (node (lf 4764852231) (lf 12685090997) (lf 139103053766813) (lf 3375485)) (node (lf 114359947870344) (lf 139100905906333) (lf 16980484331) (lf 1785946)) (node (lf 50031738724379) (lf 120410282221707) (lf 25636634718) (lf 50031738724379)) (node (lf 6912532487) (lf 133605092909203) (lf 3227973) (lf 6912532487))) (node (node (lf 13490135177) (lf 3825655861) (lf 133606435250403) (lf 117657945423896)) (node (lf 12013756563) (lf 1745097) (lf 1666395641519816786) (lf 12013756563)) (node (lf 120409073885339) (lf 7315628109) (lf 3547567) (lf 120409073885339)) (node (lf 1342130966965346314) (lf 16443482325) (lf 3490135) (lf 1342130966965346314))) (node (node (lf 13624369291) (lf 1116994424628740264) (lf 127558852591782) (lf 100066161770526)) (node (lf 47830836371475) (lf 118210990497927) (lf 136905641320629) (lf 47830836371475)) (node (lf 8117414157133615939724) (lf 114363102478534) (lf 3260709) (lf 8117414157133615939724)) (node (lf 166029074677774) (lf 14430052505) (lf 3408231) (lf 166029074677774))) (node (node (lf 5301854223) (lf 846779546229620890) (lf 1925227) (lf 128655075131446)) (node (lf 118209782145171) (lf 15638077641) (lf 16712114409) (lf 118209782145171)) (node (lf 10671546511) (lf 63227757764691) (lf 3506487) (lf 10671546511)) (node (lf 133602945163411) (lf 12765570287405265141786) (lf 3342701) (lf 133602945163411)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 995415378645057692) (lf 3539325)) (node (lf 1812127763) (lf 1532063) (lf 16980484301) (lf 138553095848026)) (node (lf 50029859659787) (lf 129206509461643) (lf 3162371) (lf 50029859659787)) (node (lf 127005875298439) (lf 1089990970819895442) (lf 3162443) (lf 127005875298439))) (node (node (lf 2885804043) (lf 3825639449) (lf 1892455) (lf 128653061865496)) (node (lf 86321931657363) (lf 47834058006599) (lf 134156727894226) (lf 86321931657363)) (node (lf 120409073868947) (lf 13758980237) (lf 3375385) (lf 120409073868947)) (node (lf 129205167022219) (lf 1540282755446358086) (lf 3440987) (lf 129205167022219))) (node (node (lf 11610988683) (lf 32439015923739) (lf 197919140266056) (lf 119857371365406)) (node (lf 47832447049751) (lf 127008023044231) (lf 139104933028053) (lf 47832447049751)) (node (lf 18144022454287) (lf 113813011087502) (lf 3309863) (lf 18144022454287)) (node (lf 63225878454323) (lf 136353804878024) (lf 3178857) (lf 63225878454323))) (node (node (lf 10671480967) (lf 8389107771) (lf 1630362445917274154) (lf 117660227125306)) (node (lf 10330428900450345598996) (lf 15638012041) (lf 14020102025498824900668) (lf 10330428900450345598996)) (node (lf 2214846489) (lf 50033618214931) (lf 3391803) (lf 2214846489)) (node (lf 1089971177462849682) (lf 120960977551514) (lf 3391859) (lf 1089971177462849682))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 68725718605853) (lf 3375481)) (node (lf 927828394254614662) (lf 11658900734477227950108) (lf 129758144512202) (lf 138550948364346)) (node (lf 10805780617) (lf 58829979607051) (lf 139104597410012) (lf 10805780617)) (node (lf 2392116) (lf 120410953392339) (lf 3277117) (lf 2392116))) (node (node (lf 13355901063) (lf 1396146674501828646) (lf 6376054815) (lf 3473791)) (node (lf 5570453523) (lf 499745) (lf 1933544) (lf 2064508)) (node (lf 87421711769747) (lf 1053962173263995018) (lf 3285391) (lf 87421711769747)) (node (lf 15637749897) (lf 1745107) (lf 3342673) (lf 15637749897))) (node (node (lf 10403029131) (lf 136901614297269) (lf 1612345848116297766) (lf 102265050841116)) (node (lf 1237015) (lf 56630151012359) (lf 2007157) (lf 1237015)) (node (lf 1286173) (lf 8707854109071898132620) (lf 3440927) (lf 1286173)) (node (lf 15906218155) (lf 14430134423) (lf 3293533) (lf 15906218155))) (node (node (lf 1171471) (lf 12685107379) (lf 136904835915977) (lf 138549069316126)) (node (lf 118207768879251) (lf 7047028807) (lf 1135041812513849524) (lf 118207768879251)) (node (lf 10551960966121102950414) (lf 14027448521) (lf 3162419) (lf 10551960966121102950414)) (node (lf 63225878437907) (lf 136353670561944) (lf 3441003) (lf 63225878437907)))) (node (node (node (lf 1006706695) (lf 12416622771) (lf 121510733455517) (lf 3539321)) (node (lf 936836692953890952) (lf 139100906021037) (lf 1941613) (lf 136353267253326)) (node (lf 17044376608779) (lf 129206509478091) (lf 1139544861982818492) (lf 17044376608779)) (node (lf 1368103) (lf 120410819158163) (lf 3522881) (lf 1368103))) (node (node (lf 11342520455) (lf 12282290327) (lf 194620672491619) (lf 100065759117336)) (node (lf 10403111059) (lf 696393) (lf 1990771) (lf 136355146301546)) (node (lf 120407060603027) (lf 6241755211) (lf 3449251) (lf 120407060603027)) (node (lf 7181131819) (lf 1810645) (lf 3408215) (lf 7181131819))) (node (node (lf 11476787339) (lf 136901614280857) (lf 128108608413863) (lf 128653330300956)) (node (lf 47830836387863) (lf 127007486189767) (lf 13724936103172250435636) (lf 47830836387863)) (node (lf 6936696433977169445004) (lf 12322848423588720623630) (lf 3178789) (lf 6936696433977169445004)) (node (lf 352295) (lf 16711868629) (lf 3309923) (lf 352295))) (node (node (lf 2080497671) (lf 12550824107) (lf 15638012073) (lf 119858981978166)) (node (lf 118207768879239) (lf 15638012103) (lf 13872528070710125199416) (lf 118207768879239)) (node (lf 10805829775) (lf 1712329) (lf 3408183) (lf 10805829775)) (node (lf 133602945179827) (lf 12765570287955625001034) (lf 3178861) (lf 133602945179827)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 139103053717661) (lf 3391869)) (node (lf 114359947853960) (lf 851282596235411612) (lf 15906726093) (lf 126458467762266)) (node (lf 32437673615379) (lf 129206375243915) (lf 8658067577) (lf 32437673615379)) (node (lf 1324114369164140550) (lf 133605361344659) (lf 3293509) (lf 1324114369164140550))) (node (node (lf 900812294652502150) (lf 3825655833) (lf 15705358563) (lf 119856968712216)) (node (lf 14161240211) (lf 1745101) (lf 1666395641519816754) (lf 14161240211)) (node (lf 120407194820755) (lf 14027432139) (lf 3383707) (lf 120407194820755)) (node (lf 102815948431499) (lf 14832803989) (lf 3539287) (lf 102815948431499))) (node (node (lf 13624500363) (lf 1531963) (lf 127008761233574) (lf 102265185058846)) (node (lf 47832446984211) (lf 127008023109831) (lf 139104664576213) (lf 47832446984211)) (node (lf 8117414157133615890572) (lf 936862535504150670) (lf 3309861) (lf 8117414157133615890572)) (node (lf 1466419) (lf 16711868569) (lf 3424615) (lf 1466419))) (node (node (lf 9961593097067773902854) (lf 1548349) (lf 58830516477995) (lf 136351656640566)) (node (lf 118208171532423) (lf 14027399305) (lf 16712114361) (lf 118208171532423)) (node (lf 720663361889681550) (lf 63228026200147) (lf 3522871) (lf 720663361889681550)) (node (lf 133603213598867) (lf 120960977617098) (lf 3285391) (lf 133603213598867)))) (node (node (node (lf 10134610055) (lf 31339772796967) (lf 6376087639) (lf 3359103)) (node (lf 3422740499) (lf 1499295) (lf 16980484269) (lf 1884262)) (node (lf 50031738740763) (lf 129207314768011) (lf 3187075) (lf 50031738740763)) (node (lf 100066833784966) (lf 1744981) (lf 3244363) (lf 100066833784966))) (node (node (lf 5033287691) (lf 8120639541) (lf 57731273482279) (lf 136349643374616)) (node (lf 117108525670547) (lf 56630151028807) (lf 134156727894194) (lf 117108525670547)) (node (lf 120409073868939) (lf 14832771277) (lf 3490073) (lf 120409073868939)) (node (lf 102266125508746) (lf 1540282755446358038) (lf 3473755) (lf 102266125508746))) (node (node (lf 13758472331) (lf 1414163272303001642) (lf 197920146923592) (lf 1294366)) (node (lf 47832446984199) (lf 963883583378350214) (lf 139104933028021) (lf 47832446984199)) (node (lf 18144022421519) (lf 1712209) (lf 3162411) (lf 18144022421519)) (node (lf 63225475784723) (lf 117661972889752) (lf 3211625) (lf 63225475784723))) (node (node (lf 13892706439) (lf 68723570860085) (lf 1630361895557480490) (lf 1523770)) (node (lf 10330428900450345598984) (lf 1663051) (lf 14020102025498824769596) (lf 10330428900450345598984)) (node (lf 2214830105) (lf 63227757748243) (lf 3440955) (lf 2214830105)) (node (lf 1089973376486105234) (lf 120410617757850) (lf 3424627) (lf 1089973376486105234))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x174a35ac2f30571 0x47c0b145d38c42 0x1ae61b283588d6f 0x18222c7c5350b1d) (w 0x16362c686098c16 0x114235dc11f0cfd 0xf5415c46bd886a 0x1b0631485148d7f)) (q (w 0x1b162a586c38a66 0x187c28a46c782ce 0x187e30385378a6e 0x15ea364c6210c0d) (w 0x17242ab457b8c42 0x1b2e15881870b2e 0x1762366c61f09e1 0x1b4622586cf8a62))) (q (q (w 0xfda364c6c90ad9 0xcdc35a46d38632 0xae236bc35b0dab 0xae236cc36506d2) (w 0x14cc30646db8622 0x153629a854c8c1b 0x1b7628a85350c55 0x1b7e2b185f90a91)) (q (w 0x1a52370c2bb06b5 0x592371c693083e 0x1b5c1ae46e5823e 0x1a54211865e8daf) (w 0x1ba60fb800a8dcf 0x153c2b3c6110acd 0x89a375c18703d6 0x113c23946ed8472)))) (q (q (q (w 0xd8c15c444f85de 0x1bbe17582e108e7 0x1292378c20f03f1 0xe9c36a46f3892a) (w 0x171430285948deb 0x13022e2c4090562 0x92408446f789a2 0x1bee2fc85a28df3)) (q (w 0x15c22d2c5cb0b49 0x18842dc452f8a5e 0x16e629985828ae3 0x151437ec6190af9) (w 0x16e62dc85c08dff 0xd52380c5190d4d 0x189428a470385ae 0x1b7636e85768c4b))) (q (q (w 0x1c16208830d07f9 0x158a35fc3d10d7d 0x20c34447078a62 0x109434940838016) (w 0x15b6310856c8e13 0x13c2385c6c90455 0x15b42c5460d8c1a 0x8ac29985748e1b)) (q (w 0x182c2d8470f8a96 0xf04388c5470b63 0x158c2fc86268e27 0x14d42b245638a2a) (w 0x183630685b48acb 0x185a38ac4110571 0x14cc2a547178c32 0x19c411c86a48a67))))) (q (q (q (q (w 0x15e430985508a97 0x149c2b44579830e 0xac2293c55503da 0x14b42ac47198b26) (w 0x2cc1fd452d830e 0x1c6e213865e8ab3 0x12fa38ec6fd0add 0x18642dd471f89a2)) (q (w 0x15222d7c5af0b77 0x146c35247218df6 0x1c9618d83f68e47 0x194a393c37b0d2d) (w 0x1932394c27d04f6 0x90a395c68104f6 0x1c6c34942438af2 0x1cb621686628af3))) (q (q (w 0x1a8c397c42d0d41 0x1cce0d284aa8e63 0x12aa314c5cb0c51 0x1cde179873585f2) (w 0x192c35384070d29 0x7140e5848a8e73 0x1cf616d835a8e77 0x1cfe14081af04c5)) (q (w 0x2323a0c60b0bfd 0x17ea024c049009e 0x108434a45fb8c42 0x184428e46218d12) (w 0x61c001854f0e87 0x19923a3c1b10e8b 0x18642fe47498992 0x1d2e0d781d48bfb)))) (q (q (q (w 0xa3a4c7490ccd 0xb8a28ec51f0a3a 0x9c1ad451f85d6 0x1d3609b800a804f) (w 0x1d3e11586c909e5 0x147e1ae851f06b1 0x1d4611b82390c7d 0x16123a9c1af0d09)) (q (w 0x132427f45358a6a 0x1d560c9844a8b0b 0x15ca3abc57b0c29 0x15424645318a62) (w 0x144246475980a6 0xc64344475b809e 0x12223aec7090dc6 0x10a432f475f892a))) (q (q (w 0x9dc28547618d12 0x1c741134763898e 0x1d9624a85068e3b 0x1c523b3c1e30975) (w 0x1da61fb8715881a 0x1392384c7090d11 0x1c34114476b8762 0x18442a7470d855a)) (q (w 0xfea2d4c1870b52 0x17e42f4476d827a 0x141a3b8c5810edf 0x17623b9c50d0436) (w 0x14c622582270a62 0x11f22ecc1e304c1 0x1dc41314775835e 0x1de60d7847d0eef)))))) (q (q (q (q (q (w 0xd6a2f2c6190bc9 0x182c2f3477b86ce 0x17fe25a84790bfe 0x12923bec53504bd) (w 0x214041477f88c6 0x1292041c6210692 0xed42864781891e 0x1e1622c84448f07)) (q (w 0xffa2cec6110b39 0x116427947878632 0xb8617682e08f13 0xe9c15c478b879a) (w 0x1e3e1c883fe8f1b 0xd722ebc60b0bad 0x1341ac460b85ae 0x9401483cc8f23))) (q (q (w 0x1e561d782b88f27 0xd523cbc33f05e6 0xce41fd4799859a 0x1e761d882b88f37) (w 0xfea3cfc2d90799 0x1e8e15c87a1875e 0xac400187430b25 0x7640f087448b27)) (q (w 0x140c10d84e88e87 0x1e9e13b850c8f4b 0x12f23d4c3b10a0d 0xe341fd87ab876a) (w 0x1ebe18c83548f5b 0x61a3d8c2ed0799 0x1e6c1ff45278a4e 0x109c06781628f37)))) (q (q (q (w 0x1ed626486cc8f67 0xfbc3dbc5bb0c45 0x10d425e47b98a2a 0xfdc02a83248f77) (w 0xa1415647bd87f6 0x97425d47bf8a32 0xbc401b47c188fe 0x118425542f1803a)) (q (w 0x189e31385148f87 0x1b0c2e047c58bf2 0x17a42fc85be8d87 0x16fe180847f07de) (w 0x1e422f4c2d70799 0x188c28a45f980aa 0x14ac2c485a08c47 0x8a23c8c0030612))) (q (q (w 0x1f142d146dd8dba 0x1b140b145a386a6 0x1c4e38981628f8b 0x1f1e0cd846508a5) (w 0x18a628a86290b69 0x188a35bc6c50d6d 0x185e30b86198c32 0x16d22ccc5990561)) (q (w 0x14d431545b58b96 0x15da362c51504ca 0x8c1aa45778b22 0x7c1ae47c986b2) (w 0xb8a3e5c79f05b2 0x58a3e6c3550f92 0x66c22947cf81ba 0x7bc25f47d188d2))))) (q (q (q (q (w 0x165415847d389aa 0x114c01482de8b2b 0x115a3ebc4510fab 0x18642be47d985b6) (w 0xd6a30cc2630afb 0x134428347db8042 0x99608f82648fbb 0xfca3efc30f0f99)) (q (w 0x3c41f347e1823e 0x165c15847e3879a 0x131410984e88563 0x117c2224597897a) (w 0x17062e585c08fcb 0x8a209fc13f07fd 0x15f413047e781ba 0x1fa620685068afb))) (q (q (w 0x122424380570645 0x14543db83f08fd7 0xd36161834c8f6f 0x1b9a3f6c4610949) (w 0xed43d240838106 0x14a629480028f4b 0xa295c52b0005 0x148c00145218a42)) (q (w 0xe29280028a47 0x61a292c54f030d 0x154c0c3454f8aa2 0x154e2aa81868aa3) (w 0x14520c3c557030d 0x172c29f45158c56 0x15062c885408a7f 0x157a2aac6110b99)))) (q (q (q (w 0x184c29045578c22 0x153e309854e8a43 0x1542291c6050a45 0x18142ca45518c0a) (w 0xe2fb80028abf 0x16aa2a9c5f70aa5 0x17242e345918b92 0x14a62e485288b2b)) (q (w 0x14aa158c5c90561 0x694227452b8b12 0x162621387ce889f 0x12f21a6c3010699) (w 0x9ec15645ab886e 0xe6405c84be8b8f 0x172e1a284a88b93 0x162a2e6c49d0951))) (q (q (w 0x14a42b545f78a6e 0x184613e82608c0b 0x1eaa309c30d0f99 0xeac262462b8752) (w 0x1c840b247ab897e 0x144193472186a6 0x1fbe1ad83550f9f 0xb1616282bd0b25)) (q (w 0x13023f8c52b0ba1 0x1d5c13147f386e2 0x1fd616e83cc8eaf 0xd6a2fbc5f70559) (w 0xc9c028800505c6 0x142a3fcc7cd0fef 0x12543f547fb8756 0x124415885f28ffb))))))) (q (q (q (q (q (q (w 0x153c2ef845c8563 0x11e43b785b28fff 0xc04161842d077a 0x86c272480186f6) (w 0x16f63a085bc9007 0x1292402c0230799 0xc043dc480788b2 0x141c401850c8f73)) (q (w 0x105c20c82b89007 0x17d629685f49013 0x12423d4c3af0f51 0x118c22844918be2) (w 0x10ac25b480b85a6 0x12a417a84a6901b 0xe142c885ce85eb 0xbe4252480f8862))) (q (q (w 0x204e21a85969023 0x12f240ac435090d 0x66c22a48178712 0x205e26b88169033) (w 0xe0a40dc45d09d9 0x207625b84b5014e 0x207e24b8313090d 0x1fd219ec33d011d)) (q (w 0xcbc23c47f581f2 0x14b42f14821866a 0x1ec411784549047 0x1e3a117c2d308c6) (w 0xcc0d448258266 0x115c17784528353 0x20a6135850c904f 0x1bca415c8070889)))) (q (q (q (w 0x2ea416c2f305f2 0x2dc1cd482f817a 0xbb435e483187fa 0x20d616183bc9067) (w 0x12aa41bc4590f01 0xc941fe483988c6 0x1ef41cd8009016e 0x1b343b182ac9077)) (q (w 0x20f61ec82b88ec7 0x104e209840f0571 0x141a41fc029033d 0x20fc2284841893a) (w 0xdb4252483f88a6 0x3541e14843892e 0x125c243437f86fe 0x211e23582b8908b))) (q (q (w 0x21261e983cf0571 0x212e22882ed0fad 0xfda41ec3db1079 0x9f415648319062) (w 0x213e09783fa909b 0x214626f824709f1 0x214e26f828b0a15 0x215631287410969)) (q (w 0x20d242bc2950a19 0x18a6314883586f6 0x20e242cc3970989 0x72c285485b85e6) (w 0xd1419d83f690bb 0x218620887dc90bf 0x218e1c8885f1091 0x2182432c33f0571))))) (q (q (q (q (w 0x232430c84910c6 0x127c284486380c2 0xae424e87dc90cf 0x17262e484bc90d3) (w 0x1142435c4970571 0xbb43e6486d85ae 0xe9c369486f86aa 0x21ce186883090e3)) (q (w 0x6fa43ac30f0571 0x16741844877838e 0x81c26743098e32 0x1b4a2cec4b50976) (w 0x21ca43cc3b50756 0x104c1fe4873856e 0x13340ed84b690f7 0x13e0278358899b))) (q (q (w 0x125441687a907b9 0x21c61d7887090fb 0x1072422c30f1089 0x3740b3487f856a) (w 0x220e10186ea9103 0x1e52442c021033d 0xc741ac48878672 0x222e26984bc9113)) (q (w 0x22361cb813d07fd 0x129235cc30f0d71 0xd8c23087030676 0x22461878354911f) (w 0xd9c449c46b0955 0xd9c3cc48958572 0x1f7e15987de8f33 0xae244bc38d0979)))) (q (q (q (w 0x226624a882d0f52 0xb5c38187cf06b5 0xacc15b83dc8f9f 0xec41d385aa9137) (w 0x227616687ee8b57 0x13ca44fc21103f1 0x15a40f4461f8c3e 0x228e22c84aa9143)) (q (w 0x22961ad82bb088a 0xd8c1b388710571 0x1f660ce87d8914f 0x1152427c397109d) (w 0xe72454c19d05b6 0x2bc2f448ab874e 0x127440148ad816e 0x9ec13148af856e))) (q (q (w 0x11a412584f89163 0x22d6168835a9167 0x5da45bc37b077d 0xdec1de48b9824e) (w 0x16e62dc82629177 0xacc176882d0fdd 0x22fe3cb8506917b 0x230615c83450949)) (q (w 0x127425284f50a0d 0xae41d387bc9187 0x139e1d884e6918b 0x4541f848c789f2) (w 0x232e12086769193 0xc9a466c4350919 0x1b5a1b2c35d06ca 0x233e3cf82d9074e)))))) (q (q (q (q (q (w 0x234611f82830559 0xa0c156820909fd 0x46408e852891a7 0x235e199849291ab) (w 0x23661d883a70979 0x84428548db886a 0x237e01f879091bb 0x23861fe80b707ed)) (q (w 0x16be1fa85af0779 0xf861f082b507c9 0x2a60aa80a902ad 0x12fa1f2c2f90571) (w 0xae2471c1f109aa 0xf5c31c48e5859e 0x1d5a473c2370a96 0x1d5e24584ff0356))) (q (q (w 0x15dc474c1930455 0xfe4057800a91d7 0xb6403f835691db 0x23be367882a86af) (w 0x131436787311055 0x11d439f84370b02 0x1fc1ad482b8d3e 0x1c541fd48f185b2)) (q (w 0x3d407c800a91e7 0x1f2c47648f58af2 0x1f2e37387610af2 0xd743cb804d07f1) (w 0x1f2a476c31b06aa 0xd9c1aa47cb8f2e 0x23e6247847a91ef 0x23ee36987970f5d)))) (q (q (q (w 0x115c22c818f0e9d 0x181c3c4474f88a2 0x8a43c9856d08aa 0x13040eb80b10016) (w 0x1a9411d874f0876 0xf441d883cf0c72 0x19c406388fb0a26 0x1b9c16b88ed11ea)) (q (w 0x1d3e3b085790bd2 0x8ec278818f0e15 0x212417c86a508aa 0x130418684c70572) (w 0x19c406385130f1e 0x18e405888ad11ea 0x1b5c00f800b01ce 0x1b9c16b88ed0e9e))) (q (q (w 0x1c2e3b085790bd2 0xae418687cb0e05 0x1c2c21d845105f2 0x17a447d88ed0e9e) (w 0x1b9c3b0857905ae 0xf343e583548e17 0x1d84373857911da 0x13cc475860e8e9f)) (q (w 0x1a9434f851308b2 0x1c2c474869e8c1f 0x2124352823b018e 0xf3447688f50ce2) (w 0x1d3c18686bf0c72 0x1e262bc86e70ec2 0x123c26487a90d4d 0x1dbc303847909e2))))) (q (q (q (q (w 0x1e2428985730ada 0x1a9411d82ff0d42 0x23b447a86711092 0xc3435f8639079a) (w 0x23ec39886a30e9e 0x1a7c2bc87610dce 0x1e0423c47898e16 0x1b5447485730ede)) (q (w 0x1a7c398860f0f12 0x31c47d86a10e16 0x2124352823b05fe 0xf3447688f50ce2) (w 0x1d3c18686bf0c72 0x183e2bc86e70ec2 0x1b5c058801f0015 0x23b430788d9098a))) (q (q (w 0x15e447d83cd086e 0x183e38586e70ec2 0xa0421b84c70ead 0x2d433f84c50982) (w 0x17e4325800b027a 0x1a9c200833f0826 0x217c3b483f70216 0x1c2c289830d0f36)) (q (w 0x1d8430782cd05b2 0x1b9a3a7c6e70af2 0xb343a782b910e2 0x16ac2bc87610c1e) (w 0xb34385874f0572 0x16ae2bc87610c1e 0x6bc13d877708fd 0x19fc085812f0c96)))) (q (q (q (w 0xfdc3b683fb05fe 0x1cc435086e7075e 0x2c385869f0b56 0x1d842bc860f05b2) (w 0x13fc140864a8e9f 0x192a3abc401081e 0x42c08883f9081e 0x1e061e785788eef)) (q (w 0x98440e81dd0b51 0x185414085350bf6 0x103c3ab864b0c3a 0x1b9c1f4871b0a26) (w 0x1a9439284c9073e 0x4fc33f87770f02 0x1d3c18d87690d4e 0x1c2c34f86e70e62))) (q (q (w 0x15e43b0860f059a 0x21c432f85ab0d46 0x20aa1cfc7610dce 0x207c35086a70576) (w 0x1c2c2d584390ed2 0x104c325810b10be 0x2c09e867f016a 0xb641fb833f0bf2)) (q (w 0xe7c15c830d07fe 0x1b9c3b0860f059a 0x1b54478413d8af2 0x1d841c9831b0016) (w 0x15e4373813d070e 0xd543cc847285b3 0xe1c3b083c505b2 0x4f63738579027a)))))))) (q (q (q (q (q (q (q (w 0x188420987150e51 0x144c11b870c85b3 0x11ce07b800a873f 0xffc1fe83a910c9) (w 0x12f410981f88af3 0x1bd41ad45a9898a 0x1a8c1c884c48b57 0x183e0eb81e30bf7)) (q (w 0xe4425e82130989 0x18740fc84c48c3b 0x4e43a6461d8722 0x1bd6310813d0dcf) (w 0x67a385c79b0f45 0x1c362288457034a 0x1bbc254833b06b1 0x10ce3f884328ddf))) (q (q (w 0x188238dc8e70ce1 0x192398c13d0102 0xd64049833b039a 0x5dc093836b0952) (w 0x188400480f30e62 0x2a032c13d0dc6 0x1cc61b588f10bf2 0x5da3a6c3a70f3d)) (q (w 0x194041813d0e62 0x1b8c1e486e30c42 0x1d3e1b5835a8e63 0x188403280830e62) (w 0x20e14f813c80cb 0x4f2398c42b08fd 0x78c1cf47578102 0x1ca4260817f0d46)))) (q (q (q (w 0x23cc20983b50c96 0x2c4059863907f6 0x19fc00582b901c6 0xb6c167830d0636) (w 0xd6c1ac829d018e 0x19409e875702ee 0x20c33881930d3e 0x21439e40b386d6)) (q (w 0x1a7c1b580b30dce 0x19c4032813d0326 0x228c22440838106 0x98c2c086cf0167) (w 0xc6415d86a1035e 0x42c04187c906b6 0x19fc095864b04f6 0x21439e869f0276))) (q (q (w 0xdac09e80650dce 0x38c18d800a8107 0x4f40bb835901d2 0x69c1ad82f100ca) (w 0xdac2558081012a 0x1c2a041c083027a 0x38e1c980858f62 0x1c2403e80790016)) (q (w 0x1d9a074c13d02ea 0x123435183710856 0x4ee384878f07fe 0x1920bac3d50825) (w 0x1a9a074c08301d2 0x6ac12f827d092a 0x1a8418f84870276 0x10ac386869f085a))))) (q (q (q (q (w 0x15bc37e85fd0976 0xf2c35181e30452 0xa7433f83710722 0x3dc079800b018e) (w 0x1c240758639046e 0x4ee09e829f0ce2 0xb6434f82d30e19 0x1bf423f825f085a)) (q (w 0x8a42b9856f0ede 0x1c24351843b03c6 0x1a840d7829f0ce2 0xb6609e829d0cfe) (w 0x8ac11481910e85 0x10ac23f85ed0aee 0x1a840d782d90c3a 0xffc1fd82ff063e))) (q (q (w 0x2c11b80390276 0x3dc07580f30c72 0x1940748177018e 0x20c14f86710e12) (w 0x3a609e829d0cfe 0x98c0c381ad0a51 0x176c0f081d90a6a 0x4ee0c9844b0a62)) (q (w 0x10ac307871d04c1 0x1c6c34f81930276 0x1c241e682bb05ba 0x115a09dc00d0ce2) (w 0x63c0c9869f05ba 0xb6438d822685b3 0x14bc3a084bb0856 0x1a8c0f182610afe)))) (q (q (q (w 0x9ec09d83710722 0x4ac37a81710c96 0x19c433f80e90216 0x19409e829f053a) (w 0x121a032c0830e12 0x1152041c48d10ee 0xb5c22b40e985f2 0xd6417585788277)) (q (w 0xb5c38642d986ba 0xe7e0ca874485e3 0x142c28483450839 0xbfc247848a8797) (w 0x14c60b680648893 0x12e22b7c29f0ce1 0x78c11344b98bfa 0x182c2d585e88ae7))) (q (q (w 0xf1436b457985ae 0xcec254457f874e 0x233c37782b88b57 0x15fc3d883cd0af2) (w 0x10ac26186a28bb7 0x89c22581d703c6 0x130e0c9856d0ba6 0x9dc13e850b0d4d)) (q (w 0x1d44261858b055a 0xebc1e883cf0762 0x15fc1e682bb0bb6 0x19c403281790a26) (w 0x1a7c14e867f053e 0x1940b6813d0af2 0x172c15c416d827a 0x73c12f44c38e6a)))))) (q (q (q (q (q (w 0x15b42bd82270aff 0x8dc13d82ad0b16 0x60c0c086390c96 0x5e4289867f03c6) (w 0x1a8c14f8671053a 0x1940b580850722 0x5b60b68621027a 0x5b2071c13701c5)) (q (w 0xb8209bc13d0a62 0x115a0b6c3cd0046 0x2272010c0210046 0x4da011c2b305e6) (w 0x4de032813d02de 0xb86095841507f9 0x1b8c384875d05b1 0xea41cd4513826e))) (q (q (w 0x15ee0c9869e8a63 0x23ca2e9c2d10ef5 0xd6a2edc2b9071a 0x182e1b384ab05de) (w 0x182c15c838d0f41 0x5bc38482d9061a 0x4f4371806502d6 0xdac254460b826e)) (q (w 0x11f4310c48f0c1f 0xbfc12f85810ede 0x1a840d7870905b2 0x1940b5816f0a26) (w 0x182c35181e30dc6 0x19c409b829d0cfe 0x23ca09bc13d053e 0x5ae15a840d0ff6)))) (q (q (q (w 0x4dc13d81810c95 0x19409e829d0cfe 0x76413f825e80cb 0x4f639b886a826f) (w 0xb8a0b7c42d0d31 0xbb417142ef85de 0x103621684b685c7 0x13e2289c46b0949)) (q (w 0x1cd21f2c6f107ca 0x9bc24682b90daa 0x12fc25e80b907ca 0xcec24643e591b2) (w 0xc5c0df45818912 0x7e40c58497090e 0x2e41f2858104de 0xd42137c4bf097a))) (q (q (w 0x158c0ea43518586 0x158e03a86c687cb 0xefa305c57b0ce1 0x44432446d581ba) (w 0x192a371c67b0cb2 0x126424446ef8222 0x1bd60bc80968de3 0x9f4384c77d0a29)) (q (w 0x1c761a084a28e17 0xb7a3abc4a70956 0x10d422b42df904e 0x1d8621a84528ebb) (w 0x13923b3c2bb08ad 0x217428344e58f06 0x138e27284e28eef 0x1e2a272c495094d))))) (q (q (q (q (w 0x1344284477b872a 0x1e0621686728efb 0x6323c1c4c70fe5 0x1c5420e41c7838e) (w 0x1e261da8809067e 0x2a3d0c13307f9 0x1e2428647a380fe 0x118425347898a12)) (q (w 0x50602a81408f97 0x1fc626f828b0a11 0xfca3f9c46d0955 0x4d41fd47fb8602) (w 0x20ae149850a903b 0x20ca42ec1af08f5 0x15c0df483385f2 0x12fc0f7826e90bf))) (q (q (w 0x219618c835883df 0x1b4621686d10c4d 0x21ae1b885c11191 0x1d5c27c83b10279) (w 0x1d5e2368756827b 0xae243bc0750cd5 0xd043ce44e189c2 0xbcc3cb87890a16)) (q (w 0x1fa626b87e88f3b 0x144a3f0c4230fc1 0x145c2c2451386ce 0x1b5621386d48b0b) (w 0xd3244ec41f116d 0x108c372434d8842 0x20d621088348dcb 0x22f21bfc42706fd)))) (q (q (q (w 0x145c46848a385e6 0x109e2138880916f 0x1d5a314c4210c51 0x145c3da47578312) (w 0x16fe21085be8f6b 0x16ba309c2b30c25 0x146446945af883e 0x107e20f88ba9103)) (q (w 0x1c2a3dcc4210f71 0x1094400470b8a32 0x1eac27484be9003 0x201600f880489d3) (w 0x107e20f84c90c19 0x183635e84350fa9 0xb623eac42d088d 0xcdc19148bb8632))) (q (q (w 0xaec17f85ae917b 0x217c24345af86b2 0x86c27c44898912 0xa5e14b850a8437) (w 0x147a16fc2df08ad 0x1a4a28fc005063a 0x217e3518695113a 0xda464c30108fd)) (q (w 0x138c43342fd85fa 0x154c2c34867893e 0x234626486768b0f 0x142209fc31f027d) (w 0xbb43ca44e389c6 0x185c2c248d3879a 0x1e0c27f46178a2e 0x14dc2e0861507e2))))))) (q (q (q (q (q (q (w 0x78c11447838d82 0x1a2c0c9866a91cf 0x20fe230883e91d3 0x1a52475c4d109f1) (w 0x18d2476c6890602 0x19f231ac0dd019a 0x19f63188657019e 0x18d431780cf0cd9)) (q (w 0x64c066863a8c6b 0x19dc0c986aa8cdb 0x23ee1b584aa91eb 0x1c82042c3910109) (w 0x1d41a947218852 0x37411548fd8586 0x24060f0822c91ff 0x137e38084df0e45))) (q (q (w 0x217a481c0750d11 0x240fc49058b6a 0x16e62dc83f2920f 0x1402484c1cd0125) (w 0xa0c29645018a32 0x1db61cb876c9217 0x11ea39ec07f0e79 0xc64470447b8ede)) (q (w 0xb7e01082de921b 0xd62487c3190f91 0x147218dc07b0636 0x118427c49118236) (w 0x12462a884909227 0x122a2a8c45908a5 0x122a187c497061e 0xe6248ac4970626)))) (q (q (q (w 0x14721ccc4c50f56 0x1194272491781b2 0x246e17a87149233 0x1d92267c3a3099d) (w 0xecc0ab491d898e 0x2486268850a923f 0x117a491c1e30af9 0x2496223844b05ce)) (q (w 0x245a488c1171221 0x6bc384491781a6 0x12dc26784ba8e13 0x10bc26584b6899f) (w 0x14a2493c5cf030e 0x7e2494c06f00d2 0x135c28541f98172 0x24b624a84a89257))) (q (q (w 0x196a419c8330571 0xebc261492f8c6a 0x1d6c02982d88987 0x134c44b42d9891a) (w 0x12ac25088468eb7 0xdb435a44a18952 0x97a250c4a10d6b 0x28c4414847835e)) (q (w 0x24a441c26304be 0x10b425d489780c2 0x100413b85109263 0x24d61b7877e9267) (w 0x11fa2fac5f50925 0x24de21686230bca 0x14b449cc5e31249 0x24f603a86e49277))))) (q (q (q (q (w 0x1dd249fc929030d 0x228c3fb47758602 0x4f609e84a68fef 0x7b2322c2390c89) (w 0x119447d41ed8c0a 0x148c2a181248c0b 0x59c36f81d4824b 0x7b605181ec8a87)) (q (w 0x1d52143c587050d 0x8d429245878586 0x25060e587ca8dbf 0x13e41d782f907bd) (w 0x25161b587f29287 0x18ba43bc8770ca9 0x18b2465c7511196 0x251e1dc863501a2))) (q (q (w 0x17224a4c07502cd 0xcbc3c8494b89a2 0x253611c85f68f23 0x19924a7c51d0bdd) (w 0x1f124a6c655129a 0x15f24a8c5630dc6 0x744372495383ae 0x9f436086190a66)) (q (w 0x1840aa4955823e 0x225e1b5889692af 0x4224abc29512ad 0xa4c0a949598182) (w 0x1d4c357495b8182 0x38629d80e08ea7 0x2a237c46f11f5 0x255229dc131025a)))) (q (q (q (w 0x16c04749558a32 0x1d9e215876692bb 0x19424afc79702a1 0x8e434746458c8a) (w 0x11a427c49618cd6 0xa4c0c6425184a2 0x12ea4b2c29512c7 0x24a4b3c1e306f6)) (q (w 0x7240a8496980ce 0x48c29441c98532 0x6bc132496b8242 0x47418383f484cb) (w 0x25b60c987d4860f 0x25be34386e50ccd 0x17224b8c3190105 0x11c41ef497391b2))) (q (q (w 0x1222238c8eb11b2 0x25bc34e4975892a 0x1a1c08f869c92df 0x25e615b83e692ef) (w 0x25ee34381af0d61 0xf9a4bec1bd0919 0x1b5a4bfc3cd05da 0xaec3f1498185ae)) (q (w 0xa601481a08fc7 0x23404982f7006d 0x69e0d382fc806f 0xd4217bc21d128d) (w 0x108c18342fd884a 0xd4621288fc860f 0x158a211c18b10cd 0x10842d144258852)))))) (q (q (q (q (q (w 0x108621087fa8853 0x193a20fc517083d 0x45434b4517822a 0xc45045638c9a) (w 0x1fee1c883f68b47 0x1bac2ad8001032d 0x75410280018a9e 0x1c1c0d7826504c6)) (q (w 0x47c2a285490dfa 0x147e03d851e8a93 0x22222adc13310f5 0x614084486780f6) (w 0x258c0a94889817a 0xcc01a880912ae 0xe2426048a1817a 0x251e20a83fa91fb))) (q (q (w 0x13a42cc1f510b1 0xdec498404f80ae 0x255e2e682b89263 0x25d43af81c50845) (w 0x1fbc2d5835492c7 0x14dc2c587629307 0x1d7c0e289748ec7 0x1416282891a92eb)) (q (w 0xd52109c21311b9 0x2dc26248dd8db2 0xdac433491b816a 0x261621688c890cf) (w 0x21218dc36b0635 0x1ddc14b498781ea 0x1d341ce879e852f 0x135c47e439d800e)))) (q (q (q (w 0x2626028835a91fb 0x262e0fa83950989 0x26363de831507ed 0x1bb2497c2f7125d) (w 0xe343de498f83b6 0x141934991856e 0x212e230884a9327 0x14da3abc757107d)) (q (w 0x108434e453780ca 0x25324cac6b10d22 0x24f4346494d80ca 0x47c1f8493d8d32) (w 0x19436143f180ca 0x6bc2dc46c38842 0x1944a98782932f 0x64c1f24783822a))) (q (q (w 0xcfc2e543e580ca 0xa0614087828b97 0x106e1d785cb0835 0x6bc08a827b0b71) (w 0x194350864b11da 0x192c0bd865e8b73 0x21fe159887e8f07 0x16e634a84010b71)) (q (w 0xebc4a9c5cb0839 0x12f40d787309333 0x1b342f28371098e 0x23b434486230f72) (w 0x18e412080650d42 0x106420086a50d7e 0x1a5420d89990e46 0x106c4cc84191132))))) (q (q (q (q (w 0x23b408a89968e63 0x9dc03286a10c96 0x1cc426883af0796 0x202434a84010836) (w 0x265e39883d30836 0x98c260886b0b05 0x1cec0c681ab0422 0x1344379846d0916)) (q (w 0x192c032811504ee 0xd1419c86950b07 0xebc1e5841d067e 0x100420d899709a2) (w 0x1cc41e988090e62 0x1942fb43cb8836 0x16c03081c2883b 0x64c33686608387))) (q (q (w 0x189603286248bef 0x1c3e032870f1291 0x106c398c7371011 0x216c404441b9332) (w 0x1ede03287b68e77 0x21ae24a87890951 0x58a4a4c46d0959 0x1940b3416380ca)) (q (w 0xef603283bc82cf 0x5a20b2c06502c9 0x1941f9416980ca 0xfbe03283ee87e7) (w 0xf0a1e0c0650781 0x1941df43c380ca 0xfd603283f4877f 0xd4a1a7c065069d)))) (q (q (q (w 0x194363435380ca 0x1ed603287b48d8f 0x1b3236ec0650db9 0x19428a46cd80ca) (w 0x188e03286228a2b 0x189a360c0650d81 0x194362462780ca 0x1f1603287c48d8b)) (q (w 0x1b42385c0650e15 0x19442a46d180ca 0x185e032861690ab 0x1c222bec0650af9) (w 0x19449b470980ca 0x18660328618926f 0x248a4aac06512a9 0x1942a1492380ca))) (q (q (w 0x187e032861e8a87 0x1c4a4a8c06512a1 0x19435b471380ca 0x19603287628d6f) (w 0x1f2c489849f09cd 0x1d8e2da83c089cf 0x18d631a892f0ca9 0xf0a24cc4990951)) (q (w 0xc34381492f8e22 0x265e02d81508e07 0x5924ccc07b06b5 0x2942c9499b8222) (w 0xe4c2f440a58742 0x267624f84a88b27 0x66c23282490351 0x3f404d81628337))))))))) (q (q (q (q (q (q (q (q (w 0x40c047409b8192 0x40e3cb80968193 0x25a0d4c54d0a29 0x267e0318151020a) (w 0x268602d812902a1 0x1924d1c1af0d89 0x146e12080658a36 0x151e2a3852f11fd)) (q (w 0x1ebe17982ed0f5d 0xfd24d2c5bb07e9 0xfd22dec4bb0b7a 0xdec3db49a785fe) (w 0x26a61bd83f48f6f 0x1aba4d5c2150a15 0x253c24949ad885a 0x1424147818c929f))) (q (q (w 0x11b43f8c7010fe2 0xae43f687de935f 0x6323efc5130db2 0x1fb6380899d042a) (w 0x1c043b9899d0319 0x1c8c3f987ec9363 0x21743b888468fdb 0x75c133842b0cfe)) (q (w 0x130425e8277091e 0x1a8438089210fba 0x1c4638883be8ee3 0x145a3b9c7730319) (w 0x1de228bc699108e 0x1a6624783fb0216 0x1b5c42880810c69 0xefc1ef82bb05f2)))) (q (q (q (w 0x21461b883a7077a 0x16c442886990fed 0x21bc17f84790bce 0x123c41e88490d26) (w 0x9dc429867f093a 0x10dc38f86a3085a 0x1a7c24a86a10426 0x137c28587ed1226)) (q (w 0x1c044d8849f031a 0xdac2618723128a 0xb8c4c9886e89bf 0x1a2234cc7ef1092) (w 0x23bc2d947ed89be 0xb0c4008835091e 0x6bc46445b3885a 0x1fb422285d50bca))) (q (q (w 0x79c2de45d5885a 0x6cc4a743818702 0x98c49984208b7b 0x17ac29a85c10fef) (w 0xe042de88c90bda 0x12d241ac30109f6 0x179c2df8741074a 0x16f438c88c906ee)) (q (w 0x20d409181210a3a 0x13ec2ea82bf058e 0xb1e21687ed0e02 0xfb42ce83a50bfd) (w 0xfb623c85e70e82 0x6ce09181b30fed 0xfba090c1210701 0x16641bb83f507da))))) (q (q (q (q (w 0x6cc090852b0c06 0x111c222801b057e 0x17ac29a85d70b82 0xb1c23c85ed0bce) (w 0x1274252845909ea 0x16cc34988490656 0x13ac38084fb085a 0x6e3f683010e46)) (q (w 0x172442483cb1081 0x6c35184d111b2 0x1c8c26f87010d2a 0x1c5446188c48037) (w 0x10dc00d81218e6a 0x1c8c26f87010d42 0x160c21c401b8d3e 0x1c5428484870d2a))) (q (q (w 0x13d420084190672 0x226424a86f31186 0x1c8c380801b105a 0x252427a87f08037) (w 0x1c8c38084950de6 0x129427a89ae8367 0x13444b942bf8e46 0x1c0434a88010d46)) (q (w 0x48434987ed0e46 0xafc247849d1092 0x19fc0d986a1086e 0x137c380869f0036) (w 0x6e39187c30e46 0x123c400884b0d3d 0x1a841e786930fda 0xdb444c87bd0d2a)))) (q (q (q (w 0x12f435184df0f2e 0x6c35a83a70762 0x1ad43d487010e46 0x10ea090c7010036) (w 0xe9c44c81210ee2 0x1c0435a836d0762 0x6e00d87970e46 0x1c82090c0090645)) (q (w 0xfdc47982ff0216 0xafe24f88568367 0x1b1a163c7150a15 0x6c20e43778036) (w 0x19fc2e3864a8703 0x6c29b43cb8036 0xfbe13b838087db 0x1faa26fc4950f11))) (q (q (w 0x14322c1c487066e 0x127c3af85cb038a 0x1f5c17584508b33 0xb06160844485d7) (w 0x1b12140c4070501 0x6c31144078036 0x16722d9c5bb0b3b 0x6c36045bf8bfa)) (q (w 0x172e00d86dc8b93 0x16d41e145d583c6 0x17ae00d88548bcf 0x16940b483bb06a5) (w 0x12e625c86228777 0xf0a2f6c07502d1 0xd2e1fa81690696 0x1be22ffc6fb0c4d)))))) (q (q (q (q (q (w 0x1722018c03101da 0x1c060b186f98a66 0x12aa045c08b12bd 0xdb404b471988ca) (w 0x2f40a8472180c6 0x85610a821a8e47 0x239210dc76f0c4d 0x1b641ac835b061a)) (q (w 0x1dbe04f85268e6b 0x24923b8c2050a4d 0x2041ad47d7843e 0x1fb60d481648fd7) (w 0xfd23f8c01b0a29 0xce41aa47f78602 0xf400887448673 0x14cc3e2816504c6))) (q (q (w 0xf631186fd0d82 0x18621a6c5ff0699 0x1b02400c11504f6 0x189241ac2c30ec6) (w 0x82c3a246258036 0x3fc04d80fd001e 0xbb4443400f82ce 0xfea04dc35906b6)) (q (w 0x171a07ec3f70282 0x3c15640ff82f6 0x50610d847e801f 0x1242105c2390d09) (w 0x6c0a0421b866a 0x1c22248c1af08ff 0x78c36247098036 0x187e00d861e8d8b)))) (q (q (q (w 0x1b923efc4970fbd 0x9e429241a98352 0x21460b0891704c2 0x1f1436e89110dbd) (w 0x145429a874310a2 0x21e43b248518036 0x215e1b386d90e2a 0xcf216cc31905b1)) (q (w 0x2bc2ac433d866e 0x42417d87948ab3 0x21be096814e8f2b 0x8aa43cc07506a5) (w 0x1e5c2614887846e 0x18e40be865e8987 0x20d600d883482fb 0x1a7a461c01b0849))) (q (q (w 0x1094344472f8e5e 0x20f407d44258cbe 0x103432740fb9092 0x23163b185c8881b) (w 0x5e43c18131132d 0x1402e803691df 0x47c2a48164806f 0x244c1ec825280bb)) (q (w 0x6240c584a109a6 0x91c26a89128a93 0xec439b83de9267 0x24a436347379226) (w 0x33c1558203030e 0x253e06883c08557 0xcde1ae833706b5 0xa60d080290fb5))))) (q (q (q (q (w 0xf321aec3710779 0x1f6e16b839501ea 0xb1a439c41110e5 0x23ca163c2b509ba) (w 0x174a4afc2b5070e 0xe3426045d380fe 0x251c3c1497389ae 0x26be26884bc9327)) (q (w 0x22ba0dcc1b90de1 0x146442646f18822 0x21360c089a08a33 0xda392c7251319) (w 0x127428640378312 0x26360c2899e915f 0x1c72273c18b09cd 0x15263e587c30a92))) (q (q (w 0x1df2234c469086d 0x195238ec50b068a 0x140c1fd499f8472 0x844c0426b84d6) (w 0x454325402185e2 0x18de06786368a07 0x160e24b85830951 0x1fda0e4c1c902a5)) (q (w 0x241c0df47f7823e 0xe540fb84c4920f 0x13602681449303 0x230a0a2c20303d9) (w 0x72c0c641ed819a 0x1e0a4d0c9210fba 0x19924d8c17902aa 0x82c33449b3933e)))) (q (q (q (w 0x1ff62c187fc8417 0x26d649081cb0fb9 0x197a4dbc2390a31 0x19435249039206) (w 0x39c05d40658a96 0x191c14286869373 0x136441542858e52 0x1ca616183bc8c8f)) (q (w 0xffa415c06302a9 0x12321ffc3fd0a62 0x1b12243c487038e 0x1e5c460448d8036) (w 0xdc41df4531875e 0x209618f88248d8b 0x7ba460c4971291 0x252624381ef89aa))) (q (q (w 0x1364109878d0981 0x2204292478d831a 0x1b644c487989103 0x22bc15c4989859a) (w 0xcd42e248af9012 0x21be05e886e8b8b 0xe543ed84370989 0x1c5c2ce49bb83ea)) (q (w 0x26fe2308530937b 0x189a3dbc01b0f6d 0x270e36789c18036 0x1dfa1a7c301069d) (w 0x9ec324477f893e 0xeee29983ba8c93 0x26924e2c1af0c31 0xc042ce85c90776))))))) (q (q (q (q (q (q (w 0x85c4d543bb80ea 0x1dee003877a842f 0x26960d6806d07c9 0x11e2480c0d71201) (w 0x1f0a199c32d0666 0x1f7a4d5c7cb0682 0x10d448d47df856e 0x24ae20b892a938f)) (q (w 0x127428684110835 0x1e4c117819e9393 0x1364285841b0722 0x1dfc22a8733031a) (w 0x272415c82d308c6 0x207c2c147338f3a 0x18e40bf864a8b07 0x1a0c216868082ff))) (q (q (w 0x1e063c086748eff 0xae23c9c6f11131 0x117a3d7c8710f5e 0x6c2ff49c98bc6) (w 0x15862b081b48bff 0x272e08586f902c9 0x250a37cc6f902d1 0x20ca4e6c4d1107a)) (q (w 0x137c379483391b6 0x31410c815491b7 0x1ada0aac00900b6 0x47c1fa40cf819e) (w 0x241436049cf86f6 0x1c76268871c920b 0x20f41b185ab0f91 0x1ece48887b28b57)))) (q (q (q (w 0x1492454c4611151 0x9e433386410f66 0x1a400747b38a32 0x18c433e86570d8e) (w 0x1442318c5150b1e 0x1ecc24f84f70986 0x107413b818d0c62 0x3411982470496)) (q (w 0x14cc29f85ab0d26 0x6c28a858f0b92 0xa7c0be42478536 0x13de30988948497) (w 0x11b40c645119152 0x91c07e84f90526 0x1c5426e899d074e 0x92c14d8007058e))) (q (q (w 0x18c628882b50b56 0x12a200fc01f004d 0x1c0ff818b0946 0x1f2418c86130536) (w 0x8c43ad86311152 0xa4288801f086e 0x1f2418c84ab08da 0x16ac12582471152)) (q (w 0x33c3204027853e 0x1a5a067c69d0cce 0x91a0ffc66112aa 0x91e14f85ab0496) (w 0xf7c15b88990d31 0x24442be44a39146 0x197c10481d70a4a 0x123c01484fd0462))))) (q (q (q (q (w 0x185425584a908da 0x33c13e8537083a 0x91c00f84a30cfe 0x16ac1258027053e) (w 0x6c006829b0d26 0x361b588f11152 0x1afc36c833d06ad 0x1d340bc802d00fe)) (q (w 0x9144ac401f81da 0x30c16883dc804f 0x6340cc80310056 0xa7c3c1802710c6) (w 0x5e403f802d003e 0x260a00fc0ed001a 0x3e43cf40278db2 0x7e00f824a8053))) (q (q (w 0xae18e804f0915 0xc4402f804f00b1 0x1302018c07b0bf2 0x5da02fc89f0f4a) (w 0x212203dc12900f2 0x9446740cf9356 0x9609d82f1110a 0x6fa076c3370571)) (q (w 0x6661b1830f0932 0x3b203dc18100f5 0x2c41e640ed85ae 0x6fe25e84c1089a) (w 0x1b0c344420989ea 0xdcc3dc42458d42 0xb644b842478806 0xb461f6858a8497)))) (q (q (q (w 0x4643e280a107e9 0x8aa16cc6c10b82 0x1bfc4cd430f8476 0xcde41684de8623) (w 0xd2a19ec01b0c31 0x24b21a5c37d01aa 0xb3c47b4357866e 0x107412d86dc86e7)) (q (w 0x5a21bec01b0f8a 0x250414c43dd823e 0xff417f87c08533 0x10764a3841506e2) (w 0x157c0ef83790975 0x17d42f785f10a3a 0xb9c01f80150926 0x14542b287d503aa))) (q (q (w 0x188c2fe86270d9e 0x50621681410662 0xf8a0efc2b51311 0xde624a882d0f52) (w 0x21321f1c75d0d45 0xecc0aa444d82aa 0x1a8a0aac129109a 0x18c049446d8e3a)) (q (w 0x78c2bf85728933 0x18e4068885e8947 0x131626286a28a23 0x145625482f50f11) (w 0x131229bc74304bd 0x157e1b8842b0966 0xf722bfc6f70d45 0x106c3ee43dd80ea)))))) (q (q (q (q (q (w 0x17c62bb87f08b57 0x1dec35145f9845a 0x6c03a87ec8c33 0xdec26488548c47) (w 0x47c30846278036 0x47418183f48c23 0xd2e08c834a8607 0x136e40984db0f75)) (q (w 0x1a8a1c8c3910d45 0x7cc35141f183e2 0x135626a86a283e7 0x1a8a26cc4d90d45) (w 0x12f435144bf897e 0x130626086a2897b 0x1a8a21ac4350d45 0x12bc21d46318dd2))) (q (q (w 0x7f625781fc8877 0x1a8a268c4d10d45 0x6c27844d789ae 0x13ce00d84f289e3) (w 0x13ba276c01b09d9 0xe2435144ef8036 0xe361c686a28713 0x1a8a1cdc4af0735)) (q (w 0xe543514397872e 0x13f600d84fc872b 0x7ea27fc01b09fd 0x134c35141fb895e) (w 0x7de0fb86a289a7 0xab20fac1f50d45 0x1e3c35142ad8036 0x10e625784388cfb)))) (q (q (q (w 0x1a8a34cc4af0ed5 0x165c35146c18f5a 0x1b0e3ee86a28b2f 0x200a363c8130d45) (w 0x205c35146dd895e 0x1af635e86a28dd3 0x206a366c01b0d99 0x18ac35146f78036)) (q (w 0x1bfe3d586a28c57 0x1a8a38ec7e90d45 0x12bc41d474d902a 0x1d7643086a28eb7) (w 0x1a8a3b5c4af1061 0x6c314477b911a 0x1e2646c86a28c53 0x1a8a3c7c84f0d45))) (q (q (w 0x9bc351461d8c3a 0x1e7e47186a284df 0x1b422edc5db0d45 0x1c7c35146d18036) (w 0x13a627486a28e3f 0x108a306c60d0d45 0x1df43514423895e 0x138e25784e28efb)) (q (w 0x1a8a3d2c8eb0d45 0x6c2be45a98b52 0x21604286a28afb 0x1a8a214c01b0851) (w 0x1f4c35147ab9242 0xe661cc86a28f5b 0x1a8a3d9c8cd0d45 0x6c49b476d8eda))))) (q (q (q (q (w 0x1f0600d894c8f73 0x1a8a3e2c01b1245 0x11c435147bb8f76 0x1f2600d895088e3) (w 0x1a8a3e9c98b0d45 0x23f435147dd90b2 0x1fb625789628fd3 0x1bc235bc01b0d6d)) (q (w 0x12bc1ce46f1895e 0x200e4c386a2873b 0xf92409c91b0d45 0x264435143e58036) (w 0x1fee3fd86a2902b 0xa06351801b0501 0x1a8a273c4af09cd 0x26bc35148179296))) (q (q (w 0x20b643486a29037 0xf207fc01b01fd 0x6c2e3403d8036 0x3e00d800e8b8f) (w 0xd323b0c7610d45 0x6c212434d8036 0x20c649986a2884b 0x231a2a4c5490d45)) (q (w 0x12bc439483b895e 0x213e25788aa909b 0x1a8a25cc01b0971 0x1f6c351485592e6) (w 0x216644586a28fb7 0x1a8a1ffc4af07fd 0x191c351485f936a 0x7be0f786a28c8f)))) (q (q (q (w 0x2002430c9a10d45 0x6c4d148018036 0x6a600d81a890d3 0x1a8a412c8250d45) (w 0x260435148739376 0x1e363c686a2910b 0x2692445c9490d45 0x1ccc351488d8036)) (q (w 0x227e49586a28e67 0x2712454c9cd0d45 0x271c35148ab8036 0x6fe0df86a2918f) (w 0x1a8a419c8330d45 0x6c122405f80be 0x91e00d8246848b 0x233600d84af1209))) (q (q (w 0x1a8a3c9c4af0f25 0x6c16c42098412 0x6e00d814085b3 0x1a8a0a0c4af0a21) (w 0x136c35144af8b56 0x14462d983f489b7 0x13822d5c2370701 0x1386286850b093a)) (q (w 0x11ee4e0842d08f5 0x1eb22d9c27d09f9 0x12e2351c831086e 0x14d40ee8847041a) (w 0x8dc2ea420d8fe2 0x238e0f1886891b3 0x1304475c4c70d99 0x23f6159897891ef)))))))) (q (q (q (q (q (q (q (w 0x24163de83a70eb5 0xfde1fb83a70ed5 0x13242c285c509f9 0x246e082808e8b8b) (w 0xede15b83b70f29 0x1302490c0b50981 0x9f41c0492383ae 0x24ce18987fa9257)) (q (w 0x1df249bc75304bd 0x141624f885f0a0a 0x127c38e86b51339 0x11ac1b784ac9293) (w 0x11ae24f871506df 0x129c23584f50eed 0x8e4251446b893e 0x14d412f85770ea6))) (q (q (w 0xa3c13b87f103c6 0x19fc4a4846b0846 0x25242358423051e 0x11ae4a4846b0f26) (w 0xae23c9c2950845 0x1e5c1d7889b1022 0x62c34c8777093e 0x62c14784e28d33)) (q (w 0x127c47585088eef 0xedc0bf48118d4a 0xea402f84c10162 0x12a435a84d70a0e) (w 0x2044147829504aa 0x6240c5821d0d32 0x5fa02fc179093e 0x127c254836d0d7e)))) (q (q (q (w 0x106c2864255852a 0x11ac02f8255093e 0x145a02fc21d0a96 0x78c3e289750e12) (w 0x14d433f84af0872 0x9dc235849f0fe2 0x17c14782951282 0x19fc2dc850c84ab)) (q (w 0xd5c3078783053a 0x95624f846b04aa 0x127c1b78809057d 0x20fa02fc05f04aa) (w 0x16c40a042558312 0x212441e86930c4a 0x127c3be82bf0832 0x5063c9829508d6))) (q (q (w 0x50444f82f5115d 0x111a0a0c49f052a 0x9ec3e242f59386 0x178c3eb84ce86df) (w 0x8d42a9852d0c02 0xe0413b85148753 0x17c24f84fb0752 0xede31287410bae)) (q (w 0x1452257c5991131 0x1dfc147c28f093e 0x10e425784eb076e 0x1ddc10583ee876f) (w 0x1a4a1f7c49f0846 0xa3c340451787ae 0x17c10e83ef076e 0x158c1b7864c851f))))) (q (q (q (q (w 0x1d7c0b783a886df 0x97c11c81150356 0x13ec13d85c70bb2 0x163c0f1843900be) (w 0x1d042eb87f10a6a 0x504147836f0c4a 0x10b4327411588d6 0x131c257840c82df)) (q (w 0xea21dbc49f0a12 0xe043af823902de 0x4541db8277038a 0x18942eb874106de) (w 0x13ec21c828f03c6 0x456235814100be 0x108c263880d04a9 0xf2a0b7c49f0a12))) (q (q (w 0x25043f8858f0a96 0x87412b81e302de 0x1d0408a814100be 0x21fc286416f8c4a) (w 0x11844a0843b11b6 0x1a520e2c49f04aa 0x163415642558a06 0x5bc33f428f89de)) (q (w 0x87408a81c50eee 0x4560a0846b093e 0x11643528239051d 0x17e02f849f094e) (w 0x217c0b7c7971339 0x254a02fc11500be 0x141a08ac509076a 0x17c263849f02de)))) (q (q (q (w 0x9dc08a850c80bf 0x127c235814100be 0x5ec089862280bf 0x45639887828227) (w 0x23a074c2ed01d1 0x3cc239414185f6 0x71615384a282df 0x212147c71102cd)) (q (w 0x18742fd88130162 0xbb626389228163 0xdbe1ba83a50bd5 0x2412160c2e90581) (w 0x48c24642e99016 0x7ee10881fa8247 0x17221bac2390559 0x75c38443a58bce))) (q (q (w 0x18942d883be8753 0x77c36d88dc876f 0x31c1db869283bf 0x5421e3c3c706e2) (w 0x265a025c04b00aa 0x12c3c143ef830a 0xf4436b404b82f2 0x21142c143c98792)) (q (w 0xadc189876a881b 0xc3e068830e8847 0x22a2235c54b0fcd 0xdc42bf44118822) (w 0x172c2da81d7077e 0x1982068c0d10b92 0xaec220845908aa 0xc3c4a7861f031e)))))) (q (q (q (q (q (w 0x1fc42bb862d0476 0x8ee32d85c90b6a 0x2122187c3c505c5 0x9dc1ab4441911e) (w 0x2114419447386ea 0x21c446e449f886a 0x20ca251c2d70632 0xd4a253c435103e)) (q (w 0x116427944af8bfe 0x10d43c480208a07 0x134442088488043 0x13d627a826e8a13) (w 0x14222a9c2cf10e9 0x1ad425445098836 0xec420b850e8ac7 0x143e1c382b8882f))) (q (q (w 0x160e15c83870ed1 0x5122c6c36b11e1 0x109c11688ff0076 0x16e62a685770b12) (w 0x11a623884690f49 0x1a92238c0f50b25 0x1af422c854b0c3e 0x1af41f1819d09ea)) (q (w 0x122227ac43505ba 0xc5c00588850b32 0x10d4419849b0e9a 0x1e24363448989ea) (w 0x1d322c9c435072a 0x164c0058057092e 0x10d4419858109ea 0x1f443d6818c80af)))) (q (q (q (w 0xf142d44593886a 0x6ec0de85930e1a 0x20cc2c084f50012 0x6ee2448057086a) (w 0x7cc0cf8189120d 0x1f4c10484c50ec2 0x6ec0058395110a 0x20cc2c084f500ae)) (q (w 0x147202bc489086a 0x15e2036c07300da 0x22e20c4c693018e 0x74c2dc419f8302) (w 0x3741bb87f100de 0x6f622d84ec8377 0x82626d84d90f75 0xf160eb84c7097d))) (q (q (w 0x219222dc1d11335 0x10dc3d786d3067e 0x2d405785fb0c32 0x220c15640af816e) (w 0x1172244c58f0a6a 0x3741bb445d8bc6 0x1c1c49f874a898b 0x39c46944d99382)) (q (w 0x71615481c489b7 0x13d629480df0459 0x60e0c1808102ed 0x26e21f5c3eb0e51) (w 0xbb42e54593872a 0x5643c142ed8d9a 0x16e60ac87c88b33 0x16222ecc1110679))))) (q (q (q (q (w 0x1aba2f1c0dd125e 0x1ac433a8683136e 0x17fe0f2822c8bcf 0x2a300c27b1155) (w 0xfea30ec31b121a 0x75c05d46838722 0x1b1e4e187d48d33 0xd8c24b802b0331)) (q (w 0x13c425882288057 0x10413041998472 0x884380422984be 0x243c30e42218afa) (w 0x18414a815684bf 0x6e00d847a852b 0x18b2257c2c3095d 0x139c09e44b187ae))) (q (q (w 0x2024270413d88c2 0x81415642938526 0x38211ec1e9047a 0x6b43a140e18a42) (w 0x1fc429a8261067a 0x138630585f884c3 0x632273c5210b35 0x1a8214ac0bd052a)) (q (w 0xf242bc459b9156 0x17e620989328793 0xf3230ec3951241 0xd0c04646d3909e) (w 0xb435f8179012a 0x4ac0bf434380fa 0xd0c03e817902ee 0x1c07b82dd0da6)))) (q (q (q (w 0x1a5447685108db7 0x42c0b988cf0d42 0xf341c8805706e2 0x5ce36d80f705ba) (w 0x5e40b9807d02ed 0x238c350417381ee 0xa7414f86710cfe 0x3dc03e81770216)) (q (w 0x1264191451182f2 0x20c0bf812b117a 0x5dc14e88cf0a22 0x140bc843900fa) (w 0x5ce0b9834301ee 0x126415c82fb0129 0x1f40bc834302fe 0x1ad407b83cd074e))) (q (q (w 0xbee07b83cd074e 0x75c20381cf044d 0xf3c46583b10982 0xc8e3f885770712) (w 0xae403186b5011d 0xbec00e82d50646 0x19c4085817f0cfe 0x1f414f829d02ee)) (q (w 0x5cc1a180f702f2 0xb5621b859682e7 0xbee20983d502f9 0x18c0bc802d012d) (w 0x5f40b987830d7e 0xf4435a432382e6 0x5cc191834382fa 0xe4c09783f882e7))))))) (q (q (q (q (q (q (w 0xc8c3d0800a8647 0x1e0c17d878302e6 0x4bc4c986a685f7 0x1afa191c7830726) (w 0xc8c0058315862a 0xc8e17d817d02e6 0x72218ac31502f9 0x26e40ba81530422)) (q (w 0xc5400580bd0726 0x1e0c0be817302f2 0x4bc005417589f6 0xbec19181750266) (w 0x38a099c1730f06 0x5cc00540e381e6 0x21ea0bac13301c6 0x3ac0bb805107aa))) (q (q (w 0x31c46c42fb82f2 0x50218ac63900f6 0xc54341841305e6 0xa7c03c805b0ce2) (w 0x5e40ba82fb0cfe 0x1e400541418266 0x5040bf80eb02ee 0x4cc0bc80e302e6)) (q (w 0x38e0b981330dce 0x1a943e288eb0c39 0xa7c33883d70e36 0x50c325827b0216) (w 0x4ce0bf867f01c6 0x1f1435080570c31 0x192c12a827b1156 0x5fc07581730016)))) (q (q (q (w 0x4cc14f81830ce2 0x5fc075867f01c6 0x50636c83588267 0x18542e085011329) (w 0xfb42e482850e72 0xd1c2478497093a 0x50e04780350572 0xae41a0848b0b35)) (q (w 0x50420d814305e6 0x11c02a810b01c6 0x4cc03c817700a6 0x9ec0bc817f01d6) (w 0x5fc1e8867f0c96 0x14e0cf800a808f 0x106c0aa405582de 0x4ce0bc807b01d6))) (q (q (w 0x54c05d81fb00ad 0xe2c05f83af02da 0x5bc0058055024e 0x5e414f81730266) (w 0x20443380548267 0x11c07181730266 0xf3c17686a48267 0xf1c31c82370baa)) (q (w 0x15403d80c701d6 0xa7c33881730102 0x70202ac0470cfe 0x16c0758059006e) (w 0xde094807b00f2 0x54c05d82770751 0x49c1c580bf075e 0xc8401b816f0016))))) (q (q (q (q (w 0x19fc09986a100aa 0x11c071817302f2 0x1ec0294037856e 0x1132029c08102e6) (w 0x49c39140558252 0x15dc29a81c480b3 0x1ec41ca81298fe2 0x4ce14f86710572)) (q (w 0x19fa0a0c7b10571 0x1ec00580370266 0xa62099c04702e6 0x23f410c80ab0afe) (w 0x186402c80a902a2 0x18c094841b072a 0x14c00581270266 0x19c4071817300f6))) (q (q (w 0x5e4023867f053e 0x5bc20d805480a7 0x5e401b805301d6 0x1ed201bc04701c6) (w 0x9f430b40478472 0x1f1415285d480a7 0x16601b834280ab 0x11ec102827d0be9)) (q (w 0x21cc0d782651156 0x47c2ce86fd0d42 0x1a5433f865f0056 0xc4005832b01c6) (w 0xf541e882b900b2 0xc601b869f02e6 0x112c0d5842b0b01 0x224403382bb07ca)))) (q (q (q (w 0x64c31285d70d72 0x1a844b4874a8153 0xc433881930152 0x19fc0bc87f10aca) (w 0xf4415c80630d3e 0xdc3c1805907aa 0x5f2018c03702fa 0x13242d940a9806e)) (q (w 0x1a840d789848157 0x16440384ec8267 0x1854055848f0992 0xfb430386a70d4a) (w 0x4cc33f41438cfe 0x1b72099c6890d2a 0x1afc40481330936 0x17940a183d107aa))) (q (q (w 0x38c3c1869f0b3a 0x4ce0548031006e 0xd1a0a1c0e70c31 0x197a0b6c317092e) (w 0x1afc0b686a10fee 0xdc402d85c90b82 0x19fc20d80590f16 0x2c34480e30d2a)) (q (w 0x5cc01880a90286 0x5b601b81330f06 0x40602d8101012d 0x4040a8804d0191) (w 0x5e4005805b02da 0xdc3c1805902e6 0x4cc0a180e30836 0x5f2018c0310152)))))) (q (q (q (q (q (w 0xc6018803707ae 0x203a054c0e30835 0xfcc1fa84790742 0x17242ce85c10bca) (w 0xca41808347091e 0x2421e88c70d42 0x1a2434a810b0132 0x2ac24e86a68193)) (q (w 0x406247859d0e2e 0xd1c17f89030851 0x1a2415d80c90202 0x19fc34a86a5079a) (w 0x5441eb80b7115a 0xf5415c80a900c6 0xdc07181790772 0xc41e880e700b2))) (q (q (w 0x2a601b8783017a 0x26c40ab804d1235 0x16420d878302f2 0x2a4005805b01c6) (w 0x2de01b878302e6 0x100440485850d4d 0x167438b898d0f06 0x106c4c640c98f06)) (q (w 0xae40718059009a 0x1e0c05483d107aa 0x123c3bc404d806e 0x1a8408583470602) (w 0x106c02b83ef0096 0x1a243c1805b0d2a 0x123c4de80aa8203 0x16c02583468157)))) (q (q (q (w 0x534064404b8f06 0x1a9c08080ab0096 0x23c019810512ca 0x2dc13b804d01da) (w 0x2c15c86a500b6 0xf541eb87830cfe 0x5cc0bc80a907a2 0xc402c803701c6)) (q (w 0x2572018c03702fa 0x2c01a82f300a2 0x19f43cd84db0826 0x5e409a83910d06) (w 0xc43c1817d02e6 0x4b405e8592806f 0xc40b9800b0c62 0x25a025c78302fa))) (q (q (w 0x30c0c680330d6a 0x26c4477828d0512 0xdc0be81790836 0x12c02d80310262) (w 0xa240a740378f06 0x7f413a404b8182 0x6dc028c29b009b 0xa34437800b0262)) (q (w 0x5cc0bc818b00c2 0xdc3c1817d0062 0xc4025805080b3 0xa6c018405182f2) (w 0x23c38d87b4811f 0x5f401b83d70d4a 0x1e0c01882910d4e 0x4c4004803700a2))))) (q (q (q (q (w 0x124018817d0f06 0x4c4025818d0066 0x1e0c0be803102f2 0xcc081403780b2) (w 0x2f40258151031a 0x5e401b800b025a 0x1e0c0be803102e6 0x18c35f403780b2)) (q (w 0xa740be8783006e 0xecc06240318062 0x9dc4318157005a 0x1f40c08031055a) (w 0xde0c682d100c2 0x1a441f2806d0a49 0x7641c0827d04b2 0x1ad404a404983c2))) (q (q (w 0x191c3f48037005e 0x89c20d81d70092 0x5dc09580310ae6 0x64c03e818101ee) (w 0xa7c467871b0be2 0x19c4005807d01ee 0x23b4350402f853e 0x17242e0810b07ea)) (q (w 0x6040bb812b119e 0xb741e6837100fa 0x5dc095869501ee 0x1a7c03e818101ee) (w 0xb743698056806f 0x4ac01780370d3e 0x3dc03e818102ee 0x126c361402f8016)))) (q (q (q (w 0xa74017867e806f 0x18c1a28150805f 0x158c25582f90572 0xe2c05680498d6a) (w 0x604003878b0097 0x3cc0cf8081024e 0x49c0c0804a80a3 0x1ad43e1404b805e)) (q (w 0x16605e80bf12fe 0x54c0fd81bf0955 0x22c02483af0762 0xa7c0c080590176) (w 0x3cc093819f053a 0xbe01780510096 0x24c0c0879702a9 0x3ac02d80790302))) (q (q (w 0xd92017c02f00f6 0x126002873d05b6 0x12e291859f0615 0x5600980150da1) (w 0x146020804308fd 0x61a02cc1e30459 0x10ac3c2405b91aa 0x1f613e85aa80f3)) (q (w 0x161c11681d70abd 0x1054325408b8326 0x25e21a87fc811f 0x14bc2d88199077d) (w 0xe3442c40a98c12 0x2b641a86888157 0x162c00740b78d3e 0x247a05dc53f0a66)))))))))) (q (q (q (q (q (w 0x1842508941075e 0x2fe294855c80c3 0x15ca061c6bb0d29 0x31622c84f30d92) (w 0x1f0202cc0dd00b1 0x4bc41740c984fa 0xe5c0fa80e501c7 0x3ce2a3842681d7)) (q (w 0x1492064c0c90ccd 0x9f445540f7916e 0x40e48c818c8203 0x1a9a082c2bf0ee5) (w 0x4ae3388127936e 0x1a9a096c0c30c45 0x10bc31385eb123a 0x1004350852b0ba2))) (q (q (w 0xfc43fb830301b6 0x1a941bd834b07ba 0x4b401886930cfe 0x14cc2ce85bb087a) (w 0x4c634a85c90b6a 0xd2404b83bb0d41 0x48204bc0310d26 0x6ac1cc87b30b02)) (q (w 0x9f4308833d03ae 0x1a9c1dd86a1086a 0x47c2ce86fd012e 0x4b401886930cfe) (w 0x25e34a81310692 0x1edc06a87911351 0x1a403785790d26 0x6a42e080c700ce)))) (q (q (q (w 0x19fc08f85c90d6e 0x48604b868908ea 0x9940f381dd127d 0x1a343f881a90a6a) (w 0xd62096c0970cf6 0x26a4098c2ff06d6 0x31c03385790d26 0x167435b81a90b76)) (q (w 0x484096867f023e 0x19ac4db86908243 0x1a1a096c67b0d1e 0x4ce342820b0f6a) (w 0x1ac20a6c5af06b5 0x1b64448414f92aa 0x55632083d10d7e 0x5b615f86470319))) (q (q (w 0x15aa0b7c0970d11 0x8140f581739252 0x60e232881882eb 0xd6a0c5c97509bd) (w 0x66616b89990f46 0x1e743c681cb0f51 0x106c0cc83630db2 0xb5c0c188a30fb6)) (q (w 0x10d41b3818a8307 0xce43f7418b925a 0x1a84300864a8333 0x6641678809023e) (w 0x6de2e687ee833f 0x21a445582050e89 0x74440041bf8c9e 0x47c0d48069037e))))) (q (q (q (q (w 0x47c38980d501b6 0x62c0db82bb0d26 0x4840b7867f0306 0xafc302818c8307) (w 0x6dc16781830526 0x5bc0c5867f033e 0x5be0b7836b0242 0x5bc0c1c1590541)) (q (w 0x19ec4aa869082df 0x22aa0c5c16f012e 0x47c43482d902ea 0x19c1b5835905fe) (w 0x53c21e821d00ba 0x5bc0c5849f0cfe 0x1d2a02ec1830242 0x115c1ad818f00ce))) (q (q (w 0x17602e86948243 0x186c22c860909d9 0x123c24084fd08a2 0x63c062414f8992) (w 0x412062c13b10da 0xa9c4554105892a 0x45406181050d42 0x1a242cc86050cfe)) (q (w 0x5be02e8159012e 0x23ec227814f06a9 0x54405a82310952 0x424044889b0f2a) (w 0x22605e80e506d6 0x181c1aa8571134d 0x8cc20f84f10576 0x219c005814d0112)))) (q (q (q (w 0xdec1b5873d02f2 0x13240be80310d26 0x9f42cd86a50d4e 0x5bc33f811f0d4e) (w 0x1a242cc81590d2a 0x5b2044c05d012e 0x1a8205ac605022a 0x127c080c6a70202)) (q (w 0x1a5433f811f016a 0x1a2404481590b32 0x152044c09700ba 0x19c406e867f0186) (w 0x17401886930112 0x1bfc0f981c880ab 0x231c05e85530c56 0x219c005870d0106))) (q (q (w 0x4041b5873d086a 0x1e0c05a817902fa 0x15433f811f0112 0x1a540ac80970d12) (w 0x188c344405580ba 0x19fc34a811f00bb 0x25e48b85248113 0x59405ac1d10679)) (w 0xeac13b83fb0216 0x1c5415c87650a1a 0x15343788495126a 0x14d8fe2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206317045658073587751),(1,220453289410566),(6,136903090692231),(7,6491079259497879325672892593782794),(10,517972787932028935),(13,37480943641132247355310118),(15,113811735502881),(16,8671010164368804855922),(17,1053962174002225353),(18,8523413693780991590568),(19,1053962173800898758),(20,968389382498607239),(21,129206509478074),(23,14429708445),(24,1761313),(27,9335174026811630264434),(30,18136064244224910237581330),(35,68727597850679),(36,8634116677870652866695),(37,32039854976035745423245318),(38,465521978768795551508016021619),(39,114363102224523),(40,58830448975883),(41,563016481593065531),(42,1117019715812147231),(43,129208120172658),(44,93695994163116321102151711),(45,409856155473633286),(46,113251845398554),(47,16979959863),(48,1121523312419405981),(50,1139547059932020768),(54,213860313350159),(60,1612416774937829446),(61,87421711728779),(62,562982392705581081),(65,1058470170803519626),(66,986406526230118514),(68,981897980946939935),(69,886458763679773548575596142614),(71,139103053766684),(75,247726568888262666),(77,121509995208846),(82,28110587807869520008265734),(84,15532703508846111809558),(85,1121520566727778418),(86,113256610586646),(87,69521315270104604231188594),(88,8338914727845095194738),(89,1612403022720712742),(90,32989308469263),(91,126457662332950),(93,1062277075132456051156097089546),(95,162179173138438),(97,119859249930267),(98,4685796232328693161147684136353847),(100,76171477040524195503800350),(103,16711999703),(104,76473745082632192691462169),(112,25993897478173524536410118),(113,66196437058138960930455699),(116,15503794342),(117,8080498149338524049522),(118,8523364152535823220878),(121,26296202859673312393682958),(123,1747572585669795872),(125,9187397369902893514886),(126,66499000698567076326113426),(127,1441184320109928477),(128,138554169057306),(129,1139539913844621484),(130,1139539913106325661),(137,50033080918045),(138,139103053266977),(144,747785607533317614725862613051),(145,4243160996958571937803),(146,27202970889757340920266758),(147,11807051180804623753248),(148,63225878470689),(149,11807051214343889182752),(150,792357796619792001923417751584),(152,13892698187),(153,9298276008123998036026),(155,11585118260682304167978),(157,1040455773166624934),(158,1135044010798678131),(159,1058466323049701515),(160,968390482211733654),(161,8486470661086244921458),(162,34456525938062699905761286),(166,5132063719016273450348066640232479),(170,76170997573824014122450968),(177,1288047087694594070),(178,1288047087694594062),(179,1288047087694561294),(180,1288046537603203086),(181,1139531116543705242),(185,168777115385871),(190,10604445729),(191,10470228001),(193,12483739679),(195,3309620),(196,1040445322906222615),(204,8634071641874446803142),(205,127005875314841),(211,128103306305670),(212,409860003831472142),(217,42041298039091981039655947453574930446),(220,129207784399021),(221,4206249493862887456799),(222,1693419988130259017),(225,128654337351821),(227,130304208887976),(239,968390482010357899),(246,355814609279770649),(247,1121525514999603314),(248,102816485367922),(250,100617327632498),(251,102816350888050),(252,950361788171845811),(255,69521278119894782356971552),(260,9150643533480057020530),(262,517972786523103285),(265,139102986346675),(266,136904768463029),(267,139102986379445),(269,59930498015284),(272,18136064266755552825303066),(276,1414163272303001611),(279,1040449725517078711),(285,7895918115859816964126),(286,792374110107909430037184716818),(289,540463294990155800),(290,1053955568677117978),(291,4612167953621134778447),(293,1058470171944542394),(296,1121530463137374361),(303,1058466873409667279),(304,270248416926449670),(309,9335156003616356540603),(311,9187577556224219463794),(320,563012631691485213),(322,138550948626493),(323,558479892791328796),(327,3210102781589172961294),(329,139101644169373),(330,626464157440065782947870089363),(331,9335151500564874297500),(341,26296239735143762701262866),(342,175925887434784),(344,490950639137423432),(351,139102986281117),(352,13208332681419567013961),(354,26297235985448724523532298),(355,1139547609620979900),(360,321),(362,76171477274750968814780530),(364,409868250168680467),(367,8523413693231168536719),(368,1139531115805270173),(369,126458200121478),(372,4746655843865067086911222553583731),(373,8560329705974331482318),(374,7748177509188844838934),(375,1049465171377447046),(376,8523413693780991590534),(378,57181517660198),(379,711652309847171095),(382,12322888959833724805134),(387,12765628834200420605963),(388,32039633624114613744893962),(391,126457998794886),(392,11621714496409299034126),(397,14698537099),(409,1630361895557537869),(411,139103993209020),(414,32989308600346),(421,856757880895007686586643243027),(422,3948067152569081397327),(423,12322906976431257542670),(424,12322888959833657655327),(425,1504245711217672206),(427,16980467900),(430,188030649032774),(439,517967839459205205),(441,127007486197961),(442,1441218405239021600),(443,17594266599438),(444,1139547060938915992),(446,2176968032515577339926),(447,12618090908207934595091),(448,4026990624),(452,118211795902578),(454,120410819158130),(456,120410953375858),(458,118211661160562),(459,120410684416114),(460,8338910223695174844530),(461,963886882650996851),(462,8043748803866770071667),(463,463899351538876426),(466,47834259308566),(475,5839142934),(477,3948013107173992423450),(478,188022327492678),(479,188022327492630),(480,188022327394326),(481,1540278906820018198),(482,124252666609715),(484,1040449725315358862),(485,1441254145809383456),(496,16644751512),(497,1058472919313989746),(498,56628540162062),(501,103366958025214777568649291),(502,413),(505,1558296054712582170),(506,1558295504352788506),(507,990912328907702387),(511,8080637785666051260531),(518,15772434637),(520,76473745564589931191795826),(521,121510733349021),(523,1139540462392541341),(525,1810650),(526,503678055741790088286143465109240276279323),(528,12765628834750780792858),(529,8670960626972396986483),(530,113260301123606),(531,10551929453568162258958),(537,4206335084793312657414),(538,129208120270962),(540,15436898419),(541,15705333875),(544,136904701567183),(548,129204025663563),(557,10551803346181526118429),(558,224307419332680),(564,626472924144713527747822157938),(565,93700901424897285605965855),(566,1139547608681250930),(567,13893181609),(568,8523382168583600005267),(569,11807055747080574656544),(573,517973337956999210),(575,58830449360938),(579,1058470170803470504),(580,130870426101180830799183904),(582,517946396431958042),(584,58830449360955),(591,129208120107122),(592,16711844013),(593,1058472920723677391),(595,129208120205426),(599,463918595677175822),(600,1121514515318685720),(604,63779392602162),(606,134155586912370),(607,134155586650226),(608,134154512908402),(609,221),(610,391843406298734606),(614,13651153627726985224245),(615,921139219441970303187357696050),(616,139104933027954),(617,136905641074802),(618,136905640812658),(619,139104664330354),(620,3947868972741711618066),(624,1035927973544738838),(625,9335169523759611019379),(626,16980467944),(627,179771359182854),(628,9298276030114096889970),(631,1693419988130267192),(632,206716307144760),(633,206716307046456),(634,1002825126782159350724638687242),(635,75264118759690552886296783),(638,1711436585663037500),(639,1711436585662906428),(640,1711436585126035516),(641,206723823378488),(642,1139547609620652146),(644,1139547609553887346),(647,986406530055766216),(649,136905037045961),(650,16980476092),(651,16711360598),(652,1441220604195176480),(653,1139531660124225561),(654,213856219643910),(655,1058472370632253579),(656,216055242899462),(658,3178548),(659,513442246847520786),(660,222652312666118),(661,224851335921670),(662,3350580),(663,3449143),(664,15571067080),(665,3514655),(666,3547451),(667,94902890714779852763906054),(669,102814874558598),(672,3547417),(673,1549697656571709014030),(676,9298280538115193356402),(677,16644489273),(678,3547423),(679,3219508),(680,127008760971369),(682,3187043),(683,3186987),(684,120960977133715),(685,986399382491603083),(688,1819512527466618890),(689,1933524),(690,3547439),(691,3186995),(694,3383607),(695,1302582),(697,11437499272096421175334),(699,3547447),(701,15435489319),(702,32989308665882),(703,1139547609016713330),(704,129207784546474),(705,9335038907826619105480),(706,14020088512500852293692),(707,13208332681419566997559),(708,10551929453568162258970),(710,14430101639),(711,3547457),(712,3318099),(714,3318109),(715,9298276030116244635762),(718,416),(721,17531416866987303042629638),(722,3514703),(724,8338874179505261527154),(725,32989040082969),(728,3449175),(730,3514711),(732,7600896313663080882198),(733,3416411),(734,307042076919304344603996602374),(735,371),(736,3514715),(738,7707625170971705306018316785516572),(739,1441184320109936669),(740,428),(741,30790016974870),(742,16980246733),(745,13893181575),(746,517946396499173398),(747,3449191),(748,270248416054075421),(749,9335038901779036323954),(753,26297162157928485549760538),(754,3416427),(755,792357796619918102712984354848),(756,1040449725517127830),(757,63779392733266),(758,1288072926217846806),(760,311),(762,68177036410932),(763,8486213926214093299735),(764,71032472544650382047158386),(765,1017933926738837618),(766,3416435),(767,11437499269896189689875),(773,15436529703),(774,71032952232058840738758770),(775,1933519),(776,11585118278274758623263),(777,8486488679886492393677),(779,563016481593065532),(780,8486470661086043594866),(783,8121024568),(784,1695853),(785,43432857034778),(786,420),(787,4612231017210795745367),(788,517970588104056911),(792,842271545871089778),(794,963870386419859479),(795,8043465012764586795031),(802,1116992773615460380),(803,1139531664151781490),(804,927827290380279867),(822,8486186851288941322263),(830,986406529451376754),(833,990912328974418034),(844,7748326147773932134451),(849,1121524962358108274),(858,1736913),(859,409860003831472150),(860,129206509478030),(862,1058473471284658290),(863,14430077081),(864,1017933926604423282),(865,1139547610761887858),(866,188030649032726),(867,517972787999858726),(869,46184589230132),(870,8121122872),(871,3481959),(872,517972787932479526),(874,1540278906819895327),(875,116562125701262),(876,14228791503),(879,26038706231),(880,114363101986887),(881,7600896314770914394139),(882,10551947470165694996494),(884,1139534964968824946),(885,513440047824265234),(886,1396182408629731366),(887,85765866643483),(888,1139547059865100403),(889,139103993397456),(890,114358605643809),(891,13873572905823675138120),(892,17044175241230),(893,3481935),(894,3416379),(895,124259109585010),(896,17594266632214),(897,8523382168583667310797),(898,1139531116141191322),(899,3481903),(900,58827899101234),(901,68723436568618),(902,1040455772025569414),(903,23878351220444054044270614),(906,139103053766856),(908,15503851689),(909,14429896761),(910,1139540462795399282),(911,1139547610090455154),(912,112710680551560),(914,1053963273782313099),(915,8486484121853924925523),(917,1035930179346415677),(918,8633787858466026315806),(919,128658296430691),(921,9335092951022684307570),(922,1040451924674601102),(923,1121523315171066008),(925,139103724871837),(926,127007553347719),(927,11585118287070851473434),(928,3449203),(929,265742618007257094),(930,28588510363654),(931,481913750316793862),(932,9298275992726473170974),(933,1360145915297710094),(935,13893157006),(936,136349642858551),(937,1117021362931564587),(938,1612345298024710199),(939,9298280538115193716918),(940,129207784136843),(941,579422437386274564424498511987),(942,1139547609620996210),(943,139103993348266),(945,235851083202582),(946,139104597401820),(947,127004733890631),(948,1139531116342493384),(950,990912327095312498),(951,513442246847520791),(952,513443896517615634),(954,13355929156955451023419),(957,986399381619105906),(960,8634112154473641828406),(961,10604478497),(963,1058466323049865370),(964,15168348274),(967,990912325082046578),(972,118211393175753),(973,120410617782426),(974,16980254908),(975,1121520564580032626),(978,1139547610493157490),(979,139104060407869),(981,1139547609687883890),(982,1121520564311597170),(983,129207314800844),(984,118211594494102),(986,68727597850680),(987,517964540790104090),(988,517972787932512298),(990,8634067138824709456076),(991,1441220603993653277),(992,9150404802557564420126),(993,16711999696),(994,517946946456313882),(995,127008761110697),(997,16712040679),(998,8486466158589753508040),(999,70730683825120790760251596),(1000,1121523315976364201),(1004,1040455772629557383),(1006,1017933924591100018),(1007,1121525514194510029),(1008,12765561280205473407007),(1009,74961333870937287085711431),(1010,108816532174561988473061446),(1011,11437373169657520209951),(1012,1139528917520367730),(1013,114363102445727),(1014,9335169523212405391475),(1016,432),(1017,16711811241),(1018,1040449725516931207),(1020,579425459663930110651060027592),(1021,990912328974811250),(1022,1139539913509388494),(1023,57731206152244),(1024,50031738830877),(1025,8080642278820318175346),(1026,118211594018951),(1028,139103053611165),(1029,127008761372873),(1034,8634067138824910782578),(1035,76473745587107379573063794),(1037,1139547610090717298),(1038,990912328639144093),(1039,129207784661197),(1040,1630361895557636173),(1041,2957364),(1042,8670956121169920614514),(1043,127008761258150),(1044,1139540462862295195),(1045,8117490733720645378202),(1046,9335174018564756144242),(1048,1121523313090666610),(1049,129208120082546),(1050,56630687948822),(1051,13959536745),(1052,15503851721),(1053,9298280537012527595635),(1054,16711778457),(1055,1121523315976356008),(1056,139104597278925),(1057,15772483789),(1058,129207784562893),(1059,1414189110893436978),(1060,16711868620),(1061,1121523315976618190),(1062,9335038907277064642675),(1064,17833685125296119890395142),(1065,1139547609687875765),(1066,1139531116543623282),(1067,1139539913039552719),(1069,1892553),(1070,1630362445917470779),(1072,9335174018562608398450),(1074,1058466322915647630),(1076,58827831918618),(1077,139103993135292),(1078,1044962122311327951),(1079,56826413324833400894414988),(1083,927841589400092687),(1084,1504245711217672223),(1085,986399382491603098),(1086,139104865837270),(1088,14316384944987262648352),(1090,1017931725836279922),(1091,1396146123604959254),(1092,6789108968389319221384),(1093,9187537018878160076914),(1094,463914196288331787),(1096,1058460275534569670),(1097,16711811273),(1098,136903426433228),(1099,932340241360199822),(1100,16980467916),(1101,16644751565),(1102,1540294300586926102),(1103,1139527816330846322),(1104,76470461755878696518049929),(1105,139102852341961),(1106,13208805619307515797602),(1107,129207314817231),(1108,76473745564587181741637746),(1109,58827899101210),(1111,1139527267380592797),(1112,1414162721406165018),(1113,1121530463137489065),(1114,936862535436583047),(1115,1441220608355901472),(1117,1058466322848104590),(1119,139104597410001),(1120,1121525513791840425),(1121,43432857034774),(1122,5839044630),(1124,13355924648408021327914),(1125,136351656902713),(1126,119861129666582),(1128,9150404784419448447030),(1130,1824007878944710662),(1131,200119438647377),(1135,32039412254177976394047494),(1136,120960977551507),(1137,517972784979566618),(1138,1040448076048335047),(1139,11437499272096421175318),(1140,1035941176207327271),(1142,119860592730187),(1145,1139531116342476954),(1146,1117019163639873575),(1147,945853786403782712),(1148,1630433364417462314),(1149,1900751),(1150,16644677784),(1151,11437373169657520111647),(1152,11437373171306787553299),(1153,13825720335),(1154,70730278001254218887430259),(1156,1067467472507240590),(1157,27448549437),(1158,1058466873409659027),(1159,1058466322915647623),(1160,1751932692720738310),(1161,136905574113464),(1162,129207314784426),(1163,1751930493697449994),(1170,13283268087715086483494),(1171,122115158916690875658321970),(1172,222653185146895),(1173,68723436617760),(1174,16980467920),(1176,111829881547431942942285874),(1178,15839584457),(1179,777501306705948881646967545906),(1180,15054155518791203438630),(1181,13208409245362749341734),(1182,708172432675393188987698151455),(1183,28589382844431),(1185,9187577548526832779416),(1186,16711803049),(1187,1139531116342124698),(1194,562999985160060959),(1195,139102449696968),(1197,76472675473257231524511897),(1199,1139531116678127770),(1200,1117005969499996217),(1202,139100905865373),(1203,111829881506892948957519927),(1205,1824007880823758854),(1206,13208386729564038815799),(1207,708177872841491411418101317646),(1210,1139539913509150906),(1211,9298140900131283918875),(1213,1135035761441079339),(1214,1058470170803527819),(1217,1053962173532463302),(1223,11437526324480443850790),(1225,9335038905074752634913),(1231,819742001720664094),(1236,12765664862997775466522),(1237,16711999693),(1238,9150638968851158327395),(1241,1116992773749678110),(1243,11806479223651947700256),(1247,136904701616328),(1248,424),(1252,224308425990216),(1253,85214298890254),(1255,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc348891101ed 0x86c27e40f780ea 0x9f426488b70c2e 0x1fc42c7814f8d4e) (w 0x2d20b6c3ed0c2a 0x5340b640b584fa 0x11d402a867f0d4a 0x5be2538054829b)) (q (w 0x8fc292414d829a 0x188c1c080db1222 0x215c25441759186 0x374054418b892a) (w 0x1a9c13e85848153 0x1ed20cfc401022a 0x67c08286a70552 0x5f40cd83ed0c2a))) (q (q (w 0x5643c186a50cfe 0x3742ea4105829a 0x4140dbc6710a96 0x534018867f0d26) (w 0x1bbc311410582de 0x5be33f8689029b 0x19fc35089030e95 0x209c0c787f10aca)) (q (w 0x104c082843b02b2 0x1a9a0b7c05502de 0x1a943c1841500a6 0x564200816f0cfe) (w 0xe43a2405380aa 0x36c118819d0016 0x85c10980c701aa 0x1a4c14b85b90402)))) (q (q (q (w 0x1541c3838f0756 0x1d6c40582b882df 0x15437887bd02de 0x22aa0b7c1050876) (w 0xa14350864b0222 0x14c082867f02de 0xba4149818c82df 0x67621d86f1057e)) (q (w 0x45c00b80bf032d 0x1d4461874b0236 0x87421e816d0c46 0xdda05fc7f10aca) (w 0x244426c8017802e 0xcf429281e701ee 0x6bc13e88b70e16 0x162c05f868d0d22))) (q (q (w 0x1f1c0ce86a507da 0x14c0b7867f0876 0x1ef205fc055020a 0x10ec40586f10a1e) (w 0x78c13e870881ef 0x179c34286770d66 0x2fc08283ed0b16 0x5b4095813282db)) (q (w 0x14c02a80f70257 0x41405f83ed0b16 0x4ac378890481ef 0x2fc1f6858b01ee) (w 0x14e029810500aa 0xaa40c7855109e5 0x181c21d80750e96 0x2fe3f8856507da))))) (q (q (q (q (w 0xc433f81b70d25 0x1a8405f868881ef 0x414029867f0d4a 0x123c3d388aa80a7) (w 0xbfc479847d0216 0x1c5415c88e1071e 0x2fe1b58121059e 0x1abc342884d0ea6)) (q (w 0x2c23887f10aca 0x4ae18d843b0fb2 0x1c240ee82ab0485 0x4ac359827d0a32) (w 0xfb42ce858b0bca 0x2c04c84710d26 0xc6c21d821d0fb2 0x414357868500aa))) (q (q (w 0x21b423280248257 0x46c0098850804b 0x1a4c02c8589084e 0x1894299852f004a) (w 0x1a1409586770b92 0x2a009c1050876 0x1663ec831b08e2 0x159442681af017d)) (q (w 0xc6c3ec800b00b2 0x102415786f680b3 0xf42ca85df0222 0x13f419a81870a9e) (w 0x9f426488b70c2e 0x2c04c80590d4e 0x10f43ec867f0d42 0x15418d843b07d2)))) (q (q (q (w 0x185430387f10b1e 0x4c2ce85e507da 0x31202cc10500a6 0x19c205fc6710472) (w 0x10ec05f86930152 0x4c02c867f0c4a 0x2442009c053020a 0x20e415c405981b6)) (q (w 0x4bc4a3838f0db2 0x1c241c78698818b 0xb3c13b80630572 0x67c090815302a2) (w 0xfb43f886150aca 0x19fc0bc843b01ca 0x4bc0be80bd0d42 0xc6c1b5873d0016))) (q (q (w 0x14c02a80f70f06 0x4c08281590d4a 0x14e37880c48027 0x1d440a87e30365) (w 0x3161c8822f0e2a 0x44413d822101fd 0x2a07fc3ed0b16 0x22aa090c78f0e4a)) (q (w 0xc4439f412b8c92 0x56432581111206 0x31c0c7854282a3 0x118c16987b108aa) (w 0x4842098903035e 0x1a2406286a702a2 0x5641c887f50d42 0x19fc0098055020a)))))) (q (q (q (q (q (w 0x6340cd8638818b 0x105432382bf0a36 0x1a9c13e81748243 0x188c088864b0242) (w 0x15406286930d12 0x31633f86a50026 0x1c2400082070d99 0x240c3a582a70552)) (q (w 0x1fc42b2821d087a 0x564062867f0d42 0x60c3528013020a 0x31621584be8003) (w 0x192c0d781111161 0x4863f885350242 0x9f40b6c1af0911 0x8743f881210d4e))) (q (q (w 0x19fc08286a100aa 0x2a082c0130d4a 0x5f43c1801f01d6 0xc6c0098159020a) (w 0x60c180550002 0x8e42f480c705d9 0x8b2009c6710722 0x2444292405584ba)) (q (w 0x91434a40eb82ca 0x486311812a820b 0x4ae2e485331279 0xb6423c80710b79) (w 0x41441081a91192 0x1a5406188ed0d12 0x1ff427d812b0e5e 0x42ce85e50872)))) (q (q (q (w 0x9ec2ec40718cfe 0x421c87ec8257 0x1a34371812082df 0x5bc33f814d02b2) (w 0x1d2c0ca80ea8243 0x1a8434f8903041a 0x48420a87bd06e2 0x15942e4853302b2)) (q (w 0x1bc40b7867f0fe2 0x11ca038c00100e2 0x536342812185a2 0x10e40b7c8451131) (w 0x160a0bac0710002 0xb642de41978f32 0x6a4008847f08f2 0x11e43f083350d6e))) (q (q (w 0x170403385e50262 0x1a842e481a90b3a 0x13ec000872f0d2a 0x4c633f817500e2) (w 0x65e0cb82ff0921 0x42c088841d0c95 0xcc42f98492833b 0x6bc42e892908fe)) (q (w 0x13ec0cb869301aa 0x1c042ce85e50d42 0x6742e4853302ca 0x18942ce87410bca) (w 0x4c4378872f0d42 0x403881750cfe 0x35419788de80e3 0x4c600887b7139e))))) (q (q (q (q (w 0xbfc1d28161095d 0x10544a383fd06e2 0xb0c08581110c96 0x19fc0a786a482eb) (w 0x1c41f6858b0c2a 0xe84365414f88ea 0x185c45b81bd1042 0x17ac2c586070bca)) (q (w 0x13241f6859d04fa 0x19fc352869f0d4e 0x1c40a7872f0d42 0xfc29440718002) (w 0x1c040b2847f0022 0x133c0f3825b04b2 0x9e429681870c06 0x18943a085c90a66))) (q (q (w 0x14cc22d812a829f 0x77401e412b8b92 0xf6380857d013e 0x96c30b83a10b89) (w 0x255a08fc11f0222 0x11cc21b419788de 0x192a0d9c6710162 0x1b640cb41b7928e)) (q (w 0x191c15f8689031a 0x17242d283510c96 0x3741be41978d3e 0x65a0dfc54b0ce2) (w 0x1a4c04783fd05fe 0x40db8391071a 0x1a9c088810b00e2 0x22620cbc0c30cfe)))) (q (q (q (w 0xb344ab41b78056 0x10dc37486d9004e 0x183a0e0c1b7004f 0xbbc25541c5892a) (w 0x17341ac8327000a 0x19c0e2836b1306 0x7042e4853302ca 0x65c000807100ba)) (q (w 0xe1429585ac800b 0x1600286a68383 0x7163fe80790de5 0x2c26b88b512ad) (w 0xa400541c9897a 0xa63ee831b0722 0xd6c15d835d0391 0x16d40b2806706d6))) (q (q (w 0xa434985c90a66 0xc6c0c584370fba 0x1c400086a700ba 0x1a4a0c5c005032e) (w 0x1a1433480dd0366 0x10da0d9c0710002 0x2c43fd81410626 0x18fc20a83d10722)) (q (w 0x37406686510d26 0x7ce063867701fe 0x7ee34985890ce1 0xc4c24084170281) (w 0x1c543b4827701fa 0x1ec40578375086e 0xe4433880b1010a 0x5640d981f303f6))))))) (q (q (q (q (q (q (w 0xfb42c58071000a 0x14cc0b28067018e 0x40c587010b92 0x17e435f40af832e) (w 0xe4405887b1086e 0x33432986930c82 0x1a1c33c80ff01ba 0x62c38080c7015e)) (q (w 0x140cb80710002 0x59405a867e800b 0x142e485330186 0xfd420181c0815f) (w 0x1ac180842105b2 0x14cc0b280110b82 0x592035c7010b92 0x24fa05ac1eb02e6))) (q (q (w 0x3f61f6858b116e 0xd4c19680430095 0xc7c16a404b85fa 0x5ce328800b081e) (w 0x5cc31c82410701 0x19f434180f101f2 0x42c1c88803010a 0x2dc06d874481e3)) (q (w 0x2de13e8381047e 0x10040b380591101 0xc6445d83fd00ce 0x45c08d810b016e) (w 0x14cc1f686150b16 0x36c07540598b92 0x165c1b883b702c2 0x42c02c84370d82)))) (q (q (q (w 0x8fc2e485330d26 0x44407883810d4a 0x1c4000827d09f6 0x166002867f015e) (w 0x15f411f809f0dd5 0x87435283810e02 0x1c433f805904fa 0x39c0054059800a)) (q (w 0x209404280b781de 0x88421b86450216 0xe0433880b101fe 0x6fc34940e784fa) (w 0x9f41c088cb01ce 0x400280590cfe 0x20a002c071015e 0x5a202cc0310a3e))) (q (q (w 0x170c28e801501b6 0x189c1b781e70816 0x1a843978931060e 0xcbc314868900b2) (w 0x17043a089a905fe 0x172431287b70a66 0x434f843902f6 0x1a4c1bd86a50cfe)) (q (w 0x1a5406180050062 0x19c18084ae80b3 0x175c0e280950d42 0x1c634482c30c4a) (w 0xd3426b87650d41 0xcc038835f0d6a 0x45415f8647031a 0x1e0c018869302f2))))) (q (q (q (q (w 0x1c6344817d0d2a 0x2be1f984490a01 0x1a4c257815f1069 0x17242da83eb0062) (w 0x412073c0310d26 0xcf40d580e7015e 0x1a5403886a704fa 0x17041f6861502b2)) (q (w 0x1fe2038c6890b92 0x191c0c6846f125a 0xc408a82bf0b9a 0x6f415840e786d6) (w 0xdc426084c709fa 0x100c20284750c0e 0x170419e81ab015e 0x3c61f686150b92))) (q (q (w 0x1143e682e50611 0x100c07883f505fe 0xc423a80af080a 0x17242e083ed0c2a) (w 0x40419e81ab0692 0x1a9c13e861103ae 0x1a543c1836b01ce 0x1a9403887f10a6a)) (q (w 0x402c81590d3e 0x16600280c30cfe 0xc434986c51325 0x42c0ac85c90b6a) (w 0x20d4349407182b6 0x6f408f40af8062 0x97c39785eb096e 0x185430384c9033e)))) (q (q (q (w 0xdac312874107da 0x1c435380af0d12 0x39e0ac869f02b6 0x3c63c384370979) (w 0xe3400585d30571 0x3c207fc31b072e 0xfb430a84ff098e 0x3fc1fd840104fa)) (q (w 0x42c1b5861301ce 0x1c435380af0d12 0xc434f86a502b6 0x2be29985ec80e3) (w 0x57c25782ff07ed 0x19fc03885c9015e 0x1a2402c817b011e 0xc434980010d3e))) (q (q (w 0x52c19b40af800a 0x25404687bd1326 0x5a41e1806706e2 0x14cc018869302b2) (w 0x2360bc87210b6a 0x1bd41fe81490211 0x19c41af82ff0492 0x57c06e82fd095e)) (q (w 0x634019808d018e 0x5e415f80af0c8e 0x1e0c0be85c90b4a 0x5ec047867f00e2) (w 0x1a7c34482c300b2 0xc434981590002 0x92414a4033800a 0x2284072895b0212)))))) (q (q (q (q (q (w 0x7c005812f017a 0xc6c3c1817d02f2 0x10dc07f85a8811b 0x2341b585cd04be) (w 0x23407b87830f1e 0x5ec353808f0066 0x4002805902b2 0xd8423b82c08067)) (q (w 0x14ac2d085a70616 0xbf4257832d008a 0x1d8c0af80db01aa 0x169401886930586) (w 0x1a7c31285d70b92 0x402022c27d067a 0x7c200800b121a 0x9f427d80f70c2e))) (q (q (w 0xcc02286890636 0xfa433f86a500e2 0x7e02c80050002 0x2361b588650201) (w 0x5a400580c701c5 0x3fc046806700fe 0x5f4018836b0c26 0x7c18d81590f06)) (q (w 0x15f40eb80450d12 0x1c401984fb04fa 0x14cc02c83e90cfe 0x600080050b92) (w 0x1ad2002c4971091 0x125437988bf09ba 0x1ad41e782ea803f 0x20ca019c4610f86)))) (q (q (q (w 0x13e2022c435081a 0x233202cc4d5049e 0x14254407181ba 0x46c08b839e800b) (w 0x23e07a8618811b 0x63201bc0371091 0x20c426885051166 0x139421d884a815f)) (q (w 0x8cc09e40e388c2 0xc4c41940e78a32 0x10d43e887ad090e 0x3d64ba835681e3) (w 0x9dc39582c7115d 0x1d2c0ee808c81ef 0x1e6c07c80fa811b 0x3e61c88159010a))) (q (q (w 0x139207dc8930825 0x33c00040ff88c2 0x38c07386a68203 0x408083ed0b16) (w 0x1cbc0ce40e38cfe 0x19fc07a86230d42 0x40631287410872 0xf4481808d108d)) (q (w 0xf3c15c881f0d42 0x40435383d304fa 0x19fc21c868902b2 0x1a7c3f885350aca) (w 0x38c2ce85e50112 0x774423403d8002 0x188c06d80eb0096 0x1a9c13e8903084a))))) (q (q (q (q (w 0x19fc1f481590202 0x1fc429a85a50a66 0xb0c2e485b506fe 0xf434f86890d26) (w 0x224071859d0bca 0x1ad42098814807b 0x1a9c0a887c310b6 0x19fc07886a1015e)) (q (w 0x1a4c0ba8622811b 0x2be344867f0eba 0x98c0d780050d41 0x5942a286b50dfa) (w 0x23c1e780f90216 0x1a9c13e81591206 0xf4046869f015e 0x1633f80010112))) (q (q (w 0x35406d816d0095 0x1fc441a86230b4a 0x1434982c30b92 0x240c05786a704fa) (w 0x19fc10e83e902b2 0xf4046869f0d12 0xca002c0010112 0x7e230801f0876)) (q (w 0x1ab2019c0050305 0xf3c076403d8e16 0x22644d88328097 0x23625187df0f5d) (w 0x12ec25b83a30705 0x64c02a83e4811f 0xc434980dd02ba 0x77413f870880ab)))) (q (q (q (w 0x27c10280b4815f 0x21a445587010a66 0x139c16540b58b92 0x35606e80d901a6) (w 0x1bc0f281db0e8d 0x18942978377045a 0x8b40a2822a81b7 0x38e01d819300de)) (q (w 0xf9402085290ac1 0x3b606980d902c2 0x15dc0b180e302cd 0x148429c40e38a9a) (w 0x1302008c01100ee 0xcfc3fd4077876a 0xffa078c703061a 0x260048139063e))) (q (q (w 0x10cc06f808b0749 0xb0c2c3888d1202 0x1fc42bb84750326 0x12a07cc6250bae) (w 0x7e440d404b87a6 0xc434941018e3e 0x25400e82ee820b 0x10ac4b38434803b)) (q (w 0x426000865e812b 0x1c74088c6b51259 0x11642724117892a 0x23d431285d7088e) (w 0x10ac10e81210d56 0xc443e411b81ea 0x24ac353411b8236 0x46c08fc2390cfe)))))))) (q (q (q (q (q (q (q (w 0x5dc03383e48243 0x37c130810b04ba 0x64c376822b018e 0x4e611c87f10aee) (w 0x19fc34f86a704fa 0x4240908179020a 0x89a08dc6a50236 0x1d7420d4121878a)) (q (w 0x8741504037806e 0x8cc0688638827b 0x34608287a5107a 0x116434f819305e9) (w 0x5261548572828b 0x52e35680f90d21 0x19fc34f80f90d11 0x14740d6812282a3))) (q (q (w 0xf5c349890101be 0x8b436f82370c82 0x1ab434e81930ae6 0x48e0f187f10aee) (w 0x147406f871b0d25 0x73c292822d013a 0x1c2c11a87c50452 0x92c091851904fa)) (q (w 0x10e40b7867f03c6 0x15dc1f6858b043a 0x48e08d87f10a6a 0x183c137848106b1) (w 0x2254269836b0102 0x4f408d802b043a 0x4a433f41238246 0x12920adc12302b3)))) (q (q (q (w 0x7bc2158481028a 0x20444b8359031a 0x20f40bf836b128a 0x5e40ad802b0542) (w 0x48e08d821d0246 0x20f20a2c81f1079 0x1b436f415b9086 0x64c25785731202)) (q (w 0x13d20aec6910d5a 0x6b40e781871202 0x57428c870b046a 0x15dc1f6858b03c6) (w 0x20c17f867f0fe2 0x207c42486930012 0x10e407a81230236 0x37c3494009827a))) (q (q (w 0x1f140c383d712d6 0x9f41168639046a 0x182c0f1807d0a32 0x2433f86a70d2a) (w 0x15dc1f6858b043a 0x10e407a811b0fe2 0x19fc30581488013 0x1fc42bb821d0012)) (q (w 0x21240b8879a8013 0x10ac3aa82bb079a 0x18942eb80b10722 0x18ea041c21d0542) (w 0x1a04356807d07ae 0xbc32540838106 0x1a5433f86a70502 0x2415080370106))))) (q (q (q (q (w 0x158a01bc21d0236 0x18cc41e83d9092e 0x20c07c869e8107 0x48c33f814b00fa) (w 0xdc34980090236 0x125426186c2806f 0xde004811b006e 0x2401b81510209)) (q (w 0x1ed433340098246 0x8740a68132806f 0x162c23981268107 0x564352808307da) (w 0x20c21a80f48107 0x3d6352811f0012 0x1fc436685770241 0x3d4018808881f3))) (q (q (w 0x1a4a041c0090106 0x3fc041407180e2 0x20f40be40898012 0x1a542df809481eb) (w 0x3fe4248692812b 0x20c04688491095 0x20a046c81f0012 0xfda08dc0090f96)) (q (w 0x212408d84810986 0x20c4d5808d0106 0x224353408d8012 0x197c4aa86948237) (w 0xfb42c580e6823f 0x20c004811b0cfe 0x118447d40898112 0x212c04a867e81cf)))) (q (q (q (w 0x224018810501ce 0x1140418009011a 0xdd449b40098012 0x1fc429a83ed0b16) (w 0x15ca041c1e30012 0x78c38481930546 0x78c0d7803d0113 0x2361cd8946807b)) (q (w 0x54c1d680bd0735 0x34204ac415128e 0x1eac404841908ce 0x2f6268825112ca) (w 0x1ffc1b882bd0779 0x211c0eb81d911ee 0x14d430f8105054e 0x644115411b8fe2))) (q (q (w 0x743f5412181be 0x263a00ec8fb06d6 0x48e34082870326 0x874091860b0ae5) (w 0x15dc11c838109f6 0x232091c1470fe2 0x2fc34a805302d6 0xc941704053843a)) (q (w 0xe402986950de2 0x42c04e896b0a3a 0x73c2928187091a 0x9e447385730322) (w 0x15dc09e81230cfe 0x8e41c082770fe2 0x8e41e580090876 0x7201cc3ed0b16)))))) (q (q (q (q (q (w 0xbc0c0801d8102 0xbc09e4053827a 0x1d2c480806c811b 0x1a8430586890a4a) (w 0x874029808d0d26 0x1fc42bb85650012 0x8e41c0867f04f2 0x14c42d88ae80a7)) (q (w 0x8e41c08277113e 0x1b43a540398072 0x162c01c83ca80a7 0xb7a01cc23907da) (w 0x14a046c1770102 0x1c2429281e1043e 0x14e11a87f10aca 0x1a7a01cc0390d49))) (q (q (w 0xa9c08281790272 0x2fe01c813d0cfe 0x1c2442e81d70189 0x142c2838277091e) (w 0x1a8408d8688818b 0x140c252411b8472 0xd6417f847d091e 0xfb4303836b0102)) (q (w 0x46a091c59d0bca 0x6bc0948123087a 0x4f411c80bf0cfe 0xe42e485b50d42) (w 0x22a201cc6a50012 0x844109846d1092 0x2fe38f8101041e 0x1cda08dc82308bd)))) (q (q (q (w 0x12740d1883d1092 0x118422987cb107e 0x4ce3ae85088247 0xb8400e82b30649) (w 0xbc0c0807b01ee 0x3ac4b5865f0d2e 0x73c0e98187091a 0x644063864d04f2)) (q (w 0x239c2e383810326 0x15341f6858b0ae6 0xe433f87f10aee 0xa8c114407b8012) (w 0x1a4c06f89010a3a 0x8b431e86df07ae 0x14d42bb81930112 0x22611b81e30fe2))) (q (q (w 0x22435482a30e11 0x19fc00481e300f6 0x87421b80bf0072 0x31203dc0390012) (w 0x8cc35083cb0e76 0x48c21d84d10f4a 0x162c2f2807b08c2 0x87433f83ed0b3a)) (q (w 0x20b203dc0390012 0x15fc07483a70a62 0x1f9c47f81d7031e 0x1a4c23087a50466) (w 0x56403d40898266 0x84c2088816817f 0x1c7c08083a7041e 0x87421b80bf1036))))) (q (q (q (q (w 0x1ec01880390012 0xacc2988840818b 0x118405f84d101a2 0xe601c807b018a) (w 0x1fc42bb803d0cfd 0xf600486a10072 0x89c11582830edd 0x15dc1f6858b055a)) (q (w 0xaec059407b8fe2 0x322059c6d90dae 0x2fe01c821d0002 0x12a419d83d70f99) (w 0x31641e82b306c6 0x1acc0c9823901f1 0x2421b80390d5a 0x26dc35240c9807a))) (q (q (w 0x19fc1f6858b0192 0x1d0c36f82268193 0x1a44446807300da 0x2ac34980b31202) (w 0xf421b821d0162 0x64c31285d70aee 0xf9403387f10cfe 0x2401c897b0d5a)) (q (w 0x1b42f788d6807b 0x1a444808775069a 0x604017801d0d26 0xf434e88010ca6) (w 0x25ec356819307ca 0x17943f885770d62 0x19fc00480390b3a 0x13da00ec0c9027a)))) (q (q (q (w 0x14c344403d8db2 0x31431c40738d42 0x9f428c807300fa 0xfb42c580c9003a) (w 0x4200ec67f0012 0x15401d822b00da 0x22ac15481e10a4a 0x1c2c09b819307ca)) (q (w 0x15dc353869f04fa 0x19fc0d787f10a6a 0x7400480390d42 0x76055803c8023) (w 0x600080bf0cad 0x31c01781810119 0x8e437688e7031e 0x9f4142810b0d66))) (q (q (w 0x10ec04188e303c6 0x179c3f885770022 0x2401c83ed0b16 0xbe33f8001043a) (w 0xe41f6858b024d 0xd6417f847e8077 0x15541b580810862 0x4dc0298525025a)) (q (w 0xec359827d0a32 0x10f433f81af005e 0x179c3f885350022 0x2401c83ed0b16) (w 0x1172000c001043a 0x48429b402f9216 0x174401dc43100a2 0x9f409b88ab0a5a))))))) (q (q (q (q (q (q (w 0x19fc0d781290d4e 0x15dc008843d0472 0x41401c87f10a6a 0x14e00080090d42) (w 0xaa445585550075 0x9f409b81290a4a 0x14c34286b30ea6 0x15dc008843d0d42)) (q (w 0x2401c87f10a6a 0x1f2a000c001020a 0x179433f885d091e 0x1d5c21586a10b3a) (w 0x440048039043a 0x2633880018002 0x460b386e50c6d 0x26004829f0211))) (q (q (w 0x3fa01cc0010add 0xae201dc1310d72 0xd417186d91122 0x2c072888907b2) (w 0x1e0c018800d0a3e 0x15fa01ac17d049a 0xc6c00581f5072e 0x10b40a74053801a)) (q (w 0x1ce4bb80b480ab 0x6a42dd80670075 0x25dc34e86b70b3a 0x5bc12584750692) (w 0x19fc08f80090872 0xcf201dc4390496 0x1a7c397819d00aa 0x17942fe86a1035e)))) (q (q (q (w 0x13ec01d84eb0b3a 0x1a8203ec67f0012 0x15445540818076 0x20434f80c300ab) (w 0x19fc00484fb09d6 0x2e41fd407d80fa 0x3ec09785590462 0xdac4a2864f0342)) (q (w 0x2c28c812b0466 0xc6c150800d0d62 0x20600483ed0b16 0x6bc23d848f0951) (w 0x24a400b89108107 0x61c26c85251156 0x20c35680af04fa 0x2041b5800b0132))) (q (q (w 0x24150800d0cfe 0x5e18d807d0076 0x13ac4bb80550d59 0x188423d40558012) (w 0x1a840d7805503fe 0x1f401d80170cfe 0xee3ef8898802f 0x5e00b80e70011)) (q (w 0xc3c41686d90331 0x6dc21b881b0f12 0xa8400680531146 0xb8c1ad40538012) (w 0x25bc033836b1092 0x14cc02982a1001a 0x1a4a006c0090b92 0x20f41e781d10022))))) (q (q (q (q (w 0x3413e88950912 0x42e487f10a66 0xac3d7867f0012 0xa400e400d802e) (w 0x40394011886e 0x7413e8488803b 0x43f886a1035e 0x5c029800d0022)) (q (w 0x39c33f80090542 0x1f32006c65f0012 0x1ee424782ff0a26 0x12840c6401188f6) (w 0x441ec86a3002f 0x1a7c01a86a1035e 0x25141b5817d0062 0xa8433f836b0f86))) (q (q (w 0x2601c800d0012 0x2400080330ca9 0x24002865e801b 0x20dc2224005801a) (w 0x19fc350842d10ba 0x460a28108801b 0x3400886290d29 0x1a7c16182fd06be)) (q (w 0x17242d2843902fa 0x2704367859d0bca 0x143448075020a 0x55a006c65f0012) (w 0x20f410a80c100c6 0x9341ed883b137e 0x19c40bc817d0f06 0x7c2308001000a)))) (q (q (q (w 0x36084800d0012 0x230444580791085 0xb4043401186da 0x1a5439080930ab6) (w 0xbfc00886a10602 0x270437d86cf06a2 0x1a24082869f0586 0xdb403182b30012)) (q (w 0x5e43c1817d107a 0x260848005001a 0x20c4030819b0319 0x44004865e8023) (w 0x19c4006878302fa 0x4084800502f2 0x1611f85f48003 0x2004c4970951))) (q (q (w 0x3612b80018072 0x2008c1f10001 0xa24000401d8516 0xa63188000803f) (w 0x2015c1350001 0xa44000402d84ea 0xd600681b48067 0x201cc00d03d1)) (q (w 0xa7400040538536 0x186138800080ab 0x2031c2730001 0x9a4000407384ce) (w 0x1f60fb800080f3 0x2040c28d0001 0x1dec000408384da 0x2364298000810f)))))) (q (q (q (q (q (w 0x2049c8290001 0x207400040af8f3e 0x2d609f80008163 0xa1a05cc76d0001) (w 0x3409240bf801a 0x30e29d80008183 0x2062c97d0001 0x3429340c984d6)) (q (w 0x37e0dc800081a3 0x168a072c8850001 0x340dd40e7801a 0x136026800081d3) (w 0x8f2000c86f0001 0x3407640eb801a 0x3de006877081db 0x1ea071c00d01c5))) (q (q (w 0x1e0425d400d801a 0x1ee069809f0142 0x1e0433c88d10969 0x2864d686aa813f) (w 0x245c06a85dd0fc9 0x3ee21688a481f3 0x267c33387bf0c85 0x11ac33841018cca)) (q (w 0x89c2fb85ca8213 0x59208fc6250a5e 0xb2076c37701da 0x49613b812183ae) (w 0x49e0ed8235044d 0x1d7c24a807909c5 0x24a2094c43900f3 0x1abc0c386ed03ca)))) (q (q (q (w 0x4b600d86d08257 0x14bc09383e50256 0x3643a3412b8c4a 0xddc076812f80f6) (w 0x49c3a085c90a66 0x4c60e886250a5e 0x24a40ea412b8256 0x7940c380d90e8e)) (q (w 0x1aa411c86ed0456 0x15ec093812b0d56 0x14bc4e0870709f6 0x1415641358c4a) (w 0x123c19884e304ee 0x162c27d847b08fe 0x3ac25b400587da 0xc07084cb0ad2))) (q (q (w 0x1ec00c82c30e8e 0x74447d83770cd6 0x18943a083ed0b16 0x116422586750362) (w 0x1b3c3c081cf088e 0x19d400286731382 0x4d433987810cee 0x9dc0d581208007)) (q (w 0x1cb40c98005044e 0x1994331899f0f82 0x14bc00186610caa 0x2262001c1290c4a) (w 0x25143464005881a 0xf9403a812d031a 0x3860c981310326 0x374075c5170c75))))) (q (q (q (q (w 0x251434588c303da 0x17c0708121831a 0x197c070c67109f6 0xe21c8003000a) (w 0x49c1158069012d 0x14cc359823901da 0x64c312852f0b92 0x172429980ec800b)) (q (w 0x8ac06980fc81db 0x64c23a80ed0472 0x8aa094c6250a5e 0x25840938525122e) (w 0x1a403a86250a5e 0xc09480048263 0xb643a2400588ea 0xdac34d835905fe))) (q (q (w 0x1434781271176 0x19c037807500d2 0x14bc23a819301da 0x11c35640058c4a) (w 0xc00281298d56 0x8e430384f0800b 0x23ec0368658826b 0x79401681ab07ca)) (q (w 0x1bb409bc45903ae 0x181c297852509de 0xfb431282770506 0x199c4cf81930702) (w 0x1433087490cca 0x1e1c4b040058006 0x10c277866f10f2 0xe7c21f844311aa)))) (q (q (q (w 0xd209cc677032a 0xdc409c81d50082 0x159c01c84b9096e 0x2740c385250aae) (w 0x14cc23a837702ca 0xfb430385c90b4a 0x18943a089c10e0e 0xd6417f82d8806b)) (q (w 0x3f445d836b0cde 0x22dc01a806710ee 0x19dc46883ed0b16 0x1433986550cf2) (w 0x25c06d40058006 0x1ac4368801b0362 0x18942978193131e 0xf9409780ec806b))) (q (q (w 0x64c4c7874106ee 0x24e201cc6250a5e 0x1ec06c81b10a56 0x18943a0837707ca) (w 0x1064e086cf0326 0x18943a0807b01f9 0xdac37040398072 0x8e401c822a813b)) (q (w 0x64c312852f006a 0x1d43a7868e806b 0x1d5402082bb00ce 0x1b3c01a80a10d5e) (w 0x132409a40359382 0xd435586ad0073 0xfc3a240a187da 0x561f2847f002a))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c00c89b30455 0x12dc4c781e5002a 0x198c39681930eaa 0x28433087490cca) (w 0x1d0429789c10d9e 0xcd4052403f8c4a 0x39c102861709fa 0x6436840a1814e)) (q (w 0x59402880a1032a 0x18542e4853306ee 0x6f43128741096e 0x19c2050c3ed0c0e) (w 0xe0018005007e 0x8b4002c0dd01fd 0x296312852f0326 0x3fa053c1931249))) (q (q (w 0x19c3a740db874a 0x11d449f80ec81cf 0x3f605281db03ca 0xddc21380cd01d5) (w 0x1a2a075c5c90a66 0x48207fc075128a 0xc20680df01fa 0x10207ec65f0872)) (q (w 0x36a020c0ed085a 0x178405384b3013a 0x1405281e51252 0x1b3c27580b3056e) (w 0x1603381931382 0x28c10187470029 0x3e4380822b045a 0x10b44b686d105ce)))) (q (q (q (w 0x1d403480050d1a 0x13ac0c9804100de 0x189429789c10d9e 0x69a00ac0eb000b) (w 0x1340488007020e 0x72c0e381cd1212 0x6341b584ab0952 0x19c03a80ff0d16)) (q (w 0x3f432f8005002a 0x14ac4e440038006 0x1b44363801905ce 0x21dc1b580fa802b) (w 0xc338404d80ce 0x14bc154822a8007 0x64c08280dd0c4a 0x1a7c00180918ce2))) (q (q (w 0x246048869e813b 0x199403c899f006d 0x103407a40378872 0x6a01bc439006e) (w 0x8ac06b87470f6a 0x1894297898f133e 0x1e60c986d10592 0xb9c03c81270235)) (q (w 0xdc331896d0da2 0x270431286cf0a5e 0x19c404e86610326 0x352001c003020a) (w 0x2354047403785ce 0x109c0b280d3044a 0x16440c881d306ee 0x18943a085c90a66))))) (q (q (q (q (w 0x24a448b85fe80f3 0x14bc03c81d500d2 0x10bc4e086250e0e 0x8040c385250aaa) (w 0x1e633084750006 0x18ec06681d106ed 0x1e40d58581107a 0x1e609486610872)) (q (w 0x1e4047c01d06ad 0x34c2ff40798006 0x1bc0348745013b 0x11d4001820101da) (w 0x1e4312852f0326 0x16ac092811e814b 0x160441e862d046e 0x12141ac40a78872))) (q (q (w 0x1a4a059c60f06d6 0x8b406b80cb0962 0x2cc32c806d03ca 0x29c0d583e500ce) (w 0x64c00182010a4a 0x29403c86250a5e 0x13bc09b852480db 0x4043a486ed003e)) (q (w 0x29403686651366 0x162c0c980030402 0x189429783ed0c0e 0x19c4001808f00f2) (w 0x74c04e892880db 0xfc0c380eb00f3 0x189429780030402 0x232047c06d0cc2)))) (q (q (q (w 0x2fc1ba409b8136 0x3ac48b86ab021e 0x149403c837702ca 0x198404784fb030e) (w 0x172429980030402 0x189429783ed0b16 0x27449f804080f3 0x64c312852f0402)) (q (w 0x104396893a8083 0xc100803f09d6 0x64c03689c10d9e 0x130c046403f80f2) (w 0x104095865e8083 0x1e40c9803f09f6 0x13201fc06d0006 0x10633a89c10d9e))) (q (q (w 0x804275839f0029 0x27c46880a0802b 0x1ec02880150cee 0x19e4020837702ca) (w 0x18943a085c90a66 0x19d43c086550ce6 0xe7c00c844a802b 0x59403d80510a52)) (q (w 0x1b3c2e4853306ee 0x10631287411382 0x74c0e8801b0895 0x5427d81870082) (w 0x19cc32a87810cea 0x1b44e086cf007e 0x197c04880030402 0x178a00ac9cb0007)))))) (q (q (q (q (q (w 0x26449f401b8e4e 0x6c349858d0016 0xdac432835b0576 0x1d64100801500ce) (w 0x42c311868b0872 0x11c35540158006 0x540c689cb01fe 0xc21c80df0d5a)) (q (w 0x64c0938096802b 0x14bc23a80ed00d2 0x42c00a87010c4a 0xf0a00ac65f0006) (w 0x54338401b8116 0x1d7c0418356802b 0x5600a80030872 0x1a344b680370da1))) (q (q (w 0x1a7c0028034806f 0x382002c65f002a 0x13ec1b5812b0136 0x64c01b40358326) (w 0x19c034869f006a 0x42c380862302ca 0x18942eb87f10a9a 0x79400c8528806b)) (q (w 0x46c11c86ed0456 0x1fc42bb8127030e 0x25b4173812d0362 0x64c36886250bae) (w 0x13ec01a86610cc6 0x19c400a8003000a 0x74c0938186800b 0x1fc42bb8929002b)))) (q (q (q (w 0x4ec04a869a8033 0x8e43a88033030a 0x2742e58645031e 0x640518119021a) (w 0x1fc42bb810b02c2 0x62200cc43b0246 0x1fc42a687010b12 0x660338019006b)) (q (w 0x8aa01bc1d30261 0x6401b403f83a6 0x6621d80050246 0x10c3a282010319) (w 0x9dc28a848f08fa 0x73c22982ad08ca 0x10602f818f0446 0x1040ea81270e8d))) (q (q (w 0x15dc1f6858b0876 0x364069859d0bca 0x1fc42a681650aca 0x1400c86a106ee) (w 0x40a00cc6710cbe 0x1449a886b003a 0x6600c849500be 0xfa00ec4c50d25)) (q (w 0x1063a887f10aee 0x133200cc0190ce1 0x23542e78187085e 0xf6c29884228087) (w 0x33c00e404d907a 0x75411284ba80db 0x1e6c21581ab06e2 0x1fc42b2881f122a))))) (q (q (q (q (w 0x18fa03cc6250e82 0x1afc32087510f6a 0x76c493407980f2 0x44c46a8375017e) (w 0x1a6a03dc69d0d66 0x1a42021c0390086 0x42c03c804300f6 0x14cc2c7874102ca)) (q (w 0xfb431280cd01b2 0x10f41bb85c90fe2 0x14036801d08ea 0x33c002401d8032) (w 0xac241802c8087 0x9dc32181d70f96 0x8dc2d587bf0b96 0x56a036c7f10b1e))) (q (q (w 0x134316407988c2 0x1972026c46100da 0x17242da804d113a 0x1e417b404d8cb6) (w 0x10c32d884b009a 0x7400280190cce 0x11e02386648087 0x6400e86670086)) (q (w 0x8d43df401d9206 0x104c41540438a4a 0x1efc13b8651030a 0x1363f8858f0702) (w 0x8d4111874703a9 0x1a6c02686be80db 0xe04141818711aa 0x34c357863f00da)))) (q (q (q (w 0x59408580d9019a 0x15941bb85c90a66 0x1a9c1f680390fe2 0x109c349880b0eae) (w 0xdc21d85c90a66 0x10ec00c80050eae 0x1d5c0234037803a 0x199c00e843b000a)) (q (w 0x10200ec0370032 0x1400e804b0792 0x132431f403780ce 0x10ac44885eb0d7e) (w 0xdc41d382f10db2 0x11042f4839d02aa 0x37434984a305ae 0x741bb80c7019a))) (q (q (w 0x10a01cc0050032 0xdec34e80c10a3a 0xaec349837f0786 0x58407388bb006e) (w 0xd42da858f0216 0x6400e85c90fe2 0x1bc0348067000a 0xdac39e40198072)) (q (w 0x14a400a40358016 0x15dc18d80350132 0xddc03780690fe2 0x10ec012869301ba) (w 0x6421d802500e2 0x19c432f8005003a 0x5645b805a800b 0x1200cc31d0189))))))) (q (q (q (q (q (q (w 0x56c21d400580a6 0x1a9200ec4611096 0xc40be801d0152 0x1431281050ce2) (w 0x37448186f8803b 0x42c00281050ce2 0x76029801d0006 0xde015837310f5)) (q (w 0x104c15c83a70161 0x10ec38640398f06 0xb3c1b4873d00a6 0xdc18c830d0072) (w 0x760028783003a 0xac00e80530005 0x122001c0050f06 0x1b54338401d80fe))) (q (q (w 0x17242da869506f6 0x14c0018005020a 0xc3441c80388007 0xe001865e800b) (w 0xae47488870c65 0xa00dc2c30035 0x135c088400380aa 0xc08b841b0eca)) (q (w 0x18cc11b866a8073 0x15c21a884a8083 0x119430640438006 0x165c10482b5031a) (w 0x18ca023c43501be 0x163c2a68541001e 0xa3c2db806900ea 0x232c0238371077e)))) (q (q (q (w 0x197c01c817d0086 0xc02b86350d26 0x18b411b86548073 0x19c4305870e8087) (w 0x126076863a808f 0x11c03a8671019a 0x38c3f8404788ea 0x19ac34580cd0097)) (q (w 0xc023804d8c66 0x18c48a40478cbe 0x16e1c880850282 0x11d433882370091) (w 0x11c020804300ea 0xe6029803902fa 0x1cca021c0030265 0x21420d850b09ae))) (q (q (w 0x230c13b810b018e 0x10c46583810c46 0x2182023c6890006 0x12626884691286) (w 0x18e46180e90cd5 0xc02386930c6a 0x33431c404782fa 0xdda037c8c30ce2)) (q (w 0x1a44066800d03a6 0x232c03786330cd6 0x11c0be8003019e 0x18d40018062808f) (w 0x11e0be80470d26 0xf9408f82050e8d 0x36431d863d0702 0x11c46180d3019a))))) (q (q (q (q (w 0x10c46580750072 0xc026867102fa 0x32021c04702fa 0x18f43f8856500da) (w 0x33406c866d0c82 0x1d400188c301a6 0x104006404d8ce2 0x13433588e90d22)) (q (w 0x5f401c80030086 0x18d44614039808e 0x15b403480ba8087 0x10401580f30aea) (w 0x10c319866b11d2 0x11c01c86930c6a 0xcca015c65f02fa 0xd4c2e782c50862))) (q (q (w 0xe646a834f023a 0xae02a80530055 0x182c35382370019 0x3600186390ce2) (w 0x21ac020c0730fd1 0xc49683670db2 0x10c01d83788087 0x4c352403b8056)) (q (w 0x4e001844100a6 0xc36c80410f39 0x23f400987ce8083 0xac02084410076) (w 0x72440280288083 0x9c18d83910bf6 0x10dc37480e50db2 0xec01580030082)))) (q (q (q (w 0x9dc0b586d6804f 0xab4033810b0576 0x162c0b381630782 0x15d42b685330b6a) (w 0x10404486708083 0x1344489823300a6 0x106001802b0d26 0xe9c3d580730afd)) (q (w 0x10445183df0a62 0x9c31a84610cbe 0x106015800300a6 0xae42ed806110a9) (w 0x24c38240438006 0x10e38a8043093a 0x19c4023c00301d1 0x8ec332404d80a6))) (q (q (w 0xf82026c04d0caa 0x1fca020c0270082 0x1e2402482530db2 0xc0158053015e) (w 0xec0208437004e 0x9c02686928077 0x9e0be80530076 0xac029849f0a91)) (q (w 0x2a01dc0270006 0xc644538087121e 0x5a020c0030636 0xc1bb80e301fe) (w 0x9c00640178fe2 0xaa01dc0530076 0xb9c01740138026 0x19e430f88c50702)))))) (q (q (q (q (q (w 0x1a4c31a80470cee 0xec46580270026 0xf9a009c43d00a6 0x31c2f480230712) (w 0x8416b80e706ee 0x2392010c00300a6 0x14c014870d0dfe 0x6940c640238006)) (q (w 0xe6435e83e30022 0x1e011800705b6 0x14f42a68069001d 0x1fc41bb862f0b16) (w 0x1a4c31a80e907da 0xec46580130042 0x197c001802b00a6 0x9c029800c801f))) (q (q (w 0x17c447f400d801e 0x1540be800c801f 0x230c071868a801b 0x12a008c0030fe2) (w 0xf5c00640138006 0x8e00184a68043 0x2c07783d100b5 0xc1c88143016a)) (q (w 0x3740084027801a 0x8c01380298d26 0x14c02086710cbe 0x1a7c06e80128047) (w 0x112009c6930ce2 0x8401440278006 0x20f2014c671004e 0xa400680210fbe)))) (q (q (q (w 0xc02b40298cbe 0x37446186888057 0xae338802b0d26 0x944228019000d) (w 0xc21a80df0056 0x3dc37640078046 0x34c34f80198326 0x189400883810a5e)) (q (w 0x19c400186a50472 0x22008c029000e 0x4400686bf06c6 0x14c32f80070026) (w 0x20f43ef80ac800f 0x41406e8031001a 0x1c013869f0ce2 0x242a5800e8013))) (q (q (w 0x41433880270c16 0x1e029865f000e 0x31c06e80850d25 0x3e00185488013) (w 0x4601984150f55 0x134402f82510319 0x34001846100b2 0x5a009c007001e)) (q (w 0x8434980dd07b2 0x340098437015e 0x197c3388003000e 0x1cc4af87328027) (w 0x1c6200bc00300c2 0x32439940218d6a 0xe4400b88550982 0xb3c36b40178006))))) (q (q (q (q (w 0x19c3448043056a 0x1a4c06e88c306ee 0x258401f4017802e 0x189429788c306ee) (w 0x106c00980648047 0x17200bc671002e 0xc01180090216 0x3c435f40098026)) (q (w 0x2600680030012 0x1f41cb80770171 0xc6c00180350e6a 0x3741bb80670046) (w 0x19c400980090d26 0x1a2400a806a8013 0x1a9435386a10d2a 0xfb42c5802301b2))) (q (q (w 0x5c00480030026 0x2a004c3b9000e 0x2dc2f483950b1a 0x2416b83d103be) (w 0x1a4a004c003001a 0x19c4001800901d2 0x5601f83768013 0x1a7c29780030031)) (q (w 0x8e41ba801501a6 0x14bc1f6858b0d4a 0x19c400980090c4a 0x205a004c0530cbe) (w 0xcc44f80bd086e 0xc400680030022 0x19c40038783001e 0xf4344400f8012)))) (q (q (q (w 0x10dc34f80ab0036 0x14bc06e8031001e 0xc31285d70b62 0x240828671000e) (w 0xe6404c80d08023 0x138447f81d70406 0x4400784370c16 0xc406e86250a5e)) (q (w 0x240828671000e 0x21e2007c65f0006 0x30418280510ece 0x270437d85ed0146) (w 0xdc1b580048023 0x64430580110d12 0x8e408488ff031e 0x1e0c0a386a107d2))) (q (q (w 0x14bc06e800f0d4a 0x1c2e485330c4a 0x1600481050ce2 0x191c0c6889f0041) (w 0x23fc305805f022a 0xc3c180330472 0x1894297800f0d4a 0x4600481050ce2)) (q (w 0xeec123834b0071 0xc344890311da 0x17942dd86a1020a 0x1bec31285b10b3a) (w 0x1c2e485331382 0x2a009c0090d2a 0xb40e1804f0002 0x23e42564001801a)))))))) (q (q (w 0x6340e7842b08ca 0x4040801f09d2 0x4c00e836b0186 0x75c0c881930c16) (w 0x1a9c11c810911fe 0x179429780050022 0x1e0c0bc859d0c4a 0x19c400386a10006)) (q (w 0x2400786a5020a 0x2a80530cbe 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u120 := (R (R (R Z4137 u48 48) u56 56) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1288,Z2329,Z3847⟩,⟨(R u72 Z335 72),Z1510,Z2732,Z4059⟩,⟨Z593,Z1866,(R Z3201 u61 61),Z593⟩,⟨(R u72 Z805 72),Z2083,Z3594,(R u72 Z805 72)⟩⟩,⟨⟨(R u65 Z126 65),Z1344,(R u63 Z2396 63),Z3881⟩,⟨(R u1 Z421 1),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u120 Z2795 120),(R (R Z4136 u48 48) u112 112)⟩,⟨Z637,(R Z1899 u97 97),Z3319,Z637⟩,⟨(R (R Z966 u81 81) u87 87),(R u34 Z2122 34),Z3670,(R (R Z966 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1413 32),Z2604,Z3939⟩,⟨Z497,Z1754,(R (R Z2961 u123 123) u125 125),Z497⟩,⟨Z665,(R u98 Z1943 98),Z3439,Z665⟩,⟨(R (R Z1071 u81 81) u87 87),(R (R Z2195 u44 44) u59 59),Z3739,(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z1470 u31 31) u61 61),(R u120 Z2678 120),Z3975⟩,⟨Z536,(R Z1795 u97 97),Z3010,Z536⟩,⟨Z735,(R (R (R Z2037 u8 8) u48 48) u56 56),Z3524,Z735⟩,⟨Z1247,(R (R u108 Z2272 108) u112 112),Z3799,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),(R Z2351 u48 48),Z3860⟩,⟨(R u72 Z380 72),Z1532,(R (R Z2748 u119 119) u125 125),(R (R Z4105 u48 48) u112 112)⟩,⟨Z612,(R Z1875 u33 33),(R (R Z3225 u125 125) u128 128),Z612⟩,⟨(R u82 Z906 82),Z2093,Z3613,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2402 63),Z3885⟩,⟨(R u65 Z437 65),(R u32 (R u24 Z1623 24) 32),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z4153⟩,⟨Z646,(R Z1904 u97 97),Z3325,Z646⟩,⟨(R Z1021 u88 88),(R u98 Z2148 98),Z3697,(R Z1021 u88 88)⟩⟩,⟨⟨(R u65 Z226 65),Z1428,(R (R Z2619 u55 55) u59 59),Z3949⟩,⟨Z513,Z1766,Z2966,Z513⟩,⟨Z702,Z1958,Z3464,Z702⟩,⟨(R u82 Z1119 82),(R u108 Z2205 108),Z3756,(R u82 Z1119 82)⟩⟩,⟨⟨(R u23 Z314 23),(R u95 Z1475 95),Z2682,Z4034⟩,⟨Z543,(R u34 Z1811 34),(R Z3017 u114 114),Z543⟩,⟨(R Z750 u31 31),(R u72 Z2044 72),Z3559,(R Z750 u31 31)⟩,⟨(R Z1256 u17 17),Z2276,Z3806,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),Z2363,Z3866⟩,⟨(R (R u72 Z402 72) u88 88),Z1536,(R (R (R Z2776 u22 22) u50 50) u56 56),Z4113⟩,⟨Z621,Z1882,(R Z3229 u128 128),Z621⟩,⟨(R u23 Z934 23),Z2102,Z3620,(R u23 Z934 23)⟩⟩,⟨⟨Z175,(R Z1391 u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3924⟩,⟨(R u65 Z446 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2922,Z4161⟩,⟨Z652,(R u34 Z1911 34),Z3335,Z652⟩,⟨(R u23 Z1039 23),(R u108 (R u98 Z2157 98) 108),Z3719,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z233 65),Z1440,(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨Z522,Z1779,Z2992,Z522⟩,⟨Z719,(R Z1983 u55 55),Z3489,Z719⟩,⟨(R u24 (R u23 Z1132 23) 24),(R u108 Z2253 108),Z3774,(R u24 (R u23 Z1132 23) 24)⟩⟩,⟨⟨Z318,(R u95 Z1485 95),Z2693,(R (R Z4041 u48 48) u112 112)⟩,⟨Z548,(R u98 Z1829 98),(R (R Z3094 u44 44) u59 59),Z548⟩,⟨(R u95 Z762 95),Z2064,Z3575,(R u95 Z762 95)⟩,⟨Z1268,(R Z2299 u61 61),Z3813,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1331 82),Z2375,Z3875⟩,⟨Z406,(R Z1548 u96 96),(R u120 Z2783 120),Z4128⟩,⟨Z631,Z1892,(R u63 (R u32 Z3268 32) 63),Z631⟩,⟨Z951,(R Z2112 u97 97),Z3641,Z951⟩⟩,⟨⟨Z194,(R u32 Z1401 32),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),(R u65 Z452 65)⟩,⟨Z659,(R u98 Z1936 98),Z3384,Z659⟩,⟨Z1058,Z2170,Z3733,Z1058⟩⟩,⟨⟨Z244,Z1452,Z2647,Z3969⟩,⟨Z529,Z1790,Z2998,Z529⟩,⟨Z724,(R (R Z2008 u111 111) u119 119),Z3496,Z724⟩,⟨Z1236,(R u108 Z2265 108),Z3789,Z1236⟩⟩,⟨⟨(R u72 Z328 72),(R u32 Z1501 32),(R (R Z2721 u55 55) u61 61),Z4049⟩,⟨Z558,(R u108 (R u98 Z1839 98) 108),(R (R Z3119 u123 123) u128 128),Z558⟩,⟨Z777,Z2074,Z3582,Z777⟩,⟨(R Z1282 u81 81),(R Z2324 u111 111),Z3830,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1290 18),Z2335,Z3849⟩,⟨Z341,(R u32 Z1513 32),Z2733,Z4060⟩,⟨(R u108 Z600 108),Z1867,Z3222,(R u108 Z600 108)⟩,⟨(R u72 Z808 72),(R Z2086 u33 33),Z3595,(R u72 Z808 72)⟩⟩,⟨⟨(R u65 Z127 65),Z1349,(R u63 Z2398 63),Z3882⟩,⟨(R u1 Z423 1),(R u32 (R u24 Z1617 24) 32),(R Z2804 u114 114),(R (R Z4138 u48 48) u112 112)⟩,⟨Z638,(R Z1900 u97 97),Z3321,Z638⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3684,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1418 u20 20),Z2610,Z3940⟩,⟨Z498,Z1763,(R Z2963 u125 125),Z498⟩,⟨Z669,(R u98 Z1944 98),Z3445,Z669⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z2196 u59 59),Z3742,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z1471 u31 31) u61 61),(R u120 Z2679 120),Z3976⟩,⟨Z539,(R Z1796 u97 97),(R Z3013 u114 114),Z539⟩,⟨(R Z747 u31 31),(R u120 Z2040 120),Z3540,(R Z747 u31 31)⟩,⟨Z1248,(R u108 Z2273 108),Z3800,Z1248⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1305 18),(R Z2355 u48 48),Z3861⟩,⟨(R u72 Z383 72),Z1533,(R (R Z2750 u119 119) u125 125),Z4108⟩,⟨Z618,(R Z1877 u33 33),(R (R Z3226 u125 125) u128 128),Z618⟩,⟨(R u82 Z910 82),Z2094,Z3614,(R u82 Z910 82)⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u59 59),Z2488,Z3886⟩,⟨(R u65 Z440 65),(R u32 (R u24 Z1624 24) 32),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z4156⟩,⟨Z648,Z1905,Z3327,Z648⟩,⟨Z1023,(R u98 Z2151 98),Z3704,Z1023⟩⟩,⟨⟨(R u65 Z227 65),Z1429,(R (R Z2620 u55 55) u59 59),(R (R Z3952 u48 48) u112 112)⟩,⟨Z515,(R Z1768 u33 33),Z2969,Z515⟩,⟨Z705,Z1971,Z3465,Z705⟩,⟨(R u82 Z1120 82),Z2211,Z3763,(R u82 Z1120 82)⟩⟩,⟨⟨Z315,(R u95 Z1476 95),(R u120 Z2690 120),Z4038⟩,⟨Z545,(R u98 Z1826 98),Z3071,Z545⟩,⟨(R u95 Z753 95),(R u120 (R u72 Z2047 72) 120),Z3560,(R u95 Z753 95)⟩,⟨(R Z1259 u17 17),Z2281,Z3808,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),Z2364,Z3868⟩,⟨(R (R u72 Z403 72) u88 88),Z1545,(R (R (R Z2779 u22 22) u50 50) u56 56),(R (R Z4115 u48 48) u112 112)⟩,⟨Z622,Z1886,(R u63 Z3235 63),Z622⟩,⟨(R u23 Z935 23),Z2103,Z3632,(R u23 Z935 23)⟩⟩,⟨⟨(R u72 Z184 72),Z1394,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3928⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z2932,Z4167⟩,⟨Z653,(R u34 Z1917 34),Z3337,Z653⟩,⟨Z1043,(R u108 (R u98 Z2158 98) 108),Z3721,Z1043⟩⟩,⟨⟨(R u65 Z237 65),(R Z1441 u96 96),(R (R Z2642 u119 119) u123 123),Z3960⟩,⟨Z524,Z1780,Z2994,Z524⟩,⟨Z720,(R Z1984 u55 55),Z3491,Z720⟩,⟨(R u24 (R u23 Z1135 23) 24),(R u108 Z2257 108),Z3784,(R u24 (R u23 Z1135 23) 24)⟩⟩,⟨⟨(R u23 Z319 23),(R u95 Z1487 95),(R Z2697 u114 114),Z4044⟩,⟨Z551,(R u108 (R u98 Z1836 98) 108),(R (R Z3096 u44 44) u59 59),Z551⟩,⟨(R u95 Z764 95),Z2065,Z3577,(R u95 Z764 95)⟩,⟨Z1271,(R Z2300 u61 61),Z3816,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1332 82),(R Z2376 u112 112),Z3876⟩,⟨(R u1 Z411 1),(R u127 (R u95 Z1592 95) 127),Z2787,Z4131⟩,⟨Z632,Z1893,(R u63 (R u32 Z3271 32) 63),Z632⟩,⟨Z952,(R Z2114 u97 97),Z3644,Z952⟩⟩,⟨⟨(R u1 Z205 1),Z1404,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3934⟩,⟨Z455,Z1746,(R (R Z2938 u59 59) u61 61),Z455⟩,⟨Z660,(R u98 Z1937 98),Z3424,Z660⟩,⟨Z1059,Z2185,Z3735,Z1059⟩⟩,⟨⟨(R u72 Z275 72),Z1453,Z2655,Z3970⟩,⟨Z530,Z1791,Z3001,Z530⟩,⟨Z725,(R (R Z2009 u111 111) u119 119),Z3500,Z725⟩,⟨Z1239,(R u108 Z2269 108),Z3792,Z1239⟩⟩,⟨⟨(R u72 Z330 72),(R u32 Z1503 32),(R (R Z2722 u55 55) u61 61),Z4053⟩,⟨Z560,(R u108 (R u98 Z1840 98) 108),Z3177,Z560⟩,⟨(R u32 Z780 32),Z2076,Z3589,(R u32 Z780 32)⟩,⟨(R Z1283 u81 81),(R (R Z2325 u111 111) u125 125),Z3833,(R Z1283 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1293 18),Z2337,Z3854⟩,⟨Z344,(R u32 Z1516 32),Z2736,Z4063⟩,⟨(R u108 Z606 108),Z1868,Z3223,(R u108 Z606 108)⟩,⟨(R u72 Z814 72),(R Z2088 u33 33),Z3596,(R u72 Z814 72)⟩⟩,⟨⟨(R u65 Z128 65),Z1355,(R u63 Z2399 63),Z3883⟩,⟨(R u1 Z424 1),(R u32 Z1618 32),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R Z4139 u48 48) u112 112)⟩,⟨Z643,(R Z1901 u97 97),Z3323,Z643⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3686,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1423,(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨(R Z509 u66 66),Z1764,(R (R Z2964 u123 123) u125 125),(R Z509 u66 66)⟩,⟨Z670,(R u98 Z1948 98),Z3462,Z670⟩,⟨(R u82 Z1107 82),(R u108 Z2198 108),Z3745,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1473 u31 31) u61 61),(R u120 Z2680 120),Z3979⟩,⟨Z541,Z1799,(R Z3015 u114 114),Z541⟩,⟨(R Z748 u31 31),(R u72 Z2041 72),Z3543,(R Z748 u31 31)⟩,⟨Z1251,(R (R u108 Z2274 108) u112 112),Z3803,Z1251⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1306 18),Z2361,Z3863⟩,⟨(R (R u72 Z400 72) u88 88),Z1534,(R (R Z2752 u119 119) u125 125),Z4109⟩,⟨Z619,Z1880,(R (R Z3227 u125 125) u128 128),Z619⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2096,Z3616,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z1367 u31 31) u59 59),Z2499,Z3919⟩,⟨(R u65 Z441 65),(R u32 (R Z1629 u31 31) 32),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4157⟩,⟨Z650,(R u34 Z1906 34),Z3328,Z650⟩,⟨(R u23 Z1037 23),(R u98 Z2152 98),Z3706,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z231 65),Z1430,Z2623,Z3955⟩,⟨Z518,Z1777,Z2972,Z518⟩,⟨Z707,(R Z1979 u55 55),Z3467,Z707⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3765,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z316 23),Z1481,(R u120 Z2691 120),Z4039⟩,⟨Z546,(R u108 (R u98 Z1827 98) 108),(R (R Z3092 u44 44) u59 59),Z546⟩,⟨(R u95 Z756 95),(R u120 (R u72 Z2053 72) 120),Z3572,(R u95 Z756 95)⟩,⟨(R Z1260 u17 17),Z2283,Z3809,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1325 82),Z2365,Z3873⟩,⟨(R (R u72 Z404 72) u88 88),Z1546,(R u120 Z2781 120),(R (R Z4124 u48 48) u112 112)⟩,⟨Z628,Z1887,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z628⟩,⟨(R u23 Z936 23),Z2106,Z3635,(R u23 Z936 23)⟩⟩,⟨⟨(R u72 Z185 72),(R u32 Z1395 32),Z2525,Z3929⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),(R u65 Z449 65)⟩,⟨Z654,(R u34 Z1922 34),Z3339,Z654⟩,⟨(R (R Z1048 u17 17) u22 22),(R u98 Z2160 98),Z3722,(R (R Z1048 u17 17) u22 22)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1442 u96 96),(R (R Z2645 u119 119) u123 123),Z3964⟩,⟨Z525,Z1781,Z2995,Z525⟩,⟨Z721,(R (R Z2005 u111 111) u119 119),Z3493,Z721⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u108 Z2258 108),Z3786,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z320 23),(R Z1498 u125 125),Z2700,Z4045⟩,⟨Z554,(R u98 Z1837 98),(R u108 Z3111 108),Z554⟩,⟨(R u95 Z767 95),Z2067,Z3578,(R u95 Z767 95)⟩,⟨Z1277,(R Z2302 u61 61),Z3817,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,(R Z2377 u112 112),Z3879⟩,⟨(R u1 Z417 1),(R u127 (R u95 Z1595 95) 127),(R u120 Z2793 120),Z4132⟩,⟨Z633,Z1894,Z3317,Z633⟩,⟨Z963,(R Z2115 u97 97),Z3661,Z963⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1406 32),Z2594,Z3935⟩,⟨Z486,Z1751,(R (R Z2959 u123 123) u125 125),Z486⟩,⟨Z663,(R u98 Z1938 98),Z3432,Z663⟩,⟨Z1069,(R (R Z2191 u44 44) u59 59),Z3737,Z1069⟩⟩,⟨⟨(R u72 Z276 72),Z1464,(R (R (R Z2670 u20 20) u50 50) u56 56),Z3971⟩,⟨Z531,Z1792,Z3003,Z531⟩,⟨Z726,(R (R Z2010 u111 111) u119 119),Z3505,Z726⟩,⟨Z1242,(R (R u108 Z2270 108) u112 112),Z3793,Z1242⟩⟩,⟨⟨(R u72 Z331 72),(R u32 Z1504 32),(R (R Z2724 u55 55) u61 61),Z4054⟩,⟨(R Z588 u44 44),(R u98 Z1841 98),(R Z3199 u61 61),(R Z588 u44 44)⟩,⟨(R u32 Z783 32),Z2077,Z3591,(R u32 Z783 32)⟩,⟨(R Z1285 u81 81),(R (R Z2326 u111 111) u125 125),Z3835,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),Z2339,Z3858⟩,⟨(R Z352 u87 87),(R Z1525 u22 22),(R (R Z2747 u119 119) u125 125),Z4064⟩,⟨(R u108 Z609 108),Z1872,(R (R Z3224 u125 125) u128 128),(R u108 Z609 108)⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),Z2091,Z3602,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2401 63),Z3884⟩,⟨(R u1 Z426 1),(R u32 (R u24 Z1620 24) 32),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R (R Z4140 u48 48) u112 112)⟩,⟨Z645,(R Z1903 u97 97),Z3324,Z645⟩,⟨(R u82 Z1012 82),(R u108 (R u98 Z2145 98) 108),Z3696,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1424,(R (R Z2616 u55 55) u59 59),Z3945⟩,⟨Z512,Z1765,Z2965,Z512⟩,⟨Z671,Z1955,Z3463,Z671⟩,⟨(R u82 Z1109 82),(R u108 Z2200 108),Z3747,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R u95 Z1474 95),Z2681,Z3980⟩,⟨Z542,(R u34 Z1802 34),(R Z3016 u114 114),Z542⟩,⟨(R Z749 u31 31),(R u120 Z2043 120),Z3553,(R Z749 u31 31)⟩,⟨Z1254,(R (R u108 Z2275 108) u112 112),Z3805,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1316 82),Z2362,Z3864⟩,⟨(R u72 Z401 72),Z1535,Z2753,Z4112⟩,⟨Z620,Z1881,(R Z3228 u125 125),Z620⟩,⟨Z917,Z2097,Z3619,Z917⟩⟩,⟨⟨(R u72 Z173 72),(R u95 Z1384 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3923⟩,⟨(R u65 Z443 65),(R u34 Z1720 34),Z2912,Z4160⟩,⟨Z651,(R u34 Z1910 34),Z3333,Z651⟩,⟨(R u23 Z1038 23),(R u108 (R u98 Z2154 98) 108),Z3718,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z232 65),Z1436,Z2630,Z3956⟩,⟨Z519,Z1778,(R Z2991 u50 50),Z519⟩,⟨Z718,(R Z1982 u55 55),Z3488,Z718⟩,⟨(R u24 (R u23 Z1130 23) 24),(R u108 Z2252 108),Z3773,(R u24 (R u23 Z1130 23) 24)⟩⟩,⟨⟨(R u23 Z317 23),(R u95 Z1484 95),(R u120 Z2692 120),Z4040⟩,⟨Z547,(R u98 Z1828 98),(R Z3093 u59 59),Z547⟩,⟨(R u95 Z758 95),(R u120 (R u72 Z2056 72) 120),Z3574,(R u95 Z758 95)⟩,⟨Z1265,(R Z2297 u61 61),Z3810,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),Z2374,Z3874⟩,⟨(R (R u72 Z405 72) u88 88),(R Z1547 u96 96),(R u120 Z2782 120),Z4127⟩,⟨Z630,Z1888,(R u63 Z3265 63),Z630⟩,⟨(R (R Z941 u17 17) u20 20),Z2109,Z3639,(R (R Z941 u17 17) u20 20)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1400 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3930⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),(R u65 Z450 65)⟩,⟨Z657,(R u98 Z1932 98),Z3341,Z657⟩,⟨Z1057,(R u98 Z2161 98),Z3724,Z1057⟩⟩,⟨⟨(R u65 Z239 65),Z1447,(R (R Z2646 u119 119) u123 123),Z3965⟩,⟨Z528,Z1789,Z2997,Z528⟩,⟨Z723,(R Z2006 u111 111),Z3495,Z723⟩,⟨Z1235,(R u108 Z2259 108),Z3787,Z1235⟩⟩,⟨⟨(R Z322 u8 8),Z1500,Z2719,Z4048⟩,⟨Z556,(R u98 Z1838 98),(R u108 Z3113 108),Z556⟩,⟨(R Z772 u111 111),Z2070,Z3579,(R Z772 u111 111)⟩,⟨Z1280,(R (R Z2323 u111 111) u125 125),Z3823,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1343,(R u63 Z2394 63),Z3880⟩,⟨(R u1 Z420 1),(R u127 (R u95 Z1598 95) 127),(R u120 Z2794 120),(R (R Z4135 u48 48) u112 112)⟩,⟨Z634,Z1898,Z3318,Z634⟩,⟨(R (R Z964 u81 81) u87 87),Z2117,Z3665,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1407 32),Z2598,Z3938⟩,⟨Z492,Z1752,(R (R Z2960 u123 123) u125 125),Z492⟩,⟨Z664,(R u98 Z1942 98),Z3437,Z664⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z2193 u44 44) u59 59),Z3738,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z1469 u31 31) u61 61),(R (R (R Z2673 u20 20) u50 50) u56 56),(R (R Z3972 u48 48) u112 112)⟩,⟨Z532,(R Z1794 u97 97),Z3004,Z532⟩,⟨Z729,Z2011,Z3517,Z729⟩,⟨Z1245,(R (R u108 Z2271 108) u112 112),Z3794,Z1245⟩⟩,⟨⟨(R u72 Z333 72),Z1507,(R (R Z2726 u55 55) u61 61),(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z590 u44 44),Z1852,(R Z3200 u61 61),(R Z590 u44 44)⟩,⟨(R u32 Z789 32),Z2080,Z3593,(R u32 Z789 32)⟩,⟨(R Z1286 u81 81),(R (R Z2328 u111 111) u125 125),Z3837,(R Z1286 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
