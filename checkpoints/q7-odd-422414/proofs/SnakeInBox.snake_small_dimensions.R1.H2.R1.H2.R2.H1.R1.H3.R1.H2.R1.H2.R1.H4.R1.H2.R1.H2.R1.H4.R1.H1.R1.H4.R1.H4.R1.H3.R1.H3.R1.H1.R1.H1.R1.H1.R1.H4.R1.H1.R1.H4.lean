import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2570692 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136902151184567) (lf 4722929499901061333084) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 1026937276964864194) (lf 10201186328) (lf 14161240211)) (node (lf 51679194169358) (lf 4353854988144777773078) (lf 16912449582) (lf 51679194169358)) (node (lf 1941677) (lf 1908935) (lf 14362083414) (lf 1941677))) (node (node (lf 11208351879) (lf 67074169061402) (lf 8658034785) (lf 11208351879)) (node (lf 100615582834823) (lf 13691871426) (lf 10469621788) (lf 100615582834823)) (node (lf 53330676293661) (lf 66526963769369) (lf 12482797626) (lf 53330676293661)) (node (lf 105564995944616) (lf 1990771) (lf 868448) (lf 105564995944616))) (node (node (lf 11476787339) (lf 12953428125) (lf 3342661) (lf 11476787339)) (node (lf 119309428007061) (lf 53331750412365) (lf 12886237248) (lf 119309428007061)) (node (lf 1417379) (lf 53332555816989) (lf 12885639232) (lf 1417379)) (node (lf 8929061901273753084066) (lf 136905641074869) (lf 16912449642) (lf 8929061901273753084066))) (node (node (lf 9664848010) (lf 614467) (lf 9664315408) (lf 9664848010)) (node (lf 85772310036618) (lf 1089987672217763986) (lf 16912769148) (lf 85772310036618)) (node (lf 12416524455) (lf 778327) (lf 1597546) (lf 12416524455)) (node (lf 101167352135846) (lf 136905574121688) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1597575) (lf 106115288703129) (lf 16980549869) (lf 1597575)) (node (lf 117108257235091) (lf 118210990497927) (lf 15369175064) (lf 117108257235091)) (node (lf 2214830097) (lf 118761685926086) (lf 12214452278) (lf 2214830097)) (node (lf 26391433527310) (lf 1859751) (lf 14362214486) (lf 26391433527310))) (node (node (lf 13356032135) (lf 102816283967642) (lf 8657838145) (lf 13356032135)) (node (lf 118209782145159) (lf 14832738507) (lf 15369207836) (lf 118209782145159)) (node (lf 106113677893785) (lf 119311441666201) (lf 12482986042) (lf 106113677893785)) (node (lf 32439284424723) (lf 133605898215603) (lf 16912449632) (lf 32439284424723))) (node (node (lf 86321394720907) (lf 16979959965) (lf 3342675) (lf 86321394720907)) (node (lf 7969822186296669536392) (lf 62127843434513) (lf 14362001443) (lf 7969822186296669536392)) (node (lf 1876137) (lf 68725987057693) (lf 12885819456) (lf 1876137)) (node (lf 12148170901) (lf 8121147507) (lf 136355683172466) (lf 12148170901))) (node (node (lf 7674566190327676371080) (lf 1728707) (lf 15369109520) (lf 7674566190327676371080)) (node (lf 1286173) (lf 16443416787) (lf 548910) (lf 1286173)) (node (lf 12416524425) (lf 4722803383716721393696) (lf 16913031292) (lf 12416524425)) (node (lf 100617260679318) (lf 136904768684216) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1335443) (lf 136902151184553) (lf 1056887) (lf 1335443)) (node (lf 1237015) (lf 5973352521) (lf 136349643374616) (lf 1237015)) (node (lf 4362346521) (lf 1777753) (lf 12214640694) (lf 4362346521)) (node (lf 35737416622125) (lf 16712016041) (lf 786522) (lf 35737416622125))) (node (node (lf 110511187435657) (lf 16980123835) (lf 3326211) (lf 110511187435657)) (node (lf 1253401) (lf 14832738445) (lf 136349911810076) (lf 1253401)) (node (lf 105563922071704) (lf 4501428942933745877066) (lf 12483117114) (lf 105563922071704)) (node (lf 133602945179827) (lf 1099011914909499570) (lf 1876080) (lf 133602945179827))) (node (node (lf 1171471) (lf 1135012671294636188) (lf 83572547584016) (lf 1171471)) (node (lf 3959660571) (lf 14027391120) (lf 868387) (lf 3959660571)) (node (lf 1026919682631073954) (lf 121510263619740) (lf 639043) (lf 1026919682631073954)) (node (lf 16443187381) (lf 7986896951) (lf 16443187381) (lf 16443187381))) (node (node (lf 7674638256168252833928) (lf 1679555) (lf 138548129792016) (lf 7674638256168252833928)) (node (lf 10537312397) (lf 16443482325) (lf 737326) (lf 10537312397)) (node (lf 58827831894059) (lf 1089996469384528034) (lf 827470) (lf 58827831894059)) (node (lf 35737953542169) (lf 8389615675) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 4764852231) (lf 9150449853405299277976) (lf 8658067569) (lf 4764852231)) (node (lf 3691175943) (lf 15638012041) (lf 100066027552796) (lf 3691175943)) (node (lf 6510092321) (lf 66526963769429) (lf 133053121708086) (lf 6510092321)) (node (lf 62125695688721) (lf 1941613) (lf 16241279066) (lf 62125695688721))) (node (node (lf 5033287691) (lf 16980074669) (lf 3309875) (lf 5033287691)) (node (lf 101715094462601) (lf 423382350740144142) (lf 12214255651) (lf 101715094462601)) (node (lf 1466531) (lf 1810525) (lf 138550948364346) (lf 1466531)) (node (lf 133603213631667) (lf 139104933028083) (lf 16913309820) (lf 133603213631667))) (node (node (lf 3154239499) (lf 70373106647072) (lf 100065222246416) (lf 3154239499)) (node (lf 6107389979) (lf 133605092925651) (lf 16241680498) (lf 6107389979)) (node (lf 12282306727) (lf 6510338127) (lf 1597530) (lf 12282306727)) (node (lf 65424767508519) (lf 66528440164409) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 10403111059) (lf 1876169) (lf 100065759117336) (lf 10403111059)) (node (lf 2214813711) (lf 48934106488855) (lf 868398) (lf 2214813711)) (node (lf 1417387) (lf 2007269) (lf 16241279054) (lf 1417387)) (node (lf 101717107974297) (lf 8255266907) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1138823) (lf 101717107875993) (lf 576529479968391276) (lf 1138823)) (node (lf 14161436819) (lf 1630279) (lf 117657945423896) (lf 14161436819)) (node (lf 51678791516174) (lf 119311441748119) (lf 102266795671606) (lf 51678791516174)) (node (lf 15906218125) (lf 1908903) (lf 14362124374) (lf 15906218125))) (node (node (lf 13355835527) (lf 549471593488007194) (lf 8658034753) (lf 13355835527)) (node (lf 118207768879239) (lf 13624688778) (lf 117658213859356) (lf 118207768879239)) (node (lf 53328528744465) (lf 136903762043093) (lf 13087752250) (lf 53328528744465)) (node (lf 97318323159184) (lf 65428794531939) (lf 917600) (lf 97318323159184))) (node (node (lf 13624270987) (lf 16980123821) (lf 3211591) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 53331750412361) (lf 1597603) (lf 6789122479188201341064)) (node (lf 1482915) (lf 68725718605853) (lf 12885688384) (lf 1482915)) (node (lf 8929061900174174208146) (lf 9150688575524852891828) (lf 16241279088) (lf 8929061900174174208146))) (node (node (lf 9664848006) (lf 680003) (lf 117657408552976) (lf 9664848006)) (node (lf 102265051635858) (lf 5973385299) (lf 12214255662) (lf 102265051635858)) (node (lf 12416589993) (lf 778319) (lf 1597552) (lf 12416589993)) (node (lf 101167352135830) (lf 136905574121656) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1204363) (lf 136902151184565) (lf 16980549853) (lf 1204363)) (node (lf 99516339658901) (lf 14430036103) (lf 10201415704) (lf 99516339658901)) (node (lf 4362346525) (lf 118761685926038) (lf 117659958689846) (lf 4362346525)) (node (lf 26391433494542) (lf 1630375) (lf 133055269191766) (lf 26391433494542))) (node (node (lf 84122371432583) (lf 12953542837) (lf 3162371) (lf 84122371432583)) (node (lf 819738705199775878) (lf 14832771277) (lf 10469851164) (lf 819738705199775878)) (node (lf 106113677893777) (lf 136903762043033) (lf 12483035194) (lf 106113677893777)) (node (lf 63225878470707) (lf 134156727894226) (lf 868453) (lf 63225878470707))) (node (node (lf 112710479093899) (lf 864793395117523100) (lf 3318163) (lf 112710479093899)) (node (lf 7969822190145161576584) (lf 62128917192721) (lf 14362632278) (lf 7969822190145161576584)) (node (lf 1482925) (lf 139103053717661) (lf 133053792796736) (lf 1482925)) (node (lf 16443154611) (lf 8121147479) (lf 138554706460786) (lf 16443154611))) (node (node (lf 7674638247921714299016) (lf 1859779) (lf 9664544784) (lf 7674638247921714299016)) (node (lf 10537361557) (lf 14295916693) (lf 1597486) (lf 10537361557)) (node (lf 15637881001) (lf 4722803383716721328160) (lf 14362001486) (lf 15637881001)) (node (lf 1515577) (lf 8389615731) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1597587) (lf 136902151184537) (lf 1007735) (lf 1597587)) (node (lf 3691192343) (lf 14564270279) (lf 138548666662936) (lf 3691192343)) (node (lf 6509830169) (lf 66526963769431) (lf 15369420854) (lf 6509830169)) (node (lf 35737416622121) (lf 1117020815994978472) (lf 1876058) (lf 35737416622121))) (node (node (lf 900812294115631238) (lf 12550840477) (lf 3350935) (lf 900812294115631238)) (node (lf 84122774184073) (lf 8707854109071898132620) (lf 138548935098396) (lf 84122774184073)) (node (lf 417827) (lf 4501428942933745877018) (lf 12483166266) (lf 417827)) (node (lf 102816485367955) (lf 133605831098546) (lf 16242221170) (lf 102816485367955))) (node (node (lf 3154255887) (lf 1581121) (lf 85771570872336) (lf 3154255887)) (node (lf 6107144219) (lf 1728595) (lf 1335402) (lf 6107144219)) (node (lf 1368103) (lf 138553297895580) (lf 1597518) (lf 1368103)) (node (lf 2007221) (lf 7986667575) (lf 2007221) (lf 2007221))) (node (node (lf 3422740499) (lf 1745091) (lf 85772107743256) (lf 3422740499)) (node (lf 14832345237) (lf 9003002018649834406036) (lf 786478) (lf 14832345237)) (node (lf 102815948431499) (lf 1876195) (lf 1876046) (lf 102815948431499)) (node (lf 66524816023605) (lf 8255332459) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 9597689991) (lf 1531963) (lf 8658067553) (lf 9597689991)) (node (lf 5838921751) (lf 8560262142083443769480) (lf 102265050841116) (lf 5838921751)) (node (lf 35736342732825) (lf 53332287332377) (lf 136351656640566) (lf 35736342732825)) (node (lf 62126769446929) (lf 68727060930667) (lf 16643981402) (lf 62126769446929))) (node (node (lf 11476770955) (lf 16980074653) (lf 3350935) (lf 11476770955)) (node (lf 119307280507017) (lf 423382350740111374) (lf 12215148598) (lf 119307280507017)) (node (lf 1859747) (lf 53332555817045) (lf 13087801408) (lf 1859747)) (node (lf 133602945163411) (lf 136905641320629) (lf 917610) (lf 133602945163411))) (node (node (lf 5301723147) (lf 576496490189815840) (lf 102264245534736) (lf 5301723147)) (node (lf 50031738707979) (lf 118211795902611) (lf 16643981347) (lf 50031738707979)) (node (lf 11342766215) (lf 794719) (lf 1597536) (lf 11342766215)) (node (lf 65424633258023) (lf 66528305946681) (lf 65424633258023) (lf 65424633258023))) (node (node (lf 12013723795) (lf 1745101) (lf 102264782405656) (lf 12013723795)) (node (lf 1812127759) (lf 65426915254295) (lf 917550) (lf 1812127759)) (node (lf 1450157) (lf 1908963) (lf 16643981390) (lf 1450157)) (node (lf 136901614297269) (lf 8255266875) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1204359) (lf 136901614297257) (lf 576529479968391260) (lf 1204359)) (node (lf 7748434236364146507923) (lf 12027664485213765386246) (lf 10201284632) (lf 7748434236364146507923)) (node (lf 1318945) (lf 119311441649815) (lf 105565330604086) (lf 1318945)) (node (lf 26941189349415) (lf 15637995687) (lf 15369683030) (lf 26941189349415))) (node (node (lf 11208417415) (lf 12550824107) (lf 8657969249) (lf 11208417415)) (node (lf 118209782161559) (lf 5436448843) (lf 10469720092) (lf 118209782161559)) (node (lf 53330676293657) (lf 119311441764505) (lf 12482887738) (lf 53330676293657)) (node (lf 1466419) (lf 134706483716275) (lf 16241279072) (lf 1466419))) (node (node (lf 13624369291) (lf 16980123805) (lf 3342663) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 62128917192783) (lf 639011) (lf 7969714099905612644488)) (node (lf 1417385) (lf 68725987057749) (lf 15369502784) (lf 1417385)) (node (lf 12416622771) (lf 9298262528114529304756) (lf 16643981424) (lf 12416622771))) (node (node (lf 9597698182) (lf 1630403) (lf 9664413712) (lf 9597698182)) (node (lf 102265051635850) (lf 14564368595) (lf 12482723886) (lf 102265051635850)) (node (lf 11879653513) (lf 53332555735073) (lf 16241942642) (lf 11879653513)) (node (lf 828762948696850582) (lf 136905573990584) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1335435) (lf 136901614280857) (lf 139104597410012) (lf 1335435)) (node (lf 117108525703317) (lf 963880284776317062) (lf 10201464856) (lf 117108525703317)) (node (lf 6509830173) (lf 118761685827734) (lf 12214550582) (lf 6509830173)) (node (lf 25841342136334) (lf 127558517047462) (lf 136353804124246) (lf 25841342136334))) (node (node (lf 92919001325703) (lf 12953542829) (lf 3187075) (lf 92919001325703)) (node (lf 963853893275631750) (lf 15906513101) (lf 10469900316) (lf 963853893275631750)) (node (lf 106113677861009) (lf 136903762026649) (lf 12483076154) (lf 106113677861009)) (node (lf 92487031301390908245950482) (lf 134156727894194) (lf 1876074) (lf 92487031301390908245950482))) (node (node (lf 95118293082253) (lf 1135012671697354924) (lf 3187075) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 14027423944) (lf 1335386) (lf 7969822190145161560200)) (node (lf 1876141) (lf 139103053652125) (lf 136352327729216) (lf 1876141)) (node (lf 1515701) (lf 8121147447) (lf 138555109113976) (lf 1515701))) (node (node (lf 7674638256168252850316) (lf 11953940565911115726914) (lf 9664593936) (lf 7674638256168252850316)) (node (lf 14832345243) (lf 14832836821) (lf 639022) (lf 14832345243)) (node (lf 15637749897) (lf 4722803383716452892704) (lf 737358) (lf 15637749897)) (node (lf 35737953558553) (lf 8389615723) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 873787397950750854) (lf 136901614182553) (lf 70376932425822) (lf 873787397950750854)) (node (lf 5838675991) (lf 13490512009) (lf 10940022812) (lf 5838675991)) (node (lf 4362346513) (lf 53332287348761) (lf 12214681654) (lf 4362346513)) (node (lf 35737416622097) (lf 549498535348551754) (lf 868442) (lf 35737416622097))) (node (node (lf 900812294652502150) (lf 16980074677) (lf 3178789) (lf 900812294652502150)) (node (lf 101715094462613) (lf 44535523139599) (lf 376867) (lf 101715094462613)) (node (lf 1368227) (lf 4501428942933745811482) (lf 133053390143546) (lf 1368227)) (node (lf 133603213615283) (lf 2007157) (lf 16644874360) (lf 133603213615283))) (node (node (lf 5301739535) (lf 70373106712624) (lf 10939924496) (lf 5301739535)) (node (lf 50031738724379) (lf 63228026183699) (lf 917539) (lf 50031738724379)) (node (lf 30239724216359) (lf 138553297830044) (lf 14362001475) (lf 30239724216359)) (node (lf 1499191) (lf 2039929) (lf 1499191) (lf 1499191))) (node (node (lf 5570224147) (lf 1679561) (lf 10939990040) (lf 5570224147)) (node (lf 14832345229) (lf 1761367) (lf 827438) (lf 14832345229)) (node (lf 102266125508770) (lf 1908965) (lf 868430) (lf 102266125508770)) (node (lf 66524816023577) (lf 8255332443) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13355786375) (lf 67074169126954) (lf 8658067521) (lf 13355786375)) (node (lf 100615582834835) (lf 1663051) (lf 105563585773596) (lf 100615582834835)) (node (lf 53328528777241) (lf 66526963769417) (lf 138550679928886) (lf 53328528777241)) (node (lf 106114751766673) (lf 138554371768524) (lf 16912449626) (lf 106114751766673))) (node (node (lf 13624254603) (lf 12953493661) (lf 3178821) (lf 13624254603)) (node (lf 119309428007063) (lf 423381800648753166) (lf 12482723875) (lf 119309428007063)) (node (lf 10773348927599370633250) (lf 53332555817037) (lf 12885540928) (lf 10773348927599370633250)) (node (lf 133603213598867) (lf 139104664576213) (lf 16241279082) (lf 133603213598867))) (node (node (lf 3154239495) (lf 106115221553312) (lf 105562780467216) (lf 3154239495)) (node (lf 102814874558611) (lf 133605092909203) (lf 16644333688) (lf 102814874558611)) (node (lf 12282290311) (lf 6376087631) (lf 1876163) (lf 12282290311)) (node (lf 101717107957911) (lf 136905641238745) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 14161207443) (lf 1876173) (lf 105563317338136) (lf 14161207443)) (node (lf 51679194202134) (lf 47834326425623) (lf 16241279022) (lf 51679194202134)) (node (lf 15906250925) (lf 15638225095) (lf 16912449614) (lf 15906250925)) (node (lf 106115288719529) (lf 8255135803) (lf 106115288719529) (lf 106115288719529))))) (node (node (node (node (lf 1335431) (lf 136901614297241) (lf 576529479968325724) (lf 1335431)) (node (lf 86321931657363) (lf 14430052551) (lf 10201333784) (lf 86321931657363)) (node (lf 2214830105) (lf 118211661586583) (lf 13087719478) (lf 2214830105)) (node (lf 26391433527334) (lf 1859783) (lf 14362165334) (lf 26391433527334))) (node (node (lf 13355901063) (lf 12550824091) (lf 8657969217) (lf 13355901063)) (node (lf 118209782145171) (lf 14027432139) (lf 10469769244) (lf 118209782145171)) (node (lf 88521223381137) (lf 136903762043081) (lf 117660227125306) (lf 88521223381137)) (node (lf 32439284441139) (lf 134706483585203) (lf 16643981408) (lf 32439284441139))) (node (node (lf 7453250302387237781643) (lf 16980025501) (lf 3162451) (lf 7453250302387237781643)) (node (lf 7969822190145161576596) (lf 53331750412305) (lf 1335374) (lf 7969822190145161576596)) (node (lf 1482921) (lf 68725987057741) (lf 12885770304) (lf 1482921)) (node (lf 1482931) (lf 9298276040562678857908) (lf 16912449648) (lf 1482931))) (node (node (lf 6493974569610265067656) (lf 1663171) (lf 9664462864) (lf 6493974569610265067656)) (node (lf 102264984453258) (lf 14832804051) (lf 12885426222) (lf 102264984453258)) (node (lf 15637815465) (lf 4722803383716721393744) (lf 16644595832) (lf 15637815465)) (node (lf 101167352037526) (lf 1121530463204868280) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1597579) (lf 106115288604825) (lf 1056891) (lf 1597579)) (node (lf 954862087519248530) (lf 5973286983) (lf 133051108442136) (lf 954862087519248530)) (node (lf 2214797329) (lf 118211594469526) (lf 12214599734) (lf 2214797329)) (node (lf 1450033) (lf 16712016073) (lf 138552827412566) (lf 1450033))) (node (node (lf 92919001391241) (lf 12953542813) (lf 3293443) (lf 92919001391241)) (node (lf 963870385950048390) (lf 14027432077) (lf 133051376877596) (lf 963870385950048390)) (node (lf 88521156264080) (lf 1117012018828214424) (lf 15369453626) (lf 88521156264080)) (node (lf 102816619602099) (lf 134156727763122) (lf 917605) (lf 102816619602099))) (node (node (lf 112710479126669) (lf 1135009372759752860) (lf 3219847) (lf 112710479126669)) (node (lf 1269787) (lf 14027423888) (lf 1335392) (lf 1269787)) (node (lf 1876149) (lf 138553297895628) (lf 138551351017536) (lf 1876149)) (node (lf 12416622741) (lf 7986896983) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674638256168252850312) (lf 1646787) (lf 136349106503696) (lf 7674638256168252850312)) (node (lf 14832378013) (lf 16443449557) (lf 14362001454) (lf 14832378013)) (node (lf 1400875) (lf 1859683) (lf 786510) (lf 1400875)) (node (lf 66524816023607) (lf 8389615707) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 1543626759) (lf 7084382990303170461848) (lf 8658067577) (lf 1543626759)) (node (lf 3691175955) (lf 14564335817) (lf 10469359644) (lf 3691175955)) (node (lf 6509830161) (lf 66526426882073) (lf 12214730806) (lf 6509830161)) (node (lf 62126769446959) (lf 549498535348355114) (lf 917594) (lf 62126769446959))) (node (node (lf 1812062219) (lf 12550774941) (lf 3326245) (lf 1812062219)) (node (lf 119307280507029) (lf 423382350740144198) (lf 1335342) (lf 119307280507029)) (node (lf 1400995) (lf 4501428942383386017818) (lf 136351925076026) (lf 1400995)) (node (lf 102816619585683) (lf 68727597867123) (lf 16912449637) (lf 102816619585683))) (node (node (lf 43433863553039) (lf 70373106712608) (lf 9664053264) (lf 43433863553039)) (node (lf 6107127819) (lf 102158438002440724053245970) (lf 1335408) (lf 6107127819)) (node (lf 30239724199943) (lf 6510338139) (lf 14362894422) (lf 30239724199943)) (node (lf 31339772796967) (lf 66528440393817) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 12013707411) (lf 1745097) (lf 10200924184) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 48934106587159) (lf 1876014) (lf 8117288054694580748428)) (node (lf 94569476931722) (lf 1941733) (lf 917582) (lf 94569476931722)) (node (lf 106115288719541) (lf 8255332411) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 10134610055) (lf 67074169126938) (lf 8658034801) (lf 10134610055)) (node (lf 118207768879251) (lf 58829979639883) (lf 13087506460) (lf 118207768879251)) (node (lf 53328528777233) (lf 53332287234073) (lf 105565599039546) (lf 53328528777233)) (node (lf 106114751733905) (lf 138554371768492) (lf 1876064) (lf 106114751733905))) (node (node (lf 10403045515) (lf 16980123829) (lf 3195205) (lf 10403045515)) (node (lf 119307280490633) (lf 1712209) (lf 12483584058) (lf 119307280490633)) (node (lf 1384611) (lf 68725987057755) (lf 117660629778496) (lf 1384611)) (node (lf 6863008549520194945170) (lf 139104933028021) (lf 16643981418) (lf 6863008549520194945170))) (node (node (lf 5301985295) (lf 581699) (lf 13087408144) (lf 5301985295)) (node (lf 102814874558603) (lf 963886882651390098) (lf 16912449571) (lf 102814874558603)) (node (lf 11879653543) (lf 778331) (lf 868419) (lf 11879653543)) (node (lf 100617327796375) (lf 136905641107641) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 12013756563) (lf 1876181) (lf 13087473688) (lf 12013756563)) (node (lf 51679194202126) (lf 65426781003799) (lf 16643981358) (lf 51679194202126)) (node (lf 1417357) (lf 15638225063) (lf 14362034262) (lf 1417357)) (node (lf 106115288719513) (lf 2072701) (lf 106115288719513) (lf 106115288719513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x173e233819909e5 0x66e0cc819b09cd 0x66c22b819708b9 0xb141ac82b68337) (w 0x174614b828088af 0x3f22e9c0530311 0xc8424645d581b2 0xa022ebc5c50b46)) (q (w 0xd6c1b645d98652 0x4641ad81008bb7 0x177e15982808bbb 0x12b22f0c19704b5) (w 0xc322f1c5970682 0xfec29445e58146 0x36407f45e787f2 0xf2c1e9851a8bd3))) (q (q (w 0x16341e6850a8bd7 0xd7c2c845ed8bd6 0x5c40c445ef86b6 0x46408a84668be3) (w 0x4e40de8014822b 0x17ce0e883c6837b 0x6fa2fac38b0619 0xcac1f445f7838a)) (q (w 0x17ee1dc83ae8bf3 0x522fec20f0199 0x14e22ffc5570996 0x16a2300c52907de) (w 0x10a42a04603883a 0x133400a46058b22 0x37406f84cd8ab2 0x15a400a46078a52)))) (q (q (q (w 0x130400a456989c2 0x156c00a44c18a76 0x12fc00a44cf899e 0x5ec12744bf8a46) (w 0xc942ec460984ba 0x39400580e28bb3 0x3960d2821e81c7 0x182e1bb83790819)) (q (w 0x18362bd83cd0a11 0x12ee28384bb0029 0xf92283c3d30a39 0xfac202460f8656) (w 0x161426581508c23 0x184e21e826c8997 0x13862dc84e102a1 0x10ce09e8433086d))) (q (q (w 0x7a221bc3b907c9 0xde41d646158bea 0x7a230cc3730c2f 0xc3a30dc1350272) (w 0x152a30ec26504d2 0x153230fc54d0792 0x169a310c505079a 0xeb2311c50f079a)) (q (w 0x105c2a646258772 0xee41f0441d883a 0x107c21285a68c4f 0x150c210854c8c53) (w 0x10a421185a68c57 0xff42ca462b8c56 0x522f3c5e70a62 0x5225bc4b709d6))))) (q (q (q (q (w 0x52275c61d0c36 0x23a263c553098e 0x34c2c8461b8392 0xde41d5461d894e) (w 0xb6c185462d86e6 0x10842e2462f864a 0xf8a314c6290b46 0x1642318c37506f2)) (q (w 0x18ce25385a90686 0x87a31ac1710441 0x10403346378356 0x5ac14d403b8076) (w 0x18ee226842a8c73 0x4f609e8001086a 0x10ae216842b0001 0x111a216c39b080d))) (q (q (w 0x11b221ac43d089a 0x111e0cb84fb032a 0xa02226c1a503c5 0x15c0c4463d85da) (w 0x19060e282168c7f 0x11d623f84750029 0x10f223fc1cd04b9 0x10f613680010c76)) (q (w 0x4f231dc1c7037d 0xf1a09ec1a70352 0x520d3c40b03a6 0x6e40f4413f827e) (w 0x190e0dc82288353 0x128a322c17b04b9 0x153a323c57f01aa 0xa32324c41b0852)))) (q (q (q (w 0x9ec1aa428d8526 0xb2c1b6435386a6 0x17962ec85e486ab 0xf92325c2f10755) (w 0x165a0b5c3e102d6 0x25407e464d87f2 0x6e41d9464f86c2 0x194e1e484148ca3)) (q (w 0x19561ab841b0829 0xbca32bc42304ad 0xae2179c307060a 0xe6c1ca4307858a) (w 0xa5401a465987da 0x36419a465b803a 0xa7c06983348cbb 0x34407e465f87f2))) (q (q (w 0x1b400d80348cc3 0xcfc19a401b80e2 0x6e41d6403587de 0x199606980fc8cc7) (w 0x199e02a82c70571 0x3f2334c0550201 0xb0c1b6466b8136 0x19be19f83688cdb)) (q (w 0x11da338c19f04b9 0x8ec24b46738226 0x19de10181e68ceb 0x1052220c44104d9) (w 0x49412b467987e2 0x19f619f83668cf7 0xc2a33fc09b0201 0xda2340c309004e)))))) (q (q (q (q (q (w 0xb141b34683824a 0x1a1e06c83328d0b 0x1052344c3570661 0x7f40f0468b86be) (w 0x1a3e03e81e28d1b 0x1a221ebc3d70801 0xd5c33e4689867e 0x1a461dc840c8cfb)) (q (w 0x88a349c3df03c5 0x6c41d7469581b2 0x29419746978776 0x1a2a34cc309061e) (w 0x72c1e3468b87de 0x95a34dc3ab0766 0x44c1b4411b8236 0x1a7e02a82b88d3b))) (q (q (w 0x1392350c33f06d5 0x139606c80d30cea 0x197221ac43504d9 0x35419a465d87fa) (w 0x1034280467587fa 0x115a351c339067e 0x106420a46a58506 0x1aa614182ba8d4f)) (q (w 0xf92355c1ed04b5 0x1dc30d46ad8402 0x70e09c81c280ef 0xf0a16fc26905bd) (w 0xde41e243c386f2 0xdc609d8370878b 0x5d2170c26905c1 0x4dc0bb4175826e)))) (q (q (q (w 0x70609c81c082ef 0x17ca0dfc139037d 0xde41e345f386f2 0xa8613382a0878f) (w 0xe4a151c2670545 0xddc1ce439386ea 0xe7e1bb839e873b 0xa322fbc1390bed)) (q (w 0xbc40d3428d84ca 0xa1612f8284834f 0xb5a099c1330359 0x27c31741ad84c6) (w 0x186e1af85d485af 0x18ea01ac3570069 0x10941aa462f8272 0x18d61f8863486ab))) (q (q (w 0xcc231dc3ef0ca9 0x10a41b4465587de 0x1ac61ac836c8d5f 0x3f2359c3570cdd) (w 0x10941b346b586b6 0x1ae61ab83328d6f 0x235dc3d30829 0x10c4000442f885e)) (q (w 0x113c21f826c8003 0x10be225842e84db 0x52000c43b0001 0x50c00a4135826a) (w 0x4ee09d80148287 0x5209bc1370029 0x50400a41398272 0x10c626c80148283))))) (q (q (q (q (w 0x5221dc4d70029 0x137400a443f892a 0x113e26980148897 0x54200ac4550029) (w 0x340a84007800e 0x460088150801b 0xdc20a8c4c302a1 0xde40d3437186e6)) (q (w 0x4ee135813a834f 0x10c20a8c55d02a1 0x158c21d44318aca 0x10fe24f843e8877) (w 0x113a225c5670895 0x117c00a444f8ac2 0x11561b0866a802b 0x1972183c359060d))) (q (q (w 0x106c359445f86be 0xf5e20f83d6892b 0x13e424fc3f90829 0x3400381388987) (w 0x135e14f833089a7 0x136616f80830759 0x1376114817902ed 0x11522aec29f066d)) (q (w 0xb9c325445581a6 0xeb417483b28ac7 0x159614f865885d3 0x197a0fac1f504ad) (w 0x1f416f464b8686 0x19ae164869e8cbb 0x12da34fc04102ed 0x12de0068011000e)))) (q (q (q (w 0x1052359c2d3075d 0x41c32746bd879a 0x1afe052830a8c9f 0xc3a360c2dd061d) (w 0xa7c32a46c38516 0x1b161c083088cab 0x1052363c0d50665 0x24418646c987ea)) (q (w 0x1b361f984148d97 0x68a367c29f056d 0xc2a0d1c25d02f6 0xd0c19946d185a6) (w 0x8c18746d381a6 0x1b5e12284e68dab 0x1ac236cc6b10232 0x1b6424b46738ce6))) (q (q (w 0x13c427d82c50682 0x13b427d82c506ce 0x12de27b84b68db3 0x6b227bc1210d5d) (w 0xb4c26b4435886a 0x1abe36c850089af 0x13e236cc68509f5 0x6414246db87f2)) (q (w 0xa1616282b908ae 0x1112357c6af09e5 0xb5401b80190002 0xcd422b82b9050a) (w 0x6616283f50662 0xde1a5834d0501 0x43408c86d7092d 0x13962728334888b))))))) (q (q (q (q (q (q (w 0x1392222c44506d5 0x13c427684f9053e 0x139628084f10db6 0x13ec27c829f0509) (w 0xcf413684430626 0xc7418c84e909ea 0xa160b680ca84db 0x13cc357826d09c9)) (q (w 0x9b627884ed09fe 0xc22221c1590ced 0x115c198828305a6 0xc2403e82e08663) (w 0x111428044e5861a 0x13e2222c4fb058a 0x111420a83d70736 0x13ec34284fb09fe))) (q (q (w 0xef416c83aa87af 0x1116052830c877b 0x9b61eb833f04d9 0xc321ebc23d0019) (w 0xa1c18444f58506 0x19de08c825689ff 0x322136c26d09e1 0xb141b646af80ee)) (q (w 0x1b760e983c68daf 0x13c236fc28b0619 0x1012136c26d0db6 0xa1c27243db87b6) (w 0x6e40f046db84ee 0x1b8e14f82b88dc3 0xdaa136c26d09e5 0x7ac12b46e58692)))) (q (q (q (w 0x1ba6162836a8dcf 0x7140e146eb89f6 0xf920e2c1e903ce 0xc8c14046ed8622) (w 0x2a436f4323864e 0x1bbe109825c8dbf 0x174617682ab0ba1 0x79a378c21307d1)) (q (w 0x2941f4830d070a 0xefc0fd83e28de7 0x13c436484fc8deb 0x1bde0fd83e48d93) (w 0xe4437cc20507d1 0x1bf601780ca8df7 0xe6c20083a30cb1 0x13f41fa86c909f6))) (q (q (w 0x13c419f84f9053e 0x139c09286ea8747 0x138c103820108ee 0x196636483d107d2) (w 0xe8e27983a30a01 0x1bae1238249096d 0xe4437fc341092e 0x1adc14780188e03)) (q (w 0x1c04162829f08ae 0x13a436483cf09f6 0x13c427c84fd096a 0x6613683a309e6) (w 0xf4427186fb0dd5 0x13f41a084970d92 0x9b41d184f309e2 0x13cc32c84fc851f))))) (q (q (q (q (w 0x66147801904da 0x1b62147c2c509f5 0xc4433943a3867e 0xa3c1e784ef0656) (w 0x9b400c84fd09e6 0x1a4c1d640198d92 0x115e1dd86f6851f 0x11da1d1c3110745)) (q (w 0x80410384e70d06 0xe8c28044b587c6 0x1c0436c43a389e6 0x91433d84e68cb3) (w 0x1b640f58341092e 0xcac23b865907c6 0x6413683b90622 0xc4432c84b488ef))) (q (q (w 0x138c13680190772 0xe8c23b84ef07a6 0x60435144b589e6 0x1bd410284b7096a) (w 0xf4c271865907c6 0xe8c1dc847709de 0x13cc13680190622 0xae407c83348747)) (q (w 0xcfc14f82c506d6 0x140427c841309f6 0x90c09084e681f3 0x73437584b7092e) (w 0x5ac1f282c506d6 0x13ec13680190772 0xee40b586ff01f2 0x9b400c83a301f2)))) (q (q (q (w 0xeba00cc4f109e6 0x130a07cc3bb036a 0xeaa00cc4f10032 0x64276426d89b2) (w 0x22604480848033 0x18f21d1c3b70c21 0x1b4419944778552 0x12d61c783e0892f)) (q (w 0xfa225bc2e505c1 0xf8a261c391042a 0x78226cc391040a 0x109427d44e3834a) (w 0xfa200cc01909e6 0xbbc1e244e78422 0xda2276c3e3078b 0x1f409a44f1821a))) (q (q (w 0xfe428a44f9804a 0x14060b7818889f7 0x10b2308c6a90619 0x17c07f442d87da) (w 0x19660cb82588c7b 0x12ea339c1f304ad 0x1c2898011001a 0xbbc17283aa8cf7)) (q (w 0x1a8e30d85028d27 0x1972354c2e505bd 0x144c33d42e585ca 0x67c107825c8cbb) (w 0x90411e865c8cf7 0x5b414c801a8d6f 0xeec1d6401b80e2 0x35431a46c9836a)))))) (q (q (q (q (q (w 0x1b6614f83348da3 0x1bae104820f0cb9 0x1bd6069835f01fd 0x1bde18484f90619) (w 0xecc1d581cb037d 0x1c0609284848dff 0x1c0e29581710b41 0x16d2382c19908b5)) (q (w 0x65c35547078c62 0x1c260b8821c8d57 0x138a385c153030d 0x138e0c3821d02a6) (w 0x19e2386c3b90cc5 0x14c230470f8832 0x109436b471180be 0x1c5602f81008e27))) (q (q (w 0x1c5e28784870126 0xc0238cc4270cb1 0x117238dc09b07a6 0x128238ec543022e) (w 0x15fa38fc52501a2 0x1c72390c50d07a6 0x17c29e4115822a 0x3400384308e3b)) (q (w 0x1c25f47238b66 0x133225fc52f001a 0x12fa392c00d000e 0x4426044bf8022) (w 0x1c9e2a28007001a 0x1ca61d682e90be5 0xd2395c2c706d5 0xb2c2bb4035853e)))) (q (q (q (w 0xd04259472d858e 0xc84242472f867e 0xd242ce47318b36 0xda4397c72f094a) (w 0xb2e16586a08e67 0x18ca350c3b50d65 0x84412e46338e5e 0xc2c34080aa8d67)) (q (w 0xb3c13a82d08e5f 0xb4601880c4859f 0x1b1a371c35d0dc5 0x8441f146c787fa) (w 0x192430185428e6b 0x192610081e08c07 0x121a39bc20107d1 0x169a18bc313062e))) (q (q (w 0xc5e18b8491062a 0x1ce62c083210905 0x70a39dc1fd04b9 0x1cf60e583a70106) (w 0xc5e18b87390b19 0x15aa39cc29f0b81 0x17fa39fc481062a 0x1ec0e144eb89d6)) (q (w 0xca3a0c1e703c2 0xc340658029052a 0x145c1628508852b 0x1d1606886348e87) (w 0x142210fc0d1043d 0x164000474780be 0x9ac1b847498882 0x13e613484f886e3))))) (q (q (q (q (w 0x1baa172c30305c9 0x4b433d46eb83fe 0x99e13384768e97 0xe8a23bc01109a5) (w 0x106421643a3882e 0x134e1b0871a885b 0x1b4a32fc35d0cbd 0xd7432546d386be)) (q (w 0xd7e1af85e88c97 0x19ca2f4c5ef0031 0xd8433f4673882e 0x19fe1ac871286c3) (w 0x1792374c4250dd1 0x18b434d45e58012 0x98e13184348d37 0x105220bc4170ca5))) (q (q (w 0xd8c3354435884a 0x7d621081f48cd7 0x186030800300c5 0x1b4a031c15108ed) (w 0xd64374447787de 0x1aae21386aa8da7 0x10d220bc3eb082d 0xd7424f443586b2)) (q (w 0x1b9620d86e4893f 0x1a9a0fac12503e9 0x109c2f046a787da 0x1b361e786cc8dd3) (w 0x1c4e2d4810d0965 0xeb225fc52f097d 0x1b5238dc2e9078e 0xb1c23846d5803e)))) (q (q (q (w 0x71c0f1474d8afa 0x1604372858e8e9f 0x2041d946e58946 0x340a881348ea3) (w 0x1ac616286b08ea7 0x15ba3aac3890759 0x78a164c4670592 0x112a0e5c3e30396)) (q (w 0x16d4003800d0022 0x1d5e05281e28897 0x1ca23acc3390cbd 0x564370475b8372) (w 0x34008813a8ebb 0x18a3afc373000e 0x4409a4761835e 0x1d960a8800d0ec7))) (q (q (w 0x15dc256864b0b75 0x10b2325c5c70b2e 0xd243694767867e 0x1afe16986be8ed3) (w 0x1dae11482370ec1 0x6e4370802503c5 0x1e603c82288edb 0x1d823b7c0a703c5)) (q (w 0x1dc60f181e702b2 0x101619986a10809 0xfa2276c4ed0e6d 0xf161c883e3078a) (w 0xf8c39a820b0ebd 0x7ec102875e8d43 0x1cd610b83e483f7 0x1224006801108e9)))))))) (q (q (q (q (q (q (q (w 0x113a244c489000e 0x16b4008800d000e 0x440038136889f 0x3400384c6826f) (w 0x12923b9c5730022 0x3fc1af877581a2 0x1de6029818a8eef 0xe5a3bdc3b907c5)) (q (w 0x16421cbc3fb02e2 0x18da3bec56f053e 0x3643ba463787ee 0x1dfe14f845e8eeb) (w 0xfde1fb83f30a61 0x1e0604d80930905 0x133a3c1c42106d5 0x1e160068011000e))) (q (q (w 0x47e08f811d08a1 0x142a3c3c0d30935 0x1e063c08479012a 0x43e087811308cd) (w 0x1e123c4c00d0029 0x4439147858b3e 0x174e0b885d28e47 0x139a3c5c3630579)) (q (w 0x17c2b744e78722 0x62e02f818a8f1b 0x162a3c7c0530201 0x1bb23c8c3d107a6) (w 0x17bc20a46ed876a 0xde41ba83e08f27 0x111c0cd85488f2b 0x111e0b181a08337)))) (q (q (q (w 0x1b403481650341 0x1e5e0dc83ae8343 0x9523ccc07b0615 0x1b20f9c41103e6) (w 0x11020c1c18302fa 0x19b21a2c347068a 0x7ac12a431d863a 0x7ac374466d8dc2)) (q (w 0x1e761f7857e8f37 0xb7a3cfc1190b01 0x132a16fc3b305d2 0xf923d0c23d0482) (w 0xb2a3d1c3bb0416 0x26421542cb8832 0x87e1f8821e8857 0xcca1adc35b0ba9))) (q (q (w 0xff42bf45d584c6 0x1e9e3c884148f4b 0x8723d4c2430995 0xa7c1cb41db83b6) (w 0x149a3d6c39b0f57 0x19e62c7841b0cf2 0x163c1f881db0319 0x63402f856a831b)) (q (w 0x142c33c852709de 0x6340b88586831b 0x16042f784ef0a4e 0x76e04b842a831b) (w 0x10ae2c381a50e11 0x15fa33bc4290ced 0x874110813d01b6 0x155412a8191030a))))) (q (q (q (q (w 0x10a429384c90b06 0x142c0aa81570b02 0x65c2c440db89de 0x4f62c38171030e) (w 0x36c0eb87090b0d 0x149c277813d0a16 0x36e29f85270f4a 0x1e4a09ec23f0f51)) (q (w 0x16042c684210bda 0x1a820aac5270f4a 0x90c09e81578722 0x149a09ec3b90c4a) (w 0x36c09e84ef0856 0x142c3d38155031a 0x16042c484250bde 0x6fa06dc5270f4a))) (q (q (w 0x364202413d8106 0x36407283f1067e 0x19642c440e587e2 0x6161e4858a82ab) (w 0x19fa0c3c05f0be1 0x10a40aa418d8622 0x46429f858109de 0x7820aac53f0b02)) (q (w 0xd7a0ebc1c7039a 0x13262b5842b80be 0x14fa1dfc3bf0e81 0x7f43d045558f3e) (w 0x1e822c1c0db02aa 0x5542c1825d033e 0x162e0f782568b07 0x19e61f683ef0b29)))) (q (q (q (w 0x17223cfc3eb0b31 0x166a3d2c3cb079e 0x9423d3c5cd067e 0x1012128c22902f2) (w 0xbec080440587de 0xfbc3cf42fb86da 0x1e7e36985ba87df 0x16723d4c74d06d5)) (q (w 0xca3d7c5cb07ea 0xb1423642998532 0x1eba396c72d08c2 0x10642d143ef87de) (w 0xcfc163856c8f5f 0x4da3d8c36906da 0xcca09bc151001a 0x5ac3af42f785ee))) (q (q (w 0x3823d9c3b90c4a 0x16f2070c011001a 0x1e123dac3f507f2 0x1d223dbc239046a) (w 0xb5417182a500ba 0xa4419983350dea 0x34c1a0836b06d2 0x157c268805d87ea)) (q (w 0xb562de84ab0b56 0x3f2268c1ef0bc1 0x168217bc36905ee 0x16cc391455f87f2) (w 0x15b41fc85748b57 0x6560ca863e8bc3 0x34391c13503c1 0xcfc2cb4749800e)))))) (q (q (q (q (q (w 0xcfc23247b98b8e 0x1bd424e47bb88e2 0x165a3dec5410e3a 0x8a23dfc4ad01a6) (w 0x18f23e0c063026e 0x1bd42cd47bf8f7e 0x1e0a3e1c05f0962 0xff417b47c5858e)) (q (w 0xf3c25747c781b2 0x1f261f8859c895f 0x10523e5c1590e81 0x10ac2c847cd8bce) (w 0xf3425847cf8ade 0xa9419a47d18932 0x1662152c33d06d6 0xfce3da859507e6))) (q (q (w 0x166600380110f11 0x1c8a3a4c0630e91 0xff43e441398272 0x7660ec818a8e47) (w 0x1bf23c4c3c90af1 0x6c43ab46fd8406 0x108c26841f983f2 0x138e0b884e289a3)) (q (w 0x1b8a3dac3fd0b21 0x6142c646e3857e 0xeec1f241858f4a 0xfe42e0458d841a) (w 0x16ea33cc6790b3a 0x13ec286464d8c9a 0x15d41cd857689f7 0x141e283858e8f4b)))) (q (q (q (w 0x10fa3e4c3410da5 0x10fe00680070022 0x1f4e10a839107c5 0x1f561248247097d) (w 0x10ea257c4af0945 0x1f5e00680070022 0x10523ecc3f90a81 0xe941f147db8c42)) (q (w 0x1f7e086849c8fbb 0x197a34ac1710d29 0xf4421847e18682 0x1974003800d0022) (w 0x1976086849a8863 0x1f8e25f83fb089d 0xfdc29a83fb0b79 0x16f63f0849887ef))) (q (q (w 0xb7a335c29f0cd5 0x1dda3f2c0630022 0x15b4252805f021a 0x1d7a3f4c5290fcf) (w 0x112a3f5c243047e 0x82410786eb079a 0x166c1e6850c8dd7 0x1fbe1c887ea8fdb)) (q (w 0x1fc6086811708a5 0x1fce121823f0895 0x1fd62df83f90b35 0xeb23fbc06305bd) (w 0x1b442cd47f983a6 0x14dc2df85cd0962 0x1fee37a87e88da3 0x1ff61fd83ed0a71))))) (q (q (q (q (w 0x1ffe212841b0b8d 0x200629981710b75 0x15bc23380570be1 0x138e27184be9007) (w 0x443a44805889e 0x1abc3ab474982a2 0x17c29246af814a 0x1c163828532900f)) (q (w 0x128c3b4c7690ad5 0x202605285890b1e 0x202e2bb819908c1 0x1802406c18f0be1) (w 0x1fec24d46018e46 0x12fc1f884e08e47 0x140c1e685368ff7 0x1e763ce858e901f))) (q (q (w 0x15ea084c109094d 0x191c29348118796 0x115622a84aa8c8f 0xbde3e3878705ed) (w 0x204e08c811308f9 0x1204242842b08f5 0x12141fe847a902b 0x145c1e685c4902f)) (q (w 0x443af87f69033 0x1c9600887248fef 0x206e089810d08e5 0x3f23ebc5b10fad) (w 0x191c31e471f8e3e 0x15ac36b85888c8f 0x1204190857a903b 0x1efe33f87be903f)))) (q (q (q (w 0x1c9236cc3f90db1 0xc8429b47258b26 0x1cc440f88150856 0x11bc1908450902b) (w 0xda41b5881f058e 0x11cc09184529043 0xc842e6411f823e 0x201c39141238926)) (q (w 0x1c8e1a484b088a7 0x201e25083490af9 0xdb41b4833f0e99 0x1eec1aa87b88e9b) (w 0xcfc091435586d2 0x1c8c2e641239042 0x48e091874c8e47 0x1d360cf812b0d65))) (q (q (w 0x13b23dcc12b04b9 0x51c0af81670dc2 0x1b4c2cb415f83fa 0x207c16285d69047) (w 0x11422ebc36906d6 0x15aa412c1170226 0x47425048119022 0x105c2d548278902)) (q (w 0x123408e84ac8b57 0x20ae0eb87409053 0x101e2be87a5080d 0x14f23d2c6d30a91) (w 0x1ff4384482d8856 0x20be38380628ffb 0x20c6120823d0e49 0x1f1e2cb87c70a65))))))) (q (q (q (q (q (q (w 0x1494419c61b0ad9 0x44c04a88358e2a 0x20e60318624906f 0x1c7a41dc3910ef5) (w 0x20f6122871f8e2a 0x18ca41fc61b0a61 0x44c420c369045e 0x20dc1188837062a)) (q (w 0xb143d086e4862b 0xeca372c56b0b12 0x20de32487a18712 0xc3a3eec37b0fb9) (w 0xe32421c1e70716 0x1e840f04845860a 0xe1c349832e8f43 0x774187830b050e))) (q (q (w 0x162418b86d68d27 0x6642f846d78ad6 0x160a424c053108f 0x51c12745838256) (w 0x1324293484b828a 0xcfc36944c98afe 0x6740bf806a909b 0x4be120812e80d7)) (q (w 0x1cda0bfc6330bad 0x78c32482e50706 0xe0c0f3484f8402 0x1cf435683e30606) (w 0x1cda181c201109e 0xf7442246c58d8a 0x77c3ee83ab0d8a 0x80418188430f42)))) (q (q (q (w 0x167439887b08607 0x48e41081230f76 0x36435c43dd8256 0x18cc22987e90d73) (w 0x1c6a229c6010226 0x1b160f083890ff2 0x138425f833f0d71 0x1ae612086010e4a)) (q (w 0xb4c22986c50362 0x44c18a84c90606 0x1b140fb86b88d8b 0x1912229c2d308a6) (w 0x6c4031817f07ba 0x132418180b10f42 0x114c3168113062a 0xf1c177830882ff))) (q (q (w 0x1a4c39483af070e 0xc0c058817f03ee 0x114c08983150992 0x44c058812282ff) (w 0xf8c1bf83b08247 0x4be09781a285df 0x44c0d1c0911069 0x5640d181e68607)) (q (w 0x1cf41f141a383fa 0x67c3dc884a8763 0x44c0d1817e878f 0x68e089861a82ff) (w 0xf76120823d0ea5 0x20da229c1590d19 0x1d7a264c1b9109e 0x1324346c71b045a))))) (q (q (q (q (w 0x4ea264c1b90456 0x1322349c0a70152 0x5fe0bf81b908a6 0xd6e293835b0afd) (w 0x1334263884d0875 0x44c38f443b8ad2 0x1dbc100863107ba 0x192418a811306b6)) (q (w 0x24432480250402 0x1ec0e381c286b7 0x112a1adc17f06b6 0x1c7a225c4e10b56) (w 0x131e089844b0482 0x15ca264c24107ad 0xf7438f44cd8e2a 0x44c37280a7099a))) (q (q (w 0x7840128091062a 0x940fb84c6804b 0x961ad809102fe 0x1ec0ef81d70385) (w 0x13b2012c17f004a 0xe0c03dc2010396 0x48c0e5c20103ce 0x1aa091c17f004a)) (q (w 0x9fc13d8063059a 0xc2c32d8287065e 0x2c0418065061e 0x170a035c1e30386) (w 0x201a1adc5c7082e 0xdb61b4836d058a 0x1c8a263c1f70e9d 0xd6e1b4836d06b6)))) (q (q (q (w 0x79c0ae84c700d5 0x5fc01281cb0dae 0xdb60588113062a 0x175c1ad83210e45) (w 0xdb40fb844b0482 0x2c408980250396 0x1712012c12302fe 0x14dc23785bf1092)) (q (w 0x72e0a387ca8247 0x5fc012835b83fa 0xdb61168760804b 0x804115838309d9) (w 0xf242e2444b83ce 0x13363c4857a898f 0x13b608988410049 0x1cfc2bf884d0b11))) (q (q (w 0xe1427245698b1e 0x1d8400686490782 0x8041f287370c62 0x1b7c053843b045a) (w 0x80422583110ad2 0x1c540488610814f 0x171440f805f058a 0x44c05880a7062e)) (q (w 0xc84188802502fe 0x15ea053c31509da 0x139c3b880910e2a 0x7f40a481450622) (w 0x942768321014e 0x9141a840258226 0x1d8a053c27d0c16 0x5fe0068151000e)))))) (q (q (q (q (q (w 0xdec0f382e50755 0xee43bd84370706 0xf06048883c862f 0x10ee2c4867f0ad5) (w 0xcbc13c824300c5 0xe2421d830d077a 0x79c0d881590716 0xc5e18b83c103c6)) (q (w 0x1efa1c5c1131039 0x7f41218773048a 0x44c058831703ee 0x15ea18bc025062a) (w 0xa4c19743bd8f86 0x79a149c30b061e 0x10dc40a432f8bea 0x80440a43c18622))) (q (q (w 0x2c418b83c10877 0xefa18bc0250226 0xefe39b83e50706 0xe2c42183830761) (w 0xc0c0f381e3062a 0x20c11f81c28763 0x18c035812e8783 0x72c149827f047e)) (q (w 0xf040f3815d03c6 0xc5c05881e30762 0xc54012838b0606 0x1dcc33f87d680d7) (w 0x7dc0fe812f8486 0x1ae012811300d6 0x72c3f98311077d 0x44c058843b0642)))) (q (q (q (w 0x8c418b802500d6 0x9042274025804a 0x4d4324406b847a 0x18c00382938022) (w 0x8f4120800d02a2 0xbbc04e86a88607 0x6c41dd81d703c6 0xa32177c1f908ae)) (q (w 0xe34146c027060a 0x79c32483e3074a 0xc160ac84e70722 0x122418ac23d1035) (w 0xc0c177824e862f 0x41412e817b062e 0x1382177c3050c62 0x8f412088310cde))) (q (q (w 0x1e3c22843058e66 0x5640f38091078e 0x9740cf8354862f 0x51418b824f0252) (w 0x51e0128305028e 0x1fc4234823d0b31 0x1fec2714305822e 0x5ec0c7823d00d6)) (q (w 0x1c2a035c10504ba 0x126c0eb831782e2 0x1ff2190c24f0956 0x784235845b034a) (w 0xc840358159033e 0x45c12e818f02f6 0x1ae0a38105021a 0x12fc227818f062d))))) (q (q (q (q (w 0x8f4120825d0e82 0x194c2e541478252 0x90411e8488862f 0x124c245874508e6) (w 0x18c4181432188f6 0xd561e4870e8607 0x32214ac0a50529 0x3260e180330392)) (q (w 0xc2c06382eb00ed 0x14a203bc0a50eae 0x1f1c2ca84651092 0xc0c300863305ee) (w 0xbbc035831109ce 0x212429341c3804a 0x7262c4858708c6 0x722175c0a5065d))) (q (q (w 0x139c19082eb0386 0x70e0358311004a 0x4b4377819d049d 0xc8418184570386) (w 0x94035831109ce 0x74c1c187408387 0x1ac188873707ca 0x212422841c38386)) (q (w 0x93e23d848d0916 0xa1c09480330d5d 0xc3416c8159052a 0x29436f830b03ce) (w 0x48c189824f0392 0xf1c19040338622 0x9403581c30066 0x63c0cf8804852b)))) (q (q (q (w 0x4b4300823d04ba 0x1d1429342eb8482 0xc4c2c384a30b1e 0xbac03bc0770da2) (w 0x940198295025a 0xce0e1806b0622 0xc2c14380830191 0x2943ab86df061a)) (q (w 0x48c12783130392 0x123a064c1cb0622 0x124c246849106aa 0x72c0a3412388f6) (w 0x324091812d00ee 0x1ac18881c30066 0x5640314033804a 0x2943ab81f903ce))) (q (q (w 0x1de19586f280d7 0x7f40fb82410911 0x326012803303fe 0x11cc06886350915) (w 0x7fc23d84930192 0x914019c0250066 0x206c31e84808193 0x11ec064847301a2)) (q (w 0xcac1364123804a 0x10dc1dc837b065a 0xef40a3c1ff0ef6 0x3240a384b1021a) (w 0x20420a3c0330246 0xc4409741c38c8e 0x7e40f381590bea 0x3240e181ff014a))))))))) (q (q (q (q (q (q (q (q (w 0xf2c1ea80330246 0x1ac251412f828e 0x41408686450952 0x7fc06483cb025e) (w 0x1ae3e681470246 0x8fc097c19f087d 0x1fc412e86450952 0xbea0a3c105021a)) (q (w 0x170c2bc805f058a 0x186c25241c3879e 0xb542ca41c98cc2 0x24422682228397) (w 0x1ddc0e4817101f6 0x14d402e852881f7 0x12f429685210936 0x3241fb81cb01f6))) (q (q (w 0x51c035812303fe 0x48c0ff80c90066 0x100202ec22f0067 0x11cc1a483690dda) (w 0xfb4246839b00ba 0x80401284930916 0x13e202ec0250922 0x8b411587a1001a)) (q (w 0x5640dc81e30e0e 0x1da42c4406b8dc2 0x8bc25781c30b1e 0x10540ff80770066) (w 0x5141b6407787de 0x294064c7570ee2 0xcc0ff8707030a 0x1ac1f78077082a)))) (q (q (q (w 0x176019805d03fe 0x10fa035c22f1035 0x1bbc115822d02be 0x1de0ff822f0c62) (w 0x1ac03b822f0961 0xcc02e8105021a 0x8b4229848880bb 0x123a03bc1b90456)) (q (w 0x11cc1a480770746 0x124c02e8033045e 0xe2438d4025804a 0x1de0dc86e10456) (w 0x6142d988090191 0x1dc11783c90796 0xfbc20a83d503fe 0xf5401281ff00ee))) (q (q (w 0x19c202ec03300ba 0x12a421f4077825a 0x17411787f08193 0x8b409740fb8066) (w 0x8bc254825d0456 0x17408280fb021a 0x96019802503fe 0x9601282310065)) (q (w 0x60a019c42d0b2d 0x1761cf839d055a 0x1f5207dc2130dd5 0x160c0aa41238476) (w 0x51e1ae86ce825f 0xb2a0b8c3590639 0x7343a7418386ae 0x70e1fd8708830b))))) (q (q (q (q (w 0x19920e5c3f90d29 0xd8c38a41f986ae 0x88e1ae82bc83ff 0x5c2072c35701c9) (w 0xd7436c41718842 0x7e608681f8849f 0x1cea072c41b01c9 0xff42324295833e)) (q (w 0x3414942bd88b6 0x57c0a8882f000e 0x80431883d50456 0x90c3c2415182f6) (w 0xa4e20b85a482bf 0x4263f8810908cd 0x1a62165c107094d 0x1b2a16ac26504e6))) (q (q (w 0x942d342eb8506 0x9414942ef8032 0xa4e1f78019062e 0x6e4229822b0d19) (w 0x14ac3a285a085ef 0xbdc00c8025094e 0x6401285a90526 0x1dcc0c384be85f7)) (q (w 0xbdc1494187889e 0xbde2e985a08527 0x14ac2d184670b9e 0x6401282fb0256) (w 0x211c23843038526 0x1682189c5c10a72 0x63c18bc52b1006 0xa0218ec01904ba)))) (q (q (q (w 0x9418b432189fe 0x1eb423243178032 0x1c14405819908d6 0x1c441898019062e) (w 0x9043eb43138032 0xc740fb81fd0626 0x61a0fec019004a 0x90412e823d031e)) (q (w 0x1dcc3d68724830f 0x12fc3eb84e1089e 0xa54120818703ee 0xa4c00c830303fa) (w 0x7fa0c3c2ef05f6 0x158c34d41f78122 0xa4e118818683fb 0x93a177c7b50a55))) (q (q (w 0x4143e7424f81aa 0xa4c00c80250a56 0x173c14a815e8527 0x15bc02f85f1047e) (w 0x942d185a10a56 0x61c14982310032 0x61e04881c882bf 0xb52149c2f70a55)) (q (w 0x11ea16ac26f04d2 0x13aa17bc51f024a 0x1f642a342fb814a 0xc4e28082288607) (w 0xc5e20a83d90dd1 0xc7604381270185 0xcca196c3fd0a81 0xbec23a432f8d7e)))))) (q (q (q (q (q (w 0x50c058821885f7 0xb5417d8139027e 0xcb428f40b185ea 0x50e08c87de8273) (w 0x14f210cc1190a79 0xb562a385410aba 0x4e217dc1190981 0x36424b41398232)) (q (w 0xcce041868e865b 0x1d42058c0b10bfd 0x4642a2407f80fe 0xd563ad876c8693) (w 0xd5e0dd82dd0765 0xd6613482650611 0xdc409d86930d81 0x15e02b884686bb))) (q (q (w 0xf940b586410759 0x52410b863086c7 0x4c37f436d829e 0x14521c1c26b04d2) (w 0xaa4150438b879a 0xce01985948553 0x7e011801f0619 0x1672011c5ef0391)) (q (w 0x7262e0857d0efe 0x1a1a0c3c1870615 0xf3424f439d8bde 0xef62f787da8763) (w 0xefe28786bd0b4d 0xf062d0877d08bd 0x43e412810f090d 0x15ba182c3050f09)))) (q (q (q (w 0x4642a342198432 0x15021ecc5a1078f 0x180c20343e38232 0xfde1e0859087df) (w 0x11f2200c10b0949 0x11ca21dc49d020e 0x17bc387443f8222 0x113638085408897)) (q (w 0xf62228c5ef06d1 0x114e01984510efe 0x165a1c5c38b0b7d 0x1b1c25544578efe) (w 0x11ce2f7872a88d3 0x153223ac621093d 0x14f42a1845d0f8a 0xf6c33b447b8bde))) (q (q (w 0x16421edc5ef06d2 0x1dfc2d0449787c6 0x12f61b781fc895f 0xc8223fc47f0f09) (w 0x17bc32a43218c5a 0x138e3bf838a8983 0xcc19c80e507ed 0x112c22b40338672)) (q (w 0x139616e81be88af 0x15bc24081130bad 0x93c25644eb8bde 0x18402344ed8b76) (w 0xaac158801a89f3 0xf841be83aa8037 0x68e04981a289ff 0xeac1d6820b09c9))))) (q (q (q (q (w 0xc22105c6ad07ca 0x17bc19844e589fe 0x16a42e0829f0663 0x167410d86010672) (w 0xce019857d0b8e 0x13fe3a5823d09c1 0x13fa280c5ef06d5 0x42c21f44ff8482)) (q (w 0x14863068414887f 0x86c3008339080d 0x114c1fb44078c06 0x180c1888339080e) (w 0x1a0c24044078066 0x204c1b444538a7a 0x17bc0af86228a4f 0xa7c19c845e8a5b))) (q (q (w 0x164429ac56f0b42 0x57c306868a8a8b 0x17bc20385450836 0x10d422b85ba8abb) (w 0x106c0af855d09c6 0x86c30084070a8a 0x165a22bc5ef0672 0x115c2b687ed086a)) (q (w 0x151420d860102be 0x115e2f7821b080e 0xc4419c869d0901 0x145a271c5ef0836) (w 0x106c342848d0346 0x9400c41a38bde 0xc4419c84e30346 0x17bc19585450836)))) (q (q (q (w 0x68c34e84848347 0x151420d84570656 0x101c01983110672 0xb142cb40338bde) (w 0xce40e441a38ada 0x127c23440338066 0xb4c0c341c98bde 0x17920c3c5ef0392)) (q (w 0x1cc41b441c98512 0x129a203c5ef0b22 0x1f24311424f849e 0x19d222bc8190fa2) (w 0x17bc2d084a70efa 0x1006200854088d3 0x138e40c86d30c45 0x129a226c44d080d))) (q (q (w 0x50c2a2c5a10cbe 0x2941964187830e 0x10540fa860d0902 0x18ac2b7853d0af6) (w 0x17bc2eb41f58bde 0x115c25785ef065e 0x61c06c821b0bce 0x42c25341878c56)) (q (w 0x7d20a1c1430a86 0x50c10d85e7030e 0x7d64118590830f 0xce40a181870ada) (w 0x86c2f3839c830f 0xcb41698320865b 0xcc1a5834d0672 0xf8c3694187830e))))))) (q (q (q (q (q (q (w 0xc862b685910b2e 0x19820c3c339030e 0x15c4250826300ea 0xad43bb42638bde) (w 0xa9414882e304c6 0xcb419a836b06d2 0x36410d85e70782 0x17bc07e42638bde)) (q (w 0x21c04f80c4865f 0x150409084a48697 0x1644127856e873b 0x13e40a0424f8b42) (w 0x4c410b86df0036 0x1dd435a401b8562 0x18941be830d0122 0x5e400d82070bee))) (q (q (w 0xd440e6824b02f6 0x5ac27282dd05ce 0xf8421b824f0552 0x61c07183390772) (w 0x6e0a1821b0066 0x1e5400d838f006d 0xcc0c383b907c2 0x109421485488037)) (q (w 0x61e2f787e681c7 0xfdc0c383a104c5 0xebc04f81be830f 0xbc2fe42178616) (w 0x6fc04783ad0fd6 0x206c10b82dd05ce 0xfdc0c381050212 0x57c10d833905ea)))) (q (q (q (w 0x8fc31480190bde 0x23e2f780330036 0x61e2cd841f0b2d 0x6c0198245011d) (w 0x1f84306408f834e 0x6fe311838b0fa2 0x82a10bc093065d 0x23c1dc816b0fd6)) (q (w 0x6e019821b0036 0xce4234814306d1 0x17bc00d862b0622 0x16442ec844c811f) (w 0x13dc252420b8b26 0xce404785410b22 0x23e2f7801b0622 0x15bc00c81110855))) (q (q (w 0x150c2ec85ef090e 0x23c1a6801b0b3e 0x18ac229424b8066 0x4641b4424f8bde) (w 0x17bc315833904c7 0xa7c38e830686fb 0x641be85470a92 0x17bc1888339049e)) (q (w 0x17641a48368849f 0x6c1888339049e 0xcc047834d0c56 0xd3410585ef0496) (w 0xcc19c862b011e 0x10d4256408f8036 0xff41b4810d0942 0x18a40af81bf0bde))))) (q (q (q (q (w 0x6c18883390bde 0x23c1228535011e 0xce4278408f8066 0x166c2c884210622) (w 0x17bc00d808f094a 0x10840898406837f 0x1764242859b0b22 0x164c19c81bf069a)) (q (w 0x23e04780330036 0x6fe2f7882706d1 0xda41b382c51051 0x15da0dfc5ef037e) (w 0x11a40df842509da 0x23c19583110672 0x18141b441bf8036 0xce418884a5023a))) (q (q (w 0x6fc19584850b22 0x4762f7801b011e 0x90c39282111075 0x23c0df811d047e) (w 0x135c2d6411d8066 0xdc2c985730c5a 0x86c19c85e7023a 0x6c04783270066)) (q (w 0x67c359401b8bde 0x9c4139834e8067 0x23c1dc8698811f 0x99413983830756) (w 0x6c135826f04d2 0x108c2a7401b8436 0x10ea08ec41d0b9a 0x159429941bf887e)))) (q (q (q (w 0x82e29285310a72 0x92e388819b0311 0x14c429287590a51 0x7f2127c01b0936) (w 0x85a0fec309070e 0x11dc2504217820e 0x66c31f845c84cb 0xc9e3cc872e84df)) (q (w 0x127a1bec5ef0ccd 0x15bc1c1c5a10c46 0xebe1ed857a871f 0xdf431d829f0715) (w 0x11bc1d884588783 0xe3c1d783c108d6 0x17bc1df43af88f6 0x180c1d787a8877f))) (q (q (w 0x17bc07f43af8bde 0x14f4239845c81ff 0x14c41d885028783 0xf860de84dc87b7) (w 0x6a21fbc5ef0a41 0x14aa203c15d0152 0xfda20ec51f0232 0xb9414743f7823a)) (q (w 0xb4c25e8564851f 0x14c429c85330982 0x198a214c3390a4a 0x37409d41a7834e) (w 0x4541d7838e8877 0x8a434f81a1023a 0xac4076823701de 0xb9c1d4834f0556)))))) (q (q (q (q (q (w 0x19e4214833903fa 0x151a0fec01b06a6 0x10521c7c11d08ea 0xe0c1c7811909c6) (w 0x98c1c743af87ee 0x7f418883f70706 0x17bc33c811d0672 0xec125801883fb)) (q (w 0x1d7c223816902de 0x3bc1ae86e10c86 0xe240768233046e 0x10a40fe8407070e) (w 0x7f62f7801b06a6 0x69c2f7811d075d 0x6c19c842903fa 0x15942d1411d8cf2))) (q (q (w 0x3320d3c5a90b42 0x1aaa0fec215005e 0x15dc2848481024a 0x10ea131c56f0a7a) (w 0x2c26e438381be 0x92a193c72f064e 0xaac0b780410342 0xea409d834f0452)) (q (w 0x82c19382dd05ce 0x17bc1b780190036 0x66c38883128277 0xf9c06683a5005e) (w 0xe4400c813b042a 0x17bc1b7801b0416 0x7ec0ac81e08277 0x82c09d824b8372)))) (q (q (q (w 0x149a09dc01b06de 0xcac13181a70bde 0x3b4301813b0622 0x6407780f301ea) (w 0x8dc119875f0496 0x6c1a9836f0416 0x4ee2f7811d0672 0x66c08a82590781)) (q (w 0x1a0436a85d10342 0xfbc26e81a70752 0x3bc00c813b0006 0x82c07680f5046e) (w 0x6c19c836f06e6 0x17bc1a986030cf2 0xbdc195833081eb 0x14cc295829f0da6))) (q (q (w 0xfba09dc5250a62 0xe9c1b1419b8672 0x10b423841a78e5e 0x6540d0846d08d6) (w 0x1820cac16f0082 0x8a402381a703fa 0x65413741a78016 0x69c0b780410342)) (q (w 0x6436483e1001a 0x32020c2370bde 0x1b2402083e10df6 0xe441c64041846e) (w 0xc14580070dee 0x3cc11b80ef0082 0xaac13e819b01da 0xce409d86c90562))))) (q (q (q (q (w 0x4442f787168083 0x642938543090e 0xfbc19583110c06 0x1942077c5ef0cf2) (w 0x10407781b9051e 0x3d42b1834f0276 0xd4c00d8339023a 0xce419082a90cf2)) (q (w 0x14e421685328083 0x1cb428040ef8a62 0xce411780ee81e7 0x1061a9801b0082) (w 0x3be17382f10f2d 0x16a207ac1250da5 0x1cd208ec7ff0f5e 0xb9c17880f902d6))) (q (q (w 0xdc19184b481f3 0x1f8424d4125869a 0x4ee29285310a52 0x14ac29b842107b5) (w 0x65600d85250a52 0xee4092801b0275 0x14ac2978041032a 0x17c07f413b8036)) (q (w 0x66e2f78668832b 0xa4418c80970ba9 0x1e0c1b480fd054a 0x15ec25080d30bde) (w 0x15bc2f085710ada 0xb1432f84ac81fb 0x15143cf85ef06d6 0x7d20d3c62b0286)))) (q (q (q (w 0x50c07e81a70286 0x18ac1d0833905ea 0x14342de850e81fb 0x3f607e85090a2a) (w 0x69e25581210a8d 0x7fa0fac7a50a79 0x7dc18641fd8126 0x8a608c85a68417)) (q (w 0x4ea125c1190a1d 0x3f602080fd0476 0x9be24583f90909 0x10409d823101f9) (w 0xa3e14f837c81fb 0x16842d1866b08cd 0xbb407c42a98b22 0x38c08f80f281f3))) (q (q (w 0x98c079c0710552 0xe443bd844702d2 0x662f781310032 0x1f5c3b980f50911) (w 0x8e411a87270f6e 0x8e415582b10032 0x4ec19c80f906a2 0x20e200cc04101fa)) (q (w 0x83411c80f58ebe 0xcac3ca843702d6 0x3f41dc813b0032 0x10409d82310082) (w 0x66020813b0476 0xcc419482f70da5 0x14c414f852b0a66 0x14942f3824f006e)))))))) (q (q (q (q (q (q (q (w 0x6c19c852f0a52 0x17bc08040f98082 0x3cc31584ea81fb 0x58c0b482030262) (w 0x8e43aa800d0dc2 0x101c058840b046a 0x6e4020833905ea 0xd4415882ab04fa)) (q (w 0x2c600c80f901de 0x2c1ab838706b9 0x8ec00c80b1000a 0xcba058c04101f2) (w 0x108429540ef837e 0x2c42f7853702be 0x2c4118801b0032 0x49412740b18082))) (q (q (w 0x14bc02080b10772 0xb940f140f38036 0x1e5c11c81fb086e 0x3cc1dc870d0372) (w 0x6602080190162 0x14ec21183b10ac1 0x3c00986510976 0x159c13582690012)) (q (w 0x9cc11783508083 0xeac1dc804104e2 0x15642a98523011e 0x6c00c826b04d2) (w 0xf341e885c88033 0x1062f781028037 0xd9a047c5ef0669 0x17bc18040b18bde)))) (q (q (q (w 0x3e62f7833681e7 0xaea080c5ef0571 0x17bc15b41038bde 0x4962f78416823f) (w 0x1b1a098c5ef0d75 0x17bc353413b8bde 0x6fe2f786cc82d3 0x10120fdc5ef09ed)) (q (w 0x17bc152420d8bde 0x962f78024849f 0xb520afc5ef02bd 0x17bc18b42638bde) (w 0x9c621285c284d7 0x3fa139c0d3065d 0x1e04079427d81a2 0x6c60d8882e81e7))) (q (q (w 0x9b613683bb0fc9 0xa96197861b0f0d 0x1f02029c05308c5 0x74c21840e181c2) (w 0x130c10983e50c8a 0x6c3c8832b03aa 0x17c2ee85a48553 0xfa41c0830d0122)) (q (w 0x13f43c8832b0af2 0x16cc154854b0036 0x1ba408c85a48563 0xaa42a584fd0b86) (w 0xaa615881eb0b66 0x1bc41f4879b0a95 0x170c00d87910656 0xac627e82a9020a))))) (q (q (q (q (w 0xade0cb81d90dd1 0x41415883810415 0xcac2bc84fd0552 0x40a00dc01b0f22) (w 0x12407b420b85d6 0xc6c18f84408553 0x96e208825a8563 0x3f210bc0d3042d)) (q (w 0x17c2f442b98226 0x15e42d282b90577 0x6e00d848f0126 0x152a15cc6590bd1) (w 0x14642088025032e 0x40a16ac5a50036 0x104412c42e780be 0x1044012854b0232))) (q (q (w 0x6e00d85190b4a 0x2b6001800b0159 0x6e16a801b09f9 0x170a135c26b0bb5) (w 0x33200dc4fd0036 0x10216ac0f70ba2 0x174403842eb81b2 0x106c33e42ed818a)) (q (w 0x107c3c942f18622 0xc0602f804085ef 0x13c07b80bf00e1 0xc5e02f878a8627) (w 0x83203cc1b700f1 0x8140f1420d8686 0xc7e1fa87928637 0x3e2190c1950bd1)))) (q (q (q (w 0x109c2a14323853e 0x155a071c0e30b46 0x4442a1432786b2 0x38c3c943319026) (w 0x8c1528528866b 0xa9617f832e8047 0x10602082fd0f15 0x128c10781070905)) (q (w 0x128c086858085fb 0xbfe115812f825e 0x67c12e822f05f9 0x4bc11682ff0996) (w 0x1602097c555020a 0x4be0978463022e 0x21c07b42fd84b2 0x161c1e9851485ff))) (q (q (w 0x15ac0ec825a866f 0x7662f4850b025e 0x1ac212dc78103fd 0x16242b58581025e) (w 0x15aa1a1c4110622 0x1bc43c0812f03fe 0x76429f85e90686 0x8b426543438bda)) (q (w 0x17c0c4434d8456 0xd0c1c8834c869f 0x76429f80db0bda 0x1acc096825a83b3) (w 0x6642b5853f08c6 0x4bc2f48589032e 0x6662f681d9031e 0x16240cb834d0a7d)))))) (q (q (q (q (q (w 0x36c0ec81990bd2 0x7661f687928333 0xd320ccc1990f25 0x9ca12dc0db033e) (w 0x8bc09684a30f02 0x4bc06d825b04ba 0x9ce09786e884b7 0x8bc25186f50afd)) (q (w 0x13bc02980db025e 0x14c12d857e80a7 0x65c07182fc80a7 0x14e27780530a7e) (w 0x14c0f5827309dd 0x14c118853e80a7 0x36e3ce805381b6 0x14c2c784190331))) (q (q (w 0x7bc32b405381b6 0x14e029858881b7 0x1d417180390879 0x5c127813b08be) (w 0xa44068832f01fe 0xcd201cc50108a2 0x1914071407584a6 0x8d411c87d68277)) (q (w 0x57e314815e8333 0x1e4a127c10b065d 0x54412e425b87a2 0x49c16841518402) (w 0xa46096807084e7 0xb462d483070af9 0x1e4a171c2fb0ab5 0x4140ff42fd87e6)))) (q (q (q (w 0xcc61988486860f 0xf3c00d43439026 0x8c408e8024869b 0x12b40fc859686a3) (w 0x19643de43538b46 0x474048814306a6 0xc1c2b743538bd2 0x2441a9835102a2)) (q (w 0x7e42b643078bd2 0x50c0ff84a10ade 0x17a404883070462 0x8ec1e2876a83f3) (w 0x89c31881af03f2 0x6be0dc81dd044a 0x50c08a80df0551 0xd242cf41dd820a))) (q (q (w 0x1cb416485a283f3 0x4140338114844b 0x5461188150844f 0xf5410087070e91) (w 0x119c2e787788593 0x34c1528476860f 0xa9632c84ac81a7 0x1d721a4c82d0bd1)) (q (w 0x8cc3934351840a 0xd2428f8351046e 0xf4c2a6849d0a0a 0xd2606983cb069a) (w 0x38c11b82a50bd1 0x1422152c34901a6 0x145a1a8c50f109a 0xd4e1e985e90cb2))))) (q (q (q (q (w 0xccc2f9831b04d9 0xb7c174837900fa 0x1f60dc86630ca2 0x4dc0cb82330959) (w 0x1fda136c15904b2 0x6a40eb80ad0406 0x1374321826d0dc2 0xd340dc85e905ea)) (q (w 0xba637386e084db 0x61434b82e507cd 0x1fdc25881cd03a6 0x5740ac837f0706) (w 0xf2c17a826d05d2 0xffc03e8373069a 0x4da03ec2f5069a 0xd4a0c2c161039a))) (q (q (w 0x34c07182a500fa 0xae4299407d8692 0x1f61a480e300fa 0xa5412e817b0ec9) (w 0x20ac0bd81b081a7 0x8041ea829504ba 0x942b741b18c92 0x10942b7426d8bd2)) (q (w 0x79a136c26d0aee 0x80432481af835e 0xa401381a8852b 0xa60bc8078804f) (w 0x185a127c24f0941 0x5e40c282a58ebe 0x7340b081b90c86 0x1e40148176830b)))) (q (q (q (w 0x6140f440298016 0x1fa03cc1b903c6 0xa40f480790712 0xe240f440298372) (w 0xc3416f407f8372 0xa411c835507be 0x7441bc8007004e 0x7a40f18161075a)) (q (w 0x9942be40278372 0x1d9406f82390ada 0x1e40148027026a 0xb4c13481e902c2) (w 0xeb40e883790ca2 0x9e0dc81e300fe 0x944067824f0a79 0x52c11c81b9046e))) (q (q (w 0x75a014c09104da 0x19b203fc1d30eaa 0x14f43b9819702b2 0x38c03f85e90aee) (w 0x9c01481b904da 0xa60d781e0804f 0x19e203fc40f0b15 0x8c433c4135846a)) (q (w 0x80c08d848a8297 0x12ac3ae840f03d6 0x8e411d8547089e 0x4d41f986790462) (w 0x9c08581fe826b 0x19e411d84a50a82 0x4d41fc85e90296 0x42e1f981e30122))))))) (q (q (q (q (q (q (w 0x103c2a0840104ad 0x86c30386790462 0x3be11880ee82ef 0x12cc2c7864f0925) (w 0x3be09a83ed01de 0x284077823b0cf1 0x190c06781770152 0x7ac09a83f907e6)) (q (w 0x4da050c0910216 0x46c2a040a9854a 0x8ec20784a504de 0x7ac09a83f90462) (w 0x7340bc80a90406 0x19e408583f30142 0x73411c87248143 0x42c0d481610cf2))) (q (q (w 0x4d41fc83f30142 0xfe40d340a18bce 0x157c2c840a9873a 0xf8c1fc83d881df) (w 0x8c408dc0ef0217 0xeaa09ac6790bce 0x104429641378772 0x5de13a81c882c3)) (q (w 0xc7a0bcc1510361 0x109c15c4185879e 0x6a60938312834f 0x9620d7c0e30779) (w 0x1be20d8c25301c6 0x8140f3838d051a 0x5da0e4c39102b2 0x824003417784f2)))) (q (q (q (w 0x52c2f341d1841e 0x8e411a875e8297 0x18941dc816b03c3 0x1fd42f3867907e6) (w 0x134c28d41e78622 0x7a60f382d30142 0x3ca102c39103c1 0x8143bd81e1042a)) (q (w 0xb4c0f381e90c4a 0x19e405083f30826 0x1fd2079c5e705ea 0x19e41f980f30bf6) (w 0x13ec09a807e81e7 0x3cc0a583030142 0x9bc19587b281e7 0xfcc0f781ed0fea))) (q (q (w 0x28427d80f300a6 0x8c418182350472 0x103c12b86790bce 0x179c1188303026a) (w 0x17c13e40f38cf2 0x6e42f34135820a 0x107c25640a18142 0x107c29b41e18962)) (q (w 0x1dec1ad41e78a66 0x7a60af82010722 0x7a40f6c2c902bd 0x472102c23f03d3) (w 0x9f429542158462 0x93e10a8105084a 0x54409d82050b51 0x10940af8201049e))))) (q (q (q (q (w 0x17c279424f8832 0x93e127842504da 0x9f2128c2bb04d9 0x93c2998251020a) (w 0x17a2127c11d0462 0x18240eb81530316 0x97409d818f040a 0x9b4074824f02a2)) (q (w 0x129a074c15f0402 0x3a4212811d048a 0x12b4122811c8277 0x7b2074c0e90276) (w 0x7a209dc22d0456 0x546118823f0486 0x15c233812b02f1 0x14ac10f84a70b42))) (q (q (w 0x9b43248295034a 0x942d485a302be 0x15e0a880e90bd2 0xc3c2c0834d0895) (w 0x6dc03d852b070a 0x16a42d181df0376 0x54407485e9004a 0x1ee0af82010666)) (q (w 0x41c253823d01a5 0x8041ea8707020a 0x17c18380fd02be 0x78c048809d090e) (w 0x54c0ae84cf00f6 0x17a401285a300ae 0x3a40af820104da 0x16a41f8852a80f7)))) (q (q (q (w 0x54c0c5826c813b 0x972069c0570bd2 0x9b4069818f026a 0x5641ee84a70a56) (w 0x1c1c03d800b0006 0x940af820107aa 0x4ec07480570bd2 0xa82012c05702b2)) (q (w 0xb2c2434057854e 0x24c286407b9036 0x1ac40940d3890a 0x3a61e6879280d7) (w 0x204a083c0d90645 0xcc209ac1050d66 0x4d608281350d66 0x39a09dc29b0bbd))) (q (q (w 0x1ce42ce4151807e 0x54e2be85c705a2 0x15320acc63b0ad9 0xd0401c415d8452) (w 0x57e37485a28073 0xc720bcc1810d21 0x17641a5418b813e 0x21604f8084836f)) (q (w 0x6ee2c983f90b59 0x8ec18180a900fd 0x6e427d86790462 0x1fd42f383f301e6) (w 0xfcc33c869100ff 0x5ac03f40a981de 0x8e403180a90812 0xfcc07981b50cf2)))))) (q (q (q (q (q (w 0x6407781bb0bce 0x13443fa406387e6 0x634031407f8c9a 0x42a031c0ef0bc2) (w 0x2a62f386790462 0x3bc05480630c99 0x2a611e810880c7 0x3be0aa802500a5)) (q (w 0x3ce2a482c50a79 0x11c2085c2c50a65 0x12ca0aac45b07e2 0xd120dac49b07e2) (w 0x75e22885db0586 0x73e06581cf0189 0x6ba0b5c3b902d5 0x10c15941af8606))) (q (q (w 0xa7c02080f883bf 0x3d2020c05f07f2 0x10dc0b58795039a 0x5b414c40f982f2) (w 0x28605083f282d7 0x5b60a4814d0fc5 0xfac25883c905ed 0x7a63f786a083c7)) (q (w 0x18ba0f6c33f0659 0xee409b83ad05ba 0x8f412080108403 0x5960b2825c840b) (w 0x169200dc01b05f9 0x40a00dc01b04e2 0x40e33f82c505f2 0x87e20f83cd03b1)))) (q (q (q (w 0x66e02a820b0335 0x47e08f8365011d 0x82e19d833d0c25 0x6a114c74d0911) (w 0x109428740e581ca 0x45c2d3424f8a2e 0x1094381425188de 0xc02129c5e91002)) (q (w 0x854071425981b2 0x55c3af421584a6 0x70404183b9026e 0x47411882430c5e) (w 0x71c07180250c52 0x55e1d9801a8107 0x70629984250a55 0x6c312837b0ef5))) (q (q (w 0x1e120d5c21d0356 0x6aa10ec7d7084a 0x93c0e0821d0422 0x20c10a8025081e) (w 0x47411f82430462 0x3540c3408381c6 0x20c0f381e10442 0x103c08e8231048a)) (q (w 0x1432041c21501c6 0x20c3c940d58d46 0x476041849e81c7 0x61e2be83ed0ae9) (w 0x3a20d5c08304b5 0xe841e140e98106 0x6f60de801a8383 0x9520f0c3a106e1))))) (q (q (q (q (w 0xe8417041e78106 0x85604185da8423 0x6a10ec3b90035 0xb7400d422185b2) (w 0x94e1d3801a849f 0x140212ac0830805 0x20c058425b8106 0x6e60dc801a8163)) (q (w 0x187a12bc08304ad 0x1a4400d42658742 0x4c6041813084d3 0x712136c3a10db5) (w 0x189400d41c58742 0x6fe04181be84df 0x6a138c6630035 0x1dec00d42758eba))) (q (q (w 0x9f61d084cc84f3 0x6a00cc0190035 0x20c0c2428d880e 0x4de09b801a830b) (w 0x6a14ac6270035 0x20c01c42998f46 0x76604181d88073 0xfca013c0270035)) (q (w 0x20c106429b8742 0x1e400d420d8036 0xa861d084b680f3 0x6a152c6190035) (w 0x3d400d417982f2 0xa9e04183be81eb 0x6a0ebc08303ad 0x20c13542018402)))) (q (q (q (w 0x3e607c801a8107 0x124a00dc58d0035 0x38a135c487092a 0x43425542b98536) (w 0xb261e782b88587 0x43428282450931 0x143a165c50f0496 0x143a168c4790226)) (q (w 0x45c28742d9821a 0xb6616c849885bb 0x1ada16ec2dd08b1 0xb6412585050e96) (w 0xb660bd824c8497 0x92e168824b05b9 0x14a168c5e701c5 0x4c17142dd86c2))) (q (q (w 0x6aa16fc009001e 0x4c0db42e18536 0x824107800c836f 0x133c08b801485c7) (w 0x9417082ca802b 0x4342c842cb8686 0xb1428b42e5894a 0xc4410a85090a1e)) (q (w 0x30a174c50f0496 0x1e9c2d3402d805a 0xce40fd84a885ef 0xa5413481230622) (w 0x524393837706ea 0x53c14d859f029a 0x16b41f685b907f6 0x12a409080da84d3)))))))))) (q (q (q (q (q (w 0x16e41fd859f0246 0x16d428985ad07da 0x9a40b682710e4e 0xdcc1bc829b029e) (w 0xcd406dc149029a 0x17a40e185ac8243 0x48e15281a50a5e 0x5b63ca832b06d9)) (q (w 0x81c2b982cb0da5 0xf2428985b50e0e 0xce42d8859f07a2 0x182c09180db066a) (w 0x167c3b3859281b7 0x52406d84e10b62 0x36e2d6814d029e 0xf9a091c2070bf1))) (q (q (w 0x1c9c1ba83790f36 0x16c40a6814f0292 0x16d42b981f9031a 0xde41b982710792) (w 0x36e2d880db0b3e 0xf342c2816d0b69 0x17a406d851307a6 0x9fc05340db8242)) (q (w 0x6ec07140a781b6 0x1e5416282f08243 0xf342da85730b26 0x138406d80250a26) (w 0x53c0a68149014e 0x29e2cf85b10242 0x3da06dc2fb099d 0xaa201ec03d008a)))) (q (q (q (w 0xbac3824121824e 0x52609480f6824f 0xf6082803d0285 0x11920a6c06301c5) (w 0x3520a7c45b065a 0x67c1eb40d58496 0xfc025824100ce 0x9041cf403f814e)) (q (w 0x12c07682b3048a 0x4a401f82cf008a 0xfe053800f0bb2 0x62405881270b21) (w 0x184388804702de 0xce418882250bd2 0x8bc0a4832904ce 0x29c00785d90096))) (q (q (w 0x1140cf8290808b 0xb5411e8241001a 0x2ec2ec804b007e 0x3c04880b7017a) (w 0xc0558129015e 0x33201fc0a7004a 0x4a40b2404582ca 0x9400180ab0172)) (q (w 0x2be05384c88097 0x2ba058c2110031 0x904171404b8096 0x2ac094804b019a) (w 0x29c01f80250006 0x1fb4147846e8097 0xf341c586230c1a 0x4040ac856e8173))))) (q (q (q (w 0x11c14e80b902a6 0x17a4388806102ea 0x9406a84e7044a 0x2bc12082450122) (w 0x12c078803f045e 0x12c05a80af00ee 0x12e01280030156 0x2bc07582e30089)) (q (w 0x12c05381290482 0x9400180ab007e 0x28c1ac8140807f 0x12e13d80b0808b) (w 0x1762030c0a70501 0x29c0084077814e 0x36053800c8023 0x1742003c0a7000d))) (q (w 0x29c01b40ab814e 0x2be0538266806f 0x382058c0a705d9 0x29c0bf40b5814e) (w 0x2f605381d08173 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413281),(12,14832820338),(13,1121515066619011186),(15,118761685377159),(17,102265050628118),(18,1581239),(19,102816619053134),(20,1121499123901980838),(22,55616823422429918951276679),(25,1121502421430042769),(26,4612167956919938048026),(27,1139532215182966941),(28,2474701588973169598122730388193309),(29,6494024117452704669832),(30,8117481728719608438817),(31,869281049879920779),(32,3948013107173992554522),(34,65289927138348528850583690),(37,995413729310515346),(41,14362787926),(43,1712331),(46,1135037408963862670),(48,116561924391106),(49,1761403),(53,102814538539041),(58,8188248129),(59,977399330331181209),(60,842273745968218226),(61,10470228001),(62,58033051563499017048899616),(63,9150139039051923447840),(65,302093943761077183414962348064),(66,64987511238522682488291475),(68,64383048328715367900954771),(71,549489738181591066),(78,138550948356192),(80,1499259),(83,229),(84,106115019964449),(85,121510599205058),(86,117657945956491),(87,121510599155912),(88,36723858606824665919647665611294736520),(90,842272097908883612),(92,98967590600871),(94,869296444452053127),(100,810742502202245148),(105,100065759412247),(109,864771402066083873),(113,999542),(114,563012632094400571),(116,8188272695),(119,1753174),(121,105559626489920),(122,76473745596093685287944306),(124,1139547609688113266),(125,869296444452053111),(126,2147663886),(127,2147696654),(128,43985767317518),(129,34155733464320174276665358),(131,4501487489178541875259),(132,10470162465),(133,837722862441324602),(135,10201727009),(138,12886081569),(141,12885909537),(142,64878367432783),(143,302086689394421688305201717274),(144,66496713050082214595928203),(145,1121523864993980569),(146,8389599347),(151,14362001441),(152,8187994167),(153,11289920813158069854226),(154,1121493075581141025),(155,1139547610090717298),(156,864793391291703329),(157,2631803753350576706432392227539197707133485192),(158,950361788171845811),(159,873791246241448070),(161,12886179873),(163,481935193277063238),(165,1581179),(166,1761398),(167,837748701702799376),(168,102264984453263),(170,1135009370343432208),(171,124258908258418),(174,136352327729185),(175,432381302113951776),(176,136352394829920),(178,869295894494969993),(180,68727396507755),(181,128102769434758),(184,544988886527975456),(187,118210990121095),(188,1139547609687761010),(193,4612194978517701885969),(194,7718264919),(195,16912441422),(197,64986551913254707258335368),(202,43433863675930),(204,139100771647600),(205,7969961757748177928209),(208,62871226944392128122437772),(209,6510297169),(211,7583834144),(212,4462667441652123926058495919726737),(213,8188223543),(214,12470512451469814947858),(215,136352328237120),(216,4362469408),(218,1135009371148738588),(219,564565645203929936007949082760),(220,102816619585650),(222,7158178972145177116786),(223,7718395991),(224,1117027411990839411),(226,6863013045421294633075),(228,136904365760681),(229,481935191867539503),(231,7969808679346279465096),(235,1010196854678518973768973959200),(236,8389574763),(237,14351864157160289263626),(238,8117432186374928293921),(239,71334740861516985543000203),(240,1859699),(241,9150287690829002579996),(243,4362534960),(244,9335174031759902253228),(246,563003285842837563),(249,545000980216193072),(250,864744460943622176),(251,83018429882400),(253,436899747295928349),(254,355814610286411801),(255,43433863675926),(256,76473745587105728426328178),(258,1026926829188128915),(261,117269494288334069109948482),(262,6567603902872291614746),(264,116562393710707),(266,53332220182560),(267,50031470288921),(268,12885540897),(270,139104933027954),(271,563016481458970679),(272,118211795902578),(273,409871001766641678),(274,1179729),(275,7084342435913606955041),(276,616552476876518354750654259224),(293,12214255649),(295,118211661160562),(296,136349106503713),(297,134704335839346),(298,68727664967788),(299,4362534944),(300,409871000759820310),(301,53332488618016),(305,864758204167880730),(306,1116998268691046464),(309,9297843610326659235864),(310,118761685852275),(311,1139547610090455154),(313,65289410557456870878118033),(314,842274297670344818),(316,1139547610493157490),(318,136347428741198),(322,70427898814747242860322966),(326,968376736503881842),(329,837722310470656017),(332,1121515067424546930),(333,1007731),(336,119311172780147),(337,1663114),(339,136351656656992),(344,123314123386405014953541657),(347,35969712453515984687718432),(348,966771),(349,647183),(350,102264246067216),(353,85769021300769),(356,942167),(360,1523830),(363,118211795427475),(364,1135012671697354929),(366,963870379506663438),(367,13087801377),(368,942135),(369,8412584594056007590027),(370,10469720097),(371,43985767284783),(372,14564114486),(375,12483256416),(377,73752592532275843088703636),(379,138555109081181),(383,66496823744058005826723980),(384,43433863626774),(386,7121253954954089070625),(394,869294244086161441),(395,43435675926575),(400,5301862426),(403,14497112150),(406,50583642456123),(407,2147696662),(411,117659958960234),(417,12886147105),(423,43433930907690),(424,6715177854912212418592),(431,50031738748942),(453,136351656632426),(457,136355079848104),(459,486447588594638895),(463,16913375404),(465,68727597850716),(483,105560230600737),(492,12885770273),(497,105559626563617),(526,105565598990369),(533,409871000759820320),(535,14942159955973048975366),(537,15089887040847405711394),(538,549504033309335631),(544,15052993570294320398402),(545,100616656593046),(546,972895730301067417),(551,98967590600810),(554,5755861582591499362336),(559,50583642390587),(575,7121235940555579719776),(586,563003285842886688),(587,12885639201),(607,837768498281513018),(611,136347428741232),(620,136905573720233),(622,102816283836554),(624,1135006073687965820),(627,136903694753961),(634,118761685434439),(637,12214820918),(639,9298028294199628144764),(643,1135024766056366199),(743,79172421287985),(753,85769423954013),(755,1523835),(756,46),(757,136351656632407),(758,136353804632183),(760,481917598943272974),(768,16912957563),(774,136351656632398),(775,1121530462063755417),(778,972895729294393494),(781,50031738748950),(782,10469769243),(784,1116998272918937664),(785,136351656632416),(791,102266796662930),(793,16912711773),(795,63225878470682),(796,65289669010057027776749704),(802,106115221528736),(805,16912711792),(806,1007728),(814,837755299107913761),(825,563016478237302816),(828,2064507),(829,869287647553724561),(831,508960090113040416),(836,4612235510914348630090),(844,74961333870937287085834423),(850,896278454763905098),(853,4169256924873861890073),(859,869294794916208694),(865,118211594076295),(874,118211594018951),(878,138555110105300),(881,941311152100073486),(887,1121502421899804825),(888,1121523865061171353),(894,65288746528717261354746001),(905,138548935098401),(908,62126769430560),(910,105557411618831),(912,117659958960218),(914,98967590600794),(929,100062068351030),(931,100059182391311),(933,106114214731921),(934,1121502421430018193),(943,124806650757288),(953,98967590600782),(958,7181434955),(960,117659959230487),(962,98967590600800),(966,6442835983),(981,3984978655114472939567),(982,37783101309053013278023727),(989,1134986277444886544),(1000,1116992773615968284),(1001,136905573605529),(1014,136351656632410),(1030,797195961876471822),(1031,1116994974384054330),(1035,102264782938136),(1036,136351656632432),(1037,85772108308513),(1048,106114147655770),(1049,42884913168406),(1055,837727810914353174),(1062,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570692,get4 s2570692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4ea066c0a701e9 0x29c10240d5814e 0x3ae05381b681c3 0xa9a053c0a705c5) (w 0xce407c40ed804a 0x97c18b40f18622 0x3d6274855104c2 0x35e02d80d701fd)) (q (w 0x49e0c881930865 0x38a044c2db0111 0x93c0424129898e 0x4ee07a842e810b) (w 0x1102000c0f50001 0x3d40ed414181ea 0x54e07a82b08293 0x75a01cc0f50071))) (q (q (w 0x3d4105415981ea 0x178c0fd854881eb 0x171c11d8231095a 0x8c4325416d892a) (w 0x4642a44175845e 0x1a242e3417f8b46 0x642d1864d01f2 0xb4c2bb85bb053e)) (q (w 0x18520c4c5970616 0x62408e88190372 0x4762bb85970b76 0x165c08e831102d9) (w 0x4760ba817f0b46 0x17a40bf81f70aed 0xe208ec175023a 0x9435b403987fa)))) (q (q (q (w 0xfe005803e82db 0x92a01cc10d0071 0x45c04e41758356 0x13fc2a7415582aa) (w 0x44c24987130232 0x6262d4811708e2 0x4662a781190b51 0x63623881170b51)) (q (w 0x69612580e90921 0x35c0b8814901e9 0x35e19f84df0b6e 0x3d62a080d90a3d) (w 0x526051802b039d 0x9520dbc3a302b9 0xb8412541bb876a 0xc5411441c3804a))) (q (q (w 0x904089881b021e 0x940d241cf9036 0x1ac40b41a5839e 0x1ae08981a50226) (w 0x1ac082824108fd 0xbbc09a82a68227 0x44c0358025045e 0x67411e87848227)) (q (w 0x1ec0358113033e 0x78c256406b821e 0xfc09f407b8966 0x19ec035410f8146) (w 0x9042704113820a 0x3ec0714135847a 0xcb425f40fb84ba 0x90430080fa827f))))) (q (q (q (q (w 0x8bc0358105048a 0x4fc169815681f7 0x1e14392833f0386 0x38431781350ebe) (w 0x6741178245047a 0x3ee012811301f6 0x326064810d0f09 0x1682089c19d04b9)) (q (w 0x27407641358586 0x1ac0ce82430dde 0x1d2c064409d820a 0x3ec035809d01db) (w 0x84c0dd860e813b 0xe6c0b480250fa2 0x90c38981b5026a 0x3b408684ad00d6))) (q (q (w 0x27607d806b013a 0x1ac04e822d01d9 0x394172409d81f6 0x1c4c086865d00f6) (w 0x18dc106859080f7 0x1ec253852b01a2 0x183c38980250496 0x82411f81d3038e)) (q (w 0x8ac07d806b013a 0x276054807b813a 0x2400780130029 0x2f40168006801f) (w 0xfc00a402d8146 0x1ec084806b013e 0x90410783048153 0x83c0b240bd8212)))) (q (q (q (w 0x1ac03d810901c2 0x3a412840d1820a 0x5405380c70656 0x1804012824b01a2) (w 0xb4054822f048a 0x27403d81090482 0x30a053c10500d6 0xb405480a7017a)) (q (w 0x42403581050482 0x52016c09d00f6 0x92a00ac007001a 0x43c14240a781d2) (w 0x2a619586f10426 0x32c186801d02d5 0x7401f8044803b 0x84c37880a9002a))) (q (q (w 0x27400781050656 0x424035802d010e 0x1eec0a7400f80f6 0x55401280a6802b) (w 0x8bc007825107fe 0xa4a00ec07b0212 0x8c423385e90b9e 0x168c03d801d031a)) (q (w 0x45c15e80e2805b 0x92c0078251079a 0x6340168231004a 0x19a007c07b003a) (w 0x1a00ec06f055e 0x18e2016c16302f6 0x13403080070512 0x1a201fc009009e)))))) (q (q (q (q (q (w 0x454082802b003e 0x1160078343001e 0xfa026c00f0685 0x52406580c5011a) (w 0x13405181150056 0x50c0078105008a 0x8ec20e403f801e 0xacc0be839f0be2)) (q (w 0x1b5402583d90546 0x63c02880050006 0xac03485e900e2 0x2403b804f020a) (w 0xfc00781150286 0x45201fc00f0686 0xac1a14045801e 0x32a015c00f008a))) (q (q (w 0x18400e8149005a 0x314046801f02ee 0x50c1a1802b0146 0x41400781150012) (w 0x1df414f83e2803f 0xe4c1c6836f072a 0x93400e81450042 0xf64045839b05b2)) (q (w 0xac08280e701ee 0xabc19582970286 0x62408a817f0432 0xab420680630006) (w 0xa2c002803f0156 0xd0c004801f00ee 0x794053401d801e 0x574051806302b6)))) (q (q (q (w 0x3c1a1801f0656 0xae09c82ee8043 0xa2c18782530041 0x1c07380f70182) (w 0x74c36e81c10492 0x140018105003a 0xcac05580a30286 0x7c1928077055e)) (q (w 0x3c01f80090686 0xf6410f824a8007 0x5fc195815d051a 0xd0c11d8189003e) (w 0xe00781430006 0x1400182a10d85 0x3c1a1801f0146 0xabc17f82108007))) (q (q (w 0xf62002c27b0556 0x125c15f8007828e 0x2600782830432 0x7612482470019) (w 0x1600280810421 0xf440ae832b01f1 0x7e0078343079a 0xa7c1cd83970bd1)) (q (w 0x3c08c849707b2 0x72010c00f02fe 0x84074824b0886 0xc3c002824f01b6) (w 0x5740a18003020a 0xd0c03b83250656 0x63c1134005801e 0x3dc0f7815103ce))))) (q (q (q (q (w 0x29404f80b70496 0x50c08280050176 0x5740048219083a 0x1dc15780ab0656) (w 0xc22002c00f0686 0x9642f440218442 0x24420e8219092e 0x3c16f8005061a)) (q (w 0x188421a40058012 0x150c13182d30d32 0x864002854901ea 0x3c1a1832b0652) (w 0x8640038496805b 0x3c15f802d0506 0x7c0f68118800f 0x142a18497083a))) (q (q (w 0x3c1a184450496 0x1c18482d30032 0x92c0d580e30012 0xd0c0038009088a) (w 0x9ec1664005801e 0x952002c00504ee 0x5440364007876e 0x26024812105b2)) (q (w 0x73416c806500d9 0x140018105018e 0x3c043809f0016 0xcac092815c803f) (w 0x13c00c801f005b 0x3c01b80610232 0x9ca00fc2d70026 0x1940d0403f8652)))) (q (q (q (w 0x3c00181050302 0x88c08f878c808b 0x114159829d0bd2 0x125c18782190506) (w 0x13c07b80cf0102 0x41401f8061003e 0x2c0098005001e 0x45404382d7013e)) (q (w 0x2e0078143001e 0x712009c1b70231 0x111410383e9070a 0x4c31b824b014a) (w 0xdc19c800b083a 0xbd4193801904da 0x125c06c800f0286 0x22009c00f083a))) (q (q (w 0x23406381cd003a 0x29437e830b0422 0x4540a18005020a 0x3c001800b01b6) (w 0x82004c1750026 0x174159401f85e6 0x734063801f00c2 0x5ec00e800d03a6)) (q (w 0x1a4036802f0062 0x41407b803d02a2 0x12417a8327000a 0x50c001800b01b6) (w 0x24009800f022a 0x17a42f883d88013 0x1c4034818f00a2 0x107400281050166))))))) (q (q (q (q (q (q (w 0xc00580db0092 0x3c0a18009022a 0x1c40b180ca803f 0x77c0364021805e) (w 0x7400682d90302 0xc3414380610042 0xc9c0028105003e 0x2c06d804905ea)) (q (w 0x22c00981150006 0x3c0a18009011a 0xdc1d181188013 0x4e16f81430672) (w 0xacc1cc87ab07b1 0x50c024841d0026 0x20341ec4013822a 0x17a400980190352))) (q (q (w 0x14402181510432 0x18424b841d000a 0x57416f83250652 0xc00580db0656) (w 0x3c00481150286 0xf41cf82b2803f 0x4540a180490032 0xe640034021801e)) (q (w 0x12401e82b2800f 0x17a2018c1150286 0x1c01880af0026 0x5ec00e81190042) (w 0x1b410c802f017e 0x574024801f00d2 0x125c16f80db00c2 0xca41958143022a)))) (q (q (q (w 0x4140058009064a 0xd0c0028003001e 0x16007802b001e 0x6f406e80870109) (w 0xd0c002800301b6 0x1e00782df0286 0x1dc030828701a9 0x41403882b302ce)) (q (w 0xbc0ee808d05be 0x6411b8233001a 0x140a180070092 0x1b8c00781150686) (w 0x1441ec8497073e 0x11c11d82370432 0x454003804901be 0x260078143000a))) (q (q (w 0xec0c7834f0431 0x5cc2f4800d005e 0x1c08a823302de 0x1400783430286) (w 0x15c034400b820a 0x8dc0064013805e 0x2c00480430026 0x41400380490466)) (q (w 0x4540a18343000a 0x8dc0024007801e 0x1a004c00f0286 0x8ec08c8343005a) (w 0x2e0078143000a 0x2c0ba80a50df9 0x3400381150536 0x3c1a181430466))))) (q (q (q (q (w 0x1e0048105000a 0xbc0c581630161 0x21c11980f70022 0x1c06d80dd013e) (w 0xd0c0028003020a 0x3c16f81150286 0x6cc04440078012 0x9cc01780610022)) (q (w 0x3ac06e809f010e 0x12402780db00ee 0x45416f8009000e 0x3c08283430286) (w 0xf62001c0050006 0xcdc07140058296 0xf1c0018005004a 0x4b40cd846a800b))) (q (q (w 0x15d42dd82c50c8a 0x84c273801b089e 0xf4419b838b0656 0x38c0128515000a) (w 0x8bc22a400780c6 0x14540038587000a 0x1441f8595004a 0x145400385870136)) (q (w 0x7fa003c595004a 0x24c2ba85e9000a 0x1c24580250a2a 0x4c409740058b42) (w 0x126401c850c800f 0x2628884b90a06 0x2e12d82b5011d 0x1472004c0090a1d)))) (q (q (q (w 0x2c17b833f01ae 0x17a2005c0ff065e 0x3e162800d8106 0x149429b852b0a66) (w 0x9f407140118536 0x1642009c5e90856 0x15b42cd8597001e 0xa6c00880130536)) (q (w 0x4e06c83208023 0xc0978185092d 0x99415c40118022 0x4c29940118022) (w 0x14aa00dc5770b2e 0x104c2928537001e 0x76009857a801f 0x10e200fc013001d))) (q (q (w 0x7cc03981330276 0x17a40cb80590396 0xd7c30d80170aea 0x3c00e801f098a) (w 0x186c407400f83aa 0x11240d68106802f 0x40419d805b0002 0x25c2df829f08be)) (q (w 0x136c28d80170132 0x188c16285eb0826 0xc32000c80f0c1a 0x186c04883110d4a) (w 0xf3428a829f0cfe 0x18342f6880f0002 0x32000c00f0c46 0x42cd85910346)))))) (q (q (q (q (q (w 0x4400d82d10826 0x14f407a83208003 0x1074000c001001b 0xf6402085e8801f) (w 0x364001812f0432 0x424b8001001e 0xb041a3825a8003 0x10cc0a98158801f)) (q (w 0x66a008c00f03e2 0x5e16382150622 0x5c40a0831902b1 0x364005400f801e) (w 0x6e0d3801a8017 0x33200ec10b0a49 0x40c07e401f848e 0x142400985028043))) (q (q (w 0x1d3441840138a1a 0x15430d802308ca 0x7a2011c83301fa 0x9410e820102f2) (w 0xcfc00e825a8057 0x6401585390a52 0x4b4089401d8a56 0x1c9400b80150426)) (q (w 0xb4c083859101a6 0x9414c84e70616 0x34a00ac0910bce 0x5e188832b04d6) (w 0x15b42b781ed0af9 0x5c185801505a6 0x8c0488093000a 0x9400c802b003a)))) (q (q (q (w 0x5409880ee802b 0xaec08040158bce 0x206416285bf053e 0x5841e6860d0fda) (w 0x38a00ac015004a 0x9400980150296 0x2a00ac2e10027 0x143c14d8009048a)) (q (w 0x9428185090a1a 0x940b680088017 0x54174800b09ce 0x1a004c0250026) (w 0xb2409740078006 0xf4c168400b8006 0x92c009c003025e 0x96a004c0250012))) (q (q (w 0x4da00ac67f01e2 0x4ba00bc26f027a 0x179c0d540198006 0x60048000803b) (w 0x5a011c31109e9 0x740ea826f038e 0x14f40798014802f 0x4004801b0a92)) (q (w 0x57c2a14015803a 0xdec13c81eb002a 0x400b801d0012 0x1e2f380070bd2) (w 0x14f42a080f50069 0x150c003854f0a8e 0x1e009801b0012 0x4e00c83cf05a1))))) (q (q (q (q (w 0x87426c8249003d 0x6c004800c802b 0x125a009c013001b 0x17a410c841d0f5a) (w 0x4c00a811907b2 0x1c125817f0286 0x600680090002 0x8ac00040078436)) (q (w 0x3611a80008013 0x2009c2330001 0x6e40004015845e 0x6e1188000802f) (w 0x200ec2390001 0x8b4000401f846e 0xb613a80008057 0x2017c4dd0001))) (q (q (w 0x1c03e4031816a 0x9e0138000800f 0x2014c0290001 0x664000403580f2) (w 0x608e8000806f 0x4e00f80130171 0x145c28e83510a19 0x141c0038720803f)) (q (w 0xac3b9400780a6 0x6c28240398066 0xb8428b85e90e32 0xf60ff85e88077) (w 0x7a01cc0090071 0x8a01dc03b05c2 0x7fc33f82e70122 0x49c0074023858a)))) (q (q (q (w 0x3e2e281b10ce6 0x1c742a180210a7d 0x150c01185490a7a 0xec0d380250a7a) (w 0x72401b40218bd2 0x4a4010803b03c2 0x1522011c29b0042 0xc3201bc02504ae)) (q (w 0xcac09180a5070a 0xfc008848c807f 0x64c01b81eb0052 0x13542d785e90322) (w 0x942a485c70aee 0x942a481b10b46 0x16ec0df85888023 0xdc008800e806f))) (q (q (w 0x15dc2e385490b46 0x8c01085af09aa 0x2c2f4803b004a 0x5401580c88017) (w 0x81c014400f8012 0x414019800e8023 0x3c00a8108801f 0x14140fe853c801f)) (q (w 0x33c01a402188fa 0x17a40ff80ff0122 0x17a402f800b004e 0x17a2011c00b004e) (w 0x2010c3430042 0xa62f4800b0e32 0x120428486ab0aed 0x17a40a68781007a)))))))) (q (q (q (q (w 0x3f2019c0210686 0x14c3c083d30e8e 0xd0c2f480330052 0x61c07140218042) (w 0x8400180228067 0xd4056802e806f 0xc0200bc00b002e 0x17a423e853f012a)) (q (w 0x5c067800b004e 0x9a017c021006e 0x121201ac00b0642 0x64088848b0082) (w 0x2c01385e9006a 0x8401b8017019e 0x21342424017805e 0x9e00d80168043))) (q (q (w 0x1282017c0930079 0x118401c812b042e 0x15bc2be856d0306 0xbc2bb8027002e) (w 0x860108486805f 0xbc2408493091a 0x9c012801f004e 0x84249402f802e)) (q (w 0x17a4005800103fa 0x942f4805f05ba 0xca000c017004e 0x5c01280010c1a) (w 0x9400f802f004e 0x5c0358017004e 0x1f4c00e80cc8003 0x2c000800d043a)))) (q (q (q (w 0x153c19f81f4801b 0x1d200bc5430a82 0x3433c8029000e 0x6bc003c00d002e) (w 0x206415b860c801b 0x1c006807f00ea 0x1d0c041400d8bd2 0x143c28d851709f6)) (q (w 0x17a4003800d0a0a 0x38c08d80078046 0x1c00c824b07a6 0x2c101802c801b) (w 0x42005c00d0002 0x41e5815d0026 0x3400381430032 0x3405080e30016))) (q (q (w 0x632005c01b000f 0xac018400d83b2 0x4003874b0012 0x652000c007002a) (w 0x18cc12d856f0c3a 0x41128007002a 0x32004c5e90016 0xc2f680050002)) (w 0x1c004800f004a 0x16 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h79 h94 h95 h109 h112 h115 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2570692 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1427,(R Z3198 u190 190),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),(R u98 (R Z1745 u66 66) 98),(R Z3928 u103 103),(R u65 Z450 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R Z2193 u171 171),(R Z4033 u87 87),(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u119 (R u115 Z2626 115) 119),(R Z4115 u112 112),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1471 u30 30) u31 31) u157 157),(R u63 Z3270 63),(R u65 Z126 65)⟩,⟨Z546,(R (R (R Z1899 u103 103) u109 109) u117 117),(R Z3949 u103 103),Z546⟩,⟨Z793,Z2242,Z4051,Z793⟩,⟨(R (R Z1230 u87 87) u120 120),Z2912,(R (R Z4136 u112 112) u117 117),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R u94 Z1540 94),Z3641,(R u65 Z232 65)⟩,⟨Z607,Z2013,Z3988,Z607⟩,⟨(R u82 Z902 82),Z2333,(R Z4069 u109 109),(R u82 Z902 82)⟩,⟨Z1283,Z3007,(R Z4161 u117 117),Z1283⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u34 (R u1 Z1666 1) 34),(R Z3906 u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2115 u109 109),Z4016,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z998 82),(R u63 (R u15 Z2401 15) 63),(R Z4094 u117 117),(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1432,(R u94 Z3221 94),(R u65 Z27 65)⟩,⟨Z489,Z1781,Z3933,Z489⟩,⟨(R u15 Z779 15),(R (R Z2217 u111 111) u123 123),(R Z4038 u103 103),(R u15 Z779 15)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u119 (R u115 Z2633 115) 119),(R Z4120 u120 120),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1499 u95 95) u125 125),(R u63 Z3274 63),(R u65 Z130 65)⟩,⟨Z558,(R u98 Z1936 98),Z3954,Z558⟩,⟨Z815,Z2258,(R Z4055 u109 109),Z815⟩,⟨Z1247,Z2958,(R Z4140 u112 112),Z1247⟩⟩,⟨⟨Z275,(R u94 Z1546 94),Z3706,Z275⟩,⟨Z615,Z2021,Z3995,Z615⟩,⟨(R u82 Z909 82),Z2345,(R Z4075 u120 120),(R u82 Z909 82)⟩,⟨(R u82 Z1322 82),(R u63 Z3019 63),Z4165,(R u82 Z1322 82)⟩⟩,⟨⟨Z401,(R u98 (R u65 Z1694 65) 98),Z3911,Z401⟩,⟨Z671,(R u98 Z2151 98),(R Z4020 u87 87),Z671⟩,⟨(R u82 Z1010 82),(R Z2458 u176 176),Z4102,(R u82 Z1010 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1438,(R u63 Z3233 63),(R u65 Z31 65)⟩,⟨Z512,(R u34 Z1810 34),Z3938,Z512⟩,⟨(R u15 Z783 15),Z2223,Z4042,(R u15 Z783 15)⟩,⟨Z1184,(R u115 Z2682 115),(R (R Z4124 u109 109) u112 112),Z1184⟩⟩,⟨⟨Z185,(R u94 Z1530 94),Z3327,Z185⟩,⟨Z565,(R u98 Z1949 98),Z3959,Z565⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2297 u173 173),(R Z4060 u117 117),(R (R Z826 u79 79) u112 112)⟩,⟨Z1265,(R Z2962 u123 123),(R Z4146 u120 120),Z1265⟩⟩,⟨⟨Z300,(R u94 Z1552 94),Z3895,Z300⟩,⟨(R u15 Z621 15),(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z4007 u117 117),(R u15 Z621 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2377 u109 109) u112 112),(R Z4079 u103 103),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3031 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z405,(R u98 Z1731 98),Z3917,Z405⟩,⟨(R u94 Z714 94),(R u98 Z2160 98),(R (R Z4024 u87 87) u109 109),(R u94 Z714 94)⟩,⟨Z1038,(R Z2539 u117 117),(R Z4106 u103 103),Z1038⟩,⟨Z1406,(R u63 Z3128 63),Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1446,(R u63 Z3266 63),(R u1 Z101 1)⟩,⟨(R u15 Z529 15),(R u98 Z1841 98),Z3944,(R u15 Z529 15)⟩,⟨(R u15 Z787 15),Z2235,Z4047,(R u15 Z787 15)⟩,⟨Z1192,Z2753,(R Z4130 u109 109),Z1192⟩⟩,⟨⟨(R u1 Z207 1),(R u94 Z1535 94),Z3560,(R u1 Z207 1)⟩,⟨Z599,(R (R Z1982 u55 55) u167 167),Z3983,Z599⟩,⟨(R u82 (R u65 Z864 65) 82),Z2329,Z4064,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,Z2992,Z4152,Z1274⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1630 u30 30) u31 31) u160 160),Z3901,(R u15 Z314 15)⟩,⟨(R u15 Z634 15),Z2093,Z4012,(R u15 Z634 15)⟩,⟨(R u115 Z952 115),(R u63 Z2390 63),(R Z4084 u109 109),(R u115 Z952 115)⟩,⟨Z1350,Z3081,Z1350,Z1350⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1737 98),Z3923,(R u65 Z443 65)⟩,⟨(R u15 Z726 15),Z2179,(R (R Z4029 u87 87) u117 117),(R u15 Z726 15)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u98 (R u82 Z2587 82) 98),(R Z4111 u103 103),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1423,(R u63 Z3138 63),Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1428,(R (R Z3199 u30 30) u190 190),(R u65 Z24 65)⟩,⟨(R u65 Z452 65),Z1746,Z3929,(R u65 Z452 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),Z2200,Z4034,(R (R (R u15 Z750 15) u31 31) u143 143)⟩,⟨(R u82 Z1121 82),(R u119 (R u115 Z2627 115) 119),Z4116,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1473 u31 31) u157 157),(R u63 Z3271 63),(R u65 Z127 65)⟩,⟨Z547,(R (R (R Z1904 u103 103) u109 109) u117 117),Z3950,Z547⟩,⟨Z795,Z2252,Z4052,Z795⟩,⟨(R (R Z1231 u87 87) u120 120),Z2914,(R (R Z4137 u112 112) u120 120),(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u94 Z1541 94),Z3644,(R u65 Z233 65)⟩,⟨Z612,Z2016,Z3992,Z612⟩,⟨(R u82 Z903 82),Z2339,(R Z4070 u112 112),(R u82 Z903 82)⟩,⟨Z1286,Z3015,(R Z4162 u120 120),Z1286⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R u34 (R u1 Z1668 1) 34),Z3907,(R (R (R Z351 u79 79) u87 87) u103 103)⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z2119 34),(R Z4017 u87 87),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1007 82),(R u63 (R u15 Z2402 15) 63),(R Z4096 u120 120),(R u82 Z1007 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1433,(R u94 Z3222 94),(R u65 Z28 65)⟩,⟨Z497,(R u115 Z1792 115),(R Z3935 u117 117),Z497⟩,⟨(R u15 Z780 15),(R (R Z2219 u111 111) u123 123),Z4039,(R u15 Z780 15)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u119 (R u115 Z2639 115) 119),Z4121,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z172,(R u94 Z1527 94),Z3317,Z172⟩,⟨(R Z559 u79 79),(R u98 Z1942 98),(R Z3956 u117 117),(R Z559 u79 79)⟩,⟨Z817,Z2259,(R Z4056 u112 112),Z817⟩,⟨Z1248,(R (R Z2959 u123 123) u125 125),(R Z4143 u117 117),Z1248⟩⟩,⟨⟨Z282,(R u94 Z1547 94),Z3756,Z282⟩,⟨Z616,Z2031,Z3996,Z616⟩,⟨(R u82 Z910 82),Z2374,Z4076,(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),(R u63 Z3024 63),Z4166,(R u82 Z1323 82)⟩⟩,⟨⟨Z402,(R u98 (R u65 Z1695 65) 98),(R Z3913 u117 117),Z402⟩,⟨(R u94 Z703 94),(R u98 Z2152 98),(R Z4021 u87 87),(R u94 Z703 94)⟩,⟨(R u82 Z1011 82),(R Z2459 u176 176),(R Z4103 u103 103),(R u82 Z1011 82)⟩,⟨Z1394,(R u63 Z3125 63),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1439,(R u63 Z3237 63),(R u65 Z32 65)⟩,⟨(R u15 Z518 15),(R u98 Z1827 98),Z3939,(R u15 Z518 15)⟩,⟨(R u15 Z784 15),Z2229,Z4043,(R u15 Z784 15)⟩,⟨Z1187,(R Z2699 u120 120),(R Z4126 u109 109),Z1187⟩⟩,⟨⟨(R Z190 u66 66),(R u94 Z1532 94),Z3328,(R Z190 u66 66)⟩,⟨Z593,Z1955,Z3960,Z593⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2299 u173 173),(R Z4061 u120 120),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1267,(R (R Z2964 u123 123) u125 125),Z4148,Z1267⟩⟩,⟨⟨(R u15 Z308 15),Z1606,Z3896,(R u15 Z308 15)⟩,⟨(R u15 Z622 15),Z2064,(R Z4008 u117 117),(R u15 Z622 15)⟩,⟨Z917,(R (R Z2378 u109 109) u112 112),(R Z4080 u103 103),Z917⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u63 Z3037 63),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1732 98),Z3918,(R u1 Z420 1)⟩,⟨(R u94 Z716 94),Z2166,(R (R Z4025 u87 87) u112 112),(R u94 Z716 94)⟩,⟨Z1057,(R u98 (R u82 Z2577 82) 98),(R Z4107 u103 103),Z1057⟩,⟨Z1407,(R u63 Z3135 63),Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1447,(R u63 Z3267 63),(R u65 Z115 65)⟩,⟨(R u15 Z531 15),Z1850,Z3945,(R u15 Z531 15)⟩,⟨Z789,Z2236,Z4048,Z789⟩,⟨Z1202,Z2755,(R Z4131 u109 109),Z1202⟩⟩,⟨⟨(R u65 Z226 65),(R u94 Z1536 94),Z3613,(R u65 Z226 65)⟩,⟨Z600,(R (R Z1983 u55 55) u167 167),Z3984,Z600⟩,⟨(R u82 (R u65 Z866 65) 82),Z2330,Z4066,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,Z2995,(R (R Z4158 u117 117) u120 120),Z1277⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1631 u31 31) u160 160),Z3902,(R u15 Z315 15)⟩,⟨Z638,Z2094,Z4013,Z638⟩,⟨(R u115 Z953 115),(R u63 (R u15 Z2392 15) 63),(R Z4086 u112 112),(R u115 Z953 115)⟩,⟨Z1356,Z3087,Z1356,Z1356⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1739 98),Z3924,(R u65 Z446 65)⟩,⟨(R u15 Z735 15),Z2180,(R (R Z4030 u87 87) u120 120),(R u15 Z735 15)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u119 (R u115 Z2621 115) 119),(R Z4112 u103 103),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1424,(R u63 Z3139 63),Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1429,(R (R Z3200 u30 30) u190 190),(R u65 Z25 65)⟩,⟨Z455,(R Z1770 u51 51),(R Z3930 u109 109),Z455⟩,⟨Z777,Z2205,Z4035,Z777⟩,⟨Z1130,(R u115 Z2630 115),Z4117,Z1130⟩⟩,⟨⟨(R u65 Z128 65),(R u94 Z1478 94),(R u63 Z3272 63),(R u65 Z128 65)⟩,⟨Z548,(R u34 Z1906 34),(R Z3951 u109 109),Z548⟩,⟨Z796,Z2253,(R Z4053 u103 103),Z796⟩,⟨Z1235,Z2947,(R Z4138 u112 112),Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u94 Z1542 94),Z3651,(R u65 Z238 65)⟩,⟨Z613,Z2019,(R Z3993 u103 103),Z613⟩,⟨(R u82 Z906 82),Z2341,Z4072,(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),Z3016,(R Z4163 u120 120),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u98 (R u65 Z1689 65) 98),(R Z3908 u109 109),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2145 98),(R Z4018 u87 87),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),Z2450,Z4098,(R u82 Z1008 82)⟩,⟨(R Z1391 u123 123),(R (R Z3120 u123 123) u128 128),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1436,(R (R Z3224 u125 125) u128 128),(R u65 Z29 65)⟩,⟨Z498,(R Z1794 u103 103),(R Z3936 u120 120),Z498⟩,⟨(R u15 Z781 15),(R (R Z2221 u111 111) u123 123),(R Z4040 u109 109),(R u15 Z781 15)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R u115 Z2644 115) u123 123),Z4122,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z175,(R u94 Z1528 94),Z3318,Z175⟩,⟨(R Z560 u79 79),(R u98 Z1943 98),(R Z3957 u120 120),(R Z560 u79 79)⟩,⟨Z820,Z2265,Z4057,Z820⟩,⟨Z1259,(R (R Z2960 u123 123) u125 125),(R Z4144 u117 117),Z1259⟩⟩,⟨⟨Z287,(R u94 Z1548 94),Z3866,Z287⟩,⟨Z617,(R (R (R Z2058 u103 103) u112 112) u120 120),(R Z3998 u109 109),Z617⟩,⟨(R u82 Z912 82),Z2375,Z4077,(R u82 Z912 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),(R u63 Z3025 63),Z4167,(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z403,(R u34 (R Z1729 u2 2) 34),(R Z3914 u120 120),Z403⟩,⟨(R u94 Z707 94),(R u98 Z2154 98),(R (R Z4022 u87 87) u103 103),(R u94 Z707 94)⟩,⟨(R u82 Z1012 82),(R Z2460 u176 176),(R (R Z4104 u103 103) u109 109),(R u82 Z1012 82)⟩,⟨Z1400,(R u63 Z3126 63),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1440,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),(R (R u65 Z34 65) u66 66)⟩,⟨(R u15 Z519 15),(R u98 Z1829 98),Z3942,(R u15 Z519 15)⟩,⟨(R u15 Z785 15),Z2230,(R Z4045 u117 117),(R u15 Z785 15)⟩,⟨Z1190,(R (R Z2721 u55 55) u181 181),(R (R Z4128 u109 109) u117 117),Z1190⟩⟩,⟨⟨(R Z191 u66 66),(R u94 Z1533 94),Z3488,(R Z191 u66 66)⟩,⟨Z594,Z1962,(R Z3981 u87 87),Z594⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2300 u173 173),Z4062,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,Z2965,Z4150,Z1268⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z1628 u30 30) u31 31) u160 160),Z3899,(R u15 Z309 15)⟩,⟨Z628,Z2083,(R Z4009 u120 120),Z628⟩,⟨Z922,(R (R Z2379 u109 109) u112 112),Z4081,Z922⟩,⟨Z1341,Z3071,Z1341,Z1341⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),Z3921,(R u1 Z421 1)⟩,⟨(R u94 Z717 94),Z2170,(R Z4026 u87 87),(R u94 Z717 94)⟩,⟨(R (R Z1071 u87 87) u117 117),(R u98 (R u82 Z2583 82) 98),(R (R Z4109 u103 103) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨Z1413,(R u63 Z3136 63),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1469 u30 30) u31 31) u157 157),(R u63 Z3268 63),(R u65 Z118 65)⟩,⟨Z541,Z1852,Z3946,Z541⟩,⟨Z790,Z2240,Z4049,Z790⟩,⟨Z1222,(R (R Z2800 u117 117) u120 120),(R Z4132 u109 109),Z1222⟩⟩,⟨⟨(R u65 Z227 65),(R u94 Z1538 94),Z3632,(R u65 Z227 65)⟩,⟨Z601,(R (R Z1984 u55 55) u167 167),Z3985,Z601⟩,⟨(R u18 (R Z900 u2 2) 18),Z2331,(R Z4067 u103 103),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1280,Z2997,(R Z4159 u117 117),Z1280⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1657 u95 95) u128 128),Z3903,(R u15 Z317 15)⟩,⟨Z650,Z2106,Z4014,Z650⟩,⟨(R u115 Z963 115),(R u63 Z2396 63),Z4090,(R u115 Z963 115)⟩,⟨Z1370,Z3111,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1740 98),Z3925,(R u65 Z447 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z2185,(R Z4031 u87 87),(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨(R u82 Z1115 82),(R u115 Z2623 115),(R Z4113 u103 103),(R u82 Z1115 82)⟩,⟨Z1425,(R u63 Z3140 63),Z1425,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1430,(R (R Z3201 u30 30) u190 190),(R u65 Z26 65)⟩,⟨Z486,(R u115 Z1780 115),(R Z3931 u112 112),Z486⟩,⟨(R u15 Z778 15),Z2211,Z4037,(R u15 Z778 15)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u119 (R u115 Z2632 115) 119),(R Z4119 u117 117),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z129 65),(R u94 Z1479 94),(R u63 Z3273 63),(R u65 Z129 65)⟩,⟨Z554,(R u98 Z1932 98),(R Z3952 u112 112),Z554⟩,⟨Z814,Z2257,Z4054,Z814⟩,⟨Z1236,Z2948,(R Z4139 u112 112),Z1236⟩⟩,⟨⟨Z244,(R u94 Z1545 94),Z3697,Z244⟩,⟨Z614,Z2020,(R Z3994 u103 103),Z614⟩,⟨(R u82 Z907 82),Z2343,(R Z4074 u117 117),(R u82 Z907 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z3017,(R Z4164 u120 120),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z400,(R u98 (R u65 Z1692 65) 98),(R Z3909 u112 112),Z400⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2148 98),(R Z4019 u87 87),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),(R Z2456 u176 176),Z4100,(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3121 u123 123),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1437,(R u63 Z3232 63),(R u65 Z30 65)⟩,⟨(R Z510 u66 66),(R u34 Z1801 34),Z3937,(R Z510 u66 66)⟩,⟨(R u15 Z782 15),(R (R Z2222 u111 111) u123 123),(R Z4041 u112 112),(R u15 Z782 15)⟩,⟨Z1182,(R u115 Z2681 115),Z4123,Z1182⟩⟩,⟨⟨Z184,(R u94 Z1529 94),Z3325,Z184⟩,⟨(R Z564 u79 79),(R u98 Z1944 98),Z3958,(R Z564 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2275 u112 112),Z4058,(R (R Z825 u79 79) u112 112)⟩,⟨Z1262,(R (R Z2961 u123 123) u125 125),(R Z4145 u120 120),Z1262⟩⟩,⟨⟨Z288,(R u94 Z1551 94),Z3868,Z288⟩,⟨Z618,(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z4000 u112 112),Z618⟩,⟨(R u82 Z914 82),(R (R Z2376 u109 109) u112 112),Z4078,(R u82 Z914 82)⟩,⟨(R u82 Z1328 82),(R u63 Z3030 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z404,(R u98 Z1730 98),Z3916,Z404⟩,⟨(R u94 Z713 94),(R u98 Z2157 98),(R Z4023 u87 87),(R u94 Z713 94)⟩,⟨Z1023,Z2488,(R (R Z4105 u103 103) u112 112),Z1023⟩,⟨Z1401,(R u63 Z3127 63),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1441,(R u63 Z3265 63),(R u1 Z99 1)⟩,⟨(R u15 Z524 15),(R u98 Z1836 98),(R Z3943 u87 87),(R u15 Z524 15)⟩,⟨(R u15 Z786 15),Z2233,(R Z4046 u120 120),(R u15 Z786 15)⟩,⟨Z1191,(R (R Z2724 u55 55) u181 181),(R (R Z4129 u109 109) u120 120),Z1191⟩⟩,⟨⟨(R u1 Z205 1),(R u94 Z1534 94),Z3496,(R u1 Z205 1)⟩,⟨Z595,(R (R Z1979 u55 55) u167 167),(R Z3982 u87 87),Z595⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2302 u173 173),Z4063,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,Z2966,Z4151,Z1273⟩⟩,⟨⟨Z310,(R (R (R Z1629 u30 30) u31 31) u160 160),(R Z3900 u87 87),Z310⟩,⟨(R u15 Z633 15),Z2088,(R Z4010 u120 120),(R u15 Z633 15)⟩,⟨Z934,(R u63 Z2385 63),Z4082,Z934⟩,⟨Z1343,Z3074,Z1343,Z1343⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1736 98),(R Z3922 u87 87),(R u65 Z440 65)⟩,⟨Z719,Z2174,(R Z4027 u87 87),Z719⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 (R u82 Z2586 82) 98),(R (R Z4110 u103 103) u120 120),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1421,(R u63 Z3137 63),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u63 Z3269 63),(R u65 Z125 65)⟩,⟨Z542,Z1866,Z3948,Z542⟩,⟨Z792,Z2241,Z4050,Z792⟩,⟨Z1225,(R (R Z2801 u117 117) u120 120),(R Z4134 u112 112),Z1225⟩⟩,⟨⟨(R u65 Z231 65),(R u94 Z1539 94),Z3633,(R u65 Z231 65)⟩,⟨Z606,Z2011,Z3986,Z606⟩,⟨(R u82 Z901 82),Z2332,Z4068,(R u82 Z901 82)⟩,⟨Z1282,Z3004,(R Z4160 u117 117),Z1282⟩⟩,⟨⟨(R u15 Z320 15),(R u34 (R u1 Z1663 1) 34),Z3905,(R u15 Z320 15)⟩,⟨Z652,(R Z2112 u109 109),Z4015,Z652⟩,⟨(R u82 Z997 82),(R u63 (R u15 Z2398 15) 63),(R Z4093 u117 117),(R u82 Z997 82)⟩,⟨Z1381,Z3113,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1742 98),Z3927,(R u65 Z449 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z2186,(R Z4032 u87 87),(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u115 Z2624 115),(R Z4114 u109 109),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z1426,Z3177,Z1426,Z1426⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
