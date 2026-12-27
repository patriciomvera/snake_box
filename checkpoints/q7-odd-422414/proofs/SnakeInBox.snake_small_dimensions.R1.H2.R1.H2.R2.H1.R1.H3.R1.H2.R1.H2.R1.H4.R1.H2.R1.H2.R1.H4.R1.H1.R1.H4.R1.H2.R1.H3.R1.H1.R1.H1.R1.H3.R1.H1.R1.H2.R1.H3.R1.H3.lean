import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1015875) (lf 155659) (lf 155659)) (lf 11879686285) (lf 63228026183699) (lf 3375389)) (node (lf 7674638256168252833928) (lf 31339772796951) (lf 14564368537) (lf 3408215)) (node (lf 50031738707987) (lf 4094107681) (lf 1876069) (lf 3359103)) (node (lf 417827) (lf 129207314784459) (lf 1657386792259289136) (lf 119857371365406))) (node (node (node (lf 11342585993) (lf 133055269191766) (lf 11342585993) (lf 11342585993)) (lf 3288702993) (lf 7852466261) (lf 3424553)) (node (lf 1237015) (lf 3825655849) (lf 121510733439131) (lf 3514795)) (node (lf 121506572230797) (lf 1876169) (lf 127008828350631) (lf 119856431841296)) (node (lf 127005338443943) (lf 13758980237) (lf 2007157) (lf 15704342563))) (node (node (node (lf 112161729937549) (lf 16242221170) (lf 112161729937549) (lf 112161729937549)) (lf 63225610002451) (lf 48934106587159) (lf 3440955)) (node (lf 118209782161559) (lf 33539064487963) (lf 14832853197) (lf 3457387)) (node (lf 10551960966121102983182) (lf 14430052551) (lf 59930565173323) (lf 117657945423896)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 206715971502136) (lf 1425532))) (node (node (lf 113811198828687) (lf 4094107701) (lf 118761685926038) (lf 3211591)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 1810641) (lf 3342709)) (node (lf 2214846481) (lf 14564335817) (lf 62129722712109) (lf 117658213859356)) (node (lf 102266259734699) (lf 12396576851988690042896) (lf 3285391) (lf 119859250413626)))) (node (node (node (node (lf 1368201) (lf 15369617486) (lf 1368201) (lf 1368201)) (lf 15906218125) (lf 120410953392339) (lf 3490079)) (node (lf 5570224147) (lf 1396146674501730326) (lf 52233044189267) (lf 3178841)) (node (lf 120407194837147) (lf 175925887434784) (lf 958565) (lf 3473791)) (node (lf 1482921) (lf 128657491853515) (lf 1666395641519816786) (lf 128653464518686))) (node (node (node (lf 92919001391241) (lf 126458467762266) (lf 92919001391241) (lf 92919001391241)) (lf 7583703057) (lf 14832804051) (lf 3326251)) (node (lf 47830836387863) (lf 3825655833) (lf 120960977617050) (lf 3342691)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 127558852591782) (lf 128652524994576)) (node (lf 127005875364007) (lf 15906611405) (lf 68727329415253) (lf 12215238710))) (node (node (node (lf 43432789811215) (lf 15435956326) (lf 43432789811215) (lf 43432789811215)) (lf 92487031319405306755432466) (lf 52232641470535) (lf 3375425)) (node (lf 14429905047) (lf 1414163272303001626) (lf 14832803997) (lf 3285391)) (node (lf 88521357615247) (lf 15503843527) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 12416524425) (lf 114912858300559) (lf 68727329366077) (lf 117659958689846))) (node (node (lf 97316511015053) (lf 93091568025198314593337364) (lf 1777753) (lf 3244363)) (node (lf 7969822190145161576584) (lf 68723570860077) (lf 1777825) (lf 3424633)) (node (lf 88521357631641) (lf 15638012041) (lf 110016824868412175078228012) (lf 126454307012636)) (node (lf 3288703019) (lf 114912858284177) (lf 3416479) (lf 128655343566906)))) (node (node (node (node (lf 1630351) (lf 133054732320846) (lf 1630351) (lf 1630351)) (lf 97318524477583) (lf 119861130461395) (lf 3227941)) (node (lf 46732801122323) (lf 101167352135846) (lf 51133398212635) (lf 3473755)) (node (lf 119859250954395) (lf 581699) (lf 2007269) (lf 85771570872336)) (node (lf 1876149) (lf 6241755211) (lf 134706483585203) (lf 1425443))) (node (node (node (lf 2885804043) (lf 14630748250) (lf 2885804043) (lf 2885804043)) (lf 97318323159184) (lf 16443449557) (lf 3391797)) (node (lf 47832446984211) (lf 466985) (lf 68725718605909) (lf 3457383)) (node (lf 1302559) (lf 56630687899719) (lf 62129454243881) (lf 85772107743256)) (node (lf 3288670247) (lf 1695823) (lf 112434676543674628493180980) (lf 14362722390))) (node (node (node (lf 11745239183) (lf 133056611369066) (lf 11745239183) (lf 11745239183)) (lf 133603213631667) (lf 12617996333166656897046) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 6376087631) (lf 3457393)) (node (lf 87971601760398) (lf 5973286983) (lf 129207851638955) (lf 10201563160)) (node (lf 58827831877675) (lf 114363102445710) (lf 1711436585662906428) (lf 126456051843126))) (node (node (lf 114910844559501) (lf 16443154611) (lf 5973385241) (lf 3457359)) (node (lf 50029859676187) (lf 4094009373) (lf 63229100089443) (lf 3187075)) (node (lf 10805829785) (lf 58829979623499) (lf 130307430383788) (lf 10469998620)) (node (lf 4094042157) (lf 941365585509941392) (lf 3547567) (lf 13825065027)))) (node (node (node (node (lf 891803995751956616) (lf 15369683030) (lf 891803995751956616) (lf 891803995751956616)) (lf 96768768688270) (lf 1744981) (lf 3162407)) (node (lf 117108525703317) (lf 100617260679318) (lf 12765570287955625000986) (lf 3293533)) (node (lf 85835946946058649289785356) (lf 630857) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 1324087979945549858) (lf 7315628109) (lf 134156727763122) (lf 14362001443))) (node (node (node (lf 5033517067) (lf 15705350250) (lf 5033517067) (lf 5033517067)) (lf 32439150206995) (lf 9003002018649834406036) (lf 3506487)) (node (lf 100615985504407) (lf 101717107875993) (lf 68725718491165) (lf 3260777)) (node (lf 18144022421519) (lf 118211393167559) (lf 7584161833) (lf 100065759117336)) (node (lf 7046897705) (lf 44535523106831) (lf 7852597305) (lf 15436464230))) (node (node (node (lf 113811198713999) (lf 16241361010) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 119311441748119) (lf 3195205)) (node (lf 119307280490633) (lf 103366643761306) (lf 6375989279) (lf 3391859)) (node (lf 18144022470673) (lf 14027399367) (lf 129207784521898) (lf 100066027552796)) (node (lf 102816082665643) (lf 62127843434569) (lf 3187075) (lf 12214829110))) (node (node (lf 7674566190327676371080) (lf 12685058197) (lf 119311441764505) (lf 3162451)) (node (lf 50029859659795) (lf 103916399599773) (lf 133606435250403) (lf 3416479)) (node (lf 10805813393) (lf 99739700883462732043010058) (lf 62129454063665) (lf 102265185058846)) (node (lf 12684992683) (lf 63228026200147) (lf 3178773) (lf 15435874371))))) (node (node (node (node (node (lf 1161964990027153418) (lf 117661569302606) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 15906250925) (lf 102157552558725185994768402) (lf 3359007)) (node (lf 1812111379) (lf 31339772698647) (lf 14564270233) (lf 3424599)) (node (lf 50031738707979) (lf 4094042145) (lf 827491) (lf 3383707)) (node (lf 811043) (lf 129207314800843) (lf 1990771) (lf 10604027934))) (node (node (node (lf 13490069641) (lf 14362312790) (lf 13490069641) (lf 13490069641)) (lf 7583703085) (lf 7852499029) (lf 3162411)) (node (lf 17044108140563) (lf 3825655833) (lf 121510733373595) (lf 3162467)) (node (lf 121508719730843) (lf 1745101) (lf 127558852821190) (lf 9664503824)) (node (lf 12282306727) (lf 14832771277) (lf 8389566579) (lf 917539))) (node (node (node (lf 112161730035853) (lf 1015909) (lf 112161730035853) (lf 112161730035853)) (lf 63225878437907) (lf 52232775721031) (lf 3473723)) (node (lf 12282224791) (lf 33539064422427) (lf 14832853149) (lf 3539307)) (node (lf 10551960966121102950414) (lf 15503794375) (lf 59930564976683) (lf 119856968712216)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 206715971371064) (lf 102266795671606))) (node (node (lf 1187857) (lf 7852204085) (lf 972895731106496662) (lf 3293511)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 14832771233) (lf 3252619)) (node (lf 2214830105) (lf 15638077641) (lf 68727060930637) (lf 119857237147676)) (node (lf 128654538801323) (lf 14027448525) (lf 3293443) (lf 12483076154)))) (node (node (node (node (lf 1630345) (lf 126457662455886) (lf 1630345) (lf 1630345)) (lf 8707709976289488486540) (lf 133605092925651) (lf 3522847)) (node (lf 3422773267) (lf 1396146124410372118) (lf 52233044189259) (lf 3342681)) (node (lf 120409073885339) (lf 175925887369248) (lf 1876195) (lf 3506559)) (node (lf 1876137) (lf 128657491869899) (lf 1666395641519816754) (lf 10604118046))) (node (node (node (lf 110511187435657) (lf 128657491050586) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526737) (lf 16443416787) (lf 3162419)) (node (lf 47832447000599) (lf 3825639449) (lf 120960977551514) (lf 3359079)) (node (lf 8117414157133615939724) (lf 1630279) (lf 127008761233574) (lf 9664593936)) (node (lf 15503581351) (lf 14832738445) (lf 8389566549) (lf 12483674170))) (node (node (node (lf 43432789794827) (lf 133056342933606) (lf 43432789794827) (lf 43432789794827)) (lf 102816619602099) (lf 52232641470487) (lf 3408193)) (node (lf 963870386419859607) (lf 1414163272302936090) (lf 14832738461) (lf 3375473)) (node (lf 87421577519247) (lf 15503909063) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 15637881001) (lf 114363102478534) (lf 68727329235005) (lf 119858981978166))) (node (node (lf 114908697059469) (lf 12416622771) (lf 5973401685) (lf 3293515)) (node (lf 7969822190145161560200) (lf 68723570860061) (lf 1712289) (lf 3449251)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 130307900154029) (lf 128653330300956)) (node (lf 4094009387) (lf 14027448465) (lf 3449251) (lf 12483166266)))) (node (node (node (node (lf 1368215) (lf 13825441870) (lf 1368215) (lf 1368215)) (lf 792729753094504590) (lf 133055269994707) (lf 3260709)) (node (lf 29139004497941) (lf 101167352135830) (lf 52232909905995) (lf 3490139)) (node (lf 119859250970779) (lf 614467) (lf 1892455) (lf 86871082516496)) (node (lf 125356406571176) (lf 7315497035) (lf 133605898215603) (lf 12214255651))) (node (node (node (lf 5033287691) (lf 15435874405) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 16443482325) (lf 3359031)) (node (lf 47832447049751) (lf 466969) (lf 68725718605901) (lf 3506535)) (node (lf 18144022454295) (lf 56630687948871) (lf 7047274569) (lf 86871619387416)) (node (lf 3825541159) (lf 44535523139655) (lf 134706483601589) (lf 14631157850))) (node (node (node (lf 13892722831) (lf 15704490090) (lf 13892722831) (lf 13892722831)) (lf 102266796671155) (lf 12617996333166656798742) (lf 3522881)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 6376087583) (lf 3482023)) (node (lf 87421510402190) (lf 7047028807) (lf 129758144512202) (lf 86871887822876)) (node (lf 58827831861259) (lf 113813011087502) (lf 1711436585126035516) (lf 128655075131446))) (node (node (lf 97317584773257) (lf 12685090997) (lf 5973286937) (lf 3490127)) (node (lf 50029725442067) (lf 8389107757) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 10805829777) (lf 58829979639883) (lf 62129722695761) (lf 10603487262)) (node (lf 7315267629) (lf 1728595) (lf 3383707) (lf 14362001475)))) (node (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 96768768655502) (lf 5973385299) (lf 3211559)) (node (lf 117110136316053) (lf 1515577) (lf 12765570287955624935450) (lf 3342685)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 1324114368224616482) (lf 14027432139) (lf 1099011914909499570) (lf 14630469667))) (node (node (node (lf 95118293082253) (lf 917605) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 1761367) (lf 3522871)) (node (lf 118208171548823) (lf 101717040857256) (lf 12839352759550854397980) (lf 3359083)) (node (lf 52229017165847) (lf 127007486189767) (lf 108807456308923179341512744) (lf 102264782405656)) (node (lf 89464347826477860678582280) (lf 43435743043599) (lf 7852466233) (lf 15704899690))) (node (node (lf 11745353871) (lf 3825639475) (lf 119311441649815) (lf 3227973)) (node (lf 119309428007061) (lf 102816283967642) (lf 12913148743045081579550) (lf 3424627)) (node (lf 2214846493) (lf 14564270279) (lf 1941613) (lf 102265050841116)) (node (lf 129204361732267) (lf 62127843434513) (lf 3195139) (lf 12482797626))) (node (node (lf 7674638247921714299016) (lf 16443220149) (lf 14564384969) (lf 3195219)) (node (lf 32437673615371) (lf 103916332548268) (lf 128658297356515) (lf 3441021)) (node (lf 10805780625) (lf 99740291233316286277107722) (lf 1657386792527921232) (lf 10603749406)) (node (lf 11611234445) (lf 63228026216531) (lf 3211543) (lf 15704342595))))) (node (node (node (node (node (lf 1171593) (lf 119860592590926) (lf 1171593) (lf 1171593)) (lf 12684992653) (lf 102158438002440724053245970) (lf 3440927)) (node (lf 1812127763) (lf 1396146674501828646) (lf 977398781112287384) (lf 3490135)) (node (lf 85232590957988797898440714) (lf 3825606689) (lf 860261) (lf 3408255)) (node (lf 10773348927599370633250) (lf 119860593524939) (lf 64329148555347) (lf 15369224222))) (node (node (node (lf 11342651529) (lf 14630559834) (lf 11342651529) (lf 11342651529)) (lf 3288670225) (lf 6241820693) (lf 3244331)) (node (lf 30238247673875) (lf 466999) (lf 120410684874907) (lf 3260771)) (node (lf 121506572181645) (lf 1876173) (lf 127558852821158) (lf 15369109520)) (node (lf 127005875314855) (lf 15906513101) (lf 7852679253) (lf 16241279011))) (node (node (node (lf 1171471) (lf 1876092) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 52232775720983) (lf 3522875)) (node (lf 14429708439) (lf 32439015923739) (lf 121510733455517) (lf 3244397)) (node (lf 10551960965571011592206) (lf 127008023109831) (lf 1630362445917470794) (lf 10201374744)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 206715166064696) (lf 12214362166))) (node (node (lf 44533509398543) (lf 4094074901) (lf 118761685827734) (lf 3342663)) (node (lf 7969822190145161576596) (lf 8389107771) (lf 1810593) (lf 3375481)) (node (lf 2214830097) (lf 15638143177) (lf 68727060930605) (lf 10469810204)) (node (lf 128655344107691) (lf 114912858316945) (lf 3326211) (lf 15369453626)))) (node (node (node (node (lf 1237135) (lf 128656685744206) (lf 1237135) (lf 1237135)) (lf 97318524510375) (lf 133605361361107) (lf 3178789)) (node (lf 5570256915) (lf 100617327796375) (lf 51133398278219) (lf 3359067)) (node (lf 120409073901723) (lf 175925618933792) (lf 1908965) (lf 3539327)) (node (lf 1482925) (lf 1679437) (lf 1666395641519685682) (lf 133051511095326))) (node (node (node (lf 900812294652559497) (lf 14630649946) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524493969) (lf 14295916693) (lf 3277107)) (node (lf 30238650327059) (lf 466997) (lf 120410617757850) (lf 3408231)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 1908841) (lf 133050571571216)) (node (lf 15503646887) (lf 15906480269) (lf 8389566517) (lf 1425475))) (node (node (node (lf 1216014781417381898) (lf 15436054630) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 133602945179827) (lf 47834326425623) (lf 3440961)) (node (lf 1253401) (lf 1414162721943142426) (lf 995415378645057692) (lf 3408241)) (node (lf 87971601793174) (lf 1646665) (lf 130307900334283) (lf 10201464856)) (node (lf 15637749897) (lf 936862535504150670) (lf 1711436585663037532) (lf 12214640694))) (node (node (lf 114908697059465) (lf 12685058227) (lf 5973401673) (lf 3342667)) (node (lf 1269787) (lf 4094074909) (lf 120960776274080) (lf 3473785)) (node (lf 10805829789) (lf 1663051) (lf 130307833233612) (lf 10469900316)) (node (lf 3020251149) (lf 14027432081) (lf 3482023) (lf 133053390143546)))) (node (node (node (node (lf 1630359) (lf 119861129461846) (lf 1630359) (lf 1630359)) (lf 96768768688294) (lf 133055538430163) (lf 3309861)) (node (lf 10182981059645284720658) (lf 828762948696850582) (lf 50033349713947) (lf 3178845)) (node (lf 1286173) (lf 680003) (lf 57731273482311) (lf 9663963152)) (node (lf 1368103) (lf 6241787981) (lf 134156727894226) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 14832803989) (lf 3408183)) (node (lf 10256777044238889312274) (lf 3825541145) (lf 68725718605853) (lf 3539303)) (node (lf 18144022454287) (lf 12027664488512367419458) (lf 7047274537) (lf 10200834072)) (node (lf 3825606697) (lf 52232238784587) (lf 134705476960436) (lf 1425509))) (node (node (node (lf 96217938927759) (lf 16241279088) (lf 96217938927759) (lf 96217938927759)) (lf 133053122248883) (lf 12617996332616565440534) (lf 3547567)) (node (lf 101715094462613) (lf 103366643826858) (lf 6376054863) (lf 3539313)) (node (lf 1318945) (lf 5973352521) (lf 129758144512170) (lf 10469269532)) (node (lf 10994520700901422022666) (lf 1712209) (lf 3129438) (lf 12214730806))) (node (node (lf 114910844690577) (lf 12416622741) (lf 12691760790363645214744) (lf 3539279)) (node (lf 50031738724379) (lf 8389107741) (lf 106994141352965631956762658) (lf 3375485)) (node (lf 88521223381137) (lf 50033081278475) (lf 62129722695729) (lf 11678236702)) (node (lf 7315365933) (lf 50033618231379) (lf 3244303) (lf 14630469699)))) (node (node (node (node (lf 22541666230281) (lf 128657222615126) (lf 22541666230281) (lf 22541666230281)) (lf 96218677297294) (lf 6241820755) (lf 3309863)) (node (lf 116560313385109) (lf 3825655861) (lf 12765570287405265141786) (lf 3211615)) (node (lf 103914386186389) (lf 1679561) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 100617059377319) (lf 14832738507) (lf 1099011914909499570) (lf 1876003))) (node (node (node (lf 112710479126669) (lf 1876080) (lf 112710479126669) (lf 112710479126669)) (lf 32439284424723) (lf 52232775721043) (lf 3359035)) (node (lf 12282175639) (lf 101716906541208) (lf 12839492372788570325020) (lf 3391851)) (node (lf 17044242358287) (lf 13893181639) (lf 128108407095464) (lf 10201096216)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 7047159865) (lf 1425520))) (node (node (lf 13892837519) (lf 4094074931) (lf 118211661586583) (lf 3293509)) (node (lf 119307817394313) (lf 1548349) (lf 14832836817) (lf 3539315)) (node (lf 18144022437905) (lf 15638012103) (lf 68727060930667) (lf 10469531676)) (node (lf 129205167038635) (lf 62127843418129) (lf 3227907) (lf 113262180548666))) (node (node (lf 7674638256168252850316) (lf 1499191) (lf 14564384921) (lf 3342675)) (node (lf 50029859659787) (lf 103915929829532) (lf 133056343867619) (lf 3473789)) (node (lf 319523) (lf 120410416455883) (lf 1657386792527921200) (lf 113260301500446)) (node (lf 15906218155) (lf 50033618214931) (lf 3490073) (lf 917571))))) (node (node (node (node (node (lf 1237129) (lf 13825253454) (lf 1237129) (lf 1237129)) (lf 15906349229) (lf 102158438020455122562727954) (lf 3473695)) (node (lf 3422740499) (lf 1396146674501828630) (lf 1794139) (lf 3539287)) (node (lf 102815008792731) (lf 175925887434800) (lf 893029) (lf 3441023)) (node (lf 1417385) (lf 128656686547147) (lf 63228563054643) (lf 126454441230366))) (node (node (node (lf 13490135177) (lf 15369715802) (lf 13490135177) (lf 13490135177)) (lf 7583703081) (lf 14564368595) (lf 3309867)) (node (lf 30238650343447) (lf 3825655849) (lf 120960977617098) (lf 3309923)) (node (lf 8117288054694580748428) (lf 1876181) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 12282355879) (lf 14027432077) (lf 7852679221) (lf 1015843))) (node (node (node (lf 17043571204107) (lf 128658296356966) (lf 17043571204107) (lf 17043571204107)) (lf 92487031301390908245950482) (lf 48934106488855) (lf 3350935)) (node (lf 118209782210711) (lf 1414163272303001642) (lf 121510733389981) (lf 3309933)) (node (lf 88521357615255) (lf 14430101703) (lf 1630362445917470762) (lf 15369175064)) (node (lf 15637815465) (lf 114912858300615) (lf 68727329366109) (lf 113261912113206))) (node (node (lf 82209907429036952849072136) (lf 7852236853) (lf 118211594469526) (lf 3162443)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 1777873) (lf 3408249)) (node (lf 2214797329) (lf 14564270217) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 1417261) (lf 14027448521) (lf 3350935) (lf 126456320278586)))) (node (node (node (node (lf 1368207) (lf 13825343566) (lf 1368207) (lf 1368207)) (lf 97318524510351) (lf 133605361377491) (lf 3195173)) (node (lf 5570453523) (lf 828762948696850582) (lf 51133398278171) (lf 3391835)) (node (lf 119857371906203) (lf 1441184869865881632) (lf 1941733) (lf 83572547584016)) (node (lf 1876141) (lf 5436448843) (lf 1666395090623021106) (lf 10604216350))) (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 97318457409704) (lf 14832836821) (lf 3309875)) (node (lf 47830836371475) (lf 3825541145) (lf 1810525) (lf 3424615)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 7584161895) (lf 9664692240)) (node (lf 1384489) (lf 8707854109071898132620) (lf 7852433461) (lf 13825851470))) (node (node (node (lf 10671497359) (lf 15704391786) (lf 10671497359) (lf 10671497359)) (lf 133603213615283) (lf 12617996333166656897094) (lf 3473729)) (node (lf 48930482233367) (lf 103916399648939) (lf 6376087639) (lf 3441009)) (node (lf 87971601793166) (lf 5436416071) (lf 130307900137643) (lf 133051108442136)) (node (lf 1400875) (lf 114363102478478) (lf 1711436585663037500) (lf 15369420854))) (node (node (lf 114908697043081) (lf 12148170901) (lf 5973401625) (lf 3359055)) (node (lf 32437673631771) (lf 8389107765) (lf 1859683) (lf 3539321)) (node (lf 88521357598865) (lf 50033081294923) (lf 130307833233580) (lf 133051376877596)) (node (lf 7315234859) (lf 14027399313) (lf 3514795) (lf 12483264570)))) (node (node (node (node (lf 1630375) (lf 14362124374) (lf 1630375) (lf 1630375)) (lf 792729753094504590) (lf 133055538446547) (lf 3326245)) (node (lf 99516339658901) (lf 101167352037526) (lf 12765570287955625001034) (lf 3244381)) (node (lf 51129505521691) (lf 811075) (lf 57731273252903) (lf 11678122000)) (node (lf 56628540153895) (lf 7315529805) (lf 134156727894194) (lf 13825064995))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 16443416725) (lf 3424567)) (node (lf 10671562903) (lf 101717107974297) (lf 68725718556701) (lf 3178857)) (node (lf 52229017165851) (lf 12027736550504451858498) (lf 7584161865) (lf 11678187544)) (node (lf 3288670217) (lf 52232238784583) (lf 7852597337) (lf 1876142))) (node (node (node (lf 113810124972175) (lf 1015920) (lf 113810124972175) (lf 113810124972175)) (lf 133053390684339) (lf 119311441748167) (lf 3178821)) (node (lf 119307280507017) (lf 103366643826842) (lf 6376054815) (lf 3359091)) (node (lf 18144022470681) (lf 7047094345) (lf 129758144315562) (lf 11678220316)) (node (lf 10994736873683535806474) (lf 62127843434573) (lf 3162371) (lf 133053121708086))) (node (node (lf 6493974569610265067656) (lf 16443187381) (lf 14564384981) (lf 3244369)) (node (lf 32437673615379) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3391869)) (node (lf 10805813401) (lf 58829979607051) (lf 62129722499121) (lf 100066161770526)) (node (lf 11879686315) (lf 63227757764691) (lf 3457297) (lf 1876035)))) (node (node (node (node (lf 10268844169) (lf 14362214486) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 6241853525) (lf 3326247)) (node (lf 116560313417877) (lf 3825655861) (lf 121510733439179) (lf 3318163)) (node (lf 121506572230805) (lf 1745097) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 11745435815) (lf 15906480331) (lf 133605831098546) (lf 15435874339))) (node (node (node (lf 94568470151309) (lf 16241279077) (lf 94568470151309) (lf 94568470151309)) (lf 63225878470707) (lf 48934106587207) (lf 3391803)) (node (lf 14429659287) (lf 1531963) (lf 14832853205) (lf 3441003)) (node (lf 10551960966121102983190) (lf 127008023060679) (lf 1925227) (lf 113259898847256)) (node (lf 12416524455) (lf 12322785372643846045710) (lf 206715971502168) (lf 16241770610))) (node (node (lf 13892968591) (lf 7852171315) (lf 118761685926086) (lf 3342661)) (node (lf 119309428007049) (lf 4094124085) (lf 1810649) (lf 3277173)) (node (lf 2214846489) (lf 13490512009) (lf 62129722712141) (lf 113260167282716)) (node (lf 129205167055019) (lf 62127843385361) (lf 3260675) (lf 117660227125306))) (node (node (lf 7674638256168252850312) (lf 31339772796967) (lf 119311441666201) (lf 3359063)) (node (lf 50031738740763) (lf 4094107697) (lf 133056612303075) (lf 3539325)) (node (lf 352291) (lf 129206509478091) (lf 1657386792527724592) (lf 117658348077086)) (node (lf 12685025453) (lf 63227757748243) (lf 3244315) (lf 16241279043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5a42dc40f08bd 0xc5c28c485d8452 0x1644230485f8622 0x60c28d45918526) (w 0xd84194486182fa 0xf4c1ac83ce90c7 0x219e195851890cb 0x1602434c0bf08c9)) (q (w 0x1c0c355486b90ba 0x180e381860290db 0x1c0c324486f8c92 0x21ce07f813e90e3) (w 0x16443ac3e5079d 0x194e2f8865290ef 0x182418685ef0ca1 0x21e607682d68ca3))) (q (q (w 0x193443dc6eb0dd1 0x1ba437586ce90fb 0x21fe114830c8dd3 0x1192440c4f90a45) (w 0x22161e88883801a 0x16fa443c47f0651 0x3fc3f348898a5e 0x1c2c2ea488b9052)) (q (w 0x1824447c5ef111b 0x1752449c1431123 0x1b9444ac5f30e02 0x226638186e4912f) (w 0x1b9244dc7030e01 0x222428c889d90da 0x1c0c31e489f8a5e 0x197434f86149143)))) (q (q (q (w 0x170a451c31b030a 0x21f418648a5912e 0x17b435848a78b86 0xf42455c51f1153) (w 0x226c37248ad801e 0x22be44b88889137 0x18ca458c6e50b81 0x2f414948999132)) (q (w 0x22d600683d29167 0x14f245bc383094d 0x103c25348b98382 0x218e1cd88629177) (w 0x1c0c36548bd87a2 0xca2460c701117f 0x5421f2c3e507d2 0x17c430543e9802a))) (q (q (w 0x230e0e785548c17 0x15a430886e30d89 0x77c10e4569830a 0xa4a463c1a7118b) (w 0x69c14b48c984a2 0x231a466c0bd1197 0x3b416c48c780be 0x234612882d4919f)) (q (w 0x113a469c2e30ed9 0x77c3bc48d58656 0x28414948d78eea 0x236e05b815091b3) (w 0xf4a46ec0ff0281 0x72c14848bd917a 0x23860d2852911bf 0x1602435c52f10d5))))) (q (q (q (q (w 0x6ac29448e38b7a 0x239e1f583d091cb 0x18aa474c17302a1 0x614123860d0de2) (w 0x18ae0638152848f 0x1652475c2a50509 0x23b620584610862 0x16d2477c2e5060d)) (q (w 0xb9c2e748f184ee 0xd8423248f38b5a 0x22fc35548f586b2 0x1ba42be48f78af6) (w 0x157429788f98b8a 0x21e616e887891f7 0x218a47ec8a10c91 0x1b8c32d48ff884e))) (q (q (w 0x12ec18d86971203 0x240e0d485248d2f 0x1f22482c0bb02a1 0x241e0a680b90176) (w 0x1bd2484c061029d 0xae4070490b8be6 0x243e3698670921b 0x18da339c6a10ce5)) (q (w 0x1be432545eb8bd6 0x244618586378dee 0x1a32489c4cf0f01 0x1be431f49158e06) (w 0x246648a86f4922f 0xca248dc5e70cbd 0xd141e5491d87ce 0x2476260891c923f)))) (q (q (q (w 0x221a490c7070ba9 0x184402488788f2 0x135440a49238f66 0xf8c194492589a2) (w 0x1e3c26b8822924f 0x1df426b88029253 0x136426a877e9257 0x133c3e5492b9256)) (q (w 0x1c0c319492d8f92 0x24be43e85c28c67 0xa24498c6330c91 0x24d611982c89267) (w 0x1814341c6eb0d05 0x24e6381867e926f 0x1c22302c5eb0c09 0xa943e4493b8da6))) (q (q (w 0x24fe0d48298927b 0x18224a0c6f90ded 0x21c433f45ef8bde 0x250e03082188c13) (w 0x184c12485e10c59 0x251640c81928bc3 0x64a4a3c6570635 0x179c30b4949908a)) (q (w 0x14442cb45e7830a 0x4340a946178a16 0x25360ef85569297 0x19ba4a7c4f90aa9) (w 0x1be434749518e06 0xf42340c68112a7 0x243c3034955868a 0x1dd426b87b08c0f)))))) (q (q (q (q (q (w 0x1e1426b881892af 0x1ebc26c877492b3 0x244e489877e92b7 0x244c26b84d31029) (w 0x25760d4821c9227 0x1dc24afc3fb1051 0x1c024b0c2e505c6 0x21c62ea830b10e2)) (q (w 0xb8c3b4496385ea 0xbd43e049658fce 0x14bc28e49678eae 0x25ae328814292d3) (w 0x1e344b6c4f10f11 0x25c6137809e92df 0x25ce28585110b29 0x1f9c3c380ef0ed1))) (q (q (w 0x1c2e350870a92eb 0x1aea4bbc5ed0da1 0x25ee37289798e06 0x1b6a4bec34907a1) (w 0xe6c1c446db8dd6 0x260645f86ba92ff 0x1b5a4c1c97b0b81 0x261e32489858e06)) (q (w 0xaea4c4c34707a1 0xe1a4c5c187031a 0x263625484ad073a 0x17444c7c6370611) (w 0x1bd24c9c2f51323 0x265e2a2899592f2 0xca24ccc9850d95 0x1be431a499b8812)))) (q (q (q (w 0x242c36b499d8db2 0x267e37285c49217 0x2686135827305ad 0x17344d1c9410dcd) (w 0x4340a749a58b82 0x26a647e82c8934f 0x1bc42eb49ab8612 0x614001860d135b)) (q (w 0x26c62d285c2935f 0x1b624d9c2dd05ad 0x261437249b58df2 0x162c4ce8286936f) (w 0x170c22282869373 0x17cc2f486e50c6a 0x170a222c6d70db2 0x112c21e82871132))) (q (q (w 0x1ab2222c4450b1a 0x382225c6d90df2 0x168c3c745e9823a 0x2266119828e8db3) (w 0x175e2ec85d70005 0x17662f986bb0a8d 0xf4235dc9410d99 0x168c2c649bb802a)) (q (w 0x26fe0fb81e4937b 0xb9418488fd0595 0x270e15287a89383 0x19124e2c23f0599) (w 0x27164e285f18be2 0x1bd227ec50b09f9 0x1740a849c79142 0x272e2ad85549393))))) (q (q (q (q (w 0x87431e81cf0595 0xe0c1e9463d8be6 0x273e2d18444939b 0x17124e8c2a50619) (w 0x22fc33749d38a5e 0x17b62f6864e8cdf 0x86a45fc1cf0439 0xb8c4d549d5802e)) (q (w 0x275e0ef82189357 0xc342f6c5ed0da1 0x8fc4d546d18afe 0x276e11f858e93b3) (w 0x27761848931050d 0x190c4efc6d30d81 0x7e40ff821893c3 0x27960de821893c7))) (q (q (w 0x1af24f3c23f0591 0x18d631a86bd8df2 0x278616589e10a8d 0x19e24f4c5f1058d) (w 0x100c32b86798de2 0x1bc433349eb8636 0x199e18d83790cae 0x24724f6c5a31025)) (q (w 0x21743de491d897e 0x27c62ae85d293df 0xf424f9c85d0af9 0x11dc19449f589d6) (w 0x27de23384610672 0x27e623d833908c9 0x1aba4fdc55d0afd 0xd141e949fd8dd6)))) (q (q (q (w 0x280626084aa93ff 0x129a501c4c10651 0x5c2334a058982 0xca2504c013140f) (w 0x1841e74a0b885e 0x283e2758150941b 0x1182508c01708c9 0xe742544a1386b6)) (q (w 0x285e0c68230942b 0x119250cc47708c9 0x11ec19448ff91fe 0xd1c2334a1b88ee) (w 0x287e4db85c2943b 0xaf2510c4e90299 0x26dc2c64a23830e 0x1622512c5a30b86))) (q (q (w 0xca236bc5f30dae 0x12fc5014a278852 0x28ae23785c29453 0x117a516c4e5029d) (w 0x265c2e94a2f878e 0x28c64ef8548932f 0xf4a493c3e7124d 0x13444134a3380c2)) (q (w 0x1bd42e94a359012 0x13443d945f38be6 0xc4d68656946f 0x28dc3d749ad8636) (w 0x8d411e89ae946f 0x1f2c26887c69473 0x1cfc26887429477 0x28fe2778596947b))))))) (q (q (q (q (q (q (w 0x200a520c2510531 0x290e4928805099e 0x291640c84d51011 0x291e3d784d50f61) (w 0x228a524c25105b5 0x2072525c5ad0b56 0x1c72526c80d09aa 0x203a527c71f09aa)) (q (w 0x1f82528c81f09aa 0x20a2529c7df099e 0x1eca52ac81b099e 0x1d0a52bc7b1099e) (w 0x1cda52cc741099e 0x296e14387a90546 0x297640f84cf1059 0x13ea52fc173029d))) (q (q (w 0x103c23044fb8a16 0x21a6443886894c3 0x12a4531c4330b29 0x26a41854a65881a) (w 0x299e1c183ca9353 0x1ee419987af124e 0x29a619587b709f2 0x612509ca1308cd)) (q (w 0x8644f745e18bc2 0x28542564a6b843e 0x135c054813e942b 0x29be2d188a494db) (w 0x125c538c9530e09 0xdd44d64a738baa 0xd642944a7586de 0xe1c2534a7786c6)))) (q (q (q (w 0x29ee17a830894f3 0xb5a497c92f0611 0xb142c74a7d821a 0x17cc34642c58a96) (w 0xb6a346c4970be7 0x29fe08684ad0aa2 0x19da540c55d0a89 0x24061f0831b1202)) (q (w 0x26b2541c3550836 0xca2542c3fd07ea 0x126a543c4830902 0x1a4a544c37301e2) (w 0x1b4c348488f911e 0x3bc09f46c18d82 0xca420483849517 0x204002807c951b))) (q (q (w 0x2a461a28466951f 0x38a4f2c9e50439 0x13ac04c8a938016 0xf4c3ab892709ce) (w 0x12641b684b5079e 0x1cdc050888f093a 0x504536813f008a 0xfec3db87c11122)) (q (w 0x21741864a9581da 0x1c0c276864907d6 0x1754537870108d2 0x1cdc15985c4952f) (w 0x2a6e0b781509533 0x15f243ac37d10e9 0x6142988a9d844e 0xc6c32e869f0c2a))))) (q (q (q (q (w 0x174c210826705e6 0x14c636586f50b9a 0xc2254fc2510b2d 0x54a550c2ef04c6) (w 0x2a842e74aa38186 0x14e454e4aa185de 0x2a961198598953b 0xb7416c4aa78b42)) (q (w 0x2aae30282869553 0x1c2e2ea870b0d09 0x22444394aad88a6 0x2ac638285d4955f) (w 0x2ace0d182b9052d 0x1bde37b86f90e09 0x2ade2e68ab58baa 0xc6a04dc09b01cd))) (q (q (w 0x39439b465f8cbe 0x2aee37a85ce9573 0x148c55ec0170a49 0x2b060c3853d157f) (w 0xc8c27c8ac38ae2 0x175449d86b0958b 0x14bc49dc5190d63 0x30439b4ac78f7a)) (q (w 0x146444e85c49593 0x22763dc87bd0a5e 0x175231bc6370ba5 0x2b1c3dc47098e12) (w 0x23de47b8518958f 0x2ab2565c6a10d09 0x1bdc2e94aad8166 0x12d43ab4acd8baa)))) (q (q (q (w 0x2b463698708959f 0x7f42ac84ef1275 0x1edc3de85710a5e 0x2b4e3d784d10646) (w 0x13b425785310f81 0xf6c1eb871702f6 0x1c0c365857b07aa 0x1eb429785190d56)) (q (w 0x1aae23487b50f22 0x175416685f10e19 0x2224374857a859b 0x2b5e3298a7a95ab) (w 0x1c3456cc6550c75 0x118256dc5d5050e 0x286c56ec45f002a 0x2b8619187b715bf))) (q (q (w 0x2b8e1e780110795 0x21ac460c8c10ba9 0x2b8c1ea83eb0f7a 0x1ebc1998ad295cb) (w 0x1ee457087b115ca 0x2b960bd84ec95a7 0x1ecc5708a5715a5 0x28741a388b495a7)) (q (w 0x175444d85c0916b 0x1bdc2e74ae19386 0x1eac17286f78baa 0x1ef42978ae104a2) (w 0x2b743e08a5715cf 0x16542cf85a10862 0x1ee42ad8ad30a9a 0x2b4c25f84a695a7)))))) (q (q (q (q (q (w 0x1f045238ae695d3 0x167c2d0843115ba 0x2ba42a683830b2a 0x2b4e3dc855b15a6) (w 0x782573c01502a5 0xb543d54ae985a6 0x1edc5628ad295d7 0x2b4e234845e958b)) (q (w 0x2bb600b8015052d 0x1edc577c2710b69 0xccc23087b095e3 0x1abc2e2851908d2) (w 0x28438186eb0dca 0x175456d87010e0e 0x2bce29787a91386 0x1d5c3ba816b0255))) (q (q (w 0x217425a80ed01fe 0x19142be85d30592 0x1c0c32a86cb0dea 0xb942ea87010e1a) (w 0x93412887ab05f6 0x1654277852f15e6 0x1ef41d6823315e2 0x1ebc26887c10f72)) (q (w 0xea41d2856b15c6 0x2b143db8329073e 0x16845704af18ab6 0x4c1494ae18a5e) (w 0x2b8457ac29115e7 0x1344578859911e2 0xe941cf8ae30f5e 0x2b1419487b90f7a)))) (q (q (q (w 0x129c3d94ae18f6e 0xea41cf8ae115e3 0x2b863db8ac50652 0x2bbe2ca8aef0b3d) (w 0x2b145708af789f2 0xb945754ac58f6e 0x2cc09f4ae185ba 0x2be657187ae95d7)) (q (w 0xaa444bc8970b89 0x13c0a84afb8f52 0x1cdc159889695fb 0x1cda57fc46908fa) (w 0x21741598b0182f6 0x1b942be85c51607 0x5e45674b058d96 0x15f41aa885d0a62))) (q (q (w 0x1c0c3658b050af6 0x2bfc27685d50e02 0x1ecc57187af09a2 0x1ed43c887ad081e) (w 0xe343dc87bd0a5e 0x1a8c3788656959f 0x16ac27b8aff8636 0x15ec444851907b2)) (q (w 0x1a8436586e50d66 0x113c33f86850e06 0x23da33fc3330a5e 0x1a7c1ed86a709ee) (w 0x1cdc0bd865d0e2e 0x11ac23784ed0636 0xccc33f846908da 0x1ec457187af148e))))) (q (q (q (q (w 0xea41d287c1159e 0x1e443d6838d073e 0x156c29f85830f6a 0x1ef42978ac507e6) (w 0x94457d467f8f72 0x4b439b811308de 0x12d43ab817702da 0xdb42a68a730b2e)) (q (w 0x10b43de852f15c6 0x102c52b87b10856 0x1f0427683f30f72 0x824103840d0f66) (w 0xca421384290ae2 0x15363db867f158a 0x1a1622789391609 0x156425a836d0d19))) (q (q (w 0x5dc277875712ce 0x11b423787370d56 0x15343d783330d0a 0x13b43e0857103fa) (w 0x295c3d887bd0a5e 0x10a420687b30816 0x19fc3db8329084e 0x156c56283f30f72)) (q (w 0x1a16460857a8a9b 0x156c3de852f07aa 0x10342058a570a9a 0x2b143db867f0652) (w 0x14bc28c454d8f72 0x1aae0bd87168cff 0x156247bc1c3052d 0x5414c4acf86da)))) (q (q (q (w 0x2c260d28524960f 0x14b4585c34b0a45 0x156457484aa961b 0xca41cf83a90ad6) (w 0xc6a574c4f9081a 0xd24295465b8cb6 0x2c462968abe961f 0x22e629188b90a55)) (q (w 0x18fe31f86f91561 0x10445624b138596 0x13e445c834b090e 0x2b0a58ac54d0f6e) (w 0x1edc27c8b150646 0x14f455e4ac38a9a 0x2ba42cb85b50312 0x22e456187b3081a))) (q (q (w 0x153427c8ac50f6e 0x22d61bf88b48a9b 0x2b8a55ec01f00f1 0x2b164938ac386fe) (w 0xe045024ae98652 0x126a58ac7b3140b 0x197418d4b1781fe 0x2c6615987368cbb)) (q (w 0x171258dc4d30ba9 0x226e1548b1b1136 0x2bbc27782b31139 0x246c30f489d8f6e) (w 0x16ac15a81990636 0x1abc44485c50a36 0x1c1c38186eb0dca 0x1dd444d8b1b0e02)))))))) (q (q (q (q (q (q (q (w 0x14bc3da87910f5a 0xad63db8aef09de 0x119c15a80c715f5 0x134444e832b065e) (w 0x2c543dc87bd0a5e 0x2b74234847d0e6e 0xca41c688b50f5e 0xccc49d42b58f6e)) (q (w 0x14bc2678ae90f5e 0x2bbc27787b90f7a 0x2c5415a87b10f6e 0xc2215ac7b70652) (w 0x1f0230fc2b302c6 0x270c18442b5856a 0x22760628afc9137 0xa1a349c6a10d25))) (q (q (w 0x22bc3de48b58166 0x26421c491b8f72 0x24ee23b8adc8873 0x111c2e24afb948e) (w 0x2c563d489c3050e 0x1dd40b680c30299 0x3b407a80ff0eae 0x9443d582e50592)) (q (w 0x1b9431d8645162a 0x1c0438687030caa 0x2b1c3de852f0baa 0x53a31dc2330f72) (w 0x41c322c14d001a 0x2c5605b89c88cab 0x13bc2cc863b0f61 0x154a58dc7c10b2a)))) (q (q (q (w 0x12cc2e64b1d870a 0x195c18d8b1f8ac6 0x1a8c38186f10dea 0x175427b846d0e02) (w 0x1e443d6863b1236 0x1ef429f85830f6a 0xa6400781508c77 0x270c0ca82908caf)) (q (w 0x1abc2e0851b0536 0x1c1c38186eb0dca 0x167c27785d50e02 0x10643de852f0c76) (w 0xad43e085a10f72 0xb2258dc7b11636 0x13bc563463f8c7e 0xad2591c5951643))) (q (q (w 0x2b2258dcb1b1276 0x2c8a564c9c30566 0x12fc45b87af0666 0x1ecc15a8b238f72) (w 0x13b2592c7b11636 0x1aae1ea83db0d56 0x19c61de8ad10ce1 0x11bc1598967125d)) (q (w 0x1c5c39b815502f2 0xf541ed86ab09da 0x1ee419987bd0ce2 0x129c45b836d0f5e) (w 0xad459285a10866 0x19c63d88b1b0f66 0x1ec433884311645 0x24ec58d87b3056a))))) (q (q (q (q (w 0x12fc45b4671856a 0x24ec58dca5715a3 0xad615a867115f6 0x1262338c0ed0931) (w 0xef2538c5d514e2 0x2b040f04afb8666 0xd241c284a905a6 0x165419184331172)) (q (w 0x7e40f044338b3e 0x1edc2194ac1859e 0x13e42a987b715de 0xad62a682b5129e) (w 0x146a219c34508bd 0xacc4974b23832a 0x2c9e0248140964b 0x171c094817913e5))) (q (q (w 0x12d4076863b0eae 0x1b2c3478497093a 0x1c0438287030df2 0x1ef43e0852f0baa) (w 0x15542a9836d1582 0x1ee41f9854d0b26 0x10a421684190f66 0x18ee15a87b70652)) (q (w 0x1a3e3dc8333158d 0x1c161ea83eb10d5 0x3457082991135 0x13b41e8855102aa) (w 0x146c0ca870515c6 0xcac32486cb0d5e 0x14bc56387030dd6 0x1ef42ea87010e0e)))) (q (q (q (w 0x1ee43d8868f0f5e 0xca4214842714ae 0x165c3e084ef0f6e 0x1edc194842b0c76) (w 0x18ee52b87b1056a 0x16d2357c51111e1 0x143429e45b58a22 0x15c628785708a7b)) (q (w 0x15ba2b6c50f0ad9 0x5fc0eb456f8a1e 0x14ee282853a83af 0xcda2d8c5090b61) (w 0xc4c1bd43378622 0xde6189837886f7 0x912124c1810491 0x5f40cc42458302))) (q (q (w 0x159e28385668333 0x100a203c315080d 0xc542024403862a 0x7560bf81d4880b) (w 0xcd20cdc17d0335 0x60c27a43358622 0x13ce0c184f289eb 0x21ca27bc18309ed)) (q (w 0x2f4559470189a6 0x91e0c082468e07 0x29d2382c3151505 0xc5454247078626) (w 0x178e2f1800290e7 0xa2f2c5e50005 0x177400145db8bb6 0xe2ef80028bbb)))))) (q (q (q (q (q (w 0x6122efc60d0309 0x18440c2460d8c1e 0x184630981848c1f 0x6ea0c2c6150309) (w 0x18c413441bb8c42 0xc6e32c831a84d3 0x175226dc69d09b5 0x1be413445d58e1a)) (q (w 0x6ee37581ba84d3 0x17f22fbc6d30bed 0x1bc435145fd8d42 0x185637886188c27) (w 0x19ea30cc6f10c45 0x1bcc2ed46218de6 0x1836379860c8bb7 0x177218dc6f30635))) (q (q (w 0x1b8c30745dd8dc6 0x188e371865a8c1f 0x1ae2318c6c90d49 0x1b2400146598d92) (w 0x184636486108007 0x19aa32dc69f0cc5 0x1a7c34c46638d3e 0x178e34f85e28cd7)) (q (w 0x18a232ec69f0cb9 0x191c2f246298c8e 0x13d618b84f48bcb 0x13da279c31709e5) (w 0x140c27a44f7862e 0x13ce28184f289eb 0x13fa27bc50309ed 0x135c57544ff8a16)))) (q (q (q (w 0x19ee26b8aac8c8f 0xca4205840d0c75 0x54231dc7b7056a 0x11ac32e469989d2) (w 0x1a7e227869d88da 0x248427b86830d4e 0x160c3d687b5158e 0x18ec1c683f30a7e)) (q (w 0x2ba43d78333056a 0x1ee43db8a570f62 0xf3a350c63b0646 0xf8c1bf86a380ba) (w 0x134426987af0eea 0xf541f6886a8d4b 0x4b4137809c8d73 0x12d4076875702ee))) (q (q (w 0x125c24e8ac109da 0x15541b683a1073a 0xc8c1f985930aa6 0x3cc383412d8d4a) (w 0x132c24b84990eae 0x3ce3c887b5095e 0xc242e485cb0a61 0x108407984ed02aa)) (q (w 0x119456485c50b82 0x13bc563832b065e 0x1eb43da812d0b2e 0x14bc1c683f30f22) (w 0x194c5588953112a 0x1ae4490887b0baa 0x1ef4352870912ee 0x11f454c40f38f72))))) (q (q (q (q (w 0xcac1e5426f88d2 0x13bc1bf8ac70d93 0x4b407985970f5e 0x14bc490887b04de) (w 0x1ef438489770d72 0x1a943dc8ab112a6 0x2b242c889c281e7 0x3cc2d086af0b82)) (q (w 0x14bc490887b04de 0xc8c3dc87c10f7a 0x18ec15a86a50a9a 0xf12079c7b30d42) (w 0x243c24e8455027a 0x248438489530d06 0x2c842a9412d9562 0x154c5348a470702))) (q (q (w 0x103c1c087b115d2 0xad42a687b701e6 0x22e2079c63b0646 0x10341c2826f8692) (w 0xd2c20845918652 0xc8c1c088b90c77 0x154c15a87b70b22 0x3ce079854d09f2)) (q (w 0x1f022c8c37315f5 0x1eec297857b0aba 0x1702350c7bd01e6 0x15f42e786a585fe) (w 0x22544bb89410dca 0x296a369c7091562 0x17043d486ef15b2 0x28456480c70176)))) (q (q (q (w 0x295c26988ed0eea 0x1684297855d0da6 0x16543e087bd0466 0xca43dc84fb0b3e) (w 0x3cc3dd87b30f6e 0x1c244bb86a08dc7 0x2172350c3d50f72 0x2c142be846f1602)) (q (w 0x1c2444a84ed12ee 0x1ef42ae852f0d42 0x109c3d88a570f82 0x1ee437184290816) (w 0x1edc19480f30f76 0xb244e385ce8d43 0x43408487ab12c2 0x2b7429786d312ae))) (q (q (w 0x10c43e087bd0aba 0x165407682330b42 0x1a842068a650b3e 0x1ee427d87b70652) (w 0xa62350c0f30f76 0xb8c18446e3801e 0x1bc61598a7a8dd7 0xc32379c3551145)) (q (w 0x14d445146f98566 0x2254324470d8a66 0x174443c84989137 0x225455886f512a6) (w 0x23c6460857e91db 0xf424e3c2c30a91 0x178c31749f380ba 0x2b240ca82968c5f))))))) (q (q (q (q (q (q (w 0x171428e829b1386 0x104432f8355069e 0x15f411182270bce 0x22a42d685ab0af6) (w 0x1c2436986cb0dca 0x1e443d687b5112a 0x1744c44a5b8a5e 0x134c3d7877507c6)) (q (w 0x157452d84d114ae 0x1ecc3e087bd15de 0x1eec3dc84fb0f6e 0x1a841c6832301e6) (w 0x1ae452388c094b7 0x89c0c24a7587c6 0x15f434e82231507 0x1b4c3658b050b5a))) (q (q (w 0x1e443d687b5112a 0x2a661be8ae2950b 0x2b2c2768469089d 0x291c199888d150a) (w 0x1ec453a8a990f5e 0x15741f9840f0a5e 0x13043e08aef0f7a 0x1a84191838d14b6)) (q (w 0x1eec3dc84fb0f6e 0x41c09446a181e6 0x29d656c828694b7 0x167a531c42914c5) (w 0x502215c5970856 0xe241e546078c0e 0x2a044ef8708955b 0x1eca559c7bb0f7a)))) (q (q (q (w 0x291c268840b14f2 0x102c52b4ac18f5e 0x26545404aeb881a 0x259c27783730ba6) (w 0x12fc2648a630f66 0x26563e0855d095e 0x1b4a57dcab30f81 0x165455f85a10a5a)) (q (w 0x1f042ae8afb09de 0x1ecc1b987bd0f76 0x1ef43d7899514f2 0x1eec35087b70652) (w 0x13bc5594b0581e6 0x15f44748a6a9653 0x61c365877503c6 0x14b429e8895025a))) (q (q (w 0x2afc1958011002a 0x1ec41b98b291172 0xfcc206840b0f66 0x1ebc3e0855d0f6e) (w 0x3cc3dd86a10f7a 0x29ae3db8329160a 0x1324582c9671599 0x15fa595c7c1095e)) (q (w 0xf541f58b2d90ba 0x50c05785e4965f 0x2cc402e87749663 0x2a1402285370cbe) (w 0xdb41b88377079e 0x10643c887ad0f6a 0x1b2c597888d0bde 0x1ef43e0855d112a))))) (q (q (q (q (w 0xbcc2f34b3182aa 0x1b4c2e785391667 0x165455086a90b42 0x1e443da84ef09ea) (w 0x225437a86490b06 0xdb45988af09543 0x13b40aa8aa115f6 0x1ec444a86cb165e)) (q (w 0x157459585130866 0x2bc63dd87c10f7a 0xe41b88873089d 0x151c3d9832b0a6e) (w 0x277c25383cb0b8a 0x1c241b686e50d06 0x13bc57d88951242 0x1ec439b85950566))) (q (q (w 0x11dc27384810862 0x1ed45958af108d2 0x1eec3e0855d0f22 0xd241e94af18f7a) (w 0x173c2dc830895f7 0xdc40e78a8515c2 0x13bc2c98b290a8e 0x1bd432487bd0aba)) (q (w 0x1eec38489df112a 0x259c185437182aa 0x5ec0bb8a8590ba 0xcac227846f0e6e) (w 0x13b40aa83711172 0x19243658683165e 0x1ecc3d888951242 0x1034214840b084e)))) (q (q (q (w 0x1a845358af107e6 0x1f042ae87b70652 0xdc63de80f30f76 0x1eec3d789951581) (w 0x12fc2198a56932b 0x26045404a6b885e 0x22e41e884ef165e 0x129c02e836d0692)) (q (w 0x1a843db8a5712ae 0x3cc3dd87c10aba 0x11dc2194ac18f7a 0x2bac4ca8a6b1582) (w 0x1a8407987bd06e2 0x22e21b8c7b70652 0x19cc27783bd0656 0x26563db888d1566))) (q (q (w 0x29ae17285ed0615 0x2b0629c85371145 0x15fa575c4b51511 0x13bc45c4af192ee) (w 0x25e41de85450656 0x21742bf86cb12a2 0x2552595c3d507da 0x13bc2a2495580ba)) (q (w 0xfcc37a8aef12f2 0x132c4b3868d0ba6 0x2cc619187b7095e 0x259c25a85f31511) (w 0xf6c36845f38eae 0x1cdc38b885d0566 0x1b460aa817702f2 0x194c59ac85d0615)))))) (q (q (q (q (q (w 0x174c3ba86ff02e6 0x1d5c4b385f3096a 0x2cc427681550da2 0xdcc3de855d1656) (w 0x1eec1b886a10f6e 0x132c58245f381e6 0x12d456646d1895e 0xc32582c75712ce)) (q (w 0x2cc61598b2b9136 0x5dc0bc873710ba 0x13b40aa8b05166f 0xf8c3de855d0da2) (w 0x1eec1b885f30f5e 0x13bc58845f381e6 0x4ac13c809c8da3 0x6b414b4b05824e))) (q (q (w 0x1aee35d85ce9673 0x2be61b6837315f1 0x2bbc45c83f311a9 0x2be45408b3b89de) (w 0x2ac444686bd1596 0x2be63de87b70f62 0xdb41b9891f0f5d 0x2a8422b88b8967b)) (q (w 0x144c3db8ab309de 0x57c3dd87bd0aba 0x2882550c7bb167a 0x1b0424e4b3f818a) (w 0x119c27783f31502 0x3b41a580c51172 0x2cf43de87b7167e 0x3cc3dd86a109ce)))) (q (q (q (w 0x1b0455087748d83 0x139c57c847d0e6e 0x11a41b883230d42 0x17ce07987bb0be6) (w 0x1662360c5e50cf9 0x6542944aa187e6 0xcac59ec52d15f3 0xbc415889ae967f)) (q (w 0xc3402380af05da 0x19240a0813f0616 0x27bc44688950bde 0xf6c30383c085db) (w 0x8cc51f42f18092 0x17ce2f987c08c0f 0x1eec3de855d1599 0x23c62ae88f0947f))) (q (q (w 0xfb43de885d0f82 0xdc407987bb07aa 0x151c01c8378959b 0x13d41ec854506f3) (w 0x179c354866d0cbe 0x12dc2dc82230af6 0x173c18582b1055a 0x1d5c4b38a7b0ba6)) (q (w 0x15743c887ad0f6a 0x292c2e74b418f82 0x15fc57082270446 0x15142a383b3039e) (w 0x1ebc2778593065a 0x113c19583cb1172 0x1ed43db84a707e6 0x1ef42ae87910f5a))))) (q (q (q (q (w 0xdb459d8ab29497 0x1af43d887b71496 0x22543658ab11282 0x1eec3e0888d1596) (w 0x5540bb8b409497 0x11a423784ed0e6e 0x250432486cb1496 0x1ec455888950d7a)) (q (w 0xc8c35085130b06 0x17cc3d984c1071a 0x1eec3de8acd06e2 0x42c3d54a4b81e6) (w 0x29ec184875705ca 0x1d5c0848774959b 0xacc566816302be 0x2bbc1b68b28959b))) (q (q (w 0x1f04525840f094e 0x130419180f30f6e 0x3ce1b885f30f66 0x129a2f9c4231145) (w 0xf8c4aa4a4b8736 0x134426987af0eea 0x291a4aac7b314ae 0xe6c1f184a7081e)) (q (w 0xdf43514b3b8982 0x119a351c957148e 0x256c0628b418696 0x1a8c20784a706fa) (w 0x3cc4aa84c11676 0x4fa079c6a106e2 0x1c1a1b8c88d0bde 0x134424c849b0802)))) (q (q (q (w 0x1a8619583bc8803 0x1742351c0b901c9 0x2cee4b38955956a 0x168c26487c1095e) (w 0x1edc19487c10f7e 0x2b7452b4b4381e6 0x12fc214842f1686 0xc225a1c7b70652)) (q (w 0x246424c4b458ca6 0x126434084509233 0x2d1e1fd846f0152 0x53419580a108a9) (w 0x3c427787751172 0xfec24c858901da 0x156c58e4b498f6e 0x15741b9868c9697))) (q (q (w 0x2d3644d83088d1b 0xbac07a89190ba1 0x24544c28b489233 0x17025a4c6f51272) (w 0x194c1874b4f8552 0x19bc1de4b518dfe 0x8cc2c6466f8af6 0x23b655888ed136a)) (q (w 0x2a422886090619 0x1cdc3ba846f0566 0x5e40bb816d10ba 0x2b3c337460982aa) (w 0x2c742ad857103fa 0x1ee427e852f0666 0x1a7a337c7af0f7a 0x13cc45c86a70656))))))))) (q (q (q (q (q (q (q (q (w 0x26d4565858909de 0x1a7e2898ab1111a 0x1dd439b80f1168d 0x1742567c17302f6) (w 0x168c25a82f51692 0x1a7c37a8b1e968f 0x1ed43db866f112a 0x14fc3de84870f5a)) (q (w 0x1efc3e085a307f6 0x21aa337c3d501e6 0x17443dc86fd12ee 0x1ef425a82f5168e) (w 0x1740a74b1f8b46 0xcac22a4b47820e 0x1924022893907a6 0x270c059830d12d6))) (q (q (w 0x2640944b498f52 0xc2c15982dd0e6e 0x156c2a94b53861a 0x16242e6836d09de) (w 0x24544c28941092e 0x2d4a5aac6490c96 0x1eaa54ac161152a 0xc2c5a982e5020e)) (q (w 0xa6c35189c296a7 0x2645a387ab11de 0x1dd45a981670e6e 0xfac38b87c1152a) (w 0x2c7c3ab889b09da 0xf5433783eb10ba 0x2d0c3db832909da 0x3cc3df87c10f7a)))) (q (q (q (w 0x2b3c5aa8b348cdf 0x18243ab8967096a 0x1f042d1866f02aa 0x1ef407987bf07f6) (w 0xbd448885d08cdf 0x117a351c5a3096a 0x1a861f9848d0d42 0x15c40fe8ae10b9d)) (q (w 0x8cc2778b1d0ab6 0x1f04243858d0b12 0x158c56085c09223 0x173456482ef05e6) (w 0xfcc35084610ba2 0x1bd44da86731222 0x2254558888d0dca 0x1e443d687b50f5e))) (q (q (w 0x1ef43db83290832 0x3cc3df87c10b46 0x1a865a184ed07aa 0x15c254ac1650d45) (w 0x2b862ac8acf83fa 0xf1c27e8b1f8aa6 0x2ae259ac45f0866 0x2ae614d8ac90566)) (q (w 0xb743d58a5b0ee9 0xc3418388ef02c2 0x2cd42168ab91136 0x1c5c42e8a950eae) (w 0xca427686a107d6 0x1ec43de8b430f6e 0x3cc3df87c10cde 0x194c37887368cdf))))) (q (q (q (q (w 0x174442e86ff02f6 0x168c25a82f50d46 0x2cdc3ab46a182aa 0x1f0433781550d42) (w 0x19be3de80f30f7e 0x1192351c8b90f71 0x2afc3dc46f18142 0x296e369852d0a5e)) (q (w 0x1efc3e085a30f7a 0xdcc4ca4ab981e6 0x3cc27f8ab8932b 0x1eec3de87c10aba) (w 0x8cc46c466f8cde 0x2cd61598a6e9573 0x8cc3ba86570f51 0x163405080a90156))) (q (q (w 0x1b9449c898508a2 0x1f0415985a30b86 0xfec240873708d2 0xca433784770f62) (w 0x13a407987bf0f6e 0x1b442df46578cde 0x1974363466f8b12 0xe0c25546c78ace)) (q (w 0x22244bd8a808da3 0x2b324bdc5a309e2 0xbb43ab4b379136 0x1ed40b881770eea) (w 0x1c5c0aa87910f5a 0xa6c45989c285db 0x162c21f823314de 0x1ee445c84ef0b12)))) (q (q (q (w 0xef439b832b0666 0x129c254836d166e 0x248436d85a30f6e 0x38a459c88d0ce6) (w 0x8fc00f87a9017a 0x1eea5a3c10b0f56 0x173c2ad855d0aa6 0x1f042528b4712ce)) (q (w 0xcac19986a2968f 0x2d1c39b46a38f6e 0x113c1b6846f0956 0x162427786a3077a) (w 0x22cc1f9842d0b1a 0x1bd434186db0ce6 0xfc444a8921111a 0x1ef43db83290f5e))) (q (q (w 0x1a8e1ea87c10b46 0x2acc45c84f10f71 0x2d1e1e387bb09fe 0x1edc25388b706da) (w 0x1b2c4714b538f7e 0x3925aac895152e 0x541e94b57817a 0x129402e8a0f16b3)) (q (w 0x1dd40b08b54941f 0x3cc3df87c1141e 0xfac42e871707aa 0x2d1a5aacb4309da) (w 0x1efc3db836d0706 0x2d5c14d8a96968f 0x2cd40b08b490e6e 0x12ac5078b550eea)))))) (q (q (q (q (q (w 0x2d4c1f9842d168e 0x1a8c1f5871710ba 0x1f043de87b70652 0x2d0c27680f30f7e) (w 0x2b72351c6570f66 0x1aac39b4a978812 0x1efc25488b3166e 0x258a459c7bd01e6)) (q (w 0x18243ab8a7b1606 0x225432488b307e6 0xbb2459c1550f7a 0x3b459b873702f6) (w 0x129457142ed8952 0x1eec2ae86f69607 0x2c0c25583830def 0xbb41f9860912ce))) (q (q (w 0x1a8c27588b30f5e 0x1f042d18a970f62 0x2d0c3db83290f7a 0x195c3d980f30f7e) (w 0x12a459b87c085db 0xbb421384810e6e 0x1edc19486570f66 0x5c448242ed9686)) (q (w 0x1a8e06281508caf 0x1a843ab48b380ba 0x1ef43e088b302da 0x134426987af0eea) (w 0x13b2350c7b314ae 0x2b34597873702e2 0x1bfc37e865312ee 0x1eec4b3855d0b9e)))) (q (q (q (w 0x1f042548b1b0212 0x53a459ca4712ae 0x241602e84ed141e 0x13ac1e88b0315cd) (w 0x168c459805d120a 0x1f043de8957148e 0x1a863df86a1152e 0x542459c0c302a1)) (q (w 0x139c27489059376 0x11dc4ab8a4700ba 0xca407982ed0d42 0x2462176cb430f6e) (w 0x158c45146a1896a 0x13fc45c49198aca 0xacc172892e941f 0x2c9617a8b249637))) (q (q (w 0x1ec2597c55d0af5 0x3b42554b4387f6 0xdb42534b4786da 0xe0c58f4b4987e6) (w 0x2d4e2f68580963f 0x2d4c1854b55861a 0x3c425a849896a7 0x217437c873696b7)) (q (w 0x1be60bc815502ee 0x3b45aec23305ad 0x27604e812e96bf 0x19ba5b0c01108cd) (w 0x246c49086db10f6 0x29ce1b98a728cdf 0x118229dc1b90a75 0xfcc24b4b638176))))) (q (q (q (q (w 0x2d9e329867496cb 0x17325b4c1cf129d 0x6d42e04b6b9282 0x17325b6c5390b02) (w 0xfcc22f4b6f8aba 0x117a5b8c4970656 0x1b142b34b73882a 0x1b16277858a8acf)) (q (w 0x11925bac4f91639 0xcdc1de4b778176 0x2de627c8552866f 0x16fc2e282630b61) (w 0x2df6060846496f7 0x2dfe1ca83910779 0x14ee2df853b0b85 0x173a362c2330d89))) (q (q (w 0x6142b2857f03e2 0x1a9c279858b04b6 0x2db42df85370cba 0x21ec36d85a314de) (w 0x25dc55889411242 0x6b44e14b818e12 0x162404784029707 0x2e164c284038b16)) (q (w 0xf0c1de803306f5 0x2e1e0648b4086f7 0x15125c4c34b08c9 0x2b725c5c3990722) (w 0xcfc22f4b8d881e 0x2bdc18f82b4971f 0x168c5b742b58f6e 0x2e4e086814c9723)))) (q (q (q (w 0x15340fe831d0ae1 0x153627c8b790ab2 0x2e56195852d1101 0x2e5e295835d0a49) (w 0x2c725ccc27b0b69 0x2e6e27c8b79073a 0xb6c16c826d04a9 0x2e7e1a08464973b)) (q (w 0xa1a5d0c3410651 0x19241864ba38466 0xc8c2098a04974b 0x14b45c18528974f) (w 0x168c48d88a50b7e 0x173a5c1c92110f6 0x1a742f3856305d2 0x13cc11d86a70d52))) (q (q (w 0xccc21f85890b1a 0x1cdc35583bd16da 0x1eb43da846908de 0x2e0a5d4c5a30f22) (w 0x25dc5d4891b0686 0x1b6c43d89410ce6 0x2484558888d0e12 0x1ec4253836d0f7a)) (q (w 0x2e0e176853f0b46 0x130c3ab82eb12a9 0x2e0a5d4c5a3095e 0xbb418f8ba90826) (w 0x2e0e3e087bf174e 0x11a43dc86b909d9 0x1c244bb866f0d3e 0xbb41c687bd0c12))))))) (q (q (q (q (q (q (w 0x168c3d687b50f6e 0x1ec43d983fb0a7e 0x1b6c4a089108c13 0x182418e89211562) (w 0xfec3e085a30762 0x18263ab87b10f66 0xfec3e085a30d42 0x1742337c7b10f66)) (q (w 0x25042c684990582 0x248455886db12a6 0xfec33784af0d3f 0x168c3d88b830f66) (w 0x173a337c7c10f7e 0x168c3de855d05ca 0x1eec55889410f7e 0x19be3d587c10cde))) (q (q (w 0x246c2df8b95089d 0x158c34b846b083a 0x1eb43da85cf0ba2 0x2e0e3de80f3069a) (w 0x12a42cc80ed1269 0x14b429187b8926b 0xcac5348b958666 0x1a5c1eb8b7f0af6)) (q (w 0xc7c3d687b50b8e 0x2ea624380f3069a 0x2eae11382b111dd 0xc1c5d6c5750b81) (w 0x12dc32f85e7055a 0x17445c185650ac6 0x1e443d687b50b9e 0x2e0e3de80f3069a)))) (q (q (q (w 0x88c47785b90af9 0x2ea425c865f0bce 0x16b42d589190ba6 0x25dc1728bab1706) (w 0x1a0c43d89410ce6 0x2ac444687090ca6 0x1ed43de85d51242 0xd343d887910f5a)) (q (w 0x2e525c1c48701e6 0x2dfc2bd84ef0656 0xc2a5cac3d71716 0x74411182cb022e) (w 0x2e5434b865f0bce 0x2eac51f85cf0846 0x1ef42ae88f305ca 0x1af44a0867312ee))) (q (q (w 0x223438486530be2 0x2e0c3dd85d51562 0x1ec43c887ad0f6a 0x19bc24380f3069a) (w 0x21c208bc7ab0f82 0xfcc5774b8385ca 0x2d961b68b64972b 0x179a15ac54d056a)) (q (w 0x23cc2be81e70362 0x1aa458e855b0ae2 0x14bc27784f70a3a 0xad43dc868f0666) (w 0xec43c887b50a7e 0x160c3d587b10f82 0x1ecc33780f3063a 0x254c49089fd022e))))) (q (q (q (q (w 0x1c244bb8ab11282 0x271c24d4ba98f7a 0x1eec51f83730aba 0x1ecc3d587c11752) (w 0x2ac435e8953022e 0xe142a649c78f7a 0xec429f84f70d1e 0x1a9c18e85830f62)) (q (w 0x1eb43da84b10cba 0x1ecc3e089c70966 0x19bc079834d022e 0x15240e881849753) (w 0x1eec1b9855d11e6 0x1eac3c88bab1752 0x250435e85d50ca6 0x12c432e87bd1562))) (q (q (w 0x271c25987ad0f6a 0xd3408b87b30f82 0x2e5208bc66f01e6 0xccc227466f89de) (w 0x13fc2ae8a5a938f 0x296e3df85a30f76 0x23b425784b50c11 0x296c5d387b307f6)) (q (w 0x1ef408b87b105da 0x18263e087bf0b46 0x120c52dcb1914dd 0x10fc1de4b1988d2) (w 0xfdc2538b8106da 0x158c277858907e6 0x1ee42bf85230aba 0xd8c1ac886b10ba)))) (q (q (q (w 0x1eb43da83d507de 0x248436d87b10f22 0x1c244bb888d0ce6 0x21744b14b818b46) (w 0x5540bb817b0eae 0x2cd62378b34972b 0x2e5458c8b8109d9 0x2e063d88b350e6e)) (q (w 0x12bc26189670ba1 0x1ef455889411702 0x18243e087bf0b46 0x15741f78b2c9703) (w 0x12bc3dd86ab09da 0x1ecc1fd88ed1222 0x2cd439b8b951702 0x168c304831d1632))) (q (q (w 0x1ec43e083b10f7e 0x250449086db022e 0x1ef438489771562 0x1d5c4b3861e8c13) (w 0x1d5c0b28a848c3f 0x187c58046ab8e2e 0x184c27a46ab8d56 0xbcc1b985df1566)) (q (w 0x246415a85d30f76 0x14e42d685ab0f72 0xacc2e288a50a5e 0x1ed423484830e6e) (w 0x21ec3e087910f5a 0x2ac44a089531242 0x3cc1a685830f7a 0x2a162ae87ba9223)))))) (q (q (q (q (q (w 0x1ee44408b290a45 0x1714255852f06da 0xd9439b82b3159a 0x1ef4234848306b6) (w 0x22045424ab381e6 0x21ac42e87b90afe 0xf541f7836306b2 0x88c0c24a8581e6)) (q (w 0x14e42d6865d060e 0x229425984b10b96 0x1ecc15989110b8a 0x11a42418ab30e6e) (w 0x1e443d687b509da 0x21ec2ea86530f82 0x3cc1a687bd1242 0x244611383068b97))) (q (q (w 0x16b42d589190562 0x2a02559c5d30ba2 0x1af41b98a730cde 0x7742b8466f9562) (w 0x13bc2ac8b1d03bb 0x1eec15a868f070a 0x259c26187b30cde 0x1ed43db84af1566)) (q (w 0x1f041d887910f5a 0x254c2ea86530f62 0x45c3de8ab11282 0x3cc1a6831f063a) (w 0x1be435541178c12 0x2a1408b85cb0d1f 0x175432987c10c12 0x45e3de870912ee)))) (q (q (q (w 0x172e2d183fb11d9 0x1edc2a6849f15ed 0xd941b184ec8a9b 0x15640ee85528c13) (w 0xf5c2b1857a83bb 0x154c1d284ec8d57 0x162439b84ef08fa 0x281425583f3166e)) (q (w 0x248436d85a30702 0x148c277858891db 0x21ac22f87b907e6 0x13b41ea83ef06b2) (w 0x23b41768a1b0c12 0x194c36d89770d1e 0x1ef42ea89210e12 0x1efc2d181170f6e))) (q (q (w 0x11f452d486b8f82 0xdb419b48ed88d2 0x614085865b0956 0x14e429b83d50f56) (w 0x259c17982ef0a5e 0x173c36984ed05ca 0x23b43de855d0d1e 0x223432989410ce6)) (q (w 0x21ac3dd85d51562 0x45c21d87910f6a 0x196e3e087bf0b46 0x196c25784c31675) (w 0x196e3e087bf0b46 0xfe424a848d0801 0x13bc1de85370b12 0x21742a9832b0b02))))) (q (q (q (q (w 0xfb41d2839b16e6 0x1efc3c887b50646 0x2dca200c3d50f66 0x1eea42ec31f06b2) (w 0x1ae420087b9132a 0x13b41ea885d05da 0x254c33989770d1e 0x1c2447686530db6)) (q (w 0x17544908ab1111a 0x1efc2d181170f7a 0x100632d87b30f82 0x1ae618f833f16e5) (w 0xbb435c84fd1639 0x1eec4b3855b0996 0x25045c885d10b9a 0x12bc3de8ab111da))) (q (q (w 0x1efc2d1865b0802 0x100608b87c10762 0x1a3a32dc8c11509 0x196c435c4ed1136) (w 0x3cc23d87c10f7a 0x2c8232dc1170802 0x216c577832b067e 0x11ec18f87b7081e)) (q (w 0x172429848c181e6 0x2e7c56485c50b82 0xad43dc852f0d56 0x25044bb87bb1566) (w 0x19bc329887b12a6 0x24845588709112a 0x1eb43da87b70baa 0xc7c257834d0f22)))) (q (q (q (w 0x11ec3de88c10f66 0x45c200865b01e6 0xdb425541178f82 0x10062798588856b) (w 0x29e2298c3870955 0x944148465b8826 0x23060e782c68cdf 0x131626384c50651)) (q (w 0x2b3a263c1090c89 0x26562a985590752 0x296e307862503ad 0x1192542c0c51711) (w 0x2b361a08ac9818a 0x95a567c5c70a89 0x2c0614c829704d6 0x78258cc0c3035a))) (q (q (w 0x15ae2a985590ad6 0x129a590c0c91711 0xb941844b298826 0x2cd6172830a965b) (w 0x75259bc25505a9 0x162259dc5df0c32 0x25aa5c0c9210db6 0x75c1654b958092)) (q (w 0xc7c19182ec9753 0x29ae5358580975f 0x271e38583fb138d 0xa4a5d8c4f9157d) (w 0x29c09f4bb388b2 0x2ede57f84f4976b 0xca259cc0bd1671 0x94416b4bb98746)))))))) (q (q (q (q (q (q (q (w 0x13bc45485189777 0x2bfe57f84f6977b 0x177a5dfc4110b29 0x1b225e0c4f70c26) (w 0x113c24b8bc386da 0x2ca25e2c939122a 0x2f1e58f89950646 0x2f2645b84271651)) (q (w 0x2ca25e5c3450a45 0x7f40f04bcd86fa 0x22161a38884979f 0x2dca5e3c383178d) (w 0x2b8a5e8c31f0672 0x2c0c2554bd38706 0x1742581c383116e 0x198419a4bd58b46))) (q (q (w 0x89c2f346618636 0x65c28d4bd78446 0x9fc2e045358a6a 0x2f66059814284ff) (w 0x91a5e2c3fb1789 0xcf41e84bdb84b6 0x2f7e02e815297bb 0x9ba5f0c39d1415)) (q (w 0x270c186426f863e 0x2f8e029897c9387 0xf2a1bcc3791501 0xdfc1e54be588ae) (w 0x2fa61c4891e97cf 0x16625f5c0b30e01 0xe745134bed8b42 0x172c34f87aa944f)))) (q (q (q (w 0x1a7e31682448b97 0x27725f7c2330b2d 0x6b45874bf1847e 0x2fd61a4852897e7) (w 0x26225fbc4270829 0xd9445c498980a6 0x4c2324bf98a46 0x2ff61fd845097f7)) (q (w 0xdb41a28b430939 0x1ec25a1c3cf07a2 0xcac1a2848f089e 0x1a4c56583d11686) (w 0x2d0e4438b76891f 0x16025bbc3fb089d 0x2e443dd4bff8a5e 0xbb45e2837f0dea))) (q (q (w 0xf3c1a2835b0f62 0x1edc5d7892711ce 0x246c02984690f7a 0x249c27684690b46) (w 0x1ebc0bc87b7175e 0x14c4734bc5822e 0x2f143df80f306b6 0x2ebc49384ed0f82)) (q (w 0x45c3d781790f6e 0x123c4464bc58f66 0x3cc3df85a31236 0x2ebc49388e706b6) (w 0x11a43db81170f5e 0x30062d1892e891f 0x1ecc5e28053091d 0x2ebc49384ed0f82))))) (q (q (q (q (w 0x45c3d781790f6e 0x21d41ad82ec891f 0x13b4247805311ce 0x5e43db8baf124e) (w 0x2aca247c1170f5e 0x225432488758dea 0x1724382891a978b 0x15f455984970ac6)) (q (w 0x1b2c37a86930b02 0x2254446821f0c92 0xdb43dc807f0a5e 0x239c1e7833b06be) (w 0x249c3c887ad0f6a 0x1edc08b87af175e 0x14c1a687bd00c6 0x132c26182ed0f66))) (q (q (w 0x1ebc0bc848f095e 0x13fa247c7c1022e 0xc7445c83cb06fe 0xcac3858b768e0b) (w 0x229a382c5830e0a 0x2a1c39b81670566 0x246c47687b10e0a 0x1ebc5d7892708d2)) (q (w 0x1c162d187b7022e 0x1ec41fd85a30b95 0x12bc26582ed17a2 0x249c2c1870509da) (w 0x1edc08b87af175e 0x172e3d989ef0e2e 0x120c39b81671661 0x270a385c0f30e0b)))) (q (q (q (w 0x22b400681611482 0xb943d5805d0eea 0x225432486f51566 0x1e443d687b507a2) (w 0x13b4257834d0f7a 0x3cc38b89ef0e16 0x123c3e085cb0f7e 0x1ebc3db8baf124e)) (q (w 0x1efc079833d022e 0x123c08b87af0b96 0x226c37c45cb8f82 0x172e3de85cb0e17) (w 0x11a420e88d50f61 0xe5434b88ed0a46 0x15fc5c887b909da 0x14b429785370df2))) (q (q (w 0x192436586f51596 0x13fc44a888d0da6 0x1eb43da85830b46 0x45c3d78baf124e) (w 0x1eec2ae81150f6e 0x1c2c27646f98f7a 0x1be43df80f30e0a 0x172c24384c31606)) (q (w 0x123c38b87bd13de 0x45c3d78baf124e 0x2552247c7c10f6e 0x259c3ab87b3096a) (w 0x172e3e085a3091e 0x13f237bc6f70f79 0xf2c4ca82ed0676 0x1bdc58183830982)))))) (q (q (q (q (q (w 0x160c4b385a30b96 0x45c3d78baf124e 0x172e24787c10f6e 0x2c7c2778a69158d) (w 0x226c30f454d8a9a 0x3cc24784830e6e 0x21aa30fc5cb0f7e 0x1ebc5d78927099a)) (q (w 0x3cc18e87b7022e 0x123c3de85cb0f7e 0xce442d46f78c3e 0x249c2a68b028df3) (w 0x1ec418e87b7175e 0x3cc30f86f70df2 0x45c3d785cb0f7e 0x194c34784ec8a9b))) (q (q (w 0x153451f85d5095e 0x1ebc5d789270c3e 0x1ef43e087b7022e 0xa4208bc48f12ce) (w 0x15c0a8448f8466 0x172e0e785468a9b 0x187e1b281c70a79 0x1a3e2d685ab1231)) (q (w 0x22e237bc0f50931 0x6ac27d470589f2 0x2bea385c1df0436 0xd1c23247918706) (w 0x15742ab87d28f57 0x11f423247af8ab6 0x226e02d87a890d7 0x1192453c1df0fa5)))) (q (q (q (w 0x235600680111442 0x86a476c1df05b5 0xbd43ec491b8026 0x14bc47287d092ab) (w 0x248443d85c50a5a 0x1f1c23782b309aa 0x1f543e4889b11ce 0x1ce406280150f52)) (q (w 0x1f624e1c719016e 0x109c45e4a21896a 0x28fe50e834708ca 0x1ea42ae88a70f5d) (w 0x1c644e188e8914f 0x14e448c49c39136 0x31451f4a698a6e 0x12943d7857e958f))) (q (q (w 0x13a43e38add07b6 0x1f3c0628151147e 0x1f5411487d91136 0x274c3e84b039386) (w 0xacc23783491663 0x5c4275873907a2 0x1f1c3ea889b02a2 0x8743d44baf89aa)) (q (w 0x2c0c3e48baf0026 0x25dc326887b1136 0x228416581cf0c9e 0x1f541148b350c92) (w 0x1f0c17180ed1386 0x1f640848759021a 0x1f0c59a86530baa 0x1f5411487d9021a))))) (q (q (q (q (w 0xb4c2cc4b039386 0xdb41f985a10f5e 0x126c24c85d10ba6 0x192c3eb89151282) (w 0x3b41858a950c92 0x44417a8a210452 0x270c3ea87d9022a 0x1ea23d7cb030f96)) (q (w 0x192445082cb117e 0x1f0c0098b3505ca 0x1d640b6810702a2 0x1f64076889b0f5e) (w 0x1ebe4e187d50452 0x1ebc51d8ac71259 0x1ebe44d87cf1606 0x5440b380b70e71))) (q (q (w 0x226c4e187af02aa 0x16ac2d68a688f5f 0x25dc2e185c50afe 0xf6c326864f10f6) (w 0xacc11487c7061e 0xf443ac82f508de 0x5b43ec87d50e32 0x1f2439c817309d6)) (q (w 0x1f1406280b7002a 0x5540a987cd0f26 0xc3e44d87af029e 0x17923d7c5ed13f5) (w 0xc2244dc0f701f6 0x1742496c2ad05de 0x270e177830904c6 0x6ac29585510439)))) (q (q (q (w 0x3e407e85e29443 0x132c2648328952b 0xb7c1558308958f 0x21de1bf88769607) (w 0x2ebe16c826d05b5 0x255626589550eb1 0x300e21884270b29 0xb62602c0510435)) (q (w 0x13e46014c0783be 0x302e21384109813 0x872606c08f048d 0x10bc5014c0f802e) (w 0x86c4df821c9407 0x30461878776937f 0xf42609c16d029d 0x24e44cf4c1580c2))) (q (q (w 0x1274340844e933f 0x15541cf83848d03 0x1f3c0c94c178ab2 0x306e00580789833) (w 0x2b8260ec0590435 0xca2570cb7909f2 0x13e46048abf06ca 0x54400884649813)) (q (w 0x30860d08214983f 0x49c09482050081 0x30960ca852a9847 0x15ea613c23f0b15) (w 0x112c2c449999332 0xca421784a88897 0x11841ad842f942a 0xa8c4ee4c2988ce))))))) (q (q (q (q (q (w 0x30ae13682fc93bb 0xb8c4ee4c2d83fe 0x30c6499830c985f 0x2ee2619cbf708c9) (w 0xd6425684ab0852 0x30d60c381e49773 0x167c2ca827104a5 0x25fe4bf83d0986f)) (q (w 0x23fc1e84c399466 0x24ce499830891ff 0x170261dc2e30546 0x103c2cf4c3d90f6) (w 0x1654138859e987f 0x94c2cf4271881e 0x2cd2620c40f04e2 0xa5a621c2290f5e))) (q (q (w 0xa944994c458352 0xb9416b87de9267 0xa8c6184c4785ba 0x30ee0b18c3a9893) (w 0xd1c50e842708c9 0x31360b3887e9897 0x154a61dc0ab1875 0x14a25e7c559179e)) (q (w 0xd142954c4f86ca 0xf4c5dc83ce98a3 0x314e19f83289773 0x163262ac4f10b11) (w 0xc443304c57847e 0x31664da858c8cc3 0x20d262dc23f0509 0x3176285850d1796)))) (q (q (q (w 0xd144ff88ff1521 0x109c22b88bc91ff 0xc5c28189ae9523 0x3186103857098bf) (w 0x14aa631c00f1601 0x1702632c00f0022 0x542954c678b46 0x31ae11f89ce98d3)) (q (w 0x173a636c0c3052d 0x10a420949a39346 0x8d417382c698df 0x59c0558c4885cf) (w 0x31c602e897c9893 0x20c2639c33b189d 0x30ba63ac82f0b46 0x15742e74c77847e))) (q (q (w 0x28844e98a5498f3 0x19345198c3910f6 0xacc237830d002a 0x295c0a88a5902ce) (w 0x8a449289131246 0x297426783eb0e42 0x248c0a880b71486 0x26ec4898925099e)) (q (w 0x2494267892302a2 0x20ba510ca431226 0x11bc600892f17da 0x2956267883105ea) (w 0x244c49189bb1485 0x192252ec925099e 0x30ec18481950c7a 0x295231ec2a305c6))))) (q (q (q (w 0x77c1c483230822 0x294c00b821d05a6 0x1d8c0aa82a30c7a 0x28840b88a5902da) (w 0x3b452183cf07a2 0x133c4918a5d02a6 0x18f64898a57124a 0x294e10e82d30531)) (q (w 0x4440a983d1002e 0x29740a9863d0f96 0x290c52b8a2102da 0x249426789131246) (w 0xc3443e89d28c7b 0x18f2491c2b308de 0x162a31eca2109d6 0xe7c2ac492589e2))) (q (q (w 0x256c08b439f8aaa 0x295619983c29443 0x114252bc3db0b01 0xe045004a5d8166) (w 0x30ee083814c9403 0xe7c2aa8c6105b1 0xb944f485d498c3 0x7542f1862693d3)) (q (w 0x31ee420819283ab 0x31f605b805b02a1 0x31fe10c800f0429 0x1284640c4290829) (w 0x32163c281929907 0x59425a8b5113e1 0xb5185ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(77,65289853400927223210492040),(78,544757697290793403921059741836),(121,16309092526),(139,1425502),(150,232760233658150531925342208031),(194,14905419600110310195234),(204,161631833489447),(205,161635054714919),(221,127243279689435022388150280),(234,19949416044135957076787210),(235,1342130966025822218),(238,1058470170937868475),(290,11289668611578937106450),(291,282280554095039643588122443794),(292,11289920815357093109778),(308,126034796609696959604080660),(311,1040456873416499407),(312,1094498968963571893),(319,13872474018164653842471),(346,120960977158219),(354,7505387856700126030729720984199195),(358,423370803921633306),(371,11585118260682304167978),(374,13691846830),(376,279802861550175733525608874001),(391,12215115830),(397,14499591248083033849922),(410,1468220762757857351),(411,6775131975356348764950071230414920),(440,423355959239458838),(444,60154260313955814260865013033078472780),(445,6775141880085588885621298107613254),(463,129207784546474),(498,1026937277300465809),(500,109412145684622),(512,111838699131638170830815314),(513,916177787583101432530488442964),(514,12470512451469814947858),(515,12470512453668838203410),(533,133605831123122),(535,8412701705241055789210),(537,1040450275608510671),(540,73752592536779443454320793),(546,35063091947850996377903154),(549,1616856045618741330),(583,101167352037427),(610,1026942225773822109),(611,120407261962397),(621,14462675245236683915294),(633,194620672491619),(634,194621209362531),(635,194621209395299),(637,15705358563),(638,16242229475),(639,16242262243),(664,8634067138824441004186),(666,1612345298024587305),(669,113652309221987349571502152),(670,15638003880),(678,932333094467453073),(691,14610325769466728251436),(692,2515288693821595256373964144181282),(693,8670987640872774353070),(694,15906717900),(695,15906717868),(696,15906472108),(712,826976288808761382545797021775),(728,13724936101522781667380),(730,16443408564),(741,1630397080600928354),(746,3539038),(747,1751936541212688394),(748,1860046026913366058),(749,1769950939722170378),(750,1787965338231652362),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,1823994135250616330),(754,1842008533760098314),(755,15089887040847405711394),(756,467996951341241270804879163528),(757,3449143),(758,3023169),(759,3514655),(760,3547451),(761,19441987909594579362542394847122489378),(763,3481873),(766,3514649),(769,3383583),(770,2547999),(771,134156726853683),(772,128107870232736),(773,3547423),(774,14499591230488700059682),(775,14647165183078376472610),(776,14794739135668052885538),(777,3187043),(778,3186983),(779,16309330098),(780,3186987),(783,15638143153),(784,3219795),(785,14647165200672710262850),(788,3350827),(789,968374535870169230),(791,1382641371768307722),(792,3285347),(793,3383607),(794,2974007),(795,1445724207111176252),(797,1040451374918820039),(798,119861129502807),(799,423371354281492506),(802,10738720922),(803,10551929453568162258970),(808,157783677075488),(809,3547457),(810,102815075917981),(811,118208171548814),(812,3285353),(813,599233709292125307270466224332),(814,14942313105852063088706),(815,15052993570294320398402),(816,30226318708691662164000839),(817,3318091),(819,2028463814962558657141726528421898),(821,3318109),(823,1094477526137757862),(824,12765845008632473411666),(825,3514703),(828,3187027),(829,396364600662482975),(831,1612350795918622790),(832,232760233695066539720165605402),(833,3449175),(834,508966138500857936),(838,2535581007247571375893920432644156),(839,2535590912581827826698625258684450),(841,3514715),(843,247616118703174372530829410332),(844,119307683152014),(846,14942313108601580388418),(847,14757656497436332810258),(848,37783211930970660580843549),(849,118208238706830),(850,1693417238545539121),(853,13577366650333038239821),(855,16443408569),(856,2941022),(860,8929264583050610270409),(861,1661896989761962044),(862,3416427),(864,1526756559844163594),(866,1666456668710273139),(867,2271899778577775247328590166507564),(868,114363102478407),(872,1058466873409659034),(873,4612208498113818460254),(875,1860050425496748114),(876,86869271273502),(877,3449203),(881,100617260548239),(884,3088753),(885,1441184320109936669),(888,118761685827607),(889,16617155289764583561958767352223170594),(891,104575551798932480008347677),(892,8966104026902922125513),(896,10551947470165694996502),(897,12282306713),(898,8966176092744169619654),(899,247615514018881117783834509330),(900,3473502),(901,8375664079363223412878),(902,2129908054257763068531062230843426),(968,1058472920723611790),(981,118761685901462),(983,11843372707404541722672),(1069,1094495120471548102),(1070,8929206035155875668169),(1071,196819561537603),(1072,196819561537571),(1073,1026940026280878283),(1074,113813011112078),(1075,1612398074985767010),(1076,1026938926232289433),(1077,118210788794518),(1078,3383655),(1079,2629919),(1080,51681073430560),(1081,247615514129579597174357114890),(1082,68461732463515501654594094218292461602),(1083,1058459725644292241),(1084,102816283074587),(1085,3449209),(1086,3088705),(1087,1441214006923886609),(1088,1094503917638443206),(1089,118761685827727),(1090,118761685909711),(1091,1026940026482163865),(1092,1693417239149863000),(1093,8486484160886587252763),(1094,3506270),(1095,2842718),(1096,2351198),(1097,423355959239426062),(1098,3383390),(1099,57180913598520),(1100,828762947891413043),(1101,15089733922307694649371),(1102,118208238706833),(1103,4280153588489935061062),(1104,3383611),(1105,2028448957264014187371642338213922),(1106,63777983365176),(1107,61057653792546199937327158),(1108,3481959),(1109,1914086473058533414),(1110,114363102445735),(1111,522479686094930008),(1112,226507180802104),(1113,100616052662414),(1114,11437373169657520209951),(1115,1058466873409683663),(1116,1040456873416392902),(1117,1094495670428688586),(1118,8412692695292820635790),(1119,96218408665131),(1120,1414224295265525810),(1121,129758144512043),(1122,1058448728514674830),(1123,1058459724436398255),(1124,1094477526137757846),(1125,101167352111254),(1126,101167352111257),(1127,103366643761179),(1128,1094478076094898346),(1129,85769423659067),(1130,118208171557007),(1131,1058439931279917086),(1132,101167352135703),(1133,87971601784974),(1134,86441664500191847218667534),(1135,1049439330438029478),(1136,1040440377856114857),(1137,13577312593941759467568),(1138,127558852591791),(1139,113812742217870),(1140,87421241925774),(1141,170427993702438),(1142,1058448728716075162),(1143,1441220604195176496),(1144,4612194984015461744688),(1145,1711436585125765173),(1146,118211527385238),(1147,824256049930616982),(1148,4169450606598625361968),(1149,37783101309059610951745584),(1150,2629947),(1151,8523422700980246069390),(1152,247613398288011824690650169360),(1153,1044962122311065775),(1154,936862532685258894),(1155,5903674260600472125494),(1156,932341340871843994),(1157,3121523),(1158,55314591967526261657600136),(1159,3481935),(1160,1441214007192518697),(1161,119861130018911),(1162,3383643),(1163,3416379),(1164,20771479616325677961960456857401491490),(1165,96768768532622),(1166,1026942225773895887),(1167,1040449725382910154),(1168,3440734),(1169,4169428079251955122201),(1170,13651113095330943262770),(1171,125358554357967),(1172,117658348388447),(1173,117661569892447),(1174,175930249486368),(1175,522465939313590304),(1176,2629943),(1177,270246216762392598),(1178,777500098112323837167787278395),(1179,2810143),(1180,3383639),(1181,14430150866),(1182,117659958689849),(1183,1040432131183337622),(1184,3416445),(1185,932341891634380959),(1186,963869287847886934),(1187,14315123807345938333762),(1188,98967590600828),(1189,986391133402873998),(1190,1062978718233223343),(1191,1094504467595583658),(1192,3383631),(1193,3416411),(1194,995408229805039670),(1195,117659422408799),(1196,125908443971679),(1197,113261375897695),(1198,1040432130981970062),(1199,8486484121853924925523),(1200,10469482555),(1201,563001633689305117),(1202,1035930179346415677),(1203,11678220349),(1204,1612350795918393382),(1205,28411823012470417455759374),(1206,8633787858466026315806),(1207,8929278060856559296542),(1208,116560246309013),(1209,16309330130),(1210,8486340030308973068315),(1211,3481969),(1212,3383659),(1213,37783175123059703584325706),(1214,127007553347726),(1215,8634058125027915120782),(1216,3023211),(1217,199569145921592),(1218,3383667),(1219,3039553),(1220,118211460325521),(1221,12416630957),(1222,1053962723422486682),(1223,209460992081952),(1224,4612208486565724749856),(1225,4612208486565456117789),(1226,129207784677578),(1227,37782916841616125345742908),(1228,1670897591410032720),(1229,8412701704141611303112),(1230,3039543),(1231,188573224206392),(1232,102816753819802),(1233,1697925786780926012),(1234,4612208495364770857016),(1235,986391133470056590),(1236,2213875028714173235226),(1237,2176968029766798254106),(1238,247613398103517356855681761290),(1239,247607957051759260403119570954),(1240,1693416687716180024),(1241,102816283836477),(1242,3416435),(1243,3088755),(1244,35063091961344752762634262),(1245,114363102060686),(1246,1666400589322010674),(1247,1053944579131490446),(1248,4611951761594547175450),(1249,14020966716625668972576),(1250,15975398314228903657498),(1251,34760417766588171598618703),(1252,113810192195734),(1253,129207784259693),(1254,1058466322848465038),(1255,37783175041983912020992050),(1256,175925551824928),(1257,1693415589211209784),(1258,109413219557518),(1259,1058448728581857422),(1260,34758794281953104350126106),(1261,13651108582383788974135),(1262,2213857014314589954070),(1263,3481963),(1264,32644945174212514352021530),(1265,103915594293390),(1266,96218677321870),(1267,11585073225236054728730),(1268,563001634427650090),(1269,2028463815567242959403672777801746),(1270,113257550340174),(1271,11678122033),(1272,14020088508102268911676),(1273,114363102445727),(1274,113812742348942),(1275,8412683686994054316182),(1276,118211393167510),(1277,13577366650333239574576),(1278,3449191),(1279,1040449725315760270),(1280,129207314784410),(1281,1026942225773961416),(1282,129207314825421),(1283,118211594215574),(1284,14430126247),(1285,1026942225639637192),(1286,936862535503962271),(1287,8929278100997123145926),(1288,118761685573782),(1289,118211594494102),(1290,120410617782426),(1291,99517681959056),(1292,118211795796118),(1293,125358889951436),(1294,118211594543254),(1295,203967192301624),(1296,13825851550),(1297,101716906582168),(1298,4612203980768550518834),(1299,1026942225236975816),(1300,125359158419656),(1301,1693417237404647449),(1302,121506706440334),(1303,7969961829225159319755),(1304,1914089222441615402),(1305,932356186829086879),(1306,125908712800351),(1307,119860593279071),(1308,2028404386284037923462673126932490),(1309,981897980679020598),(1310,981897978665754648),(1311,1026938926433222798),(1312,1094477526070509718),(1313,119861130412127),(1314,125908444364895),(1315,117661570023519),(1316,1094477526070542490),(1317,990912328639324365),(1318,1053959974374162527),(1319,963883579619401744),(1320,117661569515615),(1321,56524034363536096271450254),(1322,100949106390486919353589774),(1323,13577312602188029493265),(1324,981902376712265752),(1325,262473513392650549699564290058),(1326,103366625961301253300871199),(1327,87421510361230),(1328,1094495120471548054),(1329,133605831188693),(1330,1094498968963555482),(1331,1058466322915647686),(1332,2535581007852440150095804284436514),(1333,37783101295536165739692064),(1334,10551929440923711389721),(1335,563013181648863288),(1336,423388948615282714),(1337,3948026620722459328591),(1338,1950089428668399638),(1339,127007620407462),(1340,8634067138824709456076),(1341,1441220603993653277),(1342,986391685037965471),(1343,71032767710572707816292511),(1344,13356005721448725102666),(1345,122105677195626758332055586),(1346,127008090284191),(1347,125358889861273),(1348,856686849419560108616812060701),(1349,86441664356061815668711446),(1350,68916704768358342830153928),(1351,936845490254913676),(1352,8412692696942356586638),(1353,7969889744139572134036),(1354,14942272563556993196059),(1355,120411020517589),(1356,120410483581133),(1357,716156463458951310),(1358,202317723697193),(1359,1099011914909311159),(1360,134156727500883),(1361,100615985512590),(1362,134156727762995),(1363,133604756594739),(1364,102815746965565),(1365,1292563883072307222),(1366,8634058125577939419334),(1367,3468397745861227175958),(1368,3407966),(1369,63144820480375838162978865977171083298),(1370,3121246),(1371,563013732344250460),(1372,101167351095319),(1373,1855551773738893372),(1374,7674566194725924225164),(1375,15571149026),(1376,2292172282847133573443739837628450),(1377,129206576603341),(1378,1058471270986408141),(1379,125359158263965),(1380,118761685827743),(1381,3514711),(1382,118761685852319),(1383,109412398888122354550677578),(1384,1058466323251216591),(1385,118211594469465),(1386,35063018219430845698736208),(1387,1950127361886519325),(1388,3547447),(1389,423369154989801494),(1390,14497276114),(1391,125358755692748),(1392,1094503917571113162),(1393,13960339658),(1394,990910679237206161),(1395,109412078534798),(1396,1058471270986408136),(1397,856692290065372727563801321501),(1398,13356171447),(1399,1094500068944937170),(1400,1914091971287842864),(1401,101167352135847),(1402,12349530290),(1403,8966176092744169717970),(1404,127558852591655),(1405,127007486197902),(1406,87971601760401),(1407,282282369181081207639739269186),(1408,1089973376687325334),(1409,1441184319908610073),(1410,66498742218954119836795020),(1411,109413689344166),(1412,1044962122311065769),(1413,127558852821207),(1414,127008761372777),(1415,127008761307302),(1416,15503999081),(1417,423371354281426970),(1418,113810192195737),(1419,104575551798932479471476767),(1420,1089998115900416159),(1421,4612208484366634188825),(1422,8707921672962785788108),(1423,1058470171944542412),(1424,127008090284215),(1425,1612380482799722594),(1426,4612208484364822224921),(1427,86441664446133808216096785),(1428,8929215044004330766538),(1429,51680804995104),(1430,1441220604195176480),(1431,13577366650333239771216),(1432,113647513365766309310562358),(1433,123617277192007761833295906),(1434,1441220604195110944),(1435,8929070911221921120426),(1436,127005942538393),(1437,247605539200120032794440384522),(1438,127006881423399),(1439,127000640020519),(1440,127008023134358),(1441,8412683683694915084441),(1442,238048294404128),(1443,120960976511003),(1444,120960976576587),(1445,8670987648019868516461),(1446,51681073496096),(1447,1693417238545489945),(1448,309519165923762272128448307217),(1449,4169432579004097232928),(1450,4169432579003828797472),(1451,7969822202790015082644),(1452,113813010702478),(1453,104576695506072249255059485),(1454,103366643630131),(1455,103366642786331),(1456,118211594076303),(1457,972895731106177177),(1458,12766097270135124099163),(1459,2744641),(1460,1094504467595583531),(1461,1878069771875745884),(1462,13873608931871713525801),(1463,14020088509751939129436),(1464,856719797112265680849350508615),(1465,8929206035155875692742),(1466,73450951463264433928257740),(1467,103367400751576146292432966),(1468,1094504467595583690),(1469,113652751979875015265550420),(1470,972895730301067417),(1471,12322848430735546228806),(1472,522480785271013458),(1473,563001634427633696),(1474,1022640630961644136171813126228),(1475,127008023134391),(1476,127008090284182),(1477,1630361895557636173),(1478,133605361385687),(1479,1040450275608510665),(1480,14020088509202183315548),(1481,986391133470056598),(1482,232756605736840407239085965329),(1483,127008761258150),(1484,16443408573),(1485,73450951463264434129682638),(1486,1089973926376063130),(1487,118761685852310),(1488,1026938926769209543),(1489,1396214294534086678),(1490,226503153811488),(1491,1090000317138518221),(1492,777516413555760094552778817546),(1493,1441220607819079721),(1494,13872474023116080087089),(1495,102816485294234),(1496,133606435258599),(1497,8006855317920656318642),(1498,86441664338047417159204889),(1499,282281160255261593010564563010),(1500,8412701699742960402574),(1501,1094478076094898330),(1502,1914154643182379078),(1503,9003105606939157643476),(1504,282282369181081190045405478946),(1505,114363101438023),(1506,2535581005131951191557872942546978),(1507,8929282601847367581903),(1508,599234011523580212577161568458),(1509,1044962122311327951),(1510,73148129640483477639520461),(1511,1058470170803519662),(1512,8929206035155875651785),(1513,129207314809039),(1514,1711436585595797564),(1515,15089945614031377539106),(1516,86441664482175249685929998),(1517,282280554205729115229634494482),(1518,114363102470286),(1519,113810125045910),(1520,1026942225639629000),(1521,127007553347729),(1522,8006855317922267128010),(1523,1058460275534569670),(1524,70730683825120790760251596),(1525,86441553801713007995387935),(1526,133604757094517),(1527,134156727894067),(1528,34758831188952601950683158),(1529,127008761307319),(1530,127558852665510),(1531,133055538471123),(1532,1040456873416532166),(1533,118761685827751),(1534,103367400751576146292432918),(1535,1657386792192180272),(1536,4612203980767074123808),(1537,133605831155925),(1538,96768768655505),(1539,1058449279075868826),(1540,8966176092744169758924),(1541,119861331804371),(1542,282280555164959807612756787240),(1543,109413152407694),(1544,12214255646),(1545,87421711761550),(1546,936862535235526815),(1547,1058470171877425322),(1548,819754099772031030),(1549,7674741838959682371724),(1550,932341891634348177),(1551,972895727750733974),(1552,1040428282691272873),(1553,66498447071048940483936400),(1554,127008761233447),(1555,13651113095330338922551),(1556,8412701704141543784598),(1557,103915862720668),(1558,103915862761628),(1559,17833685206361463878524950),(1560,2066283060625804623894),(1561,8929206034605851328662),(1562,128655344099497),(1563,1094498968359354550),(1564,70730204160225930347012238),(1565,842261101920100502),(1566,231454983127096),(1567,1094498968963571890),(1568,8966135553749580988598),(1569,37783101309046964621672465),(1570,1040432681274695830),(1571,7896008188952144691261),(1572,3209981193195796766737),(1573,118211795869846),(1574,1441214006923829265),(1575,1040450824424702118),(1576,1040455773166624934),(1577,8523422700980582056135),(1578,13651113095330943262802),(1579,13651113095329265180727),(1580,1878064824006098994),(1581,11437499272096421175334),(1582,125908511481958),(1583,29922832695026113986052106),(1584,1058470169796755610),(1585,1089973376687194255),(1586,15503999119),(1587,1693422187086413880),(1588,127008760971415),(1589,37783175041983912222326839),(1590,101167352037535),(1591,133055739773139),(1592,127007553347743),(1593,1040450824827379878),(1594,133055537651802),(1595,34758794277436860137676822),(1596,14020088509751939129404),(1597,1089970077414260850),(1598,96218006151321),(1599,11812593834),(1600,133055739805907),(1601,133055739748507),(1602,810742502202261534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64a4d1c9a30b81 0x2f414c4c8783b2 0x10ac3574c89834e 0x16c10d46af8b2e) (w 0x323627c852a9917 0xb52647c4f90a49 0x6fc10a4c9184e6 0x5bc57e4c938386)) (q (w 0x3256195852a82df 0x95264bc4290821 0x38a12ac2d704d6 0x76c4df4027804e) (w 0x278c16c4c99843a 0x9ac6484c9b83b2 0x70c0df82129923 0x327e0d3821c993b))) (q (q (w 0x2e4650c17102a1 0x329620781109947 0x13d2653c26b0531 0xef2654c5e70d52) (w 0xdcc1e04cab86e6 0x32be02d86a2995b 0x32c650480171865 0xa62659c1bf0435)) (q (w 0x30cc5b04cb5834e 0x26142c64c338022 0x32de4f688108b1b 0x1cb265cc5a310a1) (w 0x1f1a65dc72f0b46 0x13c43e84cbd8666 0x1fc1d38042997f 0xdbc4394cc180ee)))) (q (q (q (w 0x77c60b4cc386ea 0x33160098150982f 0x1332550c5a11541 0x1e22663c31d063e) (w 0x6ac10d4cc98aba 0x3012666cc651997 0x7646428ccf833e 0x3344028821899a3)) (q (w 0x67c028821299a3 0xfbc1944213845a 0x3448d4cd387da 0x9841ca86f29237) (w 0x17342bd81f1036a 0x324a379c57d0b9e 0x15f266ac18703ca 0x1af42a34cd78a5e))) (q (q (w 0xdcc3c04cd99562 0x33761b9849a99b7 0x146266fc10b0951 0x76c3ba444b8896) (w 0x1a162ae868499c3 0x72c671c3650a79 0xd941ad888099cb 0x33a60e5829699cf)) (q (w 0xe14191863b15dd 0x33ae27c83490f0a 0x94c6748ce11909 0xca420685950b66) (w 0x5455f8ceb0702 0x13e43c28343002e 0x16cc15f88d68b67 0xca41c084108b67))))) (q (q (q (q (w 0x167c215834b0686 0x16ce27c87850b66 0x15c455f81870a79 0x16cc1cf83430aaa) (w 0x104457745b389f2 0xc8c5704ce189f2 0x16cc3c2834b19c2 0x33a6191857099c3)) (q (w 0x19a4235846d0c45 0x254449c837b089e 0x1c4c1ed857b0d96 0x2bbc0e383f300f6) (w 0xeb41d2878b0a7a 0x2c6748329071a 0x24ac55f852d18ca 0x1e0c3bd87850efe))) (q (q (w 0xd243be832b0a7e 0x15645bc81fd0ab6 0x338424384f90b66 0x1dd203dc3430696) (w 0x1ec27c852b0356 0xfac02c83ce80f7 0x13c4455870883fb 0x22ae237873a8b67)) (q (w 0x14f249cc46f0e71 0xc8c1f84abf86c6 0xdcc4294ce1863e 0x242e48585ce99d3) (w 0x1e32675c2570521 0x70410d4ced80f6 0xe244324cef838e 0x55c5da4865863a)))) (q (q (q (w 0x280e23d8a0282af 0x2c5a31ec43b0c79 0x135c52e4b1789a6 0x2ed62678bfc94bb) (w 0x32d25fec0b702dd 0x13445444cb58192 0x164626885909513 0x2c9a5adc4d316b5)) (q (w 0x13445754b2789b2 0x21761b0885c95d7 0x2f6246ec4d311b9 0x5ac2a64bd989ae) (w 0x317e0c18c5e8a9b 0x271a577c97315dd 0x5fc0ea49c789a2 0x31de0b18c7683ab))) (q (q (w 0xbc2617c163185d 0x141c48c42f189b2 0x1a0626786809233 0x1a3a534c50514d1) (w 0x1414386468f8a0e 0x4b626c812c8e1b 0x29ca5bbc4cf16ed 0x18461c4a7389a2)) (q (w 0x2d461148b509873 0x1362ee85f50099 0x165a2fac4a30711 0x2d82678c42b0b6a) (w 0x69c5804cf3801a 0x33de1c181fc99eb 0x14a267cc9930fdd 0x13c428d4cfb802a)))))) (q (q (q (q (q (w 0x33fe1c18bb899fb 0x34062b0855f1145 0x340e02281950435 0xe12682c6a909ed) (w 0x69c10d4d078736 0x342e2878b1c9a13 0x343640983331099 0x1a02687c00d052d)) (q (w 0x1a061e7832b06da 0x34462928b970a79 0x1552689c52f1099 0x186c0cc41e183c2) (w 0x345e0d38c6c9a2b 0x26ea474c05511d1 0xe7c2b84d1980be 0x14bc4254d1b8aaa))) (q (q (w 0x347e29788469a3b 0x348641085a31045 0x166a691c3730a95 0x77c63f459b8b42) (w 0x2dc65b883bc9a4b 0x1aba693c0c10525 0xfec2c44d2984a2 0x34b62658a1a9a57)) (q (w 0x2112697c4710cc1 0x34ce4208d318b46 0x142c0c94d358326 0x34e612581929a6f) (w 0x34ee39683db1021 0x34f642b85a310a9 0x1f2269fc1eb1675 0x14bc2e049399272)))) (q (q (q (w 0x2bee02f8afa9a83 0x16526a1c1ab09f9 0x42c2554d45881e 0xb6417c8d389a8f) (w 0x14410e4d4985b6 0x944579866e9a97 0x68c69c829295e7 0x344ae4d4d8026)) (q (w 0x2f5c32f4d4f988a 0x354e0ec82149aa3 0x282a6aac05f0439 0x282e230846706b6) (w 0xb526abc10b0ea5 0x3c6874d5985ba 0x356e19e83cc9a1f 0x15f26aec00d0439))) (q (q (w 0x3043994d5f8ab6 0x358e0ff82149ac3 0x15526b2c9b50b15 0x34526b3cd1b0406) (w 0xdb42564d158c1a 0x35ae0d482909ad3 0xa4c14b81a51a71 0x35be55a8bd49adb)) (q (w 0x2a8624c8aa10ba1 0x223444a86930dea 0x35ce199877c9ae3 0x1e346bac07b0f11) (w 0x29a423685be9aef 0xedc2bd4d799232 0x1bf443689770cfe 0x168c29785cf0dea))))) (q (q (q (q (w 0x35f60638c449af7 0x162a6bfc23f050d 0x324c69b490b9216 0x8fc4854d819922) (w 0x546b6490b85ca 0x694292852b0396 0x223433983c49b07 0x283650687369b0b)) (q (w 0x134c23d873317c2 0x1d1c3a18a3d14b2 0x305439b44dd89ba 0x1ccc030873697c3) (w 0x128c516874109ae 0x28343a084d70e66 0x28363a084d70e66 0x286c22f849f0795))) (q (q (w 0x12fc1948a0d0672 0x2962506c4c10e8e 0x137650684dd110a 0x59417a822916a5) (w 0x137627084dc941b 0x1d1c26084bf1741 0x1cfc26a8741147a 0x130450d8ac909ba)) (q (w 0x1ccc3a08747147a 0x137439f84d509b2 0x296641c819289bb 0x1d8a5a9c8090325) (w 0x13c44144d8781de 0x361e07f8d869b13 0x1d026c5c1cf0429 0x1d4a6c6c0b3014e)))) (q (q (q (w 0x1df26c7c0f501fe 0x1d6a6c8c4d109a6 0x2a43ef4d9381e2 0x1f226cac73b0ef2) (w 0x365e6c687390152 0x32b63e98cad0f8d 0x2a226ccc6bd0a91 0x20d40c94a8992a6)) (q (w 0x36761b685489b37 0x216a614c40f1851 0x216a1aec35d06ca 0xa221b0c35906c2) (w 0x16843034d9f8166 0x27f42e088eb0a36 0x357a303c87b0bd6 0x77c63f8555043e))) (q (q (w 0x358e6b18d809abf 0x173a6a6cd4d052d 0x1aa42d085e70aca 0x368627784f70b2e) (w 0xb1c164803503ad 0xeb61d685709b47 0x315a6d2c5650af9 0xdcc4234c5787f6)) (q (w 0x369e1e183c10666 0x23ba6d4c8ef10a5 0x57c3c346378c6e 0xa945954dab8e92) (w 0x36b612885989657 0x23c2511c18d1445 0x80c03e4daf87b6 0x67c10d4db18412))))))) (q (q (q (q (q (q (w 0x15042a9881c833f 0x15061b684ef0ab6 0x2f062d185ad1781 0x2f12599c2ef1665) (w 0xd540aa84ed095e 0x194c2c0830b07aa 0x11a438485d512ee 0xd542b18afe978b)) (q (w 0x16042be85a30b56 0x193c43d89770b82 0x246257fc3070c9a 0x173c2c0841f06aa) (w 0x193c4a089770ba2 0xfb454c4db38c96 0x24ac0b08b1f0e3e 0x31f46dac77f1226))) (q (q (w 0x36cc18581551b6f 0xacc2dd82ad0e82 0x1fcc5e28aff0562 0x20742778799102e) (w 0x171443e83068b77 0x15f42b28bc090fb 0x193c43d89771112 0x369257fc52f0c9a)) (q (w 0x22bc3848bc112ee 0xc2c0aa8db70a5e 0xac4159874115fe 0x1e6440b85bb10fa) (w 0x207c297881d09de 0x77c6b38c7e8b77 0x2bfe17287df10fb 0x208c40e84ef0b76)))) (q (q (q (w 0x2e46878ca08b77 0x205c3f98bc51b6a 0x1ec25e2c8230f32 0x246c47445bb8b76) (w 0x22541848db51b4b 0x170437786e50ca6 0x13bc3cc88171782 0x24aa6d9c823103a)) (q (w 0x200a6dbc913178e 0x24641f58351077a 0x107c2a0857709da 0x1b4c48784af08d2) (w 0x36dc3848d6f115e 0x1fcc5e0817b1a2e 0x24f414d881d09de 0x13dc2c182b30e82))) (q (q (w 0x36cc1568bd70d52 0x89c3d882290e3e 0x1e64297821f0446 0x208c2dd881f102e) (w 0x150457f88228a83 0x15063d8881d09de 0x16ee2d08a9f1a41 0x1f7c6d9c87d0f61)) (q (w 0x4ec32a877e9b73 0x165c3e48233050e 0x16842dd81550ec2 0x170418682f50fbe) (w 0x1956411830711de 0x3b409b89070efd 0x16842cb82330592 0xb9459a85cf02aa))))) (q (q (q (q (w 0x241c57987de920f 0xa9449e82b30e82 0x250443d86550536 0x194c56c85f1112a) (w 0x1b5436586cd0d9e 0x13b232ac8230afa 0x5546ddc4af08d2 0x21ec18485d30b8a)) (q (w 0x2ac449086531282 0x17c44604dbd8baa 0x14c37f88c18432 0xf5c1ca880313e2) (w 0x1bbc02988c09b7f 0xd541ec89d31006 0x6141198dbf0cba 0x16842d685ab0b2e))) (q (q (w 0x268c3cc88170fe6 0x157429787df05ca 0x14c4ea83d09183 0x5cc02a89a693ab) (w 0x36f44ea892b1486 0xe3c1aa865c9b7b 0x21ec2d585490b8a 0x1c2449086d313be)) (q (w 0x19144954dbf8aba 0x31fc2cb82d313aa 0xed40fe88029b83 0x1b944bc854906da) (w 0x36fc6e085a10b82 0x6143b081cf02f2 0x36f417782f518fe 0x205c3f983d51182)))) (q (q (q (w 0x23062ae852f0f32 0x4dc10c80550efd 0xc2416382c9039e 0x6546024dbd85ca) (w 0x16ec3e488eb1b7f 0x165c1198dbd0fbe 0x17c443d85c10b42 0x1b54367865315b2)) (q (w 0x14bc46086850af6 0x200a460c8230aba 0x2a1c60583d91532 0x12bc1ca84ed0cba) (w 0x16842d585d30b2a 0x1fcc55886d31282 0x37061ea8819102e 0xdb410c81cf0a91))) (q (q (w 0x370e0fe805912f2 0x1a142bd892b0d96 0x27544954dc58aba 0x345c6e283d51b82) (w 0xab43a0818502f6 0xa6c17f893d0566 0x88c113871f1182 0x205c32a821f0452)) (q (w 0x208c2ae852f0f32 0x208427787b11183 0x36722a0c54109e2 0x16410c83cf039e) (w 0x36765eb86e093ab 0x17022a0c541103d 0x16845f74dc18562 0x79c0e78d1a9b8f)))))) (q (q (q (q (q (w 0x1d026e4cda3058e 0x24f41598c45017a 0x150440d88ef0536 0x373606182989b97) (w 0x8fc6db87c90352 0x150440d84ef0b06 0x14e46e04dcf8466 0x33c42d082591b42)) (q (w 0x22546e788210b2e 0x250443d8dc90466 0x1924325864d1142 0x13bc3cc88171b96) (w 0x13cc3548629103a 0x1f7c172881f0a82 0x20742778db30f62 0x37066948af29b43))) (q (q (w 0x94c0e7818d1a35 0x372e2cb8233058e 0x2f041568bad11e5 0x207c111822717ae) (w 0x13cc3548799102e 0x192c4a08da10a82 0x20725d6c64d10f6 0x2eb43ef84ef1b66)) (q (w 0x8cc46f87c8975b 0x6846e482e70a4a 0x76c37789450be2 0x15d42aa85c1039e) (w 0x207440d84ef0ab6 0x150427986a90c52 0x68612c881f0f62 0x240c6e482350f91)))) (q (q (q (w 0x268c37f852d0be2 0x2f0415681a111e6 0x207c5d5822317ae 0x206c2778799102e) (w 0x2eb41728629103a 0x150427986a91b42 0x20742778db90f62 0x18a62c18cea8343)) (q (w 0xe5421185a3176d 0x27c42e7857d06ae 0x207c46fc55d13f6 0x25042a088170fe6) (w 0x68432789770c96 0x168c2d68ca8975b 0x88c11385cf176f 0x2eb440f8bc18aba))) (q (q (w 0x25042a08799102e 0x15f25d6c1a10c96 0x2c46277855d1622 0x197a587c1ab161d) (w 0x17041c8841f0a6e 0x2e442d185490b86 0x1aa463f84f5039e 0x87c17f8bd70f62)) (q (w 0xbbc40f855d1622 0x250443d8977175a 0x192c326864f12f2 0x1e6440b87f30c92) (w 0x2eb60d085411036 0x1b2c2f889071129 0x173c46f8d210daa 0x150427788170fe6))))) (q (q (q (q (w 0x1d04152855d05ca 0x2eb447781a10566 0x14b448187b091bf 0x241e37e89770afa) (w 0x13bc477893d11be 0x15745d685411036 0x30d410a48df8342 0x2f5c3544c359a22)) (q (w 0x316c47584f5046a 0x6540d487c9127a 0x2f0437f8ad9186a 0x207c46f821f0f62) (w 0x206c2778799102e 0xb940d0853f0a82 0x241c2e748df8fbe 0x13bc183893d0b76))) (q (q (w 0x2eb446f85411036 0x360a483c1a10aba 0x30d60d48d11030e 0x28409d88e90efd) (w 0x14b429281950512 0x1f2449e83091346 0x1bd456c8895186a 0x1ec438f8bb70dfe)) (q (w 0x8a411382231782 0x205c40f855d120e 0x206c27787991032 0x6845d688df0a82) (w 0x2f0648d8c44920f 0x34845db85390ca9 0xbcc2778799102e 0x6842ae8541120e)))) (q (q (q (w 0xa2406784749953 0x179c0ca87c90d16 0x14dc29c85251206 0x170c2e0841f0a5a) (w 0x13bc3cc88170602 0x1b3c43d85411036 0x32a42ae8b110b9a 0x30d449e830d103e)) (q (w 0xbcc40c84ef1036 0x68446f890705de 0x2c463198bad0a82 0x130c194833b1485) (w 0x148c27684c90996 0x170c1ea852d08d2 0x25dc43d89fb0afa 0x225458886fd0df6))) (q (q (w 0x55440f8ca90aba 0x206c61a893d061a 0xbd43b0881909de 0x15040d088df120e) (w 0xf546dd46fd975a 0x27ec2e185cd120f 0x1bf436586e50dea 0x30d449e830d02aa)) (q (w 0x206c27788191952 0x15742a08bad11be 0x6863d881a1103e 0x333237ec1ab0a49) (w 0x1ec42a0881b09de 0x2f020d0c1a1043e 0x6a468881c70396 0x18540cd45419206)))))))) (q (q (q (q (q (q (q (w 0x208a588c8eb11bf 0x33bc68841a18342 0x22fc2a34bad8a4a 0x30d601c8b3a917f) (w 0xa4406186af1b6d 0x146c11981950532 0x22844368895058e 0x1abe2aa81cf0342)) (q (w 0x345c1198db513d1 0x22242d08d210b2e 0xa6c1598741178a 0x19243728b35060e) (w 0x14bc2aa81cf0d5e 0x1f7c57f85411036 0x348435d4bc590fa 0x2f142ad86550afa))) (q (q (w 0x150440d852f15fe 0x12bc25388148cab 0x2e441f9849306da 0x26144a08c551502) (w 0x1b2c36686d312f2 0x23042be88211a42 0x68432a881d0aba 0x208c2a0881b0a5e)) (q (w 0x16846e58d208927 0x73c17346558fbe 0x156c20f89190aaa 0x17442e185370a72) (w 0x21ec32a85c10b9e 0x192c32688a11282 0x2bfc3ef83070c92 0x1f243cc87f310fa)))) (q (q (q (w 0x7442d58ac085cf 0x2e2c2e788f30afa 0x25e44a089770a8e 0x18dc324864b0c9e) (w 0x18de2ae82e511de 0x16ac1da85370ccd 0x15f401c848b0722 0x151c4f885cf13f6)) (q (w 0x22544a089771502 0x1924325864f12f2 0x244a1dac55d060e 0x73c16c81070216) (w 0x199e4bc88950a8e 0x15745408c350a8d 0x14bc37e881a8d77 0x199c365857d0a5a))) (q (q (w 0xed416e82f50ec2 0x20742ae86370fbe 0x1e6440b87f305ce 0x124c49e88230342) (w 0x124e2dc85ce85cf 0x5b432245b98afa 0x1b42560c1070dfb 0x244c49584c30216)) (q (w 0x17042e4857c8da3 0xbd4333876095ff 0x124c1da466785ba 0xb9c3d844938aba) (w 0x2f1602f88c485cf 0x173c2e0841d14d1 0x250443d8bd5186b 0xa6c183864b0c9a))))) (q (q (q (q (w 0x162c119823b0522 0x6a44108d210b12 0x6843cc87f309f2 0x244a654c82305ca) (w 0xedc4018c1514ce 0x1dfa1dbc32b07aa 0x8cc05c82c9026e 0xacc14882970e82)) (q (w 0x1b5432983070536 0x6541db8a6b0b02 0x206c297867f0a36 0x68417288951952) (w 0x208c4c2886d1142 0xfcc1198a7e9143 0x16242c5892b1486 0x6a44108d21178a))) (q (q (w 0x24aa53fc1a109f2 0x29045e288c50296 0x94428d88ed032a 0x29fc40d84fd0a5e) (w 0x261443681a1112a 0x1ec440e88a10fbe 0x20846908c268297 0x19fc1db85809143)) (q (w 0x228427c881b0a5e 0x24f4477864f12ee 0x21b417381a1112a 0x29fe41187c9130a) (w 0x17425e2c10b0ec1 0x19344a0887b186a 0xb5416e83070c96 0x16242c58233046e)))) (q (q (q (w 0x1e643f988211a42 0x1b42613c8230342 0x1b4617a87611582 0x160436a8653060e) (w 0x206c297867f076e 0x68444a8c2709f2 0x208c0ef898510da 0xb9c53f87df127a)) (q (w 0xb9c3d8814b0f92 0x10744f5414b903a 0x2f1462344898912 0x28414c49eb85ea) (w 0xc3414d8af294ff 0xed433387de978b 0x1e6440b87f30c6e 0x1ec21dac55d0342))) (q (q (w 0xed414d893d1a9e 0x6842ae8547039e 0x52c29f84fb12f2 0x2d5a0a5c82305ce) (w 0x2acc1a68ae9086a 0x2b0c54384ed095e 0x1e6440c88170fe6 0x246420f8888876b)) (q (w 0x200c1ec8ab30d1e 0x16042be83d5076a 0x1d0459c881b0a5e 0x24f45d582b3055a) (w 0x1b2c3cc88170fe6 0x55417286f50dca 0x1924477829b166a 0x2e0221ac8230296)))))) (q (q (q (q (q (w 0xbbc3688a690836 0x1e643f983070b86 0x2ce449e46378342 0x199e14d82b30e82) (w 0x19242bf85810c6e 0x208c0a586e50d96 0x348441084350fbe 0x2ada31bc2e709f2)) (q (w 0x15cc23484ed095e 0x17042e186d102aa 0x15ce1ea8307061a 0x15ca368c29b1671) (w 0x13e469086370cce 0x52c372864905ce 0x207421a87df1046 0x24ac358851a8ae7))) (q (q (w 0x1d0405c8195076a 0x24f415988c90cde 0xf540d083070536 0x1bd427e852f0b02) (w 0x1b2c40d82e70c92 0xc0457f43b58296 0x14bc3728155076a 0xed640d814b0d96)) (q (w 0xed41868bc51279 0x10d43ef857309fa 0x52c32482e71046 0x244c66c43b5903a) (w 0x94446889eb039e 0xb943ef82dd0342 0x42c1b98814886b 0x73c1c782d907c2)))) (q (q (q (w 0x15740d085471502 0x4ec5d189ea87c3 0x1af456c8ab11226 0xc040b083e10d86) (w 0x1d8417287df05ba 0xc321f0c77f05ea 0x10d43e483e1127a 0x1d843078ac10cee)) (q (w 0xb9417a82f30fbe 0x14e4249853705de 0x208c2ae89fb0afa 0x6843cc88170fe6) (w 0x52c37a86cb0c92 0xed4173853f09fe 0x26142ba88b08297 0x1f2449e88a11216))) (q (q (w 0x348441088230342 0x156c35786e485cf 0xed641189a30b82 0x107423a83510cfd) (w 0x35bc5c088af1152 0x1a2c68b8db70e12 0xa6c15982ad17ae 0x150440d852f076a)) (q (w 0x205c4108d2105ce 0x52c3d881a10f32 0x17021f0c82305ca 0x24842f8887b0caa) (w 0x1540a744358baa 0x3b409b877f0927 0x8cc588413782aa 0x16842d685970bbe))))) (q (q (q (q (w 0x15ce43d85eb0b82 0x173c165855b16d1 0x1bec1848655026e 0x10d42b9864d0c82) (w 0xb943d88799102e 0x1f2428988230fbe 0x250432a85ce8c6f 0x208c2ea8ab10be2)) (q (w 0x8cc2f588ea8ccf 0x168432a85970c82 0x1f2441187df05ca 0x1dfc09d83088c83) (w 0x2b6414480a111d2 0x19042e786ff0ca6 0x15d429281950cce 0x1f2449e86370a5a))) (q (q (w 0x1ec411382230a82 0xb940a582290e3e 0x4ee3ef83e11046 0x22a431bc1990a35) (w 0x189430a8da30c86 0x165c30785df0466 0x195629785a10b5a 0x2c7a31bc52f0c6d)) (q (w 0x1c24489892b10ee 0x185468b86371152 0xed414d82ad0bbe 0x1e6440b827d0caa) (w 0x1ec411382230342 0xb940a582290e3e 0x14bc40e83e11046 0x19066df8640876b)))) (q (q (q (w 0x73c18481370595 0x1bbc2aa86530be2 0x19044d185c10ab6 0x14bc1da893d086a) (w 0x87c1f0813b1036 0x52c114871f0f62 0x208c3ef82e5103a 0xed60d48c048277)) (q (w 0x170430d85ad0c19 0x2484454887b0c6e 0x2ea21f0c52f0e12 0x36f4123808b0002) (w 0x18dc35a86530be2 0x183c2ef86250c2a 0x8a438f87b1043e 0x88c11383e105ca))) (q (q (w 0x205c3cc81a10296 0x6546c582ca8003 0x21b4184851b026e 0x1bbc37286530be2) (w 0xf8400085ad0b82 0x87c0d08799102e 0x1c7c3d882270446 0x14bc172814b0452)) (q (w 0x24ac67b89128003 0x345c31b88a90e12 0xa6c15685df0c2a 0x206c27e85830002) (w 0x1e6440b827d076a 0x89c111821f0342 0x52c114871f0f62 0x4ec41187df103a))))))) (q (q (q (q (q (q (w 0xed61ca857a8003 0x2f5c3478ab30cbe 0x17142d685ab06a2 0x250443d867f0b82) (w 0x24844bb88a90ca6 0x89c38485d51562 0x15ea1f0c52f05ca 0x274c1db83510d1e)) (q (w 0x21b443d89770cfe 0x1fcc324864d0c9e 0xede29781a10f32 0xcbc0ca8c1d1005) (w 0x14bc0d0867f0a36 0x1641df8802886b 0xd4410c80390062 0xb2c4e981cf03ae))) (q (q (w 0x21b42f886730dca 0x1a3c21a86b50d66 0x183c312821f0aee 0xc2409b82230b5a) (w 0xb94113881d076e 0x205c3cc81a107c2 0x1ec4114871f0fe6 0x15449543bf8296)) (q (w 0xcd410d83b10aef 0x19fc28d8435032a 0x274a19ac52f0342 0x1b942e9857b120e) (w 0x1ab443689410d96 0xc240aa83bf066a 0x16b45eb8665076e 0x1c7c3d88227043e)))) (q (q (q (w 0xf8429782e50452 0x207417384f91036 0x1f7c000893d0276 0x1e640d0814b1046) (w 0x19921dbc7f3102e 0x36f419a823517ae 0x1b9432985f110da 0xf841db85c10dde)) (q (w 0xb9c27c881b0a5e 0x4ec00087c9127a 0x1e6440b87f30fbe 0x1c7c3d8821f0342) (w 0x208c40e814b0452 0x52c3d8821f1a4a 0x237c2ef4001903a 0x1bd46e188028277))) (q (q (w 0x348436985cf1af6 0x157417288c11042 0x1c7c3d8821f0342 0x4297814b0452) (w 0x150440d83359046 0x25e435d43b78f62 0x173c4d186f5055a 0x260c35d43bf8aba)) (q (w 0x16ec1df82ef05fe 0x88c0d08799102e 0xedc41187df044e 0x1ec42a0881b0a5e) (w 0x17ca1dbc0010296 0x23cc2e785370722 0x25042b98a810ba6 0x1c24558892113be))))) (q (q (q (q (w 0x15da1dfc2e50aba 0x4dc5a243e180b2 0x73c2a389e10d86 0xb9c1df83e10432) (w 0x205c3f9855d05ca 0x88c10f81a10f32 0x8a438f87b1044e 0xedc49e87c90296)) (q (w 0x4de19a88230002 0x1aec17785ad0b9d 0x1c2455889df1282 0x87c66642e78aba) (w 0x1b9219ac14b0f62 0x8642e081cf0bb2 0xb9c46083e11a42 0x6843cc88170aba))) (q (q (w 0x1ec41138223043e 0x40a582290e3e 0x14bc09b83b7127a 0x4de41183351036) (w 0x15429b83d91b89 0x7f410c865f1006 0xe440e78bd70846 0x23cc2e985cf06da)) (q (w 0x277c4a08a810a8e 0x205c3f987091562 0x1ec410f81a10f32 0x15740a582290e3e) (w 0x297a19ac2e50002 0x239c4f0892b01da 0x86c10c8521039e 0x1574172833507c2)))) (q (q (q (w 0x1c7c3d8821f0342 0x4dc27d814b0452 0xcd641180010a7e 0xb9c1f0870b0431) (w 0x87c0d08799102e 0x1c7c3d882270446 0x409b814b0452 0x641183350fbe)) (q (w 0x26fa09bc9df0a8d 0xa6c247414b80be 0xb9e02f8d088343 0x207a19acd0f1a11) (w 0x16c55140018002 0xefe07d85d6876f 0x33621f0c60f0acd 0xe0c48944358aba))) (q (q (w 0x8a452b448f9256 0x167c21584108a43 0x174c2a1849a8acf 0x25044a98aa08ae7) (w 0x16ee1f18a988aef 0x176619184c11799 0x85a2f9c19511d5 0x3dc1df4217839e)) (q (w 0x183e1f18a86877f 0x25230ac6150bbd 0x22445934095884a 0x18962ae857c884b) (w 0x175a31bc3bf0bbd 0x19241834641815a 0x199e21185b08cab 0x61427985a70b15)))))) (q (q (q (q (q (w 0x365c3bf46778d4e 0x7dc10185568d17 0xb1c0458bda8d5b 0x73c4ae46af8596) (w 0x1ace278858e8d63 0x16c235dc1cb1611 0x16c62e085c50842 0x13c455886bd0a95)) (q (w 0x9b413982908f33 0x14bc3528cd68f63 0x1dbc2d187708d4b 0x208e15287589033) (w 0x3062317c62f0491 0x412448c2f705f2 0x86a082c5dd0bfe 0xc5422a45dd80be))) (q (q (w 0x86c08b45ff8622 0x228610f8045032a 0x18be0c0808b0c5d 0xc32458c05f1995) (w 0x2aac32348c1844a 0xbd43af49078166 0x24f614e85de9217 0x352a4c1c04b0209)) (q (w 0xfec5ad49e183be 0x295e024889293d7 0x76452fc22b0431 0xa9415987389543) (w 0x365c05587329557 0x67410d4ac38876 0x25cc4204b09845a 0x2cd615287189623)))) (q (q (q (w 0x2d5e3b682f510ad 0xc543fa8a730ff5 0x2da6119863e96b7 0x2d320d2c1a519d5) (w 0x1f2a5d1c777054a 0x26b25d4c8150166 0x27c0724bc581f2 0x2f6e0e78d58979b)) (q (w 0x49a60ec0ff0f85 0x17ec05a4c27807a 0x17ee11f863e816b 0x30d611980a115b5) (w 0x321228fc3330a3d 0x203a623c2f905ee 0x1f1a654c80d0aba 0xa9460c4ccd854a))) (q (q (w 0x33ae329830699b3 0x163a6a5c09901d5 0x228a6a7c23f07f6 0x3566412879b0fea) (w 0x1e8c41d87fd1145 0x35ee022807c9147 0x12726c1c3f71359 0x64a6c5c0fd06ee)) (q (w 0x3c41784da183ee 0x35043f54db386e6 0x4c0714db58fce 0x1fbc46e878e9b6f) (w 0x36f641e81929b73 0x64a6dfc3331091 0x1c940c94dc3904e 0x35d66ba87869b8b))))) (q (q (q (q (w 0x174a6e4cca91025 0x29026e5c8131952 0x281c14b4dcf801a 0x37466018aee940f) (w 0x20c26dccdb91061 0x11926e9c7ef01fe 0x29bc42a4dd597f2 0x31746ea4dd790ae)) (q (w 0x2afc1e84dd5868a 0x376e0098d109bb3 0x2c026eac5131ba9 0x6240d24ddd802e) (w 0x377e2868522834b 0x225a6f0c34508c9 0xd1445e4de38a5e 0x379e2ae8cd69bcb))) (q (q (w 0x37a639787290e56 0x21544278d3d1249 0x32e62ae8cb89bd7 0x212c42385a318f1) (w 0x1d8a63cc849109a 0x64a6f6ca8b0e02 0x27c44164def8ece 0x37ce68781509be3)) (q (w 0x36c26fac1ad18d9 0x15b62b7856d074a 0x5422b7c0c315f9 0x149a57ec04f018e) (w 0xe742fa4db18b26 0x82610483ac8beb 0x29521d6c27d1585 0x13446554a5589aa)))) (q (q (q (w 0x32ae2698d8a9587 0x34fa59dc17f1675 0x141c3634d3f82fe 0x2ede0c18bb68d8f) (w 0x12221f0c50707c1 0x5646d94489862a 0x133e2678da682b3 0x361251cc1811471)) (q (w 0x13642124d8589a2 0x33762688cdc884b 0x21225dbc509176d 0xc8c2984d8b9bd6) (w 0x14c64c684130852 0x32c6063810d1961 0x37ca6d3c32b06d5 0x35cc3c34db3818e))) (q (q (w 0x37ce45587de9ae7 0x344a6fbc0f50ee1 0x20a26fcc89714de 0x114c5da8dfb8666) (w 0x37fe1ed8a549bfb 0x22222ffc5ff0fe5 0x3472374ccd70dd2 0x3442700cd130b46)) (q (w 0xc34f4e038352 0x3816237874c8d3f 0x37e644b8df91a39 0x381e40d846f0e91) (w 0x31e2704c5a30ea1 0x375a63cc84d05d6 0x16ac32f4dd79bf2 0x382e1ef865c9bf3))))))))) (q (q (q (q (q (q (q (q (w 0x6cc01c82611a7d 0x15142a385cf0b82 0x25e44a0887b0a36 0x1b2c36686cf10da) (w 0x157427885a30afa 0x1ee43df87bb0a5e 0x6ce3de87b50f82 0x34d42e0852f1b35)) (q (w 0xcac37846cd9b7a 0x1f9c63c87688de3 0x3836278885298f3 0x382a707c0391675) (w 0x83c1e74e0b87ba 0x103c5028ade841f 0x1bce48c86f295bf 0x31446ea81c11bb5))) (q (q (w 0x3bc16441c19796 0x33ca6edc2eb1bab 0x36c414c4ca5994a 0x2e3c1944db199ca) (w 0x384625a8804971f 0x34fa709c09304d1 0x151c01c825d0362 0x25ec2e7858b0a36)) (q (w 0x6cc3dd855d09e2 0x25e4436852f0f6a 0x1b9c4a086e5130a 0x1efc2d187b91112) (w 0x15454d40398f7a 0x1ed643688668367 0x16c23ddc2510acd 0x102c2cc48679b3a)))) (q (q (q (w 0x34fe19988109537 0x36760c081830b1d 0x212a359c3fb0d65 0x34fe5da84531a7e) (w 0xb2a460c2b11181 0x7a412341d383a6 0x385e2788d229c2b 0x249a1ffc3ff1b05)) (q (w 0x5cc2b74d83881a 0x44c0b681509c33 0x135c40e4e1b8222 0x13644024e1d8f12) (w 0x32826c8cd910f02 0x26a439f82330dc6 0x202c17181651246 0x1354114875f0fba))) (q (q (w 0x293c061800114a2 0x5944d546e39c32 0x426a875f0fba 0x37d414c829b0466) (w 0x3b408486e3035a 0x1b8e70c8a4f0186 0x387e0a9805b148d 0x387a371c0c30dc6)) (q (w 0x1b8e06186e3021a 0x1cdc4f789230f79 0x328470c87b98f72 0x17400089c902aa) (w 0x8c270fc0c30dc6 0x345c10d8c990386 0x54c0868e19034e 0x31c2710c0c300ba))))) (q (q (q (q (w 0x27247108e1f09d6 0x1d42371c0c30dc6 0x109c2094e1f9246 0x388e37189569c43) (w 0x2734118801511ed 0x86c64c89bf19ee 0x24ac71181a700be 0x110c2254e258dc6)) (q (w 0x110e374843d887a 0x2afc225c25111c1 0x14ac294897d09fe 0x110a4bec1ad0692) (w 0x13c436c855d0a5e 0x135c3c6878b0f0e 0x410f89291b82 0x13ec71181a70436))) (q (q (w 0x24ac7128e1d12fa 0x17c4ab44438dc6 0x110e371892b0886 0x273455f81cb1a1d) (w 0x13f40d683490a52 0x249c45b840d163e 0xe0c57183e3123a 0x1b8c4ac892b0886)) (q (w 0x351423b85b48887 0x9c62218b8d04e2 0xf8c1be8c630799 0x27e427d827105da) (w 0xbb622180c9068e 0xbb40a5c1a70295 0x1e1426c880885db 0x11942048ba0879b)))) (q (q (q (w 0x202a371ca1b15ba 0x1cfa4bec78709b2 0x33d44ad4e2382be 0x9c422180c905da) (w 0x287c6c542ed89f6 0xe43e04a1f9a7a 0xbb415f84fb04e2 0x3241a3846508d2)) (q (w 0x139c1e840398886 0xd1c232803900be 0x249201cc4430192 0x38963c687890db2) (w 0x20344088cb71249 0x1b944c28e2509b2 0x8cc14d8a1f13a6 0x256c0d38cb5052e))) (q (q (w 0x287e4be80c908d2 0x38963c584d9101d 0x86c10e81c3190d 0xa5c125895b1c4f) (w 0x119400b80110532 0xbb401c83cd143e 0x13ec13884430192 0x2c04086862a8073)) (q (w 0xbb606481a700b6 0x110c0648c630d31 0x43446a81528d33 0x2c0434c8a1091ab) (w 0x110c064803911aa 0x1cfa01cc4fb04e2 0x3002138c73309b2 0x26ac3b7469985ea)))))) (q (q (q (q (q (w 0x26ac3b84a118fda 0x284451289ab8fde 0x1f044b38c009423 0x13fc29549678f7e) (w 0x6b45c3834b081e 0x1b8a01cc4430072 0x287e2078a0512e6 0x28963718b1f0799)) (q (w 0x256c714c92715c5 0x289419283230702 0x32401c8a1f09fa 0x77c1cf4e2b8886) (w 0x38ac0d38a251602 0x32401c8a1f09fa 0xbb43db4a258886 0x110c0648039143e))) (q (q (w 0x25844d44e2b944a 0x1cec1598a109c5b 0xa6c4b34a119c5a 0x55450882330526) (w 0x21ac232815108d2 0x4241f98ddd18c6 0x280450280ed021a 0xbb44f78e2b0dc6)) (q (w 0xe450f8a251c32 0x95a176c4430192 0x6240c382951ada 0x11ec286853d19ca) (w 0x6b4590834b0a52 0x32401c8a1f05da 0x34bc2e240398886 0x1934436887b0a32)))) (q (q (q (w 0x21fc1ee83df0c92 0xacc297822916aa 0xe431e800085db 0x11942058ba08887) (w 0x1e1a4b3ca1b15ba 0x1e3a508c82909a6 0x3ca50fc83109a6 0x110c0648967063a)) (q (w 0x289402f8a90944b 0x3241a38a1d08ca 0x312c50e84150886 0x110c06480391b22) (w 0x1e1426988269743 0x2e8601c8ba11a5f 0xe46b6ce1b0c55 0x20c26eec4430192))) (q (q (w 0x386e416882b11f6 0x203440988fb101d 0x202a70dce1b09a2 0x35b2715c82909a2) (w 0x3cc0d3805b1482 0x32401c8967063a 0x28726b6cba10886 0x377250ecc4b082a)) (q (w 0x312e22180c918c6 0x14bc2908cb70b81 0x21ec4bb8d8b1bd2 0x1924326864f130a) (w 0xa64159830d0466 0x5446588a3d02aa 0x2874715862b1942 0x27bc01c84430192))))) (q (q (q (q (w 0x312e5d08c4b1c32 0x92c1698c9d0325 0x312c68b8cb51446 0x30cc3158ca11bba) (w 0x110c06480391ada 0x2a7c6ee4c4b9742 0x144451a805d143a 0xe427d8ba11896)) (q (w 0x2b125d0c4430192 0x13444074ac58646 0x29046ee4c4b905a 0x364451281a700b6) (w 0x32401c8967158a 0x3772512cba10886 0x134c0f0878500b6 0x63c2878827153e))) (q (q (w 0xe4512850b0a22 0x272c66b4a259742 0xb4c186864f12ee 0x31b414c89ef0536) (w 0x37746588155182e 0x312c31581511c32 0x28746198d911c56 0xe45d08a2509fa)) (q (w 0x1c824e5c4430192 0x134463a4a1d89a2 0x261c4de4a25996e 0x14a46728294930f) (w 0x37d214acc510b26 0x32414a8d911b62 0x11dc20a834b035a 0x272c5c380391642)))) (q (q (q (w 0x33e43ad40398886 0x1e3c26c8812852b 0xa544b089908887 0x20b4269878a852b) (w 0x1ecc26987749397 0x1d0c26987328eeb 0x1b9457f8306958b 0x1ad443686530d96)) (q (w 0x14bc1598b54970f 0x249c20589f69743 0x25ec3c549f787c6 0x1e1a628c7870f1a) (w 0x1e2a631c81b09ae 0x3152636c81f09ae 0x227c3728449130a 0x25bc36c843d1112))) (q (q (w 0x387426b852f0f1a 0xcac1f98ad28893 0x21ec33f8c550b7e 0x1bd437d886d130a) (w 0x129a569c52f09e2 0x134c4174a2f945e 0x272c508897b18a2 0x20ac269878898a3)) (q (w 0x32c65698b9098eb 0x210441c88451a66 0x1732672c835107a 0x15744208d3315a6) (w 0x13644084cf9908a 0x2a044b784f11adb 0x15742bd86cb12f2 0x1e2426c880c9b17))))))) (q (q (q (q (q (q (w 0x35b66b6878c9b63 0x129c4c283f318a9 0x362c2bd836d0d96 0x36c42ae852f0b46) (w 0x26dc4444d8b9ada 0x26de23485a318aa 0xa52658c5a31961 0x59c65d42958566)) (q (w 0x14bc1598ba10b82 0x37a621680e29bbb 0x37742e082291975 0x1e326eec52f0566) (w 0x227a6fac82f09a6 0x13c44bd889f9786 0x38b642088391a66 0x2114699855d15a9))) (q (q (w 0x15ea56ac52f1072 0x31524c0c5451302 0x1cfa4ccc55d1332 0x135439f4e2f9246) (w 0x1354717880a9c63 0x38ce17a892e9c5f 0x1cfc3af85a31649 0x426a88111026)) (q (w 0x24ac0aa817102da 0x2c942378000964b 0x24ac0b880011c62 0x1f7426887e0964b) (w 0x20c426888129c63 0x2fe66ef8bf89c6b 0x1a9c33484f506f1 0x27ec25c8e0b0c46)))) (q (q (q (w 0x25e44a089771b96 0x192c32785370b56 0x300447c892f0c92 0x11bc17a822910fe) (w 0x1cfc3af8a4f0566 0x5540b8816d02e6 0x201c5288a43090e 0x204c6548a4d0fe2)) (q (w 0x115c507437989aa 0x1f7426c87788c47 0x13441ed87208cd3 0x283e50e871c91f3) (w 0x28763af84d10ec5 0x377e38e84d90e25 0x1de271bc409124d 0x6923efc7df09ae))) (q (q (w 0x13643e341a58d76 0x22e226cc0390eee 0xf3423d86bb8696 0x6542934e399256) (w 0x198271ec52d1c77 0xd3c1d9841d100e 0x362c65889b712f6 0xf3450d838d0876)) (q (w 0x274c372886d0cfe 0x11f413882a908d2 0x36c427884d91256 0x263c2e743b39ada) (w 0x263e56e892a92f7 0xf34495831d0d75 0x362e5fd8b96936f 0x26dc1948e3f867e))))) (q (q (q (q (w 0xf3471c898f0812 0xfcc4c74e399256 0x1704372898518aa 0x38e44be852f0766) (w 0x168c7128db109fe 0x13641528d6d0886 0x1b941f9858c8767 0x11a450d85c3140a)) (q (w 0x26141f989bc8b1b 0xc24050864908c2 0x1634276815517e2 0xa942d1823f05ca) (w 0x13bc1f986d68b1b 0x170c4db8a050dca 0xf3449584691436 0x34462895a8daf))) (q (q (w 0xa9436b8b890026 0x256a36bc4d91256 0x28824dbc39f03be 0x263c2528c6103be) (w 0x13f44db8a1b03ba 0xecc2c686690dae 0xf3449584430b46 0x29e236bc4d91ada)) (q (w 0x25344ad49b79496 0x8fc4c388ee92b7 0xe944ad4987854a 0x59c5d0495b8736) (w 0x2fc294827112fa 0x1b8c1b183590026 0x261c334895b0652 0x10246698ddf0452)))) (q (q (q (w 0x139c712898f07e6 0x13646b683cd1256 0x110c1d986d707aa 0x1b5e1be8a1a8767) (w 0x135c3bb82a518d5 0x2b5441e495b8072 0x38b44224a21906a 0x11a436b8835107a)) (q (w 0x129a525c4ff0382 0xecc5258ad597ca 0x299c22b88b69497 0x261a525c3b31496) (w 0x292c4424be58452 0x135c3e44a4b8766 0x1e325f8c0390eee 0x256c3c64c5589ae))) (q (q (w 0x256e00087df09ae 0x11243c3834917f1 0x13fc0008c6d09ae 0x2f226efca4b0766) (w 0x292c6ef83b3091e 0xbd46ab82d69793 0x29a461e4d5785ba 0x24bc184846b0c9a)) (q (w 0x8cc11b8d5712f6 0x1dcc3c686d9139e 0x135c4ad82a50ef6 0x40aa8c6d1252) (w 0x292c5f88bc909da 0x2c7c0e08a2092b7 0x292e2348a1b0a16 0x26062ae84f11301)))))) (q (q (q (q (q (w 0x20e441a852f1331 0x20f442288411a66 0x2f261f98409124e 0x2c7c204850b124d) (w 0x28ba61ec3e3116e 0x30f427f81c11792 0x256c1f183d51496 0x168c62a4a4b8766)) (q (w 0x22e25e4c9291a42 0x13fc1a4895907ce 0x30f61d98a4b12b6 0x20844c08b491331) (w 0x31b41ea84490a5e 0x38745e4892912b6 0x30f463144499496 0x33aa224ca4b0892))) (q (q (w 0x8cc3ef86dd1aae 0x111463585890452 0x135c152878d0e26 0x2f1c1f984ef0002) (w 0xfac5e48449116e 0xecc4ad8c6d17e2 0x1c4a1d9ca4b1252 0x1f2a222c71f09ae)) (q (w 0x112601c877709a6 0x168c6c8889f18a1 0x37d450884f11396 0xd442458d588dbb) (w 0x146429a8a811716 0x1704372886d12f2 0x173c15282ef05e6 0x1b746588ad3083e)))) (q (q (q (w 0x1574508852f09e2 0x364448989cb0382 0x31d46fa85a30892 0x2492245c4ff0766) (w 0x261443d851b04fe 0x15ec36586cf10da 0x1574508852f09e2 0x122c1ea89cb0382)) (q (w 0x36444898c7509fe 0xecc6fa85a30892 0x122e1bf8a1a84ff 0x1c6a36ec91f110a) (w 0x85244fcb1b10fe 0xc0c44f4925843e 0x156c0ef86e90b9e 0x1dd443b85530ab2))) (q (q (w 0xaa432989411436 0x222456286ef0dce 0x244c234847d0916 0x15666c884491a5e) (w 0x34943f084d30ef1 0xc2410f877505ca 0x17043778653061a 0x15642768155054a)) (q (w 0x1b7450884fd0a5e 0x34bc6c889131396 0x9fc6fa85a30892 0x244a13fc3b3143e) (w 0x2d3a2accd2f1436 0x21a42948ac50a5a 0xd142248d2f17f6 0x1b942ac89131b22))))) (q (q (q (q (w 0x13bc1f98589130a 0x37d448981c10866 0x1b761d985591b22 0x8a439084d30e25) (w 0x170437689770b02 0x1b74508852f054a 0xf541f583e31396 0x37d46c885a304fe)) (q (w 0x9fe1d98a1f0892 0x8cc14380a11681 0x21ec2e185a10b32 0x11a436186bf15b2) (w 0x136423e82710552 0x9c45408e2484e3 0x9fc20784a706da 0x2bbc27784fb171a))) (q (q (w 0x36c42218a790646 0x2e32138c27f081e 0x129c4b982710dae 0x24aa138c27f081e) (w 0x18d42a243b395c6 0x148c0ca84ef0512 0x134e1b2835b18e6 0x15141198a750d85)) (q (w 0x300c21884ef0b32 0x14c2224635881a 0x22f463188fb0452 0x18d4194835b09a6) (w 0xdb41be8a87075a 0x31b42ae82a50766 0x2564495827f0002 0x9c44948e1d17e2)))) (q (q (q (w 0x1d4a269c4e708d2 0x21fc53d844502f2 0x22b45cb463582aa 0x256449583290676) (w 0x9be4ac892b04de 0x87c11489d50889 0x9bc6318cd712ae 0x25e44bb8a8109de)) (q (w 0xdf431a86490c9e 0x157427683b306da 0x135c494892b18da 0x9be5f882a50002) (w 0x5943ef8cdf0ea5 0x1b54329887f11de 0x1114206822913f6 0x9bc1ea83eb124e))) (q (q (w 0x31b400084d7054a 0x2fc470e892909a6 0x9fc138892b12b2 0x9c61d6868a84df) (w 0x22dc5028a1b131d 0x9bc13f840f12e6 0x22dc6c183b2875b 0xeb44958959091e)) (q (w 0x14a2137c27f04de 0x171429683ad801e 0x2a041a286bf10f6 0x37945fc836d09de) (w 0x11dc234891f068a 0x2a4402f80f28767 0x272c1d984fb15de 0x11ec56282a9143e)))))))) (q (q (q (q (q (q (w 0x34bc6c8847d08ee 0x244c63a827f0892 0x244c6c8888504de 0x8cc2cd43b384de) (w 0x21ec15282870b82 0x15ec36a86cf15b2 0x284427d855d0a5e 0x102c0508433143e)) (q (w 0x249c4fb89cb1436 0x31d41d983d507c6 0x244c2248d2f1b22 0x2bba1d9c27f04de) (w 0x1b94436867f09de 0x2844195845713a6 0x2b1448f83cb0552 0x11a423e84770916))) (q (q (w 0xecc4e5827f0892 0x9bc4898d911a5e 0x9bc6c88913110a 0x11162058adc8767) (w 0xecc1f189270ab2 0x9bc4898d911a5e 0xa9426c426f84fe 0xa2471e85c084ff)) (q (w 0x1bfc37d8ad910f6 0x38942328b910142 0x136413784af067e 0xece22185a31b62) (w 0x38941d98cb112f9 0x12bc27f8db104fe 0xca450d84431ada 0xf3413784bf0982)))) (q (q (q (w 0x19a44d98bd48767 0x2614119823f0dea 0x265427785891372 0xfcc24f84a10142) (w 0x1364257845f08ca 0x168c26083cd1436 0x9fc1a0826f0886 0xf346b683290766)) (q (w 0x9fe13784bf0982 0x9bc13f84df1109 0xa1c55385c084ff 0x1ad44368ad90dca) (w 0xa9429784ef0a32 0xcfc4be8aef1c4a 0x286c194885b0656 0x282c05084bf09b2))) (q (q (w 0x103c4b9826f0982 0x1be419443b384fe 0xecc20789731436 0x9bc25f84c104fe) (w 0x9fc270826e84ff 0x1d8426b875284ff 0xece13f826f0986 0xf3613f82a517e1)) (q (w 0x3874373855d16d5 0x13f42978bc70b82 0x24a449584af18c6 0x9fc636826f1792) (w 0x157429689a48887 0x299c27f8e1d0a46 0x31b41e684430676 0x247449484af1792))))) (q (q (q (q (w 0x13044ac83291256 0xf3613f826f097e 0x2bbc27782f5132d 0xcec1e5836d093e) (w 0xca4495891d095e 0xecc25f84c112b2 0x24a4636855d079a 0x24aa1d9c26f04fe)) (q (w 0x13044ac8329067a 0xf2c13f826f097e 0xecc27d8aef093e 0x256448e84bf1c3a) (w 0x9fc1e6892b04de 0xecc1c18e288767 0x24ac1378959097e 0x137c137427f84fe))) (q (q (w 0x9fc4898d91110a 0x2212137c26f09c2 0x1a64426427f88f6 0x310a1d9c84b0ed2) (w 0x1f4c38c87c307b6 0xf2e3ea87d90f8e 0x55469e8b57125d 0x38ca1e6c26f02da)) (q (w 0x3842221ce35144a 0x11262bf85d311f2 0x215c5ab81631801 0x1912247c8550e9a) (w 0xbd43f784d3821a 0x2bc226bc26f12c2 0x32ec32783db0452 0x13664978309196e)))) (q (q (q (w 0x58c2acc1650e1d 0x123c26b84d90b37 0x59c621875a8c6b 0x1dac1ed80c511aa) (w 0x1dc43af87110e62 0x31e2334c26f0eda 0x377406288d5161a 0x1d444a0887b16aa)) (q (w 0x192c32683db0452 0xc2465b8cbb1972 0x123c27f826f125e 0x166c234847d0cd2) (w 0x11a433484d70c6a 0x116450a459b88fa 0x9bc2cd8109029a 0xf6c5fc8a208b37))) (q (q (w 0x20f4404872508ae 0x11a42cd8a1b14f2 0x2c341d9459b89fe 0x193443d89d30b8a) (w 0x227413746698612 0x1a8a2cdc59b0d17 0x10bc0868109194a 0x9bc2cd840f12e6)) (q (w 0x166e0b18442885f 0x313434cc68b141d 0x54235ac6ef0ca6 0x9bc062834b075a) (w 0x21ec2e2852d075b 0x386c3268e2b0d7f 0x11a45078229189a 0x312c23e8a3d09d2)))))) (q (q (q (q (q (w 0x13a4152842f0d16 0x10be1378039061e 0x155c1d781fb007d 0x1cc458d875a807f) (w 0x13f2361c7711032 0xc24334864d0d7e 0x11a436184d7091e 0x59c398448f88fa)) (q (w 0xfc2ad86350e22 0x9bc50081090702 0x434084848f0d16 0x11a45028a01081e) (w 0x1f92247c26f08fa 0x235437780ed138a 0x73c2e18645018a 0x351468d8d3518f6))) (q (q (w 0x142c0c58511031e 0x11a42478a1b0322 0xe4187847d1556 0x10be217826f09d2) (w 0x274c29683ad1c55 0x28f415484690b8a 0x1ad401c8a3b08fa 0x28f415484e91896)) (q (w 0x11f401c842f1476 0x10be268882a875b 0x123e6258ca90aba 0xeb2217c42f1019) (w 0xa9418743ad89be 0x136231ac26f0072 0x55417a892f1972 0x3402334c26f02e6)))) (q (q (q (w 0x170c4d8857f0b4e 0x21ec4bb85390a6e 0xf6c326864f16aa 0x1cbc4098229189a) (w 0x214c3d388011086 0x5541e6866910b2 0x212235ac26f02e6 0x19e420184f10d76)) (q (w 0x2f544bd8399128e 0x1ff441d884f1a7a 0x121c21d883d10aa 0x100c42846bb89fe) (w 0x184c33c855d09e6 0x16dc297894712f6 0x34ec2bd45058a0a 0x19e62e08cb90b46))) (q (q (w 0x158c282c7fb0a09 0x19e42db897b0aba 0x250443d89770d76 0x192c326864f130a) (w 0x10ec53d82f50c92 0x8dc47546bb890e 0x15840ca865d030a 0x14e42bf85250abe)) (q (w 0x18cc4bb852d1a26 0xf6c324864f16aa 0x1cbc4098229189a 0x1e9c400884310ae) (w 0x11cc35d885910a6 0x5cc0aa86b508e2 0x25ea2b0c4ff04de 0x1ad62ae82f50b46))))) (q (q (w 0x1d2c3a8874d0e9e 0x9bc0b881550ac2 0x31341ed87ae8ac3 0x1c44398876b0452) (w 0x1aee3b687710ebe 0x29840a3c1470951 0x5cc35d8561081e 0x13b4187816d02e2)) (q (w 0xeb431a826f0072 0x2d8c250814c8ac3 0x5540b187470176 0x351417a8d331322) (w 0x142c28888450ece 0x130425f84c30652 0x18d41378561095e 0x4a1875a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(1,1805979736741134346),(19,7969898751338826875028),(28,1499231),(31,584378731052106103084595511440),(38,23576488605835282576695306),(61,1094503917570736158),(74,10183021592041931055122),(77,65289853400927223210492040),(78,544757697290793403921059741836),(90,14462634693044667080722),(121,16309092526),(130,222849156487367541195838472202),(139,1425502),(150,27506272499040244306853919),(155,1914089222441812010),(157,30831297983199158429081634),(163,8117553796210123595927),(165,1053956124741918895),(171,86441664338046867269173273),(172,34156102417216046910119953),(183,87421443293329),(194,14905419600110310195234),(204,161631833489447),(205,161635054714919),(207,96768768680078),(208,100616454479923),(210,8929264587446643253417),(217,788217356233130129),(221,127243279689435022388150280),(224,127008761372879),(233,11585037196439035527179),(234,2435231450700189941770),(235,1342130966025822218),(238,1058470170937868475),(240,8707921672960638042284),(254,113813010899089),(260,1941645),(263,7674777890848593273003),(265,96218677321873),(267,792729752825872427),(290,11289668611578937106450),(291,282280554095039643588122443794),(292,11289920815357093109778),(298,8929070911222122463386),(308,126034796609696959604080660),(311,1294431),(312,7896026205551489114135),(319,118211460325577),(330,56220806559244985273942041),(346,120960977158219),(354,7505387856700126030729720984199195),(358,423370803921633306),(371,113811735838895),(374,2292167331087492985799296109715473),(376,34155069322960886986653713),(391,12215115830),(397,14499591248083033849922),(410,101167352119471),(411,6775131975356348764950071230414920),(430,1094502817254269129),(432,1094495120404390089),(440,423355959239458838),(444,579420623517691076639999123543),(445,6775141880085588885621298107613254),(463,129207784546474),(470,8006855316272865411167),(473,73148498291576594332319776),(474,13577312604388730839117),(475,100617059295386),(479,14351864159359312584731),(485,70729761343783770968735776),(486,8928949272794456850488),(496,277331515939561726010775109666),(498,1026937277300465809),(500,109412145684622),(511,2332724718724998253256492586385418),(512,111838699131638170830815314),(513,916177787583101432530488442964),(514,12470512451469814947858),(515,12470512453668838203410),(530,355801964828901393),(533,133605831123122),(535,1053962173397418079),(537,1040450275608510671),(538,4612194984015730294826),(540,73752592536779443454320793),(542,287236849568908836341021352023),(545,599228873071779499056403054621),(546,133605160050901),(548,4237642519590567436391828755464481756949119005),(549,8966158060200966676649),(580,247616723276773655335487995922),(581,8670996654669971448011),(583,8634058124472924086367),(585,788217906391629969),(592,70730241089748374423928927),(610,1026942225773822109),(611,120407261962397),(615,827014676888993628745944915982),(617,120409073909919),(619,8080394565993445695517),(620,4908853198905388775992944193110048),(621,14462675245236683915294),(622,121506236194840),(633,194620672491619),(634,194621209362531),(635,194621209395299),(637,15705358563),(638,16242229475),(639,16242262243),(642,18581704767539140648387692964310280142728779788640258202468384),(655,13208332681419566997542),(656,1657386792259280913),(664,8929278094399113904282),(666,1612345298024587305),(669,113652309221987349571502152),(670,15638003880),(672,127008761110703),(678,932332544577421457),(684,684626310412345368),(691,1094498968896454834),(692,2515288693821595256373964144181282),(693,8670987640872774353070),(694,1067481765285863566),(695,100616052662417),(696,15906472108),(697,63145347823023719496319548222385512474),(699,8458366497383650343857979038072858),(710,39050697310331350254633983416753152055),(712,100949254004974105169363023),(717,599228873071779499056403030041),(728,113652751979875015265288244),(729,4243233078744483151910),(730,16443408564),(732,940945655644488539370343047216),(733,14698537165),(741,1630397080600928354),(746,3539038),(747,1751936541212688394),(748,1089991520709894349),(749,1769950939722170378),(750,113811266068646),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,1823994135250616330),(754,1842008533760098314),(755,15089887040847405711394),(756,467996951341241270804879163528),(757,3449143),(758,3023169),(759,3514655),(760,3547451),(761,170435509936178),(762,128657693171867),(763,3481873),(765,4243174508307478405146),(766,3514649),(767,1540348726613663766),(769,3383583),(770,2547999),(771,127248408100490533333819430),(772,128107870232736),(773,3547423),(774,14499591230488700059682),(775,1026940026079535257),(776,14794739135668052885538),(777,3187043),(778,10884029392041627942946),(779,16309330098),(780,3186987),(783,15638143153),(784,3219795),(785,599233709697994210938191503560),(786,13577366650333239771184),(788,6863017558368784269427),(789,968374535870169230),(791,34456821090472030252523530),(792,3285347),(793,3383607),(794,778297),(795,2028404386283927211470834052096027),(797,1040451374918820039),(798,14630510679),(799,423371354281492506),(800,117570471175457090184601610),(802,10738720922),(803,10551929453568162258970),(808,157783677075488),(809,3547457),(810,226503422312496),(811,118208171548814),(812,3285353),(813,599233709292125307270466224332),(814,14942313105852063088706),(815,15052993570294320398402),(816,30226318708691662164000839),(817,3318091),(819,13724936101522781741108),(820,40213893466420919708230506730991583261),(821,3318109),(823,1094477526137757862),(824,12765845008632473411666),(825,3514703),(827,67133518563449852033142546417290903586),(828,62481180327858898616473598721283391544),(829,396364600662482975),(831,1612350795918622790),(832,4219253764885110406635521900691482),(833,3449175),(834,4612194984016132948048),(837,118208238592095),(838,2535581007247571375893920432644156),(839,309520375071023889232731373602),(841,3514715),(843,247616118703174372530829410332),(844,8043748803317685018640),(846,14942313108601580388418),(847,163425616602537183590800834570),(848,37783211930970660580843549),(849,118208238706830),(850,113652604369893079082917949),(853,13577366650333038239821),(854,129206173704365),(855,52174511276858908223245567086349860904),(856,1040432130981740587),(857,111829881547431942942285874),(858,37783175123059700429750301),(860,8929264583050610270409),(861,70729761208659289473220636),(862,3416427),(864,1526756559844163594),(866,1666456668710273139),(867,277331515939597768003812868140),(868,114363102478407),(870,113647956303833699731177528),(872,127005875183673),(873,4612208498113818460254),(875,8412701705241391390923),(876,86869271273502),(877,3449203),(881,1026941125993791638),(885,1441184320109936669),(888,118761684787223),(889,2329668603827925542803029412029136331589442111276283396130),(891,104575551798932480008347677),(894,10671595674),(896,10551947470165694996502),(897,12282306713),(898,8966176092744169619654),(899,247615514018881117783834509330),(900,3473502),(901,8375664079363223412878),(902,259998541189180248672323338274),(968,1058472920723611790),(972,4243233078744483184682),(981,118761685901462),(983,11843372707404541722672),(984,103916131229862),(986,1860096054491144290),(988,8486285983814104309792),(989,8966135553199758074039),(1036,133051376902172),(1041,100066027577372),(1069,1094495120471548102),(1070,1089990971021205705),(1071,196819561537603),(1072,196819561537571),(1073,1026940026280878283),(1074,1053962173465305230),(1075,62476231102966383782455475327660859426),(1076,1026938926232289433),(1077,118210788794518),(1078,3383655),(1079,2629919),(1080,51681073430560),(1081,247615514129579597174357114890),(1082,68461732463515501654594094218292461602),(1084,102816283074587),(1085,3449209),(1086,129207784399023),(1087,1441214006923886609),(1088,1094503917638443206),(1089,118761685827727),(1090,118761685909711),(1091,1026940026482163865),(1092,1693417239149863000),(1093,8486484160886587252763),(1094,3506270),(1095,2842718),(1096,6973711533059362496566),(1097,423355959239426062),(1098,3383390),(1099,57180913598520),(1100,828762947891413043),(1101,15089733922307694649371),(1102,118208238706833),(1104,51680335159311),(1105,33853022344527157685223464),(1106,63777983365176),(1107,61057653792546199937327158),(1108,3481959),(1109,837753099548024890),(1111,522479686094930008),(1112,127007485984943),(1113,100616052662414),(1114,11437373169657520209951),(1116,1040456873416392902),(1117,1094495670428688586),(1118,8412692695292820635790),(1119,109414243783225349371682914),(1120,175924612169745),(1121,129758144512043),(1122,1058448728514674830),(1123,1058459724436398255),(1124,1094477526137757846),(1125,101167352111254),(1126,101167352111257),(1127,103366643761179),(1128,1094478076094898346),(1129,85769423659067),(1131,1058439931279917086),(1132,101167352135703),(1133,87971601784974),(1134,10551947470165694996494),(1135,213861857034279),(1136,1040440377856114857),(1137,13577312593941759467568),(1138,127558852591791),(1139,113812742217870),(1140,96217938968721),(1141,170427993702438),(1142,1058448728716075162),(1143,1441220604195176496),(1144,4612194984015461744688),(1145,1711436585125765173),(1146,118211527385238),(1147,824256049930616982),(1148,8043428996612488831055),(1149,37783101309059610951745584),(1150,2629947),(1151,8523422700980246069390),(1152,247613398288011824690650169360),(1153,1044962122311065775),(1154,936862532685258894),(1155,26296202859679909463449626),(1156,932341340871843994),(1157,927827293534535741),(1158,55314591967526261657600136),(1159,3481935),(1160,1441214007192518697),(1162,3383643),(1163,3416379),(1164,2535581007851665260734022372622370),(1165,11812593815),(1166,1026942225773895887),(1167,1040449725382910154),(1168,3440734),(1169,4169428079251955122201),(1170,96218677297201),(1171,125358554357967),(1174,175930249486368),(1175,522465939313590304),(1176,2629943),(1177,270246216762392598),(1178,777500098112323837167787278395),(1179,2810143),(1180,963870386016690230),(1181,14430150866),(1182,117269494108169190139822114),(1183,1040432131183337622),(1184,3416445),(1185,932341891634380959),(1186,963869287847886934),(1188,98967590600828),(1189,986391133402873998),(1190,1062978718233223343),(1191,1094504467595583658),(1192,3383631),(1193,3416411),(1194,995408229805039670),(1198,1040432130981970062),(1199,8486484121853924925523),(1200,10469482555),(1201,563001633689305117),(1202,1035930179346415677),(1203,1094500068206674070),(1204,1612350795918393382),(1205,28411823012470417455759374),(1206,8633787858466026315806),(1207,8929278060856559296542),(1208,116560246309013),(1209,16309330130),(1210,8486340030308973068315),(1211,3481969),(1212,3383659),(1213,4612208495361817772064),(1215,8634058125027915120782),(1217,14955417426364607916704153666395979791),(1218,3383667),(1219,4612203977468472123440),(1220,118211460325521),(1221,12416630957),(1222,1053962723422486682),(1224,4612208486565724749856),(1225,4612208486565456117789),(1226,129207784677578),(1229,8412701704141611303112),(1230,3039543),(1231,188573224206392),(1232,102816753819802),(1233,4612208495364770594872),(1234,4612208495364770857016),(1235,986391133470056590),(1236,2213875028714173235226),(1237,56220806554708397479165978),(1238,247613398103517356855681761290),(1239,247607957051759260403119570954),(1242,3416435),(1243,8634067138824709480654),(1245,114363102060686),(1246,1666400589322010674),(1247,1053944579131490446),(1248,4611951761594547175450),(1249,14020966716625668972576),(1251,4243215057748501389391),(1252,113810192195734),(1254,1058466322848465038),(1255,37783175041983912020992050),(1256,175925551824928),(1257,1693415589211209784),(1258,896331460222980056011221336171),(1259,1058448728581857422),(1260,34758794281953104350126106),(1261,13651108582383788974135),(1262,2213857014314589954070),(1263,3481963),(1264,1058448728514674833),(1265,103915594293390),(1266,96218677321870),(1267,11585073225236054728730),(1268,563001634427650090),(1269,104576695600647841765384221),(1270,113257550340174),(1271,11678122033),(1272,14020088508102268911676),(1273,114363102445727),(1274,113812742348942),(1275,8966144558749409992854),(1276,118211393167510),(1277,13577366650333239574576),(1278,3449191),(1279,1040449725315760270),(1280,129207314784410),(1281,1026942225773961431),(1282,129207314825421),(1283,968389380955103382),(1284,14430126247),(1286,4612194982365254361105),(1287,981897978128883728),(1289,118211594494102),(1291,99517681959056),(1292,118211795796118),(1293,125358889951436),(1294,981897978934190108),(1297,12416557208),(1298,1089990970416472159),(1299,1026942225236975816),(1300,125359158419656),(1301,1693417237404647449),(1302,121506706440334),(1303,66499000725604620499034319),(1304,1914089222441615402),(1305,932356186829086879),(1306,125908712800351),(1307,119860593279071),(1308,247607957310063223078939590666),(1309,981897980679020598),(1310,981897978665754648),(1311,1026938926433222798),(1312,1094477526070509718),(1313,119861130412127),(1314,125908444364895),(1315,117661570023519),(1316,1094477526070542490),(1318,1053959974374162527),(1319,963883579619401744),(1320,117661569515615),(1321,56524034363536096271450254),(1322,12322888959833724805134),(1323,3468343687822224572433),(1324,1053941280395296874),(1325,262473513392650549699564290058),(1326,12617969311018801094687),(1327,788225053955334286),(1328,1094495120471548054),(1329,133605831188693),(1330,1094498968963555482),(1332,309519165997612314212440637474),(1333,37783101295536165739692064),(1334,10551929440923711389721),(1335,563013181648863288),(1336,423388948615282714),(1337,481935743771099215),(1339,127007620407462),(1340,8634067138824709456076),(1341,1441220603993653277),(1342,986391685037965471),(1343,100617260679191),(1344,13356005721448725102666),(1345,122105677195626758332055586),(1346,127008090284191),(1347,125358889861273),(1348,126034464712438064106168349),(1349,86441664356061815668711446),(1350,68916704768358342830153928),(1351,936845490254913676),(1352,8412692696942356586638),(1353,7969889744139572134036),(1354,14942272563556993196059),(1355,120411020517589),(1356,120410483581133),(1357,1099011914171326642),(1358,202317723697193),(1359,1099011914909311159),(1360,842269349196734606),(1361,100615985512590),(1362,134156727762995),(1364,102815746965565),(1365,12215058489),(1366,8634058125577939419334),(1367,3468397745861227175958),(1368,3407966),(1369,63144820480375838162978865977171083298),(1370,3121246),(1371,563013732344250460),(1372,101167351095319),(1373,1855551773738893372),(1374,7674566194725924225164),(1375,15638077608),(1376,12550660253),(1377,12322906976431257542726),(1379,125359158263965),(1380,118761685827743),(1381,3514711),(1382,118761685852319),(1383,109412398888122354550677578),(1384,1058466323251216591),(1386,66499000730108219992170698),(1387,1950127361886519325),(1388,3547447),(1389,423369154989801494),(1390,14497276114),(1391,1094503917369909463),(1392,1094503917571113162),(1393,13960339658),(1394,990910679237206161),(1395,109412078534798),(1396,1058471270986408136),(1397,104576695564619044209549341),(1398,13356171447),(1399,133605831114962),(1401,133603213639863),(1402,12349530290),(1403,8966176092744169717970),(1404,127558852591655),(1405,127007486197935),(1406,968374535937319057),(1407,931042135330205494972193898544),(1408,1089973376687325334),(1409,1441184319908610073),(1410,66498742218954119836795020),(1411,109413689344166),(1412,824254950418817166),(1413,127558852821207),(1415,127008761307311),(1416,15369650290),(1417,423371354281426970),(1418,113810192195737),(1419,12765561280205473407007),(1420,1089998115900416159),(1421,4612208484366634188825),(1422,8707921672962785788108),(1423,1058470171944542412),(1424,127008090284215),(1425,1612380482799722594),(1426,1089988771393577055),(1427,10551893412126692425745),(1428,8929215044004330766538),(1429,51680737886240),(1430,1441220604195176480),(1431,13577366650333239771216),(1432,113647513365766309310562358),(1433,15089999657227509891106),(1434,100065222270992),(1435,8929070911221921120426),(1436,127005942538393),(1437,30225285546889652440727562),(1438,127006881423399),(1439,127000640020519),(1441,8412683683694915084441),(1442,238048294404128),(1443,120960976511003),(1445,8670987648019868516461),(1446,51681073496096),(1448,37783101309053011734274065),(1449,927840490828922958),(1450,4169432579003828797472),(1451,10469900349),(1452,113813010702478),(1453,1053962165746786371),(1454,103366643630131),(1455,103366642786331),(1456,118211594076303),(1457,972895731106177177),(1458,12766097270135124099163),(1459,2744641),(1460,806196014372839450),(1462,13873608931871713525801),(1463,14020088509751939129436),(1464,57495885677360311363502085869878763594),(1465,8929206035155875692742),(1466,73450951463264433928257740),(1467,12618090910408166268998),(1468,1094504467595583690),(1469,113652751979875015265550420),(1470,972895730301067417),(1471,12322848430735546228806),(1472,522480785271013458),(1473,563001634427633696),(1474,1022640630961644136171813126228),(1475,13245325257006266122288),(1476,127008090284182),(1477,1630361895557636173),(1478,133605361385687),(1479,69823878770938177635631308),(1481,986391133470056598),(1482,232756605736840407239085965329),(1483,127008761258150),(1484,16443408573),(1485,73450951463264434129682638),(1486,1089973926376063130),(1487,118761685852310),(1488,4169428075403664424985),(1489,6715326463252474626078),(1490,226503153811488),(1491,1090000317138518221),(1492,8043744286519219970071),(1493,1441220607819079721),(1494,1040455770481934478),(1495,102816485294234),(1496,133606435258599),(1497,8006855317920656318642),(1498,12618090910408166268950),(1499,4612212995665527406632),(1500,8412701699742960402574),(1501,1094478076094898330),(1502,1914154643182379078),(1503,9003105606939157643476),(1504,1040432681274704047),(1505,114363101438023),(1506,16617195854582279560451134474103775242),(1507,8929282601847367581903),(1509,1044962122311327951),(1510,534854176828936409132123234454),(1511,1058470170803519662),(1512,8929206035155875651785),(1513,129207314809039),(1514,1711436585595797564),(1515,15089945614031377539106),(1516,10551929453568162258958),(1517,102816283074603),(1518,114363102470286),(1519,113810125045910),(1520,7674777888648361869336),(1521,127007553347729),(1522,37783175123045956735918097),(1523,1058460275534569670),(1524,70730683825120790760251596),(1525,86441553801713007995387935),(1526,133604757094517),(1527,134156727894067),(1529,127008761307319),(1530,127558852665510),(1531,133055538471123),(1532,127008761389254),(1533,118761685827751),(1534,10671562897),(1535,1657386792192180272),(1536,4612203980767074123808),(1537,133605831155925),(1538,96768768655505),(1539,1058449279075868826),(1540,8966176092744169758924),(1541,119861331804371),(1542,282280555164959807612756787240),(1543,109413152407694),(1544,12214255646),(1545,87421711761550),(1546,936862535235526815),(1547,8670987648019868377263),(1548,819754099772031030),(1549,7674741838959682371724),(1550,6863008500583537827867),(1551,972895727750733974),(1552,1040428282691272873),(1553,66498447071048940483936400),(1554,127008761233447),(1555,66498483964537087903039633),(1556,8966144560948835467414),(1557,103915862720668),(1558,103915862761628),(1559,2176963526166969524246),(1560,2066283060625804623894),(1561,1089990971020722319),(1562,806227352735907895),(1563,1094498968359354550),(1564,8634058125027579388063),(1565,842261101920100502),(1567,1094498968963571890),(1568,8966135553749580988598),(1569,37783101309046964621672465),(1570,1040432681274695830),(1571,6973711525362110013470),(1572,3209981193195796766737),(1573,119860592771167),(1574,1441214006923829265),(1575,1040450824424702118),(1577,8523422700980582056135),(1579,111829918476942290041921591),(1580,1878064824006098994),(1581,11437499272096421175334),(1582,125908511481958),(1583,3652689537967054798858),(1584,1058470169796755610),(1586,15503999119),(1587,1693422187086413880),(1588,127008760971415),(1589,37783175041983912222326839),(1591,133055739773139),(1592,127007553347743),(1595,4243016879569727856662),(1597,1089970077414260850),(1598,96218006151321),(1599,11812593834),(1600,133055739805907),(1601,133055739748507),(1602,810742502202261534),(1603,8412557569709665771688),(1604,100617260753049),(1605,96768768655519),(1606,1094503917571063974),(1607,1094503917638443174),(1608,102816753819818),(1609,101716571013289),(1610,127008760971335),(1611,121510666354899),(1612,837765749569536142),(1613,842269349196808334),(1614,833262149740863630),(1615,100617059385486),(1616,87421443293326),(1617,100615985504398),(1619,833266548525547670),(1620,1053955570891857998),(1621,12765628834200420605963),(1622,6774904225824438227951665614864398),(1623,118209245347999),(1625,833262699832221838),(1626,118209782366383),(1627,133054732345422),(1628,8929278042715557077101),(1629,133050571595792),(1630,7600878270131204579382),(1631,8486321992267675230262),(1632,53199082463666751791022216),(1633,247615514129579598823826194466),(1634,91819959640206),(1635,121510666248348),(1636,8633787863964255625246),(1637,127005405601934),(1638,113261912113209),(1639,96768768680081),(1640,56523923687580201645121566),(1641,125358554357905),(1642,1053944579802652841),(1643,1657386792527913008),(1644,819754099772031033),(1645,8043492043707663343646),(1646,12765628834750780792858),(1647,990912328639144093),(1648,117112015798416),(1649,15638143144),(1650,8929278100447434563676),(1651,1094503917571219657),(1652,1053910488633172043),(1654,1058472916629209118),(1655,128104850071694),(1656,133605830852786),(1657,14430126223),(1658,1089973376687399062),(1659,1058466322848276625),(1660,73148461663806873517482076),(1661,127558852329623),(1662,13208386729564038815782),(1663,8670996655768945770638),(1665,96768767614991),(1666,224308023345251),(1667,119860794867915),(1668,100617126535310),(1669,8671001163217602461900),(1670,1035941172315086919),(1671,12349530255),(1672,127008760987814),(1673,126452159619177),(1674,30225137972937062562979874),(1675,101167352111263),(1676,114363102257303),(1677,129207784276138),(1678,1089997561312190569),(1679,1053968764226060393),(1681,13355924648408021327914),(1682,129205167063215),(1683,968375087236792473),(1684,1094498966815842487),(1685,13651113095330339184727),(1686,1026942225639727261),(1688,15368888435),(1689,16242221173),(1690,1089970077414260853),(1691,124806650757288),(1692,8412557571359201657000),(1694,16241303664),(1695,6937183316948720518830955654995990),(1696,1693417239149862968),(1697,133056142106791),(1698,1099011914909573335),(1699,990912328102273181),(1700,68915671624569631903293594),(1701,65289853400915678606860424),(1702,8412557571909225906326),(1703,111829881506892948957519927),(1704,2292159898610742275262896285294626),(1705,842269899086995622),(1706,113811198918822),(1709,936862535504175246),(1710,96218677297303),(1711,111229846392176859430133864),(1712,7932924197298468274200),(1713,68613513974664914764382374),(1714,1878064824006230066),(1715,129207784317098),(1716,120410617364555),(1717,1040432681274720431),(1719,563013181648896060),(1720,601692660903777071975251804186),(1721,8486430102296889712670),(1722,1094461577984000030),(1723,1040418382992457758),(1724,511805451389564909778340492988831167217698),(1725,7674638256168252833807),(1726,8523364137141049614495),(1727,11437499272096421175318),(1728,8375664084311025746090),(1730,409871001766641678),(1731,981870484633411611),(1732,8486484121854260568154),(1733,8523413694331284431046),(1734,963853886832238615),(1735,711654509138894875),(1737,6862891406993494630427),(1738,7896044219949998620695),(1739,963870386016215063),(1740,1878060425422651434),(1741,1035926881885814886),(1742,203417369329699),(1743,11437373169657520111647),(1744,1026919682966642856),(1745,94911671576630870917136428),(1746,96768768598161),(1747,8560262142083443261511),(1748,11806970107764993884208),(1749,1035914785915191329),(1750,1099011913835569335),(1751,37783101309054662545375249),(1753,968375087236645023),(1754,13872987473606244515896),(1755,7969745628951496261768),(1756,86446239720618523787264014),(1757,114359947468889),(1758,98967590600816),(1759,1035889492785487943),(1760,133605830910135),(1761,981883686357368922),(1762,810742502202146832),(1763,133605830336563),(1764,128656685768782),(1765,14020579451587936239676),(1766,100617260679327),(1767,1094477526070509711),(1768,133605831155922),(1769,981886981669904411),(1770,11584825526706189361181),(1771,1089997559969808440),(1772,1049452525919731854),(1773,11585118260681968443421),(1776,1040450275608486038),(1777,508963389050650680),(1779,13577366650333239762992),(1780,65289853522512868277403784),(1781,13651680614305269342258),(1782,708167594684214036332414230550),(1783,810742502202245148),(1784,114855996206814692429742140),(1785,963872585039945786),(1787,702629717698109467),(1788,123315045813686740292534338),(1789,8486484108109022879815),(1790,6937153602757642903437406078885910),(1791,100949475365900790123339790),(1792,1089997561513517161),(1793,1040455771018879144),(1794,83570400632919),(1795,1035945572240769113),(1796,83570736390168),(1797,122407908650548009959440401),(1798,1053910490243981411),(1799,30225912763214154443350056),(1801,1032477053826637493076628840473),(1802,2312442299146564760276648040136722),(1803,109412029908202684592807978),(1804,12282224785),(1807,45943756446849577188196384),(1808,133055471337683),(1809,927825091356794911),(1811,68915671633582329186009230),(1812,125358554341578),(1813,1035947774887903327),(1814,4908922549240767751349920953327704),(1815,569514683359304237254332252192),(1816,981897980947456058),(1818,119860592869471),(1819,8412701704141611344079),(1821,1044962122311188519),(1823,1040455773233799369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x434500899b0951 0x20f442a858d0fd6 0x148465d456184de 0x13644bd85b7196e) (w 0x1366137817302aa 0x118201fc381007d 0x1b320a3c26f028e 0x62c0c7850d1616)) (q (w 0xfc19481910a16 0x21ec4bb84d90ab6 0xbd453d864d0c9e 0x5cc0b681550c6a) (w 0x158427681470812 0x128401c826f061e 0x4343ad403f875a 0x1dbc194858d1402))) (q (q (w 0xe4187803f0ece 0x51c204826f02da 0xfe1d684a109da 0x3b408689d90fdd) (w 0x21643b883291402 0xc3c31a803f108a 0x9bc0b681550072 0x128427681470812)) (q (w 0x13b40a3840f075a 0x2ff4392403f875a 0x26440b181650e8e 0x21143b38d3305ea) (w 0x130c5c6832904de 0xfc25784c1097e 0x384a01fc3ad0c6a 0x1e6c4178919046e)))) (q (q (q (w 0x11cc25a85390fea 0x110c2e885c108e2 0x192c4a082f5144a 0xa9453d864d10f6) (w 0x51e71a80391476 0x9a411bc4f917dd 0x9640498e2b0b6a 0x1e6c2e08a690a5e)) (q (w 0x12d425b85c70fea 0x323c71540939c6a 0x14f40dd8535032a 0x1a9c0d7801d09ee) (w 0x28342398e0b1232 0x1fc43cb8a690b8a 0x8a401c8a3b054a 0x312c2ae850710f6))) (q (q (w 0x16b42d58583091e 0x1fd43cd8a68835f 0x16b40d784d10a42 0x38aa0d7cc4b0b56) (w 0x24c297832316ea 0x51c0d785d10b82 0x25dc224855b091e 0x193c436894110f6)) (q (w 0x8a4324864b0c9a 0x28f450782f514f6 0x5c40b98c4b143a 0x9bc276815502da) (w 0x38d401c8a3b054a 0x6ca049c03f075a 0x28f450780f30176 0x194c53d816302ca))))) (q (q (q (q (w 0x9bc17a89f10dfe 0x2ec0d98a36828f 0x58c0b28a3d141e 0x312c0a38a251322) (w 0x28ec152826f085e 0x287417a84af0072 0x28d471a8093158e 0x4443224147807e)) (q (w 0xca407983a9129a 0x139456e840b144e 0x24c56383ad04de 0x51e0a3803f146a) (w 0x2ec5b18c830299 0x5540b18a3d035f 0xbd40a38a251322 0x24c2578ac7143a))) (q (q (w 0x28ec51a82a51c6a 0x9bc01c83ad007e 0xc8c2068a78807f 0x51e11489228127) (w 0x5cc1bc873f149e 0x2944137815502e2 0x31f4523437989aa 0x13b4221c485075b)) (q (w 0x9bc5228a2906f2 0x24c01f80011486 0xfc5218a451452 0x38bc2d0823688e3) (w 0x11bc114892f13ba 0x1cfc52782f50156 0x5b40b881730ebe 0xa9426a826f02aa)))) (q (q (q (w 0x110e221826e846f 0x8cc0558c2f0fb9 0x12a42cc873f021a 0x110c20684810862) (w 0x290c5228a2904de 0x131c3af443189aa 0x135411b84ed0862 0x11c4000830f14a2)) (q (w 0x2914514826f0072 0x204a218c03f1486 0x10c4221c00109aa 0x11bc39f4431807e) (w 0x5540b8892f08e3 0x43416b82dd0c8a 0x31ac4e787dd0466 0xa944088cb71026))) (q (q (w 0x10c4000830f09aa 0x9bc01c803f1486 0x10c65a88726807f 0x12060b181670e21) (w 0x5540b88aab14f5 0x20ba242c26f0072 0x32ec69e885116a2 0x2692250c8190b46)) (q (w 0x1dac3b4855d0a5e 0x12844c882f516ae 0x9bc1a38c14898f 0x1d1c17687248a6b) (w 0x9bc0aa817102e6 0x10c43b442ed8a02 0x131a218c829109a 0x215c41684c7896a)))))) (q (q (q (q (q (w 0x21fc38845618eda 0x268c37782f50ca6 0x12862ae84a10b82 0x313460a87b50c91) (w 0x1d4439787c109e2 0x10c429784a110b2 0x20aa218c56104de 0x10c43b58853098e)) (q (w 0xfc27488848863 0x131e638826e8943 0x158601f853501e5 0x10c20d7c1af04dd) (w 0x9bc18782a50902 0x17d41e744318072 0x10c22c6c26f029e 0x6bc26e858d00ae))) (q (q (w 0x128413784ed158e 0x158427f803f0382 0x10c62ac8730835f 0x170c2e28e011a79) (w 0x1cac0b3874c8ab3 0x1d4447d87488beb 0x313438b46bf8e96 0x27bc18685f50d7e)) (q (w 0x54422d88bc8d7f 0x1afa361c47704de 0x7042ac86ef0ca6 0x9bc18782a509fe) (w 0x14d436180570072 0x15840d7846908fa 0x6be250826f007e 0x14d6442845712e5)))) (q (q (q (w 0x14d46728dbb1c59 0x317441e8be9155a 0x12840d78325108a 0x153402141af807e) (w 0x15c1e8845b1836 0x38a202bc26f02e6 0x6bc44284770916 0x194c62641af807e)) (q (w 0x15c4e987250dde 0xc943a38c5d107a 0x11f415281af031e 0xe4187888508d2) (w 0xfa02bc03f04de 0x13c45c241af910a 0x210469986e5083e 0x2f2c3668cf91c5a))) (q (q (w 0x2c7c66c8d4514b2 0x143462e8845107a 0x62c288818f064a 0x188401c81910a16) (w 0x10ec1d8848709b6 0x2b5222dc26f0262 0x116c51481af0dae 0x6ea02bc03f00ae)) (q (w 0xf3a00ec01d032e 0x52613784ab0292 0x30da0d7cc7109f5 0xe42068a65021a) (w 0x26fc3dc41bb84de 0x5400b8153021a 0xe0c638805d07a2 0x5540b881730292))))) (q (q (q (q (w 0x15c000863d1452 0x241222dc26f007e 0xfc137845b00ba 0x122e263803e88b7) (w 0x129402e8ae707a1 0x10f2250c26f12e6 0x21046998e2d09e2 0x20d4571852f0942)) (q (w 0x20f458f88390916 0x116c2858325108a 0xfc02b80010c7a 0x2044268882e807f) (w 0x9bc19f8ac880af 0x10f601f8a4308f6 0xc7413780c512cd 0x74347445b8642))) (q (q (w 0x1fc43cb85c10892 0x23e44a0887b12ee 0x8a4325864d0c9e 0x283c53d82f5141a) (w 0x5c40b98a1d147a 0x28ec137815502da 0x123a00ec52f0072 0x289427e89a5132a)) (q (w 0x13b4257838508b6 0x10f4715852f003a 0xd3418e8e351896 0xfc521847b0c6a) (w 0xfc13f8000803b 0x2e8200ec01d0c7a 0x314137427f8452 0xc8418e86e3087b)))) (q (q (q (w 0x291a224c03f003a 0x222dc2db03be 0x8dc528437986f2 0x9bc01c8001061e) (w 0x1d8426a875e846f 0x110c11b83788917 0x8de2248b250892 0x38ba1bcc3ad09b9)) (q (w 0x59c1148c3115f2 0x123e26a873f0156 0x1e403f82010085 0x191402781090943) (w 0xd6c152848f149e 0xc3c528848306ce 0xd9e27686090002 0x21ec2e98a690b89))) (q (q (w 0x16b4325864d1282 0x58c4978a7b0b56 0x1fc43cb837908de 0xc3c52884d5054a) (w 0x130c24584d70002 0x8dc1378039095e 0xd9c00e84490886 0xfc18e826f0072)) (q (w 0x8de11b8449003a 0xd9e41084d51021 0x206a1bcc4d304dd 0x51c3b4448f9c5e) (w 0x55417a8b570ec2 0xbd4388826f02da 0x1346137817302da 0x213442b82291c3d))))))) (q (q (q (q (q (q (w 0xbd44f844d38e5e 0x27746e3892e89b7 0x554055846f09a2 0xe4137830f0002) (w 0x14d419e8be08a6b 0xe40b88aab0892 0x31c40a48383035e 0x8dc01f801d09ca)) (q (w 0x55426941af84de 0x134e137817302e2 0x11240008c71035e 0x8da0d7c26f046e) (w 0x51c65d44c7898e 0x134449783b3079a 0x5cc0b6815508de 0xbd44bd414784de))) (q (q (w 0x1d3435a87308767 0x5540a3874b0e9e 0x134c137817102da 0x5241c181af098e) (w 0x8dc00e800109ca 0x9bc0b88aab0892 0x1742c641478072 0x2f4c0a3823704de)) (q (w 0x22f200ec237003a 0x9bc276835b00ba 0x8dc01f8321063e 0x216a00ec01d028e) (w 0x13543e3403f98a6 0x1d020a3c0390f92 0x2b220a4c73f09aa 0x1ca20d7c26f068e)))) (q (q (q (w 0x14843ea42378a42 0x1fba224c7c70e32 0x1d6c3f487eb09b6 0x741ea827e898f) (w 0x1346270801c84ff 0x134e11487af1899 0x5cc51e8a0f054a 0x741ea826f02e2)) (q (w 0x134a29ac0391476 0x290a269c01d07aa 0xaa42698a0f0d16 0x312c29a80391476) (w 0x4432b442f885e 0x28f429ac0bb10d6 0x38d4521826f085e 0xece0b183b2885f))) (q (q (w 0x290a2a6ca8504dd 0x9fc423443d887a 0x8a45aa8d1309a6 0x334555801d07aa) (w 0x13ac00e45598072 0xf8c50d81ae8ac3 0x1826217858d803a 0x20f439282a909a5)) (q (w 0x18243e78839108a 0x7421783eb0072 0x1d1c23e81ae8c13 0x10be21786090b1a) (w 0x22acc1670ab1 0x1cc2217c63d085e 0x21fc18582a305ea 0xf544fd86d50ca6))))) (q (q (q (q (w 0x26da2c6c229003a 0x741b0840f1452 0x5944c94361885e 0x130c669876d0e56) (w 0x182600e84af097e 0x9bc310c0c5183d 0x2d5c084812a8d6b 0xe9c2fa8c0105ba)) (q (w 0x11f423b8a1b19a6 0x34f430486b508d2 0xe43ea8855054a 0x10bc1b0801d04de) (w 0x182642b883d0ac2 0x1cb44288c430fd9 0x157425b85048d6b 0x13645ea85370ac6))) (q (q (w 0x10bc24386790cd2 0x5b435d82f502aa 0x1ad4137817302e2 0x26140aa801d07aa) (w 0x21ec32589410c92 0x121432789770c9a 0x5b401c8aab0d76 0x1366137817302e2)) (q (w 0x1416255839b070d 0x9bc27184d9021a 0x182421d842f003a 0x2144269874e89b3) (w 0x8a438d464b8e5a 0x25dc2e789fb05ca 0x170c37386ed1282 0x157400e83d50b46)))) (q (q (q (w 0x264a2e1c0391556 0x120435d864b0b46 0xd645a184dd1556 0x12fc2618a2919a6) (w 0x9bc01c84af0746 0xd84304842f003a 0xa9429a864a8c9f 0x19a613780390fae)) (q (w 0x8a426989870e75 0x191408487108cf3 0x168c33c870f0766 0xe4137830f0aba) (w 0x1fa233cc26f0a6a 0xe43e9872917ca 0x18d631a842f0cf2 0x141621785050039))) (q (q (w 0x18d233cc1651885 0x334c3348505021a 0x193c4db83f30812 0x1364217801d04de) (w 0x156226cc60906c2 0x28426e89331c76 0x1cbc0b284d71686 0x1dc41b1835911ea)) (q (w 0x12fc2618a2919a6 0x7413784e30746 0x135e01c87d9085e 0x26ac0b28cd30e5d) (w 0x102407681090ee2 0x1fbc11f89b70a0a 0x2164217801d04de 0x135c01c87d9054a)))))) (q (q (q (q (q (w 0x18241b084d909fe 0x1374086850489bb 0x1824217826f09ae 0xd8626c836109fe) (w 0xfc413781730d15 0x741b08321064a 0x135e48e801c86c3 0xca450d8409145d)) (q (w 0x135c00e83e707c6 0x1a8a26bc361085e 0x13c417687b700c2 0x351463d8bcb106a) (w 0x63c2868839107a 0x644285818b0a22 0x9bc1b083b109ae 0xca2176c43b085e))) (q (q (w 0x31ac3ee4361907a 0x334c33c8a4e89af 0xa9463583670126 0x51c217801d07aa) (w 0x1f741768a45149a 0x424000848b09aa 0x10bc1378505021a 0x110c1768a5109a2)) (q (w 0x10345f644d985da 0x27741e6892f0466 0xa94055846f05ea 0x5b40b8876d0e9a) (w 0x207c217826f02aa 0xd8401c87d505da 0x7442b83e307ce 0x4c4e443cd89b2)))) (q (q (q (w 0x9bc0e780f31aaa 0x6ea26ec01d07ce 0x190c4ef854b09de 0x1db417584dd0596) (w 0x3b408681090fd6 0x103425384a906da 0xd8442b83cd109e 0x10bc26883e307ce)) (q (w 0x6ee00e84d904de 0xe41b0c2a50fa9 0x31ac4d387ea8a0b 0x1740dd88550a0a) (w 0x10bc1378857079a 0xe43ea82ed103e 0x31ac3f441bb89b2 0x13641f5864b0b86))) (q (q (w 0xbb400081bb003a 0x5942c643cd854a 0x2702282c70f0e62 0x134c240871b09ba) (w 0x12a407681090a0a 0x9bc00e83eb081a 0x1c94269874689bb 0xfac1f184dd0652)) (q (w 0x2fd226ec01d07ce 0x29ac624852d032a 0x1d2c114855902ce 0x158426e87290fd2) (w 0x741f583d5054a 0x134421784d90376 0x1ce226ec2ed0002 0x13743e9871909a6))))) (q (q (q (q (w 0x13641f580391556 0x3282269c1bb003a 0x103425383c9016e 0x1376137801d124e) (w 0xb944fd85ed060d 0x741ea82a50452 0x20e439287e50f9e 0x10bc01c84d309ba)) (q (w 0x7426c83eb09a2 0x31ac32544d38376 0xfac1e68aab1156 0x40dd801d09b2) (w 0x1f4a1e6c03905da 0xf3432589390b86 0xfac17680391556 0x134c0dd801d09b2))) (q (q (w 0x134e0b88b14879b 0xf361e684d904de 0x31241a48b3d16a9 0xf54114855902ce) (w 0x741f5872f0376 0xbb400082a909b2 0x1d4401c83cd0fb2 0x9bc26c84d3079a)) (q (w 0xf1c4fa814e8377 0x6ec08684ab0792 0x1364268842f04de 0x9fc715414f803a) (w 0xaa426b41bb82ce 0x110c000836709aa 0x153471542ed828e 0x58c50783c784fe)))) (q (q (q (w 0x312c00e84e71486 0xf242228cd28793 0x28d400e8a1d09ce 0x2de40dd43c99486) (w 0x218c66983a5141e 0x53c00e84771436 0xf1a0ddca43146a 0x1a640dd8a4302ce)) (q (w 0xf240b681bb9896 0x26f21e3ca4304de 0x141c25c89850912 0xa5432480a508e6) (w 0x29ec63b859b0766 0x38d431e8a1d02c6 0x15c11f8a250552 0x29671880391476))) (q (q (w 0xe9c4d480ed1609 0x33841f881670452 0x312c51e801d141e 0x2174345826f02da) (w 0x9bc17280a502da 0x8fc5218e35003a 0x134451e83c700ae 0xe671880391476)) (q (w 0xe044b98a1b1719 0x15e0a788bb081e 0x294427c89d31015 0x8cc2d0887b0b2e) (w 0x29ec6178b1b0c9a 0x2ac26a814f02c6 0x29623781470552 0x9bc0a3c1090df9)))))))) (q (q (q (q (q (q (q (w 0xa54052848a852b 0x426a87dd0886 0x524268803900ae 0xe601c84d100ae) (w 0x9bc27384eb0c41 0xe417680a5803a 0xe405281488073 0x290c27581ba8073)) (q (w 0x123a0ddc01d147a 0x59c114888104fe 0x2944527836306b2 0x5242068cd30652) (w 0x134402b84a9148a 0x9bc0dd810d1402 0x15e0a78039003a 0x218c1d2894d146d))) (q (q (w 0x53c00e84771436 0x11820a4ca351486 0x6ee5218415087a 0x13ac0dd868b19c1) (w 0xe400e8a430292 0x138c1bc414980ae 0x8cc22d41bb803a 0x12143248985137a)) (q (w 0x53c137816d0916 0x294221836706f2 0x4340dd84a907e6 0xe413780570292) (w 0x7427381ae8073 0x2b420a4c03900af 0x2c7c2858ae9081a 0x53c0a480010c7a)))) (q (q (q (w 0x7401c83e707c6 0x18f402b80008293 0x1743c840578072 0x52402b8b1f09fa) (w 0xe41f1814f04de 0x5c41d6401d803a 0xe6052826f003a 0x38c0748275013d)) (q (w 0x5c458a803880af 0x45a00ec26f003a 0xe600e821f0432 0x1d6a04fc4810861) (w 0x20c2052c73b02c6 0x526429881319ba 0x20aa0a7cdf71061 0x745d141af9be2))) (q (q (w 0x86600888828377 0x9be0b0815b0e21 0x9fe3e780a70e8d 0xf2c14ac2a50611) (w 0x29cc3c442ed85ca 0x12621acc7810efa 0x1cba1b1c01d01fe 0xa8c5ca43678092)) (q (w 0x1cec38d8229014e 0x740aa817702f2 0xe9610c862a86f3 0xe9e3c0815b0ec5) (w 0x27c21d6c15f0e61 0x1bd42a48cdd0586 0x223444a89df0d26 0xb0e00e855d0e12))))) (q (q (q (q (w 0x1c6a1d9c2e5035d 0x2da46b843c797fa 0x298c26643c9803a 0xf2e5cd84f90752) (w 0x29ca1e6c50b1a15 0x55432243e387e6 0x10be1f98adc87e3 0x372a218c88f0291)) (q (w 0xb941e4443d85ca 0xb0e1b982c28887 0x2e0c4f78d7d05d9 0x17543298b2d0536) (w 0x2e22176c01d057e 0x5cc57e8aab0176 0x17543298b2d05da 0xb0c3b542ed803a))) (q (q (w 0xfc417644458eda 0xbb6257844301da 0xbb43c582c30f11 0x12bc5588941087a) (w 0x25cc5c742c3803a 0x116e00e868c85db 0x12bc16180ff0885 0x2b1c1a68ab28587)) (q (w 0x20dc42782e508e7 0xc4c1b988390f42 0x3d424b843d088a 0x110c32989531282) (w 0x7425785d51562 0xe9608883a4887b 0x31c1d2816d183d 0x2bbc1f9843c874b)))) (q (q (q (w 0xb0e16184fb14c6 0x12bc1618ab50765 0x3d41e442c3803a 0x11cc3af43b385d6) (w 0x2ac41d986531282 0x1fc440384af0baa 0x7417288090f2e 0xe5c5b8443d901e)) (q (w 0x23bc0f986c70726 0x1e2c1d287d5054a 0x17441a680ff0b56 0xb9456383c90ba6) (w 0x14fc41e87fd0eda 0x12bc1d982c3087a 0x25044a985d50ca6 0xafc44686731562))) (q (q (w 0x317c28c43a5803a 0x4042b285ad065e 0x1744559852f0206 0x2eac3b483c90ba6) (w 0x1d943aa875d05ca 0xecc161843d0796 0x25042ea8653095e 0xe9449089fd1562)) (q (w 0xd3448c43c9803a 0x20d43fc879f158e 0x1aa427b867e8887 0x217c55985e7065e) (w 0x2eac221852f10c2 0x2e6c2b28507095e 0x17442ad85ad0b56 0x14fc2c184af0ba6)))))) (q (q (q (q (q (w 0x2ac44a085d50ca6 0x110e00e892113fa 0x7457b8b6515c1 0x10f41728442888b) (w 0xe961e483a50586 0xf2619584ef0cfd 0x10f615381970511 0x20a4331832f06f5)) (q (w 0x15942d68b9b030a 0x174418c83d90ab6 0x19cc5d58ab30ba6 0x2ac444686531282) (w 0x1fd429f84af0baa 0xb94402879b104a 0xe94161882d003a 0xc66664878a8587))) (q (q (w 0x12bc1e5814f0861 0x214a0a7c01d0586 0x2ac45398953088a 0xfcc197c01d108a) (w 0x53c26484cb05da 0xb0c4188813095e 0xfcc44786f6829f 0x20c4257877115ba)) (q (w 0x117a1d2c01d0586 0xfcc1b689950792 0x3fc1b18b170292 0x254c4fe8acd0f1e) (w 0x20c42578ab11242 0x2b1c00e884d10ae 0xb0c0a78845074a 0xb0e0ad83ac829f)))) (q (q (q (w 0x45a0a7c4df029d 0xdcc5404363803a 0x13ec1f18aee874b 0x14bc29043ad90a6) (w 0x1df40b0871c8793 0x10c61a088688797 0x2e7a221c2ad0bbd 0x19fc3c344738192)) (q (w 0x25cc1f188388903 0x2aac18643e39012 0x745958954890b 0x122e5448ab08913) (w 0x2bbc247c4ef0749 0x1bd41f984d192f2 0x1fac17a84c708b6 0x1f743f487ef0eb6))) (q (q (w 0x745558b4c898f 0x1ccc0b1875289a7 0x544027809e89ab 0xb0c26a404f818a) (w 0x1d7c539876a89ab 0x2ac44a9849901e2 0x204a26bc01d06b2 0x122c3c744d99216)) (q (w 0x122e00e82f510a6 0xdcc2ae8d991561 0x136424587710ed6 0x87c08b8c7f039e) (w 0x12bc269848916ae 0x2a145908489803a 0x1912245c4df099a 0x2ac44a9849901da))))) (q (q (q (q (w 0x370424444d9803a 0x13ec56e83f309b2 0x53c26384cd0916 0x122626f84e5095e) (w 0x1394244804f09a9 0x122e10c86568913 0x131e00e8ab51b95 0x11f456e83f309ad)) (q (w 0x122625784890a6a 0x122426bc4291275 0x17541528ad68913 0x53226cc01d0f86) (w 0x502088c0c70222 0x182c10f871b1af6 0x3c42ea8871084a 0x1f7426c81110ef2))) (q (q (w 0x44600e875b05ea 0x56c0b283c70ef1 0xe8c1d58111014a 0x53c3ad87ef099a) (w 0x3ca088c4d709ca 0xe7408880f3929a 0x122426b84cd0752 0x56c3b84111998e)) (q (w 0x12bc55a81ae8747 0x444418876305ea 0xe7407943ab803a 0xeac26b84cd0752) (w 0x331c0a781110fc2 0x4461278c8681e7 0xb5a1d4c91b1711 0x32d2088c2d90222)))) (q (q (q (w 0x6ac60243ab84a2 0x6b40648a40878f 0x173454e8bb68913 0x25dc4ef86f5074a) (w 0x125c1798691122a 0x742ae837308b6 0x132c69682ec899b 0x13341f984d78992)) (q (w 0x1f743f487ef0fd6 0x136628984af0fca 0x2ac416b89530ce1 0x131e00e84c705ba) (w 0x192424c88791565 0x2ac444a89531282 0x1fec3d08837109e 0xd34263832f14e6))) (q (q (w 0x12bc2858593158e 0x741f984cb0992 0x2e5c2f585f289bb 0x131c56389210466) (w 0x7425788090f8e 0x137c71f8ac689c7 0x20e4266883c89cb 0x1374271832f09ca)) (q (w 0xeac26f82ed07e6 0x132c2648513095e 0x3cc26c801d022e 0xd2c47242ed829e) (w 0x20346548546865f 0xbe469b44cd9026 0xd2c0d5852a89b3 0x151c5ed81ae89bb))))))) (q (q (q (q (q (q (w 0x164c55886bd1282 0x157425784e509de 0x135c41688311056 0xbb43f0801d104e) (w 0x1fa2176c0f3029e 0x135e25787dd14e6 0xd042638c3508c9 0x33343e38d2d158e)) (q (w 0x131e00e84af1012 0x2a5417982ef1505 0xd3424c8ab315fe 0x1b2c372852f054a) (w 0x2b1c4a989410c92 0x20dc42387d3109e 0x22541d68b5b0f42 0xd6453983e31562))) (q (q (w 0x12bc6e084c71582 0x298c57783f309ae 0x53c07982ed09f6 0x10f45994359803a) (w 0xf5c05081af0cbe 0x11944a085eb0b56 0x248455b86850f96 0x1fd46e083411562)) (q (w 0x20c42ae879b104a 0xd34416852f1056 0x12bc6968ac7003a 0x1f84414882709f6) (w 0x3cc0a78359100a 0x1aac32f41af85da 0x17242978cd717ae 0x36d43f382670b56)))) (q (q (q (w 0x1b2c37284451566 0x22544a989410c92 0x1f943e182a51562 0x1fbc3ed87e30f2a) (w 0xd34239801d0fd6 0x13242658d2d158e 0x6bc3f280f3095e 0x31fa133c14f0fba)) (q (w 0x164c60b42ed843e 0xd660ef82d515ba 0x318416d859315b9 0xf3450d83590246) (w 0x6bc0ef80f30996 0x1122091c26701e7 0xa9430341af8a5e 0x74091811684cf))) (q (q (w 0x48e06488ca822f 0x53c3f080f30f65 0x8a44b540f3822e 0x1c4a08bc01d0092) (w 0xc320a7c75302ca 0x7453842ed85da 0xeb666d878886b3 0x1ae20a7c26f029d)) (q (w 0x4fa137cac71a5a 0x740a1413f803a 0xf3600e844e8287 0x5120a0c01d0281) (w 0x7424d4145803a 0x111600e849687c7 0x1152227c01d08a5 0x742284453803a))))) (q (q (q (q (w 0x115600e849c88a3 0xf0a1e0c01d0781 0x741de43c3803a 0xf1600e83c4877b) (w 0x25aa239c01d1125 0x744b14497803a 0x126e00e8a6e8933 0x2b6a24ec01d1515)) (q (w 0x7444a44c7803a 0x138e00e86a089af 0x1b4a272c01d1149 0x742ea4505803a) (w 0x153600e89208a6b 0x22322acc01d1561 0x743844561803a 0xdee00e837a8b1b))) (q (q (w 0xb3219bc01d066d 0x741b842cd803a 0x166e00e8b7e86e3 0x27a22e1c01d1705) (w 0x7434245d5803a 0x16ce00e85b28bdb 0x22ba303c01d1701 0x740ab4609803a)) (q (w 0x188600e8cac82af 0x35ba315c01d156d 0x7431f4635803a 0x18fe00e8d708c7b) (w 0x36ba321c01d1655 0x7421a464b803a 0x15ce00e8572886b 0x21c2326c01d11e1)))) (q (q (q (w 0x742bb464f803a 0x195e00e87988aef 0x2c4a331c01d1141 0x7452b4669803a) (w 0x17ee00e85fa8ce3 0x378a33cc01d1bad 0x746fe4685803a 0x1a3600e8dec8d17)) (q (w 0x17fa348c01d112d 0x7469f45ff803a 0x7600e8aae8d33 0x327a146c28d1ab9) (w 0x2b2c22746a1801a 0x365c13887768d47 0x1ad610d836284e3 0x207235cc93708a5))) (q (q (w 0x364a267c373099e 0x111235dc13f0e02 0x1240a146bf86da 0x1b1e0068c328d87) (w 0xf0a366c60b0d85 0x130c13746cf8de2 0x23744378b2c84df 0x87c5e083628da7)) (q (w 0xc2c18486d58536 0x1b8e11583c68dbb 0x1eaa373cc450f7d 0x12bc4f846e98192) (w 0x1bbe07781408ddb 0x532378c10b1a91 0x4fa0b5c10702d6 0x20e05180d10106)))))) (q (q (q (q (q (w 0x514051c5ef0ac1 0x1be602887be8def 0x1efa0d9c1b30f7d 0x194c43a46fb98fa) (w 0x1bf6172853509ae 0x1fb408380b70299 0x1e943ff883f0dfa 0x5843c68859095e)) (q (w 0x1dbc5638855069a 0x1cb40aa884102ca 0x6ce05b81b2829b 0xd0c1b546ff829a) (w 0xc0457f852d1a3a 0x1b9437a8ab30606 0x14d426b86530d96 0x138426f834d0056))) (q (q (w 0x1e340ad876f158e 0x1ffc41f88410dfe 0x53442c84af0f4a 0x135c324414d90aa) (w 0x44294884a8687 0x36403c8685001e 0xb7417a876f025e 0x216442a8343060e)) (q (w 0x1b443eb46ff88d2 0xf6440846d1854a 0x15f465c868f06fe 0x182426b86cb0b02) (w 0x1bfc15887a50ffe 0x2104543846910b2 0x212a384c8550a5e 0xebc37f87090da2)))) (q (q (q (w 0x554276861f150e 0x1e32368c841029a 0x1a43b7815b11b6 0x13b454386d1007a) (w 0x1a64208155029a 0x1dbc0ad81b30f19 0x6ce4208a87007a 0xa9442586e70fad)) (q (w 0x37c29e86ff0e12 0xebc040802901ae 0x2a1c24180690366 0x21040a6815509da) (w 0x82437c8abc8053 0x1562014c1550052 0xb9433440699282 0x42c0e787ed01af))) (q (q (w 0x3b442c8b1d1a36 0x14a40e58abe81bf 0x544c580df09fa 0x3ac07180bd0026) (w 0x1efa06fc099003e 0x31ec17d81bf118a 0x1ac03780eb04e6 0x2640948127040a)) (q (w 0x824103812e8367 0x6cc06f82058ae2 0x19343b788510132 0xfac5fe878d02b6) (w 0xf5427383ed19a6 0x216442a81550052 0x3472014c841029a 0x37c42885ed078e))))) (q (q (q (q (w 0x56c3b78099040a 0x334c1f58bfd0f1a 0x5541ea84e707da 0x87c42a836310b2) (w 0x37e420814d0052 0x212a0d9cad91b3d 0x13b42348685078e 0xc1410f815501be)) (q (w 0xa40a6885506c6 0x49c06c808081bf 0x13b45438207807a 0x31ec0358cb28413) (w 0x1bc01d80eb04e6 0x334c04c81270252 0x56c3b7820909ce 0xd8c06f84930f1a))) (q (q (w 0x5544208029043e 0x135c32a4029829a 0x58437d878c80d7 0xa60aa80290e5a) (w 0x21644778ac10fd9 0x36941b140df8686 0xacc06f821f029b 0x59c39681630ede)) (q (w 0xa43a7815f0f1a 0x37e0ef89e48053 0xf4a104c16d1875 0xb7437642fb92fe) (w 0x14ae0d4852a8cab 0xd62368c5a31455 0xf541de46e787f6 0x1be61fd84548ddb)))) (q (q (q (w 0xe1237dc06106c5 0x83c0f146ff873a 0xd8a0f1c1f70712 0x7bc165420f99aa) (w 0x240c1b141ef83ea 0x1c5e46283628e13 0x172a33ac6cd0ce9 0x135c5d245cb8d7a)) (q (w 0x1d061fd84528d9b 0x1a3634686bb0fc1 0x154e2a9839b1639 0x22d235dc6db0a99) (w 0x77c17647638466 0x1e464bb858c8eeb 0x11423ccc2ef14d1 0x15fa3d5c46f0152))) (q (q (w 0x25dc47147af8452 0xeca3d9c58d0d9a 0x8a432143b3896a 0x1ede0ed8a5e8f6b) (w 0xf123dcc15f14d9 0x1f063398145089a 0x1562267c4cf0781 0x32ac5e247c998b2)) (q (w 0x254c25984b108aa 0x4b42ac8a73065a 0x140c303432d86e6 0x60c2a547df8a12) (w 0xc44196481b82fe 0x206c1fd812d0fbe 0x4b61b985590d7a 0x11540a283bb08a5))))))))) (q (q (q (q (q (q (q (q (w 0xeee0788156865b 0x1f7e4f0824f1a85 0xd8a40dcb450a69 0x7c03f481d8eea) (w 0x28c42c6482f80a2 0x21762658c26906f 0x9601280bd1219 0x50242fc86f027d)) (q (w 0x277c2c646518ca2 0x157426b8aba90c7 0x2a04707854690d3 0x21d6331828890e3) (w 0xbbc43bc0870bc1 0x2b6418482850512 0x14d411382230ca6 0x97443b487f8d9a))) (q (q (w 0x2b6418482850512 0x14d411382230ca6 0x9742f048778d9a 0x22060d58d548bc3) (w 0x20da441c6730ac1 0xdcc22a483786e6 0x1f4c447c3fb111b 0x1e32449c7cb0f8e)) (q (w 0x1df43c08789111e 0x225603485d2911f 0xb2c01881d1135d 0x245c2b085ef0282) (w 0x220c2c848978ab2 0xf641eb865e8b23 0x594171864e913f 0x138e2d184e29143)))) (q (q (q (w 0xccc351c6a30ac1 0x7c413289ae914b 0xc3404180d1036e 0xb9444a408381a6) (w 0x34e2d1862a81a3 0x6de5558271092d 0xc2411082250885 0x56c37541f18616)) (q (w 0x324c0ff8dbc8443 0x2c9a132c273042a 0xc343248603119e 0xa6c10a8265043e) (w 0x1e2c0b0805f101e 0x389c028872b00b6 0x20f4465824b034e 0x212436d8dea84cb))) (q (q (w 0x77c27f8c650a9a 0x8cc41e8e2704ca 0x69c52088cb0496 0xc22132c1a70532) (w 0x17f42f786490106 0x158426b8371005e 0x1ff43c5815f08e6 0xc22041c83b0f46)) (q (w 0xacc041444390be 0x3243a6881f08de 0x99406180a1017a 0x9960ad84988107) (w 0xf4219ec33d158d 0x158224bc0590016 0x17f61e684999596 0x217e54383a11835))))) (q (q (q (q (w 0x13b22a5c8630a95 0x2ea43c04895950e 0x7f2456cb77089e 0xfac02c83d110be) (w 0x10c24b807890bf 0x13b419e839d00b2 0x1641e881fd10be 0xcf61b1822b07d6)) (q (w 0x1f5c3c6802917b1 0x20b407f87ea873b 0x217e4768362892f 0xb32457c1cf0ba9) (w 0x24c459642cd847e 0x106c20348b79afe 0x612467c44f08a6 0x18dc0a048d585be))) (q (q (w 0x182c14e82a105c2 0x236e29a86cd0c9e 0x190416482df0bbd 0xefc49e48e3827a) (w 0x28e44718371098e 0x12c471c5350be2 0xc3446d82e10542 0x236e26b86490616)) (q (w 0x370a0ebc62703ad 0x1ad215bc2b9056e 0x13f40ee42b9843e 0x202c359880283bb) (w 0x189e4028811101a 0x1e2c3c783190af9 0x1d06199874091e3 0x1ef2021c3a10085)))) (q (q (q (w 0x35942ac43a18106 0x1ef63c6878712de 0x237247ac1df0aa9 0xf6c1e148dd8146) (w 0x23ee1b68a8091f3 0x27ec482c92506c5 0x2436055844e9217 0x2ba202ec05d1545)) (q (w 0xf42489c92717ba 0x18f248ac3d30736 0xf32490c3711572 0x2496195892387e6) (w 0x24a600b80151481 0x14f2495c1a706c5 0x2386470852914ee 0x24be57984fb1a51))) (q (q (w 0x27240d184d9021d 0xd8a0d1c2510532 0xb6c64881a30d42 0x9444e6855111a2) (w 0x23820d1caf31252 0x13ac0d1892f035a 0x24a412883d107a6 0x373a0d1caf31a52)) (q (w 0x11bc34844d9801e 0x34a427d85290a5a 0x1c5c39f88030536 0x24a452080bd0192) (w 0x68c49584d915e6 0x388c3be41a389b2 0xb461688c7e9007 0xeda468c3331245)))))) (q (q (q (q (q (w 0x102453c43b7821a 0xd8a470ccd307d6 0xf541e1492380be 0x21760bc885c925f) (w 0xcf2218c31d0861 0x554027433d82f6 0x24c60bf8a5a809f 0x81a146c2d30519)) (q (w 0x10ec456420782ea 0xffe18a83fe915b 0x45a190c3210861 0x191c000411782c2) (w 0x71c02f8dd88863 0x22c61a488e51162 0x367a472c2a50eed 0xdb437649338cc6))) (q (q (w 0x11542c38d228ddb 0x24de2d084e48b0f 0x133c1e18dfb1029 0x1e1c6b98968899f) (w 0x26f249dc77f0f16 0x37fc414493d87f6 0x251e40a8721105a 0x37fa1b3c3670f1d)) (q (w 0x374c0a449559106 0xacc39d41498f1e 0x256615484e492af 0x1df440280ff0fb9) (w 0x223607f888c92b7 0x23da4b1c1db18fd 0x33a441848f7837a 0x25ae12d862e92cf)))) (q (q (q (w 0x1f0a4b9c2290f65 0x35043c34979854a 0x25f614d80e892f7 0x1c4a4c0c2a51659) (w 0x193a4c2c78b0452 0xbd43f749878452 0xf324b0c9610eb6 0x31bc256498f8666)) (q (w 0x8cc49f44ad8956 0x160c27784fd0b1e 0x264e00b88c49323 0x1e1a4cbcdbf101d) (w 0xf124ccc7d10166 0x32f44cc499b808a 0x35cc22883cd14ba 0x7cc2ef49a3879a))) (q (q (w 0xc240da85d31386 0x7a449849a58616 0xb241638035134f 0x26ae15987329353) (w 0xa6c1498d27018e 0x26c60638d60935f 0x26ce115822d1909 0x1444eb49b799a2)) (q (w 0x166449285289373 0x1a443c685a10a5a 0x1dfc23786d11456 0x135c37285611596) (w 0x27061cc8696924b 0x270e26a82f7136d 0x1a124dbc189136d 0xaa4144878b019e))))) (q (q (q (q (w 0x86c0ca81a70eee 0x1ccc028854d0bd6 0x1e1a4e2c3c70f0e 0x9c406784dd0d0a) (w 0x1ddc27f82a3098e 0x1ccc119824b049e 0x33e4e289b30f16 0x1e1a4e5c3190f1d)) (q (w 0x15f44b7852d0a4a 0x163435e89770a8e 0x25be3c484ff0ab2 0x24962b3892509f5) (w 0x19343be83d51311 0xacc3c78925106e 0x25bc088810b0f02 0xb540e7820d1396))) (q (q (w 0x271410f878b019e 0x26dc39987850f12 0x2b6429a40cf9386 0x6541518925850a) (w 0x8cc12589e10eee 0x235c69289b305aa 0x270c39982bf019e 0x1a44f840cf89aa)) (q (w 0x2a84021807c8547 0x10e1f581fd00b2 0x24c3c686d910d1 0x334c1f787891452) (w 0x25be3c7878b0f0a 0x25bc3c084b50545 0x1e243c5878f05ea 0x10c3a9882f1a4a)))) (q (q (q (w 0x1562021c155019e 0x165c16a84ef0b96 0x168436c878d049e 0xc643c780690b9e) (w 0x172e3c782f50f12 0x15644da86d90b15 0x13bc119824f0f1a 0x172c46b8d1b05aa)) (q (w 0x172e4d9822b057e 0x8343d888e500d5 0x872106c2dd043e 0x14427d87b18356) (w 0x173c36c878d0b2e 0xb74106878f00d2 0x1e3c18c827b04da 0x4c07040699366))) (q (q (w 0x9cc03489e1003e 0x10c4d985cb04f2 0x10e0aa80cf0ea6 0x26cc16a87df1acd) (w 0x1a615f88d71a4a 0x38405088e5050d 0x1ddc2a6801f0bd6 0x554119824b04d6)) (q (w 0xdb40fe4097812e 0x1af43be820d8a92 0xc643c48559106e 0x26dc62380690f1e) (w 0x73c08587810086 0x311c04b82d505ae 0x25e0678043136e 0xec10580510ad9))))))) (q (q (q (q (q (q (w 0x25c4d98c8503b2 0x26dc623806902aa 0x28426340698086 0x10e0218362812f) (w 0x2cc2067c8f506c5 0x5643e9420b9272 0x5663ea87590e32 0xf02136c9d10fa5)) (q (w 0x13c433f427b86e6 0x6c6d345cb8666 0x148403388f90a5a 0xf6c4bb85f7121e) (w 0x9d4071401b8452 0x363c3ad406781d2 0x9d66c387e101e2 0x1f022fbc2e30ebd))) (q (q (w 0x26fc1b147c18bde 0x133e44184ce8fbf 0x20be13d8a551ae9 0x1c8246bc1610e31) (w 0x30743e5496f82c2 0x1e2c6b984809367 0x1ebe1ed87ae8903 0x20ac40a85cb1051)) (q (w 0x1b9c5af87c8902b 0x198428c49b787f6 0x3d417186688cc3 0x271615987309387) (w 0xe3e1c783970a89 0x1c940af8a870e1d 0x11e423049cb8e26 0x339c6c544798816)))) (q (q (q (w 0x1f4a19fc4f9067e 0x5c17d49cf997e 0x276633983c493a3 0x114a4eec40f19e5) (w 0x220c52a49e98932 0x282e69c829893df 0x283639581610f15 0x13b246bc8d70eed)) (q (w 0x36da507c48307ce 0x9e40954a11803e 0x285607f84548257 0xd8a50ec14b06c5) (w 0x53c3664a1f918e 0xa6c71389a10216 0xa3a510c21b043e 0x12b41e982d3002a))) (q (q (w 0x355402f83b10346 0x1574426428f834e 0x36ac15986cc944b 0x160468f86570e92) (w 0x353405e8d1907aa 0x73c04184d70d96 0x86c10f8d5503b2 0x231c27f8bf300be)) (q (w 0x28be0d383b10346 0xacc3a780bd1a99 0xdb451780290d9a 0x7641db8a21051e) (w 0x69c10d821f1aaa 0x28861d881a300be 0xdb4366829b051d 0x20e43c2865702c2))))) (q (q (q (q (w 0xedc3928841106a 0x86c10f8d55039e 0x13fc5f9805f034e 0x28841d881a3118e) (w 0x176086805c851f 0x38a147c28f06c5 0x388425443b7884e 0x55408584c309da)) (q (w 0x1282213c3b10346 0x109c26a85d9003e 0x68c029805d02aa 0x17614783eb0762) (w 0xfac1e8829b15d9 0xd8a213c28f00a6 0x174366821f1a12 0x176147842700a6))) (q (q (w 0x209441f8d2b102d 0x1cba147c5090a06 0xe22213c721127a 0x2bb448a83d3143e) (w 0x2c1a250c05d1a1e 0x231c71382fb0496 0x1e022ecc05f034e 0x1b644bd481792de)) (q (w 0x7640c582309083 0x69c6aa85d90436 0x174250836300be 0x21646f388508943) (w 0x1acc3c445d99096 0xd8a359c7870f02 0x72c69c48c78bba 0x24f628682970532)))) (q (q (q (w 0x78c68c83251415 0x2c244f08d5507d6 0x14c55081a70436 0x1761b184a100ba) (w 0x1d320f1c29b0d99 0x12863c584970f72 0x1d443c78dd314d9 0x25be00689ba8f73)) (q (w 0xeda173c2e706c5 0x56c3b343b7885a 0x2c1db49bb8f0a 0x21ac1f783ed0652) (w 0x5540608461029e 0x282e4dd84d508fa 0x3045148c8108c1 0x11f450589bb09da))) (q (q (w 0x3ca50fc15509aa 0x26ec5148a1f110a 0x135423e8a0b09da 0xd7c02b4a1f82aa) (w 0x13b42308429143e 0x282c060886b08fa 0xd8a1afc4d502aa 0xcf403f4a0b80b2)) (q (w 0x14e1f58053003e 0x287e2e78bab1af1 0x1d7a510c2331911 0x53c0aa876700a6) (w 0x301a161c7530586 0x206a476c8ed1856 0xa6c40d4a2f92c2 0x285e0c48a169463)))))) (q (q (q (q (q (w 0x2b7251ac0c11889 0x24ac14b4a379ba2 0x271441180bd1473 0x4c6344a3b8536) (w 0x1dc0fd8cc0947b 0x87c11480390e22 0xd0c184830702aa 0x1db451d800f0012)) (q (w 0x1c44028875683f7 0xd0c18382b90452 0x7ee51d876d03f6 0x28ee0fd8dc112c1) (w 0x290663281ab1759 0x1dac2ae879119ad 0x1d4a521c2b9118a 0x16c1198761116a))) (q (q (w 0x11a452185970432 0x35042e281950b42 0x153443d85eb04ce 0x258452087690a5e) (w 0x28ec3ac88230ee2 0x7ee1b181fb0eda 0x7361b481cd0a79 0x99e14d82971045)) (q (w 0x2b64186893317b1 0x1d7a1b4c6530c16 0x6ac3ab493380b2 0x1732485c1cf1216) (w 0x197c2d584e5083e 0x1bd432483071666 0x2ce441145cd89ae 0x173251dc29b138a)))) (q (q (q (w 0x135c365857d0a6e 0x16b41aa8d508b9b 0x15e428286910b56 0x1d94485838f0b9a) (w 0x135c365875d0eaa 0x15742c689df0a8e 0x135c3658a3b153a 0x13bc29f855d09f6)) (q (w 0x227c499490b83f6 0xae45eb87570e22 0x1d942be857b0452 0x24ce297875d0eaa) (w 0x24cc48c85c91221 0x350421083510b5a 0x19243ae87550d0a 0x172626b86e50d96))) (q (q (w 0x271441180bd04cd 0x19fc28d81950b92 0x1da4297854d13fa 0x13bc485876b09f2) (w 0x29720fdc77103f6 0x7ec3b645c98d0e 0x1dae15c86cc83f7 0x864232801704ce)) (q (w 0x4c411876a84cf 0x99e10c82670192 0x25845d589190b9d 0x20643ae87550eb6) (w 0x25ca3adc1fb0ee2 0x1c443af876b87b6 0x2dc0b88bfd1392 0x1d8423787310eda))))) (q (q (q (q (w 0x1b32485c46904ce 0x2f5c0bd801f12fa 0x1d941ed889f0e22 0x24b43b6875d0eaa) (w 0x24463b884d70c92 0x7c0288aa11981 0x87c388875702f6 0x1cc43b687b312e6)) (q (w 0x11a4133876108de 0x1d6441183688f67 0x174488875e9267 0x1d4c3d98933017a) (w 0x1cc423585351216 0x11a4133876108de 0x1bd4156875a8f67 0x1ecc26b8a2f0c92))) (q (q (w 0x99c3b0846d08d6 0x1352133c4690eda 0x1cc42378001009e 0x2e243b4404f84ce) (w 0x122c1af88231a82 0x20641338469017e 0x7ec26b86e50eda 0x15d42e7404f809e)) (q (w 0x16f4379435f860e 0x15fa245c2ad0562 0x246432f80d3072a 0xd7c17783031666) (w 0x11ac24585c10a72 0x1bd4027876108da 0x135c32486cb0dca 0x1d943b888190eda)))) (q (q (q (w 0x7ec3b7875d0eaa 0x294c0a9404f84ce 0x30c133c05b034e 0x1dbc24d87708607) (w 0x33d2027c04f03f6 0x233441141fb817a 0x1d5c027829b138a 0x16f612d8676809f)) (q (w 0x19de4e286d10e61 0x25a23aac2a51169 0x10f40cb8691088e 0x14d456c852f054e) (w 0x1f343e28896854f 0x96c0bf80870502 0x19a431e8371044a 0x89617285c31036))) (q (q (w 0x181a223c2290e51 0x1c1c35385a909e6 0x16a61ba83730bc6 0x14ac00a82671631) (w 0x124e0b984928a57 0x1c6a3abc24d0acd 0x348c3d043c98792 0x2eda3adc17f0306)) (q (w 0x2cb443f476183a2 0x14943eb8195054a 0x14b468e87bf1206 0x13fc41f87a50bda) (w 0x1d9629a86530a7e 0x27542d5889f1021 0x2f5c3df872d0a0a 0x1e9410f82290af2)))))))) (q (q (q (q (q (q (w 0xf542ae883f0ffe 0x190c2a087d68ed3 0x13fc3df87690bb2 0x16344ef89770a7e) (w 0x14d43298029125a 0x29ca3b7c85910aa 0x18da3d0c4b107ea 0x58421247b39606)) (q (w 0x1cb402d878d084b 0x6ac4f08811043a 0x3b427e81df1102 0x3aa396c1df05b2) (w 0x22422a47ff824a 0x158434980f906e2 0x1e9417f88669023 0xe5c2b44819907e))) (q (q (w 0x15f42c082b1072f 0xb8416f8819061a 0x1fb22b4c83f0f4a 0x1efc29785691abe) (w 0x3446245698a7e 0x2f43a748198026 0x1b3415282b30fae 0xa43df891b043e)) (q (w 0x21fe154828890cf 0xa6c1528bc10fad 0x1efc2e1881b043e 0x23363f6885905ca) (w 0x91a485c46f1219 0x2bc196490d844e 0x9ac49f432d87fa 0x1dd459687ec9223)))) (q (q (q (w 0x24ce15280290f7e 0x1d3a4b9c2a51035 0xa9415987d7146a 0x1b4a3a7c29b0f7e) (w 0x6f429446d38092 0x1d3c36641bd838e 0x71e410821f0052 0x42c66f8a010c45)) (q (w 0x1dbc3b2462388f6 0x215442c802910a2 0x23340e387bf1a4a 0xa446641c78052) (w 0xa94014881a8e9f 0x31123b7c2dd0fae 0x219c3b781a91ac6 0x1efc3a7887d03be))) (q (q (w 0x1efc3a7887d0e5a 0x135c32489808e5b 0x2f023a7c0290fae 0xa4172874f1462) (w 0xb04263474f8f7e 0x21623b7c3711036 0x21d4321474f8e9e 0x1f5c1ce80b3054a)) (q (w 0x182c09881c70052 0x24f2410c53515b2 0x21d60d489031aa6 0x21d41ce80451995) (w 0x1fb443385350c16 0x71c3df81310e9e 0x1efa0e3c72d09fe 0x1e343df8c8b0356))))) (q (q (q (q (w 0x14ac3eb41c7838e 0x1cb427f87bf054a 0x71c10f80290d9a 0x14ae33e88ce873b) (w 0x135c42c86cb0c49 0x71c10f885110aa 0x1cb427f89030a5a 0xe743c688210f7e)) (q (w 0xa43b28854838f 0x35042d68768873b 0x277c3b282a50c86 0x135c2c688590dca) (w 0x71c425802910aa 0x15a440d462590a2 0x1b2c37282a51266 0x212c01484d70c92))) (q (q (w 0x71c27e862510aa 0xe763b4839c8ad3 0xa4c30c82331b46 0x2eac111829b0bbe) (w 0x1e9417285c3165a 0x277c29a85f1107e 0x216449688670b1a 0x215426b86490052)) (q (w 0x17622b4c5690fae 0x1fb443e8851073a 0xa43df892d0ad2 0x1b2c324885909fa) (w 0x21542c689df09ae 0x5743614029838e 0x12ac32a82d882bb 0x2a042a3836d039e)))) (q (q (q (w 0x382430441c78aba 0x2bbc5de858c873b 0x1d24297839d0052 0x2f9c48f832b08ae) (w 0x1d1c50d846906fe 0x28722b4c73f08ee 0x11a43428aab0346 0x68e3a4874d0e7e)) (q (w 0x163445486c90cfd 0x11dc3a3873f124e 0xd3c4828bfe8bb3 0x146c33f81cf032a) (w 0x1b2c45486610a96 0x135c2c685a506da 0x1d3429786090bb2 0x1d240d1802909e2))) (q (q (w 0xe34234843b0e8a 0x68e3a587471436 0x2fe42778a810ea1 0x1d2c2c689df0e9a) (w 0x68c48f836d068a 0x1d1c39f8477124e 0x68c2b4874c8347 0x11dc3a3873f124e)) (q (w 0xd3e1ce80288347 0xe7646484591b59 0xb241198bb30b31 0xe7439d80ff05ca) (w 0xa6c5558db30e66 0x182434285f10b42 0x1d0c27487510a6a 0x1d1c234834f15be)))))) (q (q (q (q (q (w 0x10021a7c74d0e92 0x29a42ef83f90c26 0x197a1cec5a303ea 0xe7406984b11666) (w 0x1d1439e873504c2 0x14dc0dc854d0db6 0x29a432e85bc84c3 0x17442e784b10aca)) (q (w 0x1d1439e873504c2 0x1b6c26b86f50b46 0x98629b81b90a9a 0x115c2c484ef17f1) (w 0x9843a18a0507e6 0x153437286db0b7e 0xa42d1849b09ae 0x1d1c50d838d08d2))) (q (q (w 0x1d341a785130a7e 0x1c1422b8af6873b 0x11dc23d8747073a 0x24d21a7c751069e) (w 0x243c561439d881e 0xf6c45c858d0656 0xfe44ef848e87f3 0x266c60d43f98b1a)) (q (w 0xe942778bf90656 0x16341b9890f13be 0x10063a8874d007a 0x1bd41f984d10051) (w 0xbd426d845b01a6 0x1c3a22bc55d096a 0x115c398840107f2 0x11dc3a38a1b08f6)))) (q (q (q (w 0x1d3427484e70346 0xfe61a7874b0ea2 0x100666f840f0c45 0x103c50489dd0fbd) (w 0x116e2d1886888af 0x1cec17284570052 0x137c3a38a1b0802 0xd3c3a587510e9a)) (q (w 0x1512200c3f90e86 0xdb457784ef10c6 0x116c01488bb081e 0x1d0c200804f05ea) (w 0x1d443a6855d07f2 0xd3c3a5847709be 0x197c5eb8cd687f3 0xf6436582630b56))) (q (q (w 0x17b426b86910c12 0x1d1439e87350aba 0x1d1c50d838d08d2 0x14bc1a781a30e96) (w 0x1d343a883f90e92 0x98e1198d6a8347 0x99a1a7c8831585 0xfe639c8267818e)) (q (w 0x157432683dd0b99 0x65c277887d0e96 0xcac387851d0cfe 0x1cf439a846511d2) (w 0xa945c381a30e8a 0x1d343a8852f07f2 0xf74542874887bb 0x314474870f0452))))) (q (q (q (w 0xf7639b874d0346 0xfe606288e90e6d 0x5440b688a10e61 0x8a41ee80c50e76) (w 0x8643a683f90e1e 0x5842e143dd8346 0xcd455543f98452 0x206c1b1821f0536)) (q (w 0x160219ac2e50c9e 0x1a5a200c5c1060a 0x14bc29b835f04c2 0xf5466984190802) (w 0xcd40aa815b09da 0x1bd425785cf0ac6 0x25dc38786490dca 0x16341fc84d70c6a))) (w 0x1d44172845b0b46 0x1d1c3a2873d0052 0xf74399874d0346 0x2618e76))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(1,1805979736741134346),(13,8620558934520489934484877292478478),(14,409860003831472150),(18,824251651280019604),(19,7969898751338826875028),(20,1982578),(28,11409670193),(31,601708682971479263127449272524),(33,6899793938080134864926),(38,23576488605835282576695306),(39,1277980),(41,1026934525232619665),(43,65289816399338940839149704),(46,117661637238967),(51,7969808679346279465096),(52,6899870500373311791134),(53,4026990640),(61,1094503917570736158),(65,102816619552880),(73,8966171583096624423118),(74,10183021592041931055122),(75,83016886444082),(77,65289853400927223210492040),(78,544757697290793403921059741836),(79,85772108693537),(81,287),(82,837755302798901281),(90,14462634693044667080722),(103,129758144512187),(104,68726725247035),(105,68727195140188),(107,68723436503066),(111,1058448728514699406),(121,1094496220117393614),(130,222849156487367541195838472202),(136,73450656103665879947215002),(139,4169319975817327067153),(145,118209849516207),(149,66497598520821549844570252),(150,37783175096029308653264927),(155,1914089222441812010),(157,30831297983199158429081634),(159,1288047087694594070),(160,1288047087694594062),(161,1288047087694561294),(162,1288046537603203086),(163,14698143901),(164,856725237389638865962702700636),(165,1053956124741918895),(166,11812462737),(167,86871888756769),(171,10551785325185745502233),(172,579410950266383153657041829919),(174,10551893411576533925905),(181,842260552030011537),(183,87421443293329),(194,14905419600110310195234),(204,161631833489447),(205,161635054714919),(207,96768768680078),(208,100616454479923),(209,119311441264664),(210,8929264587446643253417),(215,111228776282838557011009590),(217,15975272211790069809183),(219,529893348768790924110279729166),(221,819741997626818590),(222,127006882013353),(224,127008761372879),(227,7708211984171665776226566818062434),(230,1908873),(233,11585037196439035527179),(234,2435231450700189941770),(235,1819512526527094794),(238,8929282604045384106171),(240,8707921672960638042284),(241,12415533088),(247,1414190210337841178),(248,117277610869219154427379729),(253,1089973376687399065),(254,113813010899089),(258,8744747595017273712788),(259,4462667441652123926058495919726737),(260,102815008792726),(261,931000430673260010152024014902),(262,109415424415380112696762410),(263,128655344214185),(265,96218677321873),(267,792729752825872427),(268,14497276047),(272,1441184320109928477),(274,450647957179610338971116322833),(283,111229809129352856005836879),(290,11289668611578937106450),(291,282280554095039643588122443794),(292,11289920815357093109778),(298,8929070911222122463386),(304,1089989319807139864),(305,1040432681274695731),(306,68722698215453),(307,968376736504209567),(308,126034796609696959604080660),(310,11806970149549589790752),(311,8929264588548503953565),(312,963870386419859479),(314,8043618172539943247899),(317,12322906976431257542670),(319,1031424380426772503),(326,6899906540717217112215),(327,1666464917665529957),(330,175925887426592),(337,563012083009683516),(339,13208377720164619575337),(346,120960977158219),(347,8043613682685285965914),(348,11141234737),(353,711654508266266652),(354,7505387856700126030729720984199195),(358,517946396431958042),(360,851283145722814619),(371,13893034160),(374,1441248099434954784),(376,34155069322960886986653713),(381,1053962173465280654),(385,102816619552927),(391,12215115830),(396,1053929182612791326),(397,14499591248083033849922),(400,14430052505),(406,7018560560291902968517781446934547),(407,127558852731055),(411,827042477460455760500823244872),(414,1026934526373470353),(415,1094503917571203273),(417,321),(423,481935193277063238),(428,50583642456090),(430,1094502817254269129),(431,940931148534666677370927677496),(432,12214730809),(433,174),(435,711647914283884559),(436,15975272211790069760031),(440,17594266632214),(444,460562359671187540424050270239),(445,827043686533867342118183862342),(455,1630361895557537869),(459,2515288693821595278891962281033762),(462,777500098112323837168122822715),(463,129207784546474),(464,12550856816),(465,85770228736031),(466,109412398870107956041179215),(467,981871590655082529),(468,1040450275608232111),(469,1094492919501873327),(470,8634058098081557733406),(473,1094443435035156509),(474,13577312604388730839117),(475,7859263322892843270280),(477,10551947467966604615705),(478,1504246261309063238),(479,14351864159359312584731),(480,1504246261309063182),(481,1504246261309030414),(482,1504245711217672206),(483,127005405601937),(484,111228038241921779687350330),(485,927828394321231905),(486,1540279456911474758),(494,118208171540504),(496,277331515939561726010775109666),(497,1558296054712582170),(498,1026937277300465809),(500,109412145684622),(504,10671570977),(508,563012079787958289),(511,284756435391235138336973930506),(512,113652604369893078814294049),(513,916177787583101432530488442964),(514,12470512451469814947858),(515,12470512453668838203410),(530,43432789884945),(531,111833681743350910123655184),(533,133605831123122),(535,14497275987),(536,10552501410720838311962),(537,1040450275608510671),(538,563012083009732650),(540,73752592536779443454320793),(542,1396172513025007638),(545,2213861508018545573910),(546,1558296054712647754),(547,1053921485226065969),(548,13577731479838690967606),(549,8966158060200966676649),(551,1540279456911376406),(552,1540279456911474710),(553,1540278906820018198),(554,1558295504352788506),(557,563013182924087356),(568,927825092095434830),(569,17594266599438),(572,1094492921246458006),(576,108207347285611608764243998),(578,1441251946517626912),(580,1094501717473976503),(581,4237642504136466491768013975001586379390394402),(585,96217939001489),(587,981886980864598043),(588,343),(589,68727194976312),(590,10551803340134145040406),(592,86446239720618525666967639),(598,1089991520709853338),(610,1026942225773822109),(611,30790016974870),(614,13356496664934795034666),(615,70730646931632084994351118),(617,100065759166496),(618,86871888822305),(619,413),(620,133603213631631),(622,127008761372847),(625,4612203982417817985053),(626,7785349176),(633,194620672491619),(634,194621209362531),(635,194621209395299),(637,15705358563),(638,16242229475),(639,16242262243),(642,563013732679909480),(655,13208332681419566997542),(656,1657386792259280913),(661,1010262439420710375717817466898),(664,8929278094399113904282),(666,432),(669,113652309221987349571502152),(670,15638003880),(672,127008761110703),(677,58830449360938),(678,420),(681,8707921672962785812686),(684,416),(688,428),(691,1094498968896454834),(693,8670987640872774353070),(694,1067481765285863566),(695,100616052662417),(696,15906472108),(697,7708172341677700124820318760296474),(699,1032515441575152628765896966170),(707,60154584807748857885839356254906302490),(710,424),(712,3948067152569081397327),(717,1504253408134668358),(724,1393953121746632990587091135090559085936132114),(728,113652751979875015265288244),(729,517972787932479526),(730,16443408564),(732,940945655644488539370343047216),(733,14698537165),(737,68723436552224),(740,15938383244286520385567),(741,108203104115611853010952271),(746,68723436568618),(747,1751936541212688394),(749,1769950939722170378),(750,113811266068646),(751,14315123789751604543522),(752,2312442301262406305528384630046738),(753,1823994135250616330),(754,1842008533760098314),(755,15089887040847405711394),(756,467996951341241270804879163528),(757,3449143),(758,563012083009781840),(759,3514655),(760,3547451),(761,170435509936178),(762,83572548304929),(763,927827290380279867),(765,517946946456313882),(766,48384350765126),(767,188030850195478),(769,3383583),(770,2547999),(771,63779392733266),(772,63779258556504),(773,3547423),(774,14499591230488700059682),(775,1026940026079535257),(776,14794739135668052885538),(777,3187043),(778,10884029392041627942946),(779,16309330098),(783,15638143153),(784,827014676003959742973000204302),(787,7505090787060779112545627602010162),(788,6863017558368784269427),(789,68727262249052),(791,34456821090472030252523530),(792,3285347),(793,3383607),(794,68727195009084),(795,2028404386283927211470834052096027),(797,1040451374918820039),(798,32989308665882),(799,73448811145479500027363354),(800,117570471175457090184601610),(801,3691380768),(802,10738720922),(803,10551929453568162258970),(805,4612194984014454849553),(806,563012083009585200),(807,4026925088),(808,2066251526631850197006),(809,3547457),(811,517972787932512298),(812,3285353),(813,599233709292125307270466224332),(814,14942313105852063088706),(815,15052993570294320398402),(817,3288653839),(819,13724936101522781741108),(820,32989308600346),(821,3318109),(823,1094477526137757862),(824,355801964828868625),(825,3514703),(826,12359674331350228451345),(827,113644783112542010357768220),(828,133056342720568),(829,396364600662482975),(831,1612350795918622790),(832,4219253764885110406635521900691482),(833,3449175),(834,62129319903288),(837,846820508149126327687409426454),(838,86446239720617418101612566),(839,309520375071023889232731373602),(840,6980042808),(841,3514715),(843,247616118703174372530829410332),(844,846824135369716858559388114966),(846,14942313108601580388418),(847,163425616602537183590800834570),(848,100617059385495),(849,48384350666774),(850,113652604369893079082917949),(853,13577366650333038239821),(854,129206173704365),(855,52174511276858908223245567086349860904),(856,1040432130981740587),(857,7505070978810781734718419558088734),(858,11812520078),(860,1292580927314640918),(861,371),(862,3416427),(863,1558357077675171922),(864,1526756559844163594),(865,10551893412126692392977),(866,1666456668710273139),(867,133055538454671),(870,3758489632),(871,100953275899579284265820174),(872,13872514556610761654297),(873,309512515798592608351102951441),(874,127005874397233),(875,8412701705241391390923),(876,86869271273502),(877,3449203),(878,1441278886632980512),(881,127005338476689),(883,517964540790104090),(884,118761685901495),(885,1441184320109936669),(886,1504317188130594886),(887,10551803340134145040398),(888,68916852234211894783967389),(889,2329668603827925542803029412029136331589442111276283396130),(891,17044175241230),(892,12765664862997775466522),(893,13892837519),(894,309519165665512367493443182626),(895,121510666289355),(896,10551947470165694996502),(897,12282306713),(898,8966176092744169619654),(899,247615514018881117783834509330),(900,127558852821175),(901,8375664079363223412878),(902,259998541189180248672323338274),(907,129205166981262),(928,103367400792108542871592982),(938,1396163716932059167),(939,8966135553199758041269),(941,1630431714076123171),(944,309520374849631449993762398248),(945,11437787517865735675935),(949,508955691462164497),(951,2176968032515577339926),(954,11806974655902626807840),(968,369),(972,309519165997612314212440711202),(976,4612167953621134778447),(981,1540278906819698713),(983,1657386792527716369),(984,127005338452110),(985,435578046347533668746836626380672779640857),(986,62126098219025),(987,1058442131310518414),(988,708167595791306962264604205088),(989,8966135553199758074039),(990,73148646198826344638726174),(992,1062178850905948235338357096462),(996,63779392602162),(1007,128655344058510),(1023,547234786147519752868272906376),(1025,927828394858102817),(1032,409868250168680467),(1034,7261682063566961941832633420562511),(1035,981871589849776161),(1036,129205167054999),(1037,4026990624),(1038,1441281085924638752),(1041,100066027577372),(1047,6774926494234678190468403791380494),(1051,486447589735653418),(1056,113647513257681019443019806),(1069,1094495120471548102),(1070,923324245609709713),(1071,129205167079578),(1072,196819561537571),(1073,363),(1074,1053962173465305230),(1076,563013732679901244),(1077,118210788794518),(1078,3383655),(1079,2629919),(1080,492749638781132747009060418482659999973416),(1081,247615514129579597174357114890),(1083,2312474499490454489182211777249312),(1084,102816283074587),(1085,3449209),(1086,129207784399023),(1087,1396146123604959254),(1088,127007485976746),(1089,335),(1090,118761685909711),(1091,1026940026482163865),(1092,1693417239149863000),(1093,8486484160886587252763),(1094,104576031409769848825667615),(1095,7018312956572696246439134701535258),(1096,6973711533059362496566),(1097,7018293144695921571928420030791706),(1098,8412706203892477853849),(1099,1193225992035504769351963476334033625973735442),(1100,828762947891413043),(1101,15089733922307694649371),(1102,118208238706833),(1103,123314603015258981840576578),(1105,33853022344527157685223464),(1106,463919145969901590),(1107,61057653792546199937327158),(1108,3481959),(1109,837753099548024890),(1110,846816880043695580120248672326),(1111,94016633266226),(1112,15503843503),(1113,100616052662414),(1114,11437373169657520209951),(1115,37783174879837282938126358),(1117,1094495670428688586),(1118,8412692695292820635790),(1119,109414243783225349371682914),(1120,175924612169745),(1121,129758144512043),(1122,1058448728514674830),(1123,13892976806),(1125,101167352111254),(1128,12618523262569463603279),(1129,85769423659067),(1130,122105197404644304371384354),(1131,819742003264143393),(1132,101167352135703),(1133,2028436574840827119644608366379039),(1134,409860003831472142),(1135,213861857034279),(1136,579424855274829801477872648337),(1137,136123914096138964260731154650880610000906),(1138,100066161795102),(1139,113812742217870),(1140,96217938968721),(1141,170427993702438),(1142,8670811983992618975386),(1143,1441220604195176496),(1144,13577857567431432994846),(1145,1711436585125765173),(1146,1062978719843836079),(1147,100617193595030),(1148,12322933991431280402446),(1149,13356357008817132494946),(1150,2629947),(1151,8523422700980246069390),(1152,247613398288011824690650169360),(1153,1044962122311065775),(1155,26296202859679909463449626),(1156,932341340871843994),(1157,1540278906014588953),(1158,2312474499490306897213025306378258),(1159,3481935),(1160,8523229028602338467990),(1161,1058471270986408078),(1162,113813212414094),(1163,3416379),(1164,2535581007851665260734022372622370),(1165,11812593815),(1166,1026942225773895887),(1168,55617339480852335115362330),(1169,1695887),(1170,30790016974886),(1171,125358554357967),(1172,133604018970807),(1173,1499303),(1174,175930249486368),(1175,1504317179809021966),(1176,32040223802813787805122570),(1178,777500098112323837167787278395),(1179,16442392632),(1180,963870386016690230),(1181,108207347321666798088405022),(1182,8597025012095827361942),(1183,1040432131183337622),(1184,3416445),(1185,932341891634380959),(1186,963869287847886934),(1187,827013467521006130438660022286),(1188,98967590600828),(1189,986391133402873998),(1190,1062978718233223343),(1191,1094504467595583658),(1192,3383631),(1193,3416411),(1194,4169428079254035374094),(1195,102264782405689),(1196,63777580441625),(1197,8043708259925788049435),(1198,1040432130981970062),(1199,8486484121853924925523),(1200,12483526717),(1201,129204428857517),(1202,1035930179346415677),(1203,1053962167894270027),(1204,1612350795918393382),(1205,34456821090474779031592970),(1206,8633787858466026315806),(1207,13960339607),(1208,116560246309013),(1209,4026982432),(1210,8486340030308973068315),(1211,3481969),(1212,102266795671609),(1213,113647513257681569198833694),(1215,8634058125027915120782),(1216,1441220604195168288),(1217,14955417426364607916704153666395979791),(1218,86871082672158),(1219,62126433763345),(1220,118211460325521),(1221,12416630957),(1222,1053962723422486682),(1223,12618036865563303231567),(1224,111834013960417611940257874),(1225,1058455326389821582),(1226,129207784677578),(1227,1035941171509780551),(1228,8486322015906839584791),(1230,3039543),(1231,188573224206392),(1232,102816753819802),(1233,846820507706706249576388157522),(1234,7870515857365382719099762496520224),(1235,32040223802816536584192010),(1236,6368939089060312379133258705018920),(1237,86871619608606),(1238,247613398103517356855681761290),(1239,968374537144442910),(1240,968374535332282392),(1241,8043618185727237677083),(1242,3416435),(1243,56826413126651923451830359),(1244,1058448728581857425),(1245,125904685858849),(1246,1666400589322010674),(1247,1053944579131490446),(1248,269901155141203033518137425948),(1249,50031738830877),(1251,4243215057748501389391),(1253,8006805749185011523600),(1254,1058466322848465038),(1255,8634112154473641828406),(1256,1053962173465026702),(1257,1693415589211209784),(1258,896331460222980056011221336171),(1259,1058448728581857422),(1260,1932087675817869326),(1261,13651108582383788974135),(1262,133605361377423),(1263,3481963),(1264,1058448728514674833),(1265,103915594293390),(1266,96218677321870),(1267,11585073225236054728730),(1268,47834259308566),(1269,104576695600647841765384221),(1270,113257550340174),(1271,463918595744325646),(1272,14020088508102268911676),(1273,114363102445727),(1274,113812742348942),(1275,8966144558749409992854),(1276,118211393167510),(1277,13577366650333239574576),(1278,3449191),(1279,1040449725315760270),(1281,1026942225773961431),(1282,129207314825421),(1283,968389380955103382),(1284,14430126247),(1285,13892722831),(1286,86871083188257),(1287,990905730965176473),(1288,7969745628951496261777),(1289,118211594494102),(1290,12765556771658043711519),(1291,12148154512),(1292,118211795796118),(1293,125358889951436),(1294,128656753508535),(1295,34714856862288469263762810805388791119912534179874),(1296,100617059246131),(1297,12416557208),(1298,1035890044017926246),(1299,1026942225236975816),(1300,125359158419656),(1301,1693417237404647449),(1302,121506706440334),(1303,102265050824736),(1305,932356186829086879),(1307,133605831139538),(1308,12349530262),(1310,15503999127),(1311,1026938926433222798),(1312,15503999151),(1316,1094477526070542490),(1322,12322888959833724805134),(1324,1053941280395296874),(1326,12617969311018801094687),(1328,1094495120471548054),(1337,481935743771099215),(1341,1441220603993653277),(1342,986391685037965471),(1343,100617260679191),(1344,13356005721448725102666),(1346,127008090284191),(1347,125358889861273),(1350,68916704768358342830153928),(1351,936845490254913676),(1352,8412692696942356586638),(1353,7969889744139572134036),(1354,14942272563556993196059),(1355,120411020517589),(1356,120410483581133),(1357,1099011914171326642),(1359,1099011914909311159),(1360,842269349196734606),(1362,134156727762995),(1364,102815746965565),(1365,12215058489),(1369,63144820480375838162978865977171083298),(1372,101167351095319),(1375,15638077608),(1376,12550660253),(1379,125359158263965),(1381,3514711),(1383,109412398888122354550677578),(1388,3547447),(1390,14497276114),(1391,1094503917369909463),(1392,1094503917571113162),(1393,13960339658),(1394,990910679237206161),(1397,104576695564619044209549341),(1399,133605831114962),(1402,12349530290),(1403,8966176092744169717970),(1405,127007486197935),(1408,1089973376687325334),(1412,824254950418817166),(1415,127008761307311),(1416,15369650290),(1418,113810192195737),(1422,8707921672962785788108),(1424,127008090284215),(1425,1612380482799722594),(1427,10551893412126692425745),(1428,8929215044004330766538),(1430,1441220604195176480),(1431,13577366650333239771216),(1433,15089999657227509891106),(1434,100065222270992),(1435,8929070911221921120426),(1437,30225285546889652440727562),(1439,127000640020519),(1443,120960976511003),(1445,8670987648019868516461),(1449,927840490828922958),(1450,4169432579003828797472),(1452,113813010702478),(1454,103366643630131),(1456,118211594076303),(1457,972895731106177177),(1459,2744641),(1462,13873608931871713525801),(1463,14020088509751939129436),(1465,8929206035155875692742),(1467,12618090910408166268998),(1468,1094504467595583690),(1469,113652751979875015265550420),(1470,972895730301067417),(1475,13245325257006266122288),(1476,127008090284182),(1477,1630361895557636173),(1478,133605361385687),(1481,986391133470056598),(1484,16443408573),(1486,1089973926376063130),(1491,1090000317138518221),(1492,8043744286519219970071),(1493,1441220607819079721),(1494,1040455770481934478),(1495,102816485294234),(1496,133606435258599),(1498,12618090910408166268950),(1499,4612212995665527406632),(1500,8412701699742960402574),(1501,1094478076094898330),(1503,9003105606939157643476),(1504,1040432681274704047),(1505,114363101438023),(1507,8929282601847367581903),(1510,534854176828936409132123234454),(1511,1058470170803519662),(1512,8929206035155875651785),(1513,129207314809039),(1514,1711436585595797564),(1515,15089945614031377539106),(1516,10551929453568162258958),(1518,114363102470286),(1519,113810125045910),(1521,127007553347729),(1525,86441553801713007995387935),(1529,127008761307319),(1531,133055538471123),(1532,127008761389254),(1533,118761685827751),(1534,10671562897),(1535,1657386792192180272),(1537,133605831155925),(1539,1058449279075868826),(1540,8966176092744169758924),(1541,119861331804371),(1542,282280555164959807612756787240),(1543,109413152407694),(1544,12214255646),(1545,87421711761550),(1547,8670987648019868377263),(1548,819754099772031030),(1552,1040428282691272873),(1553,66498447071048940483936400),(1554,127008761233447),(1556,8966144560948835467414),(1558,103915862761628),(1563,1094498968359354550),(1564,8634058125027579388063),(1567,1094498968963571890),(1568,8966135553749580988598),(1570,1040432681274695830),(1575,1040450824424702118),(1579,111829918476942290041921591),(1581,11437499272096421175334),(1582,125908511481958),(1583,3652689537967054798858),(1586,15503999119),(1587,1693422187086413880),(1598,96218006151321),(1599,11812593834),(1602,810742502202261534),(1606,1094503917571063974),(1608,102816753819818),(1609,101716571013289),(1610,127008760971335),(1611,121510666354899),(1612,837765749569536142),(1613,842269349196808334),(1614,833262149740863630),(1616,87421443293326),(1617,100615985504398),(1619,833266548525547670),(1620,1053955570891857998),(1621,12765628834200420605963),(1623,118209245347999),(1626,118209782366383),(1629,133050571595792),(1632,53199082463666751791022216),(1633,247615514129579598823826194466),(1634,91819959640206),(1637,127005405601934),(1638,113261912113209),(1639,96768768680081),(1641,125358554357905),(1643,1657386792527913008),(1644,819754099772031033),(1646,12765628834750780792858),(1647,990912328639144093),(1649,15638143144),(1654,1058472916629209118),(1655,128104850071694),(1656,133605830852786),(1657,14430126223),(1658,1089973376687399062),(1659,1058466322848276625),(1661,127558852329623),(1662,13208386729564038815782),(1663,8670996655768945770638),(1665,96768767614991),(1666,224308023345251),(1667,119860794867915),(1670,1035941172315086919),(1671,12349530255),(1672,127008760987814),(1673,126452159619177),(1674,30225137972937062562979874),(1675,101167352111263),(1679,1053968764226060393),(1681,13355924648408021327914),(1682,129205167063215),(1683,968375087236792473),(1686,1026942225639727261),(1688,15368888435),(1690,1089970077414260853),(1691,124806650757288),(1692,8412557571359201657000),(1696,1693417239149862968),(1698,1099011914909573335),(1699,990912328102273181),(1700,68915671624569631903293594),(1701,65289853400915678606860424),(1703,111829881506892948957519927),(1706,113811198918822),(1709,936862535504175246),(1715,129207784317098),(1716,120410617364555),(1721,8486430102296889712670),(1723,1040418382992457758),(1724,511805451389564909778340492988831167217698),(1727,11437499272096421175318),(1728,8375664084311025746090),(1730,409871001766641678),(1732,8486484121854260568154),(1734,963853886832238615),(1738,7896044219949998620695),(1741,1035926881885814886),(1742,203417369329699),(1743,11437373169657520111647),(1744,1026919682966642856),(1748,11806970107764993884208),(1749,1035914785915191329),(1754,13872987473606244515896),(1756,86446239720618523787264014),(1758,98967590600816),(1760,133605830910135),(1761,981883686357368922),(1762,810742502202146832),(1764,128656685768782),(1766,100617260679327),(1769,981886981669904411),(1770,11584825526706189361181),(1773,11585118260681968443421),(1776,1040450275608486038),(1780,65289853522512868277403784),(1783,810742502202245148),(1785,963872585039945786),(1788,123315045813686740292534338),(1793,1040455771018879144),(1794,83570400632919),(1795,1035945572240769113),(1798,1053910490243981411),(1802,2312442299146564760276648040136722),(1803,109412029908202684592807978),(1804,12282224785),(1819,8412701704141611344079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457767 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c0ca85930521 0x19fc297832b0a36 0x253c2aa84f70e92 0x1abc2f381cf0d52) (w 0x1d2c2c187450e6a 0x16e42ad85650536 0xc1455582a5055a 0x1634454897705ca)) (q (w 0x13dc33f8748866b 0x2f5c1a886a90752 0x17042e285ad0d1e 0x1d1439e87350aea) (w 0x334a1d4c21f0b06 0x26a427682331536 0x173c47984af0b42 0x23bc1b183a901a2))) (q (q (w 0xb941308745066a 0x250448b858d1152 0x2eac26b86e50ab2 0x55439d85350ca6) (w 0x58438787510e8e 0x1d341ee81a30e66 0x102c552863c866b 0x13b43a18cd301fe)) (q (w 0x27c42d084af073a 0x245c4a0833510d2 0x554130874d0ab2 0x1c3c3a882e50e8e) (w 0xf740d1873302c2 0x28400e43358e76 0xe765c68b890e86 0xe721d4c2290e1d)))) (q (q (q (w 0x1ccc39d8261066a 0x134a1cec1a307ba 0x1cec3a882e50dd2 0x37e222bc1a3066a) (w 0x24b41ec886917ae 0x170c59786ab05ca 0x1cf439a852f0ea2 0x1d3419a873b0e8a)) (q (w 0x1b2c324839d0e92 0xe7626b84570e7e 0x88c02589310595 0xb944968bab122e) (w 0x1d442ac85c311ba 0x19243a683350e8a 0x3fc26b84570e7e 0x9841ce8b8d0e86))) (q (q (w 0x1cec1ee87330346 0xcd60d18b8c84c3 0xcd43a1842f06b1 0x18d219ac4af0346) (w 0xa43a8839d895e 0x356a19ac335085f 0x158410c86930d7e 0xce41f3845f07e6)) (q (w 0x130c563874301e6 0x115e25781a30e8e 0x1cc40788b8d0e85 0x115c0d183dd0e66) (w 0x1cc2078c335085e 0x1d4407882f508ae 0x10be20a8adc866b 0x1cda22bc4f10749))))) (q (q (q (q (w 0x1af422b874b10fa 0x1d2427e873f0ab2 0xcd4014826f17a2 0x1cc42618ac70e86) (w 0x1d1c3a880f105ea 0x3c6130874d0346 0xcac3a48bfb0a51 0x17b41a7852d0a5e)) (q (w 0xfb439f88e10e86 0x68c078874707d6 0xcd63a8874d0a7e 0x116c01483ab06c5) (w 0x1cc417a84d30757 0xcd4276815502f2 0x3c43a8874d04c2 0x26e41b143358346))) (q (q (w 0xbd4327848f843e 0x5540bc873109a3 0xcd43a5875104c2 0x102c54681dc89b7) (w 0x7763a38add1642 0xc1c2bf87990b01 0x14d426b86530d96 0x1cf439a81dd1556)) (q (w 0x123c20c87510e9a 0xfac66983ef07da 0xcd43a584db09da 0x3c413081a30e8e) (w 0xcd6268875083bb 0x134c19a83ab0e95 0x5540bc873105ea 0x9840ee83d509da)))) (q (q (q (w 0x68c07887510e9a 0xa6c091836281e3 0x190c39c86cd0247 0x1c3c0b0874d0452) (w 0x3c61ee873301e2 0x77602486cf0d85 0xa2130c2eb0c79 0x30fc0144335991a)) (q (w 0x1c6402487c68757 0x1d3405587d487bb 0xfec2378742891f 0x3c2268c44f08a6) (w 0x167c01444d3814e 0x3cc1ae8a2889b7 0x146e232800086bb 0x181a269c4d31b19))) (q (q (w 0x277c2a28a730b8e 0x1b3228ec3730b1a 0x167e4728569930a 0x73429e81cb01d5) (w 0x160418286908397 0x10c3bc45a587b2 0x1692021c3a70766 0xece26b86cb0a6e)) (q (w 0xab415889190b71 0x56c02745a5860e 0xfcc6b985fc8b7b 0x1ec502838115c6) (w 0x2a1c27384690b7a 0x135423e80011376 0x197c5eb85a48b9b 0x1a4418288f08ba3)))))) (q (q (q (q (q (w 0x1b2c37a85d10a6e 0x135c2d585ad0c92 0xe342e6878910d2 0x13544dd8469150e) (w 0x1e2c3b9877b0f06 0x13c2de878f05ea 0xf5429b857a8b9b 0x12bc25c84ed0ba2)) (q (w 0x192436586f513e2 0x21a426b85ab0b5a 0x1dec3c187890632 0x1e3c17a878b0ee6) (w 0xece23683b28bb3 0x2e341f580010efa 0x5541a68a2909da 0xf542d684008bfb))) (q (q (w 0x12e425b84ed0ba2 0x1bd42fe8ab3095e 0x135c43d86490d96 0x1dec3c181550a9a) (w 0x1e1c29782f50ee6 0x5542e685d900f6 0x1e3c3c5814f1376 0x1e3c021804f0b7a)) (q (w 0x10e0a7804f0b7a 0x1de203dc1610e4d 0x45a25bc78f11de 0x1e442c040a98152) (w 0x8040ff809c8973 0x806369872a813b 0x16f6389815f0e1d 0x16f40b381610e65)))) (q (q (q (w 0x1cbc6e984248b7b 0x347c42744259026 0x17662d186068b9b 0xb9416445fd87f6) (w 0xe4c315461981fe 0x1794336837b0b36 0x19cc1de83c30066 0x158c315437b8ac2)) (q (w 0xdd422a43938966 0x3e419643c381fa 0x1fac33f87e6865b 0x8fc14e89a88c47) (w 0x253c014429d836a 0x103e20780288c4b 0xa212bc58304ad 0x93c014424d849a))) (q (q (w 0x165e2cb8028849f 0xa22cac5950051 0x167401445998b32 0x13e627c80288b3b) (w 0xa227fc58309fd 0x160c20a45938b26 0x102e2058028882b 0x104a206c40d0051)) (q (w 0x160c20b44138b06 0x9461288028882f 0xa227ec58309f9 0x2bdc014462b95de) (w 0x19862c18b728cab 0xa2215c42b0051 0x216c014466d96f2 0x196e2c1865a8d7f))))) (q (q (q (q (w 0x2ca2364c9350051 0x2efc01446cf8b06 0x1cb62c18ba68da7 0xa2382c7050051) (w 0x160c5e347319806 0x1d1662080288e6f 0xa23a7c5831601 0x3024014476595c2)) (q (w 0x9562c182548ed3 0xa23c6c5831975 0x2ec4014479199e2 0x1e965c680288f33) (w 0x34d23dfcd450051 0x2a7c01447d78b06 0x19be33780288fdb 0xa2410cc370051))) (q (q (w 0x2984014463f8c7e 0x212e6148028907f 0xa22b3c5670051 0x160c33c45778aee) (w 0x214656f80288cf3 0x1b1a34cc5830d31 0x27dc01446c78b06 0x21666e0802890ab)) (q (w 0xa20d2c5830349 0x122401440f381e6 0x24e04980288913 0xa242dc8bb0051) (w 0xfc01441118222 0x219e5248028807f 0x2cda298c5830a61 0x2eec01448758b06)))) (q (q (q (w 0x223e2c1888e9143 0x2e72313c5830c4d 0x160c5fb48b98b06 0x1ef62c187bc9177) (w 0xa226cc4d90051 0x24a401446178c2e 0x12b62c184ac9193 0xa2225c44b0051)) (q (w 0xcfc014482f905e 0x1d5e3ab8028867f 0x33d2147c583051d 0x160c0fd48cd8b06) (w 0x11e623c802883f7 0xa2467ca370051 0x277401447bb8f76 0x9be2c1826e91c3))) (q (q (w 0xa2217c583085d 0x10c014435d86ba 0x39400380ea8053 0x234c3f540438132) (w 0x5c2748bfa8b07 0x13a602d80c502a2 0x13a410d821f0c85 0x3140a88155061e)) (q (w 0x161a133c26700b6 0x22ec50444e986e6 0x22ee207898c8b0f 0x12d417585730595) (w 0x1cc01642cb81ea 0x14a41b281bd01ba 0x2a140a8821b0032 0x31402d81ab0696))))))) (q (q (q (q (q (q (w 0x1ce0aa8cae805b 0x131a06ecaab0d99 0x13c409b42eb847e 0x202c40681378b1a) (w 0x20dc6c4854686cb 0x1f1a2a3c58d13be 0x33f22b9c7d3106e 0x24dc2cc48d38a5e)) (q (w 0x173c2ba87d491e7 0x2aaa132c2f504ca 0x9943bb490582e2 0x1bd42d185bf061e) (w 0x1d643ec84d70dca 0x74c279426588d2 0x74e30985d7077e 0x1adc2ef85650a75))) (q (q (w 0x74e17285cf03a6 0x13cc29d82f308b5 0x18b431886590c22 0x181c28a81d3048a) (w 0x1f342268353137a 0x1b6c37a87c50f26 0x6e429a85f10a9a 0x168c26b86e50b7e)) (q (w 0x2bc234849b055a 0x916172886883a7 0x337c3e987d50f86 0x22b41e6872d07e6) (w 0x2ccc31a43cd8002 0x11441fb865f0d2e 0xf341a981d3176a 0x2a1c0008ac7071a)))) (q (q (q (w 0x1e4c3e6847d0906 0x99408a87cf0f8a 0x6e42b08acb0eee 0x168c26b86e50b7e) (w 0x173a0dcc4690936 0x74e2d18bd51382 0x11a424d81b91555 0x30420dcc30f0fb2)) (q (w 0x13b2132c75902b6 0x1e401e8a870ffe 0xd4e13281550f9e 0xd4c66984e71a95) (w 0xd4e13281550f9e 0xd4e1a980510f51 0x4bc0e182731831 0x334c265898b0102))) (q (q (w 0xc8c13281550f9e 0x1f3c543835301b6 0x36c01e8a8681b7 0x13b206dc2650f9e) (w 0x26409283cd99a6 0x30644d087c2889b 0x3403f81c30dfa 0x5543e287930f9a)) (q (w 0x13b425781210fb2 0xf41948cd3069a 0x99422680e30076 0x1ea201dc1550f9e) (w 0x132427680711236 0x1f5422680e30076 0xd4c13281550f9e 0x3403b403b81b6))))) (q (q (q (q (w 0x4bc1398c190386 0x9940aa84c91316 0x1c61a980d50076 0x1c40068cd300f1) (w 0x1c601d81550f9e 0x334c15d81c30101 0x19c01d83530f9e 0x55403880e30132)) (q (w 0xee00f826501b6 0xf32038c2730575 0xac563809901b2 0xf4037889480ef) (w 0x235a037c02b158e 0x38a01dc03b061e 0x35601e8a87089a 0x1ce4187815f0eed))) (q (q (w 0x8cc2cc403b8076 0x36e1f9859481b3 0x48606f8891180d 0x1f64132c2e51035) (w 0xd4e3e1803b04e7 0xf360508de104e1 0x8a43108b670909 0x1f3c3ea870507b6)) (q (w 0x216a226c7c70076 0x23d43e944838702 0x1ea43e1855b0aba 0x14bc3bb83f90a0a) (w 0x3a2265c7d5061e 0x405f80e500ee 0x158c2b281850d3a 0x2aac49685050562)))) (q (q (q (w 0x350414d84cb0e32 0x1f342d1852f1112 0xec3e787c50f26 0x1b9432484fd0372) (w 0x1de3e887d509ae 0x1f4c4e7855d10e1 0xc2c3e182f310fa 0xc3415782ab0f52)) (q (w 0x1ce438c822907f2 0x277c03b817702f2 0x1f6426b858d0c92 0xc3c3bb803b0f9a) (w 0x1a7a03bc7d509fa 0x13cc2c4858f04be 0x3f424a8a950d4e 0x237413d83c1010a))) (q (q (w 0x1c641ee86c3164e 0x1f1c01d87c50f26 0x1b6c2b086730bde 0x1a7c4de425f8a9a) (w 0xf0404280fd092a 0x1e4c23988dd0282 0x17bc3e5803b0f8a 0x153436d85610ce6)) (q (w 0x73c06b87c284f7 0x1edc2b88557129a 0x1f641b683730fa6 0x1be4195851a81af) (w 0x28409e80d7077a 0x88c32640d7808a 0x2a5409081850fa6 0x741b887c301da)))))) (q (q (q (q (q (w 0x9ec02287a901ae 0x1f642d18b6d125a 0x1f341ea825f07da 0x1ddc01d87c50f26) (w 0x1f1c03b85130372 0x1b9436586490f96 0x1584349867309ae 0x1f0a06bc7d5061e)) (q (w 0xb741728121936e 0x9bc2d186350002 0x5e427687d9095e 0x1f2c03b81b90f9e) (w 0x1c641ed825e84df 0x35c137425f8f8e 0x1ddc3e587d504be 0x35e03b8513061e))) (q (q (w 0x1f643ea876b0935 0x5dc0bc8aab0e32 0x1f1c0dc803b09da 0xf0212fc0d70986) (w 0x1c641ee8b27168e 0x1f1c18787770076 0x9be33985ef0986 0x15fc10f83c70f51)) (q (w 0x24b454b80011af2 0x1f6420c85a316da 0x1b941378cd30faa 0x135c2b086490d96) (w 0xec3e787c50f26 0xf5406b80770372 0x78c02140d784be 0xec275822901ba)))) (q (q (q (w 0xfac38c89270372 0x10e3e780d70faa 0x1bf43e582dd0241 0x283c25784c30c6a) (w 0x11423983cd02ee 0x1f341a6833b07a2 0x1ddc01d87c50f26 0x6e44428001061e)) (q (w 0x1f642d187d500ee 0x1b4203bc0d70086 0x13b40bb87391556 0x135c3728077158e) (w 0x10c44280010fb2 0x10e0dc87cf01ae 0x1de301895103b9 0x3ca06bc4c30569))) (q (q (w 0x88c12341218986 0x7760e780388373 0xb942e1825f8cd2 0xab4111863684df) (w 0xd4c2e1826f0562 0x1e4c3e680450faa 0xc3c3bb803b0f8a 0x88c2ef426f8f86)) (q (w 0xd4c2e182b1055a 0x9bc0a083bf0faa 0xec3e287930f9a 0x28c3e1830f0eee) (w 0x9c433a426f8fb2 0x337c1b6840f0782 0xcac226427b9a8e 0x1f4447c847b0f96))))) (q (q (q (q (w 0x14bc4a8807704f6 0x6dc5aa86490242 0x10c01d8aab090a 0x1241d8822904de) (w 0x1f541ed830f0eee 0x19b43d28d068243 0x14bc2ad87d30fa2 0x1b2c22487af13f6)) (q (w 0xec23e807709da 0x1f64021830f0eee 0xf6c1d8822900c6 0x1de09081770faa) (w 0x12e43e8852d0f31 0x124021800113de 0x192c3e983db0eee 0x1f64187822900ee))) (q (q (w 0x6c2c640778faa 0x1dc56384df09c2 0x1ddc01d87cf0092 0x21f200dc7d5061e) (w 0x22c43e3407789f2 0x1b2c2be41218036 0x1f643e9855d09ae 0x27f45918d54836f)) (q (w 0x77c43e84ef0a9a 0x8a429781b70f52 0x4843d4427b8faa 0x6c3e3827b0fa2) (w 0x13bc45f401b84de 0x4860288a410356 0x1f6403b87d30aba 0x1f4400d87190faa)))) (q (q (q (w 0x10c13785590d7a 0x93c69b427b8f52 0x77c43e80df05aa 0xec18581b705ba) (w 0x2403f41b78faa 0x275c3e985ed07aa 0x2a840db821f0572 0x1ea402887d50fb2)) (q (w 0x9ec29784d70c92 0x5e4021826f0faa 0x1de200dc01b0e32 0xa120bccd9f18b6) (w 0xd6c62741b78336 0x1d1c0b1876684f7 0x37140b28dee8557 0x1cc4207862a856b))) (q (q (w 0x13ea1adc7a5069b 0x1f3c233834b10a2 0x1dda1e6c35b081e 0x28401d80c506e2) (w 0x103c25480ed079a 0x3662d080d8879b 0x1e941e687cf1405 0xab4111890c879b)) (q (w 0x1f642e1826106a6 0x6c3ac80ef0faa 0x2bc3e1803b0f9a 0x181a130c3cd0002) (w 0x1462224c3f70846 0x64a1abc3570662 0x77c27f444d99de 0x132e02d87b088f7)))))))) (q (q (q (q (q (q (q (w 0x11ec58744df83be 0xfec3e4447b9102 0x193c152803a89c3 0xb74665821f00d6) (w 0x146e64a86a28a2b 0x8cc53e8c9509a1 0x2aac28d8939098e 0x2dc000854d0d06)) (q (w 0x224a28dc4df09fe 0x3b408681550c86 0x15644a9815302a2 0x14b4050851a8a5b) (w 0x86c10f84df0002 0x16c23d85150356 0x11b414f86f288f7 0x14043048d4108d6))) (q (q (w 0x21ec29787f70f3a 0x16344bb85591282 0xa7e2a689fd054e 0x1f94153c26706c5) (w 0x4de2ae813689bf 0x13c41fd8d310c0d 0x20e44a28d9b0a2b 0x64447a82671206)) (q (w 0x143c286818f0316 0x142c28887ed104e 0xb94422451b86c6 0x144428586d28a5b) (w 0x8ec50f453b864e 0x21ec4a086490962 0x156426b86350f92 0xfec3fb879d0a9a)))) (q (q (q (w 0x14ec4a487d7107a 0x1f942968827128a 0x63c0c8818b0a36 0x1ac14d8d168aff) (w 0xd8c47487250452 0x1f9441e80c70a5a 0x146e28d857f0c23 0x20e44a484f10bf9)) (q (w 0x63c0c5819111ea 0x142c28887ed0a1e 0x25146cd882706c6 0x15fe0c58191031e) (w 0xdb42ab85151071 0x19a44a981cf0df2 0x14b46cd850f0ab2 0x63c4a287e501fe))) (q (q (w 0x167228ac18b0322 0x18f428a82330822 0x15fc3f2852d01fe 0x209c19385110a16) (w 0x62c0c7851b190a 0x8cc2cb45158322 0x3fc288850b0c7a 0x15fe22d88388aaf)) (q (w 0x73c2aa8949107a 0x14b407f85570cd2 0x209c287850b0fca 0x62c0c7851b190a) (w 0x143c067451b8322 0x1d1a2abc50b0a36 0x11a423e85c50566 0x13c433f832b0cc2))))) (q (q (q (q (w 0xc9c29785571072 0x15344fe887b0a2a 0x142c288851b0fda 0x6440c5818f1b36) (w 0x14342858709107a 0x62c0c88cd88a2b 0x2ed4369451b831e 0x2cc6cf86391596)) (q (w 0x644234847d128a 0x63c288818b0a16 0x11822abc827064e 0x8cc2ab8597082a) (w 0xa2414280a104fe 0x1444285853515b2 0x14543e7851b064e 0x25140d9853484ff))) (q (q (w 0x145428d87cf04fe 0x6ce0c781910316 0x366c28b8d310b81 0xfec229832b0a4e) (w 0x63c0c5850b0322 0x1a0c43d81950a1a 0xc9c288850b0da6 0x63c4a280b3104e)) (q (w 0x146c2a6818b0322 0x9fe0d985150f9e 0x19041aa868908e9 0x29c41c8cab165e) (w 0xfcc12984c711ea 0x108430b8b110466 0x14bc6a083631a62 0x14944a48d9b0d0a)))) (q (q (q (w 0x63c0c5850b0322 0x1fdc3ce850f0a1a 0x153443d843b032a 0x16344bb855912a6) (w 0x198c37b42858f9e 0xa1441e435591de 0x6cc28a851b104e 0x8245e641b384fe)) (q (w 0x11a43a38171016e 0xc9c0c8849b0da2 0x124c1b140b78f0a 0x146c05b884484ff) (w 0x153443d81b30576 0x63c4a2853b0a2a 0x317a05bc18b0322 0x6c416385a703d2))) (q (q (w 0x353c03581010206 0x17ec62d823f18ae 0x14ec05b87e50a5a 0x62c28d8827128a) (w 0x17c456c818f0322 0x1f3c2a686db0a6a 0x11f45b140b78a2a 0x5b444e80b68203)) (q (w 0x3a2081c1b30f0a 0x11f405d886b0016 0x1b34114883c850b 0x1c94142874702ce) (w 0xaec28d816d0206 0x1e1428a81910316 0x137a081c0b70366 0x6440c582b50dd6)))))) (q (q (q (q (q (w 0x2112142c767031e 0x14d4329851b14f6 0xad608187670a2a 0xaac23e80bb1799) (w 0x40c1428173056a 0xc9c29a8653016e 0x6440c582bb0a36 0x2de0d987850a2a)) (q (w 0xa943f2852d1035 0x1d1c12b8d268177 0x1efc40d829b0566 0x1f94296850b0a22) (w 0x15fa081c191016e 0x143c1b1883d11ea 0x14443df81031292 0x62c0c8850b016e))) (q (q (w 0x8cc3e44173831e 0x42c66f82d707e6 0xb7417a87670986 0x40c4a487d702e6) (w 0x1efc0c781910316 0x40e28580b70a22 0x317426183871a8d 0xd8c6a0876711ea)) (q (w 0x153441e82f510f6 0x146c28783251036 0x1f3c05d87d71292 0x2dc28887bf0206) (w 0x63c0c581910a16 0x2cc5ae84c68207 0x1d9c0858ac1190a 0x252440d82dd05ea)))) (q (q (q (w 0x2dc13e851b0176 0x6440c78103128a 0xc9c20940bb8316 0x6ce2618cde82e7) (w 0xc9402e80cf0cb5 0x14443f6850f064e 0xa8c41e42578a16 0x12bc1b188f51072)) (q (w 0x6cc3b382f504ae 0x142c3f6894902e6 0x40c05b850f0a22 0x1f3c0c58191031e) (w 0x33dc40441738176 0x234c4b488390666 0x20f40ca82291b8a 0x193c14d89fd0c52))) (q (q (w 0x240c6cd881b0a9a 0x1f3c05b850d0a16 0x25143f2852d0176 0x62c0c8818f0206) (w 0x193a081c36302e6 0x95e0b987e50a5a 0x1a6c1ca85ab0975 0x2f5c59782a310d2)) (q (w 0xab429788391bb6 0x73c2498555190a 0x1754076891712ee 0x18f440d85590b1a) (w 0x240c1148d9b1b8a 0x8cc12b8363107a 0x14b408186171292 0x2ec3e781730fca))))) (q (q (q (q (w 0x143c28685010a16 0x63c0c8818b0f3a 0xe1a05dc0b7090e 0xc9425784ab0296) (w 0x14b4068863d01da 0x1fb430b87e50466 0x20e42ae85110a16 0x6440c7818b1292)) (q (w 0x35e2068c0b7107a 0x141415882ad08d6 0x1fdc3ce85c10c12 0x40e297854d10f6) (w 0x1f9411988af0aa9 0x34c43f6861701a2 0x142c4a4883d0206 0x63c4a2850f0a22))) (q (q (w 0x2e4a068c18b0322 0x22d426387850142 0x64430b823304a6 0x40e3e7854d0bd6) (w 0x40c3eb829f1079 0x55406887cf0a36 0x251405b89490176 0x3460c58191031e)) (q (w 0x316c3c2847b0fc9 0x149408181951b3e 0x20d448187cf0a36 0x1434285894501a2) (w 0x2dc0c781910316 0x15342f580bb02aa 0x13b409c892e81a3 0x65419584c30512)))) (q (q (q (w 0x14942918c851376 0x20d462e80731012 0x1f3c05d81550a1a 0x1efc28d849b08d2) (w 0x2dc4a4850b0a22 0x1ce0c8818f0316 0x146c0398d411079 0x243c2a685eb10f6)) (q (w 0x14443df87d70b1a 0x2dc0c781910a16 0x1842039c0d10316 0xf54276410384ce) (w 0x1d1c297847d0802 0x26ec0af84c3107a 0x240c6cd8103190a 0x3443df87d700e6))) (q (q (w 0x15342c6887b12ee 0x62c28685110a16 0x2ec0aa818f0322 0x2332039c363016e) (w 0x21ac26940b78192 0x34622c86e88177 0x40e0aa8127029d 0x17400689cd1439)) (q (w 0x2584327417381a2 0x1044fa81270317 0x1d5c2a881fc824f 0x87c0938b090326) (w 0x86c0a586a11932 0x174006811306c6 0x10b41918c970026 0x3440b984170822))))))) (q (q (q (q (q (q (w 0x3447340d180e6 0x34606880bd0b7a 0x27a2093c3eb15c9 0xcac050800107e6) (w 0x231a068c0d108ba 0x954107414b942e 0x262c0a582fd0326 0x103427580eb1846)) (q (w 0xfac49384a5085a 0xf4c48a891d0c1e 0x1c00980cb12de 0x3440068015139a) (w 0x10a4611414b80e6 0x1b2c5ff41738646 0x1e1c3c5898509ae 0x3ac0bb868c831f))) (q (q (w 0x44c02081c30206 0x355440c81f70462 0x1c00980a11236 0x10b42b085ef06c6) (w 0xcd44b783d5031e 0xf4c19183890026 0x105c2088015001a 0x32c0a58c0b192e)) (q (w 0x325c09340eb81a2 0x32c0a580eb1816 0x23944bd40cb81a2 0x3ae71b83d081a3) (w 0x32c22e800d05f6 0x1cc075414b80e6 0x5cc10f818a81d7 0x10427585dd0206)))) (q (q (q (w 0x289c1f5821d03b6 0x2314493842d07ce 0x2734462811300e6 0xd8c1e8891507a6) (w 0x1174009814b001a 0x32e06280418196 0x13ac48484a516b1 0x10403080cb082e)) (q (w 0x77c12987908197 0x28cc17d8a170aa2 0x4c00a85dd043a 0x10341f5804100c2) (w 0xd8c03989270196 0x10602080c312de 0x325a065c29b0521 0x8cc2b34103893e))) (q (q (w 0x5ce20a80f28297 0x62e19183810d9d 0x221a0c7c0730651 0x1cc493419180e6) (w 0x83e0398a1a83ef 0x2a1a129c0731179 0x1cc32a425580e6 0x64e039819284af)) (q (w 0x1c12142c0730989 0x1cc51f429f80e6 0xad603988fe8557 0x1da2192c0731771) (w 0x1cc548432780e6 0xe260398cd28653 0x34e21cac0731239 0x1cc6a443e780e6))))) (q (q (q (q (w 0x1056039884a8827 0x215220bc07310a1 0x1cc36b442980e6 0x446039811088bb) (w 0x28a201fc073007d 0x1cc696447580e6 0x127e0398ac68927 0xcf2252c0730de1)) (q (w 0x1cc6d0433d80e6 0xf9603983e4898b 0x33fa26fc0731225 0x1cc02944eb80e6) (w 0xd76039835c80a7 0x352037c07300dd 0x1cc50140d580e6 0x1ce039844c8a03))) (q (q (w 0x101a226c0ab10fd 0x27a420d808d0d82 0xdc40178333114a 0x1d8c16b408d88e6) (w 0x1b32203c2dd0602 0x2cc2ff450b8506 0x1046f0450d8fe6 0xc5c4ed44338866)) (q (w 0xc4c50a450f862a 0xc5c2ec4511862a 0xa940354515862a 0x143e35d850e8a2f) (w 0x19fa28dc05f0555 0xc5c188854d13fa 0x2202291c7f90ffa 0x73c440452583be)))) (q (q (q (w 0xc4c29287fb0a96 0x14963d68523062e 0x1496292850f0fb5 0x1fec293ca811001) (w 0x1ff42c689df062e 0xb7428b452d8626 0x77c4eb82d5043e 0x1f6c2c782330a5a)) (q (w 0x153428780450db6 0xc4429287f1078a 0x1eb418a83170626 0x1d72287c5610ce6) (w 0x1dec07680f51826 0xc54189851108aa 0x2ac650873c862b 0x14342ff877b0142))) (q (q (w 0xc543fa87450fe6 0x13e42b086931596 0x148c28780770fb6 0x1eb203bc27d0f5a) (w 0x148c28784f9161e 0xf140228076862b 0xc4c18883150fe2 0x149a03bc5610ce6)) (q (w 0x1dc3fd858d13be 0x1de3fe83170626 0x13e43fd88631501 0x1eb43fe88010a82) (w 0x1dc3e283170626 0xc46454858c80ef 0x150203bc0770a45 0xb8c6ea431389f2)))))) (q (q (q (q (q (w 0x10cc23b8252862b 0x14544004253868a 0x6ac1b1407780ee 0x344218bc3350357) (w 0x13e42b88187002e 0xc5c1cf8625068b 0x18ec12b43c589f2 0xd2458e450d862e)) (q (w 0xc5c27c850d0646 0x153c1918764862f 0xc5e28683c5062e 0x5021a4c1890b69) (w 0x4421e2c04b01fa 0x1ce677807305ee 0x143611481610d99 0x2aa2041c0830fd5))) (q (q (w 0xa4414b830b051a 0x1944301829b0c92 0x854022821f0282 0xa360d481df118a) (w 0x13b2148c4c309d9 0x2ebc0c9450f8712 0x14460ef80df1936 0xa2c6cf802f12d5)) (q (w 0x182c56c864717b2 0x57c3c7451580ee 0x148e0b186ea8a2f 0xa7e1a5833f053d) (w 0x215c3ea89810fd5 0x2fe42c98466867f 0x16fa292cb890696 0x1466299851906a2)))) (q (q (q (w 0x1154017859b1359 0x11ac3838d85088a 0x111603b83fb08da 0x5f40c1851f0f3d) (w 0x11407685108307 0x4fa28fcbd90c8e 0x27fa293c2870c0a 0x57c09f452d92fe)) (q (w 0xd8c550807301da 0xeec395876d0a52 0x12243ea834b02ba 0x28c407878b0e9a) (w 0x2fc06280130a5a 0xd2c41680a1001a 0x277c5674073853e 0x215c272858d14e6))) (q (q (w 0xdcc5fc84ef06c2 0xa7c4278489105a 0x119c1f98b8908d2 0xad20aec34b00e6) (w 0x1cc0ae880f1246 0x5762c1881a80e7 0xc2c18481b50d5d 0x1e2a1ddc6530be2)) (q (w 0x1bc06a4489814e 0x1fac24b835481ab 0x2f62296c4d70c92 0x1f2299c29510de) (w 0xfac19e807f00de 0x125c11f852680df 0x1dc34e45278fd6 0xe03b80028a77))))) (q (q (q (q (w 0x17922a7c0770bc5 0x1dc32e455780ee 0x167603b865e8aff 0x175a18dc0770635) (w 0x1dc2ed45b580ee 0x176603b8ab28baf 0x24622edc0770d2d 0x1dc54a45dd80ee)) (q (w 0x179603b868e8bc7 0x7522ffc0771135 0x1dc38641d580ee 0x183e03b8d788c0b) (w 0xefa308c0770c81 0x1dc08243bf80ee 0x185e03b862e820b 0x1bf2310c0771305))) (q (q (w 0x1dc44b462580ee 0x18de03b88e28c5f 0x240231cc07711b5 0x1dc44f463b80ee) (w 0x13603b804c8c83 0x1eca245c0770915 0x1dc2d4465580ee 0x196603b869e8b53)) (q (w 0x16922e8c0770ba1 0x1dc1bd45a580ee 0x74e03b81d286f7 0x1e9203bc0770119) (w 0x23620784a90a02 0x56c04680ed06e1 0x28420781b30eda 0x196c062878a8cb7)))) (q (q (q (w 0xd2c20b84fa8cb7 0x196c41f8467069a 0x99c244434d881e 0x1f541198363050e) (w 0x17ac2d087ed0b2e 0x11a427d854d09ca 0x5ac3b644898566 0x57c0b185f50f16)) (q (w 0xbcc302416b8e9a 0x139440d85ad0b56 0xa7c42488570d22 0x83c1c684690f46) (w 0x11f40b5874d0566 0xd34039848882d7 0x1ce0b5847d0e9a 0x5c3ea82b90c85))) (q (q (w 0x1cc23282191192 0x8240b2876c82d7 0x13b41c48a0d0e56 0xd1c079416582aa) (w 0x1184205816b02ca 0x1ce1a6807308ca 0x341b1881905f5 0x596039834d002a)) (q (w 0x116427280d9098d 0x283206cc0a108d2 0x59407981550a1e 0x21e440d40f3869a) (w 0x102c079813f02cb 0x131c2f7823315ba 0x2841b080d90ac2 0x99c3c587d500e6))))))))) (q (q (q (q (q (q (q (q (w 0x9d2039c3a106c6 0x5cc64b40d98262 0x2760c6809c81e7 0x1d3a0b5c26708f5) (w 0x3bc3344173835a 0xc241148b34831b 0x14d432982098c9e 0x2cc35c864684cf)) (q (w 0x1f4c4c087e884eb 0x103c254429f90a6 0xe360288362869b 0x58424f850f0e5d) (w 0x145c3a8847d0746 0xc8c18e878f02aa 0x2641a0818e8647 0x5541d1886b1526))) (q (q (w 0x145c3a881910f1e 0x58439743238646 0xe8c148841088b3 0x5540b0872f0712) (w 0x7c397447b84aa 0x55423d83b702c2 0x1aa191c3230f1e 0x252416e81f90072)) (q (w 0x4bc14d81c900da 0x39407184ed04ee 0x264264843901aa 0x9543c781550746) (w 0x1b63c784590646 0xd62072c4590f1d 0x374c4b385610f82 0x104c23086ad0002)))) (q (q (q (w 0x3cc37f82bb1292 0xcf40e184c51026 0x47c03c8081008a 0x3a406a8831095e) (w 0xa4427680e300ce 0x3941c4802b0746 0x9543c78155031e 0x3564f183628103)) (q (w 0x1d42036c06d0101 0x1b63c7806d02be 0xd8a040c31119f9 0x16c1b140e583be) (w 0x47e63e836281e7 0x20b2097c3731025 0x215c3f5878b0402 0xb94286871a8393))) (q (q (w 0xc246dc85690392 0x15842f784d70c92 0x1c6c30c87128393 0x72450683db0e5e) (w 0x245c2b08673128e 0x143439341f98ab2 0x251c5068a55105e 0x19cc00081c903f2)) (q (w 0x8741b141f98ac2 0xbcc15885de8403 0x1924496864f0d9a 0xc741c2431189ae) (w 0x23dc49e86ad0a7a 0x136410a84fd0a52 0x440d38c1703be 0xc5a18ec05f001a))))) (q (q (q (q (w 0xc74466432382e6 0x21ac0fc4385801a 0x203a0fcc5bd0796 0x7242b4871d0a1a) (w 0xa6414d823303f2 0xc7419183851a1e 0x340088045034e 0x72602f805b00a2)) (q (w 0x1c6c0418d95022d 0x2a43a840838fba 0x1754409872f10ae 0xaf464981cf0106) (w 0x1b32041c29b0002 0x2a60ed8215043e 0x64c38180830ad1 0x8cc14d81a70152))) (q (q (w 0xf5444183c08107 0xdb41c0825509da 0x64c0ed82150d5a 0xf2c0a787030986) (w 0x93404181550b7a 0x69c4708d0f0532 0x16c028800d008a 0x226202fc1c900be)) (q (w 0x20e18482c90536 0x340d3874f00bd 0x3b4146856880bf 0x53c43e82d909fa) (w 0x324c0c984a503fe 0x285c26c805b0536 0x77c10a80510392 0x16e68781a700be)))) (q (q (q (w 0x86c14b81c30325 0xa5c0d38c99194e 0x17e0d3805b118a 0x1e9c09f82af0ca9) (w 0xb843c787511086 0x193c36689570b86 0x135c29a86490c16 0x30c050821b043e)) (q (w 0x16c462805f017a 0x6842ea40a9834e 0x57c39d875111de 0x12da0d0c4d70c92) (w 0x135c32481a11356 0x87c10e81cf0152 0x17c05e80c30436 0x16e0d3805b118a))) (q (q (w 0x168406d405f86c6 0x9a2054c889131e 0xab42d780910472 0x175c18d860d05be) (w 0xb22048c1990c36 0xdc201ac2c7006a 0x206dc63d0502 0x149c48380a1056a)) (q (w 0x68624b87eb047e 0x72617481ef0ba5 0x177a0edc2a90e7d 0x13e441041df8b6a) (w 0x8e6119857683f3 0x20da134c4af0dcd 0x27642b0428d8aba 0x265c48542af8666)))))) (q (q (q (q (q (w 0x244462242c78e9a 0x279c47e82948593 0xc6e5eb859c85d3 0x198c14181650281) (w 0x5962b085ef0a16 0x17bc1e2801d0cb1 0x175c05a42838ac2 0xc761e28701016b)) (q (w 0xd8a191c5a312b1 0x9ac2cc405580aa 0x22c41b1426b84ee 0xc8e19187ee84ef) (w 0x13a1c2c2a90d09 0x11821e0c635096a 0x9a02bc0571bd2 0x120a013c47f017e))) (q (q (w 0x8541b14285850a 0x3cc0aa81508827 0x3cc0a84439818a 0x1f7a062c0c508b3) (w 0x337c50488e1082e 0x124c20784390052 0x11ee21c80290f4a 0x130c23a832109a9)) (q (w 0xe3403c44758872 0x11fe2de820f007a 0x11d4276847d09aa 0x2172241c43902aa) (w 0xc8a095c03d0256 0x1c3a7803b059a 0x73c09580ed0216 0x2741178193043a)))) (q (q (q (w 0x840048005151e 0x13542de803d0906 0x11f40d18477041e 0x10e40aa84ed08d2) (w 0x1e20d1c47508f6 0xc8424f40798432 0x1e2166c15509da 0x16f4276849f0046)) (q (w 0x1e621c8155059a 0xdac442842f06b9 0x132424f83410046 0x10e40aa85bd09da) (w 0x49401340238346 0x1e401184ed093e 0x7c02b402382aa 0x8c26a814f017e))) (q (q (w 0x11f4011c43902aa 0x55423f8022804f 0x1e621c802709aa 0x23141c5856d075d) (w 0x8bc0c9812b0226 0x240028a8f013a 0xf44c480790042 0x16f423b820f0926)) (q (w 0x68c011802709aa 0x16f2010c43902aa 0x1c005843910d6 0x8c50c83888047) (w 0x1e010800b000e 0x19cc1de815f0759 0x13f41958b1d0ac2 0xf5421c8b8908ca))))) (q (q (q (q (w 0x21043c540238042 0x135c372815f004f 0xd8a03cc4ff147a 0x14a455f809d99de) (w 0x2aac03c855309fa 0x8c06480150026 0x1024205842d040a 0x11dc4018add0432)) (q (w 0xe241f683eb093e 0x13542de80f107de 0x4e010843902aa 0x86c10e81c30989) (w 0x5c011c3630043 0x19c074886b0432 0x1c0aa847d017e 0x333c1b140078026))) (q (q (w 0x1e611683628027 0x23a41b141138326 0x4ae1d1878e824b 0x68e2fd830105d5) (w 0x70e6bb81610e51 0x27e419c804108bd 0xd8a102c4ed093e 0xd7c2e040df81be)) (q (w 0x2cd40b088e4841f 0x1a603483628437 0x876232832908cd 0x1c0aa83b70821) (w 0x75e2a781d6845b 0xd8a117cc9b06c5 0x4441b141d983b2 0xb3660383628223)))) (q (q (q (w 0xd8a180c1a906c5 0xbb41b143219482 0x1dd4437851e85db 0x14441b1432386c6) (w 0xd060ce83628653 0x330c2ab8d0506ad 0xd760ca828886af 0x18721afcd1706c5)) (q (w 0xbfc14e436b8a9e 0x6960d28e02853b 0x1e3c3c483fb0a39 0xebe3bf896d0f02) (w 0x19242e1829d1659 0xa762ac891709ae 0x20c43ec8beb0fdd 0x1f2c4f58758876f))) (q (q (w 0x9a427643bd8036 0x2ddc4f484690266 0xfec2b08acb02aa 0xfb624f84ec84d3) (w 0x138c174801b0eb1 0x191c449440985ca 0x10be0108c44885b 0xdc221cc22b12c5)) (q (w 0x2cc130445f8166 0x119e30a81b684c3 0x10ba23ac5570d51 0x148a164c1a90592) (w 0x114164442f8566 0x17bc1b881410142 0x1f344d342c98ac2 0x11ee17282e888ef))))))) (q (q (q (q (q (q (w 0x256c23fc2c906c5 0x1f1c4c088128907 0x126c3f744898fba 0x1a041e8449392f2) (w 0x230417088d4894b 0x7c62da854f03e2 0x131c023825d0c2d 0x97640d847306e2)) (q (w 0x131650e84f917e5 0x13261b180ff0591 0x12c271c2270c6d 0x162c27781a48a17) (w 0x3e413e828306c6 0x1b1449f428388fe 0xa0c0508363034a 0x26d43f785a3125a))) (q (q (w 0x1f7429a85590ca6 0xdc2141c4c90f2a 0x184419b80d30922 0x14dc2bc85750a76) (w 0x17040c285df0cca 0x168c1778b330726 0x1b941e287ef0926 0x17bc3398223044e)) (q (w 0x158432184d71036 0x1f743e189790fd6 0x215a069c7e30f2a 0x34c07f87d508f6) (w 0x190a19bc5130506 0x1f643d3884309c6 0x1f62248c2e105ca 0x12442fd80430782)))) (q (q (q (w 0x3fc19b88dd0096 0xcde289828301a6 0xcdc3e3847b1025 0x144c14180d301fe) (w 0x1b74172883081a7 0x14d432987e10507 0x1f2c4c08830866f 0x14d432983370783)) (q (w 0x18a2069c0d30fc2 0xa6c0d48bc1142e 0x1fac38d850d06c6 0x13fc2a8895c88f7) (w 0xd8c0fe81a500b2 0x11ee069847b0923 0x194c14144c98992 0xa0e23d84c90a6a))) (q (q (w 0x68423dc04511b9 0x34c3ea87eb06c2 0xda434341a18506 0x41fd80b308a6) (w 0x1641e882530656 0xd8c286871b07d6 0xa0c0d087c312f2 0x10c3ac44c981a6)) (q (w 0xb8c129800117d6 0x2374133860b008a 0x10243ec44e38a6a 0x419583fb04ea) (w 0xd8c02c825311ce 0x68426480ff09c6 0x20b20d0c28301a6 0x22dc41842758a1a))))) (q (q (q (q (w 0x1c8402c82531752 0x1f2c152836304ea 0x34c14181a10fc2 0x173c1cf8b4a81a7) (w 0x19a437a84ef039e 0x13ca0d0c4d70bfa 0x17f419683c308ea 0x182c5658693025a)) (q (w 0x1f7429a85610fde 0x16d213ac3fb0f2a 0x90c0a286950066 0x11242c780a1097a) (w 0x69427789910bfa 0xe446ce85350c16 0xfec2b0869308aa 0x26d41b180ff0dce))) (q (q (w 0x9d4019c15b0ab2 0x144c06980070002 0xadc131858a8507 0xd8c0d286e309de) (w 0x15644da88310b46 0x4c414188170e86 0x68a131c0d302be 0x4059827501fe)) (q (w 0xa9417541a3800e 0x2cc0d187e104eb 0x428982630076 0x20d1c0d3000e) (w 0x1c6a019c0070066 0x5840d180330922 0x282c037403381a6 0xa0e38d873b04c7)))) (q (q (q (w 0x86c6bf899d084d 0xec11f80070002 0x11a419d83ec856f 0xfac02c84a507a2) (w 0xa0c07f8363056e 0xcc01d80b30586 0x40aa813107f6 0x1c0af815b02c2)) (q (w 0xce0d183b101a6 0xe9c40b82630e85 0x5540af81a30066 0x2019c13101a6) (w 0x7402280b304a6 0x194c19f40d391ba 0x68e24b847f0a6a 0xc4215bc31306c5))) (q (q (w 0x13d4354861317ae 0xdcc3f78a81125a 0x1d6c07f87e30fd2 0x14d4329851308fe) (w 0x156435e8483062e 0xcdc01981a30262 0x17841b581b68587 0xdcc11182271022)) (q (w 0x25e43f48643052a 0x2b6432987e30f86 0x1d6c29a860b078a 0x1f620dbc5590d7a) (w 0x13d420283a50166 0x10742ab86a90cfa 0xdcc4468cdd1022 0x6dc07f801d053e)))))) (q (q (q (q (q (w 0x182c32983c50eb6 0x1af42b086930a6a 0xf043f041b78ab2 0xc4616185350ca6) (w 0x194c18881b70911 0x68c18b82c30a6a 0x13120d1c0330a26 0xb0e0d181b78066)) (q (w 0x13e40d18b0f06c5 0x178445a43118066 0xdb412988110002 0x89c38d81fd00b2) (w 0x14341b18ad90446 0x1fac29a86431036 0x1f8c3ca87c312f2 0x7f616181a30066))) (q (q (w 0x18ba129c47b04a5 0x1d6400e82e3015e 0x1f343c9801b0fa6 0x3fc15282ad0562) (w 0x740698272803b 0xc440fe82530002 0xad200ec2c30346 0x2845d4872100b2)) (q (w 0xa943b7850d06c6 0x743f0882d0f96 0xd8a00ec1a30586 0x151427780d38a82) (w 0x15641b9855d0d7a 0x1fac18b87e90fde 0x19a20d1c0330fba 0x1f0417280450d62)))) (q (q (q (w 0xdcc446885706c6 0x1c000880f109e 0x7f62b0869301fe 0x1d2c4298a210c31) (w 0x94e29a85f102be 0x2eac334876110d1 0xf2c21282e5074a 0x1af429a865301fe)) (q (w 0x26fa139c1310ab2 0x9cc028c0510352 0xadc0fe851304a6 0xd8c00e80330346) (w 0x48609083628347 0x20c42ac855d0d7a 0x20b440b83171056 0x7401981310346))) (q (q (w 0x7f601983168347 0x1fbc54084ef0acd 0x1fa426383730466 0x2cc3ee89790fd6) (w 0x156435e80010076 0x740d181fd000e 0x14b442b42538066 0xec05983611b3e)) (q (w 0x1c29a8ad90002 0x65415c8da884e7 0x1c00082a51b3e 0x23cc21f834e856b) (w 0x155c1f9841d0c82 0x210c0a4804b111a 0x158434981311026 0x19a410f82168293))))) (q (q (q (q (w 0x194c0a482e511de 0xd8c02280ff0a6a 0x604119823d032a 0xad415284c71b3e) (w 0x3fc37b804504e6 0xec059803304a6 0x14d456c86530002 0x740d181fd000e)) (q (w 0x2edc0e784348293 0xd8c10f8223042a 0xb944778bab10d2 0xa946cf8831032a) (w 0x52441587e1105a 0x7f429a865315b2 0x428981a30076 0x18ea0a4c01d000e))) (q (q (w 0x5220d1c46d08d6 0x16403741b7836e 0x1cba02cc71b0e76 0x86c07f8d9f06aa) (w 0x2cc0b08131102e 0x2b6432980010076 0x2f8a0fec0070a6a 0x55402c81fd07d6)) (q (w 0x57c0b081310052 0xcc00e8149036e 0x190c3ec401d86c6 0xa7440940338b86) (w 0xd8a02cc8070f8e 0x6941b1414983f6 0x142a0dbc4ef034b 0x2cc45b41fb8446)))) (q (q (q (w 0xe0c57d836283fb 0x258431a87ee842b 0xe2210bc4af0986 0x13b427984030832) (w 0x1c6c1bc86a90cfa 0x1b6c177896117ae 0x1b3428685a308d2 0x1fbc249854d1036)) (q (w 0x1fac3e18979042e 0x121c3f187950fba 0x144c29f805f003a 0x12c37742178876) (w 0x89c15685ef1262 0xd4c2b086690446 0xba43e687d50066 0x8f6027896101de))) (q (q (w 0x284269834b10d5 0x8f402182a505d6 0x17c10b80590a7e 0x90431040598a7e) (w 0x11cc2638115042f 0x25e40598a2f06e2 0x121c3ca87dd0f86 0x10c059827484a7)) (q (w 0x7f4409423d847a 0x94c11e87c7199a 0x14fc02f80590002 0x40c12b4059803a) (w 0x40e27c84bf132a 0x34441a2818703c1 0x2f3c1c081ad066a 0x740c3c31309f2)))))))) (q (q (q (q (q (q (w 0x10340fc41ad80b2 0xda423485c883c3 0x206c4b0837909da 0x25e408b871b0712) (w 0x45e3ee87eb0f86 0x25cc3ac80ef06e1 0xa943b741fd92c2 0x45c0fe801b047b)) (q (w 0x78412b83f30206 0x13e43a2800104c2 0x85400e8059035a 0x2f40b94059803a) (w 0x183a081c73b017b 0x162c22481178476 0x1b6c26b86e50b46 0x2eac2e781b70a9a))) (q (q (w 0x18d426b86490dea 0x1d3439a82e50b46 0x1c0af80010ea2 0x57c08180bd00b2) (w 0xbac38d40bd80b2 0xdea081c03b0436 0xf540bc8401167e 0x1b2c37285eb0b46)) (q (w 0x153412087ef09da 0x1cec263825509ae 0x1e543ee87eb12f2 0x57c0aa853f090e) (w 0x401d80b30e5a 0x13c26180bd000e 0x4c402c801d02b6 0x6b655582ea82e7)))) (q (q (q (w 0x7c5088cfb01c5 0xfbc1c480990396 0x6b4261825509da 0xec059810302e6) (w 0x5840008155017a 0x1cb4098815b009e 0x85400e8059000e 0x30946cf4099803a)) (q (w 0x15344f485eb0656 0x98401d84f90436 0x7e41f980070002 0x740988059030e) (w 0xe042b540bd8132 0xe2427683271482 0x5540c381e1017a 0x1640ad804f0986))) (q (q (w 0x16604c84f9003a 0x258432786d51035 0x2cc26e80008133 0xb8c06d8220817b) (w 0x38e26b864901de 0x8f2081c05106c5 0x89c09d41738166 0x61e03582230277)) (q (w 0x6920d6c5ff06e1 0xfa0dbc05909fe 0xfe25f84c10a02 0x192426189610db9) (w 0x28423941cb89ae 0x26fc2c98045127e 0xb242a080ed0952 0x1640e583630352))))) (q (q (q (q (w 0x6120d4c01d036e 0x16b425d81d10cd6 0xa8c21a8b8b0846 0x13bc1728bab10d2) (w 0x70c38d87150e46 0x1442a08a0d0e5e 0x19240148115090e 0xd8c2ac86bd09ae)) (q (w 0x740d481b702c2 0x1f72028c0590262 0x11cc1b88795042e 0x6a608a82eb098e) (w 0x6de14a845b0fb1 0x2f40d441c392c2 0x70c02182a506c6 0x135c324833f053e))) (q (q (w 0x16400e848709fe 0xbcc09d404380a2 0x190c14a8877125a 0x1e543e189790fde) (w 0xcfc02185130fc6 0x2f602884d70c92 0x1e4c12d80870c5d 0x38c18a849d0f9a)) (q (w 0x193c41181b501de 0x15842f789611036 0x20fa09dc5350be2 0x405084d308fa) (w 0x6c15281730ede 0x192414f80bd0276 0x16400e804309ae 0x13d447d404380a2)))) (q (q (q (w 0x6b407686a90956 0x117442d40bd86e2 0x6c09d87d282e7 0x6a602880590f86) (w 0x44bc83690a69 0x6a427f80430382 0x2cc11e805900a2 0x13fc0e080010352)) (q (w 0x5ca0d6c0590086 0x13201fc433007e 0x974263802f0116 0xec43ca847306e2) (w 0x2cc152876f0166 0x6b40d4803f0002 0x2eb2017c043003a 0x5e40ca836318ca))) (q (q (w 0x13fc000854d0bd6 0x4c4003803b054a 0xfe02c802f00a2 0x1c6c021c55d0241) (w 0x4863f487eb0fde 0x1cbc39182e5030d 0xd2429e4173941a 0xcac1f985290b32)) (q (w 0x11a413d867b14ba 0x8d40b983890522 0x8cc6cf81950242 0x2b2c2f586bd0302) (w 0x15842a68559098e 0x58405985130126 0x4c401484c3054a 0x1c000803b007e)))))) (q (q (q (q (w 0x14400e802f02aa 0xd9200ec27700b2 0xb8c0c6402f8a8e 0x14610f864e807f) (w 0x3fc1df88250bbd 0x4860f182968127 0xcac4b481950cc6 0x1142a689fd043a)) (q (w 0x2de05b836282e7 0xe5a0c6cd270001 0xbfc66b858103ea 0x6a629782ad0562) (w 0x7a4018824303ad 0xfc377831502fe 0x14d42f885610bde 0x198c1df8140807f))) (q (q (w 0x177c02d87d918b6 0x6a4366822706c6 0x135c36582df05c2 0x15342f585610bde) (w 0x1e9c421884d0fde 0x1f6202dc53f10ae 0x192402d829500be 0x345202dc01d09ae)) (q (w 0x1e9c42182a50562 0x6a63f782e105be 0x6b61c7855f0af5 0x2f5c21083510b39) (w 0x6a436686791a82 0x1fbc26b86e505be 0x19fc46987a71086 0x27f4426885309e2)))) (q (w 0x34520d4c8570a9a 0xa5415682b10446 0x6b40d4881b0c9e 0x16c42984f111a6) (w 0x210c3d388571a26 0x1b2c4fe86bd109a 0x135c2a685590c92 0x5b803a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1753174),(1,220454363217930),(3,1761313),(9,11812544657),(13,12215099446),(14,15503671327),(16,833264898855452814),(17,101716906524814),(18,824251651280019604),(19,13872987458213014601758),(20,86871888511009),(22,127008022847647),(23,579425459663894030720105799722),(25,100059517943840),(26,1414163272303001611),(28,11409670193),(29,12214255649),(31,34760528289403533395222557),(32,14161666199),(33,13356483120602620502123),(38,2877845207782699163658),(39,1277980),(40,11878760480),(41,113810192146577),(42,10671497359),(43,65289927079803383096459400),(44,129208119935007),(45,837737708129615903),(46,117661637238967),(47,1925303),(51,7969808679346279465096),(52,842260001467932702),(53,4026990640),(54,918821195469520929),(55,7637672708778065272974),(56,103916265455784),(57,118210050277488),(59,2312449737668424247267662166745110),(60,11879653521),(61,1035907085977788447),(64,517972787999858726),(65,6491148554827686996450446789574682),(70,120410952908914),(72,567607604915714079582152475620136865513482),(73,539759690702924679678257258523),(74,10183021592041931055122),(75,83016886444082),(76,1040433780786167840),(77,65289853400927223210492040),(78,15637749902),(79,85772108693537),(81,287),(82,837755302798901281),(84,7627032830268414454350940281167951),(90,25993897523210070901538826),(91,118209983733875),(93,7932991746888389877783),(94,33068927924691641815554673181344173220579846119446),(98,14429716639),(101,100617260679225),(103,129758144512187),(104,113647513365791050201702430),(105,15503999159),(106,12684992654),(107,120407060594763),(108,981886983817388059),(109,18136064266755552825303066),(110,100065759068192),(111,129205167005838),(113,265742616732360733),(114,15772115115),(117,8080642294217038151822),(120,14429650968),(121,1302671),(128,118211594150041),(129,1053969318881452177),(130,27202970916779489044348938),(136,846779545558401138),(137,98967926177937),(139,4192710257783356315633542138957808560582754338),(143,10738720921),(144,824250001340629024),(145,14429904953),(146,10671538321),(147,990910679170097297),(149,86871888592929),(150,37783175096029308653264927),(151,927809700140638283),(155,4612203994514123972650),(157,56221765929543456602193951),(159,1288047087694594070),(160,1288047087694594062),(161,1288047087694561294),(162,1288046537603203086),(163,14698143901),(164,102266863558771),(165,1017933376915390515),(166,11812462737),(167,86871888756769),(171,10551785325185745502233),(172,579410950266383153657041829919),(174,837755300114530336),(178,56523849355593576647745559),(181,8523238035251434610803),(183,87421443293329),(185,532376785556062508317535371279),(188,767579045237236939775961128998),(193,1612415116274950179),(194,14905419600110310195234),(195,279805280176515176680525193250),(197,8670960626972396986483),(198,828762948696744022),(199,14228750536),(200,119311441690777),(201,12081004712),(204,161631833489447),(205,161635054714919),(207,96768768680078),(208,319901650547053193038266141966711441023002),(209,30226429402668552705114128),(210,1040455771220271219),(213,1892519),(214,111234531356220838533414989),(215,111228776282838557011009590),(217,120410617634973),(219,96720780701989250988998688),(220,2312474499490306897213025306345490),(221,819741997626818590),(222,127006882013353),(227,7708211984171665776226566818062434),(228,114859537981668596111482906),(230,1908873),(233,7707625169157763174274161736908828),(234,261232970529128458),(236,12550774955),(237,927825091356991543),(238,9529860139),(239,30225064149929771279728650),(247,1414190210337841178),(248,792311850465002682343258988554),(251,14228791503),(253,18777373877034661764100611849614254095),(256,11409866894),(258,7969961828125513089181),(259,4462667441652123926058495919726737),(260,11806735941478715457568),(261,931000430673260010152024014902),(262,109415424415380112696762410),(263,940948080690412004972549341240),(265,96218677321873),(268,14497276047),(269,819742003264167969),(270,968387732626915470),(274,450647957179610338971116322833),(278,8043730759781446647841),(279,102815948292238),(283,111229809129352856005836879),(284,1032479775902142136430881038362),(290,563013732679901243),(291,282280554095039643588122443794),(292,11289920815357093109778),(294,100617462112370),(295,102816485367922),(296,102816619585650),(298,14564294809),(303,639544136395268122),(305,932333094333259921),(306,68723436617760),(307,819734304602423328),(308,62868385780973069826007071),(309,115461137539186),(310,11806970149549589790752),(311,12483739702),(312,963870386419859479),(315,1892559),(319,10671571089),(321,62568774074514735678816272),(322,71032472544650382047158386),(326,4612194984015260409898),(327,1666451723256750181),(328,986407079609893021),(330,175925887426592),(334,37783175091530654948974624),(335,11806970151753713795104),(339,14429937823),(341,118211392749710),(343,463918595677175822),(348,11141234737),(354,7505387856700126030729720984199195),(355,103371644007149794470060087),(357,940939013525403961419945697309),(358,129205234262170),(360,851283145722814619),(371,13893034160),(374,175933269409824),(376,34155069322960886986653713),(381,1053962173465280654),(384,15503646887),(385,102816619552927),(391,12215115830),(396,1053929182612791326),(397,279804675123381625397363220514),(398,389298149470488493894053819065873750753298),(400,1892578),(401,71031291376486988984352799),(402,986402131404865678),(404,129205166882958),(406,856757880895007686586643243027),(407,127558852731055),(414,113811332997265),(415,1441254147554672672),(416,12282306727),(417,321),(422,990912328974418034),(423,481935193277063238),(427,267897818497450872452845131512372643123698294908403722),(428,50583642456090),(429,124259512541298),(430,1396207697464320022),(431,12349530271),(432,12214730809),(433,174),(434,70730646877534465519370282),(435,711647914283884559),(440,17594266632214),(450,508963388647727129),(452,14228791441),(454,1187983),(457,563013732679770189),(458,121510733422799),(462,121504424419388),(464,12550856816),(465,85770228736031),(468,684626315781218328),(469,1017933926738837618),(470,8634058098081557733406),(471,579421832738645061460455710750),(473,508954591950872609),(474,13577312604388730839117),(475,708167595791415033260014829599),(477,8782565638935489725668479102959648),(478,856720400357830003531671060511),(479,1751932692922097691),(482,10551947481160811274251),(483,127005405601937),(484,111228038241921779687350330),(485,927828394321231905),(486,986406528108871734),(494,7600878292668978028559),(496,277331515939561726010775109666),(497,1558296054712582170),(498,116562259992721),(499,842273747646120104),(500,109412145684622),(504,10671570977),(508,563012079787958289),(511,284756435391235138336973930506),(512,113652604369893078814294049),(514,12470512451469814947858),(515,767579347320991775760293568543),(517,118211795902578),(518,120410819158130),(519,120410953375858),(521,11812552870),(522,986406526230118514),(523,129207314866290),(531,111833681743350910123655184),(532,968388832742522994),(533,124259109585010),(534,470998320466051795553780915749505871372314),(535,175925820104729),(536,10552501410720838311962),(540,129204361732241),(542,1396172513025007638),(545,2213861508018545573910),(546,471006293420127573605149673973784644960274),(547,1053921485226065969),(549,8523287577596651708530),(550,1396163716931960857),(551,1540279456911376406),(552,1540279456911474710),(553,1540278906820018198),(554,1558295504352788506),(555,896306371617738378730550288463),(556,10738720918),(557,563013182924087356),(559,391843406298734618),(563,51509653890049997393332488773183012898),(568,927825092095434830),(569,17594266599438),(571,450642212826580781818586660874),(572,968391028141899890),(576,108207347285611608764243998),(578,1441251946517626912),(580,11806844050964147191840),(581,517290344743221007295900143432810837254178),(583,819738702582046743),(587,981886980864598043),(588,343),(589,68727194976312),(591,14832697501),(592,86446239720618525666967639),(598,986405979695562867),(603,11806753963569981030430),(604,62129386946608),(611,30790016974870),(613,127005338452127),(614,13356496664934795034666),(615,70730646931632084994351118),(616,103371201042077302919839766),(617,83566574952471),(618,86871888822305),(619,413),(620,102816619290738),(621,124258908258418),(623,129206845038734),(624,522480784801194034),(626,7785349176),(628,7343088965789655503642497999257626),(629,1058466322848104590),(633,194620672491619),(635,194621209395299),(636,129208120270962),(637,15705358563),(638,15436898419),(639,15705333875),(640,121510733488343),(642,563013732679909480),(650,8782565635006407006921444039057430),(652,13873563895874768879689),(653,118211392954518),(656,1657386792259280913),(658,1040449723436286066),(661,1010262439420710375717817466898),(664,8634062632476034154611),(665,3210003715041821712398),(666,432),(669,1824012830639841356),(670,15638003880),(677,58830449360938),(678,420),(683,224852409729034),(684,416),(688,428),(691,1017933376915914866),(692,711647909720096798),(695,100616052662417),(696,15906472108),(697,70729761325728686972256298),(703,1824012830304206920),(705,102265051283517),(707,981904030208155763),(710,424),(712,3948067152569081397327),(713,124808731189362),(714,134155586912370),(715,134155586650226),(717,1504253408134668358),(718,1837523629186318408),(719,819742003263963166),(722,63145794518837056021495683662442004514),(724,170160293181962034983775773326484263157778),(728,113652751979875015265288244),(729,517972787932479526),(730,213857293451274),(732,940945655644488539370343047216),(733,14698537165),(734,86871620321313),(737,68723436552224),(741,108203104115611853010952271),(742,128658296356969),(744,4237642536536581430711771057562229464468193314),(747,216056316706826),(748,7708107968795878682004256100679714),(749,30226576990133590396829724),(750,309519165997517732022256468002),(751,14315123789751604543522),(752,2312442301262406305528384630046738),(753,1824007879146070043),(754,37783248910037095853391906),(755,15089887040847405711394),(756,467996951341241270804879163528),(757,3449143),(758,563012083009781840),(759,3514655),(760,3547451),(761,170435509936178),(762,83572548304929),(763,927827290380279867),(766,563013181917323351),(769,3383583),(771,63779392733266),(772,63779258556504),(773,3547423),(774,14499591230488700059682),(775,62476251390327747775676329709611057186),(776,14351814606019314769930),(779,4206118886174890352650),(780,11585118278274758623263),(783,15638143153),(785,13208904686951492796474),(786,37783101277528365172482082),(787,7505070978810781986970028349177906),(789,124259042738290),(792,3285347),(793,3383607),(794,68727195009084),(796,247611886318976968973818789919),(797,30226244908204568443682832),(798,32989308665882),(799,53801811172330366824841242),(800,15053052125886106181711),(801,3691380768),(802,10738720922),(803,10551929453568162258970),(805,4612194984014454849553),(806,563012083009585200),(807,4026925088),(808,2066251526631850197006),(809,3547457),(811,517972787932512298),(817,3288653839),(819,13724936101522781741108),(820,32989308600346),(823,842274297670320242),(824,355801964828868625),(825,3514703),(827,113644783112542010357768220),(829,396364600662482975),(831,1612350795918622790),(834,62129319903288),(837,846820508149126327687409426454),(840,6980042808),(841,3514715),(844,846820507706404471567714803734),(850,113652604369893079082917949),(853,13577366650333038239821),(854,129206173704365),(857,7505070978810781734718419558088734),(858,11812520078),(862,3416427),(863,986407080079966322),(867,119861197004915),(868,777500097263769101223275757627),(870,3758489632),(876,86869271273502),(877,3449203),(878,1441278886632980512),(883,517964540790104090),(886,1504317188130594886),(891,17044175241230),(892,12765664862997775466522),(893,13892837519),(899,247615514018881117783834509330),(901,8375664079363223412878),(907,129205166981262),(923,8670987648570161225843),(928,103367400792108542871592982),(930,8338914727845095194738),(935,837770147146154099),(938,1396163716932059167),(941,1630431714076123171),(951,2176968032515577339926),(966,79172689879056),(968,124256894992498),(976,4612167953621134778447),(978,120411020517490),(981,1540278906819698713),(983,1657386792527716369),(986,62126098219025),(988,708167595791306962264604205088),(989,8338910223695779127410),(990,70730646661362233630933022),(996,63779392602162),(1007,128655344058510),(1032,409868250168680467),(1034,7261682063566961941832633420562511),(1035,981871589849776161),(1036,129205167054999),(1037,4026990624),(1038,1441281085924638752),(1041,100066027577372),(1051,486447589735653418),(1055,986407080079573106),(1068,124257364795506),(1071,129205167079578),(1072,196819561537571),(1074,1053962173465305230),(1075,842273747041992818),(1076,563013732679901244),(1077,118210788794518),(1078,3383655),(1081,247615514129579597174357114890),(1082,6936818044912748806259),(1086,129207784399023),(1092,1693417239149863000),(1093,8486484160886587252763),(1094,104576031409769848825667615),(1095,7018293144695921463842028973703194),(1100,828762947891413043),(1104,846779546565034098),(1105,33853022344527157685223464),(1106,463919145969901590),(1107,61057653792546199937327158),(1108,3481959),(1109,837753099548024890),(1113,100616052662414),(1114,11437373169657520209951),(1116,842273197286178931),(1117,8634062633025789968498),(1120,175924612169745),(1121,129758144512043),(1123,13892976806),(1124,109413957820530),(1125,101167352111254),(1127,124259244064882),(1128,12618523262569463603279),(1129,13208386732862775025702),(1132,101167352135703),(1134,409860003831472142),(1135,213861857034279),(1136,120410952818802),(1138,100066161795102),(1139,113812742217870),(1141,170427993702438),(1142,8670811983992618975386),(1143,1441220604195176496),(1144,13577857567431432994846),(1154,100066363957305),(1155,26296202859679909463449626),(1157,1540278906014588953),(1163,3416379),(1165,11812593815),(1168,55617339480852335115362330),(1169,1695887),(1170,30790016974886),(1173,1499303),(1174,175930249486368),(1176,32040223802813787805122570),(1181,108207347321666798088405022),(1184,3416445),(1185,932341891634380959),(1188,98967590600828),(1189,986391133402873998),(1190,1062978718233223343),(1194,4169428079254035374094),(1195,102264782405689),(1197,8043708259925788049435),(1199,8486484121853924925523),(1200,12483526717),(1202,1035930179346415677),(1203,1053962167894270027),(1204,1612350795918393382),(1207,13960339607),(1208,116560246309013),(1210,8486340030308973068315),(1211,3481969),(1212,102266795671609),(1213,113647513257681569198833694),(1216,1441220604195168288),(1218,86871082672158),(1219,62126433763345),(1221,12416630957),(1222,1053962723422486682),(1223,12618036865563303231567),(1225,1058455326389821582),(1227,1035941171509780551),(1228,8486322015906839584791),(1231,188573224206392),(1232,102816753819802),(1233,846820507706706249576388157522),(1234,7870515857365382719099762496520224),(1236,6368939089060312379133258705018920),(1239,968374537144442910),(1240,968374535332282392),(1241,8043618185727237677083),(1242,3416435),(1246,1666400589322010674),(1247,1053944579131490446),(1249,50031738830877),(1251,4243215057748501389391),(1253,8006805749185011523600),(1255,8634112154473641828406),(1256,1053962173465026702),(1257,1693415589211209784),(1258,896331460222980056011221336171),(1263,3481963),(1264,1058448728514674833),(1266,96218677321870),(1268,47834259308566),(1270,113257550340174),(1272,14020088508102268911676),(1273,114363102445727),(1277,13577366650333239574576),(1278,3449191),(1282,129207314825421),(1283,968389380955103382),(1285,13892722831),(1286,86871083188257),(1287,990905730965176473),(1289,118211594494102),(1291,12148154512),(1294,128656753508535),(1297,12416557208),(1298,1035890044017926246),(1301,1693417237404647449),(1302,121506706440334),(1308,12349530262),(1322,12322888959833724805134),(1324,1053941280395296874),(1341,1441220603993653277),(1343,100617260679191),(1356,120410483581133),(1365,12215058489),(1372,101167351095319),(1381,3514711),(1388,3547447),(1393,13960339658),(1397,104576695564619044209549341),(1402,12349530290),(1418,113810192195737),(1427,10551893412126692425745),(1430,1441220604195176480),(1434,100065222270992),(1437,30225285546889652440727562),(1439,127000640020519),(1449,927840490828922958),(1456,118211594076303),(1463,14020088509751939129436),(1469,113652751979875015265550420),(1470,972895730301067417),(1475,13245325257006266122288),(1477,1630361895557636173),(1484,16443408573),(1492,8043744286519219970071),(1493,1441220607819079721),(1495,102816485294234),(1498,12618090910408166268950),(1499,4612212995665527406632),(1505,114363101438023),(1513,129207314809039),(1515,15089945614031377539106),(1516,10551929453568162258958),(1518,114363102470286),(1519,113810125045910),(1533,118761685827751),(1534,10671562897),(1542,282280555164959807612756787240),(1543,109413152407694),(1547,8670987648019868377263),(1552,1040428282691272873),(1558,103915862761628),(1564,8634058125027579388063),(1581,11437499272096421175334),(1583,3652689537967054798858),(1587,1693422187086413880),(1599,11812593834),(1608,102816753819818),(1614,833262149740863630),(1616,87421443293326),(1617,100615985504398),(1620,1053955570891857998),(1626,118209782366383),(1632,53199082463666751791022216),(1634,91819959640206),(1638,113261912113209),(1643,1657386792527913008),(1646,12765628834750780792858),(1649,15638143144),(1654,1058472916629209118),(1657,14430126223),(1659,1058466322848276625),(1665,96768767614991),(1670,1035941172315086919),(1673,126452159619177),(1681,13355924648408021327914),(1682,129205167063215),(1691,124806650757288),(1696,1693417239149862968),(1699,990912328102273181),(1706,113811198918822),(1715,129207784317098),(1716,120410617364555),(1728,8375664084311025746090),(1741,1035926881885814886),(1743,11437373169657520111647),(1749,1035914785915191329),(1754,13872987473606244515896),(1758,98967590600816),(1761,981883686357368922),(1764,128656685768782),(1766,100617260679327),(1769,981886981669904411),(1785,963872585039945786),(1794,83570400632919),(1795,1035945572240769113),(1798,1053910490243981411),(1802,2312442299146564760276648040136722),(1803,109412029908202684592807978),(1804,12282224785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457767 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a44de81951131 0x2df4230832b07e6 0x61429d80010182 0x255c15885630aca) (w 0x1414496829b12f2 0x1b944fe86db0b82 0x153429784690c92 0x1f9c3f5860909ae)) (q (w 0x6a62d187e30f2a 0x22240c2853b0001 0x1d3439a874901e2 0x8cc29d818c81e3) (w 0x15d40c289a90b7e 0x141c17288490f3e 0x1e8c1f041c183e6 0x8cc307818c8387))) (q (q (w 0x22244d48861083e 0x6c0e081c30a5e 0x27f4372803f009e 0x6d429a85f10a9a) (w 0x206c15682a50536 0x7cc31a83990a0e 0xb9426b86f50b9e 0x228a01fc5c30b46)) (q (w 0x13c43038519083a 0x3c401f855d1092 0x173c283839903e6 0x27f40da82ad0566) (w 0x206c31a86e50dea 0x168c26b854d0b86 0x16c00e81a905ca 0xb041ce84a8807f)))) (q (q (q (w 0x168c303858b07e6 0x16e076854d0db6 0x1dba078c19711d5 0x63641187590166) (w 0x65e157813d00ed 0x204c1be8a0f031d 0x1eac3a88177032e 0xfcc206836d0002)) (q (w 0x130c25484ab069a 0x2b2c42687a70ee2 0x121c3f780ef0ac2 0x3b401f801d1ba6) (w 0x70e06484148383 0x72e2f386e10b61 0x32d414b824d0041 0xd8a0ebc0c9034e))) (q (q (w 0x78e06481e18a36 0x7c20f9c1fb0c71 0x1140eb4047808e 0x69c01041d786c6) (w 0xa6c49040219196 0x84126829883e3 0xdc40508363034e 0x15842f78141008a)) (q (w 0xac40cc89688043 0x820cccd410666 0x782010c1c1007e 0x155c33e41a78142) (w 0x75c46e41e1880a 0x75e01f87ef1062 0x66416f866719b9 0x1b8430d808309ee))))) (q (q (q (q (w 0x155c2eb81950d52 0x343402589690cfe 0x213441887a71026 0x97c327408384fa) (w 0x5ec041806f12c2 0x1ee405780470e5e 0x4c442b81d70002 0x1143d38843007e)) (q (w 0x19243f7883111ba 0x1a4c2f784d70dca 0x17c42a689fd0ac2 0x741b880a10a6a) (w 0x7cc42b406f8382 0x23743d388431026 0xac0c740839062 0xf9403e807f007a))) (q (q (w 0x1cbc23c81750106 0x43b880470ea2 0x38c05680a7043e 0x1bc3ec8033076e) (w 0x11432485ef0142 0x237426b856106e2 0xfc42187a71062 0x642015c7ef0382)) (q (w 0x20fc50984fb050a 0x43a8840f0e8a 0x38c05980a70ee2 0xdc405087ef0fb2) (w 0x70401f801d0042 0x7c440d40218056 0x89c2f181848057 0x1e543f082f3092e)))) (q (q (q (w 0x190c4c082950fc6 0x135c324892d1366 0x177c11387ea807b 0x190c14a861105e6) (w 0x24b43f187950f86 0x11e01084d70c92 0x260433482b108ed 0x11c1728033165a)) (q (w 0x1924496853f0096 0xf40a0837109ae 0x8402f85610bde 0xdfc21483ce808f) (w 0x29c39d8479031e 0x28410e83390f86 0x21c01880b480df 0x18f433482b30f26))) (q (q (w 0x1bc1728b2d1302 0x50402280470912 0x19242f7803d06e2 0x10ec02f84d70ac2) (w 0x185a01ec03f0042 0x25e432388b501fa 0x11e01f87e10f86 0x18f433480af1c29)) (q (w 0xac44d987cd06e2 0xb940198b2d1302 0x17ac496805f008e 0x15842a686490bde) (w 0xfc01e800109ae 0x89c59d40338042 0x157466b88370446 0x1fa43f387e3092e)))))) (q (q (q (q (q (w 0x135c324892d0d96 0x1c6a01ec7e101fa 0x8a41b183d513aa 0x14bc66b857b043e) (w 0xf44ad84970aba 0x1b2c3f487e70262 0x12c40f0403d89ae 0xdcc66e881108aa)) (q (w 0x17bc0a086930096 0x5cc3f5406f8ac2 0x504050806f0fba 0x17bc35e803d06e2) (w 0x1f843f485610ab2 0x8400e87950fce 0xf621d803f0066 0xacc3a180c11471))) (q (q (w 0xb9407f881b0536 0x8401e82e50056 0x155c32087ea807b 0x1f8c2c8807d8f42) (w 0x1fe07c80fd0f2a 0x8a459d820d0e35 0x335c1b18223044e 0x1fc4ad84970aba)) (q (w 0x1f8c365813101fa 0x135c324892d0fc2 0x16441e2807c80ff 0x1f7203ec7950fc6) (w 0xdc4057807d143a 0x1f9c3f087e900fe 0x1f62b085ef0002 0x6d40498223092d)))) (q (q (q (w 0x2cb4496879b0b86 0xac07f84d70c92 0x156435e807d05ca 0xcc010801d007a) (w 0x10f42f082868057 0x185c07885de807b 0x3f407c803d0c22 0x5dc2148204807b)) (q (w 0x29c244873b08fa 0xf41b8806f0142 0x24b414a896105e6 0x1f9c3f087c312f2) (w 0x15342f587e30f2a 0x7426b8649053e 0x10ec01580330042 0x26044d9403d807e))) (q (q (w 0x13418e87ca80df 0x36c0c080870062 0xdc431e86690282 0x2aac066806f044a) (w 0x10ec01e82e5165a 0x192414f85610bde 0xac019802109ae 0x11e4968046807b)) (q (w 0x4ec03786470035 0xa7c01e8001008e 0x153432485ef0bd6 0xcc01584d70ac2) (w 0xbd44d2402b8042 0x12ac2da8105095e 0x1dc1b68037010a 0x1bd43248487032e))))) (q (q (q (q (w 0x2872019c0ed09ae 0x401987dd00be 0xac01080ed0386 0x1f9c3ca87e3007e) (w 0x27543ee4033803a 0x1941ea86410e36 0x17b42d5821f17ae 0x1574297850519ae)) (q (w 0x17c3f483630fd6 0x1af449680330282 0x156432486cb0bde 0x1f8c01084d70ac2) (w 0xce00e87e70f2a 0x212201bc0ed0385 0x1dc41989a90372 0x14d42f8881b036a))) (q (q (w 0xf62a689fd0306 0x11e28485070b9d 0x9f401e8ab91351 0xa6c29a85f1036a) (w 0x130c05e403d9036 0x4c403b89751092 0x15344fe8183090e 0x177c0f38192809b)) (q (w 0xa4c1df819d049a 0xf402680a1052e 0x3dc243818306c6 0x15344fe85c3036a) (w 0xab414d85590d7a 0x135c37a80471036 0x81c12a403d85ca 0xfe438e838909da)))) (q (q (q (w 0x5dc254880f081a 0xb9c3af873f0986 0x206c10f82b3007a 0x3bc01b80010b86) (w 0xac01f801d01da 0xde010803305ca 0x21c0f48047048d 0x19a40da86f5055a)) (q (w 0x135c40d83710c7a 0xdc172827d0b86 0xce010803f0066 0xcac324886d0c45) (w 0x14044b086bf052a 0x1d141a684ef0986 0x1f0c01f802b003a 0x178201bc0ed0066))) (q (q (w 0x17ac179808b087a 0xf62a6881b098e 0x8401b80010166 0x1f9c3ca87e3007e) (w 0xcc4bc87c3003a 0x1cea026c371006f 0x284053883f08fa 0x1f0c015803f009a)) (q (w 0x117c000404d8066 0x1f0c01b804d00cb 0x2fc20a40378066 0x206c1e680db01da) (w 0x260400d404d85ca 0x135c32480ef031a 0x206c555804d0002 0xac019803705ca))))))) (q (q (q (q (q (q (w 0x3852015c03f0042 0x19a41b882ad010e 0x11c01580db0c7a 0x135c40d81b50dea) (w 0x8401b82e50b86 0xcb42224021807e 0x19cc2f789c70666 0xae2b086931596)) (q (w 0x1d043f082e503a5 0x374c236846b1116 0x4c4099895b0d16 0x135c37a815b0002) (w 0x1b6c14785611596 0x682019c0070a9a 0x213442382e50b46 0x1f9c414895f111a))) (q (q (w 0x1c2b086930002 0xde00e80210066 0x11b401fc46b0915 0x20c42d186091a82) (w 0x60c01b802b105a 0x1bd437286cb0002 0x1b6c14789fd09ae 0x7401080070a9a)) (q (w 0x14145d58116806f 0x204c4de84b10a5e 0xfec373880f13da 0x1f74402880b0f2e) (w 0x19240008033006e 0x153436d84d70dca 0xce00e8021000e 0x57c0b081550505)))) (q (q (q (w 0x158c0d1403781b2 0x168c2e786090802 0x14bc6e9804d85ca 0x222c01b80ff105a) (w 0x1b9436581610002 0x1b6c14784d70dea 0x84003801d0a9a 0x9a201bc0330762)) (q (w 0x20a41f586f91786 0x1be003800100f6 0x1c6c03ec3eb15c5 0x1e34297840080ff) (w 0x2b8c1ea83eb141a 0x1be41b681610262 0x1b9436580070002 0x20e2b0869309ae))) (q (q (w 0x20b4297804d1061 0xdc03780830fc2 0x1b6c14780330762 0x1b2c37286f50d26) (w 0x426b85610a9a 0x840b0801d000e 0xde23688728067 0xabc09c804b114a)) (q (w 0x136003800108aa 0x12344c7846d0e0d 0xcb425984b1009a 0x158434985ef1596) (w 0x2dea037c0070002 0xf8c1fa836f0a76 0x1a4c26b86e506b2 0x18c436f86a70ac2))))) (q (q (q (q (w 0x14ec246898e8107 0x1a9c041859b009a 0x15843498acb0ce6 0x20e00380010666) (w 0x33741b9859b0099 0x13600380010666 0x1a142e3830519ad 0xecc00040859112)) (q (w 0x16b4107408b800e 0x171c2be4093855a 0x14dc34885bf060a 0x12c404985d108da) (w 0x1864119863f0966 0x1b9437a85f105ca 0x213442486490d96 0x20a444584d70a6a))) (q (q (w 0x43f388330f3e 0x84019801d000e 0xabc24a8452814f 0xa0c4ad40b58666) (w 0x4cc09a80ff016a 0x57c0b0800102aa 0x29c09880330052 0x8400385611596)) (q (w 0x4e41ab8a54816b 0x60c02688a506ea 0x27f42b086930ce6 0x1c00083fd0a9a) (w 0x13404184f6817b 0x21842b086930ce6 0x19fc421854d13fa 0x215c29788131a1a)))) (q (q (q (w 0x15344fe80070002 0xb9411c8618809b 0x1e8c41d806f0107 0x17c42ac880f0fd6) (w 0x29c05a804d0a6a 0x2fe00e80210066 0x1aac1ba80370179 0x135c36580070002)) (q (w 0x15344fe852f10c2 0x158434983e306b2 0xdc04187dc806f 0x13429a85f10ab2) (w 0x8401980a7016a 0x174201bc0bf003a 0x1f7423682e50126 0x12cc258806f010a))) (q (q (w 0x1b2c3248001006e 0x13426b86f50dca 0x14bc4308033016a 0x15344fe80a7017e) (w 0xde00e8021000e 0x142428386a5008d 0x13405f803700df 0x135c37a86e50d96)) (q (w 0x8401980a7016a 0x98c3a84037803a 0x57c0b081550e5e 0x8401981310052) (w 0x14c506404d806e 0x1c00081550942 0x11b433d82468107 0x18940e480930662)))))) (q (q (q (q (q (w 0x1fc1728bab0c32 0xd641f183fd06da 0x135c37a86e50c92 0x14d42f885610d26) (w 0x15344fe852f10c2 0x15ec2e3840080ff 0x12c4042846d0c76 0x584000807f0966)) (q (w 0x1c26b86e50d96 0x20c037852f0762 0xcc05a8037009a 0x1b9436580a70262) (w 0x15842f784d70dea 0x107c04240338042 0x22c35586250bb6 0x14bc26b86e50d96))) (q (q (w 0xdc0298804806f 0x205c3a1882d1062 0xcc3f0879b104a 0x4c40af815b02aa) (w 0x1002019c0a70042 0x12c1ff858507ae 0x1c000814508a6 0x17bc26b86e50d96)) (q (w 0x13604585611596 0x114c025846d07fd 0x14e1998145114a 0x12c04785570a55) (w 0x2b2c2f7814508a6 0xe8c06b82ae80df 0x3b409a884d1026 0x840038001003a)))) (q (q (q (w 0x284036407f8066 0x19fc429804d0316 0x130c42b852f0b96 0x1e9c40983a31a1a) (w 0x4098884d1086 0x1c2a689fd0066 0x13603f801d0042 0xf5452a86630971)) (q (w 0x13bc05484690522 0x3434689867f12d2 0xa442b884d1026 0x40aa8131009a) (w 0x19cc26b86e50066 0x15344fe85611596 0x13600e8021000e 0x173c02d856518bd))) (q (q (w 0x3ec07b8bab0126 0xcc3f3884905ca 0x135c37a86e50c92 0x16e02685a3003a) (w 0x295423483d50521 0x1c0008155114a 0x11b423581d280ff 0x203c3ee860905ca)) (q (w 0x4d402d807f100e 0x1bd424380010266 0x1c2b0867309ae 0xcc010815b009e) (w 0x211a02dc04d0b46 0x116c334855b1186 0x1f9c42482e50b9e 0x7427e84d70dea))))) (q (q (q (q (w 0x20e02d804d0b46 0x36d4045803f0c11 0x1b9436587e30fd6 0x27f40c184d70dea) (w 0xfe00380010a9a 0x15541578543109d 0x156c0e780530272 0x173c33480370732)) (q (w 0xfc17280470c6a 0x1bd424380010306 0x158456585ef09ae 0x56c003854d13fa) (w 0x7427e80330042 0x20c02d804d0b46 0x11b423585dc807f 0x35043048505055a))) (q (q (w 0x1f743cb8bab0a5e 0x168c041803f101e 0x135c37286490002 0xfe0268021000e) (w 0x11441c484690521 0x4cc25483f3081a 0x1c000815501da 0x7bc49840478986)) (q (w 0xe447785b913f6 0x1bc022804b0772 0x15842f786cb028a 0x24c5d585350be2) (w 0x135c32486e50dea 0xb9433481cf0c7a 0xa6c11188ee80a7 0x2cc0578293048e)))) (q (q (q (w 0x8cc02980a11332 0x2eac04980470c7a 0x1ec405884905ca 0x43f388330f3e) (w 0x1bd43728649090e 0x1c2b08acb09ae 0x840ad804f003a 0x4c4019803f009a)) (q (w 0x11c03f83ca80a7 0x11e0988133026a 0xfcc14886ed094d 0x130c227845308d2) (w 0x129c23488d080b7 0xabc1ea836d0522 0xccc02d813914aa 0x19cc003800102aa))) (q (q (w 0x16e26185611596 0x23bc14d8af51999 0x1bc1c6803880df 0x18f43348233039e) (w 0x16c1e587dd05ca 0x13401f8053008e 0x2b2c33984d70c92 0x4c40ad804f0ac2)) (q (w 0x95201cc0330042 0xfe1f581271532 0x13c261807b1b56 0x1d42023c13102b6) (w 0x13c261872f007e 0x1c6c1228728807f 0x22243a6404d941a 0xa4454c846904aa)))))))) (q (q (q (q (q (q (q (w 0x1cdc2d1804d07d6 0x1b940aa84fd007e 0xfe027800709ae 0x103420085a10d91) (w 0xb94148818f07aa 0x1cbc4e58a0f0a5e 0x5542de8a0d0e36 0x17c426b86e50d96)) (q (w 0x27c2026c4c30a6a 0x1d343a882e5010a 0x11a412a873b0e96 0x1341f5829117a6) (w 0xe4023803f0b76 0x1b2c37286f5009e 0x740aa813109ae 0x840af815b02c2))) (q (q (w 0x89c186401d8066 0xf1c1b140218542 0x88c0ee83ba8067 0xfe60783d28073) (w 0xa2a023c36d0cad 0x15342f584731a06 0x76c23889d2809b 0x1712029c80f1016)) (q (w 0xe1439d405b8552 0x1f1a037c7e70fd6 0x33144df407b82b2 0x1cea030c36300c2) (w 0x35a42a5405b80b6 0x153436d858f07e6 0x1c44165872080ff 0x37cc03740838e5e)))) (q (q (q (w 0x21629782c680df 0x1f7438d83db0bd9 0xf6c1a7408f8fde 0x1cbc4098d0d1062) (w 0xa045da40a790ae 0x13cc353853b0936 0x168c2fe839309c2 0x2b2c3f587ef0fc2)) (q (w 0x8441b140af8ac2 0x2f61158362816b 0xd8a05fc9e506c5 0x1c2c1b140c1929a) (w 0x35e61c8362819b 0xd8a06ccc2106c5 0x84c1b140db98fe 0x3be60b836281c7))) (q (q (w 0xd8a078cc9d06c5 0x246c1b140f7996a 0x3ee0cf836281f3 0xd8a07ecd8106c5) (w 0x35541b140ff99ee 0x45e4f08362820b 0xd8a098c32f06c5 0x34941b141359286)) (q (w 0x51616883628277 0xd8a0acc99306c5 0x23b41b1415f90fa 0x5ce181836282c3) (w 0xd8a0bac81906c5 0x132c1b1402d805a 0x5ae0b583628303 0xd8a026c04d06c5))))) (q (q (q (q (w 0x10e41b1403f807e 0x63600380008317 0x16c4858b3f0899 0xae202dc73b1156) (w 0x2b6462d86cd032a 0xb7c0e541918a6a 0x206c37282270446 0x65e15284d70c86)) (q (w 0x13aa0ccc5ad0ba1 0x47a084c6fb0212 0x5a408f419d82aa 0x67e132878e82d3) (w 0x9f400e88e50ef2 0x17941da85d08343 0x89c312897b0126 0x25dc4a086490dca))) (q (q (w 0x135c035846b08da 0x14bc342858d0ab2 0xb943c387830ee6 0x23943c7878b0347) (w 0x1de40d0818d04fa 0x5c408f41a1803a 0x5360a6871a8373 0x1cbc0cb80550321)) (q (w 0x2cb43d388431a26 0x190c10f8229029a 0x192413e833f054a 0x267a0c8c1a109ae) (w 0x65e199890b08de 0x27e08480ff013d 0x1d4417286ab0331 0x35040cb846b0a12)))) (q (q (q (w 0x192415280850d0a 0x135c37a86e50d96 0x60c2b08acb058e 0x61a042c54d13fa) (w 0x1d24172844d0126 0x60c0428833109a 0x27f402982c70116 0x1b9437a8ad91596)) (q (w 0x14d42b0854d0c92 0x47c037809f09ae 0x6440c6800702aa 0x160204fc2a50342) (w 0x1b2c2fa88ef1a26 0x239c1ea821f0c92 0x25bc07c806f09ae 0x1bec0a88b15002a))) (q (q (w 0x6840c8800702aa 0x22c04240ff854a 0x47c0378053058e 0x6440c6800702aa) (w 0x2b2c26b86e50342 0x15fa029c0ff0ac2 0x17640c284b10966 0x23bc049808b0446)) (q (w 0x20a440582e51756 0x1e7c4198849109a 0x1b9437a80530fce 0x27c07f84d70c92) (w 0x1cea029c2a50322 0xa2405080ab02de 0x8a435a871b032a 0x14d456c86cd043e)))))) (q (q (q (q (q (w 0x1424281858a80df 0x8a402a871a810b 0x1da037c6cd00de 0x60c3c7884d0166) (w 0x1e3a03bc54d13fa 0x14fc3bc8783053a 0x53204fc05300b2 0x3fe321821f0452)) (q (w 0x27a062c16d0189 0x2016c053005a 0x25e404f802d00de 0x119a016c7eb04fa) (w 0xb8416f81b102fa 0x2b6440d86cd18b6 0x153436d80850a6a 0x144c01682a5047e))) (q (q (w 0xb8401a402d80a6 0x66c30d85d70c1a 0x2c429c85a702f2 0x1a44272891715b2) (w 0x8fc2ac8535098e 0x11044de878e806b 0x15642638035136a 0x1dcc13e88e5031a)) (q (w 0x1e2c3bc823f0f06 0xb402980590a26 0x14fc0a380ae806b 0xd43f1818d0a26) (w 0x29202cc053005a 0x55401a8059023e 0x28422c4059805a 0x8fc15284c700df)))) (q (q (q (w 0x16401a802d02aa 0xd627c8320805b 0x64a016c02d00a6 0x3a4033898b037e) (w 0x16600e877880a7 0x1de2042c01d0db1 0x27e3f5801d01fe 0x335c35585ad0635)) (q (w 0x25e42978d410116 0x1b9436587e30f2a 0x22944f4841b09ae 0x1ebc38d81250142) (w 0x1f9c03087dd0666 0x157402c815504fa 0x1b2c3f487eb0fde 0x27c0c6802d09ae))) (q (q (w 0x2841ae87de80c3 0x16a02ac12500aa 0x2b645658061023e 0x135c29a85610dca) (w 0x27c0c6815500b2 0x87c019826680b3 0x177c46f844c8067 0x31401087510002)) (q (w 0xcfc3d3884302d2 0xb9416f82e112c2 0x14d440d864915b2 0x67c0c8851309ae) (w 0x16400e827d054a 0x167429b86908043 0x108c5db8b8b0a76 0x88c4348bd7030a))))) (q (q (q (q (w 0xb9404989f10a26 0x1e3c0d184b71756 0x1e2c3c487730f06 0x16413e801d11ca) (w 0x19242ac89410d7a 0x840c684d70dca 0x2b6402a805b805a 0x16a016c02d0a6a)) (q (w 0x1d4202ac021033a 0xae2030c72f02ce 0x65403088ef01e6 0x154016806f0512) (w 0x164152805b02aa 0x14d456c84d70c92 0x47c2fa40218042 0x84187402d82aa))) (q (q (w 0x1a4c16286f880ab 0x1af42a686db0ac2 0x170a02cc3fb0ab2 0x22ca02dc853088e) (w 0x84137406181e6 0x1ba049c05f00df 0x23c204fc093143a 0x2963c5852f130a)) (q (w 0xd7a057c0b902dd 0x79407840b18536 0x1d3a062ca23057a 0x24c3c48081032a) (w 0x743c587870a5e 0xacc013408180de 0x1e242e580011362 0x1b943c5877d0126)))) (q (q (q (w 0x22a400e878709ae 0x20404f806f0b1a 0x3c60d487ee8103 0x13c327842f0751) (w 0x135c32481b912c2 0x3c604080f1028e 0x27b44098ca90a09 0x1634454852f0b96)) (q (w 0x1bc70c80f081ff 0x2dc03740f18102 0x1f741e487e68213 0xddc048411f813e) (w 0x1640d681f507be 0x234c66b864f0b02 0x201411488c109e2 0x27c010871d101a))) (q (q (w 0x194c4ef89770ab2 0x22a429788610a6a 0x172c11b40598b1a 0x25dc297805f00b2) (w 0x166092858d1152 0xacc4b281690e91 0x1c9c11486cd0c9e 0x25dc092811f00b2)) (q (w 0x11c434c40598b1a 0x381c3454091900a 0x24626880910666 0xa3c02c80a10172) (w 0x2b2c36d81090002 0x27c07885610a9a 0x1ad202cc08100de 0x87c09040f181e6))))))) (q (q (q (q (q (q (w 0x381445240f181e2 0x65407880a10172 0x265c02f884f0b66 0x20403780b70002) (w 0x164424809f101e 0x8a44b2864e80b3 0x1c742fb898680df 0x743c34081813e)) (q (w 0xb9401c85c2816f 0x1de4010838d0f1e 0x148438985350f06 0x1e2c2c6852f12ee) (w 0x16404f801d0efa 0x9ac0624039816e 0x4045038b61082e 0x841e6840f018e))) (q (q (w 0x1fa4297808e816f 0x15402f8e19013e 0x328c387408f8072 0x2a4290846f01e6) (w 0x25dc3728acb0a5e 0x163426b85610102 0x3864000808f09f6 0x2dc02a805f028e)) (q (w 0x1c9a040c03900b2 0x38640a3808100de 0x572037c03900aa 0x1bc3ea81470162) (w 0xe2037c0390042 0x5b4030408180aa 0x37cc4ab85c4811f 0x14bc09280af018e)))) (q (q (q (w 0x20a054c7e7023e 0x258402d830b0452 0x1bd429a85f10ca6 0x38642b0869309ae) (w 0x1b942c689770152 0x23c037805f09ae 0x303202dc0390102 0xab422a863d03a2)) (q (w 0x6d41b980f51386 0x203c416884f0616 0x1db40ae883b0fd6 0x84047805b0b06) (w 0x158434985350ca6 0x1bc040809f00be 0x1e3a01cc0590072 0x135c32486dd05ca))) (q (q (w 0x7401087770ef2 0x23c04c40598072 0xe602c80550072 0x192418284b10b49) (w 0xb9431289771282 0x156426b808b0346 0x4543c780370b1a 0x1dcc3bc818d0052)) (q (w 0x1e1c04f877d0f06 0x163445485cb003a 0xe40c680930f12 0x743c3809f0efa) (w 0x840a4803a806f 0x84081803a80ab 0x21451540598072 0x63418280550e66))))) (q (q (q (q (w 0xfdc2d24055803a 0x2143c7858905ca 0x6340d284ef00aa 0x22c010803b0ee6) (w 0x1b9436586490efa 0x1b6c3bc84d70dea 0x27c01b8ced0a9a 0x16402ac039003a)) (q (w 0x192c3c74037806e 0x261438980550f12 0x7404f877d006e 0xec0aa8060806f) (w 0xde01c80370042 0x1e2c01681550add 0xe401d801d006e 0x3cc0a9401d8042))) (q (q (w 0xb615f801c8043 0x3941c18923007d 0xc8c40f4037803a 0x1f54039878b06c2) (w 0x87c06e4039803a 0x17341528c6680ab 0x135c37287d310a6 0x16e45c801c80b3)) (q (w 0x11e42480470959 0x2132030c1370f1d 0x92c00e406f89e2 0x20e127801c8103) (w 0x72042c2f70039 0x42c00e408b81ca 0x24e086801c811f 0x7204cc2d30039)))) (q (q (q (w 0xb5400e409f820e 0x2be16c801c8153 0x72058c2d70039 0xb412440b785b6) (w 0x316128801c8173 0x72063c1d90039 0xbe400e40dd859e 0x306060801c81cb)) (q (w 0x752066c0cd0039 0x3bc00e40f1805a 0x3d638b801c81df 0x72080c22f0039) (w 0x324400e41039342 0x4261f3801c820f 0x72085c8a70039 0x3f400e410d8cde))) (q (q (w 0x45608b801c81fb 0x7208bc8590039 0x351c00e41118222 0x486433801c823f) (w 0x720a3c8750039 0x217c00e4149859a 0x5761d0801c829b 0x72067c0cf0039)) (q (w 0x228400e413b8276 0x37e06f801c82cf 0x720b4c81d0039 0x136400e4145828a) (w 0x5e6464801c82df 0x72034c0690039 0x56400e417d8896 0x57e0af801c82b3)))))) (q (q (q (q (q (w 0x720b0c1610039 0x1eec00e417382e6 0x17602e801c8307 0x720bac1750039) (w 0x2ebc00e4185838e 0x6460d9801c830f 0x720cbc2a70039 0x101c00e416b82d6)) (q (w 0x66e4a5801c8333 0x14520cec3290039 0x1cc00e419f805a 0x760b2801c80e7) (w 0x64a016c02d0079 0x273c2c7403d817e 0x21e05680870112 0xf60c381010079))) (q (q (w 0xd8432380b30059 0x1e8c41d884910ae 0xb629a860b0faa 0x2261d580991175) (w 0xf2009c0790025 0xb7414a40ad9246 0x1760f1805c8203 0x1141c681410ad1)) (q (w 0x21320b2c5350c16 0x5120c3c5a31c1a 0x2a405b82dd00a2 0x516495841280a3) (w 0x231a0d0c2dd0151 0x2fea0d1c92313a2 0x1f520d2c0170b0e 0x6b60db81a9852a)))) (q (q (q (w 0x6c646988eb0fa1 0x6ce3e881370fb1 0x10c20dbc2dd015d 0x6fe3c587d500e6) (w 0x36c08280b513a1 0x1f2c70b87c6816b 0x385c40741c18fa2 0x8020e1c849105a)) (q (w 0x5040008045034a 0x1a4c29a860b085a 0x190c3bb41a58ac2 0x201440a882c838f) (w 0x13f41fd80ef0393 0x5d408380e08397 0xd1c17d41078116 0x74e6e4836483a3))) (q (q (w 0x75610c815908c9 0x50c07680450339 0x13f407741d7827e 0xa94329816883b3) (w 0x18cc2f941698a6a 0x2a43248233020a 0x5420edc2a505da 0x27cc0ba823100ea)) (q (w 0x1bec101815901be 0x22c06781d9026a 0xfa406b407589fa 0x3cc0cd40cf8df6) (w 0x5d406740d78142 0x82067c6fb02a2 0x24c32240218186 0x4d60ff80da8187))))) (q (q (q (q (w 0x12a2013c8e5004d 0xd1c1e880eb072a 0x195c512804682a3 0x277c0a880590a92) (w 0xc940e7836d0b1a 0x54601b892300b6 0x8cc03f89bd00dd 0x1640d682dd0162)) (q (w 0x153436d84d70c92 0x22c4c6806f87e6 0x1fe0a8805b039e 0x5460fb8bdd031d) (w 0x56625f840d0951 0x5642dd892302a1 0x57c2c98190831f 0x3c20981ff02c2))) (q (q (w 0x22c0ce814d0292 0x5865cc85968293 0x52427d81590162 0x1dc3ec419b80fe) (w 0x2dba03bcdc90aba 0x344c25584af0b6e 0x1dc2a4857d06da 0x277c016826d1346)) (q (w 0x192436586f51596 0x135c2b0858d0b3e 0x4c07d821f090e 0xfcc0cd80830326) (w 0x52406381cf131a 0x1fc0c7808d0002 0x2f640d7899880ef 0x1b2c2cf802d0286)))) (q (q (q (w 0xe342b085ef09ae 0x403b8143808a 0x1de03f818f011a 0x403b81430079) (w 0x1de03f818f011a 0x1e2203fc4fd02bd 0x20aa030c78700c2 0x50e4148831026e)) (q (w 0x66e000827109a1 0x167c32183bd0fb1 0xd1c000819b067a 0x68c17d821f0656) (w 0x158456586931246 0x6be03b819b80fe 0x20b20eece171449 0x7740e141438286))) (q (q (w 0x74c0a18059005e 0x1fc2c689df039e 0x1df470b8780805f 0xba0eec7870f12) (w 0x412017c077035e 0x6dc0d641af93a2 0xbc26b864900b2 0x42c2b9402f80fe)) (q (w 0x2ea400d807a8217 0x15842f7847317b2 0xbd4185407b8002 0x6b600d87590fb2) (w 0x68c0f0c21f0c86 0x22c03b84d70c92 0x67e059819e83c7 0x67c02281950d69))))))))) (q (q (q (q (q (q (q (w 0x42c3ec419f97b2 0x3740b0410b8f96 0x13400880ba83cb 0x8cc08580f901f6) (w 0x102c0f281110162 0xe2c0e78073119e 0xbc04584fb03c6 0x17bc0cf404d80ee)) (q (w 0x42c00085350ac2 0xbc0268001005a 0x1dc0f1838b039e 0xc6441b402d8116) (w 0x1e243c7877d0f02 0x39c0bb8970809b 0x1340f0802c80e7 0x1dc26b864903c6))) (q (q (w 0x104a016c08b039e 0x3e016819d001e 0x33cc00085330375 0x164c0078c2d0036) (w 0x2dc0ce804502be 0xbc01680af05ba 0x1f6457587c6801f 0x1f2c00d87d30eb2)) (q (w 0x19240568295005f 0xb742b0869309ae 0x1dc00781bb015e 0x3e01680af05ba) (w 0xb63e981b30fa9 0x11f41a380eb08c5 0x28432384d30002 0x1de2b085ef06e2)))) (q (q (q (w 0x1dc030c0610f15 0x3c0768923005a 0x205dc08b039e 0x504323804503a2) (w 0xb42b085ef01da 0x2ec03081cf0116 0x2ee04581cf001e 0x1cac39481370e4d)) (q (w 0x5ec02b40e786ce 0x134c23e80e7003e 0x5041b88b270142 0x191c00085610bde) (w 0x17bc01681d300c2 0x3b4047802d8ac2 0x22c05d800f039e 0x39e0e087d280af))) (q (q (w 0x70c274801d0361 0x2b640a181d300b2 0x158434988a90a6a 0x774076837101ce) (w 0x2ec02b858d13be 0x3c0e7808b0132 0x13f46b380da803b 0x1f4c46987d480af)) (q (w 0x80403b81950fa2 0x15842f78141008a 0x23c205dc58d1152 0x2ec3c3878b0a5e) (w 0x36c10f84d70d96 0x3c00e805701da 0x1f6422d87d48177 0xb7408080e78fa6))))) (q (q (q (q (w 0x4640ab809481d7 0x7ac0f680e70236 0xc42da80f10bf2 0x51c12c802d02fe) (w 0x5041b8808701d6 0x135c300864901da 0x153436d85610bde 0x13c00e80570176)) (q (w 0x1b94013800f011e 0x5c100402d89ae 0x15e016819a8063 0x3c07681d90349) (w 0x9c0168057003a 0x26a00ec4d70dca 0x64c038837f04aa 0x354138800909be))) (q (q (w 0xaac05f803f01ea 0x3b40eb8141008a 0x28c00781750116 0x43c0ed801a804f) (w 0xdc007808b004e 0x9c0b48776804f 0x191c00d810e804f 0x542016c00101da)) (q (w 0x13ec2dd89230856 0x3c00e80270132 0xdc40d3802c806f 0xb62b085ef01da) (w 0x15241b6807d0b3d 0xb43c4878f0632 0x73c2c689df006e 0x6b2016c027001e)))) (q (q (q (w 0x167c29a80770ca6 0x414491801711ce 0x3c07680db043e 0x5042cf4037805a) (w 0x15840228a0b0bde 0x3c0768037035e 0x110a013c02d004e 0x41a016c2711556)) (q (w 0x454004802d02f6 0x7fc17e8a1704f2 0x62c089402d85ba 0x33341788b34806f) (w 0x1141b68651007f 0x64c2b880df0182 0x191c1ee40578106 0xfc48340718282))) (q (q (w 0x1c43018649035a 0xdc02b86ad06da 0x8cc0418593140a 0x87c045802d0152) (w 0x105c000803902be 0x1e3c2978b86805b 0xfe3c3848111ca 0x105c01c8001005a)) (q (w 0x36c10f815f09de 0x7400780ed011e 0x1212016c0270116 0x134c0eb86030c92) (w 0x75400d847d038e 0x4ec10f810f02ea 0x6b2016c02d001e 0x1940e340398686)))))) (q (q (q (q (q (w 0xb409d821f0072 0x3d2016c00f01da 0x3302004c0050012 0xe34138817b003e) (w 0x7e0008071027e 0x23943c78a7b0ea5 0x7c10f81ac8073 0x194c00fc0390c8e)) (q (w 0x42b085350bde 0x7407680c70112 0x23c013802d09f6 0x2cc0d64039801e) (w 0x87c29a83710ca6 0xe400080ed01b6 0x7401684fb06b6 0xbd440d4039801e))) (q (q (w 0xe4472878f0ea6 0x1e4201cc00f011e 0x21ac0bb800b00ce 0xdc405084d308fa) (w 0x1e041d684548017 0xfcc00d800b0efa 0x158434984db021e 0xba005c09901da)) (q (w 0x158434985ef0c8e 0x73c026401b8002 0x7427d800b0036 0x3b4013802d0072) (w 0x584054400b801e 0x134c018886a80af 0x5040508045005e 0x158434985ef06e2)))) (q (q (q (w 0xe4005800f01da 0x342005c02d004e 0x11541f985950b42 0x2c3be8781075a) (w 0x17bc27d801d037e 0x135c37285610d26 0xb400780ed0072 0xae40e3400b804e)) (q (w 0xabc022893b032a 0x6c3c3877d075a 0x1634454800b0002 0x3b4013802d0072) (w 0x23c014400b801e 0x2c03f8149001f 0xec15284c6803b 0x25543c540278466))) (q (q (w 0x26643be80690e26 0x2b402280270166 0xec0c6819d029a 0x16f2013c08b0016) (w 0xf4447384e700a6 0x248c0828009002e 0x22c005815502ea 0xb603c85bc802f)) (q (w 0xa6c55585e90151 0x6541458d9f0466 0x1bdc56c804501ea 0x2cc076808b0a6a) (w 0x34dc070802c805f 0x21408e80e501fa 0x554017402d82aa 0x283401f803b031a))))) (q (q (q (q (w 0x240ba84ef031a 0x2a4041803701de 0x2406d821f005a 0x5c077802902ea) (w 0x22c00e807f004e 0x1040c840098016 0x116a00bc12b00da 0x1c02380610332)) (q (w 0x73c02d401d831a 0x14d456c8017003a 0x5e01d85bb00b2 0x114c195892305f5) (w 0x158405983fb1596 0xec0c680610286 0x2400b801d839e 0x1d5435940278016))) (q (q (w 0x5c01380b4805b 0x49a00bc0090016 0x53c12a807d0946 0x9e2dd808f09aa) (w 0x5c013801d0169 0x18aa00bc00b0012 0x8b40948595086e 0x1e400a849f0b7a)) (q (w 0x64c17d8865038a 0x20c06e89230346 0x63c06380290ace 0x13ec0038155015a) (w 0x7600b800b0012 0x23c2b380990169 0x1c00b801d0052 0x5e00484fb0016)))) (q (q (q (w 0x5c00580070a61 0x4b4426401d8012 0x74c0a18e17004f 0x2c0c681dd00b2) (w 0x2400b858d13be 0x8cc016402f803a 0x7401781cf016e 0x2b64005803b031a)) (q (w 0x242a686db0a6a 0x53c0ad8068803b 0x202a016c08f009e 0xae407f864d0772) (w 0x367c0ca80591a1a 0x1bdc1528997008a 0x223c0e580b313d2 0x22a400e80ed005a))) (q (q (w 0x14d42c6869315b2 0xec0c680070ac2 0x7600480170016 0x13b423484991345) (w 0x47c1f983870736 0x6340aa84c30322 0x7400480170052 0x1a405240178016)) (q (w 0x4c0c9402f8f0e 0x8cc3aa4031818e 0x2b64365802f0ace 0x1c00b853509ae) (w 0x13ec005803b031a 0x1df2004c01d0012 0x211a005c787075e 0x50c0e98741004e))))))) (q (q (q (q (q (q (w 0x28b402084a8802f 0x7604986fb17be 0x16c4c681cf00dd 0x24049807f003a) (w 0x5c402a81a2803b 0x22013c075019e 0x12d409740378c8a 0x27c37386f9009e)) (q (w 0x29ec33b403981da 0x29c0b8816d120a 0x72401c827f006e 0x1b9434988a9004e) (w 0x135c2b0858d0c92 0x400e807500b2 0x1c3a00ec009032e 0x9e24780ab0f6a))) (q (q (w 0x27a43298a7b1a19 0xfcc06b804f0a6a 0x30c315816d120a 0x63c0a4815909f6) (w 0x240cb80010126 0x8cc4924039803a 0x22c11880d50152 0x2aac07a819501be)) (q (w 0x3cc0ba81251942 0x24045830f01b6 0x10610587d4807f 0xa1a023c1b90011) (w 0x2b6400080270296 0x1b9455580410a6a 0x52c04b402789ae 0x104013812500a7)))) (q (q (q (w 0x135c37280471556 0x13ec01c801d032e 0xda00ec009007e 0x1162013c01d02aa) (w 0x2aac029403782ea 0x1164050809109f6 0xdc2b08acb0076 0x24c00e8155019e)) (q (w 0x65c0008047004e 0x115c4a440098012 0x366c52c8dbd16a6 0x17c004401d9b86) (w 0xde02e8008804f 0x8cc2c781870f91 0x1b6c4c680f707e6 0xe6004808d0a9a))) (q (q (w 0x13ec0048531022d 0xe601380370072 0x28e201fc0cb1035 0x3dc06480810046) (w 0xe4004892b0d8e 0x59c21581e48083 0x13ec0048041018a 0x9640ef4041804e)) (q (w 0xd040da8223003a 0xf1401f881b0c9e 0x15842f780c702ba 0x74c2c689df0eb6) (w 0x11e16e81cf0286 0xf644b3802b0b51 0x4e409984cf08aa 0x2b2c0c6801707f6))))) (q (q (q (q (w 0x277c3ad85610d26 0xa3c0a181d30b1a 0x11c00bc54d0db6 0x1b6c14781cf02ba) (w 0xae27d81830a9a 0xcb40c6892b007d 0x50c05882dd0056 0x1a4c56585ef03a6)) (q (w 0x240c181cf0ac2 0x109c38f402b89f6 0x1241ed84ce807f 0x6341968016808f) (w 0x2b2c2f781d30286 0x2a00bc5610d26 0x10427d81830056 0x9c00480370072))) (q (q (w 0x424009803e8057 0x1b6c023802b0466 0x60c00581d30a9a 0x13ec0e780c70082) (w 0x240ae8027006e 0x6dc40d40138072 0x422015c0070246 0xfc0a28079017a)) (q (w 0x2dc1198627008e 0x153436d802b0016 0xdc01c80130242 0x4e004815d004e) (w 0x24ac0168a7f06e1 0x184009809901da 0xae0138009039e 0x4c04c80f70011)))) (q (q (q (w 0x28449582988073 0xe401b801706e2 0x73c07680610056 0x240ae80130132) (w 0x13ec0048117004e 0xb40288017804e 0x26bc005402b8026 0x2c46c83708017)) (q (w 0x14d432983090536 0x5c00980ed0342 0x24013802b006e 0x38c01285bc8017) (w 0x47404280e5003a 0x4c0aa80270012 0xbc0ad804f0152 0x5c01580370016))) (q (q (w 0x16344ef84d70d96 0x114100400b804e 0x762b085ef0282 0x72012c6d90f79) (w 0x4c00b80ed1256 0x9c0058233004a 0x26f44b3401d8012 0x72431381cb0df2)) (q (w 0x74003818d005a 0x1b6c0058233006e 0x16342a686931152 0x9c00980ed0ac2) (w 0x31421580568017 0x9c27d80090016 0x84004400b802e 0x2646e640138016)))))) (q (q (q (q (q (w 0x2400580131256 0x4c07982008027 0x2600580091256 0xc84004400b84ee) (w 0x5e0a6801389fe 0x111c38e828d0e41 0xcc327401d8e5e 0xb7429a86530352)) (q (w 0x72010c0090162 0xc43978729030a 0x73c152806b0452 0x135c37a803b05ba) (w 0x13bc0a6858d13be 0x2c401480850f22 0x740188a0c803b 0x2c40108029010a))) (q (q (w 0x5e05b800b002e 0x3e2009c08b0025 0x76292834b037a 0x22d426686711669) (w 0x2b644ef83dd027a 0x6c29a858d00f6 0x131a010c001009a 0xec026821b0166)) (q (w 0x263400e80010042 0xc8401884ef0b26 0x4c041811104ee 0x240e7808b01ba) (w 0x16c00ec0170466 0x7409a80ae8043 0x36400881bc804b 0x20c0128193007a)))) (q (q (q (w 0x740048021002e 0x4c404e8ce2802f 0x6200ec7a511c2 0x17bc0508141008a) (w 0x2200cc56106e2 0x64026401d803a 0x6ac098834b039a 0x3b400e808b039e)) (q (w 0x4c0058009002e 0x31c047801e8033 0x15842f780ed0002 0x2c00c85350ca6) (w 0x6c0264001802e 0x73c07680190002 0x6005808b002e 0x20c439080431059))) (q (q (w 0xbbc05c40199056 0x214c3168287060e 0x1d6c6918003054a 0x12c0248019065a) (w 0x334277821f099a 0x1c00481cf0ace 0x15843498acb0bde 0x277c29a8ad90ca6)) (q (w 0x2cc37b80450b1a 0x3b40458099031a 0xec0e7800b009a 0x4c0008017001e) (w 0x2aac0b240018116 0xc03980e88007 0x14f40ff831f0152 0x14a469b82bb0c3e))))) (q (q (q (q (w 0x440028a17037a 0x36c100838d001a 0x5c07681ab0642 0x3a2001c0090002) (w 0x6f429482bb0c3e 0x4400285bd142e 0x6ac100838d001a 0x24001815501b6)) (q (w 0x17c27f40018002 0xe004800101a6 0x434081816f0045 0x3c36640058602) (w 0x9ac29e831f0822 0x8c15c817d0a52 0x3dc002816f02f2 0xc062810d0536))) (q (q (w 0x600480010602 0x54c06680150379 0x31c0c980f30642 0x240c080010012) (w 0x8240d440038002 0x9fc26b864907e2 0x6240b5811105ba 0xe00080090006)) (q (w 0x400480c70301 0x5546508484800b 0x64c0de801508b2 0xc8407980cd043e) (w 0x140c084d70c92 0x1d2a002c0010012 0x6436681631a46 0x18c5fe8aab099a)))) (q (w 0x16344ef8005142e 0x73c06684ef043e 0x60407982770642 0x27c0b58035009e) (w 0x400480030126 0x102e6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h60 h61 h67 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4101 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1114 82),Z2083,Z3451⟩,⟨Z405,Z1344,(R u112 Z2262 112),Z3718⟩,⟨Z637,(R u32 Z1618 32),Z2541,Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,(R (R Z2884 u55 55) u64 64),Z3971⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4121,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u32 Z1196 32),(R u34 Z2131 34),Z3510⟩,⟨Z512,(R u32 Z1399 32),Z2309,Z3763⟩,⟨Z706,(R u98 Z1737 98),Z2636,Z3908⟩,⟨Z950,(R u98 Z1938 98),Z2965,Z4007⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4148,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1251,Z2174,Z3593⟩,⟨Z548,Z1453,(R u112 Z2357 112),Z3806⟩,⟨(R Z748 u31 31),(R u67 Z1781 67),Z2706,Z3929⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R Z4033 u23 23) u126 126)⟩⟩,⟨⟨Z346,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z612,(R u32 Z1502 32),(R u128 (R u112 Z2475 112) 128),Z3849⟩,⟨(R u32 Z785 32),(R u98 Z1836 98),Z2757,Z3950⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2033 u48 48),Z3324,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4107,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1121 82),Z2091,Z3465⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),Z2277,Z3725⟩,⟨Z648,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨(R u82 Z907 82),(R (R Z1903 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z3976⟩⟩,⟨⟨⟨Z184,Z4127,Z184,Z184⟩,(R u32 Z1202 32),(R u98 Z2148 98),Z3525⟩,⟨Z519,(R u60 Z1404 60),(R (R Z2325 u111 111) u125 125),Z3774⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3913⟩,⟨Z961,(R u98 Z1948 98),Z2971,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z309,(R Z4154 u120 120),Z309,Z309⟩,Z1260,Z2181,Z3614⟩,⟨(R u67 Z558 67),(R (R Z1470 u31 31) u61 61),(R u112 Z2368 112),Z3823⟩,⟨Z752,(R u67 Z1791 67),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R u82 Z1010 82),Z1988,Z3195,Z4039⟩⟩,⟨⟨Z382,Z1311,Z2223,Z3665⟩,⟨Z616,Z1509,(R u128 (R u112 Z2480 112) 128),Z3860⟩,⟨Z804,(R u98 Z1841 98),Z2778,Z3955⟩,⟨(R u18 Z1077 18),Z2044,Z3331,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4111,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1161,(R (R Z2112 u73 73) u97 97),Z3491⟩,⟨Z469,(R (R Z1389 u95 95) u123 123),Z2285,Z3738⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z2948,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4132 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2157 98),Z3564⟩,⟨Z528,(R u60 (R u32 Z1412 32) 60),Z2335,Z3789⟩,⟨Z724,Z1754,Z2654,Z3918⟩,⟨(R u18 Z971 18),Z1958,Z2990,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4159,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1274,(R Z2193 u59 59),Z3618⟩,⟨Z588,Z1481,(R u63 Z2396 63),Z3829⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1801 34),Z2745,(R Z3939 u126 126)⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4044⟩⟩,⟨⟨Z395,(R u82 Z1323 82),(R u60 Z2239 60),Z3684⟩,⟨Z622,(R u32 Z1514 32),Z2499,Z3866⟩,⟨(R u112 Z810 112),Z1860,(R (R Z2805 u120 120) u126 126),(R Z3960 u126 126)⟩,⟨(R u18 Z1087 18),(R Z2060 u120 120),Z3339,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4117,(R u67 Z139 67),(R u67 Z139 67)⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3498⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3747⟩,⟨Z692,(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R (R Z938 u3 3) u23 23),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1241,Z2166,Z3578⟩,⟨Z544,Z1428,Z2349,Z3797⟩,⟨Z729,Z1777,(R u60 Z2665 60),Z3923⟩,⟨(R u18 Z985 18),Z1965,(R u60 Z3086 60),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z336,(R Z4166 u126 126),Z336,Z336⟩,Z1288,Z2200,Z3633⟩,⟨Z606,(R (R Z1497 u95 95) u125 125),(R u63 Z2402 63),Z3835⟩,⟨Z779,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨Z1051,Z2017,Z3318,(R Z4049 u126 126)⟩⟩,⟨⟨Z401,(R u82 Z1331 82),Z2253,Z3697⟩,⟨Z631,Z1534,Z2525,Z3875⟩,⟨(R u112 Z818 112),Z1874,Z2878,Z3965⟩,⟨(R u82 Z1107 82),Z2070,Z3412,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4103,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1115 82),Z2086,Z3460⟩,⟨(R u1 Z411 1),Z1349,(R u112 Z2267 112),Z3719⟩,⟨Z638,(R u32 Z1620 32),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,Z2912,Z3973⟩⟩,⟨⟨⟨(R u67 Z174 67),(R Z4123 u126 126),(R u67 Z174 67),(R u67 Z174 67)⟩,(R u32 Z1197 32),(R u34 Z2134 34),Z3517⟩,⟨Z513,(R u32 Z1400 32),Z2311,Z3765⟩,⟨Z707,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3910⟩,⟨(R u67 Z951 67),(R u98 Z1942 98),(R u60 Z2966 60),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4151 u126 126),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1254,Z2175,Z3594⟩,⟨(R u67 Z555 67),Z1455,(R u112 Z2359 112),Z3809⟩,⟨(R Z749 u31 31),(R u67 Z1782 67),Z2710,Z3930⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4034⟩⟩,⟨⟨Z353,(R u18 Z1303 18),(R Z2220 u123 123),Z3649⟩,⟨Z613,(R u32 Z1503 32),(R u112 Z2476 112),Z3854⟩,⟨(R u32 Z789 32),(R u98 Z1837 98),Z2767,Z3951⟩,⟨(R (R Z1072 u69 69) u81 81),(R u112 Z2039 112),Z3325,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4108,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1126,Z2093,Z3467⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),Z2278,Z3732⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨(R u82 Z909 82),(R (R Z1904 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z185,Z4128,Z185,Z185⟩,Z1211,(R u98 Z2151 98),Z3553⟩,⟨Z522,(R u32 Z1406 32),(R (R Z2326 u111 111) u125 125),Z3784⟩,⟨Z721,Z1746,(R (R Z2646 u119 119) u123 123),(R Z3914 u120 120)⟩,⟨(R u67 Z962 67),(R u98 Z1949 98),(R u60 Z2977 60),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z315,Z4155,Z315,Z315⟩,Z1262,Z2183,Z3615⟩,⟨(R Z561 u73 73),(R (R Z1471 u31 31) u61 61),(R u112 Z2370 112),Z3826⟩,⟨Z761,(R u67 Z1792 67),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3196,Z4040⟩⟩,⟨⟨Z383,(R u82 Z1316 82),(R u60 Z2226 60),Z3668⟩,⟨Z617,Z1510,(R u128 (R u112 Z2481 112) 128),Z3861⟩,⟨Z805,Z1850,Z2789,Z3956⟩,⟨(R u18 Z1081 18),(R u112 Z2046 112),Z3333,(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4113 u126 126),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R Z1176 u95 95),(R (R Z2114 u73 73) u97 97),Z3493⟩,⟨Z471,(R (R Z1390 u95 95) u123 123),Z2287,Z3739⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 (R u1 Z1666 1) 34),Z2594,Z3897⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1911 34),Z2958,Z3983⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4141,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R u98 Z2160 98),Z3572⟩,⟨Z531,(R u60 (R u32 Z1413 32) 60),Z2337,Z3791⟩,⟨Z725,Z1763,(R u60 Z2655 60),Z3919⟩,⟨(R u18 Z972 18),Z1959,Z3001,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4161 u126 126),(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1282 u73 73) u81 81),(R Z2195 u59 59),Z3619⟩,⟨Z590,Z1490,(R u63 Z2398 63),Z3830⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3940⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4045⟩⟩,⟨⟨Z396,(R u82 Z1325 82),(R u60 Z2243 60),Z3686⟩,⟨Z625,(R u32 Z1515 32),Z2511,Z3868⟩,⟨(R u112 Z812 112),Z1866,Z2871,Z3961⟩,⟨(R u18 Z1089 18),Z2064,Z3341,Z4081⟩⟩⟩,⟨⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3500⟩,⟨Z501,Z1394,(R Z2300 u61 61),Z3749⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R (R Z940 u3 3) u23 23),(R u98 Z1932 98),(R Z2962 u123 123),Z3997⟩⟩,⟨⟨⟨Z287,(R Z4145 u120 120),Z287,Z287⟩,Z1242,Z2170,Z3579⟩,⟨Z545,(R (R Z1442 u96 96) u124 124),(R Z2351 u48 48),Z3801⟩,⟨Z731,Z1778,Z2670,Z3924⟩,⟨Z995,Z1971,(R u60 Z3087 60),(R Z4029 u23 23)⟩⟩,⟨⟨(R u67 Z343 67),(R u18 Z1290 18),Z2205,Z3635⟩,⟨Z607,(R (R Z1499 u95 95) u125 125),(R Z2404 u48 48),Z3837⟩,⟨(R u32 Z780 32),(R u98 Z1827 98),Z2753,Z3945⟩,⟨Z1053,Z2021,Z3319,Z4051⟩⟩,⟨⟨Z402,(R u82 Z1332 82),(R u112 Z2254 112),Z3699⟩,⟨Z632,(R (R Z1548 u96 96) u126 126),(R (R Z2537 u81 81) u97 97),Z3876⟩,⟨(R u112 Z821 112),Z1877,(R (R Z2880 u55 55) u64 64),Z3967⟩,⟨(R u82 Z1108 82),Z2076,Z3424,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4104,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1119 82),Z2088,Z3463⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R Z2273 u124 124),Z3722⟩,⟨Z643,(R u32 Z1623 32),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u69 69) u97 97),Z2920,Z3974⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4125,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u32 Z1199 32),(R u34 Z2135 34),Z3521⟩,⟨Z515,(R u60 (R u32 Z1401 32) 60),Z2320,Z3771⟩,⟨Z715,(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),Z3911⟩,⟨Z952,(R u98 Z1943 98),(R u60 Z2968 60),Z4011⟩⟩,⟨⟨⟨Z300,(R Z4152 u126 126),Z300,Z300⟩,Z1256,Z2177,Z3596⟩,⟨(R u67 Z556 67),Z1464,Z2362,Z3813⟩,⟨(R Z750 u31 31),Z1789,(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4036⟩⟩,⟨⟨Z363,(R u18 Z1305 18),(R (R Z2221 u111 111) u123 123),Z3651⟩,⟨Z614,(R u32 Z1504 32),(R u128 (R u112 Z2477 112) 128),Z3858⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),Z2768,Z3953⟩,⟨(R (R Z1074 u69 69) u81 81),Z2041,Z3327,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4109,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1156,Z2096,Z3488⟩,⟨(R u1 Z424 1),Z1381,Z2281,Z3733⟩,⟨Z660,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨(R u82 Z910 82),Z1905,(R (R Z2935 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4129 u120 120),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1214,(R u98 Z2152 98),Z3559⟩,⟨Z524,(R u60 (R u32 Z1407 32) 60),(R (R Z2328 u111 111) u125 125),Z3786⟩,⟨Z722,Z1751,Z2647,Z3915⟩,⟨(R u67 Z963 67),(R u98 Z1950 98),(R u60 Z2978 60),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u23 23),(R Z4157 u126 126),(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,Z1265,Z2185,Z3616⟩,⟨Z565,(R (R Z1473 u31 31) u61 61),(R Z2380 u126 126),Z3827⟩,⟨(R (R Z773 u95 95) u111 111),Z1799,Z2732,(R Z3936 u120 120)⟩,⟨(R u82 Z1012 82),(R Z2006 u111 111),(R (R Z3198 u61 61) u64 64),Z4042⟩⟩,⟨⟨Z386,(R u82 Z1319 82),(R u60 Z2231 60),Z3670⟩,⟨Z618,(R u32 Z1512 32),(R u112 (R Z2483 u111 111) 112),Z3862⟩,⟨(R u112 Z807 112),Z1852,(R (R Z2800 u120 120) u126 126),(R Z3957 u120 120)⟩,⟨(R u18 Z1082 18),(R u112 Z2052 112),Z3335,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4114,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3495⟩,⟨(R Z483 u2 2),(R Z1391 u123 123),Z2294,Z3742⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2597,Z3898⟩,⟨Z917,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,(R u98 Z2161 98),Z3574⟩,⟨(R Z536 u3 3),(R u60 Z1414 60),Z2339,Z3792⟩,⟨Z726,(R Z1768 u3 3),(R u60 Z2656 60),Z3920⟩,⟨(R u18 Z981 18),Z1960,(R (R Z3017 u124 124) u126 126),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z334,(R Z4162 u120 120),Z334,Z334⟩,(R (R Z1285 u73 73) u81 81),(R Z2196 u59 59),Z3620⟩,⟨Z594,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3832⟩,⟨Z777,(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R Z1044 u23 23),Z2011,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4046 u120 120)⟩⟩,⟨⟨Z399,(R u82 Z1328 82),(R Z2245 u48 48),Z3688⟩,⟨Z628,(R u32 Z1516 32),Z2512,Z3873⟩,⟨Z814,Z1867,Z2872,(R Z3963 u23 23)⟩,⟨(R u18 Z1094 18),Z2065,Z3385,Z4083⟩⟩⟩,⟨⟨⟨⟨Z158,Z4119,Z158,Z158⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3505⟩,⟨(R (R Z509 u66 66) u73 73),(R u32 Z1395 32),(R Z2302 u61 61),Z3752⟩,⟨Z703,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨Z948,(R u98 Z1936 98),(R Z2963 u125 125),Z4002⟩⟩,⟨⟨⟨Z288,(R Z4146 u120 120),Z288,Z288⟩,Z1247,Z2171,Z3589⟩,⟨(R u67 Z546 67),(R (R Z1446 u96 96) u124 124),(R Z2355 u48 48),Z3803⟩,⟨Z735,(R u67 Z1779 67),(R (R Z2699 u120 120) u124 124),Z3926⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R u60 Z3091 60),(R (R Z4030 u23 23) u120 120)⟩⟩,⟨⟨(R u67 Z344 67),(R u18 Z1293 18),Z2211,Z3639⟩,⟨Z609,Z1500,(R u112 Z2472 112),Z3841⟩,⟨Z782,(R u98 Z1828 98),Z2755,Z3947⟩,⟨Z1058,Z2027,Z3321,Z4053⟩⟩,⟨⟨Z403,Z1341,(R u112 Z2256 112),Z3706⟩,⟨Z633,(R (R Z1552 u96 96) u126 126),(R (R Z2538 u81 81) u97 97),Z3877⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,(R (R Z2881 u55 55) u64 64),Z3969⟩,⟨(R u82 Z1109 82),Z2077,Z3437,(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4106,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1120 82),Z2089,Z3464⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),Z2276,Z3724⟩,⟨Z647,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R u82 Z906 82),(R (R Z1901 u69 69) u97 97),Z2932,Z3975⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4126,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u32 Z1200 32),(R u98 Z2145 98),Z3524⟩,⟨Z518,(R u60 Z1403 60),(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨Z719,(R u98 Z1742 98),(R Z2644 u123 123),Z3912⟩,⟨(R u67 Z960 67),(R u98 Z1944 98),(R u60 Z2969 60),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z302,Z4153,Z302,Z302⟩,Z1259,Z2179,Z3613⟩,⟨Z557,(R (R Z1469 u31 31) u61 61),Z2364,Z3816⟩,⟨Z751,(R u67 Z1790 67),(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R u82 Z1009 82),Z1985,Z3194,Z4038⟩⟩,⟨⟨Z378,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3661⟩,⟨Z615,Z1507,(R u128 (R u112 Z2478 112) 128),Z3859⟩,⟨(R u32 Z794 32),(R u98 Z1840 98),Z2776,Z3954⟩,⟨Z1076,(R u112 Z2042 112),Z3328,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4110 u120 120),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1158,Z2102,Z3489⟩,⟨(R u1 Z426 1),(R Z1388 u95 95),Z2283,Z3735⟩,⟨(R (R Z666 u69 69) u73 73),(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2154 98),Z3560⟩,⟨Z525,(R u32 Z1411 32),Z2329,Z3787⟩,⟨Z723,Z1752,(R u60 Z2652 60),(R Z3917 u126 126)⟩,⟨Z970,Z1955,(R u60 Z2981 60),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4158 u120 120),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1268,(R Z2191 u59 59),Z3617⟩,⟨Z572,Z1478,(R u63 Z2394 63),Z3828⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1800 34),Z2736,Z3937⟩,⟨Z1023,(R (R Z2008 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),Z4043⟩⟩,⟨⟨Z392,(R u82 Z1322 82),(R u60 Z2233 60),Z3680⟩,⟨Z621,(R u32 Z1513 32),Z2488,Z3864⟩,⟨Z808,Z1854,(R (R Z2801 u120 120) u126 126),Z3958⟩,⟨(R u18 Z1083 18),(R u112 Z2055 112),Z3337,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4116,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R Z1178 u119 119),(R (R Z2116 u73 73) u97 97),Z3496⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3745⟩,⟨Z675,(R u34 (R u1 Z1669 1) 34),Z2604,(R Z3900 u23 23)⟩,⟨Z926,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,(R u98 Z2163 98),Z3575⟩,⟨(R u67 Z543 67),Z1423,Z2348,Z3793⟩,⟨Z728,(R Z1770 u3 3),(R u60 Z2664 60),(R Z3922 u23 23)⟩,⟨(R u18 Z982 18),Z1963,(R u60 Z3085 60),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z335,(R (R Z4164 u120 120) u126 126),Z335,Z335⟩,(R (R Z1286 u73 73) u81 81),Z2198,Z3632⟩,⟨Z600,(R (R Z1496 u95 95) u125 125),(R u63 Z2401 63),Z3833⟩,⟨Z778,(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),(R Z3943 u23 23)⟩,⟨(R Z1046 u23 23),Z2014,Z3317,Z4047⟩⟩,⟨⟨Z400,(R u82 Z1329 82),(R u112 Z2250 112),Z3691⟩,⟨Z630,Z1532,Z2513,Z3874⟩,⟨(R u112 Z816 112),Z1872,Z2875,Z3964⟩,⟨(R u82 Z1103 82),Z2067,Z3395,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4120 u120 120),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1182,(R u34 Z2128 34),Z3506⟩,⟨(R (R Z510 u66 66) u73 73),(R u60 Z1398 60),Z2307,Z3756⟩,⟨Z704,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨(R u67 Z949 67),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4147,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1248,Z2172,Z3591⟩,⟨(R u67 Z547 67),Z1447,(R u112 Z2356 112),Z3805⟩,⟨(R Z747 u31 31),Z1780,Z2700,Z3928⟩,⟨(R u82 Z998 82),(R Z1981 u55 55),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4031 u23 23)⟩⟩,⟨⟨(R u67 Z345 67),(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨Z611,(R u32 Z1501 32),(R u128 (R u112 Z2473 112) 128),Z3847⟩,⟨(R u32 Z783 32),(R u98 Z1829 98),Z2756,Z3949⟩,⟨Z1064,Z2030,Z3323,Z4054⟩⟩,⟨⟨Z404,Z1343,Z2258,Z3716⟩,⟨Z634,(R u32 Z1617 32),(R (R Z2539 u81 81) u97 97),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,(R (R Z2883 u55 55) u64 64),Z3970⟩,⟨(R u82 Z1113 82),Z2080,Z3445,Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
