import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2084689 : Store4 := (node (node (node (node (node (lf 548875) (lf 1908921) (lf 1540279456911474758) (lf 3309881)) (node (lf 43433863667727) (lf 31339772796967) (lf 1135030266232471756) (lf 3342709)) (node (lf 84023517546404981246148614) (lf 56630687883271) (lf 15906660523) (lf 100066161770526)) (node (lf 121506572230805) (lf 1504246261309063182) (lf 139104597410012) (lf 15033172032))) (node (node (lf 11208351879) (lf 7315234829) (lf 48934106603545) (lf 3342661)) (node (lf 7600842271574581174406) (lf 35737953558553) (lf 193520556802128) (lf 95667175669776)) (node (lf 7896026202252887867526) (lf 5973286983) (lf 62129722499121) (lf 524323)) (node (lf 157232243359758) (lf 62127843434513) (lf 3514795) (lf 117661569302606))) (node (node (lf 13490135177) (lf 62125695688749) (lf 136904298930389) (lf 3211609)) (node (lf 1812127763) (lf 103366643826858) (lf 958565) (lf 95667712540696)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 134156727894194) (lf 11677769774)) (node (lf 1008894837821505688) (lf 123709085524113) (lf 3408159) (lf 126458870415456))) (node (node (lf 1155085) (lf 133603213631667) (lf 679963) (lf 3506535)) (node (lf 117108257235091) (lf 175926222979120) (lf 66527500755017) (lf 95667980976156)) (node (lf 102814874558603) (lf 6241755149) (lf 1693419988130267192) (lf 136351656640566)) (node (lf 12282290311) (lf 6241853525) (lf 3309867) (lf 16644980856)))) (node (node (node (lf 1204363) (lf 1342096881098178570) (lf 14564384979) (lf 3375425)) (node (lf 87420906365063) (lf 1396146674501730326) (lf 1135028616360984732) (lf 3449251)) (node (lf 87421443301511) (lf 127008023060679) (lf 15839543466) (lf 113260301500446)) (node (lf 121508719763613) (lf 14027448519) (lf 1139544861982818492) (lf 1982528))) (node (node (lf 13356032135) (lf 1360113478899417126) (lf 66526426882121) (lf 3490121)) (node (lf 10035389090457605750792) (lf 66524816023605) (lf 15101304993) (lf 9664225296)) (node (lf 48932092846089) (lf 5436416009) (lf 1657386792527724592) (lf 15435874339)) (node (lf 10805829783) (lf 53331750363153) (lf 3326217) (lf 131955220676686))) (node (node (lf 2885902347) (lf 35737416605713) (lf 123709622395033) (lf 3375457)) (node (lf 10403094675) (lf 1548349) (lf 1612345848116297766) (lf 10201096216)) (node (lf 7969822190145161576584) (lf 1663051) (lf 1675403389523623988) (lf 136351119769646)) (node (lf 352291) (lf 8265082710607389065360) (lf 3522847) (lf 16913268832))) (node (node (lf 112159850864778) (lf 133053122240658) (lf 6510321749) (lf 3178861)) (node (lf 1237015) (lf 811075) (lf 136905372803303) (lf 10469531676)) (node (lf 837756402579759250) (lf 15906480331) (lf 136905641238713) (lf 13825949774)) (node (lf 127005875364007) (lf 14564368595) (lf 3506479) (lf 127005875364007)))) (node (node (node (lf 4764803079) (lf 12550758539) (lf 14564384919) (lf 3506497)) (node (lf 113811198713999) (lf 100617327796375) (lf 1761487) (lf 3187075)) (node (lf 118207768879239) (lf 127008023044231) (lf 1941613) (lf 126454441230366)) (node (lf 8117288054694580748428) (lf 936862535504150670) (lf 3227907) (lf 14362001475))) (node (node (lf 84122371432583) (lf 96218744414351) (lf 66526963769369) (lf 3490127)) (node (lf 114910844690577) (lf 16711622839) (lf 1013430876934635680) (lf 9664503824)) (node (lf 101715094462613) (lf 99135754527527676485877768) (lf 132506990739632) (lf 2064419)) (node (lf 10671546511) (lf 114912858316945) (lf 3211543) (lf 123159664394326))) (node (node (lf 13624254603) (lf 11879702673) (lf 8265118743802991411352) (lf 3514795)) (node (lf 12013723795) (lf 139100906021021) (lf 128108608413863) (lf 10201374744)) (node (lf 17044376608779) (lf 13758980235) (lf 139104933028053) (lf 12214362166)) (node (lf 1368103) (lf 1728595) (lf 3260709) (lf 2064485))) (node (node (lf 25840603766799) (lf 7852171315) (lf 53332555702301) (lf 3285391)) (node (lf 47832447000599) (lf 1679561) (lf 16712016103) (lf 10469810204)) (node (lf 1286173) (lf 14027432077) (lf 136905574121656) (lf 15436562534)) (node (lf 1450151) (lf 14832836821) (lf 3309875) (lf 1450151)))) (node (node (node (lf 10134560903) (lf 4094042157) (lf 972895731106496662) (lf 3195205)) (node (lf 113811198697607) (lf 100617260679318) (lf 1843297) (lf 83572547584016)) (node (lf 100615985488007) (lf 1035945575462789254) (lf 16980484301) (lf 16912728094)) (node (lf 8117414157133615890572) (lf 53331750412361) (lf 3326211) (lf 16107044931))) (node (node (lf 13490004103) (lf 96768768655502) (lf 119311441764505) (lf 3424599)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 16242229475) (lf 136349106503696)) (node (lf 119307817394327) (lf 13490512009) (lf 134706483716275) (lf 11677491246)) (node (lf 88521223381137) (lf 132506252353741) (lf 3522841) (lf 16242098262))) (node (node (lf 11476885643) (lf 131953275027600) (lf 761931) (lf 3342691)) (node (lf 14161436819) (lf 35738222010417) (lf 127008761233574) (lf 136349643374616)) (node (lf 87421711769747) (lf 6241755211) (lf 138555110105300) (lf 12214640694)) (node (lf 10847144912192639614982) (lf 133604958691475) (lf 3309863) (lf 16913317990))) (node (node (lf 43432789794827) (lf 4094074901) (lf 123709890863261) (lf 3482023)) (node (lf 30238650327047) (lf 1630279) (lf 16175145161) (lf 136349911810076)) (node (lf 103914654638235) (lf 8707854109071898132620) (lf 139104664527069) (lf 2064570)) (node (lf 1515697) (lf 14832803989) (lf 3473719) (lf 1515697))))) (node (node (node (node (lf 9518817198302440800262) (lf 1908873) (lf 1540279456911474710) (lf 3277117)) (node (lf 87420906365067) (lf 31339772698647) (lf 1008927826794610844) (lf 3252619)) (node (lf 87421443301523) (lf 98531217785703672605851654) (lf 15906463915) (lf 12483543070)) (node (lf 103914386186381) (lf 1504246261309030414) (lf 139104597409980) (lf 827456))) (node (node (lf 13355835527) (lf 1433647) (lf 53332287348809) (lf 3211591)) (node (lf 7600842271574514024582) (lf 66524816023607) (lf 193520556769360) (lf 100065222246416)) (node (lf 7896026205551422750854) (lf 7047028807) (lf 62129454063665) (lf 548899)) (node (lf 157232243326990) (lf 62128917192781) (lf 3547567) (lf 123159127523406))) (node (node (lf 1138699) (lf 35737416622097) (lf 123709622493337) (lf 3277145)) (node (lf 3422773267) (lf 103366643826842) (lf 1892455) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 134156727763122) (lf 126455514972206)) (node (lf 1008894837821505680) (lf 132505178546321) (lf 3440927) (lf 131956428636256))) (node (node (lf 86321394720907) (lf 133602945163411) (lf 614427) (lf 3539303)) (node (lf 117108525703317) (lf 581699) (lf 66528037642313) (lf 100066027552796)) (node (lf 102815008776339) (lf 7315496973) (lf 1693419988130136120) (lf 16912924726)) (node (lf 15503646887) (lf 5973385237) (lf 3359023) (lf 2064626)))) (node (node (node (lf 9799024774) (lf 102816082649227) (lf 119311441748167) (lf 3408193)) (node (lf 96216999387271) (lf 1396146124410372118) (lf 1843415) (lf 3473785)) (node (lf 100615985504407) (lf 118210990497927) (lf 15839346858) (lf 117658348077086)) (node (lf 121506572181645) (lf 13893198023) (lf 3162371) (lf 16643981376))) (node (node (lf 7305658333200028598407) (lf 1360113478899417102) (lf 66526426882073) (lf 3359055)) (node (lf 114908697059465) (lf 66524816023577) (lf 15101272273) (lf 113259361976336)) (node (lf 10330573028832560988180) (lf 7047159881) (lf 1657386792259289136) (lf 16107044899)) (node (lf 10805829775) (lf 62128917192721) (lf 3457297) (lf 16242032718))) (node (node (lf 9597722763) (lf 62126769446957) (lf 136904298930329) (lf 3440993)) (node (lf 12013707411) (lf 35738221977629) (lf 1612345848116068390) (lf 113259898847256)) (node (lf 7969822190145161560200) (lf 5302231115) (lf 139104933028083) (lf 16912859182)) (node (lf 417827) (lf 8855378520966094717072) (lf 3178789) (lf 16107044965))) (node (node (lf 112160656171146) (lf 133053390676114) (lf 6510321741) (lf 3244397)) (node (lf 30238650343447) (lf 827465) (lf 132506789404873) (lf 113260167282716)) (node (lf 837756402579759242) (lf 13758980237) (lf 136905641107641) (lf 14362820694)) (node (lf 127005338427527) (lf 14832804051) (lf 3522863) (lf 127005338427527)))) (node (node (node (lf 1543626759) (lf 102266259726474) (lf 14430134471) (lf 3522881)) (node (lf 96217938911371) (lf 101167352135846) (lf 1761439) (lf 3219847)) (node (lf 118209782161559) (lf 1035945575865450695) (lf 1639370194458083372) (lf 131951999451166)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3260675) (lf 15033172035))) (node (node (lf 9731907719) (lf 792729753094504590) (lf 103972048106303450790821912) (lf 3539279)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 1859683) (lf 126453501706256)) (node (lf 119307280507029) (lf 14027399367) (lf 132506990543024) (lf 100067235512366)) (node (lf 720663361889681550) (lf 132505178595529) (lf 3375385) (lf 14362124374))) (node (node (lf 10403045515) (lf 16174686383) (lf 9150593986187708924056) (lf 3539297)) (node (lf 14161207443) (lf 12685099164) (lf 127558852821190) (lf 126454038577176)) (node (lf 2080612379) (lf 13893197963) (lf 138555110105330) (lf 113261912113206)) (node (lf 30239724199943) (lf 5839167571) (lf 3309861) (lf 131956831289446))) (node (node (lf 43432789811215) (lf 4094107701) (lf 139103322218709) (lf 3375473)) (node (lf 30238650327059) (lf 1745097) (lf 15638257865) (lf 126454307012636)) (node (lf 51131384569883) (lf 15906611405) (lf 136905573990584) (lf 16107651184)) (node (lf 1515687) (lf 16443449557) (lf 3326259) (lf 1515687)))) (node (node (node (lf 11208302727) (lf 7315267629) (lf 1777753) (lf 3227973)) (node (lf 113811198828687) (lf 1515577) (lf 53332555800657) (lf 85771570872336)) (node (lf 118209782145159) (lf 1035945575865442438) (lf 139104396091597) (lf 11677319203)) (node (lf 1302559) (lf 62127843434569) (lf 3350935) (lf 1982531))) (node (node (lf 10268844169) (lf 96218677297294) (lf 136903762043081) (lf 3473751)) (node (lf 7674638256168252850312) (lf 103916399648923) (lf 827491) (lf 16912613392)) (node (lf 119307280507017) (lf 14564335817) (lf 134706483585203) (lf 113261375242286)) (node (lf 123705863938201) (lf 123709085556881) (lf 3375389) (lf 136353804124246))) (node (node (lf 13624369291) (lf 1466419) (lf 6241738779) (lf 3359079)) (node (lf 7748434236364146507923) (lf 1441187618913452080) (lf 1908841) (lf 16912678936)) (node (lf 87421711769739) (lf 6241787981) (lf 2039929) (lf 126456051843126)) (node (lf 12282355879) (lf 133605092909203) (lf 3326247) (lf 16242311280))) (node (node (lf 43433863536651) (lf 7852236853) (lf 139103322218653) (lf 3506545)) (node (lf 47830836371463) (lf 47834058006599) (lf 16712016073) (lf 16912711708)) (node (lf 121506840682651) (lf 1695823) (lf 139104664527037) (lf 548928)) (node (lf 1450121) (lf 16443416725) (lf 3506487) (lf 1450121))))) (node (node (node (node (lf 1138823) (lf 1044936280432230536) (lf 1540279456911376406) (lf 3309885)) (node (lf 96216999387275) (lf 1396146674501828646) (lf 1135030266232471708) (lf 3375481)) (node (lf 100615582834835) (lf 98531217821732469624815622) (lf 15235375275) (lf 10603724830)) (node (lf 121506572230797) (lf 1504245711217672206) (lf 139104597278908) (lf 15435874368))) (node (node (lf 11208417415) (lf 26941189316623) (lf 66526963769431) (lf 3227975)) (node (lf 1187857) (lf 66524279136281) (lf 15101305049) (lf 12483428368)) (node (lf 1253401) (lf 5973352521) (lf 1657386792527921232) (lf 13825064995)) (node (lf 1288046537603203086) (lf 53331750395921) (lf 3383707) (lf 13825253454))) (node (node (lf 1812045835) (lf 62126769446959) (lf 136903762026649) (lf 3359067)) (node (lf 5570453523) (lf 103366643761306) (lf 57731273252903) (lf 12483493912)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 133605831098546) (lf 131953073193006)) (node (lf 1008894837821472912) (lf 132506252353681) (lf 3473695) (lf 16242180192))) (node (node (lf 112710479093899) (lf 133603213598867) (lf 1558296054108602394) (lf 3211625)) (node (lf 116558434312338) (lf 614467) (lf 13282160193960349040712) (lf 12483526684)) (node (lf 102815008776331) (lf 14027432139) (lf 1693419987324829752) (lf 1523776)) (node (lf 15503515783) (lf 7852499029) (lf 3440943) (lf 16913465464)))) (node (node (node (lf 1105927) (lf 12550791339) (lf 119311441748119) (lf 3440961)) (node (lf 113809185431687) (lf 101717107957911) (lf 1843407) (lf 3506553)) (node (lf 118208171548823) (lf 127007083520135) (lf 129757540335786) (lf 123155906297886)) (node (lf 121508719730837) (lf 13893197967) (lf 3187075) (lf 2064448))) (node (node (lf 1122313) (lf 1360113478899384334) (lf 66526963769429) (lf 3440975)) (node (lf 97317584773261) (lf 11511308765289750364184) (lf 15101272225) (lf 117657408552976)) (node (lf 10330573028832560988168) (lf 5973286921) (lf 132507057660081) (lf 1982499)) (node (lf 10671579287) (lf 101553310987325458780586000) (lf 3490065) (lf 136353267253326))) (node (node (lf 10403029131) (lf 62126769446929) (lf 136903761928345) (lf 3473761)) (node (lf 14161191059) (lf 35738221912093) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 1269787) (lf 5302214667) (lf 136905641320661) (lf 12483739702)) (node (lf 811043) (lf 8855446076609906966672) (lf 3195173) (lf 1982565))) (node (node (lf 1171471) (lf 3825639475) (lf 6510321693) (lf 3309933)) (node (lf 47830836387863) (lf 696397) (lf 16175145191) (lf 117658213859356)) (node (lf 837755303000948874) (lf 14832771277) (lf 136904835801273) (lf 15033909344)) (node (lf 127005875298439) (lf 16443416787) (lf 3178801) (lf 127005875298439)))) (node (node (node (lf 2617368583) (lf 3288703019) (lf 14430134423) (lf 3547567)) (node (lf 113811198697611) (lf 101167352135830) (lf 1695903) (lf 3416479)) (node (lf 100615985488019) (lf 963883583378350214) (lf 16980517101) (lf 16241639454)) (node (lf 8117414157133615939724) (lf 53331750412365) (lf 3285391) (lf 827459))) (node (node (lf 10268778631) (lf 96768768688294) (lf 103972048137830297449857048) (lf 3244369)) (node (lf 7674566190327676371080) (lf 16711622809) (lf 1594329250314862626) (lf 131951059927056)) (node (lf 88520954929289) (lf 14564270279) (lf 132506722107568) (lf 12483674158)) (node (lf 88521357631641) (lf 114912858284177) (lf 3424537) (lf 126458199326806))) (node (node (lf 11476787339) (lf 132503030849681) (lf 761939) (lf 3162467)) (node (lf 12013756563) (lf 16912982202) (lf 127558852821158) (lf 131951596797976)) (node (lf 2080595987) (lf 113263389532298) (lf 136355885498580) (lf 117659958689846)) (node (lf 56628540203047) (lf 5839151123) (lf 3326245) (lf 16242229350))) (node (node (lf 43433863553039) (lf 3825639445) (lf 123709890928797) (lf 3441009)) (node (lf 47830836371475) (lf 1745101) (lf 136905372803273) (lf 131951865233436)) (node (lf 10478164998020038606868) (lf 14832738445) (lf 136904768684216) (lf 1982650)) (node (lf 1368201) (lf 14564368533) (lf 3359031) (lf 1368201)))) (node (node (node (lf 13355786375) (lf 4094009357) (lf 53332287348821) (lf 3260741)) (node (lf 7600770206283894702214) (lf 35737953558581) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 6715326495144419672198) (lf 1646665) (lf 138554573168844) (lf 12214255651)) (node (lf 1288046537603203086) (lf 62128917192783) (lf 3449251) (lf 16643981379))) (node (node (lf 110511187435657) (lf 1450033) (lf 119311441666201) (lf 3490135)) (node (lf 7674638256168252833928) (lf 103916399583387) (lf 860261) (lf 85772107743256)) (node (lf 119309428007063) (lf 15638077641) (lf 133605898215603) (lf 117659421818926)) (node (lf 123705863938193) (lf 132505178579089) (lf 3391773) (lf 16913186902))) (node (node (lf 13624500363) (lf 1378130076700524562) (lf 761883) (lf 3424615)) (node (lf 1220629) (lf 175926223011896) (lf 66528037642343) (lf 86871887822876)) (node (lf 102815008792731) (lf 7315529805) (lf 66527500640313) (lf 131953610063926)) (node (lf 11745419399) (lf 117661972979858) (lf 3162411) (lf 136355548954736))) (node (node (lf 25840603750407) (lf 7852171285) (lf 139103053717661) (lf 3539313)) (node (lf 47832447049751) (lf 56630687899719) (lf 1117024664621465800) (lf 10603487262)) (node (lf 86322065875085) (lf 43435743043599) (lf 139104664395965) (lf 13825065024)) (node (lf 1908913) (lf 9003002018649834406036) (lf 3522871) (lf 1908913))))) (node (node (node (node (lf 1204359) (lf 1400875) (lf 1540278906820018198) (lf 3350935)) (node (lf 113809185431691) (lf 1396146674501828630) (lf 1135030266232406172) (lf 3424633)) (node (lf 118207768879251) (lf 127007486189767) (lf 15839543498) (lf 10603749406)) (node (lf 103914654638229) (lf 14027448523) (lf 139104060407996) (lf 16107044928))) (node (node (lf 13355901063) (lf 11142049619144025096206) (lf 53332287348761) (lf 3342663)) (node (lf 10035389090457605750796) (lf 35737953542169) (lf 15101305041) (lf 9664200720)) (node (lf 48929945346057) (lf 7047094345) (lf 1657386792527921200) (lf 14362001443)) (node (lf 10805829787) (lf 62128917192777) (lf 3260681) (lf 126457662455886))) (node (node (lf 2885804043) (lf 62125695688721) (lf 136904298930377) (lf 3318163)) (node (lf 10134659219) (lf 102816283967642) (lf 1612345848116297798) (lf 10201071640)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 2007157) (lf 16241770542)) (node (lf 319523) (lf 8855446076609906966728) (lf 3490079) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 102266796662930) (lf 1810525) (lf 3309929)) (node (lf 116558702747794) (lf 680003) (lf 13282196226605860028488) (lf 10469507100)) (node (lf 711654513434574986) (lf 14832738507) (lf 136905641238745) (lf 1523779)) (node (lf 100617059360903) (lf 7852433429) (lf 3457327) (lf 100617059360903)))) (node (node (node (lf 1543577607) (lf 11745452171) (lf 14564384967) (lf 3473729)) (node (lf 96217938927759) (lf 101717107859607) (lf 1843359) (lf 3539321)) (node (lf 100615582834823) (lf 127007486173319) (lf 15168258218) (lf 10604027934)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 3195139) (lf 13825065027))) (node (node (lf 1188989885655097350) (lf 1360112928808026126) (lf 66526963769417) (lf 3457359)) (node (lf 114910844559501) (lf 12416639129) (lf 15101206689) (lf 123154966773776)) (node (lf 84122774184073) (lf 7047028745) (lf 132506990739664) (lf 16643981347)) (node (lf 10671579279) (lf 132505178595533) (lf 3522833) (lf 16913121358))) (node (node (lf 11476770955) (lf 11216124835161333661712) (lf 9150593986187843240136) (lf 3490145)) (node (lf 10403111059) (lf 1423171020843745308) (lf 128108608643271) (lf 123155503644696)) (node (lf 17044376608787) (lf 13893214411) (lf 139104664576213) (lf 12214337590)) (node (lf 1315106070263595042) (lf 8855446076609906933904) (lf 3227941) (lf 16643981413))) (node (node (lf 17043571204103) (lf 4094074931) (lf 53332555767837) (lf 3342701)) (node (lf 47830433718279) (lf 11953940565911115726914) (lf 136904835915977) (lf 123155772080156)) (node (lf 837756402512576650) (lf 15906513101) (lf 136905574121688) (lf 1523813)) (node (lf 1035927981531652230) (lf 14295916693) (lf 3277107) (lf 1035927981531652230)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 14430036119) (lf 3178821)) (node (lf 96217938911367) (lf 101167352037526) (lf 123159665295518) (lf 3383707)) (node (lf 118209782145171) (lf 1035941177416278150) (lf 16175177933) (lf 136350046027806)) (node (lf 8117414155484147122316) (lf 62127843434573) (lf 3293443) (lf 15435874371))) (node (node (lf 110511187370119) (lf 96768768688270) (lf 136903762043093) (lf 3359063)) (node (lf 7674638247921714299016) (lf 136351858475160) (lf 16309346531) (lf 16241524752)) (node (lf 101715631349911) (lf 15638012103) (lf 134706483716307) (lf 11677466670)) (node (lf 88521357598865) (lf 132505178595473) (lf 3490073) (lf 131955757547606))) (node (node (lf 13624270987) (lf 16174686353) (lf 6241804315) (lf 3309923)) (node (lf 14161240211) (lf 16912982172) (lf 127558852591782) (lf 16241590296)) (node (lf 2080595979) (lf 1679437) (lf 138554908754132) (lf 123157516910646)) (node (lf 10846928735012479320070) (lf 133605092925651) (lf 3162407) (lf 136354877866086))) (node (node (lf 25840603750411) (lf 7852204085) (lf 139103322218701) (lf 3457393)) (node (lf 47832446984211) (lf 14228750536) (lf 16712081641) (lf 16241623068)) (node (lf 10478164998020038606860) (lf 15906480269) (lf 1121530463204868280) (lf 16644522104)) (node (lf 1908903) (lf 16443482325) (lf 3424567) (lf 1908903)))) (node (node (node (lf 10134610055) (lf 7315365933) (lf 66526426882133) (lf 3293509)) (node (lf 7600842271574581174410) (lf 66524279136309) (lf 193520556802136) (lf 9663963152)) (node (lf 7895918115861830975622) (lf 5436416071) (lf 1974385) (lf 1523747)) (node (lf 157232243359766) (lf 53331750412305) (lf 3482023) (lf 2064451))) (node (node (lf 13490069641) (lf 35737416622125) (lf 136903762043033) (lf 3539287)) (node (lf 3422724115) (lf 102816351084699) (lf 893029) (lf 86871619387416)) (node (lf 119309428072601) (lf 14027399305) (lf 134156727894226) (lf 123156980039726)) (node (lf 123705863905425) (lf 132506252353737) (lf 3359007) (lf 15033213024))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 680011) (lf 3457383)) (node (lf 86321931657363) (lf 175926223011888) (lf 62129454243913) (lf 10469269532)) (node (lf 102814874558611) (lf 7315628109) (lf 1693419988130267224) (lf 16241836086)) (node (lf 15503581351) (lf 1744981) (lf 3244331) (lf 16913399920))) (node (node (lf 43432789794823) (lf 1499191) (lf 139103053652125) (lf 3309941)) (node (lf 47832446984199) (lf 56630687948871) (lf 15906660555) (lf 95668115193886)) (node (lf 103914386186389) (lf 1504246261309063238) (lf 139104127525053) (lf 14362001472)) (node (lf 1515657) (lf 1761367) (lf 3211577) (lf 1515657))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cda25fc4bf0a25 0x1a9a3f3c247049a 0x1fa63f386a1048a 0xbda3f5c39d06fd) (w 0x1fa429547ed8676 0x1fc6038822a8fdf 0x18243f9c6970cb5 0x1fde34b85be8feb)) (q (w 0x1fee0cf87f98c12 0x19743fec6890bc9 0x1f0426e87c68fff 0x200e21886d29003) (w 0x1a5c304480589ba 0x67c3fc82de900f 0x1f0c21886d49013 0x33c161480b8fba))) (q (q (w 0x184e2d18612901b 0x1a242e1480f85c2 0x200c3e048118cba 0x168430848038fae) (w 0xb0a409c5c705c2 0x1a243434815829a 0x158440cc60d102f 0x19d240ec2e11037)) (q (w 0x14ac40fc6870d12 0x208e19d84529043 0xbda412c4b709a5 0x1a5c2f14827887a) (w 0x1a1c344864a9053 0x158c416c4a31057 0x20c626e855e905f 0x68c419c7f70c91)))) (q (q (q (w 0x20de34b8684906b 0x1a1241cc6970c91 0x20c4263883b8fe6 0x191c2e9483d89ba) (w 0x20fe17781cf0c3e 0xa52420c59f0cbd 0x211614c884383e6 0x17d2403c8070bc5)) (q (w 0xd943f64837906e 0x212634b8672908f 0x1722425c455093d 0x213e0d0884d8b46) (w 0x173c335c6830cd5 0x186a428c1cf0a26 0x19ae17785130cd6 0x8ea2d6c6510b59))) (q (q (w 0x7541144853841a 0x215e10382c490ab 0x178c0d0822b029a 0x20c242cc5a50b7e) (w 0x137412683ab1042 0x216e13082949043 0x217608781e7052d 0x19ca42fc5370a0d)) (q (w 0x53416248619052 0x219612282e090c7 0x1712433c46d0de9 0xa52434c5e70cf2) (w 0x3a414a486b820a 0x21be22e81a090db 0x1bb23f7c4dd0fdd 0x10c4366846d036a))))) (q (q (q (q (w 0x21c625184a1084a 0xb84251855d0a55 0x21ce30486490ce6 0xa1243ac2650015) (w 0x212432d48778546 0xbda43dc52510f3 0x21f61998317075e 0x21fe11b80570a15)) (q (w 0x2052440c8690341 0xb740d088838592 0x16942cf86090b8a 0x14ba2d2c5e30bce) (w 0x1a0c30d45e38a2a 0x221e21f8574910b 0x68a444c54b0a85 0x1d92445c2df0ff2))) (q (q (w 0xb0a446c78d05a2 0x1944327488f85a2 0x1284449c6111123 0x225e33c862e912b) (w 0x17a444cc6510c61 0x22762ce85f69137 0x67444fc8330941 0x57c0b0800a833b)) (q (w 0x191634b86449143 0x228e3b682d10f91 0xbda452c89505bd 0x209a453c47708e6) (w 0x167c2f348278872 0x22a6307822d0bcf 0x5a60b5800902d1 0xa220b5c6970be9)))) (q (q (q (w 0x20642b148ab906e 0x22be0b58608915b 0x16842fd48b18512 0x22d62e382891167) (w 0x170c45bc6890c71 0x18da45dc4051173 0x22fe34288bd8d2e 0x19f2460c89d0b85)) (q (w 0xa2a461c52b0b46 0x48a462c5c71166 0x179411648c7819e 0x168e2d185ea9193) (w 0x1dfc3aa82a30f75 0x1d5421287609197 0x22f432448cd8eae 0x23462d085c6919f))) (q (q (w 0x1d5c3c082a30f8d 0x17fc34985cc91a7 0x193c25045ff839e 0x16542f745a18b42) (w 0xbba2cac5d104ba 0x166c2ea45ef8c2e 0x14c11d459b839e 0x23562a585728bab)) (q (w 0x15d246bc52b0f0d 0x16416048d983ee 0x20a432448db8586 0x128446fc22d11bb) (w 0x238e44982de91c3 0x239639f820b0015 0x142a473c20d0469 0x152c2a048e9841a)))))) (q (q (q (q (q (w 0x23b6342856291d7 0xb7a477c4b70a11 0x1a5c31548f19152 0x132a47ac64911e7) (w 0x152c2b748f78cba 0x23ee44b85c491f3 0x167447b48fd8706 0x23de28d85328b3b)) (q (w 0x39a2fbc7fd0bed 0x68a0c6c3f9031a 0x1ff637f873b11fa 0x1cf447ec8bb0345) (w 0x137426548ff8dfe 0x240e40981a29203 0xb122ffc5ff0559 0x39a2eac20b0baa))) (q (q (w 0x241606483f90302 0x8da483c1530ddd 0x21a40d149098416 0x21f429a490b845a) (w 0x24360fb853490fb 0x243e082825f0529 0x244619d83410a69 0x142a489c59f0ced)) (q (w 0x10943a4491580b6 0xdbc28e49178e7a 0x246e12182e09233 0x2ca430c8610a4d) (w 0xb0248ec04f00aa 0xb2448fc20704b6 0x8bc2fb82849243 0x2496348858a9247)))) (q (q (q (w 0x249e0e780030b96 0x158a494c4db0ac1 0xfd4073492b8862 0x24be30482de925b) (w 0x24c6115880705bd 0x162e2c6858b0005 0x163614488370ac9 0x1824499c2c905b9)) (q (w 0xa8c36c49358586 0xa8c39b49378542 0xb2442b49398e66 0x24f61d982f69277) (w 0x158a49fc1d5045d 0xa944954941854a 0x250e0ea84cc9257 0x143a4a2c59f0bf1))) (q (q (w 0x14224a3c05900b6 0x143a4a4c2070a22 0xb824a5c05500ae 0x9343be494d8546) (w 0x254628a8508929f 0x183a424c8490c55 0x151c2c0459f8b3e 0x25561fb848292a7)) (q (w 0x19da4abc20d046d 0x2566170859f8b3e 0x256e2a382c90b09 0x1c124aec5150b01) (w 0x1b4115495f8546 0x2186430822a92c3 0xa1a4b1c3f30aa9 0x259e16e8965915e))))) (q (q (q (q (w 0x16124a9c51112a5 0x8da4b4c4670a8e 0x251432f496b83e2 0x25162a385828cbf) (w 0xb244b6c5110b0d 0x25c61a1820492df 0x161a4b9c4eb0a5d 0xcdc102497587ee)) (q (w 0x14d43c349778672 0x1d1412186b492f3 0x25f6111824512f7 0x19ca4bdc7e912f5) (w 0xa943c5497f917a 0x260e344865c9303 0x14ca455c8ab0ac1 0xbda4c2c52f03fa))) (q (q (w 0xfac17b4987888e 0x262e21585629313 0xa224c6c25b058d 0x15d24c7c4cb0cbe) (w 0x8042b9499189b6 0x83c11d49938ade 0x17ae46185ea932b 0x185a461c6750a55)) (q (w 0x24961778003124a 0xbda4cbc57d0ab1 0x12cc2a04999877e 0x267613082989337) (w 0x16024cfc261058d 0xa8436049a187e6 0x75436949a38e66 0x269e2be82d6934b)))) (q (q (q (w 0xc524d4c03f05ed 0x238c24f49ab866a 0x121417a848691c7 0x121e1d584a2890b) (w 0x19ea4d6c1650e69 0xfdc29f49af8ca2 0x26ce213849e9363 0x26d627d843b0add)) (q (w 0x26de39980710d45 0x73a4dcc5850e95 0x100a2cac2710b2a 0x2a4ddc19f1172) (w 0x20fa4dec1170236 0x20cc24f49bf8442 0x67a4e1c19f1383 0x9842a249c581da))) (q (q (w 0xd2c1a68924938f 0x272e46081a29393 0x14ec2aa49cd850e 0x22b645682dc939f) (w 0x14fc26d85470abd 0x13a429a49d189a6 0x101446784a293a7 0xbbc442863493ab)) (q (w 0xf4c4924885875a 0x110c17b49d787aa 0x11044c349d98892 0x26661dc8998930f) (w 0x6844edc8330945 0x277e039839f13bb 0x1374218882d0ac9 0x25ae4b5823a905b))))))) (q (q (q (q (q (q (w 0x15024f0c9af0c9d 0xe9c29249e384c2 0xaa40e749e589be 0x279e16f82dd0496) (w 0xb1429a857b0a39 0x15140f1826703e2 0xccc1ee84d50a7e 0x142418a82f3066e)) (q (w 0x7dc26c49e9896e 0x12dc4f6c4d313d7 0x27c62a7874a93df 0x104c184853f05ee) (w 0xd4402d89ef13d2 0x2425b850f06a6 0x1514108826693d3 0x27ce00484b713d2))) (q (q (w 0x3ac20c84390d81 0x17ec14349f581d2 0x16dc2a1865104b6 0xa9420c812d07e6) (w 0x27d4360811d0862 0x150a2dbc7330dfe 0x15fc1fe49f784b6 0x1cd42a78211058a)) (q (w 0x10e420c812f0e96 0xc5c01680090b6e 0x4be39f849713e6 0x18dc34b85b30259) (w 0xa9407885b7880a 0x1cf401687330d82 0x6dc0d949f98926 0x23d41bf49fb8106)))) (q (q (q (w 0xec35049fd8946 0x156c48b89fd073e 0x1d0c249873d05fe 0x22ce459863c93ff) (w 0x245c17f89ff13f1 0x1cfc09784930e7a 0x156c39d89f30e86 0x10ac15285b693f3)) (q (w 0x16de07e802d0d82 0x6944ffc461080d 0x18bc33c85c50c76 0x1a8403983851403) (w 0x3f417f85b70076 0x123c24586ff0e7a 0x1cec4f9874313f2 0x11b437045b78e66))) (q (q (w 0x1a843248063093e 0x1b4039869700be 0x96c14389cd0bea 0xfcc29f85430a02) (w 0x122c20c873f0836 0x151c4fb49f981d6 0x17ec2b189f7850e 0x18f434b86510d0a)) (q (w 0xbfc21584050c6e 0x47407589f90e7a 0x27cc3a180090dfe 0x27e639986c1054a) (w 0x14d428080ad00bd 0x1d1429f81b30d42 0x136c0368393073e 0xe141bf87eb0a8e))))) (q (q (q (q (w 0x1a14316892b0aca 0x18dc31c86970d12 0xbfc21580f1080a 0x123c39e81210e7e) (w 0x1b0415289f90926 0x1ccc4f987430012 0x1a5c2dd8174815b 0x67c16285bf0592)) (q (w 0x54c236850104ce 0xfec370853f0a86 0x1cd206ec0dd01c6 0xa1c164825b0586) (w 0x194430485fb05ba 0x67c2df85c70d2e 0x24e4090c6e102a6 0x3740a581b90e6e))) (q (q (w 0x14b41e340dd8e66 0x27321e3c0b3016a 0xfdc036854304b6 0xbd40318191078e) (w 0x4c409b87370242 0x1ccc00480dd0536 0x23ec0d140dd8e7e 0x1a84039839f0702)) (q (w 0x10e439f841901ba 0x1ccc39d848b13ea 0xdfc47d819e8243 0x12c4370839302a6) (w 0x110c0a183f901c6 0x68c47d83848263 0x4c40df86a100e6 0x125c09180fd05fe)))) (q (q (q (w 0x2437f81210e7a 0x2b42db87430e66 0x48639d89f3062e 0x27ec350839f13f9) (w 0x1d2a098c48f0e7e 0x16de3a283f98a2a 0x18e4344862d0fd6 0x245c09880e9080a)) (q (w 0x123c39e873f05fe 0xc5c05681210926 0x156c39d89f30e86 0x17ec4fb892a815b) (w 0x18f434b86510d0a 0x10ac07884050c6e 0x123c39e873f05fe 0x1b044fc82a50926))) (q (q (w 0x48639989f30e86 0x4be2458493025d 0xe7c23184590339 0x4bc06e86a100e6) (w 0x1bfc39f841913ea 0x1ccc249848b0872 0x27cc18b8121015a 0x14d43a240dd8e76)) (q (w 0x1ff4097c3930742 0x1a84039820303f6 0x4c637f873b0076 0x67c0cec8c1050d) (w 0x150c0a9825b0b77 0xa6c07183fb0dc2 0x25ea31cc1490286 0x24e4039890307f2)))))) (q (q (q (q (q (w 0x18e40df86a10e6e 0x48c07e84430262 0x1ccc00486ff092e 0x1cf417f83170242) (w 0x27cc3a1873b01ba 0x194433d89e48263 0xcc429a86290e8a 0x13841cc820303f6)) (q (w 0x3fc4fd89c90792 0x1c6c39c80e901ee 0xbfc1ef82f50e82 0xb4247873f0e76) (w 0x110e1cf89d48663 0x1444198803b0d42 0xc5c09080ad0e66 0x1d0c39d873d05fe))) (q (q (w 0x123c39f891713e6 0xcc62ad80dd0262 0x1a5c2368649093d 0x101403186370dc2) (w 0x27ec04180e9078e 0x1cfc39d82ff036e 0x192425143c7891e 0x131c32d86970c53)) (q (w 0x13843238657096a 0x3fc00189c90b2e 0x27541cf82ff01ee 0xcc41e386a1073e) (w 0x4c4247873f122e 0x48406e873d05fe 0x1c6c39c855b015a 0x10c1ef82f50e82)))) (q (q (q (w 0xc5c39d87430e66 0xa6c14340ad93e6 0x198426384db0ae2 0x101431e86510bf6) (w 0x3de12d873301bb 0x3dc22280f10d81 0x106c21b873d05fe 0x14fc2a184b31326)) (q (w 0x3de3a187330a9a 0x1cec07b80ad0e91 0x1b41c840ad93e6 0x12544ea88ff0726) (w 0x123439f84910e7a 0x194c42689c48243 0xe4c37084a302a6 0x21c02f839100c6))) (q (q (w 0x123439f84910e7a 0x100a02fc4950dfe 0x172431b819f08c2 0x194c32486150d2e) (w 0x16da198c0fd0263 0x17c3508331090e 0x264c20d84450d82 0x1cfc2a6853f0a02)) (q (w 0x1cf424a86ff091a 0x26bc292405f8922 0x128c3a2864f09ba 0x21c1c88393076e) (w 0xf1e246873f0e86 0x1b420188b90345 0xe4c1d2839113ae 0x1ff619884a28c73))))) (q (q (q (q (w 0xc041e386a10c72 0x1c6c39c812105fa 0x1d0c02185110e82 0x1bfc07e848d0e7e) (w 0x245c248873d092a 0x1cfc248805f0e92 0x2b42488319091a 0x1ff202fc9f30e66)) (q (w 0x2b62a689930836 0x245c090c9db033d 0x3f4246873f015a 0x124439e84950dfe) (w 0x124418c83910726 0x14c0a689f30e66 0x10dc4c940ad80be 0xe7429242fd8a9a))) (q (q (w 0x14543a284dd0603 0x16fc34b86730e96 0xbf43a4819f0a22 0x122c37f873f13ea) (w 0xf1e39d87430926 0x111436080f101b9 0x150c12d89930836 0x37639987430a9a)) (q (w 0x3f431cc8bb033d 0x22ee0cd84968ffb 0x26b437f48c18932 0x13742db48c19182) (w 0x67a2dbc661098e 0x3f42db86510b8e 0x230439f848f0dfe 0x1cf417f80dd0e92)))) (q (q (q (w 0x12cc0a68733078e 0xc5c02f80590a1e 0x27cc3a180ad0e76 0x2b6108899e80bf) (w 0x78c06ec4ed09a9 0x171e1cc84a2878f 0x150c460c2610e69 0x195c25a84c691ff)) (q (w 0x17c0568734935b 0xb042a782d6935f 0x1cd445082610a86 0x17e02f89af00b2) (w 0x13fc4d7c9f10a7d 0x1404163405f80be 0x13fe39a88750a8a 0x3544edc9f10a85))) (q (q (w 0x17e02f800b09fe 0x1b8227fc3170831 0x11b43a589f385a2 0x127c4dcc9b913eb) (w 0x1cd413087330662 0x3da4fbc4950dfe 0x1cfc4fb873b11fe 0x264c20d898707e2)) (q (w 0x153417e85430e7a 0xa6c45640f785ea 0xb240f087370526 0x14042a182c10a8e) (w 0xa5a4fbc9c704c2 0x1cd24fcc1e1055e 0x119c4dc49f793ee 0xcc6198849e9373)))))))) (q (q (q (q (q (q (q (w 0x1ccc39a89f11372 0x1bfc39f891713ee 0x124424a848d0e7a 0x267439a4a038e92) (w 0x27dc20d84190052 0x27de02f8005137a 0x281624f89e10a49 0x1d144dc84dd073a)) (q (w 0x14443a585150a9e 0x6e40354a078e6a 0x1a8412b80b70176 0xe4c1ce839f0e8a) (w 0x193c13389b90942 0x150c25985b70ca2 0x7401189f10a7e 0x1b04088841905f2))) (q (q (w 0x27dc503841b0862 0x1417a848b0e7e 0x27de39d805f000e 0xe54310c62105dd) (w 0x282e0a286c09413 0x1d2448b8a070e75 0x1cd413089da940f 0x16dc25989ae93b7)) (q (w 0x12c423a806a941b 0x1a840df8031016a 0xe141c9806d00e6 0xf5436089c906fe) (w 0x101c20d84290856 0x1944318863d080a 0x276c39980fd141a 0x281c39f848f0dfe)))) (q (q (q (w 0x1cec4fb873d05fe 0x1ce407b87491406 0xf7c17a87410e36 0x1d0c02f800d000a) (w 0x14740f280dc81ef 0x12dc29f854f01bb 0x17e02f80f705ea 0x159207bc1130d81)) (q (w 0x1d1426e84c71076 0x20e42fa46318e86 0x131a41cc49f0beb 0x3c44ea487b90f6) (w 0x13741ce887a93b7 0x280e328863c93ef 0x1492503c21110e9 0x13744188a0d903e))) (q (q (w 0x17f2507c7430e8a 0xe7450745fd8c2a 0x17f41454a0f8e8a 0x26be25b89ae9423) (w 0xe42509c39d0a51 0x127a18cc4910632 0x14643a54a158836 0x17c50cc2f7142f)) (q (w 0x286e130873280bf 0x100250ec3ed1325 0xe7417f852512fe 0x19e432684a292ff) (w 0x287e29286778cee 0x2872510c0fd033d 0x185a50ec2f7130e 0x185e17786550d22))))) (q (q (q (q (w 0x288e02f83d71431 0x152430f86470cfd 0xe8c13b8a2585de 0x2794292855f0aca) (w 0x279626e86730d0a 0x289e4ce82611085 0x3a407e87330e6a 0x1a5c31b84031453)) (q (w 0x1cec24a86ff13ca 0x1d2448b84dd12fe 0xf7c1f483ed1326 0x288c39e8a1705ee) (w 0xf4428887410e72 0x25fe3a2874300be 0x1a824f2c4dd098d 0xe4c09784b1037e))) (q (q (w 0x185a097c48d0e76 0x149425a83970736 0x1a5c32886730b6e 0x1c6c39c86370c7a) (w 0x16de26e85110e82 0x1494293823d025d 0x28ae0fc82968c7b 0xdfc265812f03a2)) (q (w 0x19cc34b862b0cb6 0x1b044e487330c7a 0x3a407d80f501fa 0x100420384290856) (w 0x1d2427e84dd0b6e 0x28741ef83e907d6 0x1c6c39c8a1705ee 0x17c1e885110e82)))) (q (q (q (w 0xbfc24786ff0e8a 0x122c39e848d0e76 0xfe43a1897f0e7e 0x13540f98574825f) (w 0x78c26a45b789e2 0x264a50bc4f112ff 0x14642a582f707d2 0xbba50ec05f0e96)) (q (w 0xa418a461b8c36 0x28be2698a2d89aa 0xc3c2878a070e69 0x1492518c4b70716) (w 0x1cec517839d09b6 0x28641f685411462 0x100431b86970ce6 0x1444209873d122e))) (q (q (w 0xbe43a2805f07a2 0x4bc25b8a1d13da 0x287615c82669433 0x3742a0850f0b0a) (w 0xbd41f683eb06aa 0x1c013829707ba 0xc540fb8201000a 0x17c511848d145e)) (q (w 0x1cfc09784b713da 0x160202fc3f91432 0x3ac090412f8a96 0x106c21f81530d82) (w 0x4bc23f89930dc2 0x23fa1fcc74b0a96 0xfe4399874b0a96 0x1cfc37f873b073a)))))) (q (q (q (q (q (w 0x17c24584930922 0x26b21fcc74505ee 0x275c2cb84df0c8e 0xd341ea80130006) (w 0x1fac1c18401080a 0x1a5c330862b0c6e 0x127432786490ca2 0x1b02009c39d05fe)) (q (w 0x127226fc40501da 0xc6247fc405119e 0x84c39d800500aa 0x142c39f82b90026) (w 0xd9c1b684770836 0x160c2a1899308ce 0x1cf43a5854b025e 0x1d0438d873907f2))) (q (q (w 0xbdc1ab874300be 0x187c17740138e8a 0x151c259853e87f3 0x28662ac853e935b) (w 0x18b424e84590fd5 0x197434b86890c92 0x230a32ec39d0cb6 0x144c34488c38436)) (q (w 0x157c50786690d0e 0x14fc32a85470d22 0x1c6c39c84b3096a 0xe743a184dd0e82) (w 0x197426345138e8a 0x19763a2874309ba 0x1972334c2ab05b9 0x288e39d82ff0a26)))) (q (q (q (w 0x19aa518c93905b9 0x10bc216866b8436 0x19cc31485250a56 0x18a626e87410e72) (w 0x1274519c82b0abd 0x161c2c184670a8e 0x18444ce8a30946b 0x193c0cf865101d2)) (q (w 0x1b8439b849d02a6 0x28d416482d113ea 0x137428984c903a2 0x1cd432d85bf0e96) (w 0x1d0c1ce86290d2e 0x84428545138e8a 0x444083800b06a2 0x12d426382f90832))) (q (q (w 0xbbc30f86470cae 0x10c4217842d0d82 0x1ce439a85130836 0x196c26e87410e36) (w 0x1d141ce86290d2e 0x1bfc39d874306ae 0x122c24984910e7e 0xae42c145138e92)) (q (w 0x119c24f4a378a86 0x161c4fa849e9473 0x1a1c344864b1472 0x1cd451b85470abe) (w 0x288c26e834f0a16 0xd5c3a189170e96 0x144c39e87490e8a 0x142415c87348d0f))))) (q (q (q (q (w 0x288e41e84b30a8a 0x1a5c30489e70e6d 0x195c25a84c70cb6 0xbbc30f86470ba6) (w 0xb245118429083e 0x229c2c085870a8e 0x123439d82ff0e96 0x1c6c39c86870e7e)) (q (w 0x1d2426e83570e82 0x144c39e87430e8a 0x4e02f82f70026 0x14ba289c3bd0a65) (w 0x187e097836d09ee 0x1cc1c088f50941 0xacc42d465b873e 0x17c30f874a8d0f))) (q (q (w 0x1cd230fc01305ee 0xe024f3c15313e6 0x288e25089f388b2 0x1a5c33c86490c5e) (w 0x279c0d085bf0b8a 0x1bfc039874b0b0e 0xf4c4e445bf8926 0x1004270801707aa)) (q (w 0x18dc26384cd06fe 0x194434b86610c56 0x127447f864f0c92 0x21b449c44e185fe) (w 0x1cdc45689d50536 0x161c2a385390592 0x245c17f874b0b02 0x1cfc35085bf0e7a)))) (q (q (q (w 0xdb41de873b0a0e 0xe4c1d783651332 0x17c30f8749130a 0x4e00982f70e86) (w 0x18bc33c85c50341 0x187e03983830b7f 0x4bc315c3f11325 0x4c2a6805f0e96)) (q (w 0x18de51887368c5f 0xd5234bc0e307f9 0x21b6284850700ba 0x28c63a189e50e89) (w 0x1cdc49c82ab01ed 0x28de239858081ef 0x28dc3a54a398a9e 0x14fc259865c946f))) (q (q (w 0x1d2a32ec74305fe 0x1ce427084670b02 0x26141c987410e36 0x1cfc48b865d1477) (w 0x1d243a1873b146e 0x197629f84b30e7a 0x119c19888c10e65 0x1cfc48b874b0b02)) (q (w 0x197424a848d0dfe 0x17c009862f0a86 0x197600989f10e7a 0x67c17c80e90831) (w 0x185433085c91462 0x128432786530ca2 0x16044f3846707e2 0x1d141ce874b0b06))))))) (q (q (q (q (q (q (w 0x1cd413086368b93 0x128432786510c22 0x160c2c082c908ce 0x17244c283930e96) (w 0x27c437f87490a86 0x1cfc39d886d0966 0x197424584930922 0x17c00982f50c5e)) (q (w 0x172644c83828027 0x1602317c4670939 0x193e3a58637914e 0x84a328c2ff0fd5) (w 0x161c3a5465d8572 0x27c61c984a29183 0x23024d7c9af0025 0x23bc2a2805d0cba))) (q (q (w 0x141c4d782f706ce 0x4e009805f096e 0x1322460c4e90a5d 0x22fc20049af83a2) (w 0x28f615588ac946f 0xb8251fc0730341 0x941494a418542 0x1cc3504a43852a)) (q (w 0x291e06580e6948b 0x13924cbc3f7132d 0x13042a444e5897a 0xc1617183048a93) (w 0x139a104c1c90411 0x72c12e44e7897a 0x75e0e381d684bb 0xc0a0ecc1c703b1)))) (q (q (q (w 0x73425a430385c6 0x12d60498994839b 0x16524cac10f13f1 0xb944e445958982) (w 0x275e17389d69393 0x13824edc42713b5 0x165c00144e1884a 0x16662cc80028b2f)) (q (w 0xa2c7c58f0005 0x164c00145918b22 0x164e2e581ce8007 0x73a2e5c5cd039d) (w 0x17440e745cd8b9e 0x73e2e981ce8b9f 0xbba2e8c61905dd 0x1a542de42ef8c3a))) (q (q (w 0x16d634485b48b7b 0x16ba2d5c6790b55 0x18542dc45af8c2a 0x174e34886548b73) (w 0x17722ebc6910bad 0x1a4c2c745dd8d22 0x172e34985ca8b1f 0x18922e8c6930ba1)) (q (w 0x1a0c2c846158d06 0x173634185cc8b23 0x169a30cc6830c35 0x19c400145a78ce2) (w 0x173e33885ce8007 0x165a177c67105dd 0x191c1fc45978c8e 0x16a630385a887f3))))) (q (q (q (q (w 0x17ca2edc6070bb5 0x181c2cc45f38c0e 0x12ec17481cc8b33 0x12ee1f689ce839b) (w 0x24522cac1cb0b29 0xfb4327460780b2 0x186e009805f05ee 0xfe230ec05f0c9d)) (q (w 0x18f2214c429083e 0x1b0416f837f0a42 0x10ac30988990cea 0x20f433186611306) (w 0x123439d82ff1462 0x1d1426e848b0e7a 0x28dc41845218e86 0x148432b81cc8c4b))) (q (q (w 0x13f4312841b0852 0xbfc39c87410e8a 0x122c39e848d0e76 0x1cdc4c287490e86) (w 0x1d2c161854b0592 0xd241b283670e6a 0x18742a385370a0e 0x35c1ab83d100be)) (q (w 0x186c17a83dd01b2 0xf72290c48b0026 0x186e06c800b0622 0xf74003831513d5) (w 0x1234517835505ea 0x23bc283805d0916 0x17c0098521096e 0x187614682668a43)))) (q (q (q (w 0x14ca312c023062d 0xaac170463d86e6 0x193e06988448c8f 0x14a232ac6730fdd) (w 0x17c2338c2df0b3e 0x22fc20145f18b2e 0x205c2b246798ac6 0x1a260a98a208d07)) (q (w 0x26c2348c51b1309 0xfb42a2469387d6 0x13c0c843ed8a82 0x46408a800a8d2b) (w 0x22fe4898528907b 0xf724d8c0d307b9 0x8f416f49cf81b2 0x27e640c856493d7))) (q (q (w 0x8f426d8a3785c2 0xe02524c5330a5e 0x1cc1d085bf8b7e 0x29360a989c49497) (w 0xa524cdc25b1335 0x240a527c263022a 0xf442014a5181fa 0x2956188800a94a7)) (q (w 0x26ea52bc1f10525 0x184c16e4a5981da 0x19e6078867894b7 0x2976292884906fd) (w 0x1bfa52fc5110a0d 0xb442c24a61833e 0x3dc1558a0a94c7 0x1d0a505c7370536)))))) (q (q (q (q (q (w 0x54c3704a6593da 0x29a6078840294cf 0x19e2535c0210015 0x14544364679854a) (w 0xb744ad856294db 0x184c538c68514df 0x1392539c63f117a 0x2992272c5cb0cca)) (q (w 0x14aa2e5c2f905fe 0x299617086658b3e 0x193a332c66505bd 0x191c360464f81b2) (w 0x6f40dd87370fd2 0x65406480e48c8f 0xd9c2834a758332 0x14dc51d874294ef))) (q (q (w 0x17c3a484b3096e 0x29dc4364a3b8026 0x26141b6895c94ef 0x27d42c34a798a6e) (w 0x12dc2e54a7b88ce 0x10042e5c2ff0e86 0x27b253ec01307a2 0x23bc25b821114aa)) (q (w 0x295600983db00be 0x15942c0818d1415 0x20c426e8547146a 0x1cf41ed8a550e86) (w 0x192c45e881714fa 0x1d141ce849d0c92 0x282e009805f0e92 0x21b428383651309)))) (q (q (q (w 0x257253fc05f146b 0x29fc29b8a791312 0x17c0098a7b1416 0x1d1c3a5873b0e6a) (w 0x136c0e884d49313 0x2a06448849c9417 0xbda4c4c9890e7d 0x161c541c47d08fe)) (q (w 0x54c4f386e1150b 0xdf4322846493cf 0x1fdc3f981a11462 0x124c37f862913ce) (w 0x1d1452a839d0e86 0x17c3a5873b0e92 0xf5c17b835707a2 0x29e453f4a878026))) (q (q (w 0xfe432b81cd150e 0x4c1eb82f706ae 0x1ce43a0873500be 0x1d24216842f122e) (w 0x1cd2543c74b0e8e 0x2a263a3805f14f6 0x1a5e2a783d70d2d 0x1cfc4c48a89150d)) (q (w 0x9dc42849898e96 0x28142b2852b0436 0x29543a1883109ba 0xfa417b844f06ae) (w 0x205c3a387350026 0x1274326864b1226 0x106c3a4871b0e82 0x2a2439f8745073a))))) (q (q (q (q (w 0x2a1e3a5873b0e7e 0x4a4d0c3f11341 0x268417b8a7f14f2 0x2a1c3a5874700be) (w 0x13ac26949899312 0xbc44364a878612 0x2a1e25b8a869513 0x2a2e19b83330a5d)) (q (w 0x2a36299833d0a61 0x141a547c4b71431 0x9dc2a44a91896e 0xf5c29f4a938aca) (w 0x2a4c2af4a958a9e 0x2a5e01e81489527 0xa5a54cc30909ad 0xdac05a4a9b83c6))) (q (q (w 0x3a40868a60953b 0x14ac1af866a821b 0x127a335c4dd0a4a 0x2a7e16e8a619126) (w 0xa52550ca5b0ca5 0x151c2a04aa3855e 0x2a9e26d8824954b 0x2aa626c833709a9)) (q (w 0x2aae2a1857d0585 0x1d14556c4f90bc5 0x14ba557c393073a 0x217c4ae4ab18726) (w 0x13e4297485f8a2a 0x2ad627087429567 0x127251dca3b14fd 0x192c1bf8ab788b2)))) (q (q (q (w 0x100431d88b7112e 0x12cc25b8ab49573 0x1ce43a0886d14f6 0x27a253dc37b0e36) (w 0x9940f2800b140e 0x4c25b85451552 0x13744d6887a93d3 0x27a43a18a0f05fe)) (q (w 0x29ec28885150e8a 0x26b600982f1155e 0x257429b8a8914fd 0x172c55c49e98a2a) (w 0xf444f48745073a 0x1cf43a4837b135a 0x1d2c3a38735122e 0x2a441b3886c8b97))) (q (q (w 0x14e42c149ad896e 0x21b4168815d0586 0x283e17882f30906 0x12641bd85151476) (w 0x1d0c18684d29477 0x136c26e8a070a02 0x57450282c50586 0x283c24185110afe)) (q (w 0x22f453e82f105e6 0x1d141ce849d0c92 0x172c23384971476 0x245c39a87470e96) (w 0x12643a4837b0e7a 0x283e18582f68b97 0x1a0425f82ed1525 0x86c13b859b0cde))))))))) (q (q (q (q (q (q (q (q (w 0x205c29588310aca 0x2814326864b1226 0x67a10dc4dd093a 0xd042f14277913e) (w 0xa9414342ed8676 0x96c13087330cdf 0x1c6c3a0821a9477 0x29ee3a28743073a)) (q (w 0x19d433f88171525 0x11ac234866b07f2 0x185a335c4dd0436 0x27dc52e81cd0696) (w 0xb724fbc39d09ba 0xb2439b89391036 0x206e2c085870a8e 0x28c425f89831185))) (q (q (w 0x13ce2798824897f 0x117408648c38612 0x19ec42688910942 0x206c28885250cfa) (w 0x2914481410d8226 0x8f412b80e901ee 0x2a2c54687370832 0x14544f4801305da)) (q (w 0x7024f4c74906f6 0x14ec168881b1546 0x1d0c2c0858709ba 0x295402f8989082a) (w 0x1d2c24c87490026 0x1d2a4c4c7450926 0x43621886c1021a 0x1b40e689af0055)))) (q (q (q (w 0x11641fc83810cae 0x12843f988f308d6 0xc7439c8741006e 0x26e429d82c0806f) (w 0x2c10884a113ea 0x19cc33d8891006e 0x1d1c39a85110a4a 0x14dc43649b9873a)) (q (w 0x10641ed89b90b02 0x1d2c461874305e2 0x26724dcc37b0e8e 0x206c29c89f59086) (w 0x27dc288858110da 0x1b0408689b905f2 0x19ac20d842d0862 0xc74461874309ba))) (q (q (w 0x1d141ce898905e2 0x1d0424986ff13d2 0x1d241bd871b0e72 0x172c3a3874b0e6a) (w 0xf5c53c82f6821b 0x19ae28a801314fe 0xb1240dc5370b05 0x26e6108898982c2)) (q (w 0x195c33681cd097d 0x10b41ab89f707f2 0x29ec17b84dd085e 0x4c52a83d70e86) (w 0x1cd43a487390e82 0x12fe3a2839d0e8e 0x1192336c2d11371 0x1fdc32281a106fa))))) (q (q (q (q (w 0x1d0c1ce83570c52 0xf5c4d6874505ee 0x19ac25f89e707a2 0x1d241bd801300be) (w 0x434233874b0e8e 0xdf62e584930dfe 0x3dc232c60905c1 0x5340cf87f70e6e)) (q (w 0x8f429c80e90586 0x2a3443685830832 0x1d2428a8a8b05da 0x2a07bc2d105e2) (w 0x36a25fc111020e 0x2c43a815f01be 0x1b0425f84190616 0xe7410d841b0862))) (q (q (w 0x1c6c3a080f70e8a 0x124c37f84670e92 0x172c3a388c30e86 0x1d2c16889b906f6) (w 0xbcc24c82f10906 0x3de39a810d06fa 0xda25fc81b10d9 0x19cc33d86c11122)) (q (w 0x86c292842d0862 0x14543a2839d09ba 0x105400584bf0a22 0x26e407b83db0826) (w 0x230c241874305a2 0x119c1be82f105e6 0x1cd43a3874b021a 0x1c6c3a084990b96)))) (q (q (q (w 0x137a01bc74906f6 0xf7207bc41b0892 0x1002086c3550012 0x20943a1421b85fe) (w 0x1a84039838305fe 0xe4c1e0833d0666 0x21b427584b886fb 0xa4a25fc5150bc6)) (q (w 0x172e0e884df84c2 0xb84265829b1272 0x19f433986130fe6 0x137439b87ef0fd2) (w 0x3c407781d68c53 0x196420284cb0bb6 0x1a140e688bd0fe6 0x137415585650c62))) (q (q (w 0x216a077c7450e86 0x1ccc07481d78536 0x54c344819f05c2 0x198c309884d0e6e) (w 0x1d0c37082ff098e 0x136c23d823d0966 0x12c4299886d135a 0x1cd417685150bc6)) (q (w 0xbc43a5837b077e 0x122c39e87470a42 0xdc39f848f0dfe 0xdf61be85208bb7) (w 0x209447986550e85 0xcf41e0833306fa 0x2a921bec5210726 0x28ec26388310966)))))) (q (q (q (q (q (w 0x22f42fe88410d0a 0xbfc07b863f0c76 0x2094076874309ba 0x112419a83410d82) (w 0x12c207bc5210836 0x9941ee437d86fa 0x12dc2bc853f0a82 0x31c0734449935a)) (q (w 0x3ba063c1490296 0x31c077c6c10856 0x1d241a282010e6e 0xe84314434585e6) (w 0x291c55546298d42 0x9c0b383dd0286 0xd1c18d8005000e 0x3bc318c2f3007a))) (q (q (w 0xd1425387370c52 0xbcc224874305fe 0x3dc1be847b06f6 0x1d2424786ff0e6a) (w 0x122c39e85db0e8a 0x1cfc3a587470a42 0x2ab43a540ef806e 0x1cfc3a38521077e)) (q (w 0x256c16e40f7806e 0x1d0c553852a868b 0x171417c82ff1226 0x54c1d08a3f0c3e) (w 0x6fc3f486e10d42 0x1d1c01b873f0376 0x205c4e8437d81de 0x27143a185c3096e)))) (q (q (q (w 0xf4423082f905fe 0x10ac3a38403080a 0x67a224c0ed0e92 0x184c426864714ce) (w 0x1b0407684490c7e 0x1d2424786ff06fa 0x1d1407780370e7e 0x122c39e40ef81ee)) (q (w 0xde01b873f01de 0x141a077c29b05b9 0x10dc17b40f78a2e 0x13bc269437d8876) (w 0x134c19a8a2e886f 0x113422282f68893 0xfc41b687ec8bb7 0x191628b852e8c53))) (q (q (w 0x9a2323c51905ed 0x195616082c501aa 0xa62335c34914bd 0xe4c4e946a184be) (w 0x1c6e15885748dc3 0x7e42ba474189e2 0x1fb628a84f70a62 0x1cca3f7c03b0291)) (q (w 0x26642f1481b81e2 0x256e1c985a09273 0xe4c1ce85e30e89 0x274e1c9853493a3) (w 0x19124d5c0271355 0x102c00946459332 0x209425b83350892 0x17c4d6812e93cf))))) (q (q (q (q (w 0x224c251405f89de 0x27a644884a289df 0x268a4fbc2610585 0x1cdc16e829b10b6) (w 0x127c32986130e6a 0x160c20684670592 0x10fc28c8013025e 0x106c39f837d0876)) (q (w 0x1d1c3a580370a96 0x12cc42084c68877 0x36420085410c76 0xf441f483dd05fe) (w 0xd0402f80130e86 0x152c20d837b09b6 0x98440d405f8e7a 0x4c2a1844d0d82))) (q (q (w 0x1cd422a88ff07a2 0x1d0c17f841b1572 0xdec02f89e713a2 0x1d2c01b854b0e7e) (w 0x17e21d873d0e8e 0x120a21dc6170399 0x152c097858305a2 0x1d0e2a589928c2f)) (q (w 0x1d1c02f881b8e96 0x273c2a0405f806e 0x111c40d485b8a7e 0xdc3a3805f0a42) (w 0x17e28b82f6806f 0x29a2223c34f05ed 0x2784294481b884e 0xbb44d0844e9347)))) (q (q (q (w 0xd3c07b49cf8a2a 0x20ae415849e81ef 0x120a311c5d10c45 0x92c2cd49d185e6) (w 0x28c60a681a093cf 0x294a51dc0fd0345 0x153429f4a4581d2 0xebc49e4a5387ae)) (q (w 0xbb44d082f6875f 0x203c32942ed8a2a 0x24f60fc8534901f 0xbd42274a558ae2) (w 0x994163444f85e2 0x297e4dc887494bb 0x1b02533c2f90809 0x16da343c7330d0e))) (q (q (w 0xfe433f46c1896e 0x150c5108a1a8cff 0x286e39a83d108c2 0x3a407e80ed0d0d) (w 0x152c39a8a1b0806 0x192445e8653109a 0x75c2b14687893e 0x67c2a3873301d2)) (q (w 0x1cf42308a1b1442 0x1cd424a86ff0922 0x1cca0ebc0370e76 0x100c07480fd144e) (w 0x1a1c3a4873503ae 0x192c42688bd102e 0x1cf424f86530c92 0x12443a384950dfe))))))) (q (q (q (q (q (q (w 0x245a0ebc0370e76 0x12440eb841b0e86 0x1d2c3a380370e76 0x109425141d78e7e) (w 0x7b418784d68d0f 0x1d2651984a28e6b 0x13c450dc2b50ae9 0x10de18384369467)) (q (w 0x115422e8a291375 0x124424a873d0dfe 0xdc39d81d70e8e 0x1d0c248891683af) (w 0x75c3a587470836 0x75e01b873b0e7e 0x121c48bc9e10a55 0x21d41614a298756))) (q (q (w 0x29e6078828894d3 0x75c01b848d0e75 0x75e07589cc806f 0x14ba53dc5fd0511) (w 0x29f628d85810ace 0x121a53fc3f30aad 0x15024d1c3ab1346 0xdac0344aa5896e)) (q (w 0x2aae4698560954f 0x2ab601280d30015 0x2abe2c985dd0411 0x1b8a55ac2110589) (w 0x2ae6236876305a2 0x1d8255dc20f0a15 0x10c43614abd8556 0x2b0632984a0957f)))) (q (q (q (w 0x143a561c20d058d 0x255c3994ac5896e 0x2b1e10882c68e67 0x2b2621882ab153d) (w 0x20fa565c8070455 0x8fc2c94acd885a 0x5540ab8596959f 0x11e423a82f695a3)) (q (w 0x23de1de88f688eb 0x14fa569c23f039d 0xb1256ac3f307d2 0x22c11c4ad785a2) (w 0x2b6e10682c495b3 0xf7256ec4b715a9 0x3b447e4adf87d2 0x1104322898691fb))) (q (q (w 0x2b860ef84d48c8b 0xd524d8c3e91361 0x2b8e287850906d2 0xe023fac7f50991) (w 0x19fc5494ae591ea 0x2b9e13282c28cff 0x28de12284dd146d 0x2ba62b2883b0995)) (q (w 0x2bae0ca80c90331 0x2a576c2030179 0x2a42577c08d010e 0xd0417b4af18a3a) (w 0x2bce25b8add0892 0xb0257ac1df0469 0x64257bc2c501aa 0x54c0d04af980d2))))) (q (q (q (q (w 0x2bf60e8822c95f7 0x2bf257fc5571325 0x21e42644b018b46 0x136c0e8858c9607) (w 0x8b2582c4d309b2 0xd941e445eb8bd6 0x22c645882e0960f 0x1512584c0d10015)) (q (w 0x205c2b04b0b84ce 0x2c3e10b8926961b 0x1aba458c2a11161 0x91412187c3076e) (w 0x2c4e18489ec9623 0x143a58ac31109b1 0xbe42664b178426 0x2c6e1b984829633))) (q (q (w 0xaec58ec5850b06 0x168c1144b1f8a82 0x2902591c2071643 0x201c1144a41848a) (w 0x8401184d8900f 0x2c9e1648930964b 0xa5c14981191611 0x2ca60ea87c08233)) (q (w 0x216a02fc91100bd 0x28742864b2b86fa 0x14642c0858306ce 0x150429f80d91656) (w 0x152c4c98ad50a96 0x14241b4850e8a1b 0x28761d0861e86d3 0x2182595c40910b5)))) (q (q (q (w 0x20434e4861848a 0x1c43554b2d80ea 0x2caa597cb2d0e12 0xe0a595c53f15aa) (w 0xe842954b3185fe 0x287e1ce8a1e9667 0x128a594cb290ead 0x23f2572c39d15ca)) (q (w 0x3f42014b3585fe 0x2ce60ea88b0966f 0x240a59dc39d0945 0xc544f64b3d81d6) (w 0x240a59fc355000a 0x3f44e64b4181d2 0x2cae59589929687 0x1df25a2c39d0701))) (q (q (w 0x149c1ce8b47848a 0x2dc5974b498a4a 0x14742844b4b80da 0x16743164b4d86d2) (w 0x194617f86510b3b 0x2d3e3be80810e09 0x8dc11a805314d5 0x2d460b282c494d7)) (q (w 0x2d4e1628af714d5 0x2d562a083ed0ab1 0x123c3bf84250f01 0x20ac2b14b578926) (w 0x58c0b2800a96b3 0x2d76554831496b7 0x1dfa5afc4b709b1 0x13525b0c78505fe)))))) (q (q (q (q (q (w 0x7cc11a4b63896e 0x1fcc2644b6583f2 0x150c1f583dc96cf 0x15525b4c4930b0a) (w 0x1ea22a9c55312ea 0x1bea4bac39f0756 0x2d6c3b64b6b88da 0x2dbe4cc853496db)) (q (w 0x1b925b8c3ab1059 0x14c25b9c76d08da 0x27241c04b758a2a 0x2dde2a585829393) (w 0x2cc05d837100d5 0x524496814096f3 0x275a496c109006a 0x6ca5bdc34d0696))) (q (q (w 0x2b8a5bec1630206 0x8342874b7f841a 0x23fe21388fe9703 0x12224b8c34112e1) (w 0x1f22244c2f105e6 0x8345b24b8396d6 0x2e1e24583dc970b 0x2e2659281eb0471)) (q (w 0x8ca5c5c1dd15b1 0x8ce12881dd0116 0xbda5c6c2070a15 0x8e25c7c3bb0782) (w 0x2c245c8c01f004a 0x120a5c9c2970526 0xfdc541836d114e 0x2e5e0fb8570972b)))) (q (q (q (w 0xf361e682f1079d 0x12821e7c2f50791 0x229c38c4b99873a 0x2e7626e85269737) (w 0x14e425c4b9f848a 0xb7c4b785289743 0x194c32686131226 0x44017496f8946)) (q (w 0x2a42518383065a 0x2e542c34011873e 0x203c24f4b958b06 0x1fb431485e2901f) (w 0xe4c2f14ba389ee 0x2e9630888910946 0xb2416f823d0a61 0x106c28a8ba50b0e))) (q (q (w 0xa5a5d2c4f71746 0x2e943824ba78822 0x261c1dc8a7c974b 0x2e8c5d2870d14fb) (w 0x14542c14ba38fda 0x2ea61e182f6974b 0x2eae1a083351049 0xd3c54885190e31)) (q (w 0x2ebe27884d4975b 0xd4c2878a070e05 0x12dc1f683d90016 0x99c0048b1687b3) (w 0x13b426a81e303be 0x12dc2878af1140e 0x14fc2a787189763 0xc1c5d682f707b2))))) (q (q (q (q (w 0x28621ecc4b7061e 0xd5417a861b0b0e 0x12dc38182b9135a 0x2eb602e850307b2) (w 0x2ece18a800707b9 0x2ed618883db0015 0xfb45da8a891765 0x140c02e8bad0a8a)) (q (w 0x8b2544c3d9096e 0x1fa41c28bad9136 0x252c02880b7165a 0x77c37f83550692) (w 0x286428a871303e2 0xce455481d1021a 0xbe417983330612 0xda428483d90e12))) (q (q (w 0x1c62086c4b71512 0xd540028315152a 0x2a241b4810d05ee 0x2ec2086c3d9096e) (w 0x12dc17a83ed152a 0x14642098a188dff 0x1418a86ff05ee 0x12dc0868a9107b2)) (q (w 0x1bfc3238a189513 0x2a4425b8311176a 0x146450c46ff821a 0x2cb625b82f71766) (w 0x14941cd83970cfd 0x18ec45e89130d0a 0x51c35f842b0802 0x14fc10083d107de)))) (q (q (q (w 0x1c6428a854f0e26 0x9c59683df15ba 0x28bc18a84db003a 0x1c1c54486ff0e16) (w 0x1c2417c84b70e1e 0x2a44288871707b2 0x8f405b401d821a 0x143c108870287b3)) (q (w 0x19e237fc4b7021a 0x51c35f86798856 0x15141e88aad019a 0x77c3808b1704ca) (w 0x151c25b81f303c6 0x1c2c37f800b10b6 0xc2418683391552 0x43400e82f3066a))) (q (q (w 0x143200ec4b70e2e 0x7438c84b7142e 0x4362338586803b 0x1c5a00ec01d13dd) (w 0xc3620d84250aea 0xce63bb842b0d89 0x1bfe212842b0d9d 0x1bfc36c84270f8d)) (q (w 0x1ec421886cc942f 0x14ec06c826a9513 0xbcc17a83ca955b 0x285c54487ba962f) (w 0x1b5c21387c4942f 0x2ec602a8234965b 0xa5c14980d104d5 0x21fe107887e976b)))))))) (q (q (q (q (q (q (q (w 0x1a25d8cbb10471 0x6642c3804d06ee 0xfcc02f4bb78326 0x8e202fc5750ae2) (w 0x14a21f9c1fd03ee 0x161a4b6c46712da 0x1440354bb98a32 0x188403b85989777)) (q (w 0x2efe084800a977b 0xb4c2c34bc18206 0x2f161bb80671787 0x2f1e17882f508a1) (w 0x2a9a206c40d1361 0x1bfc54449b180a2 0x10e621c86968dff 0x282244c6310911))) (q (q (w 0x10e204fc09f000a 0x1c49640a188fa 0x11f617884be8873 0xe0a25fc3751789) (w 0x18c617f839f00ea 0x28b234bc5150eb9 0x1aea496c825096e 0x1baa516c7af073e)) (q (w 0x132a544c69b073e 0x19640e644cb85fe 0x2a9e1b283548cb3 0x2f163d782ff0fb1) (w 0x45608a82630531 0x2f263ec84dd0fc9 0x84a5e5c69310b5 0x14242838bcd80ba)))) (q (q (q (w 0x23bc5e68a90979f 0x2f464d78296979b 0x2f4e35783a10f45 0x2f563ea84dd0fc1) (w 0x2d4a5aecb5d09b1 0x20ac2b24bd7841a 0x2f6606781669057 0xa525edc37700d5)) (q (w 0x9845aa4bdd8226 0x2f860f884de97bf 0x2f8e35b83a10f55 0x59a2e7c5cf0c05) (w 0x180e57b82c500b6 0x16625f2c4dd0ac1 0x8da0a7c151029e 0x22c11d4be784aa))) (q (q (w 0x2fae13082c097d3 0x98426f80250529 0x2fbe4f3862097db 0x1c322a9c5530b05) (w 0x7c14b4bf1893e 0xcec2ba4bf38042 0x9842ab4bf5867a 0x2fe6067829497ef)) (q (w 0x1a725fdc94b10a5 0x45c14a4bfd848e 0x2ffe0f18b5c822f 0x15d2600c2ff0e11) (w 0x3c42c64c03942a 0xb6a2c6c2a50856 0x107441f4c059152 0x12841b0821d065a))))) (q (q (q (q (w 0x29c05482df0946 0x1fdc2d586090c92 0x76c14b432d8b8a 0x146c1e44361855e) (w 0x1d4a603c5310a6a 0x14c2604c7a703aa 0x8b2605c5710af6 0x152c2b84c0d8ffe)) (q (w 0x30461de82f6981f 0x304e07e80eb0d99 0x1a24c7c1d5131d 0x30560cc8193009a) (w 0x1daa60bc1530dc9 0x3066362870301da 0x304c36180ed0ea9 0x75407586d29827))) (q (q (w 0x237646e822a9837 0xe0260ec1d51215 0x1f5a44dc22b1136 0x14d260fc76103aa) (w 0x20441a4c21876e 0xe12611cb99106b 0x3f41444c258102 0x8a40238b0e984f)) (q (w 0x25645cf4c29845a 0x7c411d4959848a 0x13242a3899a9857 0x22744c1856110ee) (w 0x197c264499b902e 0x30b612282de8cbf 0x30be3fb87c30c12 0xa5a618c2a105b9)))) (q (q (q (w 0xddc28e4c3383c2 0x30de04087a2986b 0x240a61cc0811215 0x1a0261dc24300e2) (w 0x1fa43c345f38be6 0x241334c3d92fa 0x2e40fd80b4987f 0x310e13085429883)) (q (w 0x259615089651481 0x1dda5f3c08f17cd 0x1fdc2d94c45841a 0x31263fb819e988f) (w 0x312e2b2881905b5 0x1a0221dc3a30875 0x11c10449e793ce 0x313632783dc808f))) (q (q (w 0x11e11480470459 0x7622e3c42f0b8d 0x56114822b002a 0x166a627c3f309a9) (w 0x2a120c241053e 0x57c161429f82be 0x314e55482f698a3 0x562c985d70029)) (q (w 0x67a2ebc1d50991 0x83c11b4c5581d2 0x2426042890898af 0x2d1262ccb2516b9) (w 0x8e2335c3010cd6 0x15ca62dc09903ce 0x77c5d74c5d8896 0xd3c2854baf896e)))))) (q (q (q (q (q (w 0x2cca630c51718bf 0x5640d94c63849a 0xfb41ee41038206 0x1b411c41598a8a) (w 0x1fdc3248b9898cb 0x31a60e8823498cf 0x2dd2635c0f90b15 0xe3c26c4c6d89da)) (q (w 0x1444086438f8472 0x244c44885290942 0x24a2086c60f0c22 0x2a943da4c6f8a8e) (w 0x2aa2638c4dd154b 0x10b43104c73896e 0x31de3fb81a098eb 0x176a63cc6091861))) (q (q (w 0x176c2ba4c7b8a32 0x146c63fc4f718fb 0x151c4ae4c81856a 0x32162a585849907) (w 0x20b2643c20116e9 0x12543d04c89873a 0x32361de886c9917 0x1324266832309cd)) (q (w 0x139e26d8c208647 0x68a494c8171251 0x3cc6354c8f8506 0x32460e684c898d7) (w 0x1272649cc6b0349 0x12dc2864c95885e 0x1f403b8596992f 0x326606c82668b2f)))) (q (q (q (w 0x314a64dc5150a65 0x1c2a629c4b70a9e 0x21a41154c9d9826 0x15942a38c70993f) (w 0x10ca638c7b90ac6 0x2ea22e8c5d10c82 0x2bf414b4641877a 0x222c30480e91052)) (q (w 0x94c6434afd85be 0x2e4e5d88b929753 0x14cc643ca8d1729 0x328e1698b949943) (w 0x2a0a652c1fd181d 0x23546078c850682 0x264620d8990994f 0x25ca4bfc20112fd))) (q (q (w 0x3a40a349738786 0x314e28c8c529953 0x13ae27583c30a69 0x14c24b9c9731509) (w 0x13e417b4a858402 0x17e02f85309957 0x1ebc12180750455 0x834656c0370f1a)) (q (w 0xa8c16e4caf840e 0x32ce3c687631963 0x238a65ac2a30eb9 0xa8c3714cb78486) (w 0x32ee16b8ada9973 0x81c65ec2d70589 0x194c2d18cbb195a 0x1f92656c495093e))))) (q (q (q (q (w 0x2e0c6568cbb884a 0x32fe13087e2995b 0x69c6564cc1852a 0x17c412e4cad8386) (w 0x1fdc12d89348be3 0xa8c51d8b43126b 0x1b43c687630e32 0x125c04c800a9987)) (q (w 0x1f94661816102be 0x9240e74cc387fe 0x331616e82df053a 0x32b40da8cc312ad) (w 0x2536121894c9987 0x24ee16f893b0455 0x331e32986130b46 0x28ec251839f0e11))) (q (q (w 0x182430887f71122 0xa8c0388a509993 0x1d8c38c8a518486 0x330c01b87e50f1a) (w 0x127a661ccad036a 0x2884665cb3708ae 0x18443fb88bd1122 0x1c6415182e10c12)) (q (w 0x8f4666c78d0ec6 0x6d46618cbb0fca 0x7441134cc3995a 0x3a41628297040e) (w 0x6840d182c9029a 0x184c2d1884d05be 0x333e0f38b92844f 0x333c00581db1761)))) (q (q (q (w 0x136c234867e999f 0xe4c1d4835b0a6a 0x127c24384a30fbe 0x90c11386530d1e) (w 0x1c64667803700e2 0x1e7c3e8878d0fca 0x82c4c4435b921e 0x26265f687e28cff)) (q (w 0xd6c0f884df0fc5 0x333e17c84d686b7 0x330c1adccbb06b5 0x32b635d8cad036a) (w 0x1eb265dccc30d75 0x127c2508425073e 0x32b41578cba9987 0x127c0b982dc9977))) (q (q (w 0x234444886091442 0x125a668c5fb02d6 0xb5c1614cd38122 0x8f429a87de99ab) (w 0x159417084db0a46 0x1fdc1c988170c12 0x148e0cf81210b86 0x1c6415180fd02a6)) (q (w 0x335e21287630df6 0x1f9266cc06d12ad 0x2f6c05b4cd799ae 0x336e1db808d0a66) (w 0x6dc0dc8cd70f19 0x21a41174cdd9976 0x3a410388698346 0xa4c14a82c703a2))))))) (q (q (q (q (q (q (w 0x33861e88c4299bf 0x32f2671c26119a9 0x26540054cbd8422 0x339e4878cbd19cb) (w 0x21340cf80e91981 0x5345c1849f0ca6 0x3306212871919ce 0x13430489eb016d)) (q (w 0x2c3fb839300a6 0x4d4087819f04ee 0x5340db871701d2 0x6e466087e493d7) (w 0x330665d8cdd036e 0xa1c0a6825b19a9 0xa6c07e8cd10a46 0x148e37d878d084a))) (q (q (w 0x1c6429182af0ec5 0x6e40db8cc10fca 0x1c448545239976 0x3a40e882431977) (w 0x243c14a829311ca 0x239616382af132a 0x1f22660c7f90341 0x13dc3ae45238a46)) (q (w 0xb8c173840699a3 0x89411c803699bb 0x89611e806d03a2 0x17c60e580c30be1) (w 0x28ea673c4f70a69 0x299c1c84ce9993e 0x222c304806d117a 0xe943104a6785be)))) (q (q (q (w 0x2882675c423083a 0x238a0cec0fd033a 0x173c1674ced8836 0x188e31183028b9f) (w 0x15d429c84f71699 0x11544dd4cef8ae6 0x33bc20d849f19e3 0x192407e82bf0fc6)) (q (w 0x1d8c0a68a210fee 0xdc12187f099df 0x33bc1608207041a 0x53451085c50bce) (w 0x9bc2e747f18ec6 0x67417082dd0492 0x1fdc30487f10536 0x5c40a681791442))) (q (q (w 0x6e435d87310fa2 0x9263b181b50e32 0x1b4038896b0e95 0x1d2c634828a8fe3) (w 0x170c11e8243113a 0xb243f88a3b1116 0x1fc612d80fd058a 0x31a6121807119d1)) (q (w 0x81c674c20d006e 0x1c640dc86bb0fe2 0xe941fc47f1836a 0x331425183d3063e) (w 0x18243248b37080a 0x3f42e187f7116e 0x22f44488cca99df 0x2b4466286090c22))))) (q (q (q (q (w 0x33bc51d8a2100de 0x9341d5866480df 0x15d426d84f70fbe 0xb0c164806f0836) (w 0x1cc43e8879f0fe2 0x6d438c81b90d76 0xad429182490ec6 0x2544b5406f8a46)) (q (w 0x19960fb82968493 0x15cc2b887f18272 0x13c0cb4cc58566 0x26240054ccb858a) (w 0x2626159890f02c2 0xdc677c0711115 0xa5c11a897b01d2 0xae40fb81fd09ee))) (q (q (w 0x26540058ccb0592 0x2fdc53f80e30aea 0xacc4878261198a 0x6d438c81b90d76) (w 0xa4c09c88d894ff 0x262453f8ccb852a 0x1be291806f0566 0x15cc0a3854d148d)) (q (w 0x33ce17f894294ff 0x33d612b84f700bd 0x101c17b835713ad 0xdc17c833703a6) (w 0x14c2a685d50722 0x59c13481d10086 0x35415d828b0c06 0x51a67bc25b057e)))) (q (q (q (w 0x59c06780c90076 0x33dc16b82c100b2 0x106c21185730aea 0x125c13b849f0726) (w 0x1cc43e883ff1706 0x170c45b889d01fa 0x1d8c51087f70c92 0x9c53f4cf7829a)) (q (w 0x14e426a84d90ace 0x33e612287de94ff 0x148a67dc2d70581 0x69c03781c319ee) (w 0x69c38c8523056a 0x2fa61068be899fb 0x33fe29d853d1655 0x15ca680c957006d))) (q (q (w 0x13ec2ba4d038bb6 0x672683c2f71a0b 0x7543ec4d0982a6 0xc41068a7f006e) (w 0xa2c00582c503a2 0x96c132857305ae 0x127c66a8cbd0836 0x1fdc3f1889d0c92)) (q (w 0x3f437d86890b86 0x108c1cc89d4997b 0x2e0c65e4d0b85f6 0x335412d8d08997b) (w 0x66c0e18cbd0536 0x1bc67e87630df6 0x8dc3a54d098a46 0xb2416f8243047a)))))) (q (q (q (q (w 0x184c2d18caf058a 0x2e0c35d84a10ca6 0x6ac24a81b7145a 0x1bc67e8d090e32) (w 0x43c02c800a8357 0x32be48782950582 0xacc65782bd19f5 0x338c3f14caf997e)) (q (w 0x148c03781ab195e 0x26411d406f8f1a 0x148e1218cee8357 0x2a037c06f0f91) (w 0x239414a8161021e 0x270434448e5921e 0x32be3ee86f5084a 0x1a2451d80710d35))) (q (q (w 0x127c4198afa99df 0x20ce46686e3136e 0x1ae24dbc425093d 0x330e661849f084a) (w 0x1a1e37c8a890d0d 0x25d4355839d0d69 0x2a26056800a92eb 0x1aea4e1c1531385)) (q (w 0x81c3c6876319d2 0x70c0c4817b058a 0xe944924ce980de 0x17d62fa828699f7) (w 0x1bc67481b90909 0x6d42424ce98e32 0x6240bd82c299fb 0x33a2684c4850313)))) (q (q (q (w 0x2fda674c06f19fa 0x1bc6748cc507ee 0xabc0dc8cac97ef 0x1bc2428ce917ee) (w 0x1be3e4806f1a12 0x259a242c3770a0d 0x11425fbc2a101e2 0x15cc2b883f10682)) (q (w 0x331627d82f6995b 0x13dc674c2570a69 0x21c2684c3b719fb 0x2af43614d0d9126) (w 0x26043634abd926e 0x7446674937926e 0x304c07886be9303 0x2040d14ccf87fe))) (q (q (w 0x8e2688c0ed1a1f 0x8e2689c25103b6 0x9a2515c1db1456 0xb440af817b190a) (w 0x7544bd8cba82f7 0x1f5427b875f0d6e 0xad4519857511aa 0x1d0c1344cbb806e)) (q (w 0x1d7a68ac06f01aa 0x32ec07e82b511aa 0x65c28c80689977 0x161c134800901be) (w 0xd17990a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(8,58492806812863092120054705165023977486),(9,1094490171595145262),(10,50180425894264476946820393908281098274),(14,133606166216734),(27,1425454),(35,11143175519600959127590),(47,1121528813937164464),(55,9298167922281287983191),(79,927837191354318991),(80,9335146994218279608473),(86,1094477526070411403),(99,65289816507427531120648328),(110,9298226493270062104711),(119,175934276116540),(123,132506319446221),(129,5903674262249740066958),(134,97025631923314147166126128),(138,1094475325906346131),(139,968375087236792467),(140,828762947891486858),(144,3579064711049407315990),(151,1139547611231781084),(152,1589819052812132374),(167,123615100178952994481725446),(172,1094498968627724434),(180,102265185861787),(181,3383607),(189,626472922410575466881732550811),(196,995398333932773533),(198,121508719665298),(206,3209985700644520189978),(213,932341341542989959),(230,2900067),(231,1819509228529090594),(235,2066283061724846432270),(236,1324114369164140550),(260,163830185680906),(269,12618036865563303231567),(274,3288653839),(275,8782746403573205529156259024199694),(281,96218677125255),(288,8295805143538884275084386078416930),(292,113811198918795),(302,168228769128466),(315,3579082725447916797974),(335,842259452384067718),(374,139104395927756),(375,14794739153262386675778),(382,136905506873557),(384,13577312604388730871887),(385,12027736546106405347334),(386,12027736550504451858438),(390,70124486651089690659840030),(396,69520909405732027682111622),(401,108816532174566936611143718),(406,3200293065054567012813739536248985118822244366),(408,3579082729849721643039),(412,1116994972370542679),(418,11807055738833969094712),(429,41875712367851747643389540909428957201),(432,100617059246230),(436,15168282794),(446,136903762043084),(455,8523413689380864647334),(471,132505379938511),(483,132506655146167),(486,1080987069898670224),(487,8265100726655300206736),(492,7674498634683864121393),(502,133605831123122),(505,15637799054),(508,14942313105852063088706),(518,14564352151),(532,122408203798455938494070850),(539,1121523315976560841),(540,6789122482487138918535),(541,279804675676878529799840661570),(545,29319698144468333356040209),(547,116562125742280),(548,8560329705974532849870),(551,1117015867454570701),(562,226503757856816),(570,123709890822301),(574,9335142504911968256201),(578,124258572910733),(579,1585329197751664657),(580,1489759289743683247312242387753747607716418384246697304209),(602,96218408804491),(605,136355885244595),(607,1139523418150019213),(613,13208337187767973437478),(623,1094477526137757862),(624,164713781428663573040849641862955673337890),(626,277330306866276256178634063906),(627,1085481321462112361),(629,1085494517279621265),(631,176478126538832),(633,133606166569158),(639,569517707998579937309006938246),(646,1139547611231699126),(649,1085497266327126161),(656,1094498417932353582),(657,2398346971400487747601),(676,204517015191604),(681,1139547061408858300),(709,14351864145614343323654),(710,4464580488031405129753),(711,14499438098204019736582),(712,14647012050793696149510),(713,1747451634491162658),(714,64324853137426),(715,122406174417886809864421391),(716,15089733908562725388294),(717,1842027226665943074),(718,1508763056686546982),(719,3023169),(720,235851754471504),(721,3547439),(722,91583030719768198914498574),(723,3285257),(724,3350793),(725,3481873),(726,3514641),(727,3547409),(730,3449113),(731,136904701657304),(732,3547417),(733,2066283061724846440470),(734,3416349),(735,2951834876848101343246),(739,1585333595798102089),(740,1932088225909227534),(741,1094477526137757735),(742,1787984031137497122),(743,3689623562909435314204),(744,2434136767347830231678982132613144),(745,3187043),(746,846779546028261515),(747,13208337187768711438383),(749,136903761952921),(750,3186987),(753,139104396050640),(755,3481903),(757,34155991687194967395319822),(759,14315123807345938333762),(760,2435204432949642608646),(761,3055923),(762,1589801458478759958),(763,2548015),(766,3547447),(767,297135834677153679078179749912),(769,7490224873471770607772),(771,15838961803),(777,3547457),(778,3252551),(779,626472924476854022259514900667),(780,14647165200672710262850),(781,8523350641186648252554),(782,837771247530205330),(783,2951834874649078087697),(784,15052993570294320398402),(785,2069053392970647705593469678927878),(786,1035941177416278159),(788,14832836817),(789,136905574031573),(791,1585388571379564624),(792,100949106403997718168330257),(795,1139544861982859464),(796,3247018808625449877526),(798,1085489020191482032),(800,132505379938449),(802,1121528813937500377),(803,139104127451336),(807,14161469587),(808,279805884750272098667825020966),(810,1089974476467519658),(812,3342435),(813,3579082724901046706193),(814,851278747542053002),(815,1400676665629884454),(818,128105454166166),(820,1441218405574606873),(821,911224822558414989117568442382),(822,139100771557515),(823,11437526291494759243798),(824,4169450593402942357552),(827,202866405605456),(828,4464634531228745654297),(831,846779546028187787),(833,1896081970556502072),(835,871584748658485019619367772188),(836,1288077325875011613),(840,139104395854029),(841,133605831188693),(842,66497229585940075653529739),(843,1139541010067357750),(848,842273746773524627),(864,136905507004632),(880,1121528813869989969),(895,1008923974476701785),(909,136904768684215),(921,6899902035466106880046),(922,1044962121035997319),(928,136904701575351),(929,139104933011672),(932,4464634540575601393744),(1011,95665095319569),(1012,95667176218673),(1013,12322934001327489499206),(1014,139104932995288),(1015,7969822190145161576593),(1016,8597160120635142447257),(1017,3383655),(1018,1445712661903589414),(1019,3383583),(1020,2629919),(1021,176473696845846),(1022,3247018808627060531226),(1023,2941231),(1024,9150621011627119288416),(1025,9150621011629736509529),(1026,69518842983037269615321177),(1027,1445681871819456550),(1028,2398346971950243594262),(1029,9150666047626010296409),(1030,846779546229465235),(1031,3579082729848245256240),(1032,2941215),(1033,157784281120816),(1034,103366643826715),(1035,3449209),(1036,3088705),(1037,12618009843415447429145),(1038,4464634540573453647920),(1039,3088753),(1040,299616552525258935523852427281),(1041,9150593986187708997784),(1042,133606233923782),(1043,119311441690777),(1044,3383599),(1045,4464580493531446706232),(1046,36574175471427284195803161),(1047,4464634536726706651192),(1048,13872496542763753201752),(1049,337597330710339251349895452273822281416735),(1050,1589814102325452822),(1051,3088695),(1052,170980568432728),(1053,3088743),(1054,100615985488010),(1055,247613398103517356856889933858),(1056,3481959),(1057,100617260687510),(1058,12282380438),(1059,119311240405195),(1060,3023183),(1061,193520556769363),(1062,3547423),(1063,238046348001294),(1064,4021840609816351178786),(1065,102816082608270),(1066,11142297321521979711530),(1067,103366643630123),(1068,124828527693181698831540238),(1069,1099011914909532372),(1070,828762948495417479),(1071,9335147008512400974026),(1072,34156139369243293977493518),(1073,103366643761179),(1074,1441214007528063023),(1075,1080949679992873053),(1076,1734183115005848895502),(1077,828762948696744083),(1078,129757540368588),(1079,157236404150286),(1080,106393368057717874364260432),(1081,124523824041332732282282032),(1082,1094477525801844870),(1083,11437526296992653131814),(1084,3023207),(1085,34156139369264188121284678),(1086,72846340956976084891861126),(1087,129754184671371),(1088,166578092195854),(1089,102816283074587),(1090,2028478670243140771177216585777168),(1091,1121523864993988761),(1092,1139547611231568050),(1093,2398346971950243561486),(1094,12684861504),(1095,1139513522008596634),(1096,3514721),(1097,2892097),(1098,176478126571600),(1099,3481935),(1100,3514703),(1101,24181431311148993462222862),(1102,3449143),(1103,157786428899408),(1104,102814874558598),(1105,123157987172448),(1106,3579082725450198777904),(1107,139103322218696),(1108,1445681871819423758),(1109,36574286156372784414244886),(1110,4464634531777360658488),(1111,2629943),(1112,2398324453952576495638),(1113,2810167),(1114,1292563883072208918),(1115,3449175),(1116,2810143),(1117,123159665295391),(1118,3383639),(1119,1914091971287842864),(1120,1121528814205984976),(1121,133606166683849),(1122,1292563332980850710),(1123,7896026205551691227270),(1124,1891538234929102862),(1125,1117010367546572857),(1126,9150593984536427307062),(1127,2892119),(1128,3514655),(1129,1117015865104793657),(1130,1139547611231617208),(1131,13577884559340772786224),(1132,136903694680231),(1133,103366643826827),(1134,1589797059895312398),(1135,1589797059895279630),(1136,29319845686878681667256334),(1137,3579082729848245289008),(1138,304924075197978842600990521529472668393489),(1139,102816149790886),(1140,129755929600175),(1141,1139547611231699122),(1142,1855549574715473976),(1143,133606502359210),(1144,2398346971951317434382),(1145,3383631),(1146,2892111),(1147,1139543210634641553),(1148,1139547611231748312),(1149,2744607),(1150,3247018808625449869326),(1151,29319845718421472788291606),(1152,13208413754460270542886),(1153,2398328957551734079502),(1154,14832328853),(1155,1008892084880662555),(1156,842269899086766219),(1157,1771099121151404851214),(1158,132505111232679),(1159,842274297670213779),(1160,132505715417264),(1161,3481969),(1162,129753781854347),(1163,1589832797848731696),(1164,138554573168849),(1165,1441187618644942865),(1166,6494024117452704669832),(1167,103366642786347),(1168,102808431255595),(1169,16926990841658739207225358),(1170,2028448957264014187361744988487686),(1171,247607957051759257103510880262),(1172,1896143544348737592),(1173,13872496542762679066649),(1174,8966162581944348033224),(1175,226503757889584),(1176,2398346971951317467150),(1177,175934544551992),(1178,10589273356106358784051),(1179,136349642858551),(1180,1139543212446982356),(1181,792372905941800154085466693646),(1182,132506722107577),(1183,11142297321521912561678),(1184,13872496542762075086873),(1185,13208332681418425950255),(1186,139104060145781),(1187,15167873163),(1188,15167496235),(1189,15167774859),(1190,11806461178466844139537),(1191,927803650880184337),(1192,139104396001450),(1193,139102985822317),(1194,1103505068840812700),(1195,102816149790862),(1196,36574175493948579860906031),(1197,235859270705244),(1198,139104597450972),(1199,711635265403674654),(1200,1360165705768886314),(1201,136355885498585),(1202,34154552728568326877552662),(1203,2398346976349900914710),(1204,139100838338653),(1205,11745443982),(1206,111230510303786039700488240),(1207,626464154967882281909660164144),(1208,977391632407462054),(1209,76473450484245341574242449),(1210,1080977169931051089),(1211,905332938857906342),(1212,1044949474571321408),(1213,1080959577744744497),(1214,1080943079768596527),(1215,127008761127095),(1216,127558851551271),(1217,3449191),(1218,16175169744),(1219,136904298930380),(1220,76171513956544091532779673),(1221,13872496542762007986201),(1222,102815746965555),(1223,31435871654542306642878486),(1224,136901546549337),(1225,16712106200),(1226,12282175623),(1227,136355885326525),(1228,132506252378321),(1229,8539496118570289373311757392994342),(1230,1094477526070509718),(1231,1094477526070542490),(1232,139104060383445),(1233,4169450602750334599185),(1234,8486186851289478258712),(1235,134705007009948),(1236,116561923940489),(1237,977398780709626007),(1238,1094504467327066318),(1239,1612380482799722594),(1240,13624279181),(1241,1585320401323089945),(1242,136905573982409),(1243,1585333595798208599),(1244,103366643654795),(1245,3247018815222519644182),(1246,118209782145162),(1247,2211030260196135593567107280027661),(1248,157786428899416),(1249,3579082729845963333654),(1250,1288077324264357913),(1251,1094498968359362743),(1252,55497297272978710892022359770565558278),(1253,170976138674190),(1254,2066283061724846407694),(1255,9335169526510806311126),(1256,1008927826257715356),(1257,132506721845329),(1258,3579064714900986707990),(1259,247614305056154502556540813318),(1260,123709622419609),(1261,3579060207452397428761),(1262,3579064711049407315982),(1263,3579064710499651502097),(1264,3023201),(1265,1099011914909311159),(1266,13208413754460270772294),(1267,112736502093620529255030818),(1268,235851754438736),(1269,22655316115982261977259840022487364485173813452860),(1270,15503999174),(1271,16309346502),(1272,193528073035864),(1273,1504253408201793550),(1274,1094477526070608022),(1275,1094478076094898330),(1276,1445722007819452472),(1277,5866758253904959512715),(1278,3579064711052628934726),(1279,1540278906014359574),(1280,12359710381037968343054),(1281,3514711),(1282,34156139369260889183813712),(1283,1094477525802115206),(1284,1010189298781407367250928271426),(1285,127008760471591),(1286,1697919189174255696),(1287,968390481809039495),(1288,1950088878576943126),(1289,13577312604388260962352),(1290,193528609906780),(1291,1117015867252736089),(1292,9298276039463033012434),(1293,136904768684185),(1294,4169319983513908494353),(1295,4169450606599229603919),(1296,1288077325875011610),(1297,12988012083498749386766),(1298,35364769950886800243834932),(1299,133603213631638),(1300,4169432588351825117201),(1301,100617059221646),(1302,1135020365459497041),(1303,8560329705974331457736),(1304,157240564899854),(1305,136904701575321),(1306,132506990690510),(1307,36574175471422335386845231),(1308,1139544312227045589),(1309,1288077325875011598),(1310,4464634531777360658457),(1311,1288072926217846801),(1312,11806425149669825175577),(1313,101167352135815),(1314,1540347081171599447),(1315,116560246309013),(1316,72846488431799447537066040),(1317,4169319985712931749905),(1318,1288077324264382489),(1319,1094475876803010707),(1320,36573216069575573500059665),(1321,1121529913046393045),(1322,1121530463808979152),(1323,101167352135857),(1324,3247018815222519644185),(1325,238048629981240),(1326,1094477525197996179),(1327,8965964399369138708614),(1328,176478126571608),(1329,1139544860908806301),(1330,4169432579004432842800),(1331,34564126849350144040628129339206262806),(1332,8965964399367460831366),(1333,792729753094414482),(1334,1139543212044173516),(1335,931027632943218496799532130360),(1336,1020159315771765876592269074488),(1337,103674724075314193145274424),(1338,66498742345056558871937164),(1339,129757540491470),(1340,11437373169657520111641),(1341,1950089428668301334),(1342,9335174030110500815065),(1343,338961949989823140260826931134088057258119),(1344,1932097572630626384),(1345,139103053611165),(1346,132506990354608),(1347,1094507216106086601),(1348,8965959893568810270854),(1349,132506990485703),(1350,132506990485680),(1351,9298276039463368556754),(1352,133606502359242),(1353,13873626949018398163028),(1354,1139544311555875029),(1355,65289410679057909309161617),(1356,1044962121573015718),(1357,127005942538390),(1358,62871706699349633019265160),(1359,3579082729848245289016),(1360,194068164870200),(1361,100617260572822),(1362,9003105600339402604630),(1363,114912791191690),(1364,127008761258150),(1365,931005871208383140415272714336),(1366,134704335896755),(1367,3689583026114675359754),(1368,132506990739537),(1369,132506990543049),(1370,103366643630219),(1371,1585320401054597195),(1372,6973711533054597242934),(1373,129755929501835),(1374,1116992773347090489),(1375,6715299456500600873014),(1376,237501021913168),(1377,102816284008602),(1378,133606166577322),(1379,102816283836555),(1380,4464548965583463874585),(1381,1445681871819456526),(1382,20106601917394486769792070005832384546),(1383,117269494144196338226946082),(1384,14942159955973921529862),(1385,122105197422654854925770786),(1386,133605831155925),(1387,1139513521471725722),(1388,792729752825897095),(1389,103366643802266),(1390,133606166700245),(1391,119311374639250),(1392,127558852821167),(1393,124258639757450),(1394,4169401058206027431950),(1395,1094478076094660755),(1396,36573843430029008950460454),(1397,8117414157133615882380),(1398,8597119583838905966732),(1399,113809252556943),(1400,9298253519815964197066),(1401,8966158070648139268300),(1402,127005405601962),(1403,103366643761299),(1404,544755278406032920444406988938),(1405,157232243384334),(1406,455617245211614282398937899022),(1407,1135044011537137876),(1408,1950150451093954574),(1409,1661885444017373222),(1410,571996609764109550677930729494),(1411,8265082710607321956496),(1412,98416425255046),(1413,8966135548799832473746),(1414,1896081971361939512),(1415,2028404386888390116771249403281414),(1416,67707557569739948162424879),(1417,127008761372873),(1418,1040455773166289031),(1419,1080981022584717456),(1420,1612398074918617126),(1421,1067476271821914268),(1422,9335151502765642449052),(1423,5132053817913626361665721742885019),(1424,1950085030084952102),(1425,1950152650117210150),(1426,127008760782983),(1427,6973162020229423120398),(1428,8486511180284925698087),(1429,136905574211810),(1430,1089994265327247447),(1431,927828394320977935),(1432,12322888959833724805134),(1433,13577312602188029493265),(1434,31133086873890274500878350),(1435,12617969311018801094687),(1436,31132238179530654429159446),(1437,1585329197751664719),(1438,19647110851798349423779854),(1439,69823804974949735203430600),(1440,5571209475025610727438),(1441,3209985700644520189966),(1442,12322934001327489499150),(1443,927803650880184367),(1444,111228775972070390909116463),(1445,515045322516393907422360887311),(1446,138554573078698),(1447,927828388952268815),(1448,846779545692659851),(1449,846779546095444138),(1450,1135043461848514738),(1451,87419295309888),(1452,4464634536726975152184),(1453,102815008776326),(1454,8523413693231168536710),(1455,133606166544550),(1456,1035945567341568064),(1457,133606233923750),(1458,12416573610),(1459,1860043827621675046),(1460,76473561196211341052076178),(1461,138548934877277),(1462,1008893738108371040),(1463,1085495068646342832),(1464,36574175471427282584936465),(1465,123157785837661),(1466,139104396050608),(1467,1139547611231781052),(1468,53198639723788536736989320),(1469,247614305056168015007240699910),(1470,6899802946929194852494),(1471,1017926778034184330),(1472,124258371461295),(1473,138553498763357),(1474,12550873263),(1475,123709286932626),(1476,1040455770549117063),(1477,96768768483463),(1478,15839346731),(1479,123709286916241),(1480,96768768532615),(1481,828762948562706598),(1482,1139540462124204220),(1483,136905573728423),(1484,1585329197751697487),(1485,1013431425616298014),(1486,13577348635934797389872),(1487,111225640025577860217970735),(1488,134705611301043),(1489,1139547611096924190),(1490,139104597450940),(1491,977399328988913830),(1492,139104395665583),(1493,133606166700233),(1494,1508732266602610702),(1495,136905507004591),(1496,96768768655499),(1497,7896161342680993431751),(1498,1089973376754573478),(1499,76472675504782428916056208),(1500,139102986543292),(1501,112163810410637),(1502,136126905203972540194209550650157849239558),(1503,716156463526068362),(1504,87421443301514),(1505,1139540462862287004),(1506,1135033563759697991),(1507,1008925627905581208),(1508,1135043460975173737),(1509,1099011914909589718),(1510,1094504467326779566),(1511,129757540204718),(1512,108205650081569638412247138),(1513,8265069165717538734161),(1514,1117025763930808425),(1515,103366643810479),(1516,711654513434615946),(1517,130302598029450),(1518,968375087236792473),(1519,9298276039463032807607),(1520,1094477526137757873),(1521,1089984369185923153),(1522,13872496542763753201720),(1523,1085463728873529489),(1524,842269348726972551),(1525,1094478076094898346),(1526,1094477526137757831),(1527,18777373889419200718953653516160606242),(1528,12987516721075648659486),(1529,101167351849095),(1530,136903225057464),(1531,3210026235790281293849),(1532,828762948696760467),(1533,1017916331868340363),(1534,5829819707764255350814),(1535,8523413693231168675974),(1536,7600770183740147687454),(1537,12987629351754437238876),(1538,19647258430254539801411598),(1539,626470506219332370287616721040),(1540,8486430115490425069607),(1541,76473745654669068887064752),(1542,1616818657659502606),(1543,1139547611231748280),(1544,1085484072456224913),(1545,963870386016215063),(1546,66498447197151379519078544),(1547,102265050619931),(1548,963872585443115031),(1549,69518842685763405895426071),(1550,31131869213123432016953358),(1551,9150620988537844391975),(1552,1085495067438088337),(1553,34155733486838173420216342),(1554,12322780866295170981919),(1555,11437373169657520111647),(1556,411077715929231053555777641851216659103750),(1557,97318524502158),(1558,1441214007528095791),(1559,86749283003364121321635887),(1560,1441187618913443865),(1561,101167351906439),(1562,138554573168781),(1563,8265069139324829949967),(1564,2914801762269296582678),(1565,2398328957001978265617),(1566,1080959577744613423),(1567,102266796662923),(1568,936836693155233932),(1569,1099011913835569335),(1570,136351187296376),(1571,2351385),(1572,227051231723542),(1573,36573843362462369485094960),(1574,117661972979895),(1575,1040455770481934478),(1576,846779546229514387),(1577,9335156016812308357286),(1578,157240296464410),(1579,96768768458891),(1580,8523413693231168536719),(1581,932345739992227975),(1582,1121530462734844057),(1583,129756265291946),(1584,132505044361386),(1585,13577312602188029632529),(1586,96768768655375),(1587,1292595221972615247),(1588,26296534901071587639025681),(1589,117570471175457090184601610),(1590,139104396042416),(1591,1693488165703065656),(1592,930995593641541237308813656120),(1593,133606166569126),(1594,1010195645752699359689353789506),(1595,227051231723534),(1596,1855518784631529497),(1597,1139547610828972185),(1598,1121523864255791257),(1599,1121528812058116249),(1600,1139547611097571481),(1601,139104395952245),(1602,1139547611231649980),(1603,9335137998563628777648),(1604,36574175471427284128694297),(1605,117658415185998),(1606,8892393617298904694929),(1607,10551794345579810906126),(1608,1612483287136919590),(1609,7890565457472276351061643988418570),(1610,12987052816778924785737),(1611,1139547611231740086),(1612,116010960470195),(1613,139104395854000),(1614,7896026205551489368087),(1615,1292559484488859662),(1616,1139543212715114672),(1617,9335115465721480954012),(1618,1139547611231355057),(1619,9335174031207529119901),(1620,7969822186296535220247),(1621,132506789249228),(1622,75264635291046463315312792),(1623,5030631840076710720213665880399903),(1624,1441218405574606903),(1625,1441290431438463036),(1626,8855256877040736411705),(1627,29319845722916825407545361),(1628,6715317470896962609180),(1629,42041886221534383262751273095394762783),(1630,23021427535663013222201143897372985606606036590623),(1631,138551015956659),(1632,176473696845838),(1633,106394622638968621897580631),(1634,136904835760332),(1635,106694603356864672004694030),(1636,6511163561824520722253077811437582),(1637,9187307311656053514393),(1638,623976791754340240355958120496),(1639,6715326495140123959319),(1640,1121524412534620214),(1641,8265105211560008229007),(1642,1135009922381217946),(1643,623996739915974262897808957505),(1644,102816149790735),(1645,596749667340674904772656038023),(1646,188022327369750),(1647,463045192032744552131226492942),(1648,1099011912292032595),(1649,9298253490675684442266),(1650,100615582793866),(1651,136905372598448),(1652,132506722107537),(1653,1010189298781429888547734175761),(1654,8006323827735697784880),(1655,86443952135163162160128031),(1656,3431490762308021600278),(1657,108202661326189092844003375),(1658,136905372401809),(1659,188591534372151404316799123361401819355207393337860127),(1660,1135039051855175727),(1661,136129065361747252246513225262754831613958),(1662,136905372598417),(1663,136905506840755),(1664,102816149520430),(1665,1121530461325557913),(1666,136903694819512),(1667,1121515068699803832),(1668,136905372590225),(1669,436896997912944662),(1670,97024192955704498260287568),(1671,1288072927291629590),(1672,10551929466763308425241),(1673,100617059180686),(1674,41376765163403345487078297290518241367),(1675,42041886231439717261028743159336870032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084689,get4 s2084689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0c15a84fb0619 0xb440dc8d171976 0x3440a3430d8836 0x23542a88269148e) (w 0x346601d82b51326 0xad468dc8d50f11 0x106c24a817b061a 0xc3468c81c2861b)) (q (w 0xc3620d806f092a 0x2c7a68ecc970ebd 0x1c542a58c0f099e 0xe4417c8d1d0ffa) (w 0x21c2ed83b10632 0x1134222813f000a 0x34540b381c30c06 0xafc15d80d502f6))) (q (q (w 0x133e0378495029a 0x345a58fc54b10b5 0x32ec68ac44d1506 0x2dda65dc2d10372) (w 0x1d7a58dcc851636 0x194c42686f70d12 0x14642c38467093e 0x34642228b1b0bb6)) (q (w 0x146462f4d1f80de 0x9143ed4c5f8bb6 0x348e23686f69a43 0x347c15c8c5f1a31) (w 0x133c0378cbb0386 0x341265dc495061a 0x194c309891b0536 0x345c2338a83093e)))) (q (q (q (w 0x1a7468a82d1006e 0x341624a82d10372 0x34562228b1b0e29 0x9143894d179a32) (w 0xb244718d1f9746 0x70c36e846d1a2e 0xdc2678cbb1a0a 0x133e186806f092a)) (q (w 0x127c3c484671909 0x1c451d87f70c92 0x32ee16881b90d4e 0x2706344846d1381) (w 0x1c143a78cbb0dce 0xdc18684cf1977 0x31a2186c06f092a 0x5ec16286af040e))) (q (q (w 0x1d5c03782d10372 0x1f142788c0e899f 0x227414581d50f82 0x1a240ce85c30536) (w 0x3f426786ef120e 0xc3438687810eae 0x1bc24a803704b6 0x176c15a8d06861b)) (q (w 0x161c2c285510a32 0x51a267c2d10312 0x31a6064803b056a 0xb0c46d8167019e) (w 0x106c683c4951a0b 0x349622385069a2f 0x15442bd84b909f6 0xad44c98a330aea))))) (q (q (q (q (w 0x106c68b8d278e86 0x2134510875e9a2f 0x161c233849f0ca6 0x176c58d87c50a32) (w 0xb0c0a68d07088a 0x341c68a8d049a0f 0x9144714d05892a 0x1b745d1846d0e26)) (q (w 0x345c6938d049a0f 0x125418684cf0386 0x348416f4d1580de 0x348651087f70c12) (w 0x9144268a3b0eb9 0x1b424f88e30ca6 0xd3c097831908ce 0x176c00383b10a32))) (q (q (w 0x303c2a184f115be 0x342422684910a96 0x3484122875c8633 0x1bdc236815311c6) (w 0xb2401b8d090632 0x125401b8cbb1a0e 0x30ba18cc13f0592 0x1d5c37786891a12)) (q (w 0x345418c870d0f02 0x345c01b8d050592 0xc3426784950386 0x26e4005430d80de) (w 0x243c617c9950633 0x341615982d11977 0x2a683c2610f89 0x191c6924d1591b6)))) (q (q (q (w 0x9843a084fb0972 0x34862b985510aea 0x3482693c2b30836 0x31ec6924d218566) (w 0x11341308a9b0972 0x4e41598d21088a 0x332c186806f1a42 0x1ee209cc30d0566)) (q (w 0x182448d829b194e 0xb14103822b1052 0xb44038824302f6 0xc3613087b882f7) (w 0x6e435687bd02f6 0x12443de417b806e 0x34a663585ee9a43 0x14641a782b90a15))) (q (q (w 0x235422285db1636 0x149a1a7c4910f72 0x4fc68c4d2b8b3e 0x163c2d84d2d869e) (w 0xc346964d2f8202 0x1c2c0bd81c31a42 0x124409c877f092a 0x124409c87bc82f7)) (q (w 0x7545b38648861b 0x106c26d87b5093e 0x23546078c970966 0x1d5401b87b911d6) (w 0xad4475c49108da 0x12443d884cf0dda 0x133c1598cca899f 0x4e609c817b061a)))))) (q (q (q (q (q (w 0x674143845d1071 0x5ee07e84250546 0x173c2f382170455 0x2d0c51d829d0b8a) (w 0x1ae412180710a46 0x3f40bd87cf0e5e 0x1d6c1838824861b 0x25bc26d84dd1506)) (q (w 0x2aca267c3ab1452 0x161c2a78a83075e 0x133c3ae85150b06 0x23343b0875f0486) (w 0xdc248830d0d46 0x133e168817104b6 0xf4c1d283a90c45 0x101425181d303aa))) (q (q (w 0x22dc324828b0806 0x28ec2e187f7113a 0x1d3c212807101fa 0x1e0c3bd878b0d4e) (w 0x96c01b837b099e 0x158c4b4849e899f 0x183430888171122 0x1094151894d0c47)) (q (w 0x1c1438087170d3a 0x1bc0dc82d1099e 0x133e24a80370272 0xe2c1878a071589) (w 0x74460f84b709b2 0x1a242e1889d0516 0x3f40bd87e10df2 0xb340e7438b84b6)))) (q (q (q (w 0x219441cc2df0552 0x95c64d4969848a 0x1d74665c3b71453 0x3d42cb89691a43) (w 0x184c4268afb033e 0x11b40a9849f0ca6 0x1d4446687610dc6 0x12441c587590e3a)) (q (w 0x34b621289c08717 0x34c63c586e70e9e 0x139c389438b8716 0xb844328565047a) (w 0x194c3258613102e 0x1094151846d093e 0x1c1438087170dba 0xdc26781c30716))) (q (q (w 0xe2e0378139092a 0x89c267c29b1235 0x1f72699c2430c26 0x145435a4d358a2a) (w 0x30be1688c2e9a6f 0x2a6a69cc3530a15 0x194c25c884d18aa 0x8441a9849f0a1e)) (q (w 0x1bdc005846d02a6 0x97c157899518ab 0x34ee13087e1084a 0x1bc1c5825f185e) (w 0xe2c13087150272 0x268c3ed438b892a 0x14443f084250d6e 0x14542808c3d02b2))))) (q (q (q (q (w 0x161c16182c102be 0x6260dc818905a2 0x29224d1c0370922 0x11b46574d3d876e) (w 0x32be38986f50eba 0x28842b182710be1 0x183403b87f7102e 0x91443289030c12)) (q (w 0x166a69fc2a301fa 0xb7c14e8621059a 0x350612288650746 0x10746a08a29195d) (w 0x19241c9849f0846 0x54c3fb82770c12 0x1be407e868908da 0x1f3c39787610e2e))) (q (q (w 0x350e01b84950f3a 0x1f445e8cdd1a7d 0x2194481860902f6 0x3f41518425048a) (w 0x5ec28a8cae82f7 0x3d42cb89689a7f 0x145457d819f0eba 0x127c3298613109a)) (q (w 0x1d44371846d02a6 0x109469f87590e3a 0x34f40bd86f49a7f 0x351621282a31382) (w 0x326c69e823d1071 0x165c4b48caf076e 0x213457d819f01ea 0x54c24f86530c26)))) (q (q (q (w 0x1c743a886e308da 0x125469f8d450eb2 0x139c6574d3d884a 0xb844328565047a) (w 0x194c3258613102e 0x1b74151846d093e 0x350c2128d3d0e02 0x1c12273c037092a)) (q (w 0x268c0e184e71a62 0xe2c0378139092a 0x299c1c9896e9347 0x34e2533c2c90afe) (w 0x62401b4caf8422 0x35c28085448313 0xb0c16088db02ce 0x27ac1634d31892a))) (q (q (w 0xabc280864f052a 0xb242bd85411886 0x1be423687e11a62 0x2654487800a8c9f) (w 0x193e3278caf055e 0x299a4e1c46d1385 0x1bd446d8353048a 0x27ae28a89c30016)) (q (w 0x236c12282c911c5 0x1b74005871308da 0x43c082851513d6 0xdc24a8aa301d2) (w 0x41400549eb884a 0x34e6551810f14cf 0x161c2a3846716b1 0x3a45514d3d8b06))))))) (q (q (q (q (q (q (w 0x32bc69c4d3f9386 0x193c4f5c9eb1a87 0x1b9c2128d3e8c9f 0x70c32787050f16) (w 0x12441c589a30312 0x6260378139092a 0x1f0c11e8b111935 0x1fdc304886505c2)) (q (w 0x1abc0dc86ef0d12 0x1d5c46980fd1876 0xabc472438b8f02 0x193e0dc86af1a0e) (w 0xb7c472c2450f85 0x236c30482c90a2a 0x4140cf800b0fee 0xdc55180e9021e))) (q (q (w 0x193c4838d071a86 0x62438687810716 0x4e424a803700de 0x10b42178cfa8313) (w 0x68424f84a102ae 0x3e407987f71122 0x253461d86090c22 0x10bc492438b80e2)) (q (w 0x151c0d0856302ae 0x3cc2c287f7102e 0x119c235846901f2 0x30ec16886090c1a) (w 0x70c038894d0716 0x1c9c3d987910d5a 0x268e385877f0f62 0x244c43b8a0b0a4d)))) (q (q (q (w 0x182430784b702d6 0x9144ac88650f6a 0x282e28885150f6e 0x10b421783a31249) (w 0x127c250807701e6 0x1fdc4488afb033e 0x11b443286090c22 0x95c66d4cfb82a6)) (q (w 0x21d40068cfb0f6e 0x96c01d8a0b195e 0x1c2c39387b30f22 0x336e24886ed092a) (w 0x1edc2bd89591549 0x124428885151a62 0x182407c8c48954b 0x31260a9886519f6))) (q (q (w 0x31243db83b71309 0x1bb43dc8cdb154a 0x1d5446589a30372 0x1dfc39387b30f22) (w 0x1ec438587bd0f76 0x125401b81390312 0x57c67241398922 0x268e13082c311b6)) (q (w 0x1ef40e182d10f72 0x4e424884950312 0xb7c03083d8954b 0x16f430482c902ee) (w 0x1fdc1c988db010e 0x67c13b800b0b82 0x3a409a810f020a 0x6e4376815308da))))) (q (q (q (q (w 0x2a8c24884950e16 0x4e455287b904c2 0x12440c487b10efe 0x136c15a8570826b) (w 0xb7c30789131692 0x95c2984139848a 0xe744b7418989ee 0x2a9609a849687b3)) (q (w 0x31ec4c94cdb87fe 0x32043ed4cfb8a96 0x1444164857b0272 0x8ac03a86b68273) (w 0x1f6a698c67d0b46 0x1eac6988d3f8a52 0x81c28a8975187a 0xdc2888139058a))) (q (q (w 0x264a09cccfb0f12 0x152c28583670bb6 0x350e15c8d31825e 0x23742504d4596ee) (w 0xb14233820711bb 0x2c843294d478b0e 0x30f424f81d11643 0x13c4460841b09ae)) (q (w 0xc5428384b91466 0x120c178836d06ce 0xb1423383f7040e 0x352601b85870b06) (w 0x1bdc6a5c46d11c5 0x28cc460841b187a 0x14241aa84b906ca 0x352416482b90a16)))) (q (q (q (w 0x9a4004800707fe 0x1e2401b81391a8a 0x1e1a09cc1391a8a 0x184c48982df0a52) (w 0x30f425186530c9a 0x106c2b884f712ea 0x14442bd8993056a 0x235a6a2c2c9006e)) (q (w 0x244c4ba8c3d05be 0x193426d84f70c26 0x4fc24f85710ca6 0x4bc3a184670836) (w 0x24c209fc0370a96 0x326a46bc24300ea 0x235c35b4d498726 0x4fc3c480370f56))) (q (q (w 0xb1c16482071a8a 0x1bc09a81390586 0x336c0db81a7036a 0x33ec6a185828273) (w 0x235a09fc7c50a96 0xb0c16382c9040e 0x1e043d186af027e 0x336c0d381b70272)) (q (w 0x4e601b806f026a 0x253209fcc810311 0x1eb435587a9021a 0x1a1a640c9750ea6) (w 0x34d2343ccc308da 0x244c1708529196a 0x1a1c329864d0c26 0x144428a8975187a)))))) (q (q (q (q (q (w 0xb2465b4cb5806e 0x1bac640842508da 0x1a8a640c7ad0d56 0x1d465bc6b90546) (w 0xb7c17082c91a8e 0x320434386530c26 0x32d401b8975187a 0x120c1b689849903)) (q (w 0x330e2c3858307ee 0xb7c16e8243196d 0x194c3098cc30592 0xdc65a8c810d0e) (w 0x1e1417c89ee9903 0x23cc31883830f12 0x1a1c1cf80750c92 0xdc640877d0d4e))) (q (q (w 0xda45548b3e9903 0x7543e084b7158a 0x8b43e2820703a2 0x1d430488290456) (w 0x234c357891b0486 0x32043c087a30eae 0x125c0da81a7036e 0xdc03783ff026a)) (q (w 0x22fc2e241398272 0xe740868864917f 0x136c4e94b3f848a 0x136c1c98ce893a7) (w 0x205c44885650946 0xa8c16e860d0c22 0x9145094c81884a 0x14ac4c884a29427)))) (q (q (q (w 0x183c30889131122 0x2646122839d05be 0x30ce159810f1865 0x25d461e8b210945) (w 0x15d420d844d180e 0xacc01b81f103ee 0x2c86162820703a2 0x8b43be80750d4d)) (q (w 0x194c30985a305be 0x301c4ba8c3d0946 0x7dc2ba841b089a 0xdc59082c903e2) (w 0x9843e281d10566 0x6a40db8295052e 0x4d41598cdb034e 0x2a590c13900de))) (q (q (w 0xb140f08cb58422 0x1a1a661c297121e 0xdc61e82df1126 0x2a6c25c4cdb8a2a) (w 0xb2415c8cdb0a12 0x330e14a82611986 0x330c66dc2610f11 0xabc14a8d07052a)) (q (w 0x6d40d381a9036e 0x1bc1ff8135092e 0x1e9a037cb210272 0x27845cc413992b2) (w 0xfec07349e19426 0x245c5cc4b218192 0x14ac3ef4917873a 0x30f411588290ce6))))) (q (q (q (q (w 0x1ef2661c03712ea 0x245a674c1c30926 0x350e3ef8d07848a 0x1b9c3c38c6715f5) (w 0x319e6a18705169e 0xdc4ba8c3d11b9 0x350e1cf889491bb 0x1c626a2c05302cd)) (q (w 0x1bd26a3c7f70342 0x224c4324d4d82a6 0x13dc3ef4d4f9732 0xdc26d8d071aa3) (w 0x169c3214d538f5e 0x225c32484330022 0x1fdc1f083210b56 0x6844ef861f0b8a))) (q (q (w 0x148a2d3c39f029a 0xb240c382031952 0x90c09285a7058a 0x81c27b8cc2830f) (w 0x354c35d8719030e 0x136c21f8b2f0ab6 0xdc0da88870f5e 0x4d424b82b50f1a)) (q (w 0x8b20c3c1b500de 0x168c426891b191e 0x1f222d3c2430c26 0x61e0378ce9030e) (w 0x221c26d84f718cd 0x125c5c187af056a 0x61c0dc81b70f92 0xe2a0c3c037026a)))) (q (q (q (w 0x2134518438b8546 0x12841038653058a 0x1aea30fc97511ba 0x1cc43f287630716) (w 0x237638c879f0fa2 0x169c4efc63313e5 0x1c641cf876313e7 0x1ebc3c688dd0d76)) (q (w 0x1ef43e48493165e 0xb2c1ca8acc91bb 0x128424f823f159b 0x19241708cb30b8e) (w 0xa8c57d87f70c12 0x1cc43f287630df6 0x1c64040879f0fa2 0x319e5c187af0f1a))) (q (q (w 0x23740dc81b70f92 0xdc0378135030e 0x11b466384a0830f 0x125c0da81a70dda) (w 0x1ab41cf80750486 0x1bc09a877f0f42 0x14545bb41a7806e 0x187a647c7ab11bb)) (q (w 0x323c4ba87a912da 0x1aac12185a70cfa 0x2cbc38487530efa 0x25b616880370926) (w 0x2b061cf85a71581 0x2b0435b8d3716ed 0x85c2e74c8f8a3e 0x8ac659c2731953)))))))) (q (q (q (q (q (q (q (w 0x184c2d1891b05be 0xe7c12184a10ca6 0x330e3ac871d0d46 0x323e01b8c8f0c3d) (w 0x331e115829d1951 0x184c2d1891b05be 0xe7c12184a10ca6 0x323c37e870f0d3a)) (q (w 0x323e01b8b2f1986 0x323c38287ed0c3d 0xbba674c037165e 0xc8421986430f9a) (w 0x128c172835907c2 0x18cc32983810706 0x221a177c39f0b4e 0x154428c82b5198a))) (q (q (w 0x33a423385850b0e 0x70c0b882d112da 0x4d40d3843f0926 0x1fdc43741a7830e) (w 0x1aac1c5894d0c12 0x1eb43c787250f4a 0x2cbc38487530efa 0x178c63785828867)) (q (w 0x1a3c25083931a6e 0x301a4b6c51f0ca6 0x75435984ed1532 0x173c137887703a2) (w 0xb8416e823d047e 0xa8c4b686130bfa 0x2b0434f86b10d72 0x25b616881711986)))) (q (q (q (w 0x68454cc4630701 0x194c324884d11e6 0x25b4353839f0942 0x25b601b82d10c3e) (w 0x1c5c34e8d431299 0x2cbc4b687050e02 0x25b601b84970866 0x34da603c39f13e5)) (q (w 0x301c35c82a3167e 0x1a5a603c4670b0e 0x1a5e288867d1426 0xb7c11582a91951) (w 0x184c2d1891b1953 0x1d8412186971987 0x301c3ac871d0d46 0x21ba34bc4670b0e))) (q (q (w 0xe7c437c9df109a 0x277a34bc6970d4e 0x1a744a6839f0c26 0x1a5c38287010e2e) (w 0x5c4168843312da 0x10ce01b81c3165e 0x1eec1cf8d0d1299 0x1dfc3d087550d5a)) (q (w 0x4d40d384330926 0x69e0c3803700de 0x286a219c8dd0f89 0x1f0c631869789b6) (w 0x1d42d3867d0866 0x4d421f86af0f46 0x1c343ab8781006e 0x1ec424981c305a2))))) (q (q (q (q (w 0x10ce0c3806f034e 0x253442cc8590c11 0x1c3416884330f8e 0x124c03a82430386) (w 0x1e043d187570d5e 0x1bc09a81a70f62 0x30a20d3c187006e 0x3cc07c82830b46)) (q (w 0xe742508c230ca6 0x68428888be8867 0x10cc23381730b0e 0x2cfc086829d05be) (w 0x5ce122839d0102 0x1eac4b6c2b511a9 0x31a2674c43f180f 0x236c1618167020e))) (q (q (w 0x14aa634c43f1a32 0xb7c30789130d2e 0x1e2434bc39d048a 0xad444384f70fb6) (w 0x33a463482c90e86 0x6dc0dc8497087e 0xb7c09f88e499d3 0x1fdc3048c690592)) (q (w 0x20438689070342 0x1ec43c087a30e1a 0x23960db81b919d2 0x31d242cc85905c1) (w 0x127c0a78c69872a 0x22440d085c70942 0x53e30486110fee 0x11be238846f0c41)))) (q (q (q (w 0x11c62508c69093d 0xfdc241825711ed 0x31a628a85870b06 0x35242504c758372) (w 0x1844674c2571122 0x1ea463a82c905ba 0x1bac23682a31892 0x1eb43c787250f4a)) (q (w 0x1e8c38487530efa 0x1be263ac1b70372 0x1e743e7872f02e6 0x21ca686cb3f0546) (w 0x1b8c3b08afb0fee 0x2041ce82451a1a 0x1284566849e90e7 0x192411f82dd0b8e))) (q (q (w 0xa8c3fb88590c12 0x1f2c3ee81a108da 0x1d743cc8d4d0e56 0x2552566c0810dea) (w 0x326c2c38583077a 0x21da4aac23d0a2a 0x71c2fbc22f0bee 0x31a45664d0d8392)) (q (w 0x166a439c03710e6 0x350e16e86210596 0xa8c59f8c690e25 0xdc43987010e2e) (w 0x2e64634878690e7 0x11b457d87f70c92 0x21cc3738705169e 0x14442854873806e)))))) (q (q (q (q (q (w 0x244c5a28a130692 0x1824307820711e6 0x20412282df1262 0x20fe1ca883e98d3) (w 0x9d41f1823f0732 0xb7416f84a1093e 0x16f4304864902ea 0x54c57d85c10fee)) (q (w 0x1f3c39786f908da 0x17ba6a9c0810f3a 0x128424f8395085a 0x1b7c0ab845d18d6) (w 0x2bec2e386e90de2 0x1fdc44881a10346 0xa8c16e86090c22 0xf8c11f883e8dbf))) (q (q (w 0x171c250849f04ea 0x19240ba82dd05be 0x17043fb85bd0c12 0x1b8c2368afb02a6) (w 0x1b7c3ac871d0ea2 0x1c4a0bac0811aa6 0xb746a7861119d2 0x1c5c36e82a308da)) (q (w 0x28a20bac1750e02 0x2e6425087870726 0x2bec23687f70c92 0x5d43738705169e) (w 0x5d601b88730592 0xb8416489550f85 0x1fdc30482dd10ca 0x234c0a980810342)))) (q (q (q (w 0x5d43c086ef0e1a 0x6e40db88e518ea 0x4d401b8187034e 0x44c332418780de) (w 0x9d615981a7910e 0x1bc09a81a70f41 0x125a1f1c1870566 0x74447045c1836a)) (q (w 0x6a4332c29708da 0x90c2e081c30dda 0x1dfc356839f00ea 0xf8c0d382b30f62) (w 0xacc0378135006e 0x6dc55243e3830e 0x61c15981a707c6 0x194c5808296834f))) (q (q (w 0x70c0d48871055e 0xe7c03a82430b82 0x1dfc3d881870d5a 0x4d43d081a70f76) (w 0x11c21f1c06f006e 0x89c2cd86530b8e 0xb2c16688590536 0x8b2238c0810592)) (q (w 0x18240a78829002e 0x20423882df1116 0xf8c0db8496829f 0x32fc5ee43e3826a) (w 0x26743f144718536 0x21641648c0503a2 0x124c597811308e2 0x17060e8822e88e3))))) (q (q (q (q (w 0x2fac4ce85a5040e 0x90c35d45a584c2 0x124c38c803708e2 0x1eac1308bdc88e3) (w 0x1c2412188590536 0xdc2498b2f0d56 0xd6423485d08dd3 0xe0425084a30642)) (q (w 0x34cc31986530706 0x1f1c35c8717073e 0x34da1acc79d0f9e 0x9842508553073e) (w 0xa6c1138bdd0ca6 0xa6c5ee422790b2 0x169608982610b4a 0x147c11382430d6d))) (q (q (w 0x2cbc37485a50c3e 0xc5a113c0370926 0x1064179802903c6 0xa5c25d89630aaa) (w 0x1614157811317ba 0x2cbc2d2822708ce 0x89e01b82d10926 0x128225dc2431985)) (q (w 0x12ec30fc65313be 0x1c3c34e839f0de3 0x124c59782270dfa 0xdc16886e902e2) (w 0x89c327870c844f 0x11c416886e906b2 0x70c0d38187024a 0x4d41f18493165e)))) (q (q (q (w 0x1722037c06f006e 0x336c551422785f2 0xf8c089806f06b3 0x53463b406f830e) (w 0xa6c16e8cd50c12 0x9842d28bdd0592 0x1ebc38c80810fc6 0x98455144718926)) (q (w 0x44c327c7ab0b93 0x34d412b85328dd3 0x2e641c987dd0dfb 0x2bec3fb86490942) (w 0x2043e386f908da 0x44c2e4470f806e 0x1f6c4aa814e907f 0x2e64396879b0f9a))) (q (q (w 0x1bdc57d87f70c92 0x2dd43ed414f8102 0xabc14b81f703e2 0x348c0a782c918d2) (w 0x1f140a7c83f0226 0x1c3e01b870f107e 0xabc12b890d052d 0x1c3c41f871490e3)) (q (w 0xdc09a84710dd2 0x61c1f18493034e 0x44c1ac806f0372 0x1de4037c18707c6) (w 0x61e14e832c826b 0x69e3b88c970ee9 0xd6601b80710d49 0x90c48581d5034d))))))) (q (q (q (q (q (q (w 0xd643a686a501fa 0x4d40d3c76b006e 0x1254037870300de 0xedc28a88c0826b) (w 0x12cc26d85d686b3 0x14344c1856f0ee2 0x170c20d854b192e 0x1b9434489c10eea)) (q (w 0x1de43b680370e9a 0x6e438183e38ed6 0x4d60378495026a 0xe7c12181871875) (w 0x1dbc35280fd1476 0x1db43b4871f0ece 0x61e0cd8b2f0e9a 0x1dc2238c2c90a45))) (q (q (w 0x23cc3ba8631192e 0x1b9423684a10c92 0x1c0c352839f036a 0x1de43b5876d0ed2) (w 0x1bc01b81351176 0x7545d68b308baf 0x11bc2748c028dd3 0x75414d859b0ee2)) (q (w 0x1d9c38f890b1206 0x1b843b8470f8ede 0x309c23781d50942 0x1c3c11e82d90b36) (w 0xb2c16681730ee6 0x1dbc3b3871f0592 0x170c44e80fd1a16 0x20451d87f70c92)))) (q (q (q (w 0x128420e8a0882e7 0xa742cd846f093e 0x5cc44582dd047e 0x342c3fb86090c92) (w 0x1b9404080fd1476 0x1c0c38f87670ede 0x1c4a0b9c74d0ed2 0x5cc3bc46e19746)) (q (w 0x1db40db81b9006e 0x1bc3b581350bae 0x1ddc52886a4826b 0xdc24a874d0e06) (w 0x5ce037876b026a 0x25320c3c1870ed5 0x1a7438684251992 0x1a922ebcb2f0e2e))) (q (q (w 0x194c3098777129a 0x175c0da876d0d0e 0xdc0b981870e9a 0x5ce09a806f0ed6) (w 0x1db43bb8d2d0dc9 0x2a7a0c3c76b0e9a 0x1c0a439c4250546 0x3142ca4187830e)) (q (w 0x6e40db8186818b 0x1d94037813502e6 0x1fc4607413580de 0xacc3bc877511aa) (w 0x1b920b9c06f026a 0x61e0da81a90cca 0xb8416582cd0bfd 0x2f320d4c61105be))))) (q (q (q (q (w 0x7f42f145ff8a2a 0x1fc61c986659936 0x194c24384a30ee6 0x70c03881710976) (w 0x1c7c0cd80370d4a 0x2f4245dc7790ede 0x29243b884db0536 0xedc2ff85150bc6)) (q (w 0x195c4b481cd0ee6 0x21343f981a10b2e 0x3d432986490c26 0x270c24f877501d2) (w 0x6e43728b7302a6 0x1dbc21287791176 0xdc3bb871f0ece 0x5cc09a806f0ed6))) (q (q (w 0x119c28a85868bff 0x1bc2ff876c9177 0x238664d87a88bff 0x157a472cc9b0de9) (w 0x125a486c4c1097a 0x1c0a2ffc19b0bfe 0x25562ff806f092a 0x194c0c38613099d)) (q (w 0x1a1c121839f00ea 0x1c0c0da81b70d4a 0x1dac01b89550ed2 0x17fc0b9813500de) (w 0x1bc3b2806f0eda 0x326c5468b06826b 0x1de20b9c5150a16 0x49456082ef0e86)))) (q (q (q (w 0x89c2f441878ab6 0x744556822d0832 0xacc14b82950ae6 0x10fc0c3874d0226) (w 0x1da41cf824307fe 0x27cc56041878922 0x1bc43bb4227873e 0x1da4352839f030e)) (q (w 0x1244597871f0ede 0x61e24981c302e2 0x744177c29b052d 0xda267c22d05c2) (w 0x1db409a806f030e 0xa0c387418780de 0xb8416f821704e6 0x1de22ffc22b045a))) (q (q (w 0x17fc378c23d1936 0xe4c30485c50bce 0x2bec3fb86490942 0x17fc37881a88bff) (w 0x1dbc38f81250ab6 0x1924250839311a2 0x166a2ffcafb0fee 0xb8416f821704e6)) (q (w 0x1de464d823d0456 0x17fc3bb842d0c42 0xe4c1ca83990ee6 0x1924250849f1732) (w 0x17143fb85e70c12 0x1b940408b7315f6 0x1c7c3b3876f0ed2 0x124403780370bff)))))) (q (q (q (q (q (w 0x1db40c381b9026a 0x1824267418780de 0x133e2e287f70bce 0x124c03781870e05) (w 0x1be0378765026a 0x4d61308bed1a29 0x173c3e88ca70f99 0x85c14d82730592)) (q (w 0x8ac48d82df038e 0x1fdc2f38609045a 0x1c412181710b8a 0x216413982ac830f) (w 0x2b5c3b142ad8592 0x18041568931040e 0x3ec38e875115a2 0x329a156c14d01fa))) (q (q (w 0x1ef43dc860185a2 0x684121855b055a 0x1c409281870346 0xab616887bc830f) (w 0x1ada0c3c2b5030d 0xad4378c6bb194e 0x1aea387c037030e 0x61c387895585a2)) (q (w 0x90c57e4187806e 0x30cc18c470f80e2 0x1c3c16482b3121e 0x55449249698566) (w 0x255415986f0924b 0x61e01b818712d2 0x1bc63f284251999 0x23343ae88bb093d)))) (q (q (q (w 0x242c140830c9177 0xa06038824301fa 0x12ec32984871175 0x1d6438e88cd0ec2) (w 0x1bc416888590502 0x1c412181710336 0x232c16888588503 0x90c03882810f7a)) (q (w 0x34f40bd8d368503 0x109415186bb05a2 0xa0435686a30d72 0xabc0cd835a8503) (w 0x216414d8cba861b 0x90c140830d05a2 0x4d2186c03700e2 0x1ee442c829b121e))) (q (q (w 0x1c418687bd05a2 0xc3601b82810486 0xabc48781350d6d 0xa0418686bb05a2) (w 0x2bea0c3c037030e 0x3f430486e30fee 0xa060388c3b1236 0x11bc1fc841d093d)) (q (w 0x166c0e783a50752 0x194c16582cd065a 0x101a165c5a70a46 0x17341ea82eb0606) (w 0x8242ef86150b22 0xb1457b81670086 0x33741158207042e 0x71c0ea81d30bce))))) (q (q (q (q (w 0x148c48585c50c7e 0x3f451d85a7053a 0x74e03882430336 0xbae0d488d115f5) (w 0xc0e3ac871d0dc6 0xc0c07e847103a5 0x49412180710502 0x74e2ad8187006e)) (q (w 0x350435a87ed0d75 0x106c211841d0c12 0x11b44e087f704ee 0x1a6c07e8cef02a6) (w 0x1aa434f86b10d46 0x74e0c3803703a6 0xa6c3de834f11d5 0x2bec3fb86091236))) (q (q (w 0x74c35686ed00e2 0xb2a0e9c187006e 0x1d4c51d824301fa 0x1e9459786ab0dd6) (w 0x66c3d0878f0e4a 0x1b8c23688328597 0x27042cd8cea861b 0x1cbc37c82cd065a)) (q (w 0xa74291879d0f9e 0xa0407e8cef0546 0xe2a140c0710486 0x1c9c3dd86ed08da) (w 0xa0614087910f66 0x1ab435c8d2d0d35 0xb2c0e9830d0502 0xbaa0e9c187006e)))) (q (q (q (w 0x4d439686f70f9a 0x9fc092870f0592 0x156c01b80710486 0x1bea140c2b3121e) (w 0x1be437b826113d6 0x1f3c39781a88597 0x2bec24f88d1084a 0x9fc09282cb08da)) (q (w 0x1c469986530486 0x20e448d41a9806e 0x10b41d2860907f2 0x127c25087f7085e) (w 0x1eec376846d15f6 0x6a43c887b30e4e 0x1c469986530502 0x310a0d4c0370486))) (q (q (w 0xa062a588d515be 0xacc48786b70d76 0x3a42e486b68597 0xb2c35c84251386) (w 0x125c0d486ad0d36 0x61e0cd818703a6 0x309a0d4cd090fbd 0x31020e9c865115e)) (q (w 0x153417b83b100ce 0xb2e25b8b2b086e 0x288414580c31851 0x168c42685fd05be) (w 0x74c14e82450c26 0x15d426d852a861b 0x1322196c41b0936 0x194c33184a10876))))))))) (q (q (q (q (q (q (q (q (w 0x1f321a7c1d5061a 0x1e6a1adc7d10c02 0x1cb21c5c79f0c02 0xd3a1d2c7310c02) (w 0x108c20e857509b6 0xc34329849f0836 0xa6c1ad838b074a 0x329a1a7c1d503a6)) (q (w 0x10de16883a9856a 0xd3c21dc7630ebe 0x19f4196434f80fa 0xe2c1d289bb061a) (w 0xa6c22a845d06b6 0xcb612281d503a6 0x2ae43b18c850ebd 0x1f41a78467065a))) (q (q (w 0x1d7c6538762865b 0x240c0ea82c90536 0x914196890b1116 0xcb407e843a865b) (w 0x154428a8d24865b 0x15cc25c87db09ea 0xad41688ca70aea 0xd3c20d8330869f)) (q (w 0xd3c0d4438b8352 0x117422a89bb0836 0x1d721a7c4c30716 0xcb41a7838b9a12) (w 0x1d7c16888dc869f 0xd3c07e875d0ec6 0xb2c3f1432d865a 0x28cc3ea42cb8fb2)))) (q (q (q (w 0x219426d8d2a869f 0x2ddc14d856f0a22 0x9141a78ca70a96 0x117467843a585a2) (w 0x106c238c3310877 0xcb416583a50937 0x1d8a165c06d006e 0xb2c1d2c75b1a3a)) (q (w 0xd3a165c037065a 0x126c2c8c2d10752 0xe2c01b832d0352 0xd6c2e742cb8596) (w 0xa6c14e81c7042e 0x2194485888b0456 0x17142f38171048a 0xd6e0d187f70c12))) (q (q (w 0x106c1988455166d 0xdc1ad81a90b22 0xe940d185c3116e 0xb2e01b832d0596) (w 0xcb416580fd0749 0x10dc3dc42cb806e 0xb7a165c2cb0f7a 0x182414582291242)) (q (w 0x17143fb889d0bce 0x111458d432d8b86 0x346468b435b91aa 0x117419883a58836) (w 0xcb43448a210df6 0x32f221bc0fd006e 0x270224dc19b19ee 0xd3c37b85918836))))) (q (q (q (q (w 0xa6c164849b06b6 0x1fdc304886505be 0x1bda2d3c2451442 0x54c37986fb192e) (w 0x91421b81d50b4e 0x33c419845cd806e 0xa6c12d849b1a2e 0x170c44e8c270516)) (q (w 0x1bea24dc0fd1442 0x54c6a683b711ca 0x173421b823d0936 0x1f6c1ac87d4886f) (w 0xb7c14d82c906b6 0x1fdc30481a905c2 0x34246a645df9442 0x10dc11281d50bbe))) (q (q (w 0xd6a21bc0370b9a 0x2194471829b0592 0x127c3298613048a 0x1d8c1d2838b0b9b) (w 0x10dc371846d0ebe 0xd64379438b806e 0x218c2d343598dea 0x8ac16481d5040e)) (q (w 0x3f4122888b1216 0x10de51d85c50bce 0xa2c103814d1319 0x3f401b822f0936) (w 0x17142f385c3113a 0xe944e0449b9476 0x6a424d81d506b2 0xb2c1c58037086e)))) (q (q (q (w 0x1d8a0d4c18700de 0x8f4122875d1936 0x192425083930606 0x1b8c2368afb0fee) (w 0xdc092838b0352 0x1bc0c382cb0ab6 0x14640c487b68353 0x264c20d85db0b9a)) (q (w 0x1bb423687b90a96 0x1bc16581a90f7a 0x17ba0d4c187006e 0x11742c584a10746) (w 0xcb43298a2102aa 0x108c12280fd061a 0x7f405d42cb883a 0x136426a803b0712))) (q (q (w 0xc0e0e88c1f096e 0xb2c510845d0661 0x1f3c3978303065a 0x9140bd87e10f3a) (w 0x1dc03e806d01fa 0xedc51487e482f7 0x11c40bd84250fba 0x222a0bdc0fd006e)) (q (w 0xb2e1228865198e 0x25cc11e8c1f1215 0x1f7469a83b71936 0x1cbc3f282d10596) (w 0x2cda165c1710f9e 0x192416584251096 0x1fdc45b85e70c12 0x5ec51d85c30b8a)))))) (q (q (q (q (q (w 0x127a0bdc03701fa 0x762098c1310876 0xb3c614821f173e 0x91443288e30552) (w 0x244c32985a30c26 0x17ba0ecc49f0c9a 0x11ac234896f074e 0x1d7412281d908ce)) (q (w 0x162c2ec86051996 0x1d8c09880f50b2e 0x5c401b807d00ee 0xb2e3a8871d0eb2) (w 0x176430281d91a41 0x194c42681a115a2 0x1c743ac8171093e 0x21920ecc7630ea2))) (q (q (w 0x179c30482451952 0x14542e287f70eba 0x119c22e85870342 0x4c407a80fb03b2) (w 0x1d84165876305a2 0x5ec3ac871d119a 0x6a40c3803700de 0x24940cf417b82e2)) (q (w 0x182408687f70746 0x1eda0ecc24510ca 0x1e440ec82cb9996 0x10b421787270f66) (w 0x21941d1810c859f 0x17bc1658303848a 0x10bc21682cf18d6 0x1c9c3de807700fa)))) (q (q (q (w 0x2192165c7910f66 0x96c3db8c711032 0x34f43dc8a0b0a2a 0xb2e3de82d10596) (w 0x1edc167c3b71935 0xb4442c823d048a 0x1eec46582cb0f7a 0x61c01b817b0eaa)) (q (w 0x139c66b417b8352 0x28a43de42cb8336 0x1bb462487b7076e 0x1c9c3aa87bb1196) (w 0x5ec16587910f66 0x5ee0c380370352 0x2ec05983711989 0x15d42b981fd0a9a))) (q (q (w 0xb2e0ea87a68353 0x5ee0cd817b092d 0x2ca186cbed0015 0xcb6031803b03e2) (w 0x1f8c48784df061a 0x337a198c2b300da 0xcc44c482b3197e 0xb1a198cd05006e)) (q (w 0x3a440443599a4e 0x98409a82950592 0x2e41c982768717 0xe2c14a823d01d2) (w 0x21c02687e304c2 0x243c0cd814d02ce 0xc3213bcb6b0566 0x243c13b87e3015a))))) (q (q (q (q (w 0x61c0bd83310566 0x176c3a0427780de 0x32bc28785190972 0x243c0b3805900b6) (w 0xd621d2c19b0566 0x30cc0058c550422 0xa04159890f074a 0xacc487833104ee)) (q (w 0x9de0bd818700de 0x57c0b082af0619 0xcc61c980b48503 0x30ba140c2810fc5) (w 0x2a22140c28102be 0x9845518995020a 0xc621acc2810fc6 0xb44161899504be))) (q (q (w 0x59a140c28106b2 0x2ca18cc005000e 0xd661c5823d0076 0x7f426b84b90a1d) (w 0x2d4059838903e2 0x13402d83590076 0x243c0b3808700b2 0xa04157814d0336)) (q (w 0xd66037818702f6 0x5240a083f5148d 0xc40878a430713 0x84469d82c68717) (w 0xe2c00580ad0f72 0xd641578281121e 0x5ec0c3806f04ee 0x1f4a0bdc19b092e)))) (q (q (q (w 0x75410284f109ee 0x297c161418783a2 0xa5c00d838884ef 0x125a00dc10f1486) (w 0x5ee0cd817b06f6 0xa06002800702dd 0x5bc1d880871881 0x52406f817d0bb6)) (q (w 0xa04463803b0282 0x5ec3bc40878336 0xa0607182f682fb 0x21e0d382b5010d) (w 0x15d42b985511989 0x2bbc62043598bb6 0x6421c5c35900ce 0x11342ed8a8300ce))) (q (q (w 0xe2c06f803b0296 0x176c2a885728717 0xe2c1da83b105ee 0x125c0d38087056a) (w 0x5ec0cd806f02fa 0xbdc27a8574810f 0x13dc2ba41a78bb6 0x19c2ed814a8717)) (q (w 0xe9606f81910076 0xd621d8c0d510d5 0x7dc5da43598566 0x317c1dac57511aa) (w 0xacc1d8816f00b2 0x7dc60743b18336 0xa5414b826b07eb 0x2c03281910266))))))) (q (q (q (q (q (q (w 0x11fc15983b5132a 0xa5c0fa814080cb 0x19603280df020a 0x125c15983590762) (w 0x5ec0cd806f02fa 0x7d414b4087810e 0x196159806482fb 0x9ae0bd808707c5)) (q (w 0x1b94121807105d5 0x49438f876f0d4a 0xbae13f855b006e 0x238c3b9823d059d) (w 0x2354164841b0b9a 0xbac5b9877506b6 0x1de424b82b3006e 0x5ec0cd808704d6))) (q (q (w 0x9ae2128130810f 0x1dac3a6877701fa 0xec631182e085d7 0x12ec22e8653093d) (w 0x3a42678afb0342 0xf8e21280710262 0xa5c131832d0015 0x4c43ba80e9052a)) (q (w 0xcb64ca842500da 0x4c43b880e91535 0x85c196886109ba 0xdc0b885cf043e) (w 0xcb6212876f0e3e 0x17742d181d1008d 0x3a42c98653052e 0x2dcc4e182cd093e)))) (q (q (q (w 0xa6c154832d0dca 0x1a9421282c90762 0xdc38f876f07c6 0x6841d38bbc808f) (w 0x3ec07a87f712de 0x119c234846b08ba 0xb7c47181310c12 0x1d9c38f8037008e)) (q (w 0x21c2023c4250ede 0x1a940238773076e 0x1dbc38f803707c6 0x11e212813101d2) (w 0x90c3b982cf0d49 0x1ddc023823d048a 0x1dac03780370ef2 0x125c0bd808705d6))) (q (q (w 0x301c3d740478336 0x11c248843f010f 0x6840a6893a81eb 0x5ee42789de81f7) (w 0x2041ce886f1a0d 0x235427b87da85d7 0x136c1758d51065b 0xb2442c829b110e)) (q (w 0x4021d3c081087e 0x189c2d8830503aa 0xc8417185990b1e 0x118c00b88e3070a) (w 0x8b40ab815508ba 0x1fdc41488f30342 0x24c444586090392 0xffc09283a705be))))) (q (q (q (q (w 0x3242080c0370102 0x221c56784db0ba6 0x182416e829b053a 0x7542e187f71306) (w 0x326c28a8c8c8643 0x221c46a84e90972 0x1f6a1d3c43f0922 0x10763ef83e38e86)) (q (w 0x179c142891f045d 0x108e2e185c5113a 0xb1413782071245 0x68457d814d0b9e) (w 0x1b043ec81d50846 0x1d8c39887d10fc6 0xd3a21bc2c9006e 0x10fc21181d511ba))) (q (q (w 0x1d7a1a7c0370102 0xad41d3443b8e86 0x68457d845d191e 0xb6421b843b069e) (w 0x10fc248819b0592 0xdc11f823d0102 0xc8c3ff822e869f 0x178433381cd0412)) (q (w 0x3e40ab8ad10cae 0x75419081a30342 0x1e7c3f186c10fb2 0x10fc3b187310fa2) (w 0xc8601b823f048a 0xad421f832d110d 0x91420e834f0642 0x204023843f0202)))) (q (q (q (w 0x11c13a803701ea 0xe74437843281eb 0x2a5a080c2730102 0x3a423f8a83104e) (w 0x307c35c8c3902ea 0x161c23389ad1582 0x216414d81011a6a 0x1e740cd806f0592)) (q (w 0x1eb4040872f0f9e 0x1f943b080370922 0x40607a80470fc2 0x20a44778c1f0459) (w 0x24c469a8609040e 0x2040808c6905be 0x1f9401b84910f5a 0x40607a80470fc2))) (q (q (w 0x2a340ba82d11729 0x1f7469a86b91936 0x40411e82450486 0x1eb401b819b0fca) (w 0x40602380f50922 0x34ba13ac2af1535 0x20fc3f04321802e 0x3d602380f50202)) (q (w 0x1f41818d2903b1 0x136c558410180ee 0x151c23385610942 0x1ea428a85830b0e) (w 0xec4217842d0202 0x1ebc3d287250f1e 0x1844448860d102e 0xcc2080c2a305c2)))))) (q (q (q (q (q (w 0x5dc01d84a100c2 0xb44375815308da 0x1b459781010592 0x182c2de87af0336) (w 0xa8c17086111122 0x2bec16886ea80c3 0x18243fb806110b2 0x1863d782a305c2)) (q (w 0x1e9c16e81d50fe9 0x136c25984b70592 0x14545ba886d172a 0x1ea435583bd0786) (w 0x8f4122824311c2 0xa8c3d787ab00c2 0x44c248864e80c3 0x5de15787ee8203))) (q (q (w 0x124403081010ea5 0x168c42680fa80c3 0x28a43ae40fb8c26 0xe4c1cf839d0d46) (w 0xa8c07d87630c3e 0xb2401b808110b2 0x1f4c26d8b6281f7 0x205c0e881d50ac2)) (q (w 0x2c52080c5c30846 0x7440ea87d3096e 0x2b9c103800b0bee 0x4040d0814d058a) (w 0x173c4dc827b04de 0x1f2c39587db02e2 0xb24040855b159a 0x187c4e985608203)))) (q (q (q (w 0x7662e1884d102e 0x1f64276831109ad 0x81c2fb81d103aa 0x6840a682c504ee) (w 0x173c13d826f03b2 0x319c3f187d102e2 0x2042ad84910336 0x145465041d98592)) (q (w 0xc4628a85528607 0x404164830303b1 0x8f4122823f05b2 0xdc023806101f6) (w 0x3432080c0f500de 0x20408081cb8396 0x1bc02380f500c2 0xc0c3b14101806e))) (q (q (w 0x8f412281010eba 0x3d403082c901f6 0x3ee0378037008e 0xb440e487d11a51) (w 0x1fdc0d188591262 0xc12080c2dd0c12 0x17843138209127e 0x5540ab8ad10b32)) (q (w 0x40411f81cb05c6 0x127c1c2842d05c6 0x55c22e846301f2 0x6840d185c7072a) (w 0x20a447988910c3e 0x182430886130fee 0x20415186df05ba 0x55c0aa83208203))))) (q (q (q (q (w 0x1fdc41481a1045a 0x55616f888b0c12 0x145464d82d1190d 0x90c351876302ea) (w 0x1d443ae8155047a 0x3ec63481010e3a 0x12441ff819b024a 0x3d403080810ab6)) (q (w 0x3ee01b806f008e 0x2a6c3ed8bd505d5 0x16943f182af0622 0xdc040855b0592) (w 0x17243f141018226 0x1c3a0e5c11302af 0x53c41f86b7055e 0x1f6a0a7c1cb05a2))) (q (q (w 0x16943f181cb8622 0x3ec0808c69029e 0x3d42ad80610102 0x186023803700de) (w 0x1de407ac43f0e85 0x18402387770eea 0x2a0c12b8a8c81f7 0x2cfc3b985150b0e)) (q (w 0x352430f41018ed2 0xb743b9861304ae 0x1a9408082c918d2 0x1de404082270546) (w 0xdc3b485ff0e9a 0x2dd43b9414f8922 0x87c4f081f703e2 0xa6c15482970b9e)))) (q (q (q (w 0x7663bc876f0e3e 0x184c352839f0c3d 0x11740ec82e10202 0x1da404084cf0342) (w 0x766164877902e2 0x90c16c81010d49 0x4063bc82c903b2 0x326c3528a8d1821)) (q (w 0x1dcc11e82430a2a 0x2840808c6902aa 0x17fc04087790eea 0x49438f87670ed2) (w 0x44c13f849107fe 0x11c03080fb029e 0x97c6284047806e 0x17c2030c9b90016))) (q (q (w 0x5ac510828704de 0x182403e80770fee 0x3f4122886510b2 0x96c40a8a2080ef) (w 0x1dc30489670fee 0x1abc66587c310ca 0x1d5c46980fd1876 0x1de3e48793006e)) (q (w 0x1f2445183a91346 0xd6a03ec0470f8a 0x1f43e28077056a 0x1de02387c90f62) (w 0x2c441228c9b0f85 0x4140b340a1847a 0x3ee55182c311b6 0x1f140cd807704c2)))))))) (q (q (q (q (w 0x1de02387b100fa 0x67c3ab80e90b91 0xb7c30487f70d12 0x241c05080770592) (w 0x1f243e2807d0dde 0x125c02387b1006e 0x12dc5ff40778336 0x11c03b876c80fb)) (q (w 0x1fdc57d86ee80ef 0xb8442c860905a2 0x1e8c04080f511a6 0x7cc26a40a18922) (w 0x79458a41018402 0xda0aac4b7029f 0x1f143e4876d0142 0x52a050c04700ee))) (q (q (w 0xec1008265031a 0xf5c2a7854312ba 0x2a3441382f7172a 0x14545ba88f71936) (w 0x91412187c30d5e 0x20fc050418d847a 0x1db43e487c5031a 0x11c03b803700de)) (q (w 0x1de4d68586808f 0x28627b82b500bd 0x6ca0c6c109140d 0x2df40ae89b9177e) (w 0x106c15a814883b3 0x39a113c031093e 0xa6c0a48141088a 0x89c329861305c2)))) (q (q (q (w 0x6b40b2800b0062 0x8445df422796d6 0xbae5be82c50366 0x1f9421282a3101d) (w 0x7645b582eb044e 0x2df43d780750d76 0x1ef43b18779092a 0x11c01b806d0e32)) (q (w 0x42413b430580de 0x281a190c15d0366 0x29fa191c4b7164a 0x2cac14d81d1005a) (w 0xb8411680a902b2 0x184c2d185af096e 0x28b4374861f0fb2 0x2c3f182270d76))) (w 0x2df40ec82eb02ca 0x1ef43b184950f5e 0x44f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(8,58492806812863092120054705165023977486),(9,1094490171595145262),(10,50180425894264476946820393908281098274),(13,6789226065828324253831),(14,133606166216734),(27,1425454),(35,1008901984310796319),(47,1121528813937164464),(48,846779546565058694),(50,5132066185827748004927422772494489),(55,123156980572313),(59,9335147005764360061116),(62,8966158068998334767238),(67,1121515068296732750),(79,927837191354318991),(80,136905372336281),(86,1094477526070411403),(98,64327000678444),(99,65289816507427531120648328),(110,9298226493270062104711),(119,175934276116540),(122,1139547611231608985),(123,132506319446221),(125,56826413428427737531646105),(128,15503999161),(129,5903674262249740066958),(134,97025631923314147166126128),(138,1094475325906346131),(139,968375087236792467),(140,828762947891486858),(144,3579064711049407315990),(151,1139547611231781084),(152,436897548205285398),(154,8965964399369474465938),(156,4665464276710245268115962200522799),(159,1139547611096883345),(167,127008761372807),(170,133606166683783),(171,1135009922716737686),(172,1094498968627724434),(180,102265185861787),(181,3383607),(185,76473450430188401345249424),(186,2821381864944671919760607952217801469595492431),(187,7969817686545534206097),(189,3431454729112956125198),(190,101167351906441),(195,616549756645688114913227431975),(196,136905372827793),(198,73449143430110641950761111),(206,3209985700644520189978),(211,9187564032779477254297),(212,616567589777483155766751903880),(213,932341341542989959),(229,1139547061408465008),(230,2900067),(231,1819509228529090594),(233,279800745413401521712850583583),(235,2066283061724846432270),(236,56826413324834500674527374),(260,163830185680906),(269,12618036865563303231567),(274,3288653839),(275,1544941848663236935287391803634379255799912454531546734606),(281,96218677125255),(288,8295805143538884275084386078416930),(292,113811198918795),(302,168228769128466),(309,544988887064502294),(314,127005875183766),(315,8965964399367662289030),(320,918844285683703957),(335,842259452384067718),(342,963874236656754774),(357,8486430058314276921383),(359,1139543210768859281),(374,139104395927756),(375,100616455241785),(382,136905506873557),(384,13577312604388730871887),(385,139104395690160),(386,343041848581089124464296633104336089907215),(390,8965959894120512241802),(392,1139547061408899260),(396,86871888846983),(400,601695685506019648101648900238),(401,8966158054153115754639),(412,1116994972370542679),(418,11807055738833969094712),(428,1139547608614101145),(429,626472924476799959270897713305),(432,100617059246230),(436,15168282794),(446,136903762043084),(452,55617192357313042611093640),(453,136905372663992),(455,8523413689380864647334),(466,5050864740543042870410164439244945),(471,132505379938511),(472,626454483856473270054608633904),(474,9335174016363987927223),(483,132506655146167),(486,1080987069898670224),(487,8265100726655300206736),(492,626464154967882281909593055280),(497,1139547611030290544),(502,133605831123122),(505,15637799054),(506,1139547611231355047),(508,14942313105852063088706),(518,14564352151),(526,136905305555056),(532,122408203798455938494070850),(540,6789122482487138918535),(545,29319698144468333356040209),(547,116562125742280),(548,8560329705974532849870),(551,1117015867454570701),(562,226503757856816),(567,123314123386407213708361757),(570,123709890822301),(574,9335142504911968256201),(578,124258572910733),(579,1585329197751664657),(580,1489759289743683247312242387753747607716418384246697304209),(602,96218408804491),(607,1139523418150019213),(613,13208337187767973437478),(623,1094477526137757862),(624,164713781428663573040849641862955673337890),(626,277330306866276256178634063906),(629,1085494517279621265),(631,176478126538832),(633,133606166569158),(639,569517707998579937309006938246),(646,1139547611231699126),(649,1085497266327126161),(656,1094498417932353582),(657,2398346971400487747601),(676,204517015191604),(681,1139547061408858300),(710,4464580488031405129753),(712,8006323824986247389213),(713,1747451634491162658),(714,64324853137426),(717,1842027226665943074),(718,1508763056686546982),(719,3023169),(720,235851754471504),(721,3547439),(724,3350793),(725,3481873),(726,3514641),(727,3547409),(730,3449113),(731,136904701657304),(732,3547417),(733,2066283061724846440470),(735,2951834876848101343246),(736,1360178899841269774),(739,1585333595798102089),(740,1094477526070403222),(741,1094477526137757735),(742,2821383229231421100115453335267089152062529583),(743,3689623562909435314204),(744,2434136767347830231678982132613144),(746,846779546028261515),(747,41210611639162664102698576297570197534),(749,136903761952921),(750,3186987),(753,139104396050640),(755,3481903),(757,34155991687194967395319822),(759,14315123807345938333762),(761,3055923),(762,1589801458478759958),(763,299601136580997818180438376462),(766,3547447),(769,7490224873471770607772),(771,15838961803),(777,3547457),(779,626472924476854022259514900667),(780,14647165200672710262850),(781,8523350641186648252554),(782,837771247530205330),(783,1945608370707357710),(784,15052993570294320398402),(786,1035941177416278159),(788,14832836817),(789,136905574031573),(791,1585388571379564624),(792,100949106403997718168330257),(795,1139544861982859464),(796,3247018808625449877526),(798,1085489020191482032),(800,132505379938449),(802,1121528813937500377),(803,139104127451336),(808,279805884750272098667825020966),(810,1089974476467519658),(812,3342435),(813,3579082724901046706193),(814,851278747542053002),(815,1400676665629884454),(818,16980517072),(820,1441218405574606873),(821,911224822558414989117568442382),(822,139100771557515),(823,11437526291494759243798),(824,4169450593402942357552),(827,202866405605456),(828,4464634531228745654297),(831,846779546028187787),(833,1896081970556502072),(835,106394622638975222121504855),(836,1288077325875011613),(840,139104395854029),(841,133605831188693),(842,66497229585940075653529739),(843,5050854827651819221154445209862191),(848,842273746773524627),(880,1139547605526511646),(884,255041945181199821217651351566),(894,76473708761167724375113840),(895,1008923974476701785),(909,136904768684215),(921,6899902035466106880046),(922,1044962121035997319),(929,139104933011672),(932,4464634540575601393744),(1011,95665095319569),(1012,95667176218673),(1013,12322934001327489499206),(1014,139104932995288),(1016,16980516945),(1017,3383655),(1019,3383583),(1020,2629919),(1021,176473696845846),(1022,3247018808627060531226),(1024,9150621011627119288416),(1025,9150621011629736509529),(1026,69518842983037269615321177),(1027,1445681871819456550),(1029,9150666047626010296409),(1030,846779546229465235),(1031,3579082729848245256240),(1032,2941215),(1033,157784281120816),(1035,3449209),(1036,3088705),(1037,12618009843415447429145),(1038,4464634540573453647920),(1039,3088753),(1040,299616552525258935523852427281),(1041,9150593986187708997784),(1042,133606233923782),(1043,119311441690777),(1044,3383599),(1045,4464580493531446706232),(1046,36574175471427284195803161),(1047,4464634536726706651192),(1048,13872496542763753201752),(1050,1589814102325452822),(1051,3088695),(1053,3088743),(1054,100615985488010),(1056,3481959),(1057,100617260687510),(1058,12282380438),(1059,119311240405195),(1060,3023183),(1062,3547423),(1063,238046348001294),(1064,4021840609816351178786),(1065,102816082608270),(1066,11142297321521979711530),(1067,103366643630123),(1069,1099011914909532372),(1070,828762948495417479),(1071,9335147008512400974026),(1072,34156139369243293977493518),(1074,1441214007528063023),(1075,1080949679992873053),(1076,1734183115005848895502),(1078,129757540368588),(1079,418878751112421390),(1081,36573585126071831024336951),(1082,1094477525801844870),(1083,11437526296992653131814),(1084,3023207),(1085,34156139369264188121284678),(1086,72846340956976084891861126),(1087,129754184671371),(1088,166578092195854),(1089,102816283074587),(1090,2028478670243140771177216585777168),(1092,1139547611231568050),(1093,2398346971950243561486),(1094,12684861504),(1095,1139513522008596634),(1096,3514721),(1097,2892097),(1098,176478126571600),(1099,3481935),(1100,3514703),(1101,24181431311148993462222862),(1102,3449143),(1103,157786428899408),(1104,102814874558598),(1106,3579082725450198777904),(1107,139103322218696),(1108,1445681871819423758),(1109,36574286156372784414244886),(1110,4464634531777360658488),(1112,2398324453952576495638),(1113,2810167),(1114,1292563883072208918),(1115,3449175),(1116,2810143),(1118,3383639),(1119,1292595222710714416),(1120,1121528814205984976),(1121,133606166683849),(1122,1292563332980850710),(1124,1891538234929102862),(1125,1117010367546572857),(1126,9150593984536427307062),(1127,2892119),(1128,3514655),(1129,1117015865104793657),(1130,1139547611231617208),(1131,2914878330610391531537),(1132,136903694680231),(1133,103366643826827),(1135,1589797059895279630),(1136,9334989363281035919438),(1137,3579082729848245289008),(1138,9334989346787019325468),(1139,102816149790886),(1140,129755929600175),(1142,1855549574715473976),(1143,133606502359210),(1144,2398346971951317434382),(1145,3383631),(1146,2892111),(1147,1139543210634641553),(1148,1139547611231748312),(1149,2744607),(1150,3247018808625449869326),(1151,29319845718421472788291606),(1152,13208413754460270542886),(1153,2398328957551734079502),(1154,14832328853),(1155,1008892084880662555),(1156,842269899086766219),(1157,1771099121151404851214),(1158,206716307021912),(1159,842274297670213779),(1160,132505715417264),(1161,3481969),(1162,129753781854347),(1163,4169432588352093806640),(1164,138554573168849),(1165,1441187618644942865),(1166,6494024117452704669832),(1167,103366642786347),(1171,247607957051759257103510880262),(1172,1896143544348737592),(1173,13872496542762679066649),(1174,8966162581944348033224),(1175,226503757889584),(1177,175934544551992),(1178,10589273356106358784051),(1179,136349642858551),(1180,1139543212446982356),(1182,132506722107577),(1184,13872496542762075086873),(1185,13208332681418425950255),(1186,139104060145781),(1187,15167873163),(1188,15167496235),(1189,15167774859),(1190,11806461178466844139537),(1191,927803650880184337),(1192,139104396001450),(1193,139102985822317),(1195,102816149790862),(1196,36574175493948579860906031),(1197,235859270705244),(1198,139104597450972),(1199,711635265403674654),(1200,1360165705768886314),(1201,136355885498585),(1202,34154552728568326877552662),(1205,11745443982),(1206,1139547611231617177),(1208,977391632407462054),(1210,1080977169931051089),(1211,905332938857906342),(1212,1044949474571321408),(1213,1080959577744744497),(1214,1080943079768596527),(1215,127008761127095),(1216,127558851551271),(1217,3449191),(1218,16175169744),(1219,136904298930380),(1221,13872496542762007986201),(1223,31435871654542306642878486),(1224,616549754321222703099085815855),(1225,16712106200),(1226,12282175623),(1227,136355885326525),(1228,132506252378321),(1229,8539496118570289373311757392994342),(1230,1094477526070509718),(1231,1094477526070542490),(1232,139104060383445),(1234,8486186851289478258712),(1235,134705007009948),(1236,116561923940489),(1237,977398780709626007),(1238,1094504467327066318),(1239,1612380482799722594),(1240,13624279181),(1241,1585320401323089945),(1242,136905573982409),(1243,1585333595798208599),(1244,103366643654795),(1246,118209782145162),(1247,2211030260196135593567107280027661),(1248,3579064714899308666909),(1249,436897544447172630),(1250,1288077324264357913),(1251,1094498968359362743),(1252,55497297272978710892022359770565558278),(1253,170976138674190),(1254,2066283061724846407694),(1255,9335169526510806311126),(1256,1008927826257715356),(1258,3579064714900986707990),(1259,247614305056154502556540813318),(1260,123709622419609),(1261,3579060207452397428761),(1262,3579064711049407315982),(1264,34156139337732942140547119),(1265,1099011914909311159),(1266,13208413754460270772294),(1267,112736502093620529255030818),(1268,235851754438736),(1270,15503999174),(1271,16309346502),(1272,193528073035864),(1274,1094477526070608022),(1275,1094478076094898330),(1276,1445722007819452472),(1277,5866758253904959512715),(1278,3579064711052628934726),(1279,1540278906014359574),(1280,12359710381037968343054),(1281,3514711),(1282,34156139369260889183813712),(1283,1094477525802115206),(1286,1697919189174255696),(1287,968390481809039495),(1288,1950088878576943126),(1289,111225344855148633803726895),(1290,193528609906780),(1291,1117015867252736089),(1292,9298276039463033012434),(1293,136904768684185),(1294,4169319983513908494353),(1295,4169450606599229603919),(1296,1288077325875011610),(1297,12988012083498749386766),(1298,35364769950886800243834932),(1299,133603213631638),(1300,139104395853969),(1301,100617059221646),(1302,1135020365459497041),(1303,8560329705974331457736),(1304,157240564899854),(1305,136904701575321),(1306,132506990690510),(1307,36574175471422335386845231),(1308,1139544312227045589),(1309,1288077325875011598),(1310,4464634531777360658457),(1311,1288072926217846801),(1312,11806425149669825175577),(1313,101167352135815),(1314,1540347081171599447),(1315,116560246309013),(1316,72846488431799447537066040),(1317,4169319985712931749905),(1318,1288077324264382489),(1319,1094475876803010707),(1321,1121529913046393045),(1322,1121530463808979152),(1323,101167352135857),(1324,3247018815222519644185),(1325,238048629981240),(1326,1094477525197996179),(1328,176478126571608),(1329,1139544860908806301),(1330,4169432579004432842800),(1331,824242854582894726),(1332,8965964399367460831366),(1333,792729753094414482),(1334,1139543212044173516),(1335,931027632943218496799532130360),(1336,1020159315771765876592269074488),(1337,103674724075314193145274424),(1338,66498742345056558871937164),(1339,129757540491470),(1340,11437373169657520111641),(1341,1950089428668301334),(1342,9335174030110500815065),(1344,1932097572630626384),(1345,139103053611165),(1346,132506990354608),(1347,1094507216106086601),(1349,132506990485703),(1350,132506990485680),(1351,9298276039463368556754),(1352,133606502359242),(1353,13873626949018398163028),(1354,1139544311555875029),(1356,1504246261308678158),(1358,62871706699349633019265160),(1359,3579082729848245289016),(1360,194068164870200),(1361,100617260572822),(1363,114912791191690),(1364,127008761258150),(1365,931005871208383140415272714336),(1367,3689583026114675359754),(1369,132506990543049),(1370,103366643630219),(1371,1585320401054597195),(1372,6973711533054597242934),(1373,129755929501835),(1374,1116992773347090489),(1375,6715299456500600873014),(1377,102816284008602),(1378,133606166577322),(1379,102816283836555),(1380,4464548965583463874585),(1381,1445681871819456526),(1385,122105197422654854925770786),(1386,133605831155925),(1388,792729752825897095),(1389,103366643802266),(1390,133606166700245),(1392,127558852821167),(1393,124258639757450),(1394,4169401058206027431950),(1395,1094478076094660755),(1396,36573843430029008950460454),(1397,8117414157133615882380),(1398,8597119583838905966732),(1400,9298253519815964197066),(1401,8966158070648139268300),(1402,127005405601962),(1403,103366643761299),(1404,544755278406032920444406988938),(1405,157232243384334),(1407,1135044011537137876),(1409,1661885444017373222),(1410,571996609764109550677930729494),(1412,98416425255046),(1413,8966135548799832473746),(1414,1896081971361939512),(1415,2028404386888390116771249403281414),(1417,127008761372873),(1419,1080981022584717456),(1420,1612398074918617126),(1422,9335151502765642449052),(1423,9335174031210079502548),(1424,134700644655253),(1425,1950152650117210150),(1426,127008760782983),(1427,6973162020229423120398),(1428,8486511180284925698087),(1429,136905574211810),(1430,1089994265327247447),(1431,927828394320977935),(1432,12322888959833724805134),(1433,13577312602188029493265),(1434,31133086873890274500878350),(1435,12617969311018801094687),(1436,31132238179530654429159446),(1437,1585329197751664719),(1438,19647110851798349423779854),(1440,5571209475025610727438),(1441,3209985700644520189966),(1442,12322934001327489499150),(1443,927803650880184367),(1444,111228775972070390909116463),(1445,515045322516393907422360887311),(1446,138554573078698),(1447,927828388952268815),(1448,846779545692659851),(1449,846779546095444138),(1450,1135043461848514738),(1451,87419295309888),(1452,4464634536726975152184),(1453,102815008776326),(1454,8523413693231168536710),(1455,133606166544550),(1456,1035945567341568064),(1457,133606233923750),(1458,12416573610),(1459,1860043827621675046),(1460,76473561196211341052076178),(1461,138548934877277),(1462,1008893738108371040),(1463,1085495068646342832),(1464,36574175471427282584936465),(1465,123157785837661),(1466,139104396050608),(1467,1139547611231781052),(1468,53198639723788536736989320),(1469,247614305056168015007240699910),(1470,6899802946929194852494),(1471,1017926778034184330),(1472,124258371461295),(1473,138553498763357),(1474,12550873263),(1475,123709286932626),(1476,1040455770549117063),(1477,96768768483463),(1478,15839346731),(1479,123709286916241),(1480,96768768532615),(1481,828762948562706598),(1482,1139540462124204220),(1483,136905573728423),(1484,1585329197751697487),(1485,1013431425616298014),(1486,13577348635934797389872),(1487,111225640025577860217970735),(1488,134705611301043),(1489,1139547611096924190),(1490,139104597450940),(1491,977399328988913830),(1492,139104395665583),(1493,133606166700233),(1495,136905507004591),(1496,96768768655499),(1497,7896161342680993431751),(1499,76472675504782428916056208),(1500,139102986543292),(1501,112163810410637),(1504,87421443301514),(1505,1139540462862287004),(1506,1135033563759697991),(1507,1008925627905581208),(1508,1135043460975173737),(1509,1099011914909589718),(1511,129757540204718),(1513,8265069165717538734161),(1514,1117025763930808425),(1515,103366643810479),(1516,711654513434615946),(1517,130302598029450),(1518,968375087236792473),(1519,9298276039463032807607),(1520,1094477526137757873),(1521,1089984369185923153),(1522,13872496542763753201720),(1523,1085463728873529489),(1524,842269348726972551),(1525,1094478076094898346),(1526,1094477526137757831),(1527,18777373889419200718953653516160606242),(1528,12987516721075648659486),(1529,101167351849095),(1530,136903225057464),(1531,3210026235790281293849),(1532,828762948696760467),(1533,1017916331868340363),(1534,5829819707764255350814),(1536,7600770183740147687454),(1538,19647258430254539801411598),(1540,8486430115490425069607),(1541,76473745654669068887064752),(1542,1616818657659502606),(1543,1139547611231748280),(1545,963870386016215063),(1546,66498447197151379519078544),(1547,102265050619931),(1548,963872585443115031),(1549,69518842685763405895426071),(1550,31131869213123432016953358),(1551,9150620988537844391975),(1552,1085495067438088337),(1553,34155733486838173420216342),(1554,12322780866295170981919),(1555,11437373169657520111647),(1557,97318524502158),(1558,1441214007528095791),(1560,1441187618913443865),(1562,138554573168781),(1563,8265069139324829949967),(1564,2914801762269296582678),(1565,2398328957001978265617),(1566,1080959577744613423),(1567,102266796662923),(1569,1099011913835569335),(1570,136351187296376),(1571,2351385),(1573,36573843362462369485094960),(1574,117661972979895),(1575,1040455770481934478),(1577,9335156016812308357286),(1579,96768768458891),(1580,8523413693231168536719),(1581,932345739992227975),(1582,1121530462734844057),(1584,132505044361386),(1585,13577312602188029632529),(1586,96768768655375),(1589,117570471175457090184601610),(1590,139104396042416),(1591,1693488165703065656),(1593,133606166569126),(1596,1855518784631529497),(1597,1139547610828972185),(1598,1121523864255791257),(1599,1121528812058116249),(1600,596730926961063285643645780023),(1601,139104395952245),(1602,1139547611231649980),(1604,36574175471427284128694297),(1605,117658415185998),(1609,7890565457472276351061643988418570),(1610,12987052816778924785737),(1611,1139547611231740086),(1612,116010960470195),(1613,139104395854000),(1614,7896026205551489368087),(1615,1292559484488859662),(1616,1139543212715114672),(1617,9335115465721480954012),(1618,1139547611231355057),(1619,9335174031207529119901),(1621,132506789249228),(1622,75264635291046463315312792),(1624,1441218405574606903),(1625,3689623565658147274780),(1626,102815814008966),(1627,9150404794861318774800),(1628,6715317470896962609180),(1632,176473696845838),(1639,6715326495140123959319),(1640,1121524412534620214),(1641,8265105211560008229007),(1642,1135009922381217946),(1644,102816149790735),(1646,188022327369750),(1648,1099011912292032595),(1649,9298253490675684442266),(1650,100615582793866),(1651,136905372598448),(1654,8006323827735697784880),(1657,108202661326189092844003375),(1658,136905372401809),(1660,1135039051855175727),(1661,1139547611231789209),(1662,136905372598417),(1663,136905506840755),(1664,102816149520430),(1665,1121530461325557913),(1671,1288072927291629590),(1672,10551929466763308425241),(1673,100617059180686),(1677,1139547609419415616),(1679,76473745280778481198030878),(1685,1445717610041507888),(1688,9335174031210750230681),(1692,100617260572810),(1695,13577893641308697395248),(1697,435578046712659140037342504560090453131293),(1698,711654513434574991),(1699,1860125195172528142),(1701,3579064702805016444957),(1702,1080949679992332315),(1703,34155733486838174628380719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c35d86310fb1 0x1f8c573800b0112 0x15411585e91132 0x6bc16182c5040e) (w 0x12543d787bd044e 0xbae5b5880e844f 0xc8c51686e90fb1 0x9dc16182c50112)) (q (w 0x1f8c175815d03b2 0x89c3f284250546 0x1ef43b184950f5e 0x1bc02380370e32) (w 0xec20ecc779060a 0x2dda113c4250546 0xad421c42eb99f6 0xcb61758714860b))) (q (q (w 0x1c2c19682270e2d 0x574182800a8663 0x9a416143058422 0x2ee2182cb7d060a) (w 0xd3e22685db1506 0xd3c37b846d093d 0x32c0a2434f8836 0x224413482b5069e)) (q (w 0x6c4161822b0bd2 0x81c182806d035e 0xdc19882eb0caa 0x50a134c04700de) (w 0x2414241803507e2 0x14e42c1858506e6 0x5740b28ae30016 0xb041628af7035a)))) (q (q (q (w 0x113c0a14305892a 0x2c2c380350906 0x5642a78b210a02 0x8440d682bf16d2) (w 0x10941d84035860a 0xb0c0c681b2835b 0xc145be8321006a 0x1bc023833104d2)) (q (w 0xc8c16585f6831b 0x96c03682070f5a 0x1ae431887d68597 0x1eec00580890646) (w 0x14045e5434f8422 0x1ed21d3c5830b0a 0x14e42b18c59084a 0x7440ea83a70a8e))) (q (q (w 0xb2c1a782a30bee 0x17a412d88171132 0x8ac1618ae70bca 0x81c0c6806d035e) (w 0xdc1988495060a 0x636134804700de 0x1f8415181ad0f71 0x1d7a0c6c269031a)) (q (w 0xd20d6c18d05d6 0x18c201ac15d02c6 0x1a8c3ad85e91132 0x1b40448b250456) (w 0x2b9c0d985390016 0x8445e080350586 0x1d541828207074e 0x6b43af84950ea6))))) (q (q (q (q (w 0x11c01b818d0e02 0x284c3b9418d80de 0x1dd20d6c5110a2a 0x89c3bb426985d6) (w 0x6343b5874d04d2 0x6c005418d83b2 0x55e08581568037 0x84469c41d98e32)) (q (w 0x1c54113cbeb04c2 0x5740b2801a84d3 0x2ad4005401b921e 0xabc4ca825f0036) (w 0x11c134810b1546 0x329c1ad401b80de 0x3392165c2b30eea 0x244c0d6415b82b6))) (q (q (w 0x16c24f850b0c9a 0x56c5b9816d00b2 0x142a02dc4950ed2 0x15402b8673035a) (w 0x2fcc116800b1052 0x74402d81b300da 0x1da40858297149e 0xa6c1d84055892a)) (q (w 0x1ddc212877500aa 0x1dac38187790596 0x11c01b818d0036 0x124c38c401b80de) (w 0x16e249832c80ab 0x21da0adc3991929 0x5ac114816d923e 0x1c440ea84651052)))) (q (q (q (w 0x1c5c1518715003a 0x1c0c380805500b6 0x124c38182690926 0x6e02380370036) (w 0x144a02dc2b50715 0x11c38c418d8a2e 0x14541e18b9484d3 0x1c4c34e82691936)) (q (w 0x6c1218245047a 0x132a165c047006e 0x10942b2432d83aa 0x117c1bf43318546) (w 0x280c29a84010726 0x17e42fd84db112e 0x75417f887715d2 0x2843ef434f8546))) (q (q (w 0x24b2050c245047a 0xcc43eb435b89da 0x13ac1ad4331865a 0x14040b1815886b7) (w 0x136c16082c30a62 0x7541a78ae904b6 0x10941ad87d9178a 0x1aec3d787e50546)) (q (w 0x33e43f187bd0ec6 0x6c121823d0142 0x2861658495006e 0x2dd21c5c2eb0fb5) (w 0x6ca1c5c38b09ee 0x84400581090112 0x1f6c182803515ce 0x8f4122838b12f6)))))) (q (q (q (q (q (w 0x1bc01b80a10606 0xd6165801b047a 0xd43b983030ef1 0xdc00d8245047a) (w 0x15cc1fd8144806b 0x28615985db034e 0x11c38c81570ef1 0x89c1884157806a)) (q (w 0x91438187131a3e 0x1dcc2e487da834f 0x282113c10b048a 0xc0c11340a191ee) (w 0xdc01a8157034e 0xd600d823d008e 0x1c4c11e830300a9 0x6c01a8493048a))) (q (q (w 0x187a00dc047006e 0x1d416f80358c26 0x6a40d8814882af 0x2a0d3c03b056a) (w 0x20c0448629074a 0xec15a80b3017a 0x642041c5db00ce 0x6cc05a81330c52)) (q (w 0x24b43ec86e900da 0x176c033808303fa 0x57401d81a7089a 0x2e62044c4950f5e) (w 0x2dac099c2df1126 0xe740ab86bb0112 0x1f7c3f187630f5e 0x1ef424a80370592)))) (q (q (q (w 0x55a0c8c03719f2 0x69e3d786bb145a 0x1ef4044839319f9 0x1f8c3b181a705ae) (w 0x22624a82c9006e 0xb5c0ae808300b5 0x22411e82430d76 0x1be2041c0370322)) (q (w 0xa8c3d640899972 0xae45aa41918ea6 0x312c5e484b7169a 0x1d8c3f282a3084a) (w 0x33e43ef87e30f7a 0x115420041a98592 0xd6c1c98bc5093a 0x22f444882570a6a))) (q (q (w 0x312c304861109b6 0x69c151842505b6 0x1f8c3de87630fca 0x52a0d3c4950592) (w 0x5745c141b381c6 0x12cc28084e1058e 0xe4c1e182f707da 0x96c26d85310a6a)) (q (w 0x2f140ea834f15d2 0x1f8c1ad818d0fb2 0x1f9435d82a3084a 0x1cc43e8879f0f5e) (w 0x8f412187bd0ec6 0xdc04181a9034e 0x9a424a801b00de 0x25b438b40838ef2))))) (q (q (q (q (w 0x238c20d84250e2a 0x125438586dd08da 0x1eac20d85cc834f 0x1072043c7a9010e) (w 0x21c67681a98d2e 0x152c63d8580810f 0x11b437586f70352 0xb240d3808708ce)) (q (w 0x1094471408785a2 0x1f72134c7ad044f 0x184421288911732 0x9a613482df11c6) (w 0x244c2b189531425 0xb6c306860f102e 0x1be43758089084a 0x9a4233886708da))) (q (q (w 0x232c2368d4e84d3 0x9a43d087b70dda 0xb4416481a7010e 0x11b41138716810f) (w 0x125438586dd1746 0xad460786f6844f 0x16a134c2d109ee 0x9a423688e30836)) (q (w 0x32042eb42698592 0xb2e38587010e2e 0x95c1c981570d35 0x312c26d8b750bc6) (w 0x1be43758089084a 0x10941c986fc8623 0x11b434388e30942 0xc4416f86111122)))) (q (q (q (w 0xc4628f82d10592 0x184444887f10941 0x232c23682db069f 0x89c13483110dda) (w 0xb240238037010e 0x106c1f1408785a2 0x12cc67987d2844f 0x1f6c3f9850d192e)) (q (w 0x1d74113849f0c92 0x109454f422790ce 0x89c43987dc84d3 0x1edc24a87a910ce) (w 0x89e12287130eba 0xc4627b82b51815 0xb3c34e435b847a 0x11b413442cb8596))) (q (q (w 0x9a637587ad0322 0x2244251839311c9 0x22421282dd0c22 0x22611e82450df2) (w 0x2f405d804b17b5 0x136c19842cf8a66 0x205c198cb7518da 0x1284324864b0fe6)) (q (w 0x1ae401d82cf0726 0x2a4a1c5c8cd084a 0x31c26d868107be 0xec4e78b750b36) (w 0x1c743b086a30552 0xb7414d83310eb2 0x192c30987f3102e 0xe2c24f86530c92))))))) (q (q (q (q (q (q (w 0x8fc134808908da 0x8f412182cb092a 0xb3a044c2c905a2 0xb7401d861112b6) (w 0x1bb446586ad08da 0x90c113835b0112 0xdc1688087047a 0x21e164806f008e)) (q (w 0x136c67988790a55 0x325c60784b30ee2 0xad43a687750a1a 0x6b45e74089873a) (w 0x244c3b88775096e 0xb6c625860f09ba 0x2243bb82a3084a 0x1da43b9874d0592))) (q (q (w 0x55e1cf81568113 0x18ba0d6cb7311c5 0x178c2a385810726 0x205c44885630a2a) (w 0x312c306861109b6 0x1ddc151842505b6 0x2240ab86a5027e 0x12543b4874d0592)) (q (w 0xe4c27087708113 0x2f3c64d8c6d0966 0x1dbc3b3871f0a2a 0x119c64188ac844f) (w 0x1ddc1518425044e 0x8f412287730622 0x1d3424a87690112 0xdc043876b0e06)))) (q (q (q (w 0x20c00d82c9008e 0x21e27885708107 0x1c2421f8ba30351 0x55a044c4930922) (w 0x2240ba869d0486 0x1c24164805505a2 0x11c01b84930922 0x11c04184930e06)) (q (w 0x252c57140558036 0x15402381d88107 0x1c4c4c887088113 0xabc68f8ba3034e) (w 0x69e6a586dc82eb 0xec16783b7092d 0x91412187130d3a 0x1c5c21281a7047a))) (q (q (w 0xb44164870b02ea 0xa5c0fa838882eb 0x5d40858aa3055e 0x11c01b808905a2) (w 0x22602a801b00de 0x12fc03281af0165 0xb4c1ac81f10076 0x1da416481570d4a)) (q (w 0x1bc01b8779092a 0x1c0c08582b3052e 0x6c02a80470112 0x1dcc05086a480cb) (w 0x19411e82450486 0x15438187790216 0x2240378047006e 0x5fc4fd800a80cb))))) (q (q (q (q (w 0xec14a81410196 0x1a940d682af132a 0x1da408582c902ae 0x244414040a1892a) (w 0xec0bb82d30282 0x1dcc35288f7055e 0x28411e82450486 0x1de40328777084a)) (q (w 0x2243b587030216 0x6c0378047006e 0x98438a401b80aa 0x124c08987031546) (w 0x6e02a80470036 0x1562bd85191a05 0x19629f8c990a81 0x2dd2044c99500f9))) (q (q (w 0x4fc35740a189b6 0x4fe12282430f86 0x1543318b231a61 0x12cc15a81d519e6) (w 0xbac64b8b2b0f82 0x1ec409f87c50a96 0x1d5c24a87a30926 0x11c386873f0f92)) (q (w 0x3a44c7413f8036 0xec3e0814905fe 0x2dd426d820118da 0x1abc3e487b1139e) (w 0x8f412282430f86 0x81c18241578f46 0x168c16d82290592 0x145451a41758c26)))) (q (q (q (w 0x12cc40087c302ef 0x5d43318cf3065a 0x1f043e281d50f92 0x12540ab87b10f46) (w 0x1dc2a941578926 0xd9427685e280ef 0x12dc28a8a9110da 0x80c08080c682eb)) (q (w 0x21b416882f5089e 0x52203bc4b700ee 0x80c0808b5d0212 0x1dc28c8af303ee) (w 0x1de25b84950926 0x216c063857b04ed 0xbc41798b6d10da 0x24b40fa81e503e6))) (q (q (w 0x12dc03b84d50892 0x55c24a84930f8a 0x1f2439f876d0eae 0x1c34037813f11a6) (w 0x52203bc01b008e 0x1f1209fc2af02fa 0x1db403b810b0b92 0x6e023801b0e1a)) (q (w 0x1014023c2f913d9 0x7d40a4407781d2 0x1a9a0abc4d50892 0x4bc1b68375017a) (w 0x176c318820303fa 0x264c44c8c0f00aa 0x12cc6798661056a 0x1e24286854b05d6)))))) (q (q (q (q (q (w 0x124c3bf874f0f1a 0x275a02ac4950efa 0x12741c2839500f6 0x115422f80ff02b6) (w 0x280c4488401080a 0x1164540866080f7 0xe7426e8651065a 0x226403d40ff83aa)) (q (w 0x5dc2598cf30cc2 0x2d5c3c680ff0f0e 0x1c843c180550f16 0x2d843c2877f0e9e) (w 0x1bc24984950efa 0x15600d87370f02 0x1e2207fc88d0dcd 0xb0a0adc78d192e))) (q (q (w 0xb4419083050646 0x5f623686e702ba 0x11e44c804700f5 0x14aa03dc10102ad) (w 0x16020abc5650482 0x157c2888547135a 0x1dc03d84db140a 0x124c24e8649117a)) (q (w 0x1a340be84b7092a 0x5d43c3839d008e 0x2d5c3c68789096e 0x1bc3b2815b0f16) (w 0x1cdc3c087210f06 0x1df4249877f0e9e 0x11e02a801b092a 0x264a02ac26b0f15)))) (q (q (q (w 0x152c44686e70b22 0x1e2402a874f05d6 0x1d3c382878101fa 0x224455b8b4480df) (w 0x196203bc39d1132 0x198433d84c902ae 0xe740ea80770d1a 0x324c2f7407789ba)) (q (w 0x2d141a5834d08c6 0x149203dc8d11132 0x17a433d822f1292 0x1dc216842f00f6) (w 0x5dc3c3839d09ba 0x1c843c1850d0f16 0x1d3c3c281d50ef6 0xe020abc7890efa))) (q (q (w 0x56e4488899156e 0x136c11e8c0d0991 0x2820bac5e31936 0x198411684c9047a) (w 0x5d41c9815b0bd2 0x1c843c180770f0e 0x3e44e4407783aa 0x5d40d1839301e6)) (q (w 0x234444c807b0f0e 0x7543bd87210f06 0x2dd43c3407b8966 0x132411e84db09ba) (w 0x1ec2f48661045a 0x1e2c03b842d085e 0x1e240ab84b301ea 0x1dfc248877d169e))))) (q (q (q (q (w 0x754382878100de 0x2cc2037c74f0f0a 0x1bc3c640779132 0x1be00d8737008e) (w 0x151403dca0706d1 0x27b4184841305ee 0x125c3b28a9502aa 0x11c3c68789096e)) (q (w 0x152050c06f0036 0x3f43c4878d192e 0x2843a784910efe 0x6c02387050f02) (w 0x2e5c149404780de 0x6c3c440558566 0x28629c857080df 0x42c079c5c90ec9))) (q (q (w 0x11c03783ff092e 0x44c07940f58036 0x11c03780f50efe 0x152c02a406f8036) (w 0xa54074813080ab 0xabc3b282610efe 0x98402a878b084a 0x1c143c4878d0eca)) (q (w 0x1bc24884950efe 0x6e00d80470f02 0x1dda023c46d0dcd 0x1563b8877317ca) (w 0x1be236889f15f5 0x1062079cbfd0e25 0x91c35540f58836 0x16a400840f98f52)))) (q (q (q (w 0x14e4163401188de 0x290c5334155969a 0x125438a4157852a 0xb0c46d816682b7) (w 0x3b4213813082eb 0x21e15880868263 0x1c1436381310efd 0x124424c82230036)) (q (w 0x5fe17f87d282fb 0x69e36584310f59 0x1d920d4c4310eed 0x68c3c480e9133a) (w 0x25e20d6c653109a 0x128a0ecc393073a 0x1e2c21881d9035a 0xac40fc81f30402))) (q (q (w 0x1264111801b0d8e 0x5f43828b4f0efa 0x1d944468856835b 0x53414b81d1045e) (w 0x21340d181a101d2 0x28a435341e58b46 0xe4c1ce839f0f0e 0x1e2a113c77d0946)) (q (w 0x89c20d84311a36 0x1b1c0d681e50ca6 0x6c0be8705169e 0xb3a0d6c4990446) (w 0x1a9c12b81d90406 0xe4c1ce839f0f0e 0x6b437381c100de 0x5f4382877d169e)))))))) (q (q (q (q (q (q (q (w 0x5f624c82230036 0x1d944ce8a451885 0x19242a388bd0f12 0x7643bf84a3105e) (w 0x7e40f982010f16 0x12543be829b0562 0x88c00d86c7084e 0x5f4249877f0932)) (q (w 0xc345ad80ac835b 0x1e24527876517da 0x1f920bec17d035a 0x1b120d6c6db0862) (w 0x28b425141a98352 0xe7440541d9835a 0x126424f84a1034e 0x1ea45b887a683cb))) (q (q (w 0x89e36587ad0d56 0x11420bec17d0f19 0x303c46a8ad509f6 0x9a600f899c8483) (w 0x1202135c0811669 0xe7c35b428186da 0xe743b442cb8f56 0xbae0fe84d4859f)) (q (w 0x2204115430583c6 0xc861118c3c8623 0x1eba191c27f199d 0x6d4081432d8922) (w 0xcc6068880c8207 0xf3a1a5c2b10769 0xbe41a3434d85e6 0xd6e600871086b3)))) (q (q (q (w 0x1e421c4c3a11661 0x207c418438b99ba 0x76c4734399973a 0x1dac212876c874b) (w 0x2f1403988fc8753 0x1c6435d86db0f5e 0x10943de43b18f7a 0x20ac3b643b58f92)) (q (w 0x4a42af43cf8eee 0x16bc40b80a90ac2 0xe84599867d0cea 0x1fcc4d7412989ba) (w 0x1a74094870887bf 0x1c4c38b87110d7e 0x1f0a079cb2f01e6 0x4a63ee87b7084a))) (q (q (w 0x1dda1f1c5110731 0x97c08b43a98752 0x10760428c56822f 0x1a82211c2ab146d) (w 0x81c59344339086 0x2a21bc2c70586 0xb7a21cc2c304be 0x6e40a0443b900e)) (q (w 0xf5c2a1444f81be 0x10e6168843888cb 0x10ca237c2ff0f55 0x11bc3ea443384be) (w 0x1a4417b446f880a 0x94c0ed823488e3 0x12765b0877c8937 0x12ee27c89a9068d))))) (q (q (q (q (w 0x120225fc1c51829 0x151c1f144cb8d26 0x1afa1f1c5850b0e 0x50a267c7130846) (w 0x7e411c44e7948e 0xbc428c863689d3 0x144e27d871a89d7 0x1512232c54f08c9)) (q (w 0x162e131855b87b6 0x163e43282451151 0x32722c8c23d0469 0x75443b43238646) (w 0xd1a2cbc75d0fa6 0x31ca2ccc53503f6 0x165c3a2459b83a2 0x1696105896a8b2f))) (q (q (w 0x50a2d3c25b0cdd 0x24dc3a745af81ce 0x1e1460e874e8b63 0xda2dec705169e) (w 0xd3414045cd965e 0x30c407587fa8503 0x22c131800a8ba7 0x12dc1b984ca8baf)) (q (w 0x227c51f44cb935a 0xdb431e45d9873e 0x17861b989848bbf 0x34427f436d86da) (w 0x34430e44ff800e 0x17c60758c228bdf 0xd822fbc4dd18c5 0x17fe245801b0226)))) (q (q (q (w 0x2a32300c8b5033d 0x41c0a1460584aa 0x1454546460b81be 0xdcc54a84828c2b) (w 0x274230ec9ad096e 0xe74389461f85e2 0x328c4c246238e12 0x91416d46278a2a)) (q (w 0x181628a860485b7 0x18be432859f1691 0x1c42318c0eb10d1 0x2af4170463d93ca) (w 0x19461b682ec8c9f 0xc4232ccabd05b9 0x2bec3844667840e 0x754478466f8dd6))) (q (q (w 0x1d740c386308ceb 0x29a20c3c6d50e26 0x7ac56c46318cfe 0x27dc02c829e8cf7) (w 0x2af4602468197d6 0x19fc14f86308d0f 0x1b2c5308a40853f 0x1e8c3be87a90ea6)) (q (w 0x1b540758d0e8c63 0x2d4a348c75d0e26 0x1a5e16e823d0592 0x1a6e1b9836711d1) (w 0x7dc04282810a69 0x8d411b81dd0016 0x24cc5a9428184a6 0x245c329823d0c26)))))) (q (q (q (q (q (w 0x1f945e482a31732 0x1f7c3c687c90ec6 0x150c1328281065a 0x12041f583f71886) (w 0x83424584cb0d36 0x266a140c77908ce 0x2040eb469f8546 0x1c6436d8abd0d43)) (q (w 0x96c196878d0ec6 0x12041f583f70a86 0xdc249801b06da 0x245a358c48b0502) (w 0x1e343e482451792 0x132c23387df0f5e 0xa0401b848b0d62 0x1c642f886da8503))) (q (q (w 0xcb43ef87c90ec6 0x1ac6597822a8be3 0x1b061f583f71885 0x15646218415144d) (w 0xa063bc82810d82 0x1b7e3e981d50eb9 0xdf4377c3f71325 0x1bce34d86f18902)) (q (w 0x17861be86290bc1 0x75437ec0eb1161 0x1d8c38c86db047a 0x12042ef878d0fb2) (w 0x6c01b85e10dde 0x132c24987790de6 0x17c2265c2810916 0x1a6c00d80370926)))) (q (q (q (w 0x119c3bc84cb0de2 0x32d2265c48b0502 0x142c1588bed022e 0x1b04240837306ce) (w 0x132c24582810ef2 0x1a7c30682e0822f 0xa8452d4281848a 0x2c7436286530592)) (q (w 0x106c1f8843f093e 0x350a21fc76d08ce 0x92c216842f0c26 0x2e6448b83cf0ca6) (w 0xd5c1b6877309ba 0x1dbc3b4871f08ce 0x1db437287770ece 0xf3e08b861d0ee2))) (q (q (w 0x11941f884ff04cd 0x18741e7848307d6 0xa8c24581170c3e 0xf3e3bb874d0eca) (w 0x6a435286050035 0x2244250849f073e 0x185411e82e10c22 0x166c02a442d8eda)) (q (w 0x173c137827b050a 0x205c17082dd0496 0x194c32586130bfa 0x2a0c21687731732) (w 0x1d9415183cf02e2 0x1da438f811708ce 0x1db43bb874d0ede 0x118c2ec43cf8916))))) (q (q (q (q (w 0x10fc4c9442f8cb6 0x2a0a21fc7650a96 0x152c3a6843f136a 0xf3e08b848b079e) (w 0x183221fc8b51a1d 0x3ac4e144818b6a 0x166e36581a70997 0x16d608b848b0c39)) (q (w 0xa022efc69f0c19 0x1e9c26e87531812 0x1eb40c887a90503 0x17c626e869e8bc3) (w 0x3ac21f46058c1a 0x1bbe0ea869e8cb7 0x21943e088010c1a 0x1072378c2a31a9e))) (q (q (w 0x23a41a6835504aa 0x19ba379c515130a 0x8d4036823d1026 0x21da387c20d10a6) (w 0x137438781d10cbe 0x12cc12d86f30f52 0x1a6c241869308ca 0x1e9c384859b0036)) (q (w 0x1eb437581910ea6 0x2ca2cdc4930f46 0x80c1aa805100ae 0x6c5ba850b0382) (w 0x119437982570572 0x26145ca8483069a 0x124c30f851506da 0x1a5c1704051822e)))) (q (q (q (w 0x214c312841886db 0x21dc14381d101d2 0xa8c1b6860902d6 0x94411b4625841a) (w 0x1bc2ec806d0d72 0x1c5c3e3839d02a6 0x96c31286f90fba 0x120c1f5846507e2)) (q (w 0x45c233820d0d36 0x1b521f5c4930c3e 0x1f0c389880b0996 0x353c3e344658dea) (w 0x6c49b84650de2 0x124c23383eb006e 0x20411e873287d7 0x1374037891700da))) (q (q (w 0x1d6c3ae8701073a 0xfac3b086e30eae 0x119c249859b00a2 0x122c2da83cf022e) (w 0x2044ab873687d7 0x245c037823d00da 0x1c143c384dd073a 0x1df4233849300a2)) (q (w 0x1e043c587850dce 0x122c2da83cf07d6 0x2e6404088de80a3 0x1f1c60f8717048a) (w 0x17c446443eb8fba 0x1c340ea82450102 0x1a42232c7c10f86 0x2fc2265c653109a))))))) (q (q (q (q (q (q (w 0x18443fb88910342 0x106c21e864f0c12 0xf3411d834700da 0x9440f881fd03f6) (w 0xc2c28a823d029a 0xa7c4748b53058a 0x22c214fc2d1041a 0x1b2c30a80eb047a)) (q (w 0x1d4c2f08c090e12 0x95c41486b0879b 0x8f4103864f0c12 0x10f628a86150a16) (w 0x119437884cb03c9 0x353c3ae43eb87d6 0xf3421e83eb0eae 0xdc00d88c3157a))) (q (q (w 0x119c4dc8355053e 0x2a0c249847b08fe 0x45c02883cf05a2 0x94421786a6853f) (w 0x1b1a1e6c20d16a6 0x6c0ea85b10cb6 0x230c3c283cd006e 0x1df43a787810e0a)) (q (w 0x119c2498a83053e 0xf3c02882d108f6 0x89c3d14051822e 0x14545ca8984844f) (w 0xd9c1b98506853f 0x32921e6ca950906 0x102444443eb83f2 0xd9c28582b91326)))) (q (q (q (w 0x152c58e84830afe 0x152c1e7862b0916 0x26d21e7c11700a2 0xf3c21eca830a96) (w 0x2faa028c11700a2 0x2d9a02cc9f700b2 0x1bc3248917044a 0x1dcc1ce8b9909ba)) (q (w 0x187425987710c4e 0x119c37283cd0c3e 0x1c0c3bb8769022e 0xf36245876d0926) (w 0x1dcc0d484db143d 0x2a1c2ff88250a22 0x1da40288309135a 0x10621e7c48b0eda))) (q (q (w 0x1b140898bdd0a7a 0x2a2c436829b0556 0x119c28a842d0ca2 0x1ddc3b48051022e) (w 0x175c11c41138916 0x12cc26481d10532 0x144443f886d137a 0x8f41228301006e)) (q (w 0x245c35287f31226 0x137421786490c9a 0x1dc408987731732 0xf3423f8a83079e) (w 0x122c249876d0e06 0x119c3b487770eca 0x30b2089c051022e 0x26f451343cd8ff2))))) (q (q (q (q (w 0xdcc1b3850b0422 0x122c02886c10906 0x46c0f0899c86e7 0xdcc16886810237) (w 0x44e02881170226 0xfc41b9c2d31639 0x152c21e848b1326 0xa521e7c1170226)) (q (w 0x310c15888d5081a 0x44c1e7854b04c2 0xa5a028c11700a2 0x8ea089c1db16ca) (w 0x97c148800b003e 0xa462748036822f 0x1c021e7ca110cc5 0x101a191cc130646))) (q (q (w 0x29ec31f442d9172 0x11960fb8234887b 0x1ed223fcc17033d 0x132e3858755183a) (w 0x143a2cdc0730345 0x242a2dac20d0c06 0x93444545e183a2 0x7e45b745f180e6)) (q (w 0x1fe457d45518aa2 0x13441778a648c07 0xd7c29442ef89b6 0xe8c32486730942) (w 0x1346040838286bf 0xe561ca846b0941 0x13fa30ec3ab0151 0x23ec5a244ff8922)))) (q (q (q (w 0x43608682e08c3f 0x1c4312cc9f0345 0x14004811e8c4f 0x9cc10f80148c57) (w 0x184c2d182e105be 0x2194240812a802b 0x222c10b86248903 0x73e1538ad3039e)) (q (w 0x11410e800f124d 0x29c05481a10182 0x11613980710346 0x3040248017161d) (w 0x68c0d0822d0456 0x5e139884d0b46 0xb7a024c8c10971 0x5e30982e1002e))) (q (q (w 0x2b1a060c0af0331 0xe74277421d82ca 0x18241a2898a854f 0xaac2e187f7102e) (w 0x205c3048a6e89df 0x29c2328c5c30fee 0x32cc16f465f8c12 0xc443fb860905c2)) (q (w 0x1a0612280810342 0xf9413e83a31449 0x158c251849f09c6 0x184440b88910aca) (w 0xaac43284810c1a 0x15242f9825c8747 0x6fc4ec84b084bb 0x21b463684b887cb)))))) (q (q (q (q (q (w 0x145464d83bd076e 0x90c12286b70fb6 0x1bda1dec7e3047a 0x2e54236848185a2) (w 0x138e1c983c30942 0x28a22f9c431093d 0x1b5a271c51509c6 0x124400d87b90262)) (q (w 0x45c14b46938f8a 0x45e10681db0526 0x3a444581b10e29 0x17543c4806d0592) (w 0x2d9408b823d10a6 0x83408983a503b6 0x5c33e41138eea 0x1a4c3d580811426))) (q (q (w 0x1d1c396879b0f9a 0x2cb433b46978932 0x1eac3dc839d1426 0x1a5c38a815b0926) (w 0x12640be801b077a 0x11ba33bc1130e8e 0x3b447e8c391302 0x3a431c446f8102)) (q (w 0x54c1a3827505f2 0x15bc37b803d17aa 0xf942bc847b114e 0x1eac23786d713b2) (w 0x1ee42478715091a 0x9d201ec4db0916 0x1f845ea855d1682 0x1c541f285790ade)))) (q (q (q (w 0x11be20d84db091e 0x108448183f9039d 0xf423786d701da 0xe4c5f183970736) (w 0x18fc33e85290a4e 0x1e6c3e683bd002e 0x122c3dc85190e5a 0x1c5424687ab0102)) (q (w 0x1f6c33b87c5091e 0x44c3a385110a2a 0x144c453403d8f12 0x154c2c381cf894a) (w 0xb7c30186f6872f 0x2041cb82c905a2 0x1dd41de87ab0e2a 0x44c3a3848d091e))) (q (q (w 0x79c4294397807a 0x97c06782c68737 0xfe62a38ce084bf 0x1e02210c2b10529) (w 0x11dc2c3417d82fa 0x16d2237c48d10da 0x12342478b7f0cfe 0x9de45082768a27)) (q (w 0xa422dac42d0349 0x2952148c06d0102 0x15442ba460389ee 0x29f22a8c4f70ade) (w 0x11c22a8c551094a 0x11c617882f50772 0x3fa2b7ccab1271 0xd9c1aa40ff82a6))))) (q (q (q (q (w 0x3c421e84028cef 0x3c43a7443d83aa 0x2af42d8467f8d8e 0x1a5e1688c848b63) (w 0x174a1c0c3930701 0x1e043ab86cf120e 0x1bc628a8b948d83 0x1bce283836510d9)) (q (w 0x150428682610ed1 0x1c3e3d586f98a96 0x12e2397c50116c9 0x1be2387c70f0e86) (w 0x1be638787ab096e 0x1c3e15881db1725 0xb242928a5b0cf9 0x1e9c2c284dd0efa))) (q (q (w 0x28e4496854f0a22 0xa6c10087af0f56 0xbcc3d484a70726 0x1496246848b0f5a) (w 0x135c01b8a370f4d 0x1b2c18a82390856 0x1df401d80330156 0xa02055c7a1040a)) (q (w 0x1da43d5892d09be 0x2ac128877d006e 0x1eb458b82f30f52 0x2ae292848d0916) (w 0x1b2c0a981b30dd5 0x1d4c07e858d0c02 0x2994122873b03b6 0x7d40e887a709ba)))) (q (q (q (w 0xdc0e987528367 0x1df40d981df03c6 0x123c055870903a2 0x1ea425584af0726) (w 0x123424587ad0f42 0x137c3d540ab8a4a 0x12343be87690322 0x74e15586ca8367)) (q (w 0xfec3b48c430f55 0xaac365814b07de 0x7d43be82818322 0x12ac25780ab0366) (w 0x2ae292848d0f5a 0x80c3be82810f59 0x12bc25585250156 0x91453241b3891a))) (q (q (w 0x1b2c070814a8503 0x170c40b85650856 0x2c03687531476 0x2ec411c867b1726) (w 0x1df40d982810e76 0x7dc10184fd03fa 0xe4c29280ab09b6 0x1e843d484ab095e)) (q (w 0x2c5c179848f0e12 0x2ae246848b0f5a 0x134a070c20d06d9 0x1eaa0d9ca2f0666) (w 0xb7a140c48d096e 0x64453243fb849a 0x9c3f4877d05de 0x7f418a8b8f1712))))))))) (q (q (q (q (q (q (q (q (w 0x136c19e89ed0156 0x1ea424582810366 0x1df2140c393091a 0x144c01b8b2f002e) (w 0x2ac5c7885b0af6 0x1da437987af0f56 0x1e3c3d2852b0cfa 0x122c24787090e4a)) (q (w 0xa043d384dd0726 0xbbe24687ad0f52 0xbbc2468b470f51 0x10745bf876889fb) (w 0x13f439d82ef047a 0x253c35544fd891a 0x12343d482ef09fa 0x19cc1ef8b9285df))) (q (q (w 0x2994295829b0322 0x13741c9877d049a 0x1eb43d482810f4e 0x123435582ef0966) (w 0x1df40c882e087bf 0x7441068b6509be 0x184c3f984c90ed2 0x8f4295867d0ce6)) (q (w 0x1e9c26e839307be 0x12cc24687ad0f52 0xf7e14082ef0972 0xa6c0748c3b0ef9) (w 0x74460484df133a 0x3e459785eb0ed2 0x1c2435583df006e 0x1e9c26e8393091e)))) (q (q (q (w 0x12e424687ad0f52 0x2e3a07cc28105de 0x19ba055c0f90156 0x12cc2648663109a) (w 0x2b8c0e8806d05a2 0x107411a823716a6 0x1df4122873b041a 0x123c26e87690f5e)) (q (w 0x3e611e848d0f5a 0x91439d820d15e9 0x8f424687690efa 0x1d4c0c88c268503) (w 0x3e414087a685df 0x11ec3d740f9891a 0x18243fb8a4c8503 0x6f417086cb0dd6))) (q (q (w 0x15e442d43df837e 0x122c24689ad08e6 0xae423744fd896e 0x2ecc28c83690a8a) (w 0x2eac5798add13da 0x1eac25b84fd0962 0x2ac24587690f5e 0xf7a237c48d0f4e)) (q (w 0x11bc0df81d383a6 0x1c2424587a10efa 0x1ea407c87ad091e 0x74c3be43df891a) (w 0x293436541d3837e 0x11ec45386eb0912 0x1c2424587a1094a 0x1df2237c48f091a))))) (q (q (q (q (w 0xf8a244c2c905be 0x1b2a1f1c4b10836 0x80c5268201018e 0x11ec239846f0dd6) (w 0x1eac24483e3094a 0x184c42687690f5e 0x130c26e852b0cfa 0x1ea407c81d307be)) (q (w 0x1eb424787090f42 0x3e6055848d0916 0x1b2c1018201018d 0x122c3d08a4d08de) (w 0x1294055848f0e12 0x11ec37584730952 0x12244a241d3891a 0x18d430c841f1062))) (q (q (w 0x2e74288835d075a 0x142a1d6c78f0f4a 0x83433b8b530afe 0x1df4122873b083a) (w 0x244c30483ad047a 0x170c2e287f7102e 0x229c18e87ab03a6 0x1eb43d087a90932)) (q (w 0x3e4052848d0916 0x74e24687af0986 0x1e9c3d784fd0f55 0x12343b4848d03a6) (w 0x1b2c2e4875283a7 0xeb607480ed01fa 0x310c1efc1910ef9 0x1a142b2855f0a8e)))) (q (q (q (w 0x1da41d68405117a 0x1c241928327063e 0x1eac1e887ad091e 0xf8e246848b0f42) (w 0x1fcc0d282250991 0xe643478685109a 0x12dc3d384dd1062 0x310c4e385470966)) (q (w 0x1a3c426819e844b 0xa9407685471316 0xe663d686cb0ea6 0x96c3be82c917ed) (w 0x1d4c1cc85430b0a 0x1da423087af044a 0xf94365842b01da 0xf8c442835706ba))) (q (q (w 0x12641e883d30f56 0x1c243d0878f0f4a 0x123424587ad091e 0x197c3be435d814a) (w 0x10ac1528b37117a 0x22f40c888ec87c7 0x106c2a38b370efa 0x6fc1f284b109d6)) (q (w 0x1e843a983e30d96 0x122c3d6848f0e12 0x142a1f1c48d0f5e 0x55c0f8891d06a2) (w 0x146409d813d09be 0x6fc1f28aa30962 0x57c0ac413b84c2 0x27dc2c38501027b)))))) (q (q (q (q (q (w 0x293437582d117d6 0x10ac201863f109a 0xf8c130813b0d96 0x1da43d787ab075a) (w 0x1eb424787090f42 0x100a09dc48d0916 0x4ea0abc42b01da 0x1ea407c81d306ba)) (q (w 0x1eaa07cc0ab091a 0x100c09dc769075a 0xd464a7848883a7 0x7440f182ef0ef9) (w 0x151c41887a718a6 0x1ebc1a885850b0e 0x184c2fe86850f56 0x1c243d0863f117a))) (q (q (w 0x123424587ad091e 0x123c38487a103a6 0x74e24686ab0916 0x41409b84890269) (w 0x9843fb8aa30c12 0x1e8409d87ab033e 0x1bac0a9848b026f 0x93424787090376)) (q (w 0x1a22177c48d0efa 0x6463a981911026 0x9340c882ef0ed1 0x12c40dd86eb0efa) (w 0x1c243d081d30836 0x1234355848b091e 0x122414d813483a7 0x2a8c304810505c2)))) (q (q (q (w 0x1eac0cf82610fee 0x11ec37581530276 0x123c38487a10f5e 0x1baa09ac48d0916) (w 0x93409a81910502 0x1c2424587690f42 0x1aac3be848d091e 0x1eba09ac1d3091a)) (q (w 0x265c07d413b891a 0x9340c88c4304c2 0x4ec23d86eb0efa 0xf44355848f0e12) (w 0x2ac07c81350f56 0x123424587a10f52 0x3ee24686cb0ed2 0x2ee209ac48d0ed1))) (q (q (w 0x12c43d789d905a2 0x6420e9c48d0376 0x12c43be824d026e 0xd442c3851913b2) (w 0xeb40cf87f70c12 0x74c37581530f5e 0x1b2c3d580fb026a 0x123c38487a10f52)) (q (w 0x3e435580ab0916 0x20c43d340ab891a 0x310c4e38547096e 0x150c12d819c81f7) (w 0x3ec3a98399054a 0x170c1e888170f56 0x4940a98a4d14b2 0x3ee3b487ad0856))))) (q (q (q (q (w 0x65c0a682250731 0x1c03480e507ba 0x9dc2a785110a32 0xb442c285871372) (w 0x1e843d787ab08f6 0x122c3d6848f0e12 0x1da407d86eb091a 0x2ac092842b01da)) (q (w 0x1c243d087a901f2 0x123424587ad091e 0x2b8c0ef8bfa8157 0x3e6106848d096e) (w 0x261a07dcc59189d 0x152c47c813589d6 0x1eac055848d0f5e 0x220c4e24137891a))) (q (q (w 0x646309884d05ba 0x1ebc2a5813511a9 0x12343d580ab091a 0x123437c87ae826b) (w 0x4dc05581350ada 0x9845fc830c826b 0x69604081a4826f 0x15d20e9c51111d1)) (q (w 0x14ca112c2971356 0x38401b4281876e 0x12843d842ef9236 0xd76247801a86a3) (w 0x2d21ccc2ad0329 0x2ea1d6c143003e 0x37c091801f171e 0x52c0a481fd01c6)))) (q (q (q (w 0xec0dc82b50aea 0x7c0c580b487c7 0x37c5c781230962 0x273220fc1b901c6) (w 0x7cc14881a3126a 0x6e4074841f0296 0x62c05e42918076 0x38c0fc8b8f0962)) (q (w 0x232c14881430292 0x6e43b5875507c6 0xec24687a10e16 0x19c1cc418b8efe) (w 0x1dac0c584a513b2 0x204c0d0418b8372 0x1dfc30488648523 0x67c11c87f70e7a))) (q (q (w 0x3a4012801f015e 0x52c0a181990536 0xf145c787b701c6 0x2be01881b90962) (w 0x6140c084a70759 0xab44508031015e 0xc638581b9029a 0x2f4036823d0521)) (q (w 0x27644658067016a 0x53401884ab0896 0x1c2c01d818b0efe 0xc63b581b9091e) (w 0x6c12889570ed5 0x6c66980af8062 0x13b429a40318062 0xd7404780ae8303))))))) (q (q (q (q (q (q (w 0x8642e740318062 0x1ef434b86ec815f 0x27c20c2c46708da 0x152c47c86030836) (w 0x123400d84508317 0x16dc2698449066a 0x8345a6429189e2 0x2cac2a68290866b)) (q (w 0xda148c223096e 0x2b2a148c291175e 0xe6612288650102 0x194c30988650efd) (w 0x6c50b839d0946 0x125424787a10f62 0xc8c1d143ad8e7a 0x1ec400d8a170d9a))) (q (q (w 0x1cf43dd87910f66 0x53415682c487c7 0x2bec0d082070dda 0xf8c05580810732) (w 0x1dfc43286090fee 0xa4428f83ad0e16 0xa44465873d0ed6 0x77c1758af48523)) (q (w 0x12dc14882eb841a 0x16445ce42918ed6 0x183c34f891303a2 0x232c26e836d0c1a) (w 0x144428687bb0efe 0x1d541068509169a 0xa443da851f0ed6 0xeac05587b0875b)))) (q (q (q (w 0x232c26e8a650742 0x9343bf851f0f76 0xab416b40ab8efe 0x303c2b885390582) (w 0x1ab45b281fd0156 0xeb410687b504a2 0xdb2055c76b0522 0x1dfc46587bb0c0a)) (q (w 0x1ed43aa87bd07ea 0x2ac11a81f303a2 0x2ae148876b041a 0x1bf2156c02103dd) (w 0x6c366877f048a 0xeb63858081026a 0x353c41681850f75 0x1b343bf839d0542))) (q (q (w 0x123c3d087b10036 0x1dac1d6873d092a 0x1cf43aa81d50a3e 0x176c46a41858f72) (w 0xf8e24687a0875b 0x132c0d0815118d5 0x1d543c887270e16 0x1bb4166859306ba)) (q (w 0x17a436688d10062 0x8b447882a1053a 0x1ecc3bf82450b1e 0x1d540ea84c30e4e) (w 0xba018c1850e7a 0xeac30e85eb065e 0x91c11685e90b5a 0x1e8424687b0805f))))) (q (q (q (q (w 0x23c402283a10756 0x1ecc385877f0b1e 0x23442d687910e4e 0x1ab4123822d0bd2) (w 0x1cf43aa81d50062 0x16a43104045830a 0xcbc09383e1005e 0x121c2f584a1001e)) (q (w 0x1ec41d5835f0c3a 0x16b43c887b3091e 0x8b441485e91122 0x1cf40ea86ad048e) (w 0xcbc1f089be801f 0x17ac29484a1014e 0xeac1af861d090e 0x19cc2f488910b5a))) (q (q (w 0xbe123822d1052 0x14a41b1822110a1 0x20a433987270f66 0x16b405381d5045a) (w 0x754123822d0bd2 0x29c1d083e2814f 0xa2c136802f0f62 0x2274022800f0512)) (q (w 0x1ab4123822d0bca 0x1ecc0ea81850062 0x1cf43aa87910e4e 0x1ed414887b8801f) (w 0xeac250400f801e 0x3c05587b8805f 0xc60f581aa801f 0x2072022c20d12a1)))) (q (q (q (w 0x14cc297823d09b6 0x154c31487ec814f 0x13b42f185150b0e 0x24a430640ab8972) (w 0x5461298bd6824f 0x61600787b70ed6 0x6ae4c986290c05 0xa6c3d88aa10315)) (q (w 0x1dfc27b8c0f0aa2 0x3c4ae87b683d7 0xe4c31b83508443 0x119c2bf8533151a) (w 0xb7430888910442 0x1dfc3dc81eb1196 0x3c3db82530592 0x14c409382dc83d7))) (q (q (w 0x152c2bd87bb1196 0xb2412981eb0a8e 0x1ee400787b7030a 0x24ac00841278efe) (w 0x1d42e382430942 0x22443d086ad0f62 0x266447988170b56 0x18441c983af0c82)) (q (w 0x29c304860d0c1e 0xb442bd82dd0dda 0x151c3c887b30592 0x1ec444a894c8023) (w 0xe4c32089990d5a 0x1d62c380a708ce 0x1d2053c6410a69 0x1eec46580110a2a)))))) (q (q (q (q (q (w 0x1d542a3854b0a9e 0x1dac3dc800f0f6e 0x46093873d0efe 0x1ec400d8ac90d99) (w 0x18dc1df8ab280eb 0xb24233857f00ea 0x3c3db8ba512ba 0x15443d840758efe)) (q (w 0x1d43dd84f70316 0xb2416e86111122 0x1edc3dc877f174a 0x13dc6074075801e) (w 0x4403a829b1196 0x49c3dc800f0f6e 0x109c251400f8f7a 0x1d625b8ae28023))) (q (q (w 0x49e3bb82a30ec9 0x1e243f082a310c9 0x91411441858ebe 0x7ae1298af48317) (w 0x1ee2110c2ed0fd9 0xe743d584250922 0x167c509426d8fc2 0xd4c107850e8523)) (q (w 0xcbe66082de859b 0x30b21a8c3651539 0x19b43ba42918522 0xce01980bc86bf) (w 0x138c3d582cb1445 0xef400b86330ca6 0x1f343cd872d0eea 0x1e243f187ab0102)))) (q (q (q (w 0x6842318b448597 0x194c324884d11e6 0x20416587db1732 0xa8459e42cb8f56) (w 0xefe1a481d286c7 0x83411b81f110a5 0x19541648c2c87c7 0x179c304822b040e)) (q (w 0xe5c3ba85c50fee 0x12343d580810fc6 0x1e241de848f0e2a 0xe5c51d875e883f) (w 0x122c3dc87e30f12 0x1c5424687ab0102 0xe043324449891e 0x1454103850b0692))) (q (q (w 0x179c44b87db0456 0xef422485c5083e 0x1c5424687ab0102 0xe063c487e3091e) (w 0x8f457a84b90105 0xb241f1806d1116 0xe043a3820d0caa 0x1e241cb875f01fa)) (q (w 0x123c24587150f72 0x20e3f18775091a 0x28542bd857704d9 0x192428487db093e) (w 0x7dc3fb84b916ea 0x1bc57d8b6515ea 0x8d416886f708da 0x20c3e287e317ae))))) (q (q (q (q (w 0x19521c0c775041a 0x1bdc168835f022e 0x1f6c35b83ab00de 0x1f8c5b2825304a2) (w 0x1dd410680830f8a 0x1b41f141178702 0x45e3ba811706bf 0x1f6c11e846d0265)) (q (w 0xb440f58af50dee 0x2dfc57b84b90592 0x25c04d800b0f56 0x1f143f183e30126) (w 0x1c543ba820d0106 0x2cb41ec409b822e 0x12541ae87b90f56 0x20c3e287e30926))) (q (q (w 0x1c5404d8037077a 0x1bdc23688a4822f 0x161c1c982c905a2 0x1f6c099c5150cca) (w 0x1f143f18775022e 0x26c01b83bd0106 0x1f8c0998774822f 0xdc1de80830f8a)) (q (w 0x57416241338136 0x145469f41eb85a2 0x1a4a1c0c7e30a22 0x1eac04181170136) (w 0x20c3e287db073a 0x12042c341338266 0x19f4250838108da 0xef43f187750ca6)))) (q (q (q (w 0x20c3e2809b006e 0x1a4c3d541338266 0x45c09980170102 0x1cb404d8037077a) (w 0x1e2404187cd0f36 0x142457a84b8802f 0x26e1068bd70afe 0x26c01b83bd0f11)) (q (w 0x5c3f18775047a 0x19344898380822f 0x119c04187c50942 0x56a099c117002e) (w 0xe063d5815b8d26 0x144428a87db13c2 0x119c04187c50fc6 0xb2a1cbc037002e))) (q (q (w 0x119c04187c50d26 0x56a165c017006e 0xa8400a415b8106 0x353c5cc86d70ca6) (w 0x130c3ed835d13c2 0x19dc28384b90156 0xb2c38a815b0f56 0x20c3e287cd0e5a)) (q (w 0x81c01b811708ce 0x1f8c1cb87750422 0x2ae3c48015802e 0x1dd43f180170136) (w 0xe061ce838082b7 0x326c3ed899304d9 0x106c44884a10726 0xe5e16f88e30c22)))))))) (q (q (q (q (q (q (w 0xb2416889a70f12 0x119c04187c502b6 0x1dd43f18017022e 0xb444d3839682b7) (w 0x1f143f187750592 0x45c00b84670106 0x2244136849e872f 0xe043ed426d8c22)) (q (w 0x20c3e283931936 0x1dd43f180170136 0x14a410f85ce8137 0x9cc0b886150fb6) (w 0xb7c170848305ee 0x184c489836707ee 0x194c326850b0b06 0xe5c04d84a10266))) (q (q (w 0x1f143e6872d0fc6 0x45c00b84670106 0xb7a04dc78902b6 0x1f1405582c9069e) (w 0x45c00b84670106 0xd32055c7e30f12 0x120c12b8665070e 0xd9c165871503d6)) (q (w 0x20c3ba80ab0a16 0x1f8c28a809b002e 0x19540b281188157 0x541658715058a) (w 0x1e240f881f90eea 0x106c2bb40158136 0xb2416889a711c6 0x1f143f18775002a)))) (q (q (q (w 0x45c00b84670106 0x26c3c481fd03f2 0x184413685a0802b 0xb2401e85528233) (w 0x5408c82df030a 0x1f8c01b80ab0fb6 0x5c23380830f8a 0x1d7a00ac789022e)) (q (w 0x46417082a30226 0x5c23380830f8a 0x543f08789022e 0x1f6a01ec7e30396) (w 0xb2416f811904a6 0x119c04187c5007a 0x1e2404d8117002e 0x94435b403d802a))) (q (q (w 0x5404d802f0157 0x45c16f86111122 0x119c04187c50f12 0x1454024402f802e) (w 0xe4c01787db008a 0xb7c30888910942 0x20c3e287e30eea 0x1e2408b801708ce)) (q (w 0x2a017c03d002a 0x181c25c86770062 0xc6106850911d2 0xc409983ab0155) (w 0x2b6c57b82530fb6 0x54106802f0592 0x5c04187c50eea 0x3546a240158136))))) (q (q (q (q (w 0xbe26e8a64802f 0x10dc160814d0ccd 0xb241e681a08063 0x91421b8031029a) (w 0xf61088b508063 0x263a022c4950ced 0x3ac4b2404989ba 0x26e05880c08107)) (q (w 0x7540408c0d19e5 0x2c6246801a8157 0x30607e842d1475 0x1c32089c2c907f5) (w 0x98400a4117943e 0x4ce17f86388233 0x1bca0adc3210d61 0x4c436941659232))) (q (q (w 0x61638887b50f82 0x47a0e5c36b1775 0x1c4a0f5c37d0bb6 0x9143c64117822e) (w 0x270c37a421f8fbe 0x2f4c3e1426d8f86 0x189c359427392ea 0x124408f42cb8e22)) (q (w 0x148c359434f8036 0x2d321b3c7850e22 0x83428443818422 0x1462488050872f) (w 0x1b121d5c4931915 0xe841c143bd905a 0xacc2258574879b 0xfde078840487b3)))) (q (q (q (w 0x9c4ce43fb884e 0x8413440278052 0x107e215840484d3 0x1e32213cd470c11) (w 0x2a213c42705ba 0x262c363442d8662 0x205c30482dd0f16 0x55a224c5c30fee)) (q (w 0x204018446f87f2 0x120e12a85348903 0x19d2243c1190525 0x121a038c24300e2) (w 0x28fa244c1e10562 0x10b2261c24d117e 0x11bc3c5405980b2 0x1b1c3bf82b10892))) (q (q (w 0x1fdc45b860905ba 0x10b614d819f0b86 0xf9c2a489e709c9 0xb84095821904f6) (w 0x219401b421985ba 0x11262a5853e84f7 0xd3a237c0511795 0x36427f434f891a)) (q (w 0x132e25e84e481b3 0x130a25dc2f30975 0x10c41d144c38742 0xd3e24a834e8747) (w 0x16921e1c3c30975 0x3142b144bb8126 0x90c31340c58806 0xf9c05f825c89a7)))))) (w 0x2504095828704e2 0x16e421580f1054a 0x22f4342863f0bfa 0x17f))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(7,14362787926),(8,1585320400987488281),(9,1094490171595145262),(10,242),(11,806231205188165775),(13,15033811097),(14,133606166216734),(19,1094484123408851079),(23,36574175471417937340334128),(24,56523849616816649693028366),(25,7674638256168252833927),(26,1445708812069232654),(27,1425454),(30,103366643671179),(34,121509659271306),(35,85768417288256),(36,299615645461810701747874029590),(40,16309264599),(42,113648177709826069249294392),(44,8965964399369407094918),(45,136905372663961),(47,1121528813937164464),(48,846779546565058694),(50,1099011914909302966),(55,436893146400661518),(56,31132238202052500856758289),(58,1094501716869857418),(59,15827770333838539612174),(61,8966135546051120488582),(62,8966158068998334767238),(65,34154552728568326877601817),(67,136905574113463),(68,8966158068998334767257),(77,66498631664601462463430801),(79,927837191354318991),(80,9187573050975391776947),(83,1085495067773632657),(85,255045269985458178479815516191),(86,1094477526070411403),(87,3689623562909770858524),(88,13892960409),(95,1544801198480482329),(96,3210102802481504575502),(98,7627032798533152341655660230180886),(99,65289816507427531120648328),(108,8486475169636828995731),(110,9298226493270062104711),(112,1441254696840339512),(119,175934276116540),(121,41210936217151952041760599673294675998),(122,968389381894357081),(123,132506319446221),(124,1094501718145065135),(125,8523413693231168610470),(127,103908144046107),(128,15503999161),(129,716158662683549838),(134,626454483561325360477209296944),(137,1441255792191217681),(138,1094475325906346131),(139,594278924532538524417848369182),(140,12550856883),(141,1094492919501873287),(144,3579064711049407315990),(147,136351924559927),(148,9150666047630171045977),(151,1139547611231781084),(152,53332152672281),(153,31133086873890274500886550),(154,16107970638),(155,8965959894120512315530),(156,4665464276710245268115962200522799),(157,16913277006),(158,73450582433783175621877915),(159,972878135564640406),(167,127008761372807),(168,132503769145519),(170,76171366634824419083894938),(171,12618117929806504124441),(172,1094498968627724434),(173,91282754745888277596069930),(178,1135039062661013710),(180,102265185861787),(181,3383607),(182,767579650770084912868771586086),(185,76473450430188401345249424),(186,6936818042712249041042),(187,139104396001486),(189,3431454729112956125198),(190,123157583757359),(191,8855473044873370263623),(192,132506654998704),(194,8486511197881273352294),(195,2776769478865242419449703452123960440883855374),(196,136905372827793),(197,11142342363015744405542),(198,132504909906065),(200,1072112597870639041122626953241),(206,3209985700644520189978),(210,10551893420373029634070),(211,9150512885652569923662),(212,1116994972370608217),(213,136905574195421),(214,1135043455740551257),(217,8560329705974331482318),(229,13624377485),(230,2900067),(231,1139547610023698615),(233,111063225196653),(235,2066283061724846432270),(236,106394770402106484475428961),(242,106394622792125097779667036),(245,75263639076759851607670918),(260,163830185680906),(268,29233155010215448556810783755927124640283052154902),(269,12618036865563303231567),(270,102816283877515),(271,138554571628591),(272,139104932995276),(274,616564265157791339876579729574),(275,5030631862445970944682165109637176),(281,96218677125255),(288,626472924476808986263375249560),(292,113811198918795),(303,842273747041968275),(308,1094477526070321287),(309,31133086873890275574669337),(310,72543814020845892788281366),(313,1080987069696835665),(314,127005875183766),(315,1094478076094685318),(317,1441247545854009400),(320,1085497266461343889),(328,34156139337725794375401519),(335,139104395788476),(339,1445717609303179343),(342,1035927981531652239),(357,569500175954271391087774220310),(358,124258706907275),(359,927843785403801681),(365,11806425149670160793647),(373,127008761143471),(374,139104395927756),(375,1441254689458290705),(382,136905506873557),(384,13577312604388730871887),(385,139104395690160),(386,127008761110705),(390,8965959894120512241802),(392,1771099123350428139534),(396,86871888846983),(400,131951059410991),(401,963870386419859479),(406,16913195086),(407,2398346971950243594254),(408,103366643605651),(410,1135039062660833455),(412,1116994972370542679),(418,11807055738833969094712),(421,1139547609419432119),(422,1008923428546789520),(423,932340790511943814),(424,7564079388915934544008),(428,8560262142083443261511),(429,8486430102296889712670),(430,11678245017),(431,12550791183),(432,100617059246230),(433,2398324453952106733582),(435,69519064447542895225200662),(436,15168282794),(438,11806758476523107786808),(441,9335151502765642432668),(446,136903762043084),(448,1135039062660833419),(452,100949475365900790123339790),(453,188030850195478),(455,8523413689380864647334),(458,193520556695629),(459,129757540212911),(460,34155069282441685553725471),(461,842273747377438855),(465,2454451366717455073229086317027350),(466,102816619561135),(467,9335151513211137130667),(468,1117015867253014617),(469,10671013966),(470,9335174031208602861721),(471,132505379938511),(472,623991300930593791669250949208),(474,1135030265761964121),(478,460559638259927847398076448824),(479,102816082141259),(481,8892303533211192443025),(483,132506655146167),(486,12322933991431280402446),(487,1616822506151526422),(492,1121523865665069209),(495,1117005969499996217),(497,12550791310),(498,8302025739450220486801),(501,139104933011633),(502,133605831123122),(505,15637799054),(506,1139547611231355047),(507,12617969311017995788313),(508,1094477526070108243),(509,12618009843414642122777),(518,14564352151),(526,96768768483467),(527,12618117929805698768918),(528,136901480038550),(529,36574175471422335386771481),(531,9297870614879845695502),(532,122408203798455938494070850),(534,40379641270667495361006174687878922262),(535,436899746691670033),(537,102816619348115),(539,56523849801464234482458638),(540,76471457997153916479946886),(541,2398346971951317467174),(542,255042247670922653255986438169),(543,23878351220449002249248790),(545,29319698144468333356040209),(547,116562125742280),(548,1139547611231699154),(551,55616380669045303061651592),(562,128104917229738),(567,134156727894237),(568,139104395993293),(570,123709890822301),(574,9335142504911968256201),(575,1288131758478581782),(576,56523849616824347482513439),(577,1085495067505189009),(578,124258572910733),(579,102816686727334),(580,136901748514951),(589,132503433502890),(590,1035945575864393792),(602,96218408804491),(605,102816082550923),(607,4543804506497413230058005593227408),(609,34156139256653302219358225),(613,33853797224871843798024226),(615,4868169539872460803255099275468830),(616,12322785372643577421855),(617,2398288421856552861713),(623,1094477526137757862),(624,164713781428663573040849641862955673337890),(627,534854176644378894203255701640),(628,101716570980494),(631,86749762600709384632279065),(633,133606166569158),(638,1139544311891501277),(646,1139547611231699126),(656,1094498417932353582),(657,2398346971400487747601),(685,1094498968694833299),(695,1139543211977113804),(709,1094498968694874259),(710,4464580488031405129753),(711,4169256925423617753102),(712,96218677297201),(714,64324853137426),(715,6288141257870824840332470433357874),(716,8892375597402769924294),(717,1288072926217814033),(718,1508763056686546982),(721,3547439),(722,102816082411659),(723,11437787536557365993494),(725,3481873),(727,534854175943384603354314457224),(728,136351656902713),(730,26297162157915291007500302),(731,136904701657304),(732,3547417),(733,2066283061724846440470),(734,569514684466311526615089537046),(735,2951834876848101343246),(736,1360178899841269774),(741,1094477526137757735),(742,927837191354318863),(744,2434136767347830231678982132613144),(745,2398346975798534291481),(746,846779546028261515),(747,73448995856160250357997706),(748,3579082724898160984081),(749,136903761952921),(750,3186987),(751,794830951929336222035770531878),(752,6161428719241707831310),(755,3481903),(759,102266997989527),(760,34155069282443883503075345),(761,1585333595798208537),(762,1589801458478759958),(763,111225640025575109828288529),(766,3547447),(767,14429905049),(768,2066283055127776673814),(769,136905574195408),(773,65289927079803932852248712),(777,3547457),(779,626472924476854022259514900667),(781,8523350641186648252554),(783,10588940058398791647246),(785,8855364983771751915550),(786,1771099123350428106766),(787,1771099123350428106769),(789,963857191877664907),(791,510065452324945934145810792495),(792,4868332964280395761704454691864623),(796,3247018808625449877526),(798,886434587192676242981432901662),(800,132505379938449),(802,1121528813937500377),(803,139104127451336),(807,11807033199947460124720),(808,86749762600709384699387960),(812,11807033199947460124732),(813,23878351220449002249248793),(814,851278747542053002),(818,16980517072),(819,6309002671831384277006),(820,1441218405574606873),(821,911224822558414989117568442382),(824,4169450593402942357552),(827,121509860958346),(828,4464634531228745654297),(831,819738700904136727),(832,2292159897099179059767403927011354),(833,1896081970556502072),(835,5030488237821493635886841556418574),(836,1288077325875011613),(840,708174244735740890134583304239),(842,66497229585940075653529739),(845,121509793718447),(848,23878351220450652120670233),(864,67706561215907175256784927),(879,8855473083357954695207),(880,1139547605526511646),(884,255041945181199821217651351566),(887,1042418959786412277015595376687),(888,1139543210903273660),(889,129757540393166),(892,1139547609419595854),(895,1008923974476701785),(903,136901480022191),(909,136904768684215),(919,130307363119279),(922,1044962121035997319),(929,139104933011672),(932,4464634540575601393744),(1011,95665095319569),(1013,12322934001327489499206),(1016,16980516945),(1017,3383655),(1019,3383583),(1022,3247018808627060531226),(1024,9150621011627119288416),(1025,9150621011629736509529),(1026,69518842983037269615321177),(1029,9150666047626010296409),(1032,2941215),(1035,3449209),(1036,3088705),(1037,12618009843415447429145),(1040,299616552525258935523852427281),(1041,9150593986187708997784),(1042,133606233923782),(1043,119311441690777),(1044,3383599),(1046,36574175471427284195803161),(1047,4464634536726706651192),(1050,1589814102325452822),(1051,3088695),(1053,3088743),(1054,100615985488010),(1056,3481959),(1058,12282380438),(1059,119311240405195),(1060,3023183),(1062,3547423),(1063,238046348001294),(1065,102816082608270),(1066,11142297321521979711530),(1070,828762948495417479),(1071,9335147008512400974026),(1072,34156139369243293977493518),(1074,1441214007528063023),(1075,1080949679992873053),(1076,1734183115005848895502),(1078,129757540368588),(1079,418878751112421390),(1082,1094477525801844870),(1084,3023207),(1085,34156139369264188121284678),(1086,72846340956976084891861126),(1087,129754184671371),(1092,1139547611231568050),(1095,1139513522008596634),(1096,3514721),(1099,3481935),(1100,3514703),(1101,24181431311148993462222862),(1102,3449143),(1104,102814874558598),(1107,139103322218696),(1109,36574286156372784414244886),(1110,4464634531777360658488),(1113,2810167),(1115,3449175),(1118,3383639),(1122,1292563332980850710),(1127,2892119),(1128,3514655),(1129,1117015865104793657),(1131,2914878330610391531537),(1132,136903694680231),(1136,9334989363281035919438),(1139,102816149790886),(1140,129755929600175),(1143,133606502359210),(1144,2398346971951317434382),(1145,3383631),(1146,2892111),(1148,1139547611231748312),(1151,29319845718421472788291606),(1152,13208413754460270542886),(1153,2398328957551734079502),(1154,14832328853),(1155,1008892084880662555),(1156,842269899086766219),(1158,206716307021912),(1160,132505715417264),(1161,3481969),(1162,129753781854347),(1163,4169432588352093806640),(1164,138554573168849),(1165,1441187618644942865),(1166,6494024117452704669832),(1173,13872496542762679066649),(1174,8966162581944348033224),(1175,226503757889584),(1177,175934544551992),(1180,1139543212446982356),(1182,132506722107577),(1185,13208332681418425950255),(1187,15167873163),(1189,15167774859),(1195,102816149790862),(1196,36574175493948579860906031),(1198,139104597450972),(1199,711635265403674654),(1200,1360165705768886314),(1201,136355885498585),(1202,34154552728568326877552662),(1205,11745443982),(1208,977391632407462054),(1210,1080977169931051089),(1211,905332938857906342),(1213,1080959577744744497),(1214,1080943079768596527),(1215,127008761127095),(1217,3449191),(1218,16175169744),(1219,136904298930380),(1221,13872496542762007986201),(1225,16712106200),(1226,12282175623),(1228,132506252378321),(1230,1094477526070509718),(1231,1094477526070542490),(1232,139104060383445),(1234,8486186851289478258712),(1236,116561923940489),(1240,13624279181),(1241,1585320401323089945),(1242,136905573982409),(1243,1585333595798208599),(1246,118209782145162),(1248,3579064714899308666909),(1249,436897544447172630),(1250,1288077324264357913),(1251,1094498968359362743),(1253,170976138674190),(1254,2066283061724846407694),(1255,9335169526510806311126),(1258,3579064714900986707990),(1260,123709622419609),(1261,3579060207452397428761),(1262,3579064711049407315982),(1265,1099011914909311159),(1266,13208413754460270772294),(1268,235851754438736),(1270,15503999174),(1271,16309346502),(1274,1094477526070608022),(1275,1094478076094898330),(1276,1445722007819452472),(1278,3579064711052628934726),(1279,1540278906014359574),(1280,12359710381037968343054),(1281,3514711),(1283,1094477525802115206),(1286,1697919189174255696),(1287,968390481809039495),(1289,111225344855148633803726895),(1291,1117015867252736089),(1292,9298276039463033012434),(1293,136904768684185),(1294,4169319983513908494353),(1295,4169450606599229603919),(1296,1288077325875011610),(1298,35364769950886800243834932),(1299,133603213631638),(1301,100617059221646),(1302,1135020365459497041),(1304,157240564899854),(1305,136904701575321),(1306,132506990690510),(1307,36574175471422335386845231),(1308,1139544312227045589),(1309,1288077325875011598),(1310,4464634531777360658457),(1311,1288072926217846801),(1312,11806425149669825175577),(1315,116560246309013),(1316,72846488431799447537066040),(1317,4169319985712931749905),(1319,1094475876803010707),(1321,1121529913046393045),(1323,101167352135857),(1326,1094477525197996179),(1329,1139544860908806301),(1330,4169432579004432842800),(1333,792729753094414482),(1334,1139543212044173516),(1337,103674724075314193145274424),(1338,66498742345056558871937164),(1339,129757540491470),(1340,11437373169657520111641),(1345,139103053611165),(1346,132506990354608),(1351,9298276039463368556754),(1352,133606502359242),(1354,1139544311555875029),(1356,1504246261308678158),(1363,114912791191690),(1364,127008761258150),(1365,931005871208383140415272714336),(1367,3689583026114675359754),(1372,6973711533054597242934),(1373,129755929501835),(1374,1116992773347090489),(1375,6715299456500600873014),(1377,102816284008602),(1378,133606166577322),(1380,4464548965583463874585),(1385,122105197422654854925770786),(1386,133605831155925),(1389,103366643802266),(1390,133606166700245),(1392,127558852821167),(1393,124258639757450),(1394,4169401058206027431950),(1397,8117414157133615882380),(1398,8597119583838905966732),(1400,9298253519815964197066),(1402,127005405601962),(1403,103366643761299),(1404,544755278406032920444406988938),(1405,157232243384334),(1407,1135044011537137876),(1409,1661885444017373222),(1410,571996609764109550677930729494),(1412,98416425255046),(1413,8966135548799832473746),(1414,1896081971361939512),(1417,127008761372873),(1419,1080981022584717456),(1420,1612398074918617126),(1423,9335174031210079502548),(1428,8486511180284925698087),(1429,136905574211810),(1431,927828394320977935),(1432,12322888959833724805134),(1433,13577312602188029493265),(1435,12617969311018801094687),(1436,31132238179530654429159446),(1437,1585329197751664719),(1441,3209985700644520189966),(1442,12322934001327489499150),(1445,515045322516393907422360887311),(1446,138554573078698),(1447,927828388952268815),(1449,846779546095444138),(1450,1135043461848514738),(1452,4464634536726975152184),(1453,102815008776326),(1455,133606166544550),(1456,1035945567341568064),(1457,133606233923750),(1458,12416573610),(1463,1085495068646342832),(1464,36574175471427282584936465),(1466,139104396050608),(1468,53198639723788536736989320),(1469,247614305056168015007240699910),(1471,1017926778034184330),(1472,124258371461295),(1473,138553498763357),(1474,12550873263),(1475,123709286932626),(1477,96768768483463),(1478,15839346731),(1479,123709286916241),(1480,96768768532615),(1481,828762948562706598),(1483,136905573728423),(1484,1585329197751697487),(1485,1013431425616298014),(1486,13577348635934797389872),(1487,111225640025577860217970735),(1488,134705611301043),(1489,1139547611096924190),(1491,977399328988913830),(1492,139104395665583),(1493,133606166700233),(1495,136905507004591),(1496,96768768655499),(1497,7896161342680993431751),(1499,76472675504782428916056208),(1505,1139540462862287004),(1506,1135033563759697991),(1507,1008925627905581208),(1508,1135043460975173737),(1511,129757540204718),(1515,103366643810479),(1516,711654513434615946),(1517,130302598029450),(1519,9298276039463032807607),(1520,1094477526137757873),(1522,13872496542763753201720),(1523,1085463728873529489),(1524,842269348726972551),(1525,1094478076094898346),(1526,1094477526137757831),(1527,18777373889419200718953653516160606242),(1530,136903225057464),(1531,3210026235790281293849),(1543,1139547611231748280),(1546,66498447197151379519078544),(1547,102265050619931),(1548,963872585443115031),(1549,69518842685763405895426071),(1551,9150620988537844391975),(1552,1085495067438088337),(1554,12322780866295170981919),(1555,11437373169657520111647),(1557,97318524502158),(1558,1441214007528095791),(1562,138554573168781),(1563,8265069139324829949967),(1565,2398328957001978265617),(1567,102266796662923),(1569,1099011913835569335),(1570,136351187296376),(1571,2351385),(1574,117661972979895),(1577,9335156016812308357286),(1581,932345739992227975),(1582,1121530462734844057),(1584,132505044361386),(1585,13577312602188029632529),(1586,96768768655375),(1591,1693488165703065656),(1596,1855518784631529497),(1598,1121523864255791257),(1599,1121528812058116249),(1602,1139547611231649980),(1604,36574175471427284128694297),(1611,1139547611231740086),(1613,139104395854000),(1616,1139543212715114672),(1622,75264635291046463315312792),(1624,1441218405574606903),(1627,9150404794861318774800),(1640,1121524412534620214),(1642,1135009922381217946),(1644,102816149790735),(1649,9298253490675684442266),(1651,136905372598448),(1657,108202661326189092844003375),(1658,136905372401809),(1660,1135039051855175727),(1663,136905506840755),(1664,102816149520430),(1671,1288072927291629590),(1672,10551929466763308425241),(1673,100617059180686),(1685,1445717610041507888),(1702,1080949679992332315),(1703,34155733486838174628380719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084689 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163212eca730805 0x2d621f3c1d509ba 0x187c0d144e3884a 0x13ae4af870089cb) (w 0xb74195826f0995 0x205c30485610ac6 0x1fdc0e3823f048a 0x10fc4818b430b86)) (q (w 0x71e07e80811a1e 0x194c41786130689 0x2ba1a2cb3b073a 0xb74057c2e104de) (w 0x67451087f70c12 0x132e11e8c6484df 0xa1a27fc4590bb1 0x1fdc44e8609015e))) (q (q (w 0x3ac2e9819f0b86 0xa4c07485e0815f 0xd6c4804513852a 0x1c2c38b87130e22) (w 0xbfc2ce8b308a4b 0x7cc29c82988a53 0x17cc38b454992fe 0x1c345cc86e10e1a)) (q (w 0x1c140778c0e8aa3 0x2e8c389830109b6 0x4bc64285110592 0x193448986530c26) (w 0x137400e871081df 0x1c4c38b8709022e 0xb243348704822f 0x145408b45538b0e)))) (q (q (q (w 0x1c5c21885530a22 0x1544329861301de 0x1c3436e846d0e12 0x122c24880510e32) (w 0xf8a077c4930d7e 0x2b8208bcb7f1296 0x1cbc298455189da 0x157e1c08b7e8aa7)) (q (w 0x28d22bbc51d10d9 0x1964127458d8a2e 0xb2410485dd0bda 0x10c4a38b0b058a) (w 0x81c10a80750012 0x184c2d1822f045a 0xcb404083830c66 0x6041c983c9014a))) (q (q (w 0x20940e881f105f2 0xdc27683c716c6 0xbcc28f85510036 0xf5c2458a9514a6) (w 0x124c00e82f50922 0x2961c087788087 0x2a540218af106aa 0x1de2021c2f50922)) (q (w 0xfb454a820984c2 0x2044e68762842b 0x1b6c0758762845b 0x96c38c822d049f) (w 0x251c162451f8b62 0x6c28f455195c6 0xcb45858117006e 0x124402180d9042a))))) (q (q (q (q (w 0x2b54179848b0926 0xf5c52983ed152a 0x1b6c49587628087 0x2d4a06cc7c90fca) (w 0x85610585d503e2 0x5bc0b4804d0331 0x5a616a8192809b 0xf5e36282ab0eed)) (q (w 0xbda1f6c41313d9 0x53c021807b1626 0x53e1f6854480f7 0x78c26c407b80f6) (w 0x53c20983db04ce 0x105c26c426780f6 0x40608081e3052e 0x1da43b981a915c9))) (q (q (w 0xfcc1a4806d0eda 0x314c2768bcf1522 0x13542a58203028e 0x135426c840f0402) (w 0x344065848b0922 0x53c03d81011616 0x1d20a3c2670a7e 0x12440a381df0426)) (q (w 0x99c0808b0b0012 0x1ee03d877900f6 0x241c0a989170dd5 0xc845978311030e) (w 0x72c242806a8203 0x7040808aed123a 0x7f4101820709b6 0xdc00d8b8301de)))) (q (q (q (w 0x2cac2b48b4d02ca 0x40624884930916 0x193447989130cd5 0x61c1968b990c92) (w 0x51e249848b0f92 0x2dc0338c3510d9 0x226a0a7c06d165e 0x6820e5c39d043e)) (q (w 0xc0433e884d08b6 0x72c1a485070a22 0x61c0a38719065a 0x7f408087c9029e) (w 0x2d340b282070406 0x122c248801b006e 0x2cac2b484db0926 0x12442af87788203))) (q (q (w 0x141a080c101028f 0x72a0a7c37706d6 0x61e3ef87c908b2 0x1f7c0c38d4f0f19) (w 0x2d2c24587c9065a 0x124c14d81ff03f2 0x53c5a6820702ca 0x84a0c3c4910aee)) (q (w 0xcc0ad41cb987e 0x70424f86530b46 0xac2d189608067 0x8f40f881fb0ca6) (w 0x65c5c18033093e 0xae450382bf01ca 0x103c2a281cb04ca 0x15d420d84090822)))))) (q (q (q (q (q (w 0x81c0a787c9030e 0x12445a681650aee 0x122c00d804300a2 0xce2498147006e) (w 0xcb45a288f51731 0xce0808032830f 0x794325881701b1 0x15dc0a781971706)) (q (w 0x6c15f80e50f92 0xe042af8ae30cba 0x156450c806507b6 0x144248803316aa) (w 0x1562019c48b0086 0xe044f1800b0912 0xcc2c580430ef2 0x36660b81a08067))) (q (q (w 0x192080c94702dd 0x70600d855f06c2 0x2040d08463030d 0x194c42687df065a) (w 0x1f245c180ef03ca 0x84c32e82bf032e 0xdc24580510922 0x15dc4c9814f014a)) (q (w 0x3942048541169a 0x124424584150382 0x51c29f83db0086 0x1282019c0330a8e) (w 0x30545c180ef106a 0x3a420a85450cba 0x7141c9802b065a 0xf0c1a381f3013e)))) (q (q (q (w 0xe418585750f92 0x1c07282f706fa 0xdc245801b00a2 0x13dc0218ae30926) (w 0x29624880330b1a 0x51e1ed82650a89 0x194c01585a30b81 0xf0c0ec809f165e)) (q (w 0xc2c20484150f92 0x29417b8a190072 0x84c10381470016 0x12442c6804315c6) (w 0xcc01b848b0036 0x8443bc40398926 0x2b43bc409f8072 0x1de2052c039128e))) (q (q (w 0x81415b8cff058e 0x104c2cc852d067e 0x122c00d89470812 0x21b402182f709f2) (w 0x27c01984910b1a 0x1403d80a503de 0x7e443e409f8072 0x28641be85750832)) (q (w 0x13e4052811d013e 0xe4002800905ee 0x10c24584930036 0x1244019858d00f6) (w 0xcc08b87788067 0x14c0b740338922 0x1c004809c8073 0x394065855a813f))))) (q (q (q (q (w 0x32e0a986e2814b 0x8dc23280a7013d 0x10241a540a784a6 0x1f1c4008aaa829f) (w 0xe542e8416f8f86 0x12f42ae832b0f3a 0x65e2758716830f 0x1f72093c1270e99)) (q (w 0x7063ae87870546 0x7163888be50e2d 0x72e3d38be50f59 0xc0457184dd1889) (w 0x161c3528511083a 0xb2411e824d006e 0x1d9416e82e110ca 0x1a2c30989130ee2))) (q (q (w 0x1da402a81ef8d1e 0x1942a381270ee6 0x1ec01980510922 0x159202ac48b0eda) (w 0xf5c0d484dd03de 0x6a63b487730eca 0x1dc20f7c2ab1059 0x17fc3bb876d0352)) (q (w 0x154245849102ee 0xcc0bb807b00a2 0x53c28640558922 0x15601980550892) (w 0x152c22484091325 0x20c36c414f8066 0x20e3b087dd0f16 0x75a09cc2910271)))) (q (q (q (w 0x6a63a786c7169e 0x4e4304816b0b2d 0x1b0404181a905ba 0x6c01b85b101de) (w 0x96c2488177022e 0x1ec0a789e30a82 0xb4416485810a22 0x15402884930b0a)) (q (w 0x29aa09cc48b0066 0xb1c0b380531856 0x122c08b801a8353 0x72a0ebc49100aa) (w 0x22440f288670732 0xb743068611102e 0x3fc1ce85be83cb 0x7943be8b4f0f0e))) (q (q (w 0x1b040bb85070692 0x16c42a382c90af6 0x794103850883cb 0x45c01b81750af6) (w 0xcc245849301de 0x53c02a81470922 0x32243c341e580f6 0x1df43c2878b0d8e)) (q (w 0x202c32842658f02 0xe640d082678fba 0x2bc36542918102 0xa443d287250ea6) (w 0xda057c5b104ca 0x12fa148c0af022e 0xafe28d82f70786 0x1afc38984310689))))))) (q (q (q (q (q (q (w 0x994384870d0e2e 0x5c415f85b10522 0x81c161814d0b0e 0x2dc2148c2d10582) (w 0x1afc389869d054a 0x1c3438887010e2e 0x20145068be4857f 0x292a180c82f1006)) (q (w 0xafc18086b909fe 0x1f74405882e8603 0x89e4ba82270602 0x75c052829103c9) (w 0x10c028848b0926 0x154248803300f6 0x4e429d8413029e 0x105409c853b13ea))) (q (q (w 0x6c15b413980aa 0x2d9400d41d789d2 0x7962c382b9056e 0x75a148c2110aa1) (w 0x122c14888750046 0x271c2a2814f0922 0x14fc019857b00aa 0x271c08882b683af)) (q (w 0x75c20c814f00aa 0xa4602a81470016 0x142ea801b0239 0x15ec0eb84190522) (w 0x122c24981f303ca 0x53c0a3803300a2 0x4e44e3853f0a8a 0x70c06341d780aa)))) (q (q (q (w 0x2ec4168825103f6 0x1520f2c01b0baa 0x70a148c54510ea 0xb4411b80c7010a) (w 0x79410a81f103ea 0x6c08882910416 0xcc021848b0926 0x70e0eb80550272)) (q (w 0x79615c857b0a11 0x1c343d183990f85 0x1d7435086d48417 0x82c31787130f52) (w 0x5dc2a8820704ca 0x136c0f285870a22 0x8e410285b1006e 0x124401980510916))) (q (q (w 0x53c2a2825b0a7e 0x7c01281d700f6 0x271c0e1811d0032 0x124c02a81470272) (w 0x3bc405826c804b 0xe4c04d820b021a 0x81c17b834704ca 0x5dc2a8851904b2)) (q (w 0x154248807b0916 0xdc11e8043014a 0x14401985870926 0x105c074814f0b62) (w 0x271c0e1811d0032 0x940fe8055028e 0xcc0f284930272 0x15409c853f0a8a))))) (q (q (q (q (w 0x6602a8491022e 0x9602a8491022d 0x154428c8a0f140d 0x161c02a84910086) (w 0xcc0f280510066 0x106402a853f0a8a 0xca00cc1390032 0x151402a853f03ca)) (q (w 0x353204dc0190812 0x2cbc25f82270b1e 0x3be2d88265057e 0x20c057845d16b1) (w 0x133c38b40838b62 0x5c40418711015f 0x82c07780b700d6 0x81413281d1055a))) (q (q (w 0x161c28882b70b62 0x81c10880370036 0x106c24889110aa2 0x271c29f854704b6) (w 0xcc04d807b00aa 0x124c204854500a2 0xd041788823014a 0x9400d84530686)) (q (w 0x64245814f0086 0x182432782648107 0x1b411588290b62 0x15441038a070056) (w 0x7c411e80370036 0xbc41a1808305da 0x26c012801b08a6 0x10442078545138e)))) (q (q (q (w 0x10c24580190812 0x154248803300f6 0x175c14c4019829e 0x960ed8d13137a) (w 0xc5a019c2511715 0x25c4229404392ee 0x124415b80430832 0x27743b640438916)) (q (w 0x60c38183790726 0x36c20d8827029a 0xec0dc80df0c16 0xcc24584930086) (w 0x161c128823900da 0x1d9463c86c48087 0x1c0c0d187f70e9a 0x153c02180e9020e))) (q (q (w 0x160416482d30a72 0x14140368587025e 0x8d411c820d0a02 0x9425b849300a2) (w 0x64019800b07b6 0x1dda021c251083a 0x16c43b986c5105a 0x113a02ac7710eda)) (q (w 0xe7402a407b820e 0x1563b687730ed2 0x209c3b88b190831 0x161c2e185191306) (w 0x41c03d82d301b2 0x161c28082368107 0x1ec04182d300da 0x124438184b300aa)))))) (q (q (q (q (q (w 0xf6c24980510916 0x7d40e880330016 0x7dc0f98c0f16ea 0x9400c84b70086) (w 0x1c4a02ac251083a 0x1ee384870d15ca 0x219c236839d0dd5 0x19240b784a3093e)) (q (w 0x6842e187f7102e 0xc5c20c841b00f6 0x23a41a4835505e2 0x5345ec85470af6) (w 0x1b41688a5d0a86 0x255c5eb820d10ea 0x7dc6078b7500aa 0x122c248804303e6))) (q (q (w 0xf6c01284b70926 0x107400c80330016 0x2f5c3bc402584a2 0x228452e404385ae) (w 0x2c0218779041a 0x94128841d0066 0x14d42808464804b 0x2b0c3bc40438a66)) (q (w 0x65c017871680ab 0x26d4323402f8e0a 0x1ee2a5812f05fa 0x1c4c1268719005e) (w 0x1c14388869d0c46 0x12dc02884910e1a 0x20e24584930032 0xb7203dc05100f5)))) (q (q (q (w 0x32dc0e884dd0bbe 0x8d435186b90d66 0x26e338823d049a 0x1ad4039886f085d) (w 0x26e04d87c30f52 0x3fc039817b085d 0x26c3c0877d0d4e 0x161428885010592)) (q (w 0x43204dc4b70b02 0x1db43b98127049a 0x15ec16086a50eca 0x2f92052c5390a02) (w 0x1ad465b82dd1032 0x28fa05bc6b90d66 0x61a06dc1cb08ba 0x36c2d883df024a))) (q (q (w 0x14ac25184a107c2 0x205c489889102de 0x183430786110fee 0x36e12682df0c12) (w 0x10bc43382d10ee5 0x2dc06d87c30f52 0xb4402340b78592 0x1df43538765085e)) (q (w 0x2942c380b70f02 0xffc03d809b0a8e 0x6425b80510922 0x26e01280830916) (w 0x44401180f513b9 0x2b6c13b853d029a 0x44a052c20d0582 0x1b6c1f180a5006a))))) (q (q (q (q (w 0x1bc1b187790df6 0x1f7c35d8073049a 0x943e480190f5e 0x1e343b184910916) (w 0xd601280830136 0x76c1d281f909bd 0xa4c0fe80a08107 0x26e0ed82b10e1e)) (q (w 0xf5c3b883bd0ee5 0x1db404d87650eee 0x9cc01a85ff0106 0x9400c84b70922) (w 0x140454240358916 0x94c0ed849b1726 0x106c3a48c448143 0x257442f85470832))) (q (q (w 0x1db410680510ef2 0x14c45c8802309b6 0x8342808505013a 0x124411a8bb10472) (w 0xa2a04ec48b0926 0x14f420c80e91396 0xcec3b1805504b6 0x8dc1e48a6b00da)) (q (w 0x1c642808517014e 0x7745ba853110fa 0x124c04e81d103ee 0x94c0508043069a) (w 0x124400c84b7006a 0x17a012c48b004a 0x94c00c84f70aa6 0x1541c9802480ab)))) (q (q (q (w 0x6401a82530086 0x184c17786ba804b 0x277201ac1d90ca6 0x6b424f4055835a) (w 0xb74308845d1122 0x1540a682c50592 0x16c401b832d0102 0x1e343bc848b0036)) (q (w 0x196a04ec4930e32 0x1e8c3ab86cf1652 0x1c64280809d014b 0xdc2488b750a62) (w 0x6c2d884b70926 0x2c3460f40a78916 0x8fc2e180c30b2a 0x1894687822d10d2))) (q (q (w 0x93c04080550102 0x29404e82070f5e 0xdc24887190f1a 0x122c00d85b10926) (w 0x1df403886aa80ab 0x1aca038c7530f4e 0x183435186b90dde 0x22aa04ec2dd11ae)) (q (w 0x1b1c3c581d501d6 0x1c404e874f0f0a 0x27438240718b62 0x5cc10380710e12) (w 0x190433240718b62 0xb242a3854f00e2 0x13e402a829f12ba 0x14424880a709b6)))))))) (q (q (q (q (q (q (q (w 0x122c00d8019096e 0x1562498025006e 0xa4c16a853912b9 0x1c60fb820109be) (w 0x14044cf811b1141 0x2dd429882d705aa 0x1c600c805100e2 0x140404ecbeb0ef1)) (q (w 0x1de2053cb750a62 0x80427c84df053e 0x15403880a703ee 0x25743bc40558032) (w 0x7e45f08a570a72 0x1e341278902814f 0x2afc41740b78e32 0x1a1c4818c1f1836))) (q (q (w 0x1b1c07585bc8187 0x16c405280c30e9e 0x1c440ea86868187 0xb2406187010e0a) (w 0x14544ae85870a8e 0x2cbc05385b1016e 0x124402a823d04ae 0x6c00c84b700a2)) (q (w 0x124c01280370916 0x534333850a80ab 0x1de42978437108e 0x2cbc29c837d0a2e) (w 0x7e412b85710aea 0x642498491047a 0x29e03d82fd09ee 0x10640748c3b0d75)))) (q (q (q (w 0xbdc4c983330a6e 0xa6c320851706fa 0x29c02f85350a62 0xdc00c87190f1a) (w 0xbf427b8493004a 0x1db202ac05500f6 0x7e412b8be1145a 0x29c038809c814f)) (q (w 0x122c33284910a02 0x1c600c80550726 0x96c30489330581 0xcb40d1822d0fee) (w 0x16c43d780810f1a 0x93c24987190922 0xdc27b87190ef2 0x124c24580250036))) (q (q (w 0x1c400c85010cca 0x27602a8393130a 0x2941cf80350d4d 0x15d201ac5b10e32) (w 0xcb43bc803506fa 0x27429a81f904ae 0x19944c2851700e2 0x12dc24880550726)) (q (w 0x9400d80370032 0x1b6a01ac4930916 0x1e3410f876306c6 0x1c3202ac4930e32) (w 0x2041964071986e 0x15624980550e32 0x1b2c3d681a70845 0xba04ec7a70f52))))) (q (q (q (q (w 0x1c443118713048a 0x1c404e8081005f 0x1c32053c5b104ca 0x12f4340402f805e) (w 0x299403781c908ba 0x9141ce83991a9e 0x1bc133869080df 0x29c01780a5013a)) (q (w 0x15403d85b104ca 0x6425b80510922 0x122c012801b006e 0x289a017c0350926) (w 0x1dcc3288d0f01d2 0x1b543ee880b0556 0x1be040806e80ab 0xa6c289826107ad))) (q (q (w 0x20402a824500de 0x5f40288491013a 0x98401840518916 0x1443e1876d00e2) (w 0x6c00c84b70922 0x122c017817d006a 0x1ec2498025006e 0x1afc0f787168063)) (q (w 0x1c3438886230e26 0x12dc248807b0062 0x5f401a801b0032 0x9401b848b005e) (w 0x2e5c5d340258926 0x104446c40319326 0xc429c84210526 0x245200cc0190562)))) (q (q (q (w 0x14743bc80ad0422 0x26f42a1855905ea 0xbc00c8025082a 0x8240178845006a) (w 0xda00cc02f004a 0x3222012c1a306be 0x7543b1402f854a 0x1340c940318fb2)) (q (w 0x13653b84b0806b 0x1c42028c17f0f51 0x23fa02ac75b01fa 0x2a0c169406f81e2) (w 0x1e1c1ce877c80e3 0x152c25b846e80f7 0xeb204ec0150ef2 0x1d32052c2f1056a))) (q (q (w 0x264c04d841b1382 0x1b9400a80190ed6 0x1b1400d80a51506 0x12543b687030262) (w 0x1dc417f8769091a 0x11bc00c876b013a 0x26e00a87790a96 0x1d3424a82cf00dd)) (q (w 0x32b409882b10e06 0x643b584670d8a 0x2a0c1b9406f802a 0x1dcc3b6806f089a) (w 0x264c0d583f1094a 0x26c00a87790a96 0x26e1298ce680df 0xae08480970055)))))) (q (q (q (q (q (w 0x3c40ea83cf0991 0x96c36287710e9a 0x184c6168772813b 0x4c43b640a58cc6) (w 0xbfc3b484950e06 0x1b143b880a5098e 0x5f428a8c850592 0x140411a8037013a)) (q (w 0x904259888903fa 0x261c1a0845107d2 0x4bc28c85db09b6 0x7dc2b680190ed6) (w 0x152c037899309e2 0x1d9204ec0150ef2 0x96c362874d17ee 0x1dac64282c91112))) (q (q (w 0x264c28c85db0032 0x303c09782b10a96 0x543bc806f013a 0x1dc421e874c814b) (w 0xdc05283d10d8a 0x2d8c2868501046a 0xa6c0fc81f30562 0x14642ed809d181e)) (q (w 0x106c00c876b025e 0x1de42a5806f1326 0x233c10d406f802a 0x1bc3bb409d9676) (w 0x2e7443c89e4814b 0x1d3c33f8048814f 0x1e2c3c28787093a 0xaac38b40ad8b62)))) (q (q (q (w 0x2f6c2c340b78d7e 0x12ac5b280bd057a 0x3240a18141094a 0x2401d815f019e) (w 0x3261598c5c8187 0x36e1238b2f0dd1 0xf3426d802d06b1 0x16ac44b8c630152)) (q (w 0xb612683a11226 0x1aa054c33102e9 0x12e23b847b0096 0x5e16280170581) (w 0x52075c5ef09cd 0x15c33b40ef8a86 0x12c0fc80bc81eb 0x2ea025c4a9094e))) (q (q (w 0x12a4253804b03f2 0x12a4239847b018e 0x13f45b0404b894a 0x1e1424e84c6820f) (w 0x260c27e84b309b6 0x170c23e8a6d1272 0x1a9c3be807315f6 0x11dc239848b091a)) (q (w 0x31a084c8a7094e 0x12a4239847b03f2 0x2414161410d894a 0x246a088c143148e) (w 0xa1c01b816b0c12 0xa3409187011722 0x3a419880a904b6 0x31c14d87050222))))) (q (q (q (q (w 0x8e42e6802c8223 0x14cc0f9860f0e26 0x444164857f05ba 0x1c2434e80c70536) (w 0x12345cd87030e0a 0x12a425384730916 0x11ec247804b094a 0x11cc063402d821a)) (q (w 0x44623d84a50952 0x56a089c1f30471 0x12342538533171a 0x15e4077411b891e) (w 0x3642e285e70236 0x11ec247848d165e 0x364089803681b3 0x39c06680090cee))) (q (q (w 0x336239847b091a 0x7441478c270e99 0x30ec35240d98536 0x36411c80370eca) (w 0x3a423f85c3113a 0xa6c07580cd0286 0x11cc245876b0222 0x11ec02584a50952)) (q (w 0x1342066c02d021a 0xe843c48897020e 0x42457d87870b8a 0x122c37386a70efa) (w 0x123401b8b2f08f6 0x80429a40d9891e 0xdc14d82e112fa 0x5451386e281cf)))) (q (q (q (w 0x68c37680e901fa 0x39c30487f715f6 0x123401b8b2f01b2 0x11ec24784a70916) (w 0x12a425280c712ae 0xb4066847b08e6 0x442016c04b021a 0x16bc00f8123055e)) (q (w 0x1234025802d013e 0x12a4239847b0916 0x5200fc48f094a 0x104453402d97d6) (w 0x133c388401f803e 0x15bc04184fd006e 0x1c0c215847708e6 0x1afc38281cf0e2e))) (q (q (w 0x123c245870b003e 0x10ac05f84048083 0x1c0419186bf0e16 0x31e27d88f88097) (w 0x10427e835b0095 0x7c25280c70e2e 0x2e6c246848b0e16 0x5d2020c015091e)) (q (w 0x15f4025c0a90866 0x310a054c47b091e 0x11cc24580a9189a 0x31342a140a9802a) (w 0x31e00a84730916 0x8045c8831b068d 0xa4c14c81ff03f2 0x10ac13540cd83b6))))))) (q (q (q (q (q (q (w 0xdc05286c50ee2 0x13425b88a7019a 0x2a43b580c70af2 0x122c00f84a9091a) (w 0x4d425280150082 0x52026c4a70cca 0x3b409940a989fa 0x29436287710856)) (q (w 0x9843b58c170152 0x11ec00f848b009a 0x199409a80150082 0x92c062404d894e) (w 0x1b14327819d0856 0x18243b2874d014a 0x1fdc3b98817116e 0x11ec60b847f0b86))) (q (q (w 0x3c25386650082 0x7c2d8848f0646 0x543a1848b009a 0x1ca410c40c5894a) (w 0x159417f8b6105f6 0x10ac486898b0c72 0xda063c68d0c22 0x1f743b080e11482)) (q (w 0x184400780c70f16 0x1b54070827a818f 0x311c06340cd8d8e 0x344401240c7833e) (w 0x15fc07a850a804b 0x36656d83e3041a 0x36401b88650159 0x334063814d1a9a)))) (q (q (q (w 0x2b62d8800f0c22 0x343c0a680d9006d 0x2a405688d1033e 0x4d40268323018a) (w 0x5402087430cca 0x1294253848b091a 0x7e23d801f091e 0x1dda020c2ab0149)) (q (w 0x161464285471316 0x10416e82c90eea 0x18242e18817003e 0x122c3b589c50fee) (w 0x1063628765182e 0x1a92026cb8f07c9 0x1343b287730986 0x7c2a78511026a))) (q (q (w 0x161c0208c170a32 0x5400f82d30b0a 0x1c0c00f8bc30a2a 0x77c07d4041891e) (w 0x2b625b8bcf0153 0xda062c9870e85 0x1d3c5a786a71a26 0x152414b40c780da)) (q (w 0x146406240d983c6 0x15ba062c01f025e 0x2712073c5151472 0xf5c12e84ef08c2) (w 0x1d9403783390eee 0x1c0c362876b003e 0x3ae247848b1832 0x33c034803b0285))))) (q (q (q (q (w 0xd40c981990012 0x15544b182f501c6 0x12dc0448b0a806b 0x37c5c3848b091a) (w 0x10407581bb176e 0x22600f85850a9e 0x26c4034804f0a1d 0x21ea027c101032a)) (q (w 0x13c26e83a10966 0x145428c82ff0ee6 0x1da405287710d4a 0x12345db80df0112) (w 0xd424585110ed6 0x3ac0dd85870b0a 0x13e00f848f0082 0x2d40ca8aeb0071))) (q (q (w 0xec026836f06ee 0x161401a854f009e 0x6ec247801f0b0e 0x1d3201ac04101d6) (w 0x265438187710156 0xdc5e780a30966 0x2d402b823d04a2 0x4d40568379017a)) (q (w 0x11c428c80670776 0x122c3b5801f091a 0xec02081bb091e 0x2cc43b8403981d6) (w 0x2e7c3b9404f91e6 0x19cc3b280a50ee2 0x28e41c98511009e 0x1dac00f804d07ca)))) (q (q (q (w 0x4d404080eb0916 0x1c441ad804880cf 0x19c38087170e26 0x2e44496803701ce) (w 0xabc0fc82010246 0x52c07480d30536 0x153c071814307fa 0xe402689d905e6)) (q (w 0x6ec00f848d0076 0x122c3b5804101d6 0x17dc3b84039891e 0x13c3398765014a) (w 0x1dac35280730742 0x1d32024c7030ee6 0x17c407480fd04ea 0x1dcc352876b0eca))) (q (q (w 0x122c09a80490e06 0x2762024c0eb091e 0x7c25889850a36 0x10602080eb0376) (w 0x12402083b901cd 0x5401a82c90072 0x31400a403580de 0x2d425683468073)) (q (w 0x31a01fc3c1007e 0x39c00a4041947e 0x9c18a404988e2 0x137c10084d6809f) (w 0x714389406783c6 0x267c10685211a1e 0x18345ec87f7102e 0xabc16e862b0c12)))))) (q (q (q (q (q (w 0x1492044c0e90536 0x2ae3fb87f31a1e 0x353456984290c71 0x1f2c39582a900a2) (w 0x1f743db87130f32 0x182416e82df185a 0x7440ed85210156 0x13c03380890526)) (q (w 0x123c130884501d2 0xbc409a848b091a 0x30c163408986ae 0x2de400588750462) (w 0xdc0df89090066 0x16c41268c2d196e 0xe416e82df0382 0x12416882c9002a))) (q (q (w 0xce01a81f103ea 0x21d40368a31058d 0x77443f8957041a 0x32c0d040ad83e2) (w 0x2ac04080b581fa 0x1fcc29280ad0a42 0x74401986090fee 0x22400782f1026a)) (q (w 0x123c00f85810a8e 0xe400a82c905a2 0x124246848b006a 0x3c05a8d0e815b) (w 0x30b40e040b58102 0x2f9438840c385ba 0x2d438b871309d6 0x182430687f7102e)))) (q (q (q (w 0x94404f40c58186 0x83429c82350352 0x31401b8853072e 0x22409a848d015a) (w 0x7c02485810a8e 0x5416482d1091e 0x2b624580350072 0x18243fb80b50039)) (q (w 0x2b407c85210186 0x151c17881350112 0xb4400f80490b02 0xe400a82c9006a) (w 0x682044c48f0916 0x10638286890082 0x2d3c612845f0b69 0x19c29080e916c2))) (q (q (w 0x9840278083108a 0x1c14245877f091a 0x117c060404f891e 0x27bc24e4067870a) (w 0xf8c01b40ad85f2 0x19c063c06d169e 0x225c027874f015a 0x3fc37380410b8a)) (q (w 0x1234044877f0e0a 0xd416880150916 0xbc40248135091e 0x25ec49740898a32) (w 0x7d40a581bf0156 0x47c15784df03a2 0x267c5c3831907de 0xdc074840d01a6))))) (q (q (q (q (w 0x211462184b70a02 0x123c13089e30106 0x2ae09a848b091a 0x1c4c00e8b9f0e21) (w 0x1fdc48980b50e2e 0x30e06186090c1e 0x1b8a065c35b0c79 0x1c5a073cafb1476)) (q (w 0x1fcc07387130196 0xcc2c840cb8fee 0x1b4065860905be 0x83408b83e30966) (w 0x1444061803701f2 0x2ac0078135091a 0xb4424780490af6 0xd401c80150592))) (q (q (w 0x120435a40338916 0x9a4100803f01e6 0x235c4ca8bed004e 0xb1c01b8207018a) (w 0x1418c806b1586 0x123409a848f0916 0x1824414815a8157 0xa6c10082dd007e)) (q (w 0x25ea073c48f091a 0x7440fb843b007e 0x28c10380e709be 0x47c315825f00d6) (w 0x12340418845006e 0x32a01fc48f0916 0xdc30483e300da 0x3c2d880c505ba)))) (q (q (q (w 0xc6c09a848f007e 0xfe246848b0156 0x8341f1809f0351 0xabc2e588f080d7) (w 0xdc4bd80c5165e 0x14e401f804d00d6 0xbdc43684b3096e 0xcc2c08a390a8e)) (q (w 0x5401c848b091a 0xd400f82d10592 0x2240248135091e 0xbe4279849c8067) (w 0x1b1c076841e807f 0xfc50e86a7009a 0xbdc02085c3116e 0x122c00f877f091a))) (q (q (w 0x1b9c247870501fe 0x1d3a026c03505a2 0x171444b804f00ce 0x1c14245877f0082) (w 0x2b4247848d018e 0x3fc373804d05e6 0xcc382878b0f0e 0xb4402481350112)) (q (w 0xd4245848d091e 0x271a019c0150072 0x1b1a024cbeb0a02 0xe4c353867907ca) (w 0xe141c183cd16f6 0x1243a780fd1402 0x1dfc003800d170e 0x1e0c24787050916))))))))) (q (q (q (q (q (q (q (q (w 0xc74246877d0e42 0x164422400d85ee 0x225c033874f04c2 0x1b9c0a980410b8a) (w 0xbdc01f800d04ee 0x145428c80c70f0e 0x16142a785470b0e 0x123c38280350066)) (q (w 0x1dfc00a848d0efa 0xe43c5848b003e 0x65c09b89f6801b 0x1c4c38889590536) (w 0x12a00ec717003a 0x7540e3403f84c2 0xb6412287dd0eba 0x17142f3822b045e))) (q (q (w 0xfc00780c3016a 0x123c245801d0102 0x1184060403f826a 0x1cac0e0875d04de) (w 0x10617f80810f96 0x189426e80fd0ec1 0x204020824510c2 0x135401482768083)) (q (w 0x189426d8055104a 0x1d72014c24510c2 0xa43ee81c1038e 0x123c04081710082) (w 0x74245800f026a 0x83401b803f0a02 0x3428a82070422 0x14442c28547091e)))) (q (q (q (w 0xe400a80330b0e 0x27da00ec01f006a 0xfc00e8261027a 0x8441068501006e) (w 0x144401c848b040e 0xd400a85850a8e 0xcc2c38515001a 0x14e42a8400d803e)) (q (w 0xd4246800d0582 0x5400f80330b0a 0x1af415586e6801b 0x7e23185b4803b) (w 0x52014c8751585 0xe8406d40338032 0x1a9c3c387850e9e 0x2b745d582f6806b))) (q (q (w 0xfe246817c8073 0x2641cd4041806e 0x1d9400580410093 0x1a6409886ae8083) (w 0x52025c6ad0d3a 0x7b4187804d96be 0xb442168718809f 0x189c05740558592)) (q (w 0x14c44bd82cb0096 0x285c01b82070a02 0x53402a81668097 0x3a4025899f17d6) (w 0x9840ac8005108a 0x6c24481f9000e 0x1234024804f17da 0x140038041092a))))) (q (q (q (q (w 0x12600a8bed0402 0x5e40c181f90171 0x14144cf8beb02ce 0x23400380050722) (w 0x9e24a802717da 0x12e3e38a370f85 0x33438981310f6d 0x128c329861310ca)) (q (w 0xe4c1db81850096 0xa6c0ac8a17004e 0x98424a848d0036 0x14003804117da) (w 0x13c00a80370092 0x9c0f38be8804f 0x2fb400a40278092 0x12624480268083))) (q (q (w 0x27a2025c49100de 0x6a027c6110726 0xa6c15586c510ba 0x2841094055814a) (w 0x1de428a85070a16 0x5400280190092 0x1ac1c3866480d7 0x5400c80490ef2)) (q (w 0x137439a877080d7 0x294035877309b6 0x10ac4fc88648113 0x8f462d408d8556) (w 0x184c43282e1006e 0x1dac21285650d1e 0x123400c80550eda 0x1dcc05287650112)))) (q (q (q (w 0x9a02ac06b002a 0x9e02580550922 0x56402ac0d3144d 0x10ca035c261138e) (w 0x4c438b4089819e 0x1eec3e386d90157 0x744e186ce815b 0x2b445680b70556)) (q (w 0x151c66a854b142e 0x2be37f8a3c803b 0x137c12281d10875 0x2b40c482b10fbe) (w 0x134c35d86db015e 0xfc00e84390e32 0xb241038501006e 0x267c56180e9020a))) (q (q (w 0x151c0448a2713ee 0x123424a80271886 0x2400c806b04c2 0x20c1a7401d80aa) (w 0x54013801d144e 0x2c1318844803b 0x2d8a01fc015004e 0x2343b884db03c6)) (q (w 0x1dac3628a170846 0x1bc24680190036 0x743b280a5002a 0x4c43624055806e) (w 0x1254381801b0107 0x643b5848d0eda 0x2545154089802a 0xfe00e803f0112)))))) (q (q (q (q (q (w 0x8f40e88b031739 0xb3411b823b0966 0x23626e8095041e 0x20e00581050105) (w 0xfc0138511011a 0x643b58703014a 0x12343b68089002a 0x1db2046c01d092a)) (q (w 0x2aea041c76b0106 0x23404180ad86a6 0x5400c803f004e 0x125424680890e06) (w 0x2842a24083803a 0x2b40058b0901a6 0x22404187730a2a 0x1de401f80270ee2))) (q (q (w 0xf1a013c01d002a 0xc141c7403f896e 0xfc3b9805503b6 0x5400e8027096e) (w 0x9e04a85a4803b 0xfe0f6897f052d 0x15d202ac2a710c9 0x2cca041c4f7127a)) (q (w 0xb445f540899092 0x28621583f6811b 0xf32056c54d171d 0x1cc3d640898112) (w 0xf9c38840af8d72 0x1afc38087130e2e 0x1b54078875c816f 0x30e17f84428173)))) (q (q (q (w 0xe22062c8890029 0xe3447440c780e6 0x150c3f2896b0af6 0x35406b8af7002a) (w 0x32c52e80148197 0x25ac12480990016 0xe840e986708197 0x94c35c878b0fba)) (q (w 0x8d40428057047a 0xb2406587ad0476 0x23142cd4057858a 0x3f400c87ba810b) (w 0xb1c12d87ad010a 0x7443b084bb0e2e 0x267c0f889090d72 0x255a02bc0cb00ae))) (q (q (w 0x2a62010c2350042 0x2bc35c81a10742 0x182411987f711e6 0x8f412982df0fba) (w 0xb2406587ad0042 0x863c582c50e2e 0x21d4010809712d5 0x8600a82c700ae)) (q (w 0x1eec44b82ff00cd 0x1d840d080190b8a 0xe9403687d70972 0x1eb412883e315ea) (w 0x1c5c0a6820d0196 0x2165b1801480af 0x542010c20d0041 0x130a057c0210576))))) (q (q (q (q (w 0x1f743c58a4b077e 0x843d6814d015e 0x83406586b90e2e 0x35400580970116) (w 0x1e2a045c02100a6 0x27c535823d065e 0x534065806d0e2e 0x22c16082c90042)) (q (w 0x25c5ad408b841a 0x22c02b8b7e815f 0x2bc10680cb00a6 0x343c640218042) (w 0x6400e849680af 0x1d0c3c6408b80ae 0x1e0420d84250f16 0x270400c877f00ae))) (q (q (w 0x15c3c0808b0e9e 0x643bf86e70e0a 0x22e12a818c80af 0x1332057c00d0e31) (w 0x3a40e8819f1022 0x32e130829509be 0x190c15182a10869 0xdc001832501c2)) (q (w 0x20403c807f06fe 0x19c22f83d507a6 0x22dc44b8609080e 0x170c2e287f70ef2) (w 0x54c07e86890ffa 0x1e7c37d8763178a 0x123424c80570e62 0x6400780af001a)))) (q (q (q (w 0xe246800d0f5e 0x305a033c00d0275 0x2bc006814d19c6 0xb2421340798006) (w 0xdc513808100b2 0x12cc065829b170a 0x2bc671806b0632 0x12345e287d900ce)) (q (w 0x3400180790f7a 0xe00687790032 0x3400c806b0ef1 0x1de203cc003096e) (w 0x33e4115407f801a 0x1d42e282070bce 0x4d41c08081016a 0xdc25b800d0032))) (q (q (w 0x60203ac48d01f2 0x2d8c0d980b583e2 0x6403f807509da 0xc03c84b7091a) (w 0x264a001c057015e 0x14a43ec4019815a 0x16c58b40758062 0x5202dc4ab091a)) (q (w 0x12ac50d40798a9a 0x14e437940ad83fa 0x342ab81f70526 0xdbc15980c900b6) (w 0x12341ec833d0796 0x1d2064c05b1332 0x48c5c88037165e 0x80c0a5814901be))))))) (q (q (q (q (q (q (w 0x342468aff0006 0x12bc0568393091e 0x15d44cc813509b6 0x122c064800f0956) (w 0xad42558a3300b6 0x1d600c801480b7 0x6202dc4ab00b6 0x12ac4c940198956)) (q (w 0x1a400480e4815b 0x32653a8371182a 0xdc10380e70069 0x1a44298a5d026a) (w 0x57c18d8b6f05ee 0x12340038009013e 0x2d8c247800303f2 0xd6245800f03e6))) (q (q (w 0xaf428589991231 0x342468aa715f2 0x55204fc4af094e 0x34108816116de) (w 0xd4072809e8197 0xb5406582c90e36 0x34253805b0192 0x7e424784af0006)) (q (w 0x2b42a685690032 0x1dc2f440358956 0xdc0ad8b2f06ce 0x4d428588e9040e) (w 0x2a9c01a83b906de 0x32416482d50196 0xc5b1800f0646 0x15a40f981f90e36)))) (q (q (q (w 0x122c24680ad0a9a 0x129c1c9848f001a 0x6402d84ab095e 0xc00a4019802a) (w 0x15cc03c8998806b 0x22203bc0190956 0x23a417f80730fce 0x1c643ef87d90d76)) (q (w 0x123424783cb06ca 0x13c409a84db17ea 0x3c00680771232 0x642ba81f709be) (w 0x1de24580150956 0xb5203ac4ab00e9 0xc03a80c900ee 0x642b980150a9a))) (q (q (w 0x129c006848f00b6 0x1aea00cc4af0956 0x3f43b1405b801a 0xbfc5988a0100eb) (w 0x226500838280ef 0x3400a89ef0fb1 0x1cc03b808905f2 0xe4c245800f00b6)) (q (w 0x122c0078075001a 0x123c0068719001a 0xfe44c5405b80ce 0x64431f868f02ae) (w 0x1d6155801504c2 0x2c4508695133d 0x38c09f810f020a 0x12bc25584a71332))))) (q (q (q (q (w 0x16c03f848f0006 0x15645c38c428007 0x2c5c0068a27020a 0x1fc00c848d0006) (w 0x1a62001c01500b6 0x122c35686b900ea 0x12dc5e2808880ef 0x1b6c03587bd01da)) (q (w 0x1fc03b8073002a 0x6402d80670f1a 0x1234006848b0726 0x3424787190006) (w 0x16e24780ae8007 0xf14006848d02c9 0x122c3de40678006 0x2f144f24077801a))) (q (q (w 0x2263ec87bd0fca 0x1344036823d1a01 0x2f245e28b310a56 0x1fcc44c86730f7a) (w 0x12dc3ec80890cc2 0x12cc00a87790fbe 0xf1409a805b00ce 0x12341c980190006)) (q (w 0x52001c00d0916 0x3c4365401991de 0x5202dc35d0756 0x14fc00a40678a82) (w 0x2b625b8014813f 0x52057c8750029 0x152c00a40c98a72 0x33613180148197)))) (q (q (q (w 0x52067c99d0029 0x209400a40d3951e 0x36e527801481ab 0x52009c0130029) (w 0x185c00a40e39522 0x3ae56a801481cf 0x52079cb2b0029 0x2f7c00a40f595e2)) (q (w 0x3ee5aa801481f3 0x5207fc92d0029 0x303c00a410597c2 0x4266428014820f) (w 0x52086c1590029 0x2b1400a410f992e 0x44e5d780148223 0x5208dc30d0029))) (q (q (w 0x1f400a406580ca 0x4761d3801480fb 0x5208fc3f50029 0x267c00a412387d6) (w 0x4ce58f8014825f 0x5209bca270029 0x9a400a405980b2 0x36606c80148273)) (q (w 0x5209dc7430029 0xe400a408d811a 0xa601480148073 0x52035c06b0029) (w 0x15c00a4115822a 0x1d3415180a4802b 0x24c107896a80af 0x4fe1ce89fc827b)))))) (q (q (q (q (q (w 0x34aa0a0c00d0ec5 0x1c020a1cc2d048a 0xed43f24147892a 0x1e3459c86da8293) (w 0x87c0a5c7630fb2 0x3de07b858c829f 0x5463c880fd0715 0xf8c05881310d91)) (q (w 0xb8c060806d0ece 0x2c6248879105ce 0x66c0a9c033092d 0x1e7a058c7930162) (w 0x2c60588155801a 0xc0a0abcc9b0f3d 0xb84658823d0592 0x125438341598546))) (q (q (w 0x2d404240b18162 0x2b405884ed0366 0x214c3b340b18066 0xb8c06080b580da) (w 0x309c060c1d105ce 0x3f41c5863f0bfa 0x56e3c884950e0e 0xe4c26d84830d51)) (q (w 0xe141bf84c700e6 0xe2c31d88971082 0xba417282e301fa 0x1ce05887970f22) (w 0xe1426681d10169 0xb8c31d88971082 0x1e7205ac2e905ca 0x123c3c984250136)))) (q (q (q (w 0xb8c17380b50802 0x5965ba879e8137 0x59411e82e10ef5 0x184c4c184c709b6) (w 0xe4c1bf86330c5a 0x1e3c03987070136 0xb94171879102b6 0xcc058879705d2)) (q (w 0x8840ac879c80e7 0x1e7c3bd861318c2 0xb8c17484cd0cc6 0x1e5c039873903aa) (w 0x1fc41bf409b8162 0x2264172809b0f1e 0x754266879f0cc2 0x1cc39c82e305d2))) (q (q (w 0x1aa204dc0b10f2e 0x1dec3c782430502 0x8f464d839306fe 0x145404d82070452) (w 0x19842d188990f3e 0x1ce40ea84cd0cc6 0xba417282e300e6 0x1aa2039c0b10f2e)) (q (w 0x1454140877b0486 0x168c42a879f047a 0xb8c0ea84cd0cc6 0x26e058879705d2) (w 0x56e1068c6118f9 0x13d417b80790ae5 0x1e7436485db02b6 0x31843bd82a30542))))) (q (q (q (q (w 0x26c39c820d02b7 0x1b2204dc0730536 0xa8c150879d18fa 0xa6c29785170ef6) (w 0x94c232416580e6 0xcc1c54167841a 0x18b44c184cd0506 0x59c0b2839306fe)) (q (w 0xba417282e3016a 0x2d6058879700e6 0xdfc11e839302ad 0x19842d1889910aa) (w 0x1ce40ea84cd0cc6 0xb8c04d878f016a 0x2c43cb82e905ca 0x55e151877a8137))) (q (q (w 0xd7436482a10ef5 0x22641728c250e0e 0x1ce40ea84cd0cc2 0x2c43cb82e305d2) (w 0x55e0ab879c8163 0xa843ce8c7f0d91 0x318414d877b0546 0x2c404d82070f1e)) (q (w 0x56c3c740b180e6 0x26c10380b1016a 0x55c03780730536 0xb8c4a1407380e6) (w 0x12443c7409b85d2 0xb941718c2502a2 0x1e7a058c8bd11e6 0x2aba05ac27f021e)))) (q (q (q (w 0xb8416f829d042e 0x198c30985a310aa 0x1e5405a87970136 0x1dec12280010e46) (w 0x639c80730f32 0xb6c42a82c902d9 0x198c30985a30bfa 0xba417181d513ca)) (q (w 0xa8c0398799048a 0x1c1c10880448137 0x6407182b90b12 0x1444033879f0162) (w 0x1e642b085270a8e 0x116056879d00e6 0x2d34033857b0581 0xa14103825b0032))) (q (q (w 0x136c04281d10316 0x5ac40b8913008a 0x1824306860f1052 0x26c3cb80ad05c2) (w 0x914000879d0546 0x1ce403987990ef6 0x30426640018ece 0x1c1c0a8863b1082)) (q (w 0xb8c2488791092a 0x1163cb800105d2 0x26e0a8848f0e0d 0x1dec272828301c1) (w 0x1c1c000885300da 0xb943f586330c26 0x74417180730f32 0x1fac3168983099a)))))))) (q (q (q (q (w 0xb8c249848b0f26 0x1e643cb82e905ca 0x1d9c022878f00e6 0x1fac04d87928163) (w 0xb9417188991406 0x1143c780730f32 0x58c01440738162 0x2d604b809b8016)) (q (w 0x22dc0a88707027a 0x214c03683850c5a 0x1143c7800105ca 0x13340e880b10ece) (w 0xb8c17480730cc2 0x2b417540458f2e 0x114000876700db 0x87441e88448003))) (q (q (w 0x1d9c08c8497008b 0x5540008751003a 0x228416b40018066 0xb8426581a280e7) (w 0x352058c613109a 0x34a026c04d03ee 0x241ee800d0b6e 0xbdc183830906aa)) (q (w 0x2b41b480390222 0xcc18a40c1809a 0xda400c848d01ba 0x2b406082f3009a) (w 0x102c5d94019801a 0x35618384468183 0x34c245856701fd 0x13405680c1013e)))) (q (q (q (w 0x2b42db409f801a 0x3ea04fc09f0183 0xbc404f80d30c36 0x13405680d510da) (w 0x64071805d001a 0xbd4246886c80bb 0x3fa02ec0ad00ba 0x1234179803309da)) (q (w 0x140c00682f501ea 0x2eca06ac01900ba 0x13404f80d30066 0x2dba04fc0d5001a) (w 0x2aa419b80f503e2 0x3402680ad05e2 0x35400c805d0a06 0x64246809e8033))) (q (w 0x13600e81528033 0x204044884f0cc5 0x261400681350fbe 0x140400680030e32) (w 0x64019806b0966 0x122400e814d009a 0x17610680370016 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,1843409),(6,2072801),(7,14362787926),(8,1585320400987488281),(9,115462144114734),(10,10604478528),(11,6936818038314202529935),(12,1892577),(13,15033811097),(14,1695927),(15,26297162180454729956638734),(16,1116995523670302840),(18,86445095576586153734905878),(19,113812004266123),(20,842269347921608838),(21,59848285179034902077702279),(22,103366643867818),(23,36574175471427284128686105),(24,1135033562148757543),(25,215),(26,15100788892),(27,1425454),(28,15503925452),(30,103366643671179),(31,1040455771018674311),(32,102816686727303),(33,1085492318726127791),(34,102816619577503),(35,85768417288256),(36,963884132261617799),(37,136903090692231),(38,15033884830),(39,176485642805336),(40,8855473096552094556231),(42,34155733468823776118898735),(43,102266795728953),(44,846779546565009542),(45,7600842272119907082263),(46,56524034345517299715424394),(47,1121528813937164464),(48,846779546565058694),(50,134155586715830),(51,16376414386),(54,15503679663),(55,2039994),(56,1139532215182926010),(57,1135011022496817286),(58,56524034120298279643373593),(59,1843286),(60,16712114389),(61,1080977166776803392),(62,1040449175492681862),(63,1843386),(65,136905372664016),(66,15571148966),(67,136905574113463),(68,886441239605589004601581772898),(69,132504909897873),(70,1139513522344247453),(77,842269348257153158),(78,34155954870290006558785615),(80,12618117929805699014681),(82,1523832),(83,36574175493948582075613232),(84,1040455773099507887),(85,9150296695278270079001),(86,1892579),(87,102816350814342),(88,130872677081342682534764566),(90,842269348257194122),(91,5030631862444421202007187568058398),(92,8855256894083166822423),(95,1544801198480482329),(96,16711999704),(97,31133418919791602167889937),(98,139104932741298),(99,100949475365900790123454481),(100,16443531443),(101,16980582645),(102,12282388627),(103,102816619479190),(108,134705678049430),(109,101167351980179),(110,9298226493270062104711),(115,76473745632146674247368891),(117,15168381141),(119,16376283314),(121,16712106210),(123,16175087821),(124,1135043460707344567),(125,138555109949618),(128,1017915780971585682),(129,716158662683549838),(130,102816686727345),(131,139104932921528),(132,139104932823228),(134,124259176693906),(137,16711999663),(138,100616455315603),(139,124258639896751),(140,12550856883),(141,842274297670156426),(142,1139544860506161323),(143,139104932528295),(144,3579064711049407315990),(145,16980582577),(147,136351925583929),(148,9150666047630171045977),(151,102816619511962),(152,53332152672281),(153,1139547610090750164),(154,16107970638),(155,12550856854),(156,102816619290759),(157,16980582616),(158,11745353867),(159,4169401058206027432006),(160,15100985398),(161,4169450606597081890863),(163,113811667730462),(164,1135043460573347929),(165,76170812957734242686984214),(167,76171182108804998645538838),(169,15034073246),(172,11807055750379109621815),(180,76170444040871572367687828),(181,3383607),(187,139104396001486),(206,3209985700644520189978),(210,10551893420373029634070),(230,2900067),(245,75263639076759851607670918),(270,102816283877515),(271,138554571628591),(274,616564265157791339876579729574),(303,842273747041968275),(351,5030631862445970836599073125040158),(374,139104395927756),(401,963870386419859479),(410,1135039062660833455),(424,7564079388915934544008),(430,11678245017),(431,12550791183),(432,100617059246230),(438,11806758476523107786808),(465,2454451366717455073229086317027350),(468,1117015867253014617),(471,132505379938511),(472,623991300930593791669250949208),(497,12550791310),(509,12618009843414642122777),(532,122408203798455938494070850),(541,2398346971951317467174),(543,23878351220449002249248790),(570,123709890822301),(579,102816686727334),(590,1035945575864393792),(602,96218408804491),(605,102816082550923),(624,164713781428663573040849641862955673337890),(625,4464634536726975143992),(657,2398346971400487747601),(723,11437787536557365993494),(728,136351656902713),(732,3547417),(733,2066283061724846440470),(762,1589801458478759958),(766,3547447),(768,2066283055127776673814),(769,136905574195408),(777,3547457),(792,4868332964280395761704454691864623),(802,1121528813937500377),(818,16980517072),(820,1441218405574606873),(831,819738700904136727),(833,1896081970556502072),(845,121509793718447),(879,8855473083357954695207),(888,1139543210903273660),(892,1139547609419595854),(1017,3383655),(1019,3383583),(1022,3247018808627060531226),(1024,9150621011627119288416),(1035,3449209),(1037,12618009843415447429145),(1040,299616552525258935523852427281),(1051,3088695),(1053,3088743),(1054,100615985488010),(1056,3481959),(1065,102816082608270),(1074,1441214007528063023),(1076,1734183115005848895502),(1078,129757540368588),(1095,1139513522008596634),(1096,3514721),(1099,3481935),(1102,3449143),(1104,102814874558598),(1113,2810167),(1115,3449175),(1118,3383639),(1128,3514655),(1129,1117015865104793657),(1132,136903694680231),(1136,9334989363281035919438),(1139,102816149790886),(1140,129755929600175),(1158,206716307021912),(1161,3481969),(1195,102816149790862),(1202,34154552728568326877552662),(1205,11745443982),(1217,3449191),(1218,16175169744),(1221,13872496542762007986201),(1225,16712106200),(1232,139104060383445),(1234,8486186851289478258712),(1236,116561923940489),(1241,1585320401323089945),(1243,1585333595798208599),(1249,436897544447172630),(1255,9335169526510806311126),(1258,3579064714900986707990),(1261,3579060207452397428761),(1266,13208413754460270772294),(1278,3579064711052628934726),(1279,1540278906014359574),(1280,12359710381037968343054),(1281,3514711),(1289,111225344855148633803726895),(1291,1117015867252736089),(1295,4169450606599229603919),(1296,1288077325875011610),(1298,35364769950886800243834932),(1309,1288077325875011598),(1316,72846488431799447537066040),(1329,1139544860908806301),(1340,11437373169657520111641),(1363,114912791191690),(1372,6973711533054597242934),(1374,1116992773347090489),(1380,4464548965583463874585),(1410,571996609764109550677930729494),(1435,12617969311018801094687),(1437,1585329197751664719),(1458,12416573610),(1468,53198639723788536736989320),(1472,124258371461295),(1474,12550873263),(1488,134705611301043),(1492,139104395665583),(1506,1135033563759697991),(1507,1008925627905581208),(1515,103366643810479),(1523,1085463728873529489),(1527,18777373889419200718953653516160606242),(1531,3210026235790281293849),(1552,1085495067438088337),(1565,2398328957001978265617),(1591,1693488165703065656),(1604,36574175471427284128694297),(1616,1139543212715114672),(1640,1121524412534620214),(1644,102816149790735),(1657,108202661326189092844003375),(1658,136905372401809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084689 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1aec0748c3b0f19 0x2cc14d80cf006e 0x7841f181f903fe 0x1c6445081390082) (w 0xb404681790306 0x5740b0815f00ba 0x1e34150843e805b 0x1ae278808480bb)) (q (w 0x13dc00186450105 0x12c427d8474811b 0x123c01a844b0aea 0x18c051409f856a) (w 0xd1c05d80bd0046 0x11e423a89a909f6 0x123c4c984b100f2 0x2a011c48d0006))) (q (q (w 0x25ac08181dd041e 0xdd40c740638472 0x1ba051c2d502d2 0x1134189802b0136) (w 0x7ec0fe84b50aea 0x125415a803303e2 0x255a015c01b0226 0x18c5bc409b816a)) (q (w 0x2ce01d808f036e 0xac09e809b00dd 0xf8c037402b8036 0x1cc014409b8036) (w 0x25404c806f17ae 0x6c01581530136 0x160c03885808137 0x8d447381330a02)))) (q (q (q (w 0x32c08f8445089a 0xcc15a809b0276 0x1cc16040718036 0x26404a80c90052) (w 0x1bc1f1820d066a 0x94c0fe81230ae2 0x6c015815300e2 0x6ec04f402b856a)) (q (w 0xac2478003006a 0x3a414b83228057 0x78c11284d680e3 0x5a2039c4f10562) (w 0x4645d080e50202 0x340158293019a 0x7c424780350032 0x110425284ad0ae2))) (q (q (w 0x2560fc81fd0aea 0xec40a58251006d 0x1c42ba841b012a 0x8f40f881f903fa) (w 0xcc246800d0056 0x8a038c48f0032 0x1aec1c281bd19b2 0x101c063841b08be)) (q (w 0x171445b8897080a 0x23401287df0b86 0x1ef43d78bc501da 0x1bc36d87190fb2) (w 0xcc246800d0056 0x1c424780350032 0x1b6c09887c88047 0xcc0758132804b))))) (q (q (q (q (w 0x11c2fa89b2806b 0x1e04363867f0e9e 0xa145fb89a480e3 0x23616e860902d6) (w 0x2343ab8ab9093d 0x1c416e86111122 0x3c009806f14c6 0x106c14d82b116ca)) (q (w 0x8c5e380cb0072 0x140417980330056 0x42416480351342 0xfa4062825b07e2) (w 0x2fdc66840718276 0x23626d81430daa 0x11c50f84950c61 0x2343c08787002a))) (q (q (w 0x1bc5318119001e 0x42416485110836 0x136c062825b07e2 0x47c11a8013020e) (w 0x2f1c176812300e2 0x32c019802b0046 0xfa401a89a10a02 0x2382009c2f30276)) (q (w 0x17e424a884119e6 0x2e409882890e26 0x1f0c3e986df0eba 0x96c06240158daa) (w 0x5ac201828707a2 0x33cc02d4047917a 0xc8c07884950da6 0x88c019800f008e)))) (q (q (q (w 0x51c3a9405b8fe6 0x1d5c3618a130262 0x1824307891300b6 0x1bc073851110ca) (w 0x128a02dc033001e 0x1c14324849500f6 0x19fc3a78131008e 0x5402d87810d8e)) (q (w 0x56019800f0966 0x5401b8b8500dd 0xd04083829b0562 0x48c00984510676) (w 0x2f1c01a82ed0072 0xac019813b0836 0x3c40a740138046 0x2e1401b86db0ec6))) (q (q (w 0xe4009800f00de 0xcc0158023178e 0xc453c8762802b 0x8d401b80358db6) (w 0xe400a85310a02 0xac0118bc701e6 0xa6c0098033001e 0x15ac0fc81f30402)) (q (w 0x2fbc3ef401582d6 0x4ac301832904f2 0x11ac2348393025a 0x128c07882dd05c2) (w 0x1f2436d878d093e 0xac00087310fa2 0x4c019800f0046 0x16cc32487630536)))))) (q (q (q (q (q (w 0x4c2b580150c12 0x2f1c01c40158836 0xe601580230066 0x1aec1ce8cf50fbd) (w 0x1ebc5e280c313b6 0x1f640988719092a 0x1f2436d80f10072 0xcc00780150ec6)) (q (w 0x106c00980230056 0x27422f813e802b 0x17c082806e8073 0x2f1401c87df09ee) (w 0x4c438c84950f5e 0x1f2400a82b10836 0x1f6401586db0046 0x11e00980330f7a))) (q (q (w 0x16e08c821d0235 0x12c14980d103d5 0x21c0f180d9092a 0x8c5e3804700e6) (w 0x5415880330056 0x11e06d805a802b 0xac446c848700dd 0x1ac5e2404b802a)) (q (w 0xe4c1d781f313b6 0x1e427b80830aea 0x3045e2405b9326 0x16c3ef839d13b6) (w 0x9438c84950f5e 0x3c3e486db0ec6 0x4c00a804b0066 0x282009c02b0046)))) (q (q (q (w 0x1f9436d8bc5017e 0x11ac2348a24802b 0x2b407d40238002 0x1de40578013002a) (w 0x88c1ae84930f7a 0x1e3b18009000e 0x2f1401a88b307f5 0x21b2004c27f024a)) (q (w 0xf407b800b01ba 0x2fdc4b282c90fbe 0x3c43bc810d04b6 0x2400380ad0f7a) (w 0x1ef40128719092a 0xa8413f81250932 0x1f942d380fa800f 0x1e003878c8013))) (q (q (w 0x1ef407880130011 0x74405a88528013 0xfec31d8841099a 0xdc24a813d178a) (w 0x1ef409880070e32 0x2c200ac7d90ef2 0x13340e8878d0542 0x9631f863b1082)) (q (w 0x9405080130fc9 0x965e287d901e2 0x943a5803100b9 0x123c24687190f5e) (w 0x2425980150f92 0xae3de80f104fe 0x1ebc0128cf30e95 0x123c24688410e32))))) (q (q (q (q (w 0x1f6401587c90bf2 0x1ef425980ad002a 0xe3408b40158066 0x692012cb8107c6) (w 0x1c643d78bc513fe 0x1f24247848d0032 0x280c012874b000e 0x5400485fb11a2)) (q (w 0x1de401987bd01e2 0xe1422f801e800f 0x19a004c0811402 0x744056808518de) (w 0x205c143828904b6 0x841f14015913a 0x3c21280a50026 0x2b4054401f8926))) (q (q (w 0x195c1ab84288043 0x425981cd10da 0x21b401d83508057 0x23c0db84950a0e) (w 0x1a6c2c081488063 0x1a142b0876d0a8e 0x1f1c40089e50fe6 0x22c09440358f82)) (q (w 0xee2478493006a 0xec1aa88e90ed9 0x2b409e87c105fe 0x1efc24a802b0062) (w 0x123c50b87c7001e 0x29c094402b8926 0x8dc5f382ff047a 0x12cc05685010f82)))) (q (q (q (w 0x23c24787c70926 0x943b640318a22 0x123c01580310077 0xea015c493001e) (w 0x8343b64031891e 0x2614094403b891e 0x124c5538355006a 0x142a01ac495091e)) (q (w 0x1f0417f80350076 0x9340534035891e 0x14440a485150252 0x4f43e082ff006a) (w 0x1abc01884b3015a 0x4c3e388d30056 0x3c247801f0f02 0x4c50b401f8926))) (q (q (w 0x123c00f835d0057 0x12543d7401f8926 0x12543d684950df2 0x106c00f87a3084a) (w 0x124c007848f092a 0xc61af8a3a803f 0x45201ac8370ac5 0x9c4011403b83d2)) (q (w 0x205c3248563093e 0x6742e187f7063e 0x3f451087fd0242 0x9c41938022807b) (w 0x19242b18565093e 0x16ec2e187f7102e 0x1382025c19f0242 0x41d1405b8002))))))) (q (q (q (q (q (q (w 0xb6016812e8003 0x47202ec03300f9 0xdec044405f8066 0x1ae09b877880cf) (w 0x1ac5e280e90011 0x743d780330f7a 0x1c63bc80f9015a 0x1de40388b85006d)) (q (w 0x87441e806a80e3 0x1de408c80710e32 0x30843d7406b8562 0x10ec434821f0102) (w 0xb5c35d802d040e 0x7c407481f70a46 0x1ac243829503a2 0xdc3c681190592))) (q (q (w 0x10402c8294805b 0xb403580598232 0xb7c11e8956805b 0x67c02987f70c12) (w 0x4bc12f814d0016 0x164074820d0592 0x1e3408c8041052a 0x11a016c06b005a)) (q (w 0x34016871900d6 0x94c031402d80fe 0x1b5402880a08083 0xe4c4488010808f) (w 0xae019802a80a3 0x14e00680070ec5 0x3436d802b005a 0x144308402b8056)))) (q (q (q (w 0x14628a81591492 0x13202cc2d100c1 0xcc3b58119008a 0x16002805c80c3) (w 0x17605282ab0ec9 0xfc01b803b0015 0x5dc3b9883d00aa 0x12543b480ad000a)) (q (w 0x16c22c89fc800b 0x2924259803b8726 0x32243b9851502ee 0x1dbc002877105fe) (w 0x1d9424a87690e3e 0x134052806100ba 0x112002c7790056 0x134002803f8232))) (q (q (w 0x194c3098668800b 0xecc37880110592 0xaac28a8a490726 0x1d401f870c8023) (w 0x1f1c01987b10eda 0x1c0a002c0050f02 0x14019800f0262 0x1dc400a864a808b)) (q (w 0x3c43b9802f1676 0x1da43bc874d00a2 0x2af40528045092a 0xcc002800f0056) (w 0xbe0568b04802b 0x8a00ac0150ec9 0x24344c5827d0652 0x1a14095812d093e))))) (q (q (q (q (w 0x18fc45e85b90c92 0x8e07883fb13aa 0x255a022c1310e01 0xafc01b809104a2) (w 0xbe40178131016e 0x1c05f801107f6 0x54c19180ab008a 0x54019800f0056)) (q (w 0x1f72008c005157a 0x940bb803700aa 0x19943ee40458f5a 0xbfc4ed80390726) (w 0x1f9402280ad0fae 0xcc00787610f5a 0xdc02a875c808b 0x16e3a9802502ee))) (q (q (w 0x1d7428a803b1491 0x2b43ad82ff1912 0x1d4c3b1805b0966 0xcc007871d0eb2) (w 0x17c1b680368077 0x13042a380010c26 0x138c02386530592 0x115401789b31592)) (q (w 0x8c40d805105f2 0xec07880bf000e 0x1140158033001e 0x540158011092a) (w 0x1c12000c005157a 0xcc002800f0262 0xbc24e40078002 0x3c4152802305f2)))) (q (q (q (w 0x1254019800f0e9e 0x14000878b000e 0x131434140018056 0x1c3451086010b86) (w 0x1f0417f87a3092a 0x100c17c8461005e 0x3c415280bf0142 0xac00087c70eae)) (q (w 0x60198005001e 0x123c03f80750e31 0x1f94029800d0f1a 0x60008077001a) (w 0xd2002c04900b1 0x96c02f82870a8e 0x12c0a6888f058a 0xb4400286c30b62))) (q (q (w 0xcc36c86d10d8a 0x401589c30d7a 0xc8a002c0010db6 0x1b3c24b8005003a) (w 0x1600086bf0066 0x4002800d0db5 0x1401f86c4800b 0x1b401b40078002)) (q (w 0x5dc36a80550d8a 0x123c367802b015a 0x1424a86cb0d8e 0x4600385b10002) (w 0x14540ac804f1491 0x1b4c17f80390daa 0x1b3436c802b0022 0x1b1c24786cf0066)))))) (q (q (q (q (w 0x1b0c00284950d96 0x1b6c00385b10002 0xa22000c0130002 0x162fe80b103a2) (w 0x194c59b8457136d 0x3f401e80050c7e 0x1dbc3bb81270752 0x6c3b6874d0eca)) (q (w 0x134019876b0002 0x82002c70300de 0x1254000801b0066 0x94c6504007800a) (w 0x6c3bc851505a6 0x273c0a240118002 0x24c0d8800b01be 0x94c5d48063012e))) (q (q (w 0x140da801b0066 0x28c03440158002 0x23c00580df031e 0xb5404b8093035e) (w 0x5400081b50082 0x14000801b0022 0x159441d89e48023 0x1dcc02b84dd05fe)) (q (w 0x1d9405287690ee2 0x6c0858360802b 0x2ca00ec0050002 0x208409e86a504a2) (w 0x1d9405287710ee6 0x1942a380010036 0x4400f80150966 0x1dac0028495000e)))) (q (q (q (w 0x1bc3b6801d0066 0x35c2bd80ee800b 0xa405788e905ae 0x2641c680170016) (w 0x54c013820d07c6 0x1e00280010036 0x2e25d80b507c5 0x400d8005000e)) (q (w 0x2644508028800f 0x1c0a9802707c6 0x2c000801b000a 0x600280010036) (w 0x64000400580fe 0x2e0168000800f 0x400182530085 0x4d403387de8007))) (q (q (w 0x12cc2e189830006 0x3c00680250062 0x400581410066 0xe0098007000a) (w 0x1ebc07e82ff0011 0x3c246800d0fb2 0xcc000800b0282 0x1c640018037000e)) (w 0x848f001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h45 h59 h61 h84 h95 h96 h97 h109 h117 h119 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have good : Claims4 f s2084689 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u84 (R u82 Z1011 82) 84),(R (R Z2191 u47 47) u59 59),Z3586⟩,⟨Z320,Z1343,(R Z2376 u109 109),Z3849⟩,⟨Z536,Z1766,(R u117 Z2733 117),Z3964⟩,⟨Z704,(R (R Z1982 u47 47) u55 55),(R (R Z3224 u125 125) u128 128),(R Z4070 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1095 18),Z2227,Z3641⟩,⟨Z351,Z1400,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3900⟩,⟨Z562,(R u34 Z1801 34),Z2875,(R Z3987 u96 96)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2021,Z3337,Z4103⟩⟩,⟨⟨(R u84 Z187 84),Z1186,Z2261,Z3726⟩,⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨Z612,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z4026⟩,⟨(R Z826 u96 96),Z2055,Z3462,Z4135⟩⟩,⟨⟨Z247,Z1274,(R u61 (R u45 Z2295 45) 61),Z3791⟩,⟨Z489,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2655,Z3943⟩,⟨Z652,(R u34 Z1923 34),(R (R Z3093 u59 59) u64 64),Z4048⟩,⟨(R u84 Z951 84),(R u34 Z2128 34),Z3524,(R Z4165 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1048 u29 29) u53 53),(R u111 Z2197 111),Z3614⟩,⟨Z331,(R (R Z1366 u31 31) u59 59),(R Z2380 u109 109),Z3861⟩,⟨Z543,Z1780,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3969⟩,⟨Z713,(R u111 Z1989 111),(R Z3228 u125 125),(R (R Z4076 u57 57) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1151 u31 31) u55 55),Z2231,Z3658⟩,⟨(R Z378 u16 16),Z1407,(R u111 Z2465 111),Z3904⟩,⟨Z585,(R u34 Z1812 34),(R (R Z2883 u55 55) u64 64),Z4005⟩,⟨(R u111 Z757 111),Z2029,Z3359,Z4110⟩⟩,⟨⟨(R u1 Z211 1),Z1196,Z2267,Z3758⟩,⟨(R u65 Z437 65),Z1500,(R (R Z2616 u55 55) u59 59),Z3926⟩,⟨Z616,Z1852,(R (R Z2990 u57 57) u62 62),Z4032⟩,⟨(R u18 (R u1 Z836 1) 18),Z2059,Z3467,(R Z4140 u62 62)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1285 u81 81) u90 90),(R u45 Z2330 45),Z3810⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z2678,Z3947⟩,⟨(R Z667 u109 109),(R u98 Z1937 98),Z3112,(R Z4053 u29 29)⟩,⟨Z961,(R u98 Z2145 98),Z3542,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u117 Z1069 117),(R u111 Z2203 111),Z3618⟩,⟨Z336,Z1381,(R u127 (R u111 Z2425 111) 127),Z3866⟩,⟨Z547,Z1792,Z2753,Z3975⟩,⟨Z719,(R Z2007 u119 119),Z3321,Z4081⟩⟩,⟨⟨Z172,Z1167,Z2242,Z3686⟩,⟨Z399,(R u84 Z1429 84),(R Z2487 u128 128),Z3910⟩,⟨Z594,Z1824,(R (R Z2907 u119 119) u128 128),(R Z4015 u62 62)⟩,⟨(R u111 Z768 111),Z2041,Z3424,Z4115⟩⟩,⟨⟨(R u65 Z227 65),(R u84 Z1214 84),Z2271,Z3763⟩,⟨(R u65 Z446 65),Z1536,Z2630,Z3932⟩,⟨Z620,(R u117 Z1888 117),Z3003,Z4036⟩,⟨Z917,Z2064,Z3493,(R Z4151 u62 62)⟩⟩,⟨⟨Z308,(R u18 Z1297 18),Z2344,Z3823⟩,⟨Z522,(R u98 Z1735 98),(R u84 Z2682 84),Z3953⟩,⟨Z671,(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128),(R Z4059 u29 29)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2154 98),Z3560,(R u84 (R u82 Z997 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1087 18),(R Z2220 u123 123),Z3633⟩,⟨Z345,(R (R Z1393 u95 95) u123 123),Z2435,Z3895⟩,⟨Z555,(R Z1796 u97 97),(R u117 Z2787 117),(R Z3980 u62 62)⟩,⟨Z723,Z2016,Z3327,Z4095⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1180 u95 95) u119 119),Z2253,Z3719⟩,⟨Z403,Z1478,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3916⟩,⟨Z598,(R u98 Z1829 98),Z2947,Z4020⟩,⟨Z814,Z2051,Z3439,(R Z4121 u57 57)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1232 u86 86) u96 96),(R u61 (R u45 Z2284 45) 61),Z3774⟩,⟨(R u65 Z452 65),Z1617,(R (R Z2646 u119 119) u123 123),Z3938⟩,⟨Z645,(R u34 Z1910 34),(R (R Z3017 u90 90) u114 114),Z4042⟩,⟨(R Z941 u20 20),Z2100,Z3505,(R Z4157 u62 62)⟩⟩,⟨⟨Z315,(R u18 Z1305 18),Z2370,Z3830⟩,⟨Z529,Z1746,(R u84 Z2692 84),Z3959⟩,⟨Z700,Z1955,Z3220,(R (R Z4064 u29 29) u62 62)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2161 98),Z3577,(R u84 (R u82 Z1007 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 (R u82 Z1012 82) 84),(R (R Z2193 u47 47) u59 59),Z3602⟩,⟨Z328,Z1349,(R Z2377 u109 109),Z3854⟩,⟨Z539,Z1769,(R u117 Z2736 117),(R Z3965 u29 29)⟩,⟨Z705,(R (R Z1983 u47 47) u55 55),(R (R Z3225 u125 125) u128 128),(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),Z1129,Z2228,Z3644⟩,⟨Z352,Z1401,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3901⟩,⟨Z564,(R u34 Z1802 34),Z2878,Z3989⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2025,Z3339,Z4105⟩⟩,⟨⟨Z194,Z1190,Z2262,Z3729⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),Z2594,Z3923⟩,⟨Z613,(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),Z4028⟩,⟨(R Z827 u96 96),Z2056,Z3463,Z4137⟩⟩,⟨⟨Z275,Z1277,(R u61 (R u45 Z2296 45) 61),Z3792⟩,⟨Z498,(R u34 (R u1 Z1663 1) 34),Z2664,Z3944⟩,⟨Z656,(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64),(R Z4049 u62 62)⟩,⟨(R u84 Z952 84),(R u34 Z2132 34),Z3536,(R (R Z4166 u57 57) u62 62)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1063,Z2198,Z3615⟩,⟨Z332,(R (R Z1367 u31 31) u59 59),(R u127 (R u111 Z2414 111) 127),Z3862⟩,⟨Z544,Z1781,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3970⟩,⟨Z715,(R u111 Z1995 111),Z3317,(R Z4077 u96 96)⟩⟩,⟨⟨Z139,(R (R Z1153 u31 31) u55 55),Z2233,Z3680⟩,⟨Z386,Z1413,(R u111 Z2466 111),Z3906⟩,⟨(R Z588 u16 16),(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),Z4009⟩,⟨(R u111 Z759 111),Z2031,Z3395,(R Z4111 u57 57)⟩⟩,⟨⟨(R u65 Z221 65),Z1197,Z2268,Z3760⟩,⟨(R u65 Z440 65),Z1512,(R (R Z2619 u55 55) u59 59),Z3928⟩,⟨Z617,(R u45 Z1854 45),Z2992,(R Z4033 u62 62)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2060,Z3488,Z4145⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1286 u81 81) u90 90),(R u45 Z2331 45),Z3813⟩,⟨Z518,(R u34 Z1721 34),Z2679,Z3949⟩,⟨(R Z668 u109 109),(R u98 Z1938 98),Z3113,(R Z4054 u29 29)⟩,⟨Z962,(R u98 Z2148 98),Z3543,Z962⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1070 u81 81) u86 86),(R u111 Z2207 111),Z3619⟩,⟨Z340,(R (R Z1389 u95 95) u123 123),(R u127 (R u111 Z2427 111) 127),Z3868⟩,⟨Z548,(R Z1793 u97 97),(R (R Z2778 u53 53) u62 62),Z3977⟩,⟨Z720,Z2011,Z3323,Z4085⟩⟩,⟨⟨(R u84 Z173 84),(R Z1176 u95 95),Z2247,Z3688⟩,⟨Z400,Z1430,Z2488,Z3912⟩,⟨Z595,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4017⟩,⟨(R Z771 u95 95),Z2043,Z3432,Z4116⟩⟩,⟨⟨(R u65 Z231 65),(R u84 Z1215 84),Z2275,Z3764⟩,⟨(R u65 Z447 65),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨(R u45 Z622 45),(R u117 Z1894 117),(R (R Z3013 u90 90) u114 114),Z4038⟩,⟨Z934,(R u45 Z2065 45),Z3495,Z4154⟩⟩,⟨⟨Z309,(R u18 Z1299 18),Z2367,Z3826⟩,⟨Z524,(R u98 Z1736 98),(R u84 Z2683 84),Z3955⟩,⟨Z681,(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),(R Z4061 u29 29)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2157 98),Z3561,(R u84 (R u82 Z998 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1089 18),Z2223,Z3635⟩,⟨Z346,Z1394,Z2446,Z3896⟩,⟨Z558,(R Z1798 u97 97),Z2793,Z3981⟩,⟨Z724,Z2017,Z3328,(R Z4097 u57 57)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1181 u95 95) u119 119),Z2257,Z3721⟩,⟨Z404,Z1479,(R u34 (R u18 Z2551 18) 34),(R Z3917 u62 62)⟩,⟨Z600,(R u98 Z1836 98),Z2948,Z4022⟩,⟨Z816,Z2052,Z3451,Z4122⟩⟩,⟨⟨(R u65 Z238 65),Z1235,(R u45 Z2285 45),Z3784⟩,⟨Z455,(R (R Z1628 u31 31) u64 64),Z2647,(R Z3939 u62 62)⟩,⟨Z646,(R u34 Z1916 34),Z3071,Z4044⟩,⟨(R u84 Z948 84),Z2106,Z3506,(R Z4162 u57 57)⟩⟩,⟨⟨Z316,(R u18 Z1306 18),Z2371,Z3831⟩,⟨Z530,Z1751,(R u84 Z2693 84),(R Z3960 u62 62)⟩,⟨Z701,Z1958,Z3221,(R Z4065 u96 96)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z2163 98),Z3578,(R u84 (R u82 Z1008 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1021 84),(R (R Z2195 u47 47) u59 59),Z3603⟩,⟨Z329,(R (R Z1363 u31 31) u59 59),(R Z2378 u109 109),Z3858⟩,⟨Z541,Z1770,(R u117 Z2745 117),(R Z3966 u96 96)⟩,⟨Z706,(R (R Z1984 u47 47) u55 55),(R (R Z3226 u125 125) u128 128),(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1135,Z2229,Z3645⟩,⟨Z353,Z1404,(R u111 Z2462 111),(R Z3902 u29 29)⟩,⟨Z565,(R u34 Z1810 34),(R (R Z2880 u55 55) u64 64),Z3993⟩,⟨(R (R Z750 u31 31) u47 47),Z2026,Z3341,Z4106⟩⟩,⟨⟨(R u1 Z199 1),Z1191,Z2265,Z3733⟩,⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),Z2604,(R Z3924 u29 29)⟩,⟨Z614,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z4030⟩,⟨(R Z828 u96 96),Z2057,Z3464,(R Z4138 u57 57)⟩⟩,⟨⟨Z282,Z1280,(R (R u45 Z2298 45) u47 47),Z3794⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1666 1) 34),(R Z2670 u20 20),(R Z3945 u29 29)⟩,⟨Z658,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64),(R (R Z4050 u29 29) u96 96)⟩,⟨(R u84 Z953 84),(R u34 Z2134 34),Z3539,(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨Z88,(R u117 Z1064 117),Z2200,Z3616⟩,⟨Z333,Z1370,(R u127 (R u111 Z2416 111) 127),Z3863⟩,⟨Z545,Z1782,(R (R u117 Z2751 117) u125 125),Z3972⟩,⟨Z716,(R u111 Z1999 111),Z3318,(R (R Z4078 u62 62) u96 96)⟩⟩,⟨⟨Z141,(R (R Z1154 u31 31) u55 55),Z2235,Z3683⟩,⟨Z393,(R Z1418 u20 20),(R u111 Z2468 111),Z3907⟩,⟨(R Z590 u16 16),(R u34 Z1814 34),Z2901,(R Z4011 u57 57)⟩,⟨(R u111 Z763 111),Z2033,Z3397,Z4112⟩⟩,⟨⟨(R u65 Z225 65),Z1202,Z2269,Z3761⟩,⟨(R u65 Z441 65),Z1514,(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨Z618,(R u45 Z1867 45),Z2994,(R Z4034 u29 29)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2061,Z3489,(R Z4147 u57 57)⟩⟩,⟨⟨Z300,(R u18 Z1290 18),(R u45 Z2333 45),Z3816⟩,⟨Z519,(R u34 Z1723 34),(R u84 Z2680 84),Z3950⟩,⟨(R Z669 u109 109),(R u98 Z1942 98),Z3117,(R Z4056 u29 29)⟩,⟨Z963,(R u98 Z2151 98),Z3545,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1077 18),(R u111 Z2209 111),Z3620⟩,⟨Z342,(R (R Z1390 u95 95) u123 123),(R u127 (R u111 Z2428 111) 127),Z3875⟩,⟨Z550,(R Z1794 u97 97),(R u117 Z2781 117),(R Z3978 u57 57)⟩,⟨Z721,Z2013,Z3324,Z4087⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1177 u95 95) u119 119),Z2249,Z3691⟩,⟨Z401,(R u84 Z1440 84),(R (R Z2513 u53 53) u57 57),Z3914⟩,⟨Z596,(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),(R Z4018 u29 29)⟩,⟨Z804,Z2044,Z3434,Z4118⟩⟩,⟨⟨(R u65 Z232 65),Z1218,(R u61 (R u45 Z2282 45) 61),Z3765⟩,⟨(R u65 Z449 65),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z2642 u119 119) u123 123),Z3936⟩,⟨(R u45 Z631 45),(R (R Z1900 u97 97) u109 109),(R (R Z3015 u90 90) u114 114),Z4039⟩,⟨Z935,(R u45 Z2077 45),Z3496,(R Z4155 u57 57)⟩⟩,⟨⟨Z310,(R u18 Z1302 18),Z2368,Z3828⟩,⟨Z525,(R u98 Z1739 98),Z2690,Z3957⟩,⟨(R Z694 u16 16),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),(R (R Z4062 u29 29) u57 57)⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2158 98),Z3572,(R u84 (R u82 Z999 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1093 18),Z2224,Z3637⟩,⟨Z348,Z1395,(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨Z559,Z1799,(R (R Z2805 u86 86) u114 114),Z3983⟩,⟨(R (R Z746 u16 16) u47 47),Z2019,Z3333,Z4099⟩⟩,⟨⟨Z185,Z1182,Z2258,Z3722⟩,⟨Z405,Z1481,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z601,(R u98 Z1837 98),Z2958,Z4023⟩,⟨Z818,Z2053,Z3452,(R Z4123 u62 62)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1260 u29 29) u57 57),(R u61 (R u45 Z2286 45) 61),Z3787⟩,⟨Z459,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2652,Z3940⟩,⟨Z647,(R u34 Z1917 34),Z3091,Z4046⟩,⟨(R u84 Z949 84),(R (R Z2112 u97 97) u109 109),Z3517,Z4163⟩⟩,⟨⟨Z317,(R u18 Z1308 18),Z2374,Z3832⟩,⟨Z531,Z1754,(R Z2694 u114 114),Z3961⟩,⟨Z702,Z1971,Z3222,(R Z4067 u96 96)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2166,Z3579,(R u84 (R u82 Z1009 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1023,(R (R Z2196 u47 47) u59 59),Z3613⟩,⟨Z330,(R (R Z1364 u31 31) u59 59),(R Z2379 u109 109),Z3860⟩,⟨Z542,Z1778,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3967⟩,⟨Z709,(R u111 Z1986 111),(R (R Z3227 u125 125) u128 128),(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1150 u31 31),Z2230,Z3651⟩,⟨(R Z377 u16 16),Z1406,(R u111 Z2463 111),(R Z3903 u96 96)⟩,⟨Z574,(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64),Z3995⟩,⟨(R u111 Z754 111),Z2028,Z3355,Z4108⟩⟩,⟨⟨(R u1 Z206 1),Z1192,Z2266,Z3756⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R Z3925 u96 96)⟩,⟨Z615,Z1850,Z2965,(R Z4031 u57 57)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2058,Z3465,Z4139⟩⟩,⟨⟨Z288,(R (R Z1282 u81 81) u90 90),Z2329,Z3799⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1668 1) 34),(R Z2673 u20 20),(R Z3946 u96 96)⟩,⟨(R Z666 u109 109),(R u98 Z1936 98),Z3111,(R Z4051 u29 29)⟩,⟨Z960,(R u34 Z2137 34),Z3540,Z960⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u117 Z1065 117),(R u111 Z2201 111),Z3617⟩,⟨Z334,Z1375,(R u127 (R u111 Z2418 111) 127),Z3864⟩,⟨Z546,Z1791,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3973⟩,⟨Z718,(R u111 Z2002 111),Z3319,Z4079⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R Z1155 u31 31) u55 55),Z2240,Z3684⟩,⟨Z395,(R u84 Z1428 84),(R u111 Z2470 111),Z3909⟩,⟨Z593,(R u34 Z1815 34),(R (R Z2906 u119 119) u128 128),Z4013⟩,⟨(R u111 Z765 111),Z2040,Z3399,(R Z4113 u62 62)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1208 u20 20),Z2270,Z3762⟩,⟨(R u65 Z443 65),(R (R Z1525 u29 29) u62 62),Z2623,Z3931⟩,⟨Z619,(R u117 Z1881 117),Z2997,(R Z4035 u96 96)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2062,Z3491,Z4149⟩⟩,⟨⟨Z305,(R u18 Z1293 18),Z2342,Z3817⟩,⟨Z521,(R u34 (R Z1729 u2 2) 34),Z2681,Z3952⟩,⟨(R Z670 u109 109),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),(R Z4057 u29 29)⟩,⟨(R Z969 u81 81),(R u98 Z2152 98),Z3559,(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R u111 Z2214 111),Z3632⟩,⟨Z343,(R (R Z1392 u95 95) u123 123),(R u111 (R Z2430 u109 109) 111),Z3881⟩,⟨Z554,(R Z1795 u97 97),(R u117 Z2782 117),Z3979⟩,⟨Z722,Z2014,Z3325,Z4091⟩⟩,⟨⟨Z176,(R (R Z1179 u95 95) u119 119),Z2252,Z3716⟩,⟨Z402,(R (R Z1443 u90 90) u96 96),(R u117 Z2525 117),(R Z3915 u57 57)⟩,⟨Z597,(R u98 Z1828 98),Z2946,(R Z4019 u96 96)⟩,⟨Z808,Z2047,Z3437,Z4120⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1227 84),(R u45 Z2283 45),Z3773⟩,⟨(R u65 Z450 65),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z2645 u119 119) u123 123),(R Z3937 u57 57)⟩,⟨(R u45 Z633 45),Z1905,(R (R Z3016 u90 90) u114 114),Z4041⟩,⟨(R Z938 u20 20),Z2093,Z3498,Z4156⟩⟩,⟨⟨Z314,(R u18 Z1303 18),Z2369,Z3829⟩,⟨Z528,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u84 Z2691 84),(R Z3958 u57 57)⟩,⟨(R Z695 u16 16),(R u98 Z1950 98),(R Z3123 u128 128),(R Z4063 u29 29)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z2160 98),Z3575,(R u84 (R u82 Z1000 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z2226,Z3639⟩,⟨Z350,Z1398,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3898⟩,⟨Z560,(R u34 Z1800 34),Z2859,(R Z3985 u29 29)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2020,Z3335,(R Z4101 u62 62)⟩⟩,⟨⟨(R u84 Z186 84),Z1184,Z2259,Z3724⟩,⟨(R u1 Z414 1),Z1490,(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨Z610,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z4025⟩,⟨Z821,Z2054,Z3460,Z4133⟩⟩,⟨⟨Z244,Z1273,(R u61 (R u45 Z2293 45) 61),Z3789⟩,⟨Z486,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2653,Z3941⟩,⟨Z650,(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),(R Z4047 u57 57)⟩,⟨(R u84 Z950 84),Z2117,Z3521,(R Z4164 u62 62)⟩⟩,⟨⟨Z318,Z1341,Z2375,Z3848⟩,⟨Z532,Z1763,(R u117 Z2732 117),Z3963⟩,⟨Z703,(R (R Z1979 u47 47) u55 55),Z3223,(R Z4068 u96 96)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2170,Z3582,(R u84 (R u82 Z1010 82) 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
