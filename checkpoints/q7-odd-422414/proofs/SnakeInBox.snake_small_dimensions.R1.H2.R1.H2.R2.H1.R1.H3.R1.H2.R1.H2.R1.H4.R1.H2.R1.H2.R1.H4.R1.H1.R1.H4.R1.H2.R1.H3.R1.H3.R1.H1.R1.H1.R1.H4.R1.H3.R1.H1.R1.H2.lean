import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454038577176) (lf 90119) (lf 90119)) (lf 3825541159) (lf 44535523139599) (lf 134156727763122)) (node (node (lf 43432789811215) (lf 12483674170) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 16443416787) (lf 3547567)) (node (node (lf 30238650327047) (lf 128657491050586) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297241) (lf 121510666338460) (lf 3227973)) (node (lf 10551681742394114621454) (lf 11953940565911115726914) (lf 1117020816129196200) (lf 3342701))) (node (node (node (lf 4764852231) (lf 10469810204) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 5436465229) (lf 139104664576213)) (node (node (lf 6420178585566483398790) (lf 119858981978166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213598867) (lf 118211661586583) (lf 3490077)) (node (node (lf 118209782145159) (lf 131957099724906) (lf 118209782145159) (lf 118209782145159)) (lf 12685107379) (lf 193520355377184) (lf 3178833)) (node (lf 2214846489) (lf 118210990497927) (lf 68727060930667) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 10604027934) (lf 900803498022609030) (lf 900803498022609030)) (lf 3288702989) (lf 1728595) (lf 16712114409)) (node (node (lf 3422740499) (lf 133053390143546) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 51133398278171) (lf 3309863)) (node (lf 50029859659787) (lf 4094009373) (lf 57731273482311) (lf 3490139)) (node (lf 319523) (lf 1646791) (lf 1974385) (lf 3441023))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (lf 11745419407) (lf 133604958691475) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 126457662455886) (lf 86321931657363) (lf 86321931657363)) (lf 12282290327) (lf 6241869909) (lf 3522871)) (node (lf 120409073901723) (lf 102266796621982) (lf 62129454243913) (lf 3342691)) (node (lf 98967590600866) (lf 99740291233316286277107722) (lf 132506722107568) (lf 131951059927056)))) (node (node (node (node (lf 1138823) (lf 136349643374616) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 12322848423588720590862) (lf 66528306159701)) (node (node (lf 87420906365067) (lf 14631157850) (lf 87420906365067) (lf 87420906365067)) (lf 32439284424723) (lf 1745045) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 138553095848026) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1116994424628740264) (lf 778319) (lf 3162439)) (node (lf 10551960965571011592206) (lf 47834058006599) (lf 1630362445917470794) (lf 3457393))) (node (node (node (lf 13355786375) (lf 133051376877596) (lf 13355786375) (lf 13355786375)) (lf 129204227498123) (lf 7583965261) (lf 139104933028021)) (node (node (lf 114908697059469) (lf 131953610063926) (lf 114908697059469) (lf 114908697059469)) (lf 8929061901273685835922) (lf 16711868617) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 133057014022256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550758555) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 2214830105) (lf 127008023044231) (lf 68727060930637) (lf 3449251))) (node (node (node (lf 1006739467) (lf 133051511095326) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 63228026216531) (lf 68727329366077)) (node (node (lf 5570453523) (lf 14362001475) (lf 5570453523) (lf 5570453523)) (lf 16443154581) (lf 12765570287955625000986) (lf 3326251)) (node (lf 85232590831888008332066826) (lf 103916399665309) (lf 1612345298024710182) (lf 3342685)) (node (lf 1368227) (lf 15638077641) (lf 62129454063665) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 15436374118) (lf 13624500363) (lf 13624500363)) (lf 7583703085) (lf 133605361344659) (lf 3162371)) (node (node (lf 117108525703317) (lf 136353267253326) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 68725718605853) (lf 3522875)) (node (lf 8043618171440365453450) (lf 175925887434800) (lf 66528037642281) (lf 3506535)) (node (lf 10846928731713944436742) (lf 129207314768011) (lf 64329148555315) (lf 85772107743256)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 114912858267791) (lf 68727597867061)) (node (node (lf 113810124972175) (lf 16107552880) (lf 113810124972175) (lf 113810124972175)) (lf 92484965266054652776169490) (lf 1761367) (lf 3162391)) (node (node (lf 87421443301511) (lf 16241279077) (lf 87421443301511) (lf 87421443301511)) (lf 33539064487963) (lf 6376087583) (lf 3162443)) (node (lf 10671546511) (lf 56630687883271) (lf 130307900334283) (lf 3391859))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (lf 8633913990596238000266) (lf 101553901283135817486237712) (lf 1135041812513849524)) (node (node (lf 7674566190327676371080) (lf 12482797626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852171315) (lf 16711753881) (lf 3195173)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 128658297348258) (lf 3408215)) (node (lf 270361) (lf 1646665) (lf 110016824881924623227781164) (lf 3219847))) (node (node (node (lf 2885902347) (lf 1425571) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 102157552558725185994768402) (lf 1711436585662906428)) (node (node (lf 12013723795) (lf 15704342595) (lf 12013723795) (lf 12013723795)) (lf 31339772698647) (lf 121510733373595) (lf 3309875)) (node (lf 120407194837147) (lf 139100905971869) (lf 127558852821190) (lf 3440993)) (node (lf 368681) (lf 50033081294923) (lf 1657386792259289136) (lf 11678122000))) (node (node (node (lf 95118293049483) (lf 16107462768) (lf 95118293049483) (lf 95118293049483)) (lf 11216124826914660876304) (lf 1744981) (lf 3260675)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 6241755165) (lf 3408193)) (node (lf 8117414157133615939732) (lf 581699) (lf 136905372803303) (lf 3309929)) (node (lf 127005875364007) (lf 5436448843) (lf 1666395641519816754) (lf 11678187544)))) (node (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 114363102478478) (lf 112434676557187076642734132)) (node (node (lf 113811198697611) (lf 102266795671606) (lf 113811198697611) (lf 113811198697611)) (lf 133603213615283) (lf 1540282755446259734) (lf 3522841)) (node (node (lf 118208171532435) (lf 131956831289446) (lf 118208171532435) (lf 118208171532435)) (lf 1414163272303001642) (lf 6241787937) (lf 3359055)) (node (lf 18144022470673) (lf 118211393167559) (lf 129758144315562) (lf 3178869))) (node (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 132505178546321) (lf 206716307144808)) (node (node (lf 1204243) (lf 12483076154) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 136353804779672) (lf 3326245)) (node (lf 50031738724379) (lf 68723570860085) (lf 860261) (lf 3539287)) (node (lf 88521223381137) (lf 5436416009) (lf 139104396091565) (lf 3506557))) (node (node (node (lf 10403029131) (lf 12483584058) (lf 10403029131) (lf 10403029131)) (lf 11879702699) (lf 133605092925651) (lf 139104127525053)) (node (node (lf 14161436819) (lf 16912449603) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 120960977617050) (lf 3408183)) (node (lf 120407060603019) (lf 1532063) (lf 127558852591782) (lf 3539297)) (node (lf 1482915) (lf 58829174300683) (lf 132506990739664) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 6241820693) (lf 3350935)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 8120639529) (lf 121510733455517) (lf 3522881)) (node (lf 1302559) (lf 598083) (lf 136904835915945) (lf 3457387)) (node (lf 8486322021408760414342) (lf 7315529805) (lf 134706483716275) (lf 113259898847256))))) (node (node (node (node (node (lf 155659) (lf 128653061865496) (lf 155659) (lf 155659)) (lf 2751782921) (lf 44535523106831) (lf 133605831098546)) (node (node (lf 43432789794827) (lf 1425475) (lf 43432789794827) (lf 43432789794827)) (lf 32439284441139) (lf 14295916693) (lf 3383707)) (node (node (lf 47830836371463) (lf 131956025983066) (lf 47830836371463) (lf 47830836371463)) (lf 136901614280857) (lf 138553297895580) (lf 3260741)) (node (lf 10551960966121102983190) (lf 1745097) (lf 1117024664621220008) (lf 3285391))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 10994520700901422022666) (lf 5436465225) (lf 139104664576181)) (node (node (lf 1187857) (lf 12214640694) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 118211594469526) (lf 3522845)) (node (node (lf 6715326495144419672198) (lf 133056611369066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107355) (lf 193520221159456) (lf 3211601)) (node (lf 2214846481) (lf 127008023109831) (lf 62129722712109) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 126454441230366) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 51133398212635) (lf 3162411)) (node (lf 50031738740763) (lf 8389107757) (lf 1612345848116297798) (lf 3539291)) (node (lf 352291) (lf 15638012103) (lf 62129722695761) (lf 3473791))) (node (node (node (lf 13624270987) (lf 14630469667) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 133605361377491) (lf 1139544861982818492)) (node (node (lf 117108257235091) (lf 128656685744206) (lf 117108257235091) (lf 117108257235091)) (lf 828762948696850582) (lf 6241869901) (lf 3359035)) (node (lf 120409073868947) (lf 4094107697) (lf 66527500755017) (lf 3359079)) (node (lf 1368103) (lf 129207314800843) (lf 1085497268139327664) (lf 133050571571216)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 12322848423038629232654) (lf 66528306159669)) (node (node (lf 113809185431691) (lf 1425509) (lf 113809185431691) (lf 113809185431691)) (lf 63225878470707) (lf 16443482325) (lf 3457297)) (node (node (lf 84023517546404981246148614) (lf 15435874405) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1116994424628740248) (lf 778271) (lf 3211591)) (node (lf 10805829787) (lf 56630687899719) (lf 1630362445917470762) (lf 3482023))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 7583965257) (lf 139104664330421)) (node (node (lf 114908697059465) (lf 133053121708086) (lf 114908697059465) (lf 114908697059465)) (lf 1482805) (lf 14430052505) (lf 3490079)) (node (node (lf 10330428900450345598984) (lf 136355548954736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 2214830105) (lf 963883583378350214) (lf 68727060930605) (lf 3506553))) (node (node (node (lf 1812062219) (lf 136350046027806) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 50033618214931) (lf 68727329235005)) (node (node (lf 12013707411) (lf 14630469699) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 12765570287955624935450) (lf 3211569)) (node (lf 85232590957988797898440714) (lf 139100906021045) (lf 128108608643271) (lf 3318163)) (node (lf 1400995) (lf 1908937) (lf 1657386792527921232) (lf 85771570872336))) (node (node (node (lf 9887797121271134789642) (lf 15704342563) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288670225) (lf 981902380739747986) (lf 3187075)) (node (node (lf 954862087250813074) (lf 138552290541646) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655849) (lf 8389369941) (lf 3277117)) (node (lf 1286173) (lf 175925887434784) (lf 108807456308923179341512744) (lf 3178857)) (node (lf 10847144904496058220550) (lf 119860593516682) (lf 64329148424243) (lf 86871619387416)))) (node (node (node (node (lf 1335443) (lf 11678220316) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 113813078204559) (lf 66528305913909)) (node (node (lf 113811198713999) (lf 16241770610) (lf 113811198713999) (lf 113811198713999)) (lf 92487031301390908245950482) (lf 47834326425623) (lf 3211543)) (node (node (lf 118208171548823) (lf 16643981413) (lf 118208171548823) (lf 118208171548823)) (lf 33539064422427) (lf 6376054863) (lf 3195211)) (node (lf 720663361889681550) (lf 98530627489893313900199942) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 13355901063) (lf 11678236702) (lf 13355901063) (lf 13355901063)) (lf 8633913991695749628042) (lf 132505178595529) (lf 1135043461982617780)) (node (node (lf 7674638256168252850316) (lf 113262180548666) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 136353804878024) (lf 3227941)) (node (node (lf 17044376608779) (lf 138555109113976) (lf 17044376608779) (lf 17044376608779)) (lf 4094124061) (lf 133056343859362) (lf 3424599)) (node (lf 270353) (lf 5436416071) (lf 139104396091627) (lf 3375485))) (node (node (node (lf 5033385995) (lf 12214255651) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 102158438002440724053245970) (lf 1711436585126035516)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 120410684874907) (lf 3326259)) (node (lf 102814874558611) (lf 139100905906333) (lf 127558852821158) (lf 3473761)) (node (lf 434217) (lf 58829174317131) (lf 132507057856721) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 16241279011) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 6241820755) (lf 3285391)) (node (node (lf 17044108140551) (lf 128657222615126) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136281) (lf 8389369885) (lf 3440961)) (node (lf 8117414157133615939724) (lf 614467) (lf 132506789404873) (lf 3342697)) (node (lf 127005338427527) (lf 6241755211) (lf 1666395641519685682) (lf 100065759117336)))) (node (node (node (node (lf 2617319431) (lf 113260167282716) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 114363102445710) (lf 139104933028083)) (node (node (lf 113810124955783) (lf 12214362166) (lf 113810124955783) (lf 113810124955783)) (lf 133602810945683) (lf 12617996332616565440534) (lf 3244315)) (node (node (lf 118209782145171) (lf 133056342933606) (lf 118209782145171) (lf 118209782145171)) (lf 1414163272303001626) (lf 193520355475536) (lf 3457359)) (node (lf 2214846493) (lf 127007486189767) (lf 1062978719843958954) (lf 3277173))) (node (node (node (lf 110510650499207) (lf 113260301500446) (lf 110510650499207) (lf 110510650499207)) (lf 3020251149) (lf 131955422773448) (lf 1693419988130267192)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 93091568025198314593337364) (lf 136353670561944) (lf 3162407)) (node (lf 32437673615379) (lf 68723570860077) (lf 893029) (lf 3359067)) (node (lf 88521290514584) (lf 7047028745) (lf 131957302050988) (lf 3359103))) (node (node (node (lf 11476770955) (lf 548899) (lf 11476770955) (lf 11476770955)) (lf 11879702695) (lf 118211795902611) (lf 139104597410012)) (node (node (lf 7748434236364146507923) (lf 117661569302606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 120960977551514) (lf 3424567)) (node (lf 120409073885339) (lf 1499311) (lf 127008761233574) (lf 3162467)) (node (lf 1417385) (lf 58829979607051) (lf 132506990739632) (lf 117657408552976))) (node (node (node (lf 17043571204107) (lf 16912449571) (lf 17043571204107) (lf 17043571204107)) (lf 132503030833297) (lf 7852433429) (lf 3449251)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 8120639513) (lf 139103053766813) (lf 3547567)) (node (lf 18144022454295) (lf 630857) (lf 136905372803273) (lf 3178861)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 134706483585203) (lf 117657945423896))))) (node (node (node (node (node (lf 548875) (lf 131951596797976) (lf 548875) (lf 548875)) (lf 7046766631) (lf 12322848423588720623686) (lf 2007157)) (node (node (lf 43432789794823) (lf 13825851470) (lf 43432789794823) (lf 43432789794823)) (lf 32439150206995) (lf 1810645) (lf 3178765)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 136901614182553) (lf 778331) (lf 3293509)) (node (lf 10551960966121102983182) (lf 1736904) (lf 1925227) (lf 3375473))) (node (node (node (lf 4764917767) (lf 128653330300956) (lf 4764917767) (lf 4764917767)) (lf 10994736873683535806474) (lf 7583965263) (lf 134706483601589)) (node (node (lf 44532435656719) (lf 126456051843126) (lf 44532435656719) (lf 44532435656719)) (lf 8929061901273753084066) (lf 16711868629) (lf 3359007)) (node (node (lf 7896026205551422750854) (lf 136355146301546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824107) (lf 1859683) (lf 3244369)) (node (lf 2214846481) (lf 118211393151111) (lf 68726792478797) (lf 3408249))) (node (node (node (lf 900812294652502150) (lf 128653464518686) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 63227757764691) (lf 2072701)) (node (node (lf 3422773267) (lf 138550948364346) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 50033349713947) (lf 3244331)) (node (lf 50031738707987) (lf 8389107741) (lf 1612345848116297766) (lf 3244381)) (node (lf 417827) (lf 13490512009) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 120410953375891) (lf 1139544861982818492)) (node (node (lf 99516339626131) (lf 131955220676686) (lf 99516339626131) (lf 99516339626131)) (lf 1515577) (lf 8389369947) (lf 3391803)) (node (lf 120409073868939) (lf 4094107681) (lf 66527500754985) (lf 3424615)) (node (lf 56628540153895) (lf 120410416439435) (lf 1990771) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 86871887822876) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 114912858300615) (lf 68727329415221)) (node (node (lf 87420906365063) (lf 15436464230) (lf 87420906365063) (lf 87420906365063)) (lf 63225610002451) (lf 14832803989) (lf 3178773)) (node (node (lf 87421443301523) (lf 15704342629) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424628641944) (lf 6376087639) (lf 3293511)) (node (lf 10805829775) (lf 56630687948871) (lf 1630362445917274154) (lf 3506545))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 5436416017) (lf 1135043461982863540)) (node (node (lf 114909770817679) (lf 136351656640566) (lf 114909770817679) (lf 114909770817679)) (lf 3825639475) (lf 16711868569) (lf 3522847)) (node (node (lf 10805780629) (lf 138554572243056) (lf 10805780629) (lf 10805780629)) (lf 1548349) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 2214830097) (lf 1035941177416278150) (lf 110016382146554406048989228) (lf 3539321))) (node (node (node (lf 2885804043) (lf 138549069316126) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 63227757748243) (lf 1711436585663037532)) (node (node (lf 14161191059) (lf 827459) (lf 14161191059) (lf 14161191059)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3162419)) (node (lf 87421711769747) (lf 139100906021037) (lf 128108608643239) (lf 3375457)) (node (lf 1466531) (lf 1646729) (lf 1657386792527921200) (lf 86871082516496))) (node (node (node (lf 86321394720907) (lf 15704809578) (lf 86321394720907) (lf 86321394720907)) (lf 7583703081) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 1237015) (lf 119861129461846) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 6241820701) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 175925887369248) (lf 108807751456828358694338600) (lf 3211625)) (node (lf 127005338443943) (lf 128656686538890) (lf 63228563054643) (lf 10200834072)))) (node (node (node (node (lf 89070240874630) (lf 100066027552796) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 114363102478534) (lf 112434528969722038816768052)) (node (node (lf 96217938911371) (lf 16644423800) (lf 96217938911371) (lf 96217938911371)) (lf 92487031319405306755432466) (lf 1540282755446358086) (lf 3375385)) (node (node (lf 118207768879239) (lf 16912449637) (lf 118207768879239) (lf 118207768879239)) (lf 32439015923739) (lf 6376054815) (lf 3244363)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 129758144512202) (lf 3506547))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 114912858284177) (lf 2039929)) (node (node (lf 7674638256168252850312) (lf 117660227125306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 117661972889752) (lf 3260709)) (node (lf 32437673631771) (lf 8389107771) (lf 133056612294818) (lf 3473751)) (node (lf 88521357631641) (lf 7047028807) (lf 132507057873069) (lf 3391869))) (node (node (node (lf 5033517067) (lf 12215148598) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 102158438020455122562727954) (lf 139104664527069)) (node (node (lf 12013756563) (lf 16241279043) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 120960977617098) (lf 3391797)) (node (lf 120407060603027) (lf 1532087) (lf 1044962122311188646) (lf 3490145)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 132507057856689) (lf 102264245534736))) (node (node (node (lf 94567664820362) (lf 16241680498) (lf 94567664820362) (lf 94567664820362)) (lf 97318524493969) (lf 7852433491) (lf 3293443)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 8120639541) (lf 105181121517887267174711324) (lf 3473729)) (node (lf 8117414155484147122316) (lf 680003) (lf 132506789404841) (lf 3359083)) (node (lf 127005875298439) (lf 7315497035) (lf 1666395090623021106) (lf 102264782405656)))) (node (node (node (node (lf 1543626759) (lf 117658213859356) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 113813011087502) (lf 136905641320661)) (node (node (lf 113811198697607) (lf 113261912113206) (lf 113811198697607) (lf 113811198697607)) (lf 133603213631667) (lf 14430134471) (lf 3277083)) (node (node (lf 118208171532423) (lf 136354877866086) (lf 118208171532423) (lf 118208171532423)) (lf 1414163272302936090) (lf 193520355475488) (lf 3490127)) (node (lf 2214846493) (lf 113812943986823) (lf 129207784521898) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 117658348077086) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 114912791167120) (lf 206716307144760)) (node (node (lf 3422724115) (lf 128655343566906) (lf 3422724115) (lf 3422724115)) (lf 12416622771) (lf 1794139) (lf 3211559)) (node (lf 50029859659795) (lf 68723570860061) (lf 958565) (lf 3391835)) (node (lf 88521290481808) (lf 12101532530700077023240) (lf 138554371817644) (lf 3383707))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 133605361361107) (lf 139104597409980)) (node (node (lf 46732801122323) (lf 119860592590926) (lf 46732801122323) (lf 46732801122323)) (lf 12416639143) (lf 120410617757850) (lf 3473719)) (node (lf 120407194820755) (lf 1499295) (lf 1908841) (lf 3228003)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 1085497268139327664) (lf 119856431841296))) (node (node (node (lf 17043571204103) (lf 16912769148) (lf 17043571204103) (lf 17043571204103)) (lf 132503030800529) (lf 1745107) (lf 3482023)) (node (node (lf 47830836371475) (lf 14630559834) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297269) (lf 139103053717661) (lf 3178821)) (node (lf 18144022421519) (lf 696393) (lf 136905372803241) (lf 3244397)) (node (lf 1384489) (lf 1695823) (lf 134156727894226) (lf 119856968712216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051108442136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 12322848423588720623630) (lf 68727597867123)) (node (node (lf 9961593089371192508422) (lf 14362722390) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878454323) (lf 2007253) (lf 3211535)) (node (node (lf 47832446984199) (lf 136354072559706) (lf 47832446984199) (lf 47832446984199)) (lf 833265998702641304) (lf 778327) (lf 3342661)) (node (lf 10551960966121102950414) (lf 1630279) (lf 58830516477995) (lf 3441009))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 5436465169) (lf 139104933028053)) (node (node (lf 82209907429036952849072140) (lf 128655075131446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8929061900174174208146) (lf 14430150809) (lf 3408159)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 63229100089443) (lf 3260753)) (node (lf 270367) (lf 127007486173319) (lf 68726792478765) (lf 3424633))) (node (node (node (lf 1138699) (lf 131951999451166) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 63228026200147) (lf 68727329366109)) (node (node (lf 5570256915) (lf 13825065027) (lf 5570256915) (lf 5570256915)) (lf 16443220149) (lf 12765570287955625001034) (lf 3309867)) (node (lf 50031738707979) (lf 95509714816837451367415836) (lf 1612345848116068390) (lf 3277149)) (node (lf 811043) (lf 1712329) (lf 62129722499121) (lf 3539327))) (node (node (node (lf 13624369291) (lf 15435874339) (lf 13624369291) (lf 13624369291)) (lf 3288702993) (lf 133605092909203) (lf 3129438)) (node (node (lf 117108525670547) (lf 133054732320846) (lf 117108525670547) (lf 117108525670547)) (lf 3825655861) (lf 6241869853) (lf 3506491)) (node (lf 6862900449933387776138) (lf 3825606689) (lf 66528037642313) (lf 3457383)) (node (lf 56628540137479) (lf 129206509461643) (lf 64329148555347) (lf 138548129792016)))) (node (node (node (node (lf 1204363) (lf 10469269532) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 114912858300559) (lf 68727597867093)) (node (node (lf 113809185431687) (lf 15704899690) (lf 113809185431687) (lf 113809185431687)) (lf 63225878437907) (lf 16443416725) (lf 3277077)) (node (node (lf 118207768879251) (lf 16107044965) (lf 118207768879251) (lf 118207768879251)) (lf 33539064487979) (lf 6376087631) (lf 3424585)) (node (lf 10671579279) (lf 47834057990151) (lf 1630361895557480490) (lf 3359091))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 7583965201) (lf 1117027414004367540)) (node (node (lf 6493974569610265067656) (lf 138550679928886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 16711852185) (lf 3178789)) (node (node (lf 6789122479188201341064) (lf 136355683172466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124085) (lf 133606435250403) (lf 3359063)) (node (lf 270365) (lf 1035945575462789254) (lf 110016824868412175078228012) (lf 3187075))) (node (node (node (lf 5033287691) (lf 1425443) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 63228026183699) (lf 1711436585663037500)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 31339772796951) (lf 121510733439179) (lf 3277107)) (node (lf 87421711769739) (lf 139100906021021) (lf 128108608413863) (lf 3408225)) (node (lf 1859747) (lf 1663051) (lf 1657386792527724592) (lf 10939924496))) (node (node (node (lf 95117487743115) (lf 16107044899) (lf 95117487743115) (lf 95117487743115)) (lf 7583703057) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 17044108140563) (lf 14362124374) (lf 17044108140563) (lf 17044108140563)) (lf 8120639543) (lf 8389369933) (lf 3375425)) (node (lf 8117288054694580748428) (lf 175925618933792) (lf 108807751488355205353373736) (lf 3260777)) (node (lf 127005875314855) (lf 128657491845258) (lf 1666395641519816786) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 936862535504150670) (lf 112434676543674628493180980)) (node (node (lf 113810124955787) (lf 16912859260) (lf 113810124955787) (lf 113810124955787)) (lf 133602945179827) (lf 1540282755446358038) (lf 3490073)) (node (node (lf 118209782161559) (lf 128658296356966) (lf 118209782161559) (lf 118209782161559)) (lf 11584825526706189451290) (lf 6375989279) (lf 3342667)) (node (lf 18144022470681) (lf 98531217821732469624815622) (lf 129758144512170) (lf 3539315))) (node (node (node (lf 7305658333200028598407) (lf 102265185058846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 132505178595473) (lf 66528306077753)) (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074901) (lf 136353804877976) (lf 3309861)) (node (lf 50029859676187) (lf 33539064504349) (lf 827491) (lf 3490135)) (node (lf 88521357631633) (lf 7047094345) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 9597722763) (lf 12482723875) (lf 9597722763) (lf 9597722763)) (lf 8707709976289488486540) (lf 120410953392339) (lf 139104664395965)) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3359031)) (node (lf 102814874558603) (lf 1532079) (lf 1044962122311188646) (lf 3514795)) (node (lf 1417379) (lf 50033081278475) (lf 132507057660081) (lf 9664225296))) (node (node (node (lf 94568470126730) (lf 16643981347) (lf 94568470126730) (lf 94568470126730)) (lf 132503030849705) (lf 7852499029) (lf 3326211)) (node (node (lf 47830836387863) (lf 133055269191766) (lf 47830836387863) (lf 47830836387863)) (lf 3825541145) (lf 139103053766869) (lf 3506497)) (node (lf 8117414157133615890572) (lf 811075) (lf 136904835915977) (lf 3391851)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 134706483716307) (lf 10201096216)))) (node (node (node (node (lf 2617368583) (lf 119857237147676) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 1712209) (lf 136905641320629)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 133602945163411) (lf 14430036119) (lf 3293467)) (node (node (lf 118209782210711) (lf 138553901154406) (lf 118209782210711) (lf 118209782210711)) (lf 1414162721943142426) (lf 1585318752055590944) (lf 3539279)) (node (lf 2214846489) (lf 127008023060679) (lf 1941613) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 119857371365406) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 131955422724240) (lf 206716307046456)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 51133398278219) (lf 3260711)) (node (lf 32437673615371) (lf 8389107765) (lf 1892455) (lf 3440987)) (node (lf 1335331) (lf 14027399367) (lf 138554573168812) (lf 3408255))) (node (node (node (lf 10403045515) (lf 14362001443) (lf 10403045515) (lf 10403045515)) (lf 11879702671) (lf 120410819158163) (lf 139104597278908)) (node (node (lf 10182981059645553156114) (lf 13825253454) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12282388647) (lf 1810525) (lf 3506487)) (node (lf 120407194820747) (lf 1433759) (lf 66528037642343) (lf 3309923)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 132506990543024) (lf 126453501706256))) (node (node (node (lf 43431850270727) (lf 12215238710) (lf 43431850270727) (lf 43431850270727)) (lf 797232803100295312) (lf 14832804051) (lf 3514795)) (node (node (lf 47832446984211) (lf 126458467762266) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 138553297944788) (lf 3195205)) (node (lf 17044242358287) (lf 696397) (lf 132506789159081) (lf 3309933)) (node (lf 3288670247) (lf 44535523139655) (lf 134156727894194) (lf 10201374744))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10122d7c53b0b5d 0x24de21289358a12 0x24e60e081c70a89 0x106249dc3c70709) (w 0x1d8a49ec41d077e 0x1ef4352493f8f7a 0x60c4a0c6ef0d4b 0x25163de86ee9287)) (q (w 0x69c4a3c1430305 0x241c42588c30a0a 0x1be634086f89293 0x19fc37b494b86de) (w 0x1e9a4a6c6ab06de 0x2546379894f8f52 0x1e1e3d387a90f0d 0x15424a9c3c70975))) (q (q (w 0x12ac1c249558a5e 0x256635287a292af 0x1e9e3d387a90ea1 0x257631e895b8a42) (w 0x257e0d3850b0a41 0x22ea4b0c55f0c71 0x1d324b1c8ff0286 0x1f1433349658d4a)) (q (w 0x1aac4b4c67f12cf 0x199a4b6c18712d7 0x1e8c4b7c6830f76 0x25ce3de87a292e3) (w 0x1eea4bac7bd0e99 0x25de333874d0f7a 0x24fc3d149798a42 0x157c4b08543127f)))) (q (q (q (w 0x1b8e3de86e292f7 0x25f6423842f0f99 0x754382874b0d6d 0x25c431e497f8702) (w 0x260e33e87669303 0x25c44b049858a92 0x25ce4b986d6930f 0x160a4c4c3e309a9)) (q (w 0x24ec20d498b8426 0x263e3de8784931b 0x1ab24c8c4350709 0x1a043e346ad8d02) (w 0xe1c20e49938cce 0x69c0828946932b 0xccc41349978a0e 0x266e1c384949333))) (q (q (w 0x69c4cec1430309 0x1414285883e933f 0x268e3a685209343 0x26960e682a10029) (w 0x1abc366c7af0d99 0xb4a4d3c1d50526 0x153c2c049a985de 0xcd41b449ab8786)) (q (w 0x184419c864e935b 0x172c4c78762935f 0x68407a81868ec7 0x26c615e82a2931f) (w 0x26ce124824b0cb9 0xc644dac6e30ddd 0x26de0d3833506d6 0x24ea4dcc5b30bb1))))) (q (q (q (q (w 0x186c30049bb88fa 0x26fe2d98594937b 0x27063da87b70e9d 0x1d524e1c8610029) (w 0x271e37b89c58eae 0x1c724e4c78b0e35 0x19ec36d471d8eae 0x1b6e4b2851e8cf7)) (q (w 0x272e3da87b70de1 0x524e6c50d107d 0x1cea4e7c15502b2 0x27463a6873b8f7a) (w 0x1b924e9c67f0dcd 0x275e35389d58f6e 0x22da4e9c9d30e81 0x524ecc859139e))) (q (q (w 0x54c0ab886590ca 0x1eca0abc9d902b6 0x21f400a49d98e76 0x216642c801490fb) (w 0x199a4edc3a30829 0x264c37049dd8f82 0x255e25389569327 0x221a4efc9c706d9)) (q (w 0x278628388db013e 0x236e41d851511b5 0x236c28b85131079 0x278e3de86d691b7) (w 0x1bba4f2c9510c79 0xa0418d49e793c6 0x27ae33f86de93d3 0x1aa44f6c7a90e65)))) (q (q (q (w 0x1cba4f8c49913df 0x19ec35449f38f7a 0x215642a801493eb 0x27de44f82ef11f1) (w 0x1ed24fcc9f30e99 0x19fc35549fb8f6e 0xa5433986ce8cff 0x21840f046738d6a)) (q (w 0x218637e83808d57 0x19e60ea86790d71 0x2212250c4a10839 0x17fa04ac097012a) (w 0x14bc2cb46b98c36 0x27fe3de871893fb 0x1edc39e4a018e9a 0x28161cc841a9407))) (q (q (w 0x7b4503c5750ab1 0x105403180a09413 0x273441e4a0b8836 0x145428888ec939b) (w 0xf9426a49cd939a 0x283e22488fe941b 0x284619a83331059 0x199c1b689450f75)) (q (w 0x61a50ac3451427 0x214400a4a17929a 0x141c285883c9433 0x287628588429437) (w 0x212450fc5271089 0x20c2511c50b1443 0x84c2f04a258a16 0xf242c04a27841e)))))) (q (q (q (q (q (w 0x208a514c5df0bb6 0x28ae45d8843026a 0x17823e2c7570f89 0x10fa516c3c70796) (w 0x1e22517c41b078e 0x94c2cc467d8cfa 0xe0c21f4a318492 0x28d63de87749467)) (q (w 0x1e1c31f4a378f46 0xe9c20d47878b96 0xc340ee830a9473 0xc363d487928617) (w 0x106a3c9c7bd0f1d 0x25143ba4a3b874a 0xfb426e477586d6 0x162451a87b2928b))) (q (q (w 0x28fe3c98784947b 0x1b62520c4570709 0x1072521c7910f6e 0x1e8c31f4a45874a) (w 0x47408c8014948f 0x292e20f841a9493 0x29362d0855f0f0d 0xdac527c9b50635)) (q (w 0x294e3d7866894a3 0x29560ea80070d5e 0x212a52bc6090c79 0x1edc3c84a598c0e) (w 0x17c452182d48f23 0x10e1e6804294b7 0x213252ec2ef1249 0x19a40034a5994b2)))) (q (q (q (w 0xefc1d746698cd6 0x1a0c36b82d48cd7 0x29863d1828114bf 0x1062531c0330835) (w 0x2022335c41d0cd6 0x21fa532c2ed05de 0x10cc1c24a6785de 0x1a0634086e894d3)) (q (w 0x18f2535c6070ca1 0x73c2994a6d85e6 0x29be37187b28a67 0x10f2538c3e30839) (w 0x29ce2ed85df0792 0x29d603080630b39 0x148e29187a70c7d 0x18fa523c55f148d))) (q (q (w 0x16cc2cb4a778abe 0x1424285883a94f3 0x29f64d083e314f7 0x294253fc6050cb5) (w 0xcb432f4a518666 0x16cc32d4a818c0a 0x29461458a509507 0x20d2542c50b0fd5)) (q (w 0xa2c2fa4a878a16 0x2a2e27b83849513 0x289400a4a8d89aa 0x2a3e243862e944b) (w 0x2a461b589e705a9 0x29fe2f7859f14fd 0x197a549c50b1065 0x58c26c4a958c0a))))) (q (q (q (q (w 0x2a662858844952f 0xc6a3bcc78b0ef1 0x1edc3bb4a9b8516 0x2a76219841a8eef) (w 0x163a54fc5d70b75 0x1a0418c4aa18a4e 0x2a962b985d89547 0x1762553c59f0b11)) (q (w 0x9942f04aa98b3e 0x2ab624586609557 0x1bf4394c7af0e51 0x10bc2af8522955f) (w 0x1c463d787108a47 0x2ac61c083dd0dfa 0x2ace04d809f1431 0x194a55ac3e309b9))) (q (q (w 0xe6c20d4ab78b42 0x128c1e083ac9573 0x2aee23e8384875b 0x1d9255ec46309b9) (w 0xe8c20e47658f52 0x2b0602f8418957f 0x2b0e01880350945 0xf1c562c4850709)) (q (w 0x2b261cc8414958f 0x17642ef82190b01 0x2b3624383849597 0x1362567c3a50945) (w 0x2b4e1c28ad1890a 0x17ba56ac3c10709 0xe123c7c6830f1e 0x2b1c26d4ad788fe)))) (q (q (q (w 0x29fe53f858895b3 0x163251eca3d0ca5 0x1fbc00a4adb8ef2 0x1a0c3d986528fdf) (w 0x1c52986fc8d07 0xa2452a4a538702 0xb1c3194add8506 0x9942f146578cae)) (q (w 0x2b86196866095bf 0x221a571c4870cb5 0xc6a572c8850a26 0x14344444ae78d02) (w 0xbb43f84ae9910e 0x14244424aeb90fe 0x2bbe1e083aa95db 0x1482578c9df0a39))) (q (q (w 0x19c20e4af3885e 0x1e3257ac0970326 0x122c2fe4af78eae 0x2bee22e84d915f3) (w 0x128a57ec3e30829 0x197c44b4aff8782 0x19ce33981d49603 0x17f412985910b75)) (q (w 0x1472581c65f0cb6 0x2c1e0c18b0592ca 0x2af426a813109be 0x3dc0c14b0988c6) (w 0x1edc3534b0b8a2a 0xc6c4eb8184961b 0x2602587c3350346 0x25dc28e4b118c0e))))))) (q (q (q (q (q (q (w 0x2c5650187be9627 0x139458bc667098e 0xf5c5294b198a0a 0xefc2ac43d787a2) (w 0x14bc2fe4b1b8792 0x135403383ec963b 0x27d40c34b1f89b2 0xd141b54b2185aa)) (q (w 0x27964f2836a9647 0x2c962c783150be9 0x17f42ae86050c71 0x16842c44b278aa2) (w 0xa41e280449653 0xf162b885e0808b 0x2cae24c89f90a41 0x251c586cb0d0e79))) (q (q (w 0x294a596c1430996 0x199a597c44b0886 0x2cce3c58b318f86 0x15742f047678ece) (w 0xbec1b7863f04ca 0xf5409b84ca966b 0x176412785bc966f 0x25a43a04b398bc2)) (q (w 0x14741b2863c92d3 0x2cf64b285209677 0x2cfe0408427030a 0xfaa5a0c1350305) (w 0x128a5a1c38508ae 0x13942654b458746 0x106c0168a0a968f 0x2b060338ac09417)))) (q (q (q (w 0x19425a4c7bf0ccd 0x147259dc6071676 0x1c5a4e8c4c913a2 0x1c1ef86770dda) (w 0x2bde57b87549697 0x2d362b0842b0b95 0xb525a7c2810c01 0x280420249939326)) (q (w 0x27ac39b4b518a42 0x2d4e0d987d093d7 0x18f416a8605169d 0x2d564b58182969f) (w 0x60c5abc9f505a9 0x2d6e07c87f096b3 0x172a5aecb3d0305 0x27c40c14b5f884a))) (q (q (w 0x6bc40949f1820a 0x2d8e211852096c3 0xe043a6842d0a41 0x2c4c3dd84e30f7a) (w 0x19dc37687070cce 0x220c08180fd000e 0x22425b2c88b109e 0x16cc5b3c521084a)) (q (w 0x13943de88970e9a 0x2da63338b130f76 0x1cda5b5c1a10fe1 0x12643e2c6670f8a) (w 0x2dbe4b5894696db 0x22025b8c4f31625 0x204a5b9c83316de 0x139c44b8b75869e))))) (q (q (q (q (w 0x13945808b7789ca 0x2de63db8b489603 0x2df63268b7b8f6a 0x2c025bfc4e51625) (w 0x69c4194b0189be 0x1ed43db87be9703 0x1c1e38383808f6b 0x2e0e3de87b30c9d)) (q (w 0x20cc28881a116e5 0x2d2c4b484cc970b 0x1cb422989d109c6 0x3bc00386770dda) (w 0x1fc45c281a101e6 0x16144278883094e 0x50c282849108e2 0xff41ae88811066))) (q (q (w 0x1d9c2a14969808e 0x523b3c8910abe 0x180414f829d12d2 0x25a62f28851090e) (w 0x157c2a1893f0c7d 0x1b5a49fc88d1122 0xb5428e86d792ea 0x194a4bac0f50342)) (q (w 0x6c41b589cb9396 0xd644408b87866a 0x225c27289751066 0x128c1c3893f0b66) (w 0xbcc28282810b3e 0x48c04b841c92eb 0x25d4068849f002a 0x21fc42884a70fe2)))) (q (q (q (w 0x121c2fe85250c02 0x22244b484a5112a 0x1d8e3b1854292d3 0x2c0458949758abe) (w 0x3e44198b850342 0x13941728b869713 0x16cc2e988970c86 0xd640488881087e)) (q (w 0x167c25787f11712 0x2e1e43f88870c3a 0x10fc2e982db0c85 0x2e1c14f80150116) (w 0x1074428861d0c02 0x193216dc3af082a 0x225c272851b1382 0xb524e0c6050c42))) (q (q (w 0x414172878b0dba 0x172c419812f0f12 0x157c04880ad0156 0x107c4468891087e) (w 0x2e1e0d28b128157 0x20cc1ac83351101 0x1ee43298b871713 0x139428d87550eae)) (q (w 0x16cc21b88970fa2 0xa0420f859f0156 0x5404a81248157 0x1fc2092c85101a2) (w 0x26940658b850156 0x20cc0828851002a 0x1f440d289788f73 0x107c41987b90116)))))) (q (q (q (q (q (w 0x104185821a8f73 0x174c2eb80ab03c2 0x10fc065829b0b6a 0x1ee404b8091002a) (w 0x214443f81fb024a 0x10644a888707fa 0x1f440d28b6516e5 0x11c04a808b1066)) (q (w 0x10414f829d002a 0xff423888510c02 0x167c20f89c1110e 0xb6c1d78415083a) (w 0x25659987888083 0x2ba402040ab8b96 0x1e1a020c88912d2 0x2da2092c55f084a))) (q (q (w 0x129c3f8850f0362 0x3e40d88b2a83f7 0x12bc5ad84988437 0x199c3e087a90e66) (w 0x22341c6850f10fe 0xc2e25787f085b7 0x143c4198b690342 0x1d8a16dc2db06ba)) (q (w 0x1cda2ebc55f084a 0x4145b647878eae 0x1eec19a86828f13 0xd64341c6671102) (w 0x25a63c487b99066 0x225c272850f10fe 0xe342eb88910b66 0x1ed432949a58b3e)))) (q (q (q (w 0xa7434147b58cce 0x16cc44b84e5134a 0x180429285d71122 0x143c1c684870bfa) (w 0x2b9c3e346838b3e 0x199c3dc84c1066a 0x1cdc1ac84951102 0x259c2d98757112e)) (q (w 0x1e244198a67127e 0x17f430085250502 0x143c2cf887f090e 0x1cde4468885071a) (w 0x199c3dd83351705 0x188444b83551102 0x2214287859f0c0a 0x1d9c446493f9112))) (q (q (w 0x50c19a8ae68ecf 0xd7433388330f8e 0x1d9c2d988971383 0x1494140829d1102) (w 0x1cdc49f85fd0c02 0xb6c44a838d0a1e 0x10444281fb110e 0x1f1a020c88d1112)) (q (w 0x7ee333831f0d02 0xcf418d8a6f0ca5 0x35400a81651102 0x273c40981310502) (w 0x122c44b860110a2 0x137426a84df09ee 0x2242020c59f0082 0x121c2fe42db930e))))) (q (q (q (q (w 0x10449fc5910e6f 0x1d6437c8b228083 0x1e8c533863e939f 0x1b8637d86e094df) (w 0x139458981a10f71 0x14142cf84a70fe2 0x2b9e0d88b128f73 0xa0414e89c11101)) (q (w 0x1ee457484870c02 0xbc20a49c19112 0x25dc28d402f8832 0xbc5adc41f1667) (w 0x22141c6896896cb 0x21fc2cf84e516ca 0x1ee44438ae91382 0x1ee644680411112))) (q (q (w 0x2b3c1d2802b0839 0x21fc09084a292d3 0x4942eb82f3070e 0x129444287f1112a) (w 0x1fc2092c969094e 0x22522ebc4af0436 0x10741c385d712ea 0xbc20f843f011e)) (q (w 0x16cc448888d0b3e 0x10942eb889492eb 0x25d4442838d134a 0x16cc448888d10fe) (w 0x20cc07b8b848baf 0x25d6257835d0fe2 0x23c20e83870ec5 0x157c017841f087e)))) (q (q (q (w 0x1d8c34188848ec7 0x175c14e8975112a 0x149409288870c02 0x16cc44886210bfa) (w 0x2ba42cf888d0082 0x22442fe8525024a 0x1ee444b85b30c42 0x2224020888d0b3e)) (q (w 0x121426a4041927e 0x10649f8041024b 0x175e2e58af70a35 0x1cda341c7bd14dd) (w 0x20ca020c0410a5e 0xeba3b1c7d10122 0x2e023dcc415005e 0x69c28e493f8122))) (q (q (w 0x199c34187ba92eb 0x10602083848d07 0x26963e881a51065 0x12524e0c1050305) (w 0x1ebc37e4a6f8f8a 0x10237ec3810eb6 0x1d2c3ce40419576 0x2d961c086170e0a)) (q (w 0x154a5b4c55f0a85 0xe125b9c57903de 0x1c041c04b8388ba 0x2cce2128b328e03) (w 0x2e162a980350755 0x2e362ae8b8b8aa2 0x14825c7c3a70ab5 0x262c2ad4b91832a)))))))) (q (q (q (q (q (q (q (w 0x2de4372498b8aa2 0x106a5bcc31d0dcb 0x186c32d4b93805a 0x2e5e25687f0972b) (w 0x43c5b5cb6b1065 0x292642880151492 0x132a5ccc3591101 0x27e428d4b9b8286)) (q (w 0x1c141c049f98932 0x2e7617d87f08e0b 0x18145cfc5250bf9 0x180c16186329743) (w 0x1e9c31c4ba38bfa 0x2e9e0ce851c974b 0x150c2a482050add 0x69c0d987629753))) (q (q (w 0x299c0d9836a8ec7 0x2dd44404bab86ba 0xf5a5d6c143026e 0x158c011844b0886) (w 0x150c2a48405092a 0x1ef43b487190e5e 0x27e43aa874d0eae 0xe0238cc38d0a36)) (q (w 0xd5443f472f955e 0x6c418547699102 0xc2e25e8ae916fe 0x2e523a0c7570e81) (w 0xc2c44b4aaf890a 0xe142528041155e 0x5960b284dc8617 0xc6c24c80f71711)))) (q (q (q (w 0x1bec3d486e90e66 0x220433387c70f82 0x13643f88131064e 0x1ba61408485095e) (w 0x1ba2399c4f71729 0xf8c442838d15ca 0x22342528887024a 0xc2c4448733112e)) (q (w 0xe1430e86010082 0x1ba608282d48617 0x224216dc2db1119 0x262444447339596) (w 0x1cca3e0c1b116fe 0x1d34290841f084a 0x6c433387bb0f7a 0x255c3f887c1110a))) (q (q (w 0x121432d88970616 0x1cce0208acd070a 0x2d1c4198141165d 0x1f441e780911632) (w 0x10bc21487b90836 0x1d3439e851b083e 0x1eec3df87bd0f6e 0x199c1c3838b0722)) (q (w 0x213c44188910ece 0x1394443888d1116 0x20cc5c48baa8e7b 0x1d543ab86f7170e) (w 0x107c21b851b0fa2 0x104272873d1596 0x14944c48889112a 0x196c44b87330bfa))))) (q (q (q (q (w 0xc2c5668041090a 0x139438c473d870a 0x220c3b38acb083e 0xe3444a888b109e) (w 0x1c6c2024755911a 0x1f0c565878b083e 0x13541e786670ece 0x22141c687551112)) (q (w 0x225c39988870e7a 0xe1402084850cb6 0x1494446830b112a 0xc6a185cacd0bfa) (w 0x77c15146e58dca 0x3540b3822d06ba 0x166426e832500ca 0x1c6e4c483e309f2))) (q (q (w 0x2222399c4f70cb5 0xc2c576871b0a0a 0x1044288acd0c02 0x273c28e430b870a) (w 0x165403483ea8e37 0x196c44b43eb8b2e 0x1d5626f84e50e7b 0x222c42788830e32)) (q (w 0x1eee4bb851e8e33 0x1ef63338b150991 0xe123dfc38d0809 0xc2e185852f0e6e) (w 0x22545c5855d0c71 0x1f062b885d88e6f 0x22023e1c0810309 0x2aec1854851863a)))) (q (q (q (w 0x14c60e78530939f 0x7da153c1cd054d 0x73c29a41f78392 0x8b60e5822c8a6b) (w 0x8ba118c1cb0461 0x7240fc422f8396 0xaa60e682a883f3 0xa8a152c1cd0549)) (q (w 0x72c11942a3839a 0x26c60e689b08467 0x195a04bc0971565 0x70c11246578916) (w 0x15ae29c856a844b 0xe5a30bc53d0c2d 0xdcc1f0439786e2 0xf7e1b983de87c3))) (q (q (w 0x15b21eec37307b9 0x14e42b7456d8a72 0x186629e86188adf 0xa5230ac53d0c29) (w 0x7141494295838a 0xa460e282908527 0x16c20f4c1c103d1 0x14ec2d645b18a76)) (q (w 0x11561ba84548b5b 0x114a228c37508a1 0x70c111445386ea 0x7ae0e081ea8447) (w 0xe4a1cac3710729 0x71c295439386e2 0x14a60e385288a57 0x263a296c1c70a59)))))) (q (q (q (q (q (w 0x278450d498f8a16 0x251e288894693c3 0x267a557c505168d 0x7144d3499f8a16) (w 0x2ace1b98b4a934f 0xf5a572c5071655 0x14245a843d786e6 0x2c5628b8b3e95db)) (q (w 0x2cba595c50516fd 0x141c4fc4b2f86ea 0x2cfe2858b5c93f3 0x1a4e8c50513a1) (w 0x19dc00346758cea 0x19b633680068cef 0x1a337c66f000d 0x1abc0ea40078ce2))) (q (q (w 0x1abe35881d48ce3 0x752358c6b303a9 0x1adc0ea46b38d6a 0xaee36a82ba83ab) (w 0xe0235ac6ff0701 0x1c3c1de43818e06 0x199e3e38666877b 0xef215dc7b70575)) (q (w 0x1e2c34543bd8f52 0x1a5e3ab86968d17 0x1a62350c7570d41 0x1bec35146998df6) (w 0x1ade3d7875a8d47 0x1a4236ac7af0e11 0x1ebc35d46918f5e 0x1b0e3d786c28d77)))) (q (q (q (w 0x19b237dc7b10e25 0x1ec4357466d8f62 0x1ad63d886b48d5f 0x19ba37fc7a10eb9) (w 0x1e84358466f8f42 0x1c063d087008d63 0x1c9a35fc7830d7d 0x1e0c3b747038f06)) (q (w 0x1e3c180068e13 0xe02359c7830d65 0x1d2c34f43818f06 0x1c363a5870c8d3f) (w 0x1c1233ac74b0ce9 0x1bb436447058e96 0x1b4e37686d28d93 0x5233bc6ed0ced))) (q (q (w 0x76400a41c98392 0x73e0e7801483b3 0x520dfc1bf0029 0x73400a41cb8396) (w 0x75e0eb8014839b 0x52376c8310029 0x21d400a470f90d2 0x1c9e43880148e27)) (q (w 0x523a5c8110029 0x21b400a475790f2 0x563e780148eb7 0x782006c00d03c1) (w 0x4c0f040118022 0x7861bb852a8027 0x14b2294c3770a51 0x14dc0f0452b86ee))))) (q (q (q (q (w 0x14a629b852883c3 0x26aa295c5370a55 0x14244f0452d8426 0x1dbe28a89c08ebb) (w 0x2c523c1c5111659 0x14543c4478b834a 0x1e862208a6e8f13 0x10523d4c2db1129)) (q (w 0x7d415147af870e 0x1ede1ea87be8f63 0x17823dfc9d50635 0x16f412781db0b02) (w 0x14c42fe45819596 0x4400681cc8f8f 0x2046199836a8f9f 0x20c623580d90bfd))) (q (q (w 0x25fa434c26506d9 0x1bba436c5630aca 0x2542e7487192de 0x21d61ae8832812b) (w 0x21e6419835d10fd 0x1b424d5c0f701f2 0x4d418d49c18cea 0x1a9a58ac33313c3)) (q (w 0x1b8416a47bf8f7e 0x2d1e0258b2e965b 0x2be25a5c1370edd 0x12043014af988fe) (w 0x9bc2e74b518bfe 0x20ca5aec96f0f0a 0x18c1f74b7f830a 0x2eae20d8415170f)))) (q (q (q (w 0x2cc25d7c1450445 0x223c4488b290ef2 0x1b1c5d786689763 0x8f41fd870510c2) (w 0x1334026838f0712 0x10142c4858f098e 0x27243bc8741080e 0x220c4458b3112ce)) (q (w 0x16ea5d7c3d5109e 0x2ed632f8bb384a6 0x2ede08180fd0ced 0xd0c33c4bb9830e) (w 0x194c4ec84ca9777 0x13a619e84e90272 0x27661c7838914a5 0x2e7a5dec3a71431))) (q (q (w 0x14942c44bbf8882 0x2f0e438836e9783 0x2e324e5c9cb06d9 0x82c33c4b8d8a4a) (w 0x2f1e220899a978b 0x44009800d1431 0x2f2e22086009793 0x78c2ac4bcd8502)) (q (w 0x3b40c94bcf8aba 0x2f4e10f897e97a3 0x223c44885a10f69 0x2f562b88b388f6b) (w 0x17842cf82651395 0x2524e5c5710bb2 0x48450c40958b42 0x1541ee4bd78236))))))) (q (q (q (q (q (q (w 0x22025edc58b17b3 0xdac409833502b6 0x110426c4bdd9646 0xf5a5f0c13117bf) (w 0x2dec3284be3889e 0x2f9637c836a96f7 0x106a438c87106d5 0x2f9e0318009075e)) (q (w 0xdaa5f4c7b907de 0x17ac3284beb9282 0x2fbe1aa888097db 0x14944cdc99b1315) (w 0x259c3c887870bde 0x123c0b84bf19692 0x2eb409b865f1026 0xa2c5ac448f8262))) (q (q (w 0x2fce0768b5496b3 0x16fa5fac1831065 0x16545fbc59d0496 0x2fee4c5888c97f3) (w 0x2ff632d859f0b95 0x2ffe203804b0999 0x1dca600c7050ee1 0x2e3431c4c038cee)) (q (w 0x16cc1f54b8d8bde 0x16b4382877e980b 0x1abc3b6856a8eff 0x258451b8b28980f) (w 0x2fea51bc6070a4e 0x22325fdc387071a 0x14d45d8898b0a4e 0x26241e7840d111e)))) (q (q (q (w 0x2862604c89309aa 0x302e2698ac1005e 0x30362d585a912fd 0x303e0af815d1431) (w 0x196a608c5a10b95 0x304e3138bb5976a 0x196a60ac13109b1 0xf3c26a4c178c4e)) (q (w 0x2fe260dc4411833 0xcd45094bf987c6 0x1814303873c983b 0x307e16386608e7b) (w 0x1762610c2c70c5d 0x253c5c64c238aba 0x2e3616d89dd061a 0x198258bc3d5162d))) (q (q (w 0x2eca610c65b1842 0x137c3aa865f0082 0x2cba5d9c3850c42 0x24dc203838f009a) (w 0x222c1ea8baf0b1e 0x2d243bb8425109e 0x102a5d7c9670e3a 0x107c2ec4c2580f2)) (q (w 0x7841c58494984f 0x75435b84410e0a 0x149417a86710bfa 0x22042c68589043e) (w 0x138c3aa8b010b3e 0x224c42788831116 0x14c429f856a9853 0x110435a85fd0eda))))) (q (q (q (q (w 0x146c26383b70842 0xe1423886211852 0x1ddc4e28639041a 0x26044f6894f1406) (w 0xf544ee8b4912ce 0x2214441888b111e 0x30a62e088931112 0x2234565841f0e31)) (q (w 0x2254292852f0bee 0x1041f5830b0082 0x221444a8c290e33 0x30a644388931112) (w 0xc6c24a814513b1 0x2d442fe82810882 0x16241c282210a4a 0x167c440832d0b1a))) (q (q (w 0x11dc3aa8b010cbe 0x220c44584df09c6 0x27661ea8605109e 0x30ae2c4823d0b61) (w 0x14943be8c2d8b1e 0x108c21085fd0e02 0x131c28d84410886 0x280c3bb89c513b2)) (q (w 0x2d244b3868113da 0x222c1ea866713ba 0x18142e088971106 0x276438c888e93b3) (w 0x222444288871852 0x2f0238cc893112e 0x6bc5784c298b3e 0x30be397845295e3)))) (q (q (q (w 0x30c626f8b770cc1 0xe34446852f17f5 0x2fee1858441092a 0x19da5c6c73d1719) (w 0x16342668051017e 0x2ffc33b4c3387aa 0x14a42fa80c107ae 0x1d7c5c6859f1866)) (q (w 0x138c27087050e0e 0xe341c4838f09be 0x271424a84970a36 0xc3450187770e3a) (w 0x27745a4896713da 0x220c4458891084a 0x221c2248885109e 0x131c1ff851a971b))) (q (q (w 0x27b450189c5092a 0x2ffe4ee8b4912ce 0x24dc1cbc021072d 0xc7261ac425080e) (w 0x754440832d046e 0x18143058b010cbe 0x30de26f884f1116 0x14a461b84bf0bdd)) (q (w 0x1d7c61a83d50986 0x159c35a87050e16 0x172c2e7855f0ad2 0x138427188831116) (w 0xc343338681084a 0x1e144b3871d13ba 0x78c2a94c3592de 0xa2c31f89a90aba)))))) (q (q (q (q (q (w 0xd6443f8a671102 0x294a61bc83306ba 0x102c211804d010a 0x15742a88387080a) (w 0x133422785e70c72 0x149c4468c37091e 0x167c2c4858d070a 0xf5442788831116)) (q (w 0x123e2f285850a6a 0x15aa61bc5b3111e 0x30ee31c8c39841a 0x149c2f38c3d9302) (w 0x30b461fc9dd129e 0x1ad4380876d0efa 0x1ddc1ea8b17088e 0xa2c43f4c2d9692))) (q (q (w 0x1622620c35d1102 0x16cc44783d50a4e 0x11245ff4c438b3e 0x311e27e8384988b) (w 0x1654624c3cf098d 0x312e185852f0882 0x2e32626cb331121 0x224444a8c350922)) (q (w 0x121c6104b8d910a 0x17945c6859f0eaa 0x2ecc4494b8d89be 0x225c4428c4d171a) (w 0x146c210848e971b 0x2714370894f0eee 0x27745a4871d0e82 0x11c424289670cce)))) (q (q (q (w 0x225c2d98385111e 0xd4432e448f912a 0x18e40d786051026 0x9f413d855d1792) (w 0x109c3e885df0bb2 0x27144a7851b083e 0x225c4b389dd1626 0x2b8e2428ae29767)) (q (w 0x123e44a848f1765 0x2d243bb8b9f0b11 0x6c428e4b9f87aa 0x188423e8b9e986b) (w 0x167c020888f070a 0x31366258aca973f 0x128c0c983871849 0x2c5c26584410262))) (q (q (w 0x44c626888f07aa 0x69c28d8833083e 0x2c4c501871d138a 0x2f22089cb4912ce) (w 0x44a612c27d04f6 0x2b8c25d84b3173e 0x22142478893173e 0x44e4448b8d112e)) (q (w 0x1b844a78777186d 0x27745a4871d0e82 0x3082247c9670cce 0x17942478b9f95c6) (w 0x1dd42c4448f912a 0x1fc429281b105f6 0xcb438c89570bfa 0xf54310847d0cbe))))) (q (q (q (q (w 0x167c020888f070a 0x224c4448885112a 0x2b8c1c24719912e 0x138424787190eeb) (w 0x2e3408984df09c6 0x44e44b8889110a 0x30b2247cb250999 0x1c6628d84230842)) (q (w 0x2df25c6c1b106d5 0x81c31d4c2d8c0e 0x193261bc5690ba2 0x13945994c4f8b42) (w 0x182c17a898098a3 0x159c134870503aa 0x10942e585cf0ad2 0x13842718b310cfa))) (q (q (w 0x12f41fe811298a7 0x167c6294c5598a2 0x31541c185e51842 0x10944b389c51722) (w 0x314444b8b3309be 0x222c441884f112a 0x314e3be85ac98a3 0xe7c62ac5730aa1)) (q (w 0x225c2d98bb298af 0x31662ae8aa89767 0x181c62dc6390c9a 0x27ec4ee894f1766) (w 0x271428d841f1692 0x169c0ea4bb392ce 0x193432882b3041a 0x181c58887050c72)))) (q (q (q (w 0x223c58b8719088e 0x146c21184211766 0x2d244e2894f13f6 0x220c445896713ba) (w 0x31444488895109e 0x2ece29285f08e33 0x1f440dc8b350fe1 0x654290841f084e)) (q (w 0x223462b8c5d8226 0xff42d98c430a6a 0x271444b85e5097a 0x3082621c89512ce) (w 0x31860898c5f8706 0x3182631c897032a 0x148421387d10372 0x318644b83fd18c6))) (q (q (w 0x6c4290841f1669 0x12f46218c610fe2 0x22544b389c50bca 0x16cc619888e9887) (w 0x30ce42788830b3e 0x1c1c6198c5f18b9 0x125c24a838f0712 0x1ddc62188870892)) (q (w 0x1d044e286f9129e 0x199c4ee8b490f0e 0xff4441888b12ce 0x137c44a85e5097a) (w 0x139c40984e109c6 0x224438c84e5112e 0xe7c2a8471998a2 0x223a621c52f1867))))))))) (q (q (q (q (q (q (q (q (w 0x14bc62b4c5187aa 0x317e063845298bb 0x31861e183bf0bb1 0x318e2ef83c90bb5) (w 0x102632c34303a9 0x317c2634c6798ba 0xe5c2024c5f955e 0x15946324397880e)) (q (w 0x317c29583ff0a86 0xe04382872b0ebe 0x146c308860f0842 0x27ec4e2864d0ca6) (w 0x2d244b387651406 0x225c44683b113ba 0x16142d98c670082 0x224c42788831116))) (q (q (w 0xe1262fc59f0922 0x12ac3f84c6988e2 0x30bc63481b118d7 0x146c06384230842) (w 0x2c4c50189c50996 0xf5458b8b4912ce 0x220c4458c5f111e 0x107c6264c5f8922)) (q (w 0x259c50189c50a36 0x224c44a8c5f1692 0x313659988910e32 0x146c20f83cb0bb1) (w 0x317c6268967138a 0x225438c8b331122 0x11d46118638989b 0x107c2118421185e)))) (q (q (q (w 0x2714265851b018e 0x2d244b3894f1406 0x223c1ea8b1713ba 0x222c2488c5f189a) (w 0x224438c88951106 0x14bc5d14c239666 0x132c025840a985f 0x152401183d70cd2)) (q (w 0x21843af852b0932 0x271428d84210e0a 0x27b43b28a030e3a 0x112c4ee8b4912ce) (w 0xf5e1c68bff0886 0xec46178c4d911a 0x16142d980410706 0x224c42788831116))) (q (q (w 0x110459988910e32 0x317e611888717fe 0xe3c24c801d0815 0x108c2108b2f18db) (w 0x132c2c6851b00a2 0x280c3bb871d138a 0x27745a4896713da 0x167c62f888f07aa)) (q (w 0x221c5ff884f1116 0x14bc4464c5f9846 0xc2c1d883eb07ae 0x213c441888b0b0a) (w 0x110444984bd07fa 0xe340f043d797fe 0x144637c40b0b1e 0x1d7c63686690096))))) (q (q (q (q (w 0x108c210870510c2 0x1c744e284cb0a36 0x259c4f68a030eee 0x223c1ea89dd1692) (w 0x112c2218c5f07ae 0x222c611888717fe 0xf5e38c884f1106 0x223a611c1a710e9)) (q (w 0x14bc2ca4c5f92aa 0x223c621804098e3 0x1ad4385839707aa 0x167c2e5855d0ace) (w 0x223424888831116 0x31ce29783ea9887 0x310c1cb8c5107fa 0x124425e8895111a))) (q (q (w 0x1ad43858891084a 0x185a621c8831116 0x2584628c63f056a 0xe043cd8c430abe) (w 0x19f45c881130762 0x2cc44a7871d138a 0x224421289dd12ce 0x22541fe88831116)) (q (w 0x139427084e3097a 0x2e4638c889307ae 0x121c621c4590bf9 0x16242928c57070a) (w 0x167c633888f07aa 0x31d60f7855898cf 0xe142ba8a67073e 0x18143108bc91302)))) (q (q (q (w 0x19843aa835306a2 0x137c5a4877718ce 0x139444b84e71026 0x2e4438c8893112a) (w 0x18846214c6787ae 0x314662886389887 0x260430b82b906d5 0x31aa63bc6670df2)) (q (w 0x146463b8c6b85f6 0x1e6c6288541080a 0x310c1c283b10702 0x223c29883d50b12) (w 0x220c445859f0b66 0x225c27084e31126 0x1ddc4ee894f09ca 0x22344b3871d1692))) (q (q (w 0x654635811298ef 0x107c56f4113912a 0x1574089852106da 0xcb430289810c72) (w 0x271463b86610eaa 0x27744b386f9129e 0xff45c88c670cce 0x225c26f84bd112a)) (q (w 0x44e38c83d709ca 0x2b7e24a84bf126d 0x22340f08baf18bd 0x222c382875f1126) (w 0x31442ae838d1106 0xe1c1c483810f36 0x27b44a7871d15be 0x220c44589dd12ce)))))) (q (q (q (q (q (w 0x2e4627084e509c6 0x1c141d889d90e6d 0x162429281e10ebe 0x167c2d9888f07aa) (w 0x138c1fe88831116 0x224c272889709c2 0x221c5c88891111a 0x225438c83d70226)) (q (w 0x2d243bb89dd129e 0x299c6308c7493b3 0x2f244c083850aea 0xd4c1a886050c42) (w 0x137c4ec86610eaa 0x225c44984e71026 0x2e44448888d09ca 0x1c641eb8113110e))) (q (q (w 0x163444749d9912a 0x21425d7c59f0b66 0x2ebc3308c31065a 0x102c2118b2f009a) (w 0x12fc2608c6d080a 0x27b43bb871d092a 0x27745a489670d02 0x22444ec838d0cce)) (q (w 0x222c08988871722 0x138c26f8895109e 0x1c641eb84e5112e 0xf5e1cf85588227) (w 0x2c7a38cc6230bfd 0x27661fe88518b66 0x80c00c82d103d1 0xef420485470c7e)))) (q (q (q (w 0x1afc1c084230ac6 0x253c3b288831116 0xacc3828c648407 0x18e4327820d0ac6) (w 0x1cac22a86071622 0x276444b84ef0406 0x213c441888b0b3e 0x27ec4a784df1112)) (q (w 0x11044b3871d1692 0x125424c80c308e6 0xef61c689dd13da 0x1afe1fb83f30809) (w 0x17642ed8c250879 0x18e42ae8c210706 0x198432d8605058e 0x1fc33b4b91912a))) (q (q (w 0x102420287d1009e 0x220c2ec841f0872 0x107c565407f909e 0x7433b4c258a7e) (w 0x317e2048405009e 0x30c62f807f1849 0x221c1c68499092a 0x158c3838883109e)) (q (w 0x225c30386390aba 0x1cac22a85e51722 0x30c1de86bf0406 0x1c7424a849908e6) (w 0x27744b389ed129e 0xff4441888b071a 0x221c26f8113112a 0x83430b898080ff))))) (q (q (q (q (w 0x1e74628856b03a6 0x253c35a87050eda 0x2f042a841d393ba 0x80e2b9838707fe) (w 0x11c42398385092a 0x1704441888b03a6 0x1ddc4ee89ed111a 0xbe40ea43bd9692)) (q (w 0xdb41b782ab0682 0x222c132827d1792 0x17a42c54617909e 0xbe413882370632) (w 0xcb41a5888106da 0x18fc5e486050cbe 0x17842ae85750c72 0x1b2c3a284f50c2e))) (q (q (w 0x222c35a87010e0a 0x1f442e084df1106 0xe1c2a846178c8a 0x11cc1c284950ae6) (w 0x14d430b8bc188e2 0x16cc44783bd0bca 0x1be444686450b72 0x253c4f686670d02)) (q (w 0x167c5a4877713ba 0x2f1c4aa43bd883e 0xe0c2b98b39185e 0x126406184548c2f) (w 0x16241ff8bc7892a 0x78430b8041111e 0x107c2cf888d1126 0x181c61d8b108c2f)))) (q (q (q (w 0x1db43af87290c2e 0x13ac35a870510c2 0x109c28c83bd112e 0x220c44584230842) (w 0x17044438113112a 0x27744a789ed00fe 0x27621decb490eee 0x74c1d8838508ba)) (q (w 0x19142e088831116 0x3f443c46179126 0xf6433a887981fe 0x15ac29287710b12) (w 0x941c3820d0aa2 0x12544c086390ae6 0x11cc23b8385092e 0x220c30b847106fa))) (q (q (w 0x22342e084df109e 0x1ddc4ee894f13da 0x16cc447859f1692 0x12642268c5e86fb) (w 0x1d243808389092a 0x2f042b5c4f50e8a 0x222c1be85e50a6a 0x2234444884f1106)) (q (w 0x191438e89dd13da 0x271429081af0b66 0x1574628437d92ce 0x78435b85510f32) (w 0x30fa30bc525111a 0x64a3a4c44d1806 0x5f60be883302a2 0x185c3a4849701da))))))) (q (q (q (q (q (q (w 0x16241c38079009a 0x1afc2038c6d175e 0xdf41bd837f07e6 0x16cc44781af1026) (w 0x222442788830c8a 0x27744a789ed0b82 0x167c38e8b490eee 0x259c4e28521032a)) (q (w 0x115462f872c86fb 0x115624a84990186 0x14bc4478c190b11 0x27744a78441164e) (w 0x224c4448b490eee 0x15cc4aa4749870e 0xf642c449d98082 0x21e433b89d9111e))) (q (q (w 0x1d7c0f08749092e 0xe241c787050e0e 0x222c4498455070e 0x27b4446884f1106) (w 0x1c745a4877713ba 0x193a593c59f12ce 0x2c9c3038b1106ca 0xdf444b84ef09d6)) (q (w 0x44c44a83bd0a42 0x27ec03f888709be 0x167c4b389c51692 0x27642c4888e86fb) (w 0x7845e3838707fe 0x1c14430875f0e52 0x2234441888b0846 0x11521dec8930b3e)))) (q (q (q (w 0xdb24ecc4230712 0x157413286390c96 0x107c28c85d90bbe 0x27744a786670df2) (w 0x27744a78c3c964f 0x65403c817c9783 0x54426d417d81da 0xf6443c86769807)) (q (w 0x101c1e78c71111e 0x191c3a4849702fa 0xe3c59385211782 0x13cc0f08bc71026) (w 0x74c3b6875f0e52 0x1ad4382870710c2 0x22342e084df1116 0x27644448893138a))) (q (q (w 0x27744f689670e3a 0x125a593c883109e 0xe1c0be86170e92 0x1afc4098521080e) (w 0x13c41fd83f707e6 0x137c4448b2709de 0x27744a789ed111a 0x185e4b389c50e3a)) (q (w 0x1d2635a876d1781 0x148424c817d0811 0x204c3a484230712 0x225c27984ef0c0e) (w 0x222c30b85e51722 0x222444a83fd1106 0x170444384df0226 0x27744a789ed00fe))))) (q (q (q (q (w 0xdf44b389c50e3a 0x15641078bc88c2f 0x15742ed835306a2 0x125431c8661070e) (w 0x11cc23b8813112e 0xdf430b84ed09d6 0x22544ee89ed129e 0x1fc446888709be)) (q (w 0x15d4630895480ff 0xb1c3108bc9070a 0x198432d89fd0492 0x1cbc5e3437d8b66) (w 0xc2c1d883808c2f 0x12545e384410e56 0x2c9e44988831116 0x30961c2845d0615))) (q (q (w 0x18f261dc15109b1 0x2e0261cc6391872 0x30e261ec4d902a2 0x286261fc6b50eda) (w 0x8fc32740d381a6 0xab40ea85ab0b9e 0x1c143af85290be2 0x2c4461b86390ace)) (q (w 0x27744a7830d0c0e 0x2cc433e8b4913f6 0x172c32386388b57 0x2c9c1c38954986f) (w 0x222c2c285ab1126 0x27744f6884f1106 0xd9c5884c65911a 0x7544d7822298cf)))) (q (q (q (w 0x2ec42c583d9046e 0x16842e78c6703c2 0x213c4458c65111e 0x19f45a489fb0eee) (w 0x157c3af88911662 0x159c38087050d8a 0x13ac61b855d0ad2 0x253c441888b09de)) (q (w 0x1484598867d13ba 0x22442128967138a 0x31961b385ce986f 0x6bc2b58c6b87f6) (w 0x109442788831116 0x222c0d7856a98ef 0x2f222b5c84f1106 0x1cf432f85b706a2))) (q (q (w 0x55450c4c798c0a 0x15640f78c7898f7 0x125c2f582d510fe 0x204c203838702fa) (w 0x137c27883f30d7e 0x260431f855d0ad6 0x199c370888918ee 0x1c744ee894f13da)) (q (w 0x27142908b310cfa 0x31e644b842512ce 0xe1c5fd83cb0aa1 0x31e444984550a5e) (w 0x27744f6884f1106 0x224421289670e3a 0x2254443807f186e 0x179c24b4bfb8226)))))) (q (q (q (q (q (w 0x204c203858902fa 0x15ac27883fb07e6 0x27b44448c771302 0x1c745a4877713ba) (w 0x27142908b310cfa 0x13d22b5c42512ce 0x31ac3a2c7010e8a 0x220c4458c6b835e)) (q (w 0x222c0d7874498ef 0x11042fe4c799106 0x16240be8525092e 0xfec1f98813080e) (w 0x26043028c7909e2 0x15ac44989d918ee 0x220c4468bfb111e 0x1ddc4ee89ed109e))) (q (q (w 0x2cc433e871d1692 0x10944b389c50a42 0x221c03f8c371122 0x15ae0898889112a) (w 0x1d9c24a85e708a9 0x15ac29f838d12c2 0x44c44a884f1106 0x253c4f68425110e)) (q (w 0x22444b3871d13ba 0x14942a8456b80fe 0x303c26d4bfb8bde 0x299c4af81f51066) (w 0x157420383cf0ab2 0x260431c838702fa 0x204c24a849705b6 0x15ac276847308ee)))) (q (q (q (w 0x253c38e89c50a42 0x10944ee896713da 0x2254443807f1122 0x1fe26f81131112) (w 0x17c42f780c908a1 0x118c62e830a8ad7 0xea45618558986f 0x13641f481551432)) (q (w 0x286263bca4109aa 0x135426d846502b2 0x14d42a883a918f3 0xed420283cf18ee) (w 0x18e41d884230aba 0x222c2f286070e92 0x1c744ee894f1106 0x31de29f85c112ce))) (q (q (w 0x2c7a63ec1150945 0x31dc4498463186e 0x1fc26f889507fa 0x13ac27781131112) (w 0xdb261bc4f31026 0x7541a1864f0486 0x213c445851905ea 0x101402783e098ef)) (q (w 0x150429383e18812 0x1c543948c770ad6 0x158c380870510c2 0x2c4430386390aca) (w 0x199c37c88831116 0x27ec4ee894f061a 0x13bc4b3871d1692 0x255c3f84c7789d6))))) (q (q (q (q (w 0x20c33b80ef18ff 0x146438381850306 0x213c441888b0846 0x320600b84eb09de) (w 0x6841c38c7d0fe1 0x28646408521080a 0x54403381551066 0x135426c83cf0262)) (q (w 0x13cc40984df08c6 0x109463b874898fb 0x13bc441888b0846 0x22323a4c60709d6) (w 0x124444a8c3718ee 0x1c744e28c7d1126 0x1fc33386ad12ce 0x173a61bc1131112))) (q (q (w 0x25842d585a118ce 0x1d242908c371122 0x13ac63e88930c0e 0x213c441888b09de) (w 0x12440898889112a 0x253c33386ad00fe 0x259c4e2871d13ba 0xda2d5cb310cfa)) (q (w 0x47404683a10076 0x6140f18833181e 0xffc20087d10a92 0x4c40d78521084e) (w 0xf3c1e984db0e8a 0x149c2f785890c12 0xe141d88c57111a 0x14d458f844108ae)))) (q (q (q (w 0x2e442cf85b3111e 0x22541fe88831116 0x199c356807f09be 0x27744a7830d0eca) (w 0x259c4e28b490eee 0x44c44485ab112e 0x159c635403b8bca 0x220c44589810c72)) (q (w 0x2cc433e89dd129e 0xe864b389c50a42 0x7542af870d072d 0x6bc3a283f304d2) (w 0x172c2e785690ace 0xe84305873d0b3e 0x137c42788831116 0x1484598867d0e3a))) (q (q (w 0xe5e4b389c5084a 0x295c610859f18c9 0x1094290839708e2 0x22542f2803b1122) (w 0x253c03f849109be 0x19f44b389c513ba 0x44c2d588971662 0x15744dc8b1e8077)) (q (w 0x1c143ce8c51072f 0x222426f88831116 0xe5c31c43a1912e 0x108444883a108ee) (w 0xff420f8423084a 0x118c44b84df112a 0x2daa1cbc8891126 0xe86524811d022a)))))))) (q (q (q (q (q (q (q (w 0x148420283870946 0x13641e78067072e 0xec449846309aa 0x253c38e89c50b56) (w 0x1fc26f89dd12ce 0x162201dc1131112 0x220203fc3fb07e6 0x19dc32f8221069e)) (q (w 0x222c61f87070c0a 0x2fea1cbc84f1106 0x11c430483850ae6 0x22342c68879072e) (w 0xe1c1c6838f07fe 0x204c2208495092e 0x16cc44781af163e 0x2cec44b8b910b3e))) (q (q (w 0x271428d84230842 0xc344a7877713f6 0x2d244b38b1313da 0x222444a83fd13ba) (w 0x2ccc44888870226 0x2d821c7c5e50076 0x2cec44b839789f6 0x2c4c4a789fb138a)) (q (w 0xe3c4ee8b4912ce 0xec0898889112a 0xf4e33c8772871f 0xacc10683b1180d) (w 0x18e431e8737048a 0x213c445864d0ca2 0x30922d5c88d112a 0x2c9a386c9550ae6)))) (q (q (q (w 0x1c342d583870c1e 0x221c44488950a5e 0x16ae448888d1126 0x1dcc2d382b30cf1) (w 0x19343288639041a 0x27744a789811782 0xda2386cb4913f6 0x75417c863f0416)) (q (w 0xffc2c486490b4e 0x1d7c39481e1178e 0x1844307870510c2 0x222c2d5888f0e1a) (w 0x22541fe884f1106 0xe3c59988870226 0x253c4f686670df2 0x2d244fd877713ba))) (q (q (w 0x271428d84210846 0x19421ffc03b12ce 0x2d244fd898106ca 0x16ac30786168b57) (w 0x220c44583ff071a 0xe3c4438113112a 0x108c4ee89ed1626 0x259c4e2851b0842)) (q (w 0x21d453343ff8076 0x80a2d5c981034e 0x196c24a83850b3e 0x223c2d5860508ea) (w 0x22340e9837d08e2 0x2c4c44988831116 0x2d243bb89dd13da 0x271428d84210846))))) (q (q (q (q (w 0x2ccc448889712ce 0x5f460c840a83a7 0x126422081af1026 0x2c4c0e9838d092a) (w 0x259c38e89dd13da 0x2c4c1ff8897072e 0x222444a8887071e 0x31fa089c03b0226)) (q (w 0x564281417d8362 0x5f458941d3957a 0xdf632a85d88407 0xee089803b0405) (w 0x1d62089c9c70a39 0xe0c185438f97ca 0xe0c0e94397985e 0x74e231830b07d2))) (q (q (w 0x2af21ffc607189d 0x2fdc63845ab82b2 0x2340c946498a5e 0x204c3e8811102a2) (w 0x6c40d781b30fe2 0x154a386c833032a 0x2bc239bc55b0786 0x13cc5d347498666)) (q (w 0x56c0b088131066 0x21e60418a5290eb 0x26e24b0c6db0305 0xdba524c3c70796) (w 0x35c2364af18dde 0x66c1b64b3b89b6 0x2ce25b5c35d1066 0x4c44f44b918796)))) (q (q (q (w 0x25525d3c4d90c02 0xe3424a4bc18782 0x3066220849497ef 0x303417c826d06d1) (w 0x194c32886110c1e 0x16a62d485ca985f 0x316a61bc5731671 0x136a627c9fb129e)) (q (w 0xfb426d4c5b879e 0x2c7c236800f01ae 0x3196302898087db 0x2a064c08a8106d5) (w 0x13cc2c88c031025 0x15c44e58b8b0bb2 0x319e25783849807 0x2e246014c6b8076))) (q (q (w 0x110461d4c039066 0x27b427984951026 0x31de1c689dd1626 0xd742908aeb071d) (w 0x2234601841f1712 0x20cc1fe8c6b18ee 0x297a1c7c03b0922 0x1fc4377828b01f2)) (q (w 0x12c41b6887f15d6 0x225c4198b8906ba 0x15ec2f082651126 0x225c1c783c70076) (w 0x14821c7c8331732 0x10944bc4a5f938a 0xe3c601c8911733 0x319e2588c66871f)))))) (q (q (q (q (q (w 0x31de0d88c6b8fe2 0x4440694c7f8076 0xfa420380790326 0x54426c84db079e) (w 0x6bc0d888130fe2 0x2cc44e480d3832a 0xe3a640c891084a 0xb941b5438f98fe)) (q (w 0x13e4258838498ff 0x6c40d787f11026 0x321627c83849907 0x137c5898c830075) (w 0xe121c7c38f1907 0x18143214c878952 0x27ec1b5865105ca 0x147c3ac874f0df2))) (q (q (w 0x8924e5c9cb083e 0x8dc362c6b10d8a 0xdb4028820705ce 0x1be418c831b06d6) (w 0xa2c5a4866713aa 0xd641ae888110fe 0x224c427888b1712 0x322644b85851066)) (q (w 0xec64481b1172d 0x272e2b889ca972f 0xe3e1c78b97110d 0x15c42ec86271275) (w 0x318a5cbc5b31506 0x189c196838510d2 0x21a62d98a830cc2 0x21fc14583330635)))) (q (q (q (w 0x32261ac835d1102 0x271437c886916cd 0x21a601d89670cce 0xec4198b971901) (w 0x6bc5ba822c96cf 0x16542cb83e90492 0x34a5bac5b30cc2 0x27245ba8891084a)) (q (w 0x21a45b385331662 0x26e2069c8891066 0x107c21288910af6 0x21a40d7851e90d3) (w 0x13ec4098967138a 0xe3c06984df1516 0x176a069c8890076 0x76c107838f8b7a))) (q (q (w 0x154c1ae803503ee 0x15b25b3c5710aa2 0x2d9c6014b759802 0x2f842fa4b978076) (w 0x220443f828b0636 0x20cc5c4835906ba 0x17bc323858897c3 0x136426d8441079e)) (q (w 0x3006279881302a2 0x2d2418689d517c1 0x300e446852713ba 0x223c4198889172e) (w 0x34c29a8893112e 0x22445b38c02972f 0x223c419803b084a 0xd9c1694c81912e))))) (q (q (q (q (w 0x193c43f85e903c6 0x2e241ae8be10aa6 0x173c2ae8be19066 0x27544fd867d0b96) (w 0x2d24598867b061a 0x223c44885a113ba 0x225c419803b16ce 0x225c4478c031902)) (q (w 0x14d44448893172e 0xd40fb4b9781a6 0x15441ae8a271807 0x2c7a640c5710aa6) (w 0x3102645c5f50882 0xf3c53f4c4186b2 0x29fe26c84db0882 0x27741868c411915))) (q (q (w 0x2244640888d0a4e 0x223c1fe841f084a 0x300c2a84c818076 0x32044bc4c038aa6) (w 0x320644485351126 0x16ec2be83050c85 0x196c1a882531792 0x11042f986050cbe)) (q (w 0x1fc40d784d91026 0x1c340d88c41181e 0xec4ee830d1066 0x20cc5cb8c811126) (w 0x222464180d31112 0x28642328aee81a7 0x2e5e2a88553006a 0x2e5c2c889bb0bb1)))) (q (q (q (w 0x15c426c84db07d2 0x2e5e25283849377 0x154c01a8aef0782 0xb943214c818aa2) (w 0x99449d848706de 0x271c2c885db0bb2 0x11b2641c1a70a42 0x135406b847d190e)) (q (w 0x16446138c82990f 0x15c44dd8c81190e 0x257a4ddc03b07fa 0x27144dd8891084a) (w 0x3f424d49bb92ce 0x15ec1c24c27889a 0x108c21088789907 0x1254202840b088a))) (q (q (w 0x21e61c68c6d184e 0x1252643c4a9172d 0x221c1c688791836 0x213c441888b190e) (w 0x27244dd888d1126 0xec4ee8b3113da 0x8b24ddc88901a6 0x15dc2a84c1b80ca)) (q (w 0x30ce2bb8c329917 0x2e2a646c4eb0a35 0x306a5c5c5510782 0x27144ba43298652) (w 0x34c4dd84df12ce 0x2cee59d84d49377 0x28c62db8a310cc1 0x10944b389c512bd))))))) (q (q (q (q (w 0x107c4ef85209837 0x17640d3832d04ca 0x16cc2b886610bb6 0x323e60d889093bf) (w 0xca651883290b39 0x2dd2518c33506d5 0x55426c4b758416 0x324e19a836c9923)) (q (w 0x21e2640c5711901 0x2ff243cc7870e3a 0x190a5fec55d0c82 0x323a64ac62905fa) (w 0x320601d83fd1902 0x8c0f486750d81 0x1e2424c83d9040a 0x21e42a18549184e))) (q (q (w 0x213c441888b071a 0x1c1a102c7870a4e 0x321c443487988e6 0x259c4ee8765040a) (w 0x224c01d8c81111a 0x26ec447853501a6 0x18a41a5865e81a7 0x1fc410d887e840b)) (q (w 0x136a10dc30505fe 0x86c5e443298652 0x88e36182228437 0xc342f746c38ce2) (w 0x15742a849bb93ba 0x31042fa4c278b96 0x323e1a986609903 0x3e443f4c978b6e)))) (q (q (q (w 0xf3c2cd4c998fe2 0xbfc1828c988b37 0xd441a98bc89933 0x88422786769937) (w 0x30c43838881091e 0x220c44584e309c2 0x16242cf858f109e 0x111e2238be2889f)) (q (w 0x12b43f881b11655 0xec6228887091f 0x2f8e06984e51126 0x2fd6076811f17e9) (w 0x137c2738c971025 0x327664d8664992f 0x137c273859f1026 0x1e142128b330b96))) (q (w 0x15c42bc896f1122 0x225c069855d0c82 0x277a64fc03b17c6 0x306c44889b9158e) (w 0x2f8c44b8c9f0076 0x13bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(23,114363102478471),(29,136351119556687),(32,1094505017351143598),(33,92368641532038),(34,109412682498185),(63,1630361895557636173),(74,4612194984015461744688),(75,113810124980367),(85,508966138500857936),(105,1089966773644247119),(137,176477925244960),(146,120410819150026),(171,707150362641645626),(178,986403780672577675),(190,14429831201),(223,80273610948643),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(233,623995230714338377843613221003),(234,14905419600110310195234),(235,95117554827398),(236,99515601338502),(240,194621209362531),(244,1324087979945549830),(245,1324114368224616454),(251,819750800968704134),(252,1035927981128999046),(253,423370803921633306),(257,118209177698396),(258,1139547609687875765),(269,5050778083531883650531360825278534),(273,1751932143837470730),(274,1342130966025822218),(278,837765199746654346),(279,1053937981860438154),(280,1053944578930204810),(281,1053944579064422538),(328,11289668611578937106450),(329,11289920813158069854226),(330,11289920815357093109778),(337,837769598330101906),(338,1089973376620331187),(339,1089973376486105234),(340,1089973376620322962),(349,126034796609696959604080660),(365,8855473078960512729182),(389,1094503916161794222),(390,3449203),(404,76473229078274415552708782),(446,9335156015712461103312),(448,14794739153262386675778),(455,9298244509318241452204),(457,12027664488512367419398),(458,12027736546106405347334),(459,76171477315286115515252910),(464,968369587530842145),(470,8486470663288824971398),(478,270911801754519231541222859201601019397073217534943308),(482,1121528813870252208),(489,13318999609771288756258),(491,1044962121573015718),(494,12175256455500821782538),(495,12175328513094859710474),(496,6775141880085588885621298107613254),(501,1062978719844090062),(502,73148646153823890047664334),(511,114852565094406983399596124),(547,2332724719933924086383570313297926),(551,276899940508884174517193856664947793233092460054904838),(552,12470404365078758055954),(553,12470512451469814947858),(554,3813882065134348640283093646355903765662941218),(583,1121514516393205851),(592,7933050325029493072014),(628,37782916783065480691146781),(657,36574175471424533805924369),(660,194620672491619),(661,194621209395299),(662,136355079839911),(664,15705358563),(665,16242229475),(666,16242262243),(693,916177787583101432530488442964),(694,13282196222757367775272),(695,13282196226605859799080),(704,76171477306278366437572808),(717,1062978719843696715),(724,13577366650333038248013),(725,8966104026352293486731),(726,13429734148749316948012),(727,13429788191944845393964),(728,13429788193594314162220),(747,4169450606599028310096),(778,13724918087124272185396),(779,465525221475257473365679089245810938396738),(780,13724936103172250435636),(804,9298253519816232853706),(811,136355885326525),(819,3539038),(820,14351864145614343323654),(821,8486466158039661658246),(822,14499438098204019736582),(823,14647012050793696149510),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,3449143),(830,3481969),(831,3514655),(832,3547451),(833,819750797814071390),(837,3481873),(840,3186967),(843,3514649),(844,3547417),(847,3318043),(848,3514653),(849,3547421),(850,3383583),(853,963869287847886934),(854,3547423),(855,14499591230488700059682),(856,14647165183078376472610),(857,14794739135668052885538),(858,14499591248083033849922),(859,3187043),(860,1139547611231699122),(861,3186983),(863,12322848430735546228806),(865,247605539200120032794440384522),(866,262473513392650549699564290058),(868,3350827),(870,3186995),(873,3350835),(874,3187015),(875,2892087),(877,1292584776276508704),(880,3547447),(881,3383611),(882,423371354281492506),(884,11437373169657520209951),(886,711649014735487006),(892,3547457),(893,3219787),(894,13097638698481107927106),(895,3252579),(896,14647165200672710262850),(897,3285329),(898,14942313105852063088706),(899,15052993570294320398402),(900,3285353),(902,986383984965722142),(903,1035908187906162790),(904,3187019),(905,1089951383434608754),(908,1139544311555596466),(909,4612109407373653966877),(910,3514703),(915,1080944184179867760),(916,3187027),(919,12507342888122402275394),(921,1139544861982810325),(923,127008761258150),(925,3383643),(926,8707854090374562619507),(928,3514715),(930,2515266406971510306941989988876316),(932,423388946467520541),(933,702641815480746012),(938,1099008063128182875),(939,1116972981198831736),(941,1053922586415644778),(942,14362468447),(945,113811131588641),(946,3449191),(947,72544035462844519069499462),(948,11677417526),(951,10551929453568162258970),(954,16980476104),(955,3416427),(956,3481963),(959,2271899778577775247328590166507564),(961,27808651491856696322809878),(963,3514711),(964,47833453879327),(965,43432789884945),(967,1860050425496748114),(968,3416435),(969,3383667),(976,116004785676358),(979,3088737),(980,9150666050926021607518),(983,114363102478407),(984,69822329082286605218234503),(986,72544183036799307500716092),(987,826976288808761382545797021775),(988,8486466158589753508040),(989,51683221176352),(990,423388948615282714),(991,1292566082363998234),(992,1121528814205984976),(993,86441664446133808216096785),(994,2809950),(995,1099011915446534354),(999,810746350761476242),(1015,684627416971264024),(1032,1441184320109936669),(1048,73753441132045579415355603),(1064,76473450488742895968469198),(1066,819735405792378934),(1068,837749804301860922),(1072,14315123807345938333762),(1074,981864992377716826),(1076,76473745627630427685134415),(1078,20106703344301110340738612848971055138),(1080,51681073496096),(1082,106393552642260450390548574),(1084,123314123368387317909225538),(1086,1134987379708313724),(1133,117661569892447),(1178,1504246261309063238),(1179,1504264403250921542),(1180,196819561537571),(1181,1736913),(1182,113813011112078),(1183,932340790109265953),(1184,2629919),(1185,11843233051280771596310),(1186,8634062630277010899082),(1187,10551947470165694996502),(1188,86447346669393529881427990),(1189,238048025903136),(1190,157783677075488),(1191,3449209),(1192,3088705),(1193,136353670635672),(1194,1094503917638443206),(1195,1761433),(1196,3088671),(1197,207264250724384),(1198,4464634535076902141984),(1199,23622975519),(1200,28413151322158912619364374),(1201,8486484160886587252763),(1202,2892063),(1203,3506270),(1204,968389382498762887),(1205,2351198),(1206,423355959239426062),(1207,3383390),(1208,3088478),(1209,3088695),(1210,193520355475487),(1211,2891870),(1212,6308888608),(1213,4464634545523806453830),(1214,1080950781651853342),(1215,2028448957264014187371642338213922),(1216,66528238878776),(1217,3481959),(1218,1914086473058533414),(1219,544999334170386526),(1220,1058466873409683663),(1221,9150666051479267770566),(1222,116562125701262),(1223,1288059732078305294),(1224,116562259992721),(1225,423369154989801494),(1226,113813010628679),(1227,10551947485560669921311),(1228,1080949679992578107),(1229,6937198175252429424169587458105426),(1230,86441664500191847218667534),(1231,1288079525166702606),(1232,14631026783),(1233,226505704210464),(1234,95668115996705),(1235,282280554095039643588122443794),(1236,1396182408629731366),(1237,95663350292503),(1238,1441220604195176496),(1239,14020088512500382261301),(1240,837771247731761298),(1241,139104596893867),(1242,2629947),(1243,4611951761595084128287),(1244,1139543212648366288),(1245,522480785271013458),(1246,1139547611231568050),(1247,1139543212648317130),(1248,11326598117525976858630),(1249,963850593868234838),(1250,3514721),(1251,2892097),(1252,3481935),(1253,616566985867709921997995081760),(1254,119861130018911),(1255,133606434996398),(1256,414381199000338458),(1257,2842939),(1258,3416379),(1259,2580767),(1260,465561775529095293003307329876879500394530),(1261,1040449725382910154),(1262,3440734),(1263,73148683096826886302064671),(1264,11584825526706189361181),(1265,3383607),(1266,544999330613231648),(1267,2629943),(1268,1414228693312036890),(1269,2810167),(1270,3449175),(1271,2810143),(1272,28412966809694823701012506),(1273,3383639),(1274,2547999),(1275,1117010367546572857),(1276,414378999843176470),(1277,3416445),(1278,1094504467595583658),(1279,3383631),(1280,2892111),(1281,3416411),(1282,968388282987126926),(1283,1085494517078237350),(1284,1085494517078286505),(1285,62871780463815627778539664),(1286,990912328639307915),(1287,8486484121853924925523),(1288,138548934582331),(1289,51681073430560),(1290,563001633689305117),(1291,28411823012470417455759374),(1292,95667310641286),(1293,14362591327),(1294,126454441230431),(1295,8633787858466026315806),(1296,8929278060856559296542),(1297,8929278060856559296607),(1298,711649014735487071),(1299,132505111175335),(1300,9150670557827942449320),(1301,8486340030308973068315),(1302,16174882992),(1303,1080977723311128718),(1304,1441220604195176480),(1305,131955691233424),(1306,3383659),(1307,37783396492999086157127754),(1308,1040445877024571527),(1309,968388282986643591),(1310,37782916841616125345742908),(1311,3039601),(1312,120410953375944),(1313,3039543),(1314,968387732895285383),(1315,1855549574514270264),(1316,139104396075209),(1317,113812742193233),(1318,37783396483988588098879544),(1319,1445688469694595098),(1320,34758794281953104350126106),(1321,2028448957264014187361744988487686),(1322,2028404384168011861222355525255174),(1323,1693419988063002680),(1324,9298275992726473170974),(1325,35063091961344752762634262),(1326,1117021357562339383),(1327,235851553046560),(1328,1697955469567909910),(1329,936862532081139847),(1330,136349642858551),(1331,100067236061241),(1332,132505379938511),(1333,14020088512500852293692),(1334,1693419988129865753),(1335,51682885648454),(1336,1058466322848465038),(1337,1085497266394235024),(1338,129207784038539),(1339,1693419987928932408),(1340,1139543212648317098),(1341,13825720415),(1342,129206240657503),(1343,7505387898412236316570225952514146),(1344,96723400612530075793293344),(1345,1139544862318485724),(1346,86871619919896),(1347,100066162106422),(1348,13651108582383788974135),(1349,139103053766856),(1350,1139531116342493384),(1351,136355885498548),(1352,2213861520664204410902),(1353,11678236767),(1354,139102986403957),(1355,990912328639144083),(1356,128653464518751),(1357,11585073225236054728730),(1358,1085481323140268174),(1359,1067481768574460076),(1360,13355960682153647882282),(1361,1950091627960090666),(1362,1085497268072218825),(1363,1630433364417462346),(1364,132506722107501),(1365,132506722107441),(1366,1139545411738575036),(1367,1558314196654440474),(1368,2028463814962558657141726528421898),(1369,262466865186225991416331452422),(1370,1058466323049865370),(1371,14020088508102268911676),(1372,1040445877025054862),(1373,1728712),(1374,1094495120404332698),(1375,1040449725315760270),(1376,114363102093451),(1377,118211594215559),(1378,1810632),(1379,1810641),(1380,968388282987135177),(1381,9150670557827942711496),(1382,2007240),(1383,968389382498336903),(1384,120410819149978),(1385,120410617741466),(1386,1736903),(1387,14832787656),(1388,120410550648986),(1389,1914089222441615402),(1390,16616688732438838669006218255830958086),(1391,6937411062550736729897523099590726),(1392,139104060407869),(1393,16980476117),(1394,391857152744226838),(1395,6308986905),(1396,119861130149983),(1397,100067236315193),(1398,360331405865566240),(1399,117661570228358),(1400,226503153811488),(1401,1585329197549879313),(1402,7637843847213575487627),(1403,3023201),(1404,133605831188693),(1405,1094498968963555482),(1406,1058466322915647686),(1407,118211594494102),(1408,1098981125093302363),(1409,76473561196239931173388491),(1410,157786227572768),(1411,3468402234617380421654),(1412,601705055714328445047319814166),(1413,10551929440923711389721),(1414,2842911),(1415,309513421755047010233657466894),(1416,563016481593081912),(1417,6308986912),(1418,1414162721943052317),(1419,3948026620722459328591),(1420,68725584314442),(1421,127007620407462),(1422,1099011915513651410),(1423,1053963273782313166),(1424,232749654376493142173167042574),(1425,1441220603993653277),(1426,7505387856700126030729720984199195),(1427,56829263616899603234751989685663924294),(1428,13356005721448725102666),(1429,8389353504),(1430,1950089428668399638),(1431,2028466291749516060052333485178886),(1432,3473502),(1433,62128715956303),(1434,113650834045464184061427737),(1435,856686849419560108616812060701),(1436,1135039612953886928),(1437,8929215044004330766538),(1438,157786227474464),(1439,360305564456271894),(1440,86441664356061815668711446),(1441,7933050324479804768394),(1442,1040449725517127830),(1443,16617195862012035563948715911726358534),(1444,3407966),(1445,86441553801710807428620317),(1446,1657386792527913033),(1447,931024610259689542753983062038),(1448,133605831123122),(1449,11678122017),(1450,423355959239458838),(1451,1292563883072307222),(1452,2332709854981049872613224501952534),(1453,14026522716),(1454,508966137829654545),(1455,1657386792527921231),(1456,11678220321),(1457,1585318751183118368),(1458,2515308503280075497729613917339700),(1459,623997044324487282064853680287),(1460,13208413754460270772294),(1461,11806740461567460376605),(1462,51682885550102),(1463,3468397745861227175958),(1464,68725785231389),(1465,1121523315976364201),(1466,2434149150677748508063339809095729),(1467,851283145587925083),(1468,423371354281426970),(1469,563013731404709948),(1470,563013732344250460),(1471,86444616281004057234194446),(1472,11678236705),(1473,133605361344712),(1474,70126220951341723301773511),(1475,128657491845263),(1476,95665900724254),(1477,1044962122311319758),(1478,175925887434777),(1479,1040455772629418119),(1480,1135039612953690313),(1481,936862535235461255),(1482,1139547611231781084),(1483,16711868616),(1484,62128715849760),(1485,104575551798932479471476767),(1486,95667713155129),(1487,1139547061408858332),(1488,133604756594787),(1489,9298276039463033012434),(1490,194071923425384),(1491,777500098112323837167787278395),(1492,7302553858654636807934968194465862),(1493,1053962173532463302),(1494,9334903777290224918555),(1495,109417121813123051345756202),(1496,72544183036799307769167946),(1497,1666456664482406450),(1498,1139544862251368668),(1499,123615875086320927760375818),(1500,67962582286409492337299852447543574538),(1501,123617277192007761833295906),(1502,8523328116589763641482),(1503,134156726853715),(1504,1094503917638443209),(1505,51680804995104),(1506,123616539322239865447612450),(1507,846853145309238580850876645446),(1508,98967724851368),(1509,134156727500883),(1510,134156726722611),(1511,127006881423399),(1512,720663361889615895),(1513,145657470096019569166547312004427082432546),(1514,9298280541963685781712),(1515,968374536876777610),(1516,12175256455500821782571),(1517,7343049349592778218679346689310795),(1518,96722146026786174462787616),(1519,120960977158227),(1520,19084657603967005449409958289702472807698529916705566504525854),(1521,1089966775724654671),(1522,238048294404128),(1523,69521130771167260804972683),(1524,70730646931632093585334472),(1525,157783945576480),(1526,114852565067372739238002739),(1527,12282347578),(1528,5030631862747316550525973561008210),(1529,680095222927187994),(1530,708166688986333843892734263322),(1531,12618036868861838114895),(1532,9298240006267967594703),(1533,111834198644043773251575890),(1534,111230510578571596190851152),(1535,3468402267056731996239),(1536,503678055072470576503757586962286996373597),(1537,8560329705972183711912),(1538,9335137998015014060238),(1539,2271889873848535090615370251567138),(1540,2765621837830279283924554691233577315851018334),(1541,66196474086762586370695314),(1542,20771479616325677961960456857401491490),(1543,986383986577334406),(1544,13577366650333239771216),(1545,9335174029561348980949),(1546,120960977616923),(1547,1139547610761887957),(1548,1540347077346385990),(1550,563001634427633696),(1551,1139545411738632373),(1552,9335169527061367455956),(1553,12282347553),(1554,1094503916765773998),(1555,111229698818230312906883152),(1556,1630433372470599754),(1557,7383693401798483610300883088785451),(1558,4612231017211466858588),(1559,517282369375258677201055587897399556145186),(1560,9335115453625107456091),(1561,1121523315976626377),(1562,193520355475481),(1563,9298244509318174605513),(1564,113652309244507547402813512),(1565,990912328638914717),(1566,8117553796210995994657),(1567,62476170260689030679343860028145205314),(1568,95668182868019),(1569,1139544311555875029),(1570,4243174525901812195407),(1571,139103053611165),(1572,12766061181414587195474),(1573,57494040027610030316901101398695575643),(1574,21011026356650375228757093453605329548335513092130),(1575,1042471552487252477534620516444),(1576,113652751979878864227467348),(1577,14610325769466728251436),(1578,1085494518957547718),(1579,1085494518957662409),(1580,132505110683753),(1581,120960977158219),(1582,8966203116541158547657),(1583,67963555842068352477073370509482319890),(1584,132506990485703),(1585,132506990485680),(1586,134698295345208),(1587,2039961),(1588,1638485),(1589,16711532568),(1590,103375480425478231448698887),(1591,492787692414939467913191467758467781312526),(1592,1094504467595583690),(1593,8966180598543021719758),(1594,1044962120432017577),(1595,16711532577),(1596,66499000721093871629738118),(1597,8080457616942011859078),(1598,479173073694876228494217124818914558845007),(1599,175934276075552),(1600,13651374328299123392594),(1601,136905372803284),(1602,121510733349021),(1603,2040023),(1604,11585338992043653046298),(1605,1121523315976511686),(1606,1585335794620080208),(1607,1139540462862180509),(1608,990912328638898323),(1609,1441220604195110944),(1610,1139547610493149365),(1611,9335110942878587396187),(1612,9187311810307273973783),(1613,1139514621251879069),(1614,76473561164703735578165405),(1615,8929273597393871028303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107c21289b91121 0x1fc40d889789837 0x306e60d803b095a 0x41c1c4814714a5) (w 0x125c24a84cd017e 0x17d43ca87870e82 0x311429284e309c2 0x306c4438b8b0892)) (q (w 0x31041ac887f1102 0x222c4ef883306ba 0x34c1fe884f1106 0x327c5f188971126) (w 0x3116643803a817f 0x14d464f83fd1715 0x107c2f040bf817e 0x2fe62280be9943))) (q (q (w 0x14942fa87911691 0x306c4438b8b0892 0x223c4ef88331882 0x34c1fe80bf07aa) (w 0x327c5f188971126 0x277e2248bf6817f 0x1e1c4ef8c45110d 0x34c05f888d12ce)) (q (w 0x127418540bf9126 0x255429783c11716 0x2f8e20f85de81a7 0x2fde2bb804118e5) (w 0x10460dca8b1729 0x327e13d85e298e7 0x30da4e5c3351395 0x326c4094ca3878e)))) (q (q (q (w 0x329626f84e70cbe 0x60a653c2530cbd 0x6bc52f4ca981ea 0x10945fe88130f1a) (w 0x15c42bc88911936 0x123e247803a8f1b 0x102c2118421168d 0xf5428d8c6d155e)) (q (w 0x1c743c38741071a 0x259c446888f0e9a 0xf2c2b8830b12de 0x2fc01d884f1116) (w 0x2ffc2208b331122 0x297e272848f110e 0xc2c06983b11899 0x213c441888b0b0a))) (q (q (w 0x110405f85e507fa 0x1d7c6374b4797fe 0x2cbc38280510096 0x31b455784230842) (w 0x1e1c3a087770a36 0x259c5a4874d0e3a 0x2d1c44783d512de 0x221c5ff844314be)) (q (w 0x220c44584e5091e 0x123e05f85e5109e 0x19fc38e8c7d15cd 0x1fc44b789670e9a) (w 0x123c444803b095a 0x30944444a5f817e 0x2ffe2128c1097fb 0x14c41c68c190bf9))))) (q (q (q (q (w 0x2ffc4488571111a 0x25bc4b387850f0e 0xf2c3208bfd111e 0x2fc247803b0aba) (w 0x11525feca5f110e 0x2ccc38e878709d6 0x3046212838d12ce 0xc2c25889ab0fe1)) (q (w 0x1f1424a84990882 0xff4069888d071a 0x297c44380bf0076 0x27645ba47c597fa) (w 0x2ccc64685cf09de 0x10942d08bff1822 0x1c744b787850e9a 0x1c324d5c9670f0e))) (q (q (w 0xc1443f81f7020a 0x1fc424b86430602 0x2c7c0d884410bee 0x137c22a83870ab2) (w 0x220c28d8521191a 0x22242f283fd109e 0x176463483bc8603 0x2e2c180841f0842)) (q (w 0x17941fe888d1946 0x1152180c897110e 0x2aa432643bd991a 0x276620f896f0f66) (w 0x10844ec84eb0c2d 0x17f430283bd0846 0xe3429884950882 0x26ac44883010a7e)))) (q (q (q (w 0x1d3438e87870eee 0x223c4b789671692 0x297c4438bfd0f8a 0x220c4458897091e) (w 0x2fc2f28635109e 0x260c2a143018076 0x12542ff87350a4a 0x11f4235838d01b2)) (q (w 0x2fdc185888d0882 0x186c1fe855d0796 0x1e1c56f43bd910e 0xe344b38b470e3a) (w 0x12f41de80d3111a 0xff405f803b0602 0x2242247cc45110e 0x2d1c24784df1506))) (q (q (w 0xc0401d861b077a 0x12f46228887017e 0x1c5c1bf83e0877b 0x27fc4f98c5f08aa) (w 0x146c4fc874d01e2 0x16dc162821a81e3 0x3c426f8b950cbe 0x190c069888d071a)) (q (w 0x12c41e588690fe2 0x221c1de888918e6 0x213c4418585188a 0xec30d85e507fa) (w 0x2c4a069c0bf0602 0x86e01d80f198ee 0x27cc16a8bcd092d 0x6c41b586ef13c6)))))) (q (q (q (q (q (w 0x326417f87f110fe 0xb941628bc9060a 0xcb4129878d0c86 0x86c26f8b950cbe) (w 0xc0464388870c36 0x17f210dc03b017e 0x2234298838d0f42 0x34c64388870436)) (q (w 0xec05f83010c36 0x2fe03980ae8077 0x17f2069c5b90cb9 0x14bc619421b9062) (w 0xdfe1e787ae8603 0x1374098818f16fd 0x1ab44f984950882 0x1e428e87590e9a))) (q (q (w 0x105420c83870ec6 0xef6443803b110a 0x2ac21f0c3a30aa1 0xf043dc448f80aa) (w 0x11f44c44617882a 0x131c20f837e8f1b 0x1e1c3a0851b092a 0x22144b789670e9a)) (q (w 0x1e86224837f8076 0x1ebe03c809716fd 0x13740988c0f16fd 0xe1c03c84950882) (w 0x1f1620a8419005e 0x1b2a418c24b0459 0x2862138c2710d5e 0x1862365c08f0116)))) (q (q (q (w 0x21a62f785f50562 0x1c143cd875f0a52 0x1d8c20d49ab8702 0x122c240898893b3) (w 0xb7616e81f693f3 0x1b2a4ffc26d0cf1 0x106459d84d508be 0x2aa6609838494bf)) (q (w 0x2ac65458c170709 0x1eba56fc1871065 0x321426d4b478262 0x2dfe21b8b5296eb) (w 0x125c24a80250729 0x3b40c88ade979b 0x5f44434adf80f2 0x222444987a11626))) (q (q (w 0x1d3c627875097ef 0x2ffe030841897fb 0x12ca608c3e70b3a 0x304e2d98a4915c6) (w 0x11043a685250f1d 0x2b1c604851b1316 0xe8c4ed841f078e 0x181c01d888505b6)) (q (w 0x22141f188951126 0x2aec4c4478f8076 0xca2604c3c7158e 0x105429983991516) (w 0x225c60483e313b6 0x1e3e01d88850f1e 0xef23c6c4850f19 0xec44283e316b6))))) (q (q (q (q (w 0x2fdc078878f077b 0x1e344ab89528f1f 0xec44283e313b6 0x16cc61688969813) (w 0x302429985950b3e 0xf8c44980f1112a 0x1e3c01d888517ee 0x61a1decbf7077a)) (q (w 0x116c4198b4501da 0x1e43658091070a 0x136c2328b468f1f 0x302a5a3c3e31312) (w 0x262426d8bf781ae 0x1ebc4ca4c0987c6 0x110409880d7092a 0x26561f1898909b6))) (q (q (w 0xe8c4ed8b870835 0xec44283bd170f 0x181c57188969817 0xf842ae8c178c72) (w 0x1d444a7803b110a 0x107c44988950a36 0xe8c4c583850ba6 0xf8460583c901e2)) (q (w 0xec44283bd0a6a 0x115c08d8b449817 0xb41c28a1903ee 0x276c20d83cb07ca) (w 0xe1260cc2130746 0x1d442e9894f182e 0x107c1e4851b1316 0x156c2ae8c0b1832)))) (q (q (q (w 0x3c444a83a307c2 0x22141de85351126 0x1e844444c0b8076 0x22143b18b128f43) (w 0xec44284190076 0x13640aa8b60982f 0x125450c8a8b0882 0x27641c383a70736)) (q (w 0x1ecc3c383ff112e 0x2244589896f12ce 0x1e8401d8885111e 0x4c407180da87ff) (w 0x20cc59a81850fe2 0xd7437c86ad129e 0x1d4422f82e105be 0xe1450c81f70eb2))) (q (q (w 0x15cc03c802d0a3a 0x154420d89d90426 0x38e01d88850ab6 0x27ec32889751711) (w 0x15745fe86390f4a 0xb7e44b8b390c0e 0xa1c120804914a9 0xc6c0b6836b040e)) (q (w 0x61408183330e92 0x1ab435186810306 0x67428e87590df2 0x57440988811066) (w 0x1364098815502c6 0x2e422f82df1516 0xe9c1cd8a19070a 0x305c1f283ff01c6))))))) (q (q (q (q (q (q (w 0x221442788831116 0x14d444387a10076 0x2a2c44b40e39126 0x174c31c86070e7a) (w 0x103426a42df8aba 0x302c5ad80e285c3 0x38e1de80f1112a 0xe4a1ffc7a70a39)) (q (w 0x151435a80270e16 0x157c21584290c12 0x222c448876705b6 0x1d94446803b1106) (w 0x110425146a393ba 0xf3c03184c70742 0x162a1d0c4150836 0x7542d185cd046e))) (q (q (w 0x18fc2a287050402 0x10ac21486090c16 0x222c44882db0abe 0x1e14293884f1106) (w 0x27743b2896f0f46 0x1d264468b490eee 0x1e8628d841f13b1 0x162c1f8805514a5)) (q (w 0x158c2ec859f0b12 0x111422680230aba 0x152424a84990a86 0x107c3a487a1070e) (w 0x80c4438b130a36 0x221442788831116 0x25bc3a685270076 0x27743b289670f0e)))) (q (q (q (w 0x22544468b490eee 0x1c2a3d0c893111e 0x38c3d047a58d6a 0x1402071c0f1077a) (w 0x9a44ff43bd8706 0x15940f285448f43 0x20cc09881848f4f 0x27fe082818692eb)) (q (w 0x2cd624a838717f5 0x10625b0c0411895 0x2c643658b89879e 0xe64185844108ce) (w 0x5f428e4bfb8742 0x302e1cd830a97fb 0x286418584610709 0x7da60bc3a70736))) (q (q (w 0x2efc2634c2d805a 0x1e7430a4bbf9652 0x310c1c24c458e0a 0xc0629783011897) (w 0x129456fcadf1319 0x2e02626c3a3168a 0x841ca4c4f86b2 0x31a65458aa898bf)) (q (w 0x2252537c38714dd 0x107c1d040f181e2 0xe863a687410a36 0xf9441981b11611) (w 0x45c5eb811f0fe2 0x45e076803b110a 0x221c1cb844106fd 0x126408188329613))))) (q (q (q (q (w 0x19dc5ebc3870122 0xf3c1ed84150832 0x18143e88707177e 0x107c21784290856) (w 0x1d043bb851b0c9a 0x112c3a687b30f0e 0x25bc4b38b490886 0x2c2444785a106fe)) (q (w 0x224442788831116 0x221c01d8885112e 0x2c261f186488897 0x1c440f08bdb1761) (w 0x10ac30788610d6e 0x1ddc28d864d0852 0x25bc5a4874d0f66 0x2224584888f0b42))) (q (q (w 0x222c29f82030896 0x179401d88851106 0x3c444b86351122 0xd943da444b81c6) (w 0x107c21787d117f6 0x1e8c3a0851b0c7e 0x2cac4b789670e9a 0x22342af803b110a)) (q (w 0x31ec281464d9122 0x25a426e838303a6 0x118c1f1830b1312 0x17f430282da83a7) (w 0x222423181d30a62 0x225c01d88850c9a 0x74e22580e301e2 0x754329823f0b99)))) (q (q (q (w 0x15143828201181a 0x18fc29284290856 0x1ecc3b285fd0a36 0x18443a687850f46) (w 0x277422084430c0a 0x222c1bf82db12de 0x22342af884f1106 0xe1c593464d9122)) (q (w 0x146c20f8429082a 0x259c307874d0f0e 0xf8c44882db12de 0x179401d88851112) (w 0x8fc1038678964f 0x10ac38385cd0c7e 0x183c3c287a30852 0x25bc3da85d70c22))) (q (q (w 0x2c9c44785a105b6 0x157c0e988870c9a 0x222c44b844b111a 0x2244071884f1106) (w 0xf2c4c541d381e2 0xe8c29789550897 0x259c1d08b128baf 0xec44283a312de)) (q (w 0x253c5338b4e8743 0x21fc3ac87510dc2 0x2d14076811717fa 0x3c41d0888908c6) (w 0xe8601d888501c6 0x86c22083831335 0xe6c5b0464d8bfa 0x181431c855d12aa)))))) (q (q (q (q (q (w 0x27cc39d894f0c9a 0xec442874d0ea2 0x14bc25e8635110e 0x304460b89d88c9b) (w 0x193428e851b083e 0x193601d88850a5e 0x105420c8bd7165d 0x170c2c483cf07b6)) (q (w 0x1adc3cd81e118a2 0x10ac3e888610702 0x146c20f842f0852 0x1d343d187870eee) (w 0x25bc4b38b490886 0x222c326888f06fe 0x22442f2884f1106 0xec442853f0c8a))) (q (q (w 0xf2420a437f910e 0xf8c612839b12aa 0x19365e7863e8887 0x67440984fb1921) (w 0x1b2c04884691066 0x266e06a84d88f6b 0x1884593c45d0c02 0xf9454583851432)) (q (w 0x106c20c83a70736 0x107c21787d10f6a 0x22244bb851d0a36 0xec44283a106fe) (w 0x38c0e980f11122 0x1474611868283a7 0x2244446855f12ee 0xb6c5d0876686ff)))) (q (q (q (w 0x3c40e9837e85b7 0xdfe17282d283a7 0x1b2c50c83e70831 0x1a0e30e85fc8743) (w 0x11f4185476788b2 0x25541cd89ce8f6b 0x10cc2bd8b38939f 0x10cc5644b4f870a)) (q (w 0x16cc524877496c3 0x30d44a587588eeb 0x8542f0494b8362 0x1be463f86429743) (w 0x2864016855a977f 0xbcc32682d6979f 0x251c419811f10fe 0x47e1d18b4501da))) (q (q (w 0x12ca326c105128d 0x273c23e8bd78796 0x266c3654397872e 0x17f42a5841b1756) (w 0x121c242847d0c02 0x266c65184b29337 0xe5c59c81b30fa2 0x1ed63da84b2872f)) (q (w 0x1f1a4cdc3c113b1 0x12cc3da848708fa 0x221458983971336 0x18d40e980e30076) (w 0x80e5ad820301e2 0x106a1cbc3991755 0xe1460b8461179e 0x1ed6185852f1822))))) (q (q (q (q (w 0x1da23e3c2bf0545 0x61c4448143020a 0x105403c83e3030a 0x14c462549cf8836) (w 0x16cc3da8aca96b7 0x2f3e27e865e8f6b 0x1b2c233810f0945 0xe8c5ad4bdb8836)) (q (w 0x2d6e21b87b517b6 0x24fe21b893f0835 0x2f2440982bf179d 0x17842dc827d035e) (w 0x18042fe854b0bb2 0x280c624454b8c42 0x1b2c44487310832 0x1104230845d092a))) (q (q (w 0x17f42a58530979f 0xe1c1c28621179e 0x1ed45ad8887127e 0x6cc3f887d1086e) (w 0x221431a8b130362 0xa6c300454b8076 0xb45e48a190c46 0x17642ac85b9144e)) (q (w 0x266c58947b58ae6 0x3c4101854b0866 0x38c01d888503a6 0x3c64b8863e81c7) (w 0x14820e9c7050f39 0x306420f85cb15ee 0xe8c1f0855b0aba 0x162c5a6848e8407)))) (q (q (q (w 0x2cc45d887770cfa 0x220c44585271692 0x223c44885a10076 0x126462f896c891f) (w 0x6122a5c9dd13da 0x88409f858d009e 0x1b545db854a927f 0x13ac215870710c2)) (q (w 0x15c41f0454b89de 0x150c2ae8b3892e3 0x256a4cdc41b070e 0x2ce257bc639083e) (w 0x2d1a5adcae5083e 0xe943ac841d0d5a 0xf8c20f8c790a42 0x13cc40984df1812))) (q (q (w 0x221407184e51112 0x80c4464bb78076 0x223c29a848f0b42 0x13ac01d8885176e) (w 0x38c272888909de 0x80e44b88911126 0x286436583a70839 0x14cc06b81591466)) (q (w 0xf8c5fc84db1676 0x2f7a5dbcc091312 0xe54440849510ea 0x2184000893f0daa) (w 0x222c290842b0a96 0x13ac26f884f1106 0x38c272888909de 0x25bc3a685a10076)))))))) (q (q (q (q (q (q (q (w 0x1ddc4b387870cfe 0x2edc447848f1692 0x22144488203110e 0x13bc27584df0076) (w 0x13cc40984e51112 0x644b889301c6 0x1d3435689f31329 0x302420f85210eb2)) (q (w 0xec44280e309be 0x10cc3c68384872b 0x222426f8c090a97 0xec44280e309ca) (w 0x30643038af690eb 0x25c42ad855d112a 0x2d3a49fc3a307c2 0x61409884d908ae))) (q (q (w 0x1cba4b8c99b00f2 0x181c31c856b076e 0x148420f8971112a 0x1e8c33f87910eca) (w 0x259c5a489dd0e9a 0x24fc446852712de 0x13ac26f88831116 0x38c272888909de)) (q (w 0x2214443888f112e 0x3dc635456b8076 0x15c42a8838716b6 0xedc61f472f8a6a) (w 0x1e8c290893f8c72 0x31ec26c49718e9a 0x2cd41d38441141a 0x265631c855d0aa2)))) (q (q (q (w 0x2864098845f09b1 0x1e40168385030a 0x154420d855b0ae6 0x28642208c9095ef) (w 0x2bdc1c383a7092a 0x148420f87c507ca 0x137c4ca87ab138a 0x139444484f31026)) (q (w 0x27cc352803b110a 0x14fc30389710f26 0x38c27584ef0b82 0x1cbc44a888b1106) (w 0x225c43a85350ad6 0x2182397c8930002 0x1342a18669076e 0x2d540c281030926))) (q (q (w 0x32422084d90262 0x162432385f10bde 0x107c3e283cf0b1e 0x1ddc3c887650a42) (w 0x27743a6867f0f0e 0x149c4b789671692 0x220c445872f111a 0x13bc27584df109e)) (q (w 0x221407184e51112 0x14d42b5888f0076 0x224c000889710ea 0x25bc3a68af28003) (w 0x8842c744939122 0x25c2198a048ad7 0x80c22b8465070a 0x4419815109b2))))) (q (q (q (q (w 0x221426f84f31026 0x225c27288890076 0x2f4424b420381c6 0x1f443c38091036e) (w 0xec442849312ce 0x17ca0dbc88902a2 0x181c4b887931882 0x222c29f8b67112a)) (q (w 0x6dc2e085351106 0x13642208203110e 0x137c0a884db07c6 0x20cc01d88851112) (w 0x13cc40988930002 0x38c27284eb09de 0x1e4460041b7912e 0x223c2938b490eee))) (q (q (w 0x204c0a884db07c6 0x139444484df09e6 0x80e01d888501c6 0x20cc10181b71119) (w 0x644b88930002 0x20cc50c8bf3159d 0x1364098815102aa 0x204c26f8463141a)) (q (w 0x401d888509e6 0x38c44b84e51112 0x1f141e78bb0836f 0xec442853f03c2) (w 0x124e4b387870cfe 0x1562397c4691921 0x1bf42494875874e 0x1d34290841f0856)))) (q (q (q (w 0x220c445889112de 0x15cc5c985588927 0x28641c283a70866 0x136c26c83e508ba) (w 0x18143258ba68dfb 0x27542b8889512e2 0xb435386a50ab2 0x222c20d8bf70f5e)) (q (w 0x4c42e0853f1106 0x28641d3815b1102 0xe5424986fd02b2 0x13bc2f281b7110e) (w 0x204c000872f09d6 0x225c272888909e6 0xec44280e309be 0xc6c1568292932b))) (q (q (w 0x1c19a8bdd0d9e 0x1ab4340818500f6 0x1d6408280fd0df2 0x10dc2908b3f0fa2) (w 0x20cc00b8995083e 0x5640a888811432 0x124c37e813102b6 0x13ac4278883072a)) (q (w 0x6dc44385e509de 0xec44280010e5e 0x139444484f31026 0xa4e07184df112e) (w 0x2ee443f813f17dd 0x25c3d78833020a 0xe2c20d870700f2 0x222c24b8495070e)))))) (q (q (q (q (q (w 0x7ea249c84f1106 0x2d440038281009a 0x30c5e383850e56 0x60c0c28387073a) (w 0x1ebc44088330836 0x1364098815b02a2 0x286400b84930882 0x148420f87c507ca)) (q (w 0x259c3a6867f0f0e 0x22341ca853112de 0x13ac42788830526 0x6dc44385e509de) (w 0xec44280010e5e 0x139444484f31026 0x607184df112e 0x2d140dbc47d08dd))) (q (q (w 0x106c0318a190056 0x11ba149c3a313b6 0x12ea249cc4d094a 0x28cc0ba8173025a) (w 0x1b2c02b83c7175a 0x22241f3841d0f5e 0x220202bc2930746 0x164408f866316ee)) (q (w 0x26344c5847d090e 0x1b8435684df078e 0x22543a8894f0eb2 0x255c3f883a3083a) (w 0x1ab42498293025b 0x444480e30eb2 0x25a24cac03b110a 0x1b2c2078a3308de)))) (q (q (q (w 0xa4c02b8a19132a 0x204c3ac86ad0926 0x222407184df09ce 0x15e01d88850002) (w 0x255c5a2847d12a5 0x10741f38a19023a 0x124c02b8833012e 0xec44283a30526)) (q (w 0x1da202bc7590d5a 0x3202207c99d131e 0xe141e583e10a4a 0x4645a2844108fa) (w 0x1e43f8840f1066 0xe8c449841b12ae 0xe12237c03b110a 0xf1c096878f1466))) (q (q (w 0x1e4c02b846f190e 0x38c3ac874d0d5a 0x222401d8885110e 0x25ac20740578002) (w 0x1e441989570fe2 0x107c3e8841b0122 0x224402b852115e6 0xec44288870746)) (q (w 0x107c5c340579112 0x15c4b7874d0a42 0x15e443803b110a 0x15d42ed820f0ab1) (w 0x11be2d986611936 0x174c1c284870cc9 0x315c1098c9b170e 0x11bc29a855b0aa2))))) (q (q (q (q (w 0x204c00084df00ae 0xe8c071888909ce 0x15e443803b110a 0x124e06b80cf1689) (w 0xfbc643846f0259 0x1ab43d7841d00ce 0xa4c20f85210eb2 0xe8c02b81310926)) (q (w 0x139c409800109be 0x221444380e31112 0x1b2c51d40578076 0x6e40b8412d8742) (w 0x6143f88bad01c2 0x1e40488833081e 0x18fc4ab8b9c8527 0xe1425288950abe))) (q (q (w 0x4b4149841b0732 0x139c409800109be 0x223401d888501c6 0x107c4b3867f0f46) (w 0x1d3457987d10a42 0x150a1d0c89112de 0x113c2e18545004e 0x1d2443484bf0b12)) (q (w 0x1d0444686450a4e 0x2d243c8877712ce 0x1c143ce89dd0eca 0x220c44588910856) (w 0x103e07184e309c2 0x12942f686a31129 0x1342668385063e 0x106c33b83cf0732)))) (q (q (q (w 0x251c03c801d0832 0x4c44408833030a 0xe8405c8153029a 0x1c1c207888f025a) (w 0x2bcc20f842b0fa2 0x19fc3a089d50a42 0x25bc4b38b490e9a 0x213c441888b1122)) (q (w 0x204c27084e30002 0x221444380e309ce 0xf9c11643a18076 0x325c61885950b2e) (w 0x53406d440f8b66 0x39c14080a1093e 0x1ebc2fa800f08b6 0x130c25f80a30832))) (q (q (w 0x16241c28431079e 0x176435a859f0e46 0xe942a1855d076e 0x107c5d583870732) (w 0x1ddc3c887650a42 0x2d244ee874d0cfe 0x223c293896f12ce 0x14cc1d085c1081e)) (q (w 0x220c4458057111a 0x221c44984e109c6 0x444484e71026 0x15e01d888501c6) (w 0x2862bc86411949 0x17bc5758be50f2d 0xcb464d860503de 0x14942c886610eaa))))))) (q (q (q (q (q (q (w 0x319c05085510ab2 0x286273881309be 0x18e2073c44b0aa1 0x32944f986050f46) (w 0x1b542ae8213179a 0x1644430855b0aa2 0x222c1c28c210762 0x138427184df1106)) (q (w 0x225429f88930892 0x164439e8bf08743 0x137c1d083831316 0x224c02b844901c6) (w 0x2254000803b1112 0x221420a80a10743 0x222402b84490076 0x112e07180011126))) (q (q (w 0x5ba22dcba50a41 0x2a4048848912ea 0x1e421f8385015a 0x139c40984df083a) (w 0x18d44d583b10142 0x432288831116 0x161407184e109c6 0x28629f803b110a)) (q (w 0x1b2c04889750525 0x1b545e640a980f2 0xe8420e40ad90c2 0x137c1c28a330152) (w 0x444284e71026 0x14fc4f980ad0762 0xec07184e309c2 0x1e4c050888b1106)))) (q (q (q (w 0x11243ac86ad0e9a 0x1484449888900ae 0xdb2050c44b083e 0x29bc0504293865a) (w 0x222444980570892 0xe8613282928143 0x15d43cb85db0df2 0x19843028c9b0bde)) (q (w 0x103c2d98a830a4a 0x139c40984df0142 0x224c02b844901c6 0x401d88851112) (w 0xe1c054841a8143 0x2bcc24a841f0fa2 0x1d3433f87870a42 0x103c448896f12ce))) (q (q (w 0xec44280a10a66 0x139c409800109be 0x224c02b844901c6 0x10ac05640a19112) (w 0x259c3a687870a42 0x220c445889112de 0x32540fb443f8076 0x1764107824f1792)) (q (w 0x1d44290841f0bc2 0xe1c1d3849513da 0x112e2b885510aa6 0x329414985751555) (w 0x1be44b886050cbe 0xe1c24a873913e6 0x137c441888b1756 0x10fc22588950b82))))) (q (q (q (q (w 0x38c27184e10a7e 0x222422480a10a6a 0x221400080571126 0x174c64e446f8076) (w 0x299c2ad855103de 0xed431f86390c0a 0x253c24a80ad070e 0x14843a6875113e6)) (q (w 0x14fc441888b083e 0x7be442844b112a 0x198431585b91791 0x15cc64d8ca5070a) (w 0x139c40984df0aea 0x10fc0f7846e8897 0x426f803b0a7e 0x139c40984e109c6))) (q (q (w 0x224c02b844901c6 0x7be05085351112 0x1c1c22783db0ced 0x17d4012838b0182) (w 0x1ddc3c88497092a 0x259c5a487870e82 0x223c0f7888d0a4e 0x213c441888b0142)) (q (w 0x38c27084e30002 0x222444980570892 0x107459e8b4680af 0x137c60483e3083e) (w 0xec44283a301c6 0x4c45fa81f68143 0x290426c8b451586 0x84c20f83c9167a)))) (q (q (q (w 0x14d41f0855b1832 0x38c26f83a30142 0x28601d888500ae 0x284443839500ad) (w 0xf6e1cd8c8a83df 0xe9c2068a2705b9 0x189c2a885530c86 0xf6c55483850ae2)) (q (w 0x884199831c85bb 0x40c1aa86771102 0x20cc3b7818310fe 0x10ac38387451912) (w 0x19fc4ea852107ee 0x25bc4b38b490e9a 0x213c441888b1122 0x7bc44784bd0c8a))) (q (q (w 0x284443844d088a 0x110426c81311126 0x402b80e309be 0x25c42f5831a887f) (w 0x1a9419984f113aa 0x61444088130d4e 0x2864419835502aa 0x1e4016818f03ee)) (q (w 0x111429f88831116 0x283444980a1110e 0xb7444a84d90262 0x38c26f844109aa) (w 0x15c000843f0b82 0x22142a8855b0426 0x113e0f785350076 0x106c20f895b05bd)))))) (q (q (q (q (q (w 0x224c2a88573089e 0x110426a82dd112a 0x38c26f81ef0a6a 0x221402b8001087e) (w 0x88452a42df8076 0xc7410382ad046e 0xccc1b6836b0636 0x1ab434081830206)) (q (w 0x220c44587590df2 0x17ac4f2444f909e 0xccc171831b05ca 0x11be44086e306c2) (w 0x18fc17282e306c1 0x1574296846f0f46 0xb7444a81311126 0x303c26a81ef0a6a))) (q (q (w 0x204c06a80cf02c6 0xb7c1d38a1902aa 0x137c22084d9141a 0x15c000803b110a) (w 0x17ac49f42e381c6 0x1bcc371894f0636 0x9941998b6b0dde 0x222c17185e11806)) (q (w 0x2254222853f1106 0x10fc2e0853505ba 0x2204227852109e2 0x28640aa881302c6) (w 0xe9c6078833141a 0x4c426a82df081a 0x38c26f844109b2 0x7bc447844d0002)))) (q (q (q (w 0x15c05088871126 0x154a171c03b110a 0x10341718575144e 0x7bc29a843f05be) (w 0xec442844109aa 0xb7e07184df00ae 0x1ebc0c2815d1065 0x25e2171c0790262)) (q (w 0x94c54a443f883e 0x1e8c61086390b76 0x15744c5896f0706 0xfdc056444f8aa2) (w 0x11c424a85210766 0x1a941c289ed0e9a 0x113c57b85730d52 0x22540fb835d1066))) (q (q (w 0x154416e8213005a 0x137c441888b0ab6 0x221c29f800101c6 0xb7c0f785350142) (w 0x221420a83e50836 0x7da0f7c0570076 0x29bc0f742dd841e 0x10fc16f80a1110e)) (q (w 0x170c2ec88908143 0x167c1c385430aba 0xb8c2c4841f0836 0x19fc3bb87650a42) (w 0x259c5a489dd0e9a 0xf3c447852712de 0x137c26a84d91312 0x15c01d888501c6))))) (q (q (q (q (w 0x7be44980a1111a 0x2fda16fc3e30651 0x1e442908a7f083e 0x25bc5a4874d0eee) (w 0x137c16f888f0a4e 0x221402b800101c6 0x28444685330076 0x198202bc1ef1126)) (q (w 0x16242cf85c70526 0xc042eb40a1879e 0x1104605841a83df 0x10ac3e880ad0152) (w 0x1e1c2908af3083e 0x25bc4b3874d0cfe 0x138c26f88831116 0x14fc273881309c2))) (q (q (w 0x15c297840f1122 0xec44280e30002 0x14bc20781ef110e 0x2224071803b110a) (w 0x2bfa056c00100ae 0xc2c1c1839915be 0x103c2fb8a8283df 0x4b43e8842f1122)) (q (w 0x107c26f81ef08ce 0x186c16d8894825b 0x106420d8b03070e 0x224457987d10152) (w 0x15c26f803b110a 0x38c27388130002 0x326a0f7c521083e 0x16cc33085d90afe)))) (q (q (q (w 0x15c26f830b03de 0x38c27388130002 0x5ba16dc521083e 0x63c0c68097019a) (w 0x2a41f3883300ea 0xe1c20d8415139e 0x221c16d8441092a 0x1e1c290841f025a)) (q (w 0x25bc4b3874d0cfe 0x204c26f803b110a 0x15c0718c9709ce 0x10cc4dc412d8002) (w 0x17dc64d830b0afe 0x103c2d98a830cc2 0x63e273881309be 0x2b644480ad0259))) (q (q (w 0x1adc20c81e10141 0x10ac3e888610152 0x1ddc2908af3083e 0x2d2433f89c50dde) (w 0x222c448896712de 0x137c01d88851106 0x138c00080570bca 0x38c273881309c2)) (q (w 0x47c44040a1911e 0x1ab4370894f1602 0x1d643a8862108b2 0x14841c287f1112a) (w 0x107c2198957190e 0x28401d8885170e 0x15c07180ad0a7e 0x180208fc8890002))))))))) (q (q (q (q (q (q (q (w 0x125422084c113d2 0x220437786e313e6 0x197c580832d0526 0xe6c13283850c42) (w 0x22145d585e1070e 0x28422584df0076 0x222402b80ad0a7e 0x47c44380e30002)) (q (w 0x3f403d8668825b 0x20cc4a3899d0206 0xbd4533867106ba 0x99c1728643112a) (w 0x213c441888b06d6 0xa4c0fe88810d5a 0x197c6528b01065a 0xe143ac86210df2))) (q (q (w 0x10dc21985210fa2 0x47c443812d083e 0x221429f80a10896 0x402b84df0076) (w 0x28605680e31112 0x310c08fc3990709 0x106c1c38495110e 0x2bcc22087d10152)) (q (w 0x204c26f889103de 0x38c000805709ce 0x148420f803b110a 0x310c1cb83848153) (w 0x7be5f4812d8a62 0xdb415982390cf1 0x1634132898103fa 0x178444a8bc9097e)))) (q (q (q (w 0x188c24a859f0b72 0x31841e186050c36 0x2eac10d8707070e 0x221c0f783830762) (w 0x148420f80a9025a 0x1e1c4e286ef0eee 0x259c4b78b490cfe 0x220c44580a10a62)) (q (w 0x15c01d8885109e 0x38c27084e30002 0x28644480ad111e 0x2a6302861b0f51) (w 0x148431f85c906dd 0x25bc4e2894f0dde 0x2cfa056c96713ba 0xac419841b083e))) (q (q (w 0x124c0768a19023a 0x4b609883a3168a 0x21fc0c1895914d9 0x47407681171066) (w 0x3541cc8a190946 0x17f430184bb0c0a 0x1fc409685311886 0x262444a813112ae)) (q (w 0x118c6438a0d09b2 0x402b80e309be 0x45e01d88850142 0xb8a096c4431769) (w 0x1b2c23484d912d6 0x106c4bb8af30fa2 0x38c26f83850736 0xec44280a100ae))))) (q (q (q (q (w 0x22440968621087e 0x15c00080e309be 0x4b601d88850142 0x2f241d381f5140d) (w 0x35415f8a190546 0x283426c86010646 0x1bf42198bf683df 0x7bc22e8469070a)) (q (w 0x7be32d865f0b72 0x15441f285f70f69 0xe6c2b984150836 0x18845348621070a) (w 0x38c26f812d03de 0xec44280a10002 0x1bbc1d0412d80ae 0x2f242bf896f0bc2))) (q (q (w 0x17fc22e82bf070a 0x197c12985bb0bfa 0x38c26f843f0cb6 0x402b83950a62) (w 0x4b40508117110e 0x7bc09680a883df 0x12520fac00100ae 0x87c2a0867910f2)) (q (w 0x17642cf8baf0b12 0x18e41e783f70aba 0xbe417a87c50a42 0x1e1c4e2894f0eee) (w 0x27745a489810cfe 0x222c1aa888112ce 0xec442884f1106 0x45c4438395111e)))) (q (q (q (w 0x2254302888d0142 0x18841c283b10c36 0x15c09681f503de 0x2602050c0e30002) (w 0x225430280a114ce 0x402b81ef0c36 0x7bc31081f514d2 0x15c000803b110a)) (q (w 0x15e1ce841a8003 0x221c1c3878910fd 0x5f42a88c2317c2 0x27542e785cb0aba) (w 0x19ec18687850f66 0x16844ee896f1692 0x302444785191122 0x38c272888909be))) (q (q (w 0x28601d88850002 0x28641c2845f1921 0xe9c3e88a5f07ca 0x30dc0be89d90366) (w 0x137c60485350142 0x222400084f31026 0x2214071889709ca 0x221a050c8930076)) (q (w 0x2f841f083870f12 0x172c2e7855d0aa2 0xc343c287b313aa 0x27744b78b490cf6) (w 0x1e3444785350b42 0x1f4443f8435070a 0x146426f81b31846 0x38c27288890002)))))) (q (q (q (q (q (w 0x225c449803b110a 0x2e0208bc8910142 0x224c050888d0406 0x123a050c001112e) (w 0x45c1c2888d0f1a 0x1f440508437086a 0x401d88850366 0x139444484ef09d6)) (q (w 0x28644980e3112e 0x106420d83e51779 0x1e142928c26822f 0xf3c206896f1762) (w 0x10d41c2845d09aa 0x6cc3e886cb022e 0x204c39780010a32 0x223c2d084df09e6))) (q (q (w 0x38c27288891612 0x224401d88850142 0x25c4d2412d912e 0x2dfc09641ef8d96) (w 0x28439781ef022e 0x139444484f31026 0x407184df112e 0x225208bc03b110a)) (q (w 0x12bc172894f14ee 0xe14074812f13ba 0x28641ce80290066 0x65420c841b07ca) (w 0x1cbc0f781b10fe2 0x222427988130142 0x38c26f889709ca 0x223401d88850002)))) (q (q (q (w 0x30f2014c1171122 0x10d408bc38508ba 0x204c05080010fa2 0x222401d888509e6) (w 0x38c26f889709ca 0xa600081b30052 0xf9450c839d022d 0xa421b84190836)) (q (w 0x1cbc0f781b30fa2 0xec44284df0142 0x139444484f31026 0xa600080e3112e) (w 0xdfa050c449092d 0x1d0c09781e30dc2 0x28642668039006e 0x64c57a83cf0262))) (q (q (w 0x125c1c380ed083a 0x5340c94037892a 0x326a08bc0ed06c2 0x5cc05980b1042e) (w 0x1252036cac100da 0x129c1c2412d8892 0x4b4443839903df 0x1fc43b1841b070e)) (q (w 0xec44280010362 0xd820fac9670f0e 0x112424b8117006e 0xa2c074817d110e) (w 0x313c43f87f11102 0x40ca8c230362 0x10d41c289670f0e 0x38c273881303ea))))) (q (q (q (q (w 0xec44288891126 0xec44280010ec6 0x3a60008b53006f 0xe9c50c811716d9) (w 0x65420d806d070e 0x255c4438c23189e 0xa400081b10fe2 0xec44280e309be)) (q (w 0x1041a985ba822f 0xe14310865b0cbe 0x1d8c08b4041886a 0x139c40980410002) (w 0x221407184df0052 0x1d8c05a41178076 0x167c01e85cf04ca 0x25bc32d8ca50f0a))) (q (q (w 0x45c0d887f10152 0x14640ca84df0082 0x407184e71026 0xa4448803b110a) (w 0x222400080e916a6 0x106403683ee807b 0x10dc01b818f0ec6 0x204c01e81b30fa2)) (q (w 0xec442888909ce 0x38c000819509be 0xf9450c40298052 0x1c3426d810d006f) (w 0xd840d381510326 0x1fc46278c23032a 0xa401d88850362 0x1d8c00080e309be)))) (q (q (q (w 0x204c01d88850002 0x2792000c001035e 0x25bc52340298c0e 0xf64e9831c8077) (w 0x1061e08a491755 0xb5a036c0f51641 0x121c31840a98dc2 0x18443078c0c81c7)) (q (w 0x45e297898a81d3 0x1c6a0bec3331425 0x104c26e418f89e6 0x22b20fac4650946) (w 0xfbc20e420385f6 0xe94269841c8527 0x11f44c642b3959e 0xb7e56783a505b7))) (q (q (w 0xb8e09d813f0ced 0xc0617a833f06d5 0xcfc1b582b50ca1 0x4f40a086748617) (w 0x4c00888548647 0xb412e82dc8653 0x12142438b2684bb 0x119c5a242dd9756)) (q (w 0xb7425d84b3021e 0xca6006832886ff 0x17f21cac25b0ab1 0x14bc1cbc48708fa) (w 0x103e15f865e8743 0x135221fc04f1565 0x154a221c4db01ae 0xcd4014444b83da))))))) (q (q (q (q (q (q (w 0x11be2cf8be2889f 0x123e25b83830971 0x5c20e9c1d318a1 0x12de1a7815382a6) (w 0x2c405982170089 0x2c60728152808b 0x2152072c21303f1 0xe120a9c08f0116)) (q (w 0xe845c581f98796 0x187c2ff42178a5e 0x9342ef44b98532 0x5c412880748987) (w 0xe6c1c2416f82de 0x4c40d58a5084a3 0x26342cf8ae28357 0x1b7452c87790b12))) (q (q (w 0x3b401582d514b6 0x55451283a5159e 0xf3c14581ab101a 0x212c17984d307ca) (w 0x29ec4ab8a85190e 0x149c2858a1b1342 0x2a4a0d5ca7d1532 0x142c0d5883706ae)) (q (w 0x1eb40768b2c8357 0x18145128a6d159e 0x180c2fe828101aa 0x14fc29881ab1092) (w 0xbcc26983e514fa 0x255c5428c871096 0x142c50d89a114f6 0x18fc53086008357)))) (q (q (q (w 0x263429a855d090e 0x2b0c015855b0ab2 0x124c1d180ed144a 0xbcc0d58843168a) (w 0x321c4ab884b150a 0x286c53e83e509a6 0x6ae28589a114f6 0x2894269c09d1525)) (q (w 0x124c1d1841d00be 0x1072296ca7b1436 0x29ec50d83a509a6 0x128c56382e089a7) (w 0xe1422b812485c3 0x2a1a2e1ca1b1342 0x33c0d58a250242 0x170c1f28ac709b2))) (q (q (w 0xe1422b8a7b05c2 0x29ec21a89a11436 0x135c0678a2485c3 0x149c52c897a886b) (w 0x4941c245c39096 0x286c56481259342 0x10622e9c2e114f6 0x175e1708a7b0116)) (q (w 0x105e1d2808f082d 0x174a2fbc0931525 0x174e50d89a108ca 0x105c2e985d71449) (w 0x105e1708a7b1436 0x174e1d2808f0835 0x94c03b81bb0089 0x121c2c0865f1596))))) (q (q (q (q (w 0xe8c2688155190e 0xe641c284a714fa 0xb842e98a250836 0x268420b83e51436) (w 0x2a2c26c404594f6 0xe640228ad280ef 0x174c51284650836 0x29ec20b83e505c2)) (q (w 0x18ca022c9a11436 0x14d40fb860103ba 0x29b20ddc5510ab2 0x2e4456944d18f46) (w 0x104c25180cf14fa 0x174c5128465008a 0x105c1f28a1b05c2 0xcaa2ebca7b1342))) (q (q (w 0x17641b0822f0cb2 0x136451683cb04f6 0x34408d85d700ee 0x104c04984a3019e) (w 0x174c5128465008a 0xf9453e82e11436 0x11653d89a1082e 0x29ec17085f70835)) (q (w 0x46c0908a24845f 0xe6411744139436 0x2a1a117ca1b14f6 0x174c51245d78826) (w 0x128c0d585d68bef 0x29ec4d083e51436 0x2a1c1ad8a928baf 0x2a2c22b84d90356)))) (q (q (q (w 0x105c50d822f070a 0x170c424422f9342 0x119406a8603190e 0x28f41a2880c8b87) (w 0x288c26c84df190a 0xe1423285c315f6 0xe6450e8531144a 0x286c1c383a3074a)) (q (w 0x29ec4d083e5079e 0x211c117884d0b42 0x105c53e8a99008a 0x28dc30188488c63) (w 0x128c64380d11096 0x14fc29885f708ca 0xf941e782e11436 0x29f454c8a7b1342))) (q (q (w 0x21340228847082e 0x6ea2fbc631045e 0x14d416e837f0796 0x321c20980d101ce) (w 0x289404984650946 0x29ec50d85d30836 0x17dc50e41bb9342 0x11411786310376)) (q (w 0xb8420b8a7d07ca 0x2932022c9a114f6 0x2e442c041bb885e 0xb7650d8c87045f) (w 0x29ec50d89690869 0x175c26c42e19342 0x211c16e8ac705c2 0x104c54382f30376)))))) (q (q (q (q (q (w 0x213402287cd1342 0x212c251853f1532 0x286c4ab8a85190e 0x2b1c02f84d68377) (w 0xb761f28415083a 0x6ee4d08a7b0376 0x286c0dd83990249 0xe64562412594f6)) (q (w 0x29ec50d81bb05c3 0x211c643858086ff 0x2a641bf84d90b86 0x10341c3853f0a62) (w 0x4941f28a250732 0x286c0dd83a51342 0xa2c2f8412594f6 0x17bc51f85ca8377))) (q (q (w 0xdfe4258a590abe 0x8ba206c0991525 0x29ec5348a7b169e 0x268409284570a7e) (w 0x321c1bf422f9436 0x168402287cd085e 0x8bc4238a99109a 0x268423188491446)) (q (w 0x49609284411436 0x92c2df8b610709 0x115c29985950b3a 0x268453d8a1b08c6) (w 0x2b1c57e422f94fa 0x2624170837f9312 0x29ec50d8125045e 0x2b62092c53f1342)))) (q (q (q (w 0x10742698a2500be 0x26842328a7b082a 0x115c53d811f1436 0x106a02fc9a11436) (w 0xf94512809d078e 0x115c1c2839908ca 0x286c4d08a7b00be 0x6ac26c405f9526)) (q (w 0x211a0d5c9a109aa 0x299412f8523145a 0x12a4255898d1096 0x137c54584f70732) (w 0xd6c54381ab0366 0x286c092805f1526 0x1143e689a114f6 0x15641308a0a80bf))) (q (q (w 0x13dc56383cb131a 0x104c54381ab1516 0xe8c0228b4505ba 0x286c53d805f1086) (w 0x315c07340459342 0x29f429a8c87070a 0x29ec02f88430746 0x268450d845708c6)) (q (w 0x276c2968ad8824b 0x210c53d8a1b024a 0x11602289a100be 0x2a1c3d682f30151) (w 0x2a1407684130c72 0x255c5a2884b14b2 0x15740f18125190e 0x212429a85510ab6))))) (q (q (q (q (w 0x286c02f88430746 0x26841f28a7d008a 0x1814268404594f6 0x34416b860113c6) (w 0xac2ac8a2503c6 0xe144c682f30796 0x212c5428485150e 0x255c26c80ed0826)) (q (w 0x118c5a285d7190e 0xe8c4d083e5008a 0x286c53d805f1086 0x289423284d6808b) (w 0x276c4d0802d158e 0x29ec50d83a3083a 0x17c42180450a5a 0x134c2328a24805b))) (q (q (w 0xb42ad853506fe 0x14b455e8a7b0746 0x2684022805f1086 0x11420e840d1436) (w 0x17c4218a1b0746 0x2a42016c50b14f6 0x3440e6404585da 0x137456b84da80bf)) (q (w 0x17f416182a28153 0x169c32741258c06 0x8be23186028357 0x118c2fe82c30c05) (w 0xb84151860285c3 0xd7c01642e188c6 0x156c10981f686ff 0xdfc444440d8aa2)))) (q (q (q (w 0xccc0d6836c8827 0x104e2828412835b 0x165220bcaff15a5 0x156221ac59d1062) (w 0xdfc44244ab8796 0xe8c2ad44d18a12 0x25e04b802c89a7 0x1d5a0c8c1910059)) (q (w 0x25c2684523895a 0x5740fa875c812f 0xb42688413012e 0x148c3f740978322) (w 0x29420c8c2ed05de 0xb843898191035e 0x215442c874b039e 0x64415988848323))) (q (q (w 0xd641ae850906fe 0x64c0af81510262 0x64601680970826 0x221a0fac3870a91) (w 0x646283837f0322 0xace283837f110d 0x107420c83bf0151 0x28641f2815f0153)) (q (w 0x128426e415f823a 0x12861cf8384877f 0x644159815f1109 0x1424209837f005a) (w 0x464443415f812e 0x25c0af815d0326 0x141c209837f005a 0x12f)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(20,4612231017208245321760),(22,1294431),(23,114363102478471),(27,8080606261019757658246),(29,544997684231782456),(30,1562782060006162458),(32,9335137988667957174473),(33,92368641532038),(34,2213857014314589954070),(43,936862535436583047),(47,98416425255046),(54,232749654376493142173167067150),(59,1139531116342476954),(63,1630361895557636173),(74,4612194984015461744688),(75,1310815),(80,12618090912057635037206),(84,986402131404865678),(85,508966138500857936),(86,544997683627491360),(88,66497856896848966259548307),(95,53199119357155448965939336),(105,1139544862318100653),(113,138554908754100),(114,1049465169229701254),(115,1117024664487215302),(116,20771641895413477735266988153133924386),(120,66527433572408),(137,176477925244960),(139,74962367014719950362837190),(143,118211728761031),(146,8966135548799832473746),(150,12618090912057635037254),(169,7637771781922016583734),(171,707150362641645626),(178,986403780672577675),(183,66496823744058005491155082),(190,423370803787333661),(199,563001634226176029),(213,14020088509751536091181),(214,1441184319573041169),(219,133055538421906),(221,13651113095330338922551),(223,80273610948643),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(233,62476231120297846563905718228315865154),(234,14905419600110310195234),(235,95117554827398),(236,99515601338502),(240,194621209362531),(244,1324087979945549830),(245,1324114368224616454),(247,14430044313),(250,1612398074918617126),(251,819750800968704134),(252,1908948),(253,423370803921633306),(257,1116992766971658265),(258,1139547609687875765),(267,1094503917571195086),(269,9003105606939157643476),(273,1751932143837470730),(274,1342130966025822218),(278,837765199746654346),(279,1094498968963571890),(280,1053944578930204810),(281,1053944579064422538),(296,127007821783239),(302,100067437764751),(312,277328793864097631546246447120),(328,11289668611578937106450),(329,8634058125027579117706),(330,11289920815357093109778),(337,837769598330101906),(338,1089973376620331187),(339,1089973376486105234),(340,1089973376620322962),(345,1753183),(349,126034796609696959604080660),(365,116012369887374),(366,986403781008212107),(367,968387729405624455),(368,73450582456316567458594962),(369,123615100291544634567647238),(384,1441220608355901472),(389,14020966716625668972576),(390,3449203),(401,122407096840658888262115334),(404,819754099772031030),(446,9335156015712461103312),(447,1433695),(448,14794739153262386675778),(455,9298244509318241452204),(457,12027664488512367419398),(458,1044962120431968431),(459,16309305557),(464,133606435250389),(470,8486470663288824971398),(478,121510666248348),(479,66196621656208826298458254),(482,1121528813870252208),(489,13318999609771288756258),(491,1044962121573015718),(493,1121523315976560841),(494,12175256455500821782538),(495,12175328513094859710474),(496,1044962122311327951),(501,1062978719844090062),(502,73148646153823890047664334),(511,207264250822688),(518,8523413684433464967302),(519,1139544860908757171),(521,1785951),(523,986406529988247702),(538,8670987639222433071242),(543,262466865186225991416331493382),(545,120960977551507),(547,2332724719933924086383570313297926),(549,1044962122311000233),(551,4612231017208178212896),(552,12470404365078758055954),(553,12470512451469814947858),(554,3813882065134348640283093646355903765662941218),(557,4464634540575400001568),(567,132502963200081),(583,16644751512),(585,1040449725315375251),(592,127008023150791),(597,127007083511974),(603,76472675500278829288685715),(604,1121529913046163637),(609,1085497266528559277),(616,1687647),(617,1040455773166624934),(628,37782916783065480691146781),(660,194620672491619),(661,194621209395299),(664,15705358563),(665,16242229475),(666,16242262243),(677,1085496717511106767),(693,13355924648406880313355),(694,13282196222757367775272),(695,13282196226605859799080),(717,1062978719843696715),(724,13577366650333038248013),(725,8966104026352293486731),(726,13429734148749316948012),(727,13429788191944845393964),(728,13429788193594314162220),(745,968388282986668167),(778,13724918087124272185396),(779,1035945575999725770),(780,13724936103172250435636),(804,9298253519816232853706),(806,86441553801713007995387935),(811,136355885326525),(819,3539038),(820,14351864145614343323654),(821,8486466158039661658246),(822,14499438098204019736582),(823,14647012050793696149510),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,3449143),(830,3481969),(831,3514655),(832,3547451),(833,1121529913046376658),(837,3481873),(840,3186967),(843,3514649),(844,3547417),(847,3318043),(848,3514653),(850,3383583),(853,963869287847886934),(854,3547423),(855,14499591230488700059682),(856,14647165183078376472610),(857,14794739135668052885538),(858,14499591248083033849922),(859,3187043),(860,1139547611231699122),(861,3186983),(863,12322848430735546228806),(865,247605539200120032794440384522),(866,262473513392650549699564290058),(868,3350827),(870,3186995),(873,3350835),(874,3187015),(875,2892087),(877,1292584776276508704),(880,3547447),(881,3383611),(882,423371354281492506),(884,11437373169657520209951),(886,711649014735487006),(892,3547457),(893,3219787),(895,3252579),(896,14647165200672710262850),(897,3285329),(898,14942313105852063088706),(899,15052993570294320398402),(900,3285353),(903,1035908187906162790),(904,3187019),(905,1089951383434608754),(908,1139544311555596466),(910,3514703),(915,1080944184179867760),(916,3187027),(919,1094495670428213395),(921,1139544861982810325),(923,127008761258150),(925,3383643),(928,3514715),(930,2515266406971510306941989988876316),(939,1116972981198831736),(941,1053922586415644778),(946,3449191),(947,1121529913046393045),(951,10551929453568162258970),(954,16980517099),(955,3416427),(956,3481963),(959,2271899778577775247328590166507564),(961,27808651491856696322809878),(963,3514711),(964,47833453879327),(965,43432789884945),(966,129207314849999),(968,3416435),(969,3383667),(976,15089945614031377539106),(978,12064621030353373036610),(979,13208413748962376736809),(984,69822329082286605218234503),(987,826976288808761382545797021775),(988,8486466158589753508040),(989,51683221176352),(990,423388948615282714),(991,1292566082363998234),(992,1121528814205984976),(993,86441664446133808216096785),(995,851282596369686674),(999,810746350761476242),(1032,1441184320109936669),(1064,76473450488742895968469198),(1066,819735405792378934),(1068,837749804301860922),(1072,14315123807345938333762),(1074,981864992377716826),(1076,921139219441970303187357958226),(1078,20106703344301110340738612848971055138),(1080,51681073496096),(1082,1044962121035858055),(1086,1134987379708313724),(1133,117661569892447),(1178,1504246261309063238),(1179,1504264403250921542),(1180,196819561537571),(1181,1736913),(1182,113813011112078),(1184,2629919),(1185,11843233051280771596310),(1186,8634062630277010899082),(1187,10551947470165694996502),(1188,86447346669393529881427990),(1189,423388946266193945),(1190,157783677075488),(1191,3449209),(1192,3088705),(1194,1094503917638443206),(1195,1761433),(1198,4464634535076902141984),(1199,23622975519),(1200,28413151322158912619364374),(1201,8486484160886587252763),(1202,2892063),(1203,3506270),(1206,423355959239426062),(1207,3383390),(1209,3088695),(1212,6308888608),(1214,1080950781651853342),(1215,2028448957264014187371642338213922),(1216,66528238878776),(1217,3481959),(1218,1914086473058533414),(1219,544999334170386526),(1220,1058466873409683663),(1222,116562125701262),(1223,1288059732078305294),(1224,116562259992721),(1225,423369154989801494),(1227,10551947485560669921311),(1228,1080949679992578107),(1229,7261726632733512488302100442046562),(1230,86441664500191847218667534),(1231,1288079525166702606),(1233,226505704210464),(1235,282280554095039643588122443794),(1236,1396182408629731366),(1238,1441220604195176496),(1239,14020088512500382261301),(1240,837771247731761298),(1241,139104596893867),(1242,2629947),(1243,4611951761595084128287),(1244,1139543212648366288),(1245,522480785271013458),(1246,1139547611231568050),(1247,1139543212648317130),(1248,11326598117525976858630),(1249,963850593868234838),(1250,3514721),(1251,2892097),(1252,3481935),(1253,616566985867709921997995073568),(1254,119861130018911),(1256,414381199000338458),(1257,2842939),(1258,3416379),(1259,2580767),(1262,3440734),(1263,103367400792110192407535695),(1264,11584825526706189361181),(1265,3383607),(1267,2629943),(1268,1414228693312036890),(1269,2810167),(1270,3449175),(1271,2810143),(1272,28412966809694823701012506),(1274,2547999),(1275,1117010367546572857),(1276,1103511116020621519),(1277,3416445),(1278,1094504467595583658),(1279,86441664482175249685929998),(1280,2892111),(1281,3416411),(1282,968388282987126926),(1284,1085494517078286505),(1286,990912328639307915),(1287,8486484121853924925523),(1288,138548934582331),(1289,51681073430560),(1290,563001633689305117),(1291,28411823012470417455759374),(1292,95667310641286),(1295,8633787858466026315806),(1296,8929278060856559296542),(1299,132505111175335),(1300,9150670557827942449320),(1301,8486340030308973068315),(1302,16174882992),(1303,1080977723311128718),(1304,1441220604195176480),(1306,3383659),(1308,1040445877024571527),(1312,120410953375944),(1313,3039543),(1314,968387732895285383),(1316,139104396075209),(1317,113812742193233),(1319,1445688469694595098),(1321,2028448957264014187361744988487686),(1322,2028404384168011861222355525255174),(1323,1693419988063002680),(1324,9298275992726473170974),(1326,1117021357562339383),(1329,936862532081139847),(1330,136349642858551),(1332,132505379938511),(1333,14020088512500852293692),(1334,1693419988129865753),(1336,1058466322848465038),(1337,1085497266394235024),(1338,129207784038539),(1339,1693419987928932408),(1340,1139543212648317098),(1344,96723400612530075793293344),(1345,1139544862318485724),(1348,13651108582383788974135),(1349,139103053766856),(1350,1139531116342493384),(1351,136355885498548),(1355,990912328639144083),(1357,11585073225236054728730),(1358,1085481323140268174),(1359,1067481768574460076),(1360,13355960682153647882282),(1361,1950091627960090666),(1362,1085497268072218825),(1363,1630433364417462346),(1364,9335174029561348980936),(1365,132506722107441),(1366,1139545411738575036),(1367,1558314196654440474),(1368,1139547610761879752),(1370,1058466323049865370),(1371,14020088508102268911676),(1372,1040445877025054862),(1373,1728712),(1374,1094495120404332698),(1375,1040449725315760270),(1377,118211594215559),(1378,1810632),(1379,1810641),(1381,9150670557827942711496),(1382,2007240),(1383,968389382498336903),(1384,120410819149978),(1385,120410617741466),(1386,1736903),(1389,1914089222441615402),(1390,16616688732438838669006218255830958086),(1392,139104060407869),(1393,16980476117),(1394,391857152744226838),(1395,6308986905),(1396,119861130149983),(1398,360331405865566240),(1399,117661570228358),(1400,226503153811488),(1404,133605831188693),(1405,1094498968963555482),(1406,1058466322915647686),(1407,118211594494102),(1410,157786227572768),(1411,3468402234617380421654),(1413,10551929440923711389721),(1414,2842911),(1415,309513421755047010233657466894),(1416,563016481593081912),(1417,6308986912),(1418,1414162721943052317),(1419,3948026620722459328591),(1420,68725584314442),(1421,127007620407462),(1422,1099011915513651410),(1423,1053963273782313166),(1424,232749654376493142173167042574),(1425,1441220603993653277),(1426,7505387856700126030729720984199195),(1428,13356005721448725102666),(1429,8389353504),(1431,2028466291749516060052333485178886),(1432,3473502),(1433,62128715956303),(1435,856686849419560108616812060701),(1436,1135039612953886928),(1437,8929215044004330766538),(1439,360305564456271894),(1440,86441664356061815668711446),(1441,7933050324479804768394),(1442,1040449725517127830),(1444,3407966),(1445,86441553801710807428620317),(1446,1657386792527913033),(1447,9298280541963685626063),(1448,133605831123122),(1450,423355959239458838),(1451,1292563883072307222),(1452,2332709854981049872613224501952534),(1454,508966137829654545),(1455,1657386792527921231),(1456,1085485721589465289),(1457,1585318751183118368),(1458,2515308503280075497729613917339700),(1460,13208413754460270772294),(1463,3468397745861227175958),(1464,68725785231389),(1465,1121523315976364201),(1466,986399382491603098),(1468,423371354281426970),(1469,563013731404709948),(1470,563013732344250460),(1473,133605361344712),(1474,70126220951341723301773511),(1475,8634116677871190278351),(1476,114363101986891),(1477,1044962122311319758),(1478,175925887434777),(1479,1040455772629418119),(1482,1139547611231781084),(1483,16711868616),(1484,62128715849760),(1485,104575551798932479471476767),(1487,1139547061408858332),(1488,1085495067505270953),(1489,9298276039463033012434),(1491,777500098112323837167787278395),(1492,7302553858654636807934968194465862),(1493,1053962173532463302),(1497,1666456664482406450),(1498,1139544862251368668),(1500,67962582286409492337299852447543574538),(1501,123617277192007761833295906),(1503,15976001898295675289632),(1504,1094503917638443209),(1505,51680804995104),(1506,123616539322239865447612450),(1507,846853145309238580850876645446),(1509,134156727500883),(1510,846849518089057877544720253000),(1513,145657470096019569166547312004427082432546),(1514,9298280541963685781712),(1515,136355079962836),(1516,12175256455500821782571),(1523,69521130771167260804972683),(1525,157783945576480),(1526,114852565067372739238002739),(1532,9298240006267967594703),(1535,936862535503929483),(1537,8560329705972183711912),(1538,9335137998015014060238),(1539,2271889873848535090615370251567138),(1545,1139547061341741270),(1546,120960977616923),(1549,9335174031210750632136),(1550,563001634427633696),(1551,1139545411738632373),(1552,9335169527061367455956),(1556,1630433372470599754),(1557,7383693401798483610300883088785451),(1558,819750800968704143),(1559,517282369375258677201055587897399556145186),(1561,1121523315976626377),(1564,113652309244507547402813512),(1565,990912328638914717),(1569,1139544311555875029),(1570,2434178864865468816033824912195636),(1571,139103053611165),(1577,14610325769466728251436),(1578,1085494518957547718),(1579,1085494518957662409),(1580,132505110683753),(1581,120960977158219),(1582,8966203116541158547657),(1584,132506990485703),(1585,132506990485680),(1586,134698295345208),(1587,2039961),(1588,9335174029561348972744),(1592,1094504467595583690),(1594,1044962120432017577),(1601,136905372803284),(1602,121510733349021),(1603,2040023),(1607,1139540462862180509),(1608,990912328638898323),(1609,1441220604195110944),(1615,8892393620597372199057),(1616,132506721845329),(1617,1135039612953878729),(1619,1139544862049927341),(1620,86441664338047417159204889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb20afc3a30819 0xe4a0c5c0970316 0x17ca0c8c3710f4a 0xf941df43938f22) (w 0x47450c84130316 0xefe016837f0232 0xda209c28b05a5 0x222420b80a908ca)) (q (w 0xdfc1df850505be 0xb6c5a240378316 0x12744c6418b8746 0x14dc52a42db88fa) (w 0xe8c2ac437f86ee 0xde01b84d0877f 0xda24eca2d0709 0xacc04b802d031a))) (q (q (w 0xde20f8b88805b 0x154a04bc39d1539 0xce418c418d8ae2 0x149c48042b38506) (w 0xe761e183ae8673 0x2ba2268c3c1075d 0x17c2283c9cd06be 0x15ec2ec45238a4e)) (q (w 0x133c643821a8a5b 0xc94190859d0cbe 0x133e30d85fd0bfe 0x7e64d881f90c85) (w 0x17fc2fe80d9099e 0x16fa267c3970c36 0xc1c0ed82150bc2 0xe1449d83cb0c86)))) (q (q (q (w 0xc9425c859718ce 0x17f406c84cf03f2 0x125a0fcc3970bfe 0x4d44134325820a) (w 0x165a2c0c8bf108e 0x41459045b58b6a 0x175e21284068b87 0x239448c838d0815)) (q (w 0xcd455186668bef 0x4400688588c63 0x4437646658026 0x18f2351c013001a) (w 0x1cdc1d543ff87fe 0x1b2e297855a8757 0x196a36ecaad0c5d 0x1b7431646fd994e))) (q (q (w 0x1b7627388168c5b 0x1012386c5b30bb5 0x119c1d6440587aa 0x1c6e30d865c875b) (w 0x229239bc38d1139 0x18145e5473d8a4e 0x1d262d088448e87 0x1a8a2ddc5bb0cb9)) (q (w 0x14023a5c27704e6 0x1d562458c471516 0x136a3aec2270b69 0x1bb23b1c3e902b2) (w 0x147a045c08b011e 0x9f43514769884a 0x307c541478f84f6 0x1d5433047a58b66))))) (q (q (q (q (w 0x15c42ed47558cba 0x318c13988328f53 0xb44bc47ad8b72 0x2c4a3dac41f0f5f) (w 0x59a3e2c1af09ce 0x157422d47d180ce 0x196c302884b0bb6 0x1f1441f8ab109ee)) (q (w 0x20340168385035e 0x1eb43aa8353049a 0x19723d6c5b9083e 0x14021a5c6290696) (w 0x20340b584bd090a 0x15ec5458c47107e 0x2b9a3e2c2050bc2 0x252c3f547ef805a))) (q (q (w 0xb43218c6705ca 0x9942ea84df0c52 0x8141a58ac70f8a 0x2b1c2be8ba0840b) (w 0xd2c1be86428697 0x14821a5c57d158e 0xdac37b89c51942 0x85419687eb0362)) (q (w 0x190c32f82e5060a 0x25fa1bec02d0afa 0x8fc23c82b707ee 0xdbc09485210a3a) (w 0x1bbc34a874d06d6 0xbb407c81b112de 0xe1441e87eb0762 0x20e44178c8718ce)))) (q (q (q (w 0xd5441a802d1082 0xd2c1be862703fa 0x19720fec2050d46 0x6bc58942058b66) (w 0xbdc1c5897e86fb 0x162c1b58543043e 0xfdc3bb86ef1306 0x2d244b78b311626)) (q (w 0x288440681a912f2 0x197c1cb832d06a2 0xe1441e87eb08e2 0x196c2cf8c8718ce) (w 0x15744208839105e 0x14c42bd802d0556 0x210c3208a83108a 0xdf440642f78ae2))) (q (q (w 0xb417b84df188e 0x20dc2be857b0d46 0x137c3f741fd83fa 0x18a432183030fd6) (w 0xbdc1a586a285ef 0x1d2c41942f783fa 0x1d621bec5e10697 0xcb40d88521177e)) (q (w 0x1fac01686270cbe 0xf1c20f8c67070a 0xdf617b81fd06fa 0x18a432f82c50c85) (w 0x7f60fe82f706fa 0x136217bc4390709 0x1684055437d82b6 0x17561a8865e8157)))))) (q (q (q (q (q (w 0x2f023a5c4e5107d 0xe841c247c58796 0x204e2bc85528fdf 0x95412981751019) (w 0x21342cf85bf09d2 0x11a41f486ec89d3 0x1fbe1e087ee9063 0x1a8c2db89b313f9)) (q (w 0x133c2ff829716e6 0xe12427c52f0c36 0x188c32488798ae6 0xa5c2ff8b510c93) (w 0x8ac114840d0d46 0x156c109800900d2 0x8a63f789550a5e 0x8b406c81f30dd9))) (q (q (w 0x187c25c85fd0bfe 0x1bb40f9822c852f 0x17f42ff80d90532 0xa6431286488533) (w 0x84c12585930d46 0x1fbc4aa852f0ab6 0xd5411644b98452 0x1394263464983e2)) (q (w 0x253c177863a898f 0x20fc4e684c70e7e 0x7cc376883108ce 0x110432488351066) (w 0x18943118ba3109a 0xa5c14c884b0c0a 0x1574297855b03be 0xf3c11487ef12aa)))) (q (q (q (w 0x1bb2114c4b918e2 0xa7c20642978f62 0xa5e2ad82970016 0x20ca14cc7ad0bbd) (w 0x84c11486a3044e 0x1fbc4aa852f0ab6 0x213c2d980e6844f 0x14bc11385970fde)) (q (w 0x7c41ab82a28453 0x17fc41981f183be 0x84c2c183830c66 0x77c3f789550ab6) (w 0x89c2cb82290b7e 0x18740fc429f8a5e 0x1fbc4aa8577070a 0x19c27444b98a5e))) (q (q (w 0x12e414e8837052e 0x11742418507107e 0x2d443b385fd03e2 0x15dc1c2861d15f2) (w 0x25542df81df053e 0xf3c2cb87ef0ab6 0x8a429782270b3a 0x7c41d0887883e3)) (q (w 0x2d420f8c7ef12aa 0x16d443c86a30536 0x1fbc4aa855b0426 0x8a60f8852f044e) (w 0x45e1c1861d022d 0x45c5d185770709 0xa6c2fe86a30b6e 0x25542ad821301b2))))) (q (q (q (q (w 0x14bc11385970fde 0x18ca08bc22903e2 0x16fa0f8c6a30b6e 0x15dc0f881df0c46) (w 0x45c2ff8b51070a 0x84c11385970452 0x14bc3f789550ab6 0x7c61f18418822f)) (q (w 0x89e0d882ed1785 0x8a629389851661 0xb0c2fd80d9054d 0xa7608b8848852f) (w 0xa7e32184870939 0x1c5a0cbc1971951 0x6cc3e642a78d92 0x109444e4483834e))) (q (q (w 0x18ac1c244b99152 0x2b1c566865e898f 0x93c54f44e9878e 0x22e048808a8a0f) (w 0x2e6a2c1c6210e65 0xd2405845b58a22 0xd2600987ce8163 0xc922dbc4330a59)) (q (w 0x143405043258a2a 0x18962878b368143 0x1f0a315c50f0f6d 0x14444ce45178a2e) (w 0x192628789de8a23 0x27fa020c3c70081 0x142c4b346c98a2a 0xdfe0e3837e8e67)))) (q (q (q (w 0x3a239fc53d1889 0x14e443640e98a76 0x1eb628a8bb88ecf 0x175a096c50d0259) (w 0x14243b4450d8a12 0x1da62848b328baf 0x21a3d8c50f162d 0x17fa344c66f0d12)) (q (w 0x59a319cb510c66 0x13620b3c0090016 0x14bc5c247b789be 0x149c2a247c392aa) (w 0x1fbe1f180a88f9f 0xd601a854f01c9 0x8b22a7c9c50a39 0x8b62cb859500d2))) (q (q (w 0x25a1e9c3d30ad9 0xb1c32140978136 0xb1e2df85968137 0x3400880130ead) (w 0xeae1d5855a9063 0xa622adc3d50b1d 0x11242f742998b72 0x16e431680d29067)) (q (w 0x4400981ce909f 0x4c0e4486d801a 0x1bae35986ea9103 0x17f2442c6071159) (w 0xfa40b2488988c6 0x222e3d0870682cb 0x2b12316c62d0cb9 0x1eda446c4a30782))))))) (q (q (q (q (q (q (w 0x1d0c32847b78882 0xe3441d46518992 0x11561c684548e87 0x2112447c3e30f71) (w 0xb5208bc849022e 0xbfc43648918516 0xd7c3f8489785fa 0x4c00681ca8fe3)) (q (w 0x24fe09a881e9277 0x190a4a5c5711805 0x50c49f49538c36 0x41407a87fa927f) (w 0x256e0168b1292b3 0x5dc0b8805900e9 0x4e40a1880c80b3 0x1fcc07b889e82ef))) (q (q (w 0x4400a495992b2 0x25a621b85e0802b 0x2b124b5c463082d 0x25c623184d90796) (w 0x65a4bac10505ad 0x67c1b54197826a 0xad40ea497785da 0x197a4bdc53d0402)) (q (w 0x23ec476881d09f6 0x262e1778bc2930b 0x2d6201ec03d0995 0x2ca4cac89f12b2) (w 0x1c12059c255049e 0xbec5c6499d89d6 0x269619f8bba9343 0x1e7a2d4c4290b51)))) (q (q (q (w 0x13ac38349ab8f42 0x26ac30a49b389de 0x13bc4ce49ab856a 0x273e0f98b8e933b) (w 0x7c24ecc02303d5 0x23c51c49db8126 0x19c435d81ea811f 0x27963bc858a93bf)) (q (w 0xba4f9c3e30885 0x153c373402f87c6 0x27fe09f86688a9f 0x204a503c5710c85) (w 0x1ac4629481383da 0x282e2ae85528d63 0x28662d089e51661 0x286e28581a710e1))) (q (q (w 0x20f2318c02d0c61 0x27dc50ec3351436 0xbb463387fa9447 0x287644f8a23143a) (w 0xdaa511c41f12bd 0x1b944c986ef02f6 0x287445a4a2592de 0x180c5a8846a943b)) (q (w 0x28761af8a1c88d7 0x19464fd8a030ca1 0x19a2519c99d03a9 0x8741314a378202) (w 0xc6a51dc1e31473 0x13944b0454f8a9e 0x1aaa285c50b0286 0x1c324b0c35106a6))))) (q (q (q (q (w 0x262c47c4a3d8aea 0x258410c821512a6 0x27da10cc26511f6 0x10bc4af496198ce) (w 0x222e214888a947f 0x197447c89f718c9 0x318c5454a478e36 0x8660168218949b)) (q (w 0x181430d8a6d11f1 0x13ec10c865f14a3 0x1a944a7894711da 0x23ec1b786ef0de6) (w 0x23e210cc26505da 0xb4302861b1302 0x65c4a08b8c94b7 0x297e19982ed005a))) (q (q (w 0x2d2530c0791471 0x16244794a67807e 0x167c29283cf0b22 0x50c26d88ec94df) (w 0xb44384a7b8262 0x258453fc32d14fb 0x26060168980950b 0x181430d88f913ee)) (q (w 0x11043de4a878cbe 0x19545234a918c02 0x23b44e681431522 0x2a1454384df09f6) (w 0x287447d883d116a 0x227c10c883c8cab 0x17fc537865a8433 0x253c0c18a7b14a2)))) (q (q (q (w 0x1bbc37986a5146a 0x296c32f4a35805a 0x28d44bb832d148f 0x227c3fd82ed12b2) (w 0x22d450e883d11f6 0x29465828946946b 0x137c27d88ed139a 0x22d432a8959146a)) (q (w 0x195650e88fb107a 0xccc016896110e1 0x273632a88b5103a 0x1fea51ac4b113ed) (w 0x195440e89cd14be 0x195641e889f116a 0x9944e6c02d1425 0x186623a86189427))) (q (q (w 0x19a235dc6bb0ce1 0x7ec07d8101009a 0x296e0a189470a22 0x23d43ed842f16b9) (w 0x93c355827704ea 0x261431486610b3e 0xdbc175867114b6 0x262c33f86f911f2)) (q (w 0x232401687330cce 0xa2c47d885f11de 0x9940b5889f11ee 0x9d61978331065a) (w 0x2892355ca13107a 0x227c47b828b12c2 0x23e601688b5107a 0xbac13181e305a5)))))) (q (q (q (q (q (w 0x7ec3388079043a 0x19fc0a18a5b0a22 0x258633386e112ce 0xdfc0f182eb0825) (w 0x87403c804d04c6 0x7ec0c280fb0202 0x23b426c813116aa 0x17c42f9844112c2)) (q (w 0x199c3c8867f0dc2 0x23bc4648b4912ce 0x181447b828b10be 0xcb4198832f0cbe) (w 0x22d401686ab11f2 0x20f450e88fb113e 0xb45a4437f8caa 0xc6c47cc9d50d57))) (q (q (w 0xa2c41e813512c3 0x2074199889f11ee 0xdfe45a865506fe 0x227c45a89f71449) (w 0x20f40168c670502 0x6e403a498586fe 0x32c0ef817102ea 0xaa4152800f01aa)) (q (w 0x6e412a80748553 0x354065817102ea 0x17e414b8125001e 0x2074154865f0cc2) (w 0xdfc4c2832d0666 0x1d650e88fb116a 0xa04145865511ed 0x11214bc89f116a)))) (q (q (q (w 0x20f43fd889f12b2 0x4d43df8196808b 0x256410c8274832f 0xccc40e87fb107a) (w 0x291c47d4219808a 0xcb444f87fb05da 0x287414b8075008a 0x23c40f9826284eb)) (q (w 0x270c2938079043a 0x5544798181063e 0x13541f283e30262 0x251c47688db09b2) (w 0x30544ca4181907a 0x17c42f984410302 0x251c476865f0c0a 0x1b6433f89d50f22))) (q (q (w 0x9d447b88910dbe 0xcb4199881d0432 0x1fec4ac82ed008a 0x23ec44f88b500ea) (w 0x11614b883d143a 0x13ec47681430a9d 0x1d626f883d005a 0x19a20c0c135149d)) (q (w 0x61407d81010092 0x90433881351682 0x1b9c350867f02da 0xdac17582e70636) (w 0x217c47788c906da 0x60409a84df113e 0xb441e8075103a 0xc7c4e985b48093))))) (q (q (q (q (w 0x404334804d009e 0x50c0c1818501f6 0x6e421c8a6680eb 0x9ac13687db11ea) (w 0x61403a80790ce2 0x50c42f88ef1192 0x28d41b78b0504ca 0x13ec62388ed0226)) (q (w 0xcc4199832f103a 0x137c41e889f0092 0x29444764049805a 0x65a03ac4df09f6) (w 0x256403a881d0666 0x11401680490ff6 0x23ec44f88b5052e 0x20f40d3883d143a))) (q (q (w 0x1263028a82808b 0x1b9203ac61b0cbd 0xd7c02241138516 0x15241da856e808b) (w 0x114443416d8a8a 0x60609d89fe808b 0x3ec51b41978ce2 0x17c430c85f48433)) (q (w 0x1adc3cf85290483 0x133a13ac6710cf2 0x2c6c55242978a5e 0x14a430585f08553) (w 0xa8a1bfc75f03aa 0x188432f44cf81b2 0x17341db856c8a9f 0x15b611f82450b9e)))) (q (q (q (w 0xe122b7c5b30bbd 0x256441e45f98f8a 0x13940a186508c33 0x29d403280a88ca3) (w 0x27a432846558b3a 0x320c2f046518286 0xd6c44346a185ee 0x149c2fa46b7808a)) (q (w 0x1d41e58c468dcb 0x10e455247bf92a6 0xfd61fa85b08f8b 0x1f6e2b984390bc1) (w 0x163a3fdc6290b75 0x20762938b490eee 0x2aa242fc77302d9 0xbbc40a489f87b6))) (q (q (w 0x236e4e08294916b 0x23ce49984e5120d 0x52a47dc57512d1 0x126a0a5c66f0d36) (w 0x236a34dc37106ea 0xdba46dc1c5018a 0x2656175898584d6 0x27060828b570edd)) (q (w 0xabc1a3c6eb068d 0x270e17386708dd7 0x274e04180850295 0x27a6129824d0f51) (w 0xe261c4842315c9 0x27de45285711151 0x12d24ffc137160d 0x284e32184850796)))))))) (q (q (q (q (q (q (q (w 0x1fca50ec4e516f5 0x1faa101ca650406 0x2896248895901f2 0x86a49dc0111275) (w 0x139c582421b8c36 0x83c6014a359696 0x27fe27389fe841f 0x2d543c384c1092d)) (q (w 0x1f4a260c9671626 0x21c251bc7e505de 0x1574650487185de 0x293e1ea8aae948f) (w 0x1dea3a5c74b1099 0x13b43834a518cd2 0x21c442544f189e2 0x14e431c4871906a))) (q (q (w 0x4144504a5b8a7a 0xfc426548ed91da 0x138c5a487bb1406 0x2de20f80b694bf) (w 0x52533c9a51365 0xd2200ac00d0026 0x2cac4574a6f8586 0x29ee0a1889894eb)) (q (w 0x42a542c4df0f49 0xedc39f410b8d26 0x1cfe13e88fa8d27 0x15fe13e857f12d1) (w 0x23ee0d781b30f95 0x111e26584470991 0x1522543c2ef0c7d 0x13433a4a91871a)))) (q (q (q (w 0x22d645a882a9527 0x2a5644e82ef11d1 0x20c619482ef1061 0xc1618285790c85) (w 0x2a661a983510cc9 0x19820bec1af02f9 0x4c3934a9d89f6 0x17d254fc011001a)) (q (w 0x25fa551c28b0892 0x25fe437890f11a6 0x176a0a3c1470ce9 0x5140a34aad9852) (w 0x2ace2228a52828f 0x24ea312c4e70c49 0x189440b4247848e 0xd242354625917a))) (q (q (w 0x2314288884c9277 0x28d60ce8a349583 0x1faa564c1b11009 0x130256bc1a70362) (w 0x21b449d40f781ee 0x3443244c18026 0x10d2432c0130022 0xd2435c493b87c6)) (q (w 0x74e23b81d295b3 0x2422116c5b30459 0x50c4844ac19582 0x56426b4adf918a) (w 0x39e1d180e682b3 0x135e008800d1101 0x12ee25183c10975 0x74a36ec6dd116d))))) (q (q (q (q (w 0x261c3d184290856 0x157c4b789791626 0x220621287f883a7 0x209a4bcc1cb0b39) (w 0x16fa3e5c7cb085e 0x7044bd425584aa 0x25ee1658a248b7f 0x1012512c34f1531)) (q (w 0x14245b144058a1e 0xf4e29c83d28a13 0x1b0a427c1df109d 0x14ec3bf46c38386) (w 0x170e28a85c28eff 0x27c2358c53b0d61 0x141451a45158a2a 0x7460e8856c93e3))) (q (q (w 0x27fa2b6c1c515b9 0x7c44cd49ff8a0a 0x194628286509337 0x2872350c27b0d41) (w 0x6744ff45058a0a 0x63e0d7818e93ff 0x1152223c50f088d 0xe0c21e44558a26)) (q (w 0x131e263865e8a1f 0x1d0c42145139516 0x287634d88c88e87 0xeaa51ac253058d) (w 0x3400880130392 0x208c09c88fe8023 0x151401381908027 0x2a6623184d48323)))) (q (q (q (w 0x241a19ec33d13c1 0x72c16349e189ce 0x2b761ad8000858f 0x2b9e0d781a71019) (w 0x1362574c1a71075 0x69c4214aeb89f6 0x10e021812e95e7 0x2a4a376c1a70dd9)) (q (w 0x5d2549c1d5003a 0xcc433c41758582 0x2bd627d882a8583 0x17d257bc35b1129) (w 0x2ffa580c1c5038e 0x1124372406980d2 0x261617c89848dcb 0x8b453c8249109d))) (q (q (w 0x73453c8632845b 0x72e0e781cb03b2 0x2a020eccb2b1189 0x2932319c96f0dde) (w 0xb0c20746598cb2 0x103e53484148587 0x9c220ac237134d 0xd7c00049a785f2)) (q (w 0x1660de8058949b 0x35e06a80d70c05 0x180e0d981b10f91 0x156a376c1550dd9) (w 0x11345594a818a4e 0x18664bd86189567 0x2c7a581c0ed1689 0x75c1634b0588ba)))))) (q (q (q (q (q (w 0x2c1e00483ee858f 0x2e2a163c1cf058d 0xb44b74b098ae2 0x21c6016887092df) (w 0x132601681430991 0x2ada58bc0810fcd 0x6cc3ec4b1b866a 0x2c9e0d3883e8fb3)) (q (w 0x3072596c1a71089 0x3d44a14b33805a 0x13fa4a1c02d12ee 0x1b6c28b44ff8706) (w 0xb5a36dc02d084e 0x194259ac2f103ca 0x211a328c6a713aa 0xb452647498e92))) (q (q (w 0x2c4e56b8b12949b 0x2cde46e84251205 0x318a3edc2790fb5 0xbd43384b3d8b66) (w 0x255c5268b12968f 0x209a589c02d09be 0x80c1b74b49835e 0x2d4e2128ac89697)) (q (w 0x19925abc2ed0ff9 0x25acc27b04fa 0xae41a34b5b805a 0x277601689dc868f) (w 0x21fa4c5c02d1315 0xd5c0004b5d86ae 0x1bfe37f877c8003 0x212a000c02d0001)))) (q (q (q (w 0x69c41a477d834e 0x1ef601687bc96c7 0x2b625b3c5b30ea9 0xb456e4ad990da) (w 0x1e40f1826295bb 0xdbc0c382d704ca 0xb437c86ad0dc2 0xffe01683fe96d7)) (q (w 0x61a0c1c02d0305 0xb424a4187805a 0x14860168520892b 0x61228ec02d0a39) (w 0xb40c44185805a 0x132e01684ca8313 0x146a28fc02d0a3d 0xb424c451b805a))) (q (q (w 0x126e016849a8933 0x133224bc02d092d 0xb44d144cd805a 0x101e01684069347) (w 0x102a204c02d0811 0xb44b6440b805a 0x285e0168a1692db 0x2c8250ac02d1429)) (q (w 0xb45874b21805a 0x2c460168b10961f 0x264a5a0c02d1681 0xb43334993805a) (w 0x259e01689668ccf 0x7ea598c02d1661 0xb45e341fb805a 0x2d560168b5496db))))) (q (q (q (q (w 0x272a35fc02d0d7d 0xb45e649cb805a 0x17de01685f696e7 0x8a2055c02d0155) (w 0xb44dd4229805a 0x116e016845a9377 0x89a4aec02d12b9 0xb43dd4227805a)) (q (w 0x261e01689868f77 0xf25bbc02d16f9 0xb450c403d805a 0x25601680949433) (w 0x63a40ec02d1039 0xb452f418f805a 0x2de60168b7894bf 0x5f234dc02d0d35))) (q (q (w 0xb407b417d805a 0x1b6016806c81ef 0x74a089c02d0225 0xb401d41d3805a) (w 0x3c601680f08077 0x28725b8c02d16e1 0xb45cc4a1d805a 0x2b601680ac96f7)) (q (w 0x18ca5b7c02d16dd 0x1e1c24c402d805a 0x256430c88348c67 0xf609c803c8c33) (w 0x22925bec9ef0935 0x170e47888430b86 0x147a478c081030d 0x25040c2496592ca)))) (q (q (q (w 0x1c4a5bfc135035a 0xfec2e7471387ca 0x10a43a687850a3e 0x1084271851e87f7) (w 0x2e0609a81848853 0x294a5c2c6a51345 0x294a5c4c473018e 0x2d1223cc4790176)) (q (w 0x16e42614a5388ca 0x2806500851e9717 0x93e3e0824f0789 0x3bc09480bb0305) (w 0x3be4b7874c8177 0xd7c4494b8f8a36 0x199a5c8c1a71092 0x1ecc6174b938d5a))) (q (q (w 0xcd4333896f0df2 0x2e6e4b786ee9733 0x27ec355436986d2 0x18bc25880ea973b) (w 0x1ab40c3462f8592 0x2e965c8895a9743 0x2eb61e383c115f9 0x2ac25d7c4490f79)) (q (w 0x1e1c0964bb18872 0x2ee622484cc976f 0x2d6a5ddc1fd1095 0x2c342664bbd84ee) (w 0x16c652885b0961b 0x1c7e38f86ad0309 0x2d6a528c28b117d 0xafc260425f84be))))))) (q (q (q (q (q (q (w 0x84403a860113d2 0x15c42a885590a6a 0x9e45ad4211940e 0x13445838616977f) (w 0x16c2268cbab190e 0x2d6a2d8c221043e 0x8f418e461784b6 0xd6c4544245848a)) (q (w 0x1c7e38f8406960f 0x2ac25e0c57b0bc1 0x16e46474bc38b66 0x2bc64b78af0978f) (w 0x196a5e4ca8b0cbd 0x137c28f4bcb90a2 0x250e0cf8942979b 0x17445e7c96f0f09))) (q (q (w 0x2f461c585428ba3 0xfcc1ef82a70449 0x1324266823900aa 0x1a043a0831f0636) (w 0x50c2fa87970f2a 0xa9e50186aa80ab 0x17d45edc7910d55 0x2f7e145899297bb)) (q (w 0x193a5f0c7870935 0x1e1c4b34be3973a 0xe4e1c986aa97cb 0x2fa60e181c70b1d) (w 0x20f25f7c9c91661 0x10dc2ef483d86b2 0x69c41e86b697e3 0x2b6e56d8b30907b)))) (q (q (q (w 0x17825f9c4e50a39 0xd5c0224bf58aea 0x137c28e4045910e 0x2fde26f895a910f) (w 0x2cc204dc2c50135 0x16845f142c58ef2 0x2644128841a97f7 0x2ff6157867284a3)) (q (w 0x1fea5ffc4250a41 0x82c60347fb83be 0x300e166816c9803 0x106a603c2ef14f9) (w 0x106a12ec55504ba 0xf5456d4c098122 0x17ec19384d895b7 0x17ee1ea84cc864f))) (q (q (w 0x2952605cb9d0ca5 0xc74026801d043e 0x259c33f8b55030a 0x19d2606c6ab13aa) (w 0x24dc286804b0042 0x22b453b88a48a1b 0x18ae5f7862a94ef 0x273253bc20314ed)) (q (w 0x18cc4b34c0f84de 0x295260ac38d1823 0x82400c823f056e 0x4ac1b780bb0252) (w 0xcd460540bb830e 0xade3038b768413 0xdac133826b168d 0x2cbc24a4a5586da))))) (q (q (q (q (w 0x13543e884d8965f 0x2d1e0cd88108fa3 0xdaa5bbc26515e1 0x48439340bb8176) (w 0x2f6c2f8411b8236 0xb16162858e8243 0x4b424c88ed107d 0x302e17788c28b1f)) (q (w 0x22ac4248b910d91 0x240c0a188be982f 0x307630385f09833 0x28a60ed85b91451) (w 0xcf260fc28b03f5 0x27ac448433d93ae 0x28c24ebc0f90932 0x23424f3c89113ce))) (q (q (w 0x308e1b983770b12 0x24bc612c2ef0159 0x321c1ad88ab1722 0x92c2c98230984f) (w 0x394034c26300d2 0x106c2f085df0746 0x10dc13c85d30832 0xd6c1ab8c271252)) (q (w 0x92e5ad80e58126 0x1f8c5c8842f0f5d 0x137c58d424b8496 0x248c57584d91262) (w 0x126c41481f10882 0x4140988135120a 0x22ac424876f0c9a 0xe1c5c8835b06be)))) (q (q (q (w 0xbb450d449b8836 0x293442484ad100e 0x224c19a835b1156 0x10941e289288b27) (w 0x324c1328521083e 0x246c4b786ef0e9a 0x164c47b8105182a 0x2124449835b1156)) (q (w 0x18522c9cb91149a 0x8242e9c64f08ee 0x18564b787b3066a 0x60a414c4df1749) (w 0x4c4220838716fa 0x246e26d84d5083a 0x24bc55483c70935 0x24c43d986ad0f0e))) (q (q (w 0x25bc33389671316 0x41448d83e31666 0x21245c8835b1156 0x23045ad85c1149a) (w 0x4144b6491b9052 0x1e4449835b1156 0x29344248b911236 0x167c21285ce9237)) (q (w 0x24c43c2832d0cc2 0x239c599896f139a 0x20a641488c11722 0x92c414491b9236) (w 0x20a648d88f70497 0x23dc3b78add1155 0x50c333824b0d5a 0x21245c88829120a)))))) (q (q (q (q (q (w 0x126a125c8c1149a 0x39404988f71446 0x1ba2072ca4d1092 0x6042b6867105ce) (w 0x305c3b78083010a 0x2e44439891111aa 0x126e4558a4d1092 0x2354173850d03a9)) (q (w 0x264a286c8731222 0xcbc18886710432 0x136c1e7850d06d6 0x2354098813f0276) (w 0x21245c888731222 0x1c744b786ef149a 0xcbc0ea450d92ce 0x15b433a831b1053))) (q (q (w 0x61407d81010106 0x199c34086ad16aa 0x143426f85d69237 0x239c48d8143120a) (w 0x1ecc356878701ca 0x25bc33389670e9a 0x2e44439891111aa 0xd6c4558a4d1092)) (q (w 0x9bc13488930fc6 0x396460824b04da 0x106420d803500d1 0x9e4049896917e2) (w 0x144201ac43706b6 0xd45ad40699726 0x612125c0e51252 0xbac1988197832e)))) (q (q (q (w 0x2734356810105ce 0x1436333896d15e2 0xb7c05484650e25 0x23dc4828131082e) (w 0x3b40828511030a 0x2e44333896d0d5a 0x19c2389ca4d1092 0x5fc10c831b065e)) (q (w 0x264c0c089c29447 0x1a042b68a2316aa 0xcc44e6456d8cce 0x1bbc4ca856d04ce) (w 0x1c4c03d807d12de 0x2e44439891111aa 0x612389ca4d1092 0x25b435681010302))) (q (q (w 0x99c19786710cce 0x244446a836f06d6 0x2654526884910e6 0x99c0cb49c39722) (w 0x25b428686ad0202 0x244446a82e70cce 0x29344248b9110e6 0x22ac5c889951386)) (q (w 0x1c4c03c8b9b06b6 0x23045ad835b1156 0x16720cbc24b0fc6 0x1262115c3e70456) (w 0x164c497424b820a 0x16cc57143e785de 0x15cc1ca4593870a 0x164c2d98c61167a))))) (q (q (q (q (w 0xfaa1caca790a66 0x16cc3d485331786 0x2a2c54143eb967a 0x18ec0a18605120a) (w 0x1bcc371894f063a 0x24bc177836b0dde 0x15745b3832d07d6 0x87412c8b3d0e1a)) (q (w 0x29344248b91072a 0x28c21cac35b1156 0x25bc5c886ef07ce 0xd6c45583951262) (w 0xe565ad88e71252 0x50c4828457163d 0x235424d891b11ee 0x21245c888731222))) (q (q (w 0x1b8435688e7149a 0x24121f3c8ab0cce 0x2b6c2c6813118b6 0x8fc11b8243063a) (w 0x1aac3bb86670d02 0x20c042856c87d7 0xdbc286833105d6 0x126e4b786ef06da)) (q (w 0x23dc49784ad100d 0x251c326863f01ea 0xf9c482820b040e 0x121423e83eb163e) (w 0x1ab44b787a31246 0x239c455849b0cce 0x21cc5c88a4d1092 0xdaa1f3c8d51222)))) (q (q (q (w 0x7fc10382d3061e 0x9941f3849c87d7 0x224c1ad88ab0936 0x24a40cb88e7072a) (w 0x21cc48888d501ca 0x230452688491722 0x2a2c4fc8a8281cb 0x19520cbc43314d2)) (q (w 0x3d45b7439587c6 0x12761f1893c87cf 0x143617680f5142d 0x164e176819f00d9) (w 0x195609783cd1589 0x1c4e321862715a9 0x1b223f1c9911571 0x125a403c10516fa))) (q (q (w 0x27744f6895b0f6e 0x21ce29189008f6f 0x482291c5231049 0x48642488431442) (w 0x187450384af060d 0xc1e0ed81df0d42 0x281c2438a2d0969 0x212607c8498896b)) (q (w 0x106a19ec33d1681 0x110424a48ab8126 0xe0c3138bc89183 0x235613c85e08c4f) (w 0x1782473c38d1181 0x2bac573457d8afa 0x17f630d85fc91ef 0x2c7a317c4890c5d))))))))) (q (q (q (q (q (q (q (q (w 0x67c2864905941a 0x1ee65f387b88a1b 0x1b1236dc1a50db5 0x66c5bf46c58386) (w 0x248e29c8c009237 0x3da3f1c3830fc5 0xdd45c440f78342 0x163e248858e9253)) (q (w 0x16c2497c3751565 0x1bbc1b645b18386 0x8424e1c1870d4a 0x12c36442119506) (w 0xc1c2de414b8296 0xbbc41a43078f52 0x283610183fe93f3 0x21320d5c33b0355))) (q (q (w 0x55c40b433b962e 0x12f426f84f309b6 0xcd4328899e82af 0x1ff407a88a08ca3) (w 0x23740a188b2942f 0x50c2fd4a219076 0x69421387ba9447 0x2ace0d38846834b)) (q (w 0x2ae60ca817315cd 0x226256ac9f91095 0xbbc4954adb9816 0x2dec4954b179152) (w 0x94c5ca4b1b91d2 0xbbc5184b7d80ea 0x1f325c4c90716ff 0x6123e6c84704de)))) (q (q (q (w 0x13944754b85970a 0x2e9608780da9737 0x284440b83451189 0x284631185d4868b) (w 0x12525cdcb9b11b9 0x1b543b54bc3871a 0xa2c4984be796e6 0x24c618e831f066a)) (q (w 0x300645281051085 0x146e28e8b530a35 0x125c45280f91001 0xfa42d54b539786) (w 0x16ae21288be87d3 0x18022bec2770af9 0x2aee31182c31576 0xd244368b510709))) (q (q (w 0x1cdc60043499576 0x1d0c24b8495064a 0x108c4d94737892a 0x19c255dc51d0a42) (w 0x81c329830b0486 0x1b12605c36d06d6 0xc640288c17846e 0x2f940504c278636)) (q (w 0x30a63e689cc8143 0x205a617c9831661 0x24fc45b813702ee 0x5de2dc8aa4826f) (w 0x228249fc3331035 0x9dc51e4a7b94f6 0x211c0cd8826954b 0x6460c885429863))))) (q (q (q (q (w 0x1f9261ac4e712b5 0x2c1d64c378366 0xfc41fc8588875b 0x834100854487e3) (w 0xe145348bc08a8b 0x20245328b8c9783 0x153e27e854e971b 0x21b43118b130cbd)) (q (w 0x315c0bb8559144e 0x13a41c2839f0ae6 0x6c40d787e882ef 0x22f429388ba873f) (w 0x1cf639e88a68ab3 0x2eb63c68bad0709 0x62261ec3b908f1 0x319c50941899726))) (q (q (w 0x68c4234a138c36 0xe842fc4c3f8fc2 0x17e62728b8e8743 0x310604681110325) (w 0x11740b38c851311 0x13320b3c3830fde 0x20cc4774c458286 0x14f429b88fd1222)) (q (w 0x20fc37288449067 0x76445b48ef9086 0x24460c08b0a83b3 0x2d6a015c02b14c5) (w 0x29a45d54a63813a 0x1eec2e382089617 0x9bc5784c499666 0x28d651a85969897)))) (q (q (q (w 0xb3c451889b1819 0x9ac15681c30182 0x29f45bc896116aa 0x1802626c3351666) (w 0x63232bc7c70cae 0xb7a26bc4d710da 0x134c0af8c2d0062 0x17fc23387c68063)) (q (w 0x251a2ffc61b0bfa 0x11042644c2d81ea 0xa8c3e381748993 0x17fe2ff807482eb) (w 0x21aa3e3c41f18b1 0x313e0e181c70ab6 0x17a430ac79f0c29 0xacc2c586310f42))) (q (q (w 0x1a0459887790b42 0x314619a8bfb0cce 0xb5230ac7a10c29 0xa0c518896102f6) (w 0x199c37086f905ce 0x10ac3834c53866a 0x314c10483f70f42 0x17a434985cc98b3)) (q (w 0xacc2c5863118a2 0x1a0459887790cfa 0xcd45fd84770cce 0xace2d0820907ee) (w 0xfdc15983b717a5 0x26b404a85cd05d6 0x199c37c8b310cfa 0x82419a8bfb08ee)))))) (q (q (q (q (q (w 0x39c35b42b38b42 0x24d424a88e90d27 0x1e1c38e85870bce 0x102400e84988b0f) (w 0x31c1ee84510cea 0x161c2fa8b29097e 0x1c1c1da8561123a 0x1c7448988d710ee)) (q (w 0x2cc43bc89670f0e 0x11dc2e086ab0f22 0x1684104833517f6 0x1cb438b88c30442) (w 0x1fc29383d2876b 0x1de42e483b506f6 0x18543d082091662 0x9a40ea88c30b42))) (q (q (w 0xed6489826d10ee 0x31641e9c35f1095 0x2a6c29a83b50156 0x18545ad85e50516) (w 0x235c43b82b318a2 0x11dc33386811226 0x1684104833517f6 0x2252055c8c3124a)) (q (w 0x2ac62983b587a6 0x1f40c040ab9186 0x312a1e9c1870306 0x171c22d44098346) (w 0xd5c072445b8b8a 0xe561ca893a81cb 0x4f45aa80c30999 0x101a061c9670e82)))) (q (q (q (w 0x13641e784df1402 0x2f3426a449989ba 0x1c7c35283cf0e9a 0x126624c8131030a) (w 0xb52072c0e51125 0x1b8407a8b550622 0x196454144bf8cce 0x158659e8b6689ab)) (q (w 0x29f22c3c4df0059 0x1e844d28bfb056a 0x19664d28c06856b 0x256a38bc3b71245) (w 0x99c21681d5133a 0x25bc3778301130a 0xe9404e841c8e3f 0x2fbc20243a587c6))) (q (q (w 0x29f41888992880b 0x18dc53e47a196aa 0x136c1e78b249127 0x4c457584fb0882) (w 0x52e0a58182912b 0x2e443028463174d 0x1be451889811622 0x24ee19a86670d02)) (q (w 0x21a2500c60717f5 0x68c599479d8f3a 0x1b1418e426f84de 0x2c9613c896890d3) (w 0x2182365c6cb01c9 0x2b5a5c8c4e109c6 0x167c10447f18fe2 0x8be11780e497a7))))) (q (q (q (q (w 0x312e3e980811139 0x31463f2808111d1 0x314e40280f91151 0x1d5262cc76b02d9) (w 0x83c2a94c5b98c6 0xcdc143831a841f 0x26f64de80e4866f 0x317e1da81351055)) (q (w 0x392632c6e10ccd 0x30c44e643ad875a 0x2fb2635c8bf1332 0x25bc4b087bd0f66) (w 0x21344d6883697db 0x31be12186b098db 0x31c622486071375 0x81c14582e7184d))) (q (q (w 0x109c4b288f098e7 0xf94642815891e3 0x25964fe80e482b3 0x392231c46301c9) (w 0x187c072429b8536 0x188e31180e48c3f 0x392300c60101c9 0x179429a452f8a5e)) (q (w 0x186e30d80e48a6b 0x392310c62101c9 0x1174072445988b2 0x118623080e488bb) (w 0x392236c5e508d9 0x119c072446988d2 0xa962f282a488cf 0x39230ec61d01c9)))) (q (q (q (w 0x2af407242a18542 0x14ce2f2853293fb 0x392547c5e5151d 0x2e8c0724abd95f6) (w 0x2e565ca80e495f7 0x3925d1c5e51841 0x31740724c219886 0x25564aa80e49887)) (q (w 0x39257ccaf901c9 0x160c0724b5196a2 0xfb62f283ec8b07 0x2cea5d3cba701c9) (w 0x2e0c0724b3b8bca 0x2e7e2f28b9e9707 0x3921cbc39701c9 0xb84072472f8e5e))) (q (q (w 0x7e60fc80e485c3 0x39210bc21701c9 0x1f0c07246b98d72 0x222644480e48f87) (w 0x392427c5e5109d 0x1c64072471b8e36 0x18b62f2862c8e33 0x3924a9c95301c9)) (q (w 0x306c0724125824a 0x25c64b880e49837 0x38a4b5c96b01c9 0x1d407240e38bca) (w 0x1efe3df80e480eb 0x392235c46b01c9 0x2c740724297852e 0x8b62f2822c963b))))))) (q (q (q (q (q (q (w 0x3920e5c1cb01c9 0x2c1407240d781ae 0x2a6654c80e4960b 0x392317c5e50c5d) (w 0x86c07244c18982 0x17f62fe80e48437 0x392193c32701c9 0x17940db4307860e)) (q (w 0x4862f28120836f 0x392341c68301c9 0x2b640724b7d96fa 0x284650880e495b3) (w 0x392498c5e51261 0xd2407243e987d2 0x194632880e48693 0x3920bbc17701c9))) (q (q (w 0x153c07245ff8bfe 0x284e50980e48a9f 0x3921d0c3a101c9 0x179441946578cae) (w 0x3960b380e48bcb 0xcc418b823706d9 0xbac17382cf0ce2 0x22fa0b3c6810df2)) (q (w 0xccc53e43179332 0x266623189449067 0x279262ec2ed14f9 0x193a4f2cb310a4e) (w 0x25f42e74c77866a 0x157c3e745cf908e 0x292e03c8a4a98f3 0x1384445c42b1115)))) (q (q (q (w 0x29f43d7895b065e 0x1b744ad4c7b95e2 0x22fc5bd88b298fb 0x22a41768bde98ff) (w 0x18144c04c81900a 0x32261018b109907 0x54c20d4c8b915e 0x10bc44e87d30746)) (q (w 0x29f20a9c41f16f6 0x255c1018c8d835e 0x226440a8333190e 0x6bc5b84c8f8002) (w 0x325e5bd88a8992b 0xfb658f847d07d9 0x18e41d985e70929 0x178433c855d09e2))) (q (q (w 0x16342c48265046e 0x2a3419683cf06da 0xe0c243847d0cbe 0x1e1c4b787a3083e) (w 0xbe4598877912ce 0x163626f802d05ea 0x28b42c4825d0e79 0xe145eb83cf0782)) (q (w 0x1de41f6858d1676 0x14d43338b310df2 0x2e7c609859f114e 0x226c42988a3115a) (w 0x228426f8c8f008a 0x148420f881509ce 0x14b439e8aa684bb 0x2cec1c283cf07b6))))) (q (q (q (q (w 0x1cf2296c535114e 0x16241728265096a 0x167c53e836d079e 0x11f4571832d151a) (w 0x1de429683830c4e 0x229c4b78b310dde 0x12d66478bad18ce 0x1dd425a8c8f07d9)) (q (w 0x148420f88a904ba 0x137c40a84e71142 0x198419689cc84bb 0xf3c2c4859f0b8e) (w 0xe0c1ed8b3b0e7a 0x14d445385c11552 0x273225acb310ef2 0xbd444586790682))) (q (q (w 0x12d445680ad05f2 0x10ac44e84f1175a 0x228c290825d17fe 0x137c647889b10a6) (w 0x205427388a109da 0x3be40a81af01de 0x3bc40a81af12b5 0x22bc64a881481df)) (q (w 0x322445640ef81de 0x22b42ea8c8a84bb 0x18bc23680eb190e 0x56c0b880cd070a) (w 0x1eda066c47d01de 0x972075c04512b2 0x3341a788af190e 0x3ac5fb80ef06fa)))) (q (q (q (w 0x3bc0ad87f30342 0x2c42075c957019b 0x12dc09788af05ca 0x11b425980e1079a) (w 0x137c076837d08fa 0x3bc0ad895b0f6e 0x69c0adc8ad008a 0x33463380eb019a)) (q (w 0x6140278bb8819b 0xecc5c886690282 0x3f408187af12b6 0x259c3a0867f0142) (w 0x1e1c2c781a701d7 0x214c451804512ce 0x255c45088351136 0xf3631785d48683))) (q (q (w 0x4c45aa80ed0975 0x2c40db83cd02e2 0x684066848f069e 0x2a3c07783850fe6) (w 0x3bc1a7865f090e 0x3dc0228c8709be 0x256c06688a10fe6 0x68453a87f30342)) (q (w 0x33445083410fe6 0x69c5fb40b1906a 0x1a4a0dbc835019b 0x11cc4dd8b730a4a) (w 0x1abc33c870b0e0e 0x229444e836d0662 0x22a44c38bff0b92 0x226444d88531146)))))) (q (q (q (q (q (w 0x1e1c4b7874d0dde 0xedc4ad83f712ce 0x22b431b82f905ea 0x1c1c160836c8683) (w 0x22821a7c42b1116 0xc640a185e9112a 0xf3610f833116f2 0x163c236c9570d6d)) (q (w 0x1c1c27a83b3097a 0xf3435986790e8e 0xd3c4548a83114e 0x18143048607115e) (w 0x18e410182f505f2 0x226c42988a30c7e 0x22b444c80ef02d6 0x259c3c387a30dde))) (q (q (w 0x199c34089dd061a 0x256c1fb8b310ef2 0x69c4b7874d12be 0x2f1457843cd906a) (w 0x224c31b87070662 0x1cf2259c6090c16 0x22bc29f89bb1372 0x1c1c4d98c3908e6)) (q (w 0x228c35786790eda 0x25bc3d1889b10a6 0x2aac1b644b58b82 0xbe41a084b50662) (w 0xedc259898105ea 0x107c1fb83cd0aba 0x1d340d3895f12b6 0x228c456896f0dde)))) (q (q (q (w 0x226441a889b10a6 0x10ea058c1b70162 0xf1c2318b1f0eea 0x2d8c1af887e836f) (w 0x10ee2468654879b 0x20d2246c2810c01 0xb9457844b5949a 0x20d430c8b6e896f)) (q (w 0xcd453e44bb879a 0x13d613787d289e3 0xa8a296c4e50f75 0xc86161865f0642) (w 0x318c2c6c27316b5 0x10f22e4ca8b0b72 0x318c5c58a6905ee 0x160c2e48661049a))) (q (q (w 0x1d3444345c98b72 0x10e621c8c9e8bab 0x15ec21c88fb17ed 0x179e27d85b91516) (w 0x176c2f386410df9 0x16e42f38661049a 0x205c56d8c8c8bcf 0x5ec1af82988bd3)) (q (w 0x44c1268a7d1122 0x1b842f3884f065a 0xed20bdc5c90cce 0x5ec17788b5026a) (w 0xcb4165811316b6 0x17242f3884f06a6 0xd3419682cb0bd2 0x17242f3884f06a6))))) (q (q (q (q (w 0xa660d7882a82f7 0x213a1dac353109d 0xe141e585e3049a 0x1bf42dc8ac7090a) (w 0x18b22e4c1df151e 0x19722f1c1df069a 0x179e61b85b91906 0x17a613d85b918b5)) (q (w 0x10ec1cf45e78bce 0x11fc32b860101a2 0x130c17b86210cb6 0xd341a9830911f6) (w 0x77c16585c90bce 0xc260ca85b903b6 0xe7e2dc8b130cc1 0x213c23585990a61))) (q (q (w 0x311c03080630552 0x1c415181730326 0x16e40ef8359029e 0x1842f488fa80c3) (w 0x76c0eb835f03ee 0xb2c0ca817b073e 0x18e177829880c3 0x1584119825700e6)) (q (w 0x3c2dc827b06be 0x5c2038c30906b2 0x23ec070814d0caa 0xc2453282e500e2) (w 0x109c5c74071832a 0x137c62380970fb2 0xb2c51b88fb178e 0xd640b440738612)))) (q (q (q (w 0x31040468039017e 0x184004807304f6 0x654532817b00e2 0xfc3aa40398612) (w 0x9ec044806f015e 0x6cc51b40618b72 0x44408681d700c2 0x6541848a650072)) (q (w 0x69c56a40398596 0xe601c82cb0612 0xe4184835300c5 0x1865268ae68073) (w 0x2f1a031c57b0871 0x18e2dc8063188e 0x1840318c670c05 0x9cc4a540398072))) (q (q (w 0x2f1a030c1db0f52 0x3152031c03917ee 0x27c441b406f98c2 0xb2c0228817116e) (w 0x25d4209883680e3 0x2260828b5480e7 0x23640d88331165 0x90204bc3330225)) (q (w 0x19e43cd87731806 0x2be17382eb0d66 0x2ddc53e832d18b5 0x170445c8857015e) (w 0xe42dc82350c8a 0x44ee830d0eca 0x4462db8ac4817f 0xd342dc858d18b5)))))))) (q (q (q (q (q (q (q (w 0x1dd431a80bf0ab2 0x178c56d8a7e817f 0x316a0a6c5b9109e 0x53e1a685b916ee) (w 0x283c0b4c4ad0089 0x23820b9c8ff0f62 0xbb440081730222 0xd3433084df029e)) (q (w 0x1dd405f88bb122e 0xe42dc82cb029a 0x25c41140bf82f6 0xce405740138026) (w 0x70c10e88fd14f2 0x2a6c18c82ef0272 0x19142e083331022 0xa2c2998039046a))) (q (q (w 0x1d9433386810df2 0x2fc00989dd061a 0x209204bc17b00c6 0x1dd429141118a4e) (w 0x4e62dc865d0c0a 0x29e41778111015d 0x4e4196824914fa 0x4c04b880f1042)) (q (w 0xa2c4ee8765061a 0x19142e08533017e 0x5ec0318039046a 0x22d413287a88027) (w 0x18204bca7d139a 0x197442786051766 0x301c62f40bf8b72 0x2fc19689e91536)))) (q (q (q (w 0x18c01c82cb0516 0xc3433386810026 0xef433040bf93ba 0x1844f4853516ce) (w 0x2f3432d40618b72 0x253c4e2863b0c0a 0x2b6c1b586f30dee 0x4462ed855d1186)) (q (w 0x4e631d895106d5 0x2e2c20f80bf0221 0x213c2f1832d049a 0x16e4165801300c2) (w 0x4e031803902f6 0x25a030c2ef0271 0xb2c3dd806113c2 0x1574031803902f6))) (q (q (w 0x28a42ef841f0bb6 0x2e2c38d40978b72 0x25c5be8ac70b72 0x1eba009c58d0026) (w 0x9342ef841f0072 0x4c30285b901a6 0x197424585008027 0x18c009832d0cc2)) (q (w 0xb4a009c5b902f6 0x20d201cc2d513b2 0x18e44c88a100d2 0x28b404bcbbf0905) (w 0x2fe57384fd070a 0x34e00484a10819 0x29da088c3c10955 0x292445483a112ae))))) (q (q (q (q (w 0x14743a8894f1516 0x25aa09cc3cd09be 0xb8411780d701a2 0x321c50688ac81af) (w 0x222430283cd12ae 0x118c26c84df0a62 0x8bc1938888829b 0x3b40c1414f81ae)) (q (w 0x14743ac888d0d5a 0x118c1e68161106a 0x5320b0c4df01ae 0x2b0c01985570272) (w 0x321c57d896b12e2 0x532019c46315f2 0x21541ab816501a6 0x8bc15084630066))) (q (q (w 0x582019caf901ae 0xce0a780330262 0x1dd445782031275 0x2bb445684251152) (w 0x22742988c8712ae 0x128c56783870752 0xf3c0198463079a 0xce5ae88991532)) (q (w 0xf3408e8b551069 0x1364098803301da 0xf04566403388c6 0x33c06a84a30c02) (w 0x1364033803310aa 0x1232019c4631532 0xf344ad40678c0a 0x612019c03309be)))) (q (q (q (w 0x1ca40418b6d13de 0x1c1c43082e30cee 0xe12069c0fd0206 0x14bc2d9858300de) (w 0xff4019821680df 0x142421080d2823b 0x226c42988a30f5e 0xcc02284bd079a)) (q (w 0x2f0a069c967138a 0xf34069851d08e6 0x27143c38033008a 0x226408e88a512ce) (w 0x16cc5248c1a81a7 0x22a41e68b7a823b 0x2c3ae840c8273 0x2d4458e812514de))) (q (q (w 0x4e42b9838508ba 0x14bc36589550426 0x34c1c3838d114a 0x13fa069c033008a) (w 0x4e65638ac51372 0x1ed20a6c7711871 0x324442a414f879a 0x10bc3e9814f011e)) (q (w 0xe1423e81590f5e 0xf344ad84df01de 0x162411083dc82b3 0x564452873d13ca) (w 0xe1423e837d1132 0x229c2d084bd01de 0x1aac3bb84df175a 0x13ac21588610e22)))))) (q (q (q (q (q (w 0xf343d7895b07ee 0x56644d88a307fa 0x1cf44f28bd90b11 0x1c442d088a7114a) (w 0xf6c5a788611152 0x226c45183830762 0x14d4453889d0c8a 0x20d4488886082c3)) (q (w 0x150c04f838b0722 0x15c44fb873d1336 0x21fc44c8b390aba 0x56423e88a906fa) (w 0x22745d68161070a 0x3bc44d88531146 0x1ebc1fb84df029e 0x1aac3bb89dd0eca))) (q (q (w 0x321c02289670cfe 0x13ac3228c670fe6 0xf3459588a112b6 0x18640a88ad2813f) (w 0x11407788a5182a 0x58613284b682b3 0x11f40ac83c5140e 0x321c0a78385090e)) (q (w 0x22a459588a118ce 0xf343d7809f084a 0x5963ed887e82b3 0x30542208c3b0c31) (w 0x5640b288a516a6 0x109421388a90fa6 0x3bc59588a1013e 0xf343d7895b09be)))) (q (q (q (w 0x321c02289dd13da 0x11143a2409f98ce 0x228c4528b530c92 0x1dd429a8b091136) (w 0xff421284231152 0x319c1fb80ef02d6 0x5664578c87008a 0xca41728629140d)) (q (w 0x994107844b06de 0xf1412785710a6a 0x25bc377814f0eea 0x5961e6809f115e) (w 0x30220b9c535113d 0x3dc0968835070e 0x5cc07bcbad1142 0x594454842f0fa6))) (q (q (w 0x321c02284df029e 0x22744578c670fe6 0x27744f6809f02b2 0x5961e6895b0f5e) (w 0x321c022814f01ed 0x56444e8c670fe6 0x1ebc4ee89ed013e 0x134207bc3cd12b6)) (q (w 0x11dc4dd4173897a 0x11243ce41d7888a 0x1cf40eb87450e0a 0x10ac21787d301ee) (w 0x3bc0b5889b1146 0xf343d7895b07ee 0x11431a89dd061a 0x3de0b2809f190e))))) (q (q (q (q (w 0x1d140edc3b717a1 0x1dd40b9873d03ae 0x59445280f71152 0x27c4578159113a) (w 0x226c4518c87008a 0xfdc0a780ef02d6 0x27b41e687af12b6 0xa4204fc9dd0eca)) (q (w 0xab422687670356 0x1b444dd85f10c72 0x1d1438288851622 0x229439e81d703b6) (w 0x5ac44d88531146 0x1ebc4ad83f701de 0xc343b2894f079a 0x22b435589fb13ba))) (q (q (w 0x299c50040f7914e 0x83438287711872 0x22145888639076e 0x226c42988a309d6) (w 0x2dca0acc8ad07ee 0x2e1c02281658892 0x5ce25e853f113a 0x228c4ce88850299)) (q (w 0xfb20a6c8ad1136 0x1d14238838518ae 0x14fc29a809f029a 0x228444d88a307fa) (w 0x253c26f80ef02d6 0x22a44ad83f713ba 0x75e1e687af16f6 0x106c10982610061)))) (q (q (q (w 0x76e1d183e109a6 0x11dc2398be71871 0x218436a817283bf 0x76c02281df0e8a) (w 0x53c4a789ed07ee 0x14d44ad89dd0f5e 0x228c29f86450eea 0x3bc0b583cd1136)) (q (w 0x5320b9c5c1113a 0x22bc4ad89dd129e 0xf3429f85c102e6 0x5644534173915a) (w 0x14fc59588a1175a 0xf343d7895b113a 0x56604f89dd129e 0x56c23b83410c71))) (q (q (w 0x226c45188a10e8a 0xfdc4ee894f02d6 0x123c0dc80ad0856 0x3bc3d7842f0fa6) (w 0xf3445488ad12b6 0x2e4436a816482b7 0x226c451804502b6 0x10ac4ee89ed12b6)) (q (w 0x56e45483cd0f5e 0x3cc0a086691721 0x2eb44b681851142 0x14d405c8079106a) (w 0x54c20d8c090fe6 0x56c1d1895701ce 0x10bc21587d302b2 0x1ebc0a7809f0cfe))))))) (q (q (q (q (q (q (w 0x228c29f895b12ce 0x22741e6889b10a6 0x144c45040f39152 0x114194812d06a2) (w 0xed43e981db0e7e 0xec421683b30a6a 0x27b445781730eea 0x53c04f815901e6)) (q (w 0xf3444e89dd0f5e 0x108c3d740f381de 0x53e07983cd03ae 0x108c3ba814d115d) (w 0x1ebc04f814f129e 0x14fc25e895b13ba 0x53e2e080f3079a 0x87c1478145063d))) (q (q (w 0x1c1434881d50212 0x941d988a71722 0x22a4050812d0eea 0xbd44ab834f008a) (w 0x228c10182fb05f2 0x13843d7889b10a6 0x27544ee89ed09c6 0x22b44b786ef0d56)) (q (w 0x22bc1ac889902f2 0xf344ad809f1656 0xedc25940259142 0x228c01280f11302) (w 0x138c3d7889b10a6 0x27c1ac8899115a 0x9645083cd12b6 0xd1a075c0eb0b1d)))) (q (q (q (w 0x82c11f83b70966 0x2d2c4d080f11302 0x1144ab87f30406 0x22b4012883501d6) (w 0x2cac27189ed0dde 0x27744b787af013e 0x214c45188a112b6 0x3bc0b583cd1136)) (q (w 0x3c41db8744804b 0x228c12e820314ae 0x253c077816b1136 0x256c3d783f713ba) (w 0x255c075c8ad079a 0x42604f8025097a 0x3da058c09f0161 0x2274079c0f3175a))) (q (q (w 0x2c40dc87d3084e 0x3bc0848045091e 0xf343d78025097a 0xff407940b1813e) (w 0x3ce04f8025097a 0x53c45288e709b1 0x3cc44e8b7b1152 0x256c26f8957008a)) (q (w 0x5444ee89ed079a 0x3ac01280b101de 0x9601284bd013e 0x227204fc2bf0549) (w 0x2a7a058c3cd192e 0x225c00840eb8af2 0xdaa008c2ff05fa 0x2f844b340ef85de))))) (q (q (q (q (w 0x14a437f85ac81e7 0x2ebc325839281ef 0x42614584490226 0x14720a2cb9d156d) (w 0x27920a7c0ef138e 0x159431d41518b42 0x251c0a18b0c82a7 0x56e26f87ba82b3)) (q (w 0x1e820b9c3571161 0xb0c15141d785de 0x127c253898c83b7 0x273423b89aa83bf) (w 0x7de5fd814514fa 0x4145a389411681 0x11044de419b8336 0x264c3c38281092e))) (q (q (w 0x4aa106c0f912ce 0x83e1fb8129187a 0x2872109c7cd06d9 0x308a10bc8c9020a) (w 0x1c743bb893508de 0xdcc1b889670d56 0x1f0446b42338b0a 0x107c052859f1316)) (q (w 0x1ddc20589351846 0xdc44b386ab0e3a 0x9e43eb858506e6 0x231c5ad823304ca) (w 0x8ce1af8838814b 0x1e543c3869b020a 0xdd41bb828b0bea 0x1dbc188836a8493)))) (q (q (q (w 0xe12126c6e9034e 0x254c24382579946 0xbbc46b8571140e 0x1ab4370824d05ca) (w 0x41434d87390df2 0x16141248a4d1072 0x9360008b5b1162 0x248c4a7863f11ad)) (q (w 0xa0c13386a9190e 0x164c286898f0fae 0xde442d80790126 0xbb45ad853f0b82) (w 0x93446489570fee 0x97605280011162 0x4c409a816f1031 0x107c21b8b3f037a))) (q (q (w 0x106c16e84850912 0xe8c12e82db131a 0x3d40ac88cb02f2 0x1fdc0cf837506e6) (w 0x22c412688c912ae 0x2d6c11980a50002 0x56608280f2814b 0x5be642815502e1)) (q (w 0x1ce43568b4102e5 0x21a20b8c1050d36 0x2d1c199826705ce 0x275437781ad132a) (w 0x4d45c086a70d4a 0x2040cc83571162 0x2c72002c005119a 0x18422b86050c0e)))))) (q (q (q (w 0x235c2ae887911b2 0x23441e285e10ade 0x129c17b4199814a 0xccc4a187f70332) (w 0x22c409a8279033a 0x1ef20ccc81906ae 0x4d40cc88cb09ce 0x1f5c1ba83571162)) (q (w 0x23240528819000a 0x1640c819d02e2 0x14bc62183970709 0x28c46398c9282e3) (w 0x1be43408199866a 0x5c414585f50f2e 0x22c41ba88cd06ee 0x5c605288d106ae))) (q (q (w 0x9e412d81110879 0x6b62d987a90f82 0x3bc132832d0ac1 0x1820dec2ef06de) (w 0x15741968c470092 0x16cc2ed8561167a 0x96454489648093 0x6f437787930092)) (w 0x23642d981ad11ae 0xddc1ab88b102e2 0xff405288d106ea 0x5800a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,187),(2,4888632707764421938391615331893279),(3,14794586003383372562438),(6,98967590600839),(8,75264155630656302309892268),(9,139104395567159),(10,810742502202146832),(18,12214755382),(20,4612231017208245321760),(21,114363102060679),(22,1139531660124422176),(23,1058466322915647623),(24,69823804979453883109982376),(25,986406528108871734),(26,1085481322133446801),(27,113808983597131),(28,93702598165047054264844328),(29,66528037625912),(30,27808651491857247890653213),(32,1139543211507310793),(33,455612715245090992391564951686),(34,14362787926),(36,626470506329796635004422774816),(42,2332739577330310856690096788619295),(43,936862535436583047),(44,544750443145480824945900683408),(47,98416425255046),(49,65893320177534707198853134),(51,115456573587507),(52,409860003831472142),(54,16926990841650492131713038),(55,9335137998015349612658),(56,65894353213217240288542775),(57,767579045237236939775961128998),(58,1139547609687883890),(59,1139531116342476954),(63,1630361895557636173),(68,391843406298734618),(69,932325396946477086),(70,7600896313666168094752),(71,1040445877024596103),(74,563012083009585200),(75,132503030710305),(77,136904768463029),(79,851282596369686643),(80,63228026216470),(82,1085494510970495031),(84,986402131404865678),(85,74962034730071763123576887),(86,66528037240864),(87,33801217365467661710479232388333880489371964375074),(88,131955221250102),(89,8744693534779314937998),(91,6493974569610130817105),(93,3568508561317665513105349144517811958295216138),(95,1139543211708235809),(97,409868250168680467),(102,1810463),(105,4766908530817115286564888622915607),(107,8338914727845095194738),(113,138554908246131),(114,4766908538978287230469930816168050),(115,9150666051479267893455),(116,2535600817311215543840439949131810),(117,75264487757631765561573488),(119,1441218405239021600),(120,8121024568),(121,47834259308566),(123,33853944816855327812714540),(132,37783175023969513712836634),(133,118477903405421912725274630),(136,15503794342),(137,517946946456313882),(139,1040418382992457758),(141,8855405529915917942896),(142,9335174030111171895410),(143,118211728761031),(144,70730646661362233630933022),(146,8338874179505261527154),(150,1540294300586926150),(155,8043618172539943247899),(156,1085496718383620314),(162,563012083009683516),(163,122407096840672632358789126),(165,26125345419253054536899987026500122338348176130054),(166,62478746290120709115741044169283010614),(167,544986136473690144),(168,4612203994514123972650),(169,13872496542763081728041),(171,66196141946249932333359162),(172,391858252256043039),(173,14831714336),(175,69823804979453883109982342),(176,12416589856),(178,846849518568709254457546358856),(179,71952335094390630085134960507564015639),(180,136901412724822),(182,891425031574052344718489354278),(183,66196068168295132548989075),(185,11744600122),(186,544749839051600474697813344396),(187,76473450461718548955234418),(189,1139543211574140983),(190,3959816221),(192,117570471193471488694116358),(193,1288047087694594070),(194,1288047087694594062),(195,1288047087694561294),(196,17044175241230),(197,1040449725315334286),(198,1121528813870399654),(199,8389066781),(200,59485062437019639940397353020015870024),(203,9335137998014544224463),(204,6491148537296380846006412010512416),(205,3209999211993493659677),(210,50582836731921),(213,14020088509751536082989),(219,76472675644424257424441458),(221,13651113095330338922551),(222,96723400707168341942788128),(223,80273610948643),(228,91819019944070),(229,74962293205176722878677106),(230,98416089710726),(231,124804368777350),(232,111234457600773039487164461),(233,307045703955184262902748561440),(234,14905419600110310195234),(235,4464377808454443851798),(236,1135026965347516448),(237,9335043395481851289746),(239,968387729607024782),(240,194621209362531),(244,1324087979945549830),(245,1324114368224616454),(247,14430044313),(248,1058466322915647630),(250,1612398074918617126),(251,2535598340524442599377111775199264),(252,9187577556224219463794),(253,32438948806682),(254,9335174030106943537182),(257,136351656902713),(258,1139544862318485692),(260,68726725247035),(262,76473745082632192691462169),(263,25577393817149227866545685442497480800465225596934),(264,42041886290876859221802490538449584326),(265,96722920717973624549802014),(267,1540348724801626143),(268,117570471175457090184601610),(269,76473745587107379573063794),(273,1751932143837470730),(274,1342130966025822218),(275,3691380761),(276,517972787932479526),(277,1058470171138973835),(278,626472622171607639805522198643),(279,1017933926738837618),(280,1053944578930204810),(281,11744600094),(288,921139219441970303187357696050),(290,1414190210337841178),(291,98967926169768),(292,6456878387588743258167),(293,1540278906014588959),(295,1121528813870252205),(296,1040448076047851662),(298,138554573168781),(299,1135039612953878740),(303,1450127),(311,563012079787958289),(312,277328793864097631546246447120),(314,4125806661722910743014263376384913609589063714),(328,11289668611578937106450),(329,8634058125027579117706),(330,11289920815357093109778),(331,9335174026812368273522),(333,99517816004722),(334,1058472916629209118),(335,1121528813937164464),(338,837769598330101875),(339,347),(345,170161124172583240076407416432733221945378),(346,8295815047059457006195102043095072),(347,563016481593196636),(349,126034796609696959604080660),(352,123616354679162591376637986),(353,139102986346675),(354,58830449360938),(355,9298240006262598221958),(365,118211661652110),(367,968387729405624455),(369,123615100291544634567647238),(379,132505379938449),(384,1441220608355901472),(386,1121530463137374361),(387,5111783787106199814651092227203186),(389,14020966716625668972576),(390,3449203),(395,1080966175620202557),(400,9335151500564605853842),(401,122407096840658888262115334),(402,1540278906819895327),(411,11585073224685896048666),(413,9297870661063897899023),(414,37781108803955435071840278),(418,138550948626493),(420,9335043403177761505394),(421,1085466478122352670),(436,4026990640),(447,549957784193497929607120731413282958934050),(448,14794739153262386675778),(452,391856603189739542),(455,9298244509318241452204),(458,8670987648569691291822),(459,15168348274),(462,1049465171377447046),(464,15772475506),(466,8670956121173276352647),(469,8523413693231168536710),(470,8486470661086043594866),(479,1044962121573064870),(482,1121528813870252208),(486,12214255649),(489,7890565457472423925014783756255249),(491,1044962121573015718),(493,1121523315976560841),(494,12175256455500821782538),(495,12175328513094859710474),(496,1044962122311327951),(499,3357573164031870754841),(500,8670956121169920614514),(501,792375319070627035314632597536),(502,8634067138824977891443),(504,1630361895557537869),(506,13429788193594314154028),(509,1855545174051389472),(511,544999332760715296),(514,481935193277063238),(515,1504246261309063182),(516,62126165319697),(517,1504245711217672206),(519,1085484072322023622),(521,11437499272096421175334),(522,2312442299146564760276648040136722),(523,986406529988247702),(532,1585317101915709472),(538,8670987639222433071242),(543,262466865186225991416331493382),(545,120960977551507),(547,57491443542417847953778846112267059206),(549,1044962122311000233),(551,4612231017208178212896),(552,12470404365078758055954),(553,12470512451469814947858),(554,465561775529117575924014466722377843097634),(556,118211795902578),(557,4464634545524208705568),(558,120410819158130),(560,117112149532786),(561,120410953375858),(563,118211661160562),(564,120410684416114),(566,12483502166),(572,16617236399593237087901235419493253126),(577,10604380193),(585,1040449725315375251),(586,188022327492678),(587,188022327492630),(588,66196436616743308373516302),(589,2028436574840827119644608366379039),(590,1058466322848489614),(602,12214255646),(603,12415533088),(604,1080977172481056822),(605,64684246675877801239207990),(607,18438295717155610491609113),(608,8043744285425212391538),(611,1139531665427103925),(612,12766097209112027160607),(613,1558296054712582170),(614,1558295504352788506),(615,950361788171845811),(617,1040455773166624934),(618,76473561187229983072297136),(619,9187564043223227007144),(628,16980254908),(632,68723436617760),(634,55011438017770935588143135),(642,68727262109756),(643,130307833077937),(644,193519348686880),(645,37782289530698984778358806),(647,117112015798416),(648,10551947470165694996494),(650,3210048751038095417370),(651,10551893412126692425745),(653,1585399020431048783),(654,23623073824),(655,193520221159456),(656,23622975520),(660,194620672491619),(661,194621209395299),(662,68725584298016),(663,129208120270962),(664,15705358563),(665,15436898419),(666,15705333875),(674,1612345298024603689),(677,1085496717511106767),(679,1139527816330846322),(684,8634112156672665083962),(685,13355924648408021327914),(688,1139543212648005808),(693,13355924648406880313355),(694,1115127104275570395223909618900013957127421958),(695,1139543212648169648),(702,1121528812326477993),(703,1085481323140030609),(704,8855274911783164182555),(707,1139477232419799072),(711,103371201177208933120139334),(717,1062978719843696715),(724,1657393389933232205),(725,1080966170586767418),(727,13429788191944845393964),(728,20605305834445075151186452002658992134),(730,12765561280205473407007),(733,9335151511563211866284),(735,1819518574713471015),(737,4665484102188652763256395961466894),(743,111230030553349177867632670),(744,62129386946608),(745,7708236714560222679029069828816948),(746,27650662432),(747,1585329197416046624),(754,1666451723256750181),(763,827016490278240978391219650574),(764,8389353552),(765,12765628834200420999194),(766,1139547610090717298),(767,626472923849592661209804882034),(768,134154512908402),(778,20771621605576233810990787261303758882),(779,1450151),(780,963870386419859479),(781,139104933027954),(782,136905641074802),(783,136905640812658),(784,139104664330354),(785,139104664068210),(786,856725236208822013031818412063),(789,3948067152569081397327),(792,68723436568618),(793,235851083202582),(806,86441553801713007995387935),(808,4612199478816646881294),(812,1012672735531866478068896120864),(818,837768498281513018),(819,432),(820,14351864145614343323654),(821,8486466158039661658246),(822,14499438098204019736582),(823,14647012050793696149510),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,3449143),(830,3481969),(831,3514655),(832,3547451),(833,1121520566325100658),(836,193138594659002634868287946758),(837,3481873),(843,3514649),(844,3547417),(845,188022327369750),(847,3318043),(848,1121528812594897041),(849,810742502202261534),(850,3383583),(853,416),(854,3547423),(855,14499591230488700059682),(856,277331515939561726010775109666),(857,14794739135668052885538),(858,14499591248083033849922),(859,14362820694),(860,1139547610090455154),(861,10884029392041627942946),(863,1504253408134668358),(865,30225285546889652440727562),(866,32040223802813787805122570),(868,10551929453568162258958),(870,3186995),(873,3350835),(874,3187015),(875,2892087),(877,414374598507970577),(878,981886983817895994),(880,3547447),(881,3383611),(882,111829881547431942942285874),(884,11437373169657520209951),(885,2515266397298923009767857142906908),(886,66194518502178602443915297),(892,3547457),(893,3219787),(894,139104597278893),(896,14647165200672710262850),(897,3285329),(898,14942313105852063088706),(899,15052993570294320398402),(900,3285353),(902,1139543212648366256),(903,1035908187906162790),(905,1139547610493280440),(907,277330306866190676790396420130),(908,1139534962686836850),(909,1139547610761625714),(910,3514703),(911,2535600812172100025190118037127185),(915,1080944184179867760),(916,3187027),(919,990912325082046578),(921,3506207),(923,103371644007166290231484498),(925,3383643),(926,8634112154473641828406),(928,3514715),(929,8486430102296889712670),(930,2515266406971510306941989988876316),(932,8855491084563197567006),(933,1135026963468754974),(939,1116972981198831736),(941,1053922586415644778),(942,1085496717980590253),(945,1058466873409249419),(946,3449191),(948,7584055375),(951,10551929453568162258970),(954,16980517099),(955,3416427),(956,3481963),(958,136350046027809),(959,277331515939597768003812868140),(961,27808651491856696322809878),(963,3514711),(964,47833453879327),(965,43432789884945),(966,129207314849999),(967,8892141388778314014750),(968,3416435),(976,2176968032515577339926),(978,1139543212648267957),(979,13208413748962376736809),(982,8296213655892576140887563882840074),(983,655392),(986,1712160),(987,986372986628210710),(988,8486466158589753491595),(989,6174670880),(991,9335174000970690699378),(993,71032952232058840738758770),(994,1085497268072161425),(995,132498466873425),(997,1080949682140225564),(999,13208386729564038815782),(1000,66499000698567076326113426),(1005,1085494517279613073),(1009,1040445326866129038),(1015,1058466322848104590),(1016,10200817688),(1021,9335174029561348718773),(1027,26297162157928485549760526),(1032,1441184320109936669),(1033,1121523315976298665),(1038,517972787932512298),(1044,122105197404644304371384354),(1048,9150404814659709632569),(1054,14362001441),(1060,1540278906014588953),(1064,76473450488742895968469198),(1066,819735405792378934),(1068,837749804301860922),(1071,1010267275345448851108805279782),(1072,14315123807345938333762),(1074,981883686357368922),(1078,124806650757288),(1080,9150404802557564420126),(1081,916146359274931756155043266610),(1082,1044962121035858055),(1086,1134987379708313724),(1088,927825093705998360),(1093,279804675123404140096965189666),(1095,71032878391039350506381512),(1096,11437499272096421175318),(1109,936862535235526801),(1114,1116992773615460380),(1120,188030649032774),(1130,1085495067505189009),(1133,282270278373146871828672757766),(1142,8043744286519219970071),(1143,7505070978810781734718419558088734),(1144,3394556711527386365969),(1145,1135043460169924701),(1147,9335038905074752634913),(1148,315),(1154,1053963273782313099),(1165,2176931990524217401358),(1169,277330306866150144393750085666),(1172,2028471242300489109506482273075206),(1175,2332724718724998253256490438705158),(1176,94909974516707936260407322),(1178,1504246261309063238),(1179,1504264403250921542),(1180,196819561537571),(1182,113813011112078),(1183,927827290380279867),(1185,270246216292581401),(1186,8634062630277010899082),(1187,10551947470165694996502),(1188,86447346669393529881427990),(1190,157783677075488),(1191,3449209),(1193,1139547610493157490),(1195,1761433),(1197,753696),(1198,544999331955408928),(1200,32989308665882),(1201,8486484160886587252763),(1203,428),(1204,1085495067438088337),(1205,986406526230118514),(1206,17594266599438),(1207,413),(1208,1049459124130234482),(1209,3088695),(1210,11437373169657520111647),(1211,1441184869798633497),(1212,8670987639219748421766),(1213,711652309847171095),(1214,1080950781651853342),(1215,594245071879327059109264850984),(1216,8121122872),(1217,3481959),(1218,1441218403963764753),(1219,66528239034471),(1220,1058466873409683663),(1221,66524144861216),(1223,1288059732078305294),(1224,116562259992721),(1225,30790016974870),(1226,1441182120080048145),(1227,10551947485560669921311),(1228,70730241089747271422132338),(1230,14942425704639981224002),(1231,1288079525166702606),(1233,27649507360),(1234,15089999657227509891106),(1235,2454448890835900699883448677187600),(1236,1396182408629731366),(1238,1441220604195176496),(1239,14020088512500382261301),(1240,837771247731761298),(1241,15053106169082238533698),(1242,2629947),(1243,4611951761595084128287),(1244,1139543212648366288),(1245,63779392733266),(1246,1139547609016713330),(1247,1139543212648317130),(1248,26296202859679909463449626),(1249,2213825479221526577166),(1250,3514721),(1252,3481935),(1253,75264524642054433703157792),(1254,4026925088),(1255,1040455772629491847),(1256,414381199000338458),(1257,14955417426364607916704153666395979791),(1258,3416379),(1259,34759827362673827502284825),(1261,8670956117324985655441),(1262,420),(1263,252569993078367505851036745734),(1265,3383607),(1266,517973337956999210),(1267,37783174879837282938126358),(1269,2810167),(1270,3449175),(1273,1058466873409659027),(1274,2547999),(1275,9187527987483609186358),(1276,819742001720664094),(1277,3416445),(1278,986406529451376754),(1279,50029859676182),(1280,4612231017211802509372),(1281,3416411),(1282,968388282987126926),(1283,1121530463808970936),(1284,1085494517078286505),(1285,127008760971369),(1288,1139531664151781490),(1289,9335174019114646044786),(1290,68722698223645),(1291,8043600154838469697559),(1292,563012083009732650),(1293,4026990623),(1294,188030850195478),(1295,8633787858466026315806),(1296,8043708259925788049435),(1297,104576031409769848825667615),(1298,1139514620849135674),(1299,132505111175335),(1301,8486340030308973068315),(1303,1080977723311128718),(1304,1441220604195176480),(1305,2535548816574497813501294384840738),(1306,9298240006267967348906),(1307,1116992772810154000),(1308,792729752825872427),(1309,792729751214448679),(1310,9335137998015349260457),(1311,193521630044177),(1312,120410953375944),(1313,3039543),(1314,968387732895285383),(1315,132502963167313),(1317,113812741693455),(1318,159),(1319,12765709907790410670106),(1320,8855274888140710928435),(1321,8523382168583599734931),(1322,960738189015586722443776229393),(1323,1693419988063002680),(1324,9298275992726473170974),(1325,25233924197),(1326,1117021357562339383),(1327,50032946708506),(1328,792729752825061391),(1329,13892706439),(1331,309515236398254127625273671714),(1332,132505379938511),(1333,14020088512500852293692),(1334,1693419988129865753),(1336,1058466322848465038),(1337,1085497266394235024),(1338,1135007167762841632),(1340,1139543212648317098),(1341,8043618185727237677083),(1342,4026990624),(1344,109412029908202684592807978),(1345,1139544862318485724),(1346,1139543212647948381),(1347,206716307046455),(1348,13651108582383788974135),(1349,139103053766856),(1350,1139531116342493384),(1352,13208332681419566997542),(1353,16616688715104353277841031299877453839),(1354,1117005969499996217),(1355,990912328639144083),(1357,11585073225236054728730),(1358,1139540462795194525),(1360,13355960682153647882282),(1361,111829881506892948957519927),(1362,9335137998015349252265),(1364,9335174029561348980936),(1366,109416679050727388246532170),(1367,1558314196654440474),(1368,1139547610761879752),(1369,131951999451169),(1370,1058466323049865370),(1371,14020088508102268911676),(1372,8117414156033902870561),(1373,123323420671525001649209376),(1374,1017933926604423282),(1375,1040449725315760270),(1376,708177872841491411418101317646),(1378,1810632),(1379,1810641),(1380,131951596797985),(1381,9150670557827942711496),(1384,120410819149978),(1386,1116992773749678110),(1387,10604445729),(1388,9335173996571838972018),(1389,1116994974383554617),(1390,183),(1391,9298140900131283918875),(1392,139104060407869),(1393,16980476117),(1394,391857152744226838),(1395,10604478497),(1396,113260301500449),(1397,1139531116342124698),(1399,117661570228358),(1400,3758489632),(1401,126454441230369),(1402,9335169515515353694236),(1403,16644497528),(1405,9298276030116244635762),(1406,1058466322915647686),(1407,118211594494102),(1408,203417369329699),(1409,1040449725517127703),(1410,8634067138824910782578),(1411,131953140301878),(1412,9187564043226314358990),(1413,8892384605701804777670),(1415,37781108803954884980383758),(1416,68727597850680),(1417,1810647),(1418,1414162721943052317),(1419,1117024661197946937),(1420,68725584314442),(1421,1117024662808625184),(1423,1053963273782313166),(1424,16926990841650492131688462),(1425,1441220603993653277),(1426,1085495067438080145),(1427,119857371365409),(1428,13356005721448725102666),(1429,8389353504),(1430,128653464518689),(1431,56826525286096902824425371630515077126),(1432,424),(1433,68723436552224),(1434,11437526317883373985814),(1435,1080983771161509969),(1438,1139543212648112304),(1439,360305564456271894),(1440,10551803340134145040406),(1441,7933050324479804768394),(1442,1040449725517127830),(1443,1441184320109928477),(1444,131951865233441),(1446,1657386792527913033),(1447,9298280541963685626063),(1450,17594266632214),(1451,981868287690743863),(1452,8892168412026620747834),(1453,174),(1455,1657386792527921231),(1456,1085485721589465289),(1458,2515308503280075497729613917339700),(1459,1139543212648104124),(1460,13208413754460270772294),(1461,1072108970797892674968132771862),(1462,103375628089504463476916294),(1463,409860003831472150),(1464,8388870173),(1466,986399382491603098),(1468,32989308600346),(1469,7583948832),(1470,1139547609687761010),(1471,11806479223651947700256),(1472,10551803340134145040398),(1473,120410684850290),(1474,360305564456271886),(1475,8634116677871190278351),(1476,792356586586802898517040226336),(1478,11807033183452638183479),(1479,753744),(1480,14315123812294747291714),(1481,287),(1482,1139547610761887858),(1483,16711868616),(1484,2535600816101810032318700660940834),(1485,1135026966689980494),(1488,1950076232918024206),(1489,9335169523761758765171),(1490,64987511238522682488291475),(1491,777500097263769101223275757627),(1492,7302553858654636807934968194465862),(1493,1053962173532463302),(1494,15772377295),(1496,76473745654671269923790993),(1498,1139544862251368668),(1499,1932107468168159302),(1500,12765664862997775466522),(1501,9335137963375833579550),(1502,16174686377),(1503,16174686353),(1504,1121528812595175600),(1505,1540287703248683087),(1507,1139543211641249949),(1508,1139544860841803964),(1509,76473561187221736735260878),(1510,193528878202912),(1511,369),(1513,130300517253179),(1514,9298280541963685781712),(1517,371),(1518,63228495937586),(1519,517946396499173398),(1521,68727262249020),(1522,343),(1524,199018785882147),(1525,157783945576480),(1526,37783175028475312430604314),(1527,335),(1528,1085497266461343889),(1529,193522435842080),(1530,1085494517749383337),(1531,1810464),(1532,9298240006267967594703),(1533,563013732679901244),(1534,2312442301262406305528384630046738),(1535,193521630437408),(1536,8486322015906839584791),(1538,9335137998015014060238),(1541,7870515857365382719099762496520224),(1542,1193225992035504769351963476334033625973735442),(1543,62126433763345),(1544,5839044630),(1546,56630687948822),(1547,32040223802816536584192010),(1548,8855419042361449373723),(1550,13651153631026661310514),(1551,517946396431958042),(1552,1139534964968824946),(1553,199027308986435),(1554,66528037232672),(1555,6368939089060312379133258705018920),(1556,8855148803290573307934),(1557,7383693401798483610300883088785451),(1558,86441553675610017862246425),(1559,359),(1560,1080950782457413665),(1561,1121523315976626377),(1562,6107168797),(1567,1080950781652107297),(1570,12765556771658043711519),(1571,139103053611165),(1572,563012082002780192),(1573,7600878292668978028559),(1574,450647957179610338971116322833),(1575,1630431714076123171),(1576,9150512881256066441231),(1577,8855256894083166822423),(1579,1085494518957662409),(1580,960749673774033640112840310822),(1582,32989040082969),(1584,132506990485703),(1586,311),(1587,2039961),(1588,9335174029561348972744),(1589,8855274911783164182576),(1590,96723363565939879458504734),(1591,277331515939561726011110653986),(1592,4612231017210795745367),(1593,6368961373795883989433495803322417),(1594,1044962120432017577),(1595,1711436585663037499),(1596,108203325485551235583762470),(1597,279804675381590999286465970208),(1598,981886983817609248),(1599,1080977172749303840),(1600,72542264476330953554747414),(1602,121510733349021),(1603,2040023),(1609,1441220604195110944),(1617,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1861ba83771511 0xf1446b41719162 0x2af446c82f716fe 0x232c0b8852f00de) (w 0x4c41ab88b10c9a 0x1e443eb876f04f2 0x1cc404086f90d5a 0x41434d88070e72)) (q (w 0xdc40d380051192 0x1605288d106ea 0xe8c1f1878d081d 0x92402a88c91196) (w 0xdd41bb83a10516 0x1446380a511a2 0xdcc622400582e6 0x2f6c030405586ea))) (q (q (w 0x16002888280c3 0x18405283a111a1 0x1bc1ac88b080df 0x3212002c0051072) (w 0x118c1f1898916c2 0x22c432688ca80df 0x1e409883570fde 0xdd41b888070306)) (q (w 0x39453440a5820a 0x232c1f181f10cd6 0x20e41ab88b100aa 0x24c0d187d682e3) (w 0x1ab450180a502e2 0x41450e87390e62 0x2324002835f1072 0x5c646a87d6814b)))) (q (q (q (w 0x150c040841f0aba 0x27244c1840b126a 0xdc40828a1d0e6a 0x233c464837706e6) (w 0x2fbc20541a3800a 0x231c0d18232835b 0x107c0b840a5814a 0x231c20589350102)) (q (w 0x2d1c465881900de 0x199c3a086f900aa 0xdc459889c912ce 0x22c41af883906e6) (w 0x1be2ae80a506ae 0x150a052c2a700a9 0xddc1b8806f185e 0x8ca037c005119e))) (q (q (w 0x184037417180aa 0x184458406f82e6 0x1be037888280c3 0x28720b9c61d0709) (w 0x1d942a482d1095a 0xbb446b87f713ba 0x233c1bb837105de 0x1bc5f281a3800a)) (q (w 0x24d43e3858880df 0x1d944e487790a86 0xdcc1b889dd1662 0x234400288cf06ee) (w 0x6cc1b7424980de 0x199c37c89ed0346 0x10dc3eb85db04ca 0x1d942a1855d0bb2))))) (q (q (q (q (w 0x16242cf837113ba 0x23441bb8b310ef2 0xdcc00288cf00de 0x20e2002c249118e) (w 0x294465406f834e 0x9261ab88828347 0x68a02ac74100a9 0x14c41ab88b101ae)) (q (w 0x232a0d1c8830596 0x92445880a5175a 0x29644182330346 0x20e20d1c35f1105) (w 0x29446481a302b2 0x182052c37506e2 0x29605280618492 0x24da0acc2170465))) (q (q (w 0xdcc1b88b311392 0x1446980a5118e 0x20641968a9c814b 0x20e40d38b4701de) (w 0x68e44182ef06be 0x1bc4e685c70f75 0x2e541af832d09be 0x167c0d188d70e36)) (q (w 0x2cc437c87791846 0x220c12488b10cce 0x20e2037c00511a6 0xd7c4b388b100aa) (w 0x35c0ac405586ae 0x1d043c381711196 0xd5c458852f12ce 0xb2c44180a500c2)))) (q (q (q (w 0x1bc02a88ca814b 0x2cc43bc8b2911b2 0xdcc03080a511a2 0x220c00288d306ee) (w 0x141ad889a800b 0x15627b8aa8800b 0x220a030cb4309b1 0x7cc5ad4005800a)) (q (w 0x296230868280df 0x56604181410309 0x198a0b8c2f70bbd 0x60a0d1c48709fa) (w 0x25340c241f397d6 0x18f43058922842f 0x115c56842338c7e 0xe1422b8a8c8493))) (q (q (w 0x9666108384849b 0x125a12ec3e313f9 0xe5c10d42619252 0x138c2708b648437) (w 0x1e24022427b800a 0x204214cc3870746 0x2dfc45f41a98352 0xa8649688a91256)) (q (w 0x18e2151c0ed0315 0x2a4443342a78ac6 0x2e42154c1c1038e 0x19fc21181590432) (w 0x144b387af12b6 0xb943df8b16855b 0xb544fa818285a3 0xb861e583d685bb)))))) (q (q (q (q (q (w 0x39a17ec3ef157d 0xc5c53e42ff895a 0x81c5498b808613 0x31ac33f8287046e) (w 0x2d544b08b790612 0x211c487886f12ce 0x30c418b8827117e 0x2eb42984327800a)) (q (w 0x354067822f075a 0x35604488f4819f 0x2d5418482cf12c1 0x22a4184c317117e) (w 0x58c0988b5b06b6 0x5740aa8c31108e 0xbcc0d083fe82bb 0xe1426f84a91256))) (q (q (w 0x201430086050916 0x46408780d1108e 0x11a40ae84d912d6 0x57462987b681a3) (w 0x319c45480d111ea 0x4646338ac88233 0xcd4575892c8233 0x211c0d3814f062e)) (q (w 0x11a40ae84d909be 0xc5a0b1c92b117e 0xa840a7832995d6 0x14743ac86f91152) (w 0xce626f82a19256 0x464234815d09b2 0x11a40ae8aeb1692 0x2cc44e485f68683)))) (q (q (q (w 0x24457d89450a5e 0x4343f0819300f2 0x2d2427c8ac90366 0xf3c26c800f032a) (w 0x29f40ae846909ba 0x2c5c1a0892d066a 0x23d40b182cb117e 0x246454811901a2)) (q (w 0x11a40ae8bf709b1 0x3441ae8ab281a3 0x1eba048c0010122 0x3464b68c110806) (w 0x160426c84df0db5 0x1f84472835f108e 0x99c1358a32821b 0xcd44e1838911e2))) (q (q (w 0x211c49681050102 0x65408681b515d6 0x21bc00587e10086 0x239445f815d121e) (w 0x209a021c0051152 0x4360ca81b9067a 0x4664138c310679 0x434097803f02de)) (q (w 0x3c02f80cb0502 0xce2086c8470016 0x2bac26c84b11862 0x414086892d00ee) (w 0x574021835f108e 0x2c007805f0196 0x27c45488bf01b2 0xa9415e82ab03ba))))) (q (q (q (q (w 0x23d456e8b5b0122 0x136426f851a8087 0x3640ae896f0e9a 0x105a021c04311ca) (w 0x2c00780cb80be 0x105a086c15d01b2 0x3c02f804302ba 0x19d2021c0d90016)) (q (w 0x1ba416c85bf03ce 0x2c1c02fc005020a 0x2d6c2f8835f108e 0x88410f87910cf6) (w 0x207429386ab13ba 0xa0443780b91232 0x24455a8921117e 0x36426e83cf11ea))) (q (q (w 0x464423412f82ba 0xf6c0d382a08233 0x137c45f8119190a 0x22a4423810509b2) (w 0x7ca08cc8f515ba 0xca447b8581162e 0x4644968aeb0ff6 0x2d6c1af8847020a)) (q (w 0x2b74454809f054a 0x2ad429a8281025e 0x24406c815d0086 0xc9a021c10d11ea) (w 0xd5c021409f8b02 0x292c36440d996b6 0x271433f8ab30a3e 0x18ca086c4df108e)))) (q (q (q (w 0x23d44548847020a 0x4641c3810c8233 0x43645488f5152e 0x1e1c08684410649) (w 0xd6447a88a9108e 0xf242aa8918821b 0xb6420d852703c6 0x1e4433d83870bea)) (q (w 0x41435589dd01e6 0x211c23288f50882 0x1fbc29a892106be 0xe14583809102ba) (w 0xd5c45f40f388be 0xd6c45481198516 0x4be048807901e6 0x2c1c07981190121))) (q (q (w 0x4bc61f896c81e7 0x22a408280f30126 0x23d41af884706b6 0x25b2079cb5b08ca) (w 0x19ec16c801f034e 0xb9c338818113ba 0x211c487886f05d6 0xa2c5ef8005117e)) (q (w 0x22fc55a8921043e 0x3b447c831b0632 0xcd452680910516 0x5740798aeb125a) (w 0x67c4f34119917e 0x38440282ed01ea 0x22fc048811901b6 0x24b40218a4d108e))))))) (q (q (q (q (q (q (w 0x27c0ae80f315d6 0x10e04880b9149a 0x10c06dcadd1151 0x43208cc3570087) (w 0x4364b3804306aa 0xcb41ac8977108d 0x20144b786ef1152 0x434021835512ae)) (q (w 0x4bc065832a825f 0x246429382c5043a 0xf3c08c810d02be 0x14d4021835509ba) (w 0x2c0798ab51242 0x10e048815d001e 0x10c47281a701a1 0x36c42388f5020a))) (q (q (w 0x3c08d84168197 0x36e065846502ba 0x211c40280f51901 0x38404f40f39152) (w 0x2e406d80f3174a 0x24400088bf02ba 0x2934065846501b2 0x27e17681a88123)) (q (w 0xb7205cc32d1285 0x32e45f8c190516 0x3661ea8c2b0ab5 0x35206dcb2b1259) (w 0x211c56e88a9034e 0xac413d40e1949a 0x1d3431e851d17e6 0x1aa435283b3129e)))) (q (q (q (w 0x1dbc28a8b3f1382 0x2c5c0d380f3820a 0x43649588a9121e 0x2fcc15883b704f5) (w 0x1d3431e863f0a3a 0xb7435486a5129e 0x10c208cc183167e 0x864392815900f6)) (q (w 0x142708b910e02 0x3d44ab88048237 0x244481892b0232 0x22a45268847121e) (w 0x2b7458b80e115ba 0x4be5268847034e 0x137c49680b900e9 0x1a943a6851d17e6))) (q (q (w 0x2e60d080f50306 0x2e605c84ad1009 0x2b7445480e1025e 0x293442380911206) (w 0x4be002866e81c3 0x19d2003c005000d 0x1433b415d800a 0x58e00287ac82bf)) (q (w 0xe020b7c0050e89 0x143824193800a 0x6a60028860833f 0x1ad20dac0050e0d) (w 0x1433441dd800a 0x9ee002866c83e7 0x3a2140c0050645 0x1417140e9800a))))) (q (q (q (q (w 0xa96002877e8543 0x1152171c0051339 0x144d94323800a 0x8660028218864f) (w 0x236a0c0c0050301 0x144e94329800a 0x51e00281468657 0x2e620e9c00503a5)) (q (w 0x142d84339800a 0xd060028478867b 0x15b21a3c0051819 0x1405d434d800a) (w 0xd3e002849a8177 0x222a1aac0050d11 0x1455d4359800a 0xace00282b286bb))) (q (q (w 0x1c7a1b6c00507a5 0x140a54371800a 0xdce0028a668297 0x31ea1bac0051721) (w 0x141074377800a 0x83e1af8846800b 0x119c393809916b5 0x1c9a1afc18b168a)) (q (w 0x19c4c943798132 0xd5c01a40679302 0x4de0bc8136806b 0x2de20cec19d1869) (w 0x2b1c482437d826a 0x106449e838508fa 0x2665d683e50132 0x229c45e8b7f1249)))) (q (q (q (w 0x2645ad4381924e 0x2644f989788133 0xe262218099039e 0x108c15c823f1245) (w 0x26040788a1b15e2 0x21ec1c8c1a70f5e 0x21321c9c8af05de 0x118c26c4397834e)) (q (w 0xed60f981a8873f 0xef616a8a57051a 0x1f3a1e4c9571015 0xfdc49443cb985e) (w 0x17ac16a43d38766 0x19c21ebc2ef0c7a 0x2734578834305f2 0xf964b786ef0602))) (q (q (w 0xaea1ecc3d90ad5 0xbd430980dd050a 0x9ec0ee86af065e 0x83a06ec1e90d7a) (w 0x22fc19786710432 0xc6a0f4c86f121e 0x2d52107c31900a2 0x2ba142c961059e)) (q (w 0x149c1988983061a 0x273459889dd15e2 0x243c490898b1666 0x3d406542bb90de) (w 0x62c35b431b85da 0x32c4e080ed0807 0x102e60c88bf0516 0x1a4198804d0d89)))))) (q (q (q (q (q (w 0xbac1458961183e 0xfac1a6440d85ce 0x1a437786e10442 0x103e4b78667183e) (w 0x21bc48789190576 0x103c1a744179242 0x243c20b82ff11ca 0xbfe29a892110de)) (q (w 0x240c17f833114f9 0x32c080831b100a 0xa2c60c89c10d6e 0x44c45f40cb917e) (w 0x12b435b42ff9832 0x30645c9876f081f 0x137c26486008873 0x1d430d8a031362))) (q (q (w 0xc6c35380e10f7e 0x24b421c8805185a 0xb2c45f8317066a 0xc5e19689031832) (w 0xee400c84e30681 0x4ac094851d0a42 0x12c36f8697138a 0x68403682d505ba)) (q (w 0x504002406d81ea 0x263c28e85210032 0x19fc4e2812b0306 0x1607a81a10d2e) (w 0x50427185eb13a1 0x1b340f98193052a 0x11ec06f868d0d1e 0x4a41dd801b017a)))) (q (q (q (w 0x6615881a10256 0x138c1db83bd0651 0x14742908141003e 0x1a943ac8183131e) (w 0xac400c86950d32 0x1b7c536863f05ae 0x3d403680050f56 0x20c21840198342)) (q (w 0x7740f9872300f6 0x6e27084e306ea 0xe22036c1f30ce1 0x20da05ec02f07c6) (w 0x2c4419140df834e 0x1c743c3882f15aa 0xe342fc89670f12 0x4ae1c681ac8253))) (q (q (w 0xa7a0c1ca511151 0x3d416e41938ae2 0x1341aa41a185e6 0x68614581a0835b) (w 0x77654d89b501dd 0x564284821906e9 0x21ec48a867f138a 0x248c31d429589ca)) (q (w 0xd4462384c6853f 0x101c1f987ba8563 0xb564b3871d0842 0x111a179c27d17e9) (w 0x61408d8185010a 0x9ec085411b96aa 0x14444a380850217 0x109408d431b82b2))))) (q (q (q (q (w 0x1d0433f84210846 0x7fc138411b92ce 0x262c4d4832f0662 0x55455a432381de) (w 0x77c0c5415588ca 0xd0617181d483bf 0xe26526895715ad 0x24ca1dccaff0709)) (q (w 0xd945ef40ab8156 0x2b741e643bb8226 0xfce0498b5a877b 0x6d2203c60718ed) (w 0xb6c25144398cf2 0x146411f865285b7 0x67c2e585cd03aa 0x3a630785a901d2))) (q (q (w 0x10ac5c786470b95 0xbc4174863901d2 0x3c44fd87850f46 0xa4a074c6ab12de) (w 0x2cb2004c009074e 0xab45b7419f949a 0xbc604282a085d3 0xe9e3d78a4701e1)) (q (w 0x1be432f832d01dd 0x14844ae87590c0a 0x7c01082288877 0xdee1bd83dc887b) (w 0x14602880530589 0x23fa1eec28b05b1 0xcd462e4443982a 0x115602580ba888f)))) (q (q (q (w 0x2ea22bc58712b5 0x4fc37c86ad0d32 0x2ee2908b3f0eb2 0x296a22fc52f1809) (w 0x50c3548119129e 0x2cac4054461928e 0x27b41eb849688cb 0x6121ebc94f0cf6)) (q (w 0xfdc130405180a2 0x1e1c1d980210096 0x30445aa896d12b6 0x218c47e87af12ce) (w 0x21741e942618142 0x3444ad87af11be 0x2d544b6804b0042 0xf4e4b38787092e))) (q (q (w 0x1bbc22a44679822 0x25b45ab86970cfe 0x22844b3896f16aa 0x1a0a22ac86311fa) (w 0x1b541ba446b88ba 0x1e1c09683b302ca 0x4b64b3895b0f5e 0x59620f82650789)) (q (w 0x2db41bac7290351 0x272435f84eb0846 0x2cc44ad87af13da 0x1d0c608446f93ba) (w 0x15f45ad447988ce 0x614029812a88f7 0x108c5e1892f0106 0x1ab44f689c90d7e)))))))) (q (q (q (q (q (q (q (w 0x2cc44ad87af0206 0xe3460a866713ba 0x7ac0ae86c080a7 0x2ee421f818488ff) (w 0x259c3a0867f14be 0x121e1b18c72887f 0xcc452a44899122 0x40c0ae81f303aa)) (q (w 0x1be43568985030e 0x148409d813f0eb2 0x312c3e984270f16 0x122e44e88531146) (w 0x157431f89730825 0x123e2b88b24891b 0x3421eec10507b9 0x12241a74497820a))) (q (q (w 0x9941d3449b820a 0x2b540568846874f 0x3124426449f9096 0x2272250c8470e96) (w 0x228c082885300a6 0x1eba029c479020a 0x7cc3b544798856 0x25bc37781988953)) (q (w 0x23120ccc6ab13aa 0x12ae48488af0c9a 0x1794096435786ae 0x4b602286ab0f22) (w 0x2052006c00d0755 0x2d5408288ed033a 0x66a1d5c1370d6e 0x228440f890705de)))) (q (q (q (w 0x41417781188337 0x228c0e988ac8233 0xcd40fb44b1914a 0x3a2261c9010967) (w 0xcd40a244c78abe 0x3122264c3970e96 0x25f43dd44d18e96 0x188c1a8820489bb)) (q (w 0x13de13c817089c7 0x1adc44c848b1159 0x4141e987888917 0x13e619a887087a7) (w 0x2c3c3f244fd906e 0x22a227fc8c31096 0x214c44c88a70966 0xfc05b44b39146))) (q (q (w 0x6e426f8c850a3e 0x414069889c816f 0x140635d803881a7 0x1eba286cc4b12d9) (w 0x144608287d3084e 0x1d8227cc4f91099 0x244a289c52b02be 0x674450451594b6)) (q (w 0x1004265419d902a 0xc8c41544cb8f76 0x139c145880f1042 0x1b8437c84cb0dba) (w 0xccc0ee451b8cce 0x146c45b8907103e 0x61428b835b033a 0x259c5ad8a030cfe))))) (q (q (q (q (w 0x5e457385c10d56 0x288c412451b826e 0x1b7427084e708a6 0x56400384cb0e56) (w 0x1ddc33f8c4f030a 0x41408080fb1406 0x2b9c5aa86ab12ce 0x114e0ce813702f2)) (q (w 0x207c37c833301dd 0x114c33388b7120e 0x5e4573819d0742 0x2bc20cecadd0a36) (w 0x50c56d88c3074e 0x22e4156889888a7 0x14dc06c890c8a37 0x86415685238ef6))) (q (q (w 0x5644e28429004a 0x313c5aa89670cfe 0x150e14583228a57 0x191422987750a55) (w 0xd6c35587770b82 0x14241a1829e8a57 0x3bc303830115e2 0x2b7c42b8adb1186)) (q (w 0x259c4e2814314f6 0x25bc3d186670df2 0x139414a88ae853f 0x19fc0c28b550996) (w 0x14ac14f829592ce 0x1aac50185c10a7e 0x8fc119429f86b6 0xd3c177850901de)))) (q (q (q (w 0x23f445b89071142 0x14fc1ad829f10c6 0x1be44b389c50b82 0xa7e4b787a30cce) (w 0x101c638824501ed 0x2cb41e88775072e 0x11240a18a23099a 0x20f459380df0efa)) (q (w 0x170429f829f0712 0x1aac4fd8a0313aa 0x22f207bcb5b02f2 0x30c0f94245949e) (w 0x228c45381a907aa 0xa7e4b3867f02b2 0xa7c17482190a45 0x10a426584e10a12))) (q (q (w 0x2d540ac8c4f138a 0x259c33f8185010a 0x114c5aa851b053f 0x280c32285c106b6) (w 0x117c3558777189e 0xf465ad83fd01ee 0xd6c14a835b08a5 0x2d6c1e886ab1406)) (q (w 0x2d6c556844a852b 0x13041ea857504fa 0x117c5088bc7165a 0x120c1c483fd017e) (w 0x9f60bc86ab0eee 0x62455784010bf1 0x280c0a183cd020a 0xd6c1c4883d0d56)))))) (q (q (q (q (q (w 0x37c13e839716b6 0x3dc0ce8179052a 0x262c17783a681ef 0x241c56e88a10313) (w 0x3de07b8179164e 0x2a6a0cec35b1131 0x9f64568933066a 0x77214ac8a3182d)) (q (w 0x1e415143cd866a 0x7fc110834c8547 0x307c20981010662 0x2dbc03481dd1316) (w 0x23a4471889d152a 0x237c42e88b31442 0xf4633386e102f2 0x14fc09687b5170d))) (q (q (w 0x3dc56e877507a2 0x22745bf88ea8803 0x231222fc8b311d2 0x132e4618adb1622) (w 0xa8e5b782a300d1 0x1be422f812d0996 0x14fc2008add0cce 0x255c3fa440181ee)) (q (w 0x20a2295c0f50a47 0x57452a89850662 0x5dc35b454983e6 0x1e8419681050a9e) (w 0x227454a808d14fa 0x3dc459840115ba 0x5de2ba8c74811b 0x15565e38a110cc9)))) (q (q (q (w 0x27444ff84411605 0x155409b86dd102e 0x5de58983a302ee 0x226450480130691) (w 0x2c4c020817706c2 0x23420081790746 0x1f4157832882ef 0x25b45aa899300f6)) (q (w 0x104623407d94fa 0x178420f843a8aaf 0x155c2aa857504ee 0x2b6c03888991186) (w 0x5dc56e83611132 0x1c6046840102f2 0x13a41a4825315c5 0xe845048b8714d2))) (q (q (w 0x1061d18b130082 0x13040e5829b0e31 0x2a943ae822b139e 0xeaa0bbc0410a5e) (w 0x5e41b080410aae 0x72e200808d15ba 0xeaa129c27717e9 0x5e456e83610082)) (q (w 0x130214dc401011a 0x94c14d82b1178e 0x1040e58bab0736 0x2b740bc836102ee) (w 0x23020e5c401011a 0x5d437386010f0e 0x19402d831d001e 0x1044131821d0462))))) (q (q (q (q (w 0x141c0f68a09070e 0x153c32d84c1065a 0xeac2ab82b1178e 0x72c2198a690c42) (w 0x10435b80710286 0x2b740bc836102ee 0x29f202dc401011a 0x23ac19a8add152a)) (q (w 0x19602d80f71166 0x22e40c780190a45 0x231444c8adb10ae 0x3b459f40199186) (w 0x107c5348459168a 0x640a183a1170e 0x2b74032805b0802 0x2a1c10586728033))) (q (q (w 0x253c1a1836f0dd2 0x4f430886f90dc2 0xffc3ac8751029e 0x1adc5f984e501e6) (w 0x2b6c46188571172 0x16c20088c51132 0x464457406595ba 0x50c5958933122a)) (q (w 0x19456e86b700b6 0x123200cc4010032 0x16e26983e103c6 0x2a1c29083b70465) (w 0xcc448382ef10c6 0x1bbc3d180ef06de 0x1ba436f89e3138a 0x1dd429a805b0d6e)))) (q (q (q (w 0x3dc46e85c10a7e 0x2284145890705de 0x19600c88b715ba 0x22dc032844f1211) (w 0x241c56e88a105de 0x107c57240658032 0x282413b8bf5070e 0x66c2ab8a1110ca)) (q (w 0xd8402086b711da 0x3dc46e81790026 0x6456e88a1116e 0x13c4484404180ca) (w 0x2b7445082ef0082 0x6600c88b7120e 0x2d6a020c17915d1 0x3dc0208065806a))) (q (q (w 0x6600c81790906 0x23945cd8c4911d5 0x1c610c86708083 0xcc4197804d04da) (w 0x7ec1a7806916de 0x22b4495828b12c2 0x2360a1891310ee 0x22a4437890f05d1)) (q (w 0x2b2079cb7b0032 0x239447480f7952a 0x6456e8c7f01e6 0x23745bd890281e7) (w 0x3ce00c80f30233 0x1a20a7c42f1345 0x22fc58b840b00f2 0x2b7407980191152))))))) (q (q (q (q (q (q (w 0x230c56d80ac82eb 0x14fc09682a302ef 0x5d456e80f307fa 0x240c61288a0825b) (w 0x2b7400c812d120e 0x1e40ef412d834e 0xba4454417580d2 0xbf40078122831f)) (q (w 0x24c004818b03be 0x3e0bb88be8013 0x3a091c12d0741 0xd7a0bbcadd0032) (w 0x118451780ed013a 0x24ac0bc83a30012 0x1ada004cb5b1152 0x6458b8009021a))) (q (q (w 0x48c56e80f3025a 0x100a004c1770286 0x2dbc03c80ed020a 0x80a086c8ad00d2) (w 0xd1a096c0ad02ea 0x10ac07e81b50582 0x1ebc5b78a5f09c2 0x228c42988a712b6)) (q (w 0x50c17782f505f2 0x43409686b7015a 0x48c56e80f30012 0x2741bc400982ee) (w 0x1f74049818a821b 0x10245ad80ed11da 0x240c45082ef0f42 0x2b7400488b7120e)))) (q (q (q (w 0x260d3801901e6 0x6621084ef0a3d 0xe1426a848100ed 0x1e9203bc561167a) (w 0x1bdc33289c5179a 0x2d6c0de8aa502f6 0x22643ea84270996 0x2b7400488b31186)) (q (w 0x20c454281a481e7 0x9cc5788a95146e 0x29cc1328add154a 0x1aa091cb5b0b66) (w 0x29c00c86850476 0x1a2c4e282190632 0x1bd437b813f0dc6 0x324c27f89c30dde))) (q (q (w 0xa2c213891b066a 0x22b43f28c511266 0x22ba035c17910ee 0x1ac053cb331316) (w 0x1ac05388e880d7 0x4b610c836c80d7 0xb9c37386710cfe 0x5d61358267090e)) (q (w 0x5de112815d0d8d 0x5d44f389b70202 0x99c27f813f0276 0x1f9462889330516) (w 0x5e44898877115a 0xdfc521803882eb 0x4fc3c540398d82 0x3ec080803902ba))))) (q (q (q (q (w 0xbbc133826b1642 0x21ec48a87e70516 0x920c5c53f115e 0xbbc014419b95ba) (w 0x5d40c583350336 0x2b74079812300d6 0x5fc4f340298b0a 0x312c19d82ef079a)) (q (w 0x1ac0ba81790052 0x161456e80f30246 0x22740cc88ea8053 0x2b742c2802911be) (w 0x1992014c12301e6 0x2a2c3d28b59147a 0x132c2d9817b0f8a 0xa456e80091132))) (q (q (w 0x244c2c2819880d7 0x532079c8ad1266 0x253c4e28a6b0a12 0x1bc437986f713f6) (w 0x9c41218be28247 0xc046498a31040e 0x22bc19a86070246 0x48e29f88a310a6)) (q (w 0x1863b1806116e9 0x4c410b8a611261 0x20b41708c8500c2 0x1ba458a81e30d6e) (w 0x1bbc4f186e31352 0x186177828b06de 0x9c40ff8c650825 0x28c2e08331065e)))) (q (q (q (w 0x53648a887b05de 0x7fc11b815d0071 0x26a444883190046 0x3bc37789e30dc6) (w 0x14fc09f813b029a 0x21ec177828b0b0a 0x20c0bb4039922a 0x19fc4ea81851262)) (q (w 0x7fc20986df0db2 0xcbc07d810104e2 0xe40ee82dd0662 0x161443d891500c2) (w 0x2d6c13c80a30b82 0xbbc22782ef0516 0x1ac3ba80f30246 0x170456e80290146))) (q (q (w 0x113c47540298012 0x1dd40798029152a 0x31fc014cadd00d6 0x9d41978a7c8073) (w 0x9b43408791090e 0xd3c33386ab04d2 0x21dc456892b0516 0x14a45ee40619226)) (q (w 0x1c9c00b82a10ec2 0x2bac27d87630882 0x16140bc81310b02 0x2012035c09110de) (w 0x1ac0d089c108da 0x240c188a9162e 0x14fc2c2864500c2 0xe40148add16f6)))))) (q (q (q (q (q (w 0x2d6c1ad80f680c3 0xa403088e511d2 0x22b40cc893280c3 0x113c496406b9226) (w 0x2dec2c2806b162e 0x18401c802915ba 0xd6c0cc889c8053 0xa446f88eb16b6)) (q (w 0xa601c858500c2 0xcc4197826d0a01 0x18656d83908073 0xd32014c0290741) (w 0x9a41368083010a 0x2f2048c34f12da 0xf5a079c1971516 0x1ed405e4123820a))) (q (q (w 0xa6004802917ee 0x75a0a6c5b31745 0xce41cb4175820a 0x137c64284fb0762) (w 0x69c014417b95ce 0x62e24b88ac8053 0x22b4415828b1629 0x290458f41a19186)) (q (w 0x150a0dac53518ae 0x72e457887b122a 0xa406681b50011 0x334014800907da) (w 0xcbc0ff8500819b 0x262c07784130662 0x243c4548b170306 0x19ec4b786ef10de)))) (q (q (q (w 0x14ec5af41b593ba 0x2dec0da41d78a72 0xa2c01c41dd8a7e 0x2a5444e8a1b06de) (w 0x1bbc0ee88df10ba 0x6d44ee867b12de 0xe407741b58a7e 0x2c6c0da8c7e8073)) (q (w 0x3360d380cd15ba 0x2e045a080830431 0x1d5a0dac16f0352 0xb644e780ed14a6) (w 0x134c2ba81e30062 0xc6456809907c2 0xcc40eec21f0631 0x4fc00f82eb069a))) (q (q (w 0xf743b786c90dd2 0x19ec34080310d6e 0x2774333828b0cfe 0x249456e88ad12ce) (w 0x2448988771186 0x1c5a018c0290a6a 0x2604078823f0c16 0x2b6c3d7898b01de)) (q (w 0x77e29f88571132 0x16e01282ef00b5 0x16c35b81230049 0x2b740ef89dd0a6a) (w 0x170401886670df2 0x1252018c0cd0052 0x106c0b78387088a 0xfec20f842b0a2a))))) (q (q (q (q (w 0x1e8c3a687af0a3a 0x16e4b3878712de 0x1dbc0efc1310f6d 0x259c33f88ad020a) (w 0x324c0be805a83db 0x12f4128847106b2 0x25bc3d185150dde 0xbd43e983f30f5e)) (q (w 0x214c45480ad029e 0x7b44b789dd0246 0x39c35b8add001e 0xa429a80090062) (w 0x1262018c1a7019a 0x23a43f28c51084e 0xccc1428b4680b7 0x3364b786ef026a))) (q (q (w 0x13ec42881b70bbd 0x17405b40e788c6 0x4c44fe839f1332 0xcd45188285171a) (w 0x118c02d80e71266 0x9944b7874d0dde 0x23a44898877069e 0x1ada02dc0cd1056)) (q (w 0xc4004805b0316 0x22b446181790efa 0x2c6c01488e915ba 0xe7a02dc1790efa) (w 0x256c5aa84df0262 0x242318b4501da 0x2de0ef8b5480bb 0x17435b8123820a)))) (q (q (q (w 0x2b7402d8009115a 0x16e01881790efa 0x1764b785d5073d 0x24140e681cf045d) (w 0x62e23184fb0e5e 0x22ca0dbca8b163d 0x16c29f885700c2 0x1fa2030c5c115ba)) (q (w 0x99407a80e712ae 0xbbc4c587a1019a 0x248c07840e78066 0x2714475887b0a12) (w 0x1ccc11f8335065e 0xcc17780a71436 0x77e0808186839b 0x170429f80e70399))) (q (q (w 0x122c3ed838481cf 0x2c1401682ef05ea 0x184073895b09be 0xc402d802915ba) (w 0xa841a342178012 0xc04193885305f2 0x3f408183351462 0x3441c98423020a)) (q (w 0x1e8c22f83810a2a 0x256c3d7896f0dde 0x16c35b8add0a7e 0x39c10b80d18052) (w 0x16c018800900c2 0x1ada030c5c115ba 0x1841b040e792d6 0x3a030cadd02f2))))))))) (q (q (q (q (q (q (q (q (w 0x896030821795ba 0xea4056818b0611 0x3b44b584a30262 0xcc17784630f42) (w 0x1adc0ba80b08317 0xc400482250316 0xa40308add00b6 0x2b6c05688be8317)) (q (w 0xcc61281cc844b 0x34461280b0839b 0x14fc0c58225039a 0x2b7402d80310012) (w 0x115a030c1a700c2 0x2b7402d80d195b6 0x73617784568317 0x188c41842258066))) (q (q (w 0x8be330865f0b72 0xcb41a3818114a9 0xbe417a8253045e 0x214c45387d309be) (w 0x145407e8103083e 0x1ebc0ba851d08ae 0x1e8c11286b7016e 0xd44b786ef0e9a)) (q (w 0x5e401483610316 0xc456e806100b6 0x3b403341758012 0xcc23182ef168a) (w 0x2d6c01a87d280cf 0x214c45780a706e2 0x1ebc28a81051132 0x1e8c03386b7016e)))) (q (q (q (w 0x24018817512de 0xd656e806100b6 0xcb432f86210709 0x5d622e8ba680cf) (w 0x2cfc0e7841f0055 0xae07681310926 0x78c28e86d705ad 0x25c41cf83bf09be)) (q (w 0xbbc5a280ed0056 0x26406b803308c6 0x11c41ac817c8057 0x24c3978251102a) (w 0x1f4c0478b5b10aa 0x53c17a841f09be 0x25bc05687af12b6 0x226445188531152))) (q (q (w 0x18456e80350132 0x48c02d80090062 0x2b74030802b0d6e 0x69c004803100b6) (w 0xd843ed81b68013 0x25b41788b548057 0x40407d815e8063 0x24c12840358062)) (q (w 0x2c5c17780aa80b7 0x12c062835480c3 0x22dc31288b2811f 0x57e56e8898815b) (w 0x228444e8a7b053d 0x1d043bb815f15ba 0x14cc60289670d56 0x62e2e086450012))))) (q (q (q (q (w 0x24299835b0459 0x896199837c836f 0xcb4575813116f1 0x53454186610902) (w 0x6dc112881509f6 0x8b453c821d033a 0x62c00485330b66 0x8dc28b89a6829b)) (q (w 0x4d45a38337044a 0x25bc377881502fa 0x199c34089670cfe 0x214c45688a3113a) (w 0xbe418a834682fb 0xcb42cf8a1b13ca 0xa1c302865f0cb6 0x11042fa85ef051e))) (q (q (w 0x1cf40be84fb163e 0x228c4568853114e 0xc340af8add114a 0x240c5814d13ba) (w 0x2084174414d8b82 0x33449f81c3103e 0x4dc0568a9b183e 0x199c34089670e82)) (q (w 0x264c11b86ea815b 0x262c0778a810f4e 0x2b6c45d85590a36 0x215c45988c3117a) (w 0x1bbc16588b71172 0x1ddc4ee876512de 0x2b40b580090d56 0x1d040a1829e815b)))) (q (q (q (w 0xb540da413792ce 0x14243048081034a 0x241c47f88730646 0xb2c09b886311fa) (w 0x19fc4b7874d0dde 0x2774186867b12ce 0xf4446e40818516 0xb2c0568081026f)) (q (w 0x20600486ab0eee 0x2b616580d11185 0x79c1ec80fb00d9 0x1e84197833103ca) (w 0x22d407789a90a4e 0x208c412880f1042 0x25bc37782cb0342 0x199c34089dd0cf6))) (q (q (w 0x24720afc0cd0516 0x29f40778a5d0a4e 0x17cc302865f065a 0x1bbc58f84410bea) (w 0x5f64ee830d12de 0x5f427d815f1035 0x204056828b019a 0x5343ba86ab0eee)) (q (w 0x2b62e086450012 0xf627383330079 0x9320a6c3a71315 0x2b74068415f96c2) (w 0x30c19e40d19186 0x1a400e82c50b12 0x1ed420c417d96de 0x1e43bb817d079e)))))) (q (q (q (q (q (w 0x149c0bec6ab14be 0x2474492814300d2 0x62e2e08009120e 0x229c39e817d00c5) (w 0x5e456e88a114f6 0x2b42e086450012 0x2d6a0bec0d10eea 0x67660f80791472)) (q (w 0x62a0d2c14300d2 0x1dd405686450312 0x136a0bec0d102fa 0x626098813515ea) (w 0x1c541c3837b1751 0x7cc097841d0ed6 0x40c07e8079009e 0x1adc0c48b55030a))) (q (q (w 0xff42e083cf02be 0x19fc43b8913097a 0x4be4ee876512ce 0x2bc27d8ae114f9) (w 0x87c2cf88ad0342 0x4bc162858915ee 0x1d9418686810eee 0x149c4ee86670d56)) (q (w 0x244c43b891d124a 0x4be2e086450012 0x5f409781cd0335 0x2b6056877501a2) (w 0x2b74456412f842e 0x2d6c1ad80b082bf 0x234474417d815a 0x75c338408d920e)))) (q (q (q (w 0x5e45108c190302 0x6145308c1e8317 0x70401181ff0316 0x1e84197833103c6) (w 0xbbc07789a904ca 0xa2c5ad808d1316 0x1bbc056817d0596 0x259c33f896f0f0a)) (q (w 0x10fa046c9dd0cf6 0xcc40bb417d81fa 0x307c08980fb009a 0x1a400e8add115a) (w 0x21dc48389490286 0x62e4b3867f02f2 0x17b42f582a70321 0x16d426681fb09c2))) (q (q (w 0x25bc3d1804f009a 0x27743b289670e82 0x1a1c37d83de8323 0x6441aa80870186) (w 0x297c0a7801d02fa 0x22a42af806916de 0x228c42988a114f6 0x21e004896f114a)) (q (w 0x50c0c088fd0ce1 0x5f40ce818482fb 0x78c0e0802303fe 0x9943d0832f0662) (w 0x262c17780ef1352 0x62c56e80870516 0x259c33f896f0dde 0x2341fe89dd0cf6))))) (q (q (q (q (w 0x8e0978585015a 0x8640c080830309 0x40453e832f0ce2 0x244243826904da) (w 0x2d6c1ad88ad069e 0x230c43b891311d2 0x1a044b3867f1256 0xd6c45640878cce)) (q (w 0x62410e8c1f011b 0x21c1ca83e30b3a 0x21e2c285331186 0x276a097c0ad18fd) (w 0x53c2e587d5083e 0x16542cf896f0f0a 0x157c097839507c6 0x21c29988bf1176))) (q (q (w 0x4be00480ad0046 0x79428b813f03d1 0x1e8420983230662 0x2c5c0c18b5b01de) (w 0x243c48c8add1152 0x25bc37788e510de 0x277433d89670cfe 0xcbc4ef41898012)) (q (w 0x26a4134826d0202 0xa2c4c5809101de 0x23844858867114a 0x277433d896f0dde) (w 0xd6c5bd80f68317 0x8c043818916b6 0x3de004812f015a 0x2a341c388c10d6d)))) (q (q (q (w 0x1c9c24e8a71148a 0xf8c04c8043021a 0x14cc1ad8394821b 0x24c09887ee8313) (w 0x64645287df183e 0x2f404984fb0f95 0x157c2e5841f03e2 0x4340a781890322)) (q (w 0x16742cf821d044a 0x3dc1ca83e30b2a 0x25bc4b387850f0e 0x8c0438533025e) (w 0x22a2011c009015a 0x8c05686450102 0x8c56e813716f6 0xd544ca834c8103))) (q (q (w 0x3ec60f821f0442 0x22b40a180690202 0x21dc48389251292 0x25bc37781791226) (w 0x22a2043c9670cfe 0xd5205ecb170196 0x107402383cf0186 0xe1c03c83fd0526)) (q (w 0x1cf40318b69087a 0x229c45288531142 0x53c4ee876502f2 0x2b740078087017a) (w 0x8c4b7808107fa 0x2f461280ad0012 0xff456e800f010e 0x18e05680230102))))))) (q (q (q (q (q (q (w 0x1e9c1ec833103d1 0x22a429387a114fa 0x239448c8921162e 0x1aac3bb89dd0eca) (w 0x372040c00916b6 0x1fc134826d004e 0x175c2e88b6907b2 0x1cf463c8509084a)) (q (w 0x1d34453889d1146 0x157c49c877712de 0x62c61289dd0eca 0x2b7463f8b1b0102) (w 0x2405680230d56 0x17c43028bb4804f 0x149c14584fb00ff 0x247449288ad0342))) (q (q (w 0x199c34089dd061a 0x262c17780388103 0x242c43388a50516 0x19ec4b786ef1232) (w 0xb7c35b403993ba 0x1e84374809d01da 0x60c454872716b6 0x277433d8043162e)) (q (w 0x22ac5ad40878132 0x1cf45b483870f6a 0xe44b7814f0fa6 0x309400489dd0eca) (w 0x2b740078081010e 0x240568023004e 0x2cac45b400f80c6 0x2b6c0a986588047)))) (q (q (q (w 0x181c1ae8add1132 0x230c46288bb1166 0x1e8c3a688b910ae 0x9e004800f12de) (w 0x145a031cc6f0c9d 0x7fc13886710302 0x26a4197833103ce 0x245443d828b01de)) (q (w 0x31ba040c91f115e 0xc04327885305f2 0x2dfc00c83351462 0x1ac05380810c0e) (w 0x17040138add08be 0x25bc3d9874d0dde 0x277433d89670cfe 0x660048585001e))) (q (q (w 0x241c479814317d9 0x66404640279266 0x24cc19a8027072a 0x9e2c289131186) (w 0x2cac45b81890995 0xfac038406b918a 0x24c41978331009a 0x2b7405388af01de)) (q (w 0x245443d8ac116de 0x1bbc0bc890915be 0x19ec4b3867f12de 0x1c6333868113ba) (w 0x13bc12188630d61 0x256c327850505f2 0xcd45998a310602 0x1ecc37780710c0e))))) (q (q (q (q (w 0x604338408192de 0x99c1978101010f 0x3bc2448931130a 0x245443d88af0396) (w 0x29c2cf821d080e 0xf8c0c485950b3a 0x14cc013806b0102 0x25bc3d986ef0b0a)) (q (w 0x199c34089dd0cf6 0x642e0800f0012 0x5541d288588033 0x181c4c340278132) (w 0x230c45f88c51176 0x23ac5fc807080d7 0x14cc499892d16f6 0x6640af407180d6))) (q (q (w 0x261c58b40819226 0x181c19a8a7d0072 0x1ac038808115ba 0x642c2800f0012) (w 0x16941b884308033 0xd741f282b70f76 0x1b4c366870305c6 0x132a01cc6cf0da2)) (q (w 0x32401c82910596 0xc3418082a70be2 0x170437c89c50f46 0x259c4dd896f13ba) (w 0x156403586670c0e 0x230c45e88c51176 0x114201cc8b910ae 0x11d433c81a50e5a)))) (q (q (q (w 0xcbc19881e301f6 0x264c37485f50be2 0x3bc20987a704ca 0x22bc053828b05de) (w 0x1b843b2830d15ba 0x199c29389dd0df2 0x24cc48a887b124e 0x3c00c8039123e)) (q (w 0x169c2c5406b8012 0x4b41384071843e 0x9f4173813f0ce2 0x1c45ad835b115a) (w 0x19fc3408777040e 0x199c3558b3314fa 0x247449289670a4e 0xcd42e0891310ee))) (q (q (w 0x3c00c803900d6 0xbe403140818012 0x29f43d984ef05ea 0xcd44b78b3312b6) (w 0xa9c21c406390d6 0x6ac45288a310a6 0x13ac17782f505f2 0x18c3d187b309de)) (q (w 0xcd44b7895b14fa 0x1ac0408add0c0e 0x3c00c80390b82 0x309445740638012) (w 0x1ae499892d15ba 0xad42d08b4d064d 0x24944958ab70103 0x1e144898877123a)))))) (q (q (q (q (q (w 0x2482046c96f0f66 0xa9c4bf409d88b6 0x90c04e8a011232 0x256c32784ef09d6) (w 0x81c04686070602 0x1ac19a8b331462 0x25bc37787a30f66 0x3c004803900c6)) (q (w 0xfd4162400f8032 0x1e7c120830f0b16 0xcbc19886790f02 0x162a00cc9dd061a) (w 0xf2a01cc21f0486 0x2bc400c820b03fe 0x572031c52714fa 0x614162801d009e))) (q (q (w 0xa3c188830f16aa 0x19e40ea879f0482 0x259c33f832f0662 0x612027c9dd061a) (w 0x2b74457406b80f6 0x3041438346811b 0x306204ecb5512c2 0x2b7422940ad83a6)) (q (w 0x230c45c80ad116e 0x2b6004800f1176 0x26a205ecadd14f5 0xc44080817d03ca) (w 0x3bc3d0823f065e 0x50c431898b05de 0x277433d896f0dde 0x50c48388ff017a)))) (q (q (q (w 0x2312056c009015a 0x29a420d40bd81a2 0xd6c19288ac8187 0x1adc4b3878716b6) (w 0x13ec575839f0882 0x4d409889331056 0xe7c0bf85c28193 0x3bc27d87a10622)) (q (w 0x5e44528a2b05de 0x32e4b786ef0262 0xcc06b81bd0a61 0xe2c52a843081a3) (w 0x19c45e184950662 0x214c0c084410e42 0x40c17a82f909b2 0x145426f83f7020a))) (q (q (w 0x1ebc28e87b708ae 0x2b7406580d10d6e 0x1e8c3a686ef0262 0x17044b3878712de) (w 0x37608287a08197 0x32e00780090195 0x1adc3db81050119 0x324065813100ba)) (q (w 0x23600780ad017a 0x2d6c1ad84b1162d 0xecc0b784771302 0x41426c8441092a) (w 0x14543db84df07ee 0x17435b87af0a3a 0x1e8c3a68135097a 0x3244b3878712de))))) (q (q (q (q (w 0x3c0568131017a 0x39a02ec08d0012 0x1ada046c0ed020a 0x22643b780f50a46) (w 0x259c33f8b5b06b6 0xe12056c05d16aa 0x2c2a05ec991140a 0x1dd42988c21023e)) (q (w 0xa7c2d984f68193 0x1a44748b5b18a2 0x202425389670e82 0x41435b890707ce) (w 0x2b745aa88ad0b82 0x47c06140cb9266 0x129c03480790196 0x1adc48383e71012))) (q (q (w 0x2b744568b55020a 0x9b4134834c8187 0x59a065c34f0106 0x199c204807b0432) (w 0x1e405e40e796aa 0x39c3f288e9094e 0x1adc061892b0196 0x1ddc08281011012)) (q (w 0x1aac5aa806907ce 0x21dc4838add115a 0x30e056805d1226 0x13da07bc3c31595) (w 0x2a0c1b08c4b0c42 0x40e0bc85b3037a 0x2272016c2ef0059 0xb445088a70bf6)))) (q (q (q (w 0x40c29881250882 0x25bc3778b13075a 0x19fc0c280ed0e82 0x2cba016cb5512ce) (w 0xe340418a5f0a12 0x30044518853113a 0xb435b88ed0ede 0x1e1c4b7874d02f2)) (q (w 0x259c33f8185003a 0x240078add16aa 0x40e03d8548805b 0x3de2d980f71371) (w 0x14843dc83b10035 0x106c07b83ef0a3a 0x40c3e984370832 0x1dbc07e88a310a6))) (q (q (w 0xb406486b711da 0x19fc0c28079003a 0x259c5aa86ef0e9a 0x242e08add12de) (w 0x63c481401b801e 0xb65bd886f121e 0x239447088df03a5 0x3c0048add005a)) (q (w 0x17405680c30036 0x11c0818354805b 0x22a4070872701f6 0x741fe886f121e) (w 0x200425380bc808f 0x32645287df01ea 0x3245b4852504b1 0xe1c1cc8047029e)))))))) (q (q (q (q (q (w 0x25bc37782db05be 0x61403c89dd0eca 0x2d5407689670cfe 0x2b4061801b001e) (w 0x1740048add005a 0x1dbc25888a8805b 0x6c007802d0d6e 0x19fc02e80ad0186)) (q (w 0x6e0048add12ce 0x21ec48a82e911d5 0xfc1c2402d9212 0x6e40168991016a) (w 0x40c40587e7094e 0x3d413286b7105a 0x29c25580cd01f6 0x1bbc33f8add115e))) (q (q (w 0x259c5aa8079003a 0x21ec484806912de 0x174061801b122a 0xec45f401b815a) (w 0x2b6c08286b701a2 0x2446188bb1132 0x118c1dc402d801e 0x3d435b8809094e)) (q (w 0xfe07688ad020a 0x20c28484730769 0x14740bc8a950e6e 0x19c2bf822e808f) (w 0x7c44538347065a 0xfdc17a82f9008e 0x147422b841f09be 0x214c08187d30f5e)))) (q (q (q (w 0x1adc3b780fd1146 0x1e43c3874d01a2 0x259c33f8185003a 0x25bc377802d007e) (w 0x6c56e805d16aa 0xee2016c009001e 0xcb43e885910346 0x3bc2988a8b151a)) (q (w 0x35c4b58aff019e 0x22a2023c4630066 0x1dbc60088a303a6 0xfc01680470d6e) (w 0x1bbc007801b02f2 0x259c33f80ed12de 0x1740048add16aa 0x3d41e486b68037))) (q (q (w 0x2d5400d88af020a 0x2d6a00dc05d15ba 0xa1453e402d89ee 0x50c56e803f915a) (w 0x6c4618335120e 0x29ec5bf8022808f 0x22da02ec96f0dde 0xa52033c8570a36)) (q (w 0x28c45bf8b7905f2 0x20c0338335014e 0x25bc37783010b0a 0x11c02e818516aa) (w 0x191456e89670cfe 0x7bc3fa40678036 0xb6c1cc889901ea 0x134085408381da))))) (q (q (q (w 0x2de417d88530182 0xcd45188b7f12c2 0x74033845f0106 0x1745aa818500f2) (w 0x25bc4b386ef0cfe 0x6c322849115ba 0x79c194405d808e 0x1dbc4ba86e90282)) (q (w 0x22ec45b889915b6 0x1052033c00f0012 0x2d544b08b7901fa 0x2dfc17c8a7b1146) (w 0x19c19a80a71462 0x19fc33d830115ba 0x25bc4b389dd0dde 0x3c023805d0d6e))) (q (q (w 0x6a023c01b0c8a 0x50c5c4405d8046 0xc6c450408394f6 0x304026801d06aa) (w 0x2de40c28285038a 0x20c6268b5512c2 0xcd45188203024e 0x259c33f849100ba)) (w 0x19144b786ef0702 0x11e56e80470036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,187),(2,1062182780209906294825939099673),(3,1805962143481282566),(4,136354945515551),(6,571996610354788217590283305126),(7,1116994969887047711),(8,75264155630656302309892268),(9,139104395567159),(10,810742502202146832),(12,4036603680928788265304912132200573380002644002),(13,1116994970491027487),(17,981886981737234464),(18,12214755382),(19,581898015085784929234203156538),(20,1117021915707818015),(21,344405803064018587364684239054995933347985),(22,132506990575761),(23,1058466322915647623),(24,123615579906890551083130902),(25,986406528108871734),(26,1012658830597341971164761939978),(27,113808983597131),(28,13355924648405873598509),(29,66528037625912),(30,409868251980709917),(31,614073270037829908083090120730),(32,76171182054774992290668576),(33,1080984320984899696),(34,14362787926),(35,9150566963488686866463),(36,626470506329796635004422774816),(39,1382809556954843590091062144868479267229663263),(40,86442144147048117584379915),(41,4665464295148024255744633737576479),(42,76473745650166570784825544),(43,936862535436583047),(44,544750443145480824945900683408),(45,1040448076048097425),(47,421969577030705656456758333513648002187274),(48,623996742056138865518175526967),(49,4036603680928788265304912242890043921801691168),(50,16174932113),(51,421997659913390385221549134024715750604831),(52,409860003831472142),(53,10551681742394114580491),(54,247603725516224686323537100806),(55,15503515783),(56,13356005718149585920045),(57,767579045237236939775961128998),(58,1139547609687883890),(59,9335137998014543954074),(62,282267860447734166629275320337),(63,916152102484763147368038940722),(64,500916415587232793043176996162896719527968),(65,53174150408776419424633126663613571099),(67,2028387053007461865898507810070534),(68,391843406298734618),(69,932325396946477086),(70,66195551506313385737445399),(71,23575935203518019092471814),(72,2292159897098957734867316498489366),(74,563012083009585200),(75,132503030710305),(76,14698537099),(77,136904768463029),(78,19109822904841900322993826641530314778),(79,1441184320042803225),(80,63228026216470),(82,1121520566324584562),(84,986402131404865678),(85,76171477274726773384159287),(87,33801217365467661710479232388333880489371964375074),(88,131955221250102),(89,8744693534779314937998),(91,986336149297684502),(92,5050914267512092084483130803871770),(93,2028439048605174731030726382395414),(94,968390482009923726),(95,1139543211708235809),(101,18777373877034661764033056755624828934),(102,265742616732360733),(105,4766908536861892264854642502131735),(106,72543444887774695153459226),(107,8338914727845095194738),(108,7383693401798483610300884095459404),(109,1135039055009636384),(110,3209999211993493667871),(111,102265185058849),(113,138554908246131),(114,4766908538978287230469930816168050),(115,18777373827515850492025972285337903119),(116,309521583996821001256193769505),(117,75264487757631765561573488),(120,8121024568),(121,9335137998014544208072),(132,37783175023969513712836634),(136,15503794342),(137,517946946456313882),(139,1040418382992457758),(140,1080983771161509920),(141,19109680905698101652654307808546906138),(142,9335174030111171895410),(144,70730646661362233630933022),(145,986336150841196575),(148,337590351127405301552367908716395069300791),(149,463918595677175822),(150,7890565455356656166736593024065546),(156,1085496718383620314),(162,563012083009683516),(163,14942272559708702466054),(165,3189129079498501617188107814150684140422447110),(166,1085434034408316960),(168,4612203994514123972650),(170,8670956121173276205203),(171,66196141946249932333359162),(172,10551947481160811274251),(173,14831714336),(174,1823976541990764550),(176,12416589856),(177,1012721393541430119660534218762),(178,1121528813869211697),(180,136901412724822),(182,891425031574052344718489354278),(184,1085497266796888209),(185,136905640968306),(186,777500097263769102872543199291),(187,32038157726939636452900870),(189,4482954787901260656058175896961057),(192,14351832620417824284678),(194,1288047087694594062),(195,1288047087694561294),(198,1121528813870399654),(201,1121528813870055600),(203,9335137998014544224463),(204,37783175091530654948974624),(205,942134),(207,15704342561),(212,1747451636638908488),(213,14020088509751536082989),(214,23575640055607891937320966),(221,13651113095330338922551),(222,96723400707168341942788128),(223,80273610948643),(228,91819019944070),(231,124804368777350),(232,111234457600773039487164461),(234,14905419600110310195234),(235,202317723639887),(236,1135026965347516448),(237,9335043395481851289746),(238,11585037196439035723821),(239,10551785325735635435527),(240,194621209362531),(245,1324114368224616454),(246,74961481309732402333220895),(248,1058466322915647630),(249,1751918947952836614),(250,1612398074918617126),(251,2535598340524442599377111775199264),(252,9187577556224219463794),(254,9335174030106943537182),(257,136351656902713),(258,1139544862318485692),(260,68726725247035),(262,76473745082632192691462169),(263,1414163272303001611),(264,42041886290876859221802490538449584326),(265,96722920717973624549802014),(268,14351814606019314769930),(269,9335174021863693795442),(273,1751932143837470730),(275,3691380761),(276,517972787932479526),(277,1058470171138973835),(288,921139219441970303187357696050),(290,856725236208682401443369926682),(291,98967926169768),(292,120410953392282),(293,1540278906014588959),(295,1121528813870252205),(296,1040448076047851662),(298,138554573168781),(299,1135039612953878740),(302,8670956121173276180594),(303,1450127),(304,8043298377925415657494),(311,563012079787958289),(312,277328793864097631546246447120),(317,1769933346462318598),(320,14942272545964605792262),(322,18136064266755552825303066),(331,9335174026812368273522),(332,8523328116590299766815),(334,1058472916629209118),(338,33853944816845430664527916),(340,1612415116274950179),(342,247615513834305568113009352727),(345,20771621603098540048358049804645171234),(349,4868357695575536308212293714706464),(353,139102986346675),(354,58830449360938),(355,9298240006262598221958),(360,626470202364374810015726174265),(369,1824026575273435208),(377,1085494517749325969),(379,132505379938449),(383,594277112176858300195380060191),(384,1441220608355901472),(386,1121530463137374361),(387,5111783787106199814651092227203186),(389,14020966716625668972576),(390,3449203),(395,5050914268421442780324224185925663),(400,9335151500564605853842),(402,1540278906819895327),(403,1837537374155546696),(405,1825612476385536330874805383479311),(416,309515236398254119927551426594),(418,138550948626493),(420,9335043403177761505394),(421,1085466478122352670),(422,136122750940485778154724214206602305159174),(423,247611886318976968973818789919),(426,23575307942155871548686342),(427,5801393134317350144945693674176543),(428,34155844131274918505881634),(436,4026990640),(441,37782621630646255477915682),(442,1526775254897754184),(443,34155844162788021537882144),(452,1761313),(455,9298244509318241452204),(459,138549069316129),(462,1049465171377447046),(463,990912328974418034),(464,15772475506),(466,8670956121173276352647),(477,4243016879569996300310),(478,442401),(482,1121528813870252208),(484,138552894521368),(489,927789355685380127),(492,13355924648407215857675),(493,1121523315976560841),(494,93695994163116321102151711),(499,3357573164031870754841),(500,8670956121169920614514),(501,792375319070627035314632597536),(504,1630361895557537869),(505,13892722831),(509,1855545174051389472),(514,481935193277063238),(516,62126165319697),(518,19109802622441665846501988808920391706),(519,136901681160278),(521,11437499272096421175334),(522,2312442299146564760276648040136722),(523,21925134060230659347520825251581982248843505516550),(532,1585317101915709472),(538,8670987639222433071242),(542,517972787932028935),(545,8486484108109022879766),(547,562982392705581081),(549,1044962122311000233),(552,12470404365078758055954),(554,539796868861433805451900952598),(555,139096341544992),(562,1134990675088244760),(563,927789354141868054),(564,120410684416114),(565,1121520566727778418),(567,309519467896958272198691831840),(572,7583899680),(573,136905372598441),(575,30829084315358019092299782),(577,10604380193),(579,777461105199692869254003482673),(583,9187564043225038971025),(586,188022327492678),(587,391856601981779999),(589,3501638965414092419356260011880152476537847839),(590,1058466322848489614),(591,9150666024536668110878),(592,76171182054748602736312350),(596,1625818158386462726),(597,5801393134317497750423480742182943),(601,4868357717036552249655011769237536),(602,12214255646),(603,12415533088),(604,1080977172481056822),(605,64684246675877801239207990),(607,18438295717155610491609113),(609,318540519436481881283697829144944443670560),(611,309521583996816497656566399009),(612,623987672086680748717123051550),(615,950361788171845811),(616,623987672086734795211186372638),(619,9187564043223227007144),(622,8855148803292720791582),(625,9335137998011993661554),(634,55011438017770935588143135),(636,76171477040524195503800350),(638,74960263824644430773878814),(640,51509653890049997393332488773183012898),(642,68727262109756),(645,37782289530698984778358806),(646,62266394973544268077195286),(647,117112015798416),(648,55011437846615456238264343),(649,34458297014635613919461382),(650,25234964581),(653,3772978823959487820298184087035927),(654,23623073824),(655,193520221159456),(656,23622975520),(660,194620672491619),(661,7932937653115326554135),(662,68725584298016),(663,129208120270962),(664,15705358563),(665,15436898419),(666,15705333875),(674,1612345298024603689),(677,1085496717511106767),(684,8634112156672665083962),(695,1139543212648169648),(711,103371201177208933120139334),(717,1062978719843696715),(725,1080966170586767418),(727,13429788191944845393964),(733,9335151511563211866284),(735,1819518574713471015),(743,111230030553349177867632670),(745,7708236714560222679029069828816948),(764,8389353552),(766,1139547610090717298),(767,626472923849592661209804882034),(778,20771621605576233810990787261303758882),(779,1450151),(780,963870386419859479),(781,139104933027954),(782,136905641074802),(783,136905640812658),(784,139104664330354),(789,3948067152569081397327),(792,68723436568618),(806,86441553801713007995387935),(808,4612199478816646881294),(818,837768498281513018),(819,432),(821,8486466158039661658246),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(828,15089887040847405711394),(829,3449143),(830,3481969),(831,3514655),(832,3547451),(847,3318043),(848,1121528812594897041),(849,810742502202261534),(853,416),(854,3547423),(855,14499591230488700059682),(857,14794739135668052885538),(859,14362820694),(860,1139547610090455154),(865,30225285546889652440727562),(868,10551929453568162258958),(880,3547447),(881,3383611),(882,111829881547431942942285874),(884,11437373169657520209951),(886,66194518502178602443915297),(892,3547457),(894,139104597278893),(900,3285353),(902,1139543212648366256),(903,1035908187906162790),(905,1139547610493280440),(909,1139547610761625714),(910,3514703),(915,1080944184179867760),(919,990912325082046578),(921,3506207),(925,3383643),(932,8855491084563197567006),(933,1135026963468754974),(939,1116972981198831736),(941,1053922586415644778),(946,3449191),(948,7584055375),(951,10551929453568162258970),(954,16980517099),(955,3416427),(956,3481963),(958,136350046027809),(961,27808651491856696322809878),(963,3514711),(964,47833453879327),(967,8892141388778314014750),(968,3416435),(976,2176968032515577339926),(979,13208413748962376736809),(983,655392),(986,1712160),(987,986372986628210710),(991,9335174000970690699378),(993,71032952232058840738758770),(1005,1085494517279613073),(1009,1040445326866129038),(1015,1058466322848104590),(1016,10200817688),(1021,9335174029561348718773),(1033,1121523315976298665),(1054,14362001441),(1060,1540278906014588953),(1071,1010267275345448851108805279782),(1078,124806650757288),(1081,916146359274931756155043266610),(1082,1044962121035858055),(1086,1134987379708313724),(1088,927825093705998360),(1095,71032878391039350506381512),(1096,11437499272096421175318),(1114,1116992773615460380),(1142,8043744286519219970071),(1143,7505070978810781734718419558088734),(1145,1135043460169924701),(1176,94909974516707936260407322),(1178,1504246261309063238),(1185,270246216292581401),(1187,10551947470165694996502),(1193,1139547610493157490),(1197,753696),(1200,32989308665882),(1201,8486484160886587252763),(1203,428),(1204,1085495067438088337),(1205,986406526230118514),(1206,17594266599438),(1207,413),(1211,1441184869798633497),(1213,711652309847171095),(1216,8121122872),(1225,30790016974870),(1226,1441182120080048145),(1227,10551947485560669921311),(1231,1288079525166702606),(1234,15089999657227509891106),(1236,1396182408629731366),(1238,1441220604195176496),(1239,14020088512500382261301),(1244,1139543212648366288),(1246,1139547609016713330),(1247,1139543212648317130),(1253,75264524642054433703157792),(1254,4026925088),(1255,1040455772629491847),(1258,3416379),(1259,34759827362673827502284825),(1262,420),(1265,3383607),(1269,2810167),(1273,1058466873409659027),(1275,9187527987483609186358),(1276,819742001720664094),(1277,3416445),(1280,4612231017211802509372),(1283,1121530463808970936),(1284,1085494517078286505),(1285,127008760971369),(1288,1139531664151781490),(1289,9335174019114646044786),(1290,68722698223645),(1291,8043600154838469697559),(1292,563012083009732650),(1293,4026990623),(1295,8633787858466026315806),(1298,1139514620849135674),(1299,132505111175335),(1304,1441220604195176480),(1306,9298240006267967348906),(1309,792729751214448679),(1311,193521630044177),(1317,113812741693455),(1318,159),(1324,9298275992726473170974),(1329,13892706439),(1332,132505379938511),(1336,1058466322848465038),(1338,1135007167762841632),(1340,1139543212648317098),(1341,8043618185727237677083),(1342,4026990624),(1345,1139544862318485724),(1347,206716307046455),(1357,11585073225236054728730),(1360,13355960682153647882282),(1361,111829881506892948957519927),(1368,1139547610761879752),(1369,131951999451169),(1370,1058466323049865370),(1371,14020088508102268911676),(1372,8117414156033902870561),(1374,1017933926604423282),(1376,708177872841491411418101317646),(1378,1810632),(1379,1810641),(1386,1116992773749678110),(1387,10604445729),(1388,9335173996571838972018),(1389,1116994974383554617),(1390,183),(1391,9298140900131283918875),(1395,10604478497),(1396,113260301500449),(1399,117661570228358),(1400,3758489632),(1401,126454441230369),(1406,1058466322915647686),(1408,203417369329699),(1410,8634067138824910782578),(1412,9187564043226314358990),(1416,68727597850680),(1417,1810647),(1420,68725584314442),(1425,1441220603993653277),(1427,119857371365409),(1429,8389353504),(1430,128653464518689),(1432,424),(1433,68723436552224),(1434,11437526317883373985814),(1435,1080983771161509969),(1438,1139543212648112304),(1443,1441184320109928477),(1446,1657386792527913033),(1447,9298280541963685626063),(1450,17594266632214),(1451,981868287690743863),(1453,174),(1459,1139543212648104124),(1461,1072108970797892674968132771862),(1463,409860003831472150),(1464,8388870173),(1468,32989308600346),(1469,7583948832),(1470,1139547609687761010),(1471,11806479223651947700256),(1473,120410684850290),(1474,360305564456271886),(1482,1139547610761887858),(1483,16711868616),(1488,1950076232918024206),(1494,15772377295),(1496,76473745654671269923790993),(1498,1139544862251368668),(1499,1932107468168159302),(1501,9335137963375833579550),(1502,16174686377),(1503,16174686353),(1504,1121528812595175600),(1505,1540287703248683087),(1508,1139544860841803964),(1509,76473561187221736735260878),(1511,369),(1513,130300517253179),(1514,9298280541963685781712),(1524,199018785882147),(1528,1085497266461343889),(1531,1810464),(1532,9298240006267967594703),(1533,563013732679901244),(1534,2312442301262406305528384630046738),(1535,193521630437408),(1538,9335137998015014060238),(1541,7870515857365382719099762496520224),(1543,62126433763345),(1546,56630687948822),(1548,8855419042361449373723),(1550,13651153631026661310514),(1551,517946396431958042),(1555,6368939089060312379133258705018920),(1556,8855148803290573307934),(1561,1121523315976626377),(1571,139103053611165),(1572,563012082002780192),(1574,450647957179610338971116322833),(1575,1630431714076123171),(1580,960749673774033640112840310822),(1582,32989040082969),(1584,132506990485703),(1587,2039961),(1588,9335174029561348972744),(1590,96723363565939879458504734),(1598,981886983817609248),(1599,1080977172749303840),(1602,121510733349021),(1603,2040023),(1609,1441220604195110944),(1617,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176461830100cd 0x20c3b78b2b1141 0x19ec02386b700ba 0x259c4ee86ef0cfe) (w 0x11e00d8add12de 0x17629e853b0c9d 0x264c4b680c50655 0x215c322850302d6)) (q (w 0x92445980ed1132 0x25ac1cf853104ba 0x12f400d800901ae 0x2b7456d800f008e) (w 0x2cd45fe40678262 0x264c33d8343018a 0x1adc08289dd14fa 0x22e4007801b00ce))) (q (q (w 0x2445d88c310ae 0x19e56e8adb1132 0x2b7444c852b16aa 0x22604486b68107) (w 0x2b7444c80670106 0x454087875680cf 0x22d409883e912d6 0x3345bf82850a62)) (q (w 0xcd453e803301ae 0x1ada041c96f0dde 0x29f4101808303da 0x6c56e8067066a) (w 0x29e00780470012 0x110419383b30929 0x137c0bf84d902c6 0x214c28e87af0f6e)))) (q (q (q (w 0x4c409f80a716fe 0x1e1c33f874d0dde 0x25bc3d9805d12ce 0x29f410180830d6e) (w 0x11c56e8067066a 0x11e004800f0036 0x2d5417a80c10829 0xfc142896116f2)) (q (w 0x81c3d9805d008e 0xcd4599896f14fa 0x3c00d8add00ce 0x6e3108a82801f) (w 0x1fba01fc27917e1 0x1b24023c13100f2 0xdc3c140678ede 0x34a01bc4e50a16))) (q (q (w 0x3a041cc1515ba 0xf1c5b3400f834e 0x1c3413289cd065a 0x143c1c240a79372) (w 0xb2402c40ad878e 0x281c09c8c6701c6 0x2734172832d068a 0x93c1e2826515e2)) (q (w 0x15c40bc80a7015a 0x2efc1e24059801e 0x3c25282f6816b 0x1643da80b48183) (w 0x321c0074059801e 0x289c12d827e8187 0x2b4062c24f078a 0x3c02c8535031a))))) (q (q (q (q (w 0x30400780b50193 0x16429a80c91612 0x2b141a44059801e 0xf1406282150222) (w 0x2d62b88953049e 0xe845ea40ad815a 0x95a060c00f015a 0xe8405680c10a1e)) (q (w 0x190a060c00f00b2 0x99426b861f096e 0x15c412783c505e6 0x316060800f00b2) (w 0x44190800b15dd 0x190c37e89bd0422 0x2b74183400b8ae2 0x11f4321800b02c2))) (q (q (w 0xbdc30e84a5090a 0x1641d080c1018a 0x46a005c00f0ae2 0x3064472886f121e) (w 0xf9c4404011966e 0x9463f8b370022 0x984082819a8023 0x2b7400840598d6e)) (q (w 0x46005800f095a 0x162060c10504c1 0x2f3c0eb40118022 0x4600887ae80b3) (w 0x44a062c26d06dd 0x24b445f88a9066a 0x14b446240c99832 0x16ac45940cf916e)))) (q (q (q (w 0x2e605c80d481a3 0x12b419689430ff1 0x10940448b1300ea 0x2cdc06881430172) (w 0x22656e87af0972 0x344020842501b5 0xbac0624041966e 0x7540e88c0a8173)) (q (w 0xc2c14081f30ee2 0x2140ef40c5827a 0x3141d08244810b 0x27ec0ac80b9010a) (w 0x1be4356873b0cfa 0x1d643a687530e9e 0x22fc44c84e50a3e 0x22e442b88c51166))) (q (q (w 0x12b440540c58a7e 0x3462968b6f01ea 0x34435b81050121 0x23ac296887b122a) (w 0x31453a852d125a 0x10604480410c6a 0x3c31a83a10985 0x22dc48188fd10c6)) (q (w 0x4404480411212 0x2e56e800f0016 0x36411e82230ef5 0x1ddc21481590b12) (w 0x1aac3a6867f058a 0x22f44b7896707aa 0x272008c8b30ab2 0x1ddc03185450032)))))) (q (q (q (q (q (w 0x277435585270eca 0x238446f885d11c6 0x13a020c00f0c6a 0x99451d40898a4e) (w 0x10341a7893105a6 0x245443d8b5b0516 0x1e459588af11d6 0x277433d80690286)) (q (w 0x2422062c6670d02 0x31447e88a10332 0x14cc2c28c0503b2 0x22a418b82fe818b) (w 0x3460628b7b001e 0xcbc198804d00d9 0x2e454d8c1f01f6 0x237c472885d113a))) (q (q (w 0x1a40a1801d01a2 0x1a044b786ef16de 0x31fc08c80c50cce 0x1b656e800b018a) (w 0x226464383d30d6d 0x137c2d98b94818b 0x265c595895b115e 0x356476844281a3)) (q (w 0x1adc4b3867f01a2 0x103c3fc40d1990e 0x22745b783e7020a 0x2c06280d111ba) (w 0x1b6036800f15ba 0x1adc5b781050161 0x1b408c8c7f190e 0x42036cadd001e)))) (q (q (q (w 0x462e088b70046 0x1e7c12085370559 0xa2c54d8035065e 0x1040128159189e) (w 0x18d40a18b6f1656 0x277418689670cfe 0x1aac3bb86670d02 0x10600885c1001e)) (q (w 0x12b407d84550ff9 0x346450849108a2 0x34435b844d00bd 0x17d401a84750e5a) (w 0x149c1ec803910e6 0x2284480834f0516 0x23fc43188fd11ba 0xc3433d80110082))) (q (q (w 0x3c355877713ba 0x105c02c80ca8023 0x946278a9b0662 0x740a186670d02) (w 0x2a6a01ac06916de 0x227447180b90112 0x238446f88e510ba 0x18d40a18b2b006a)) (q (w 0x199c340896f0dde 0x1ddc0088c7f0232 0x2b74005800f0d56 0xe34125401180da) (w 0x259c3c38c870d6e 0xd645d88b31132 0x23ac48a887b0559 0x17fc5b78b2b115e))))) (q (q (q (q (w 0xd601a85311626 0x259c33f821b0955 0x14c401a86b71656 0x321c06a86b6806b) (w 0x1b4008803511ba 0x2e56e800b001e 0x15c405385351611 0x99417281928023)) (q (w 0x3a01acc931462 0x161424d4039818a 0x22bc48a887b11d6 0x1a0458480350a6a) (w 0x199c00886ef0cf6 0x30c35b896f13ba 0x15ba008c00f0072 0x1fd201ac5b31762))) (q (q (w 0x125c0124039895a 0x5e402988e08083 0x4464386b70082 0x249a008c00f15ba) (w 0x1ada020c90d0332 0x1adc012810508ce 0x21ea029cadd0186 0x70c0e3886b1432)) (q (w 0x2ccc05c808080b3 0x1f6c5c140699892 0xd8408e80ad0056 0x1f6c3e183068057) (w 0x1432036c57104f2 0x1b4091889d0a22 0x2b740bc83610056 0x1adc00780530016)))) (q (q (q (w 0xb945a3402b8186 0x20627d8a13102a 0x1adc01581230161 0xae56e800b0186) (w 0x17f435c846903b5 0x20601988990102 0x12f4040846f115d 0x1bbc01986b71146)) (q (w 0x3054069853112de 0x227401986b7071a 0x70423f4081914a 0x119450b40898402) (w 0x22416c40a7895a 0x22614588910276 0x2b64b68a4b0f5d 0x285c5d040b18532))) (q (q (w 0x2e1429081430eb2 0x31627d8ae68187 0xdd2065c2e50dd1 0x17c55b845109de) (w 0x17d4038831308ea 0xa2c293815110e6 0x2774186867b0f66 0x4ec09f86ab0eee)) (q (w 0x2d340a188fd10c6 0x3464b787850b42 0x29c3d388f312b5 0x86429e82b90ce2) (w 0x149c11c82210be2 0x1d94089828b183e 0x2d5407a89dd061a 0x13411c8176814f))))))) (q (q (q (q (q (q (w 0x44c60f80fb0386 0x2cac48f401d803a 0x71c289404d91fe 0xe1407283ae81a7) (w 0x22ca06ac49d14e2 0x35c45b88570a36 0x14c444c81050d6e 0x1ae099806a81b3)) (q (w 0x24c23485330869 0xf8c55a87ef0116 0x56c4f940938132 0x29c457e808b083e) (w 0x16cc6308afc8117 0x211a06dc19701e6 0x17f2070c83b16f6 0x6ea071c6b9099e))) (q (q (w 0x20dc4218a1f14b2 0x3b62cf859a81cb 0x2d6a077ca0916b5 0x204c5ad40f396d6) (w 0x3de1158b5a81eb 0x2d6a07ec44b16b5 0x273c5ad4103874a 0x4362478b5a8217)) (q (w 0x2d6a087c35716b5 0x16c5ad406d80da 0xfe01f8b5a80b7 0x20f2013c02716b5) (w 0x131c42641118712 0x3208ac841105e 0xa2c60e400d90da 0x45e29f81170a52)))) (q (q (q (w 0x1c40d58a5903c1 0x45c2d089af03aa 0x1ecc18682e30ebe 0x27743bc85670ad2) (w 0x1da459880e912de 0x2104417853f1076 0x3a6425884d108e 0xb2c56a803b108d)) (q (w 0x45e007884b1086 0x794198814703a9 0xc6418f82ab03ce 0x278c371834b0826) (w 0x6f440686ef0092 0xfc41f8483007a 0x16cc420882f01b6 0x25c03b403d8516))) (q (q (w 0x307c3778131037a 0x87401e8c0512de 0x14cc4df8597079e 0x2b54421884b106e) (w 0x45c2d982cb001e 0x138c3c78170807b 0x6c2d98ae70906 0x25bc37781bd017e)) (q (w 0x3c4258117007a 0xcd408a8a7c8037 0x13f201ec837109a 0xbc376403f801e) (w 0x2b9c24184370126 0xbe0078099007e 0x183c2b183f90549 0x17e407882090486))))) (q (q (q (q (w 0x1d2c19a83690a0a 0x212c2c2802f107e 0x20dc4268ad51086 0x1772017c00f108e) (w 0x4a420f851917a6 0x2f0c2ae898108ea 0x1e1c0888265150e 0x259c53e83690f46)) (q (w 0x211c017883b12de 0x6c4268335007a 0x20dc425884315aa 0x6e526800f0596) (w 0x15745418ac71371 0xbe4c080f10c0a 0x23a01ec01d0309 0x1dbc36486e903ce))) (q (q (w 0x20dc45d88bf0812 0x70433386e10d5a 0x2244633897a807f 0x199c3708073007e) (w 0x1fbc130403f87fa 0x1b24082813100f2 0x1ab441b80498ede 0x1de16580450cce)) (q (w 0x12616580490089 0xfcc2a081f10b1d 0x14842e785cd083e 0x1e6c3c082410b5e) (w 0x273419886b30cf2 0x210c423848707f6 0xa2c024882f1082 0xfc17582e700ee)))) (q (q (q (w 0x16141658c87008a 0x1e444ea86450c6a 0x25bc3c2874d0d56 0x259c3c386670d5a) (w 0x2fdc03a403f8036 0x2b2047ca7d065a 0x24e0828789070e 0x24c04bcc670fd5)) (q (w 0x321c022808f05da 0xfe00d82cb007e 0x20ea047c053106d 0xf4c07040ad96f6) (w 0xb2c01f8c87008a 0xcb403a403f8036 0x319c56b40db89be 0x293400d803f022b))) (q (q (w 0x14f429b85f0807f 0xb9410687f0822f 0x466088895318ce 0x46e0d88c670fe1) (w 0x21a08fca4d106d 0xf743b7801f0382 0x11c41ac40878d92 0x9c1f980cf017a)) (q (w 0x102440b833f0faa 0x215c5918a1b15e2 0x25bc37788c51172 0x9c1768038804f) (w 0xfc41b805300ee 0x9e52688bf0036 0x40433881810079 0x2bc43d0823f065e)))))) (q (q (q (q (q (w 0x45c33386ad1436 0xe614589dd061a 0xbb440584ad0091 0x24b402980b90072) (w 0x45c0cc884d10f6 0x277437786ad061a 0x6c2c2896f0cce 0x2934013828b007e)) (q (w 0x82410e80ec804f 0x50c3a586311632 0x44459384490212 0x2ae201ec28b072e) (w 0x167c12a820909be 0x8740988597146a 0xe5c19a86310226 0x14cc01f80df0516))) (q (q (w 0x2d52013ca4d004e 0x21345608adf003a 0x1ab418681170332 0x76145866713ba) (w 0x2314081815712b5 0x19c022404987c6 0xb2c024c04900ef 0x8c01f89670cfe)) (q (w 0x20dc63f803f118a 0x554081887c817b 0x33441680770132 0x199c35682cb109a) (w 0xa14023896c80ef 0x84c0fa808a808f 0xb3416780471086 0x17410382e7184e)))) (q (q (q (w 0x1dc19a8b331462 0x1bbc2c28bf90a4a 0x199c340896f0f66 0x112023c9dd0eca) (w 0x12ac045c3e70792 0xb2c01f884d1212 0x151a067c6670d5a 0xd542e280218042)) (q (w 0x30644b18c0f0c2a 0x1d944b682850096 0xcd402e8b3313ba 0x1bbc51882e70f66) (w 0x134442340ed92de 0xb34167828901da 0x81c1738c27038a 0xcd45998a3100ba))) (q (q (w 0x16141fe8047019e 0x2f4013803f0c6a 0x1a044b787b30dde 0x23aa023c01b0cce) (w 0x2382067c92d16f6 0x2441aa85c50042 0x27743b2826f0c2a 0xb9c3d9805d1666)) (q (w 0x28c4142813f12da 0x8619a896f0dde 0x21401880d310bd 0x4fc010891911ca) (w 0x27743b286ad050a 0xa2416782cd038a 0x199c34082e7184e 0x1bbc5188b33040e))))) (q (q (q (q (w 0xcd44b787b300ba 0x211c5ff883a8043 0x161406780210063 0x18d4023896f0e9a) (w 0x2f4013801b007e 0x45400d4021949a 0x122010ca4d0042 0x843ba86670d5a)) (q (w 0x231401188370596 0x9e52680210eea 0x1dc087808b1211 0x1dd433386ad109a) (w 0x1faa01fc2cb0042 0x129425780450126 0x111c59982651782 0xb2c00d8021007e))) (q (q (w 0x2f02013ca4d004e 0x354447825f0706 0xda01fca4d0a96 0x120a01bc65100f2) (w 0x1260328047949a 0x9a01ec03d01bd 0x20da013c0210092 0x18a410240118022)) (q (w 0xc645de8247065a 0x29e4558821d167a 0x125c42640498b66 0x321c022819911d6) (w 0x1a0418681170092 0x1614165866713ba 0x6c008828b0a66 0x24d2024c021004e)))) (q (q (q (w 0x167c1e782090a32 0x18c410e85970b3a 0xd44b383970e3a 0x2ba41c6828b177e) (w 0x44457980df0906 0x9c010801b0092 0x7400840358a66 0x14cc01a8c050b0a)) (q (w 0x301401e80270042 0x14cc0138021006a 0x20c022401d949a 0x22ec4598837190e) (w 0x319c3fc4035949a 0x47401388eb088e 0x6a01ec01b0042 0x89c405404998ce))) (q (q (w 0x12fc4bb40779666 0x1bbc426880b05da 0xb3462c408392de 0x4fc09d818101a6) (w 0xb9c1428085184e 0x1fb43ff87eb05d6 0x111c19a8a311002 0x161402480770106)) (q (w 0x25bc37785c10c6a 0x1d9433386810d5a 0x9c01a803d13ba 0x8452682cb023a) (w 0x7f200ec01d0036 0x20fa01ac0130016 0xd4005884d1656 0x845268027003a)))))))) (q (q (q (q (q (q (q (w 0x1c34e401d8036 0x83c07f81070292 0x199c340899312c2 0x293408a801c800f) (w 0x293424f401b8036 0x76165801b0052 0xcbc0ff81c10a01 0x29f457884130662)) (q (w 0xc3408b86670dc2 0x83a010c28b13ba 0x1af413d86af0662 0x15a4305807303d6) (w 0x2754370810701fe 0x199c4c980f11302 0x14fc013c28b0d56 0x212c4fc801d0222))) (q (q (w 0x20bc41b88470596 0x293400d80291082 0xbc588884c803b 0xa4165884b13f2) (w 0x76526801d0036 0x6c0148a4d0539 0x27ac16b401d803a 0x14c33f80668053)) (q (w 0x321c022802f8e66 0x20da01ac2cb003a 0x14fc01a803d8042 0x321c00e40358036) (w 0xb2c06080448093 0xd401e80498092 0x25a01ac01b0a7e 0x746438045005e)))) (q (q (q (w 0x12404b402f8596 0x7401a82ed005e 0xd663387f4805f 0x72017ca4d005d) (w 0x11200ec02f0236 0x37c047402f990e 0x12652680de807b 0x7e2033c4e51395)) (q (w 0x2941c2407382e6 0xf6c08580f7058e 0xe8203bc2970a5e 0x127a00dc01b003a) (w 0x15200ec2cb001e 0x2fdc03f40558706 0x2164ee830d143e 0x1c9c0df80690eb5))) (q (q (w 0x1e14377887d0e1e 0x321c00e406992de 0x3cc17386c28117 0xb142c4821d0b46) (w 0x4c402580a9079e 0x414364876f00f2 0x22f445f88370172 0x25bc37788b90ab2)) (q (w 0x1aac3bb86670d5a 0xb2c04580450036 0x15e53180568097 0xb9420d839d0e25) (w 0x11436486e900f2 0x21442140918596 0xe141e380570122 0x199c37086ad00aa))))) (q (q (q (q (w 0xa2c045801d0036 0x87c55040558096 0x19ac1a68089079e 0xf7403c813f003e) (w 0x1ab408286c90ede 0x1aac3bb86670dc2 0xa2c08b82cb008a 0xd0202bc9dd061a)) (q (w 0x31243068071169a 0x287c090884d0e92 0x2e402b80859086 0x1a402180590082) (w 0x1ddc4b787850dde 0xa2c08b80990d56 0x902021c9dd061a 0x1e641a6852700e2))) (q (q (w 0x60409f808905ce 0x414364876f0dd2 0x1ddc33386e10d5a 0xc3414581170d56) (w 0x2e4042806993ba 0x25bc3c286ef00b2 0xa2c08b86ab0eee 0x21602089dd061a)) (q (w 0xaec31883eb00d1 0x21bc48c892d108e 0x25bc3778041010a 0x24614586670dc2) (w 0x15404880170085 0xb2c04580450096 0x10e00e86350036 0x10e021805301c1)))) (q (q (q (w 0x12b43fa82ed0009 0x22dc4b388b910ae 0x1142248324800b 0x259c3c382cb000a) (w 0x10c00e8837116e 0x24040a1840c800b 0xa2c08b886b0072 0x2d5a025c9dd061a)) (q (w 0x27453e8143095a 0x45c31a8527009e 0x19144ee830d0516 0x1564b786ef0172) (w 0x39c07d81010359 0x258c4a3899f183e 0x199c356805511fe 0x2774186828b022e))) (q (q (w 0x25bc37780b90096 0x131460f40558036 0x70c5808be910c6 0x1bbc05c804b00aa) (w 0x1ddc4ee830d12de 0x44a025c01b0d56 0xaec60c806306c6 0x1ddc43789191242)) (q (w 0xc3414581170d56 0x12a02ac01b13ba 0x18d4322805507fa 0x70403489008097) (w 0x1b241ee864d003e 0x15405c804b008a 0x1ab44b786ef0596 0x18d400d86670dc2)))))) (q (q (q (q (q (w 0xbb43f5404b8c8a 0x23bc02284ad06ee 0x12c423883f105e 0x45c021801d0596) (w 0x277418680050516 0x34456f404b8036 0x6c02c82cb014e 0x5c042404d809a)) (q (w 0x2e4026804500ae 0xb2c02080c900b2 0x18d400d896f0dde 0x12c0028043003a) (w 0x10c002804b0942 0x1400580e0800b 0x4fc1dd40058086 0x4141ee81c100be))) (q (q (w 0xa2c08886670dc2 0xacc1b38006802f 0x5c423882f066a 0x1ddc30380710c1a) (w 0x45c2f88aa30d56 0xc3429385f5089a 0x10e088828b13ba 0x10c1cb80c500fd)) (q (w 0xa2c0b58aa3164e 0x2bcc0248ae70a4e 0xc340028111165a 0x16526801b13ba) (w 0x84a021c0870089 0xea025c84d066a 0x2934072403b85de 0x1364ee830d001e)))) (q (q (q (w 0x1dbc09f801f0111 0x7e1ee81050d92 0x1560028009023d 0x14d402bcc33172d) (w 0x15400280698036 0x28463488b680ff 0x20dc047810507b6 0x114002801b0a6a)) (q (w 0x15403f8a4d0596 0x245268ad480ab 0x1fe29f80210596 0x1a6002805500d2) (w 0x1a4022801f012d 0x199c37086ad0596 0x1fc29f802105da 0x156526800500aa))) (q (q (w 0x2b544178027108d 0x14fc16580090efa 0xa2c08b8111000a 0x277418680550092) (w 0x2652680550236 0x9e02281050161 0xb2c01e83db172e 0x20dc007801b0a6a)) (q (w 0xac002403d800a 0xc64b7874d0062 0x1fac1f984af04a1 0x11400f804b00ab) (w 0x14d4165803100ae 0x1b84356896f0dde 0xbb4004801b0cce 0xf403f853f0042))))) (q (q (q (q (w 0x2aa002ca4d000a 0x6c0cf8ab31402 0x141cb8049066a 0x12f426440318012) (w 0xacc1b386e9000e 0x1b840888bfb0c1a 0x277418681170cce 0x70c19a8ae702d6)) (q (w 0x2acc14583970c62 0x6c0cf80310c6a 0x293400280490012 0x26007811e800b) (w 0x1ae407182bf0ff5 0xc6002801b0596 0x11201ecc5d0069 0x1d46438a130196))) (q (q (w 0xc361404b8596 0x8d41578bfd0b16 0x1c6c2dd804b0b3e 0x22e442b803d065a) (w 0x1ddc33386e1117a 0x25bc37780b90d56 0x2401885250c36 0x47c002801b117e)) (q (w 0x256c23c83728007 0x215c004863503ee 0x25bc37780b91172 0x22fc00188c5000a) (w 0xe024801b117a 0xf662385770231 0x2934421803b1095 0x2934423403b801e)))) (q (q (q (w 0xee01d800f0097 0x2ed200eca4d0039 0x15e1f987e3188e 0x2ed2034c9810c0a) (w 0x2ba43b4807589be 0x2b544c0860500d2 0xb2c57384830efa 0x6c00e803b149a)) (q (w 0x1a6007804b001e 0xb2c017c0dd005d 0x28fc00a407f8006 0x1efc2bc835306a2) (w 0x1d3403f82e512a6 0xc4298800512de 0x14c430d80570036 0x56002801b0062))) (q (q (w 0xbb43f484ad004d 0xc16580cd00fe 0x21600d80310a62 0xc4298802b002a) (w 0x30a200ac0690036 0x152043c4dd01b6 0x186c02b880d013e 0x2b4526896f0dde)) (q (w 0xc00a8a4d010e 0x1400d80310a62 0xd44075401580d2 0xb94168895306a6) (w 0x14165807f010a 0x211c00d80310a62 0x5452688470056 0x1a400d80310a62))))))) (q (q (q (q (q (q (w 0xd4c1a8800c802b 0x364a987bf0a9a 0xc0c56c803d16f9 0x2b5c02b8305001a) (w 0x541c48ae70906 0x14c4002861b149a 0x3600d80690062 0x16a00aca4d1099)) (q (w 0x120c19a817b02ea 0x199c34083970992 0x145431e8605149a 0x1844b787a3033e) (w 0xec05580590596 0xc006800f003a 0x2aca018c01b000a 0x74018803d949a))) (q (q (w 0xc452680e88063 0x3c00680030076 0x20c256801d803a 0xc6006800302f2) (w 0x11408280b70955 0x199c35682cb0062 0x560068015001a 0x16430a85c70f5d)) (q (w 0x1ecc02e8b330c6a 0x3062018c33512de 0xcd453e82850246 0x12b4022804b0006) (w 0xb9c01888050596 0x1400e833514fa 0x340018015088e 0x29341cb40158036)))) (q (q (q (w 0x185414180068063 0x1464272809506ce 0x69c02c85a1028a 0x1ecc19a805d035e) (w 0xc401e811112de 0x7431a8015033e 0xc002801b001a 0x2f2a002c14d0007)) (q (w 0x23bc5df855d12d2 0x44424180bf150e 0x149c2fa8441000a 0x211409088430c0a) (w 0x25bc3d182cb15aa 0x6c00189dd061a 0x24145800f1096 0x14d45058a86800b))) (q (q (w 0x26a40f1896f0f46 0x212c00d86670dc2 0x24002828b001e 0x115c4254005949a) (w 0x293400782cb15aa 0x2bcc1c380ee8013 0x2c14593862b080a 0x15742f0841f05ee)) (q (w 0x284457486a301e2 0x120c05f8bbf00ca 0x44456a884b15ce 0xb2c0048a4d033e) (w 0xc00780130036 0x18a432f4005800a 0x137c23d8665144a 0x4c3d7895b083e))))) (q (q (q (q (w 0x9a004c003000a 0xb2c41b802b190e 0x112006ca4d000a 0x6a46438219016e) (w 0x1ac1f8842d09da 0x1f5463e87af12b6 0xb2c2ac808f00ca 0x6c45e88b910ae)) (q (w 0x1ab400488170006 0x1435587770cce 0x321c5094009906e 0x1ae407182bd0586) (w 0x545268008802b 0x1400d82cb0a62 0x5945784009801a 0x31c0a4400d8f5e))) (q (q (w 0x9e52681fc803b 0x7040f280630071 0x199c37084130042 0xa2c08b86ab0eee) (w 0x10a018c9dd061a 0x200c4e68331095a 0x1b8435682cb090e 0xa2c08b86670d02)) (q (w 0xbb417389dd061a 0x4c5dd803105d6 0x191400286350012 0xe600d80030b82) (w 0x13c01dc1dd015d 0x1d9433386810a4e 0x2774186828b022e 0x7c0b4403d85d6)))) (q (q (q (w 0x1b8435682cb1002 0x2eec01882ed0cce 0x1431a80090026 0x7e00185c10c8a) (w 0x7043cd870902d9 0x7c293803d0482 0xc417382eb0072 0x4c32285c11776)) (q (w 0x277418687650c6a 0x2414580050006 0x149c00c803a803f 0x1ddc3b286670d02) (w 0xc3414581170d56 0x7a00cc2eb13ba 0xb2c2988015149a 0x281a00fc0050036))) (q (q (w 0x78c314841305ca 0x14d407a855309ae 0x2eea01cc5710026 0x254c52682e5005e) (w 0xb2c00f85710072 0x1b8431a80130036 0x1400180090cce 0x3e401488488013)) (q (w 0x2edc3fe401f8fea 0x7c01c89d70dbe 0xc0c5e48c87008a 0x26c50383c105ca) (w 0x78c1c384d70c52 0x14d42a9855101fa 0x15c4009801b0596 0x2200fc003000a)))))) (q (q (q (q (q (w 0x1ba401340298092 0x199c37080030026 0xa2c0048111000a 0x6457940138052) (w 0xd9418c8a4d0386 0x1a04014828b0026 0x191400185c10cce 0x6c0cf80050c6a)) (q (w 0x284c16140138012 0x4c35c80e3057a 0x1400d82cb0a62 0x7c009c0090712) (w 0x2400985710232 0x134002c003000a 0x1ec02840098036 0x264a009c6670d5a))) (q (q (w 0x79c0ae8219051a 0x754338877302da 0xdac19f8343134a 0x27743b2896f0dde) (w 0x17c1338a14803f 0x1b24226843d0296 0x12b402286e5020a 0x1ab416585f10bea)) (q (w 0x277418686670dc2 0x10f425440278026 0xb3c166818702da 0xbb43fa8027051a) (w 0x1f544ca8013003e 0x170441b801100ca 0x199c356896f0dde 0x2431a89dd0eca)))) (q (q (q (w 0x22f445c88570006 0x231445d801b0ab2 0x2132008ca4d000a 0x25bc3778a310062) (w 0x21ec00c891e8027 0x2dc400e85f48033 0x4b44218a1f1656 0x75433882710d3e)) (q (w 0x44c10781c3046e 0x6419a8b330c62 0x10400982e705d6 0x199c34086ad0b82) (w 0xc3414581170c6a 0xc0088a4d13ba 0x26004801b000a 0x1a7c0a440118092))) (q (q (w 0x1c11481130b7e 0xf641c68335002e 0x17d4574844d0552 0x5ac03280710be2) (w 0x2b9c24185270dca 0xc526839715e6 0x1d94004819f0222 0x1aac3bb89dd061a)) (q (w 0x44145801b000a 0x11406b8022800f 0x1b8429882cb0dd2 0x231400d80070cce) (w 0x3ec3394009800a 0x25bc377899500fa 0x79406c82d68023 0x443ea827100ca))))) (q (q (q (q (w 0x2bc419f83430012 0x1c2e082cb06d6 0x199c370896f0dde 0x22ec45c88570036) (w 0x260018005118a 0x167c3cd85d30ca5 0x99413385df0d66 0x18d44b787b3139a)) (q (w 0x2417680348023 0x13e2004c11f001e 0x4e00282cb001e 0x4c0028c670105) (w 0x29a400840178012 0x1fb43e48b57157a 0x1ecc02e806518ce 0x4617582e712de))) (q (q (w 0x35c04684670089 0x14c416580110016 0x4c422380070006 0x28c419a82850286) (w 0x2400d896f0dde 0x460048013002e 0x444268447012d 0x293400480050026)) (q (w 0x822008c0490013 0x9c409485a70a32 0x82c4c086110c1e 0x28c54389ad15d2) (w 0x2b54417884100ca 0x120c1cb8af30efa 0x1e8c37785c10596 0x29340cf811112de)))) (q (q (q (w 0x2400d80050006 0x16f2008c011001e 0x120c235802d0d42 0x1e405985bc802f) (w 0xf5420f812b0bbe 0x2ba400b8b270c56 0x120c5798065177e 0x67c08881950a62)) (q (w 0x140038003149a 0x1e00880090036 0x29340078013106d 0x9c411a838e8013) (w 0x1574105863d0c22 0x1e8c2e081b3150e 0x2134636826512de 0x2b54425882f1082))) (q (q (w 0x25bc377800f0596 0x2400d80050006 0x4340364009949a 0x340014011808e) (w 0xdca006c009000e 0x256c4e687d5085a 0x64c1328bbf0f5e 0x231400682e505d6)) (q (w 0xc00288571172 0x64a009c0070012 0x4c01082e50c2e 0x6c29a818d0a7e) (w 0x4e00480070006 0x2934584810d0905 0x6c29a80130712 0x4e0018009000e))))))))) (q (q (q (q (w 0xb945038ca302e5 0x24002801b001a 0x3600980070006 0x4c00683890021) (w 0xc00380050596 0x1bc43a40038012 0x73c0e4818c800b 0x2646518c850e5e)) (q (w 0x20d2002c571000a 0x26001800795ba 0x46526800d801e 0x22bc45084e51891) (w 0x4e00188991152 0x2b7400bc0030049 0x228463384ba8033 0x14c444c8c8701aa))) (q (q (w 0x440018019002a 0x319c5d680c28037 0x1e41f987d3085e 0x6400a85310036) (w 0x20d445488990022 0xcc06a401b8006 0xc00d80190026 0x6400886350966)) (q (w 0x4e001801b115e 0x22bc00983f309e9 0x226445488350036 0x4e5268add0006) (w 0x1dc30d807512b5 0x6e00880130032 0x18d400d84b3115d 0x44009801900ee)))) (q (q (q (w 0xef2008cadd0006 0xef400840138006 0x186401b40118006 0x321c01f88a118ce) (w 0x1dd44578899002e 0xc0088835001e 0xf6c0394019949a 0x6400180250a5e)) (q (w 0x6400784b48033 0x2af45a740198006 0x22bc626813114f6 0x1943e98017002a) (w 0x229c44c8011001e 0x12d400c80030a62 0x186405d40158006 0x319c20f82e50fe6))) (q (q (w 0x214c44c80b512a6 0x17044fb80171146 0x3c643810d0a7e 0x540088003106a) (w 0x13cc00288148037 0x22bc03389cb1142 0x6444c80110036 0x20d40078017002a)) (q (w 0xef456e8a4d0006 0x14c04040058006 0x140018add0016 0xaa004c009001a) (w 0xc0038009000a 0x8a4d0026 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3934,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z972 18),Z1962,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z309,(R Z4018 u23 23),Z309,Z309⟩,Z1235,(R u98 Z2151 98),Z3339⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,Z1430,(R (R Z2377 u102 102) u112 112),Z3635⟩,⟨(R Z745 u31 31),(R u34 (R Z1729 u2 2) 34),(R Z2697 u114 114),Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3953,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R u48 Z2013 48),Z2997⟩,⟨⟨Z347,Z4040,Z347,Z347⟩,Z1280,Z2211,Z3456⟩,⟨⟨Z558,Z4158,Z558,Z558⟩,(R u95 Z1474 95),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3689⟩,⟨(R u48 Z784 48),Z1781,Z2755,Z3854⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3973,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1088 18),Z2064,(R u108 Z3111 108)⟩,⟨⟨(R u1 Z420 1),Z4062,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),Z2283,Z3505⟩,⟨Z633,(R u32 Z1514 32),Z2597,Z3739⟩,⟨(R u18 (R u1 Z833 1) 18),(R u108 (R u98 Z1827 98) 108),Z2859,Z3883⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3996,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u95 Z1172 95),Z2100,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,(R u95 Z1384 95),(R u48 Z2330 48),Z3579⟩,⟨Z660,(R (R u95 Z1600 95) u96 96),Z2653,Z3774⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1877,(R (R Z2910 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3938,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),(R Z1983 u55 55),Z2968⟩,⟨⟨Z328,(R Z4024 u23 23),Z328,Z328⟩,Z1247,(R u108 (R u98 Z2158 98) 108),Z3385⟩,⟨⟨Z533,Z4132,Z533,Z533⟩,(R Z1442 u96 96),(R u63 (R u48 Z2390 48) 63),Z3642⟩,⟨(R Z750 u31 31),Z1751,(R (R Z2721 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1059,(R u48 Z2025 48),Z3004⟩,⟨⟨Z383,Z4046,Z383,Z383⟩,Z1287,(R u108 Z2257 108),Z3463⟩,⟨⟨(R Z588 u44 44),Z4162,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u95 Z1487 95),Z2511,Z3697⟩,⟨(R u32 Z789 32),Z1792,Z2767,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3978,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),Z2076,Z3195⟩,⟨⟨(R u1 Z426 1),Z4081,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3525⟩,⟨Z640,Z1532,(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z2878,Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1197 32),Z2109,Z3317⟩,⟨⟨Z498,Z4112,Z498,Z498⟩,Z1398,Z2339,Z3596⟩,⟨Z669,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2665,Z3791⟩,⟨(R Z938 u23 23),Z1898,Z2921,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z1991,Z2978⟩,⟨⟨Z335,(R Z4030 u23 23),Z335,Z335⟩,Z1256,Z2170,Z3422⟩,⟨⟨Z543,Z4147,Z543,Z543⟩,Z1453,(R u63 Z2398 63),Z3661⟩,⟨(R u95 Z767 95),Z1766,Z2732,Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3962,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1074,Z2034,(R Z3016 u114 114)⟩,⟨⟨Z401,Z4051,Z401,Z401⟩,(R u18 Z1297 18),(R u108 Z2269 108),Z3489⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,(R u32 Z1502 32),(R (R Z2537 u97 97) u114 114),Z3718⟩,⟨(R u48 (R u32 Z796 32) 48),Z1799,Z2779,Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3982 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),Z2086,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1349,Z2311,Z3560⟩,⟨Z648,Z1545,(R (R Z2641 u119 119) u123 123),Z3760⟩,⟨(R u18 Z890 18),Z1854,(R (R Z2884 u55 55) u64 64),(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z281,Z4010,Z281,Z281⟩,(R Z1205 u23 23),Z2117,Z3323⟩,⟨⟨Z516,Z4118,Z516,Z516⟩,Z1403,(R u48 Z2344 48),Z3615⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),Z2678,Z3799⟩,⟨Z961,(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3947,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z2991⟩,⟨⟨Z342,Z4034,Z342,Z342⟩,Z1268,(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,(R (R Z1469 u31 31) u61 61),(R u48 Z2450 48),Z3680⟩,⟨Z779,Z1777,(R (R Z2750 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨Z172,Z3967,Z172,Z172⟩,(R u18 Z1081 18),Z2056,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨Z406,Z4057,Z406,Z406⟩,(R u18 Z1306 18),(R (R u108 Z2274 108) u112 112),Z3496⟩,⟨Z628,Z1507,(R u34 (R u18 Z2557 18) 34),Z3724⟩,⟨Z814,(R u34 Z1812 34),Z2794,Z3878⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3986,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u95 Z1157 95),Z2093,Z3223⟩,⟨⟨(R u65 Z452 65),Z4101,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨Z653,(R u127 (R u95 Z1595 95) 127),(R (R Z2645 u119 119) u123 123),Z3764⟩,⟨(R u82 Z903 82),Z1868,(R (R Z2906 u119 119) u128 128),Z3906⟩⟩,⟨⟨⟨Z300,Z4014,Z300,Z300⟩,Z1218,(R u34 Z2135 34),Z3328⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,(R u32 Z1412 32),Z2362,Z3619⟩,⟨Z724,(R u34 Z1714 34),Z2682,Z3806⟩,⟨Z967,(R u34 Z1917 34),Z2947,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3935,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z973 18),Z1965,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z315,(R Z4020 u23 23),Z315,Z315⟩,Z1236,(R u98 Z2152 98),Z3341⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,Z1436,(R (R Z2381 u102 102) u112 112),Z3637⟩,⟨(R Z747 u31 31),(R u98 Z1736 98),(R Z2699 u114 114),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3955,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u23 23),(R u48 Z2016 48),Z2998⟩,⟨⟨Z353,Z4042,Z353,Z353⟩,Z1282,(R (R Z2222 u111 111) u123 123),Z3458⟩,⟨⟨Z559,Z4159,Z559,Z559⟩,(R u95 Z1476 95),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3690⟩,⟨(R u32 Z785 32),Z1789,Z2757,Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3975,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),Z2285,Z3517⟩,⟨Z634,(R u32 Z1515 32),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2871,Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3997,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),Z2102,(R Z3228 u125 125)⟩,⟨⟨Z489,Z4109,Z489,Z489⟩,(R Z1391 u123 123),(R u48 Z2331 48),Z3589⟩,⟨Z663,(R u32 Z1617 32),Z2655,Z3784⟩,⟨Z917,Z1892,(R Z2911 u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R Z1984 u55 55),Z2969⟩,⟨⟨Z330,(R Z4026 u23 23),Z330,Z330⟩,Z1248,(R u98 Z2160 98),Z3395⟩,⟨⟨Z536,Z4141,Z536,Z536⟩,(R Z1443 u96 96),(R u63 (R u48 Z2392 48) 63),Z3644⟩,⟨(R u95 Z753 95),Z1754,(R (R Z2722 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3959,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,(R u48 Z2028 48),Z3010⟩,⟨⟨Z386,Z4047,Z386,Z386⟩,Z1288,(R u108 Z2258 108),Z3465⟩,⟨⟨(R Z590 u44 44),Z4163,(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1498 u125 125),Z2512,Z3703⟩,⟨(R u48 Z790 48),(R Z1794 u97 97),Z2768,Z3863⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3979,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2077,Z3196⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R Z2300 u61 61),Z3546⟩,⟨Z643,Z1533,Z2623,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R u98 Z1839 98) 108),(R (R Z2880 u55 55) u64 64),Z3896⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4007,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1199 32),(R Z2112 u97 97),Z3318⟩,⟨⟨(R Z509 u66 66),Z4113,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1399 32),(R u48 Z2341 48),Z3602⟩,⟨Z671,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2670,Z3793⟩,⟨(R Z940 u23 23),(R (R Z1900 u97 97) u102 102),Z2922,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3943 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z1997,Z2981⟩,⟨⟨Z336,(R Z4031 u23 23),Z336,Z336⟩,Z1259,Z2185,Z3424⟩,⟨⟨Z545,Z4149,Z545,Z545⟩,Z1455,(R u63 Z2399 63),Z3663⟩,⟨(R Z772 u111 111),Z1768,Z2736,Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3963 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1075,Z2043,(R Z3017 u114 114)⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,(R u18 Z1299 18),(R (R u108 Z2270 108) u112 112),Z3491⟩,⟨⟨Z620,Z4167,Z620,Z620⟩,(R u32 Z1503 32),(R (R Z2538 u97 97) u114 114),Z3719⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1800 34),Z2781,Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3983,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),Z2088,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),Z2320,Z3561⟩,⟨Z650,Z1546,(R (R Z2642 u119 119) u123 123),Z3761⟩,⟨(R u18 Z891 18),Z1855,Z2897,Z3901⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,Z1212,(R u34 Z2122 34),Z3324⟩,⟨⟨Z517,Z4119,Z517,Z517⟩,Z1404,(R u48 Z2345 48),Z3616⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),Z2679,Z3800⟩,⟨Z962,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3949,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,(R (R Z2009 u111 111) u119 119),Z2992⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,Z1271,(R Z2196 u59 59),Z3445⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,(R (R Z1470 u31 31) u61 61),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3684⟩,⟨(R u32 Z780 32),Z1778,(R Z2751 u125 125),Z3847⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,(R u18 Z1082 18),(R (R Z2058 u102 102) u112 112),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4059,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1311,(R (R u108 Z2275 108) u112 112),Z3498⟩,⟨Z630,Z1509,(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1815 34),(R (R Z2802 u102 102) u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3989,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u95 Z1160 95),Z2094,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,(R u95 Z1368 95),(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z654,(R u127 (R u95 Z1597 95) 127),(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨(R u82 Z906 82),Z1872,(R (R Z2907 u119 119) u128 128),Z3907⟩⟩,⟨⟨⟨Z302,Z4015,Z302,Z302⟩,Z1224,(R u34 Z2137 34),Z3333⟩,⟨⟨Z524,Z4123,Z524,Z524⟩,(R u32 Z1413 32),Z2365,Z3620⟩,⟨Z725,(R u34 Z1719 34),Z2690,Z3810⟩,⟨Z969,(R u34 Z1922 34),Z2948,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3936,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z974 18),(R Z1979 u55 55),Z2965⟩,⟨⟨Z318,(R Z4022 u23 23),Z318,Z318⟩,Z1241,(R u108 (R u98 Z2154 98) 108),Z3372⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,Z1440,(R u63 (R u48 Z2385 48) 63),Z3639⟩,⟨(R Z748 u31 31),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2700,Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3956,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u23 23),(R u48 Z2019 48),Z3001⟩,⟨⟨Z362,Z4044,Z362,Z362⟩,Z1283,(R u108 Z2252 108),Z3460⟩,⟨⟨Z564,Z4160,Z564,Z564⟩,(R u95 Z1484 95),Z2488,Z3691⟩,⟨(R u48 Z786 48),Z1790,Z2761,Z3859⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3976,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z2067,Z3177⟩,⟨⟨(R u1 Z423 1),Z4064,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),Z2294,Z3521⟩,⟨Z637,(R u32 Z1516 32),(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2872,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,Z2103,(R Z3229 u128 128)⟩,⟨⟨Z491,Z4110,Z491,Z491⟩,Z1394,(R u48 Z2332 48),Z3591⟩,⟨Z664,(R u32 Z1618 32),Z2656,Z3787⟩,⟨Z926,Z1893,Z2912,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),Z1985,Z2972⟩,⟨⟨Z331,(R Z4028 u23 23),Z331,Z331⟩,Z1251,(R u98 Z2161 98),Z3412⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,(R Z1445 u96 96),(R u63 Z2394 63),Z3649⟩,⟨(R u95 Z758 95),Z1763,(R (R Z2724 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,(R u48 Z2029 48),(R Z3013 u114 114)⟩,⟨⟨Z388,Z4048,Z388,Z388⟩,(R u18 Z1290 18),(R u108 Z2259 108),Z3467⟩,⟨⟨(R u108 Z604 108),Z4164,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1500,Z2513,Z3706⟩,⟨(R u32 Z791 32),(R Z1795 u97 97),Z2776,Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3980,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),Z2080,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4087,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1343,(R Z2302 u61 61),Z3553⟩,⟨Z645,Z1535,Z2624,Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R u98 Z1840 98) 108),(R (R Z2881 u55 55) u64 64),Z3897⟩⟩,⟨⟨⟨Z275,Z4008,Z275,Z275⟩,(R u32 Z1200 32),(R Z2114 u97 97),Z3319⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R u32 Z1400 32),(R u48 Z2342 48),Z3613⟩,⟨Z695,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2671,Z3794⟩,⟨Z950,(R (R Z1901 u97 97) u102 102),Z2932,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3944,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z2989⟩,⟨⟨Z340,(R Z4032 u23 23),Z340,Z340⟩,Z1260,(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,Z1464,(R u63 Z2401 63),Z3665⟩,⟨Z777,Z1769,(R (R Z2747 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z2044,Z3071⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,(R u18 Z1303 18),(R (R u108 Z2271 108) u112 112),Z3493⟩,⟨Z621,(R u32 Z1504 32),(R (R Z2539 u97 97) u114 114),Z3721⟩,⟨Z804,(R u34 Z1802 34),Z2783,Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3984,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z2089,Z3220⟩,⟨⟨(R u65 Z449 65),Z4097,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3564⟩,⟨Z651,(R u127 (R u95 Z1592 95) 127),(R Z2643 u119 119),Z3762⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2898,Z3902⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4012,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1214,(R u34 Z2125 34),Z3325⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,(R u32 Z1407 32),Z2354,Z3617⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2680,Z3801⟩,⟨Z963,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3950,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R (R Z2010 u111 111) u119 119),Z2994⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,Z1274,(R u108 Z2198 108),Z3446⟩,⟨⟨Z556,Z4156,Z556,Z556⟩,(R (R Z1471 u31 31) u61 61),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3686⟩,⟨(R u48 Z781 48),Z1779,(R (R Z2752 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,(R u18 Z1083 18),(R (R Z2059 u102 102) u112 112),(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1316 82),Z2276,Z3500⟩,⟨Z631,Z1510,(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1824 u44 44),(R (R Z2804 u102 102) u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,Z2096,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z469,Z4104,Z469,Z469⟩,(R u95 Z1372 95),(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨Z657,(R u127 (R u95 Z1598 95) 127),Z2647,Z3769⟩,⟨(R u82 Z907 82),Z1874,(R Z2908 u119 119),Z3908⟩⟩,⟨⟨⟨Z305,Z4016,Z305,Z305⟩,Z1227,(R u108 (R u98 Z2145 98) 108),Z3335⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,Z1424,Z2374,Z3632⟩,⟨Z729,(R u34 Z1720 34),Z2691,Z3813⟩,⟨Z970,Z1958,(R (R Z2959 u123 123) u125 125),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3937,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),(R Z1982 u55 55),Z2966⟩,⟨⟨(R Z323 u23 23),(R Z4023 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1242,(R u108 (R u98 Z2157 98) 108),Z3384⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,(R Z1441 u96 96),(R u63 (R u48 Z2388 48) 63),Z3641⟩,⟨(R Z749 u31 31),Z1746,Z2719,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3957,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,(R u48 Z2020 48),Z3003⟩,⟨⟨Z377,Z4045,Z377,Z377⟩,Z1286,(R u108 Z2253 108),Z3462⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,(R u95 Z1485 95),Z2499,Z3692⟩,⟨(R u48 (R u32 Z787 32) 48),Z1791,Z2762,Z3860⟩⟩,⟨⟨⟨Z194,Z3977,Z194,Z194⟩,(R u82 Z1103 82),Z2070,Z3194⟩,⟨⟨(R u1 Z424 1),Z4079,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3524⟩,⟨Z638,Z1525,(R (R Z2619 u55 55) u59 59),Z3746⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u98 Z1836 98) 108),Z2875,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4005,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1196 32),Z2106,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z492,Z4111,Z492,Z492⟩,(R u32 Z1395 32),(R u48 Z2333 48),Z3595⟩,⟨Z665,(R u32 Z1623 32),Z2664,Z3789⟩,⟨Z937,Z1894,Z2920,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3941,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z1988,Z2977⟩,⟨⟨Z333,(R Z4029 u23 23),Z333,Z333⟩,Z1254,(R u98 Z2163 98),Z3417⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,Z1452,(R u63 Z2396 63),Z3654⟩,⟨(R u95 Z764 95),Z1764,(R (R Z2726 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3961,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,(R u48 Z2031 48),(R Z3015 u114 114)⟩,⟨⟨Z400,Z4049,Z400,Z400⟩,(R u18 Z1293 18),(R u108 Z2265 108),Z3488⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,(R u32 Z1501 32),Z2525,Z3716⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1796 u97 97),Z2778,Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3981 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),Z2083,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1344,Z2307,Z3559⟩,⟨Z646,Z1536,Z2630,Z3759⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R (R Z2883 u55 55) u64 64),Z3899⟩⟩,⟨⟨⟨Z276,Z4009,Z276,Z276⟩,(R u32 Z1202 32),(R Z2115 u97 97),Z3321⟩,⟨⟨Z513,Z4116,Z513,Z513⟩,(R u32 Z1401 32),(R u48 Z2343 48),Z3614⟩,⟨Z719,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2673,Z3797⟩,⟨Z952,(R (R Z1903 u97 97) u102 102),(R (R Z2933 u59 59) u61 61),Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u82 Z1008 82),(R Z2006 u111 111),Z2990⟩,⟨⟨Z341,(R Z4033 u23 23),Z341,Z341⟩,Z1265,(R (R Z2193 u44 44) u59 59),Z3437⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,(R Z1468 u31 31),(R u63 Z2402 63),Z3670⟩,⟨Z778,Z1770,(R (R Z2748 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨Z139,Z3965,Z139,Z139⟩,(R u18 Z1077 18),Z2047,Z3086⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,(R u18 Z1305 18),(R (R u108 Z2272 108) u112 112),Z3495⟩,⟨Z622,Z1506,(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨Z805,(R u34 Z1811 34),Z2788,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3985,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1126,Z2091,Z3222⟩,⟨⟨(R u65 Z450 65),Z4099,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),(R Z2324 u111 111),Z3572⟩,⟨Z652,(R u127 (R u95 Z1594 95) 127),(R Z2644 u123 123),Z3763⟩,⟨(R u82 Z902 82),Z1867,Z2901,Z3904⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4013,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,Z1215,(R u34 Z2134 34),Z3327⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R u32 Z1411 32),Z2361,Z3618⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2681,Z3803⟩,⟨Z964,(R u34 Z1916 34),Z2946,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3951,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,Z2011,Z2995⟩,⟨⟨Z346,Z4039,Z346,Z346⟩,Z1277,(R u108 Z2205 108),Z3447⟩,⟨⟨Z557,Z4157,Z557,Z557⟩,(R (R Z1473 u31 31) u61 61),(R (R u48 Z2459 48) u64 64),Z3688⟩,⟨(R u32 Z783 32),Z1780,Z2753,Z3849⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R u18 Z1087 18),(R (R Z2063 u102 102) u112 112),(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4061,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),Z2281,Z3503⟩,⟨Z632,(R u32 Z1513 32),Z2594,Z3737⟩,⟨Z830,(R u98 Z1826 98),(R (R Z2805 u102 102) u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3995,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u95 Z1163 95),Z2097,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4106,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u95 Z1378 95),Z2329,Z3578⟩,⟨Z659,(R u127 (R u95 Z1599 95) 127),Z2652,Z3773⟩,⟨(R u82 Z910 82),Z1875,(R (R Z2909 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨Z307,(R Z4017 u23 23),Z307,Z307⟩,(R Z1229 u96 96),(R u98 Z2148 98),Z3337⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,Z1429,(R (R Z2376 u102 102) u112 112),Z3633⟩,⟨Z735,(R u34 Z1723 34),Z2692,Z3816⟩,⟨(R u18 Z971 18),Z1959,(R (R Z2960 u123 123) u125 125),Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
