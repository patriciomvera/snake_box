import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (lf 35736342749201) (lf 103916399648923) (lf 123709890896033)) (node (node (lf 918820095555379338) (lf 15369175064) (lf 918820095555379338) (lf 918820095555379338)) (lf 11745435815) (lf 680003) (lf 1958063)) (node (node (lf 14161240211) (lf 100067235512366) (lf 14161240211) (lf 14161240211)) (lf 96218744414351) (lf 114912858300615) (lf 13872496542763149099064)) (node (node (lf 87421711769739) (lf 14631419994) (lf 87421711769739) (lf 87421711769739)) (lf 12685058227) (lf 14094483606) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3211639) (lf 2617368583) (lf 2617368583)) (lf 123705863954589) (lf 68723839311931) (lf 2007269)) (node (node (lf 113811198713999) (lf 15369207836) (lf 113811198713999) (lf 113811198713999)) (lf 11879653543) (lf 1876173) (lf 7852679267)) (node (node (lf 17044108140551) (lf 13087719478) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446929) (lf 62128917192721) (lf 1711436585663037532)) (node (node (lf 8043492070650799079562) (lf 138553095848026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 3691307031) (lf 121510733439179) (lf 3277107))) (node (node (node (lf 110511187370119) (lf 83572547584016) (lf 110511187370119) (lf 110511187370119)) (lf 123708011454609) (lf 139100906021021) (lf 1908841)) (node (node (lf 79724190736521) (lf 10604027934) (lf 79724190736521) (lf 79724190736521)) (lf 102816082665643) (lf 13490512009) (lf 1126034063570387122)) (node (node (lf 12282224791) (lf 12483076154) (lf 12282224791) (lf 12282224791)) (lf 132504104607889) (lf 132506252353681) (lf 1139544861982818492)) (node (node (lf 121508719763613) (lf 16107044970) (lf 121508719763613) (lf 121508719763613)) (lf 66524816023605) (lf 68725987057693) (lf 3178821))) (node (node (node (lf 10403045515) (lf 136349106503696) (lf 10403045515) (lf 10403045515)) (lf 434217) (lf 1441187618913452080) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 1687587) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611234445) (lf 1679437) (lf 136905641074869)) (node (node (lf 828746454143238280) (lf 138551351017536) (lf 828746454143238280) (lf 828746454143238280)) (lf 102816619585683) (lf 8929206032956583854226) (lf 3293449)) (node (lf 88521357615247) (lf 106115288604825) (lf 139103053717661) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (lf 35736342732825) (lf 138001260109979) (lf 15101198496)) (node (node (lf 25840603766799) (lf 136349643374616) (lf 25840603766799) (lf 25840603766799)) (lf 12282355879) (lf 1728707) (lf 1657386792527921200)) (node (node (lf 15944596496403) (lf 13825851438) (lf 15944596496403) (lf 15944596496403)) (lf 1071953480082833550) (lf 131405532684431) (lf 16712106168)) (node (node (lf 120407060603027) (lf 1687658) (lf 120407060603027) (lf 120407060603027)) (lf 12416622741) (lf 14094483606) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (lf 106113677910161) (lf 68723839311925) (lf 16040927431)) (node (node (lf 96217938911367) (lf 136349911810076) (lf 96217938911367) (lf 96217938911367)) (lf 12416589993) (lf 13893181639) (lf 7718330419)) (node (node (lf 10268893331) (lf 12214640694) (lf 10268893331) (lf 10268893331)) (lf 106114751783081) (lf 123709085573321) (lf 139105067245789)) (node (node (lf 8043618172539877081226) (lf 133055940280416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 101717107859607) (lf 990912328639266970) (lf 3359035))) (node (node (node (lf 900812294115631238) (lf 95667175669776) (lf 900812294115631238) (lf 900812294115631238)) (lf 8265006124671624741008) (lf 139101174472877) (lf 16175145161)) (node (node (lf 97317584773263) (lf 133051511095326) (lf 97317584773263) (lf 97317584773263)) (lf 837765199746654370) (lf 1044949476249747592) (lf 68727597867123)) (node (node (lf 48929945346057) (lf 133053390143546) (lf 48929945346057) (lf 48929945346057)) (lf 8855301943827497320592) (lf 8855446076609906933904) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 133057014022256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719541) (lf 139103322218715) (lf 3293509))) (node (node (node (lf 13624369291) (lf 10200834072) (lf 13624369291) (lf 13624369291)) (lf 1482915) (lf 11806208974138999439392) (lf 139104396091597)) (node (node (lf 1812127763) (lf 15033720928) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 7315496973) (lf 9298276040562678857908)) (node (node (lf 17044376608787) (lf 14631329882) (lf 17044376608787) (lf 17044376608787)) (lf 6863008549520194945170) (lf 6241853525) (lf 3457297)) (node (lf 87971601793174) (lf 7084382990303170461848) (lf 9298167940976811344028) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (lf 53330676293661) (lf 1126003273486450842) (lf 1089996469384528034)) (node (node (lf 87420906365067) (lf 95667980976156) (lf 87420906365067) (lf 87420906365067)) (lf 1384489) (lf 696397) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 15369355310) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 1071971074416623758) (lf 16980599003)) (node (node (lf 102815008776339) (lf 16913121404) (lf 102815008776339) (lf 102815008776339)) (lf 9002857885867424759956) (lf 53332287234073) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 106113677893785) (lf 106115557187765) (lf 16040878247)) (node (node (lf 6420178585566483398790) (lf 95668115193886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15637881001) (lf 13893165191) (lf 134706483716307)) (node (node (lf 100615582834823) (lf 133053121708086) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607919) (lf 123709085573265) (lf 139104664527069)) (node (node (lf 103914654638235) (lf 1876074) (lf 103914654638235) (lf 103914654638235)) (lf 828762948696850582) (lf 1810525) (lf 3522875))) (node (node (node (lf 2885787659) (lf 13087408144) (lf 2885787659) (lf 2885787659)) (lf 417827) (lf 7084401006900703232156) (lf 136905372803273)) (node (node (lf 114910844559501) (lf 11678277678) (lf 114910844559501) (lf 114910844559501)) (lf 3288703019) (lf 12175256454401242972170) (lf 112434528969722038816768052)) (node (node (lf 101715094462613) (lf 13825998912) (lf 101715094462613) (lf 101715094462613)) (lf 63225878470707) (lf 14698586323) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 138554706460786) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288719513) (lf 139103053766861) (lf 3162451))) (node (node (node (lf 9887797121270329483274) (lf 102264782405656) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1482925) (lf 106115288670369) (lf 1135039063399366860)) (node (node (lf 10134659219) (lf 1335402) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486540) (lf 13758980237) (lf 205616728391734)) (node (node (lf 50029725442067) (lf 868419) (lf 50029725442067) (lf 50029725442067)) (lf 3825639475) (lf 16443416787) (lf 3424537)) (node (lf 1318945) (lf 9150449853405433495704) (lf 1843297) (lf 3539297)))) (node (node (node (node (lf 873787397950750854) (lf 3277173) (lf 873787397950750854) (lf 873787397950750854)) (lf 53330676293649) (lf 1548349) (lf 958565)) (node (node (lf 96216999387271) (lf 13087506460) (lf 96216999387271) (lf 96216999387271)) (lf 3825606697) (lf 1679561) (lf 1085498367919390896)) (node (node (lf 954862087250813074) (lf 136351119769646) (lf 954862087250813074) (lf 954862087250813074)) (lf 62125695672337) (lf 53331750395921) (lf 16846119099)) (node (node (lf 120409073901723) (lf 14630600794) (lf 120409073901723) (lf 120409073901723)) (lf 3825655831) (lf 1558296054712647754) (lf 3457327))) (node (node (node (lf 9740205152083657170950) (lf 3473789) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123708011454621) (lf 103916399665309) (lf 130857454813350)) (node (node (lf 7600842271574581174406) (lf 13087522846) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 58827026571307) (lf 7047159881) (lf 138005018468531)) (node (node (lf 10671546515) (lf 13087752250) (lf 10671546515) (lf 10671546515)) (lf 132503030833297) (lf 132505178579089) (lf 1139548161054703836)) (node (node (lf 121506572230805) (lf 16242221170) (lf 121506572230805) (lf 121506572230805)) (lf 35737953558553) (lf 53332555816989) (lf 3473729))) (node (node (node (lf 9597722763) (lf 15369109520) (lf 9597722763) (lf 9597722763)) (lf 1466531) (lf 9298010295745849426076) (lf 1630362445917470794)) (node (node (lf 7674566190327676371080) (lf 12483584058) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315365933) (lf 120410416439435) (lf 139104664576213)) (node (node (lf 101715631349897) (lf 12885770304) (lf 101715631349897) (lf 101715631349897)) (lf 100617462112403) (lf 16309248211) (lf 3482023)) (node (lf 1288047087694594062) (lf 136901614297241) (lf 123709890928797) (lf 3277145))) (node (node (node (lf 112710479093899) (lf 13825671192) (lf 112710479093899) (lf 112710479093899)) (lf 1368103) (lf 106115489988768) (lf 1974511)) (node (node (lf 10403111059) (lf 16241680498) (lf 10403111059) (lf 10403111059)) (lf 1360113478899417102) (lf 15906611405) (lf 8121131065)) (node (node (lf 32437673615371) (lf 16241942642) (lf 32437673615371) (lf 32437673615371)) (lf 7852204085) (lf 16443416725) (lf 3359007)) (node (lf 53328528793629) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (lf 53328528793617) (lf 138001394393267) (lf 15101296848)) (node (node (lf 918828891648401546) (lf 10201415704) (lf 918828891648401546) (lf 918828891648401546)) (lf 100616656707719) (lf 811075) (lf 16040714415)) (node (node (lf 14161436819) (lf 102266258800686) (lf 14161436819) (lf 14161436819)) (lf 1071953480082866342) (lf 131405666967751) (lf 136905641238713)) (node (node (lf 102815008792731) (lf 15034073184) (lf 102815008792731) (lf 102815008792731)) (lf 12148170901) (lf 1720470) (lf 3522847))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 88521357598865) (lf 68723570860085) (lf 16040927459)) (node (node (lf 96217938911371) (lf 10469851164) (lf 96217938911371) (lf 96217938911371)) (lf 12416524455) (lf 1876181) (lf 7852679251)) (node (node (lf 30238650343447) (lf 13825916982) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783085) (lf 123709085573325) (lf 1711436585663037500)) (node (node (lf 8043618172539944263826) (lf 15369764960) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 11437233557518980268054) (lf 121510733439131) (lf 3309875))) (node (node (node (lf 92919001391241) (lf 85771570872336) (lf 92919001391241) (lf 92919001391241)) (lf 7084274890716363292816) (lf 106115557138589) (lf 66528037642281)) (node (node (lf 88520417992841) (lf 15369224222) (lf 88520417992841) (lf 88520417992841)) (lf 96218878664843) (lf 15638077641) (lf 1099011914909499570)) (node (node (lf 12282159239) (lf 15369453626) (lf 12282159239) (lf 12282159239)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 2056431)) (node (node (lf 103914386137229) (lf 16241279082) (lf 103914386137229) (lf 103914386137229)) (lf 35737953443865) (lf 105181121517887267174711324) (lf 3195205))) (node (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (lf 10773348927599370633250) (lf 1441187618913452064) (lf 68727060930667)) (node (node (lf 1204243) (lf 1687715) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 5436448843) (lf 9298276040563618513076)) (node (node (lf 828750302635278472) (lf 1687619) (lf 828750302635278472) (lf 828750302635278472)) (lf 133603213631667) (lf 1744981) (lf 3244301)) (node (lf 88521357582479) (lf 136902151184553) (lf 139103053652125) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 53328528777241) (lf 138001260044443) (lf 123709823778976)) (node (node (lf 25840603750411) (lf 138548666662936) (lf 25840603750411) (lf 25840603750411)) (lf 11745419399) (lf 1859779) (lf 1657386792527724592)) (node (node (lf 46731190542357) (lf 119858445107246) (lf 46731190542357) (lf 46731190542357)) (lf 1071952929991475342) (lf 1071971074416656582) (lf 136905574121656)) (node (node (lf 102814874558603) (lf 16107815024) (lf 102814874558603) (lf 102814874558603)) (lf 16443187381) (lf 66526963769429) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (lf 123705863954577) (lf 68723839311917) (lf 16040927399)) (node (node (lf 113810124955783) (lf 138548935098396) (lf 113810124955783) (lf 113810124955783)) (lf 11879653513) (lf 1646791) (lf 138005152948451)) (node (node (lf 87421443301511) (lf 15369420854) (lf 87421443301511) (lf 87421443301511)) (lf 97318524493969) (lf 132505178595529) (lf 139105067180253)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 1126020867820241050) (lf 3391803))) (node (node (node (lf 900812294652502150) (lf 100065222246416) (lf 900812294652502150) (lf 900812294652502150)) (lf 8265006124671490523280) (lf 139101174472861) (lf 16175145129)) (node (node (lf 114909770817679) (lf 136350046027806) (lf 114909770817679) (lf 114909770817679)) (lf 783720904639398026) (lf 1663051) (lf 68727329415253)) (node (node (lf 48932092846103) (lf 136351925076026) (lf 48932092846103) (lf 48932092846103)) (lf 8855301943827497287824) (lf 8855446076609772716176) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 136355548954736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107974297) (lf 123709890977949) (lf 3342661))) (node (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (lf 1417385) (lf 106115557171377) (lf 139104396091565)) (node (node (lf 3422740499) (lf 1335397) (lf 3422740499) (lf 3422740499)) (lf 12684992653) (lf 14027432139) (lf 991347)) (node (node (lf 17044376608779) (lf 15033983072) (lf 17044376608779) (lf 17044376608779)) (lf 8929043885775664726162) (lf 7852466261) (lf 3490065)) (node (lf 87971601793166) (lf 9150449853405433594024) (lf 9298167940976811278492) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (lf 35736342700049) (lf 1126003273486385306) (lf 827491)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (lf 3288670247) (lf 11953940565911115726914) (lf 132506789224625)) (node (node (lf 117108525703317) (lf 11677810734) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 1071970524325265550) (lf 16980598971)) (node (node (lf 120407194820755) (lf 123159932829786) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 66526963769369) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 123705863938201) (lf 106115557187757) (lf 15235342503)) (node (node (lf 7600770206283894702214) (lf 100066161770526) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15637749897) (lf 1630343) (lf 134706483585203)) (node (node (lf 10268893319) (lf 136351656640566) (lf 10268893319) (lf 10268893319)) (lf 132503030849681) (lf 132505178595473) (lf 139104664527037)) (node (node (lf 121506840682651) (lf 16107044965) (lf 121506840682651) (lf 121506840682651)) (lf 101167352037526) (lf 53332555817045) (lf 3350935))) (node (node (node (lf 1812062219) (lf 13825605648) (lf 1812062219) (lf 1812062219)) (lf 811043) (lf 9298023808194401697964) (lf 136905372803241)) (node (node (lf 114910844559497) (lf 12214255651) (lf 114910844559497) (lf 114910844559497)) (lf 4094009387) (lf 120410416455883) (lf 139104933028083)) (node (node (lf 101715631349911) (lf 119859653066816) (lf 101715631349911) (lf 101715631349911)) (lf 63225878437907) (lf 16309199059) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 138555109113976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184567) (lf 121510733389981) (lf 3277139))) (node (node (node (lf 86321394720907) (lf 105563317338136) (lf 86321394720907) (lf 86321394720907)) (lf 1876141) (lf 869298094524989600) (lf 1135039063399366828)) (node (node (lf 10403094675) (lf 16107044899) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 14832771277) (lf 2039929)) (node (node (lf 50031738724379) (lf 1597546) (lf 50031738724379) (lf 50031738724379)) (lf 4094074931) (lf 14295916693) (lf 3391773)) (node (lf 18144022470681) (lf 9150449853405299277976) (lf 53332555800657) (lf 3195235)))) (node (node (node (node (lf 1543577607) (lf 3309941) (lf 1543577607) (lf 1543577607)) (lf 88521357631641) (lf 35738222026805) (lf 1876195)) (node (node (lf 113809185431687) (lf 13825703964) (lf 113809185431687) (lf 113809185431687)) (lf 7046832169) (lf 1745097) (lf 1085498367650955440)) (node (node (lf 954862087519248530) (lf 138550143057966) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416572945) (lf 62128917192777) (lf 1135045111048782010)) (node (node (lf 120409073868947) (lf 131956025983066) (lf 120409073868947) (lf 120409073868947)) (lf 30239992635415) (lf 1558296054712647706) (lf 3506479))) (node (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (lf 106113677861009) (lf 139100906021045) (lf 127558517047462)) (node (node (lf 1187857) (lf 13825720350) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 5973286921) (lf 133605898215603)) (node (node (lf 12282159251) (lf 13825949754) (lf 12282159251) (lf 12282159251)) (lf 106114751733905) (lf 132506252353737) (lf 1139548161054703804)) (node (node (lf 103914386186381) (lf 16643981413) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023607) (lf 68725718605853) (lf 3506497))) (node (node (node (lf 10403029131) (lf 9664544784) (lf 10403029131) (lf 10403029131)) (lf 1859747) (lf 9298023808193998979228) (lf 1630362445917470762)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234829) (lf 981897982156300482) (lf 139104664576181)) (node (node (lf 6789122479188201341064) (lf 131954281152576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 133602945179827) (lf 14698569875) (lf 3514795)) (node (lf 1288047087694561294) (lf 106115288703129) (lf 139103322218701) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 119856968712216) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 106115221553312) (lf 16175194319)) (node (node (lf 12013723795) (lf 16643981347) (lf 12013723795) (lf 12013723795)) (lf 1360113478899384334) (lf 14832738445) (lf 8121032793)) (node (node (lf 50029859659787) (lf 16643981379) (lf 50029859659787) (lf 50029859659787)) (lf 7852236853) (lf 1098999269653364884) (lf 3408159)) (node (lf 18144022437905) (lf 1414163272303001626) (lf 1585320401323032608) (lf 3211625))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457387) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293663) (lf 138001394393259) (lf 15101296800)) (node (node (lf 1171471) (lf 131951596797976) (lf 1171471) (lf 1171471)) (lf 12282306727) (lf 1630403) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 105564793733166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781442908838841073806) (lf 131405532717255) (lf 16712106216)) (node (node (lf 120407194837147) (lf 1687653) (lf 120407194837147) (lf 120407194837147)) (lf 16443154611) (lf 14094483606) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3277175) (lf 9597689991) (lf 9597689991)) (lf 106113677910169) (lf 68723570860077) (lf 15638225095)) (node (node (lf 113810124955787) (lf 131951865233436) (lf 113810124955787) (lf 113810124955787)) (lf 11342766217) (lf 1026937276964864194) (lf 7852679219)) (node (node (lf 10256632912558071889926) (lf 119858981978166) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 97318524526737) (lf 132505178595533) (lf 1711436585662906428)) (node (node (lf 8043618172539944263818) (lf 15033253984) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 101717107957927) (lf 138003407855819) (lf 3326259))) (node (node (node (lf 110511187435657) (lf 86871082516496) (lf 110511187435657) (lf 110511187435657)) (lf 8264866511433774596240) (lf 139101174472885) (lf 13282196222757233557544)) (node (node (lf 97316511015049) (lf 10604068894) (lf 97316511015049) (lf 97316511015049)) (lf 102815948431499) (lf 14027399305) (lf 1126033512673722546)) (node (node (lf 6715326495144419672198) (lf 12483117114) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 2048238)) (node (node (lf 121506572181645) (lf 16643981418) (lf 121506572181645) (lf 121506572181645)) (lf 66524816023593) (lf 123709890978005) (lf 3227973))) (node (node (node (lf 13624270987) (lf 85772107743256) (lf 13624270987) (lf 13624270987)) (lf 1384611) (lf 1441187618913386528) (lf 62129722712141)) (node (node (lf 1543675923) (lf 14630469667) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 5436448781) (lf 9150688575524852891828)) (node (node (lf 828750302635262088) (lf 1687747) (lf 828750302635262088) (lf 828750302635262088)) (lf 133602945163411) (lf 7852433491) (lf 3326221)) (node (lf 87421577519247) (lf 136902151184537) (lf 9298167940976811344076) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 35736342732817) (lf 846779546229620890) (lf 1859683)) (node (node (lf 25840603750407) (lf 86871887822876) (lf 25840603750407) (lf 25840603750407)) (lf 12282290311) (lf 630857) (lf 1657386792259289136)) (node (node (lf 86321931657363) (lf 123156980039726) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 936862535504150670) (lf 16712007864)) (node (node (lf 120407060603019) (lf 16242032754) (lf 120407060603019) (lf 120407060603019)) (lf 12685058197) (lf 53332287332377) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 123708011454623) (lf 68723839311901) (lf 15637995687)) (node (node (lf 113811198697607) (lf 10603487262) (lf 113811198697607) (lf 113811198697607)) (lf 15637815465) (lf 13490512007) (lf 138005152948435)) (node (node (lf 100615985504407) (lf 12214681654) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 114912858284177) (lf 139105067180221)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101167352135846) (lf 1126020867820175514) (lf 3473723))) (node (node (node (lf 1138699) (lf 102264245534736) (lf 1138699) (lf 1138699)) (lf 319523) (lf 139100905971869) (lf 16712016073)) (node (node (lf 114910844559503) (lf 138549069316126) (lf 114910844559503) (lf 114910844559503)) (lf 837764100167843978) (lf 58829979623499) (lf 68727329415221)) (node (node (lf 84628054252200188107210772) (lf 138550948364346) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8855301943827363070096) (lf 1728595) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 138554572243056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 139103053766869) (lf 3162443))) (node (node (node (lf 7453250302387237781643) (lf 95667712540696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482921) (lf 106115557171361) (lf 132507057627309)) (node (node (lf 3422773267) (lf 1876131) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 14832738507) (lf 991287)) (node (node (lf 32437673631771) (lf 1597541) (lf 32437673631771) (lf 32437673631771)) (lf 8929061900174174208146) (lf 7852433429) (lf 3522833)) (node (lf 87971601760398) (lf 9150449853405433594008) (lf 9298154428528259072156) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 53328528744465) (lf 9224218816401005428890) (lf 860261)) (node (node (lf 113809185431691) (lf 102265050841116) (lf 113809185431691) (lf 113809185431691)) (lf 3825541159) (lf 1646787) (lf 1085498367919587536)) (node (node (lf 117110136348821) (lf 131953073193006) (lf 117110136348821) (lf 117110136348821)) (lf 62125695688721) (lf 1712209) (lf 16846315739)) (node (node (lf 102815008776331) (lf 14630559834) (lf 102815008776331) (lf 102815008776331)) (lf 3825655859) (lf 12691900403601361141784) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 106113677893777) (lf 106115557187741) (lf 16040648871)) (node (node (lf 7600842263877932630150) (lf 102265185058846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1400875) (lf 5973352521) (lf 138005018599635)) (node (node (lf 12282175639) (lf 138550679928886) (lf 12282175639) (lf 12282175639)) (lf 106114751766673) (lf 132506252353741) (lf 139104664395965)) (node (node (lf 86322065875085) (lf 16108003440) (lf 86322065875085) (lf 86322065875085)) (lf 100617260679318) (lf 53332555817037) (lf 3375425))) (node (node (node (lf 2885804043) (lf 119856431841296) (lf 2885804043) (lf 2885804043)) (lf 1368227) (lf 9298023808194401697948) (lf 9150666052578913616040)) (node (node (lf 114910844690577) (lf 12215148598) (lf 114910844690577) (lf 114910844690577)) (lf 3020251149) (lf 113813212455051) (lf 136905641320661)) (node (node (lf 101715094462601) (lf 123158187999296) (lf 101715094462601) (lf 101715094462601)) (lf 92487031301390908245950482) (lf 14295916691) (lf 3350935)) (node (lf 1302559) (lf 101717107875993) (lf 139103053766813) (lf 3178841))) (node (node (node (lf 95117487743115) (lf 10201096216) (lf 95117487743115) (lf 95117487743115)) (lf 1876149) (lf 106115490054320) (lf 1080994217999302828)) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (lf 26941189349391) (lf 15906513101) (lf 8121131113)) (node (node (lf 32437673615379) (lf 16107724912) (lf 32437673615379) (lf 32437673615379)) (lf 7852171315) (lf 16443482325) (lf 3490077)) (node (lf 18144022470673) (lf 1531963) (lf 53332555735073) (lf 3309923)))) (node (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (lf 88521357631633) (lf 35738222026797) (lf 1908965)) (node (node (lf 96217938927759) (lf 119857237147676) (lf 96217938927759) (lf 96217938927759)) (lf 3825541129) (lf 1876169) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 53331750363153) (lf 2072701)) (node (node (lf 120409073868939) (lf 133055537627226) (lf 120409073868939) (lf 120409073868939)) (lf 3691405351) (lf 1558296054712582170) (lf 3522863))) (node (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (lf 123705863905425) (lf 103916399599773) (lf 130857454583974)) (node (node (lf 82209907429036952849072140) (lf 119857371365406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 58827831894059) (lf 14027399367) (lf 1126034063570518226)) (node (node (lf 100615985488007) (lf 119859250413626) (lf 100615985488007) (lf 100615985488007)) (lf 132504104607913) (lf 123709085524113) (lf 1139548161054572732)) (node (node (lf 121508719730843) (lf 16644874360) (lf 121508719730843) (lf 121508719730843)) (lf 66524279136281) (lf 68725987057749) (lf 3522881))) (node (node (node (lf 11476770955) (lf 131951059927056) (lf 11476770955) (lf 11476770955)) (lf 434211) (lf 1581121) (lf 1630362445917274154)) (node (node (lf 7674638256168252850316) (lf 1335363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686315) (lf 927853687049044106) (lf 139104933028053)) (node (node (lf 720660063086346376) (lf 133053792796736) (lf 720660063086346376) (lf 720660063086346376)) (lf 102816485367955) (lf 16309182611) (lf 3547567)) (node (lf 1288046537603203086) (lf 136902151184565) (lf 123709890863261) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (lf 10846928731713944436742) (lf 1597507) (lf 16175194287)) (node (node (lf 14161207443) (lf 16644333688) (lf 14161207443) (lf 14161207443)) (lf 1360112928808026126) (lf 15906480269) (lf 8121032761)) (node (node (lf 50031738740763) (lf 16644595832) (lf 50031738740763) (lf 50031738740763)) (lf 7852171285) (lf 14161600663) (lf 3440927)) (node (lf 35736342749209) (lf 1414163272302936090) (lf 1585320401054597152) (lf 3309929))))) (node (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (lf 18143888220177) (lf 102816351084699) (lf 123709823778976)) (node (node (lf 17043571204103) (lf 133051108442136) (lf 17043571204103) (lf 17043571204103)) (lf 100617059360903) (lf 1663171) (lf 1657386792527921232)) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (lf 1071953480082866318) (lf 113813078204559) (lf 136905574121656)) (node (node (lf 102814874558611) (lf 1876174) (lf 102814874558611) (lf 102814874558611)) (lf 12685090997) (lf 1622166) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3309943) (lf 10134560903) (lf 10134560903)) (lf 123705863954585) (lf 68723570860061) (lf 15638225063)) (node (node (lf 113811198697611) (lf 133051376877596) (lf 113811198697611) (lf 113811198697611)) (lf 15637749927) (lf 13893181639) (lf 64329148424243)) (node (node (lf 87421443301523) (lf 123157516910646) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 114912858316945) (lf 1711436585126035516)) (node (node (lf 8043618171440365453450) (lf 131956428636256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 101717107957911) (lf 1126020867820241098) (lf 3359031))) (node (node (node (lf 756688309946753158) (lf 10939924496) (lf 756688309946753158) (lf 756688309946753158)) (lf 8265006124671624773784) (lf 106115557073053) (lf 16712081641)) (node (node (lf 114908697059465) (lf 131951999451166) (lf 114908697059465) (lf 114908697059465)) (lf 102816082649227) (lf 15638012041) (lf 2007157)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 3162371)) (node (node (lf 121508719730837) (lf 16912449642) (lf 121508719730837) (lf 121508719730837)) (lf 66524816023577) (lf 123709890977997) (lf 3260741))) (node (node (node (lf 11476885643) (lf 86871619387416) (lf 11476885643) (lf 11476885643)) (lf 1417379) (lf 1441187618644951072) (lf 110016382146554406048989228)) (node (node (lf 3422724115) (lf 14631067738) (lf 3422724115) (lf 3422724115)) (lf 11879686285) (lf 7315628109) (lf 9298262528114529304756)) (node (node (lf 1269787) (lf 14630469699) (lf 1269787) (lf 1269787)) (lf 133603213598867) (lf 5704933397) (lf 3162383)) (node (lf 720663361889681550) (lf 136901614182553) (lf 8265136760400524181660) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (lf 53328528777233) (lf 1126003273486450858) (lf 13060808269526108487714)) (node (node (lf 9961448974183116652550) (lf 10940022812) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 6715398561535624495238) (lf 696393) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 11677769774) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 1071971074416656526) (lf 16980599027)) (node (node (lf 120409073885339) (lf 16644685944) (lf 120409073885339) (lf 120409073885339)) (lf 16443220149) (lf 66526963769417) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 88521223381137) (lf 68723570810909) (lf 16040878279)) (node (node (lf 113811198828687) (lf 10940039198) (lf 113811198828687) (lf 113811198828687)) (lf 12416524425) (lf 1695943) (lf 138005152948403)) (node (node (lf 10671562903) (lf 131953610063926) (lf 10671562903) (lf 10671562903)) (lf 106114751783057) (lf 132506252353743) (lf 139105067049149)) (node (node (lf 85837127663781805736280076) (lf 868453) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 101167352135830) (lf 1126020317460381850) (lf 3506491))) (node (node (node (lf 1006739467) (lf 105562780467216) (lf 1006739467) (lf 1006739467)) (lf 352291) (lf 139100905906333) (lf 16712016041)) (node (node (lf 97316510998665) (lf 11677319203) (lf 97316510998665) (lf 97316510998665)) (lf 1417261) (lf 58829979607051) (lf 68727597867061)) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (lf 1466419) (lf 12470512450370236071954) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 136355683172466) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288719529) (lf 121510733455517) (lf 3244363))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 1876137) (lf 106115557105825) (lf 139104127393965)) (node (node (lf 5570453523) (lf 868387) (lf 5570453523) (lf 5570453523)) (lf 15906218125) (lf 15906480331) (lf 942135)) (node (node (lf 50029859676187) (lf 1876163) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 14832804051) (lf 3211543)) (node (lf 87421510402190) (lf 9150418326558640242840) (lf 9298167940976408625308) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 53330676293657) (lf 1126002723126591642) (lf 893029)) (node (node (lf 87420906365063) (lf 105563585773596) (lf 87420906365063) (lf 87420906365063)) (lf 7046766631) (lf 1745091) (lf 1085498367919587504)) (node (node (lf 810733705035423890) (lf 133052584837166) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446957) (lf 62128917192781) (lf 16846315707)) (node (node (lf 120407194820747) (lf 15369715802) (lf 120407194820747) (lf 120407194820747)) (lf 3825655847) (lf 1794139) (lf 3408175))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 123705863938193) (lf 139101174472891) (lf 130857454813382)) (node (node (lf 7600842271574581174410) (lf 105563719991326) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 32438747504683) (lf 7047094345) (lf 138005018599603)) (node (node (lf 100615985488019) (lf 105565599039546) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607917) (lf 123709085556881) (lf 139104127525053)) (node (node (lf 103914386186389) (lf 16241279077) (lf 103914386186389) (lf 103914386186389)) (lf 1515577) (lf 68725987057755) (lf 3408193))) (node (node (node (lf 2885902347) (lf 123154966773776) (lf 2885902347) (lf 2885902347)) (lf 1400995) (lf 9298023808194401632412) (lf 59930564976683)) (node (node (lf 6493974569610265067656) (lf 12482723875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 120410282221707) (lf 136905641320629)) (node (node (lf 101715094446217) (lf 15369502784) (lf 101715094446217) (lf 101715094446217)) (lf 102816619602099) (lf 133605361361107) (lf 3416479)) (node (lf 1288047087694594070) (lf 136901614297257) (lf 139103322218709) (lf 3211609))) (node (node (node (lf 95118293049483) (lf 13087473688) (lf 95118293049483) (lf 95118293049483)) (lf 1026919682631073954) (lf 106115490054304) (lf 1135037413527748780)) (node (node (lf 14161191059) (lf 16241279011) (lf 14161191059) (lf 14161191059)) (lf 1360113478899417126) (lf 14027432077) (lf 8121131097)) (node (node (lf 50029859659795) (lf 16241279043) (lf 50029859659795) (lf 50029859659795)) (lf 4094107701) (lf 14832803989) (lf 3522845)) (node (lf 35736342749213) (lf 33539064422427) (lf 1585320401323098192) (lf 3342691)))) (node (node (node (node (lf 1543626759) (lf 3162487) (lf 1543626759) (lf 1543626759)) (lf 106113677910173) (lf 35738222026781) (lf 1941733)) (node (node (lf 113810124972175) (lf 123155772080156) (lf 113810124972175) (lf 113810124972175)) (lf 7046897705) (lf 1745101) (lf 1990771)) (node (node (lf 17044108140563) (lf 105565330604086) (lf 17044108140563) (lf 17044108140563)) (lf 62125695639569) (lf 62127843385361) (lf 68726792364093)) (node (node (lf 6862900449933387776138) (lf 136354072559706) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 3691405335) (lf 1558295504352788506) (lf 3162419))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (lf 123708011454617) (lf 139100906021037) (lf 130857051930790)) (node (node (lf 82209907429036952849072136) (lf 123155906297886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 58827831861259) (lf 15638012103) (lf 1126034063570518194)) (node (node (lf 10671546503) (lf 123157785346106) (lf 10671546503) (lf 10671546503)) (lf 132503030800529) (lf 132505178546321) (lf 1139548160517701820)) (node (node (lf 103914654638221) (lf 16913309820) (lf 103914654638221) (lf 103914654638221)) (lf 35737953542169) (lf 68725987057741) (lf 3547567))) (node (node (node (lf 13624254603) (lf 133050571571216) (lf 13624254603) (lf 13624254603)) (lf 368681) (lf 11806208974138999439392) (lf 1630361895557480490)) (node (node (lf 7674638256168252850312) (lf 1597603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992683) (lf 981896882577490058) (lf 139104933028021)) (node (node (lf 828750302635278484) (lf 136352327729216) (lf 828750302635278484) (lf 828750302635278484)) (lf 133603213615283) (lf 133605361344659) (lf 3383707)) (node (lf 88521357615255) (lf 136901614280857) (lf 139103322218653) (lf 3490139))) (node (node (node (lf 112711552966797) (lf 10201374744) (lf 112711552966797) (lf 112711552966797)) (lf 100617059377319) (lf 614467) (lf 1958095)) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (lf 97318524477583) (lf 8707854109071898132620) (lf 8120901689)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 12416622771) (lf 1720518) (lf 3473695)) (node (lf 53328528793625) (lf 1414162721943142426) (lf 12986944727638820388896) (lf 3342697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24324eac5590afd 0x24124ebc857062a 0x213a4ecc3150642 0x27664ec88490626) (w 0x1ed44edc83f0ef1 0x1ed24efc1d713bb 0x277423249e1907e 0x269c2c9888493c7)) (q (w 0x5f40eb49e59396 0x1ef63ae87bc93cf 0x1e04233875b0f75 0x20ae416882a93d3) (w 0x1e524f5c17d127d 0x8142fe49ed907e 0x27c64ed87e693df 0x20fc3d449f383b6))) (q (q (w 0x21124fac7e70f53 0x1e2a4fbc8c70a42 0x124c13187c90fca 0x1e564f0879493f3) (w 0x19524f0c3b7075d 0x15642d349fb854e 0x27fe016851093fb 0x2806293852d0949)) (q (w 0x1b12501c4d50949 0x1d743c14a0581fe 0x20543f7876a8f07 0x281e15a84128ed7) (w 0x119a504c9ed1019 0x16e44524a0b8626 0x204c3bf4a0d9336 0x107c4524a0f8f32)))) (q (q (q (w 0x7b407c81ea9423 0x285608e83ae9427 0x161a50bc12b03d9 0x5f40ec4a198266) (w 0x287615e82f89437 0x287e102820110ad 0x288612c83670031 0x1e7a511c5310a21)) (q (w 0xd543c2879f905e 0x5040f74a2584c6 0x28a62108460944f 0x1a5a515c38b0dd1) (w 0x28b63a1869b09ea 0xc3e18786430d11 0x161a014c0290095 0x14942524643897a))) (q (q (w 0x28c631a8586945f 0x283c0ec4a338e8a 0x28de1bf8368946b 0x28e616f82e30e75) (w 0x7b251dc7a90f69 0xa2431c4a3d845a 0x290636986c0947f 0x76a521c7110e89)) (q (w 0x1fa2522c46513ba 0x1822523c835106e 0x1f5c2ca4a498a5e 0x1a0c3a2474d8e9a) (w 0x292e09781e88faf 0x22c2526c12f03d9 0x89c5254a4f9496 0x294e057892294a3))))) (q (q (q (q (w 0x25fc48d80a30031 0x1d7c4194a5591fe 0x295e097815c8ebf 0x1eec52cc7ef0fd9) (w 0x11ea52ec5fb14b7 0x14ec3044a5f867a 0x1d7e3af877894c3 0x1eda3bcc9f10bf5)) (q (w 0x1194531c835106e 0x1f6e41f87da94cb 0x1d6c3d74a678fce 0x29ae41b87aa94d3) (w 0x29a43ef4a6d8ef6 0x25a4473801894d3 0x25a63ed883291cf 0x29be47f897f0031))) (q (q (w 0x236e4a788db0031 0x23a6474896b0031 0x236649c88d90031 0x129249cc17f0302) (w 0x176c2eb8a718a52 0x29d6302860914e7 0x29c253bc4af0a15 0x175c2524a718b8e)) (q (w 0xaf44624a798bb6 0x1cfc174847894f7 0x134c2d64a7d8892 0xc0a53fc7110ba2) (w 0x1812540c3310512 0x1d643cc4a838b92 0x2a1e3dc82fb150b 0x187c31084510e75)))) (q (q (q (w 0x292a544c27304ea 0x3c0d14a8b844a 0x148c25241a3834a 0x4c00b819e834b) (w 0x23b64768018951b 0x12242d34a8f894a 0x20fc3d34a91890e 0x187c31087388f4f)) (q (w 0x1a343ae88169527 0x263c3768922952b 0x248446a8018952f 0xf44096815a91ab) (w 0x2a6e3ae879c9533 0x11e254ec2c3060d 0xa241da4a9f8646 0x2a8e34087449543))) (q (q (w 0x20d22e8c5d10949 0x1d6c3c04835906e 0x2a9e1538276954b 0x654554c0a503d5) (w 0x2ab619182769557 0x1e6a557c0af060d 0x1d6e3c082fb0eb6 0x1cea3c0c7c10925)) (q (w 0x9da558c61f0c42 0x232a47fc9bf11fe 0x1e32559c8b30dda 0x1d123aac2630eaa) (w 0x1c4c3a2478d8e32 0x2ade05181ea956b 0x64455cc12703d1 0x2af636987089577)))))) (q (q (q (q (q (w 0x2ab255fca330769 0xb742074aad8652 0x2a9a560c43308ea 0x1c2438686210dae) (w 0x188435f4aa784aa 0x2a661128a989587 0x1f9a562c063082d 0x2b2617d8ac793da)) (q (w 0x236a565c55b0b05 0x28c4844acd814a 0x9641da4acf814a 0x6444734ad184aa) (w 0x7ba569c199032a 0x2b5e0ca8ad58146 0x1622566cacd12a1 0x7ba56cc4850912))) (q (q (w 0x1bb44af4adb815e 0x1bb44d54add923e 0xcc423a4adf924e 0x17fe52385fe95c3) (w 0x1192571c6d30d7d 0x64c0f44ae5950e 0x2ba629d8a7895cf 0x1442575c8370fb9)) (q (w 0x261c53c4aed895e 0x2bbe297853b12ca 0x24ac49a8ae9125d 0x1b4c3824ae99242) (w 0x2bce1db870895e3 0x112457ac33708f1 0x124c3a687c295ef 0x95412c83ac8e9b)))) (q (q (q (w 0x15dc0e3811a95f3 0x76c45d41c7871a 0x1e663cc87590efe 0x144428580650161) (w 0x2bf61c083ac95f7 0x1b20e3c0f1038d 0x2bfe27685c70346 0x2be41448afd1559)) (q (w 0x2be626c85a6955b 0x2bf614486810c79 0x22aa580c2890615 0x2522581c421083e) (w 0x18fa582c8a7083e 0x76a583c4850916 0x241c00c4b0993d2 0x2b4400c4b0b91a2))) (q (q (w 0x6e408d4ad195b2 0x620dcc0f30aee 0x46a471c96511c6 0x188435e4b0d8706) (w 0xb1c1834b0f8c36 0xbec50781da9623 0x2c562aa85829627 0x2c5e1c286af06d9)) (q (w 0x2c662188357081d 0x2c6e30e86210e0d 0x1a3458ec7591021 0x26b42dd8992963f) (w 0x127c2a54b21913e 0x20fc4004b238936 0x109c15e83fc9003 0xfc413683ec907f))))) (q (q (q (q (w 0x9ac13883ee87db 0x2c96188846687e3 0x35a593ca8708cd 0x7a2594c05d00c6) (w 0x2cb60978b2b8436 0x2cbe3928a6308c5 0x1162598c2b10991 0x4e400c4b33870e)) (q (w 0x187c33b4b35827e 0xdfc1c38410966f 0x2cee51d83fa9673 0x20bc3a34b3d88c6) (w 0x98c0028785167f 0x2b4c04b88549683 0xc3434c4ad38332 0xbe43ca84649687))) (q (q (w 0x1d243a380048f2b 0x1d2641a880e8e8f 0xb325a2c19311d1 0x20dc3cb4b4785ba) (w 0x22225a5c7ab1693 0xff25a6c3b90776 0x2d462318b4f9476 0x2d4e4a582bd1231)) (q (w 0x1ec25aac52b0949 0x1984393475d8eba 0x2d5e213889c8f63 0x7b25acc7a91065) (w 0x17043904b5b8156 0x1d663ac87b896bb 0x20425afc2b50615 0x17342e847598eb2)))) (q (q (q (w 0x204609485808ba3 0x20163d688131009 0x2d8616f82e5060d 0xfea5b1c2a1060d) (w 0x20141fe435186a2 0x20dc40148058cba 0x1a46348867496cb 0x1d5c20c87ab07f9)) (q (w 0x1eae50482f88eaf 0x1cfa401cb491005 0x12242d74a098aea 0x20bc3e84b49890e) (w 0x20bc3e647d18f82 0x1f3624984d10f82 0x29c25b3c22d03d1 0x14bc3014a718b8a))) (q (q (w 0x2ac0578b0a96d3 0x2454188885c96d7 0x2dbe179831316db 0x1c9a5b6c9d916d9) (w 0x19043824b718cc6 0xef61de895e96e7 0x16ba5bac4a70b0d 0x1a2a5bbc7150ab2)) (q (w 0x12bc2894b798cc6 0x19fc53b4b7b8cfe 0x2df62e384a494ef 0x142a5bfc427112d) (w 0x2ac5664b81894e 0xdc2c34acd92a2 0xd325c2c0331707 0x4040d34b8784e2))))))) (q (q (q (q (q (q (w 0x2d0e3308b429713 0x12925c5c26b07e5 0xe2c3734b8d8ade 0x2df25c7c7050e1a) (w 0x9ac1a44b7d8b8a 0x1b1c38243498696 0x1904386434b8c82 0x2e4e156870c9723)) (q (w 0xc2c161834d0552 0x14a40d24b958612 0x1a0c0578512834b 0x19ec297850a972f) (w 0x1e7654a879c9733 0x21ae43b886b0031 0x2a5623d838708f1 0x124c0028b3f0f81))) (q (q (w 0xda41c084768f83 0xe3c3744b3f946e 0x111c0e44b9b8e6a 0x15bc3024b9d80ee) (w 0x99400c4b9f8b06 0x11dc15483ee84cb 0x14ec2524ba188f2 0x1c143108b8e9747)) (q (w 0x2e9e04881ea974b 0x18125d4c3630769 0x28f25d5c60909e6 0x105a5d6c1eb01f2) (w 0x104a5d7c74306c6 0x2ece3a18bb18866 0x2ed623d82e508ed 0x2ede048822b03d5)))) (q (q (q (w 0x17a62f4849f0bd5 0x144a2f5c5210bf9 0x1fbc40a4bb980d2 0x2ef62ac85829777) (w 0x16ac5dfc5750d79 0x89c55d4bc18aae 0x1c1415887089787 0x13cc27d80da978b)) (q (w 0x2f264f885f8978f 0x13b42d54bcb83ae 0xd8c3624bcd8b5e 0x20dc3bd4bcf8e2e) (w 0x130c25e863c97a3 0x169c03484dc97a7 0x10b42314bd58b56 0xe1435986e497af))) (q (q (w 0x181411b854497b3 0x2f6e24f849b0c06 0x15ea33bc4f90ced 0xcf434b4bdd8afa) (w 0x2f86331865897bf 0x2f8e01584c10095 0x11da5f2c6470d35 0x2f443ee4be78462)) (q (w 0x5f42ce89e70fbb 0x14d629a8ba297a3 0x1a6c34a82e90ced 0x2fa633684a49747) (w 0x75a5f5c9f10bf9 0x1c5c3a24bed82da 0x21040fa886497df 0x2fce387873897e3))))) (q (q (q (q (w 0x38406e80250095 0x2fde257858897eb 0xc2a5fcc5b70b39 0x2fee3418b6396c6) (w 0x2ff6288802f15f5 0x2ffe03480610a1d 0x30062cd8a670bf1 0x1fb2601c22303d9)) (q (w 0xd8c35f47ed9776 0x30160c281ea9777 0x22425f5cbeb03ad 0x7fc10588b10302) (w 0xa143258638980f 0x302e2c985f89813 0x11da606c33b08f5 0x7fc4364c0f8896))) (q (q (w 0x1f2e3e584929823 0x118c609ca630e4d 0x76a60ac421042e 0x14542fd4c17810a) (w 0x306e0f881ea9833 0x30762bf80350b05 0x17da60fc42707f5 0x11d2610c6870fda)) (q (w 0x27c4584c23867a 0x27c40ec4c259092 0x30a61eb870c984f 0x30ae42482031161) (w 0x13e4616c4f50c05 0xeca618c4a5185f 0xf3c1d64c338552 0x18e4151870c986b)))) (q (q (q (w 0xa1431c4c378c9e 0x1f163e284929873 0x30ee34387490e41 0x27ee31b89fb0c7d) (w 0x2fca61ec6470e09 0x30444584c3f8da6 0x6459a81291823 0xffa620c90711a2)) (q (w 0xec06c4c4382fa 0x1f263e48492988b 0x1af436283850dd1 0x31261168baa988f) (w 0x309610282191849 0x7b40bf80970031 0x22444248181166a 0x84410c8a4f1162))) (q (q (w 0x241c46881f1040a 0x1f463e8849291a3 0x16ba3efc7ef0fbd 0x44c2bd4b35833a) (w 0x2fce2eb8bf29897 0x11d2626c4350821 0x12bc2bf4c4f8562 0x314e5ac872498a3)) (q (w 0x119a62ac6470d29 0xf4c3844c578772 0xa6152802898b3 0xdb2152c0f51619) (w 0x954147436d84b2 0x1b9631086e4851f 0x1842373c6210dcd 0x9641b5461184b6)))))) (q (q (q (q (q (w 0x1586244856086d7 0xb32164c2570591 0x95c16542cd84ae 0x1b8e31086e28597) (w 0x28aa1b4c25906d1 0x18843744a2b8c42 0x137e24384de8dd3 0x137233ac61f0ce9)) (q (w 0x121c26d44dd890e 0x195630e865489b7 0x19ca338c61f0ce1 0x96451b46738c3e) (w 0x2c3612c8b16946f 0x2daa58bc45d16d9 0x95c5a34b6b814a 0x2db63108bd8968f))) (q (q (w 0x13425cdc5751735 0x1854322447f88fe 0x191630c86d089a3 0x199a1aac25106a9) (w 0x12042a746678c2e 0x9f6126827c8a9f 0x2c52129c2530c1d 0x187c348460f8252)) (q (w 0x1b4612c8b3e8d23 0x289259fc7151781 0x11ac5564a2584a2 0x2f062ec8bda955b) (w 0x2e5257fc5dd15fd 0x1d440024b958146 0x1d4e3a980048ea3 0x123a5c74b0009)))) (q (q (q (w 0x1e1413140058e9e 0x1e163c382628e9f 0x98a3c3c78904c5 0x1f0c24942638f16) (w 0x124e3e384928f13 0x1bc23c5c8250de1 0x209c37847c39042 0x208641486f08f8f)) (q (w 0x1dca378c81f0de1 0x20b43b84773906e 0x1da640987688ee3 0x1db23bac7ef0ee9) (w 0x1efc3bb476d8f7e 0x1d9e41787668eef 0x1bc23c7c82f0f1d 0x20c43f946f1905e))) (q (q (w 0x1d2e418874a8f7f 0x1e223c2c8310f09 0x208c00247899062 0x1f1641187c4800b) (w 0x1e1a3f7c80b1011 0x202c24947879016 0x1d863f287608927 0x1f223a8c7e50ea1)) (q (w 0x1ecc3b247c98fca 0x1e963d987a48ecb 0x623a9c7b30ea5 0x9a400c425584aa) (w 0x96e12d801884d3 0x6212bc2570031 0x99c00c425984b2 0x1ece46e801884cf))))) (q (q (q (q (w 0x623f2c8eb0031 0x23e400c47f3915e 0x202e47a80189013 0x62409c88f0031) (w 0x23c400c481f91fa 0x6642380189047 0x9da005c00b04ed 0x5413b40118022)) (q (w 0x9de46f8276802b 0x94e309848304a5 0x1842241c96f11d9 0x15c45b646118c36) (w 0x209e3108b9a904b 0x1eca12dc48b04b5 0x25b43f2447d88fa 0x9de4b782768f67))) (q (q (w 0x1fca348c4f50d21 0x25e440447e59172 0x20264ba880a8fe7 0x207a405c8991025) (w 0x25cc411481392fa 0x664288018903f 0x180a411c4fb15fd 0x12cc12c482989da)) (q (w 0x5cc60f482d8206 0x20c61d38a36905f 0x96241bc70f0e89 0x118a423c0110016) (w 0x19c165488f883e 0x104416f82ca915f 0x3c08088dd882e 0x23ae1fb865c91bf)))) (q (q (q (w 0x2efa476c7590d15 0x15c436248f18ade 0x19e43a248f58d7e 0x142c03284de91f3) (w 0xba459b48fd8a22 0x24224b6c6950d36 0x1f742cf496f98a2 0x1cf4176867492e7)) (q (w 0x25ba5b6cbf315ff 0x241c48884a50aa6 0x2efe2a98c509737 0x145429889d90d15) (w 0x2f6e215875497b3 0x72a5f9c6d51879 0x307e0c081eb00b2 0x1c9a62dc44708f1))) (q (q (w 0x1d642324c5d8ebe 0x27645ec8c5f8842 0x1a2a630c531120a 0x13b453b4c63963a) (w 0x319e291860318cb 0x2422634cc1308c9 0xb2a5cdcb9b18ce 0x23b42324c6780c6)) (q (w 0x31ae3a4872291db 0x2422636c67f0e89 0x2c2a637c4cb14ee 0x31c600880150016) (w 0x69a639c54d0d81 0x4dc1d74c758012 0x191c5d14c7786ca 0x27861a789e098f3)))))))) (q (q (q (q (q (q (q (w 0x1a6c330830d18d1 0x27f2634c6470d2a 0x10dc39f4c7b8e2a 0x180c27589fc98fb) (w 0x16224fec5c70e2a 0x12cc2c44c7f8aba 0x320e33d87449903 0x2462642c6290e89)) (q (w 0x2e6c643c9170dd6 0x20f43de84689913 0x20bc353859a88d3 0x27742314c8b8e4a) (w 0x25ba647c1d7191b 0x241c48884a50ade 0x10b4532872492df 0x161a532c6c90b76))) (q (q (w 0xbc12a4c91823a 0x28561a78a149927 0x7b264ac0651615 0x3e45854c97812e) (w 0x16ac0348583183a 0x326e2a88c998b4e 0xd1a64ec2271499 0x327e23d847705ca)) (q (w 0x328619b843308f1 0x2422651c6630d0d 0x1ce2652c7450cfe 0x329e36e8aff95fe) (w 0x32a626581670b59 0x1c22655c54d0b05 0xea42c14cad8d8e 0x32c63868caf8c72)))) (q (q (q (w 0x16ec32086c71875 0xf4c448870d0e12 0x15c46284c3b8472 0x322a65ac7091967) (w 0x2402645c5bb02e6 0x30ee61d8cb78dde 0x1ef423383b71969 0x24144ec8bd9102e)) (q (w 0x7c448986631876 0x2f6648a85310a2a 0x1a3261dc3d3196d 0x276465cc4670eb2) (w 0xedc3208c3b120a 0x246c36e87090e0a 0x2da4298891517b2 0x7c45cd89171212))) (q (q (w 0x25bc30185150c0a 0x32244838911094a 0xfec352872297b3 0x75c3bd8a6b106a) (w 0x10b42a88583023a 0x2244458890502da 0x2f04331822b0482 0x2e6c48b89150a8a)) (q (w 0x1c6448181f10c06 0x241c48884a50c0a 0x244c388891b12de 0x32ee6528bd91216) (w 0x24042a886471961 0x322448b8cbb0dde 0x18443a18911094a 0x2e6c6528bd91216))))) (q (q (q (q (w 0x31ac3434cb1920e 0x1c2421386410d8e 0x8e461d88910e1a 0x2da448a866318c2) (w 0x244c481891b1962 0x2f6448587190e22 0x181430181f10a2a 0x25bc5cd8917194a)) (q (w 0xf4c386496f9912 0x5bc2dd859a97b3 0x31861e783469877 0x462644c3d117cd) (w 0x32960e981cf01e6 0x31c2658c0310b11 0x1f442a74c719222 0x32ee09785828fa3))) (q (q (w 0x32f62f085e30949 0x312e36c85531895 0x118a65fc2b302c5 0x198c3904cc1842e) (w 0x85c468886c9987 0x15fc07e856091a3 0x192431b4cc58b0e 0xa3a663c4ab0cf2)) (q (w 0x11e2664c033026a 0x12ac31b4ccb8682 0x333e09a8586999b 0x31c2668c4ab0b0d) (w 0x1a5a669c3e107b6 0x161a66ac6990986 0x12cc50c4cd7825e 0x336e09781e699b3)))) (q (q (q (w 0x31c266ec6db0d7d 0x11ec2228cdf8676 0x24144248a7d08ee 0x33860f88211041e) (w 0x170e3e287e30b85 0x16b42ad818d1615 0x110c00847e38b4e 0x33961a0847a99c7)) (q (w 0x334c4364ce7846a 0x8441058ce1120a 0x4fc0998c1099a7 0x50c6404c119882) (w 0x1c542ac8c989883 0x1ffe3aa87fe9903 0x15fa64cc71511f1 0x291c2fc4ce18956))) (q (q (w 0x296c2fc4ce98e4a 0xed2676c46319d7 0xa940b04cef851a 0x18fc25f863899e3) (w 0x105c21f82ca99e7 0x2ebe5d78bee99eb 0x161a67bc4370825 0xe041b54cf98966)) (q (w 0x161a67dc4170826 0x1de40eb4cfd895a 0x340650c8b0a99ff 0xeba681c18b0825) (w 0xf145144d0581fe 0x23ac2ce4d07863a 0x237e08188de91d7 0x11dc0b181c702c9)))))) (q (q (q (q (q (w 0x342625e8cc4838f 0x12ac6624d0b8936 0x19244b64d0d8936 0xeb2687c4990cf2) (w 0x3c408d4d1186c6 0x1292689c16302ca 0x345e2e98d158b9e 0x1c941db86c70e0d)) (q (w 0x1fa43de883508c6 0x31a428a85fb0fe2 0x346609f8cf898d3 0x2122634c64718d1) (w 0x30444368091042a 0x22c40f48a4f03d6 0xf4c23a4a4f83e2 0x17ec52387269a37))) (q (q (w 0x293a523c5c1084e 0xa3a68ec891030a 0x347e31c8637006e 0xed41d9837f06d9) (w 0x348e09e828d1a43 0x334c1088a7d1209 0x31e633c8c7899a7 0x18da692c6510949)) (q (w 0x19346664d278c9a 0x34a60a18cf8999b 0x2e3a695c3e508f5 0x191c61e8d2d8aea) (w 0x126c3288b8e9a5f 0x34ce1f284769a63 0x76a69ac3e50e19 0x118a69bc0bf0292)))) (q (q (q (w 0x18b41d94d398842 0x4d43868d3b8b0e 0x16aa69fc3d91a7b 0x2c2c2ad8d418312) (w 0x11923f1c7e309ae 0x1c4447c4d438842 0xa8c1d4828e9a8b 0x351e2c3863b0066)) (q (w 0x1c1a642cc850b0d 0x1c326a4c6df079a 0x19346a5c4ab1a8e 0x126c2618b8e9a9b) (w 0x35461b083b49a9f 0x18b42c24d538276 0x1c3438483b30ae2 0x1a1a2c2c3d9026a))) (q (q (w 0x1fac58e87210696 0x1c221a5c7e9106a 0xe3c3734d55879a 0x356636e87049aaf) (w 0x58a6adc64f1851 0x127c4b74d5d8086 0x13ac4144d5f8936 0x317e62f868c9ac3)) (q (w 0x35526b1c34b0bf5 0x30dc68f4d558dae 0x359e2af86c49acb 0x1a7633683390d39) (w 0x17f26b4c42118d1 0xbb439e4d6b94b6 0x35be3f685fa9adb 0x1fec322848f09a1))))) (q (q (q (q (w 0x123e3c387851032 0x48c0eb481985ae 0x13e427785a69ae3 0x35d627984a49ae7) (w 0x1b026bbc3630821 0x1cea6bcc6d706be 0x10cc23a4d7b8cd6 0x343e29a8d0e9afb)) (q (w 0x1c126bfc0070289 0x322a6c0c6d30c9a 0x8740f54c8b884e 0x34744584d83813e) (w 0x18da68ec1ff0416 0x7b26c2c67f095e 0x2124603809f1822 0x7fc10a88b1149e))) (q (q (w 0x27c0f54a4f83e2 0x22c44488849030a 0x7c40ff820b042a 0xea4308863e980f) (w 0x33142c385710e12 0x240433f8c51095e 0x304648b89070dde 0x1c226c3c1391629)) (q (w 0x27fc2c34d898dc2 0x15c425249ff8962 0x161c664863e9b17 0x33262578d850c9e) (w 0x363648485971821 0x363e04d80951615 0x17ea6c8c6dd0949 0x347428a808513e6)))) (q (q (q (w 0x21b4458850b0a26 0x47409a814109b2 0x34a42ad85871616 0x240433f8c51095e) (w 0x347648b89090dde 0x359638683d91ac9 0x2432653cca70949 0x34766c6890b1a3a)) (q (w 0x29dc4ff8c950a21 0x3ec2084c95895e 0x364e3f6868a9b1b 0x161a6cacd170b59) (w 0x31442578c9501fa 0x321e68e8c86992b 0x347624d84a71989 0x32526cbc13b17ed))) (q (q (w 0x43c0824d998cfe 0x366e3648724821f 0x367618b831d0ea9 0x11d4320830d0d11) (w 0xa6c40c4d9f8e0e 0x20661bd86870d16 0x20646d0c5151929 0x1a7c467890f0cfe)) (q (w 0x1c8439387eb163a 0x244c33187e9106a 0x233e11a84769033 0x206648d88191211) (w 0x1912487c3d308ed 0x31c240dc7c91036 0x11dc17282ad0dae 0xf9423d8d350e12))))))) (q (q (q (q (q (q (w 0x293c468886d120a 0x23460f889191212 0x17e26d1c3e517cd 0x321c486881911a2) (w 0x1c3c6364819922a 0x321c40c88d19212 0x308428a8c6e9033 0x1c8439386f511d6)) (q (w 0x1fa43ed8801106a 0x17da475c6630fce 0x245448488eb1b42 0x1c54481890b1226) (w 0x246c3a287430e2e 0x19fc4868c871032 0x19fc64388371212 0x36841a548199212))) (q (q (w 0x244c33189090cfe 0x17ec527886c91d7 0x325435a85151992 0x2454475867f18a2) (w 0x24644848c6d1212 0x15ac40d48eb9236 0x4ec2c1456b86f6 0x1b5435e49038aba)) (q (w 0x1c9c2b58720949f 0x321c475890c8ad7 0x333a468cc8711a2 0x24243768901095e) (w 0x243440c859310da 0x14945aa481991a2 0x14ae2958b808a4b 0x1a6a468c55d0b05)))) (q (q (q (w 0x12bc47e48eb8552 0x2e0603481ea96ab 0x154c2924c218a26 0x24444838c51192a) (w 0x129c47e4c6f8cf6 0x31be63789089b43 0x11e26d2c38106d1 0x192c5ef4da7843e)) (q (w 0x36ae1b384169b53 0x206640c8c6f190d 0x17f25c6c4ed1719 0x366428a86870fda) (w 0x305a637cd850c82 0x47440b85130f06 0x15fc2c386870b4a 0x361463786410be6))) (q (q (w 0x242440c890d095e 0x244c48a86630e86 0x243440c85b71216 0x244e3238d848be7) (w 0x16a248ac6eb1232 0x1962283c5890a0e 0x2454484447f88fe 0x245c48386110be6)) (q (w 0xb467c45f39236 0xcc3f184a48cb3 0x32542c3863f0986 0x19fc2578d851936) (w 0x16c448889070c22 0x16dc48585c11122 0x242448688191236 0x156c28345f38be6))))) (q (q (q (q (w 0x32da283cb6b0272 0x61428381ef0282 0x22c448b89090b62 0x22442db890b0be6) (w 0x243440c891b0b82 0x141c2d88c808a0f 0x206448d85b71216 0x157c6a04507921a)) (q (w 0x304448c45f38e2a 0x31423f1c9170dd6 0x2456257858701fa 0x304608080f917ed) (w 0x242260bc3a90e11 0xf9c38647e38fc6 0x1842894c6f8c9e 0xcc2698a7f1616))) (q (q (w 0x326c48a8587094a 0x361431f8d990986 0x244448384af0c22 0x1f8c38888190b62) (w 0x3206484867f0a0e 0x321e33f84a91a4d 0x320264ac2a1051d 0x1c1a283c507106e)) (q (w 0x19d2640c64f07ae 0x19fc2834c9b893e 0x1fb434645079212 0x349e29085eb196f) (w 0x18443758cc91231 0x301c4368917120e 0x246c2db890b0a0e 0x3326484890d1032)))) (q (q (q (w 0x35061018c051161 0x3326484867f1991 0x169c57c85011a01 0x149c29684a50aae) (w 0x363c5b58c2a8a03 0x13642588b0a96d7 0x17cc5b5850f0a22 0x242c2e088911992)) (q (w 0x20642d8891b0b6e 0x143e484890d0a0e 0x244448385011091 0x1c542838c0710da) (w 0x17044488cc90be6 0x246c2db890b1212 0x140640c85b1121a 0x143a603c1f11a81))) (q (q (w 0x141c5b58c070a02 0x16c42e088910be6 0x246c2db890b1992 0x19fc484890d1032) (w 0xf841a345019212 0x29f42258be708f2 0x85410c886d120a 0x20dc280450f9092)) (q (w 0x7c466948498fc6 0x140452188489217 0x1cf41c58cde9093 0x112c53e847708f2) (w 0x2c2c6128a1696d7 0x22c46c1817f0302 0x241410b820510da 0x242c44881f116d6)))))) (q (q (q (q (q (w 0x19ec48588910a1e 0x7c428088490e86 0x243440c85b10a0e 0x69430445019212) (w 0x24444848d5f0a0f 0x140411b850f920e 0x129c2ae857e9033 0x224651084109093)) (q (w 0x180a458c12902b9 0x14046af890b834a 0x285e48389111212 0x1402585c13703d1) (w 0x27fc57d450f8a1e 0x25bc2878221094e 0x357c0d28a170bba 0x241c48889090a02))) (q (q (w 0x31942f6450f9032 0x357c0d286030a1e 0x140448489071222 0x206653483fc8a1f) (w 0x142c50bc5a10afd 0x24246af81a5094e 0x171c4b789071222 0x357c0d286030a02)) (q (w 0x143c48489071222 0x143e484867f0a02 0x25be2ac84a70afd 0x3682534c34f0759) (w 0x6943f18b9b0932 0x242448389111abe 0x1f8e484867f0a02 0x143c3f185c90c05)))) (q (q (q (w 0x24242808d5f034a 0x1c22280c911120e 0x1b6c39e450f8dbe 0x241e5fe863e8fc7) (w 0x1cea488c715171d 0xc3423a4b6b85d2 0x14846c985ea980f 0x30ae1c78706984b)) (q (w 0x31962e0820f19d1 0x7b265bccb70bf9 0x27c0f64cc9825a 0x20e278808299a7) (w 0x166a278cb910d19 0x19043464cdf82e6 0x34063868b1d19d3 0x350601980fd04a9))) (q (q (w 0x23526afc4b10b0d 0xf1c4994d8f82fe 0x366603382569b27 0x36b62db8a5d1a85) (w 0x1c9a6d7c42d1269 0x6046c74db1884e 0x36ce3ac8b789b1f 0x36d62c983c719d9)) (q (w 0x36de0ba81790ea5 0x10a423183790e49 0x10845a78d4286f3 0x36ee09085949b73) (w 0x36f60bb817b0ea1 0x36fe2ee85d90949 0x1c5c47c4dc18c06 0x5400888d49b87))))) (q (q (q (q (w 0x36bc4494dc59256 0x32526d7c5dd0bb6 0x2fda64ac02f05fe 0x2c6e24dc78aba) (w 0x372604c83089b8b 0x144a6e5c333060d 0x2d1c1854dcd814e 0x8840f54b478612)) (q (w 0x14426e8c1831b9f 0x13ac26f4dd3815e 0x6540c888d49bab 0x37164958dc49baf) (w 0xcec6ecc3e108f5 0x316e19a8c5a9bb7 0x11da1b3c3670821 0xaac5f14ddd8886))) (q (q (w 0x37125f1c0d901ba 0x2fd26efc4470886 0x378607082b3098e 0x248446a8a211acd) (w 0xd7c36b86be9acf 0x379601885869bc7 0x8a423d4de783da 0x10cc2188dc49bd3)) (q (w 0x104c07f840e9bd7 0x37be0b9883e9bdb 0x37c61ed83e11b89 0x22326f9c16f03b1) (w 0x2d645b84df5841e 0x14325acc427107e 0x16aa04dc4b10136 0x2dc2258c7110ba2)))) (q (q (q (w 0x1c122ffc5210bfe 0x19843454d2d9a5a 0x15fc6a085869bef 0x3ec01682589bf3) (w 0x2cd638c8b349bf7 0x28ba6fec79d05f5 0x1eaa517c50b0a56 0x11923d5cb79057a)) (q (w 0x3ec12c4dff969e 0x16b42b78d749c03 0xe141b44d758b5e 0xeba701c6c50d7a) (w 0x15745024e0587b2 0x37566ea8510940b 0x381e1858067168d 0x1b12573c13915cd))) (q (q (w 0xe143624e098ab2 0x2d02705c5590d7a 0xda43624b4185a6 0x350a705c5591c16) (w 0xeca6d9c3211b66 0x9541854e0d8512 0x121c5cb4e0f84ae 0x1a0c5764e11890a)) (q (w 0x30860528c209c27 0x385609f813911cd 0x18dc31f82a7051d 0x38665a583fc9c2f) (w 0x386e20f820d08c9 0xc444d3853310ad 0x65c5a24e1d8626 0x105c218836a968b))))))))) (q (q (q (q (q (q (q (q (w 0xfe270fc7190826 0x200c32e4b4b9696 0x388609c81e89007 0x18fa711c13910d5) (w 0x65c0f54e25895e 0x38a625584a49c4f 0x382a715c4af1c2d 0x13e42f34e0b8e2a)) (q (w 0x2d62716c73d0e76 0xc544264e2f8b82 0x1b1c63586889c63 0x31ae38687090c82) (w 0x3612719cb1b1379 0x315a71ac61b0c3a 0x12bc2c34c578626 0x38e6257863c9c6f))) (q (q (w 0x1c271dc4bf0b0d 0x2292002c0050ec6 0x1cd46ab4763884e 0xbc018863e9aaf) (w 0x38fe08185829c7b 0x368624c86431b41 0x29a267accf50821 0x1d7417b83f904f2)) (q (w 0x4f47004a699536 0x18e2720c3b3075a 0x17640d24e438c8e 0x1cfa723c6091c8b) (w 0xbc40084e498cde 0x5c408481ac9c97 0x1c4c3698bba8213 0x22ec044885282e3)))) (q (q (q (w 0x393e216889e9c9b 0x255445b8203109d 0x394e2ac86bc9ca3 0x226a72ac18303d1) (w 0x395e49d88bb02da 0x251c463816d1149 0x396e18989509cb3 0x1c4c63e4e5d8d12)) (q (w 0x4400587f298fb 0xc8c0054e5f9372 0xc8c72f4e618652 0xb7c1664e638652) (w 0x2c46c4e658606 0x105a733c9430022 0x2ae2734c1990e32 0x1a041834e6b8326))) (q (q (w 0x95c12a83029cdb 0x39be13b80110016 0xc1c18180611925 0x399e00a8e669927) (w 0x104c206871706d5 0x39be00a8e6e9ce3 0x39ce2d1856f0ac1 0x230c00580110fc9)) (q (w 0x2dc273ac8c3002a 0x10b410685bb08d2 0x4400a88da9cef 0x324a73cc9570016) (w 0x28aa649c67d064e 0xc0a73dc6bf11ea 0x13d459b4e7d8cfa 0x95a73fc6970d36))))) (q (q (q (q (w 0x19f418482c30152 0x236a740c3271cfa 0x103a741c191032a 0xa8c1814e85870e) (w 0x88c64b4e878552 0x282650486e49d13 0xed2020c04102b9 0x1c642d64e8b81fe)) (q (w 0xdfc7424e8d8b62 0x282650486e29d0b 0x22aa747c5211315 0x23a2748c5b70b72) (w 0x3a4e49f81950322 0x1a3274ac22703d9 0x15640d34d6f9ade 0x22a42c988649d2f))) (q (q (w 0x267c2c9887a9d33 0x3a7629a869a9d37 0x94a234c4691b35 0x38826cdc7550fee) (w 0x13dc0e94e9f82fe 0x3882750c5dd0c0e 0x28c00c4e218322 0x1372751c0a9013a)) (q (w 0x7ba752c5af179a 0x2b42753c13f0152 0xa1c1da4ea98282 0xf741f1800a9d57) (w 0x24404b8ad09d5b 0x37945684eaf8282 0xc40f74de5832a 0x7ba759c5871d63)))) (q (q (q (w 0x3ade7008eb5816a 0x160a758c13f1d61 0xd9a75cc49f0ac2 0x17044d043678e2e) (w 0x270a748ce91113a 0x18c2094ebb8d92 0x17b275ec19503d6 0x103275fc6051756)) (q (w 0x37ec2084ec186fe 0x1b4c39d4dfb83d6 0x37ee75e8dfa9d87 0x11da3d8c8350f61) (w 0x102c1854ec58862 0x13e433a440b8e8a 0x3b26155815a9d8f 0x31ca765ce2110d5))) (q (q (w 0x126c2f64c738d8e 0x3a445904ecd8932 0x3b3e76686049643 0x2312768c3e308f5) (w 0x3b1c39e4ed38cc6 0x309276ac73b1d8f 0x51276bc593042a 0x1f9276cc583183a)) (q (w 0x18e276dc0990126 0x129276ec7170c22 0xc2276fc5370a7a 0xe2770c02d0066) (w 0x98a00ec4bb003a 0x2fc16a801d0ec2 0x12642a4401d817a 0x127c2a140398a8e)))))) (q (q (q (q (q (w 0xb560338410817b 0xb3618480630599 0xaa4151826b1d0e 0x1526022815c8a8f) (w 0x343a3b0c43708e9 0x1a5a687c49b092a 0x3b963238ee38cf2 0x15fa773c6790d31)) (q (w 0x1a40cf4ee98c4a 0x3bae37788b2833f 0x14d43014eed9192 0x3bc619e87609ddf) (w 0xbea779c71311f1 0xe1c38347998f32 0x129277ac6df0e82 0x15d475f4ef78a7e))) (q (q (w 0x15c40d24ef98c0a 0x1136226873c9df7 0x1e8c13e826106a9 0x8407687510f26) (w 0xbdc17c83f907fa 0x11843da89ed0f52 0x14c1fe40ed857a 0x14e4f687a905f2)) (q (w 0xaf423080ed0f6a 0x14e15e805281db 0x22f2130c2bd0cb5 0x193c31c4efd8b6e) (w 0x3c0673d83ae9dff 0x1292781c55d0d89 0x19ec34d4f058c9a 0x115413884569e0f)))) (q (q (q (w 0x115e1e98d7c88ab 0x3c2665e844f0e81 0xeb2571c70f15c5 0x130c32a4f0b87a6) (w 0x3c3e1e7847a9e1b 0x2c2a788c1410765 0xdb2745c1371d16 0x3c4e1c286b30206)) (q (w 0x180c24d849f0a89 0x2e3e6968b8f1e2b 0x3c5e0c9819704a9 0xebc78ccf130b05) (w 0xeb278dc3d318b2 0x1a045804f1d870a 0x3c7e08085829603 0xc0a790c13b0fc9))) (q (q (w 0x3ec1b64f2380c6 0x122792c3b3075a 0x4d41d94f27898a 0x111c2218e749e53) (w 0x384e0538e129e57 0x39d2791cf230611 0x3932796c33d066e 0x39d2797c52f0a82)) (q (w 0xeb2798c3e307ba 0xc22799cf250806 0x383a79ac2ad054e 0x6445684f378272) (w 0x3ce60a08a27032a 0x35c279dc6531cfd 0x12fc3864d7183e6 0x1c3c7614f3d8afe))))) (q (q (q (q (w 0x3cfe0518b109d87 0x104420982c71c01 0x1e24001827c9e83 0x13443fc87fb0f1e) (w 0x11da001c615052e 0x1fee1f28789886a 0xdc7a1c4c10091 0x22fa7a2c58702c6)) (q (w 0x287e50f88450432 0x3d1e19e83371b89 0x3d2619a833b1b89 0xd1a7a5c5cb0c09) (w 0x5927a6c5351dbe 0x1b1c1c84f4f8222 0xfec3928107069e 0x1dcc5358835035a))) (q (q (w 0x4ac46a4f51884e 0x122c3084f53824e 0x1a4617486908c23 0x355a6a0c4891a81) (w 0x4047394d578aea 0x20e02f80829ce7 0x315233bc61f0ced 0xf446f84c558cf2)) (q (w 0x287e50f8e509be3 0x36a25c6c4891719 0x1c547044da98cf2 0x1fee11887fa9c13) (w 0x1a72728c12d1ea5 0x1c5c6d5469d8a72 0x211e00a88469b57 0x3a226f1c7171bc5)))) (q (q (q (w 0x1d0c76e4e898256 0x389633f8e249dbb 0x20b2755c1431d55 0x1274698482d8912) (w 0x2f565488bd49a63 0x1f42623cb0f188d 0x2469144818902 0x206e30c881a8fa3)) (q (w 0x38aa691cb491ae9 0x9cc7844d758cfe 0x3c261358f3a9c57 0x2db26b3c7171acd) (w 0x19e46344b6d8e1e 0x2dc00380b898d3 0x2e633d852a816f 0x33da295c277108d))) (q (q (w 0x178462548478e26 0x2d5633f8b549897 0x36d2488c7111221 0xc8473b4cf7842e) (w 0x39de17186749b6b 0x3cee4d681f91155 0x1afa4a1c9431ccd 0x32c247ac8f50dd2)) (q (w 0xa1c6904cb1805a 0x3d4e2168b2e9ccf 0x30ae1ee8c2b08ed 0x31d24fcc2d913f1) (w 0x29642fc4c75800e 0x11d27abc5c11eab 0x11d27acc3c9088a 0xf247374f5b8792))))))) (q (q (q (q (q (q (w 0xf246384f5d879e 0x187c34b4f5f879e 0xb41d94f618c3a 0x3d960bf8b0a9ec7) (w 0x4dc7b3c3650769 0x4413b82549ed3 0x3db610588969ed7 0x3dbe31c8cf30ca9)) (q (w 0x2c2a7b8c13b04ad 0x7aa682c1371a0a 0x1c543a24f738302 0x3dde78b8a269eeb) (w 0x127c2b785450c05 0x4b40f44f798936 0x303e10f8c0e9ef7 0x1afa3ffc7ff09a1))) (q (q (w 0x87c6ee4f7d8c62 0x3e0632387069eff 0x3e0e05680a70fc9 0x3e163838385075d) (w 0x219a7c3cf2b08ed 0x547074f89826a 0x9dc73080111f17 0x204a730c3230652)) (q (w 0x3e360058011002a 0x5047064f8f937a 0x3e4e3318c249f23 0x33727cac14115b1) (w 0x28c5134cdd8e1e 0x3e662b885829f2f 0xc24791802d0165 0x3e7633e8ab49f37)))) (q (q (q (w 0x25a661d89690e49 0x9127cfc4c70095 0x10427d0c5330a5e 0x10c41388b19115e) (w 0x3e8e09a83ae9633 0x39ea7d2c717081d 0xa146884fa786c6 0x19ac5048d7a9f53)) (q (w 0x26e436489be9af7 0x1b2472f49bf937a 0x4400a881314de 0xbc24dfc9bf0016) (w 0x2fa040c6710102 0x2cc730476b8ed6 0x5412d4fab865e 0x3eb630d800b0022))) (q (q (w 0x9527d7c3570a55 0x9dc0088fb1802a 0x3ed61918d7c9f67 0x267a7dbc5710dcd) (w 0x37e27dcc8a90b76 0x156460e4fbb8c5a 0x5ac0b487529f7b 0x2dc43a48b7882d3)) (q (w 0x1d2633e8dca82d7 0x105c209843d1f5d 0x10e41ab840c9b97 0xcd419d8fae9f7f) (w 0x3e961b18fa49f83 0x10d47e1c1870819 0x3f1e09d83ae9f8b 0xd8c6888033075d))))) (q (q (q (q (w 0xa0c7d783ae9f93 0x36743e54fcb8066 0x3f3611a83469b3b 0x1f927e7c7130e75) (w 0x28247e74fd180c2 0x2094739873c9413 0xbc27e9c3a70b06 0x3aac7904fd580b6)) (q (w 0x1c4c7638fce9e43 0x282464d86e49d8f 0x3d8a64dcec70e26 0x130c3864f63805e) (w 0xd8c1ab86e69faf 0x3f6e1b08fc69fb3 0x28227e8c02d1fa1 0x21127eecc9b05d2))) (q (q (w 0xa241d64fdf862a 0xecc1428fae9fc3 0xa1473a4fe3875e 0x1c927f2c4330862) (w 0xeb2639c59b18e6 0x10c473a83cf1fca 0x356c4654fe58866 0x10c473a88c90dd6)) (q (w 0x3f967f283630866 0xf8c7f3c64f0e19 0x10c473a8ab31fd3 0x71a7f2cfe50866) (w 0x8fc23d86050556 0x3fb611f847a9fd7 0x3eb27f7c3e30e0d 0x3eb2743ce851d0e)))) (q (q (q (w 0x3fbe3838fef07ba 0x3fc61e683d71f59 0xb8c7f9c6810595 0x1c4c21d84109feb) (w 0x19c0358b769fef 0x386670c82f89ff3 0x388a7fdc3e90e11 0x544354ffd827e)) (q (w 0x220400588810022 0x44005881e9fff 0x37b24d8c9b1002a 0x2c12b50018582) (w 0x3eb447a5003802a 0x238a802c3d3079e 0x261c00a80110016 0x40260b6889ca00f))) (q (q (w 0x1d6c805c1d91436 0xaf44018a1ca01b 0x403e1d68f469007 0x403a808c713081d) (w 0xcdc13b82550dde 0x54008800b1cbe 0x188436986df0a56 0x11d419b8c231f02)) (q (w 0x2b8c3778e5e9847 0x38cc00a8fad0a56 0x308c22284490de6 0x403c1d68dc4a01f) (w 0x14ac00a800b04aa 0x9dc3798e330022 0x403e61184450892 0xfec15e816d1145)))))) (q (q (q (q (q (w 0x402c3bd8a6b07f2 0x1c1c3998da8a027 0x1cce8078c230ca6 0x2012611c6d30e0d) (w 0x5f48044805857a 0x1224242857e9b53 0xf4c3778dc4a01f 0x4400a800b0fe6)) (q (w 0x3eb430f852b15c6 0x1ccc1f183dd0cd6 0x405e33c8d1ea02b 0x3f3a80cc4372021) (w 0x191c80b501b886e 0xf4c80fc2f3203b 0x1ccc1ee83e31f5a 0x19f47b08e6ea043))) (q (q (w 0xf748108c710662 0x1402638c73307c6 0xcdc77150218cfa 0x1124399873b0e06) (w 0x24b2399d01518e2 0x1a5a771c91d057a 0xcdc39987430c8e 0x204a399d01518e2)) (q (w 0x5400587f30dd6 0xcdc310838b0022 0x1ccc5ef86970e82 0x405a638c70f0e86) (w 0x3e363088f8d0792 0x397a80ac611202d 0xf24811c0150dd6 0x239a7c6cf8d202a)))) (q (q (q (w 0x2c40588e90b72 0x23a2812c011002a 0x409e00880150016 0x40a6107820b1081) (w 0x187c15483311f19 0x3e341518638a057 0x1bbc4994f8d8c22 0x1bb4498502d939e)) (q (w 0x221a816d02d0dd6 0x1bac4d5502f8dd6 0x3d7481650319352 0x3d7630f87431f1a) (w 0x3e360b9817d1119 0x40ce4ce86eb133d 0x3d7281ac16f1129 0x1ccc638866b2056))) (q (q (w 0x1cb434b4c718e1e 0x40ae3a1846b1ebb 0x40de0fd81ff10ad 0x40e617c8a0f1435) (w 0x22442c902310c1 0x2bbc81b90332072 0x1c3c38887331e5a 0xaf47ff8341061a)) (q (w 0xcdc38989431362 0x40ee0088018a047 0x21481ec14103d9 0x409e4d19026a07f) (w 0x17dc563cac705f1 0x14542d88593207e 0x17dc57790268bef 0x3ffc15e90231f1e))))) (q (q (q (q (w 0xf247af89b11286 0x2f7c389873307a2 0xcdc1988471061a 0x31c439586950d2e) (w 0xcc468f87432056 0x31c43958bdf0d2e 0x1c3c30887432056 0x1d0c7ae84748bef)) (q (w 0x1bac4d44aef8bee 0x31c6222847697bf 0x386272fc0151cbd 0x3d7615e8f8d1e5e) (w 0xcc419e870f2029 0x1bac4a54f5f95de 0x1d6c6f950159292 0x8e445a88950112))) (q (q (w 0x111423b81f1045a 0x29ea3adc84d1286 0x29ac55283ff1436 0x29ee17d87970f36) (w 0x3e3453d84af1c99 0x1d6c31b81f10472 0x1c3c308863904f2 0xcdc19885010e86)) (q (w 0x2bbc186833d0682 0x1a5253dc7130bee 0x111439689b11eba 0x11dc396c4190896) (w 0x18e413c875b14f6 0x14043a1870f0c22 0xcf41a083370662 0x1c4c2fb8aef061a)))) (q (q (q (w 0x11dc397860494f7 0x1cb2397c5f7045a 0x140419b830d0e86 0x1cb6577833d0662) (w 0x3d762978f2f0f31 0x3d7434a872b0c05 0x474396847703e2 0x1cbc53d834f075e)) (q (w 0x1d0c31c82790eb6 0xd04186870f0c22 0xcf41988501066e 0x1cae38985f715de) (w 0x1064225900907f9 0x7c411c900a8e5b 0x29ac552872d08ee 0x22450e87970f36))) (q (q (w 0x215415e872f117a 0x14043958999127a 0xc342fb87110e26 0x1cae57783310682) (w 0xeba396c0892071 0x1cbe1ff834f0282 0x3c423adc79714d6 0x1d6c53dc2f704f2)) (q (w 0x22fc607889f02e6 0x111423b81f10e5a 0x215c813890d057a 0x1cac4c9893f134a) (w 0x17dc38887131ebe 0xcdc1a0833d061a 0x29ea395caef0662 0x1cbc15e87ad150a)))))))) (q (q (q (q (q (q (q (w 0x1bac453472f857a 0x1cbc0b9875b9152 0x1bac4e2472fa02e 0x1ccc39787ad9386) (w 0xcf4186870f0c22 0x303c57783310a02 0x1c3c39990150bee 0x1c4439990330e26)) (q (w 0x80c39645f78e1e 0x2324486c2bd0e5f 0x232a53dc9c310be 0x1bac4e28861121a) (w 0x40541a0830d14f6 0x1cac28085f72066 0x1c443878aef0662 0x18e22fbc7330e26))) (q (q (w 0x14cc783472b8cf2 0x3c1e25e89d495df 0x7a27aec22908f1 0xc4c2324f5f805a) (w 0xee40fe8462a013 0xa5e14b84d0a02b 0x1c1ef83cd0289 0x2245845017801e)) (q (w 0x1e9440e50238622 0x19161ba83550c8a 0x31e26280c70091 0x1e96310861d0e09) (w 0x207603180591c95 0x27665b789d912b5 0x1ca630287291df1 0xd12609cc131451)))) (q (q (q (w 0x198c13043458552 0x3be619784789c97 0x122c2448497188d 0x10cc1628fa4892f) (w 0x10b42dd8968a057 0xf7c1f3900692d3 0x41061b186c0a07f 0x1822821c33508f1)) (q (w 0x9c45c55045844e 0x411e40c859c9717 0x1bb420d83c101d9 0x2240ec40ed8dd6) (w 0x7aa824c17d0783 0xaf4396504b845a 0x413e2de87c8a09b 0x7a25edc42917b5))) (q (q (w 0x17d45b84dfb9bf6 0x413e2df904e8beb 0x3c925a5cb4b05ed 0x1b3c6cd50518d3e) (w 0x2cfc25246c98d92 0xbe4010827c8d9f 0x12e42fe402185ee 0x360a343c51b0d0e)) (q (w 0x16f43e64b3f8306 0x2dc434385b70b7e 0x1eec41a8b1d14b2 0x198c23287b70f72) (w 0x360e03981c88f9b 0x826cdc17f1571 0x75a3c7c74f0f1e 0x59c6135053823a))))) (q (q (q (q (w 0x24c58850558bf6 0x415e2db85fa9623 0x2e9a82cc0a7060d 0x13646a0505b8302) (w 0x417e37b8724a0bb 0x2cbc41d86ff1ea9 0x1bdc6764f558e4a 0x197a676cf550df2)) (q (w 0x1ea440083fd1952 0x5e60bc87469953 0x119277fc2811dfd 0x18225a1c7271686) (w 0x176476f4f558a62 0x418e30490618c0a 0x419639386570b39 0x31ca833cbf30a69))) (q (q (w 0x1d12639c83515d6 0xf6c5f350698cfa 0xe3c22c506b8886 0x1b5c1ee8708a0db) (w 0x415e2909056a0df 0x1f02838cedf0c11 0x15b4072801f096a 0x17ec39284e5009e)) (q (w 0x6b40ec81d70bf2 0x2a9452c8833035e 0xfec3d787a90eea 0x13e213816d0b82) (w 0x3960be85b719fd 0x367225ac2e70391 0x33542e844e58a2e 0x1dd62dc8cde8adb)))) (q (q (q (w 0x1cf23e0cedf0c15 0xfea6cec70f0da6 0x3762839c463072a 0xe741fc4dd9844a) (w 0x1984130507585ee 0x27b43d49074a0ef 0xe541cb8b4aa0eb 0x108483a87b51452)) (q (w 0x2bbe1a08aee9453 0x11da0bac17502f1 0x16dc392417987ba 0x41d618682fa9697) (w 0x1a2c34484b709a1 0x1812268c2d705b2 0x184431d507994f2 0x41f650782f8a0f7))) (q (q (w 0x19723c5c4930f15 0xaf433180530f9a 0xc4c23287b51002 0x19b469240538842) (w 0x3bda32ec6990d36 0xaf41fc45398a72 0x3c8c7708e008cdb 0x1f361448e0d075a)) (q (w 0x1ea44f38a1507f5 0x5f423287b513b6 0x30e61588c38942b 0x14fe324853f0d35) (w 0x1a22692c22f039d 0x19343864ef78dfa 0xeb2840c3d920ff 0x1a22841c381070e)))))) (q (q (q (q (q (w 0x9fc79246f58dea 0x421e36f8f24a10b 0x3862844c23d0c09 0x1ec0e94e19857a) (w 0x16dc5e49048a117 0x14416d8004a11b 0x1c9c08f812109d2 0x20d45f681af07fa)) (q (w 0x1fa43c187770eba 0x160b684270fe2 0x1464e985b7133d 0x340a16dc9f30bf9) (w 0x62c6e54d03858e 0x105c16f845aa11f 0x22458950918822 0x14844e650938622))) (q (q (w 0x2fee0538bfaa12b 0x226a84bc0891489 0xb947725099885a 0x2b4185509b85da) (w 0x425e1889096a13b 0x12284fc647125d 0x3a3c42944c7898e 0x2f2e0b78bca9d1f)) (q (w 0x3f62850c08d1b79 0x16dc4c050a38aea 0xaa418450a58bf2 0xb041928306a14f) (w 0x2d346c9886ea153 0x2d341de88729b27 0x2d36323870c877b 0x400e13b80112005)))) (q (q (q (w 0x3f3e310861f1f9d 0x42ae00a80110341 0x496092874b0edd 0x397a3a5c5b91795) (w 0x318c3bf476f9372 0x318e12a83ac9797 0x397e43185b710a9 0x2332856c4f30a85)) (q (w 0xe8417d4efd9dfa 0x27321d0c7b513da 0x266a857c8a5085a 0x282a858c8a502de) (w 0x400c20b4a5b94b6 0x1bb449250b38a56 0x1bb449a50b5933e 0x1bb44c750b793a6))) (q (q (w 0x42ee37688a8a173 0x232285ec6eb13a1 0xedc38650bf8dd6 0x26040b9889aa183) (w 0x43161428f24a187 0x119c13c83b70765 0xbd41fe50c785f6 0xbd63dd87af08ca)) (q (w 0x1d3a85dd0bb1125 0x18da14ec747053a 0x73a864c48b090a 0x240d050cb80f6) (w 0x3ebc7fb50cd800e 0x66c4714ff78022 0x5481d50cf833a 0x1704453503b8016))))) (q (q (q (q (w 0x22a421689d2a1a3 0x1c00481a8a1a7 0x435e36e8708a1ab 0x72a865c44f2195) (w 0x56a86cc5cf0226 0xc4482650db8222 0x6340c488e2a1bb 0x318e12c8c62a1bf)) (q (w 0x26325a9cb531389 0xf546ae50e18dd6 0x438e2db8cec9abb 0x936127824d05f9) (w 0x276c53587b520e5 0xd6c7d150738ef6 0x1bb448e43cb8796 0x439e03980d8a1cb))) (q (q (w 0x43a610882191085 0x43ae1ef86d70e11 0x1042876c57702b9 0x10e473a50ef86be) (w 0x198c4c550f1887a 0x203467450f39312 0x248c1dd898ea1eb 0x43de08981648777)) (q (w 0x4400580151015 0xf9c3278706a1f3 0x2c00a880887cf 0x16dc4cc50fb8022) (w 0xbac0e550fd938e 0x1b5c7c050ff88a6 0x1c1e36b87069f03 0x310a880c1f9112d)))) (q (q (q (w 0x19a462a4c43857a 0x44161768696a207 0x133e0bd84cf0b3d 0x400a883c18b11b5) (w 0x11246bd510985ba 0x442e0b681d89af7 0x443645d904910a5 0x3eb2887c3371f59)) (q (w 0x3e3a888c449088a 0xf6c1f08df10dda 0x16e43bc8df2a227 0x445632791108ef3) (w 0x445e0fc82031085 0x446622484451f1d 0x446e13884451da9 0x11e27efcfdf118d))) (q (q (w 0x37bc4cf511d8476 0x252c4e289d31152 0x44860b6883ea23f 0x252c4e988a91196) (w 0x44966f98980a247 0x24ec893ca1d1311 0x3cee79d88cca253 0x44ae4a382bd1381)) (q (w 0x216c43187ab10b9 0x286c466512d909a 0x33c47d1512f929a 0x29b41fc4cf1826a) (w 0x9c41a3513183b6 0x8ec672513384da 0x445c6fa884499cb 0x1bac53d89489beb))))))) (q (q (q (q (q (q (w 0x23343d588c694f7 0x38c44a35135916a 0x262c18a88529c63 0x44e60fc8beca26f) (w 0x444a3d8c7b10d31 0x1bb44a5511387ca 0x8ec6ed513b923a 0x44fe0fa889ea27b)) (q (w 0xc54426816d1085 0x20bc45a51419cb2 0x2604897889b224a 0x1e5c3cd8a6b154a) (w 0x13c44d51259c9a 0x449417d512f9322 0x261489751259c9a 0x4134430512f92c6))) (q (q (w 0x45162199042a287 0x42328a3c11d2271 0xcdc23a508d8406 0x39c2b38644a293) (w 0x20bc61d8c8b0e4a 0x29ac5758835035a 0x7d46f9877b0ee6 0x21ca073c4270112)) (q (w 0x219a2b3c20503fe 0x272a322c205042e 0x3e3a61dc92f0dda 0x11dc19a833b0792) (w 0x2c4734c8b88f2 0x22a2473c0150022 0x21928a5c99f0e96 0x22328a6c1ff03f2)))) (q (q (q (w 0x453e8a688670416 0x11dc23a83410489 0x26d64da90faa2a3 0x43ee43c8593131d) (w 0x252a473c99711cd 0x164c7c751538b26 0x455e87d85f8a2ab 0x34de3c1876d1a6d)) (q (w 0x3d728acc3cd0a1d 0x400c80c515b866a 0x45767e78faf2033 0x210a8afc8592075) (w 0x40a68148865042a 0x274a8adc44922b5 0x21c28b0c88b0b26 0x17044545153a2a6))) (q (q (w 0x226c2e08990a2c7 0x459e2db8990a2cb 0x16dc8b051698bf2 0x458c4e9516ba2ae) (w 0x45a68b59168a2c7 0x232a870d0e1131d 0x3e8434c516ba17e 0x45b6375876e9f43)) (q (w 0x45be19d82351da1 0xcec8b8c23508f5 0x80c10a8866a2e7 0x21140ff8840a2eb) (w 0xf3c52f5177a2ea 0x272c2ff89c4a2f3 0xc5417d45ff90c2 0x45f68798990a2f7))))) (q (q (q (q (w 0x45fe43c820b1135 0x46064c890f30e4d 0x3d441d7877b20a5 0x15dc08c505382da) (w 0x279a8c1c1c9039e 0x14aa5e4c5b71792 0xcd423951859c66 0x19fc7ba5187846a)) (q (w 0x111c22188e6a313 0x24ec5e48980a317 0x393474782da9793 0x266c18a8f9285b7) (w 0x1c742db8e5f21fa 0x233e22588ce9f27 0x35ea87ec52b15c5 0xb45d44d7b84e2))) (q (q (w 0x404458c9002a31b 0x1c4c3998d7b1f5e 0x455a6bdc4371f9e 0x59c2d881d713e2) (w 0x18c436249f18b4e 0x2f6431489d4a31f 0x464e31a8588a323 0x463c1d651958766)) (q (w 0x27c64f885aea31f 0x2754255862f0d9d 0x38044f884d700d2 0x4748c88497231e) (w 0x15646208b0f232a 0x75a367c7151eea 0x7fc36751919cae 0x18bc4ea5197828e)))) (q (q (q (w 0x466e38a8e7b2333 0x2f528cec3a70b05 0x467e515849f0aea 0x1b048d0c3a71779) (w 0x465c1e98559233e 0xc543d551978e2a 0x9128d1c0890a42 0x116423b84750676)) (q (w 0x465a8d2c26b04da 0x279c4c05197a312 0x1fc43c191a79276 0x11d417381d0a353) (w 0xeca8d5c245088e 0x455a8d6c1431706 0x46a62f88b212352 0x1f9c2fe91691d35))) (q (q (w 0x393474781d913b6 0x7440e98167046a 0x46c63158bd8a35f 0x3c4c62c51b39e16) (w 0x46de3a291b3236b 0x2f648dcc6290afd 0x46de3a291b72377 0x42928dec4cb17a1)) (q (w 0x45a68b489a11d36 0x29ac3f38c0b223d 0x17c4590877b13b6 0x26040be8c009817) (w 0x17c459090fb1276 0x11da8dfc1ff028e 0x9c41c78f5b1f9a 0xeb431888f50d7e)))))) (q (q (q (q (q (w 0x164c6004fcd8cf2 0x46148e0c5b702fa 0x7fc47388ff1286 0x4716276806ca387) (w 0x2dc16e85e50366 0x1dc11a8475235e 0x9648e18bb5088e 0x3f341ad8119235a)) (q (w 0x157424b81470be2 0x46dc2a691bf0aa6 0x19e48cb82f303fe 0xcd45e351ad8e8a) (w 0x43ec0ed82db010a 0x12643f8804b0f06 0x46bc2d885e522ae 0x4740a1826700ee))) (q (q (w 0x40143188447076a 0x19e424b85f11cf6 0x3e3a8e1c3c90232 0x239c47f89432382) (w 0x11c425a51c183fe 0x44dc17c44b5888e 0x179427c82f1056a 0x393422385f1235e)) (q (w 0x471e8b487f11536 0x20b48e4ce3b0c75 0x9cc03f8077094a 0x7640b384b4905b) (w 0x1fc43c18e4d238e 0x111c8d785b122ae 0xcd411a8bf4896b 0x17942798499096a)))) (q (q (q (w 0x4704223882d235e 0x470c35d83a5074e 0x19e48d683c90232 0x125c3a281470be2) (w 0x15348df85530aba 0x12d68cb81ff236e 0xc343f88d372259 0x3934747916905b6)) (q (w 0x2ed4223823508ea 0x4741ad852b2352 0x46dc0a39195231e 0x12d4587919703fe) (w 0x4012416c7450cf2 0x15fa69bc3c90a56 0x20b48ce8e7b0c5e 0x12d625a91b70e8a))) (q (q (w 0x20b672689f322d1 0x27ce4c890fb1791 0x46761d78bc9823a 0x46b6726913705f5) (w 0x16228c3c447230d 0x1ab462c51b78c66 0x2c4c2238c06a387 0xbcc64f8e4d048a)) (q (w 0x15fc3168bd8980f 0x31628e1d1c31e16 0x46728e1d1c30d5e 0x2f228cec1ff028e) (w 0x46ba5e4c1ff028e 0x160a8d7c44700ee 0x470c8ce86b91792 0x18fa5e4c4b5232e))))) (q (q (q (q (w 0x28b28cec3a90afa 0xcdc25285870c5a 0x382516c273198e 0x2a6c8d68335046a) (w 0x455c24c87f10052 0x46bc2d885e509e6 0xa3412a8077145a 0x4648ce83b504f2)) (q (w 0x154c35a91bf2382 0x17c4244854d0aba 0x1d0c0ff9197028e 0x2f241e983c9096a) (w 0x7fc0a389f28053 0x4740148582a35f 0x465c5e483d3235e 0x46fe35c85828053))) (q (q (w 0xf4c8d7811d0052 0xa625a91971792 0x3fa441691732351 0xf3c14283b3023a) (w 0xcec8b891a4896b 0x51c25a8028905b 0x1202014d19703fe 0x17e4077858d0b22)) (q (w 0x2bac3f38c430b36 0x1dec4ed84e314d6 0x7fc4f38bd101ca 0x425225ac17d0b6e) (w 0x17f42fc8e5f1f26 0x2134621885a9793 0x1d740ed808910aa 0x2f465e487f10f06)))) (q (q (q (w 0x3e4e4a6817d1341 0x218284ad1c318d9 0x164c4f289c52346 0x3a628b8d15322c2) (w 0xa289cd1532272 0x4541c8517398da 0x361424586ab0a4a 0x45622184750d26)) (q (w 0xcdc3498fad1b09 0x23fc0728942a353 0x46a423a84472316 0x21328d4c515022a) (w 0x2242898855237a 0x2c8460581db010a 0x31428d7c1ff0be2 0x3c346c291bd8d6a))) (q (q (w 0x2ff471a91af2352 0x7fc17983ad095e 0x45cc3a18029232e 0xeac35b8e24a353) (w 0x42548b991a9235f 0x1a628d4c11d0052 0xd045aa8a7709de 0x110c7b551c78a66)) (q (w 0x461c11a84771ed7 0x266407289c6a397 0xaf44a651cd928a 0x18348e68be10cbe) (w 0x1454296880113f6 0x144c28887e70996 0x44e404290b10bf2 0x2c8460581db03ae)))))))))) (q (q (q (q (q (q (w 0x12bc71a91c72396 0x7fc0a385f1075a 0x46bc09d8143023a 0x42548b987432352) (w 0x2bea605d1970052 0x415c43050959e1a 0x45842c98e9b13ca 0x2fda4f2c1470be2)) (q (w 0xebc89ccc6d0d72 0x302e0148c0b22e7 0x38928d4c16703a1 0x302c1d48c6d237a) (w 0x9cc29251af8052 0x12242a685532382 0x470627985e4a37b 0xed262dc23518b5))) (q (q (w 0x12bc8e391bd17fa 0xbcc33d8bf72272 0xf241e991af0052 0x27ea8ded1971816) (w 0x38d46d091cd8d6a 0x19fc6368bf7095e 0x27964f28bc89b43 0x465c8d791bd1b41)) (q (w 0x2f2660583d30052 0x1b2605c2851869 0x141428481bf0362 0x1d1468d8ed104ca) (w 0x15fc35782ad090a 0x302c8da8c5917b2 0x50c179826b0592 0x192c73f41b18276)))) (q (q (q (w 0x9ac19e867b037f 0x21540be884c8a0b 0x14260ed81d70112 0x14144f287f10f06) (w 0x465c0ff811d0362 0xf3c41691a50052 0xa62f881471792 0xf3c01482850765)) (q (w 0xf2480240299792 0x2fbc1b191b28363 0x1abe0a1825a8a0b 0x10cc815841101f2) (w 0x2c6428288f51f5a 0x3e9a282c3630e2e 0xebc5d483d30c62 0x14144f2c3630e2e))) (q (q (w 0x4ec357450597de 0xd8c60585048d5f 0x2f62014c2f30052 0x110c7ad4bc98c8e) (w 0x9c464f8347048a 0x465e8d88744a00b 0x301c00851a59e16 0x226a8d7c2f3200a)) (q (w 0x459472b91b396b2 0x46d649d89911316 0x26228dec38f18b1 0x238c8d791cb236a) (w 0x2c6c2f88fc71792 0x3c2c019827907a6 0x1b9c62c51af823a 0xf4c57d90051646))))) (q (q (q (q (w 0x5b45ac51b58066 0x207c40591cf8b82 0x474646c8a6f1012 0x474426c809516f5) (w 0x2f2425791b52396 0x1d0c38d91af1f8e 0xbcc7858033234a 0xa40ff81470be2)) (q (w 0x31628d2c3d31636 0x469407d836d070a 0x45b47c751a58052 0x338a8e8cc5b235f) (w 0x11ec1228ce3888e 0x2c4c1868f6108ea 0x448c4e251d39c9a 0x434686889d0a247))) (q (q (w 0x448c2c986eb0bf2 0x1dec4ed8a6b0fce 0x238c8e98ce72322 0x7fc0a385f10276) (w 0x3daa8e9c029023a 0x11d423d8fa1088e 0x38d457d86930d1e 0xbcc09d84af1b0a)) (q (w 0xcc0148611028e 0x134c285468f8cf2 0x11d431682ed166e 0x14cc1a08aef0d32) (w 0x19e438d91d30d1e 0x9e48d2802911f2 0x301c8aa44d38066 0x17c4179900505b6)))) (q (q (q (w 0x455a577c1ff028e 0x46444ed87e722ca 0x38cc37589b8966f 0x301c8e58b36980f) (w 0x7fc0a3813b15de 0x9e401491a5023a 0x42546c24aef8066 0x301e33f82f3095e)) (q (w 0x15fc78685a514ed 0x31b438d84af1b0a 0x46941d684d315de 0x1a62269c0290c22) (w 0xcdc28a8bdd17d2 0x5348d785fd020e 0x43ec083c6e3023a 0x331c30e8b070c7e))) (q (q (w 0x16c40a3872b0cf2 0x276c3b887e722ae 0x51c72681db0efa 0x18448d2811d03fe) (w 0xea41e483b70052 0x1844712414d89a6 0x2bbe37588608dc7 0x1b8c0a64bdd90be)) (q (w 0x53626983a90052 0x1f9c2fc85b1020d 0x46443be89db0ee2 0x4740ff91af18b6) (w 0x1dc65369122820f 0x18fc30e90fb020d 0x1cac33c8b0719e6 0x5347128611028e)))))) (q (q (q (q (q (w 0xedc0148611234a 0x41e26983a90792 0x5360a385f122e1 0x50c0a68c0705b5) (w 0x2fa6308811d03fe 0x7fc0a391d1166d 0xea40838be91c4a 0xa430884d30792)) (q (w 0x44a2083d1a5023a 0x76c269c77f150a 0x1b8c08e81ff1c9a 0x420c7ad830d0682) (w 0xa407d836d0756 0x7fc0a38b3697d3 0x2fa480282351c4a 0xdb484184770c22))) (q (q (w 0x41c07d83a70756 0x17c4179811d234a 0x161a083c029028e 0x2fa65ec8b378c5a) (w 0x2602603c3d30766 0x1e0c7b5c93b221a 0x7fc0a391690fe2 0x9a403c84a49f43)) (q (w 0x154413a828d198e 0x2b640e880830b52 0x7648ab81670b62 0xbec3cd8aa514b2) (w 0xe0c7ad9151061a 0x17c4138838106b2 0x18441d98279075e 0x2b2c1b640839c9a)))) (q (q (q (w 0x7fc6038fa10106 0xa408383af028e 0x29dc3498d848107 0x3d6c1468ad109b2) (w 0x16a6308838106b2 0x16a41b6855b17ed 0xecc641871b0b53 0x18b434b4c83875e)) (q (w 0x40c1768589232a 0x11d41c0836d08b2 0x320c041834119ce 0xa408383af0766) (w 0x320e71f83b48107 0x15442c14fa19a42 0x2b6430891af145a 0xf247d088f90e36))) (q (q (w 0xa40838c070106 0x274c02788a88107 0x252c4bd88fb1376 0xebc71f836c9377) (w 0x44a637589c8a12b 0x44ba8aad1650bf1 0x44be17b893b049e 0x44bc3cd8a5922a9)) (q (w 0x11dc23a8235061a 0x40141d7834f0702 0x1e6e2f882f30792 0x274c8b180051151) (w 0x7fc4a5897b11f6 0x3e8413c91ac91f7 0x3a3c2fe87f11536 0x41c6038083029a))))) (q (q (q (q (w 0x26ea0a6c1ff0052 0x1e6c1ac85932396 0x9e4146909504ea 0x20c1d783b3069e) (w 0x7fc0148107180e 0x17040024083828e 0x252447b89d1114e 0x7fc47d86eb12ee)) (q (w 0x45542c99162800b 0x46bc62d800522ae 0x301c05d80830792 0xa40a381ff020e) (w 0x160838e37029a 0x21844e291a31395 0x271a041c94b13a6 0x29da083c94d057a))) (q (q (w 0x3c346288d0d20ba 0x12bc71a8d8513f6 0xa34568414d9ede 0x431247dcd210f37) (w 0xf3c014897b84da 0xf3c4bd4005800a 0xa45e490e093f7 0x1b8c1d4868ea0bb)) (q (w 0x19e48e3468f8052 0x38da862c719212b 0x23e482e90c50d1e 0xd5c58c468f800a) (w 0x3ebc7e084569633 0x226c0b78980a0bb 0x17e43f8878303ae 0x472c8cb87191642)))) (w 0x50c09d905d1e16 0x2c6c2f8811d05b6 0x10c587a6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,5111645121197187935654123298611225),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,203543699398976242476939802418115188018589915515330574),(16,91284746309640615218200616),(20,5111768917316736658007214266769433),(28,1080987069898670224),(32,7416311777694326096007),(39,20771215915279992755492794126762762269),(40,9298276025712023183453),(41,20771479611373918284407259527203119136),(64,41875550150666088433361839619449159818),(65,5111781310922118509708551274225695),(77,936862535503716487),(91,927837191354318991),(92,132505044336841),(94,8265100726655300206736),(99,941344690694856838),(114,309514329630138465305336471574),(115,170161123746613011926532778396934891323409),(118,2454436501159933558788927737159714),(131,1135009369000632363),(132,703177750965524787600633831443),(135,64383048328715367900954771),(138,341683876577619462448846160784378293534877),(146,163424406938721689829441093638),(166,614091408353144437765641142423),(180,123615100178952994481725446),(181,37783101309053563100954672),(184,9335174031210079281335),(186,117570471193471488694116358),(188,1121502422705283232),(207,7490215850328657715346),(209,981886983952629915),(210,8412728724089973891266),(216,623997346629544489140610285740),(220,121508115734677),(223,9298244511513506578601),(227,8154330176473512747144),(294,166029410197518),(297,23757471843),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(304,13355929156955920621615),(305,14905419600110310195234),(306,873791246241448070),(307,873793445264703622),(308,873797843311214726),(315,107214464712872),(318,1324087979945549830),(327,819750800968704134),(331,1621361843598065703),(334,16616688727486171559200521059907477510),(338,116560246309013),(356,102266259734699),(357,95669055742090),(358,71937949248595609076981926),(362,9224218816401005437067),(365,39881018441158405753972531368120541206),(378,1059696320886729280101571313679),(391,13577348635934796931113),(418,8855301948225745174700),(420,1080969475564880016),(421,106696890622551815101317200),(424,11585073225236054728730),(426,11289920813158069854226),(435,1094478076094660755),(436,837769598330101906),(437,1089971177462849682),(438,1089973376486105234),(444,114859759342597481028821024),(464,11843057419692470886414),(477,1117005969499889721),(478,1116998270905163831),(480,10551749296938616569873),(485,133602945179801),(499,136905573605529),(502,1116998273120780440),(504,1116994424628682904),(517,8781492448434473623694),(550,9335178535359059763357),(554,1135012671898730652),(555,9187347846252058771629),(564,2535600816705977672617048215519264),(574,80273610948675),(575,896368328807712184897381171210),(576,34458075586179676921987090),(577,125903880405126),(583,2434178864865653355518960026845218),(585,14794739153262386675778),(587,1135044561695826115),(600,76472970792326687394119834),(602,170160127129874611701270693198220056797206),(611,1049431081818857606),(615,12765628834200420605963),(616,111234457600773036735569960),(617,10589358942090323943438),(621,119860593524939),(622,113263389532298),(623,119860459298954),(626,153824247165813226898073070772647151149090),(632,13577925135720098955312),(640,1425454),(642,76171292622639005550624936),(643,8412728724089839567008),(644,708167595791243854139286085654),(647,139104932528309),(658,8892357580805304344770),(661,1026919683100868776),(666,8892357587952331268290),(668,8892357580805304238225),(671,1085498365570318481),(675,1071958978312134825),(676,7416311777694326096017),(679,1522279351851835410),(688,1089990970819895442),(691,864774697848676383),(693,517249969341432039186687935647780430217282),(694,5132046388762602327766608530391216),(706,136903493345433),(724,40214035475488491447354934926553440406),(737,2515266406971510306941989988876316),(744,9335079443522806939842),(756,1135030266232520860),(757,12987016787981636993041),(761,1094495670428213395),(762,940872212958198065235281543201),(763,1139548710609158337),(767,41210936004201783134627719979244945440),(775,14295441555),(776,1982691),(801,14027399318),(802,711652310518341665),(810,1117024664621220008),(812,1171591),(814,5050916750347700426100897631043757),(819,13429734148749316948012),(822,11585037196439035723823),(824,138554573168844),(825,138554573168812),(826,131957301805228),(827,138554371711148),(835,111234162421339913628229664),(839,41875570405839499768263879919197741081),(840,15906513073),(846,1085495067303846033),(855,124806851911818),(868,309521584144376938896866738210),(871,343045005599035730824082479415668840333343),(872,7121280982050149761170),(881,16242040998),(882,1117027414004367540),(883,1135041812513849524),(884,1135043461982617780),(888,213863065600054),(890,13577348638134156230704),(899,1121529913448792245),(916,9261369030620589850780),(917,132506722255014),(918,225322920576877649162462814225),(919,240187872860692005465337618449),(921,139104932995265),(931,14351864145614343323654),(932,1085463728873414798),(933,29319808829410534100279318),(934,297135835857880420980431011864),(935,14315123789751604543522),(936,14942159955973048975366),(937,15089733908562725388294),(938,15089887040847405711394),(939,1878104952422088730),(940,3023169),(941,136355683467292),(942,3547451),(943,3121439),(944,1139516821147680944),(945,8855139785649448001595),(946,3350797),(947,3186959),(948,3481873),(949,111526358554691710335696904),(950,3547409),(951,1089970077414260850),(952,710653754026866816392620867631),(953,3416349),(954,12765583798204147130397),(955,3547421),(956,29319808793381737081315342),(960,14315123807345938333762),(961,3547423),(962,14499591230488700059682),(963,14794739135668052885538),(964,869297544769044637),(965,297140067504077441804152619062),(966,15973703867),(967,50180385215554181418736295569766285346),(970,19647258394225192691040270),(972,510079050526550572262312034318),(973,824250551097245834),(974,1364652816480206896),(975,3186995),(978,2040037),(979,3383607),(980,3383611),(981,309519165923712734181814820878),(982,16644980842),(984,1032514839326225955247297888316),(985,80273610948709),(990,3547457),(991,3219811),(992,68917073743775511530963089),(993,215512333041718),(994,14647165200672710262850),(995,222109402808374),(996,14942313105852063088706),(997,15052993570294320398402),(998,8781523978580808564911),(1000,1089973376687267975),(1003,16778911919),(1005,3383643),(1006,2842911),(1007,3514715),(1009,9335178534809304006837),(1010,711649014735487006),(1014,3023201),(1015,3285357),(1017,1089951383434608754),(1021,1121502422637977753),(1023,297137347420929252496962289698),(1024,3383659),(1025,32644945066125572801159182),(1026,32644945066126123295170586),(1028,1080944184179867760),(1029,702641815480746012),(1032,115462009725075),(1033,1116972981198831736),(1036,1562782060006162458),(1037,297140974714950986839901093940),(1038,584376614251204040031361687691),(1039,80273610948714),(1040,224308426063926),(1041,557139818393957665187208216715),(1042,136355885244595),(1043,136355885326525),(1044,123709018448075),(1045,3449209),(1046,5111721875595354611154390537666705),(1047,11585118278274758623261),(1048,837771247530205330),(1050,3416445),(1051,16980533486),(1055,94905289007684416478355482),(1059,1139516821147566234),(1060,133604555956371),(1077,684627416971264024),(1095,11806208973589243494429),(1096,619043469044415206315850285190),(1111,95669055742107),(1112,720660062952120456),(1127,1139516820946133137),(1128,16308682899),(1130,819735405792378934),(1132,837749804301860922),(1133,864771402066083904),(1134,9224214307853307166858),(1135,1126015917870137491),(1137,113259496685702),(1139,981883686357368922),(1140,1008886590141939808),(1141,8892402627796627038377),(1142,34156139261156903793066016),(1144,1126033512673812693),(1146,76171551124784806201032882),(1148,2048241),(1149,8929061901821495361674),(1150,8781632078167615832262),(1151,1135006073687965820),(1153,16308953235),(1155,589327770683427126049722581136),(1157,8412728728488221728962),(1158,264948488215770193770485899281),(1159,1121502422705299616),(1160,9261387048868061602004),(1161,136905372745935),(1162,1695891),(1180,6862904954082770862138),(1185,837768498281513018),(1204,37783211917454912755327005),(1206,9298244511517264969932),(1207,133605361311945),(1209,1292583126337929242),(1213,1089973376754573481),(1240,98967590600810),(1242,1080962878159519856),(1245,5111781294600513032167596247744543),(1247,76171477310752275358351477),(1258,16309248198),(1259,8264925050529462878257),(1260,8855301942176215605295),(1261,3383583),(1262,2629919),(1263,1445673074652561430),(1264,100615380738099),(1265,1292568831210160160),(1266,76171292829807887213060246),(1267,10551947470165694996502),(1268,1292568830941724704),(1269,8264979067335235330075),(1270,3383599),(1271,12986944725439260139551),(1272,340323577431175496138783187370195544170518),(1273,41875712444610679281744410467440517142),(1274,2892091),(1275,8855148803293056737310),(1276,18112759891526742782501747786997104674),(1277,1089977225179488425),(1278,133605764063437),(1279,130855844044935),(1280,8412670175645416308881),(1281,68916594069877852527411339),(1282,1126033512673271955),(1283,1126003273486254123),(1284,626473226892803394847127330996),(1285,11806425149669892284448),(1286,8855419025868775497821),(1287,2482463),(1288,8855139778499468304443),(1289,87971601735822),(1290,3732416480631746550397719739105311),(1291,121510733373638),(1292,13288808583),(1293,10551947470165694996494),(1294,11142315338119512449038),(1295,1008911880251637793),(1296,8965991420966902775942),(1297,8781663602814647148686),(1298,282280554095039643588122443794),(1299,100615985512590),(1300,37781330205429361757511722),(1301,1135043461982617785),(1302,5091481565927635931221504864608406),(1303,596759038434490537482842063042),(1304,16040386710),(1305,16778584214),(1306,1364608281359892494),(1307,837771247731761298),(1308,1139548161054187691),(1309,2629947),(1310,1013416029701980302),(1311,1071984269831102639),(1312,9335178538109382574258),(1313,16980492507),(1314,19647258394216945615552526),(1315,37782916796570231252451357),(1316,132506252337312),(1317,87971601793177),(1318,87971601784974),(1319,9224493566767822184658),(1320,123705729695897),(1321,819751350120341558),(1322,76168193357941247314985006),(1323,720663361822556296),(1324,3514721),(1325,13023910258534722691104),(1326,1445708812874547232),(1327,1085473625417785504),(1328,132506252288160),(1329,3121473),(1330,309521584070549411513952895005),(1331,2892123),(1332,1072111691360620170398830813226),(1333,3416379),(1334,2580767),(1335,1134987379708313724),(1336,68917073748282960456048834),(1337,76472970819354333076381890),(1338,9335079445721024839840),(1339,13960339658),(1340,9335079445721964413122),(1341,4908803685536201486117465370263599),(1342,9335178522163108225184),(1343,1139531116141191322),(1344,8892402606354472493226),(1345,139103322202272),(1346,3481903),(1347,1445681871819423758),(1348,9335178527110843547804),(1349,106113543651481),(1350,878304192523108507),(1351,64080595611984007657504902),(1352,137453719216323),(1353,139105000005852),(1354,106115020226720),(1355,16644686006),(1356,7121267458605139001480),(1357,3547439),(1358,8781442908839042203787),(1359,869298093920985248),(1360,100617260753046),(1361,2048175),(1362,3514655),(1363,1121529910227468455),(1364,932333094467485835),(1365,932347937941610635),(1366,8412584596255769239727),(1367,8781582520977380950175),(1368,139105000005820),(1369,136351656951838),(1370,16980492475),(1371,788217906391629963),(1372,720663361889706131),(1373,842261101920067731),(1374,139104933011640),(1375,137451235852438),(1376,9224241334399545000109),(1377,1126033512875180210),(1378,9224214307851964899467),(1379,1589797059895312398),(1380,1589797059895279630),(1381,14698070163),(1382,864778549428609088),(1383,87420772114478),(1384,824241204979908742),(1385,6899798441129872670736),(1386,788217356300238987),(1387,842269348257251467),(1388,1597590),(1389,932341340804694166),(1390,136352328237120),(1391,136354475720800),(1392,1085473625686343855),(1393,1139547611231699122),(1394,19647258394225192422604814),(1395,120407261962387),(1396,68010231755555856700014646),(1397,3416411),(1398,130855844044942),(1399,136349106462736),(1400,139104933011688),(1401,16712106041),(1402,1085473625686253728),(1403,1139543209829310624),(1404,9224362949183415115915),(1405,589322330480304826479157575814),(1406,127556637876399),(1407,9335178535360402260172),(1408,100617059385486),(1409,1134992872366907451),(1410,8929061886975671803965),(1411,15973507238),(1412,19647110820264355939139598),(1413,824246703410593939),(1414,1130538209128112274),(1415,137455262802130),(1416,8781492448984833335435),(1417,14508844000472858901004302),(1418,14295416979),(1419,1080959577744744497),(1420,9224241334399477915822),(1421,16711983288),(1422,3481969),(1423,1914091971019407408),(1424,1135030266030686301),(1425,1080987070167130256),(1426,11806208971939372072977),(1427,19647110820272602746191886),(1428,6494024117452704669832),(1429,716158662750707862),(1430,87421711761561),(1431,37783211921949166198521888),(1432,7674750867052342616200),(1433,9298010295746184970396),(1434,986403780672577675),(1435,15637733526),(1436,1126002723596443802),(1437,1445688469694595098),(1438,19647258443769736931311642),(1439,932347937874485393),(1440,16616688737389691836617105506075492358),(1441,63144820767615710193695396619493015584),(1442,8265127720761850642528),(1443,8781487944834846146698),(1444,137453651910810),(1445,14020088509750865256508),(1446,16712081592),(1447,1445688469694529562),(1448,19647258443769736394440730),(1449,1116994973847191595),(1450,119860727767244),(1451,8043483046404751335483),(1452,309519165923766777377276010522),(1453,932333094467453063),(1454,14020088509751603503133),(1455,1071952929722843179),(1456,1071960626908471438),(1457,1071952929991499918),(1458,3416427),(1459,1013416029702013078),(1460,132506252443855),(1461,9335178535356912246957),(1462,626471413319597518921848758476),(1463,1080943079768596527),(1464,14020088508102268911676),(1465,16712106089),(1466,13893181590),(1467,133605361270938),(1468,13577366650333239574576),(1469,13893189774),(1470,8412728729038447247554),(1471,7084252354570109820987),(1472,914318695957905547),(1473,11208409223),(1474,1368199),(1475,8855301946026721869968),(1476,8043730777923791315082),(1477,1116998273120706712),(1478,1026942225236975816),(1479,5111783787408652635012525719142544),(1480,16711614569),(1481,136901547139241),(1482,5050914274466293523110762439114891),(1483,932356186829086879),(1484,1085491219147604166),(1485,1094498417932353582),(1486,58337054090517623562469515),(1487,123709353623702),(1488,74960522106096258303393944),(1489,76171219038349435975999696),(1490,1135044011537268948),(1491,720663361889640587),(1492,1094477526070509718),(1493,15101173920),(1494,8301904115868982468750),(1495,1094477526070542490),(1496,9224241334398806737050),(1497,8818412964777196601498),(1498,106115221528736),(1499,1013397337668722827),(1500,8781582533070666449035),(1501,9224471048769685119159),(1502,16309248150),(1503,16309199055),(1504,1080987619922919581),(1505,1013412731167121555),(1506,16712106153),(1507,8154384215269987958920),(1508,136905372475575),(1509,1292595222710714416),(1510,1126020317460406426),(1511,1094498968359362743),(1512,2810220602312338386639713101471761351970119702),(1513,130855911104678),(1514,9224362949183415107788),(1515,11806479192865420607517),(1516,136904768495799),(1517,123617277192009961460531234),(1518,136355683368976),(1519,133055940337760),(1520,13356005721448725102666),(1521,62871485144761566481203340),(1522,1121528814340014256),(1523,869298094524833945),(1524,1121502422369624214),(1525,29319698112917294823981078),(1526,10551803340134145040406),(1527,16309403835),(1528,5756068777307792465944),(1529,136905507086549),(1530,515043509127709532471063355532),(1531,14094557334),(1532,12765709902292852490266),(1533,932341341543014539),(1534,589322330480304826479761670288),(1535,1071971074416271499),(1536,29319845736440270149648410),(1537,716156463458951310),(1538,986376289995956366),(1539,136902151168150),(1540,1085498367248097449),(1541,106115154460841),(1542,869295894494970001),(1543,1139516820946149533),(1544,13892804755),(1545,309517654212968340240143417392),(1546,309517654397557380915957006361),(1547,1121530459916132503),(1548,1585381974309830688),(1549,87421510336545),(1550,1720455),(1551,8117288055794293702795),(1552,8781582533071002132619),(1553,1139547611231748280),(1554,34156139337730741036646417),(1555,1589788262728417294),(1556,136904768413865),(1557,1121523863517569184),(1558,130307229188301),(1559,15906644173),(1560,8744783635362654781634),(1561,824256049930616982),(1562,869295345343209638),(1563,136905171419305),(1564,1071980968544755881),(1565,136355549462640),(1566,16712106225),(1567,1139547611231781084),(1568,14094360711),(1569,94904624852840169098043423),(1570,62870046267194771252543623),(1571,76171551124784806201295058),(1572,123708817023135),(1573,1139544310682984601),(1574,9224241334399142174874),(1575,1049444828667314345),(1576,1720527),(1577,1418702609883824188),(1578,136905372827856),(1579,96718234826095207838384153),(1580,136905573802167),(1581,106114483200145),(1582,1292601819780579388),(1583,309519165813032273038830600224),(1584,594269556353898501132059508880),(1585,7158165463545855164550),(1586,37783211944479808718872593),(1587,95669055742095),(1588,616566981956874076480680198176),(1589,75262421235841874316984368),(1590,2048207),(1591,16711491737),(1592,1139516820946329760),(1593,8458383848191200402402953375744026),(1594,981886983818403975),(1595,1094475876803010707),(1596,9298280541963283046608),(1597,133605428519114),(1598,1139540462862344379),(1599,133603951558803),(1600,136905573720233),(1601,100616455241875),(1602,16779124886),(1603,136904365957321),(1604,869298094457725081),(1605,74960522106096806716907640),(1606,1292568831210225696),(1607,19647258430245742634549270),(1608,1622039),(1609,72844938756707061037490322),(1610,100067437764751),(1611,720663361621205127),(1612,16309428443),(1613,626472622208523625060424384684),(1614,123705729687694),(1615,72542670448848202592682128),(1616,1085473625619144864),(1617,13577366650333239771216),(1618,544757697290793403921059741836),(1619,5132068675008003042503825859084482),(1620,8377254202826782809875593961103402),(1621,1228883),(1622,16711614581),(1623,8781695138458204840119),(1624,14094033031),(1625,16443416783),(1626,136903493542072),(1627,34155991763778153507848224),(1628,34155991687204313848217632),(1629,14094164121),(1630,9335079443521531822237),(1631,8597011493599558443158),(1632,11806353092076122865689),(1633,14020088509751939129436),(1634,133055538430150),(1635,16175087817),(1636,824246703410585742),(1637,1085473625686147217),(1638,136905171419337),(1639,13289054361),(1640,1646742),(1641,932333094467453073),(1642,1085498367919333552),(1643,13288857753),(1644,1253511),(1645,720663361889706126),(1646,1139544311555596466),(1647,12765561280206010277917),(1648,1720521),(1649,8412584596254762442891),(1650,1085473625417654417),(1651,1085473625417687185),(1652,1657452763560935472),(1653,1445708812874612768),(1654,37783396411922745173442592),(1655,100617260548231),(1656,7822248250200070234248),(1657,130857051955366),(1658,76473782304933148607332490),(1659,4464548965583463874585),(1660,1228935),(1661,75566792792319196128297106),(1662,13490110599),(1663,29319845686869884500394006),(1664,15680853960122987839536),(1665,9224218816400803995787),(1666,828762947488833683),(1667,96718677800186443045756969),(1668,1089990970819879113),(1669,133055538405577),(1670,16242131145),(1671,1135039612551176393),(1672,1094477526137757862),(1673,64079857652130375701569672),(1674,68916926165314924583600285),(1675,8412710713539151020189),(1676,1302663),(1677,1121502422705299632),(1678,133055538389193),(1679,8781695138456325701800),(1680,8929061901822569136274),(1681,75566276427615165891543194),(1682,66497856761726133561598092),(1683,34155991763778151360233489),(1684,1499271),(1685,1121502421899804825),(1686,9298280542513307353309),(1687,9298280542513911333085),(1688,1135044011537342665),(1689,1121502422705111193),(1690,136904768495769),(1691,5111786263590519763154935995531432),(1692,11806479192865622130720),(1693,128105454166166),(1694,136901547188377),(1695,16711606425),(1696,116009685147786),(1697,11806479192865622065184),(1698,16980517083),(1699,1044959371652964526),(1700,1139547610493149365),(1701,1121523865732325550),(1702,136904365908142),(1703,9298280542513038762185),(1704,842273746773524627),(1705,102816619479187),(1706,136905506611381),(1707,134706416558269),(1708,139104932921557),(1709,16711606441),(1710,6752269527285920612497),(1711,13892763783),(1712,15101173963),(1713,616531922665432936812076728352),(1714,9187550532977187733657),(1715,601707171482019217629267410998),(1716,5050916750343899878843975983390752),(1717,1445708812606111776),(1718,9335178535360200933549),(1719,34155991763780352531103776),(1720,10551785325185745502233),(1721,1126030213669077197),(1722,1017927327454445702),(1723,9224466514930870706330),(1724,9224493566766748229813),(1725,626470808782689045236732510376),(1726,869297544769175725),(1727,6715326495144419672203),(1728,139104933011657),(1729,56825417187140972093513867),(1730,15571108047),(1731,14295490707),(1732,136903493353653),(1733,9039931532844889342146),(1734,9224218816399394660499),(1735,6715331001493094449206),(1736,76473745672681269380055234),(1737,1116992773347090489),(1738,619038936494991912686215995546),(1739,115462613950611),(1740,873792346357121158),(1741,720663362091032723),(1742,1139547611231649980),(1743,911199133549191299056666550380),(1744,9150679567225415393430),(1745,1121502422705086617),(1746,851282596369686674),(1747,869298093987979421),(1748,981870484633411611),(1749,1094477525197996179),(1750,309514329630138468605683433504),(1751,68010231737541454230691894),(1752,14020088505352482938909),(1753,309519165923712737481087778833),(1754,309519165923762277076787503121),(1755,123615100291544634567647238),(1756,37781330205425513064038426),(1757,851739018086828855079337123847),(1758,122407096840658888262115334),(1759,8412728729037172129949),(1760,8412728721890346549405),(1761,16309428411),(1762,819754099772031030),(1763,133604555538579),(1764,8781442908838572466311),(1765,619038935314314707081465405594),(1766,8781582535272575656075),(1767,1013397337870123150),(1768,1013412731167154318),(1769,8781587041620982096031),(1770,71939129979843309844152458),(1771,6899902026121131114550),(1772,869291496448450713),(1773,869287647553724561),(1774,869295895300276381),(1775,7121294492848293650486),(1776,70427603630808318149271692),(1777,1121529913046163637),(1778,56524034291472454583992463),(1779,87971601760391),(1780,869295894964723857),(1781,7121294495598012334134),(1782,1126003273486385299),(1783,94905289007702009469853725),(1784,869296444452053046),(1785,10551947455322220896270),(1786,711654512695975969),(1787,1657454962584191024),(1788,108864671637642),(1789,75565021909394467746734234),(1790,34155991687194967395319822),(1791,19647258443765338347929626),(1792,873796744135131270),(1793,75566829861463123251609746),(1794,1121496924475826326),(1795,8781487944834846253198),(1796,133605831172274),(1797,8966135553747634798738),(1798,101167352111254),(1799,71938244391981243870298246),(1800,113812541137055),(1801,114363102257291),(1802,981872140075745370),(1803,8781668101465398689926),(1804,32340979549718945017839630),(1805,11806208973588706598929),(1806,67707557569739948162424879),(1807,599229174824033439647664390290),(1808,102815075917971),(1809,5866749245605387747352),(1810,15168299174),(1811,986376289995833483),(1812,1026937276964856002),(1813,76473561164692741804105885),(1814,626473226745148367570164220060),(1815,309519165923789295375412863002),(1816,8855274904080005603375),(1817,15369437304),(1818,1876175),(1819,1695894),(1820,130857454657702),(1821,15638012054),(1822,130857051480199),(1823,12013715603),(1824,7158165463547197513866),(1825,1121528814340161702),(1826,68917073748277462763585693),(1827,68917073748276362379264157),(1828,9335178522163913654445),(1829,109412398870107956040917039),(1830,927828394320977935),(1831,8264843975289668640829),(1832,716156463526002742),(1833,1126034063570518235),(1834,842261101920100502),(1835,927843788424183835),(1836,8855274911783164182555),(1837,927847083938291759),(1838,111228776327857510518947887),(1839,9298140877039728304144),(1840,71939498851661743459262606),(1841,73147133340642768407642226),(1842,71938059974096597565096074),(1843,73146875099735434166681735),(1844,986391134678106271),(1845,986376289995923603),(1846,96768768688270),(1847,71939498793112749145948328),(1848,56826413423925238221193362),(1849,133055739748507),(1850,810742502202261534),(1851,131957301805227),(1852,864790096045736000),(1853,76171551124784806201073842),(1854,1085464278964977830),(1855,9298244511517264707756),(1856,72844938756707060769087634),(1857,7084391984856363483200),(1858,1126002723596443818),(1859,619041959104621292196482875562),(1860,87421443252359),(1861,824250002012627091),(1862,986399381619163229),(1863,1080977169931051089),(1864,1135026963334570077),(1865,8264857502583775559738),(1866,1013397337601654926),(1867,73450028905343130795131018),(1868,9150287705671201398812),(1869,9150566928848098377817),(1870,596759038582136557562832109744),(1871,87971601817747),(1872,8301958174457740894356),(1873,788217355763310608),(1874,9224358440635716550794),(1875,96217939001479),(1876,824246152782233734),(1877,100617260753031),(1878,9187505475537685807239),(1879,824246152782291087),(1880,109412078534791),(1881,87421510402183),(1882,510083890325488161882828259462),(1883,4178656753193337445729113929236614),(1884,1089990970349633682),(1885,1089939837421527146),(1886,9224218816399797379211),(1887,9298172442926768193692),(1888,6936818046562083356826),(1889,1139547611231781052),(1890,869297544769216672),(1891,9335151511560124850348),(1892,55617118610871343442477204),(1893,56523185741243413871771672),(1894,1135028616763613340),(1895,9298172442926029996188),(1896,1121502421899878560),(1897,711637468185468958),(1898,9335178535360401997996),(1899,36574175493945280184918033),(1900,945855987910377618),(1901,6457072074813548388382),(1902,1130531062839468198),(1903,8412728724089973784721),(1904,1071953480082710663),(1905,837769589873303595),(1906,136905372827824),(1907,132506990543024),(1908,15638225106),(1909,100066162270238),(1910,133053122068510),(1911,8892357587952868163778),(1912,9335137974922652352681),(1913,16980517051),(1914,9335174027362191507637),(1915,13577348635934797013040),(1916,869298093920878737),(1917,74055119180119577168830658),(1918,9298140884736309698590),(1919,1121527164266995881),(1920,623997346814237132399062696086),(1921,1126033512673460371),(1922,9187528012779088347330),(1923,133605361328329),(1924,9298280541963953766569),(1925,1121502422369714342),(1926,1117024664621293736),(1927,869295345208991904),(1928,101167352037535),(1929,134704335896755),(1930,8855450586257318068368),(1931,8080547694432385982598),(1932,134702658117782),(1933,1121502422571081878),(1934,1103483076057931942),(1935,10403102867),(1936,55314924076476331686182942),(1937,1071953480082833547),(1938,8929061902373466046630),(1939,941344690761965702),(1940,101167352037529),(1941,7121294485151041167390),(1942,8892199937224012447774),(1943,8892344068353730928655),(1944,9187347845151808798750),(1945,75869024256231153060970662),(1946,1071984816164249742),(1947,589318098059168901528709841030),(1948,842273746303697030),(1949,9298167906338033598497),(1950,136903292166328),(1951,8781492448984833450123),(1952,619028659481759488027248484486),(1953,896308694488260742),(1954,55616786560470817415807120),(1955,8892199938323725557814),(1956,7121262966551994310710),(1957,123709756276893),(1958,4624946526731039330177480918401192),(1959,6789217058629136621704),(1960,69289822828910869351608530264234631194),(1961,37783211921949165929889821),(1962,123708950970513),(1963,15827869418528436387869),(1964,1139516820879220912),(1965,869298094457921712),(1966,869298093987979409),(1967,720663361889624199),(1968,132507124932784),(1969,101167351849095),(1970,824246703410618515),(1971,1094475325906272403),(1972,1094475325906346131),(1973,708167596529302829302429376544),(1974,7084252339176946802713),(1975,9150666055327558205606),(1976,7158160953349493571718),(1977,720663362090942603),(1978,16309403867),(1979,66195846784852098322382982),(1980,8855450582408893153424),(1981,824246703410593945),(1982,9224471048770557460647),(1983,869295895300268189),(1984,1121529914052772021),(1985,7637740263321761865758),(1986,9187523484988258820246),(1987,58337459954917691727519774),(1988,824245603361079320),(1989,39549157744366023161490262293113553030),(1990,711654509138894875),(1991,1116991675178483832),(1992,101167352111263),(1993,9298140900131283918875),(1994,13087727775),(1995,824254949747802251),(1996,16443416726),(1997,589321724873593299405102047376),(1998,139104395681967),(1999,1049431082355728518),(2000,1089973376687325334),(2001,101167352135833),(2002,1094478076094898346),(2003,623997346814237132399331188919),(2004,1094477526137757865),(2005,39549157774080513297743099020107137158),(2006,124806650757288),(2007,8412557571359201657000),(2008,564559297457987292910505246854),(2009,8412526040113757872262),(2010,869297544769167533),(2011,1135041812513841332),(2012,9150566931049000927325),(2013,128106125123722),(2014,16309248135),(2015,6899906541816393212058),(2016,68915893003520062491336849),(2017,6936818042713054355603),(2018,7121285483450149871763),(2019,101167352135827),(2020,1094477526137757831),(2021,68915671629080378624761991),(2022,2810234218592776540956719531326416353316110493),(2023,139103590383803),(2024,5829869268257387700254),(2025,5132068674705845194413235445850267),(2026,71333560125763489681858699),(2027,136903225057464),(2028,9298262511619103187123),(2029,102816686727315),(2030,5132068674705845428602065605001393),(2031,8855148803289835233310),(2032,101167352135855),(2033,8412557571909225906326),(2034,869298644481982494),(2035,16711614633),(2036,16711688361),(2037,1013416031379857561),(2038,1013416031379914905),(2039,9187577554575019221164),(2040,1121521114201645228),(2041,131403183644810),(2042,131407545720970),(2043,626466575550026989830371754123),(2044,133605361016971),(2045,75264635146909832480882840),(2046,716155913770188824),(2047,810742502202212376),(2048,9224218816400804126867),(2049,1026919682631098536),(2050,326708294542943573323545093937840052699280),(2051,113261778665640),(2052,11806425149670160719904),(2053,86446239585456102966550542),(2054,4421951548721748129503201106059278),(2055,195),(2056,1139514072368562346),(2057,4421951549024385426292226694307854),(2058,11806208974138932191257),(2059,9187311814154826997899),(2060,626466575771405937512113602728),(2061,1139544861982597307),(2062,9187564040474582171816),(2063,9187564040474582122543),(2064,16175194158),(2065,19647110815760756311769105),(2066,564568365803622983227350941789),(2067,1008905284121591904),(2068,702645114417979425),(2069,8965986917367544127627),(2070,16644980918),(2071,133051108499480),(2072,136355684024416),(2073,136355683975258),(2074,6862891406993494630427),(2075,1008885483583037465),(2076,225322920576877649162462814222),(2077,8412526040113757683728),(2078,100616052662414),(2079,1121509569329463449),(2080,9224471048768611377335),(2081,869298093786661009),(2082,123709018071193),(2083,27808651491857247890653210),(2084,86441553675605619815735313),(2085,1013416029702013070),(2086,264946673646399610962649014289),(2087,122408351372412926619615298),(2088,6863017558368784269427),(2089,255922915880577923153822560825965732421661),(2090,46849454592792328503812110),(2091,106390084321065885076029457),(2092,8781582520977380950155),(2093,720663362090967179),(2094,616563055457122896962255126673),(2095,14020088512499308765244),(2096,68917073694226017743511697),(2097,8412728714191080497297),(2098,7708172341677700124820318760296474),(2099,75264598474123358590607554),(2100,16779190447),(2101,106115020071065),(2102,9298262498974652268700),(2103,136905506693301),(2104,8412728724088966873233),(2105,86742825904327642453377050),(2106,1360184397399375886),(2107,13356510121307851415599),(2108,9335079445720555077792),(2109,133056477839526),(2110,1292559484488859662),(2111,16711753912),(2112,136902688039065),(2113,103916131229862),(2114,73146875104243433854066857),(2115,626472924550667999259517182118),(2116,123709823328401),(2117,66497856833787026402869393),(2118,309514329630174494103362068497),(2119,619038935314314707081465405579),(2120,623997344747949569275357003930),(2121,19646778733835032893505553),(2122,1085487370856833169),(2123,19647258389713345988182033),(2124,927827293534429245),(2125,136905372442797),(2126,8781582520427289559175),(2127,1121524412534620214),(2128,1002758937318736161087940681743),(2129,9298262516566905512115),(2130,106393515834313753963986976),(2131,8781483441235420299406),(2132,8781492448434943303822),(2133,564566551012904980684949651611),(2134,8265136755452319170704),(2135,9298239962829606625341),(2136,8855419025868774957083),(2137,75566276283484032883556506),(2138,136354073067610),(2139,138555109589116),(2140,16644685879),(2141,136351656935452),(2142,138554706460793),(2143,133051511152670),(2144,16712007737),(2145,981897978933895195),(2146,1544941851038377810824503861441234942154754174493623844895),(2147,6491118844266153468700924303376398),(2148,15973810371),(2149,76472675437228434505547921),(2150,981871590655615111),(2151,986401580642427014),(2152,9298248970028995846237),(2153,9298275991627162460221),(2154,981886983952621703),(2155,139104932765880),(2156,66196547657538609962229900),(2157,55617266144289887205113992),(2158,264946673867810079443064709137),(2159,986401578629161094),(2160,16644980942),(2161,37783396411922195417628704),(2162,102266796187706),(2163,62870046285209169762017416),(2164,702640713217089569),(2165,136905506594969),(2166,8154420235271450837128),(2167,9224466514930870689946),(2168,6973711525362110013470),(2169,131955220783213),(2170,1855611147165237296),(2171,7859141725703172726920),(2172,8412526040113757782044),(2173,1117005967486885977),(2174,626472924476817994559859818664),(2175,41875144472763757057525538908229812372),(2176,7084252339176946802719),(2177,1139547611097333965),(2178,8892402627795351896237),(2179,58035339130936131205513280),(2180,1026919682966642856),(2181,10551803340134145040398),(2182,708163967980767366315094958112),(2183,8892353066758370107560),(2184,1139535513248047272),(2185,106115288629401),(2186,9335174025712588300477),(2187,702640713216827423),(2188,9335169500120178032760),(2189,9335178535360402038965),(2190,869298093987930257),(2191,777502516148421481818412220463),(2192,94905289007684416478371869),(2193,777502516148277351237173575727),(2194,2810190655470207385057709337015897049681674272),(2195,11142761194482622128142),(2196,133057014079600),(2197,1080966172666880043),(2198,5111761487559441564054505501360142),(2200,148570638214948524917793144846),(2201,1080963428250927248),(2202,41875550106091177529371455989481717774),(2203,1080977169930657839),(2204,133604555776150),(2205,136351925583930),(2206,106114214731921),(2207,8264843959342521901073),(2208,4868238866329340970683740094455835),(2209,41208988833453269452298184763675770911),(2210,869297544030847121),(2211,10552217707035870093341),(2212,1085473625686343853),(2213,5030577370715277311384546957320214),(2214,702645111263338527),(2215,711654513232846881),(2216,596754805902741702082668232856),(2217,9150422813660022513722),(2218,106394770212927808643727392),(2219,106394622638973019944091680),(2220,139104932520117),(2221,1139516820207952017),(2222,626455997486016870419141066920),(2223,810742502202146832),(2224,9298275989428407902297),(2225,9298275991627162722397),(2226,1135020366264803421),(2227,1135020362305347675),(2228,871585959134110393705593315360),(2229,136355683483678),(2230,1089970077414260857),(2231,1121502421430018193),(2233,1094488521254035606),(2234,711652310518079505),(2235,711652313672720417),(2236,1085473625350676640),(2237,11142342353119535570958),(2238,138554572914797),(2239,927827295346630689),(2240,14020660535080577105980),(2241,465519862336850895076083253388),(2242,6789212565475876470904),(2243,869295894763380881),(2244,16309248207),(2245,8043649714780571410522),(2246,8965959893569615552647),(2247,75566829920009918273216690),(2248,708163969013848120569928867862),(2249,131405733748886),(2250,1076475772011995286),(2251,1126036808993792167),(2252,133606703653083),(2253,76171477315288313732997298),(2254,8781668108612425670807),(2255,623997346814246135751838908601),(2256,1094495118390911155),(2257,309519165923789295375412879377),(2259,86446239810705903323439126),(2260,8117414155483744403483),(2261,304929558446005616180900176293864406155408),(2263,1117025760575848616),(2264,1121527711808282791),(2265,4178562653427602455032463983239194),(2266,103679292581528165545555076181231359021737158279998842706481832080),(2267,124808663982230),(2268,16040927442),(2269,1121527712949215415),(2270,1121502422772408501),(2271,138005018206358),(2272,9298167940976811344081),(2273,1130540411976687799),(2274,66800715464475091397607563),(2275,8892402620099978600593),(2276,1017924029993238678),(2277,4624867290104531573915252033724550),(2278,5091498902227153875753282787934406),(2279,309519165923789295375412879389),(2280,74962329909532379659346065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46427984f72351 0x2c8c2a5843517d6 0x40145fe82450a2a 0x12925f5c5f1193e) (w 0x144c2938487196a 0x1e0c0ed80850a22 0x472c59085f90fe2 0x38940a1813b17d6)) (q (w 0x19fc6368719095e 0x301c08e90c5190e 0xbcc1e98b1b0c22 0x7fc8708beb8be2) (w 0xa4002868f028e 0x301e83a847497fb 0xb14643ccf915a1 0x32d6208841306c2))) (q (q (w 0x532802d1291395 0x41d671b867f0c22 0x7fc0a38beb17fa 0x2fae34780050052) (w 0xf4c58d905d1e15 0xa1479988f897fb 0xf3c19e847504da 0x44a671290e0a18b)) (q (w 0x2fac1428fe90c22 0x15c48dd4beb8052 0xbcc3a28b190dce 0x3312897c3d30e12) (w 0x3c2c37091718c5a 0x2f6458d8faf0022 0x742370c3d30e12 0x15d42bc82450316)))) (q (q (q (w 0x1b9c487833505ce 0x1b84138843308ae 0x1c64694813b11c6 0xf4c38485f1225e) (w 0x327c2bc91aa88af 0x417420490a31fb2 0xecc1d78fe3232e 0xf4c58d870908ae)) (q (w 0x51c87d85f105e6 0x1a3c5f580050052 0x31442b88cc488af 0x31b438c86e1895e) (w 0xf4c82ec7091fc7 0x14014845720ea 0x1b8c4c740058d1e 0x164c00282851fd2))) (q (q (w 0x4522002c02917d6 0x19e441b40298892 0x6cc2d190cc88af 0xc3439688608b47) (w 0x267c8a58475119e 0xbcc88c894b16a6 0xc3453d90328d1f 0x17c48a88475119e)) (q (w 0x3ec2396c7110e66 0x29ee00882770016 0x1a3c39684451e66 0x1c4486287330052) (w 0xa647c85f70c3a 0x47401483a92251 0xa622b86110e66 0xa4347ce3721c1))))) (q (q (q (q (w 0x7fc00284570e66 0xf3c7784029828e 0x115c014872d9af6 0x450a014c00505e6) (w 0x454423a88cf061a 0x31448704beb8e66 0x38dc87d4d7ba33a 0x446474d8beb1af6)) (q (w 0x23e433c90c50e22 0x184439989c50be2 0x3bcc399915308ae 0x7fc0a380290b26) (w 0x1a47004029800a 0x15648c789f10b56 0x27c60a1811d1522 0x2fae4c0874b1135))) (q (q (w 0x1f9c2fc85b113e2 0xb6c467919113b6 0x2af43878c6d023a 0x15648ca49f1906e) (w 0x27c451883b29af7 0x466470449f1906e 0x41dc4c44a31906e 0x17e42d8873f1276)) (q (w 0x1dec4ed8b650fce 0x18347d68c5b2322 0x5f44c04ef185b6 0x19046a34f339276) (w 0x1b14363857d0e02 0x1c3c1798ef10e7a 0x16c43be882b076e 0x469c4ed87e70bf2)))) (q (q (q (w 0x11248124701823a 0x16c454987010896 0x469c4ed87e70bf2 0x17c408e83a71462) (w 0xf3c1e4870f18da 0x1c3c55f470193e2 0x129425591c88efb 0x112439e873b09f2)) (q (w 0x1aec789900704e6 0x160c2a9877d074a 0xf3c4c7870115b2 0x31b44f883c907a6) (w 0x1c3c01481ff028e 0x2dac76a4701800a 0x20ae51983b28efb 0x1c3c6368abd21f5))) (q (q (w 0x2a4e1e990fa9463 0x1c3c0a38c6d1462 0x421a380c0050e02 0x28c65ec87090c56) (w 0x233c5f590e11486 0x43825b5c11d05b6 0x7fc5b58beb87a6 0x2dae3808029000a)) (q (w 0x4ec62890d70ac1 0x25ec0a6867f1486 0x3dba778c6110cfe 0x3bc41e983cf0752) (w 0x145b5867f0c22 0x1d025b5c7010052 0x9c422286750ade 0x3c4c1b68eb90ac2)))))) (q (q (q (q (q (w 0x1df47ad4ef18206 0x3bc41b68711088a 0xebc2c181031e26 0xa40028b6b0e02) (w 0x2dac71b870117d6 0x290c8b88f2496d7 0x1c2451886df0dba 0x51c87d8a3197b2)) (q (w 0x3bc62558c9097d7 0x2a4e0a38a9317d5 0x19fc52186e10e11 0x18444bd8e37029a) (w 0x53471b4a438cfe 0x19fc52183d3079e 0x143088b6b1526 0x1b92380c7010052))) (q (q (w 0x237c2c14a439f32 0x2ea44b2828d04aa 0x1fc43c181d7023a 0x3fd463e85b10bf2) (w 0x19c0b3883705e6 0x3e9438983630822 0x34a44094a93886e 0x2a4c76185931206)) (q (w 0x19c41b81ff1fea 0x3e9438983630822 0x168c12b4a93886e 0x2a4a2d1cc7d08f2) (w 0x1438088370cfe 0x40447e988469527 0x326c504876105c6 0x6cc63e4b6b9fba)))) (q (q (q (w 0x91416e82e91b96 0x18ac7858bfd1f5e 0x346c4878fe917b2 0x2dac21b8fcf0e26) (w 0x17c41798ab51632 0x3eba315c4370e26 0x1d841d783b30542 0x18aa5f5c4371f9e)) (q (w 0x143808029028e 0x470c47c40059526 0x1c067ab87ae8053 0x3caa549c0051175) (w 0x2ff66738ccb079e 0x326e487916f1e55 0x3c4e23b882d1e55 0xf241e78c5b1ce9))) (q (q (w 0x326e11a8c9a9eaf 0x231c7ef8c251089 0x29dc29391b49f33 0x15442d28f0b094a) (w 0x1b846288b0d0b0e 0x3fa432691c3095e 0x2f64636867f122a 0xbcc5e483d30e12)) (q (w 0x22e446181470be2 0x452293ca93000a 0x50c7968afb06b6 0x230c795917308ea) (w 0x456257867b11f2 0x1696135833d037d 0x29dc77384ef11f9 0x1492277c4af0cf6))))) (q (q (q (q (w 0x3cb42778fb1977e 0x22342d281150792 0x17e43f8875d1bde 0x3dd446288bd1dfa) (w 0x22d445c88c305e6 0x149c4658593119a 0x42fc549867b000a 0x45600285271196)) (q (w 0x42fc33d8f75238d 0x149c4658a93022a 0x2ff44224115800a 0x4540f8914f22ea) (w 0x1b2208ac005028e 0xc3c5b88721084a 0x200458e88351c96 0x17e43f387eb0fd2))) (q (q (w 0x462477e430f8cc6 0x230445688c5061e 0xc3e46388cb119a 0x2322212c6eb1195) (w 0x232c2c98425061e 0x21147ab8f12861f 0xc3c0f8914f22ea 0x17c45498527022a)) (q (w 0x45600288b5028e 0x45451883d31579 0x19fc45d430f87a6 0x42fc0028115106e) (w 0x456002830f1196 0x103c1d780f91b31 0xd8c7e48fe50822 0x1092187c8b90e2e)))) (q (q (q (w 0x10646cf44ef9792 0x20d43908b710d8e 0x17e43f587e9163a 0x198c64d888d0b82) (w 0x231c3318f99084a 0xc3c46688c909de 0x13be0028115118a 0x232c3848fe31175)) (q (w 0x45418784ef0b26 0x1e248a744ef800a 0x4540a384ef03e2 0x3e9c35789e489df) (w 0x232438b902b17de 0xf3c1e48e750dd6 0x13bc08a83d31196 0x31b445d44ef800a))) (q (q (w 0x4042d145278e26 0x2f3c20882dd05c6 0x1c4c1b1902b1f4a 0x149c27745a3886e) (w 0x414a002c005022a 0x3ffc432835b0b82 0x346c4878335046a 0x461c2218ffe822b)) (q (w 0x210408a91cf10ca 0x222c44188852346 0x386208ac00510e2 0x229442e84270112) (w 0x27344a389c11cb2 0x22461385ea89df 0x2514451885b02da 0x21348e788428a4f))))))) (q (q (q (q (q (q (w 0x17aa364c663184a 0x218c15e8089158e 0x13bc29386c9129a 0x346c487830d0476) (w 0x111c4da478997ce 0x1c0441f48ada0d6 0x27044568e59114a 0x26c2380c9cd128e)) (q (w 0x451a460d06b088e 0xd3c3f883af0f06 0x228c2e0804f0bf2 0x25c447789af1182) (w 0x3c2a477c945138e 0x14ac005801504aa 0x41ac223801104ee 0x2134717884292e3))) (q (q (w 0x1b2636483152282 0x5b404483151c31 0x1b244a688ab10c6 0xb94695823b135f) (w 0x23bc4b883cb08b2 0x4543c484190e02 0x453a014c0291636 0x116208acfff0886)) (q (w 0x4544b88a318796 0x7c4487847b05ca 0x3fa40148fe91636 0x423443d4029800a) (w 0x23e41a087151082 0x210411a88649527 0x2a4c44291a3239e 0x2a4e441847708ea)))) (q (q (q (w 0x5f42fc89f507f9 0x31b436749f58b6e 0x10644fa887b0e2a 0x222c44182bd1526) (w 0x4492367c00510e2 0xecc1a7913904f2 0x1e0c284811d1f46 0x1c5459085f90fe2)) (q (w 0x11dc11d8be70be2 0x2532563c475061a 0x1fc43648a9b143a 0x13bc8aa8e4d0a4e) (w 0xc3456388f918da 0x2f9c23b84750476 0x23fc15e89f48a4f 0x41ac223918b1286))) (q (q (w 0x19b449d46c98832 0x4d47d1834f2272 0x2c842fc87f10eba 0x23bc20c85f10d92) (w 0x394a364c6cf0a4e 0x111c7d6852b0c42 0x1c54179906b1f9a 0x464408e8d7a93eb)) (q (w 0x27d48aa87f10f06 0x1b2438a8f7518da 0xa601486cf0a4e 0x210420c80892261) (w 0x220c41682bd1526 0x4742f888711116 0xa141d6834f0766 0x2f448c482da8d93))))) (q (q (q (q (w 0x8c423d833d0676 0xd3c364852708b2 0xa141d983ad023a 0x14014826d04d6) (w 0x210441681148053 0x11dc23d82e50be2 0x41ac81d411583e2 0xb6e101911710b2)) (q (w 0x205c41e85f516f1 0x250c47f82bd14d2 0x106483588c1115a 0x11dc23d82e5061a) (w 0xb9416d834103e2 0x149e0f8847708f6 0x28c429382851e51 0x11dc23d82e5022a))) (q (q (w 0x1401481f10406 0x17ac18a8ac88053 0xd3c02741158112 0x17d617483468a4f) (w 0x1b261188ce308e5 0x24f2367c3811f45 0x222242cc89502de 0x1b3c22c48ada05e)) (q (w 0x230637588888d9f 0x46ba4fac8871792 0x28c68358be7088e 0x22a44dd834f20a5) (w 0x274c4a58f8f22c6 0x252429388a69527 0x3e8c4bb88f7136e 0x2b1e85e85278dd6)))) (q (q (q (w 0x11be19b846f1526 0x22a44dd86a518c9 0x2b1c4e989cf10c2 0x11bc23a86a58832) (w 0x11da237ca3119ca 0x28c4672846f0d4a 0x33945e48a311bea 0xa44bd800513ea)) (q (w 0x8d46ee8ffe88df 0x473c4208865230e 0x222c44288832346 0x25c45f346a590e2) (w 0xcd436749719636 0x26bc11d86cf88f6 0x1e2420c88ef0e02 0x1423786a512e2))) (q (q (w 0x31aa3c4c02912f6 0x228c3318419061a 0x3cec23b847b114a 0x25c43c481f103f2) (w 0x25ec23786a50be2 0x4523c4c0050052 0x149c792886304f2 0xbcc186913309de)) (q (w 0x26bc38040838106 0x20c23a841911de 0x20e00286a51462 0x20c11d86cf08ed) (w 0x11bc35287891462 0x20e014897b000a 0x28c404181f90eb5 0x1423786a50f12)))))) (q (q (q (q (q (w 0x26ea014c02912f6 0x20e5638fa3069e 0x11d208ac1350d1d 0x4124186877b0eae) (w 0x5f415e8203209a 0x21048e390fa88df 0x21c4441887b08de 0x46fc7d1446f8cf2)) (q (w 0x1438a846f026a 0x11be0148bc911f2 0x3c94293c1351e89 0x39a367c23120d6) (w 0x2184454899f02da 0x20a073c9d31296 0x22b467286cf1bea 0x11bc4bd8bc9000a))) (q (q (w 0x11be535883e8107 0x1b3e899838f1a35 0x34ac48782e520d9 0xe0c0b047018476) (w 0xa920b0c36d0092 0x3e8c2c1815f0ae6 0x470c41542a5826a 0x20c7f486a5026a)) (q (w 0x16143734757800a 0x1a9438482f30d9e 0x1d5c00280831fd2 0x1c2435289710e02) (w 0x161604180051fd2 0x221444191a31081 0x33c2380c8711116 0x149c25582310092)))) (q (q (q (w 0xecc2c38553050a 0x1c0409a8d290b06 0x17c441686a48a4f 0x1404185270d4b) (w 0x20f437b87228eaf 0x3e3c15e8a690cc6 0x26c44a188ff136a 0x11ec20c830d0676)) (q (w 0x461c11d906b17ce 0x1d6e09a8d5c8def 0x1d5c11d86f70549 0x20c01480050a4e) (w 0x40c0b040298b0a 0x34a42c385830956 0x25ec38081351f46 0xa944bd8a3082c3))) (q (q (w 0xa40b086a50476 0xa600280830b0a 0x3e8a041c6631d75 0x219c45d81352272) (w 0x10920b0c029000a 0x584293c8c91a7a 0xa6014800510ce 0x166c26680ef0901)) (q (w 0x29ac5758c4317f2 0x41242c5858f0ef6 0x5862db908d02fa 0x7c40b08c9910f5) (w 0x316c44184791082 0x2224433887f066e 0x111c438888b07a6 0xf441e783c91ffe))))) (q (q (q (q (w 0x58634f80050052 0x3ffc4338c5b0e01 0xf440b083cf0792 0x222481780050052) (w 0x1401483d107a6 0x20cc82f85f882c3 0x20fc3d787a914b2 0x5b444184270b82)) (q (w 0x22240b0914d10ca 0xf4c43388711116 0xa6002802907a2 0x144448457205d) (w 0x28720b0c0290e66 0x27c444186fb0f3a 0xc3423b81f110e2 0x1484433808908ea))) (q (q (w 0x58444288cf1082 0x32240028abd1112 0x2f62240c0290896 0x9e417d89ed21ea) (w 0x230429080891e4a 0x21048998481110e 0xbcc23a88cf061a 0x32240b0888510ce)) (q (w 0x58600280290896 0x120641b867f10f1 0xf4c44486eb110e 0x142258c8902c2) (w 0x120401441618052 0x1b7c62c4481800a 0x11d412283351ffe 0x58401485f108ee)))) (q (q (q (w 0x586240800512f6 0x58422484451ffd 0x14240802912f6 0x1424088871182) (w 0x1336636887882c3 0xf4c4448481205d 0x20aa0b0c00502c2 0x58438783d1026a)) (q (w 0xc5469340298052 0x161671b898e8903 0x162e1e881351a7a 0x163e5f689e71139) (w 0x4522c5c58b02c1 0x162c01481610de6 0x5861e88d3c8053 0x3fa458c8ac11ffd))) (q (q (w 0x162e1e9871706c6 0xf4c82e800510f1 0xbcc00280290b16 0x35022c5c0051112) (w 0x2b0458c918f0022 0xebc38b8e3317de 0x1a96688828506c6 0xf4435281610229)) (q (w 0x58617980290b16 0x2c645608c0b1ffd 0xbcc817871706c6 0x162e00281610052) (w 0x5841798505205d 0x14014858b079e 0x2c6431888f48a0b 0x1c5c1b18d1117de)))))))) (q (q (q (q (q (q (q (w 0x14141e881150b17 0xa417981610de6 0xa141568638822b 0x141651a82f882c3) (w 0x400a37bc8a121f1 0x3e943188cdd1582 0x1c4c41b83631a22 0x211a380c4371f9e)) (q (w 0x17d416e8c7d0366 0x1d84380872d068e 0x1c0621b8477048a 0x3444014862b0229) (w 0xbcc38082a1067a 0xa408a87610be2 0x211c2d890548c57 0x3a3c72682dd18fa))) (q (q (w 0x23e463683470bea 0x7c43b0871305e6 0xa408a843708ee 0x9ac09a8bea8e03) (w 0x45401487010c56 0xcec58c8ffe8c57 0x11dc315823b066a 0x1c4c00282f30ec2)) (q (w 0x18ae08a8029086e 0x18ac1e887130999 0x4560148005022a 0x219c1e8830f0a4d) (w 0x1608a8029000a 0x23e40a091bf075d 0x5040f44029800a 0xc3e10f8185022b)))) (q (q (q (w 0x13368b186eb21a1 0xdb454d8381180d 0x2d48ab800f0fe2 0x1334293c08505e6) (w 0x9e478b81ef0b52 0x5041d783b315b2 0x1c6c18790290fa2 0xa447c8bc9000a)) (q (w 0x1d0c35b81608053 0x327c1428f10861f 0x1410f82f30052 0x18ae3318ed68b53) (w 0xaf45348b790ec5 0x210c29088a48e03 0x1d5e5b8899a8e5b 0x31b438a81411b41))) (q (q (w 0x1ae45194763800a 0x5041d783b30b06 0xc543804789800a 0x1c0642188a3114a) (w 0x251c4a583150c55 0x18ae438884d128a 0x15c42bf479d929a 0x1b3c79286e70c5a)) (q (w 0xa41798bd90e12 0x1cb438046cf8f12 0x17fc04187268dcf 0x20d437384270e4a) (w 0x1fc43f587e9163a 0x18ac80284cd0bf2 0x42f44e94083a052 0x149c7bb40838106))))) (q (q (q (q (w 0x9e451984af0e36 0xebc1d98ad90b0e 0x458474c85c10282 0x143e886cf0106) (w 0xa43c485a92052 0x20e0488e268053 0x1336631828d1c81 0x325a293c0911701)) (q (w 0x3abc81e45a9827a 0x141148d050bff 0x3d8c56840298052 0x7b40308c770c57) (w 0x1b3e112812d03d2 0x12544bd80491531 0x3d8c631836d0706 0x7b40308d05075e))) (q (q (w 0x1b3c112812d03d2 0x1846828ad08707 0xe0c74481e903da 0x140148225025a) (w 0x87c7b28ea88053 0x60408a4383800a 0x1adc71e4115843e 0x379a24ac8f90cf2)) (q (w 0x4541c1821f027a 0x5040024115800a 0x1b3e4818ad08707 0x36c44c846e78706) (w 0x1c063f488351136 0x150c313849f1459 0x198434c8cd50d2e 0x150e59086790e02)))) (q (q (q (w 0x11c42a191bf0769 0x24ec2a1c8f90e2a 0x4c1e890290bf2 0x17c447c87151642) (w 0xf241e78011022a 0x11c433c8f611c6e 0x1a5e1c186e70052 0x1a5c8b4854322a5)) (q (w 0x1c547b080111c6e 0xf242f888f90cf2 0x45481483cf07a6 0xe0c014847107a2) (w 0x39ea2a1c6e70026 0x228234bc3b50c62 0x23fc47389b11bde 0x19c7ea472d8022))) (q (q (w 0x1cb4139881d144e 0x1fc4380875d0cc2 0x1d8c5de8b2122d2 0xf2400285f10f3a) (w 0x45481483cf07a6 0xa4238846d07a2 0x34a42a186e70706 0xcdc88284788707)) (q (w 0x2d46088ad08a87 0x3a5c62046e780c2 0x7b403086e70012 0x14179814103d2) (w 0x34da08ac383022a 0xf3c1e9849704ce 0x131402543838906 0x17fa241c0d701ba)))))) (q (q (q (q (q (w 0x1408a82291206 0xbec13c8fa0822b 0x1a3e0a0868e8e03 0x1401483d3022a) (w 0x4562238af48053 0x5040f486e703d9 0x17fa396c7d10dcf 0x5044f247639eca)) (q (w 0x10240f7478997de 0x10261468e3d076a 0x1e245e4868f0009 0x3e7a347c029000a) (w 0x9406347898566 0x1e760578f82818f 0x410240ec7151ca5 0xbcc4ec482d8e2e))) (q (q (w 0x233e0f28fd0915b 0x3022477c12f1ff9 0x1e9448849718cf2 0x26be24e8d0e9223) (w 0x28fa4ddc7171775 0x1c5c6bc49d98d02 0x14fe33c853e93e3 0x416a4fac6832139)) (q (w 0xf347c24a2d843a 0x28d61f08fea9463 0x3c8251fc6811d0d 0x1a043e64a698282) (w 0x2a4e2eb8b6c8f9b 0x33d224ec49d1a9d 0x1c5c7d34a998e26 0x1ffe30a87fe958f)))) (q (q (q (w 0x418a504c7131411 0x80484b4ac9845e 0x2db6100902295eb 0x36525c0d1411fbd) (w 0x9740764bbb9692 0x13e0fc804e81db 0x197212ec25f09a1 0x1c4c7ee425f84e6)) (q (w 0x10263a1840889a3 0x293200ec24f0039 0x87c602465d844a 0x233e07c88ce97a3) (w 0x2eb25fcc6831ba5 0x1b645494bad845a 0x2ff62108c129527 0x1de23a5c1f90e95))) (q (q (w 0x19e46b4477983f2 0x10240ca8ad0980f 0x10260a08e2103d2 0x7b205ec49b0179) (w 0x302671081e91bca 0x2ece6be82dd1765 0x26fc37b866316b9 0x26fe4d889b511fe)) (q (w 0x304e09e813704ad 0x26fa612d17d0d15 0xecc10f8bb1050a 0xc34612898a937f) (w 0x20d44df840308ea 0xd5c3f587e9163a 0x9540528e8f00c6 0xecc1d783611ec6))))) (q (q (q (q (w 0x8a45138f950282 0x455c7469168937f 0x9540528065137e 0x7c47ca8a271ec6) (w 0xebc1b083b3044a 0x2e0c79c49bf8282 0x26fc5d8c14103c2 0xecc5f481410766)) (q (w 0x32d463349bf8282 0x2fa651381410826 0x16403182f1235d 0x161c3388eb115a2) (w 0x19c651381411d72 0x240078e370169 0x1c643384c2585e6 0x5045138be9184a))) (q (q (w 0xbcc1e983c9079e 0x101c04091ae8ce3 0x6445d88eb9076a 0x5043388199032a) (w 0xf241e78229043e 0x26fc23683d308e2 0x30243478029000a 0x20600281410052)) (q (w 0x104414681910705 0xebc0d884332056 0x20438b83631752 0xa600280290282) (w 0x20642a85b91085 0x40620d8c2e32005 0x44cc7ad46718a56 0xc5450e468f888a)))) (q (q (q (w 0x3af416e82ca937f 0x1c3c21b8fa508f2 0x309619d8f0e9813 0x160a613c3c918e1) (w 0x290c39e8be91ce6 0x1c4c21b868f0282 0x19c0c8879a97d3 0xd8c5d48fa50822)) (q (w 0x50421b871317d2 0x2fdc75b479b8452 0xdb400780ff0206 0x19046c290e097d3) (w 0x7c48028bdd0902 0x120600286110452 0x16e43ba8a6722ad 0xed451987111d36))) (q (q (w 0x15343e884af17d2 0x3a648a985870b06 0x7c47ca81410902 0x8a43478225043e) (w 0xbcc00280290f36 0x1e6e387882a8903 0x11b47168825157d 0x160c2ac85530f36)) (q (w 0x17c4002821f0282 0x11b601484810e1e 0x34ea240c75d07f5 0x1e6e47c85f70282) (w 0xf245f48b370769 0x20dc2fb87d10f36 0x11b4779867911f2 0x3e540a0802905e6))))))) (q (q (q (q (q (q (w 0x2eca236c0050452 0xecc55a8beb1762 0x245f4479b8282 0xebc7ca879b06da) (w 0x1ccc347814107a6 0x11b41e98abd0452 0x11b6002802905e6 0x11e41748eaf18c1)) (q (w 0x10dc5048e2108ee 0x3c7c47d468f984e 0x7a40f680610d1e 0x3414315468f8282) (w 0x5040f481ed00c2 0x1cec2fa84788c57 0xed40d386b30896 0x2b44658802f0ab2))) (q (q (w 0x7a40f680611d5e 0x1c3c31583cf0282 0x1a3c60488d10beb 0x187400a468f8282) (w 0x309c47c88fb0bee 0x5040f481ed00c2 0x115c57b862b079e 0x18ac1e9868f1de6)) (q (w 0xbcc002802908da 0x11b633189a4800b 0x22f2347c18f1899 0x1c5c38a88b51bde) (w 0x168c31883b48e77 0x17240d0801701f2 0x19c16582e318fa 0x10dc1b18fa50822)))) (q (q (q (w 0xd940cf45a38e1e 0x1e6e36285ab0b4e 0x216a415c4890d79 0x23ee15e912b062a) (w 0x10643bd8a6b07fa 0x133668284cc9413 0x3b12519ca2d11d1 0x5cc4554a678792)) (q (w 0x24f42dd8894957f 0x2ec61b08fc4966f 0x210a5d9c5d90c09 0x7d46f94be983f6) (w 0x217c4ce88a70112 0x5f470c4beb9192 0x2fc65f888669813 0x313646681f31155))) (q (q (w 0x318621984311f1d 0x319621984310edd 0x319e62d84431f1d 0x2fa65f881f317d1) (w 0x31c638a8f7d1ee9 0x2d6263bc16d0a09 0xb748ae4c7d82e6 0x309c21b8fa508f2)) (q (w 0x32d61b082589937 0x337614486811edd 0xa243408b070f99 0x33d61e4847699e3) (w 0x337430d8fad155a 0x22fa556c3230652 0x343e6fa8857227e 0x399254fc447153d))))) (q (q (q (q (w 0xa2434084791e46 0x3d9c7404d27955a 0x12541da4c139826 0x19e414483091dc2) (w 0x7cc44f44958662 0x232c0a08a3c9a6f 0x182269ec0850112 0x42126a7cecf1e0e)) (q (w 0xc8c23a4d5d84da 0x145ef4d69888e 0x38dc153814c9af3 0x53633f8d851c4a) (w 0x3372153c61121c2 0x40ac1c14d7b8c22 0x50c09d88f51f5a 0x27946058b190b16))) (q (q (w 0x2fbc1b187170d02 0x8b471b89828707 0x132c63d458b8282 0x2d6440285b11642) (w 0x2694213816d0cc6 0x279644f893f117e 0x2664605c5bb18e5 0x5b4809883f069e)) (q (w 0x402c3bd8a6b084e 0x5b41fd4d959136 0x26fc4214d9f884e 0x29ac5428d9f1146) (w 0xd3c8c8877b0efe 0x15648ca918f023a 0x393445d893b1b2a 0x31f24dfc74518da)))) (q (q (q (w 0x231444688bd0b76 0x1bd43904dd3916a 0x1dec3bf8835163a 0x24f433180891be6) (w 0x2514718884d166e 0x47346284de5912a 0x36840a18afb0a52 0x1c543a184af1c6a)) (q (w 0x9e48bd885a9beb 0x404c1a783ad107e 0x1dec535842702da 0x226c805877f150a) (w 0x374c6f28df51c9a 0x279412089bf0e2a 0x1404002858b03e2 0xf0242dc2a70706))) (q (q (w 0x9043d7885d154a 0x396446389a7107e 0xf064a388a51382 0x142c581f110b6) (w 0x216e15383830a02 0x218c18a80890a09 0x26fe466816d0482 0x25344558107135a)) (q (w 0x7c42c5885b139a 0xa9c1c18501000a 0x260c8c48da08b17 0x22ea42dc141045a) (w 0x466a70ccdd32312 0x389e3a28de52342 0x7c471387151bc9 0x1622713c5011c32)))))) (q (q (q (q (q (w 0x467c1d386bd0c5e 0x36542ac8e2fa336 0x38ce3a28c6d1c9a 0x287444d8b81107d) (w 0x29ac54289891c9a 0x3934805877b0efe 0x389c71987151bea 0x7c44f282411c32)) (q (w 0x1404002885b0b16 0x216c1e082a70706 0xe0c280800503e2 0x8b44df43c1854e) (w 0x25344558107135a 0x140400283c1139a 0xf06153838303e2 0x1f3435b83291edd))) (q (q (w 0x1a041448b07075a 0x1adc35783b48b17 0xf3c2388cdd1e46 0x2a8c14486810b16) (w 0x40c21e0c2a70782 0x18d43a2485b800a 0x64c080871b0b12 0x7a437385ff1d16)) (q (w 0x401a31ac7d10282 0x2e7c76f49bf866a 0x374c4634b9f95b2 0x26b44f289a69ba7) (w 0x37d63a18f7c93cb 0x46443bd846f1311 0x7cc43c446f82da 0x226c49d846f1c33)))) (q (q (q (w 0x27947aa89911ba6 0x44cc1d78c71023a 0xd6c1e59083071e 0x11dc23d82e508b2) (w 0xf2e28080050c56 0x1840048e971961 0x7a40f680610d9e 0xea46d0446f8282)) (q (w 0x19fc25791890c7a 0x393426991908d9f 0x1adc7b74c719ba6 0xed46f28d950e86) (w 0x39342778c71023a 0x28248054c719ba6 0xc347188b8108f2 0x379413c900c9413))) (q (q (w 0x2fa450484ef18e2 0x13be4c88e4d1ba6 0x3dd42ac87151c5d 0x31c641a91809703) (w 0x36a40ee4d958ef6 0x18142d8893b1b2a 0x4740a18483010a 0xbac1398609173e)) (q (w 0x26fc23c84191666 0xf3c1e883c91ba6 0x26fe280800513ca 0x1b3c5c084ef1322) (w 0x11bc4f28d4f0caa 0x141e583d1079e 0xf0415383830a02 0x101416f8b3289df))))) (q (q (q (q (w 0x2ab423d84790606 0x13bc1448aa30d02 0x35e428043c18782 0x1fca277c239080b) (w 0x2ecc2b08c410dd6 0x460c0c7818b17be 0xd1c17382dd1762 0x11e41e783c91912)) (q (w 0x13bc23b8501000a 0xf241e791d1086a 0xe0c21a84ef08ee 0x46244c944ef8782) (w 0x26a44d28983209a 0x269c42b89d70dd6 0x8d410f893f117e 0x141e081f10472))) (q (q (w 0x39d24f2c4ef0a02 0x321a556cf2b19ea 0x3d940f48bb18302 0x2f046234c878282) (w 0x15fa31dc63b0afa 0x260c31d862f0d76 0x26840fd90388c77 0x2534083888b10c6)) (q (w 0x1d14636863a820f 0x30d415683b3061e 0xc3e23d8c9f050a 0x1954786849916a9) (w 0x129231dd1890d9e 0xe9c08c8ea119a2 0x125c35e8e7b0aba 0x166c4cc46cf9456)))) (q (q (q (w 0x14543bd87ab15d6 0x74c30481dd0b62 0x460c08c854d02ce 0x4741d3813b0d82) (w 0x1aec34b4c359766 0x1b3c3178c350b12 0xb9c1398bb31456 0xf441e4846b068e)) (q (w 0x18ec5c08c871c9a 0x26c234bc745079e 0x1064223918b1812 0x302667084a48d9f) (w 0x2c1c08c86b51d42 0x1d0c1d4813b1ede 0x161c5d58e28986b 0x2ecc61a8c8995b2))) (q (q (w 0x11e41a3869704e6 0xf244c1893b0d9e 0x22ec5c08e4d07a2 0x1418783cf0c76) (w 0x18ec89b8501190e 0x1404002830f079e 0x218c18a81068d2f 0x2e0472683d10d2e)) (q (w 0xc3c1e7863b1176 0x41e2808c87000a 0x7ec23c830d2099 0x221442e899b088e) (w 0x41c4a389c1136a 0xf3c31d8b811176 0x1418783c907a2 0xeb2083cc870a02))))))))) (q (q (q (q (q (q (q (q (w 0x4ec22191cb0a56 0x18ec6d084770286 0x316c6128e352312 0x11dc2219006861f) (w 0xf24803469798b6 0x309462d830f0d2e 0x13bc4f282a7020e 0xca43e641078782)) (q (w 0x2c1c6bd82a7879e 0xc3e08386810512 0x349c2388f230d5d 0x1adc1c1858b076a) (w 0xa9c66e830f0783 0xa245518681160e 0x5344c74107820e 0xa92187c1070c22))) (q (q (w 0x29dc4c742a587a2 0x1eac40185150996 0xf4633183151a7a 0x26fa277cc8708dd) (w 0x30941e5863b1702 0xf44430824109de 0x274c4e589c51296 0x41c48c80051356)) (q (w 0x3094633830f0706 0xf4443082411916 0xc3c1c189c51296 0x274c48c80051356) (w 0xc3a1e5c1071396 0x1a041538f6f0782 0x25f41e582891546 0x144d64107820e)))) (q (q (q (w 0x412442b430f9236 0xf2e1e48ddc8783 0x229c4a491211385 0x318467a8f8e87a3) (w 0x2f7a2c5d1791942 0x393231dc005045a 0x19e40428f2f15da 0x1b3e2578b988d2f)) (q (w 0x16744c688038996 0x1dec2dd816f15d6 0x229c4648beb133a 0x2f7c12086eb13a2) (w 0x1447c87190c76 0x8e45ef491b820e 0x1404002891b137f 0x18ee31d85009237))) (q (q (w 0x7643bd8a6b07a1 0x229c4a488c902da 0x14bc48343d193a2 0x1bac1e84907895e) (w 0x1014120869707a3 0x14040f881070c76 0x140400289bf1236 0x1674401898e8c77)) (q (w 0x5bc6f9877b15d6 0x22a438c899f1f72 0x5b43b881d89237 0x232c34b891b1296) (w 0x8e411682411152 0x274c48c80051356 0x41c47c81f10c76 0x23e430884088c77))))) (q (q (q (q (w 0x299c8b644098c6a 0xf4231ad0c51942 0x42fc152869717d2 0xbbc59943d18c6a) (w 0x150423d8bf50d32 0x19e466583410a7e 0x101415283d105df 0x18ec20490c50c6a)) (q (w 0x3cbc30443d1820e 0x4541e5916c880b 0x41c31d90c507a2 0x171c4d784a487a3) (w 0xbbc07346358b8a 0x16c42c58393054a 0x26f44be86050c6a 0x39e08380051356))) (q (q (w 0x39c08a83cb1f1d 0x102428083d11196 0x39e08390c50c76 0x225442680891be5) (w 0x153466f43d1927a 0x1ebc4c187df17ee 0x26944c98b211bde 0x87c49f830f113e)) (q (w 0x14040028141045a 0x2a9484a83c08813 0x264c6f787af1306 0xc3c45f889f134a) (w 0x7c42808005127e 0x1b3c88643c18812 0x1ebc8238aa50996 0x109c39d8f8d0b76)))) (q (q (q (w 0x233446288bd057a 0x24ea2c5c8b5111a 0x1dec575859d1006 0x2cdc44a83d102de) (w 0x9f21e8c94d127a 0x1e1451287910002 0x185c130400184a2 0xdcc14980010c26)) (q (w 0x310c1fe82fd05ae 0x1e82000c2bd143a 0xdf41aa86670fde 0x1c9c39282b709d2) (w 0xff40d781ad0212 0x220c2138d9f0b76 0x4084c9c71146 0x266441f889c84c3))) (q (q (w 0x2a146d482611342 0x1dcc5358b65106a 0xf44805877b0efe 0x90434b858b04c3) (w 0x1a141c983c1047e 0x10240f885010d3e 0x2d9454280008527 0x63bd877f14d6)) (q (w 0x215c0be80892092 0x24fc45f89a51326 0x10241498239046a 0x1434f839303e2) (w 0x3eb471e42938a02 0x5fc030811515a2 0x7a40f683c908de 0x19e42d281410c56)))))) (q (q (q (q (q (w 0x215c6879048856f 0x1ebc4c18aa5212a 0x227c4d289931bde 0x1449f830f117e) (w 0x81c2c542d78a02 0xc3e4468867108a 0x1a5c1878be904c1 0xe4c16b82a505de)) (q (w 0x14042d2869f0d0a 0x23e433c8f750526 0x60be800084c3 0x77408e8e37200d) (w 0x239c202817d0002 0x250c55689b1204e 0xadc13081150796 0x3dd428080050526))) (q (q (w 0x19e447c83830b4a 0x41c1c980e70d3e 0x39e1e78d5c8003 0x38f405981411f41) (w 0x365a0eec6111c4a 0x95c05982618aba 0x32c0ee84951826 0xb0416f8ee708f2)) (q (w 0x1f341e48e6f0362 0x2c1c1848f23054e 0x19f47b082891cfa 0x608380010662) (w 0x10dc3898b1916d5 0x7762e4879a820f 0x21840b68d3d0a09 0xa4e2808b531152)))) (q (q (q (w 0x776387855903b9 0x272c43083150525 0x81c42242938a02 0xa9e5f48bf1111a) (w 0x22f215bc2cd0605 0x1402166cf8d1b52 0x19fc4c142d790b6 0x140400282d7106e)) (q (w 0xf3c64d42d78002 0x10dc23c847709a2 0x168c08342ef984e 0x8e41168001156a) (w 0x44dc282410785ae 0x31da187ce4d1cae 0x1bac5ee88a7062a 0xaf48b58293200a))) (q (q (w 0x1eb4149c5011c9a 0x7c4308814d1276 0xb5c11682410472 0x8b445d4373820e) (w 0x1a4357858886fb 0x7742d585a70c5e 0x77638785590b92 0x7c415e830f06f9)) (q (w 0x262411682410472 0xdcc3878c6d1276 0xb5c00081070a02 0x1cb48ad91ae820f) (w 0xc3e4fd8001184e 0x1812149c2a70525 0x112482143738bbe 0xdf414987ac86fb))))) (q (q (q (q (w 0x24ec1b982a5235e 0x18444fd814d061e 0x41c1778c2705ae 0x464c74542938002) (w 0xc3e0a085f50aba 0xdce3878c6d1275 0x22ec5048da90a09 0xa9c4c48e4d057a)) (q (w 0xc3c1b982a503ba 0x41c1778501106e 0xa4c38782d718da 0x1a4439f41dd8002) (w 0x177c225860708f2 0x30941be9006854b 0x1c3c63682a503ba 0xb5c0838c270526))) (q (q (w 0x39c66e41078002 0x1a0441b8ab50c22 0x241a073c001020e 0x8b412090e10cf2) (w 0x19e441b861105ae 0x41e2083c00101ce 0x309c57b902704ee 0x43142808005020e)) (q (w 0x192430e8679106e 0x39c00088f90bee 0x77609d8c82820f 0x3c8c184803104ce) (w 0x3d647378b070c7e 0x187408383310512 0x20dc2fb90c50c22 0x4073867911f2)))) (q (q (q (w 0x41e09d8aca81cf 0xa4e2b38645116d 0x2c2a152c215109d 0x1cc69242d7843a) (w 0xc3e09a8ad085df 0x125c12d8ac718c5 0x27460143738e2e 0xed40818d2086fb)) (q (w 0x104c21f8ff68783 0x384470743c98e26 0xf46296850c879f 0x3fda202c22f1b05) (w 0x441a1e4c3c9058a 0x22dc0fc8897030e 0x29fc25244099d06 0x60c6fd446f894e))) (q (q (w 0x6540c5888c892b 0x6440c1880a892f 0x13a63de8a0a89a3 0x13a2296c3c714b5) (w 0x17f465b87f10dfa 0x1d6450544e98626 0x1bec37f868d0b47 0xa9443945f58626)) (q (w 0x184e88088b68bef 0x3002315c1931d51 0x1d3a31ac17d1956 0x106c00f808f0ece) (w 0x286c190831d062e 0x1e0c233846313ce 0x5f42cd87e10f7a 0xc763418512811f))))))) (q (q (q (q (q (q (w 0x21aa31dc5530d81 0x8bc0e4430f861e 0x9a40a383f28c93 0x403c1878c6304ca) (w 0x844102888c861f 0x81445d46138c26 0x17542d5466792a2 0x1b3e10287e48d2f)) (q (w 0x1bf63098409030e 0x362367c6cf11b5 0x15e40e84727808a 0x1cb610d8f7a8af3) (w 0xc0a39dc0930e91 0x1d2633e832d04fe 0x18aa2b6c7370ad9 0x85c420462b832e))) (q (q (w 0x84426847378432 0x1bf2204c409032a 0x202a37ec6130316 0x1c4434b47598422) (w 0x225c107884e8d2f 0x8144ab4767a1d2 0x27841fd47719186 0x1e463dd87af08c6)) (q (w 0x7b23cdc2bd1b71 0x2bc1e747a18442 0x135c2d643cf8d06 0x18ee36c863a8f5b) (w 0x4236cc0650a21 0x7423f7ce61153a 0x154c2c148038232 0x216e1b28f02907f)))) (q (q (q (w 0x169a483c3611531 0x15cc0ae491989ae 0x1214243850a9237 0xc341838b16937f) (w 0xed409683f293c3 0x99412a825918c6 0x12742a249e584d2 0x187430f869493f7)) (q (w 0x1a560cb87ac8c3f 0x36c23d6c6770d31 0x260444d893b0b76 0x296e3ae83fc9413) (w 0x299e5058313150d 0x24546fc825b1c49 0x1abc63f4a7f895e 0x2f52543c61104b6))) (q (q (w 0xc4c34449199232 0x28268798a089533 0x3ce41b181951589 0x1ae431683b4953b) (w 0x692552c5830b0e 0x30e44bd4aad8aa2 0x1b9e2ff86e692f7 0x3400b814515b1)) (q (w 0x2bde308814c958b 0x2c1e53b84ed16a9 0x325a58cc20d1081 0x2d6449e4b37827e) (w 0x7c43044b6b9332 0x2ece097837c9703 0x1c5424f855717a9 0x824109884297bf))))) (q (q (q (q (w 0x234609c88d097d3 0x2d6a58ccb1910c9 0x9947b74beb8256 0x12b42c04bf184aa) (w 0x16862d0860297eb 0x62600c42d16e1 0x403c7144c138426 0x1b1c5974c2793aa)) (q (w 0x2cbe3868705076e 0x154c3848a370d85 0x30044a64c358daa 0x318644a8945128e) (w 0x191c39582a11e11 0x89c302472ba03a 0x15bc2ba86c298cf 0x31fe116860498ef))) (q (q (w 0x3142643cdbf0c09 0x4fc6f34c8b8ade 0x326e1dc8cb8992f 0x122c24480171c05) (w 0x33867838b7c9943 0x2eda67ac16707f5 0x317c48e4d25832a 0x11da693c935125e)) (q (w 0xe2408d4d3d9d5a 0x36e208dc15d02c6 0x1bb44e9894b16a6 0x18b4186830b1a9f) (w 0x27826bccba30d32 0x166c85a49e18e86 0x278423387b50fb6 0x16c41c983bd1af2)))) (q (q (q (w 0x2a944914d798e86 0x360e38787431746 0x1ed43ed859b1301 0xebc1db84671b2b) (w 0x35e46c1892313c2 0x15342c387170b62 0x15bc2f684a10d72 0x14024f0c70f0b06)) (q (w 0x27844a84d799602 0x282c857845e93c3 0x2d644ad4d839b2a 0x24dc44b895912c2) (w 0x2e5428088ad1b06 0x1c2438283b70c5a 0x19c61789e1187a 0x15bc35681a70bda))) (q (q (w 0x160c2c3854d0aba 0x8ac11681e103be 0x18240f88221044e 0x1c5c38787430b62) (w 0x361c0d349e182ce 0x5ac4da4b959d7e 0x14ec29e8421162e 0x9a4133881f14de)) (q (w 0x2a3c46c82651c1e 0x79628a813f03ca 0x7b46cac031151d 0x5fc0f286430b0e) (w 0x18042d88b950bb2 0x20bc44941e589e6 0xe8c5748925123a 0x119c3da87a70f52)))))) (q (q (q (q (q (w 0x4413c8391069e 0x3c6498b630616 0x60422a806100ce 0x248a1c8c68508ba) (w 0xe460b383911a9e 0xc1c280831110a5 0x2fa458c43a3861a 0x15041d1839108ab)) (q (w 0xfb403080670302 0x24b21c8cd9308ba 0x2d4c15e83ed8dda 0x18cc3d3c30b0a02) (w 0xfec1fe834f18ee 0x1ea441a8c611606 0x16c423387b50f6e 0x20be38b870f0e86))) (q (q (w 0xc1c28083131875 0x2cec2304ae9861a 0x82444a4b199606 0x1e9c1fe4c6190e2) (w 0x1ed463b87a90c66 0x2c0c58c8461069e 0xe44574882f18c2 0x4740a0857f1b26)) (q (w 0x3274251856f0aee 0x18475f872903da 0x1d0c0f2818100ce 0x18040b387170e1e) (w 0xfbc23b41e593c2 0x4fc132826911b6 0xe460f68c9d0282 0x233c3218d950b0d)))) (q (q (q (w 0x17640bf81bd0722 0x13cc30081d5172a 0xfbe1de891e8723 0x274c4e58b591151) (w 0x2d6449744a3938a 0x1e9e49a892d1126 0x2a5a251c4a30dda 0x1840f6882f8282)) (q (w 0x1c5c38781e50722 0x15fa0f2c9e10c02 0x130c25e87050d5a 0x18940a08c348723) (w 0x1c1400785830afe 0x12943948b950ade 0x7943d283911b7e 0x1c3c4f0860109e6))) (q (q (w 0xe8c3cd41e58e2e 0x207c53781730a02 0x95c4058e0f11b6 0x4e409f8e1511b2) (w 0x204a1c8c1f103c6 0x157401888d50dda 0xe442c1858703de 0x1e6e38b870f0e86)) (q (w 0x5044818eb315a1 0x8ac116879a93a7 0x96c63b479b93a6 0x4e409f89e19c02) (w 0x2ba638781e91d7e 0x1c245e2826907d1 0x7bc2ae86ad0062 0x1e6c1c885830b0e))))) (q (q (q (q (w 0x2ba4113822b045a 0x274c38b870f0e86 0x2f4c547403183ca 0x7a409c813f04aa) (w 0x8842ec85dd0c12 0xc60f287430062 0xc3423382b5169d 0x13ec276869900da)) (q (w 0x2c0c30081f1185e 0xc3459d84668723 0x18b463b8f23069e 0x17b42b7857f0c4a) (w 0x187c5d181f10722 0x1c3c58186010e86 0x1e6e55f89a08723 0x251a4e9c4ed09b5))) (q (q (w 0x21344a688951b6a 0x447a4a2c93d128a 0x27b43d48a1d07da 0x44ec581845f0f6a) (w 0xc3434c8b6e87db 0xfb656e8d9307da 0x24dc4a98cdf112d 0x27b457587b508ce)) (q (w 0x9e445682fb0f2e 0xebc1da8ba3076e 0x128461783ed154a 0x1ae40428b9b0bda) (w 0x7bc56a854d0ade 0x1d0c2d8882f0b06 0x1c3c7668bb70e2e 0x8b4113860103e2)))) (q (q (q (w 0x117e3878c7887db 0xc41f687a50c02 0xb9c1a64abf83ca 0x2ba6036830716c6) (w 0x2d423abc7571331 0x2c0c57482b52186 0x228c03781ae95d3 0x2d4415a82bd00da)) (q (w 0x2dc4452406f9606 0x1e6c3ab81731146 0x1edc3b9883500de 0x2ba45cd8b1708c2) (w 0x2edc4a28bb71606 0x1bc1dc887880df 0x1d0c2d88abf1246 0x1c3c76689d30e2e))) (q (q (w 0xc4116822703e2 0x1be116895103ca 0x1e6e6c190c31289 0x25644b08c7d12b5) (w 0x1e6c49b8953112e 0x1c2461e83b7115a 0x160c5cd854d0d5a 0x16c403781e30146)) (q (w 0x1c3c7668bb70e2e 0xc41f6822d03e2 0x2a94382406f83ca 0x1bc0a085830d5a) (w 0x1be01881e507da 0x15140a08bf3152d 0x18245d581e91d7e 0x2edc3878ecd00de)))))))) (q (q (q (q (q (q (w 0x14d2037c1e50062 0x166c3ab43ed930e 0x20d457589910f37 0x15fc35a8636928b) (w 0x15144acc4c3097a 0x177430483ed157f 0x2edc03782210bb2 0xc63a181e50062)) (q (w 0x1d0c30f8c79152d 0x18040f2c70f00df 0x1dec7a890ba95d3 0x7c4559858f1b52) (w 0x209c51586e91322 0x47470086c318ee 0x9542ae86330b06 0x16c45a38df9170a))) (q (q (w 0x1c5c018870f0e86 0x2acc6d484a29633 0x1c3c2d88b190a02 0x1e1a251cae90062) (w 0xb4430c87d30532 0x15942a78d4306f2 0x2644168c4630e4a 0xfec1fe80ef04a2)) (q (w 0x29ac41a89450f6a 0x36a4805877b13b6 0x44ec34f8b031566 0x2ca128c70f0e2e) (w 0x94456e82410cb2 0x16c489d84a3010a 0x2ba40f880310e2e 0x153e15e89888947)))) (q (q (q (w 0xee45a845659b72 0xc4c11e88852256 0x36a43d3856516de 0x3eec5a385011ba6) (w 0x2c0c0f88743165e 0x109c44d45659322 0x1dec53583fd0c33 0xad43c3cda90b1e)) (q (w 0x11c42c18307023a 0x3eec12a870d0aba 0x1c5c3a18b47170a 0x134c80547d383e2) (w 0x1e1c1cd83fe89a7 0x2a1426988fb05fa 0x402c3bd877f14d6 0x1f4c2808e4d0f4e))) (q (q (w 0x7c438788bb1b52 0x254412089910e2e 0xe6e38b870f0aca 0xfec12780ef05a1) (w 0x29ac58183fd128a 0x1dec4ed87b5106a 0x22ec6d4900b049f 0x9044a8899105a3)) (q (w 0xe6c04286590166 0x24ec0f8870f0d3e 0xc42d88ae90946 0xad41d1439b8e2e) (w 0x29ac3da83fd1a86 0xe421d1c77b13b6 0x402c72685010776 0x1c5c0d187430746))))) (q (q (q (q (w 0x1c3c5818ab31b52 0x208c2f6439183e2 0x2d442b784a3856a 0xe4411e8d931db2) (w 0x1c3c5818ab31b52 0xe46007871703e2 0x1a6416e83310591 0x15bc2f68c2f1046)) (q (w 0x3c300823f1db2 0x2b741c890b689a7 0x1c5c387874309a6 0x20d43da8b428723) (w 0x2acc805877b13b6 0x134e38787431606 0x161c198862d1e45 0x8fc1208145016e))) (q (q (w 0x159600780070e86 0x159456e84d31321 0x7c42d88391010a 0x1c3c3a1861f1746) (w 0x187c22f43918c02 0xe4489d445f8e86 0x1c5c018860108be 0xeec23143918736)) (q (w 0x160c2a689450f6e 0x36a41d1858f023a 0x25143db445f9606 0x3b64231854d09a7) (w 0x2c0c22f823d1b26 0x36a40f8870f0e86 0x166c5ab445f9176 0x1e6a2b2caeb128a)))) (q (q (q (w 0x1ebc3d487df1066 0xad430c879b87fa 0x15342b785ed1046 0x117c56e823f1db2) (w 0x3c38b870f0b62 0x3b6222fc8bb1b52 0x1dec11f85650a9a 0x214128900b15ba)) (q (w 0x16c445d8da908be 0x42dc00781f10e1e 0x2d7c3cd42518e1e 0x160c2c3854d0c5a) (w 0x39342c78501023a 0x2c0c45d8da90746 0x15bc251879a8747 0x8f476c845f8a9a))) (q (q (w 0x2c0c1688b2f0746 0x1c3c3a1869f0b62 0x944007871703e2 0x14021d1c8bb1b52) (w 0x11c48058f231c9a 0x1c24382862d0ef6 0x153435685870aca 0x8fc1208ed9028a)) (q (w 0x1c0f8870f0e86 0x11c645d8da9001e 0x254416880850745 0x1c3c34f85b108e2) (w 0x1c3c4c8825103e2 0x1c5c1cd83911276 0x50c47142518062 0x2b4435c8cee8723)))))) (q (q (q (w 0xe4648183910b06 0x140415e81091331 0x2a0412141099b52 0x29ac41a81090e76) (w 0x1e1c3bd82b50ee6 0x47409a88bb0b1e 0x1c3c3a1869f154a 0x1a140f883910726)) (q (w 0x1d0c30f8ba31322 0xc412886010e1e 0x47422f85828213 0xb44042824f0b1e) (w 0x1c3c34f85b11606 0x93e45d8da90e2e 0x93c4a891c301cd 0x4244c881f10722))) (w 0x24ec128870f0062 0x1098e2e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138555109679287),(1,36271648783038509220282407),(2,106115153797167),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,24846642993039092099235815724867576661325478240270),(16,91284746309640615218200616),(20,1135013221251162159),(24,621519350266832735269264310431),(28,1080987069898670224),(32,7416311777694326096007),(39,2535548817783202240660741470543901),(40,9298276025712023183453),(41,20771479611373918284407259527203119136),(55,76171587986735660392890550),(64,8043483056850581823504),(65,986376289995858059),(71,10322970476148461049646546427814673620320706093066),(77,936862535503716487),(91,927837191354318991),(92,132505044336841),(94,1008923428546789520),(99,114910240563337),(114,309514329630138465305336471574),(115,16644579511),(118,299613830707999702000601530415),(131,14698340499),(132,5091486517385893767325813231067292),(135,64383048328715367900954771),(138,1085473624679514269),(141,64078972100324597892792456),(146,163424406938721689829441093638),(166,1117025764602822863),(176,1071980968410489001),(180,123615100178952994481725446),(181,37783101309053563100954672),(184,9335174031210079281335),(186,117570471193471488694116358),(188,1121502422705283232),(207,7490215850328657715346),(209,981886983952629915),(210,8412728724089973891266),(216,1067478468093370536),(220,121508115734677),(223,9298244511513506578601),(227,8154330176473512747144),(238,12282282131),(242,75869061383926823746388150),(294,166029410197518),(297,23757471843),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(302,13578425000094364835885),(303,616566986126356214876518875309),(304,133604555808915),(305,14905419600110310195234),(306,873791246241448070),(307,873793445264703622),(308,873797843311214726),(315,107214464712872),(318,1324087979945549830),(327,819750800968704134),(329,864778000075071521),(331,1621361843598065703),(334,16616688727486171559200521059907477510),(338,7084198295981418356761),(339,711654513233231905),(347,8781487945385206186150),(356,102266259734699),(357,95669055742090),(358,981871590654828571),(362,9224218816401005437067),(363,6752224489640446550161),(365,477896845173195353846318374943),(375,66497856761726133561598091),(378,1059696320886729280101571313679),(391,9150449852303505703046),(398,932356186829086862),(418,8855301948225745174700),(420,1080969475564880016),(421,106696890622551815101317200),(424,11585073225236054728730),(426,11289920813158069854226),(435,1094478076094660755),(436,837769598330101906),(437,1089971177462849682),(438,1089973376486105234),(441,623996742166607659126263726214),(444,114859759342597481028821024),(446,788217356233130129),(449,9298276039460818215095),(464,11843057419692470886414),(477,1117005969499889721),(478,1116998270905163831),(480,8929174493463661822102),(484,76472970648196653763477643),(485,869295345544462493),(487,7637740263871517638790),(488,7637861884154690543758),(499,136905573605529),(502,8892344070006422225090),(503,9150449851754151936057),(504,1116994424628682904),(514,56825306493165181198278795),(516,58035339139943329654644769),(517,8781492448434473623694),(530,136350045986846),(550,9335178535359059763357),(554,702645114417717281),(555,16980533489),(564,2535600816705977672617048215519264),(566,1008875043591921760),(567,626466576730749234180510990490),(574,80273610948675),(575,896368328807712184897381171210),(576,1950091627960090650),(577,435805674616520401644369838214),(583,2434178864865653355518960026845218),(585,14794739153262386675778),(586,75565021909394467746734237),(587,842258351797813276),(590,1135044011537080521),(600,76472970792326687394119834),(602,170160127129874611701270693198220056797206),(611,1049431081818857606),(614,7158165463546794860682),(615,12765628834200420605963),(616,6899798441129537486876),(617,6511277477095578922831610944913434),(621,119860593524939),(622,113263389532298),(623,119860459298954),(626,153824247165813226898073070772647151149090),(628,299615645240530850851462701088),(631,1094476976314646687),(632,13577925135720098955312),(640,1425454),(642,14508844018487257410519054),(643,8412728724089839567008),(644,708167595791243854139286085654),(647,139104932528309),(658,8892357580805304344770),(659,914318695957930123),(661,1026919683100868776),(662,106692168201999357554458649),(666,8892357587952331268290),(668,8892357580805304238225),(671,132504641470609),(673,8892402627795620307104),(675,1071958978312134825),(676,7416311777694326096017),(679,113253657468971),(688,1089990970819895442),(691,864774697848676383),(693,517249969341432039186687935647780430217282),(694,5132046388762307148335130596581552),(700,74054823978158554413744268),(706,16644227192),(709,23021449862278644759519464824630777576565846048798),(711,86446239585456102966550550),(720,1013430326843277515),(721,13614206068893428342816),(722,1135039613222002857),(724,824246703410520199),(737,2515266406971510306941989988876316),(744,9335079443522806939842),(756,1135030266232520860),(757,12987016787981636993041),(761,1094495670428213395),(762,36574175408367542557073440),(763,7084234350619175419937),(767,824246703410528401),(775,14295441555),(776,1982691),(777,864778000343506977),(783,132507124932816),(789,986388934379659398),(794,371411331631350522738343411743),(797,1139548160987406514),(801,14027399318),(802,711652310518341665),(804,56825306493165181198278796),(810,1117024664621220008),(812,1171591),(814,106113543643278),(819,927847086958583841),(822,11585037196439035723823),(824,76472970675220451356410024),(825,138554573168812),(826,131957301805228),(827,138554371711148),(835,111234162421339913628229664),(839,9224358431288592842909),(840,15906513073),(842,9224362949183079178379),(843,1139531116342124698),(846,1085495067303846033),(850,73449364827075471920709752),(855,124806851911818),(868,564558995374124356240726499467),(871,58034269170230913495998497),(872,7121280982050149761170),(876,8781587041621317828747),(880,134706416533711),(881,16242040998),(882,1117027414004367540),(883,6752292045284460085382),(884,1135043461982617780),(888,213863065600054),(890,13577348638134156230704),(891,810742502202245148),(894,58035339135439730027274273),(896,747788930603469407722496450574),(899,1121529913448792245),(915,62871558931738411075223692),(916,9261369030620589850780),(917,76171514199768712611283118),(918,824246153520562329),(919,240187872860692005465337618449),(921,139104932995265),(923,684626314707607585),(931,14351864145614343323654),(932,1085468127255675049),(933,3579078226246335963158),(934,297135835857880420980431011864),(935,14315123789751604543522),(936,14942159955973048975366),(937,15089733908562725388294),(938,15089887040847405711394),(939,114856808282398596600119356),(940,47153494035810483368894497),(941,824251651280019601),(942,3547451),(943,3121439),(944,1139516821147680944),(945,824246703410618513),(946,3350797),(947,864776900026572833),(948,3481873),(949,111526358554691710335696904),(950,3547409),(951,1089970077414260850),(952,1031429878388105249),(954,12765583798204147130397),(955,3547421),(956,3579078221848289452046),(958,9335178535360401998001),(960,14315123807345938333762),(961,3547423),(962,14499591230488700059682),(963,4422075372044968645818194327756822),(964,128103306305670),(965,297140067504077441804152619062),(966,15973703867),(967,50180385215554181418736295569766285346),(968,1059731987518848873676346228762),(970,19647258394225192691040270),(972,510079050526550572262312034318),(974,932341339932188702),(975,3186995),(976,1013397337870090382),(978,2040037),(979,5111761486350958520346888668307482),(980,3383611),(981,309519165923712734181814820878),(982,76171219038343387319500972),(984,1032514839326225955247297888316),(985,80273610948709),(990,3547457),(991,3219811),(992,68917073743775511530963089),(993,215512333041718),(994,14647165200672710262850),(995,222109402808374),(996,14942313105852063088706),(997,15052993570294320398402),(998,873799495061995695),(1000,1089973376687267975),(1003,16778911919),(1005,3383643),(1006,2842911),(1007,3514715),(1009,9335178534809304006837),(1010,711649014735487006),(1014,3023201),(1015,589328374592813001318297878667),(1017,1089951383434608754),(1021,1121502422637977753),(1023,36271648728982117673140258),(1024,3383659),(1025,4462655056206179551408873255616652),(1026,32644945066126123295170586),(1028,1080944184179867760),(1029,702641815480746012),(1032,115462009725075),(1033,1116972981198831736),(1036,1562782060006162458),(1037,297140974714950986839901093940),(1038,134156727894235),(1039,80273610948714),(1040,224308426063926),(1042,136355885244595),(1043,136355885326525),(1044,123709018448075),(1045,1126034063570518211),(1046,1099011913835569335),(1047,136353267572887),(1048,837771247530205330),(1050,3416445),(1051,16980533486),(1055,16309198998),(1059,1139516821147566234),(1060,133604555956371),(1068,8043618171433854951451),(1069,1126033512673501331),(1077,684627416971264024),(1095,11806208973589243494429),(1096,619043469044415206315850285190),(1110,1080969473349263407),(1111,95669055742107),(1112,720660062952120456),(1120,136349643333656),(1127,85222285762590),(1128,16308756627),(1130,819735405792378934),(1132,837749804301860922),(1133,864771402066083904),(1134,9224214307853307166858),(1135,1126015917870137491),(1137,113259496685702),(1139,981883686357368922),(1140,1008886590141939808),(1141,8892402627796627038377),(1142,34156139261156903793066016),(1143,87421308977176),(1144,1126033512673812693),(1146,76171551124784806201032882),(1148,2048241),(1149,72542412014223955658661931),(1150,8781632078167615832262),(1151,1135006073687965820),(1153,16308953235),(1155,76471457997163262328856714),(1157,8412728728488221728962),(1158,264948488215770193770485899281),(1159,1121502422705299616),(1160,1130540411238703316),(1161,136905372745935),(1162,1695891),(1164,9224362949183415107723),(1165,7859263322892843270280),(1180,6862904954082770862138),(1185,837768498281513018),(1196,1130537113106391241),(1204,37783211917454912755327005),(1206,9298244511517264969932),(1207,133605361311945),(1208,132506319249577),(1209,1292583126337929242),(1213,8929296112644034846889),(1239,138554640179401),(1240,98967590600810),(1242,1080962878159519856),(1245,1099011914909311159),(1247,130855844044995),(1257,121510666289355),(1258,16309248198),(1259,8264925050529462878257),(1260,127558516924591),(1261,3383583),(1262,2629919),(1263,1445673074652561430),(1264,601705660103415278613782675590),(1265,1292568831210160160),(1266,614076899472173896322188918918),(1267,10551947470165694996502),(1268,1292568830941724704),(1269,8264979067335235330075),(1270,3383599),(1271,12986944725439260139551),(1272,1121529911972421813),(1273,41875712444610679281744410467440517142),(1274,932341341542989959),(1275,8855148803293056737310),(1276,18112759891526742782501747786997104674),(1277,623997044361407779714067169424),(1278,133605764063437),(1279,130855844044935),(1280,8412670175645416308881),(1281,68916594069877852527411339),(1282,1126033512673271955),(1283,1126003273486254123),(1284,114856808282443133129818237),(1285,11806425149669892284448),(1286,8855419025868775497821),(1287,2482463),(1288,8855139778499468304443),(1289,87971601735822),(1290,3732416480631746550397719739105311),(1291,121510733373638),(1292,13288808583),(1293,10551947470165694996494),(1294,11142315338119512449038),(1295,1008911880251637793),(1296,8965991420966902775942),(1297,8781663602814647148686),(1298,282280554095039643588122443794),(1299,100615985512590),(1300,37781330205429361757511722),(1301,1135043461982617785),(1302,87421711687819),(1303,596759038434490537482842063042),(1304,1121523862846480534),(1305,67705712670180088998838368),(1306,123708011520153),(1307,837771247731761298),(1308,1139548161054187691),(1309,2629947),(1310,1013416029701980302),(1311,75566239389998634444882090),(1312,9335178538109382574258),(1313,1117027414004105366),(1314,19647258394216945615552526),(1315,37782916796570231252451357),(1316,132506252337312),(1317,87971601793177),(1318,87971601784974),(1319,9224493566767822184658),(1320,123705729695897),(1321,819751350120341558),(1322,76168193357941247314985006),(1323,720663361822556296),(1324,3514721),(1325,1950091627960025114),(1326,1445708812874547232),(1327,1085473625417785504),(1328,132506252288160),(1329,3121473),(1330,309521584070549411513952895005),(1331,34154552733070276633559054),(1332,6752310067928769839134),(1333,3416379),(1334,2580767),(1335,1134987379708313724),(1336,68917073748282960456048834),(1337,76472970819354333076381890),(1338,9335079445721024839840),(1339,13960339658),(1340,9335079445721964413122),(1341,1026919682631073959),(1342,9335178522163108225184),(1343,113812473725062),(1345,139103322202272),(1346,3481903),(1347,1022425979346305158),(1348,9335178527110843547804),(1349,106113543651481),(1350,878304192523108507),(1351,64080595611984007657504902),(1352,137453719216323),(1353,9335147007962980720844),(1354,106115020226720),(1355,16644686006),(1356,13577312604388730609711),(1357,3547439),(1358,75566829685807892564893830),(1359,869290946961080477),(1360,100617260753046),(1361,2048175),(1362,1130537112770633878),(1363,1121529910227468455),(1364,932333094467485835),(1365,932347937941610635),(1366,68917073739271363154796738),(1367,8781582520977380950175),(1368,139105000005820),(1369,136351656951838),(1370,16980492475),(1371,788217906391629963),(1372,720663361889706131),(1373,842261101920067731),(1374,139104933011640),(1375,621519350820311613726413914256),(1376,9224241334399545000109),(1377,1126033512875180210),(1378,107214598815896),(1379,76171477315281164759933111),(1380,8412728714190879137937),(1381,14698070163),(1382,864778549428609088),(1383,87420772114478),(1384,824241204979908742),(1385,6899798441129872670736),(1386,788217356300238987),(1387,842269348257251467),(1388,1597590),(1389,932341340804694166),(1390,136352328237120),(1391,136354475720800),(1392,1085473625686343855),(1393,1139547611231699122),(1394,19647258394225192422604814),(1395,120407261962387),(1397,3416411),(1398,130855844044942),(1399,136349106462736),(1400,139104933011688),(1401,16712106041),(1402,2398346971400487747601),(1403,136355684155599),(1404,9224362949183415115915),(1405,589322330480304826479157575814),(1406,127556637876399),(1407,9335178535360402260172),(1408,100617059385486),(1409,1134992872366907451),(1410,8929061886975671803965),(1411,121510666305743),(1412,19647110820264355939139598),(1413,824246703410593939),(1414,1130538209128112274),(1415,137455262802130),(1416,8781492448984833335435),(1417,14508844000472858901004302),(1418,14295416979),(1419,1080959577744744497),(1421,16711983288),(1422,3481969),(1423,1914091971019407408),(1424,1135030266030686301),(1425,1080987070167130256),(1426,11806208971939372072977),(1427,19647110820272602746191886),(1428,6494024117452704669832),(1429,716158662750707862),(1430,87421711761561),(1431,75264192123261402676166688),(1432,7674750867052342616200),(1433,9298010295746184970396),(1434,986403780672577675),(1435,87971601719431),(1436,1126002723596443802),(1438,19647258443769736931311642),(1439,932347937874485393),(1440,16616688737389691836617105506075492358),(1442,8265127720761850642528),(1444,137453651910810),(1445,14020088509750865256508),(1446,16712081592),(1447,1445688469694529562),(1448,19647258443769736394440730),(1449,1116994973847191595),(1450,119860727767244),(1452,309519165923766777377276010522),(1453,932333094467453063),(1454,14020088509751603503133),(1456,1071960626908471438),(1457,1071952929991499918),(1458,3416427),(1459,1013416029702013078),(1460,132506252443855),(1461,4422025845073779555381230218485786),(1462,2398328957001978265617),(1464,14020088508102268911676),(1465,16712106089),(1466,13893181590),(1467,133605361270938),(1468,13577366650333239574576),(1469,13893189774),(1470,8412728729038447247554),(1471,7084252354570109820987),(1472,15101198369),(1473,11208409223),(1474,1368199),(1475,8855301946026721869968),(1476,8043730777923791315082),(1477,1116998273120706712),(1478,1026942225236975816),(1479,5111783787408652635012525719142544),(1480,16711614569),(1481,136901547139241),(1483,932356186829086879),(1484,1085491219147604166),(1485,1094498417932353582),(1486,58337054090517623562469515),(1487,8412728722437417648273),(1488,74960522106096258303393944),(1489,76171219038349435975999696),(1490,1135044011537268948),(1491,720663361889640587),(1492,1094477526070509718),(1493,15101173920),(1494,1013416029701955726),(1495,1094477526070542490),(1496,6752224489640513683602),(1497,96217938993297),(1498,106115221528736),(1499,1013397337668722827),(1500,8781582533070666449035),(1501,75566276427611317466275994),(1502,16309248150),(1503,16309199055),(1504,1080987619922919581),(1505,1013412731167121555),(1506,16712106153),(1507,8154384215269987958920),(1508,136905372475575),(1509,1292595222710714416),(1510,1126020317460406426),(1511,1094498968359362743),(1512,986394431937814670),(1513,130855911104678),(1514,9224362949183415107788),(1515,11806479192865420607517),(1516,136904768495799),(1517,123617277192009961460531234),(1518,136355683368976),(1519,1094495670428672206),(1520,13356005721448725102666),(1521,62871485144761566481203340),(1522,1121528814340014256),(1523,869298094524833945),(1524,702640711069343769),(1525,932333094467477639),(1526,10551803340134145040406),(1527,16309403835),(1528,614090803816393593364407206022),(1529,136905507086549),(1530,115462211027079),(1531,14094557334),(1532,936862535235526815),(1533,932341341543014539),(1534,37782916774043986778587184),(1535,1071971074416271499),(1536,114852565058373786924490781),(1537,716156463458951310),(1538,986376289995956366),(1539,616566981956874076480680189984),(1540,1026937277367550146),(1541,8458383848191200402402401539301402),(1542,869295894494970001),(1543,1139516820946149533),(1544,13892804755),(1545,44131105699797613446176793),(1546,309517654397557380915957006361),(1547,1121530459916132503),(1548,1585381974309830688),(1549,87421510336545),(1550,1720455),(1551,8117288055794293702795),(1552,8781582533071002132619),(1553,1139547611231748280),(1554,869295344739156113),(1555,1094500068475175116),(1556,136904768413865),(1557,1121523863517569184),(1558,130307229188301),(1559,15906644173),(1560,8744783635362654781634),(1561,824256049930616982),(1562,75264598406561115225374866),(1563,136905171419305),(1564,1071980968544755881),(1565,136355549462640),(1566,16712106225),(1567,1139547611231781084),(1568,14094360711),(1569,94904624852840169098043423),(1570,62870046267194771252543623),(1571,76171551124784806201295058),(1572,123708817023135),(1573,1139544310682984601),(1574,9297870667660967288857),(1575,1049444828667314345),(1576,1720527),(1577,1418702609883824188),(1578,136905372827856),(1579,96718234826095207838384153),(1580,136905573802167),(1581,106114483200145),(1582,1292601819780579388),(1583,309519165813032273038830600224),(1585,7158165463545855164550),(1586,8929093430319905046642),(1587,123709823377561),(1588,616566981956874076480680198176),(1589,75262421235841874316984368),(1590,2048207),(1591,16711491737),(1592,15385719596535083925564),(1593,8458383848191200402402953375744026),(1594,981886983818403975),(1595,1094498969097773234),(1596,9298280541963283046608),(1597,133605428519114),(1599,123709823656095),(1600,136905573720233),(1601,100616455241875),(1602,16779124886),(1603,8412728717491897106589),(1604,1026944424326987926),(1605,14832804047),(1606,1292568831210225696),(1607,19647258430245742634549270),(1608,1622039),(1610,100067437764751),(1611,10738720903),(1612,16309428443),(1613,279805883901577738494843027481),(1614,123705729687694),(1615,72542670448848202592682128),(1616,1126033510593151158),(1617,13577366650333239771216),(1618,544757697290793403921059741836),(1619,5132068675008003042503825859084482),(1620,8377254202826782809875593961103402),(1621,1228883),(1622,16711614581),(1623,8781695138458204840119),(1624,14094033031),(1625,16443416783),(1626,7158178974346951868550),(1627,34155991763778153507848224),(1628,34155991687204313848217632),(1629,14094164121),(1630,9335079443521531822237),(1631,8597011493599558443158),(1632,11806353092076122865689),(1633,14020088509751939129436),(1634,133055538430150),(1635,16175087817),(1636,824246703410585742),(1637,1085473625686147217),(1638,136905171419337),(1639,13289054361),(1640,1646742),(1641,932333094467453073),(1642,1085498367919333552),(1643,13288857753),(1644,1253511),(1645,720663361889706126),(1646,9150666048727602815144),(1647,12765561280206010277917),(1648,73450656270317760810721474),(1649,8412584596254762442891),(1650,1085473625417654417),(1651,1085473625417687185),(1652,1657452763560935472),(1653,1445708812874612768),(1654,37783396411922745173442592),(1655,100617260548231),(1656,101167352119471),(1657,130857051955366),(1658,1414215499172503602),(1659,4464548965583463874585),(1660,1228935),(1661,75566792792319196128297106),(1662,13490110599),(1663,29319845686869884500394006),(1664,15680853960122987839536),(1665,9224218816400803995787),(1666,828762947488833683),(1667,96718677800186443045756969),(1668,1089990970819879113),(1669,133055538405577),(1670,16242131145),(1671,1008893188419747873),(1672,1094477526137757862),(1673,64079857652130375701569672),(1674,68916926165314924583600285),(1675,8412710713539151020189),(1676,1302663),(1677,1121502422705299632),(1678,133055538389193),(1679,8781695138456325701800),(1680,8929061901822569136274),(1681,75566276427615165891543194),(1682,1013412731167056011),(1683,41875550106098430973608688668591390752),(1684,1499271),(1685,1121502421899804825),(1686,9298280542513307353309),(1687,9298280542513911333085),(1688,1135044011537342665),(1689,1121502422705111193),(1690,136904768495769),(1691,8264843959342521901081),(1692,11806479192865622130720),(1693,128105454166166),(1694,75264044855606371400548487),(1695,16711606425),(1696,116009685147786),(1697,11806479192865622065184),(1698,16980517083),(1699,1044959371652964526),(1700,1139547610493149365),(1701,1121523865732325550),(1702,136904365908142),(1704,842273746773524627),(1705,102816619479187),(1706,136905506611381),(1707,134706416558269),(1708,139104932921557),(1709,16711606441),(1710,8929061902373466005673),(1711,13892763783),(1712,15101173963),(1713,616531922665432936812076728352),(1714,9187550532977187733657),(1715,601707171482019217629267410998),(1716,869295894897729693),(1717,1445708812606111776),(1718,9335178535360200933549),(1719,34155991763780352531103776),(1720,10551785325185745502233),(1721,1126030213669077197),(1722,1017927327454445702),(1723,9224466514930870706330),(1724,100616723611694),(1725,9150675063623438950568),(1726,869297544769175725),(1727,6715326495144419672203),(1728,139104933011657),(1730,15571108047),(1731,14295490707),(1732,136903493353653),(1733,9039931532844889342146),(1734,9224218816399394660499),(1735,6715331001493094449206),(1736,76473745672681269380055234),(1737,1116992773347090489),(1740,873792346357121158),(1741,720663362091032723),(1742,1139547611231649980),(1743,11585118260681968443421),(1745,1121502422705086617),(1746,851282596369686674),(1747,869298093987979421),(1748,981870484633411611),(1749,1094477525197996179),(1750,309514329630138468605683433504),(1751,68010231737541454230691894),(1752,14020088505352482938909),(1753,309519165923712737481087778833),(1754,309519165923762277076787503121),(1755,123615100291544634567647238),(1757,851739018086828855079337123847),(1758,122407096840658888262115334),(1759,8412728729037172129949),(1760,8412728721890346549405),(1761,16309428411),(1762,819754099772031030),(1763,133604555538579),(1764,8781442908838572466311),(1765,619038935314314707081465405594),(1766,8781582535272575656075),(1767,1013397337870123150),(1768,1013412731167154318),(1769,594277112177051979172974813214),(1770,71939129979843309844152458),(1771,6899902026121131114550),(1772,869291496448450713),(1773,869287647553724561),(1775,7121294492848293650486),(1776,70427603630808318149271692),(1777,1121529913046163637),(1779,87971601760391),(1780,869295894964723857),(1781,7121294495598012334134),(1782,1126003273486385299),(1784,869296444452053046),(1785,10551947455322220896270),(1786,1099011915781652647),(1787,1657454962584191024),(1788,108864671637642),(1789,75565021909394467746734234),(1790,34155991687194967395319822),(1791,19647258443765338347929626),(1792,873796744135131270),(1793,75566829861463123251609746),(1794,1121496924475826326),(1795,8781487944834846253198),(1796,133605831172274),(1797,8966135553747634798738),(1798,101167352111254),(1799,71938244391981243870298246),(1800,113812541137055),(1801,114363102257291),(1803,8781668101465398689926),(1804,927825088336879645),(1805,11806208973588706598929),(1806,67707557569739948162424879),(1807,599229174824033439647664390290),(1808,102815075917971),(1809,5866749245605387747352),(1810,15168299174),(1812,1026937276964856002),(1813,76473561164692741804105885),(1814,626473226745148367570164220060),(1816,8855274904080005603375),(1818,1876175),(1819,1695894),(1820,130857454657702),(1821,15638012054),(1822,130857051480199),(1823,12013715603),(1825,1121528814340161702),(1826,68917073748277462763585693),(1827,68917073748276362379264157),(1828,9335178522163913654445),(1830,927828394320977935),(1831,8264843975289668640829),(1832,716156463526002742),(1834,842261101920100502),(1835,927843788424183835),(1837,927847083938291759),(1838,111228776327857510518947887),(1839,9298140877039728304144),(1841,73147133340642768407642226),(1843,73146875099735434166681735),(1844,986391134678106271),(1845,986376289995923603),(1846,96768768688270),(1847,71939498793112749145948328),(1848,56826413423925238221193362),(1849,133055739748507),(1850,810742502202261534),(1851,131957301805227),(1852,864790096045736000),(1854,1085464278964977830),(1855,9298244511517264707756),(1857,7084391984856363483200),(1858,1126002723596443818),(1860,87421443252359),(1863,1080977169931051089),(1864,1135026963334570077),(1865,8264857502583775559738),(1866,1013397337601654926),(1870,596759038582136557562832109744),(1871,87971601817747),(1873,788217355763310608),(1874,9224358440635716550794),(1875,96217939001479),(1876,824246152782233734),(1877,100617260753031),(1879,824246152782291087),(1881,87421510402183),(1882,510083890325488161882828259462),(1887,9298172442926768193692),(1888,6936818046562083356826),(1889,1139547611231781052),(1890,869297544769216672),(1891,9335151511560124850348),(1892,55617118610871343442477204),(1893,56523185741243413871771672),(1894,1135028616763613340),(1896,1121502421899878560),(1897,711637468185468958),(1898,9335178535360401997996),(1900,945855987910377618),(1901,6457072074813548388382),(1902,1130531062839468198),(1903,8412728724089973784721),(1905,837769589873303595),(1906,136905372827824),(1908,15638225106),(1909,100066162270238),(1910,133053122068510),(1911,8892357587952868163778),(1912,1646615),(1913,16980517051),(1914,9335174027362191507637),(1915,13577348635934797013040),(1916,869298093920878737),(1917,74055119180119577168830658),(1918,9298140884736309698590),(1919,1121527164266995881),(1920,623997346814237132399062696086),(1922,9187528012779088347330),(1923,133605361328329),(1924,9298280541963953766569),(1925,1121502422369714342),(1926,1117024664621293736),(1930,8855450586257318068368),(1932,134702658117782),(1933,1121502422571081878),(1934,1103483076057931942),(1935,10403102867),(1937,1071953480082833547),(1938,8929061902373466046630),(1939,941344690761965702),(1941,7121294485151041167390),(1944,9187347845151808798750),(1945,981897980946931739),(1946,1071984816164249742),(1947,589318098059168901528709841030),(1948,842273746303697030),(1949,9298167906338033598497),(1950,136903292166328),(1951,8781492448984833450123),(1952,619028659481759488027248484486),(1953,896308694488260742),(1955,8892199938323725557814),(1956,7121262966551994310710),(1957,123709756276893),(1958,4624946526731039330177480918401192),(1959,6789217058629136621704),(1961,37783211921949165929889821),(1962,123708950970513),(1966,869298093987979409),(1967,720663361889624199),(1968,132507124932784),(1972,1094475325906346131),(1973,708167596529302829302429376544),(1974,7084252339176946802713),(1975,9150666055327558205606),(1976,7158160953349493571718),(1977,720663362090942603),(1978,16309403867),(1980,8855450582408893153424),(1983,869295895300268189),(1984,1121529914052772021),(1987,58337459954917691727519774),(1988,824245603361079320),(1989,39549157744366023161490262293113553030),(1990,711654509138894875),(1992,101167352111263),(1993,9298140900131283918875),(1994,13087727775),(1995,824254949747802251),(1997,589321724873593299405102047376),(1998,139104395681967),(2000,1089973376687325334),(2001,101167352135833),(2002,1094478076094898346),(2004,1094477526137757865),(2005,39549157774080513297743099020107137158),(2006,124806650757288),(2007,8412557571359201657000),(2008,8966203112691391389890),(2009,8412526040113757872262),(2010,869297544769167533),(2011,1135041812513841332),(2012,9150566931049000927325),(2014,16309248135),(2015,6899906541816393212058),(2016,68915893003520062491336849),(2017,6936818042713054355603),(2019,101167352135827),(2020,1094477526137757831),(2021,68915671629080378624761991),(2023,139103590383803),(2027,136903225057464),(2028,9298262511619103187123),(2029,102816686727315),(2031,8855148803289835233310),(2032,101167352135855),(2035,16711614633),(2036,16711688361),(2038,1013416031379914905),(2039,9187577554575019221164),(2040,1121521114201645228),(2041,131403183644810),(2044,133605361016971),(2045,75264635146909832480882840),(2047,810742502202212376),(2048,9224218816400804126867),(2049,1026919682631098536),(2050,136355684155504),(2051,113261778665640),(2052,11806425149670160719904),(2053,86446239585456102966550542),(2055,195),(2058,11806208974138932191257),(2059,9187311814154826997899),(2061,1139544861982597307),(2062,9187564040474582171816),(2063,9187564040474582122543),(2064,16175194158),(2067,1008905284121591904),(2068,702645114417979425),(2070,16644980918),(2074,6862891406993494630427),(2075,1008885483583037465),(2079,1121509569329463449),(2082,123709018071193),(2085,1013416029702013070),(2086,264946673646399610962649014289),(2087,122408351372412926619615298),(2088,6863017558368784269427),(2091,106390084321065885076029457),(2092,8781582520977380950155),(2096,68917073694226017743511697),(2097,8412728714191080497297),(2098,7708172341677700124820318760296474),(2099,75264598474123358590607554),(2100,16779190447),(2101,106115020071065),(2103,136905506693301),(2104,8412728724088966873233),(2105,86742825904327642453377050),(2108,9335079445720555077792),(2109,133056477839526),(2110,1292559484488859662),(2111,16711753912),(2112,136902688039065),(2113,103916131229862),(2116,123709823328401),(2117,66497856833787026402869393),(2119,619038935314314707081465405579),(2120,623997344747949569275357003930),(2121,19646778733835032893505553),(2122,1085487370856833169),(2124,927827293534429245),(2125,136905372442797),(2127,1121524412534620214),(2128,1002758937318736161087940681743),(2129,9298262516566905512115),(2130,106393515834313753963986976),(2131,8781483441235420299406),(2132,8781492448434943303822),(2133,564566551012904980684949651611),(2134,8265136755452319170704),(2136,8855419025868774957083),(2137,75566276283484032883556506),(2138,136354073067610),(2139,138555109589116),(2140,16644685879),(2141,136351656935452),(2144,16712007737),(2145,981897978933895195),(2147,6491118844266153468700924303376398),(2148,15973810371),(2149,76472675437228434505547921),(2150,981871590655615111),(2151,986401580642427014),(2153,9298275991627162460221),(2154,981886983952621703),(2155,139104932765880),(2156,66196547657538609962229900),(2157,55617266144289887205113992),(2158,264946673867810079443064709137),(2159,986401578629161094),(2160,16644980942),(2161,37783396411922195417628704),(2162,102266796187706),(2163,62870046285209169762017416),(2165,136905506594969),(2166,8154420235271450837128),(2167,9224466514930870689946),(2168,6973711525362110013470),(2169,131955220783213),(2171,7859141725703172726920),(2174,626472924476817994559859818664),(2175,41875144472763757057525538908229812372),(2177,1139547611097333965),(2180,1026919682966642856),(2181,10551803340134145040398),(2183,8892353066758370107560),(2184,1139535513248047272),(2185,106115288629401),(2186,9335174025712588300477),(2189,9335178535360402038965),(2190,869298093987930257),(2193,777502516148277351237173575727),(2195,11142761194482622128142),(2197,1080966172666880043),(2198,5111761487559441564054505501360142),(2202,41875550106091177529371455989481717774),(2203,1080977169930657839),(2205,136351925583930),(2206,106114214731921),(2210,869297544030847121),(2215,711654513232846881),(2219,106394622638973019944091680),(2220,139104932520117),(2221,1139516820207952017),(2223,810742502202146832),(2226,1135020366264803421),(2227,1135020362305347675),(2228,871585959134110393705593315360),(2231,1121502421430018193),(2232,1089999217559765159),(2235,711652313672720417),(2238,138554572914797),(2239,927827295346630689),(2240,14020660535080577105980),(2241,465519862336850895076083253388),(2242,6789212565475876470904),(2243,869295894763380881),(2246,8965959893569615552647),(2248,708163969013848120569928867862),(2249,131405733748886),(2252,133606703653083),(2257,309519165923789295375412879377),(2259,86446239810705903323439126),(2264,1121527711808282791),(2265,4178562653427602455032463983239194),(2267,124808663982230),(2268,16040927442),(2270,1121502422772408501),(2272,9298167940976811344081),(2274,66800715464475091397607563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c2c5854f0f0d 0x210a127c5410e2e 0x2822128c20103ee 0x22ec2c7877b106a) (w 0x386445d42d19322 0x30d407d8c768723 0x15fc38b87050c4a 0x2a5c1cdc56f0b06)) (q (w 0x1c3c0848ebf0e52 0xcc46a189508747 0xa2418187b5061a 0x1e1c28089db056a) (w 0x1d0c45d824f0b1e 0xa9c4c887171276 0x226a127c70f0a82 0x4d412782d10722))) (q (q (w 0x160c08e893b0746 0x4243048ebf0ade 0x42601887170e1e 0x93e30f89af1b7d) (w 0x42438787430c02 0xe4637689bc85a3 0x14d41d1c92b0f4a 0x4242ec82d10c12)) (q (w 0xeec1908bfc85a3 0x43cc4c5885312a2 0x117e37689c48777 0x12ac2bf86b51999) (w 0x16c44c38dbf0776 0x42411c82370e86 0x12ac6df42d185a2 0x11c60be859a8777)))) (q (q (q (w 0x36fa251c74312b1 0xb4430484a30746 0x24ec38789910212 0x1f7423842d18e2e) (w 0xfb412743a393ce 0xf1c5fe424f8bb2 0x263c4a888790642 0xfb6879898b10a6)) (q (w 0xc845fe83b71429 0x260442989510842 0x8dc45d90f31316 0xb442d881f10472) (w 0x1c3c0188109049e 0x1d0c55f40318e86 0xb444c38ede85a3 0x17742ec80310c12))) (q (q (w 0x1d0c3878109049e 0x1c5c49d870f1322 0x33dc603898e8063 0x260c4a888790842) (w 0x2b7a084c0310b62 0x350c3dd8a5922d2 0xc343d887b6849f 0x10846c9824f08c6)) (q (w 0x108467b424f95ba 0x128e0a08aa485a3 0x31e43878743049e 0x1d0c2d8861f1746) (w 0xc42f4821f0436 0x4702127c1f10e1e 0x8741278565817a 0x93e38780310bd2))))) (q (q (q (q (w 0x2a5a22fc45f1259 0x187c5d18c790946 0x1eb2251c70f0e86 0x28a22c5c1150682) (w 0x4e44f04601857a 0x2f42b78a2d0b06 0x325c25184f30bca 0x1c3c01885e9049e)) (q (w 0x2a92127c70f1322 0x2e8c03784a3826a 0x92438787430c3e 0x27ca30cc031049e) (w 0x3164073472998f2 0x160c49186ad0e77 0x21e4394811d0246 0xc438b89831176))) (q (q (w 0x1c3c3a1861f049e 0x17a40f886190462 0x186638780310aca 0x219a037c56500dd) (w 0x22fc45b88cb05a2 0x1ca6251810885a3 0x2e8c1278a1f00de 0x1d0c01885650c3e)) (q (w 0x2434429406f8e1e 0x260c45d89891302 0x1dce18683310a02 0x45dc43e9037117d) (w 0xb6e16d90268f0f 0x45433b87730d31 0x93c2f4861900de 0x1c3c3a180310aca)))) (q (q (q (w 0x2602037c70f1322 0xe6c559898301ca 0x15bc2ba8583023a 0x79428a84f30bca) (w 0x796018870f049e 0x2b721cdc6671305 0xe6c0f24565840a 0xb420f2c24f0062)) (q (w 0x2e8c25185b118f2 0xb4638787430c3e 0x1d0c30f87291745 0x21f230cc1e50e1e) (w 0x1864149895503fa 0x187c5d184a305a2 0x93c018870f0e86 0xe6c08442d183ca))) (q (q (w 0x17942b78583026a 0x1c3c0f282d109e6 0x2a3a084c24f0062 0x335429584f318ee) (w 0x540058fad0022 0x19dc73f82b10b16 0x339c11a8f61152a 0x1c3c3a1834118b6)) (q (w 0x794084899083cb 0x1c3c01885e900de 0x214c5d9887880df 0x296423190570772) (w 0x20f441d85010f7a 0x248c210918100a6 0x26244c5898112a2 0x4264c1898512c6)))))) (q (q (q (q (q (w 0x260c4a8821910a5 0x79451688e283cb 0xfb20f2c1f1192e 0x28b4552872d0e0a) (w 0xed45c282550302 0x5042c186b90d5a 0x16c446881e50212 0xc4387806f0bd2)) (q (w 0xe640758a248213 0xfec14c831706e2 0x1d746a1846313ce 0x460441e87bd0f06) (w 0x26044a8817d0842 0x79645d89851316 0x4241cd870f0d3e 0x2644018806f0b62))) (q (q (w 0x44dc3d541098e1e 0x3dcc7478501010a 0x238c0c08a2d156e 0x325c4c189891316) (w 0xa66468821f049f 0x160c3ed854d08e1 0x3942fd811d0fce 0xc5e221817885a3)) (q (w 0x1bb44c78fe9200e 0xf2c61290068947 0x316c11a84a31246 0x22ec4c082d11d1e) (w 0x17a42d882991306 0x234412742d18e1e 0x10c1f081c6849f 0x214c8358c5b200e)))) (q (q (q (w 0x22ec0ff820310f2 0x93e0f88983049e 0xb421e5d11308f5 0x264438785e9049e) (w 0x1c3c018806f0212 0x34e2018c7171276 0x7cc45b406f94c6 0x1402084c89710e6)) (q (w 0x7f4432424f857a 0x254c210875685a3 0x26441cd81e48947 0x162e1ee8f7e83cb) (w 0x140230cc13f1c01 0x7f44a7461f864e 0xc680780308ccf 0x19de5f9853518f1))) (q (q (w 0x1d1235cc03111f1 0x19da394c2bd2042 0x48c4ef46778f4a 0xc43a24773a02a) (w 0x126424d85e48f37 0x1ec636b8c3c8f5b 0x1cdc43e821310ad 0xcf619e8ed08e6f)) (q (w 0x1f4e4c18ced131d 0x1f7c3c182f51435 0xbd60be84710fc2 0x1f761fd8a3b1a71) (w 0x20660be881908e1 0x30a2411ca95204d 0x10848c0483b8ca6 0x8ac1f6484392a2))))) (q (q (q (q (w 0x1bb449184ef044e 0xfb61fa88bb131e 0x15fa486cb0f1811 0xfb21ddcb0f0776) (w 0x1ba21f6c6b90b62 0x1b04512857506de 0xaec1a780ef0a9a 0x341c1fe83fb08e2)) (q (w 0x20cc3de875d0fb6 0x210c21086ed107a 0x262c4c48951131e 0x5f434f85b1130a) (w 0x210e551850086df 0x1ae4018836f07d9 0x350c5518b1686df 0xfd427781f10456))) (q (q (w 0x47414483b087db 0x2fb41a78501076e 0xfec5b581f717ae 0x10841fa8da9113a) (w 0x7f41e38d38928b 0x12ac2c3813510f6 0xfb445e89451b7e 0x1ef43c1875d216a)) (q (w 0x254c251899f107a 0x16c41b789971336 0x248a1b7c6b90062 0x1f4c37681f109de) (w 0xfd434f81e5131e 0xdbc4a885b10842 0x39c54b41e58d72 0x18220f2c1e506df)))) (q (q (q (w 0x15741b443ed8a7a 0x21e40ff91568947 0x1c12277c9831176 0x17642ee87a51e0a) (w 0x262c8d989888fa7 0x2ff41db8c6a928b 0x43cc4c589510626 0x25424accaa30a02)) (q (w 0xc42d889590842 0x20c24acc1e50d72 0x2dc036483181f6 0x267e1ec8fa2932f) (w 0x15d447886230e09 0x3f5c3588d4693bf 0x1f4c4f0c64d0956 0x277c2f684a5121a))) (q (q (w 0x312430487a51546 0x7944ac8745045a 0xa642f449df8062 0xa664ac86b913be) (w 0x16c455189450a01 0xa6435c8f8d0062 0x24344f08608928b 0x177411c8dbf0fa6)) (q (w 0xc455189450bb2 0x25160f289590f4a 0x5f415e8a5b1079 0x277e45d89892302) (w 0x278627984fb1bc1 0x2a8c28085b113bd 0x189435e49df8062 0x43cc39049f38e0a))))))) (q (q (q (q (q (q (w 0x27cc50ac6c71413 0x20d4238854d0afe 0x393450d877b15d6 0x14040f882351176) (w 0x48c25a4a259546 0x22ec4c488791246 0xf9425ac983130a 0x214a514c69f0e12)) (q (w 0x12d48d183e5230e 0x262c45d8989200e 0x243c51486d71306 0x14044ef8419144a) (w 0xc434f85b11546 0x231a25ac5e91fd2 0x251425a49df9da6 0xa640f289590d72))) (q (q (w 0x1afc1ee84a283cb 0xa6662c87090d7a 0x214c747834b20ad 0xd2e4c1898b21e6) (w 0x128e1f18b931da1 0x15d425ac9f30afd 0x196462249458ade 0x7960f2898092b3)) (q (w 0x1c346a386811999 0x7960f28990944b 0x269a168c1f705a1 0x39c56f446d88da) (w 0x296e34085009453 0x8241e382bd16a1 0x226c43c8989083e 0x2a064a8898f2186)))) (q (q (q (w 0x12f466b4a8f9086 0x29e45479045154b 0xc41fa85df1512 0xe8c45d4a8f83ca) (w 0x161c08e8abf9302 0x2434255854d15d3 0x7c41f682a6961f 0x8f43044b19961e)) (q (w 0x8044294b3b8a7a 0x2cec58789511176 0x176c2d88a8f1632 0x177c5448a790bae) (w 0x2a260f2803107ea 0x1dd2547c4ad1431 0xff42a687af0fbe 0x2a0420f82bd1976))) (q (q (w 0x2544861889b1312 0x347a3d7c9831302 0x9be30d826f0c3a 0x2a5c7cb80671601) (w 0x1ebc4718501159e 0x17d427447af9a32 0x2a2446887ae89d3 0x12ac41785868beb)) (q (w 0x22223d7c987197a 0x1ebc2fa482f8dda 0x1bfc04745f583ca 0x1342a6863505ea) (w 0x240c09a88e30b06 0x33dc54b88791a52 0x22ec1cd898b083e 0x23844a8898f1136))))) (q (q (q (q (w 0x22fa026c983130a 0x184c4aa889f03ee 0x1ae40268980811f 0x1362fa8a890b62) (w 0x160c70180fb0d89 0x2afc7788cbc85eb 0x24342a685b1130e 0xc40f285e30bc2)) (q (w 0x12ac667887c8c27 0x255445f8cbd03fa 0x2aca31ac9a315be 0x12ac2c381350aca) (w 0x18d43b88293197a 0x17d454481e50c26 0x434458404d809a 0x17d60a18cfc8acb))) (q (q (w 0x1e94309c64d14f1 0x321231ac6d30e0a 0x4bc1f447718282 0x18947168587070e) (w 0x1dc451b8ae30c76 0x1b4c5e28705157a 0x265c133477191a2 0xfa46948aa313c2)) (q (w 0x2ba227dc4fb048e 0xf6451b8ae30c4a 0x11441728a3909f6 0x15bc2f38e2d070e) (w 0x2f1425a854d0aba 0x1b4c3828abd13a6 0x18d43b881a30b62 0xfd401881e5009a)))) (q (q (q (w 0x18d41fa8771011e 0x13ee01881e5009a 0x1e9427d864d1979 0x79402686d30e0a) (w 0x13ee6468bec809b 0x17de39b85f712a9 0x623b8c36f0099 0x9041f647af83ea)) (q (w 0xda451b8f4e87db 0x12942b7857e9163 0x3b0c27c864d0c4a 0x1c145e282992222) (w 0x1343b886d30f4a 0x1360f283f50062 0x38320f2ca1112b5 0x1f342804299826a))) (q (q (w 0x265e19d8ed08ee3 0x42ea026d00f0099 0x42dc22f8c3b1802 0x364c23187b7106a) (w 0x1bb486949d395ba 0x16c44e98add1b5e 0x31cc3db49d383e2 0x231c85883c717ae)) (q (w 0x27864e588a5110a 0xc4c2328c710f6d 0x27864c8895113c2 0x278420c82d51f49) (w 0x34a41b18373153a 0x3afc0f889d31206 0x24ec5518b9b0bda 0x17a401885b1009a)))))) (q (q (q (q (q (w 0x50467742d59d9a 0x21021b9ce210dce 0x824106886b1a4a 0x125c5db8be893a7) (w 0x7544e988651016 0x219c104888c892f 0x7b404b845493a7 0x125e7108497027e)) (q (w 0x42608482d113a5 0x2642168c6b905a9 0x18cc78042d5a132 0xd8c09a83b50b0e) (w 0x24ec1688031152e 0x18bc3cd42d1809a 0x15bc47886338afe 0x2582168c03105a2))) (q (q (w 0x2e6a3cdc8ab03ee 0x7c44e9d0091546 0x227421685e91d9a 0x274a4f0c9531342) (w 0x20f43de85e91d9a 0x268444e842d0eae 0x274e4cd85b112a6 0x32740978ad303d1)) (q (w 0x82410688bd10f6 0x1ef44f089d303ee 0x1ae44cd8757107a 0x24f42f480310b62) (w 0x268444e842d009a 0x4392168c2d112a6 0xb44026894b0002 0x41c18a968003)))) (q (q (q (w 0x5bc6b8400185a2 0x226c6f988ba85a3 0x433b85e88707 0x214c1dc8db48cef) (w 0x26244c588791246 0x1d5e4c889511136 0x274e0a08a9d15a1 0x234468c893b0eae)) (q (w 0xe0a3abc2270456 0x254487982d518ba 0x1dca4f0c9911c9a 0x22ec49182d502de) (w 0x28464a8889b10f2 0x19c5e382e51f49 0x12c0d090ab00c2 0xd8c4818d292122))) (q (q (w 0x8f45088d5b1aaa 0x2e6c3ab893b13c2 0x3b3402685b11546 0x17b40f886770f4a) (w 0xc42f48001128a 0x278653190088eaf 0x2a8c2168c011736 0x22744a989991336)) (q (w 0xc42d887571342 0x7c433b85e91d9a 0xdec28f87fe8eaf 0x41943908b790d12) (w 0x2bac41a8b1d04f6 0x1dec3bf8b130572 0xe0c0b781230a0a 0x22ec491913710a6))))) (q (q (q (q (w 0x2624879898b10f2 0x7c472688e11136 0x9ec1e986a484f7 0x260437989911276) (w 0x8fc1208aa31736 0x17b475f87571892 0xc42d88677128a 0x17a40008ecd009a)) (q (w 0x19e413581be8003 0x9ee6818890837f 0x237215cc28b1b91 0x50c5d4437b9442) (w 0x61c12b4383851a 0x147e7d28d7700ce 0x125233bc1831659 0x1e5a24ac435043e))) (q (q (w 0x22b472682f918e2 0x3ea41a282af1652 0x140420b8011056a 0x106421c843d0382) (w 0x504543851f0316 0x1aec2c38a970706 0x186c6df83bb0956 0x147a1ddcaa30b62)) (q (w 0x2a5c1c189bb104e 0x96a1ddc3bb0d4b 0x1e544a84757830e 0x14044568a1f1c9a) (w 0xd1415782b51652 0x34445d78fad06e6 0x10e421e81c1150e 0x18bc3188419037a)))) (q (q (q (w 0xd8c1c18bef0a3e 0x24ec1dd8aa3152e 0xc402680010d72 0x134018893b0d4a) (w 0x12ac51243458002 0x1e943588dbf0c9a 0x17642ee87d3121a 0x2624879865a86e7)) (q (w 0x95c20743bb9322 0x9ec352ca21030e 0x1a0477f427b9a06 0x1f4e0188aa28f2b) (w 0x21e410b8ceb18ad 0x260c4a8898b1246 0x10440c587569123 0x1edc41a856a8eaf))) (q (q (w 0x22441cd8c570b22 0x43cc4c5892310f2 0x26144b1899112a2 0x33e409988919306) (w 0x140437985b11a32 0x11b623689ac913b 0x13843ab83831139 0x18cc2b786bb0bca)) (q (w 0xdcc3e9893b0d3e 0x1ae40188001068a 0x28b44774633809a 0x40241cd821703d2) (w 0x20f40b587bd1d1e 0x262c48491810626 0x260c4c889511312 0xeb23abc5b102d7)))))))) (q (q (q (q (q (q (q (w 0x22761b18ff1050a 0x7040de84190ead 0xc400083730c66 0x18ce3e983450d72) (w 0x7c47478a5d18ad 0x19dc6fd821d10f2 0x238a3abc98b0306 0x28524a2c18b030e)) (q (w 0x2004327870b1066 0xb141dd9003207e 0xd9c20988e3056a 0x27845b84a119322) (w 0x400c1488bda93c3 0x238c12982c50fee 0x25141b384131422 0x264447089850d3e))) (q (q (w 0x22441cd89e119b2 0x1bcc34f89230eae 0x25444c889831bc6 0x1d5e484898b1312) (w 0x1d5e3ab83830a3d 0x10640de81c102d5 0x5ae1b985b10eae 0x5aa0dec18b0d49)) (q (w 0x5ae49d84e10942 0x1792352c1bd06f5 0x1f4c31988f102d6 0x134018834506e6) (w 0x2e820b5c6b90002 0x104c59c82c52226 0x10d423b81bd06f6 0x18241f88f4c868b)))) (q (q (q (w 0xfc615485d91432 0x12cc1f883911255 0x10d423c8477068a 0x8e40738aa32276) (w 0x19541948c4e868b 0x9ec259828b0c7a 0x9ee340893b086a 0x24fc28080292275)) (q (w 0x10d428f8a968053 0xd143d6827b0052 0x5ac018804d0d72 0xe0c54b43918002) (w 0x1eb413d804d0052 0x1ae40b58001068a 0xa61c88031009a 0x8d413dc34b1321))) (q (q (w 0x1741af918303e2 0x1a9420983670822 0x1763fd8435037a 0x9ec11a91451a79) (w 0x261c45d887903fe 0x1743fd84351306 0x24ec55184950b62 0x5ac014898106e6)) (q (w 0x1ae4000804d0062 0x15bc2ba882c8003 0x27c45e28ffa8053 0x24ea02ec56f0aea) (w 0x8ac304404d809a 0x834422416b8a7a 0x4bc60141bd911a 0x26ac10288ca84f7))))) (q (q (q (q (w 0x249c10288b2868b 0xd7e3c188068697 0x401a1b3c6d31789 0x38b41b3843f0876) (w 0x18d4369804d00ba 0x1760188001152e 0x10fc1b9cfad21f9 0xf7c25a856f1c5a)) (q (w 0x1743d28abd178a 0x1b4c02680310c6a 0x38ea02ec001152e 0x8b453c90cd028a) (w 0x38b42b784b48723 0x211c6f684790722 0xf741f281b10efa 0x2ac455e8705178a))) (q (q (w 0x17439984372036 0x2a5c369804d0062 0x360465e405d8002 0x2a5c02e84411562) (w 0x1760008031009a 0x35dc7d285f51b31 0x26ec310882714f2 0x2c2445d41b190b6)) (q (w 0x3934456839192a2 0x3eb415784c91dbe 0x2e2c0848ec70876 0x140408e8135076e) (w 0x274c2c386b11a22 0x243431886231206 0x19e453c83830956 0x176c0d8861b0d02)))) (q (q (q (w 0x2fbc01480010062 0x13ba0d8c04d00ba 0x263c4c588790a5a 0x19c7d243f192a2) (w 0x23c1f840679aee 0x37d40088d1107aa 0x19c39a843b087e 0xe0c4e9830f0a02)) (q (w 0xd8c00085b11546 0xa42f384a117de 0x17402681b11b86 0x18bc54341b18062) (w 0x6c4004800f10b6 0x13402e803117de 0xb2c5478b8a8363 0x19c7558fc9094a))) (q (q (w 0x110428f8fa51562 0xd8c01481b10bc6 0x1740008031009a 0x3eb2014c05d01ce) (w 0x19c21d843f113a 0x15740b8838304b6 0xa402686d3105a 0x403c018800100ba)) (q (w 0xa612881bc8003 0xc637686ef139d 0x36fa026c6eb1265 0x3aac7b8405d9a1a) (w 0xd3c59e4171876a 0xa2470683b5076e 0x6f6154876e8363 0x20aa128c3dd1b11)))))) (q (q (q (q (q (w 0xd6c8c242cb8916 0xe0e0fd884e861f 0x40d21f8ca8d1691 0x42ca250c1d713ce) (w 0x19fc4c644b5a156 0x2dec04a8a7e89df 0x18446fc8e248a3f 0x1c296c4af12f2)) (q (w 0x178e1868e6c8aeb 0x1ac2f18af31971 0x36143208e1700ca 0x1b8461e89c90c22) (w 0x29fc47e85150062 0x331424f857512f2 0x178e1c9867f095e 0x7c40fb81cb114d))) (q (q (w 0x29fc02f80690bc6 0x26e45c6857512f2 0x12bc66285731a3a 0xc3464d45e398a2) (w 0x2adc183888703e2 0x14542f188c9025e 0x127c61e89c911fa 0x161c0188cc50dc2)) (q (w 0x385c034806500d6 0x3614320867f095e 0x15d44bc8a7f0c22 0x25e453f84d90726) (w 0x136429643078aea 0x178e4bc8a7e8a5b 0x1e54319c2510fdd 0x19430884a51c2e)))) (q (q (q (w 0x14b468e85e309aa 0x26e42ba830712ba 0x12bc33f803112f2 0x196453f40318726) (w 0x37343088d74860f 0xc45bd8659060e 0xe4c4bc867f095e 0x34aa2bac98d0063)) (q (w 0x19740b18c9f018a 0x178e1f2812f044a 0x2cf231ac2c105e1 0x274232ac39f0732) (w 0xe8423346a58e26 0x1ae62b78c888743 0x30f45a6838b1f6d 0x1d5e03981ca8e6b))) (q (q (w 0x2a8a3e9c5c91a15 0x172c02e47f78e26 0x20ae4bc89b900bb 0x20b62c685910f95) (w 0xfa242dc611186d 0x20ac30248918716 0x216e33c885a9057 0x1c3439a8611195d)) (q (w 0x191c33c85751262 0x14d43358c54913b 0x30f441d86dd0ede 0x26e4323889d1a92) (w 0x22762ba893112f2 0x90c0d2857118b1 0x19404a813514ee 0x12bc62883070b0e))))) (q (q (q (q (w 0x15d449889791372 0x1b8462c82429213 0x144429681350a62 0x19fc2578b7b1c6e) (w 0x14b648485751262 0x180c6e085cb1a39 0x32e2370c9791372 0x1c14484c3b70c82)) (q (w 0x69462885710e12 0x217c19086e10a2a 0x14b411c823712ba 0x27244bc89b903e2) (w 0x322c0d2452d913a 0x14b430286090dc3 0x1dc2296c9791372 0x402423183b7061a))) (q (q (w 0x4ec71f477188ca 0xf3478e8708913b 0x14b6296898c921b 0x161c4ddc4af1319) (w 0x15d4498814113a7 0x18fa296c52d13e3 0x50471b4a118c22 0x3ebc148827c942b)) (q (w 0xecc1da87931716 0xbe402b82790ea2 0x276c4f681d905f6 0x1ed408e811f0242) (w 0x224188846716da 0x184461c427d8402 0xed45c58faf1433 0x289614486811c1a)))) (q (q (q (w 0xc3458080851611 0x4ec3f98f23058e 0xa24512811d0286 0xf1c13e85010d02) (w 0x23dc4bb89b9110e 0x39c4ae8201139e 0x23242ba89310a5a 0x4d44e9427d93e2)) (q (w 0x14b45ee827d144b 0x24c213ec5751262 0xada51bc575144a 0x14043e682891716) (w 0x13bc2338b25061a 0x8044bc89db0f6a 0x221c1e389f11192 0x15d449880e712ba))) (q (q (w 0x429a277c52d139e 0x3c5fb83f30166 0x34841e0837f0012 0x1a041448e0d076a) (w 0x1ed44f6870087e7 0x245c0448311164a 0x27c4464820107e6 0x39c4ae8887078e)) (q (w 0x2f744e785751262 0x13645bd43f38a5a 0x1fcc4c68085133a 0x50c09d81db13ce) (w 0x28dc27783f3023a 0x2f74100827d1292 0x24c429680e712ba 0x9f64f888c90aea))))))) (q (q (q (q (q (q (w 0x4d430286b90b05 0x24c44dc83f3847a 0x288a277c27d0aea 0x1ae6042898d0cfe) (w 0x118c5eb86a51609 0x1c644a446a5914e 0x7646f9816d133a 0x229c35287b513b6)) (q (w 0xf1c4f888c903fa 0x15d449880e712ba 0x20aa352c52d139e 0x9f447c86a5046e) (w 0x2632277c4ef110e 0x13be277852d15ee 0x9f427789bb0d71 0x214576898c84fb))) (q (q (w 0xd661ac8fc689df 0x2572296c13b1629 0x15d449880050626 0x91a352c27d1352) (w 0x1dfa35cc0db00f6 0x1a2a380c1d71a02 0x1f9c40685fb09ce 0x1bc43ea482b8a2e)) (q (w 0x1bcc2ba81470b2a 0x16560a18d5e828f 0x23dc4bb8db71041 0x81408e81d7011a) (w 0x15d4498800512ba 0x147a378c27d1352 0x26723eac97900d6 0x10642da84130e32)))) (q (q (q (w 0x1ef452c90090bf6 0x144ae8817102a 0x26a428b85751262 0x19944e1481584fa) (w 0x145c3ea88150d16 0xf42332c27d1352 0x136459a8bbb0afa 0x5dc453899d0e32)) (q (w 0x1e043e5874702d2 0x59c37889490cca 0x47409d81d70fe6 0x26dc4dc89db13a6) (w 0x257410288f712ee 0x1bcc13e89a9000a 0x217c045808d010a 0x23244c685950112))) (q (q (w 0x1a221e8c5751262 0xf0c13182d91722 0x40243e483b7077e 0x1ed4406882b1416) (w 0x257447b8977136e 0x26a42ba8931000a 0x145c58f42d984fa 0x1fe43c087b9052e)) (q (w 0x52c02b874708ce 0x76417c811f0242 0x27b41e881db05f6 0x51c44382d913b6) (w 0x23dc4bb89b70de6 0x24c4002895d040a 0x9f44d488c90aea 0x164c5128886828f))))) (q (q (q (q (w 0x24c40a38297939e 0x51e13e89a90aea 0x26a42ba82971261 0x19446c5429784fa) (w 0x17ea16cc70d0e12 0xf462da859909c6 0x154425284a71319 0x1f6c52c83d1133a)) (q (w 0xedc23387b50f76 0x25e44dc84e105b2 0x24c4002895d040a 0x161c13e89a90aea) (w 0x23243c585830a9a 0x51c4e482970de6 0xb664db89770aea 0x263433d853317c9))) (q (q (w 0x2db43b7885f0672 0x144ae83b7079a 0x9f44d485751262 0x232416c8b4d023a) (w 0x51c4e482971076 0x2d320a3c5751262 0x1d1a14bc467076e 0x124c3c087d91b76)) (q (w 0x270c4ce84cf07a2 0x23dc4bb89b70e32 0x1534464827d1352 0xf0216cc11d0b06) (w 0x1d142c182d90512 0x1bcc33e85751262 0x7640ed80e9023a 0x232413e89a9040a)))) (q (q (q (w 0x276c3ed8a5905b3 0x81414b87b50f76 0x1404464827d1352 0x3e8c1224297828e) (w 0x1a6402780cb069e 0x2d846b482ed114e 0xe3c23d89490ede 0x2b8419889d118ca)) (q (w 0x257439983d318b2 0x23dc4bb89b7052e 0x24c4464827d1352 0x51c280867d0aea) (w 0x39f41608fa0848b 0xed41bf876f064e 0x164c44381350766 0x26a412289cf0512))) (q (q (w 0x24c40a3850104fa 0x35ec49842458aea 0x148405f42978aea 0x10f403d86348673) (w 0x5d40b48949114e 0x198427387810f96 0x25dc4db85fb0d16 0xc9413e89a911ee)) (q (w 0x5d4854894882d3 0x26343c086830142 0xce442f81690a2e 0x2c743b48a5903b2) (w 0x1eec090814913b6 0x1dbc44387b50f72 0xf341ec84671612 0x23dc4bb89b7076e)))))) (q (q (q (q (q (w 0x26a410285751262 0xe147db412184fa 0x1e2a0a4c3af0b06 0x15d44bb89b70a2e) (w 0x9f44d486f31392 0x20ac4fc868a82d3 0x276c1df83c3163a 0x76c5848a450efe)) (q (w 0x2e4465c4339840a 0x25dc4db83390296 0x9f44d4820511ee 0x9144e482970242) (w 0x5a446481470a02 0x51c2808245052e 0x5a414c888682d3 0x23242ba89310242))) (q (q (w 0x140412282971392 0x38342804121828e 0xf4c13e89a9000a 0x1f320b4c5751262) (w 0x1428089791cc6 0x4ec1e9827d1352 0x5a62ba893102d2 0x14040b482891219)) (q (w 0x257413e89a9000a 0x25720b4c5751262 0x5a42ba893101ce 0x91609d87f282d3) (w 0x2dc214bc0a71319 0x1ac5bd43398b62 0x9160a18244870b 0xdb21e8c5751262)))) (q (q (q (w 0xa5c58082c7121a 0xf440078289075a 0x24c470685751262 0xe947d043d18aea) (w 0x15d449883d1074e 0x24c412283b48927 0x124c267c2890aea 0x2632249c5751262)) (q (w 0x40041d287f313ea 0xb0421f8713081e 0xf5c1e6876f0926 0x124e2ba893107a2) (w 0x138e2ba8b011261 0x1dbc24982c3052e 0x24c41e883d7079a 0xb0c58044938aea))) (q (q (w 0xf441eb83cd0ede 0xa5e14b85751262 0x263231ac11f0ea5 0xc844e44665815a) (w 0x163409082d90d33 0x5a413e89a90b22 0xf441ec888707ae 0x1f6c4ed85751262)) (q (w 0x4863dd8a590f6a 0x2724193852d04bd 0x4844f785eb0a2a 0x25e446480b30d06) (w 0x85c1eb83cd0ede 0x24c41e883d9110e 0x5a413e89a90aea 0x1fcc3dd8a59010a))))) (q (q (q (q (w 0x2844c6412190be 0x484057898c8143 0x28614b86650142 0x217a090c3611f85) (w 0xbc04c8e7d0d32 0x106416081210fe6 0x118c18688a71292 0x2842338bd71a72)) (q (w 0xf5c1e6876f076e 0xf441ec8887042e 0x9f44d485751262 0xa5c24989d102d2) (w 0xd3c267409989c6 0x34e43da87a907f2 0xad416089490842 0x124c4e882970132))) (q (q (w 0xf5c1e6876f076e 0xf441ec8887042e 0x9f44d485751262 0x63c6e5409982d2) (w 0x4861548d5c8143 0xa4c44383c71611 0x3e4408e81351192 0x117413e89a91c1a)) (q (w 0x2c0404289cf02d2 0xa243408303061a 0x97e2ba89310132 0x4d446482931611) (w 0x15d4498811d0282 0x5a422e827d1352 0x1bec52c85fc852f 0x14842338cb90f76)))) (q (q (q (w 0xc944e4885f0432 0xaa41bf876f064e 0x97c1db8297076a 0x2c041818085061a) (w 0x273c0b4827d1352 0x24c404c82890d02 0xb740de40998aea 0x74465e89d0837b)) (q (w 0x33cc582842104bf 0x18441fc80f501fe 0xb8416f89491a42 0x5a44bc89b90582) (w 0xd3c04c82b50d02 0x15d44988289076a 0xa5c50c876e852f 0xdfc34087b50f52))) (q (q (w 0x24c414483b3076a 0x1a0450c42978aea 0x15d449882890766 0x3fc679825e85b3) (w 0x2c143088d3901ea 0xb0417089491a42 0x118c20c82d90ede 0x5a44bc89b9052e)) (q (w 0xdfc1db80990d02 0x24c414483b3076a 0x27442f40f58aea 0x3d410282191192) (w 0xed41bf81bd0612 0x5a413e89a90766 0x15d449882890d02 0x2dec4c640f58132))))))))) (q (q (q (q (q (q (q (q (w 0x3d4122806300d6 0x2662ba89310132 0x22407ad07d03b5 0x23240968886837b) (w 0x15d44988205042e 0x97e0b4827d1352 0x15d449881411191 0xb6614a82f6852f)) (q (w 0xea43e38dbd0e01 0x18440a68e250de6 0x25dc5bd84d9133a 0x91412f811d11ee) (w 0x23404285751262 0x27243528297131a 0x14542998099122e 0x16340a342e1931a))) (q (q (w 0x245c13e89a90b22 0x19fc27743d18132 0xf42170c98d05c2 0x14cc2fe89c90d4a) (w 0x19fc25785110a2a 0x245c13e89a9012a 0x221c12281d50132 0x1f9c2ba8931026a)) (q (w 0x47417081db13b6 0xb864c6829704be 0x158c2d9846f1339 0x1f2c4e88afb17fe) (w 0x263428e904f0cf6 0xf442fe85f90a2a 0x9140a18135110e 0x24c44bb89791372)))) (q (q (q (w 0x75413e89a90aea 0xa541bb82630eaa 0xb4c47b8b6d1626 0x5a457a8311037a) (w 0x76c4ed87e7136e 0x245c170885f0112 0xa5c12f811d0132 0x14841e8801c848b)) (q (w 0x9f44d489b70bd6 0x2bd41bb81bd03aa 0x2db41888b13052a 0x1f9c3bf876902d2) (w 0x217c04481db13b6 0x47404c891705c2 0x17f200ec29704be 0x12342488519028e))) (q (q (w 0x1f9c00e89c9048a 0xc4404481db13b6 0xa5c0ea82e110be 0x9f44d4811d04be) (w 0x7604c891702d2 0x2d0200dc01b0539 0x3a402b8023052a 0x76c0ec82fb05f2)) (q (w 0x8e1bb87831536 0x37a04cc67917c9 0x1b7461e41478d72 0x3154174809882d3) (w 0x97e6b58b24848b 0x1cfa13ec29f0ffd 0xb643c742958e26 0xa7613c8b26852f))))) (q (q (q (q (w 0x119200ec01d13a5 0x8e3de84670046 0xa7e3de8a9b218d 0x39a169c6430949) (w 0x6e40ae42d997b2 0x5ac6df41b98c0a 0x6040e542e18c0a 0x8940f442f980e6)) (q (w 0x11be1108e5487a3 0x962246c0932151 0x105a248c9f5014e 0xc72249c36101f2) (w 0x3f475244cf9baa 0xce2271c7190336 0x1a0431f43398832 0x14661eb83ae89df))) (q (q (w 0x152a205c40b03dd 0x4e446d451d81aa 0x2c7c54563827e 0x20dc50845eb8022) (w 0x1c3c35e42ff85fe 0x1a663888bd48ccb 0x1a9632386792191 0x1f021f7cd9307dd)) (q (w 0x8dc30246b98456 0x41e2378c5df0d7b 0x3c9237dc22b02d6 0x88430247018e06) (w 0x188429a47698bbe 0x2bc442d476f98aa 0x25cc50d478b8ca6 0x5a43b7478f82fa)))) (q (q (q (w 0x6541e4476f987a 0x1f562b78cba8f8f 0x24f23ecca6d07f9 0x1c22250c58f0942) (w 0x1dca2c7c6df1d0a 0xc4c65c477383fa 0x118c0fb889a8fe7 0x35da3fcc419087a)) (q (w 0x3d7c6e847ff8e2e 0x298464348158306 0x192c33c869a9043 0x20ae21a84128c97) (w 0xe8242dc6250e09 0xf7438343a18732 0x1c14448870c8e0f 0x221e1138a7490bf))) (q (q (w 0x22468448b3b14f1 0x27d2453c5b90b39 0x1b7c76a48f78516 0x8cc41046df84e2) (w 0x245e64a85109043 0x104620888af081d 0x22be21e84391cdd 0x38c2498cb7d0c09)) (q (w 0xbf617d82fd11f6 0x11e423b82a92211 0x25766d9891e9293 0x7a2453c173114d) (w 0x14ec5be49779b1e 0x169c0cf85aa8a77 0x169e83283fc833f 0x5640234979906a)))))) (q (q (q (q (q (w 0x144415180c3004a 0x182438684c90c7a 0x9633f864d0952 0x262a023c1f7111d) (w 0xb1c340830b014e 0x2ea480240c38512 0x38f458041598512 0xb045d486110d02)) (q (w 0x38340ac83d7136a 0x30c1b0880906ae 0x56614483b50512 0x3c8c18580930699) (w 0x50c40444a9858e 0x30e06181590276 0x5664e385bb1145 0x251a4c6cdd31199))) (q (q (w 0x25524cec99b02fa 0x1ac73645678ace 0x384c6c28b7b0d26 0xc4c17b49a98146) (w 0x66c46f8ea485ef 0x3e46c649b5801e 0x15261178548936f 0x161a4dcc1870391)) (q (w 0x8ec07049bb8056 0x211c7db8c509387 0x3f0405880b700c2 0x14ac6be8fb505ba) (w 0xd5c1b18c591ab6 0x211e1d38b1b005a 0x1a344e3ce8f1305 0x22ec0ed877f163a)))) (q (q (q (w 0x30c7a08edd0c82 0x2d34254830d05ca 0x21408e86810f9a 0x29c0308013005a) (w 0x356c04980a3143e 0x28c42383ab074e 0x1f36193852a8953 0x1d261ab87491cfa)) (q (w 0x1c248518f151fb1 0xb1c1d38b1b0e92 0x24c05384a90756 0xd8480782588953) (w 0x3640d982468e93 0xba41738413052a 0x211e21f81472212 0xd5c4238fc10ec1))) (q (q (w 0x211e7e0847a8ec3 0x21f445f81fd0acd 0x1e1c42382938526 0xc4c5bc456783e2) (w 0x1af66df86bc908f 0x231c46689df0d11 0x17242ed84de9393 0x1c4c21f8e48939f)) (q (w 0x50c3a449d18bb6 0x274e33c8e428e93 0x3f624f8c3a71699 0x2c022bcd0a30af2) (w 0x27e63a489f5858e 0x18425487950791 0x2c6c3a4861113f2 0x1582254c363074e))))) (q (q (q (q (w 0x12a428049f98ae2 0x286609a81088953 0x5043a483c90316 0xe9c0f884771636) (w 0x1c341598d129447 0x7c408487090dba 0x104c27e8e76944b 0x177c0c58295039e)) (q (w 0xd5c3898a23144a 0x11dc0a089f10e92 0x182a511c3a703e2 0x73c03c807313f6) (w 0x2864009818b1b7e 0xd8c511870d0c9a 0x27c40a08b1b0e92 0x28661d381f108ee))) (q (q (w 0x50450c81350acd 0xf222b3c3a71636 0x2c6c0c58a199ab6 0x19bc6ad852a9447) (w 0x3c141d38b1b06ae 0x1c3438486dd0026 0xa541d387491636 0x1c4c3c48760944b)) (q (w 0xd2409a83570a56 0xbc44c18005074e 0x179c2798d5b0a56 0x104c030819d00b6) (w 0x1cc438686dd000e 0x288c5128b1b0e12 0xe9c4f884a905e6 0x1d240a0871306ae)))) (q (q (q (w 0x179c2038a188bcf 0x101e1d38b1b0e92 0x1c222f3c2c505e1 0xe9c7f345798af2) (w 0x28243af81d68e63 0x260444d899102de 0x1e343638b211176 0x1d7e08e86290e12)) (q (w 0x143bf8b1d1cb9 0x26444c181d721e6 0x104c0b388bb1316 0x4743af863f0e86) (w 0x184438682c50c82 0x62c03b85788ebf 0xd8c398852b0ebe 0x27c43a483ab06ae))) (q (q (w 0x12a41d38b1b0282 0x31aa03bc4070ace 0x262c4c8895105aa 0x396c4c54407a2fa) (w 0x180a203c4070a57 0x27c423a8fc113f6 0x3f6424f90a31636 0xe9c1b180770e12)) (q (w 0x27c420384a88acf 0x3f645e08567074e 0x1dc4f883a70e12 0x27c46168e76880f) (w 0x12a603b8407052a 0x6744fc8f3d1861 0xa5436e84a90826 0x4c1b083630e7a))))))) (q (q (q (q (q (q (w 0x1dc1d38b1b0e92 0x29e2254c4070e26 0x1dc20384a920fe 0xe9c58d87490026) (w 0x101e6ab870880ef 0x356c38483c91f6d 0x1c22254cb1b0b56 0x1c348dc856793f2)) (q (w 0x100c20384a90e8a 0xd5c3a480770802 0x1de1d3836306c2 0x25521abc1f10c09) (w 0xeac71243619c9e 0x1de03b83630c22 0x1d600380750905 0x12921d3c33508f5))) (q (q (w 0x14f4298898712ca 0x10063d290708757 0x1402203c22b0bfd 0x419c12244a9864a) (w 0x12dc13e457984e6 0xa8c59c900284fb 0x20042658be0896f 0x1d261e68f808e63)) (q (w 0x11ea3afc3d90e19 0x25d23b0c241065e 0xf4c67849758d4a 0x243479249f181ce) (w 0x282607383d30512 0x282418782891e15 0x1bcc4f883290646 0x144a187c0e707a6)))) (q (q (q (w 0x14424f8c485090e 0x1292504c51309d6 0x19343168a091966 0xf4c58d873b05b2) (w 0x22fa16cc9f101ce 0x1cee4d389d71626 0x1c2453b8efb18a1 0x2c400980650e76)) (q (w 0xa1464f81f103c6 0x9e408e83d31636 0x140400280850066 0x346c064890e8e77) (w 0x90409d88e88193 0x4ec13449d7800a 0x275c54a80cd137e 0x1cec04a80330a02))) (q (q (w 0x26fe073867f05b2 0x309423d82e51f65 0x25406489bf13ae 0xcc33f82d90e76) (w 0x140407383d31636 0x1c3c369877c8193 0x31b4586870885b3 0x39c78580fb07a6)) (q (w 0x128c64f40c98192 0x32478d80e68e77 0x1df61148cd28193 0x395c726854f0a09) (w 0x7c411c822d1176 0x44dc00289831276 0x1cec18785010192 0x1cee073830f07a6))))) (q (q (q (q (w 0x309417291bd200d 0x1cec120890f08f6 0x140400280c91306 0x1607383d3061e) (w 0x160028bc901cd 0x32623886a71695 0x15fc03b862d0759 0x159c3868c590292)) (q (w 0x1e3455a83d31fb6 0xeca0a4c00501ce 0xf4c785830f80ee 0x1a9c8d881488d4f) (w 0x2a9a0a4c00501ce 0x52438b83631582 0x1407383d30d4e 0x149436c8a2e800b))) (q (q (w 0x39e2578c510aa6 0xd601b80351751 0x26da01bc02f2319 0x26020a4c49305be) (w 0x22ec0eb8ff91b7a 0xf4e08e88e112c6 0xb7c25b8fad1585 0xa8c1b18717175e)) (q (w 0x12245e744b7870e 0x26dc353c25704b6 0x3fca39dc7171f4a 0x3c38b84930292) (w 0xed425b87fe8293 0x2812249c363075e 0x5241da84930c62 0x2fba0a4c3630e2e)))) (q (q (q (w 0x12de1b183b50c62 0x22ea318c36319dd 0x25444c8889b12d2 0x67433f843f1302) (w 0x3ecc033818b032a 0x524002863104aa 0xed4151849317de 0x1b1c5e7854d0912)) (q (w 0x12dc35f838b0c42 0x12de1b183af0e2e 0x1fe486783b71f91 0x276c60587b51302) (w 0x22ec0fb81d70ef6 0x10644a8889b1322 0xd8c21e909102ce 0x1c5c0028271087e))) (q (q (w 0x18860a0811d0cfe 0x18c61c78df52105 0x823fcc141096d 0x2ebc15a83d30f26) (w 0x29140eb808d02ce 0x1ed40fe89db13da 0xedc1ea846110f2 0xc4c14882851a22)) (q (w 0x254480388bb11c6 0x1a0433f85011316 0xd8c00283930c62 0x188420c811d0292) (w 0x1fe46e18bef096e 0x1cea010c4b70286 0x12dc01080670286 0x66c48340218e2e)))))) (q (q (q (q (q (w 0xa4618783ac8337 0x12920cdc00f0335 0xf5c148430f8bea 0x19ec51742838506) (w 0x38242ac91b6875b 0xf5634b808e87a7 0x12de19d83e108e5 0x225c45b81f5109d)) (q (w 0x1bbc01840298052 0x15d637785748063 0x19a268c19509a1 0x1b4c33240678e2e) (w 0x18c63418aae8c43 0xeaa012c5290049 0x8ec25b43ab8a6e 0x12de24f8a928477))) (q (q (w 0x18ea2d2c6790b49 0x1a0c6e6463b8e1e 0x1a562e386948ccb 0xae216bc17f05ad) (w 0x87417c42b98d02 0x1cee10d8d9a85f3 0x15e23c9c22d1029 0x403c6fc45798d4a)) (q (w 0x205657c89188ff3 0x23ea483c0071539 0x3c27148fb87ea 0x1dbe352876e89c7) (w 0x3d52050c7190141 0x9ac03a490f847a 0x24663d28d2c80eb 0x125a4b4c1d52321)))) (q (q (q (w 0x9dc2f5449783e2 0x133e34184ce8bd7 0x26d22c7c7130b1d 0x1c5c1bd49b58e32) (w 0xb8610e82e086f7 0x241a4dbc22b1ea9 0x19e439549078e2e 0x39e00980e68e57)) (q (w 0x76217fc68105fd 0x26fe044831113c6 0x275e1f083db0015 0x2caa0dec3110379) (w 0x1c3fc49e3830a 0x27c66ba8e25095e 0x1812502c6b10afd 0x11143f14a198472))) (q (q (w 0x10dc7e786708fc7 0x288e02c91828ce3 0x291a512c7151545 0x13ac26d4a2f8cc6) (w 0x28de41886c089b7 0x28e60a1813b04cd 0x27ca523c68320b1 0x34dc43e49f38daa)) (q (w 0x1d943e54a5da29e 0xaec15f810b00e2 0x1c61fe81ad035e 0x74a085c28909dd) (w 0x68e0d481a300b6 0x6fa0d4d0ff0399 0x21ba0d6c28f0542 0x21520d7c8890dda))))) (q (q (q (q (w 0x213442788631b5a 0x23346d688b6837f 0x22ea15fc8bd116a 0x35b439c44ef9e66) (w 0x402c42c81d88ecb 0x22f61508c3290b3 0x2ce004800f0165 0x30fa1a2c34512bd)) (q (w 0x6fa530cd9d05da 0x21120dfc8571d1e 0x298e45b88c70642 0x8bc2b242bf857e) (w 0x416094810494db 0x2c0c44a842d1299 0x113636d844c9503 0x26020d1c1a30399))) (q (q (w 0xcb43e64a87a2ce 0x2a2638b87d68f9b 0xc2a549c6bb18a1 0x8742d444918922) (w 0x2a9e8be8688953b 0x236a557d06b1a1d 0x99a0c9c1970326 0x83442b45f58bea)) (q (w 0x1d9e3b3889f12aa 0x215e43383c71195 0x2e2558c1411f11 0x19ec25385250db2) (w 0x2c7477b84608173 0x118641e88390f7a 0x29da41cc10d1371 0x31442b781a50db2)))) (q (q (q (w 0xc1c36cc67f095e 0x230c45c8b7d0002 0x14a45c68c509373 0x19fc2578b7b0a22) (w 0x25bc5aa4abf9186 0x2afc4dc84990a52 0x26e62e28c2692df 0x230c4b780010b8e)) (q (w 0x4d41ec8d3a92df 0x20d45b888c4957f 0x2afc08487710f6e 0x25bc69788c71232) (w 0x1445b842d0b62 0x29e44668dbf111a 0x29fa446c8c31172 0x23240008d290db2))) (q (q (w 0x22e45be888d084a 0x69453b44259186 0x2236628856f171a 0x1096212896f1dd9) (w 0x5c45c87af1015 0x19d23d7c00d0026 0x403c53c48c9985e 0x9dc35e845092df)) (q (w 0x11ac1c38713069a 0x187438187410e72 0x31247d54451855a 0x6947a6834d0d02) (w 0x2c00882771dbe 0x129430182ad0c3a 0x114428790d704ee 0x191c156861d12de)))))))) (q (q (q (q (q (q (w 0x41344c442778c9a 0x260449d88531176 0xc3462483230a02 0x180c30280d503e2) (w 0x11ae2ba892288a3 0x90c23583d90531 0x276214cc0d50692 0x1b9430882890e02)) (q (w 0x1af61a48271093e 0xc2c05989f91db1 0x8cc35e885f22e2 0x1b9416e826b0532) (w 0xd242918271093e 0x1bbc491429981aa 0x27643818f908d7b 0xa541a4829908d6))) (q (q (w 0x35430887110e86 0x1d0424f86e50c0a 0x180c29182710e1e 0x114417282e90e7e) (w 0x180c38882950a46 0xa5617282e90e7e 0x9ac2618d911e19 0x3564816429984e6)) (q (w 0x1c3c3a082950532 0xb94174873f0c06 0x11440d2846a88a3 0x1cfc301870f04e6) (w 0xd22228c2e505d2 0xa64228800513b2 0x1c3c3088741052a 0x1cfc301860501aa)))) (q (q (q (w 0x1e6214ac2e505d2 0x290c08e81411c9a 0x140431c8d1f04f2 0x1a4c193852f1ab2) (w 0x9c418682951dde 0x1d0c3a0827304d6 0x3540f8870f0c22 0xba439f86030c0a)) (q (w 0x29e214ad00f05ca 0x3b0c8078cc50956 0x175c17282e904e6 0x40b214cc2950b92) (w 0x172468644518002 0x11ae139900f14f2 0x69458346e5852a 0x9cc80786e50002))) (q (q (w 0xa5614a85c90bae 0x1b960b1838902b9 0x1c060b78f8d1129 0x1ce64a7895714f1) (w 0x1c066d487011279 0x112423c82991741 0x25423ccc00504e2 0x212a4b7c89b083e)) (q (w 0x160a521c91f0402 0x1dc6f6876513f2 0x10fc39f82e3081e 0x17d46534abf8e26) (w 0x9cc55f8a91033a 0x104c6f6866b13a2 0x10fc389873f05c6 0x2746189868a8beb))))) (q (q (q (q (w 0x1d142bf850321c1 0x1d942fa88250c06 0x1c4c39f82e3081e 0x343453c4503887e) (w 0x11ae23585028beb 0x2e2c0d081311d29 0x3f2401b85df0b92 0xb8c353873f1d86)) (q (w 0x3e9403387ff0292 0x1c4c21f846b17de 0x19453f4037800a 0x19e4ff8a770a22) (w 0x34c2098cb770001 0xf7476241498d3e 0x11ae38b8aa285c7 0x140e77284f50131))) (q (q (w 0x12e425d876b0d19 0x1e941c383728977 0xd9e6ce8abd06ce 0x11e20f8b4f008d) (w 0x22244af83bd1981 0xef62d2910e870f 0x219443e821110e5 0x1d96104889e8d4f)) (q (w 0x25423b5cc5307f9 0xbc007894f14fe 0x1bac4af402f944e 0x289c0178acc8fff) (w 0xbc6a88acc805f 0x2df2017c141144e 0x29841b348259676 0x27fe21890ee86cf)))) (q (q (q (w 0x144378da31125 0xace15984c6957b 0x5c2263ca431165 0x4ac0f34a4386ca) (w 0xe340e7412b812e 0x2afe00780730232 0x2b0e0c28f5f1809 0x2b3618880890045)) (q (w 0xecc1da82b11f5d 0x27744f343b38c3a 0x2473349dd9a72 0xbc427c81ce95a7) (w 0xc4c65b407f80fe 0x1e945cf860885e3 0x2ba60fb88a095c3 0x18145cf842512ae))) (q (q (w 0xa40f88b3b0c12 0x230a576c08f0212 0x2bb2461c95715d2 0x255e0028109026a) (w 0x2ba646d81f71015 0x2e1a498cb3b1261 0xac47b7426d84da 0x468442b18c72)) (q (w 0x2bce88a8fee95db 0x2bd64638db3116d 0x2bde08e8e371245 0x2be634f8b4d2059) (w 0xedc57c86f30f85 0xa2c658830495f7 0x1c542ac881511aa 0x195c2d8859f124a)))))) (q (q (q (q (q (w 0x24cc37c87230e4a 0xd5407180ef15f6 0x1e7c33e8af9003a 0xedc3a78785125e) (w 0xdc4186831b0642 0x350c23182b50576 0x20d43da83fd07f6 0x1dec4ed8a6b15d6)) (q (w 0x24a44698af703ae 0x38e21089bf0a02 0x38c839865503ad 0x4e440940e38842) (w 0x209c20940ef827e 0x1c542d58e03103a 0x46647ba428b8ab2 0x3bc0cb8ff90516))) (q (q (w 0x743768bbd0272 0x72145c3930dde 0x2440f342bb9eea 0x15f470143058302) (w 0x370c00e431b9c2e 0x161232ac6ef06e3 0x26a4786467d8dda 0x36146ba8e131e6a)) (q (w 0x3bc4c7813f0cfe 0x19f637683930cfa 0x3bc0348b7b131d 0x1bb437cc1eb03da) (w 0x22a410f83868e4b 0x1674453865f07ee 0x1f9c3de87db1002 0x132c28a85fb0fe2)))) (q (q (q (w 0x38dc5bd8511025e 0x271485a90b9095e 0x1c940f8867d0c1a 0x7433c883700a2) (w 0x1bb414583930dde 0xe1c32a894a870f 0x1f6c4bc43878dda 0x1ed43db81730f52)) (q (w 0x370c5eb842d1296 0x257c1f790bb1f72 0x2b7c1168c9d0442 0x42dc39281f1070e) (w 0x1bbc00e8679106e 0x27141c9828b216a 0x31b44c743878dda 0x36d485b870f07ef))) (q (q (w 0x257c1f790bb10c2 0x8b464e82210456 0xa2c85a86ef003a 0xe1c4e589c50726) (w 0x1bb41fb459d8dda 0x1bb4097858487ef 0x7438783f68b0b 0x1cc45bd46558dde)) (q (w 0x42d482b8a970fce 0x1c9637689c50726 0xfbc60a87171295 0x2184114895f07ee) (w 0x42dc02886630e4a 0x2b7c2c288890caa 0x741c981f10b3a 0x18344e2828b0dde))))) (w 0x1bb41c389cb0cfa 0x28c6ed0df2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619790),(1,36271648783038509220282407),(2,1581239),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,16616688727486171559200523809223426057),(14,1982578),(16,16308986039),(17,71946493676246668789299004826024402958),(18,136904298848457),(20,864778000343892001),(23,7084391998050771615808),(24,16242040887),(26,1094484123408851079),(27,1139534413333717165),(28,1080987069898670224),(32,7416311777694326096007),(35,19647221536763092773609498),(38,136351656599606),(39,2535548817783202240660741470543901),(40,136350113316919),(41,20771479611373918284407259527203119136),(46,8929251076100354228381),(51,1071971074416623810),(55,14056981969858187427872),(56,1925026923132544780176493977511391988094770153046390546448),(58,53199119357152700186869899),(59,1121499123834839191),(63,507612242114560930430376452250),(64,8043483056850581823504),(65,986376289995858059),(71,1008911880251736097),(76,136905372598448),(77,936862535503716487),(80,68916852234211894783967389),(89,927828394523099279),(91,927837191354318991),(92,72846193301955953278075019),(94,1008923428546789520),(97,1080966727188471920),(99,114910240563337),(100,517286689366230118061172669833153459150879),(113,3691708065215589379378009461702673),(114,309514329630138465305336471574),(115,8966203118190224597131),(118,299613830707999702000601530415),(119,1116980128896860280),(122,14508844018487257410486286),(130,7748434236364347834515),(131,14698340499),(132,864778000343957537),(133,124258102993071),(135,64383048328715367900954771),(138,1085473624679514269),(141,64078972100324597892792456),(144,8929061901823307538601),(146,163424406938721689829441093638),(149,5903674260600472608903),(152,1094496219311980698),(163,37222603098597378193688949778312970376),(164,1135044011469906035),(166,1117025764602822863),(172,1134992875118633051),(176,1071980968410489001),(180,139104932995285),(181,123708548309137),(184,58639654561377445085495434),(186,117570471193471488694116358),(188,1121502422705283232),(201,8080538682834816122944),(205,9335038892432046801043),(207,619036518643388704525888225426),(209,4462669911486872350414054800654482),(210,8412728724089973891266),(212,5111711971772808855189187672096916),(214,9298244480727046742150),(215,136351656902680),(216,453138950417373309717425946650),(220,68008718901850589315121288),(222,19646778751849431402987537),(223,343044507239979073989135416893476788502544),(227,8154330176473512747144),(238,12282282131),(242,8855301932278463569979),(285,869298093518168209),(290,136905372598445),(294,166029410197518),(295,95664692748331),(296,136903493427381),(297,23757471843),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(302,13578425000094364835885),(303,240186966941167111731060932625),(304,133604555808915),(305,14905419600110310195234),(306,873791246241448070),(307,873793445264703622),(308,873797843311214726),(310,1080969475833340048),(311,130857253126318),(315,76473745632151622921887916),(317,87421443252366),(318,36271648769517263635447842),(321,1121499123834757255),(327,819750800968704134),(328,1121499123901980838),(329,1008911880251703329),(330,139103321858221),(331,50180385222982426264936842372453842978),(332,1139547610023338157),(334,50475051297868320851886094),(335,1072111387911702669827462397966),(338,7084198295981418356761),(339,711654513233231905),(344,9150666055327558344870),(345,128102769434758),(347,8781487945385206186150),(348,96768768483463),(349,15973703794),(351,343044507118220237439298888728319677956126),(356,102266259734699),(357,137455330025667),(358,981871590654828571),(360,10551947467966604615705),(361,8412670175645214982294),(362,1135020366264541245),(363,824246153520504977),(364,9335174031211018813617),(365,4543737650481146651058823999266847),(368,8412728714191013388433),(369,1121502422638174368),(375,66497856761726133561598091),(376,279805884528870633537433624608),(378,9224466535823135162550),(379,11142342363015744405542),(380,8117283551094550700171),(382,91282754655808581957632014),(383,1139519569255587983),(386,5903674262249538723979),(387,113812473766026),(391,8412670172895764734087),(395,1121502422235349149),(397,41543304083140078255814773435958182022),(398,932356186829086862),(412,14020520895449146466411),(414,1121528811319795872),(418,9150593972440189042721),(420,1080969475564880016),(421,8264961087019841667105),(424,11585073225236054728730),(426,11289920813158069854226),(427,15101296673),(428,101167352160403),(431,2973983),(432,8265006121920630620221),(435,139104933011676),(436,837769598330101906),(437,1089971177462849682),(438,1089973376486105234),(439,16644686017),(440,16174768242),(441,76473745663674068514472104),(444,114859759342597481028821024),(445,73449401720558119835222150),(446,788217356233130129),(449,7084198277837396107289),(450,113810930253963),(456,510089330454341530720602865678),(461,1008919579114848289),(464,19647073926784454924361742),(465,27808651527885493341773846),(467,869295894763405457),(469,123709286916241),(470,72846193301955953345216706),(473,8597025012095827361942),(477,13356577748427033296938),(478,9298244505467333542065),(480,8929174493463661822102),(484,76472970648196653763477643),(485,869291496649785497),(487,7637740263871517638790),(488,869282149592932502),(489,1094495117921018006),(490,626465367804920604102992543777),(499,136905573605529),(502,123708548587665),(504,9224358432388037197980),(505,1026944422380773521),(512,9187491975184768041105),(514,56825306493165181198278795),(515,1013410532143808657),(516,58035339139943329654644769),(517,71937986137575208193802382),(520,9224218816401005461676),(530,1013431425616298014),(550,9335178534809303949469),(552,1117014218254172342),(554,702645114417717281),(555,16980533489),(559,16644489322),(560,115154648939325402485588016),(564,2535600816705977672617048215519264),(565,16308986031),(566,1135039062525976672),(567,1013412731167154326),(568,12765561280206010277919),(574,80273610948675),(575,896368328807712184897381171210),(576,1950091627960090650),(577,435805674616520401644369838214),(582,8781492448434943303819),(583,2434178864865653355518960026845218),(584,589322027769149009063056818322),(585,1094477526070411414),(586,9224245841297908424861),(587,68008977151764571309482017),(590,1135044011537080521),(592,86446239720617418101612566),(593,136902151053472),(596,97318390079534),(600,76472970792326687394119834),(602,5071166967464188801415526418202780),(603,1139544312495481045),(605,279801350429790208583092281358),(611,7084369466307731963937),(614,7158165463546794860682),(615,8043712770123626561674),(616,842260551895662620),(617,6511277477095578922831610944913434),(621,119860794867915),(622,113263389532298),(623,119860459298954),(625,986401580642394259),(626,153824247165813226898073070772647151149090),(628,36574175444396339576037408),(631,981897980947972123),(632,13577925135720098955312),(637,160950341171361675045633237014),(640,1425454),(641,136905372573872),(642,14508844018487257410519054),(643,8412728724089839567008),(644,708167595791243854139286085654),(647,139104932528309),(652,1121496924475957398),(654,72543814259587258091184289),(655,932356186560405638),(658,8892357580805304344770),(659,914318695957930123),(661,1080977173151883311),(662,14295687315),(666,8892357587952331268290),(668,8892357580805304238225),(669,72846193360510446223368386),(671,132504641470609),(673,8892402627795620307104),(675,1071958978312134825),(676,7416298266895443984529),(679,113253657468971),(688,1089990970819895442),(689,864778549764112448),(690,720662262310920328),(691,9187568539678109270162),(693,517249969341432039186687935647780430217282),(694,5132046388762307148335130596581552),(698,1982519),(700,1121529914053107885),(709,1121502422235340957),(711,1139547607473234090),(714,13893034119),(720,1013430326843277515),(721,13614206068893428342816),(722,138554639917225),(723,63145348290970494991996903881989120026),(724,824246703410520199),(737,2515266406971510306941989988876316),(744,9335079443522806939842),(753,75264487577456443579949209),(755,71333560175304735051579531),(756,1135030266232520860),(757,71939498793112199188775054),(761,1094495670428213395),(762,76473487341701395654590658),(763,1008911879848984609),(767,824246703410528401),(768,37782879758955350617096239),(775,14295441555),(776,1982691),(777,76473745618638075261067458),(780,873796744672108682),(783,132503030833198),(784,1139547611231699154),(789,986388934379659398),(792,932341891634380959),(793,5050909319684596676873927405977739),(794,1012654900665982928595003195398),(797,139104530112690),(801,14027399318),(802,711652310518341665),(804,56825306493165181198278796),(805,132505111232681),(812,1171591),(814,106113543643278),(818,932356186829086859),(819,878307482668359705),(822,11585037196439035723823),(824,9334921798841533825192),(825,138554573168812),(826,131957301805228),(827,102815008792729),(835,111234162421339913628229664),(839,9224358431288592842909),(840,15906513073),(842,9224385467181216030859),(843,1139531116342124698),(844,9335043413625672417484),(846,1085495067303846033),(850,16712081603),(851,8265006121922442043416),(855,124806851911818),(860,68917073743775511530954897),(862,13825917043),(868,564558995374124356240726499467),(871,58034269170230913495998497),(872,7121280982050149761170),(876,8412728729037641891979),(879,9335178538109181067445),(880,8412728729037776216258),(881,16242040998),(882,815239503753166984),(883,6752292045284460085382),(884,1135043461982617780),(888,139103321694353),(890,13577348638134156230704),(891,810742502202245148),(893,9335079445720152137873),(894,58035339135439730027274273),(896,8043618172539943247899),(899,1121529913448865973),(915,62871558931738411075223692),(916,1126032405174902827),(917,9298280541963148509358),(918,824246153520562329),(919,240187872860692005465337618449),(921,139104932995265),(922,1135044011537342675),(923,1008889889078911009),(924,9335065932722649694272),(925,87421711753363),(931,14351864145614343323654),(932,1121529914052763829),(933,3579078226246335963158),(934,297135835857880420980431011864),(935,14315123789751604543522),(936,14942159955973048975366),(937,15089733908562725388294),(938,15089887040847405711394),(939,66496823744058005491163275),(940,47153494035810483368894497),(941,824251651280019601),(942,3547451),(943,136904768413849),(944,1013416031379906705),(945,824246703410618513),(946,8264843959344669401113),(947,1008911880117420065),(948,139103321710749),(949,37783211921946417352228890),(950,3547409),(951,1139547611097563361),(952,96721223730091791860858912),(953,2398346975798534291481),(954,12765583798204147130397),(955,3547421),(956,3579078221848289452046),(958,932351236409311377),(960,14315123807345938333762),(961,3547423),(963,1008893188151312417),(964,128103306305670),(965,139104932995241),(966,15973703867),(967,27506087995559712257204238),(968,1059731987518848873676346228762),(969,8301904130712389525639),(970,136904365695145),(972,9335065917327674704024),(973,9298023790048297885727),(974,932341339932188702),(976,1013397337870090382),(978,2040037),(979,5111761486350958520346888668307482),(980,3383611),(981,309519165923712734181814820878),(982,1135030266232520905),(983,878288799226003489),(984,136905507086517),(985,80273610948709),(990,3547457),(991,3219811),(992,68917073743775511530963089),(993,215512333041718),(994,14647165200672710262850),(995,76472970648196653763518603),(996,14942313105852063088706),(997,15052993570294320398402),(998,8892357563211104788655),(1000,1089973376687267975),(1001,9335142496116747673801),(1002,121510330359961),(1003,16778911919),(1004,1292566082363932698),(1005,3383643),(1006,309504657079788838461712367642),(1007,3514715),(1009,9335178534809304047797),(1010,711649014735487006),(1014,3023201),(1015,589328374592813001318297878667),(1017,34155991687204313848209440),(1019,16980074671),(1020,13288923274),(1021,1121502422637977753),(1023,136352327688256),(1024,3383659),(1025,4462655056206179551408873255616652),(1026,32644945066126123295170586),(1028,1080944184179867760),(1029,702641815480746012),(1032,115462009725075),(1033,1116972981198831736),(1034,1126020867820241035),(1036,27808651527886044909617183),(1037,297140974714950986839901093940),(1039,80273610948714),(1040,8892357587951122882713),(1041,67706967134359789363265632),(1042,68917073748282959448973457),(1044,123709018448075),(1045,9224241334398605303962),(1046,123314123386405014953541657),(1047,136349642842136),(1048,102266997989527),(1050,3416445),(1051,16980533486),(1052,56826413324833400894414988),(1053,136905372393641),(1055,16309198998),(1057,2048046),(1059,111225787599529898595065903),(1060,133604555956371),(1067,9150296712868308394014),(1068,86446239720617418101612558),(1069,136905574080711),(1071,9187523489386238115992),(1077,684627416971264024),(1091,76472970819346635487961241),(1094,8412728729037641941186),(1095,11806208973589243494429),(1096,9335079445720152088721),(1102,12282388627),(1110,1080969473349263407),(1111,589328374445270574476238848157),(1112,460568707343608968540253733000),(1118,100617193595030),(1120,136349643333656),(1121,1031429878388588577),(1124,131957301977260),(1127,85222285762590),(1128,16308756627),(1130,819735405792378934),(1132,837749804301860922),(1133,864771402066083904),(1134,9224214307853307166858),(1135,1126015917870137491),(1137,113259496685702),(1139,981883686357368922),(1140,1008886590141939808),(1141,8892402627796627038377),(1142,34156139261156903793066016),(1143,87421308977176),(1144,1126033512673812693),(1146,76171551124784806201032882),(1147,113811198918791),(1148,2048241),(1149,8855085706165807865899),(1150,8781632078167615832262),(1151,1135006073687965820),(1153,16308953235),(1155,1094477526070452363),(1156,70426754796810164681179168),(1157,8412728728488221728962),(1158,136901480063142),(1159,123708950913169),(1160,1130540411238703316),(1161,136905372745935),(1162,1695891),(1163,71938761044959085800595623),(1164,1135044011537268957),(1165,7859263322892843270280),(1176,68917073739262014017183889),(1180,6862904954082770862138),(1185,837768498281513018),(1186,927844338112880774),(1188,8412584595705812050080),(1195,100615918420001),(1196,7674566194725924208775),(1198,31905163606905011477421262028679675921),(1204,86445796998759649072373782),(1206,9298244511517264969932),(1207,927847086824071227),(1208,132506319249577),(1209,1292583126337929242),(1210,16711704688),(1211,55012028466727876987764790),(1213,8929296112644034846889),(1222,623994323392626708839584358430),(1227,1121502421430042769),(1230,8855419042361449373723),(1231,136901480038553),(1236,8892348570854988439691),(1239,138554640179401),(1240,98967590600810),(1242,986401580642582675),(1243,123708950962321),(1244,8966144564247773536460),(1245,10067452039),(1247,19647258389713345988214801),(1249,62871263855890825760309384),(1251,1080987069696835665),(1252,111230473644509812654211102),(1255,1139534415615582346),(1256,13577312604387119996975),(1257,136905372745894),(1258,16309248198),(1259,8412584594056007590023),(1260,127558516924591),(1261,3383583),(1262,309512515282083774287235506198),(1263,1080950780377014302),(1264,309519165923766780676683456544),(1265,986375740105891990),(1266,614076899472173896322188918918),(1267,10551947470165694996502),(1268,1292568830941724704),(1269,8264979067335235330075),(1270,3383599),(1271,12986944725439260139551),(1272,124258706964654),(1273,9224493566766949744839),(1274,842273747377438859),(1275,8855148803293056737310),(1276,1103514964244193426),(1277,623997044361407779714067169424),(1278,133605764063437),(1279,9224466517679649759386),(1280,8412670175645416308881),(1281,68916594069877852527411339),(1282,134706483716294),(1283,1126003273486254123),(1284,1071970524526592142),(1285,11806425149669892284448),(1286,8855419025868775497821),(1287,2482463),(1288,133056880492710),(1289,87971601735822),(1290,13893034143),(1291,121510733373638),(1292,123709823656093),(1293,10551947470165694996494),(1294,11142315338119512449038),(1295,1008911880251637793),(1296,8965991420966902775942),(1297,3813538712263482532463274011779211),(1298,16309248175),(1299,100615985512590),(1300,136354475810912),(1301,1135043461982617785),(1302,87421711687819),(1303,309519165923789306921090285597),(1304,1121523862846480534),(1305,67705712670180088998838368),(1306,123708011520153),(1307,75566866831512464336035991),(1308,873798944634888330),(1309,2629947),(1310,1013416029701980302),(1311,75566239389998634444882090),(1312,9335178538109382574258),(1313,601697498747242678047818801290),(1314,19647258394216945615552526),(1315,932341891634380939),(1316,132506252337312),(1317,87971601793177),(1318,87971601784974),(1319,9224493566767822184658),(1320,123705729695897),(1321,819751350120341558),(1322,76168193357941247314985006),(1323,720663361822556296),(1324,3514721),(1325,1957934),(1326,8264852999535111446559),(1327,1085473625417785504),(1328,1139547611231649965),(1329,8855301933380122583070),(1330,309521584070549411513952895005),(1331,34154552733070276633559054),(1332,6752310067928769839134),(1333,3416379),(1334,707149264002883720),(1335,1134987379708313724),(1336,68917073748282960456048834),(1337,76472970819354333076381890),(1338,9335079445721024839840),(1339,13960339658),(1340,9335079445721964413122),(1341,1026919682631073959),(1342,9335178522163108225184),(1343,113812473725062),(1344,1135009371148263485),(1345,139103322202272),(1346,3481903),(1347,1135026966690013277),(1348,133604555841711),(1349,106113543651481),(1350,878304192523108507),(1351,13490135175),(1352,137453719216323),(1353,133605898182835),(1354,106115020226720),(1355,16644686006),(1356,13577312604388730609711),(1357,3547439),(1358,824246153520488583),(1359,869290946961080477),(1360,100617260753046),(1361,2048175),(1362,114912455286937),(1363,111230473644536201537716272),(1364,932333094467485835),(1365,932347937941610635),(1366,68917073739271363154796738),(1367,67706967156870089911959585),(1368,100615447625752),(1369,136351656951838),(1370,16980492475),(1371,788217906391629963),(1372,720663361889706131),(1373,842261101920067731),(1374,9187347846793156329496),(1375,4462655047742850250367179798225035),(1376,9224241334399545000109),(1377,986376289995956359),(1378,107214598815896),(1379,76171477315281164759933111),(1380,8412728714190879137937),(1381,14698070163),(1382,8782530966338704681682979587874833),(1383,87420772114478),(1384,824241204979908742),(1385,8929061901823173116039),(1386,788217356300238987),(1387,842269348257251467),(1388,1597590),(1389,932341340804694166),(1390,136352328237120),(1391,136354475720800),(1392,1121520013012025489),(1393,1139547611231699122),(1394,19647258394225192422604814),(1395,120407261962387),(1396,58034195383254618657267743),(1397,3416411),(1398,8154442781860648566985),(1399,136349106462736),(1400,139104933011688),(1401,76473745668177119258583212),(1402,39880734487418212601842285892264509457),(1406,127556637876399),(1407,9335178535360402260172),(1408,100617059385486),(1412,19647110820264355939139598),(1413,824246703410593939),(1416,8781492448984833335435),(1417,14508844000472858901004302),(1419,1080959577744744497),(1422,3481969),(1424,1135030266030686301),(1425,1080987070167130256),(1426,11806208971939372072977),(1427,19647110820272602746191886),(1428,6494024117452704669832),(1430,87421711761561),(1431,75264192123261402676166688),(1432,7674750867052342616200),(1433,9298010295746184970396),(1434,986403780672577675),(1435,87971601719431),(1439,932347937874485393),(1442,8265127720761850642528),(1444,137453651910810),(1445,14020088509750865256508),(1446,16712081592),(1449,1116994973847191595),(1452,309519165923766777377276010522),(1453,932333094467453063),(1454,14020088509751603503133),(1457,1071952929991499918),(1458,3416427),(1459,1013416029702013078),(1460,132506252443855),(1462,2398328957001978265617),(1464,14020088508102268911676),(1465,16712106089),(1466,13893181590),(1467,133605361270938),(1468,13577366650333239574576),(1469,13893189774),(1470,8412728729038447247554),(1471,7084252354570109820987),(1472,15101198369),(1473,11208409223),(1476,8043730777923791315082),(1479,5111783787408652635012525719142544),(1483,932356186829086879),(1484,1085491219147604166),(1486,58337054090517623562469515),(1487,8412728722437417648273),(1490,1135044011537268948),(1491,720663361889640587),(1492,1094477526070509718),(1493,15101173920),(1494,1013416029701955726),(1495,1094477526070542490),(1496,6752224489640513683602),(1497,96217938993297),(1498,106115221528736),(1499,1013397337668722827),(1500,8781582533070666449035),(1501,75566276427611317466275994),(1502,16309248150),(1503,16309199055),(1505,1013412731167121555),(1509,1292595222710714416),(1510,1126020317460406426),(1512,986394431937814670),(1513,130855911104678),(1514,9224362949183415107788),(1519,1094495670428672206),(1520,13356005721448725102666),(1521,62871485144761566481203340),(1523,869298094524833945),(1525,932333094467477639),(1526,10551803340134145040406),(1528,614090803816393593364407206022),(1529,136905507086549),(1530,115462211027079),(1532,936862535235526815),(1533,932341341543014539),(1539,616566981956874076480680189984),(1542,869295894494970001),(1543,1139516820946149533),(1544,13892804755),(1545,44131105699797613446176793),(1547,1121530459916132503),(1548,1585381974309830688),(1549,87421510336545),(1550,1720455),(1551,8117288055794293702795),(1552,8781582533071002132619),(1553,1139547611231748280),(1555,1094500068475175116),(1557,1121523863517569184),(1559,15906644173),(1565,136355549462640),(1566,16712106225),(1567,1139547611231781084),(1568,14094360711),(1569,94904624852840169098043423),(1571,76171551124784806201295058),(1572,123708817023135),(1573,1139544310682984601),(1574,9297870667660967288857),(1576,1720527),(1579,96718234826095207838384153),(1581,106114483200145),(1583,309519165813032273038830600224),(1585,7158165463545855164550),(1587,123709823377561),(1588,616566981956874076480680198176),(1590,2048207),(1591,16711491737),(1594,981886983818403975),(1596,9298280541963283046608),(1597,133605428519114),(1599,123709823656095),(1600,136905573720233),(1601,100616455241875),(1603,8412728717491897106589),(1607,19647258430245742634549270),(1608,1622039),(1612,16309428443),(1614,123705729687694),(1616,1126033510593151158),(1617,13577366650333239771216),(1618,544757697290793403921059741836),(1619,5132068675008003042503825859084482),(1620,8377254202826782809875593961103402),(1621,1228883),(1622,16711614581),(1625,16443416783),(1626,7158178974346951868550),(1628,34155991687204313848217632),(1629,14094164121),(1630,9335079443521531822237),(1631,8597011493599558443158),(1633,14020088509751939129436),(1634,133055538430150),(1635,16175087817),(1636,824246703410585742),(1637,1085473625686147217),(1638,136905171419337),(1639,13289054361),(1640,1646742),(1644,1253511),(1645,720663361889706126),(1646,9150666048727602815144),(1647,12765561280206010277917),(1648,73450656270317760810721474),(1649,8412584596254762442891),(1650,1085473625417654417),(1652,1657452763560935472),(1654,37783396411922745173442592),(1656,101167352119471),(1658,1414215499172503602),(1660,1228935),(1661,75566792792319196128297106),(1663,29319845686869884500394006),(1666,828762947488833683),(1669,133055538405577),(1670,16242131145),(1671,1008893188419747873),(1674,68916926165314924583600285),(1675,8412710713539151020189),(1676,1302663),(1680,8929061901822569136274),(1681,75566276427615165891543194),(1683,41875550106098430973608688668591390752),(1684,1499271),(1685,1121502421899804825),(1687,9298280542513911333085),(1689,1121502422705111193),(1690,136904768495769),(1692,11806479192865622130720),(1695,16711606425),(1696,116009685147786),(1697,11806479192865622065184),(1698,16980517083),(1700,1139547610493149365),(1701,1121523865732325550),(1702,136904365908142),(1704,842273746773524627),(1705,102816619479187),(1706,136905506611381),(1708,139104932921557),(1709,16711606441),(1712,15101173963),(1713,616531922665432936812076728352),(1714,9187550532977187733657),(1715,601707171482019217629267410998),(1719,34155991763780352531103776),(1721,1126030213669077197),(1722,1017927327454445702),(1724,100616723611694),(1727,6715326495144419672203),(1730,15571108047),(1731,14295490707),(1735,6715331001493094449206),(1737,1116992773347090489),(1742,1139547611231649980),(1743,11585118260681968443421),(1746,851282596369686674),(1747,869298093987979421),(1749,1094477525197996179),(1752,14020088505352482938909),(1753,309519165923712737481087778833),(1759,8412728729037172129949),(1760,8412728721890346549405),(1762,819754099772031030),(1763,133604555538579),(1767,1013397337870123150),(1768,1013412731167154318),(1771,6899902026121131114550),(1772,869291496448450713),(1773,869287647553724561),(1775,7121294492848293650486),(1779,87971601760391),(1780,869295894964723857),(1781,7121294495598012334134),(1784,869296444452053046),(1787,1657454962584191024),(1790,34155991687194967395319822),(1791,19647258443765338347929626),(1792,873796744135131270),(1794,1121496924475826326),(1795,8781487944834846253198),(1796,133605831172274),(1797,8966135553747634798738),(1798,101167352111254),(1799,71938244391981243870298246),(1800,113812541137055),(1801,114363102257291),(1803,8781668101465398689926),(1805,11806208973588706598929),(1806,67707557569739948162424879),(1807,599229174824033439647664390290),(1808,102815075917971),(1809,5866749245605387747352),(1810,15168299174),(1812,1026937276964856002),(1813,76473561164692741804105885),(1818,1876175),(1819,1695894),(1820,130857454657702),(1826,68917073748277462763585693),(1827,68917073748276362379264157),(1830,927828394320977935),(1832,716156463526002742),(1835,927843788424183835),(1839,9298140877039728304144),(1844,986391134678106271),(1845,986376289995923603),(1846,96768768688270),(1847,71939498793112749145948328),(1848,56826413423925238221193362),(1849,133055739748507),(1850,810742502202261534),(1851,131957301805227),(1852,864790096045736000),(1854,1085464278964977830),(1857,7084391984856363483200),(1860,87421443252359),(1863,1080977169931051089),(1864,1135026963334570077),(1865,8264857502583775559738),(1870,596759038582136557562832109744),(1871,87971601817747),(1873,788217355763310608),(1874,9224358440635716550794),(1875,96217939001479),(1876,824246152782233734),(1877,100617260753031),(1879,824246152782291087),(1881,87421510402183),(1882,510083890325488161882828259462),(1887,9298172442926768193692),(1888,6936818046562083356826),(1889,1139547611231781052),(1890,869297544769216672),(1892,55617118610871343442477204),(1893,56523185741243413871771672),(1894,1135028616763613340),(1896,1121502421899878560),(1900,945855987910377618),(1901,6457072074813548388382),(1903,8412728724089973784721),(1905,837769589873303595),(1906,136905372827824),(1908,15638225106),(1909,100066162270238),(1911,8892357587952868163778),(1913,16980517051),(1914,9335174027362191507637),(1916,869298093920878737),(1918,9298140884736309698590),(1923,133605361328329),(1924,9298280541963953766569),(1926,1117024664621293736),(1930,8855450586257318068368),(1932,134702658117782),(1935,10403102867),(1937,1071953480082833547),(1939,941344690761965702),(1941,7121294485151041167390),(1944,9187347845151808798750),(1947,589318098059168901528709841030),(1948,842273746303697030),(1949,9298167906338033598497),(1951,8781492448984833450123),(1953,896308694488260742),(1955,8892199938323725557814),(1956,7121262966551994310710),(1957,123709756276893),(1961,37783211921949165929889821),(1962,123708950970513),(1966,869298093987979409),(1968,132507124932784),(1972,1094475325906346131),(1973,708167596529302829302429376544),(1974,7084252339176946802713),(1977,720663362090942603),(1980,8855450582408893153424),(1987,58337459954917691727519774),(1993,9298140900131283918875),(1994,13087727775),(1995,824254949747802251),(1997,589321724873593299405102047376),(1998,139104395681967),(2002,1094478076094898346),(2006,124806650757288),(2007,8412557571359201657000),(2008,8966203112691391389890),(2011,1135041812513841332),(2014,16309248135),(2015,6899906541816393212058),(2021,68915671629080378624761991),(2029,102816686727315),(2031,8855148803289835233310),(2032,101167352135855),(2036,16711688361),(2038,1013416031379914905),(2039,9187577554575019221164),(2044,133605361016971),(2047,810742502202212376),(2049,1026919682631098536),(2051,113261778665640),(2052,11806425149670160719904),(2055,195),(2059,9187311814154826997899),(2062,9187564040474582171816),(2063,9187564040474582122543),(2064,16175194158),(2067,1008905284121591904),(2068,702645114417979425),(2070,16644980918),(2082,123709018071193),(2085,1013416029702013070),(2086,264946673646399610962649014289),(2087,122408351372412926619615298),(2088,6863017558368784269427),(2091,106390084321065885076029457),(2096,68917073694226017743511697),(2097,8412728714191080497297),(2100,16779190447),(2101,106115020071065),(2103,136905506693301),(2105,86742825904327642453377050),(2109,133056477839526),(2112,136902688039065),(2116,123709823328401),(2117,66497856833787026402869393),(2119,619038935314314707081465405579),(2121,19646778733835032893505553),(2122,1085487370856833169),(2125,136905372442797),(2127,1121524412534620214),(2128,1002758937318736161087940681743),(2130,106393515834313753963986976),(2134,8265136755452319170704),(2138,136354073067610),(2139,138555109589116),(2141,136351656935452),(2144,16712007737),(2145,981897978933895195),(2149,76472675437228434505547921),(2151,986401580642427014),(2154,981886983952621703),(2156,66196547657538609962229900),(2157,55617266144289887205113992),(2158,264946673867810079443064709137),(2159,986401578629161094),(2160,16644980942),(2161,37783396411922195417628704),(2163,62870046285209169762017416),(2165,136905506594969),(2166,8154420235271450837128),(2168,6973711525362110013470),(2169,131955220783213),(2171,7859141725703172726920),(2177,1139547611097333965),(2180,1026919682966642856),(2181,10551803340134145040398),(2185,106115288629401),(2189,9335178535360402038965),(2190,869298093987930257),(2193,777502516148277351237173575727),(2195,11142761194482622128142),(2197,1080966172666880043),(2198,5111761487559441564054505501360142),(2202,41875550106091177529371455989481717774),(2203,1080977169930657839),(2205,136351925583930),(2206,106114214731921),(2210,869297544030847121),(2215,711654513232846881),(2219,106394622638973019944091680),(2220,139104932520117),(2221,1139516820207952017),(2223,810742502202146832),(2226,1135020366264803421),(2231,1121502421430018193),(2238,138554572914797),(2239,927827295346630689),(2240,14020660535080577105980),(2241,465519862336850895076083253388),(2243,869295894763380881),(2249,131405733748886),(2259,86446239810705903323439126),(2274,66800715464475091397607563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2940778dc71025 0x146028898f0156 0x2ae37686ef003a 0x7437680511195) (w 0x234400e40518dde 0x271a1c3c6ef0517 0x721f7c5150c06 0x85400c43f786ce)) (q (w 0x161609c813f11de 0xd9c68c81ad17a5 0x1a9405e84f5094a 0x41a20d6c67904de) (w 0x12940d68cc70d56 0x3b9404c85030a72 0x6b664c80010d4a 0x129425e8a05198d))) (q (q (w 0x217a137c67912da 0x30f41de86b11976 0xaa43238af10f62 0xc9c53d459d969a) (w 0xaa42ce86390e56 0x2bc43d88b4d0cf2 0x6b22cec7a50c8e 0x167474e80990a4a)) (q (w 0x191c5f98c3d0f4a 0x741c980ab0d4a 0x9ba055c6790dde 0x140c5f98c3d15e2) (w 0x191c35286791ec2 0x29ec7d689d2835b 0x1cac35588f884df 0x1e94154826f064e)))) (q (q (q (w 0x2d3461e87b115e2 0x5f4071459d8c8e 0xe4c2ce81ac8c73 0x42d22cec6ef003a) (w 0x1c3c38a90b70c72 0x804377801d0726 0x115e22b801c8c73 0x12ac68a46558dde)) (q (w 0x15644ea8bcd0b56 0x5b40be88a9216a 0x80431c80e302ce 0xccc198886112be) (w 0x26f44be80ab1196 0x1bb4377801d138a 0x16741c98655216e 0x2b7c39790b481c7))) (q (q (w 0x18e66df8d170663 0x126c4d78c270f59 0x741c986390932 0x448c4de897d0dde) (w 0x22450e879714d6 0x167437689c51196 0xcc231cc3f50156 0x132c31c8a1918f6)) (q (w 0x29ac5b291230cbe 0x21840448a1d0f2e 0x2d4c3008add0682 0x195485b80e30a02) (w 0x741c9860d138a 0x167446583f50dde 0x38e18680ab0dda 0x7c4101860515bd))))) (q (q (q (q (w 0x1a4c48b43318726 0x19e42578d851c4a 0xe4c071898f0c73 0x41ca071c6ed0b3a) (w 0xe643ee46558842 0x108432a89e7073e 0x19f650484a48cbf 0x15642d580f91779)) (q (w 0x3ef440946f98e2a 0x1c542ac88150df2 0x1be6377801d0dda 0x16743768c51131d) (w 0xd1484a898e8e4b 0x7c4198860510c2 0x2ac37c86ed1196 0x2143c743318b3a))) (q (q (w 0x14941d685110996 0x154c198898f095e 0x1be485a87250a9a 0x19e4377801d0726) (w 0x26f44be80ab1196 0x19a198c6ed0b3a 0x1c9600086f9895e 0x1cbe33c80011f62)) (q (w 0x275417a86250d35 0x1c54071867907ea 0x26f4198872f0ab2 0xe4c376859d12fa) (w 0x33fa17ac6ef003a 0x2b7c08e90bb02da 0x3c1c29d85831a2e 0x2ac46582f50a2a)))) (q (q (q (w 0xcc439785590b62 0x1bb42ce897d137a 0xbd6377801d0726 0x345c56f81f92175) (w 0x741c98f070a76 0x1bb44de897d0dde 0x218429f8d168d37 0x2b7c0fc82031152)) (q (w 0xbd40f8869b0c12 0x26f407183310e5e 0x2ac2ce88cb12fa 0x1bbc00e83930dda) (w 0x38e51b87088157 0xbd638488310d85 0x154c36a80e30b05 0x1b5417a858281c7))) (q (q (w 0x23ac38643318aa6 0x15746d2453f8ca6 0x1b4c38786210d7e 0x4e40cb825a8b3b) (w 0x15645de8bcd027e 0x87418246538e2a 0x273419088628d37 0x3672397cd3908ce)) (q (w 0x14c46d459d8b3a 0x20243d9847d103e 0x4e42c1447d94de 0x7b2398c5591c16) (w 0x27410e8a2d1e6e 0x260c2578a088f0b 0x1e5e34089a3094a 0x19f62578e350cf9)))))) (q (q (q (q (q (w 0x19f23cfc21f1ee5 0x29fc0538e131646 0x34647488a870f0a 0x1c23c2c5f10d02) (w 0x36c441e87770eba 0x226c8618879084e 0x258c4e38a2d1766 0x14540558e13130a)) (q (w 0x1c47518e0e80e3 0x358c28b851b0a42 0x403c05586630f0a 0x1a0466688d11a32) (w 0xfd439881d500a2 0x17c41c986ef003a 0x31442a9867c80e3 0xb0c316830a8eef))) (q (q (w 0x1b5c3f785eb10be 0x160c2bf82f51976 0x28c3d287950d02 0xbd683787ee8587) (w 0x202405187771315 0x346480780ab00e2 0x743408ccd11a2 0x1c60ea80510dde)) (q (w 0x1c452a87771321 0x333417988d11a32 0x403c0ea80510d02 0x2622038c6ef003a) (w 0x1c440f80a30eee 0x33348078d1911a2 0x144377801d0d02 0xc84429407183aa)))) (q (q (q (w 0x1ae428a89511972 0x417a87970c06 0x1e5439880a30eee 0x33343d283f50662) (w 0xedc038900f0d02 0x1ab438286410e12 0xe4c55186ef003a 0x238a17ac1d500a2)) (q (w 0x346446882f514fe 0xbd6377801d201e 0x1cbc0b985bb09a5 0x256c5bd88a503ca) (w 0x358405182210456 0x266c4048bab1892 0xedc17a89cd134e 0x23442a686ad0e12))) (q (q (w 0x2a8c39880ab1a32 0x1e941fa8331094a 0x7540288681199a 0x1bbc00e8393201e) (w 0xb0c471407180e2 0x3464468807118a2 0x741fa81d500a2 0x15fa038c3930dde)) (q (w 0x1ad435582c390b6 0x28dc38542f59546 0x20dc17a807089a7 0x740ea80510d02) (w 0x8a403a40718dde 0x3ba419840758122 0x111c00a42f58aa6 0x27cc2bf43318886))))) (q (q (q (q (w 0x364c23445eb894a 0x2e0c20544699266 0x1ae610f8e9e8817 0x11ae002846b2059) (w 0x76c0eb808702e9 0x5d62208fa4810f 0x182236bc23720c5 0x181a29dc6050a76)) (q (w 0x11ea303c5df20c2 0x5e44a447318556 0x1a3e38c868e82f3 0x97a3c2c1851659) (w 0x97e10b83c70b26 0x6a2c9c1c502c9 0xde421580e902f6 0x11940ed81d9017e))) (q (q (w 0x1e0c3b68835164a 0x17ec3f887e90f7a 0x6e04483110b6e 0x133a05fc37f1541) (w 0x20b2074c31d00d6 0xa246a8417b8c6a 0xa643488276863b 0x36140a682ff0a22)) (q (w 0x9de3088681095e 0x182214cc2e5147d 0x3a0c01742ff847e 0xa64207402f800a) (w 0x1a0414483031fc2 0x184471289508533 0xde600289050512 0x2b4053826111b5)))) (q (q (q (w 0x9861bc8005120a 0x3f84678835b0f99 0x14130895086ff 0x2bf4257895084c3) (w 0x2c0416e834d055a 0x1a0414482610612 0x254231ac005120a 0x9841c2cb01070a)) (q (w 0xd6c0b88005120a 0xb7431a832d1cf2 0x253c1308b010612 0xde448286810512) (w 0x24c1c24261800a 0xa241588aa10d5e 0xde41ad8fe1079a 0x1a04192832b1cf2))) (q (q (w 0x98400289050666 0xae452188da85bb 0x98416e83031e46 0x2414144868106f2) (w 0x38e2130c005129e 0x426c22942b98cfe 0xc9651181ea85bb 0xad42d683390825)) (q (w 0x198c5f0865b0996 0x1b5c42043398e32 0x2e624d80b886b7 0xde633c852f0df1) (w 0x21e21c2c34f1fc1 0x21aa31ac87706f2 0x50456b831d1a52 0x1c5c2ba465b90de))))))) (q (q (q (q (q (q (w 0x196e32d86919546 0x6443b6cd1910d5 0x2448a80b48f2b 0x23bc05d879503de) (w 0x1964435465b8cb6 0x23bc3ca81ef0cb6 0x8ac59b8eca8cb7 0x21e232dc65b1082)) (q (w 0x2dec43c4795814a 0xc438b8c6c8f2f 0x1e5479c887910de 0x2bc2018c65b000e) (w 0x222c309c3670c26 0x21b418988830c02 0x1bbc0388051003a 0x18d444288771102))) (q (q (w 0xc443881d510e6 0x26e4000465b90de 0x306c32d47b38db2 0x196c03487968cb7) (w 0x23b432b88828cb7 0x337c2d886030a2a 0x1ed46ff87db0b3e 0x21941908e1b083e)) (q (w 0x21040f8854d10f6 0x160c0b381970302 0x504513840703da 0xc443888730cb6) (w 0x1e5431a8885001e 0xc1c11580b48063 0x23bc43b865903d2 0x21e2203c2f30062)))) (q (q (q (w 0x23bc203850115b6 0xc447781ef0062 0x167e78f886a880f 0x23bc2c181010ed9) (w 0x167a018c4070062 0x17430244078cb2 0x21dc44081f10212 0xd4c092459f8062)) (q (w 0x1561fe801f00aa 0x5b45f6910b1b3e 0x1c146598b8e824b 0x145462f8641174a) (w 0x17442086030642 0x1ea409288650dae 0x10843b887b513b6 0x220443a88691116))) (q (q (w 0x21cc31a888510ee 0x1bbc437803110ce 0x742cf86eb1112 0x21b4826887a824b) (w 0x35644ec873f1222 0x1a3434586410cc2 0x2214190803110ce 0x33c21a9c8730c6a)) (q (w 0x2b342338501076e 0x18441a988170f7a 0x180c19085151106 0x1b5c2ef844f1082) (w 0x220443f887510d2 0x21cc31a888510ee 0xa542cf803110ce 0xa566ad91591ffe))))) (q (q (q (q (w 0x2fb4885805507f5 0x1dc43da89db0f52 0xa54432841f02da 0x21bc444859f024a) (w 0x21d443486ef0dd6 0x21cc31a888510ee 0x21c400e803110ce 0x424100835a80ab)) (q (w 0x219c43988771102 0xd9c44541258062 0x1bb432a85b11112 0x4740be89e70746) (w 0x33e42a6887b10de 0xa5660e8fbd1a52 0x12945be84f30e49 0x16c459782f50c9a))) (q (q (w 0x242c43c43538842 0x220438286d506b7 0x2102227c05510ee 0xbd462f8edf0642) (w 0x180c28a844f0c82 0x2204309888b06a6 0x494438887310ee 0xbd631a888500aa)) (q (w 0xc3434486631105 0x21ac3dc8f23163a 0x6bc48187710512 0x221443988770842) (w 0x222a1a9c6410d02 0x18d414a8353106e 0x219c4388055024a 0x1a0417a88730062)))) (q (q (q (w 0xa2415c887886a7 0x1a0417a8353035e 0x1ecc53f800085eb 0x12dc1ad85db0b92) (w 0x49414a88771102 0xc4433887100aa 0x21ea14ac63510e6 0x314408e855913ce)) (q (w 0x1ed44ed88791c6e 0xc4c14a888b1a86 0x219c43982f510da 0x15409288710062) (w 0x220a02ac635110a 0x1dec092c83516e2 0x474084829583ae 0x18d44428bbd0b96))) (q (q (w 0xbd62d8803110ce 0x222418380250eed 0x21bc37686d90cfe 0x220417a80010042) (w 0xbd6445805510ee 0x2204686888d10f1 0xa5217ac2f510ee 0x4242558587023a)) (q (w 0x220417a85cb16fa 0x219c31a888510ee 0xa5644585b10062 0x1eda17ac57510dd) (w 0x21dc17a8771024a 0x42444585b1110a 0xc443986350b96 0x1bac5d28888824b)))))) (q (q (q (q (q (w 0x36fc2ec8cc5097e 0x49443d816f10ca 0x219c43b8881003a 0x21e2092c2950062) (w 0x21ec4ea8b7d094e 0x21dc440886502de 0x1c921a9c03110ce 0x36fc000867f0a52)) (q (w 0x4941a9835b8b96 0x49643b8881052a 0x494216835b10c9 0x21dc440888b10e6) (w 0x494216886500ba 0x21cc43b88811116 0x220443b85f4824b 0x26a14ac1250b92))) (q (q (w 0x5141218007139e 0x21245ba8a750042 0x172414a80010a52 0x220409285df14f2) (w 0x26e02a803110ee 0x49604d8367035d 0x5d439f8c2f1ced 0x18ec76f82430882)) (q (w 0x21dc440812506c6 0x15438980310c6a 0x49604d86050c06 0x90c22088c90e7d) (w 0x18d443b88811dbe 0x181430187130062 0x5d602a80370136 0x21dc4408ca71181)))) (q (q (q (w 0x7404d87130c6a 0x127c24d8055024a 0x49609282f502ea 0x220443c8bbf0349) (w 0x5d604d860310ee 0x14041db82890521 0x205c3de8acd08ce 0x14020d7c32116f2)) (q (w 0x21ac476831313ea 0x32c432852d085a 0x6bc42086d71dbe 0x222469488830cc6) (w 0x742ba86eb10de 0x181428a81f102ea 0x21fc43a88690c06 0x219c43988771102))) (q (q (w 0x18d444280550062 0xc604d81251116 0x1ee43918b1d0de9 0x19c202ac46508c2) (w 0x5e425187990b1e 0x3384000409b886e 0x27ec3e985448197 0x19fc37c412589e6)) (q (w 0x5e643c887702eb 0x69462885530ae9 0x21dc440887902f2 0x5e6018800510de) (w 0x6be2d985b50f01 0x28b459b8e9f10d5 0xbd655f82f8852b 0x191422e82950d4d))))) (q (q (q (q (w 0xbe60f8873710fa 0xd4e2e985cf184d 0x3ffa1adce090039 0x1d0c5084367a2de) (w 0x24429387968883 0x7a2227cb3710d6 0x3c09c81ed080e 0x21f40f8914f089e)) (q (w 0x113e0bc887c880f 0x232c43082031355 0x176429a860888bb 0x1e940658d2e88c3) (w 0x1c5c00e44b7a01e 0x149e0918178897f 0x18422bac5c90b55 0x14323872b0e0e))) (q (q (w 0x167e362801c8b1f 0x27c22e7c8370039 0x3c1c00e45d385e6 0xb6616c801c8bb7) (w 0x17d638786db2235 0x18ee5d681a72095 0x30fa322ca410039 0x23d400e46578002)) (q (w 0x19c635f801c8cb7 0x12bc40980690cc9 0x3c32353c8f71822 0x2a4c31b85110d26) (w 0x40b42578717082e 0x2fec0538a471602 0x36ac40946378d06 0x1a4e31b902d11ee)))) (q (q (q (w 0x2b41448d531025 0x1a9c31b86931602 0x2a246a9902c8c6f 0x2b440986370602) (w 0x4222056c98f014e 0x18de7aa89310002 0x1ec41374693803a 0x403c31b46a7848a)) (q (w 0xa446181f10c6f 0x460235fc08f0212 0xbe443946c585aa 0x1bd610a886a8db3) (w 0x211445a821315e9 0x1be643388b7119a 0x210238bc9df1199 0x219a0fec84503fa))) (q (q (w 0x7f60fe82130402 0x1c960be842107f5 0x42dc5ac85bb2169 0x30ec449891d0106) (w 0x375c46a85f508be 0x59c09f83410dae 0x2eb451e89211096 0x144559904b045a)) (q (w 0x9d613a800515be 0x904128900f0801 0x10062ac801c84a3 0x721b6c69f06d9) (w 0x1b6c00e445f8e2a 0x1b06360801c8ab3 0x72361c6c30039 0x1a7c30846db9442)))))))) (q (q (q (q (q (q (q (w 0x1aee35d801c8c23 0x7235ac6b50039 0x1aac00e46b78d6e 0x1ac6358801c8d57) (w 0x15821b5c69f06d5 0x1c3c00e45618d3e 0x1b4e369801c8e1f 0x722a9c5530039)) (q (w 0x157c00e45578aae 0x15762ae801c8abf 0x72359c6b30039 0x1a7c38d46ad8d5a) (w 0xd8e1b1801c8e2b 0x7236ac6d50039 0x2ddc00e436586ca 0x1db634f8ba48e37))) (q (q (w 0x723c0cc470039 0x2ea400e4795987e 0x1e664fe801c8f2f 0x723d2c69f1989) (w 0x312c00e47b397e6 0x1f4e478801c8f9b 0x34323eec69f1a5d 0x275400e47ef8d3e)) (q (w 0x1f4634f87d09027 0x342a24ec69f0939 0x240c00e481d8d3e 0x209e6aa801c903f) (w 0x722f9c5f30039 0x1a7c69048319c16 0x210634f8e1e906f 0x2462424cd670039)))) (q (q (q (w 0x1a7c739485b8d3e 0x21a6571801c90cb 0x72435cac70039 0x3b0c00e486d9f7a) (w 0x21d6611801c90e3 0x7243dcff90039 0x367400e487d977a 0x53634f814c90ff)) (q (w 0xf02441c69f21c1 0x1a7c4bd43c18d3e 0x2236483801c9113 0x72453c69f2059) (w 0x2f7c00e40018002 0x230e63d801c9183 0x723d8c7b10039 0x328400e48c9984e))) (q (q (w 0xdee1bd801c91a3 0x41ea39ac69f0e69 0x2ebc00e48d38d3e 0x48634f812091d7) (w 0x72310c6210039 0x2bc400e42cb8596 0x23d6837801c91e3 0x7247bc69f1f6d)) (q (w 0x8400e47078e0e 0x1d263a4801c8043 0x159a481ca250039 0x15e400e45678d3e) (w 0x39e073801c8af3 0x33ea249c4930039 0xf4c00e49058d3e 0x1b8e34f86e287a7))))) (q (q (q (q (w 0x72483c69f13f1 0x293c00e4035806a 0x2466530801c922f 0x72494ca890039) (w 0x4c400e437386e6 0x1f8e3f1801c8263 0x72226c44d0039 0x27fc00e459d8b3a)) (q (w 0x252664c801c9263 0x722f5c5eb0039 0x1a7c569431b8636 0x134e269801c9297) (w 0x723bbc7770039 0x20fc00e40e381c6 0x6b60d6801c907f 0x72329c6530039))) (q (q (w 0x1a7c13b495f9ed2 0x17634f805c84ef 0x721bfc37f0039 0x184c00e496d99c2) (w 0x32e065801c8c27 0x72092c69f0249 0x1a7c220435386a6 0x17d62fa801c8883)) (q (w 0x7232bc6570039 0x1afc00e469f8d4e 0x1afe875801c8d4f 0x7231bc6370039) (w 0x2094844401d84ea 0x7960f2894684eb 0x1c244cf81351e31 0x85c152482587b2)))) (q (q (q (w 0x102e09f840a854b 0x102a4bccf790ac1 0x2a8a205c6810152 0x1435e497b897e) (w 0x19f24cfc97b12fb 0x3fa47078e350c66 0x1a0c09c8611199a 0x38440578adb1252)) (q (w 0x11ae205846b133e 0x6440ca83cf11c5 0x11ae205846b0c67 0x3a92319c40b0c65) (w 0x15742c149298802 0x268e75488d4933f 0x4e43198a5303dd 0x1a444d18139063a))) (q (q (w 0x2dc4497440b8816 0x1edc234883518d2 0x24d449384650b6e 0x1a4448f892d124a) (w 0x2adc0f88ad7025e 0x3e5c2358713097e 0x3cfc18687190c66 0x11a62058aa30e86)) (q (w 0x20d45b8909f10bd 0x29942dd87b71266 0x249449a889308ca 0x373c377891f125a) (w 0x7c456b812f08d2 0x1c4c25f8b63156e 0x3cfc186871908d6 0x2a8c3a186331f2e)))))) (q (q (q (q (q (w 0x11a620580a3058e 0x28b413689a91245 0x247c49a842d1126 0x1d0c79f871308d6) (w 0x39c455184bf0c22 0x18cc7cb84690832 0x1bbc20582c7001e 0x169a205caa3097e)) (q (w 0x11a60b985bb084e 0x18c2235c18115a9 0x2bc5bd83cf00d6 0x35413b854a8b4f) (w 0x26a461084d9103a 0x2dec5fc8a090b4e 0x3c0038681095e 0x8fc29340a38146))) (q (q (w 0x1a2c13e868881ab 0x9f61e0858284ef 0xbe2272c51b09c9 0x39e481382f9842e) (w 0x18ce59b8a328c63 0x1a4645181f91189 0x101c10586ef1125 0x142f8870f2052)) (q (w 0x18478f81a69353 0x1c4c32e812f07a2 0x7e445989a90e22 0x2cdc46a49a99126) (w 0x22cc4258e9f145a 0x7c44d5c1ff042a 0x1c3c55e88a6935f 0x26a44d7844b0356)))) (q (q (q (w 0x3a2472889769353 0x212c4498977945a 0x86417c82110696 0x17c40f889a9123e) (w 0x112c8458df09353 0x21964328582935f 0x26e6735808311a9 0x247a4dec8911095)) (q (w 0x7fc102886f1a66 0x272e0f88d2a938b 0x230c20084eb17a9 0x12940a8864289d7) (w 0x1cfc23984f5135e 0x1c3c3f187cd1e92 0x229c22589211256 0x21bc425844b138a))) (q (q (w 0x7fc101891f1126 0xd5c493834b03f2 0x2bb23e6c1f11166 0x17542f08cbd1402) (w 0x7e410188931096 0x22cc4958921124e 0x29cc3f780ca8bc3 0x24842f085c914f2)) (q (w 0x3dc08d45e19256 0x12f42628a570b02 0x4bc3b48a790bae 0x31c32e891e8baf) (w 0x43b4108815f055e 0x32f425288930aee 0x4bc2eb8927154a 0x24ac49081f10bc2))))) (q (q (q (q (w 0x82c49345d789e6 0x24ac65e8a791126 0x28b446a45e19242 0x212c4498b370d72) (w 0x85410588b3123e 0x1ae60f881ff042e 0x7cc425816b1165 0x249c2ef8893040e)) (q (w 0x178643785e10d72 0x37a423b84451e91 0x249a222d15b1be2 0x84410686b9937a) (w 0x1ae23f1c9211256 0x248449581f903ea 0x83c30489268d73 0x22cc222884b0bae))) (q (q (w 0x7c43f1891f0d72 0x33e46c749bd8bc2 0x80c4598a4b025e 0x177c49385e103e2) (w 0x23524e2c9bd1126 0x4bc5368305151e 0x1cc7284305808a 0x32f24e7c1e701b2)) (q (w 0xc164958921060a 0x3d2403d85d71385 0x112c23b83db1be2 0x114182834b123e) (w 0x32f42ef89c51096 0x24ac2f089bd1126 0x270a182c1f11242 0x3d240ab807b0f9a)))) (q (q (q (w 0x11dc1ed89af1be2 0x7c41a5891f0896 0x24844958891060a 0x17867448d8e8baf) (w 0x175e0f889770bad 0x1ae448f84451165 0x7c42eb88930fc6 0x22cc37d8926888b)) (q (w 0x24ac44981f30416 0x175e222886f1242 0x1d040e984fd0ce9 0x332c7a4838b0712) (w 0x112c8ad8c0f1eba 0x19d637889268713 0x7c41c4891f042e 0x175c222886f060a))) (q (q (w 0x22cc0ff86748713 0x111443785d70712 0x111630289268713 0x7c42ebc8b30406) (w 0x19d61c4884b060a 0x21bc6f889a914f9 0x303c50c8927042a 0xe24425830503e2)) (q (w 0x1da449346b98cea 0x19d435c891f0432 0x249a33ac3891096 0x21bc45986b998ce) (w 0x224c10381f5041e 0xc141c4884b0cea 0x82c65d886e860b 0x40444981f91166))))))) (q (q (q (q (q (q (w 0x3a2472888d507a2 0x83c425820b10de 0x224c49381f91166 0xe24048865c8713) (w 0x83c42581f91166 0xe26493820b10de 0x37ac48e81730f4d 0xcbc6f8890108ee)) (q (w 0xc141a083350676 0x3a244dc89251126 0x2440d3434183e2 0x37ac32e828b1496) (w 0x272c6ec8f5d114e 0x249c4dc85c10682 0x24d40f890891d12 0x11121a0c893060a))) (q (q (w 0x7c41a0886f0416 0x1ae443743419126 0xd044258207041e 0x422442543419126) (w 0x7e40fa886f124e 0x224c1a088b303e6 0xe261c488928683 0xcd40698df102c9)) (q (w 0xfb43ea84a481a7 0xd04624892b1242 0x4e457044458712 0x1d431d809711aa) (w 0x14f46f58dc516fa 0x248449586091da2 0x2a5422283890682 0x32a222cf5d03e2)))) (q (q (q (w 0x248449586090dd6 0x111449983890682 0x11161c489b703e2 0x182406688a70039) (w 0xe240ea85f103e2 0xcbc4808f490176 0x11147a48251088a 0x3274437401d8712)) (q (w 0xe2400e884b040e 0x18241c440bb9126 0x6e4525425183e2 0x31c0e383db025e) (w 0x21bc05d8251146a 0x7c400e884b040e 0x761c488930682 0x34c7f683e50099))) (q (q (w 0x1a4c3048edf0aee 0xd040f889211256 0x7cc43781f51096 0x7445988930712) (w 0x42243ea8ebe803b 0x824437892104ea 0x7c418281f71166 0x844493820d1096)) (q (w 0x24ac449801d123e 0x1362c9860a803b 0x247a05dc1f102c9 0x6d47a489cf0696) (w 0x37c02680bb0222 0x13600e81f101b2 0x235448f812b0695 0x70c0da810d08e6))))) (q (q (q (q (w 0x59400e807303e2 0x3b7a063c0d103e2 0x248449580c721ee 0x336a063c01d03e2) (w 0x247c1a585e103e2 0x2b2405d81111e92 0x24ac02680c701ae 0x13600e81f11242)) (q (w 0x31e048809711a9 0x31c1a5847b123d 0x2b2402680cd021a 0x24ac49081f1003a) (w 0x3e401688d4819b 0x3340b240d180c2 0x418c1a540cd83e2 0x3847a4891f01a7))) (q (q (w 0x24ac01688d500e6 0x44406681f11242 0x7405d810d018e 0x1360f88163009a) (w 0x2ee08080ff0d81 0x4340da812b11a9 0x1cc0f88e5102ba 0x7143e040cd803a)) (q (w 0x4a446a40df8226 0x37c0ae80730266 0x7c44958921003a 0x37c448f80cd0696) (w 0x336026801d00f6 0x7c4490892b20c5 0xb9422940df803a 0xd2c5168e5081ff)))) (q (q (q (w 0x72206fc01d01be 0x3d246ef80d701a2 0x740f883db07c2 0x37c48f40d182a2) (w 0x346066804d01a2 0x36476f81ed0695 0x44c06689211256 0x740f880d102ba)) (q (w 0x37c06380d281bf 0x57408689211256 0x34e00e81f101a2 0x247c7a4865901ad) (w 0x34406686e501a6 0x1fc16940df83e2 0x37c46a806300c2 0x3d246ef80e101ae))) (q (q (w 0x34c48f83e11be2 0x5743728113021a 0x24ac02680cd01a2 0x13600e81f11242) (w 0x21f408680010395 0x247c1a5812f018e 0x740f88ddf0dd6 0x2354031807e819b)) (q (w 0x724089810d094a 0x740f889211256 0xd2c04f80cc80ff 0x1fc6ef80cd923e) (w 0x33203fc933003a 0x371408886490886 0x1fe499801d00fe 0x2354066c0f91e3d)))))) (q (q (q (q (q (w 0xec022807f00c2 0x13406080c50086 0x31c6c78ab880ff 0x1fc4e5891f0696) (w 0x31401d801d03e2 0x24844958ac9009a 0x2484564407f803a 0x336a060c92b003a)) (q (w 0x377c48f834b1b1e 0x10c01d801d03e2 0x316060807f009a 0x79c0a784051ca1) (w 0xec00e81f11b1e 0x346062807f009a 0xd2c48f815508ed 0x3140f880c101a2))) (q (q (w 0x72443280d3809a 0x37e0f880c5003a 0x280406e906b1e91 0x1fc06f8001107e) (w 0x3441a5891f03e2 0x24ac00e8d170182 0x34c490804d008a 0x1ec6f8815e80ff)) (q (w 0x247c00e81f100fe 0x34c06080d10696 0x55c7a4847280ff 0x34e00e81f10222) (w 0x1ec0678df108e5 0x247c069807f03a6 0x30406280d10696 0x13600e81f1009a)))) (q (q (q (w 0x307c1558e5102b5 0x11dc6ef85d71bb2 0x134425801d03e2 0xb9c6d385d680ff) (w 0x1fc6f8844703a6 0x134425801d03e2 0x131c10c86b880ff 0x134425807f123e)) (q (w 0x41142628a5680ff 0x131c10c89271b7e 0x7c4490892b123e 0x1fc026884b003a) (w 0x37147a38dd88183 0x80c459906b022a 0x740f88a49124e 0x2f440528e50818b))) (q (q (w 0x13143d688b302ba 0x7c4493854b0406 0x314279801d060a 0x24ac4918e451096) (w 0x1fc026801d1242 0x2aa446a40c58182 0x7c4067cbeb1b1e 0x249c10188b30e76)) (q (w 0x13442580c505fe 0x292a068c0c1003a 0x22cc0f880d38302 0x31417f89270406) (w 0x134425801d0182 0x278c432800081bf 0x34406f8e5103d2 0xbfc49382031166))))) (q (q (q (q (w 0x7c403f80c1018a 0x1fe026884b003a 0x7c4490892b0a0d 0x248c00e807f0226) (w 0x80c06788b28183 0x43449180c1124e 0x7c4026884b00fe 0x24ac36b404d803a)) (q (w 0x1274643407f9242 0x391c00040c18c12 0x248406086050b96 0x7c4182801d1256) (w 0x14a437580008183 0x18244998dbf0b96 0x248449580c10c0a 0x249a060c01d03e2))) (q (q (w 0x740f880c11356 0x286200ec04d10de 0x692026c2391c8e 0x15fc03380c18aa6) (w 0x229c062c4af0cfe 0x2067c9211256 0x36fc29485cb103a 0x182449589210c0a)) (q (w 0x181206fc22101a3 0xedc27840f99c8e 0x1c1419089088257 0x242c2b8892f0e12) (w 0x24844958c5106f2 0x55e3018515003a 0x212c50c891f1246 0x24ac453807f00ba)))) (q (q (q (w 0x20d439141b59242 0x14544ae41b98f6e 0x184c6e08a19126a 0x24ac0128dbf125a) (w 0x6d448e801d1242 0x96497807f1096 0x248a0e1c5cb0001 0x1ecc7774025804a)) (q (w 0x6d4490892b0386 0x194442f41c7804a 0x19ec4108dc10a7e 0x940e3804d0a5e) (w 0x248c06789211256 0x71e0e18604804b 0x8e448f81571095 0x33e03f80cf01a2))) (q (q (w 0x129c6488a070379 0x33c6df81c10366 0x22cc00e89211256 0x247c03f884b01be) (w 0x1f5c48080d10472 0x248c01281b5097e 0x1fe055913a804b 0x246443882e50ad9)) (q (w 0x62067c66b04e6 0x82443b40d1841a 0x407206fc94f1132 0x55e1358ee5064e) (w 0x3400986cf12d5 0xf6c1f080108367 0x23a41018018836b 0x143778304837b))))))))) (q (q (q (q (q (q (q (q (w 0x4c7148e168383 0x2cdc46d41f7800e 0xa94106ce9f145a 0x7c414986d912aa) (w 0x1d8c00e42118bbe 0xa4c10887370dde 0x8460f885df0382 0x2552128c2170ec9)) (q (w 0x94636c82511eda 0x1ce4103816b109d 0x944084889710e6 0x824450416b8422) (w 0x5ac22a86fb1102 0x84408480df04a2 0x453c45f416b8382 0x457c10786f68423))) (q (q (w 0x9ce2ba83d4841f 0x20c41ad80fb10f9 0x117c5e688c881f7 0x2122152c92b0802) (w 0x3ec169c19d10da 0x117c3e982a485cb 0xb4c2d542a585ca 0x100422f80fb054a)) (q (w 0x204c31782ba854b 0x1d6446d42a5854a 0x23a410c88da85a7 0xfc0ad42e58032) (w 0x30f41c5826e807f 0xc161968327169a 0xcb65408b7f12c1 0x187430d8d85130d)))) (q (q (q (w 0xd2e0a1894a8683 0xde654685cb1521 0x2541c4c6cf11d1 0x19046fe43d5943e) (w 0x244c6c28279118e 0x97c46586111c4a 0x19453b85151562 0x22dc188802d0fca)) (q (w 0x1e742808845000a 0xafa12fc08501fa 0x100401080e70b9e 0x19fc53b851504be) (w 0x211400288b70432 0x3f401687e500ca 0x122406240e78682 0x6940ba40c58682))) (q (q (w 0x215a10cc3410912 0x232a12fc3b70e12 0x97c3758cb916e6 0x145429881fd14c6) (w 0x15bc5b488c70c06 0x22dc10c85530ae2 0x1b8a10cc135000a 0x1bac465825f982e)) (q (w 0xeb2202c5530ae2 0x2e61a080b91406 0x11161a08a0102e9 0x140447884e91195) (w 0x1be40ba8b010986 0x2314475844513ee 0x19403484a50ac2 0x22dc26a84d900d6))))) (q (q (q (q (w 0x1410c8293117e 0x101405c88c7026a 0x15f407e85950fca 0x2dea222c3410912) (w 0x111410c88bf01ce 0x254500850c81cf 0x101422280e70433 0x12242ca857d0fca)) (q (w 0x147a073c34101fa 0xc0a202c5950912 0x95c1328a39069a 0x122434180a71a82) (w 0x11162ca800501fa 0x44ac58e8ce90571 0x2c4c07a877f04f2 0x5d4149851503b6))) (q (q (w 0x4d408e8021018a 0x111428088ad010a 0xeb40738405000a 0x348a062c3410912) (w 0x19fc0ba844117a6 0x3d658982790682 0xd040f88507143d 0x31403087a501ea)) (q (w 0x111428080b1115a 0x14244811d075a 0x21407384050b2a 0x1de444b40c58682) (w 0x154a07ac95312aa 0x31458982790dc6 0x39c3328501023a 0x72c01443ad810a)))) (q (q (q (w 0x2042fd444183e2 0x72c07a8e1d0622 0x2e6428582490a2a 0x276c45687e70cf6) (w 0x140422081db075a 0x474332806100b2 0x39c2028135000a 0x15bc2b98551010a)) (q (w 0xc345844081818a 0x318c73e83b7018b 0x236c05881fd088a 0x2140408d4104ae) (w 0x1407e8489023a 0x39c20281350b2a 0x5f44b9408196f6 0x2154426850901eb))) (q (q (w 0x7f41c181788623 0x305c3ff4383943e 0x24dc01089070dc6 0x213c4a980890f1e) (w 0x29fc26c84cb0a9a 0x39c09a80050706 0x2042ca848901fa 0x1b8c5e987768113)) (q (w 0x842b38aee875b 0x9e484983a90622 0x29fc26c8089075a 0xe0c265854d0912) (w 0x20433f8511000a 0x3f40738595026a 0x3d44f34089823a 0x383c0358b0081eb)))))) (q (q (q (q (q (w 0x3f42ca867f0912 0x22604080890a02 0x318c1db80c50605 0x350412b88db0162) (w 0xe0c044808500ca 0x3f4244811d0cfe 0x4d42ca80e7000a 0x122453f40818102)) (q (w 0x182414940898b2a 0xeb428840c583e2 0x2541d484890cfe 0x532044c0890102) (w 0x154c308857104be 0x12242888a010a66 0x19fc1a08081012a 0x12242ca808918c6))) (q (q (w 0x1a40e5408181fa 0xd0410c408980be 0x72e117875681cf 0x24da040c57d0101) (w 0x24fa10cc32d1502 0x1f92117c5fb0746 0x1bbc49a425f837a 0xcb6377801c8623)) (q (w 0x18441c1cd411c49 0x19944f843ad8802 0x18442be8081075a 0x13641c143ad8802) (w 0xe0e2008611075a 0x35041838bd30cf9 0x122433f857d00ce 0x287c20b82be875b)))) (q (q (q (w 0x1aec0288d3511e2 0x1a42618d850d6a 0x22fc5bd867d00d6 0x280429285150cfe) (w 0xafe1a084890aa6 0x189c151870b00a1 0x106420a428f851e 0x3bf4466913516e2)) (q (w 0x203c0288795106a 0x129434684f509e6 0xa3c31e8bd30c82 0x3f7c35a86bb0d62) (w 0x1e7403185011aea 0x51415f808500c2 0x280446383ad000e 0xe0c07e85530a4a))) (q (q (w 0x22fc46280811166 0x19fc2be80670a2a 0x20477583410912 0x249407a891c851f) (w 0x29c0748a468547 0x1fe43088d750c72 0xa8e37782a281d3 0x53400890170e11)) (q (w 0x35d433f8281091a 0x291a0a6c3410066 0x534151808f065e 0x1ac03481cb1aea) (w 0x2c8c04a85130996 0x51433f88fd01d2 0x153408e87f90066 0x3f4483828f0102))))) (q (q (q (q (w 0x15bc2b9849f0c22 0xce1c1857d0f4a 0x2260f88089011d 0xce30880331c49) (w 0x3614074c6bb082d 0x144c3bb806b0986 0x122433f8067097e 0x18c0748d74829b)) (q (w 0x53425f8007014e 0x29c0308bb8814f 0x2042be80330cfe 0x44ec1d190b4814f) (w 0x12942f284c311e2 0x16c433f806709e6 0xd0424485530a9a 0x1404265866481d3))) (q (q (w 0x1e0c3ed85090b32 0x53611787f10fce 0xa6c18c84230e9d 0x328c5bc8b71010e) (w 0x3e4c3c18b1d106a 0xfdc3f887eb0fd2 0x266c85a85fb19fe 0x26644c98855127a)) (q (w 0x5344b388e5132a 0x19fc03385151402 0x12242a980b90a9a 0xc8c18d40878682) (w 0x1c2400886ad0d62 0x3fa41f286c911ea 0x268472f8db312a6 0x19c1fb8a011642)))) (q (q (q (w 0x24f44cd90b50cfe 0x154c05c89991326 0x51407480870912 0xcc05380fd000e) (w 0x2042be8383051e 0x212a033c341023a 0x23ec18a83ff073a 0xe74621414d8d1a)) (q (w 0x19040a6892f1382 0x21417e82790572 0x1994280817d16f6 0x132c5358b1d150a) (w 0x279c07a877b0efe 0x16dc1fb894c829b 0x39a117c93f2276 0x8bc07a814d0996))) (q (q (w 0x154c05c854d00ce 0x29c07480870912 0x15f41c1828f0066 0x5d2033c11d0102) (w 0x19e24480670a2a 0x135402f87270949 0x2f9a043c09501ce 0x21a04ac1c902a2)) (q (w 0x35d2043c3411402 0x1c2435686b11546 0x287c376845d07ca 0x19c0f8801d010e) (w 0x3f42448007028a 0xcc2a9857d0102 0xce0198553075a 0x1442033c489060d))))))) (q (q (q (q (q (q (w 0x1a0c03384cf155a 0xd04019857d0912 0x6942d0850c80cf 0x29e1a084890aa2) (w 0x2e6286882909bd 0x2e429184df16f5 0x243c05840a7814e 0x19c053802d028a)) (q (w 0xcc2be808101fa 0x694453855280cf 0x12240ba83410912 0x5d2053c0330102) (w 0x54c30240b18912 0x15442a9856f0ace 0x122405380b1034a 0x19c00381450066))) (q (q (w 0xce1a080fd0102 0x18443a280a30e29 0x4fc20585511c1e 0x1a0c24481a501fa) (w 0x154c1a08033015e 0x19e1a08489034a 0x2061a084890181 0xcc09f86111ae9)) (q (w 0x504058808100ce 0x50401940678066 0x169c28e8ab68103 0x28e6c28d750986) (w 0x29e5bc87ed20ad 0x2be2a884d90759 0x144426f85250145 0x12240f181df1412)))) (q (q (q (w 0x4fc040806701fa 0x15f43d286b50e86 0x29fa058c3410066 0x12243a180b11842) (w 0x2bc019857d027e 0x30f405140b198da 0x184403488a702ea 0x127c2b8855309be)) (q (w 0x3f424480af0162 0xcc09f808100ce 0x144c0168e1680cf 0x29412d40818102) (w 0x19fc0408513005a 0x19c2be8b9701fa 0x1484053402d8066 0x19e11880948067))) (q (q (w 0x1b02040c0a50f3d 0x53c08886e91162 0x2560e781c90aee 0x592051c02d18a1) (w 0x8c439840a78e62 0x14003814502aa 0x2c61a08ce2815f 0x2f9a05cc5610001)) (q (w 0x55405780c18162 0x2be0028007028a 0x2bc0b28b9d0369 0x1400381450462) (w 0x18440fb40af8682 0x8c45da40e78682 0x17c69a809481d3 0x1c6c43d882b0d2e))))) (q (q (q (q (w 0x8c4002845f0802 0x17e02f8066812b 0x7142d6874301cd 0xb24036406780f2) (w 0xdac347805f00ce 0xca41568113012a 0x54423981110022 0x17e1a080050462)) (q (w 0x19e0028d35114d 0x25603c91c5039d 0xe425284ab0991 0x40e7860500f2) (w 0xca405b805f00ce 0x3a4008823b055a 0x28c118801308e6 0x44c088814f02a2))) (q (q (w 0x140038145015e 0x3fa454b405f8682 0x17c05180b1000a 0x6dc0da80a680bf) (w 0xd0411884470162 0x1e61a086d680cf 0x5441f284510345 0x19c0c5818d0462)) (q (w 0x1c0a280a300be 0x17c0338be7000a 0x17e0028007028a 0x19e11883e114bd) (w 0x19c06081150369 0x1c0a2823100be 0x99a003c341000a 0x129202fc133201e)))) (q (q (q (w 0xd042e840678682 0x2be1a081a4814f 0x31e205bc3410a69 0xd0400a40c18682) (w 0x461a08010802b 0x1f72005c3410015 0xd0465340e78682 0x3d61a08d1681d3)) (q (w 0x3b7a07ec3410961 0xd0453841158682 0x5361a08e6e828b 0x3f2a0a7c3411f5d) (w 0xd0480141518682 0x5561a08b9e82a7 0xf220bac3411775 0xd0446441a38682))) (q (q (w 0x77e1a08b7c834b 0x14e20f1c3411b7d 0xd041f941f78682 0x8ee1a084b4845f) (w 0xb82140c3410df5 0xd04050428f8682 0xa6e1a087c68143 0x221a151c341115d)) (q (w 0xd0488442ad8682 0xafe1a08a008573 0x29ea164c341211d 0xd044eb42e18682) (w 0xc1e1a0830e85fb 0x17aa187c34106e5 0xd04137431b8682 0xc8e1a0833084df)))))) (q (q (q (q (q (w 0x181a194c3410a75 0xd0430943318682 0x9d61a0827486d7 0x1a4a04dc3410135) (w 0xd041a943738682 0xe0e1a0863686a7 0x1b8202ec34100b9 0xd04065439d8682)) (q (w 0xe8e1a0896c8197 0x1a7a1bfc34106fd 0xd0423043ad8682 0x1361a0804c8793) (w 0x6d207cc34101f1 0xd0418241b58682 0x11ec2a3814c860b 0x1bbc2e7414d952a))) (q (q (w 0x28e0518e368683 0x54414843f39306 0xef20a8c271079a 0xef63958ee50b1e) (w 0x258a0a6ca9f0299 0x47443e43ff8146 0x10563878aa2880b 0x21f2211c5cd01d1)) (q (w 0x12ac03344418282 0x11462f78bd4888b 0x236a229c611097d 0xfda230ca9d145a) (w 0xb5c230448d8002 0xa0e141800a88c3 0x251a0ecc9e903b1 0x25c0f7449d8186)))) (q (q (q (w 0x12ae03c81fc894b 0x1d8a087c555021d 0x1f640eb44af843a 0x213c0fd88b68963) (w 0x21da0fec1fd10e6 0x6ca25ac8b90cce 0xb5c75a44c3802e 0x4dc0bf800f0012)) (q (w 0x26b403c886282ff 0x233462681ff03f6 0x82444744c792fe 0x76c85081d68993) (w 0x54414141db87fe 0x1594157815e82a3 0x1402141c10d0466 0x41c49744cf9542))) (q (q (w 0x2f3448a84dc89ab 0x1bbc22f855f0e36 0x336066800f09aa 0x24ba26ac1290b05) (w 0x49c71b44d9870e 0x5cc1a7848089bb 0x127455087f103ca 0x271c05a85fb0186)) (q (w 0x269c4528a0d09ba 0x1cb40f8822303de 0xf4426c8b0b14a2 0x3344cd800f0012) (w 0x40465d4127824e 0xa244af4127824e 0xa761db829c869f 0x38da1e8c1f11d3d))))) (q (q (q (q (w 0xa2413e44818272 0x4dc1fa817f069e 0x12762408387125e 0x266c4d38cab0ee9) (w 0x2d451344dd914a 0x242c181010362 0xfd40f28481001e 0x144ad820902e6)) (q (w 0x4dc4cd8885114a 0x12060668127093a 0x12041158f1f1615 0x8243c887df09ba) (w 0x1409b895b03ca 0x5cc1fa8127110a 0x3344cd849d114a 0x27c4c540cd89b2))) (q (q (w 0xedc13c8b27115a 0x147ed8d53005e 0x7c40428387125e 0x102c71081ef0a02) (w 0x251c0c880090272 0x4a44cf40cd819a 0x796051898a824f 0x412240c70f0c89)) (q (w 0xffc3a8449d8aba 0x13761ff875289b3 0x1f1226fc3ff0b85 0xffc3e444f187fe) (w 0x14261ff87ca8a0f 0x15aa285c3ff0e8d 0xffc40d450d87fe 0x144e1ff904e8a23)))) (q (q (q (w 0x14a076c3ff01d9 0xffc027405387fe 0x8e1ff8022809f 0x1d3228ec3ff1059) (w 0xffc272451f87fe 0x6e1ff801a89cb 0x6ba291c3ff1599 0xffc0bd41af87fe)) (q (w 0xffe09f8b6682f7 0x1c02292c1d514b9 0x12fc498452983aa 0x1e00780068a5f) (w 0x84203fc39300fd 0x17c417c42118a4a 0x149600286d085f3 0x1bf2226c70f0899))) (q (q (w 0x1423044098812 0x14ce002884088c3 0x27921e4c3c90c09 0x1a0c2484535800a) (w 0x9ce38882728923 0x1c32192c00f0649 0x53422c4539879a 0x5361978ef9152a)) (q (w 0x116622f84010b55 0xcd447f82fd21b5 0xec03e80d70676 0x80c102886312c2) (w 0x23340f889ad1e76 0x29bc54780671756 0x222c41f81f112fe 0x29ba29dc99f098e)))))))) (q (q (q (q (q (q (w 0x14ee29d899f0cb2 0xc422a3c1f11755 0x81429d8961000a 0xc464668547135a) (w 0x3dc03384ad14dd 0x29ba07bc97f0226 0x574033802b0c1e 0x161c2c180f70a92)) (q (w 0x25fc18881f11e76 0x3dc0aa82fe81ef 0x1e44d640f783e2 0x3dc4b0879b040a) (w 0x25fc263888b119a 0x15942b0858081ef 0x78c2ec84c5097a 0x26b450c82ff0b96))) (q (q (w 0x80410188ab12c2 0x222c07b886303ea 0x7c44bf853b098e 0x7c40f640f7919a) (w 0xfe402b83fa82ab 0x7d637a801880af 0x2582101c1f11529 0x95a102c8cd040a)) (q (w 0x1bbc46a42ffa01e 0xde61bc8b488623 0xfc654885d507e1 0x2b2a1fccf951171) (w 0x5c17f44c58272 0x30f20b8c1711d56 0x38321c5cb4d0716 0x2140ec40bf817e)))) (q (q (q (w 0x414415c83b71602 0x4861448121061a 0x1402263c33f0c95 0x14196453b99e2) (w 0x4cc01d86e48a8f 0x3ec032825a8a97 0x2f4456184950b5e 0x100422f8005030a)) (q (w 0x7fc028455f95ce 0x2d6a2b3c005003a 0x3cc22b5c0190b0a 0x3e1a2b6c78718b6) (w 0x1e1c8a7856d22de 0x7fc2f881f10adb 0x3eb46ba45718ace 0x23d41978335000a))) (q (q (w 0xbac0dd8b328aeb 0x15d46f48f5d0906 0x14944cb86ef0902 0x1df40f5802d0272) (w 0xb61fa809f166e 0x40a474f80810ad5 0x24e444a408183e2 0x2cdc01681eb09a2)) (q (w 0x7c42b88081013e 0x82c10a8005003a 0x316c803402d8ace 0x7c44cb802d0b16) (w 0x206016917f0ace 0x7c40f68f730b09 0x85404088528377 0x7fc2b3856d005a))))) (q (q (q (q (w 0xc5a016c5f103e2 0x1e1c1b3914f03e2 0x316c2f8802d229e 0x20bc8a785f10f0e) (w 0x2060168005003a 0x7fe2f884072051 0x7d422380610649 0x3a7c25186591ffe)) (q (w 0x162c0f882950376 0x144016808103fe 0x1400e808103aa 0x20674f8632805b) (w 0x38847498ba711d1 0xfca0ddcb3707ea 0x233c78f41f5805a 0x7fe0ea863b034e))) (q (q (w 0x96c105c6ef01f5 0x85600e81f115ce 0x26dc37781c318fd 0x1400e821503fe) (w 0x7fe0f88b3703ea 0x27c10ac00118fd 0x4e412d820b0dde 0x740ff8b6703d6)) (q (w 0x7c459b81f5000a 0x2d9c5a4861883ff 0xa560cc87191cd2 0x1bbc175c0010c09) (w 0xbfc14a89b706cf 0x7c40ff8b371c42 0x7fe0fa8005003a 0xfd663f86ef0001)))) (q (q (q (w 0x7c40ff8083136e 0x7fe0fa8005003a 0x1a43778b7b0429 0x1400e8061032e) (w 0x4c463f406983ea 0x7ac03280a503ea 0x7437781f100d2 0x20740f14069800a)) (q (w 0x81c45240a58b96 0x28c44d440790ba 0x32c0928aee8903 0x81c0f88c7f0c12) (w 0x7fc0fa86850902 0x120e051802d089e 0x18ec05a8c7507fd 0x28c24184070652))) (q (q (w 0x7d4016844f03e2 0x101e03481ff05e6 0x101c42882071131 0x101e0ff802d089e) (w 0x4942c086eb01dd 0x172c05b80b9097a 0x18242ec81e30386 0x3a7c807804d1432)) (q (w 0x7d40f88069080e 0x1bb400e406983fe 0xbfc14a40ef800a 0x4c214ac19907fe) (w 0x28c03180650a66 0x6640f58605052a 0x81c43042959c42 0x12dc2a242ff9152)))))) (q (q (q (q (q (w 0x182404d839d1d9a 0x113c17f8c7f1892 0x1a414a81ff005a 0x26e07781f103ea) (w 0x2d40318ec10649 0x10d43c9804d08ee 0x7c404d8dd10306 0x1a40ff82f303ea)) (q (w 0x2940e14069a01e 0x13463f809b8c12 0x3be25b8124814b 0x3bc0ffc6eb05fd) (w 0x403c05280cb02d6 0x7c4304802d089e 0x29605181f518fe 0xa0459982df1cd9))) (q (q (w 0x3be4197809d00f2 0x102c80780a50ec2 0x7c40fa80690a02 0x22e40fd885080d3) (w 0x7c462d8822814b 0xf8c51440ef805a 0x3bc01681f108f6 0x7d6807807881df)) (q (w 0x2b1403c40ef81de 0xc5c51441fb800a 0xcec19a81fb204e 0x1a401681f101de) (w 0x18141f6842481df 0x3d5437780ca83f7 0x7444c86050c12 0x7c40fd81f3000a)))) (q (q (q (w 0xb422780ef0422 0x7c404d40ef80d2 0xb422780a5009a 0x1a40778787054e) (w 0x1a407787870c0a 0x20740e1402d83e2 0x1824026806983c6 0x13680786050b96)) (q (w 0x182430280a30195 0x1343d785470137 0x1bbc1c1404d83e2 0x740f8802d009a) (w 0x1c132404d800a 0x376c01640a58266 0x111c47f40ef83e2 0x447401641c38886))) (q (q (w 0x53412789b083e7 0x2d2c36386710e86 0x1f6c3ae883306a2 0x3eb423888190fc2) (w 0xf2a0a6c94302fa 0xb40f881f3088e 0x14105801c83e7 0x444c5f341fb9f5a)) (q (w 0x82e0f98335005a 0x1b1c4d882bd0ed5 0x151c0a6854d0d86 0x7ec473817d0b6e) (w 0x70c4a18fad204e 0x110c79583231b4a 0x82c20c84350896 0x7cc19783350a02))))) (q (q (q (q (w 0x1400e81f101de 0x7e481340ef809a 0x160a0a6c6f71cea 0x14208dc11b1236) (w 0xb4002801d07ca 0x70c0f883a68387 0x7c46068e7483e7 0x26920e1c1c303e6)) (q (w 0x34ac51441f38d22 0x7c4016804d066a 0x7ec89e814c83f7 0x536077804d005a) (w 0x16c459084cb1185 0x7cc2368b59100a 0x7ce79d89a7113e 0x3bc0a681f90901))) (q (q (w 0xf6c672414d8386 0x5320e1c02d029a 0x1c2485d41fb8406 0x5341ed8005071e) (w 0x11dc07781f9005a 0x7c4016814d07b6 0x15643848a2883f3 0x70601683db0382)) (q (w 0x3cec21386ef03e5 0x227c49f816d0382 0x534002801d03f2 0x140402680ef0386) (w 0x1afa077c1fb065e 0x1400e80510dde 0x3b140a680ef005a 0xb40f8814d07b6)))) (w 0xb40268aaf01df 0x29b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(1,36271648783038509220282407),(2,1581239),(3,869281600038428811),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,170157800778035604002375252347094693044241),(14,12214255649),(16,12550856818),(17,8782530966035846037480816169443342),(18,123707273224246),(20,864778000343892001),(22,12953255969),(23,842273746303631424),(24,123707944271896),(25,309519165923789312967666040849),(26,896319142465953906),(27,1139534413333717165),(28,1080987069898670224),(31,55616823422429918951276679),(32,7416311777694326096007),(35,19647221536763092773609498),(38,123708011429921),(39,309515236545769524621889232925),(40,16643448862),(41,2535581007247792759326507889188896),(42,309521583996838996413585424416),(43,1414163272303001611),(46,1013431425213636723),(47,779206858309255306),(51,116561924391106),(52,68010231796103102256922781),(55,14056981969858187427872),(56,788217349924118560),(58,58337164829529960352981131),(59,1121499123834839191),(60,123708078530705),(63,136355616604215),(64,8264862008383970091104),(65,986376289995858059),(67,524949145873950733104911097995),(68,554663636010172039685301428257),(71,1008911880251736097),(74,507612241893141447603477659787),(76,136905372598448),(77,123708078555250),(80,8080516178031825715357),(81,207),(82,480379072149235104495424430226),(83,1139532216458084546),(85,16173719607),(86,1116995523670302840),(87,1013426478418354370),(88,869298643206905995),(89,927828394523099279),(91,1085491219483205826),(92,8154442781860782784658),(93,1126034057664290930),(94,1008923428546789520),(95,100617462079638),(96,1135044011470069968),(97,1080966727188471920),(98,936854286213775393),(99,6715330995445109481526),(100,517286689366230118061172669833153459150879),(101,8302030243599738224754),(102,131952066846832),(103,626472924403076050413944152178),(104,44131105699797613446176797),(105,720663362091032715),(106,8301904116411758010391),(111,878307490923741217),(113,1126036810335993970),(114,309514329630138465305336471574),(115,1135044011470069875),(116,626473226929687867000272519362),(118,36573953939340721308172335),(119,106113476468769),(122,995415927595483293),(123,9297870664363372675105),(124,1013423728632266909),(125,1017933924792713330),(126,9335038905077571535002),(127,9298023808194401697969),(130,7748434236364347834515),(131,14698340499),(132,864778000343957537),(133,124258102993071),(135,7859114700806605160595),(138,1013426478418247825),(141,5903660749251633365128),(144,30908263028668677867834318294935134234),(146,616566683415326498249984049267),(147,10268860530),(149,13577925096685221388336),(152,995408780903792754),(162,8302030249097497796802),(163,37222603098597378193688949778312970376),(164,1135044011469906035),(166,106115020079137),(167,842273747646120104),(168,1121499123834781831),(169,98967590625448),(170,87421241901089),(171,9187564045975093166253),(172,1134992875118633051),(176,1071980968410489001),(180,139104932995285),(181,1139532211961094177),(184,6752310067930112245898),(186,9224358436237267411098),(188,15100739608),(189,16617317561419300461217300369379508230),(191,7600882812768327278739),(201,8080538682834816122944),(205,9335038892432046801043),(207,619036518643388704525888225426),(209,9334894775043940892811),(210,120410751991922),(212,5111711971772808855189187672096916),(214,136905372336242),(215,14315123814493904920648),(216,453138950417373309717425946650),(217,8265019652512937033761),(218,869296444452053131),(220,1445724207648178236),(221,8264983606123799126112),(222,67705232996282978609143839),(223,343044507239979073989135416893476788502544),(227,1013423176594727026),(229,66496713050082214595928203),(236,19647110820264355939172366),(237,1002817873374779577945752330262),(238,12282282131),(239,1013431426891710658),(241,1013431425616593053),(242,1966192),(250,15100780689),(251,1085484072456175761),(254,864778000075456545),(255,9150287701274362388505),(258,9298023791147810037793),(262,7084270387666558787648),(263,54408008319310177917214753),(266,8302016731150715969650),(268,1135012671697158205),(279,123707340300433),(285,619035912999752160809158164636),(290,136905372598445),(294,166029410197518),(296,1008911880117485601),(297,23757471843),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(302,13578425000094364835885),(303,67705675727151245697269793),(304,12281446446),(305,14905419600110310195234),(306,873791246241448070),(307,873793445264703622),(308,873797843311214726),(310,1080969475833340048),(311,1121528810447405224),(313,76472638710391065552306209),(314,1013430325701976209),(315,7464223873909382364845528995692578),(317,87421443252366),(318,837770147146154099),(320,1139534413803282577),(321,8301796027828255506579),(325,10671513714),(327,1013416579457851537),(328,1121499123901980838),(329,1008911880251703329),(331,50180385222982426264936842372453842978),(332,75566239389997535134605482),(333,9334894775043940933771),(334,55918980662457585532928014),(335,1072111387911702669827462397966),(337,71938059978600197192482973),(338,120408737988662),(342,9335065925025665376409),(344,9150666055327558344870),(345,128102769434758),(347,8781487945385206186150),(348,98967926169768),(349,15973703794),(351,954878033860771985),(353,136905574080722),(356,75564763632450092364177547),(357,137455329632370),(358,981871590654828571),(360,10551947467966604615705),(361,58034195383254618657792033),(362,1135020366264541245),(363,824246153520504977),(364,9335174029558261620850),(365,4543737650481146651058823999266847),(366,76171514199743421360849076),(368,98967590600871),(369,1121502422638174368),(370,67706930105748257946779681),(373,1013429776751526002),(375,66497856761726133561598091),(376,279805884528870633537433624608),(378,4462655047742924050855373231497355),(379,11142342363015744405542),(380,83569393803297),(382,869296444452053127),(386,136905372344495),(387,954875284209197191),(391,9335173996571838972018),(392,819735405792378995),(397,75567051150331116133040242),(398,842273747377504403),(401,869298643206906003),(404,1085491219952844960),(406,12214755361),(408,9335065917876558078097),(412,7708211984171665776226566818062434),(414,1121528811319795872),(416,16980492343),(418,9150593972440189042721),(420,1080969475564880016),(421,837770147750010995),(423,824254949747744882),(425,121510732996722),(426,11289920813158069854226),(427,15101296673),(428,101167352160403),(429,124259512238194),(431,2973983),(432,8265006121920630620221),(433,102816619585650),(434,100617327632498),(435,1013429776751525943),(436,837769598330101906),(437,1139547610023477362),(438,837768498751094899),(439,16644686017),(440,16174768242),(441,8301908619468207169650),(444,9224385467180545163422),(445,58639802117304089165480050),(446,788217356233130129),(447,1085468677548400754),(450,101167352111155),(451,10671513655),(452,67706930159792552986853409),(453,16712081589),(456,510089330454341530720602865678),(461,1008919579114848289),(464,19647073926784454924361742),(465,8302030249097497690226),(469,123709286916241),(470,1121528812326420594),(473,8597025012095827361942),(477,13356577748427033296938),(478,76171514199767610885062830),(480,7785363769252576936051),(484,1085491218274844829),(487,7637740263871517638790),(488,87421711704097),(489,986386186137419890),(490,554659706595276793534137548833),(499,136905573605529),(502,123708548587665),(503,1080984870673580113),(504,9335178521613486735518),(505,1835104),(506,8302016731150715969591),(507,139104932823154),(508,13087727646),(512,14698569842),(514,14697775127),(516,7084391982655930638369),(517,12550791327),(520,9224218816401005461676),(522,16979976306),(529,5132068675008003001967580922052802),(544,120408805466226),(546,116561924382914),(550,1139531664151781490),(552,5111786257847790164174259002900636),(553,16846184635),(554,702645114417717281),(555,16980516978),(556,120960977158258),(558,9150593953747551846433),(559,16846119026),(560,824246153520488512),(564,940939013525403961419945697309),(565,788217356501565579),(567,1013412731167154326),(574,41875550120942832367278529289457623072),(575,896368328807712184897381171210),(576,1277980),(582,1139547609553813618),(583,2434178864865653355518960026845218),(584,62569069307998211073687698),(585,842273745968218226),(586,9224245841297908424861),(587,68008977151764571309482017),(590,6567734528705788272754),(592,86446239720617418101612566),(593,136902151053472),(594,716157013214765191),(596,97318390079534),(597,68009235401678553371648033),(599,100615985537169),(600,18136064199188913963876374),(602,878307491057958945),(605,279801350429790208583092281358),(607,16845856882),(609,1008913531800895521),(610,14698143891),(611,132505111175313),(612,11806208973589243469849),(614,7158165463546794860682),(615,100617260548142),(617,619045284278017206660703117426),(618,14094114963),(620,1823976541990764550),(621,119860794867915),(622,1841990940500246534),(623,307039356319764441765379637276),(625,986401580642394259),(626,2292159902540046377447467346436130),(628,36574175444396339576037408),(629,9224362949183347998834),(631,981897980947972123),(632,1787984033285242952),(637,160950341171361675045633237014),(640,1425454),(641,136905372573872),(642,14508844018487257410519054),(643,1824012830304206920),(644,1837523629186318408),(645,1751918947952836614),(646,63140865398124028221031242144504447048),(647,139104932528309),(648,36272091640008665385730100),(649,14942425704640249831496),(652,1121496924475957398),(654,15052993577442018426905),(655,36271464338120168576712728),(657,1072086299564918101250582765585),(658,869296994677686418),(659,1013393482733314071),(660,981886983817388059),(661,1080977173151883311),(662,14295687315),(663,869297544567668850),(666,74960558977053760920043654),(668,136904768413877),(669,101167352119342),(671,1121528814340014249),(673,8892402627795620307104),(676,7416298266895443984529),(677,815239503753126023),(679,113253657468971),(681,14295916658),(683,120410819158130),(686,14161174642),(687,66195846829884246305513586),(688,981901281160478835),(689,864778549764112448),(690,720662262310920328),(700,1121528813467312242),(718,76473745587108477205397618),(719,1126024165750882418),(721,13614206068893428342816),(722,138554639917225),(724,824246703410520199),(743,16980492402),(745,124258706964527),(749,120410550640754),(753,75264487577456443579949209),(755,71333560175304735051579531),(756,1135030266232520860),(761,990912325082046578),(762,1139542660073562226),(763,1008911879848984609),(767,824246703410528401),(768,37782879758955350617096239),(775,14295441555),(776,1859699),(783,132503030833198),(784,1139547610090717298),(789,986388934379659398),(792,67706930258886040453578785),(794,132506251886616),(801,14027399318),(809,1022437525694963826),(810,86745039536134485736423450),(811,9335174027361251868786),(812,1171591),(813,76171551124775457265172594),(814,106113543643278),(815,309512515282083773737479692314),(822,11585037196439035723823),(824,1126034062429274226),(825,138554573168812),(827,102815008792729),(835,111234162421339913628229664),(842,9224385467181216030859),(844,9335043413625672417484),(845,716158662482206859),(846,1085495067303846033),(850,16712081603),(851,864778000343646241),(853,138005152817266),(855,124806851911818),(856,134705409843314),(857,134704335839346),(859,138003944464498),(862,13825917043),(863,136901345615986),(866,114857251103380091947417665),(873,139104933027954),(874,136905641074802),(876,1008911879848075288),(877,7158178972145177116786),(879,9335178538109181067445),(883,6752292045284460085382),(891,810742502202245148),(899,1121523863517569138),(903,16980598898),(906,1135045109437907059),(907,1135039058096791582),(909,120410080493682),(914,94905288935630121780789279),(916,1126032405174902827),(917,9298280541963148509358),(918,824246153520562329),(919,792357796324364807038459904032),(920,869295894494969993),(921,139104932995265),(922,1135044011469987955),(932,1121528810648805490),(933,3579078226246335963158),(938,15089887040847405711394),(941,824251651280019601),(942,3547451),(943,136904768413849),(947,1008911880117420065),(950,1135044010866016371),(951,1139547611097563361),(952,96721223730091791860858912),(953,2398346975798534291481),(960,76171551124775459412918386),(961,3547423),(962,120407194837145),(964,128103306305670),(965,139104932995241),(966,15973703867),(971,842273746773524594),(972,123709756645490),(976,1013397337870090382),(978,119860996128883),(980,3383611),(981,309519165923712734181814820878),(982,1135030266232520905),(984,136905372377202),(985,136905372639346),(990,3547457),(991,3219811),(993,215512333041718),(1000,837770146676269171),(1001,1126024166489366642),(1005,3383643),(1010,711649014735487006),(1015,14631379059),(1017,34155991687204313848209440),(1019,16980074671),(1020,13288923274),(1021,1121502422637977753),(1024,3383659),(1025,4462655056206179551408873255616652),(1028,1080944184179867760),(1029,702641815480746012),(1032,115462009725075),(1033,14698463346),(1034,1126020867820241035),(1039,12282126450),(1042,136901681406105),(1043,136901480063090),(1050,3416445),(1051,6863013045421294633075),(1052,56826413324833400894414988),(1053,136905372393641),(1055,14295416946),(1057,2048046),(1059,111225787599529898595065903),(1068,86446239720617418101612558),(1069,1135044010866090099),(1071,9187523489386238115992),(1076,1139547610090455154),(1077,76171477238698530483658866),(1078,14697947250),(1080,1139547610761625714),(1082,1139547610493157490),(1086,14698070130),(1087,1139547609687883890),(1089,16644685939),(1092,8781668094868395991155),(1094,842273746303672434),(1102,12282388627),(1107,16644489331),(1110,1080969473349263407),(1118,100617193595030),(1120,990912328840626290),(1121,120960977551474),(1127,85222285762590),(1128,1126007121710071922),(1129,127556637737075),(1132,837749804301860922),(1133,864771402066083904),(1134,9224214307853307166858),(1135,1126015917870137491),(1137,113259496685702),(1140,1008886590141939808),(1141,842273747041992818),(1142,34156139261156903793066016),(1143,87421308977176),(1144,139104932921458),(1146,136902151151730),(1147,1135041810433212531),(1148,2048241),(1153,14698274930),(1154,75564763627946491797192819),(1155,1103501769634365555),(1158,136901480063142),(1160,1130540411238703316),(1163,9224493557421100908658),(1164,1139547609687761010),(1165,7859263322892843270280),(1172,9224358438433203503218),(1186,927844338112880774),(1188,16175030386),(1195,100615918420001),(1196,7674566194725924208775),(1204,86445796998759649072373782),(1207,927847086824071227),(1208,132506319249577),(1210,16711704688),(1212,594279228978066643760893263987),(1213,12550791282),(1214,13826007155),(1222,623994323392626708839584358430),(1227,1121502421430042769),(1230,8855419042361449373723),(1233,716152614362857526),(1240,98967590600810),(1242,986401580642582675),(1245,10067452039),(1247,19647258389713345988214801),(1251,1080987069696835665),(1252,111230473644509812654211102),(1256,13577312604387119996975),(1257,136905372745894),(1260,127558516924591),(1261,3383583),(1262,309512515282083774287235506198),(1263,1080950780377014302),(1264,309519165923766780676683456544),(1265,986375740105891990),(1267,10551947470165694996502),(1269,8264979067335235330075),(1270,3383599),(1271,12986944725439260139551),(1285,11806425149669892284448),(1287,2482463),(1289,87971601735822),(1290,13893034143),(1291,121510733373638),(1292,123709823656093),(1293,10551947470165694996494),(1295,1008911880251637793),(1299,100615985512590),(1301,1135043461982617785),(1302,87421711687819),(1303,309519165923789306921090285597),(1304,1121523862846480534),(1308,873798944634888330),(1309,2629947),(1314,19647258394216945615552526),(1317,87971601793177),(1318,87971601784974),(1324,3514721),(1325,1957934),(1331,34154552733070276633559054),(1332,6752310067928769839134),(1333,3416379),(1335,1134987379708313724),(1345,139103322202272),(1347,1135026966690013277),(1349,106113543651481),(1351,13490135175),(1355,16644686006),(1356,13577312604388730609711),(1357,3547439),(1358,824246153520488583),(1360,100617260753046),(1361,2048175),(1363,111230473644536201537716272),(1365,932347937941610635),(1369,136351656951838),(1370,16980492475),(1373,842261101920067731),(1376,9224241334399545000109),(1383,87420772114478),(1384,824241204979908742),(1388,1597590),(1390,136352328237120),(1391,136354475720800),(1392,1121520013012025489),(1394,19647258394225192422604814),(1395,120407261962387),(1396,58034195383254618657267743),(1397,3416411),(1401,76473745668177119258583212),(1407,9335178535360402260172),(1412,19647110820264355939139598),(1416,8781492448984833335435),(1417,14508844000472858901004302),(1419,1080959577744744497),(1422,3481969),(1424,1135030266030686301),(1427,19647110820272602746191886),(1428,6494024117452704669832),(1432,7674750867052342616200),(1434,986403780672577675),(1435,87971601719431),(1439,932347937874485393),(1442,8265127720761850642528),(1446,16712081592),(1454,14020088509751603503133),(1462,2398328957001978265617),(1464,14020088508102268911676),(1468,13577366650333239574576),(1472,15101198369),(1476,8043730777923791315082),(1493,15101173920),(1496,6752224489640513683602),(1499,1013397337668722827),(1505,1013412731167121555),(1509,1292595222710714416),(1510,1126020317460406426),(1521,62871485144761566481203340),(1523,869298094524833945),(1525,932333094467477639),(1528,614090803816393593364407206022),(1530,115462211027079),(1539,616566981956874076480680189984),(1545,44131105699797613446176793),(1548,1585381974309830688),(1557,1121523863517569184),(1566,16712106225),(1568,14094360711),(1569,94904624852840169098043423),(1579,96718234826095207838384153),(1585,7158165463545855164550),(1587,123709823377561),(1588,616566981956874076480680198176),(1590,2048207),(1591,16711491737),(1594,981886983818403975),(1599,123709823656095),(1600,136905573720233),(1601,100616455241875),(1607,19647258430245742634549270),(1614,123705729687694),(1617,13577366650333239771216),(1618,544757697290793403921059741836),(1620,8377254202826782809875593961103402),(1622,16711614581),(1626,7158178974346951868550),(1628,34155991687204313848217632),(1629,14094164121),(1631,8597011493599558443158),(1633,14020088509751939129436),(1636,824246703410585742),(1638,136905171419337),(1639,13289054361),(1640,1646742),(1644,1253511),(1646,9150666048727602815144),(1654,37783396411922745173442592),(1658,1414215499172503602),(1660,1228935),(1663,29319845686869884500394006),(1666,828762947488833683),(1671,1008893188419747873),(1676,1302663),(1683,41875550106098430973608688668591390752),(1684,1499271),(1690,136904768495769),(1695,16711606425),(1698,16980517083),(1700,1139547610493149365),(1701,1121523865732325550),(1702,136904365908142),(1709,16711606441),(1714,9187550532977187733657),(1719,34155991763780352531103776),(1721,1126030213669077197),(1722,1017927327454445702),(1724,100616723611694),(1727,6715326495144419672203),(1731,14295490707),(1753,309519165923712737481087778833),(1762,819754099772031030),(1771,6899902026121131114550),(1772,869291496448450713),(1779,87971601760391),(1787,1657454962584191024),(1791,19647258443765338347929626),(1792,873796744135131270),(1794,1121496924475826326),(1795,8781487944834846253198),(1798,101167352111254),(1808,102815075917971),(1809,5866749245605387747352),(1813,76473561164692741804105885),(1830,927828394320977935),(1835,927843788424183835),(1848,56826413423925238221193362),(1860,87421443252359),(1863,1080977169931051089),(1871,87971601817747),(1875,96217939001479),(1876,824246152782233734),(1879,824246152782291087),(1881,87421510402183),(1892,55617118610871343442477204),(1900,945855987910377618),(1901,6457072074813548388382),(1905,837769589873303595),(1906,136905372827824),(1913,16980517051),(1914,9335174027362191507637),(1924,9298280541963953766569),(1930,8855450586257318068368),(1937,1071953480082833547),(1939,941344690761965702),(1941,7121294485151041167390),(1953,896308694488260742),(1957,123709756276893),(1961,37783211921949165929889821),(1973,708167596529302829302429376544),(1994,13087727775),(1997,589321724873593299405102047376),(1998,139104395681967),(2015,6899906541816393212058),(2029,102816686727315),(2036,16711688361),(2039,9187577554575019221164),(2047,810742502202212376),(2051,113261778665640),(2052,11806425149670160719904),(2055,195),(2062,9187564040474582171816),(2063,9187564040474582122543),(2064,16175194158),(2088,6863017558368784269427),(2112,136902688039065),(2116,123709823328401),(2125,136905372442797),(2130,106393515834313753963986976),(2134,8265136755452319170704),(2139,138555109589116),(2144,16712007737),(2145,981897978933895195),(2149,76472675437228434505547921),(2151,986401580642427014),(2154,981886983952621703),(2156,66196547657538609962229900),(2158,264946673867810079443064709137),(2159,986401578629161094),(2161,37783396411922195417628704),(2163,62870046285209169762017416),(2168,6973711525362110013470),(2169,131955220783213),(2171,7859141725703172726920),(2177,1139547611097333965),(2185,106115288629401),(2195,11142761194482622128142),(2198,5111761487559441564054505501360142),(2203,1080977169930657839),(2210,869297544030847121),(2219,106394622638973019944091680),(2220,139104932520117),(2226,1135020366264803421),(2238,138554572914797),(2240,14020660535080577105980),(2241,465519862336850895076083253388),(2243,869295894763380881),(2249,131405733748886),(2259,86446239810705903323439126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574642 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c00b81bd1171 0xfc005416d801a 0x97a01fc13305fa 0x343c0168129000e) (w 0x3caa0dec04d01de 0x343c22383e105b6 0x4cc4dd815c8383 0x56c15584728387)) (q (w 0x3d0c40841f387c2 0x97c08081f30aca 0x74c02d81c3037a 0x343c01681f1039a) (w 0x1cc20e1c04d01de 0x70c19181d387c2 0xb402680ef1a1e 0x6d439841f383e2))) (q (q (w 0xfc0f9825f0162 0x3bc68781c3088e 0x7c4016814d009a 0x2c40e0815a8163) (w 0x70c223803f037a 0x3bc687802d03e2 0x102058c14d009a 0x13042c340418266)) (q (w 0x1040de815d036b 0x343c01681f101ea 0x2c402680ef02da 0x6d40e980488163) (w 0x6f4077802d03e2 0x6d6376845c8093 0x6f4024815b07ca 0xb4002801d03e2)))) (q (q (q (w 0x6d2024c04d01de 0xb9c0e490d50ff6 0x111c0588005003a 0x343c0f8814d007e) (w 0xb4024804d01de 0x12401f844708f2 0xb40f88d0f029a 0x97a01fc04d01de)) (q (w 0x32fa024c00b0022 0x29669a83e5014a 0x58c2c3802b0565 0x2c4003805e8163) (w 0xf9469a80a50092 0x4340a6816d03e2 0x3bc687802d007e 0x6d400e4007809a))) (q (q (w 0x1340778007000a 0x37641f08ec8800f 0x178a01fc0f3002a 0x96c1328051203a) (w 0x1840ea8005007e 0x293456c8b371516 0x99a024c12f06fa 0x2a2c0308049070e)) (q (w 0x4bc5268b3715b2 0x96c12c865a8093 0x17e32c8a4c809b 0x444c5f381b702bd) (w 0xfc13288e9041e 0x26c5458a4d00c2 0x17c0978ad90092 0x1400e802d000e))))) (q (q (q (q (w 0xa2c133403f83e2 0x2934030805f007e 0x4bc56c8a8b03e2 0x57a01fc02d000e) (w 0x4bc0f88477071a 0xfc01683db000e 0x1e002801d0dde 0xb609f81f11bcd)) (q (w 0x11544278207112d 0x2c2568b30807f 0x3403e807b00ce 0x12632c80d88017) (w 0x78a02fc1f112b1 0x17c50f860b151e 0xb4006800703e2 0x78c01e804880bf))) (q (q (w 0x17c14981fd0c16 0xb4006800703e2 0xb400380c4807b 0x78c0e280408093) (w 0x2a020c00d0c16 0x152c0b1815d0226 0x4cc0208a1f0076 0x1c0f8803d0092)) (q (w 0xec08d400b805a 0x2c08480290266 0xb4004800703e2 0x42403c81fc8017) (w 0xac01385868077 0x34003803a804f 0xaa415c402b805a 0x2fd201ec3090616)))) (q (q (q (w 0x18142e581e30172 0x340048113015e 0xac099815d0016 0x4cc08d802703e2) (w 0x9c00481f10056 0x1c66c82928013 0xcb2004c02d0012 0x230c3758345104a)) (q (w 0x72005c0070526 0x1bac37783452102 0x3d4051818d0262 0xa4c00481b30712) (w 0x9e0058007011e 0x4a4086854901e9 0xa4c0058027002e 0x2e0038a1f011e))) (q (q (w 0x156c0c4827301ed 0x23c149800f0252 0x8144d64027800e 0x58c09a832c8057) (w 0x4402280d70552 0x44408990cb00ce 0x63403284d708b2 0xe242ea80730112)) (q (w 0x240f880270056 0x1c50f808f0526 0x3fa013c00b090e 0x1cc0e581cf0222) (w 0x36406b84bd142e 0x135c86c8067008a 0xa4c0f8807300ca 0x121c0038a1f011e)))))) (q (q (q (q (q (w 0x1142b2402b8e3a 0xe040d4402d81ea 0x156c082802d039a 0x7c40158389021a) (w 0x287c04782930012 0xae38e8487000e 0xac0c681890711 0x1c047800b004e)) (q (w 0x172c1ab400b8012 0x4c13a40278016 0xae00381090052 0x9c0158ae90fc9) (w 0x9e0058009000e 0x156c00384d50211 0x7c400580271e96 0x45409281fe8017))) (q (q (w 0x171419481450746 0x5e40f886050c12 0x4bc7a5800701be 0xc2013c1f103d2) (w 0x64c40582091976 0x1c0138197030a 0xae0f88ae70012 0x1004004862b0659)) (q (w 0x278a013c0270056 0x236c10b86d911de 0x2b9c004800711d2 0xae005802703e2) (w 0x1e140f880830bed 0x2c01380070056 0x24416988e88057 0x9443b3812f03ce)))) (q (q (q (w 0x2b9c00480070056 0xae005802703e2 0x65c0c282d31689 0x2c57380270056) (w 0x2e004800703e2 0x69c0808cbb04a1 0x7c40f4800b000e 0x9e0038251025e)) (q (w 0x4bc013809103d9 0x1c0f882510ece 0x9c0f88080804f 0x74377883e8057) (w 0x158a016c027095e 0x106003812f05f2 0x9c516802b005a 0xb651680408057))) (q (q (w 0xb6016809f02a9 0x36406e82ab0095 0x12e0c082f48093 0x17943d684f30091) (w 0x1cc025800102d6 0x7c409780410122 0x2447140418012 0x1040f88e9f0d36)) (q (w 0x9c005802b005a 0xae01381f10102 0x1c00483d105c9 0x1c2fb81f101a6) (w 0x1812013c0270056 0x388a015c0f900d2 0x214456c8cbb0426 0x1c2448013129e))))) (q (q (q (q (w 0x15bc033402d8012 0x1060978cbb0c86 0x10401fc03f02f1 0xb430280070056) (w 0x1c01f404183e2 0x7a40308b88807f 0xfc0978cbb193a 0x18142ee80408093)) (q (w 0x7c40248b8103e2 0xfaa020c0270016 0x57c02185ff04d2 0x32ec2b9891b0aaa) (w 0x2b840048007022a 0x18240978ad903e2 0xa3c37b404983e2 0x9a413382650412))) (q (q (w 0x284c004800711b6 0x1eac4d8404b83e2 0x99453788090626 0x236c46c826904ce) (w 0x21404e85011b0e 0x1c08a82810096 0x403c2a085150012 0x9c0248b8102f2)) (q (w 0xc4c300404b8082 0x2c0f8836680bf 0x7c400785ff003a 0x14c401380410096) (w 0x9e01380411702 0x1c35389570659 0x12e0fa80270083 0x4a42b282831e4d)))) (q (q (q (w 0x236a034c00903e2 0x20e3f280190402 0x4c00581f10055 0xa400480690106) (w 0x1c013804b03fa 0x28c00380270736 0xee25a803a8017 0xe6a005c00b1701)) (q (w 0x1c013800b0146 0x9e17686728017 0x1142ed806521cd 0x1c6c26a80f50712) (w 0x7c40c7840108b2 0x287c04782930012 0x11600580070986 0x1b6c0c3810d0939))) (q (q (w 0xa4c00580090712 0x12e00384c3011e 0x2403683d50735 0x12c039818b001e) (w 0x1c047800b143e 0x44421c81c880db 0x44c15f839a8113 0x2ca406c82a902ca)) (q (w 0xb1403180110086 0x287c03980890986 0xa4c047804b0316 0x2760f8800b000e) (w 0x136c15490f7057d 0x27e02180d901ae 0x44c04384a700cd 0x73c0e480950002))))))) (q (q (q (q (q (q (w 0x19404f8011087a 0x1cc044809d00da 0x7c4022804b0316 0x287c04782930016) (w 0x160a022c0070986 0x39c405081350ac2 0x62c16281c90226 0x1ec21e88390712)) (q (w 0x240f8827104d6 0x287c04782930016 0xcb2025c045000e 0x440228a1f0eb6) (w 0xa4c047818b0112 0x12c0f8800b000e 0x54021815c808b 0x61c094810d0112))) (q (q (w 0x240f880450712 0x287c04782930016 0x43a022c04b000e 0x10c033801506ba) (w 0x61c094810d0a92 0x1cc03e83890aca 0x287c261804b008a 0x1c0f88293011e)) (q (w 0x182200ac00b0012 0x403c0f8860f022a 0x1f9403c8ae88087 0x24003900f0086) (w 0x1a43044043802a 0x7c402180290106 0xec00a8009000e 0xaa014c015000e)))) (q (q (q (w 0x7c430480411e96 0x560148013002a 0x4bc01f86ef038d 0x7a40a0801d176e) (w 0x540f8800b032a 0x84c64e8ffe8053 0x2d4134826504ce 0x236c205802d0032)) (q (w 0x7c400580151c42 0x5200cc009000e 0x1e424b402d8092 0x5471088db005a) (w 0x2400381f10016 0x660148019201e 0x23ba014c02b0c11 0x236c2378b3f1826))) (q (q (w 0x5471080191556 0x2400381f10016 0x202c01680d08057 0x2aac46d802b092e) (w 0x388400480070032 0x660f8800b002a 0x4bc0dd840903d1 0x1c0f882510ece)) (q (w 0x6400580150012 0x20410b820c8013 0x2433b86d90bee 0x1c00580150032) (w 0xf3c6ba400783e2 0x132004c4af04b6 0x24471400b84d2 0x28b410e8b371d3e))))) (q (q (q (q (w 0x5605189888013 0xc6c00cc49b0349 0xb616085008057 0x29a01dc19d0345) (w 0xfe1fb88f10c9a 0x1402020c30d056d 0x155c48b404388fa 0x112416c8478808b)) (q (w 0x12e4f589928093 0x3832026c88919b9 0x1a614480bf007a 0x2b7a036c3c70991) (w 0x24cc85b842121c6 0x4740d8407395ba 0x1f6059883680f7 0x277439283b70709))) (q (q (w 0x1ec4f3877b14d6 0x220a03dc17d0842 0x20e22b80818146 0x21e4c88a8719d9) (w 0xc415e83c7008d 0x1e411789891136 0x26fc42980871306 0x263c4b2807b0a02)) (q (w 0x2a5c4a889910842 0x20c0ea893b09de 0x86464740478146 0x28c4c040838a52) (w 0xcc2023c007008e 0x11c4c54089846e 0xac435b8aa2811f 0xa243408e0d1542)))) (q (q (q (w 0x1a63408068812b 0x17e413185b30a0d 0x145c28d86ff078a 0x2a8c28084e91416) (w 0x108420d89910e1e 0x1ed43f38771083a 0x276470898512ca 0x3ac1aa84d90f45)) (q (w 0xc4c0458c4301da 0x4744c480690a02 0x286c4f38085003e 0x260c04e89db0f52) (w 0xe4c49d898f11c2 0x23c0408981152e 0x214c86e8500803f 0x264438780891546))) (q (q (w 0x2264b2842112de 0xaf404ac0950a01 0x1ea44f383fd023a 0x2243b887b513b6) (w 0x259449d84ef1312 0x7c047804703aa 0x28c54b89810102 0x185430b8688803f)) (q (w 0x28c00f8950808f 0x1f4034401f800e 0x134280407d8512 0x2262be83c0809b) (w 0x12c2047c0a3131d 0x262472b896f0e52 0x7c040845f03aa 0x20400f84051276)))))) (q (q (q (q (q (w 0x205412d8780813b 0x27e22f88c10be6 0x1004620845706a6 0x276040801f013a) (w 0x262c15e83131bfd 0x7544c48e5712de 0x96412d835a814b 0x117c2ea85f3102a)) (q (w 0x100462080a50802 0x14040ea845f07e2 0x2642057c01f1206 0x1fa441a91810842) (w 0x16c42c1813522ae 0x100462080a5013e 0x7c05789030a02 0x27604e893b0102))) (q (q (w 0x260a052c9030a01 0xa9204ec007013a 0x23c040801f0dda 0xa92047c0a3013a) (w 0x23c4a8407f80fe 0x13ac301408f8146 0x220c04785c908be 0x171c0d2409d803e)) (q (w 0x28ac1d840af8b8a 0x1abc1b280bb07a6 0x205404f8781033e 0x310405788c108b2) (w 0x23c04e845f0802 0x28c0ea801f1106 0x142200fc0a3152e 0x324392408f8b6a)))) (q (q (q (w 0x1edc3d487db106a 0x118a04ec4210f6a 0x2be330809f8372 0x2ce29083211971) (w 0x117c2cf881504b1 0x1a940b480668173 0xbec50788588177 0x14041248e4d194a)) (q (w 0x55c84d83270ebe 0xc341508ef505c2 0x440c33484f309ee 0x333405d849f0a06) (w 0x9e4323867903aa 0x1d1205dc01f13a6 0x19e405d80bf8e2a 0x352480e40bb8c22))) (q (q (w 0x264263826f0666 0x7da04cc647048a 0x266352809902d2 0x19e430880bb017e) (w 0x14fc1d640bb803e 0x276c7b540bf8cf2 0xc1423385010f6a 0xedc0ea81ad061a)) (q (w 0x31600f80bb169a 0x32600f80bb017d 0x2c8410c8c691305 0x3243d981f681a3) (w 0x7c35280bb018a 0x1bbc82889228177 0x143c36e87a50c5a 0xf2062c01f0e12))))) (q (q (q (q (w 0x32634091590512 0x3141db80b310a5 0x160a059c98b0c82 0x2c2413c811d0112) (w 0x140458b8e4d14ce 0x1af41db81d513b2 0x1c1436e86110f4a 0x260c4c580b30e1a)) (q (w 0x8a059c01f0176 0x2672011ca9b049a 0x414409083b71972 0x1f47cd830d04da) (w 0x6a03ec1d50512 0x266c4e688f31366 0x6c5438d6e8037 0x271c2808b17037e))) (q (q (w 0x1f435e40c58176 0x2cc05d89c7018a 0x1a04062407d8c82 0x2cc4c1864100fa) (w 0x2c9c0a58b1280fb 0x12e42b480030a3e 0x27444f785fb09ce 0x8c00d87f1102e)) (q (w 0x31472681bf0c2a 0x1bcc0ea8501162e 0x7c05d89c71306 0x31630889d88037) (w 0x1f437789230036 0x28e4803401b8166 0x32404480930b06 0xa2430890510216)))) (q (q (q (w 0x414203ed00f22b2 0x1b7438187a50c5a 0x25bc0a382e91c56 0xaf42828dff010a) (w 0x24ec27790071312 0x193428a81d50626 0x1f469487890a02 0x248c8ac8d3f0c9e)) (q (w 0x7c807801b0dde 0x17e2059c0bb1316 0x47c0bd850b035e 0x2344ed8a5913ce) (w 0x7643da87bb0116 0x24ec47084ef10f2 0x146c1898a0b130a 0x1f4280898b03aa))) (q (q (w 0x7c6ad8d3f1302 0xedc00d80bb1306 0x403c03384e10e1a 0x2cc38286dd0fde) (w 0x2c2203ec6bd003e 0x160c08e8a390082 0x2241db80850126 0x1844828803d0c7e)) (q (w 0x10680786810512 0xefc6b78755011d 0xb3c2c8858d0786 0x401c17887f30626) (w 0x26144c588e110f2 0x34fc8ac8d5b1302 0x469c0bd89ee811f 0x22c04689db14b2)))))))) (q (q (q (q (q (q (q (w 0x282c0ec87b50f76 0x238427788790626 0x1b7403384e11316 0x19043868705076e) (w 0x1fbc0ea808f0c2a 0x14044c18d3f201e 0x1f435e91590082 0x6e00f80bb0036)) (q (w 0x2a1c210809d0ee1 0x262c4b2893b1322 0x6c35e89831302 0x14c4c4401b8176) (w 0x26144c8807b0a02 0x260c4c0893b1316 0x7c05d801b091a 0xe64037918080f7))) (q (q (w 0x10840be865513ce 0x260449d8a871322 0x2ec00d848d1246 0x249a037c07b003e) (w 0x264c02589ad0cbe 0x123403d806f127e 0xd6200dc01f0036 0x23dc2c1404b879a)) (q (w 0x1ee1d4806f987a 0x274c6a285390e1a 0x9ba03ec6470c22 0x19e436980cf1902) (w 0x1f400d408f8e92 0xe2c03d407d803e 0x18fa03dc9d3169a 0x42c02140898112)))) (q (q (q (w 0x1cfc33790068087 0x1aa4336409d8dbe 0x1dc43da87a91952 0x29c074809d0832) (w 0x1c446ad89651316 0x14046a68989057a 0x2ce30887111546 0x2a9c2de86cd09c9)) (q (w 0x19048c087231946 0x1ee44ec8835163a 0x198c3b885010f6e 0x2cc4c8842100a6) (w 0x262c4c286111312 0x7c03e88e112ca 0xfa03ec93b0036 0x62059c45f07e2))) (q (q (w 0xfc402140198932 0x121400980170d4a 0x3622f848b001a 0x100422c8c4121bd) (w 0x264460385b122ca 0x15c23f4013811e 0x1fd43e7837504a6 0x16f428984f10a22)) (q (w 0x460439186870b7e 0x200441a8b1d14b2 0x1edc3dc87bb0f52 0x108487987710f6a) (w 0x4c4c5803f1322 0x1f40068989130a 0x7c37981d51276 0x30f2006c01b0b2e))))) (q (q (q (q (w 0x344c140138da6 0x5e3088098801b 0xf7c772866b1b89 0x1e2c5a6830510be) (w 0x2bc77240438c8e 0x10841db86c700af 0x24d45a68c3d060a 0x23e00686bc80fb)) (q (w 0xe545e6875d19e9 0x1c8c04f81a5107a 0x189426986c70daa 0x100422f887d1026) (w 0x24ec4c890f30842 0xa9407d80b31292 0x23c006801b03aa 0x15bc2f6400d803e))) (q (q (w 0x160c3028bab0052 0x6e807811d01aa 0x6c25082390051 0xfb40ef401ba01e) (w 0x248a014c2410c0a 0xdac00d408f800a 0x11a444d401ba01e 0x26044c880999312)) (q (w 0x450c900f06d6 0x1dec41a8aeb14d6 0x24ec1b7897d0036 0xaa00dc0051246) (w 0xae22f84010f32 0xdbc0ea845f06f2 0x1449186ef0036 0x17e4879850c8037)))) (q (q (q (w 0x1dec4ed88350fce 0x3942db85170a36 0x260c4c8898b13ce 0x1bcc00d8981130a) (w 0x2464579409f8156 0x14369859d10fe 0x8c48c380b0815f 0xf9444d8d35200e)) (q (w 0x21e402786bf18de 0x26144c188e11322 0x27c08e8123073e 0x24ec00080af0036) (w 0x1bbc002892306de 0x111200dc0051246 0x13e2c185870aa2 0xaf40eb835f0775))) (q (q (w 0x35cc00a8167077a 0x6418d860d179a 0x75420080fb0166 0x2a8c280800511a2) (w 0x1bbc202893b08be 0x28c047801b06de 0x2bac53580988037 0x1c00d4099906a)) (q (w 0x21a42ae83688037 0x145c286409f8c42 0x260404c8990815f 0x2c633f85ce8133) (w 0x21a431081030a49 0x2ee18a80328167 0x191c2a18c2b04dd 0x156c26a40c9867a)))))) (q (q (q (q (q (w 0x188c0248fee819f 0x1c3c3a280b30da6 0x126377801b00a2 0x22ea059c01b00a1) (w 0x194c22840d38036 0x38c2af80fb0802 0x2cc069845f000a 0x35602486ef0146)) (q (w 0x2ec429833500e9 0x140480385e311c6 0x23d4251828b1a32 0x262c4c8898100e2) (w 0x35405980d31276 0x12400a86ef0146 0x142024c0a31306 0x24ea03ac01b0e66))) (q (q (w 0x19e406440998132 0x28c04780490166 0x23e05189228093 0x23c2024d00f0091) (w 0x27c064c5cf0c46 0x1bbc05980050bea 0x35605188ba81a7 0x18bc40940d78036)) (q (w 0xc64217848e81b3 0x2de45ae8b71063e 0x1fa458e88351946 0x170429085fb0fd6) (w 0x235c4a6884d0cc6 0x28bc4c840dd9282 0x120406e80a3138e 0x35c114821f0de6)))) (q (q (q (w 0x5405980d30092 0x1261f981e50dde 0xcdc137407580ea 0x191c3778707035a) (w 0x1d42d2801b00a2 0x49463f401b8092 0x2fc2024c22d0c12 0x9fc280407584b6)) (q (w 0x376143850081a7 0x2d2054c0a90a01 0xc0c28040b585e6 0x38e179834281bf) (w 0x1402072c2c70a01 0xc0428040e98512 0x24e049850081d7 0xd22076c32b0a01))) (q (q (w 0xbcc1a340ef85e6 0x3d617988de81e7 0x140207bc2f31ac9 0x276428040f99e46) (w 0x3fe534850081f7 0x1b9a081ccdd0a01 0xbcc395410585e6 0x43617988dc8217)) (q (w 0x1402087c2f306f5 0x1fdc280411182e2 0x46e17985e28227 0x1042090c2a30a01) (w 0x30c280412985e6 0x4c617989b48187 0x66a099c97b0a01 0x2c44280413585e6))))) (q (q (q (q (w 0x51e2488500828b 0x14020a5cedb0a01 0x3a9c280407180e2 0x55618e8500829b) (w 0x14020abc2990a01 0x3e7428040ad815a 0x5761bf850082b7 0x14020afc3050a01)) (q (w 0x11ac28041638816 0x5a6703850082cb 0x5fa0b5c4150a01 0xd3c280416d85e6) (w 0xf601e850082e3 0x14020bdc2f31a95 0x10428040c5818a 0x5f67cd85008083))) (q (q (w 0x1402034c0690a01 0x10c280417f8696 0x1f603e85008087 0x1404780070035) (w 0x6c02480b28037 0x2cc014802b0146 0xfd2014c01b01ae 0xa400d80d70146)) (q (w 0x15e4383826e8053 0x1ccc2d286ef0c8e 0x403c059801b0052 0xf2200dc005011e) (w 0x6140ba40298442 0x2ce2b782c28093 0x108a06bc7350b05 0x10ac13b41758936)))) (q (q (q (w 0xe0436f41858cc6 0x1c3c1c98869013e 0x28c49d409f8dde 0x6c00f80508313) (w 0x62c064809e8317 0x28c4a8409f8dde 0x320c6c01b0193 0x64e0c6801b0146)) (q (w 0x624038819781aa 0x27c05189908337 0x67c3008014833f 0x66c0c681890626) (w 0x1cba0cdc00703ca 0xe7c1cc83fb1476 0x21146d988c6833f 0x67c0eb81a5918a))) (q (q (w 0x86416689910caa 0x63400d90890466 0x14543028071013e 0xac05180010c06) (w 0x1bbc0cd900f0312 0x13bc3b9419f8316 0x2644210819f02f2 0x66c807802b0146)) (q (w 0x27c038818b0dde 0x26440d2818d0312 0x1454038809f031a 0xac05180010c06) (w 0x1bbc0cd900f0312 0x3c476c409f8316 0x1b542a9857b0b06 0x180c0cf809f022a))))))) (q (q (q (q (q (q (w 0x403c01580a30002 0x1bbc1c9818b00e2 0x2162038c19b0312 0x26344a882cd0caa) (w 0x42241198e4d1322 0x18141b580710036 0x62401580a30002 0x66c0c586ef201e)) (q (w 0x3c600d8950813f 0x276c11b87b50e5d 0x6c29391a70106 0xee4000860506d6) (w 0x62401580a301e2 0x5e40c586ef201e 0x2332041c19b013e 0x20c46388c500be))) (q (q (w 0x403c051836b01e2 0x66c0c486ef0316 0x2643db405f80e2 0x22b410c895108ca) (w 0x4302822b0442 0x403c1b5802b0146 0x1c402f81d500a2 0x1c0cd86ef0036)) (q (w 0x17c810834080bf 0x20e3c5901e80e3 0x1c404186110025 0x1c60c5805f0726) (w 0x180a022c45f0089 0x27e3d980b70182 0x17c00d80ab126d 0x62c0af81ac8183)))) (q (q (q (w 0xfa20afc6ef00be 0x1ec415486b11976 0x22d40d68b4d187a 0x6c05580a3001a) (w 0x57c08586110182 0x62c1c9807100be 0x1bbc04f400d800e 0x62c342897500e2)) (q (w 0x274a006c00d00be 0x5d202fc25b04aa 0x18440264071893e 0x5242968066809b) (w 0x129454e8c74813f 0x28b444f40ab827a 0x1ca060c5f711d2 0x612039c9250b9e))) (q (q (w 0x964338414986ee 0x17a0afc2cb04b6 0x19340bd405f8d4a 0x160c70080fe82eb) (w 0x3a452d817f0112 0x6c130891e81ff 0x3a413e4179801a 0x34491417b8282)) (q (w 0x5ec0cb41858146 0x1944d1418b830a 0x29c07e85ad0ab6 0x1c7c26f40fd8e22) (w 0x12ec0d5856909ce 0x2b942fe85fb0d16 0x9e44e3912d0496 0x165c00d88371d5e))))) (q (q (q (q (w 0x19043af804703d2 0xa7c40b87f1154e 0x18ac51380fd010a 0x3e543e8814119a2) (w 0x634189800d032e 0x2040c581850146 0x24ea023c185020e 0xbdc07ec0a30a9e)) (q (w 0xedc50587b513da 0x18b429c836d075e 0x50441b858704f2 0x3f44b78dfe820f) (w 0x28c00d893b2186 0x28c083816d0337 0x2040c680470626 0x11e0cb81850316))) (q (q (w 0x21475788ad053d 0x11c0f241078282 0x2b3c568404787e6 0x5040b880690152) (w 0x62e0cb8047030a 0x133c0548acf04b1 0x21f40cd406980d2 0x263c27489c7095e)) (q (w 0x6140a083130146 0x11c0cb818b031a 0x1134640830e833f 0x14c4c886d31232) (w 0x24ec4c289890336 0x110400083130146 0x65c0cf818d030a 0x11e02380a30316)))) (q (q (q (w 0x792029c14100d1 0x5c40294047808e 0x28c023898280a7 0x214c6d98988808f) (w 0x5360a68ea880d3 0x10407f80930079 0x173c308890d20a2 0x296c00d80790432)) (q (w 0x106023826101d2 0xc3421089df00a9 0x173c03a80f9119a 0x25409d814301d2) (w 0x231c45a88b70dd6 0x7c00688cb1166 0x13202aca5b0036 0x1540c2805314b6))) (q (q (w 0x6c00f80d4809b 0x3b8c0b98dfe80ab 0x224c152841f124a 0x247401288a70626) (w 0x1d6006801b123e 0x41204ac3130335 0x5b411087a10cb2 0x28c2208141012a)) (q (w 0x6340408095808e 0x154026804700ea 0x180a026c0a31316 0x334402781df0a6e) (w 0x236427d880a80eb 0x1e402080930296 0x106130804d008e 0x1040be830d0721)))))) (q (q (q (q (q (w 0x2242c1811d0276 0xedc01e80850c22 0x6c0bf890d20a2 0x3a452d804d0146) (w 0x1b542bd4041830a 0x180c08b81150aa6 0x440f8825104e 0x13405280790146)) (q (w 0x22602381850082 0xfbc4c880690311 0x29413080a30002 0x2240c2804102d6) (w 0x276c4b487168083 0x86480488ed0f6a 0x45429b85510d32 0x77c08e86030a2a))) (q (q (w 0x1e4051801b00ea 0x66c0208313008e 0x634189861102ea 0x11c026804100f2) (w 0x1824092860480d3 0x20340958a0a80eb 0x27b489340898f6a 0x90c02e83ef0112)) (q (w 0x39340c6818900ea 0x6c69f8069115a 0x1040c2804d0146 0x3f41dd405d808e) (w 0xc4c28a80891002 0x1efc078860304a6 0xac3e1836b0002 0x13437980a3001a)))) (q (q (q (w 0x262c02e80470082 0x5ec0c240418146 0x18b4488405d8082 0x13c41b85510d2a) (w 0x50475485830b0e 0x13468c84c5030a 0x349a027c041008e 0x504320891f0626)) (q (w 0x1814570851510b6 0x6c11582810c12 0x11c0268041001a 0x2d4513404d80ba) (w 0x160c4bc800f0202 0x13c02681850282 0x11c0518d1900ba 0x14c0c240478082))) (q (q (w 0x61404a818c809b 0x262c0208047009a 0x7c1fc40418146 0x1068078040803f) (w 0x3324682806118c5 0x302023c3d91496 0x6ac16b8461042e 0x16a402386d904a2)) (q (w 0xf64266404d83e2 0x1d9c2fb872d0302 0x740f8801b009a 0x1c020404d801a) (w 0x13e11e83728083 0x3400d80c50085 0x2472021c0410c8e 0x5e4020800d00fa))))) (q (q (q (q (w 0x10432380c50086 0x1dbc335826e8087 0x14e3238d491076 0x160c08e8b6d10a5) (w 0x2d3439a8541076e 0x10c05180e70c06 0x1540c9818500a6 0x2fa02ec18d0082)) (q (w 0x64c02e87b3016e 0x28c45d804100aa 0xa40204055800e 0x86c023405d80aa) (w 0xa40268042808f 0x1a602a80810082 0x19e4323861101ed 0xaa4784407d8082))) (q (q (w 0x2d3403e885f0f16 0x1a400d86470cf2 0x200a044c0410102 0x91484d80bd215a) (w 0x7bc518805904de 0x6043238cd1050a 0x240a08ea9106e 0x11c051816d0082)) (q (w 0x22404080410052 0x2243e8806900aa 0x1c021402980aa 0x15c49a40438102) (w 0x1f442f878b0552 0x2d3461e83b70d8e 0x247c48e8893083e 0x104323800d0036)))) (q (q (q (w 0x7b400780b4808f 0x28c00d824b020a 0x14c06b40578282 0x28c400b806e80d3) (w 0x11c02086470282 0x15404080290086 0x5c0348056802f 0x11c3e88141104a)) (q (w 0xa4020808100aa 0x14c07340178086 0x7c400e804d0c0a 0x1040068081002e) (w 0x3740b4401780aa 0x1ca014c14d0152 0x3400d891d00fe 0x10e0208679002e))) (q (q (w 0x15402180170881 0x264421080868087 0x260c051893b131e 0x5c2e780a3031a) (w 0x10e02180410cf2 0x1edc036404780ba 0x28c4c7889b0132 0xbac11386350312)) (q (w 0x63402182bb0146 0x19e400b85cf008e 0x10e00380550082 0x102023c7b3016d) (w 0x268a029c0171292 0x61402a800d0052 0x5940b880412042 0x1540c280170282))))))))) (q (q (q (q (q (q (q (q (w 0x2ac516805e8053 0x1540c280430082 0x10c00b801280af 0x2ec40e840138082) (w 0xb9c12280bd0232 0x6b441288bd01c6 0x6c16e81410002 0x10c00b87490026)) (q (w 0xa40b680570082 0x14c0c280550146 0x4c06889908053 0x1340c680530052) (w 0x10c02a80a30036 0x1aac4b840138082 0x23e42bc826f1902 0x10c0c280130e92))) (q (q (w 0x7a009c041002e 0x10400989210d4a 0x10c4006c01b001a 0x5e21d800c8027) (w 0x3200dc4390019 0x674006401f8db6 0x1060c7800c8053 0x32021c1990019)) (q (w 0x60c006404d832a 0x1560c8800c80a7 0x3202bc1870019 0x104c006405d881e) (w 0x1b6389800c80d3 0x32037c4170019 0x1c640064073881a 0x1fe25f800c80fb)))) (q (q (q (w 0x32040c3630019 0x394006402d805a 0x22621b800c810f 0x32049c4330019) (w 0xb1400640958806 0x29621f800c8133 0x32054c43d0019 0x2b0400640ab9576)) (q (w 0x2f65e1800c816f 0x32060c7970019 0x3d400640c5956a 0x35e6eb800c81a3) (w 0x32071c3710019 0x39c400640e5966a 0x3c6710800c81cf 0x3207ac86b0019))) (q (q (w 0x3efc00640f7829e 0x3f63fd800c81f3 0x3207fd0cf0019 0x45140064101a1e2) (w 0x45e0d1800c822b 0x3208ccfdb0019 0x12540064125928a 0x436086800c8257)) (q (w 0x32087c10f0019 0x23ac00641439de6 0x53611d800c8297 0x320a7c78d0019) (w 0x138c00641138226 0x286050800c82cb 0x320b4c29b0019 0x4a400641218242))))) (q (q (q (q (w 0x30e061800c8253 0x32098c1310019 0x84006416b8592 0x4ce099800c8043) (w 0x320b6c2910019 0x124c006407780ee 0x5ce2f3800c82e3 0x320bcc9050019)) (q (w 0xd40064135826a 0x5160a2800c806b 0x3201bc0370019 0xecc006417b8a5e) (w 0x5fe446800c82fb 0x32017c02f0019 0xce4006415582aa 0x60e171800c8303))) (q (q (w 0x320abc1570019 0x56c00640ad815a 0x58e0b1800c82b7 0x320c2caab0019) (w 0x114c0064187996a 0x5460a8800c8313 0x5b2006c03b0019 0x54a01dc3d701a6)) (q (w 0xec01680eb121a 0x3ae4bc858281a7 0x48609080a90699 0x3b607684a901ed) (w 0x51406f80dd030d 0x229c09940dd81da 0x2a400d82e081db 0xac40b0853a8037)))) (q (q (q (w 0x40e0748a5b0206 0x3b408181891085 0x3a404081108207 0x3dc0884145810e) (w 0xb4043861112e2 0xb6076810301d2 0xb46bc86eb0159 0x5140ab402d81da)) (q (w 0x1fc040815d01ea 0x3b4081815b005a 0x21e1ee8474805b 0x4cc056c0a30d79) (w 0x460c075824881db 0x37404a814705ce 0x140aa83b502fa 0x3ec0a7874507b2))) (q (q (w 0x34c0a580df0c22 0x3a40b683cd007a 0x2560768a5b005a 0x40403c86311489) (w 0x1cc20c80a90242 0x1404a811d00ee 0xc3404283d904c2 0xf4069803b01be)) (q (w 0xb4074816d079a 0x271a03bc0ed14b6 0x51c1218cb900ea 0x4740aa83b501ba) (w 0x1ee458e89c91612 0x190403b810908ce 0x44c0a5861101f6 0xf641db8261000a)))))) (q (q (q (q (q (w 0x34c06f830d010a 0xb40b683cd007a 0x3b40618a5b01d2 0x76432c87e480eb) (w 0x12ac1494077810a 0x984002805700ee 0x37c18683d9076e 0x1d4030816701a6)) (q (w 0x5b41e68a5b007a 0x15e07680e9005a 0x233c0aa814f0341 0x18402b810903b2) (w 0x984002807502ce 0xc3404283d9076e 0xf3401e80d301be 0x3b4074802d02da))) (q (q (w 0x187c137405794b6 0xf406980df00ae 0x3a401d816d079a 0x58c52d802d01da) (w 0xee03e85ac805b 0x401a009c013010d 0x98a01ec997022a 0xf202bc7fd04ba)) (q (w 0xa7408c403d8306 0x254203ac13b1906 0x15bc39e4077800a 0x1b42bf87a5120e) (w 0x544052809c810f 0x1c405388e3060e 0x4302006c06d001a 0x59c04381d90c52)))) (q (q (q (w 0x238c8038117014a 0x340628d2922b2 0x5d46ad831300ea 0x32038c02d0c22) (w 0x2f8a006c02d026a 0x226c12385b91832 0x16c0528125010e 0x45644719007022e)) (q (w 0x26044c180051a52 0x356c0ba800d1a7e 0x16e0568611005a 0x4ec068919303b9) (w 0x136408f81da80eb 0x282c1bb83c300ae 0x1ef43c18b1d0ee2 0x1d402d87f10fd6))) (q (q (w 0x22c046800d1302 0x21e403880851c9a 0x34fc0ba898511c2 0x356c379807700da) (w 0xb405680c50c22 0x299a006c98b1106 0x15e1898ae50292 0xc36585bd0e41)) (q (w 0x274434380570a2e 0x1fc440b883d154e 0x12cc46940038046 0x1ac0b54023851a) (w 0x1c842d891650076 0x238c07f81810d42 0x26244c8807d0262 0x1a8c0bb859a8077))))) (q (q (q (q (w 0x2a1c28e8cc309ba 0x8c01d8981214a 0x190428b875f10f2 0x205c41e8aa713a2) (w 0x356c3f087f1100e 0x45f4001808d0116 0x26241c989851306 0x264400289510a56)) (q (w 0x330a001c6f311c2 0x20d40508a87195a 0x52414b880f056a 0x10a416a842b076e) (w 0x1ef454d87711416 0x356c37983930006 0x25444c888e1130a 0x260c01680050a56))) (q (q (w 0x220c00680ad1312 0x5c80340039316 0x1b401b80f70252 0x190442d8602801b) (w 0x8e4238a990a2a 0x1dc4429807905a9 0x8c40b87bd0a46 0x26444a8898922fa)) (q (w 0x356c006898511c2 0x2b4001802d000a 0xe45d898b1106 0x1ea006c0170dbd) (w 0xc05686110286 0xe9403940039106 0x1c0518002802f 0x8e37780d68007)))) (q (q (q (w 0x34a475440379a32 0x356c0b480750077 0xc01687450d7a 0x10b44f0405780da) (w 0x24bc49685c100b7 0x249c48f8893126a 0xc01680090dde 0x4e4188406d80ae)) (q (w 0xc01680b503de 0xcc024892480e3 0x24bc425892d02ea 0x92c3778927126a) (w 0x18c0f781eb025e 0x1844456817900d6 0xcc4924049801e 0x24d4497884b125a))) (q (q (w 0x12403e86ef124e 0x22b402b800300e2 0xc68c806d005a 0x332019c003006e) (w 0x50414f81070626 0x37dc4c54049810a 0x3e400880a902e6 0x271c40b8d3f0496)) (q (w 0x16402480ef115a 0x414754809100c6 0x1266ad8a27005e 0x2141db8a67005d) (w 0x320c51383af04f2 0x12444e80cd026e 0xcc001802d1a32 0x15401d8002805f))))))) (q (q (q (q (q (q (w 0xc019802f009a 0x2854001402f8146 0x220c003802e8067 0x20c085402f8146) (w 0xbc308803b805a 0x4fc7594049914e 0x3aca035c00300af 0x5c386406d827a)) (q (w 0x191c031824b0036 0x3abc6ad8d3f13a6 0x7a451383931346 0x1a7413740178282) (w 0x27c05a85190c8e 0x5c007889d0096 0x289c0a0802f005a 0x50c30888830006))) (q (q (w 0x124036802f0092 0x268a00bc0a30006 0x154026814119f2 0xc00b801b8726) (w 0x4c0a940178092 0x31a017cfe901e6 0x1411481eb0dde 0xbe04c802e8093)) (q (w 0x14138809301cd 0x3cc00980108097 0x229c7f4802f0096 0xb4002804900e2) (w 0x229a009c0170006 0x184400280130076 0x8a405a4013802e 0x3c09c80f103de)))) (q (q (q (w 0x5c001802d0026 0x8a009c00300ae 0xc0098017000a 0x8e1148b368027) (w 0x4e0098d190005 0xbe01686110ba5 0x4e0098017000a 0x1db200bc0b503dd)) (q (w 0x16a024c85b1e2a 0x8ac00b40578b76 0x3e00780f10272 0x2b440b48d5b1105) (w 0x53a00bc00f0282 0x1cd402489790c52 0x3abc0a085830b0e 0x3c00b8883144e))) (q (q (w 0xb400180130d7a 0x3c019802f001f 0x16a4754400f80d6 0x134009822b006e) (w 0x5e001800f00aa 0xbe0018037001d 0xde02a804d11c5 0x25e401b813d0b05)) (q (w 0xc007804300aa 0x13402f40138026 0x3c017801300aa 0x274a024c0170006) (w 0xbc0098049051a 0x229a009c611002e 0xc00780130036 0xc019802e8007))))) (q (q (q (q (w 0x21e41dc89228007 0x4e001803e801f 0x5e0018a97091a 0x21f449481651afd) (w 0x1434852401b80fe 0x59c28b801b150e 0x29640eb8b790d0e 0x1eec4ed8835163a)) (q (w 0x315c3da87b70f72 0xb40f2852b22fa 0x26144a882930006 0x48c4c489911306) (w 0x6e49186ed10f2 0x6b4323833f10bd 0x48c5b688530036 0x21e44918a97001e))) (q (q (w 0x5c0018951005a 0x154c18d40179176 0x180c1d5853d0a6e 0xac5b6800110a6) (w 0x248c54b800f0a4e 0xb4001807f12a2 0x168c4e8400f802e 0x145402389df03ca)) (q (w 0xdac00088cd0c06 0xb40018ab30056 0x1c45988670772 0x8400b800f116e) (w 0xc071400f8006 0x6e01a87f8802f 0x7840488097021d 0xabc15480e101b6)))) (q (q (q (w 0x23b432783ef10ea 0x106418784fd09ea 0x198439e891915fe 0x3400986570002) (w 0xc4c003807f0da6 0xbe016800303ca 0x3a3c00491650d89 0x1ee441a8b1d16f2)) (q (w 0x26444c48c570f6e 0xbc4c188791246 0x7941898007001e 0x5c54b802d12a2) (w 0xce001802a8013 0x144152403f8012 0xfc00781d50006 0x26640ac8f52807f))) (q (q (w 0x1c145bc86c71146 0x32e458e86411322 0x315c28a82210f72 0xee430186050626) (w 0xb4018800103ca 0x2544004802f0006 0xbe003803f001e 0x24d2018c00306d5)) (q (w 0x24bc492803100ae 0x7449680251126 0xfc0168951005e 0x2a5c00180e30012) (w 0x15400d82548013 0x5fc0a0810d0182 0xc040807f005a 0x31b2004c009001e)))))) (q (q (q (q (q (w 0xc004800f80fe 0x21fc00980008013 0x100476c401b8006 0x2401680050262) (w 0x6c1b7401d8006 0xbe00480258112 0x164467f8835015d 0xb443a5816f0ef6)) (q (w 0x214c01e82351136 0xb44c08a870176 0x261409186f30006 0x244c1801d1322) (w 0x2f2a00ec02f1312 0x226c12082d1226e 0x180c50c86050a2a 0xb401580011302))) (q (q (w 0x1fc3a286791316 0x45f44c5801d0006 0x243a28679005e 0x248c43c800300fe) (w 0x7600480051176 0x7600e836f0011 0x74007c003001d 0x10045e6831a803b)) (q (w 0x66001807f0032 0x22400d402b8086 0xc03f87450cfe 0x4404c804a8037) (w 0xb47f48d19021e 0x46001817b0516 0x17ec47180231d1d 0xc542cd8854805f)))) (q (q (q (w 0x271c2c48b790a9a 0x57c011813f0966 0x20d44c88cc30d8e 0x1fac3f487db163a) (w 0x13402a802f0fce 0x54016801102ce 0x38c0f287450cfe 0x1fc095802b1642)) (q (w 0x19fc4c1801b0006 0x74001807f0e8a 0x740ea80510012 0x31b401582148023) (w 0x144004800300fe 0x4600e801103aa 0x1fc3a2867f1245 0x4400480050006))) (q (q (w 0xe5c5844005800e 0x49c00240099626 0xa402f40118006 0x1443680cf0032) (w 0xd4c22c40158006 0x264200cc0410006 0x262416a916513c2 0x6e01680a303ca)) (q (w 0x6400a83f30026 0x39427685ee8027 0x33c1ad801f0172 0x114002886d0802) (w 0x4c06440158006 0x19c05987d28027 0x21c427c88f10c9a 0xf9c1878919014a))))) (q (q (q (q (w 0x1403f800d0da6 0x6600d800d8006 0xd844d289e1134d 0xb45908019135a) (w 0x66009800d0192 0x2784429841905dd 0x26044c488e30176 0x44c88a87024a)) (q (w 0x28c00881e519b2 0x340168003000a 0x4c064801907e6 0x393408e80088023) (w 0xc3435881f70b06 0x6b43d98c3d017e 0x324001802d0146 0x22008c0110076))) (q (q (w 0x4404740098742 0x28c54b401181aa 0xc01080110027 0x660198011800e) (w 0x440028003009d 0x22b400489228037 0x39340008603008e 0x44001802d0146)) (q (w 0x4c00c80c90036 0xc010800701aa 0xc097887c8003 0x7a2003c001000a) (w 0x140978cd9006e 0x1a2004c0a30002 0x16403184ff004e 0x19c08781ef00ca)))) (q (q (q (w 0x3364668883f006e 0xc03f802d025e 0xe4000800d000a 0x2410d85e90446) (w 0x1c000800d000a 0x14449140078146 0x1c00081d50146 0xbaa003c00301c6)) (q (w 0x89c1568a830006 0x260028001000e 0xc63380cb0c11 0x40038005044e) (w 0x174029845a801b 0x95c133826900de 0x345f58185003e 0x2f4001807f0012))) (q (q (w 0x140008007044e 0x14d401a8cce800f 0x5c4702804d00aa 0x40038081025a) (w 0x94000c0050006 0x52003c0030162 0x1fc07e874501b2 0x1c00080050006)) (q (w 0x361b780008013 0x1acc05b40098012 0x3fa4314814d0afe 0x3f4386870911ea) (w 0xf94001807f0e8a 0x2400680050002 0x99408d800a8013 0xb413d8a8b00c2)))))))) (q (q (w 0x894055800300fe 0x1c00080051d12 0x196405a40078012 0x1c0168a8b009a) (w 0x2400280010cba 0x26a003c00f002e 0x140018007047e 0x100f0002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h39 h55 h59 h61 h95 h107 h108 h111 h115 h117 h123 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,Z785,Z1479,Z2476⟩,⟨⟨(R Z295 u66 66),Z3933,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u115 Z950 115),(R u34 (R u1 Z1668 1) 34),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1167,Z1985,(R Z3097 u64 64)⟩,⟨⟨Z646,(R Z4104 u39 39),Z646,Z646⟩,(R u82 Z1319 82),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R u1 Z100 1),(R u1 Z100 1)⟩,Z807,Z1504,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z336,Z3954,Z336,Z336⟩,(R u82 Z997 82),(R u98 Z1740 98),(R u59 Z2914 59)⟩,⟨⟨Z517,Z4037,Z517,Z517⟩,Z1202,Z2031,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z666,Z4132,Z666,Z666⟩,(R u59 Z1361 59),Z2307,Z3559⟩⟩,⟨⟨⟨Z176,Z3895,Z176,Z176⟩,Z823,Z1536,Z2647⟩,⟨⟨Z380,Z3973,Z380,Z380⟩,Z1051,(R u98 Z1829 98),(R Z2961 u123 123)⟩,⟨⟨(R u107 Z557 107),Z4057,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1228,Z2057,(R Z3229 u128 128)⟩,⟨⟨Z713,(R Z4158 u117 117),Z713,Z713⟩,Z1407,Z2345,Z3632⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3916,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z891 18),(R (R Z1628 u31 31) u64 64),Z2753⟩,⟨⟨Z405,(R Z3993 u39 39),Z405,Z405⟩,(R u82 Z1108 82),Z1905,Z3007⟩,⟨⟨(R Z615 u108 108),Z4078,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1273,Z2115,Z3357⟩,⟨Z752,Z1437,Z2374,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,Z789,Z1492,(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,⟨⟨Z308,Z3938,Z308,Z308⟩,(R u115 Z961 115),(R u98 (R u65 Z1694 65) 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z460,(R Z4022 u39 39),Z460,Z460⟩,(R Z1180 u95 95),Z2003,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z651,(R (R Z4109 u39 39) u117 117),Z651,Z651⟩,(R u82 Z1328 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,Z811,Z1513,(R u115 Z2626 115)⟩,⟨⟨Z343,Z3959,Z343,Z343⟩,(R u82 Z1007 82),(R u115 Z1778 115),(R u59 Z2927 59)⟩,⟨⟨(R u107 Z542 107),Z4042,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1213,Z2042,Z3209⟩,⟨⟨Z670,Z4138,Z670,Z670⟩,Z1375,(R Z2324 u111 111),Z3589⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3900,(R Z190 u66 66),(R Z190 u66 66)⟩,Z828,Z1541,(R u115 Z2679 115)⟩,⟨⟨Z387,Z3978,Z387,Z387⟩,(R Z1071 u117 117),(R Z1850 u108 108),Z2966⟩,⟨⟨Z574,Z4062,Z574,Z574⟩,Z1232,Z2062,Z3318⟩,⟨⟨Z718,Z4162,Z718,Z718⟩,Z1421,Z2358,Z3639⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3920,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z903 82),(R Z1632 u64 64),Z2793⟩,⟨⟨(R u1 Z417 1),Z4000,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),(R u34 Z1924 34),Z3017⟩,⟨⟨Z619,Z4084,Z619,Z619⟩,Z1282,(R u34 Z2128 34),Z3395⟩,⟨(R (R Z773 u95 95) u111 111),Z1441,Z2378,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,Z793,(R Z1496 u95 95),(R Z2539 u117 117)⟩,⟨⟨Z328,Z3943,Z328,Z328⟩,Z970,(R u34 Z1723 34),Z2901⟩,⟨⟨Z497,Z4027,Z497,Z497⟩,Z1190,(R Z2009 u111 111),(R u127 Z3153 127)⟩,⟨⟨Z656,(R Z4113 u39 39),Z656,Z656⟩,Z1337,Z2241,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,Z815,Z1527,(R u115 Z2633 115)⟩,⟨⟨Z347,Z3963,Z347,Z347⟩,(R u82 Z1011 82),(R u107 Z1790 107),Z2946⟩,⟨⟨Z546,Z4047,Z546,Z546⟩,Z1217,Z2046,Z3220⟩,⟨⟨Z700,(R Z4144 u117 117),Z700,Z700⟩,(R Z1391 u123 123),Z2329,Z3596⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3905,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 (R u1 Z838 1) 18),Z1547,Z2690⟩,⟨⟨Z395,Z3982,Z395,Z395⟩,(R u18 Z1077 18),(R Z1874 u39 39),Z2989⟩,⟨⟨Z594,(R Z4067 u39 39),Z594,Z594⟩,Z1248,(R u107 Z2091 107),Z3325⟩,⟨⟨Z722,Z4166,Z722,Z722⟩,Z1426,Z2363,Z3697⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3924,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z910 82),Z1649,(R Z2800 u117 117)⟩,⟨⟨(R u65 Z434 65),(R Z4008 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1126,(R u98 Z1938 98),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z625,(R Z4093 u117 117),Z625,Z625⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3434⟩,⟨Z777,Z1445,Z2435,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3847,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z797,Z1500,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z332,Z3948,Z332,Z332⟩,(R u18 Z981 18),(R u98 Z1735 98),(R Z2909 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4032,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1198,Z2026,(R u127 Z3166 127)⟩,⟨⟨Z660,(R Z4128 u117 117),Z660,Z660⟩,(R u59 Z1351 59),(R (R Z2297 u47 47) u61 61),Z3540⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3877,(R Z165 u2 2),(R Z165 u2 2)⟩,Z819,Z1532,(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z351,Z3968,Z351,Z351⟩,Z1027,(R u34 Z1813 34),Z2957⟩,⟨⟨(R u107 Z551 107),Z4052,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1224,Z2053,(R Z3224 u128 128)⟩,⟨⟨Z704,Z4148,Z704,Z704⟩,Z1400,Z2333,Z3617⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3911,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z864 65) 82),Z1551,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z401,Z3986,Z401,Z401⟩,(R u18 Z1094 18),Z1893,Z2997⟩,⟨⟨Z608,(R Z4074 u117 117),Z608,Z608⟩,Z1264,(R u107 Z2102 107),Z3335⟩,⟨(R (R Z748 u31 31) u47 47),Z1430,Z2368,Z3729⟩⟩,⟨⟨⟨Z282,(R Z3928 u39 39),Z282,Z282⟩,Z917,(R (R Z1656 u95 95) u128 128),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1948 98),(R u59 Z3075 59)⟩,⟨⟨Z632,Z4098,Z632,Z632⟩,(R u18 Z1303 18),(R u98 Z2163 98),Z3460⟩,⟨Z781,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,Z786,Z1480,(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,⟨⟨(R Z296 u66 66),(R Z3935 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z951,(R u34 (R u1 Z1669 1) 34),(R u127 Z2852 127)⟩,⟨⟨(R u65 Z452 65),Z4018,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1177 u95 95),Z1990,Z3112⟩,⟨⟨Z647,(R Z4105 u39 39),Z647,Z647⟩,(R u82 Z1322 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3467⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,Z808,Z1507,(R u115 Z2621 115)⟩,⟨⟨Z340,(R Z3956 u117 117),Z340,Z340⟩,(R u82 Z998 82),(R u98 Z1742 98),(R u59 Z2915 59)⟩,⟨⟨Z518,(R Z4038 u39 39),Z518,Z518⟩,Z1210,Z2039,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z667,Z4134,Z667,Z667⟩,(R Z1362 u31 31),Z2309,Z3560⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,Z824,Z1538,Z2665⟩,⟨⟨Z384,Z3974,Z384,Z384⟩,Z1052,(R u98 Z1837 98),(R Z2962 u123 123)⟩,⟨⟨(R u107 Z558 107),Z4058,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1229,Z2059,(R u127 Z3254 127)⟩,⟨⟨Z714,(R Z4159 u117 117),Z714,Z714⟩,Z1411,Z2354,Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3917,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1629 u31 31) u64 64),Z2755⟩,⟨⟨Z406,(R Z3994 u39 39),Z406,Z406⟩,(R u82 Z1109 82),(R u34 Z1906 34),Z3013⟩,⟨⟨(R Z616 u108 108),(R Z4079 u39 39),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1274,Z2117,Z3375⟩,⟨Z755,Z1438,Z2375,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,Z1493,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z314,Z3939,Z314,Z314⟩,(R u115 Z962 115),(R u98 (R u65 Z1695 65) 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,(R Z1181 u95 95),(R Z2005 u111 111),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z652,(R Z4110 u39 39),Z652,Z652⟩,(R u82 Z1329 82),Z2235,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,Z812,Z1515,(R u115 Z2627 115)⟩,⟨⟨Z344,Z3960,Z344,Z344⟩,(R u82 Z1008 82),(R u115 (R u107 Z1780 107) 115),Z2943⟩,⟨⟨Z543,Z4043,Z543,Z543⟩,Z1214,Z2043,Z3211⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,Z1381,(R Z2325 u111 111),Z3591⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3901,(R Z191 u66 66),(R Z191 u66 66)⟩,Z829,Z1542,(R u115 Z2680 115)⟩,⟨⟨Z388,Z3979,Z388,Z388⟩,(R Z1072 u117 117),Z1852,Z2971⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1233,Z2063,Z3319⟩,⟨⟨Z719,Z4163,Z719,Z719⟩,Z1423,Z2359,Z3641⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3921,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z906 82),Z1643,Z2794⟩,⟨⟨(R u1 Z420 1),Z4003,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1119 82),(R u98 Z1932 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z620,Z4086,Z620,Z620⟩,Z1285,(R u34 Z2131 34),Z3397⟩,⟨(R (R Z774 u95 95) u111 111),Z1442,Z2379,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,Z794,(R Z1497 u95 95),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z329,Z3944,Z329,Z329⟩,(R u18 Z971 18),(R u34 (R Z1729 u2 2) 34),Z2904⟩,⟨⟨Z498,(R Z4029 u117 117),Z498,Z498⟩,Z1191,(R Z2010 u111 111),(R u127 Z3154 127)⟩,⟨⟨Z657,Z4124,Z657,Z657⟩,Z1341,Z2242,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,Z816,Z1528,(R u115 Z2636 115)⟩,⟨⟨Z348,Z3964,Z348,Z348⟩,(R u82 Z1012 82),(R u115 (R u107 Z1792 107) 115),Z2948⟩,⟨⟨(R u107 Z547 107),Z4048,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1218,Z2047,Z3221⟩,⟨⟨Z701,Z4145,Z701,Z701⟩,(R (R Z1392 u95 95) u123 123),Z2330,Z3613⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3906 u39 39),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R u1 Z840 1) 18),Z1548,Z2691⟩,⟨⟨Z398,Z3983,Z398,Z398⟩,(R u18 Z1081 18),Z1880,Z2992⟩,⟨⟨Z597,Z4069,Z597,Z597⟩,Z1254,(R u107 Z2093 107),Z3327⟩,⟨⟨Z723,Z4167,Z723,Z723⟩,Z1427,Z2364,Z3703⟩⟩,⟨⟨⟨Z275,Z3925,Z275,Z275⟩,(R u82 Z912 82),(R Z1653 u95 95),(R Z2801 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4009,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1129,(R u98 Z1942 98),Z3071⟩,⟨⟨Z628,(R Z4094 u117 117),Z628,Z628⟩,(R u18 Z1293 18),(R u98 Z2152 98),Z3452⟩,⟨Z778,Z1446,Z2446,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3848,(R u1 Z90 1),(R u1 Z90 1)⟩,Z804,Z1501,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z333,(R Z3949 u39 39),Z333,Z333⟩,(R u18 Z983 18),(R u98 Z1736 98),(R Z2910 u128 128)⟩,⟨⟨(R Z510 u66 66),Z4033,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1199,Z2028,(R Z3175 u117 117)⟩,⟨⟨Z663,Z4129,Z663,Z663⟩,Z1355,(R (R Z2299 u47 47) u61 61),Z3542⟩⟩,⟨⟨⟨Z172,Z3878,Z172,Z172⟩,Z820,Z1533,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z353,(R Z3969 u39 39),Z353,Z353⟩,Z1032,(R u34 Z1814 34),Z2958⟩,⟨⟨(R u107 Z554 107),(R Z4053 u39 39),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1225,Z2054,(R Z3225 u128 128)⟩,⟨⟨Z705,Z4149,Z705,Z705⟩,Z1401,Z2339,Z3618⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3913 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 (R u65 Z866 65) 82),Z1552,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,(R u18 Z1095 18),(R Z1899 u117 117),Z2998⟩,⟨⟨Z612,Z4075,Z612,Z612⟩,Z1265,(R u107 Z2103 107),Z3337⟩,⟨(R (R Z749 u31 31) u47 47),Z1432,Z2369,Z3733⟩⟩,⟨⟨⟨Z287,Z3930,Z287,Z287⟩,Z922,(R (R Z1657 u95 95) u128 128),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z446 65),Z4013,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1949 98),(R u59 Z3079 59)⟩,⟨⟨Z633,Z4099,Z633,Z633⟩,(R u18 Z1306 18),(R Z2166 u108 108),Z3462⟩,⟨Z782,(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3806,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z787,Z1482,(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,⟨⟨Z300,Z3936,Z300,Z300⟩,(R u115 Z952 115),(R u98 (R u65 Z1689 65) 98),Z2859⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,Z1178,Z1996,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z648,(R Z4106 u39 39),Z648,Z648⟩,(R u82 Z1323 82),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R u65 Z115 65),(R u65 Z115 65)⟩,Z809,Z1509,(R u115 Z2623 115)⟩,⟨⟨Z341,Z3957,Z341,Z341⟩,(R u82 Z999 82),(R u98 (R Z1745 u66 66) 98),(R u59 Z2916 59)⟩,⟨⟨(R Z536 u43 43),Z4040,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1211,Z2040,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z668,(R Z4136 u117 117),Z668,Z668⟩,Z1369,Z2319,Z3561⟩⟩,⟨⟨⟨Z185,Z3897,Z185,Z185⟩,Z825,Z1539,(R Z2671 u51 51)⟩,⟨⟨Z385,(R Z3976 u117 117),Z385,Z385⟩,Z1057,(R u98 Z1838 98),(R Z2964 u123 123)⟩,⟨⟨Z559,(R Z4060 u117 117),Z559,Z559⟩,Z1230,Z2060,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z715,(R Z4160 u117 117),Z715,Z715⟩,Z1412,Z2356,Z3635⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3918,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z901 82),(R (R Z1630 u31 31) u64 64),Z2756⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1113 82),(R u34 Z1918 34),Z3015⟩,⟨⟨(R Z617 u108 108),(R Z4080 u39 39),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1277,(R u34 Z2125 34),Z3380⟩,⟨Z761,Z1439,Z2376,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,Z791,(R Z1494 u95 95),Z2488⟩,⟨⟨Z317,Z3940,Z317,Z317⟩,(R u115 Z963 115),(R u34 Z1719 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z486,Z4025,Z486,Z486⟩,Z1182,(R Z2006 u111 111),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z653,(R Z4111 u39 39),Z653,Z653⟩,(R u82 Z1331 82),Z2236,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,Z813,Z1516,(R u115 Z2630 115)⟩,⟨⟨Z345,Z3961,Z345,Z345⟩,(R u82 Z1009 82),(R u107 Z1781 107),Z2944⟩,⟨⟨Z544,(R Z4045 u117 117),Z544,Z544⟩,Z1215,Z2044,Z3212⟩,⟨⟨Z694,Z4140,Z694,Z694⟩,(R (R Z1389 u95 95) u123 123),(R Z2326 u111 111),Z3594⟩⟩,⟨⟨⟨Z194,Z3902,Z194,Z194⟩,(R u18 (R u1 Z833 1) 18),Z1545,(R u115 Z2681 115)⟩,⟨⟨Z389,Z3980,Z389,Z389⟩,(R Z1074 u117 117),Z1860,Z2972⟩,⟨⟨Z588,Z4064,Z588,Z588⟩,Z1234,Z2064,Z3320⟩,⟨⟨Z720,Z4164,Z720,Z720⟩,Z1424,Z2361,Z3661⟩⟩,⟨⟨⟨Z244,Z3922,Z244,Z244⟩,(R u82 Z907 82),Z1644,Z2795⟩,⟨⟨(R u1 Z423 1),Z4004,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1120 82),(R u98 Z1936 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,Z1286,(R u34 Z2137 34),Z3399⟩,⟨(R (R Z775 u95 95) u111 111),Z1443,Z2380,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,Z1498,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z330,Z3945,Z330,Z330⟩,(R u18 Z972 18),(R u98 Z1730 98),(R Z2906 u128 128)⟩,⟨⟨Z504,Z4030,Z504,Z504⟩,Z1192,Z2011,(R u127 Z3162 127)⟩,⟨⟨Z658,Z4125,Z658,Z658⟩,(R u59 Z1345 59),(R Z2247 u43 43),Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,Z817,Z1529,(R u115 Z2639 115)⟩,⟨⟨Z349,Z3965,Z349,Z349⟩,Z1023,(R u34 Z1810 34),Z2955⟩,⟨⟨(R u107 Z548 107),Z4049,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1222,Z2051,Z3222⟩,⟨⟨Z702,Z4146,Z702,Z702⟩,(R (R Z1393 u95 95) u123 123),Z2331,Z3614⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3908,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R u65 Z859 65) 82),Z1549,Z2699⟩,⟨⟨Z399,Z3984,Z399,Z399⟩,(R u18 Z1082 18),Z1882,Z2994⟩,⟨⟨Z599,Z4070,Z599,Z599⟩,Z1259,(R u107 Z2094 107),Z3328⟩,⟨Z724,Z1428,Z2365,Z3725⟩⟩,⟨⟨⟨Z276,Z3926,Z276,Z276⟩,(R u82 Z914 82),(R (R Z1654 u95 95) u128 128),(R Z2802 u117 117)⟩,⟨⟨(R u65 Z440 65),Z4010,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1132,(R u98 Z1943 98),(R u59 Z3073 59)⟩,⟨⟨Z630,Z4096,Z630,Z630⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3456⟩,⟨Z779,Z1447,Z2450,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,Z805,Z1502,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z334,Z3951,Z334,Z334⟩,(R u18 Z984 18),(R u98 Z1737 98),(R Z2911 u128 128)⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,Z1200,Z2029,Z3177⟩,⟨⟨Z664,Z4130,Z664,Z664⟩,(R u59 Z1356 59),(R (R Z2300 u47 47) u61 61),Z3543⟩⟩,⟨⟨⟨Z174,Z3879,Z174,Z174⟩,Z821,Z1534,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z377,Z3971,Z377,Z377⟩,Z1038,(R u98 Z1826 98),(R Z2959 u123 123)⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,Z1226,Z2055,(R Z3226 u128 128)⟩,⟨⟨Z707,Z4150,Z707,Z707⟩,Z1404,Z2341,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3914,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z887 18),Z1606,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z403,Z3991,Z403,Z403⟩,(R u82 Z1103 82),(R Z1901 u117 117),Z3003⟩,⟨⟨(R Z613 u108 108),Z4076,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1267,(R u107 Z2106 107),Z3339⟩,⟨(R (R Z750 u31 31) u47 47),Z1433,Z2370,Z3735⟩⟩,⟨⟨⟨Z288,Z3931,Z288,Z288⟩,(R Z941 u51 51),Z1659,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z447 65),Z4014,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1950 98),(R u59 Z3080 59)⟩,⟨⟨Z634,Z4100,Z634,Z634⟩,(R u18 Z1308 18),(R u107 Z2211 107),Z3463⟩,⟨Z783,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,Z788,Z1490,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z305,Z3937,Z305,Z305⟩,Z960,(R u98 (R u65 Z1692 65) 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,(R Z1179 u95 95),Z1997,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z650,(R Z4107 u39 39),Z650,Z650⟩,(R u82 Z1325 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3856,(R u65 Z116 65),(R u65 Z116 65)⟩,Z810,Z1510,(R u115 Z2624 115)⟩,⟨⟨Z342,Z3958,Z342,Z342⟩,(R u82 Z1000 82),(R u107 Z1777 107),Z2922⟩,⟨⟨Z539,Z4041,Z539,Z539⟩,Z1212,Z2041,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z669,Z4137,Z669,Z669⟩,Z1370,(R Z2323 u111 111),Z3572⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3899,(R Z188 u66 66),(R Z188 u66 66)⟩,Z826,Z1540,(R u115 Z2678 115)⟩,⟨⟨Z386,Z3977,Z386,Z386⟩,Z1063,(R u98 Z1841 98),Z2965⟩,⟨⟨Z565,Z4061,Z565,Z565⟩,Z1231,Z2061,Z3317⟩,⟨⟨Z716,(R Z4161 u117 117),Z716,Z716⟩,Z1413,Z2357,Z3637⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3919,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z902 82),(R (R Z1631 u31 31) u64 64),Z2776⟩,⟨⟨(R u1 Z414 1),Z3998,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1114 82),(R u34 Z1922 34),Z3016⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,Z1280,(R u34 Z2126 34),Z3382⟩,⟨(R Z772 u111 111),Z1440,Z2377,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,Z792,(R Z1495 u95 95),(R Z2512 u51 51)⟩,⟨⟨(R Z323 u39 39),Z3942,(R Z323 u39 39),(R Z323 u39 39)⟩,Z964,(R u34 Z1720 34),Z2897⟩,⟨⟨Z489,Z4026,Z489,Z489⟩,Z1189,(R Z2008 u111 111),(R u127 Z3151 127)⟩,⟨⟨Z654,(R Z4112 u39 39),Z654,Z654⟩,(R u82 Z1332 82),Z2240,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,Z814,Z1519,(R u115 Z2632 115)⟩,⟨⟨Z346,Z3962,Z346,Z346⟩,(R u82 Z1010 82),(R u115 (R u107 Z1789 107) 115),Z2945⟩,⟨⟨(R u107 Z545 107),Z4046,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1216,Z2045,Z3213⟩,⟨⟨Z695,(R Z4143 u117 117),Z695,Z695⟩,(R (R Z1390 u95 95) u123 123),(R Z2328 u111 111),Z3595⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3903,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 (R u1 Z836 1) 18),Z1546,(R u115 Z2682 115)⟩,⟨⟨Z391,Z3981,Z391,Z391⟩,Z1076,Z1872,Z2978⟩,⟨⟨Z593,Z4066,Z593,Z593⟩,Z1235,(R Z2088 u43 43),Z3321⟩,⟨⟨Z721,Z4165,Z721,Z721⟩,Z1425,Z2362,Z3665⟩⟩,⟨⟨⟨Z247,Z3923,Z247,Z247⟩,(R u82 Z909 82),Z1646,Z2799⟩,⟨⟨(R u1 Z426 1),(R Z4007 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1121 82),(R u98 Z1937 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1288,(R u98 Z2148 98),Z3424⟩,⟨(R (R Z776 u95 95) u111 111),Z1444,Z2381,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,(R Z1499 u95 95),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z331,Z3946,Z331,Z331⟩,(R u18 Z974 18),(R u98 Z1732 98),(R Z2907 u128 128)⟩,⟨⟨(R Z506 u66 66),Z4031,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1197,Z2025,(R u127 Z3163 127)⟩,⟨⟨Z659,Z4126,Z659,Z659⟩,(R u59 Z1350 59),Z2276,Z3538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,Z818,Z1530,(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z350,Z3966,Z350,Z350⟩,Z1025,(R u34 Z1811 34),Z2956⟩,⟨⟨Z550,Z4050,Z550,Z550⟩,Z1223,Z2052,Z3223⟩,⟨⟨Z703,Z4147,Z703,Z703⟩,Z1394,Z2332,Z3615⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3909,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R u65 Z862 65) 82),Z1550,Z2710⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u18 Z1087 18),Z1887,Z2995⟩,⟨⟨Z605,Z4072,Z605,Z605⟩,Z1262,Z2096,Z3331⟩,⟨(R (R Z747 u31 31) u47 47),Z1429,Z2367,Z3726⟩⟩,⟨⟨⟨Z281,Z3927,Z281,Z281⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1655 u95 95) u128 128),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1944 98),(R u59 Z3074 59)⟩,⟨⟨Z631,Z4097,Z631,Z631⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3458⟩,⟨Z780,Z1455,(R (R Z2456 u47 47) u64 64),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3850,(R u1 Z99 1),(R u1 Z99 1)⟩,Z806,Z1503,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z335,Z3952,Z335,Z335⟩,(R u18 Z985 18),(R u98 Z1739 98),Z2912⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,Z1201,Z2030,Z3197⟩,⟨⟨Z665,Z4131,Z665,Z665⟩,(R u59 Z1357 59),(R (R Z2302 u47 47) u61 61),Z3553⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,Z822,Z1535,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z378,Z3972,Z378,Z378⟩,Z1043,(R u98 Z1828 98),(R Z2960 u123 123)⟩,⟨⟨(R u107 Z556 107),Z4056,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1227,Z2056,(R Z3227 u128 128)⟩,⟨⟨Z711,Z4152,Z711,Z711⟩,Z1406,Z2343,Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3915,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z890 18),(R Z1627 u31 31),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z404,Z3992,Z404,Z404⟩,(R u82 Z1107 82),(R Z1903 u117 117),Z3004⟩,⟨⟨(R Z614 u108 108),Z4077,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1268,Z2109,Z3341⟩,⟨Z751,Z1436,Z2371,Z3739⟩⟩,⟨⟨⟨Z293,Z3932,Z293,Z293⟩,Z948,(R u34 (R u1 Z1666 1) 34),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R u65 Z449 65),Z4016,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1161,Z1955,(R u59 Z3081 59)⟩,⟨⟨Z645,Z4102,Z645,Z645⟩,(R u82 Z1316 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3464⟩,⟨Z784,(R (R Z1473 u31 31) u61 61),(R Z2461 u64 64),Z3800⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
