import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 90119) (lf 106115288719513) (lf 16443662563) (lf 136351656640566)) (node (lf 47832447000599) (lf 56630687883271) (lf 3391773) (lf 16107044965)) (node (lf 56628003282983) (lf 1761367) (lf 3457383) (lf 56628003282983)) (node (lf 96218677297294) (lf 127558852821190) (lf 10469531676) (lf 96218677297294))) (node (node (lf 13355835527) (lf 172627352502298) (lf 112434676557187076642734132) (lf 13826023502)) (node (lf 7896026202252887867526) (lf 50033081294923) (lf 3162419) (lf 15704490090)) (node (lf 8486322024707295297670) (lf 1646745) (lf 3424627) (lf 8486322024707295297670)) (node (lf 92487031301390908245950482) (lf 132506789159081) (lf 12215148598) (lf 92487031301390908245950482))) (node (node (lf 13624500363) (lf 106115557073053) (lf 1925339) (lf 1015875)) (node (lf 981870491076804746) (lf 893005) (lf 3375425) (lf 981870491076804746)) (node (lf 7181033515) (lf 1794205) (lf 3539325) (lf 7181033515)) (node (lf 1499191) (lf 15772442795) (lf 16241279011) (lf 1499191))) (node (node (lf 14161207443) (lf 680003) (lf 3187075) (lf 131955757547606)) (node (lf 1400995) (lf 1728595) (lf 3490135) (lf 1400995)) (node (lf 15906218155) (lf 860261) (lf 113259898847256) (lf 15906218155)) (node (lf 66524279136309) (lf 1974385) (lf 131953073193006) (lf 66524279136309)))) (node (node (node (lf 1204359) (lf 106115288703129) (lf 16309182643) (lf 113262583201856)) (node (lf 100615582834835) (lf 127008023060679) (lf 3195173) (lf 16643981413)) (node (lf 56628540137479) (lf 1540282755446259734) (lf 3457387) (lf 56628540137479)) (node (lf 132503030849705) (lf 127008761233574) (lf 119857237147676) (lf 132503030849705))) (node (node (lf 891803995751956615) (lf 4362575925) (lf 2039929) (lf 14631329882)) (node (lf 1269787) (lf 58829979607051) (lf 3424567) (lf 136355683172466)) (node (lf 7046897705) (lf 50033349713947) (lf 3252619) (lf 7046897705)) (node (lf 819754100241744018) (lf 1925227) (lf 1597603) (lf 819754100241744018))) (node (node (lf 113811198697611) (lf 1441222253865304120) (lf 14020102025498824900668) (lf 15369617486)) (node (lf 103914386186389) (lf 1679501) (lf 3506497) (lf 103914386186389)) (node (lf 96218878664843) (lf 6376087631) (lf 3441023) (lf 96218878664843)) (node (lf 1396146674501828630) (lf 68726792478797) (lf 1335420) (lf 1396146674501828630))) (node (node (lf 15944596496403) (lf 1728707) (lf 3416479) (lf 14630559834)) (node (lf 1384611) (lf 50033618214931) (lf 3440987) (lf 1384611)) (node (lf 15906349229) (lf 1908965) (lf 15369175064) (lf 15906349229)) (node (lf 31339772715033) (lf 16175169768) (lf 105565330604086) (lf 31339772715033)))) (node (node (node (lf 1335435) (lf 136902151184537) (lf 68727597867123) (lf 15369502784)) (node (lf 118209782161559) (lf 127008023044231) (lf 3326245) (lf 128658296356966)) (node (lf 127005875314855) (lf 14430036119) (lf 3285391) (lf 127005875314855)) (node (lf 864788446912544936) (lf 66528037642281) (lf 128653330300956) (lf 864788446912544936))) (node (node (lf 2885902347) (lf 4094074909) (lf 1693423836756607032) (lf 15436636262)) (node (lf 6107144219) (lf 120410282221707) (lf 3211577) (lf 6107144219)) (node (lf 12416589993) (lf 12765570287405265141786) (lf 3449251) (lf 12416589993)) (node (lf 4094107701) (lf 1630362445917470762) (lf 14630469667) (lf 4094107701))) (node (node (lf 13892968591) (lf 106115490054320) (lf 25636634718) (lf 133054732320846)) (node (lf 1261710) (lf 13893189830) (lf 3293509) (lf 1261710)) (node (lf 1053936882281627786) (lf 106993846205060452603936802) (lf 85772107743256) (lf 1053936882281627786)) (node (lf 100617327796375) (lf 110016382146554406048989228) (lf 13087653934) (lf 100617327796375))) (node (node (lf 99516339626131) (lf 1679555) (lf 3547567) (lf 131956025983066)) (node (lf 1482921) (lf 120410953375891) (lf 3318163) (lf 1482921)) (node (lf 20267261990) (lf 57731273482279) (lf 133051108442136) (lf 20267261990)) (node (lf 66524816023593) (lf 16175136944) (lf 117659958689846) (lf 66524816023593)))) (node (node (node (lf 873787397950750854) (lf 4094058523) (lf 68727329415221) (lf 133053792796736)) (node (lf 12282159239) (lf 1646791) (lf 3408175) (lf 15436054630)) (node (lf 127005875298439) (lf 2040023) (lf 3482023) (lf 127005875298439)) (node (lf 3691421747) (lf 132506789404841) (lf 10469998620) (lf 3691421747))) (node (node (lf 11476787339) (lf 8389107741) (lf 16712016057) (lf 16107724912)) (node (lf 10537361547) (lf 8043708269824413548682) (lf 3473723) (lf 10537361547)) (node (lf 3154485291) (lf 1794203) (lf 3375485) (lf 3154485291)) (node (lf 12685090997) (lf 130307900334251) (lf 15704342563) (lf 12685090997))) (node (node (lf 3422773267) (lf 12953518256) (lf 8658034801) (lf 14362124374)) (node (lf 352291) (lf 113813011087502) (lf 3359063) (lf 352291)) (node (lf 7315234859) (lf 8634112179769926238370) (lf 100065759117336) (lf 7315234859)) (node (lf 100617260679318) (lf 132507057873069) (lf 11677769774) (lf 100617260679318))) (node (node (lf 30238247673875) (lf 125358017413314) (lf 3375385) (lf 15435874405)) (node (lf 1876149) (lf 1089990970752647314) (lf 3309923) (lf 1876149)) (node (lf 96218744414351) (lf 1612345298024710182) (lf 10940022812) (lf 96218744414351)) (node (lf 106115288719541) (lf 1666395641519816786) (lf 126456051843126) (lf 106115288719541))))) (node (node (node (node (lf 286727) (lf 136902151184567) (lf 16443662515) (lf 12214829110)) (node (lf 47832446984211) (lf 118211393167559) (lf 3490077) (lf 16108003440)) (node (lf 30239724199943) (lf 52232641470487) (lf 3342697) (lf 30239724199943)) (node (lf 106114751783085) (lf 127558852821158) (lf 13087506460) (lf 106114751783085))) (node (node (lf 11208417415) (lf 172627352436762) (lf 136905641320629) (lf 14362001475)) (node (lf 1253401) (lf 58829979639883) (lf 3326259) (lf 133057014022256)) (node (lf 1384489) (lf 2039961) (lf 3506547) (lf 1384489)) (node (lf 100617462112403) (lf 8855486620552901755048) (lf 12885426211) (lf 100617462112403))) (node (node (lf 112161729912970) (lf 103915929829532) (lf 16242262234) (lf 1597564)) (node (lf 1286173) (lf 1679563) (lf 3408193) (lf 1286173)) (node (lf 58827026554891) (lf 1679517) (lf 3359103) (lf 58827026554891)) (node (lf 31339772796967) (lf 1062978719843958954) (lf 16241680498) (lf 31339772796967))) (node (node (lf 12013756563) (lf 811075) (lf 3293443) (lf 133055269191766)) (node (lf 1466531) (lf 50033618231379) (lf 3539287) (lf 1466531)) (node (lf 12685025453) (lf 893029) (lf 117657945423896) (lf 12685025453)) (node (lf 35737953558569) (lf 7584194665) (lf 133052584837166) (lf 35737953558569)))) (node (node (node (lf 1335431) (lf 136902151184565) (lf 133605898215603) (lf 117660629778496)) (node (lf 10268893319) (lf 127008023109831) (lf 3227941) (lf 16644874360)) (node (lf 88859811084653856798556166) (lf 12617996332616565440534) (lf 3244397) (lf 88859811084653856798556166)) (node (lf 132504104607919) (lf 1908841) (lf 10469810204) (lf 132504104607919))) (node (node (lf 204807) (lf 4362575917) (lf 66528306077753) (lf 1597541)) (node (lf 1946378259) (lf 120410416455883) (lf 3473719) (lf 16241361010)) (node (lf 11879653543) (lf 1558297154224275530) (lf 3375481) (lf 11879653543)) (node (lf 1089970077883973778) (lf 59930565173291) (lf 13825761358) (lf 1089970077883973778))) (node (node (lf 11745222791) (lf 175930450911292) (lf 1711438235534524476) (lf 126457662455886)) (node (lf 846763051944411276) (lf 1695823) (lf 3522881) (lf 846763051944411276)) (node (lf 129204361732267) (lf 6376054863) (lf 3473791) (lf 129204361732267)) (node (lf 1396146674501730326) (lf 68726792478765) (lf 100067235512366) (lf 1396146674501730326))) (node (node (lf 29139004497941) (lf 1859779) (lf 3449251) (lf 15369715802)) (node (lf 1417379) (lf 63227757748243) (lf 3473755) (lf 1417379)) (node (lf 1433647) (lf 1941733) (lf 126454038577176) (lf 1433647)) (node (lf 66524279136297) (lf 132506990739632) (lf 12214362166) (lf 66524279136297)))) (node (node (node (lf 1597579) (lf 9150418326558640242840) (lf 66528306159701) (lf 126456722931776)) (node (lf 12282159251) (lf 7896134315035445444742) (lf 3162407) (lf 131956831289446)) (node (lf 100617059360903) (lf 118211661586583) (lf 3375473) (lf 100617059360903)) (node (lf 1080961229026328744) (lf 13282196226605860028456) (lf 131951865233436) (lf 1080961229026328744))) (node (node (lf 5033517067) (lf 8389107765) (lf 1693423836756508728) (lf 15704342595)) (node (lf 6107127827) (lf 129207314800843) (lf 3359035) (lf 6107127827)) (node (lf 15637815465) (lf 14698569883) (lf 3539321) (lf 15637815465)) (node (lf 12416622771) (lf 1630362445917274154) (lf 14631067738) (lf 12416622771))) (node (node (lf 927837190347636870) (lf 106115490054320) (lf 8658067577) (lf 136353267253326)) (node (lf 1228942) (lf 113813011087502) (lf 3342661) (lf 1228942)) (node (lf 1053937981793255562) (lf 106994141352965631956762658) (lf 10200834072) (lf 1053937981793255562)) (node (lf 101167352135846) (lf 110016824868412175078228012) (lf 113261375242286) (lf 101167352135846))) (node (node (lf 98966248267922) (lf 1679561) (lf 3383707) (lf 133055537627226)) (node (lf 1876137) (lf 133605092909203) (lf 3514795) (lf 1876137)) (node (lf 166029410254886) (lf 1612345848116297798) (lf 136349643374616) (lf 166029410254886)) (node (lf 66524816023577) (lf 132506990739632) (lf 119858981978166) (lf 66524816023577)))) (node (node (node (lf 1105927) (lf 4093992987) (lf 68727597867093) (lf 136352327729216)) (node (lf 14429642887) (lf 15638012103) (lf 3440943) (lf 131957099724906)) (node (lf 6715398561535624495238) (lf 1761433) (lf 3539313) (lf 6715398561535624495238)) (node (lf 7717953587) (lf 136904835915945) (lf 11677319203) (lf 7717953587))) (node (node (lf 13624270987) (lf 68723839311901) (lf 136905574121656) (lf 16241279043)) (node (lf 14698127515) (lf 8634058123378647646346) (lf 3506491) (lf 14698127515)) (node (lf 58827026571307) (lf 120410684874907) (lf 3391869) (lf 58827026571307)) (node (lf 16443187381) (lf 15906726091) (lf 15704809578) (lf 16443187381))) (node (node (lf 10403094675) (lf 1597507) (lf 8658034753) (lf 15369683030)) (node (lf 417827) (lf 647245) (lf 3408215) (lf 417827)) (node (lf 7315365933) (lf 8929260084949279064226) (lf 105563317338136) (lf 7315365933)) (node (lf 1515577) (lf 132507057627309) (lf 15369355310) (lf 1515577))) (node (node (lf 47830433718291) (lf 1630279) (lf 3408153) (lf 15436914790)) (node (lf 1026919682631073954) (lf 7852433491) (lf 3342691) (lf 1026919682631073954)) (node (lf 96768768688294) (lf 128108608643271) (lf 95667980976156) (lf 96768768688294)) (node (lf 101717107974297) (lf 1666395641519816754) (lf 128655075131446) (lf 101717107974297))))) (node (node (node (node (lf 9518817198302440800262) (lf 101717107875993) (lf 134706483716275) (lf 12885450816)) (node (lf 47832446984199) (lf 127007486189767) (lf 3522845) (lf 16241279077)) (node (lf 56628540203047) (lf 1540282755446358086) (lf 3359083) (lf 56628540203047)) (node (lf 132503030849709) (lf 1044962122311188646) (lf 113260167282716) (lf 132503030849709))) (node (node (lf 13355901063) (lf 172626681348122) (lf 134706416615604) (lf 14362894422)) (node (lf 1261038683667218452) (lf 50033081278475) (lf 3359031) (lf 136355548954736)) (node (lf 3825541159) (lf 136353804779672) (lf 3277173) (lf 3825541159)) (node (lf 133602945179827) (lf 9150634525732254580904) (lf 12886237248) (lf 133602945179827))) (node (node (lf 11745222795) (lf 1581121) (lf 70926889558125) (lf 117661569302606)) (node (lf 1279055281468424212) (lf 15906480331) (lf 3440961) (lf 1279055281468424212)) (node (lf 7181000715) (lf 14631403676) (lf 3383707) (lf 7181000715)) (node (lf 31339772698647) (lf 1941613) (lf 16644333688) (lf 31339772698647))) (node (node (lf 14161240211) (lf 1630403) (lf 3326211) (lf 136353804124246)) (node (lf 1859747) (lf 63228026200147) (lf 3359067) (lf 1859747)) (node (lf 11879686285) (lf 958565) (lf 119856968712216) (lf 11879686285)) (node (lf 35737953558553) (lf 1657395039200706664) (lf 136351119769646) (lf 35737953558553)))) (node (node (node (lf 1597575) (lf 106115288604825) (lf 1099011914909499570) (lf 119859653066816)) (node (lf 12282175639) (lf 118211393151111) (lf 3260709) (lf 1015909)) (node (lf 100617059377319) (lf 14430134471) (lf 3309933) (lf 100617059377319)) (node (lf 132504104607917) (lf 66528037642343) (lf 15369207836) (lf 132504104607917))) (node (node (lf 335897) (lf 4362575901) (lf 1693423836756607080) (lf 1876163)) (node (lf 50029725442067) (lf 129206509478091) (lf 3506487) (lf 16644014200)) (node (lf 12416524455) (lf 1558297154224275482) (lf 3408249) (lf 12416524455)) (node (lf 1482805) (lf 59930564976683) (lf 14362001443) (lf 1482805))) (node (node (lf 13892706439) (lf 175930450911288) (lf 1711438235534458940) (lf 128656685744206)) (node (lf 10335993998) (lf 1504253957890457670) (lf 3547567) (lf 10335993998)) (node (lf 129204361715851) (lf 1859683) (lf 3506559) (lf 129204361715851)) (node (lf 1396146124410372118) (lf 68727060930637) (lf 105564793733166) (lf 1396146124410372118))) (node (node (lf 46731190542357) (lf 1459221260487196738) (lf 3482023) (lf 126458467762266)) (node (lf 1482915) (lf 63228026183699) (lf 3490139) (lf 1482915)) (node (lf 166029410254886) (lf 2007269) (lf 128653061865496) (lf 166029410254886)) (node (lf 66524279136281) (lf 132506990739632) (lf 13087719478) (lf 66524279136281)))) (node (node (node (lf 1335443) (lf 9150449853405299277976) (lf 66528306159669) (lf 128655746220096)) (node (lf 14429642899) (lf 8486430125394151096454) (lf 3326251) (lf 133056342933606)) (node (lf 127005875364007) (lf 118211594469526) (lf 3441009) (lf 127005875364007)) (node (lf 1080969475564863656) (lf 136905372803303) (lf 133051376877596) (lf 1080969475564863656))) (node (node (lf 9597722763) (lf 4094009373) (lf 16712114409) (lf 15705071722)) (node (lf 6107127819) (lf 120410416439435) (lf 3391803) (lf 6107127819)) (node (lf 15637881001) (lf 1794251) (lf 3187075) (lf 15637881001)) (node (lf 12685058227) (lf 1630361895557480490) (lf 15435874339) (lf 12685058227))) (node (node (lf 1204243) (lf 12953551032) (lf 8658067569) (lf 13825441870)) (node (lf 10335993998) (lf 13893189774) (lf 3457359) (lf 10335993998)) (node (lf 1417261) (lf 106994141370980030466244642) (lf 10939990040) (lf 1417261)) (node (lf 101167352135830) (lf 110016824881924623227781164) (lf 117659421818926) (lf 101167352135830))) (node (node (lf 98966516703378) (lf 1876169) (lf 3178773) (lf 136354072559706)) (node (lf 1482925) (lf 981902380672499858) (lf 3162467) (lf 1482925)) (node (lf 97318524510351) (lf 1612345848116297766) (lf 10201563160) (lf 97318524510351)) (node (lf 66524279021593) (lf 1990771) (lf 12214640694) (lf 66524279021593)))) (node (node (node (lf 10134610055) (lf 3422904347) (lf 68727597867061) (lf 12885917760)) (node (lf 14429905047) (lf 1908937) (lf 3457327) (lf 133056611369066)) (node (lf 8486285992611741450374) (lf 16711868569) (lf 3359091) (lf 8486285992611741450374)) (node (lf 3691405331) (lf 136905372803273) (lf 11678277678) (lf 3691405331))) (node (node (lf 11476885643) (lf 68723570745373) (lf 1990891) (lf 16241942642)) (node (lf 14698111123) (lf 1679437) (lf 3522875) (lf 14698111123)) (node (lf 7181017131) (lf 14698569883) (lf 3416479) (lf 7181017131)) (node (lf 12685058197) (lf 15906726059) (lf 16107044899) (lf 12685058197))) (node (node (lf 10403111059) (lf 581699) (lf 8657969217) (lf 126458199326806)) (node (lf 811043) (lf 925775) (lf 3424599) (lf 811043)) (node (lf 11879686315) (lf 8929278099347788546210) (lf 10201096216) (lf 11879686315)) (node (lf 35737953558581) (lf 1067481769849749676) (lf 126455514972206) (lf 35737953558581))) (node (node (lf 30238247673863) (lf 56630687948871) (lf 3490073) (lf 15704342629)) (node (lf 1368103) (lf 5704933397) (lf 3359079) (lf 1368103)) (node (lf 96768768688270) (lf 128108608413863) (lf 100066027552796) (lf 96768768688270)) (node (lf 136901614297269) (lf 1666395641519685682) (lf 131953610063926) (lf 136901614297269))))) (node (node (node (node (lf 1138823) (lf 136901614297257) (lf 16309313715) (lf 13087801408)) (node (lf 10268893331) (lf 113812943986823) (lf 3178789) (lf 16242221170)) (node (lf 56628003266567) (lf 1540282755446358038) (lf 3391851) (lf 56628003266567)) (node (lf 106114751783081) (lf 127558852591782) (lf 117658213859356) (lf 106114751783081))) (node (node (lf 13356032135) (lf 1548349) (lf 136355885383860) (lf 14630469699)) (node (lf 101165338640532) (lf 58829174300683) (lf 3408183) (lf 16107143280)) (node (lf 7046766631) (lf 1794139) (lf 3342709) (lf 7046766631)) (node (lf 133602945163411) (lf 9150666052578913616040) (lf 1597475) (lf 133602945163411))) (node (node (lf 13892706443) (lf 1441222253865304120) (lf 1711438235534524524) (lf 119860592590926)) (node (lf 156134677913626) (lf 1941709) (lf 3473729) (lf 156134677913626)) (node (lf 90068884478223274941366282) (lf 6376087639) (lf 3408255) (lf 90068884478223274941366282)) (node (lf 1396146674501828646) (lf 68727060930667) (lf 1015843) (lf 1396146674501828646))) (node (node (lf 14161436819) (lf 1663171) (lf 3350935) (lf 14362312790)) (node (lf 10773348927599370633250) (lf 63228026216531) (lf 3391835) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 1876195) (lf 10201374744) (lf 15906250925)) (node (lf 66524816023607) (lf 132507057856689) (lf 11677958190) (lf 66524816023607)))) (node (node (node (lf 1204363) (lf 136902151184553) (lf 2007157) (lf 12885729344)) (node (lf 14429659287) (lf 127007486173319) (lf 3309861) (lf 1876092)) (node (lf 127005338443943) (lf 14430134423) (lf 3342701) (lf 127005338443943)) (node (lf 132504104607913) (lf 66527500754985) (lf 126454307012636) (lf 132504104607913))) (node (node (lf 1138699) (lf 8389140541) (lf 13872528070710125199416) (lf 15435874371)) (node (lf 1946378251) (lf 113813212455051) (lf 3522871) (lf 1946378251)) (node (lf 15637749927) (lf 1558297154224209946) (lf 3424633) (lf 15637749927)) (node (lf 7852171315) (lf 1630362445917470794) (lf 14362632278) (lf 7852171315))) (node (node (lf 113811198697607) (lf 106115557171377) (lf 1056863) (lf 131955220676686)) (node (lf 1261718) (lf 113813078204559) (lf 3178821) (lf 1261718)) (node (lf 783720904639398026) (lf 63229100089443) (lf 3539327) (lf 783720904639398026)) (node (lf 101717107859607) (lf 68727060930605) (lf 11677491246) (lf 101717107859607))) (node (node (lf 10182981059645553156114) (lf 1646787) (lf 3514795) (lf 128657491050586)) (node (lf 1417385) (lf 133605361377491) (lf 3539291) (lf 1417385)) (node (lf 20267261994) (lf 1892455) (lf 131951596797976) (lf 20267261994)) (node (lf 66524816023605) (lf 16175169712) (lf 113261912113206) (lf 66524816023605)))) (node (node (node (lf 1597587) (lf 4094058539) (lf 68727329415253) (lf 131954281152576)) (node (lf 118209782145171) (lf 8486466154191170060422) (lf 3359023) (lf 136354877866086)) (node (lf 127005338427527) (lf 1761481) (lf 3457393) (lf 127005338427527)) (node (lf 1466419) (lf 132506789404873) (lf 136349911810076) (lf 1466419))) (node (node (lf 10403045515) (lf 8389107757) (lf 16712114361) (lf 16107044931)) (node (lf 10537361555) (lf 129206509461643) (lf 3440955) (lf 10537361555)) (node (lf 1400875) (lf 14698504347) (lf 3219847) (lf 1400875)) (node (lf 16443154611) (lf 15906726115) (lf 15436374118) (lf 16443154611))) (node (node (lf 1812127763) (lf 12953551024) (lf 8658067521) (lf 119861129461846)) (node (lf 319523) (lf 13893157006) (lf 3490127) (lf 319523)) (node (lf 4094009387) (lf 133606435250403) (lf 95667712540696) (lf 4094009387)) (node (lf 101167352037526) (lf 132507057873101) (lf 119858445107246) (lf 101167352037526))) (node (node (lf 1237015) (lf 1876173) (lf 3293461) (lf 14630748250)) (node (lf 1876141) (lf 1089988771729391762) (lf 3260771) (lf 1876141)) (node (lf 97318524477583) (lf 1612345848116068390) (lf 10469269532) (lf 97318524477583)) (node (lf 94298575369917379513745432) (lf 64329148424243) (lf 15369420854) (lf 94298575369917379513745432)))) (node (node (node (lf 11208351879) (lf 172627352502314) (lf 112434528969722038816768052) (lf 13825065027)) (node (lf 118209782145159) (lf 1663051) (lf 3522863) (lf 136355146301546)) (node (lf 8486322021408760414342) (lf 2040009) (lf 3391859) (lf 8486322021408760414342)) (node (lf 7717969971) (lf 136905372803241) (lf 12214255651) (lf 7717969971))) (node (node (lf 13624369291) (lf 106115557138589) (lf 1990875) (lf 16644595832)) (node (lf 14698111115) (lf 7315497035) (lf 3350935) (lf 14698111115)) (node (lf 3154468875) (lf 1794253) (lf 3441021) (lf 3154468875)) (node (lf 16443220149) (lf 15772442827) (lf 16107462768) (lf 16443220149))) (node (node (lf 12013723795) (lf 614467) (lf 3162371) (lf 128657222615126)) (node (lf 1368227) (lf 925773) (lf 3473751) (lf 1368227)) (node (lf 12684992683) (lf 827491) (lf 13087473688) (lf 12684992683)) (node (lf 31339772813337) (lf 1080994217999302828) (lf 128654538260526) (lf 31339772813337))) (node (node (lf 47830433718279) (lf 47834057990151) (lf 3522841) (lf 15705350250)) (node (lf 30239724216359) (lf 7852433429) (lf 3424615) (lf 30239724216359)) (node (lf 96768768655502) (lf 127008828350631) (lf 105563585773596) (lf 96768768655502)) (node (lf 106115288719529) (lf 1666395090623021106) (lf 133053121708086) (lf 106115288719529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a357c36307a5 0xb52358c4ff0a62 0x151426046b38072 0x132e23884ca8d6b) (w 0x131435bc5310a5d 0x14bc29885148d73 0x14be1ab83808a2b 0x10b235dc545092d)) (q (w 0x150c22846bd871a 0x151429546bf88e6 0x1b0e2a285428d83 0x1402259c5450965) (w 0x1b1e1bc86c588da 0x1144361c6c30a55 0x125a365c6bd0d93 0x1b0425246cd8d6a))) (q (q (w 0x1b3e0ed81d48d83 0xe9a368c28b05a1 0xdc16a46d3825e 0x122c294850a8dab) (w 0x4140b643d387a6 0x142e00f82d68917 0x164a294c54d08a1 0x4140b846d7845a)) (q (w 0x1b6e028817e8db3 0x128236ec14102dd 0x27406a44a18a6a 0xa6c1be83a48dbf) (w 0x1b8e11782468dc3 0x11220ddc1bb084d 0x1b96229841d0466 0xf92373c39107c9)))) (q (q (q (w 0xf1c1c684330a2a 0x6cc0d4451588a6 0x1bae25984c08dd3 0xe54376c1150705) (w 0x185c2e685e90c26 0x23c06946ef8c36 0x1bce02880d08de3 0x1bd631285af0031)) (q (w 0x1a2a37bc51909a9 0x63c12c46f98646 0x135e27984d68df7 0x130a37ec46b0951) (w 0x139237fc53b0a7a 0x11bc25d47018a8a 0x1c1629e84b48e07 0x62381c70309d9))) (q (q (w 0x14e22d9c6290b66 0xd1c33347078e02 0x190c00c47098cee 0x169400c470b8b92) (w 0x58c121470d8c0e 0x134a387c25504b2 0x1c46248826d08ce 0x95a2a4c54908a1)) (q (w 0x144323471382ce 0xd2c32b47158bae 0x11c32347178692 0x11b424e47198b66) (w 0x1c7626381710e37 0x17ca38fc6bb0a71 0x19aa390c5f1068e 0x62391c65b068e))))) (q (q (q (q (w 0x1292392c0bd017e 0x1ae421847278a8a 0x1cae39384c08e53 0x11bc256472d8396) (w 0x137629884dc88df 0x14ac26cc54509b1 0x1cc621883090e5f 0x16862f685a10031)) (q (w 0x114424e85190a95 0x29a399c171093b 0x127a39ac201011a 0x1cde0b8849f88e2) (w 0x60c12b473989c6 0x17c40f386648e77 0x4540ec473d8c16 0x1d0629e853a8e7f))) (q (q (w 0x3423a1c1330875 0x60c07d4745808e 0x1a3c2e485e70e8f 0x1d2e028817c8e93) (w 0x1d263a481870bcd 0x16be32d85af01f5 0x3ea3a6c4cf04d9 0x12422e4c68f0b92)) (q (w 0x342233c0e708ce 0x21c0674491808a 0x1d1e0c387468e9f 0x7623a8c0470e19) (w 0x3523a9c0df01c6 0x1d443044755808a 0x99413483148ea3 0x1d6602880d48eaf)))) (q (q (q (w 0x39a3adc18b04a5 0x1c1425343d387a6 0x1d7e0e682210ebb 0x33a3b0c71d0495) (w 0x14f42734763817a 0xcb43b3c4db0ecb 0x115c229861a8ed3 0x1a641ca86a68ed7)) (q (w 0x1dbe14582d68edb 0x1dc62f3818b0d4d 0x1dce22c845d0c35 0x1dd633083950cb9) (w 0x1dde02882c305a9 0x15ba3bcc18d04ad 0x74a3bdc57508aa 0xa5a3bec0df01c6))) (q (q (w 0xb0c13c477f84ca 0x1e0e168878184ce 0x4543a381b503a5 0x32403a47478efa) (w 0x1cd406781bd00b6 0x1d61008255011a 0x19b2064c1150301 0x1df634a873585ce)) (q (w 0x1e16117822d0b31 0x114412586b50a85 0x1e26116858e8f0f 0x18623c5c22d0b29) (w 0x179a3c6c60d05ce 0xe223c7c57b0476 0x5ea3c8c26504d6 0x1e4e0c283ef02c2)))))) (q (q (q (q (q (w 0x1e36220843d0f19 0x16762ce85d10031 0x1d4e3ab87530031 0x16ae31085ab0031) (w 0x15323cac0df0239 0xdb421d454d89e6 0xa741f8479786d2 0x145e23685168f33)) (q (w 0xb5a282c5450a09 0x504111428f851e 0x3d4109479b8472 0x1c74126479d81de) (w 0x14823cfc105089e 0x113c12645218a62 0x1e8e2a2851c8f43 0xfc23d2c3c507dd))) (q (q (w 0x4c40c847a7826a 0x99413382d08f53 0x112c37f82488f57 0x17cc082866c8f5b) (w 0x1ec629e84a68f5f 0x6e412147b38a3e 0x1ede29584328f6b 0x1ee604d80950031)) (q (w 0xf723ddc3ef0cc1 0x9416b47bd86d6 0x1f063a0852c8f7f 0x1f0e12486eb0441) (w 0x121c3e2c53508bd 0x50c3e3c0e7000a 0x104c218413b8276 0x104e29e851e8287)))) (q (q (q (w 0x1ece1fd87b30391 0x1474239852b0861 0x1b0421847c9889e 0xff418181c90f97) (w 0x5ca181c44f0f92 0xf141f447c98282 0x16e02d80a68f9b 0x1f3e0b786cd0495)) (q (w 0x117e230845f0009 0xfc2230c2b505a9 0x9c16b47d18316 0x1f5620883fc8fa7) (w 0x10ca3ebc71b02d9 0x1e82360c1cb0d82 0x1f6625284730982 0x12623edc15d02a1))) (q (q (w 0x1f7e25a87dd8a7a 0x15ca3f0c22f0495 0x88a3f1c1e503ce 0x8bc12486eb8dd6) (w 0x90c12947e5889e 0x3bc07887e7831e 0x1fae0a085e48fd3 0x112a238c4710979)) (q (w 0x1dc06a44bd8472 0x1fbe02882d48fdb 0xd6a3f8c10506f1 0x14e21adc0e506ce) (w 0x13406947f38966 0xc0e20883028feb 0x10ca3fbc1e70499 0x8b43e147f9871a))))) (q (q (q (q (w 0xffa3e1c19f089e 0xe406847fb833e 0x1cac0e447fd807a 0x1f7428f472b8492) (w 0x1d763ae821e8a3f 0x5f2284c5190a11 0x5f23ffc15f02c6 0x67c11048018256)) (q (w 0x20160a083b29007 0x87a403c53d0a0d 0xe5c1f4480988e2 0x5bc3ee85069017) (w 0x4140e34507876a 0x11a424c816e8fbb 0x203e2088654901b 0x204602680510b39))) (q (q (w 0x72a3fcc44f0ff1 0xf1c226481381fa 0xd2c1688608902b 0xfa430b48178c16) (w 0xcfc14c82789033 0xd1c30686110c0e 0x186a40dc8170c16 0xcd440d481d83da)) (q (w 0x206e30583470c1a 0x207e18a828304f1 0x62410c2990529 0x9e2411c03f00ca) (w 0x209e1618825862e 0x20a640d86110c0e 0x352285c0270a15 0x20a4169433b8676)))) (q (q (q (w 0x185a415c027003e 0xcf406a482d85ba 0x20ac30483490c1a 0x7c0118027062a) (w 0x1c94067433d9036 0x181c1a4860d013a 0x20be19e881b0b4a 0x33a27fc53109fd)) (q (w 0x752298c81b013a 0x18c418c795025a 0x274304875100a2 0xc54145853105aa) (w 0x20bc304833d1052 0xb52298c81b013a 0x1943a886091052 0x20ce417833d0a62))) (q (q (w 0x47241ac28b05b1 0x19c0ea812d0da2 0x20cc06a875100a2 0x206c2d2809d0a62) (w 0x20bc304833d1052 0xcf619f8278823b 0xc52298c2390afd 0x482417c023004e)) (q (w 0x1b4408e85a50fde 0x9c16948339036 0x206a419c833003e 0xcfc13c8837862e) (w 0x20cc30483490c1a 0x1d42419c6110c0e 0x207a3a8c609009a 0x3544118151055a))))))) (q (q (q (q (q (q (w 0x181c0be80410f72 0x20cc40d85a50c22 0x48408f80ef0256 0x47440d85a50516) (w 0x1c9406a481f804e 0xc4430385a5004e 0x207c30483490c1a 0xb3c41047259036)) (q (w 0xfa4416481f804e 0xa241be8279058a 0x1c941678609103e 0x20cc40d86110c0e) (w 0xbc404a83148513 0xe02392c2891036 0xbcc13c82ad06ba 0x1ee408d8315025e))) (q (q (w 0x18341a4860900a2 0xa2408e86110e4a 0x1694419803b0032 0x206c18b881b0c0e) (w 0xd24392860c903f 0x207c09080510c12 0x1694303803b0032 0x35208ec833023a)) (q (w 0xb5c3044121817a 0x1ee4090860d0692 0x6408e82891036 0xb5a090c6070b4a) (w 0x9e208ec11d0512 0x181c1a4860d0562 0x20cc09088370c22 0x48408e86088243)))) (q (q (q (w 0xdd41d583e4823b 0x20ac08e412182da 0x206c19d882e8513 0x474011801f1066) (w 0xa2430483490c1a 0x1fe41c58818823b 0x4cc1d242898866 0x17a2158c3e907de)) (q (w 0xcee0ed81ed03ae 0x9e21d5c28d0629 0x1ec42734725863e 0x12d640684b489cf) (w 0xd3c239851d07f1 0xe2421886130a56 0x187430a835d0822 0x181c227833b0882))) (q (q (w 0x186408e85a50c22 0xc6430d855b05c2 0x205c18a82ef0636 0x20a4168451d9052) (w 0x147430683490c12 0xcfc13c82990a3b 0x1ec630686110c0e 0x14b4234853b0979)) (q (w 0xa2225ec43108d3 0xf0c30a4289889e 0xde409b8141069a 0x11cc24b84fd02e6) (w 0x186c19d82890a56 0xc6c18c82c70ab6 0x4743088607104a 0x184c3f785cd04f6))))) (q (q (q (q (w 0x147430488290da2 0x1ec41a3860b0692 0xcee03180ce8513 0x4142f4849783b2) (w 0x173408e87510512 0x182436886130fde 0x1ec41a3860b0692 0xd2430482d51052)) (q (w 0x10c208ec8290f62 0xd3c30a42898822 0xcfc41244fd8c26 0x1ec630886070a3b) (w 0x20362d286070f71 0x144c24d85010241 0x12ac239846b08da 0xe340e584a50952))) (q (q (w 0x486082844f03da 0xc4441282af05a5 0x181c3dc86090c22 0x2541a487510b4a) (w 0x47608e87b10c1a 0xeca169c14d0301 0xa64168446b8a12 0x1834414833f04f2)) (q (w 0x182c1a583470c12 0x4763038611023a 0x1132236c26505a1 0x5041e3816f0e3e) (w 0x5a43894473889e 0x12a602882d8894b 0x14062d983470de9 0x18c2d2c83103b1)))) (q (q (q (w 0x62389c093019e 0x19aa2aac55f0aaa 0x95a38fc6490692 0x64c3d8c2590372) (w 0x11323dcc0f101ea 0x1f1426748178a72 0xac3e2c26d000a 0x2066052806d00d2)) (q (w 0x1ba40d481b504a9 0x6640ce87c68dd3 0x207e0df84269037 0x208632983490ce9) (w 0x16aa074c0e90031 0x84a411c5b30692 0x20a612b82550262 0x20ae2f983490bdd))) (q (q (w 0x20be2b083490ac9 0x1912418c2730649 0x20ce38b8647068e 0x34441bc05d01a5) (w 0x196c1a586489073 0x16ac1a586f49077 0x20fe0ff8254907b 0x952388c71101cd)) (q (w 0x88a420c25902c6 0xd2c31044b5896a 0x210e19f82790c4a 0x2116326834b0cbd) (w 0x211e2e9834b0ba9 0x2126330834b0c9d 0x19c433781210ce9 0x4862eb85650cda)))))) (q (q (q (q (q (w 0x212e32b80b10b0d 0x213632e83470cd9 0x213e2ea83470bad 0x21462b183470ac9) (w 0x19c2429c44f1029 0xd6242ac661068e 0xa64149435986ce 0x216615982d090af)) (q (w 0x10c242dc1a303a9 0x1044361c4510d86 0x217e3b2854690bb 0x722430c4510656) (w 0xb9c0cf832d09ce 0xa8415287c489cf 0x115c11d8248854b 0x116c394824890c7))) (q (q (w 0xf7616383dc8e53 0xeba432c18f07d5 0xe541f84867878e 0x21ae190827890d3) (w 0xf72436c1f30499 0x21be1f883e902ce 0x15162a2851307c9 0x602438c28b0629)) (q (w 0xfc36a48019002 0x21ce05d80d08dab 0x724237c46f09c1 0x134e269826c90eb) (w 0x138243bc12b0f29 0x11422a6c4510a9a 0x14f42a348798a8e 0x21ee22885478a76)))) (q (q (q (w 0x1bfc226487d888e 0x138243fc22f0492 0x151c22644e189e6 0x11c42a7454788a2) (w 0x89622882251103 0xb32441c7f30899 0x13562a5851909aa 0x153c257c4cd095d)) (q (w 0x7b428cc4510392 0x8e42bd48858102 0x222611c8546910f 0x222e16a802105a1) (w 0x150e22885450a85 0x11322a2c2390441 0x114229dc53d0a76 0x222c14b44d589aa))) (q (q (w 0x8c3ca429785a2 0x133a446c1d303aa 0x133e13684f50a6a 0x74a447c13103ad) (w 0x4441c1489183fe 0xa4a44ac39b1127 0x225e1c08383004e 0x1b4e1c086d30711)) (q (w 0xa5a44cc4550bcd 0x227613c889b855a 0x9b244fc12f0745 0x13cc276426d89a2) (w 0x13b6440845089a3 0x1782272c6b509c9 0x88235ac5dd0d96 0x217c19644ed89da))))) (q (q (q (q (w 0xe541f4485f88a2 0x33c01b80d29103 0xd6e135835a9143 0x6aa1acc0e506b1) (w 0x37c08d41ab81c6 0xbd613482f48237 0xd72212c36d0849 0x994149435d81ca)) (q (w 0xbe613482f88527 0x5420a7c0e1029d 0x99c15c415181c2 0xbde13482f68573) (w 0x1b8208fc0df023d 0x99414a46e186d2 0x6a607181a8852b 0x109a0ddc36d0375))) (q (q (w 0x3840a9442786da 0xaee13382ba82a7 0xe9a1d1c3690745 0xdac1ef43a786d2) (w 0xe961b483a487bf 0x1f6a408c0471021 0x99442b47db81c2 0x51e06c814690af)) (q (w 0xe4a35ec4590d79 0xd94210439386c2 0x107e1b2841e8843 0xf520d0c0db0341) (w 0xd8c1e843d586c6 0x42e06b810a87a3 0xd421a9c0dd06a5 0x3741aa435181ba)))) (q (q (q (w 0xb4e02282d286ab 0x1ba2373c4590dcd 0x93c3a346e981c6 0x4ee06c813a8e8f) (w 0x1e0a152c25f0549 0x1d5c41248a384e6 0x118e2318004914b 0x39a002c4650009)) (q (w 0x12240734465890e 0x122624680e6890f 0x1142073c48f01cd 0x152c228448d8a9e) (w 0x120629e848088a3 0x120a23ec4f308f9 0x133423f448389e6 0x1216266848488ff))) (q (q (w 0x124a247c53509e9 0x14dc24344938a6a 0x133628884f6890f 0x11da244c5110911) (w 0x13c4231447789e2 0x9b6278826c88c7 0x128a24ac4bf0929 0x12fc00244a3897e)) (q (w 0x37e06f8018800b 0x62076c0ed0031 0x38400c40e581ca 0x38e071801881c3) (w 0x62075c0eb0031 0x170c00c44bf8b6e 0x13ce2df801889e3 0x6227ac5790031)))))))) (q (q (q (q (q (q (q (w 0x16ec00c44f78b8a 0x2e00580fa8033 0x3ea008c01101f5 0x16a407d4015802a) (w 0xd4e131835281f7 0xd521a8c26306a1 0xd7c1a9435584c6 0xd461af835086a7)) (q (w 0xd621aac35f06a9 0xd9c1ae451184d6 0x14d609786e086bb 0x39229bc36d103d) (w 0x18b407d40e584d6 0x12fe31884be81f7 0x13ca278c63d09e1 0x160c27a44f38c72))) (q (q (w 0x13de31f84f689eb 0x1b8a00cc6350031 0x9dc451453d88ae 0x139e1a384e68a97) (w 0x59c07783a507e1 0x15e6158854f8f7a 0x9e22a2c0b10a89 0x150a2d4c5d10bb6)) (q (w 0x2c0714543871a 0xd0c2bd45b78022 0x16ee43c87050a8a 0x20422dfc5d7109e) (w 0xc4406980cf00c6 0x16ec1a485d30f06 0x179c2df81970bb6 0x17441ac840d032e)))) (q (q (q (w 0x16ee21e85d70b52 0x15ea2dfc22d0491 0x170e1a1832d0162 0xb86170852909a2) (w 0xbcc408830d05ad 0xb841a4884f0ba6 0xb862eb85a90b76 0x21822ddc76510f1)) (q (w 0x6d412145c58546 0xfbc21c818d04aa 0x1734163834310de 0x114c22b85e10bca) (w 0x176c20685e708aa 0x1b8622985e68c5b 0x18440fc065019d 0x1b842f2831905ea))) (q (q (w 0x17441ac82e10c5a 0x31a170c43d0b52 0x12162a08359890a 0x214c316c7c10d79) (w 0x15ec2f086b50472 0x17742ed834310de 0x1c4235ac5df0bce 0xe9435a438f871e)) (q (w 0x16a42f2842701e2 0x1ad6170840f087a 0xd0c3e0c8870895 0xc6442786bf0a72) (w 0x103c2d486b50bce 0x1842d246b585c2 0x1afc26048538012 0x221e10d83b290c3))))) (q (q (q (q (w 0x1c3a370c6e10bc9 0x115c2e68343086e 0x16a437084230bce 0xc1a170c2e10d6a) (w 0xb8221bc4310e5e 0xaac14b42e1887e 0xee01d82ba8d6b 0x1ef2370c2d705a2)) (q (w 0x1cbe1f483f102ce 0x2c4451c5bb065d 0x1134383832e914f 0x34a454c2390162) (w 0x9fc3e248ab804a 0x1f16120825684ff 0x22b62f083c70a8d 0x151e1a1878f0a8d))) (q (q (w 0x13ea3c7c06105e9 0x218412648af800a 0xa8c36885d290c3 0x1ae421948b1853e) (w 0xfa41c588b3849a 0x54005859c916b 0x8240c6859d8022 0x176c12a8257041a)) (q (w 0x22e600480c0916f 0x29a456c8ad0bbd 0x6d40de840d0f1e 0x63429b824f0486) (w 0x21bc1f788b706f6 0x174c41882d1115a 0xb842ed82a31162 0xb1c21e85df064e)))) (q (q (q (w 0xd0c2bd82390586 0x2c445185e70b52 0xc9e2d483430af6 0x151c38283ad0445) (w 0xd0c2bd823910f2 0x228c1a1857b0162 0x151e1a1857b0162 0x16a42a383270b99)) (q (w 0xc9e2f3843d0bbe 0x151e0d3809303a9 0x22b4451c39510dd 0x176c1a1857b0472) (w 0x65c36748b18bce 0x10f445883268d9f 0x175a193c5a905c2 0xc52193c327087e))) (q (q (w 0xb5c408809505e6 0x213c1a485d30516 0xb84193843f0bae 0x114c45185e4864f) (w 0x176c44c85e70bc2 0xc9e19382e1087a 0x112a44cc22704ad 0xbb415248b18e82)) (q (w 0x22ee2658248916f 0x10da383c7070659 0x76c12a44378102 0x82c107859c917b) (w 0x1c1c22548bf8bb6 0xcb2383c2390162 0x2306225854507ee 0x21e429c87050eca)))))) (q (q (q (q (q (w 0x230e05882390d7e 0x112a462c3d907dd 0x225c2ee43f787ee 0x232600f80de918f) (w 0x143221bc1ed086d 0xd42286c3d104da 0x142426f48af915e 0x9f41a78305075e)) (q (w 0x34a26fc2e70546 0xf3438848cb8132 0x58c0c943cd879e 0x952466c25904aa) (w 0x2c446048cf844e 0x19e03388529183 0x10442ea82e70e0d 0x8418a48538bc6))) (q (q (w 0x112c46785cc91a3 0x21743a081db03e6 0x15ea469c41110f2 0xc9c2d4834310a6) (w 0xc6c469855690a7 0xc9c2f185e510a6 0x1672429c5d70bce 0xf1c223459d8bb6)) (q (w 0x23561c587cc91a7 0xe0a469c41111a5 0x75246bc3890536 0x86422548d980c6) (w 0x1d943a083fd065a 0x8662a488790a42 0x1cba3e0c3410f81 0x1d043e048db853a)))) (q (q (q (w 0x179c2f1841110f2 0xb9c10c47c18bca 0x178c20887c10bae 0x8662ea85e70bca) (w 0x8bc3c347c1887e 0x237e21e821891bb 0xc9c46dc27311b5 0xcba10cc8df0432)) (q (w 0x22b415183c7110e 0x175c2f388df0bbe 0x21e440387650f82 0xc1210cc2190bc2) (w 0xc5c42947c184fa 0x123426586e290a7 0xe5c397488783e6 0xcfc42948ad84e6))) (q (q (w 0x86418b82190b52 0x214e1a883f88433 0x94a46fc2a3114d 0x9c08d48e18406) (w 0x6aa471c3830702 0x23960ec81d70366 0x225a473c0990232 0x96244bc3810532)) (q (w 0xf5c1f448e98422 0x152429083f891d7 0x23be19f872491db 0x8642eb85d10bb6) (w 0x23ce0df842491e3 0xa9245bc2e5116d 0xfe41ff841700b2 0xb9c3e04059916e))))) (q (q (q (q (w 0xd4420b84ce8f83 0x7540cb83ff07fa 0xc1c03b80810b96 0x152427085210f82) (w 0x173c2ec84390a52 0x17442ed8725057a 0x175417383230aae 0x23c42f182190632)) (q (w 0xcb403f8058882f 0x134429083070656 0xb9c294854909c2 0x166c2ec8897069a) (w 0xc8c2ab85d10596 0x178c10c83190baa 0x1661d4841711e2 0x152203fc54d0f81))) (q (q (w 0x1642f344178a42 0xc642ea807f0bba 0x16610c85e311e2 0xb9c02c85c50bbd) (w 0x178c47883190baa 0xc7c19340598432 0x230202cc21900b2 0xa2c1c042198472)) (q (w 0xb4414c8296899f 0xe7c1ca87948b37 0x1766208844a8b9f 0xe1a45bc20304a9) (w 0xadc16a48c18716 0x23c616283e8856f 0xb5a44dc2731135 0xee14586d10076)))) (q (q (q (w 0xb6447ac03f01a1 0x153e162854e91ef 0x1cba47cc18d07dd 0x153c15848f191e2) (w 0x23ee1cc88648a9f 0x10f4370829b0e5d 0xa5a47ec273087e 0x67c39548ff8a9e)) (q (w 0x5141da472b845e 0x240e14f888a9203 0x2416032805d10e1 0x241e1c0829d0da5) (w 0x46a484c4e10a45 0xa1c16b490b8256 0x24361738306850f 0x1ca2487c2e70609))) (q (q (w 0x24c06749118822 0x104417384369227 0x10dc21e85e2886f 0x204405b89130b96) (w 0x155c2f285e70bae 0x1c9441285d510d6 0xa6416b83410dc2 0x1642e983430b52)) (q (w 0x175a21bc5d10bb6 0x10dc2bd85e71186 0x172e38182228af7 0xa64461c33505a1) (w 0x174c19f85a9122b 0x230a02cc57b00b2 0x2040e5457b850a 0xa6421e86e0922f))))))) (q (q (q (q (q (q (w 0x9cc21b83449233 0x10fc02c85e3064e 0x1b8202cc0590bc6 0x65c0e943278532) (w 0x246e058832c886f 0x2476173852909a2 0x1f0426d87650b85 0x1c9418c85d505ce)) (q (w 0x178c2ee85db0ba2 0x17941ce839505c2 0x16422a85e108a6 0x231a170c5d30bae) (w 0x178c2ef835d09be 0xc6421188eb0baa 0x167421d831f0e4a 0xf140c6818f117e))) (q (q (w 0x174417083e907e2 0x17842e985d70bb6 0x173422985e508aa 0xb862f3805908ae) (w 0x72a26fc4710445 0xfa22cec4ef095e 0x139a2e1c279058e 0x22042cd45d38102)) (q (w 0x1c9418c82c3058e 0x114c2f285db0ba2 0xb8402c84550bc2 0x23bc2f242e18bce) (w 0x179c2ed85d108a6 0x233202cc2e100b2 0x109421d42e18266 0x3c407a81928ba3)))) (q (q (q (w 0x176e04680d28baf 0x177620e841b0799 0x18022efc0b70b41 0x8b412545e783e6) (w 0x231e11c844c917f 0x177a48fc3910799 0x1b340b745df8172 0x8bc37587e08d9b)) (q (w 0x24861a182788dd7 0x16821eac2c107a9 0x248e2fb80150022 0x242e00f81771215) (w 0x5f2491c00b1245 0x47c0c04925830a 0xb9c3b448019002 0x1f6c0c04769921e))) (q (q (w 0x5440bd492782fe 0x24ae47587249253 0xb5a496c10f0705 0x1d9c182492f80a2) (w 0x17dc49147678662 0x24c610482549247 0x8fc12a4933847e 0x22ce1c688b2926b)) (q (w 0x5ea49bc12f023d 0xb1c1584939821e 0x24f624f816e9277 0x2c43cd44e389c6) (w 0x1e6c3f98814927f 0x3f40b849418472 0x25160cf83fa9287 0xe241c580fd0d81))))) (q (q (q (q (w 0x67c0e446c18702 0x25260c283ee928f 0x7224a5c49f02e5 0x9323ecc1e50fb2) (w 0xbe41d5472d8e5a 0x253602f80e28757 0x249a4a7c6d501a9 0x11224a8c181007a)) (q (w 0x79439649538796 0x1d8e04a87628e5b 0xc5414ac2990529 0x75a178c2f112ab) (w 0x37c0c04957822a 0x99c254495981c2 0x11c47b44a984ca 0xe24097811a91ef))) (q (q (w 0x134465411b8702 0x2576026828e92b7 0x87a3ebc1410fad 0x257e0b787df8fbe) (w 0xe1a4b0c095019d 0x2fc0684963853a 0x259e145811a92cb 0x3c409681ab03a9)) (q (w 0x220a4b4c8e50f2a 0x220e227893f0472 0x25ae08381010f8d 0x120e25d8483018d) (w 0x1a2a4b6c19f07f9 0x104c1fe496f8f2e 0x25c60cf81c68827 0xd9c1b484cf0cf5)))) (q (q (q (w 0x98c1af87c692e7 0x25d609b87e48f8f 0x257a242c4850899 0x67c3ef49778282) (w 0x8414a47df8916 0x7c4724295862a 0x841c4497992d2 0x1aec36e4021803e)) (q (w 0x24c37a497b8982 0x3c050497d8132 0x3f421b497f800e 0x127c238816d043e) (w 0x74c04c894c886f 0xa6c16b498183ae 0xe541c149838e5e 0x113c040872c930b))) (q (q (w 0x21c04585b28e5b 0x26261a1886a930f 0x8ec3b0498b8c52 0x159433b898b0b12) (w 0xd1c391844f0e5a 0x9402e85008e5b 0x20cc06980d105ae 0x10ec44082e08ec3)) (q (w 0x1e6c33742e184b2 0x19cc067843d0152 0x19d441885d9130e 0x9e41a1858905c2) (w 0x18a439182990efe 0x20cc3b0804d02d6 0x112c207844d078a 0x113c12a8677044e)))))) (q (q (q (q (q (w 0x19d42ec86729317 0x152c3708725087a 0x126438287411316 0x1c8c227867702e2) (w 0x95411386291066 0x1cb61a3872d0c1a 0x23cc21a84010705 0x95439282c705c2)) (q (w 0x7940f6860d0cea 0x33a170c6290e46 0x159402dc98700b6 0x16c28042e185c2) (w 0x1cb4082884d12ba 0x206202dc3471066 0x257c256813f08fa 0x10f4339819f0392))) (q (q (w 0x19a411c84730cde 0x2154479c6270b62 0xc9404088811317 0xb1c2c4805b10a2) (w 0x9e433b82bd0686 0x14040b580fd05c2 0x1cb4082884d12ba 0xd1c41987230c52)) (q (w 0xb86142896280b7 0x41442680fd00b6 0x19ca02dc8330e5a 0xcec0ea472d833e) (w 0x8c069433b8126 0xcec28585b2909b 0x20cc02d85f31302 0x140202dc3470c52)))) (q (q (q (w 0x19da285c0990126 0x10f44b1c6730822 0x19bc3cd8708931b 0x80c33a8431131a) (w 0x1adc26088bf0c1a 0x126424d86bb0e0a 0x2a40ed844f02e2 0x76407e80b70b12)) (q (w 0x1c5c38c80cf00c6 0x142c069804d068e 0x19ba3cdc05b1066 0x1f3c3398141087a) (w 0x2dc2c4822d0f86 0x33c02687190152 0x20cc38b844f01a6 0x1cb621e872c8f87))) (q (q (w 0x1aec39686dd0cdd 0x214412687d90982 0x113c3e18077130e 0x1c8402d81db068e) (w 0x19da35dc11d0f36 0x10f439686730606 0x262c2c44303868e 0xaf41a188eb0102)) (q (w 0xc8c392843910a2 0x1c8c18186770cea 0xc0e0ed83470c52 0xc8c428808111e5) (w 0x1cb639081db068e 0x261c06780a91281 0xd1415e872d1062 0xc0c337844f0b12))))) (q (q (q (q (w 0x19dc02d879b0e42 0xa14090472d868e 0x1c9413c86e100ee 0x2dc1a180cf10d6) (w 0x18a439183e10e5a 0x13438b871902d6 0xd1c3b083031066 0x48602d879b0e42)) (q (w 0x82416388f90029 0xa7409a832504f2 0x48442a886f0872 0x1c5c38c86290e46) (w 0x1d841818833009a 0x1e6c39086bb068e 0xb0c15d405b80b6 0xa6e14d877e8243))) (q (q (w 0x23d2181c2990efd 0x11c16a8833008e 0x34202dc83300b6 0x3243bf46bb8172) (w 0x1c47b803d12fe 0x16ca38cc0d101a6 0x17416b86d5004a 0xd1c38a80d301a2)) (q (w 0x16e419805b0e2e 0x1a605680690189 0xfa2056c34f07f5 0x1f7402c4715873a) (w 0x1c8622e86a68e2f 0x8bc396c8090919 0x4400584f08ec3 0x60c005479b8d0e)))) (q (q (q (w 0x60c2db47c3830e 0x57c0a847d9830e 0x3840bd47dd82f6 0x37c07d80110016) (w 0x202607d80110016 0x22c42ac04b01a5 0x23ce05e874e917f 0x5f40bd80371191)) (q (w 0x23d616e85aa9193 0xbe2404c0151011 0x5438643338666 0x250616e860891ef) (w 0x1844005801111ed 0x262e025870c91ef 0x3b24c6c2a30c19 0xfba4c7c0450096))) (q (q (w 0x1144c5499182c2 0xa4e46b82929317 0x264e309827d0c15 0x2656098812d02f5) (w 0x265e0c0814b124d 0x3024ccc2dd0d49 0x454029499b85de 0xa8c4544295852a)) (q (w 0x267e14e83a4933b 0x5ec025812d023d 0x1f440c49a182fa 0x119c27d83529347) (w 0x258605b8960934b 0x3524d3c09d0ea5 0x203c32849a980a6 0x26ae1a785f8901f))))))))) (q (q (q (q (q (q (q (q (w 0x10a4d6c27d0bf1 0x1a6a021c0cb0592 0xb7432342c985ba 0x26c616e8648935f) (w 0x95a4d9c2730689 0x83c12c49b582ea 0x74011817e936f 0xf0c21e835a9373)) (q (w 0x10ec14e889e9377 0x5424dfc425137b 0x3bc4ca817f0072 0xf924e0c131025a) (w 0xe541f549c3871a 0x271e1cf83f0938b 0x31a4e4c18907e1 0xa8c19749cb8902))) (q (q (w 0x4d414e83a6939b 0x1b3412349cf8872 0x27460a083b08d9b 0x14be14e82990a5d) (w 0x274e1eb839704f1 0x1b824eac02d0e21 0x275e14b877f0586 0x11424ecc20303a5)) (q (w 0x962363c34f0d8e 0x5a41f749db82ee 0x125e049849693bb 0x277e05e80bf01bd) (w 0x1bd24f0c1b703a5 0xe40bd49e38ea6 0x74c02f81aa8073 0xe40bf49e583ae)))) (q (q (q (w 0x243448483fe8073 0x9cc4c1490985ce 0x9cc15d82d49307 0x63c0c6892293cf) (w 0x20ac28e85f093d3 0x17dc2f682cb0696 0xd76135835c8a3b 0x1e3a02dc30100b5)) (q (w 0x194199478f861e 0xf761b583dc8667 0x25f244fc369113d 0x115c3f0497d813a) (w 0x16de00a85b68fc3 0x20522ecc4530bb1 0xd1c486481588aa 0x1f061a487c0921b))) (q (q (w 0x274a3e3c0dd0f8d 0x11644e149d386d6 0x239e00488e693d7 0x26f203fc34900fd) (w 0x116436549bd8f2e 0x27b6229885c8d97 0x1eb235ac2730d69 0xd8c1e647ad88ae)) (q (w 0x1d9e1a38766879b 0x177248fc361123d 0x35c4b545dd86c6 0xe3e1b0838e92d7) (w 0x22d214ac01f0529 0x116c43648b588b6 0x16de07d85b690db 0x234a487c347121d))))) (q (q (q (q (w 0x115c37548d388b2 0x17161a485c48dd7 0x23723b4c3470ed1 0x115c3b048dd88ae) (w 0x22ce22e88b28ec3 0xaee01f83370575 0x10a468c01d11a1 0x3c11f8071016e)) (q (w 0x1c61a783748087 0xb5245cc0071171 0x5840a849ef8566 0x1ef24f8c17b0072) (w 0x9f41bb49f384e6 0x6ac004879486ef 0xdac1f549f593ca 0x9f434c49f786d2))) (q (q (w 0x27c41f749f98caa 0x27f600e81d693f7 0x244a4f9c9f30749 0x4544de49ff816e) (w 0x24c0d381d89403 0x279c3bf4a039316 0x28040eb477f925e 0x281601e88c893cf)) (q (w 0xe9a503c3c106b9 0x192a46bc38311ae 0xb743294a0985ba 0x121c25881f69417) (w 0x1a641c686ac83ef 0x12c61378324890f 0xd12506c12b13c9 0xe5421d4a0f8882)))) (q (q (q (w 0xa1e02682869423 0x284e4c0811301bd 0x2856049809912b1 0x176250bc1bf0875) (w 0xe343544a198472 0xe3434f4a1b8d2a 0x544ac4a1d8d22 0x3ec3e18011143f)) (q (w 0x12fa510c183030e 0x60c3e18011002a 0x184c0fc87c3830e 0x5427b4a238cf6) (w 0x2896345800b0022 0x4c40c181f90406 0xa4e1498388944f 0x28543ac809311b1))) (q (q (w 0x236625480511426 0x1d5a514c09301a9 0x28ae00686f512fa 0x199a516c5dd0899) (w 0xed2517c6630822 0xacc4454a318546 0x1e9e3d382128567 0xfc2519c2e707f1)) (q (w 0xd0c41243a18742 0x28de09789e4946b 0x1a2c34384110d1d 0x1c2c208879a9473) (w 0x2c008801509ee 0xb743284a3b9472 0x28fe16e8654947b 0x2c008801501c9)))))) (q (q (q (q (q (w 0x45446b4a4186ce 0x291600a80de9487 0x1a8a523c0fb0022 0x166a524c6a70822) (w 0x5d416a459b88da 0x27f600f89fc9497 0xf6e39283db07dd 0x7524f9c9f307e1)) (q (w 0x4540e94a4d812e 0x114c43d85d8949f 0x294e0c3893894a3 0xe6e107839b0ba1) (w 0x10ea52ac20d04b1 0x82c5204a57841e 0x12d252bc43b14ae 0x11cc2b689bb026e))) (q (q (w 0xac42b782390162 0x1fbc2ab86d10ad2 0x1e0416383430aa2 0x20bc4288317104a) (w 0x12d62af85690aca 0x156428d81050e6d 0xe341e3891307ca 0x1342ab856f0aaa)) (q (w 0x24bc4378337056a 0x15a42b5859b05ae 0x158442c856d08a6 0x1b4215ac5630696) (w 0xcde2af8569104e 0x214419f857b04f1 0xcde2af8569066e 0xa6414e82b50ae5)))) (q (q (q (w 0x15a413c83370e4a 0x20942ba833f0abe 0xad619f855f0ad2 0x12d415a831910a1) (w 0x176215ac575056a 0x12d612583378dfe 0xd2c19f88250ac5 0x15a415a8561105e)) (q (w 0x2642aa42b58abe 0x1c74123451b8126 0x4400580188af7 0x38238ec67f002a) (w 0x16aa413c0150016 0x192400a80110016 0x216624f86dc90a3 0x12e452cc71b0db9))) (q (q (w 0x296e1ca88e28973 0x147e1fd851f02d9 0xdae1b4836b07d1 0x202252ec24f07d5) (w 0x5042fd4a5f93ee 0x5400584be94c3 0x299633d8a638022 0xeca3cdc0150f35)) (q (w 0x12321d9c3c5053e 0x252c2464a6790b2 0x1a5a534c1051297 0x1142535c601020a) (w 0x6740e64a6d88aa 0x25b6173896c833b 0x68420f84a30a4d 0xc8c2b144a3835e))))) (q (q (q (q (w 0x29c60f2873d14df 0x17ec539c1050d21 0x274253ac1710dba 0x10f42ff4a77878e) (w 0x18944354a798bf6 0xc6c32d85870686 0x29f60f3886094f7 0x22c22e5c5cb065d)) (q (w 0x219433088790bba 0x48c1e285ad0c46 0x25f4067412388a6 0x23402880d29163) (w 0x7ac0f0846694ff 0xf9421584489503 0x198c51789449507 0x2a1628483b0928b))) (q (q (w 0xa4a543c04902f9 0x1fbc3224a898042 0xf1c5428a6c9517 0x137e26f848c951b) (w 0x3424a4c3d91291 0x23cc37a4a8f8152 0x29ba548c04b008a 0x20cc35f4a6f83ca)) (q (w 0x1dc0694a9380a2 0x60407e81cb152b 0x2a3c3f28137152f 0x92426087270d7e) (w 0xcba3f2c22f08ae 0x1f921d6c44d075a 0x17c412484c11526 0x17c4538822f08ae)))) (q (q (q (w 0x33a3f2c43f0c16 0x2a6603b8a938152 0x1c9c25989470442 0x8bc22b82490982) (w 0x182c5388663033e 0x16ba3f2c7e50be2 0x8342d74a718482 0x24cc12b82590482)) (q (w 0x2a7607e817a9537 0x2a6c12c87ff0f69 0x8fc5384a9f84ae 0x71c0af8a9c94e3) (w 0x95c12c81db0f6a 0x212c54880d0953b 0x1e043f74aa18152 0x196c16e83210c8a))) (q (q (w 0x2a8e3f2818b0cc2 0x34441c87190181 0x1c664d9883300a2 0x2a9602882dd0c89) (w 0x145c5364aa78cc2 0x28401189269553 0x34406980b91557 0x2a2a556c043131e)) (q (w 0x1c64454829f0546 0x197c1e38aad0b0e 0x2a8c21f843d0cae 0x61c0c185af0c4a) (w 0x1f940c5866108aa 0x9e414388329153 0x21cc03b80a10a32 0x82c4c7883101a6))))))) (q (q (q (q (q (q (w 0x196c49a804303b6 0x21ce2d785f10c4a 0x1994545c5390bb1 0x8e411083230966) (w 0x2a8649985871542 0x13b40548aa501a1 0x2a8e2c3823908aa 0x34c41c897f1555)) (q (w 0x2a8c38c8441154e 0x198c0cf8aa110e6 0x19842d784551152 0x17c40c581870306) (w 0x48c40b47198fca 0x114c1a088330d7e 0x4d40bf866500a2 0x964538812d041e))) (q (q (w 0x1232091c257044e 0x1442578a911066 0x198c0cf8a9f153a 0x23a433284531536) (w 0x14e440a87ba825b 0x20cc151832f0e02 0x5a43ff80510c8a 0x270453885af1096)) (q (w 0x10fc21e86570cbe 0x205432f47bb844e 0x151433086570882 0x1c143a089a1138a) (w 0x129c0af81690f3a 0x48c54e85870486 0x1eec331812d033e 0x95c12c87b1044e)))) (q (q (q (w 0x48e3f285f10e32 0xfc2096c3410cad 0x6f40534719926e 0x7c49b40a78372) (w 0xe861d08278837b 0xfc217dc2fb0841 0x13044364421873a 0x130425988028f77)) (q (w 0x205e11a84648fcb 0x182a091c1230ccd 0xdd2436c66711ba 0x115c2bd43938726) (w 0x122bdc105045e 0x40c02b84fb027e 0x251c4018351043e 0x198c4a2819f12e2))) (q (q (w 0x1e8c21e85ad0c46 0x14f426087270966 0x199439e83a90af6 0x1754333860b045e) (w 0x9e2439c5f10246 0x22a61f78799058e 0x24de1e5835313a1 0x197c4e8c97b0a79)) (q (w 0x182c2ea873d10e6 0x15ea39ec1230cce 0x24aa2bdc66714de 0x189432d8873872a) (w 0x8bc22b86cc94e3 0xd4420c83fa8d9b 0x1423184fb01ce 0x251c08180ff00ae))))) (q (q (q (q (w 0x198c401819f12e2 0x1b3409f8139087a 0x130439384b30f46 0x16b432c86230a7a) (w 0x29bc1d4822f0be2 0x15e33385f10af6 0x15c32f8a6f13a1 0x17542f8860b0e7a)) (q (w 0x71a02bc6670246 0x22b413c457b8eba 0x40c07f881a8d9b 0x231239ec139027e) (w 0x295c471475d831a 0x1dd44e2818f031a 0x205420783c50cc2 0x1e8e32e844b089a))) (q (q (w 0x212a396c1410e59 0x13ec49b48c58882 0x40c07f80051036 0x5043968173020a) (w 0x201c24f843d0cbe 0x19643118879091a 0x2cc05a83f50b5a 0x20c448c8278926f)) (q (w 0x20cc02386f5010e 0x189432d8657126e 0x33c00e866508a6 0x246621f80a901a2) (w 0x12e60a084b90445 0x246421e89378cbe 0x199c09185d50be2 0x20cc3fa86f49233)))) (q (q (q (w 0x34c01b80bb016e 0x72c03b80bb819e 0x126c38d86fd08a2 0x295e082817113a3) (w 0x1bd24e8c9d102d9 0x34441c80b912ba 0xaa402a845e92bb 0x11c02685070dea)) (q (w 0x195c419835312ba 0x1974232843f091e 0x2744082810301fe 0x10f432f814114ce) (w 0x8dc11988bd0b0e 0x114c48c82270472 0x16b432c86230cca 0x15c1fa86670be2))) (q (q (w 0x1c92283c1230baa 0x24dc42589198686 0x189432d843d087e 0x8e448c85869097) (w 0x189432d884b126f 0x14e43d1484b8cce 0x212c28347a38966 0x732283c1230baa)) (q (w 0x1c1437e88031532 0x1b64425c4990936 0x17c4331819f020a 0x2cc096858692bb) (w 0xd443d9412d8156 0x118c23284f903c2 0x4fc09c812d08be 0x2a4067807712be)))))) (q (q (q (q (q (w 0x67c2d686590c46 0x7862598a8a825b 0x4b6331812d1006 0x67c0a081e1043d) (w 0x67c425817083c3 0x4b24e8c6631097 0x7844e8810301fe 0x199c2f8866312ba)) (q (w 0x25c2096c665145e 0x28bc11388bd0f96 0x786333866308a6 0x50428c8a990449) (w 0x67c20b894506a2 0x105e33384530cc6 0x1ecc2558a5906a1 0x105c05d80770392))) (q (q (w 0x78407f846709f6 0x8cc45e858714ae 0x4b41138239046e 0x19643328453145e) (w 0x198c0cf86670b5a 0x127436c412d8be2 0x105e00e805283c3 0x48c2ea850712b9)) (q (w 0x118c09f895e893b 0x13ec1a883ff05da 0x10641e7846701ce 0x29c4226844b0cc2) (w 0x12dc25985210a72 0x195c48c85870a8a 0x1964311865f0882 0x67c31285ad0cb6)))) (q (q (q (w 0x197442580ff0206 0x141c331812d093a 0x17542f8866700ae 0x1e8c10f42ed8246) (w 0x67c33382ed0282 0x4b424e85f10cc6 0x48c2ea80570a0e 0xe0c495835c85db)) (q (w 0xbb422a86610eea 0x127432e884b01fa 0x198c33386250cb6 0x1754283812d0be2) (w 0x4b449b812300ae 0x196c33380570a0e 0x15e09185d50c4a 0x48e1fd82fb07fd))) (q (q (w 0x119c247852706a2 0x4e40b6412d88ca 0xbee0a0848a85db 0x253224ec141043d) (w 0x255c0e980391372 0xd3c54644b7822a 0x26f40db89be8a0f 0x85c1ea83b08b5b)) (q (w 0x17c601c892887ab 0x74a3bac1351125 0xcda3d1c1b50372 0x198c332860b045e) (w 0x29fc41947b3887a 0x7cc2b184410f97 0x8bc22b87b30492 0x199c02b86650c16))))) (q (q (q (q (w 0x23f447f47b390da 0x189432d843f1066 0x198c19b87e09097 0x199c117884b066f) (w 0x1ecc43686650c16 0x131c28b89c29097 0x1f2c2b181f30492 0x15c305822f08ae)) (q (w 0x131c21f8336898f 0x197c4258661078e 0x199c117865d0f66 0x175443686650c16) (w 0x131e2ec8662866f 0x2a3c06481f312e9 0x20cc3e580510ac6 0x131a32ec0570c16))) (q (q (w 0x130c3a0865d087e 0x175443683370fc2 0x19943058667045e 0x8bc22b87ce866f) (w 0x10f432f81410c16 0x1f8219bc667066e 0x1992263c5410996 0x199c22b822f096a)) (q (w 0xcde19b86630c16 0x24642c388c5018d 0x196c3f084c30902 0x182c333822f0c4a) (w 0x11445844b5866e 0x197602b80a9151e 0x31422582ff0945 0x12043a0822100d2)))) (q (q (q (w 0x1f8426084c30966 0x24642b183f50b0e 0x195c3e584430cba 0x115c0e086250cb6) (w 0x10a43058667045e 0x15c19b886d096a 0x189432d88ee80d3 0x197a034c33700d2)) (q (w 0x175433387e112f6 0x1a630584b500d2 0x2792062c2a31009 0x141453b42ff821a) (w 0xe540c5888c866f 0x98418544a38406 0x78c12644b584ba 0x158e13e87f08a0b))) (q (q (w 0x17560b481631389 0x179e3f185e70ab1 0x196e3f1881d0ab5 0x197607d8011104d) (w 0x1e6a3d9c27b121d 0x37c0e9479b8d0e 0x1f3e41686088f97 0x98431385c50c65)) (q (w 0x191c05885848b8b 0x201608889e48fe3 0x93407e81db03ad 0x9941c0481d82e2) (w 0x38c3e5482784d6 0x1fae3f5869e8f97 0x46a1ccc39907e1 0x212e135800d04ca)))))))) (q (q (q (q (q (q (q (w 0x1e1a436c45b14f9 0x67c276489388ba 0xdde08283769163 0x23160098017097d) (w 0x23fe32683c70c9d 0x44005801509e5 0x67c17383fe921f 0x1a0431b87109253)) (q (w 0x108c50849378b7a 0x2cc05a8462928b 0x2576211843a8167 0x19721f5c16907d5) (w 0x414038495f82ba 0x165c49f867480e3 0x193249fc69f0d5a 0x50434d49758dba))) (q (q (w 0x195416e86a692f7 0x270e29c88149373 0x1a4a487c683121d 0x7fc37d49c584fa) (w 0x27464f6879a8df7 0x32a517c7a313c9 0x25bc2db407380e6 0x17244e88a248197)) (q (w 0x1cce07e873293a3 0x1a8a52bc99f07e1 0x1a82537c6a713da 0x141c3524a718282) (w 0x1aa434b869f0fd6 0x3c440245078d5a 0x29f61b48380900b 0x2912537ca6f0d49)))) (q (q (q (w 0x291600880fb0016 0xe343dbc6bf0f6d 0xe660c7839894ff 0x1b441f782c50dc1) (w 0x8e425c4a8b8516 0x941888856951b 0x2a660b381929523 0x2792044c08910b5)) (q (w 0x223242dc797137e 0x11042b249bf836a 0x27d64fa888c9537 0x172433d83c70a85) (w 0x32c2db890f0e3a 0x150e0b5888d034a 0x1a7a54ec72d0d21 0x27741294a9f8e5a))) (q (q (w 0x29240564aa1831a 0x21f2056c6a30d36 0x4cc1c14aa3878e 0x2c40634aa58222) (w 0x1f9e07787e6818f 0x2a92553ca670e39 0x2e43a24407880e 0x2a9638185448e8b)) (q (w 0x26020a7c7fd029d 0x253a3fec7cb0232 0x11c3b7494f808e 0xe1620583849557) (w 0x95a205c40903b1 0x1d4a1f5c18d07d6 0x241601b8053120a 0x2ab60048795092d))))) (q (q (q (q (w 0x244a557c0370181 0x29fc2794913817a 0x1c2a558c4bf09ee 0x2ace27884f713da) (w 0x165c35482190ce9 0x9043bc4ab58d5a 0x33c48280d28ef3 0x9044e84905813a)) (q (w 0x2e4068803500e6 0x34a01ac9ff1566 0x274604e8aad12f2 0x146a15dc2c30575) (w 0x4c515451b811a 0x1f0e33d87c29457 0x226a35ac2710d69 0x3d4021489b84e2))) (q (q (w 0xe6e078839a8087 0x1432251c39f0945 0x36c39e436386c6 0x1cf606d881a8a1b) (w 0x17421edc0f707b5 0xd2426a45d18406 0x16b63cb85ac89ab 0x273240dc0171455)) (q (w 0xd1c48449cd8692 0x22a64fb88a8868f 0x242604c809301c1 0x193c325880f0d79) (w 0x1a9405686928d7b 0x1a945248430815b 0x2ade17c88d09457 0x1a7a55cc1610cb9)))) (q (q (q (w 0x7fc51b4abb8dba 0xcea51bc99f01e2 0x34c4e8897903fe 0x27f43a949d1813a) (w 0x33c06980370676 0x7d41e64abd813a 0x10cc1f2841d0836 0x110455a41f5885a)) (q (w 0x2ad60a08436879b 0x23323fec33b0ff9 0x26cc1924abf900a 0x15362a6890c9583) (w 0x96446685d71419 0x1b2451545d782d6 0x283624387b68d93 0x3aa515c0751581))) (q (q (w 0xf0c13382b912b6 0x5940ae80730172 0x3ae12b81931532 0x90451289ed0b91) (w 0x110c51589ff01d6 0x5ac1ad80751062 0x175c0fc81ff03b6 0x57642e8a0c81d7)) (q (w 0x11040b586c90a0e 0x3ae2eb81db01d6 0x1aa43518a1b0f6d 0x3ae2eb81db01d6) (w 0x7fc06781cf11ad 0x175c05f8ab28baf 0x5ac55f81db11ce 0xd44d945d79226)))))) (q (q (q (q (q (w 0x1d41ae85d7064a 0x7e40ff81db11ce 0x2b022ebc16b157e 0x95c0b281f900e6) (w 0x596208873080e7 0x5942a6c54d0ced 0x19d4173885e82cb 0xe1c13d81650d93)) (q (w 0x34c1d38077039e 0x76c05c80371366 0x2acc054844103fe 0x8620b2c1db11ce) (w 0x161c26884710a72 0x2e4294848d0d7e 0x59433386570dea 0x1104473807500e6))) (q (q (w 0x7fc12b81930bae 0x1ce0b580eb157e 0x1cc0b2c733092d 0xc9412089b280e7) (w 0x33c0e788d71482 0x1b220c9c1f903fe 0x34c03b854d13da 0xd405480c1006e)) (q (w 0x199c5288664839f 0x5940e743a7844e 0x1d40398193074e 0x7e40ff81db11ce) (w 0x175c220816b157e 0x8e4516407381d6 0x16541c8853902cb 0xd43db86bf0d86)))) (q (q (q (w 0x170435486ab0d46 0x7fc0fc80730c76 0x3ac4738abf03b6 0x166201ac16b00ea) (w 0x247433a40738162 0x28ec3618a2481d7 0x76c0fc818d0327 0xd437d825504ae)) (q (w 0xe9e01b8052839f 0x1724512822714a1 0x153612c81630df6 0x34a075c0eb0b2d) (w 0x2b022c3c09913fa 0x1d42a685d7926a 0x1e6a2a6c035039e 0x9640b1854d0bae))) (q (q (w 0x73c01a80750df6 0x93c3cc83248a9b 0x15340e7803500ea 0xa74220886e839f) (w 0xd0412180f9064a 0x1d412a825902c6 0xfcc14e83248a9b 0x63412b83f382d2)) (q (w 0x15340ed81f90326 0xd437d8075039e 0x76c0ff8192806b 0x153611f8a24839f) (w 0x175e07881330ba1 0x175c364c16b1199 0x1cc601a820304b2 0x6d40df84a30875))))) (q (q (q (q (w 0xe544fa44a38406 0x175c39884a30ba2 0xd410188b704b2 0xe9c067403582d6) (w 0x10f438e43a781a6 0x243c536871b0dba 0x17460fc80350b92 0x1c42193c3270649)) (q (w 0x107420d839105be 0x1cc61e389ea8e23 0x1b9c372835f1349 0x1eda372c3c714ee) (w 0x18cc33e84310e22 0x299c34f86a10b72 0x1a6a373c6bf0a56 0x1b9e24686e710b2))) (q (q (w 0x76c2e88155087a 0x1c4601a883f04aa 0x2a9a193c831064d 0x95412b81f9031a) (w 0xd441f8711087a 0x144c29581f48e23 0x1a842dc86330ada 0x2a741c6872d0d7e)) (q (w 0x4ac4488197153e 0x22442038711044e 0x1a6a203c0350256 0x1d420347338e5a) (w 0x4ac44881970e66 0x93c4668711044e 0xd421e871102d6 0x1cce36e86a0880f)))) (q (q (q (w 0x17440aa81db0dcd 0x10f4203825903fe 0x250c3d14407806a 0x1c6c21b81410e3a) (w 0x58c1138451091a 0x1bec21e871104b2 0xfba2e8c035080e 0x10f441883f30f7a)) (q (w 0x93c1008407006a 0x2ac201ac7110ba2 0x93e0058011002a 0xfce2c780b10cd9) (w 0x286a203c7310f85 0x15d20aec7b702ba 0x1e4425b45d18822 0x27cc1f746e7822a))) (q (q (w 0x76c0fc81928e23 0x9520c9c183030e 0xd9c520874703f2 0x1ef60c181871486) (w 0x1af41928299125d 0x20fe35f852b05ba 0x20fc35185d90d4d 0x95411386bf0a72)) (q (w 0xd402c87bd0326 0x13dc4c78964907f 0x18fc07589130b0e 0x90c41f86a90cca) (w 0x1640c982550306 0x28ec365483f806a 0x8fc3e1890f144a 0x61c0c98255107e))))))) (q (q (q (q (q (q (w 0xd402c87bd0306 0x20fe02482b68327 0x90c053c08d014d 0x216610082550306) (w 0x8fc3a48a510f35 0x1640c1818710b2 0x80412a8227006a 0x29c51248598326)) (q (w 0x64c100825510b2 0xd402c81870306 0x5760ae8a6e814f 0x14e422088150d3d) (w 0x1ab435280eb0d7e 0x9040ae86a90cca 0x95c11387b1039e 0x3ae053825903b6))) (q (q (w 0x290c08a8a0702f5 0x29c12c81ff01d6 0x297a053c03500b2 0x1bec02c818b0f62) (w 0x64e4ee825681d7 0x29c07581cf831a 0x1f1412740a7806a 0x216633d8a2301d7)) (q (w 0x103406880bf05e9 0x6fc0d2898f01da 0x12c4121833b0b0e 0x144412c82550306) (w 0x29c01a8059087a 0x18bc0b2858e8677 0x10c453f83910b6a 0x14ac19d81db0866)))) (q (q (q (w 0x231a0b2c6bf0a72 0x59434f8597078e 0x29c35f8539087a 0x12c60ed8a7e82cb) (w 0x59435686990676 0x8fc203871c82cb 0x96412a81870306 0x76c1228858880f)) (q (w 0x76c53f81ff03f2 0x144c01a8059080e 0x60c2a645878d7e 0x153612c8255030e) (w 0x7e40ff8a2701d5 0x3ae345854d03b6 0x96412a823f0e91 0x161c24387b703b6))) (q (q (w 0x16421e816501d6 0x231a075c0a7006a 0x106c0aa838f0792 0x10c41278433083a) (w 0xcec0ed81f903fe 0x1afc29c852b0b26 0x1a9c34186370b7a 0x29c21e869b0d26)) (q (w 0x243a0b2c0eb0d4a 0x9540c38183047e 0x90439d433b84b2 0x7e40ff824f071f) (w 0x1a0c0b2833b03b6 0x3ae01a805901d6 0x95c0b2c0390fb9 0xbd2127c7bd022a))))) (q (q (q (q (w 0x694044840d087e 0xcee1008255037e 0x90c5368517080d 0xcec3a4890f144a) (w 0x96412a81870306 0x93c28880eb0402 0x29c01a8059087a 0x1fa44ee871081d7)) (q (w 0x202219dc18b0eb6 0xcec0fc81ff0326 0x17c20c9c18b13ee 0xfc4388812f825e) (w 0xf243bc81928793 0x10f401a80590316 0x27ea0c9c0a701d6 0x64c02c818b022a))) (q (q (w 0x29c075843d006a 0xcec12083c8806b 0x10f402c818b0eb6 0x3ae16e864c814f) (w 0x1f0c38e8731121d 0x27d20c9c183030e 0x64a19dc9e50256 0x5ac3a4890f1552)) (q (w 0x7520c9c183030e 0x2af401a43c9813a 0x101c0ed815c880f 0x121c5138506890f) (w 0x1f142cb4507880e 0x1afc29c83c7118e 0x1ab4352869f144a 0x7e40ff8507090e)))) (q (q (q (w 0x233c21b4407880e 0xd0c121450794e2 0x19fc12a8163104a 0x3c42a145878c6a) (w 0x95412c81630b0e 0x144c24685070e62 0x6941e445078d7e 0x9642a1c1930793)) (q (w 0x101c01a850700b2 0x1b9411b84368a0f 0xf243e144378282 0x16d41fa843700b2) (w 0x145c284853904b2 0x1a44536848d0d7e 0x101c01a85070d32 0x89c55a80588793))) (q (q (w 0x1644678ab4886f 0x964246869b0a86 0xf2620380350792 0x16453f8a670d21) (w 0xf240fc81db0326 0x12c625883c88327 0x163c12b824114c5 0xf1c35f8539118e)) (q (w 0x12c434c867b0d22 0x64c1e481ff03f2 0x2c41d684de8327 0x1a9c11c843f0ce2) (w 0x1d9435f85390d36 0x1b7402c44b190f2 0x164c12082570306 0x243c246849f0962)))))) (q (q (q (q (q (w 0x7e40ff81930d36 0x165a0c9c4070792 0x153421b43c9918e 0x252a203c48d04aa) (w 0x1643f58a7706e2 0x90412b818307ca 0x101c0fc81ff144a 0x145c28485390792)) (q (w 0x1a7c1e38a6d0d7e 0x64c34b86ad0d4a 0xf2652589ba8327 0x95442087b90485) (w 0x64c21e8486880f 0xbfe07882fe886f 0x64a19dc23f0675 0x14e42468471079a))) (q (q (w 0x10dc43c87650d7e 0x95419d8258879b 0xe3c4e8433b8a9a 0xcec0fc81ff144a) (w 0x10f421b8035079a 0x239c48241938326 0xf3601a81930677 0xdc004899b11a1)) (q (w 0x121e0dd840c886f 0x125c0d3831506fe 0xdc21b89e305e6 0xc0404e80cf01a6) (w 0xd41e6840706ff 0x57c3da44078326 0x1ef412c825702f6 0x101e0c98407022a)))) (q (q (q (w 0xa444e7838503b1 0x34c4f188d10232 0x2af44ff80cf0172 0xd408cc301013a) (w 0xe1620383cd0326 0xf360ff8187096d 0xd741e087bd02f5 0x4543c883cd1486)) (q (w 0x93a1e0c3850326 0xf3452183c106ae 0x64c1c281150f22 0x2af408c837e8327) (w 0x93e0fc89348233 0x1b321c2c9d10069 0xe121e0c441067e 0x1f9a19dc0350676))) (q (q (w 0x2aba1c2c0f103fe 0x33c0698aad087e 0xcec0c986fb013a 0x93c5534407806a) (w 0x16437d84070ef2 0x101e0c9833b087a 0x1de44f18a410041 0x7e41bf80b7006e)) (q (w 0x27455e80cf01a6 0x101c21bc3990602 0xd60c980350676 0xd40c58a3707e1) (w 0x7fc52b433b8326 0x62c0b5833b014e 0xfba053c193006a 0xf3425b81f91572))))) (q (q (q (q (w 0x29c08a817b0f22 0x64c01a818b13ee 0x29e5048692806b 0x64e1138137043d) (w 0x1a6a19dc18704b1 0x43401c40eb81d6 0x101e0d38a4c879b 0x2562258c1f31165)) (q (w 0x25f43a944b78952 0x24c3ac4507817a 0x153602086b28a87 0xf322c3c2f912a9) (w 0x1b742b643cd8312 0x9dc16282b08d67 0x1b3637082d104e6 0x141a38ec9930c11))) (q (q (w 0x882283c301017e 0x132425d82490d9e 0x20cc28587f48993 0xaac392473b800e) (w 0x239400f80d28eb7 0x1ef604c8009087e 0x1f0e089804f124d 0x234239dc7bd0e75)) (q (w 0x27c069801f0816 0x27c069440b8e76 0xd2432547c58e76 0x241d547dd8cda) (w 0x1f9e0048ab68757 0x1cec3de840b0f8a 0x19c41a4864e8817 0x203c1a489628e77)))) (q (q (q (w 0x12de02884b68f7b 0x102c4be834b0b55 0x1eb63c287ac8f8b 0x3423f4c0f5084d) (w 0x142c42cc0470daa 0x1c4c060450b9066 0x33c05d804700a2 0x102c419850b01a6)) (q (w 0xc4416840bb80b6 0x10fc04e80ba8a17 0x103418c81ba90bb 0x69c17981bb880e) (w 0x11c36a86de880f 0x10f4288840713c6 0x2ec42e805b0816 0x1140694891887e))) (q (q (w 0xbcc4f184090b4a 0x2ec42e889112aa 0x1026205843f00b6 0x113c29f86b70859) (w 0x28e434588d3071a 0x1a0c343867f0d1e 0x7cc3d6485d8cf6 0x4c00b84f28f5b)) (q (w 0x19941a586529123 0x76404682148ccb 0x3a406f80e30f96 0x11c23041d981da) (w 0xf1c316844688c3 0x6425f84f10822 0x113c38584f309ee 0xcd416a80471226)))))))))) (q (q (q (w 0x18b6204840b0882 0x2743e5c507019d 0x244c4b2883c9167 0x1af2468c62d0816) (w 0x1adc332884905ba 0x110442286dd0936 0x20f44688045108e 0x18b4204840b1226)) (q (w 0x14e2316c40b1166 0xb544638811066e 0x13d41e3834f066a 0x13cc00c84bf09e2) (w 0xd04220844f0e16 0x244c204840b08c2 0x20f400988ee866f 0x18b420589131076))) (w 0xcde3168319066e 0x102c06980510e25 0x25f420586f50c5b 0x1af619b805b10b2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(16,127008760782983),(26,1116998822741934174),(28,96768768655499),(29,8634116677871190270156),(33,106115020071059),(43,14362787926),(44,11677712430),(45,14630510679),(51,1035943925054292115),(52,14362869846),(56,108203104088588605979025455),(57,85770229211163),(58,12953510041),(63,4722884453457749270607),(68,828762948898070675),(83,131956832059494),(86,916150591401302634678472015922),(89,14942272563556993163270),(93,1035947775425437791),(98,13355929156955451023407),(99,156136758542365),(100,1040432130981970062),(101,6789212565475876470904),(111,873790146729820294),(112,873792345753075846),(113,873796743799586950),(114,124804368777350),(115,14905419600110310195234),(116,873791246241448070),(117,131957100494954),(118,873797843311214726),(125,107214464712872),(133,10847144907794660253702),(140,9150679567226287874231),(141,8523413684433464967302),(142,12885680192),(143,1035927981128999046),(144,128657491845258),(145,921139219441970303187357696050),(150,4125806661722910743014263376384913609589063714),(151,8634125661978016186537),(157,2170465435547780508135207559380998),(161,13872528070710057934904),(163,10994736874783114616842),(167,11678351531),(168,128654404575370),(169,128654538793098),(174,614091408353108355086780448824),(178,1053946228466114726),(201,172636010537010),(206,1396146123604934675),(208,11289920813158069854226),(212,100067639189650),(213,133052988022930),(221,73450582438299419968684179),(222,1049465169229701263),(231,16174817453),(236,74960559017599351705911430),(240,576517383460937775),(250,62481180045575623294736281732173283353),(251,2028399433919380983149711151349784),(268,7708172398800220013494627191185437),(274,576512432705716250),(295,106115154485405),(310,1824012830304206914),(319,16617114724944771795730637837180223498),(323,13893181575),(324,13872528072909484089400),(327,127007485706375),(329,8523413693231168536710),(330,532377693099126095157727977610),(331,8486466158039662133442),(333,1049465171377447046),(338,247615514018881117781284241414),(344,9150670557827942875336),(345,129207314800775),(346,10201325592),(347,129206508961931),(348,981897982156300426),(349,15705137307),(356,131957099675727),(361,129204361674891),(368,127007486189734),(374,166029410279462),(376,69521315270132641979064454),(378,119861130453138),(379,133055269986450),(380,133055538421906),(381,1360145918250639407),(383,1089972277175771305),(385,126458200121478),(403,9150639022733872717976),(409,16242073755),(411,1080990369104453727),(413,106115221545129),(414,125359024046274),(419,4243192539750297124886),(424,194620672491619),(425,194621209362531),(426,194621209395299),(428,238048294182938),(429,16242229475),(430,16242262243),(433,33853944816845430664478764),(437,1974501),(443,108202698242195238399959087),(447,74962366974176555513077916),(450,1085473625350676636),(455,106114617548957),(457,891425031574052344718489354278),(460,132506654875817),(461,1121529363625943209),(464,8892357576406250946729),(465,1080992019110232232),(466,1117020816129196200),(467,113261375832198),(469,8929206034605582499975),(470,63145347830456800377844448818769518618),(473,1630433370859986986),(480,1085494519091912898),(484,71335294362919492103053487),(486,1085468127255666827),(488,13429734148749316948012),(489,2515288693821595256373964144181282),(490,7383693401798483610300882081964076),(493,1121528811386962093),(494,15906717868),(495,131957301805228),(501,132506721984685),(505,1035947771532460059),(507,114852675792885822152736819),(515,1094498968694874259),(516,133606099312735),(517,12282028127),(521,1878064824006098994),(523,927837190884548746),(527,13724918087124272185396),(528,136905372541104),(530,16443654324),(531,16645005492),(539,74962367019221349893152951),(552,28455207006),(559,14351864145614343323654),(560,14698537099),(561,14942159955973048975366),(562,14315123789751604543522),(563,15089887040847405711394),(564,1697927436652412957),(565,1914089222441615402),(566,13893189827),(567,2810167),(568,3547451),(569,4612194984015528689711),(571,3318037),(574,3514649),(575,3547417),(576,3416349),(577,173177108144154),(578,4722929492200721195034),(579,9150679559528296947890),(580,14794739135668052885538),(581,1360143716006092842),(582,28992077918),(583,3187043),(584,11745312907),(585,3186983),(586,3350827),(587,12282282131),(590,1414189110893363247),(591,3547439),(592,3186995),(593,75264524470952838343073969),(594,15906381997),(596,13893132463),(599,3547447),(600,544997684231544857),(601,3383611),(602,1540282755446235158),(603,932341339932147846),(604,58827899002906),(606,4722929499351305093149),(607,1035908187906162790),(611,25569501249),(612,129361814882706616601772058),(613,3547457),(614,3285347),(615,1044962122311327951),(616,3514715),(617,1837523629186318402),(618,576510785384693830),(619,3514703),(620,3383639),(622,3449175),(623,576512433376804890),(624,3514711),(625,23018725418),(626,2842945),(627,34759975013185961509208086),(630,576512433376870426),(632,1089951383434608754),(633,1080944184179867760),(634,702641815480746012),(635,1116972981198831736),(638,8634112159971199967296),(639,3449191),(640,8043744266731232739423),(642,1441222253865263145),(643,986406528176316550),(644,3481963),(645,118211393175703),(646,30225580708309479234822183),(648,15705358563),(650,4612231016111888195640),(651,3481969),(652,4722789852024635015190),(653,100615448510488),(654,100061934116918),(655,35063091961341453690814502),(656,3449203),(660,28723642462),(663,133606435250377),(664,864776898751234109),(666,136355079839911),(667,16645005501),(669,1878071421747167292),(670,175930249584696),(673,932345739924947091),(674,1414199008578387997),(675,133603012305043),(676,28186771550),(677,13893214406),(678,13892935819),(679,74962293200719308780036296),(682,684627416971264024),(689,108202661326189092844003375),(700,74962293200719308780044488),(701,2213861520664204492838),(707,599232500292500697545736077446),(717,126458200187082),(718,1562779860714438678),(720,819735405792378934),(722,8486326530506415587462),(724,112163609231406),(725,927821796849270862),(726,75264561576132708304052391),(727,963869287847886934),(729,981864992377716826),(731,1026919683100868776),(733,23287824478),(735,1441222253865271325),(737,1085495068847571138),(738,1053962168162705475),(740,98967590600828),(741,3468397754109443522586),(743,9187564044322335940742),(744,684613671666475032),(745,34759975013185961509208089),(746,1121528813870096557),(747,9187568525932334817449),(748,1711436585998639164),(749,12282175630),(750,309521584144435491191057088546),(751,819741454247182390),(755,1116992773347090489),(760,1053939081573400742),(790,8486434619644640911455),(813,1116998270905163831),(814,1026919682631098536),(818,1117010369157464159),(855,13429788191944845393964),(856,2941231),(857,1360215740527271960),(858,1035948325181448397),(859,3449209),(860,3088705),(861,10537255051),(862,8855473100956517195871),(863,27717009502),(864,571996609764141094017264181270),(865,576527280542302264),(866,3481959),(867,38689869460746878073749542),(868,1080970025790406703),(869,544999334170386526),(870,74962293200719308108980422),(871,100615380738099),(872,127008023109834),(873,74962256293719262832951494),(874,13892804747),(875,1080949679992610877),(876,166033168457775),(877,113811266068646),(878,20267753519),(879,118209782169742),(880,1053962173465329862),(881,1441222257891876920),(882,4237642543515028428393852329292736486841876514),(883,1040432681274704047),(884,106115087360146),(885,68723839156250),(886,1044962122311065775),(887,559606930624056423382736355374),(888,14429659278),(889,13892968602),(890,963850593868234838),(891,3481935),(892,15369183352),(893,132504104657065),(894,3449143),(895,3121473),(896,3383643),(897,2842939),(898,3416379),(899,38690238436155800907563037),(900,119861129740383),(901,80273610948732),(902,864771402066083904),(903,106115221586076),(904,74962293200719305290121384),(906,136905372827849),(907,93698170950993854387904562),(908,8892366571509669748870),(909,3481903),(910,8486466157489234174016),(911,125908712800351),(912,131950053392449),(913,125908712865887),(914,136904500150466),(915,3383607),(916,544999330948808760),(917,38690238431636256012558358),(918,4722848419710847303727),(919,132506856521932),(920,13577366654731688960103),(921,166041960284207),(922,8486484121853924925523),(923,29058523174),(924,23018725414),(925,1080983771161690207),(926,247607957162471252242194317318),(927,1040432131183337622),(928,3416445),(929,1121530459983323305),(930,13892821131),(931,69823878667341090608521391),(932,869293696008290350),(933,113811266068650),(934,1747451636638908482),(935,10336018579),(936,864771402401169472),(937,7932924192900087103622),(938,96217603424395),(939,14430003350),(940,113811198787734),(941,9187505489832813617346),(942,132506923311277),(943,2213857014314992615446),(944,563001634830303274),(945,14698602643),(946,3416411),(947,3357699279667662995482),(948,517963990765715482),(949,136352327803005),(950,1121524408642306150),(951,127008023109774),(952,869292043183980590),(953,136352327802993),(954,1040455771153162409),(955,13893214383),(956,132504104575133),(957,131951596937240),(958,8929260079443331440723),(959,4746653365566915461932287771361414),(960,15302484168),(961,125358218739910),(962,10469515325),(963,70375052943420),(964,1035913683047817277),(965,1089956879381569597),(966,1058451471387484224),(967,14631461015),(968,15503745190),(969,132502896615590),(970,1035923583082487942),(971,16711983288),(972,16174882992),(973,1089970077414260850),(974,1116994424628682904),(975,3800457156886654279727),(976,175928236318776),(977,103916131229862),(978,16174678125),(979,74962292980016535538368664),(980,864792845160399020),(981,1695939),(982,5755947167479040057369),(983,8486484158686758821927),(984,12953493680),(985,1540340481685938263),(986,103916265373852),(987,576527279736995896),(988,131954348826798),(989,226507516026905),(990,8929206029652008542303),(991,113809588076679),(992,12618090917005437362255),(993,8634008572235994972295),(994,7600882800123070988383),(995,29922832695026112912244742),(996,166033436827686),(997,986406528176275590),(998,16175136877),(999,131955221332032),(1000,132506721984687),(1001,113810661818503),(1002,13651153631026661179442),(1003,233653401935910),(1004,564559297937638673671957897362),(1005,128654740119690),(1006,1035947774887903327),(1007,4243215040703856238634),(1008,21475860545),(1009,1116976274834137143),(1010,1445718706331508762),(1011,1089990971020664967),(1012,16645005485),(1013,1117021362126258219),(1014,10335928343),(1015,13893189807),(1016,981897978934050843),(1017,3121467),(1018,13892763783),(1019,1441222257623441463),(1020,13872496541113814605880),(1021,1666395090623021111),(1022,1040438178900009098),(1023,103915594293390),(1024,8486322025257252274310),(1025,1414193508939915290),(1026,1089998115766198441),(1027,3416427),(1028,8412526042313250930856),(1029,132506990731465),(1030,968379483135492160),(1031,1089984367642452046),(1033,1396207697464320022),(1034,1711436585461702716),(1035,117269494126181939113377821),(1036,46525008281619256032265559588387078154),(1037,13087727702),(1038,96725208226832058317021231),(1039,14161199251),(1040,1117012568180719711),(1041,8043708237934213775455),(1042,125358755643586),(1043,15571148995),(1044,9150454358654328406168),(1045,981897980679020598),(1046,131954280882240),(1047,981897978665754648),(1048,136353804820632),(1049,119861130412127),(1050,1040449725315760270),(1051,10403078286),(1052,1204366),(1053,125908444364895),(1054,7896134285344537362527),(1055,129206509232267),(1056,12953518253),(1057,8412701703591519912031),(1058,1053959974374162527),(1060,1080981572138434655),(1061,127006680727726),(1062,11208343687),(1063,981902378188660782),(1064,927840490828922958),(1065,111838699131638170830815314),(1066,11745280135),(1067,117661570228358),(1069,75264561576132708304085172),(1070,74962330121231253121048671),(1071,576512435457507354),(1072,70375052943416),(1073,1441220604597829661),(1074,1085497268139204777),(1075,13356005721448725102666),(1076,136905372786864),(1077,125358017364121),(1078,66526762246199),(1079,132506856521956),(1080,1040449725517127830),(1081,9187564045425673273538),(1082,1544765462205054998),(1083,1035925232752582790),(1084,27918336094),(1085,25569525854),(1086,576529479565672542),(1087,576529479028449336),(1088,136905372827879),(1089,37782916841614476010971165),(1090,38690090763120168722120729),(1091,4722929499349828771865),(1092,576529479028686877),(1093,13893189767),(1094,8486331036855090659496),(1095,824256049930616982),(1096,131954482659440),(1097,62128715735100),(1098,1121523315976364201),(1099,8560329705974331457730),(1100,12953452605),(1101,1058472370632253645),(1102,71032878431571747085549762),(1103,1080992019110232231),(1104,1228939),(1105,1121528814071767268),(1106,125358755643542),(1107,576512435457441821),(1108,16174825648),(1109,13355827335),(1110,132506856513737),(1111,262474119589653374185372729350),(1112,4722884448507866308634),(1114,1085497260689072184),(1115,136902151209143),(1116,119857237680263),(1117,1950129011758170168),(1118,12953550905),(1119,11745304711),(1120,127006881923177),(1121,14698537158),(1122,126456924520550),(1123,1711438235534458909),(1124,7158129430352400441490),(1125,12282085511),(1126,1080970025790455976),(1127,12953518141),(1129,14020088512500852465771),(1130,16174129257),(1131,9150666051479267508390),(1132,932346290217803914),(1133,16175153353),(1134,8389378113),(1135,4722848419712927916061),(1136,1121502422705299632),(1137,8560329705972183711912),(1138,1089971726278901906),(1139,133056410607751),(1140,136902151110809),(1141,132506923630797),(1142,4722888963654916227154),(1143,136904500273346),(1144,132506856521931),(1145,14698094739),(1146,927821796849270897),(1147,864790096045736000),(1148,132506990420141),(1149,1085497268072095913),(1150,133606837706953),(1151,8855491110951476633678),(1152,1630361895557480459),(1153,13892640843),(1155,9150666051479402201286),(1156,873798944500670602),(1157,100067437764751),(1158,1540294300586926102),(1159,1080962878159519856),(1160,4612231017208580898872),(1161,14698340499),(1162,14698537161),(1163,11437373169657520111641),(1164,136904500068509),(1165,1558297154224275485),(1167,2535600816102142132265419658395682),(1168,125357748928669),(1169,819754099772031030),(1170,1085463729074946190),(1171,1053938531213361290),(1172,13651108582384393183287),(1173,9187564045425740382402),(1174,1044962122311000233),(1175,13893157039),(1176,106115490029721),(1177,106115020071065),(1178,106115221594269),(1179,72539681625894415052931112),(1180,1040428282691272873),(1181,9150670554529273585864),(1182,29058523178),(1183,94909827478771120194125871),(1184,113262583488576),(1186,9187573055923462537397),(1187,1396179110161997846),(1188,132506923163821),(1190,873796744135131270),(1191,13892763787),(1192,1053938531213467790),(1193,114852675792886373519163437),(1194,8486470663288824971398),(1195,1040432681274695830),(1196,7158124910807975280774),(1197,13893034119),(1198,1121529913448792245),(1199,1026919682966642856),(1200,14429692051),(1203,69823804979453883109982342),(1204,73148498413213370851410054),(1205,2089335797133173826439968242941962),(1206,13651113095329869389879),(1207,15369437304),(1208,1396179110161997862),(1209,125908511481958),(1210,1360215744151404591),(1211,58827899027503),(1212,73148498413213370851410063),(1213,1080992560945946667),(1215,963870386017198219),(1216,873799495061913738),(1217,1085496166949920910),(1218,1121528813870399654),(1219,981868841540862042),(1220,125357345972377),(1221,864787345521631296),(1222,8043645166094993940544),(1224,132502963724459),(1225,8486466149785069477952),(1226,101716571013289),(1227,788225053686874250),(1228,136355548954703),(1230,316950432973898964300431220765),(1231,136355080093864),(1232,8486335539904828006570),(1233,381132867843024945417094249919360106840071),(1235,968374534997622918),(1236,7600842269375960531078),(1237,8486321992267675230262),(1238,8486321976872633163830),(1239,119860592779354),(1240,15369617521),(1241,14631379100),(1242,869298093920968847),(1243,136902151110825),(1244,16107815036),(1245,1062978720112394410),(1246,9187577558973266985127),(1247,69520208325863988654358696),(1248,128655277023401),(1249,1855551773537558588),(1250,8855473044873370263623),(1251,136905372336297),(1252,132506721837225),(1253,229252201160730),(1254,1558304301049831450),(1255,16108036281),(1257,8892398125847945208002),(1258,247613398103490327562007363609),(1259,579425459663930110100834369670),(1260,1121502422369714342),(1261,869295894897680527),(1262,132503836164269),(1263,986394982230483078),(1264,1103483076057931942),(1265,6752183951195412414550),(1266,1089972277175812262),(1267,75264635363083714307678358),(1268,8892199938323725557814),(1269,1657391190910009447),(1270,563016481593081912),(1271,129207314800782),(1272,1067481766359851174),(1275,16175112368),(1276,1035941172315086919),(1279,12282208403),(1280,75264635363083714307678375),(1281,73449327915567977048694848),(1282,7158129430351393734795),(1283,16242204843),(1285,136353267253361),(1287,15772254364),(1288,1121530463808970936),(1289,7158165463547801387146),(1290,7158160955548516860042),(1291,1121523863249158325),(1292,1711436585998639133),(1294,9150639029324163661929),(1295,4624869764775942602002249773301894),(1296,8412584591307564245134),(1298,1116991675178483832),(1300,100615649910926),(1303,1089975026022015142),(1304,13355924648408021327914),(1305,13651113095330339184727),(1306,125358755561629),(1308,136355684065397),(1310,133054732320881),(1311,13825441905),(1312,124806650757288),(1314,1026919682631073959),(1315,8412526040113757872262),(1316,1090003059340124272),(1319,1040432681274720431),(1320,563016481593081916),(1321,1040437628540108969),(1322,106114684625049),(1324,28522143791),(1325,75264524642109965081100456),(1326,8892393620596365697209),(1328,1053942371987087403),(1330,1035926881885814886),(1332,4722830405312002252842),(1333,9150620988537844391975),(1334,233104854622302),(1335,9150675063618673557560),(1336,128651182333995),(1337,8634112112688173015079),(1338,1360215745762869295),(1340,100063209406518),(1341,10268360732),(1342,127008962789574),(1343,4722911480553876996152),(1344,123617129618052973334986786),(1345,7708226811946787259666526789664825),(1346,1914089222441812010),(1347,932341891634380939),(1348,8523413693231168536719),(1349,72846414748459278966317232),(1350,563008780447752218),(1351,1163291),(1352,13826056343),(1353,1228827),(1354,1163287),(1355,11437769549102730117175),(1357,129202817548312),(1360,132504104665261),(1361,4722929496602325114974),(1362,1562817796281614365),(1365,127008023109771),(1368,5030631862443092946351995080130616),(1373,1360223442612191279),(1374,14429913271),(1376,1117012568717885592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6434a87891221 0x102c31687528e27 0x25a2316c6bd013a 0x11c36f803f0fde) (w 0x1af404e862d001e 0x161a316c4090816 0x20cc04e8955103e 0x102c20483370c5a)) (q (w 0x153c1b488f0866f 0x1cbc1b485788813 0xa0c15882c70a9f 0xa6c46142838d9a) (w 0x102c35a84410e5e 0x1f2a05dc0bb066e 0xa6e05d809d0816 0x11c07184070885))) (q (q (w 0x14443f782d50b4a 0x209415883d7058a 0xdac14d840b0632 0xc0440d809d062e) (w 0x1ca205dc3370176 0xa742a7429b8476 0x20ec419833f10de 0x244c00987c4880f)) (q (w 0xc7c19c833d019e 0x20cc19b8441080e 0x20f2203c0bb1076 0xbc22bcc013002e) (w 0x1144bc42f1812e 0xbc417786df13c6 0x2744aa83010a0e 0xbbe05d84070816)))) (q (q (q (w 0xbc633b83490ca9 0x2092283c8c70b09 0xc64316c3171276 0xcdc40d82ef0e3e) (w 0x2ee20383010176 0x1d6a177ca7d120d 0x8e4239433784ce 0x1a0c347867f0b1a)) (q (w 0x99414282790b52 0x110419a87ef05a2 0x101e1a0833f0176 0xdac19a846d0781) (w 0x213a203c0bb080e 0x1c2402883c71106 0xc9c04680d314f6 0x101c02d86570cbe))) (q (q (w 0xade02382b688db 0x1ff44ff82011581 0x11b403482b70a02 0x16c05d86250816) (w 0x80c0344201880e 0x1e0416a80470ffa 0x18943918201063e 0x80605d840700b6)) (q (w 0xe02236c07500d1 0xe5c14282d1077e 0x2ec2368325064e 0x101c02d82010cc2) (w 0x22041638724850b 0x18941008661050a 0x2ec203805b0e46 0xd7442b82ee8403))))) (q (q (q (q (w 0x20cc05d843f0882 0x9e418f840b0402 0x15e441d8833067e 0x15e41e0840b0402) (w 0x102c10088331076 0xc5c3c042018176 0x2ec1b789730da2 0x23fc28342858402)) (q (w 0x125a203c2dd077f 0xccc01b8753052a 0x27420580cf01a6 0x462142c201050a) (w 0x2ec10082850632 0x16141a485888233 0x2af41a1837e852b 0xa1421e88a3104a))) (q (q (w 0xdac10083011036 0x201205dc1190176 0x76c4a341198eea 0xab4412420180ee) (w 0x18fc13c428584ce 0xcce18c83170d16 0x21ac21881ed0569 0xb0c01d440b889e)) (q (w 0xa0e141803b8da2 0xb0c16386d10561 0x14cc257894688db 0x292436b872888e7) (w 0xbc43de829a892f 0x4c00b88228537 0xf142264501801a 0x130c3a0823b116a)))) (q (q (q (w 0xa5408e82f110c6 0x44d14507889e 0x34c00f83868003 0xa6a2bcc09b0522) (w 0xc6c41781ed087a 0xa6e41080bb1056 0x147605d851d0bdd 0x18d432185151189)) (q (w 0x153c42e833d1122 0x1dc04d83110d82 0x10fc19c835d019e 0xc6c15a81ed089e) (w 0xce6220833f0666 0x16361e383490cdd 0x11a622784690865 0x16a622785c50c3d))) (q (q (w 0x35c23483651031 0xbc1d380770396 0x14cc257847f000e 0x11a60f6844f0866) (w 0x11fe0048095074d 0x304411809b019d 0x62c1c5846908fe 0xc6c15a88a907d2)) (q (w 0xa5416382bd0a3a 0x1c7c28088250686 0xefc1a485b08b8b 0x129c23e87411032) (w 0xe1c07e81cb095a 0xa5422783610716 0x60425788128693 0x113c21984690a66)))))) (q (q (q (q (q (w 0xd243ee436183da 0xc441b08349871a 0xf401b80d300ee 0x140441282bd03da) (w 0x1cec2d482950e3e 0xd242344037805e 0x33c24880770622 0xaf40f6802f006e)) (q (w 0xa5438f8501104a 0x111a017c73b0b52 0x14b43a083bf0b1a 0xde39d844f0862) (w 0x36406d82390af5 0x39c11e848481b7 0x113c08580db0bba 0x36e20e836503da))) (q (q (w 0x39c23d823d0a75 0x36c00180010bba 0xe443a6826d0926 0x106c1b281ed089e) (w 0x1d042034001883a 0x1cec22784330a5a 0x5ac05480008007 0x208c04a847f019e)) (q (w 0xe2c1c687dd0af2 0x209415e802f0006 0x16a414a871f0a02 0x17140f680370e76) (w 0x208418d82b50b52 0x1404412834305e2 0x628e83390e3e 0x421e87bd0979)))) (q (q (q (w 0xad441081ed089e 0xd0c14a82f10636 0xce438f8501104a 0x20542dc40018a3a) (w 0x141c39d4003923e 0x107420d85a90006 0x130c3a0844d0e52 0x131435b84330476)) (q (w 0x20941a1829510c6 0x14041788001023a 0x20840f6844f0e3e 0x147418d82b50672) (w 0xa54000811d0536 0x1c7c28088250686 0x1952000c51d0672 0x210c419402f8696))) (q (q (w 0x1eb2000c0011076 0x304031840d081e 0xc3428880cf008e 0x2484368850b05aa) (w 0xc6c15a87810f06 0x145448740378f56 0x3dc4b9867f06d6 0x179c01b80f901e6)) (q (w 0xde00080bb0636 0xad436884b10d31 0xa0c353831b0f02 0xde00080370d1e) (w 0x1034243853704a9 0x33c02380c100c6 0x142c16a830d0a22 0x24843c087830da2))))) (q (q (q (q (w 0x1a3a06dc0010f56 0xdac48781ed0a2a 0x3dc2fb89730cfe 0xad406d80f901e6) (w 0x2ec01b811d0636 0x179c43140378002 0x20542a084cb0636 0x1a942cb811d0476)) (q (w 0x1a7c141892101b6 0x2ec01b868b0d5a 0xde22180010f56 0x36e06882bb05a9) (w 0x42e34b879f0bc9 0x11b438984b1092d 0x43d582b51242 0x209405d85e7087a))) (q (q (w 0x414286d10f56 0x42c300423d8636 0xc6c05d85e7047a 0x414287ef0da2) (w 0x3d43ce870e8217 0x248416383c3029e 0x1fbc1ad810b023a 0x2ec14288250da2)) (q (w 0xc6c21e80010f56 0x24bc18880d28217 0x1e8408e88cd00a2 0x19ec3fc85330996) (w 0x243c10984cf03da 0x1a2c2fb836b0ad2 0xd9c07980f706d2 0x2ec18d810b01f2)))) (q (q (q (w 0xcf201bc001006e 0xdc000c0010f56 0x42c19c85f68217 0x15a01bc0370176) (w 0xdc085c0bb00b6 0x472000c001006f 0x10c40ed81e70e1e 0x28e4469853f0d6e)) (q (w 0x1a0c33f843f0d0e 0x3e4227836b0882 0xd0405d85f70d16 0x600080370d1e) (w 0xde06f80e911ad 0x15c074c3170001 0x199a02dc05b0176 0x10fc02d402f805e))) (q (q (w 0x198c1a58650823b 0x9bc205851c847b 0x211213ac27504e6 0xfa442488d30882) (w 0x14b43a08447078a 0x47411e841104ea 0x16c000844f053a 0xbe074802f0cca)) (q (w 0x2074c6b30aad 0x6017805b122a 0xbe052806b13a9 0x271a02dc395112d) (w 0x296c1ca83830256 0x418c810a823b 0xc6441d88428217 0xa5a11ec001063e))))))) (q (q (q (q (q (q (w 0x36c19a805111c6 0xcf41b380f306d2 0x418f83190176 0x8f43d5810b047a) (w 0x110408540018216 0x28406940018002 0x1e743da40bb9072 0x9e206dc25904ae)) (q (w 0x22ba085c6830c72 0x196c2f4423d84c6 0x116422986a684eb 0x19544e686768507) (w 0x1cc33b42958d42 0xa6e2dd89cc80e7 0x182430e845311bd 0x186c306857f0c2a))) (q (q (w 0x115c12442b58002 0x12cc26884c1052a 0x13ba15dc2230976 0xc364e682f186b2) (w 0x2672188c1ed0ad9 0x182430e83c708aa 0x185c2bf860d0c2a 0x115435243398002)) (q (w 0x401a834988a6 0xefc22a864e8697 0xd66000834910f6 0xeb21b0c0010a51) (w 0x130426187010e82 0x7cc3f882bb0dc6 0x115c32985611242 0xc6418d8317045e)))) (q (q (q (w 0x195432486470c12 0x2af215dc0010c9a 0x446e437f86fe 0x180c43686ac870f) (w 0xac41bf82b5070e 0x21bc454892107ce 0x10f418c831706d6 0x26c27a42b58002)) (q (w 0x2c40678491012a 0xe1c19c437f8152 0xefe37f86e28723 0x15a41e381f310fd) (w 0x248408583330c22 0xc643b583910686 0x27321c8c3170636 0x7cc039824909ca))) (q (q (w 0x15d449087730f0a 0x1a3c353861d0d5a 0xc5c18d83190722 0x16241df88c68493) (w 0x24843b583c703e6 0x19c430686750aca 0xc64124866b0cee 0x221a124c3170636)) (q (w 0x185434f856d0ed6 0xc6418d82490d42 0x10f415d8001087a 0x42dd4249856a) (w 0x114c11c84de856b 0x194c2c287f10282 0xaee000864d0caa 0x405882390b95))))) (q (q (q (q (w 0xefe0f687b68723 0x42cb85510afa 0xe461518390880f 0x19d42b283bf0be5) (w 0x101e00084070722 0x114c33a83910b2d 0x24f42774407880e 0x101c33b8073139a)) (q (w 0x114c1df44078282 0x1a8434f856d0bf6 0x16421b82bb080e 0xe2c0c7818b074a) (w 0xdac43788a91242 0x10f418c831b062e 0x195215dc2490002 0xd2415a435986b2))) (q (q (w 0xdfe1bf89cc877f 0x19c42c483c71111 0x29b2203c0010692 0x164c0a083c708d6) (w 0x27341bf80b100b2 0x41df84070546 0x1cc141829a86ff 0x41bf86770d5a)) (q (w 0x106c001844c8537 0x1edc36185390332 0x17ec0f686bf09da 0xd241a582390162) (w 0x1a6c34f856d0b22 0xa6c31986a10cde 0x270a001c00106b2 0x84c12a86bf044e)))) (q (q (q (w 0x19fc34784550696 0x248408580f901e6 0xc6c18b80030686 0x10f415d80010632) (w 0x149420f40038492 0x92610589348217 0x2ac214dc1ed0d81 0x16840f6829b0a9e)) (q (w 0xc6c229855f013a 0x1d5c19980770632 0x4c00b82710c86 0x9ac006826f04ca) (w 0xe000843d0006 0x29a214dc18f136d 0x79c29e42bb8002 0xd2e0af814e8667))) (q (q (w 0xd6622a84570c2d 0x26da1bfc2830d59 0xf1c06243bf830e 0x836106833a818b) (w 0x413a85190bd1 0x3cc1b488e28677 0x1b5c30b436986ce 0x102e0008786880f)) (q (w 0x1dac356845b0c39 0xd261a4837e8837 0xdfe33b84570c19 0x1872014c2910051) (w 0x21b2148c3590e42 0x4142fe43598002 0x1ee4414441f8d26 0x111e000885e886f)))))) (q (q (q (q (q (w 0x194a227c78f03a9 0x1fcc2a2445b901e 0x418244699432 0xcbe000832e860b) (w 0xcaa196c0010659 0x4184432b8002 0xc2e000830a8613 0xcc2183c001060d)) (q (w 0x416643318002 0x11b600089ec859b 0x221223dc0010a31 0x435f447f8002) (w 0x121e0008706890b 0x1232249c0010d85 0x42a4448d8002 0x129e0008878892f))) (q (q (w 0x892228c00108a1 0x410c42258002 0x16600080588433 0x1d82258c0010e2d) (w 0x445344b38002 0x1316000891a897b 0x23b2267c0010d8d 0x436544e58002)) (q (w 0x1406000887c89df 0x13b2283c00114a1 0x41d644ed8002 0x142e000872c875b) (w 0x137a0f0c00103c1 0x425a44df8002 0x14560008892896b 0x57228cc0011161)))) (q (q (q (w 0x453f415d8002 0x14a60008a6e8a3b 0x1eda296c0011545 0x401a45338002) (w 0x60008860806b 0x26ea29bc0a90661 0x6344408443029e 0x1e0419e82c70316)) (q (w 0x1a1c392831f1152 0x1aac22b86190c7a 0x14fe05884b88a77 0x182a2a0c4e10611) (w 0xcda2a4c66708ae 0x153e18c859b06d6 0x15d22abc875060d 0x184a2bcc55b08ae))) (q (q (w 0x32a2bdc69908ae 0x113c206458d834a 0x16a611c875e889f 0x16c634784570c21) (w 0x16ee32184570c0d 0x1622e2c6f70599 0x1ce418445cb80a2 0x18222eec081020a)) (q (w 0x12722f2c65508ae 0x187430a857f0472 0xa5c00381208c4b 0x1714275412193ae) (w 0x1c7415189cd0caf 0x179430a857f0162 0xa8c32b82948cb7 0x9f422b86a100e6))))) (q (q (q (q (w 0x15ec09085e50cb6 0x14ec490843d1146 0x15241bf85b10b76 0xe7421e886e8243) (w 0xc642d8853b0242 0x4862dd85b111de 0xbd43c78009074d 0x95438781b5081a)) (q (w 0x248411f80fa852b 0x9540c6818b052a 0x144421a843904b2 0x228c43787810b36) (w 0x48421e836b0536 0x10fc18f83190a76 0x7c08f42958a76 0xe7613e85dc823f))) (q (q (w 0x202221ac7030989 0x1c6229dc20f0416 0x15ee0bd817d003e 0x6f60bd81bd02f9) (w 0x17222eec3f50885 0x82c32bc90f08aa 0x4c417f465b841e 0x7f44f08a1085ff)) (q (w 0x22040b388688cbf 0x24033895482cf 0x5043f086ae80cf 0x132c24f881c8ccb) (w 0x33c05b84f08cd7 0x22c04384f08d5f 0x1af628681ca8d6b 0x129a35fc0451249)))) (q (q (q (w 0x3c50246c18e82 0x1b1e0a082248d87 0x1872071c04901c5 0x4541c446cb8822) (w 0x1bde17384468dc7 0x246237fc2e70661 0x1c1e2d8841b0b76 0x106c2d8833700e6)) (q (w 0x1ec0d7813a8e13 0xfe41ff80590202 0x24bc1ba83b5121a 0x1b1428484dd0a42) (w 0x13ac274827b0502 0xd3c38483310ece 0xdfc1c5876d05ce 0xab419b86a111e2))) (q (q (w 0x15241f08121053e 0x1c9419185790632 0x19042d8841b0b76 0x109203dc2910d1a) (w 0x1ea40c8843b01e2 0x1fbc1ca816710d2 0x4841fa807b052e 0x106c2dd831f0632)) (q (w 0x1cc3b4407b8522 0xb1c1bf888113f2 0x152418f8121067a 0x106c2dd87250632) (w 0x1ec38382910b62 0x406509805880f7 0x1d9426289190afd 0x22742f287c109b6)))))))) (q (q (q (q (q (q (q (w 0xdfc1ca82e70c26 0xc7c09084411256 0x106c2dd83190a92 0x1ec22b82910b62) (w 0xe0c09581908277 0x1fbc1ca816710d2 0xa7c15186090b36 0x173c4c041af8632)) (q (w 0x23c4157804d0872 0xa0649782d105ae 0x17a4140805b0e39 0xc14486827b0102) (w 0x15e42d885bb0e4a 0xd7403d84570646 0x152417383f50276 0x106c14881210632))) (q (q (w 0x1d940d7832a80b7 0x115c30a805b09b6 0xfd409d835d00f6 0x48418c854905ce) (w 0xdfa02dc41b0522 0x16ec18f805b067a 0x16202dc5b10836 0x2c50f407b82e2)) (q (w 0x220444d400b8022 0x2732090c71504f2 0x67c28f413b89a2 0xe5441341af820a) (w 0x156c04085e88503 0x56c0ac82228523 0x9d62f38274852f 0xd1a157c19f0aad)))) (q (q (q (w 0xb32182c34d033e 0xb9c196434789ae 0xfe6028892686ff 0x125a20dc2e70615) (w 0x114226ec3fb0a42 0x52c32e44e98a2e 0x145e22a865489d7 0x112228fc4e10615)) (q (w 0x104c25345498d82 0x22ec246441385ce 0x91402d824c8aaf 0x11ae2358450849b) (w 0x25722bcc1b9142d 0x142422845b18416 0xf1c22a85488b77 0x5f408f817a8a93))) (q (q (w 0x70e0e18392823f 0x11aa1c9c93d0919 0x1cdc246446b8546 0x1796360844c8b9f) (w 0x95c12a813112bd 0x8b402d840a8263 0x104424345e7848a 0x9f42a08360890f)) (q (w 0x179611785e48e0f 0x1e02280c4110a01 0xa6616a82d70532 0x1a0c31c89190691) (w 0xcf418f83488e13 0xd22389c6830c72 0x10f435147178632 0x166c1ce864e8e33))))) (q (q (q (q (w 0x83c387439d8d26 0x210402d471f80b6 0xe761ce86608e43 0x139c34d83570d45) (w 0x238c05882390972 0x16c0c185e1073a 0x17f404089cf03b6 0x16744e6439d8cc2)) (q (w 0x1fbc0bd864f01fa 0x10f434d8a8d0bc2 0x57c05884e70d46 0x17f4040839d04ae) (w 0x243c39081db0406 0x16c38b86610e3e 0x1c4c33887090b26 0xb0c191856f0d4e))) (q (q (w 0xe7634186390e4a 0xc36389830d0ce1 0xbc419682e70e31 0x1fbc327830d0d36) (w 0x1a0c31c87250586 0xbc638986710162 0x10f41e183050d45 0x17840a784b90d36)) (q (w 0x1c5c330808105e2 0xb1c16183230ade 0x3d434186390e4a 0x82c12a80b1044e) (w 0x1c4c338839d00b6 0x2332178c7090b26 0xbc42fe81d31402 0x82c12a81bf036a)))) (q (q (q (w 0xd2402d839d01e2 0x8601080c8836b 0x280201cc1950071 0x16ec1da4195837e) (w 0x5a60b483dc85e3 0x892182ca5908a1 0x11541b04225833e 0x3c414e83a2861b)) (q (w 0x4821cec85b0876 0xa54354412187ae 0x139e22a84530d46 0x13722cec1850b6d) (w 0x9f420d44dd869e 0x16de02d83608837 0x16ee30b86d70495 0x18822f0c6b7092d))) (q (q (w 0x7f44a246b78f56 0x694211844e8daf 0xa0431c444f83fa 0x1c5e04083088e27) (w 0x1c6602888370de5 0x144254883f1429 0x1c8e18182d68e3f 0x1c8a396c43d11c9)) (q (w 0x80c46c800700a2 0x100c2d64723806a 0x75c0ea89e712ae 0x962201c0350406) (w 0x16b601a82030306 0x214439bc1bf116d 0xd4101810d1402 0x1e8c45b45ad8b5a)))))) (q (q (q (q (q (w 0x80c3cb87d90e73 0xd44ec805f0c42 0xd410185ad04b2 0x4342f845ad8806) (w 0x57c3a5410d9012 0x10fc288844f021a 0x94c3738797087a 0x216a2f8c0350406)) (q (w 0x17c45178a01037e 0xd410186e704a6 0x45404e8722837f 0x942a680e084a7) (w 0x38a2f8c18105ae 0xe743c885f1003a 0x27644f2805f036e 0x17e01a820304a6))) (q (q (w 0x28040bb84231441 0x60c02f858d13b2 0x100c2d681bf030e 0xd410187970852) (w 0x99413382d880bf 0x80c43b825881c7 0x44446641bf8046 0x44601a81bf0406)) (q (w 0x1a820dfc6c10895 0x10ec20781bf0a16 0x89c5178133087a 0x65c45b8259119a) (w 0xd4101811113b2 0x173c02c411180b2 0x80c08881d701fa 0x193a02fc05f006a)))) (q (q (q (w 0x190c48c41118a2e 0x17c387870908aa 0xd240ff80f301e2 0xd2402f41bf80be) (w 0xb66101872084a7 0x65646681950f45 0x80c16c890f116e 0xb6612981bf00be)) (q (w 0x100e10187210b91 0x16c44ec829d113d 0x1cdc4de4423834a 0x6dc1ce450b8406) (w 0x100c211850b13b2 0x1d1c45b41b78406 0x80c3cb81b70dce 0x80c16c8455119a))) (q (q (w 0x17e02f81bf04a6 0x276439c8aa10195 0x17c0dbc4290406 0x7e43d18254837f) (w 0x289422985c884a7 0x22a40c6825305b3 0x6fe02f81bf0d6e 0x17c0df81b70069)) (q (w 0x8c2ea8a46836f 0x32a0dfc1d5111a 0x10a447081bf13ba 0x29120dfc2030f2e) (w 0x80c3cb81bf031a 0x22dc2518258837f 0xfa20dfc203037e 0xd143c182c706fa))))) (q (q (q (q (w 0x291c1e0824f1366 0xdac14c801f10ee 0xf0437041d5831a 0x7c16283bb0f2a) (w 0xfbc29a82d705a2 0x1adc1b581d507e2 0x6de02f81b7037e 0x6da0dfc4e70d55)) (q (w 0x194a0dbc05f0df6 0x94e01a81d588a6 0x964251818d10a1 0x94c10186fb116e) (w 0x6dc129c05f0caa 0xb4419a86cc836f 0xfbc29a811507b2 0x202410183f10f26))) (q (q (w 0x62c4fb81f903fe 0x6dc0c5825304b2 0x25c18a405f80be 0x18620dbc28b05e6) (w 0x16c30a861309ba 0x94e1cf89c883ff 0x22206ac04d01a9 0x1174125408983f6)) (q (w 0xcd600986c283f7 0x1afa1a2c65b00b5 0xa04439437d8292 0xa262298288873b) (w 0x21ba1cfc453090d 0xdac15843c186d6 0xf66139893a8563 0x1caa005c0fb0015)))) (q (q (q (w 0x1443bf40fb88ae 0x100e22a852c87e3 0xcea211c05b0b75 0x564332433b80b6) (w 0x576141815c88bb 0x92a0fac45903e9 0xd22141c24500b6 0x116428e4345868a)) (q (w 0x9de13b83d8890f 0x17921ecc4530a01 0x25c033445788ae 0x25e0c5805880cf) (w 0x254a0aec42902b9 0x26fc38744dd846e 0x22b40b4829d14ba 0x5a601a8349070a))) (q (q (w 0x95c0fc818d05b1 0xe140b4834904aa 0x1a3c13c834102d3 0xd242298643067e) (w 0x5a413c429d806a 0xd0414e868b0c7e 0x5a601a8349067e 0x5a40c5863f1151)) (q (w 0x22a214ec0350692 0x62c14e84530c86 0x110401a834902d2 0x19d4229867682d3) (w 0xe1616e805e853b 0x139e0c187ff04ad 0x2c403984530b2d 0x2af45604501853a))))))) (q (q (q (q (q (q (w 0xd416c81f900ea 0x1d60e786fb02d2 0x1d412782d90069 0xd203ac6fb039e) (w 0x74a01ac0750692 0x10a44b780cb148a 0x6d203ac0350406 0x11542c940cb870a)) (q (w 0x65403a41698b32 0x22dc101825902c6 0x1c1c3494195806a 0x101444a83850cc2) (w 0x175c4ec81330876 0x96409581d700ee 0xd40ca83190406 0x1d202fc05f0196))) (q (q (w 0xa6c12c81630946 0x17c01a8203116e 0x17e0f68492806b 0x1d649681331271) (w 0x223a065c14b023d 0x19ac24641638256 0x185c0f386a4832b 0x45c49341d38bfa)) (q (w 0x7e61ac86ac83af 0x1c32101c1890b39 0x249a127c0bf017a 0x1444f780510fa6) (w 0xfe622083f8870b 0x67c0e684af0919 0x1dc02d843f0c32 0x3f42f4824f0eb2)))) (q (q (q (w 0x93c386854307f2 0x1872127c461070a 0x3f430c819f0b52 0x2e4169843d0afe) (w 0x17a449780250e1a 0x34405487190e3e 0x9602880d300ee 0xc2e0e6846f0615)) (q (w 0x15a1c2c9c50c9d 0x1512034c069006a 0x6ea1fcc2390906 0x69c17981b70a22) (w 0x13143818802834f 0x6ee0cf8468836f 0x18542fd87f70d3d 0xad615a89cc880b))) (q (q (w 0x194221dc5c508a1 0x104e32286470826 0x11a601a805b0cd5 0x7740f182ed08c9) (w 0x676041819c85db 0x496094812506e9 0x17ea1bac07d0f8d 0x1f4c400446f9356)) (q (w 0x10ea241c0510302 0x1854151805b1326 0x2dc386443b8c1a 0x143426f44a3819e) (w 0x10444b6450b89da 0x147636e86148a2f 0x14b630a805b0609 0x1f0c02c4535806a))))) (q (q (q (q (w 0x14d601a870d0a6a 0x356054809901a9 0xd8426889030661 0x186417380d500b6) (w 0xd4306843d006a 0xd438685350566 0x196206ac0350c16 0xd7c33486851466)) (q (w 0x1cc434e42b386ca 0x14d634a86a90d56 0x6522c6c01d0f7d 0xb5a0cac03500b6) (w 0x1232146c28d009a 0x1f0a16bc03500b6 0x2444ab459d800e 0xf1c27489ea8123))) (q (q (w 0xe0c09a88d689d3 0xb9422085888707 0x119c27d835109ca 0xf640d883cf123e) (w 0x16042bb858b0a0e 0x1044201859108b2 0x1164218842d0252 0x11642f0841109de)) (q (w 0xb9c15743cf8b2e 0x2e405b84f6855f 0x291452089848807 0xec29787808863) (w 0x14be001828b05a2 0x394179809510e1 0x15de3b7804d008e 0x522c0c0510edd)))) (q (q (q (w 0xa4a120c23f0482 0xe022c4c11511ce 0x276c06643819522 0x162e04d80d2819b) (w 0x115a0dec9910379 0x140222bc69f078e 0x2704120821311e6 0x1a2c12c87b104ae)) (q (w 0x332109c4af091a 0x71c0e681db00ee 0x180410e80a90426 0x7c02284f701fa) (w 0x1fac09b817b02fa 0x194c0c58998803f 0x1fac00f80a90de6 0x102c30d401f806a))) (q (q (w 0x7e10d801f00b6 0xbe01782fd0149 0xad2066c7e709e1 0xf0a0bec673037e) (w 0x1e042e1837b13a6 0x71e22182e10f06 0x15c2109c50d02dd 0x18f434380811312)) (q (w 0x22f210dc0350bfe 0x142c23d8241844e 0x127c0b781710a1a 0x2e406642b5891a) (w 0x33c0698663016e 0x18ec15a80770436 0x33601a85ff0d0a 0x11ec05981df01cd)))))) (q (q (q (q (q (w 0x4e410e810301fe 0x123424f816f02e2 0x1d1435a821b8ae2 0x17fc342863b0b82) (w 0x2a40678077006a 0xc044c4897e843b 0x86a170c63d0d0e 0x14c1708663011e)) (q (w 0x33c03b801d043a 0x170406680a9151e 0xd42ff86850c76 0x762f181bf0ce6) (w 0x1aac11c850b02e1 0xd42ff86850c76 0x127c33985950162 0x6fc00e85e3091a))) (q (q (w 0x33c45c83a6803b 0xc8419e405380ee 0x86e343863d019b 0x20423f86bd0725) (w 0x18ec19f88250cc6 0x6fc24684af0d0a 0x1aa40f686870c7a 0x86c2b880350bfe)) (q (w 0x1a1c47785e3003a 0x1aaa00ec01d0c7a 0x16c24284c10fc2 0x7600e821b8c32) (w 0xa3a10ec6b50d5d 0xd6430c404f809e 0xb8616083d2851f 0x87417ec0b90921)))) (q (q (q (w 0x186210ec01d117e 0x7942ab43938496 0x110e028801c87a7 0x1862278c1ed0395) (w 0x1254287450b870e 0xe4a0a3c14707a2 0x1bac30c43938316 0x12560df84de87a3)) (q (w 0x143651e80510531 0x89c12b818b0d46 0xf4400e8687092a 0xe4e1c9801c87a3) (w 0x1aaa097c0ef025d 0x2442b843d187a2 0x740f381f30bfe 0xc64354409183b6))) (q (q (w 0x16c30c80010122 0x246331801d0316 0x209451e828b0a95 0x1a8c331863d0d0e) (w 0x18f445440918122 0x24b22d6c091092b 0x1e6c4e78995140e 0x2443d8838f04b2)) (q (w 0x36a2d6c01d0b5a 0x2442d685bb806a 0x86c331831b0632 0x1a1c22182988123) (w 0x248210dc6a3147a 0x12c14983b71016 0xc0431e86870886 0x16b600e80910436))))) (q (q (q (q (w 0x19ca2e0c4950435 0x130c2408441018e 0x16c30c878b0496 0x742ca85c10316) (w 0xafc0a340c78436 0x179419781590066 0xf443f084c10e02 0x62c30c83e102d6)) (q (w 0x5dc2d64033803a 0xea401980a901a2 0x86c0df86ab018e 0x17042208673003a) (w 0x91402d83d28067 0x1aa41918570818f 0x1e2a0a3c1e703ca 0x155c0408571043a))) (q (q (w 0x3f424684af0396 0x51c122805b0122 0x12c028829282b3 0xc0400e815902fe) (w 0x566019835d0122 0x17fc08a86db0b11 0x244180801d02b2 0x592048c03306ba)) (q (w 0x24430c82570066 0x277c0be4159803a 0x72c03b80cf0152 0x6fc328848d095e) (w 0x45c3cd815f0e96 0x76c0ac80fd021e 0x18f412b82590f62 0x17fc019869d003a)))) (q (q (q (w 0xce0488619006a 0x62c35186870a19 0x1aac285801d0066 0x1a1c490878a8067) (w 0xe4c3d240918c7a 0x16c04886ab089a 0x51c0004091848a 0x566122805b028f)) (q (w 0x121426085390121 0x1252048c24500b6 0x7404886190316 0x28f422182d48123) (w 0x24435186870f02 0x5660ac86188123 0x10841d081bd0e21 0x596139818b0e5e))) (q (q (w 0x1a8c24285130a69 0x7401981c102ca 0x18f404881470c32 0x24413987250d0e) (w 0x2460df86870c7a 0x743cc818b02b1 0x5960f68486828f 0x1c94354886b0ae2)) (q (w 0x1a1c13981470d46 0x51e01986950c7a 0x5de01984870d29 0x4d443283bd1329) (w 0x25243d882590f36 0xa3c00e818b0122 0x28f20bbc1770d46 0x62c351831b113a))))))))) (q (q (q (q (q (q (q (q (w 0x7b430c857104b2 0x18f434381db03ce 0x51c0488033003a 0x15e412a417782ee) (w 0xe8c3cd817d8416 0x740c581870306 0x5dc35481470066 0x52c29d414782b2)) (q (w 0xcc3438259023e 0x7040a389b7003a 0x5640bb86a90122 0x17fc01a850a803b) (w 0x32200ec6ab003a 0x1cfc04980351316 0x53430389088067 0xce01a873f0066))) (q (q (w 0x18241dc83ed1059 0x1dd40b18135132a 0x6cc03182150eb2 0xb4c4a6898103b2) (w 0x454303842911ce 0x24605180350066 0x47e16e80510c11 0x5ec09ac2030c2e)) (q (w 0x81c47b814b132e 0x184400781a313ca 0x24430d8033022a 0xe45094147806a) (w 0x3c407a81fd0cbe 0x24430d81470356 0xd401981150c0e 0x185c08f80c88073)))) (q (q (q (w 0x18440d1820312be 0xd42e682ff0066 0x24404688e48123 0x173401c855b022a) (w 0x814275408d806a 0x234373817b0366 0x45430880390ab6 0x10f401a85cd0066)) (q (w 0x4541f783828067 0x1734373803306ba 0xd743768439006a 0xd42e686e70066) (w 0xcc08a817513e2 0xa4a01cc0350b9a 0xf402082d50dbe 0x45401c8927000e))) (q (q (w 0xd42e6803306ba 0xe402280c88073 0x3b2046c0350b9a 0x61447b808d0126) (w 0x4540bd860711ae 0xcc1ae802100ea 0x1d601a85cd0072 0x24c38680491281)) (q (w 0x70403a84290dde 0xcc1ae802106de 0xd42e680390192 0x1cfc0d981348043) (w 0x3240bd802112ae 0x173408a86110072 0xd45014021806a 0xd42e681150042))))) (q (q (q (q (w 0x1b9c0d282028073 0x1043f74049949e 0x10fc4c682f080eb 0x182436f8293069a) (w 0x16c003803d00ea 0x32401981370c2a 0x173401081150072 0x45401c8927006a)) (q (w 0x8601a80330b9a 0x13ba019c0b10afd 0x7201cc5730ba2 0x15ac01c8075887a) (w 0x157c41282ad0da2 0xe62b083190ad2 0x15cc2b6845309d1 0xac42b7408d8632))) (q (q (w 0xc5c18c82c5011a 0x15ac2b4855f104a 0x144074408d8aea 0x123424f856105aa) (w 0xc642b9857508a6 0x25c2ad408d811a 0x15d42b683870dba 0xaac246849f1516)) (q (w 0x20942b0808d0da2 0x15d2048c5690abe 0x15bc177834d10ce 0xc6422885090122) (w 0x1b4414f828b0ada 0x15d2046c561011a 0x3262b9809188a6 0x15ba046c319011a)))) (q (q (q (w 0xab436882770072 0x209418c8561011a 0xb7401cc5690abe 0x23413b856e811b) (w 0x15a42af88250632 0x114c2f0842c811b 0x10f400e85750822 0x23ac1c583190ae6)) (q (w 0x3a62b4855f104a 0x1194172848f10a5 0xf64208815b123e 0x159c2ae85530362) (w 0x4a422c84970a42 0x121429c84110896 0x14ac2168a9b08b2 0x74208846d090a))) (q (q (w 0x1164046836f0752 0x3a42b783190ae6 0x15ba046c575087a 0x1524224838b0f9a) (w 0x10fc00e40e9885a 0x15cc074841101db 0x121429c852b0632 0x1542074c08d0ada)) (q (w 0x209407482390686 0x2442ba85690abe 0x141a048c3190ae6 0x154400e80e98472) (w 0x157c2b489210a5e 0x24418c8573062e 0x10442a440918aea 0x7dc117844a823f)))))) (q (q (q (q (q (w 0x4941fd819f0336 0x14e427f852109ba 0x11b42088485092e 0x741a7857508a6) (w 0x15cc2b585670aa6 0xb2c21f8002824b 0x15b401c8091024a 0x14f201cc319011a)) (q (w 0x9d42ab408d84ea 0x8e4276409180b6 0xd421b412588aa 0x15bc04085fc8253) (w 0x1d7c0408056826b 0x164405882390632 0x15b434881051232 0xd74191866f023a))) (q (q (w 0x1a841fa819f11de 0xd42fd816b052a 0x1a6c33f863500b6 0x1fac2298a70828f) (w 0x1a820a5c16b028e 0x52e0a0814b08aa 0x33c068897f082d 0x1740504159806a)) (q (w 0xd40ac88b9074e 0x190c229863e80bb 0x3e407982d882c7 0x68e0ea865482ef) (w 0xd430184550bf9 0x115431c41a580b6 0x115434641ab8c86 0x1ac403841b38d02)))) (q (q (q (w 0x114c30040718916 0x11542ba41bd8c06 0x7564ee82d8837f 0x6f602d80350379) (w 0x295447487b103a9 0xd43d341d580b6 0x277449141f780b6 0x7dc14a820f0fbe)) (q (w 0x16c113814b006a 0x16c12c81d50372 0x1a6422986968373 0x47431888a883ab) (w 0xd414a83f506ba 0x7de0b581b900b6 0x16c3d881cf05b1 0x6e40fb81d50732))) (q (q (w 0x95c02d41b980b6 0x12e20dcc1b903ef 0x954113823f07e6 0x63c532820b0d22) (w 0x6e431888ef031a 0xfd41ae811d0cf6 0x5ac02d8035052a 0x8fc29f857c83fb)) (q (w 0x82c3d78255044e 0x17b42fd89e911de 0x6e40fe81050bee 0xa541fa835d023a) (w 0x80e0b5805b006a 0xa8c13d82d10bdd 0xed41bc85f3053e 0x17ec2fc846f11de))))) (q (q (q (q (w 0x16c01a85f70bda 0x5f402d4207852a 0x172422281ae8417 0x1c41d8838b0416) (w 0x12644038295069e 0x81c0a381fd02da 0x126424d880709fe 0xd7408e820302da)) (q (w 0x5ac01a829507ea 0x6e40c6818f07c2 0x1a7a038c14b00b6 0xf020a3c6a108a6) (w 0x16c0dc818f133e 0x14044e6416d80e2 0x58c19e8921053a 0x52c0b784990eca))) (q (q (w 0x16c0dc818d02ee 0x5b44568071028e 0x82446784b8835f 0x248401d88310a02) (w 0x6bc0d18279067a 0xb640a3816d115a 0x634038816302ee 0xee02d81b9031e)) (q (w 0x19c2038c2dd0369 0x2040df414788aa 0x69402d8035026a 0x2334079891882db) (w 0xec1a481ab02d6 0x3dc48c418d80b6 0x6ac1a4818d068a 0x138c184418d8076)))) (q (q (q (w 0x5b402e82d104f6 0xc7c3c08057067a 0x5ac02d80350632 0xec0d583490296) (w 0x16c1a48211031a 0x52e01d834501ee 0x1c840c6824304a9 0xec0a588cd01e2)) (q (w 0x195a01dc05b02d6 0x52e07c80f301ee 0x30641c80c101a1 0x20413e82e70615) (w 0x67c082831900ae 0x18a400e86310d6e 0x157c220843d0236 0x9ac00682650bda))) (q (q (w 0xec0b5805b006a 0x7342a084ac831b 0x15c040810504fa 0xcb20d1c05b006a) (w 0x24842c783f3154a 0x19ec336877d063e 0x13142c241af8d32 0x12b417384d11232)) (q (w 0x68c0e686470c92 0x2040cf81af020a 0xec21e801d0882 0x68e02d803500ae) (w 0x24642be80b10ed1 0x17bc2f985f904fa 0x7422081a30bee 0xd402b803b087a))))))) (q (q (q (q (q (q (w 0x24aa0d1c18d00b6 0x16c01a839506d2 0x1c920d7c03b02d6 0xec0d1889b06d6) (w 0x68e18c818d035e 0x23320a3c1470ced 0x69402d82af03b6 0x26dc2128742835f)) (q (w 0x51c0d780f1041e 0x68c18c805702da 0xd4220843d003a 0x3c601d816b00b6) (w 0x15440588239036d 0xb9c2ba85591232 0x15c2b488ef0aca 0xa5402d80350072))) (q (q (w 0x3c43bd80f1031a 0x7340cf807481e3 0x1bf407881bd0076 0xd240b1862c828f) (w 0x53c0e383a682db 0x5b421e84410fce 0x20406980571216 0xd424d814700ee)) (q (w 0x3e407a803b02d6 0x16c3d8834902c6 0x5c407881bd0192 0x5bc09f8818828f) (w 0x12ac256871b08fa 0x209415e8053128e 0x16640a781c700ba 0x10f4405801d1242)))) (q (q (q (w 0x58c0b5805b0882 0x114c34686410076 0x3c406481bd03da 0x35c07e80f901ea) (w 0x3c40de810503aa 0x1761f388a880a7 0xedc02d803511c5 0x5ac029805d80ba)) (q (w 0x4140ea803b02c6 0x14e0788147037a 0xec0b1816b00b9 0x51c0de810503aa) (w 0x14041fc405d81e2 0x110414e89210b2e 0x3e401d8163033e 0xe5c07886ad037a))) (q (q (w 0x4140ea843d003a 0xfa4078803b037a 0xd240a3805300ba 0x1d7416c405381e2) (w 0xec02d80530692 0x63c454405381e2 0x58c1a4805300b6 0xc6c02b405381e2)) (q (w 0x12ec268832d05ce 0x140421e801d1006 0xd44988933044e 0x58c066829d037a) (w 0xb64029805b0076 0x23e41a4805b11f6 0x5da02ec34900b6 0xf5c43540c981ee))))) (q (q (q (q (w 0x14c064834900ba 0x295202ec03b02c6 0x32443540f1831e 0x58c19083a511d6) (w 0xd24078805d0076 0x14c191805b00a6 0xc6448680568077 0x62c0b188a880a7)) (q (w 0x16c01d80590692 0x1c2064c32300bb 0x16c01d80590316 0x1640c580510222) (w 0x602038c05b0076 0x1c406980bb0046 0xec02c80350632 0x8e064805d00b6))) (q (q (w 0xbc49b84550b8d 0xaf4016806b00da 0x17439280a5060e 0x11f40a581b30356) (w 0x72c25684e1096a 0x5ec0b481a501fa 0xe3c18c80570102 0x9640ed834502aa)) (q (w 0x16401a877b034a 0x32402e805b0076 0x21a402e402f8046 0xd4011802f0af6) (w 0x8e02d803b00b2 0x96412b815f0a75 0x62c4fb802300ba 0xbe01d805900b6)))) (q (q (q (w 0x8fc069897f0181 0x174191805b006a 0x1b612c805a80d7 0x1b41a2815f03ed) (w 0x1242017c023005e 0x11043ed806d817e 0x19740ba825500d6 0x60c1a28023030e)) (q (w 0x62c02e83190296 0x16c01d8059005e 0x185a017c40b0047 0xee30e8615023e) (w 0x13b4223853907ed 0x91a02dc023090a 0x287434d405d8046 0xb9c20884e480d7))) (q (q (w 0x103400e40718046 0x4461ab801c8193 0x7208fc3f506b9 0x8c21941478802) (w 0x556011842c8297 0xbda0b1c023085d 0xbcc00e416987ea 0x5de011844c82db)) (q (w 0x11220c6c02307c9 0x8c22541a38046 0x6ae1fa835a834b 0x11ea0a1c0230285) (w 0x8c23f41af8046 0x6d601184848367 0x12320dbc0230925 0x8c24b41b98046)))))) (q (q (q (q (q (w 0x6fe01184a6837b 0x11420e3c02306c1 0x151c00e41d58046 0x7f6011821883ef) (w 0x1fa101c3f511cd 0x23f400e407f8046 0x8261fa8968840f 0x12f2105c3f511c9)) (q (w 0x8c267420f8046 0x8561fa8a488423 0x13b210cc3f50735 0x8c26a421b8046) (w 0x8fe01183ac843b 0x137a0f0c02303c1 0x8c28242438046 0x91e0118518848b))) (q (q (w 0x14a20aec3f502b9 0x8c463424b87ea 0x2b61fa80ac84e7 0x2145c0230a65) (w 0x8c26440018046 0xa561fa87e6851f 0x161a14ec3f50755 0xfd408c42ab87ea)) (q (w 0xe001801c8233 0x116a157c0230575 0x8c37b42bb87ea 0xb1601185be857f) (w 0x1c1a112c0230449 0x16c400e42d98046 0xbc601182f085df 0x72179c02308d5)))) (q (q (q (w 0xfd40ff42f78dae 0xbe61fa82f883ff 0x155a17fc44f0039 0x8c36343018046) (w 0x17e011805e8617 0xc7e01183f50825 0x10120d3c1a70039 0x15dc00e432d8046)) (q (w 0xace1fa82b28687 0x7215ac0230569 0x8c541401d8092 0x8e01183048093) (w 0x168209dc13b038d 0x8fc1114305934e 0x15fa111c0b10472 0x1344382822305fa))) (q (q (w 0x6d40e381bf0a72 0xe541c0423f8c1a 0x1dc0cf811f0676 0x185c127808f01da) (w 0x8fc127860905ba 0xbca11fc6150c3a 0x4ec30642f3878e 0x2aac05480bf0c12)) (q (w 0x8fe30a823f0eaa 0x75e386898b03ad 0x14e411189610afd 0x1c140e384d1036a) (w 0x1d8c3064345837e 0x185411f81d7068a 0x10d42a241d78c3a 0x6ec18c861a847f))))) (q (q (q (q (w 0x33c05b80750afe 0x203430e84410c1a 0x262c08b8028868b 0xa640683450e1a) (w 0x2e42bf8239048d 0x15fa1a2c7550152 0x124417e80a90b52 0x18740cf834500ee)) (q (w 0x1d401482d301fa 0x534400402983ae 0x251a0a6c007008a 0x2a120ebc4c10e4e) (w 0xf721a2c1d5069e 0x68a0b0c161077a 0xe442bf4349845e 0xbfa1abc6150c12))) (q (q (w 0x4ba17bc2f70a22 0x13840e3412f8266 0x17a40cf81fe8267 0xd6e0cf830a85ff) (w 0x180a1aec0b1057d 0xc642be860101d2 0x21a40c5811c86c3 0xe062f3857c823b)) (q (w 0x17cc2f685f711dd 0x15c0e384e1121a 0x2a4c15f438386c2 0x1dc392833f0be6) (w 0x15c2f685f70706 0x89c2ec433f86c2 0x8ec2ec436184aa 0x14e42be83610bd2)))) (q (q (q (w 0x180423681b503b6 0x262211dc603067e 0x8ec19fc5ed0bee 0x4ce099890c86c3) (w 0x141c0ed88cf04e9 0x2464301860108da 0x8ec2f685f706c2 0xd861c386028477)) (q (w 0x86a046c08d0bd1 0x128422f81a1016a 0x1074015806f08ea 0x17ac2cf81b7014a) (w 0x122015c1b508f2 0x27a42fe81f507c6 0xac0ed8259126a 0x144c06185eb0b3e))) (q (q (w 0xae0da85390a56 0x76c23b806f0149 0x8cc11b825501ce 0xb8c174802b044e) (w 0x17d4099802d060e 0x6d423c80c30b3e 0x177a015c1c709c2 0xac03b80cf0fea)) (q (w 0x15c2ac8601011a 0xae30181b50982 0x28d401583410be5 0x1d2015c5ed0bee) (w 0x8ec076402d8476 0x22b44d6805680df 0xb7449085fd146a 0xa8c0e384d7059a)))))))) (q (q (q (q (q (q (q (w 0x17dc2f9802d0bf6 0x1bc01585ef0bda 0x17b42fb8919067e 0xb607685f28057) (w 0x91a00fc01f043d 0x24f40dc406f8152 0x2960a48a86811b 0x149428181c30245)) (q (w 0x7740f1848908ce 0xce019860c8187 0x4ce2cb80b10ce9 0x8920a4c43b0c11) (w 0x2044a340b5816a 0x6de29081bc8343 0x70e02581170301 0x1720eec1f30001))) (q (q (w 0x147c0e3405d83ce 0xee01d861a83eb 0x8ce3c285310c39 0xb3640a8741037d) (w 0x1a3a174c3c70689 0x3cc47b802f045e 0x32219fc0f701f2 0xdb41b380f90352)) (q (w 0x27e04f829c868b 0x299214ec9eb0d15 0xd41b4436783c2 0xd9e1b38369867e) (w 0x9061238241128d 0x3cc07b816b06cd 0xcfc01a85f701f2 0x76c48b856886cf)))) (q (q (q (w 0x6e4257824086db 0x1bcc05485f70483 0x16402880d300ee 0xd9e19f803506ce) (w 0xd1417a8313125d 0x14438c80ed01a6 0xc4e19f8367006a 0x17241e383190539)) (q (w 0x1d433f81b50a26 0x29941b5868306ce 0x3cc07b831306d2 0x1cc42e4429d81f2) (w 0x1d433f81b50a26 0x29941b5868306ce 0x3cc07b831306d2 0x1be41b6434581f2))) (q (q (w 0xa742d7834512de 0x1641b48a65020a 0x3e40dc84af0626 0xd42fb80f701e6) (w 0xdac34189b1067e 0xc8419e82f481e7 0x3cc03082690142 0x3b207bc30f0b1a)) (q (w 0x27403082f502d2 0x67c3ea406181ee 0x3e60a082ae81ef 0x5a603a85110191) (w 0x1e0a13cc0f304f1 0x3cc452429d81e6 0xc3e07986d285eb 0x21aa189c0f30e49))))) (q (q (q (q (w 0x3cc451433f81e6 0x560798014868b 0x1e02008c0f30021 0x3cc404436781e6) (w 0xdae079891886d3 0xcda1b6c0f30cb9 0x3cc142433781e6 0xcf6079833c850b)) (q (w 0x20921c1c0f31469 0x3cc005439181e6 0xe4e079853a8017 0x4c21cbc0f31311) (w 0x3cc4af413181e6 0x436079810c8737 0x170a1d0c0f31489 0x3cc1ce43a381e6))) (q (q (w 0x4860798120873b 0x10c214cc0f30531 0x3cc49043a581e6 0x33607980cc8757) (w 0x721d6c0f311dd 0x8c440b401d81e6 0x2bc055897708be 0x3fc081835b033e)) (q (w 0x2be04084f08157 0x1ec412c89c106d1 0x954113804881e7 0x504178404983b6) (w 0x8c6131825f00b2 0x188a178c38f01e5 0xd1c0e343b58b02 0x187c12f825d068f)))) (q (q (q (w 0x8c40288a94876f 0x277c31343b9876e 0x2a44a88331022e 0x45e130825b04be) (w 0x45c1db86f30461 0xee425a84db0eca 0xedc11883a900a2 0x96e3f08640822f)) (q (w 0xedc11881170769 0x98413187fa822f 0x45c03a86328463 0x110419586268663) (w 0x97c118852309a2 0xcc408b863304c2 0x1d40db8230822f 0xdcc46a83ae836f))) (q (q (w 0x6f40ea84ff0a12 0x18bc131825f04ba 0x45e0db8633022e 0x75428488670c81) (w 0x98c12f81b70c66 0x5fa08bc1170c6e 0x1d40d3417f8312 0x69e14286d08313)) (q (w 0x17ac01a825b0c09 0x45e0dc84cb022e 0x1872087c10f02fd 0xb2c1d4814106ae) (w 0x57e0af836c82ff 0x26a2065c0ef0195 0x24c05b800f0012 0x7ec0e9830081df)))))) (q (q (q (q (q (w 0x36a0dbc1b50982 0x62c01a83ad0682 0x52e1c6814a81b7 0xc020fdc11704fd) (w 0x752118c617080e 0x64c128425b8fae 0xeb4352419382f6 0x5c3b186610366)) (q (w 0x17f40cf88f30ade 0xb12128c0ed1226 0x1d434d41d783ae 0xd740e384d1139a) (w 0x19c4327831b0cc2 0x2dc2c982510152 0x1d44bd425d8e9e 0x2a433882bf0486))) (q (q (w 0x97e02c823904a2 0x1a9c12f831b0cc1 0x2dc2c9825d0e32 0x7940eb425d8e9e) (w 0x12ec270805283af 0x95435282271006 0x185c2e981db03da 0x14e2fe80b103ae)) (q (w 0x1a9a0ebc1e50499 0x67c4b085930a8a 0x19c42fe81b908e2 0x76c118425f84a2) (w 0x3c2a188d9016e 0x185a118c25f006a 0x8c402c8035032a 0x4fc1ba423184be)))) (q (q (q (w 0xabc0e683790272 0x12c420f81e903be 0x65c031875900b2 0x1a4c12e856f00aa) (w 0x12bc2fe831504f6 0x6240ea86c50372 0x65e118816d10e2 0x103c02f83190d49)) (q (w 0x9742b7819702d2 0x5b443881890bfa 0x1b3c10d405f8462 0x164c20380b1058a) (w 0xd430b81b50982 0x1d64234805882db 0x19c40dc816d016e 0x65e01a861704a2))) (q (q (w 0x1d435382230d35 0x11c429c813500a6 0x164c0e384d10372 0x19c402f8661036a) (w 0x9742b7819704a2 0x14c05b80ce80a7 0x17e0eb856e80a7 0x1a040e482130395)) (q (w 0x6e4257849f0bfa 0xdac35240b7822e 0x1c6402c80b703da 0x24c2fe856f002e) (w 0x2de12e805300ee 0x2c438c82b500b1 0x17c30b80b70b26 0x130403b825d0d02))))) (q (q (q (q (w 0x14c04985fd036a 0x14e08b82510ce2 0x51424783531461 0x1a6c16d81fb0e9a) (w 0xc1c16c82e300ea 0x1a042de890d0612 0x14240e384e10c9e 0x4d408b867103aa)) (q (w 0x1544b0805f8cc2 0x704029825104ba 0x2dc4ff85fc816f 0x24c0b68670816f) (w 0xa05bc251016e 0xc6435281ed0496 0x944029825d0ade 0x15402f80b70bfa))) (q (q (w 0x2dc128805304ba 0x17e08280ae80a7 0x1205bc11708c5 0x45c1364005822e) (w 0x51608b84d2826b 0x25aa0b6c11708bd 0x45c1b14197822e 0x72e08b873c8393)) (q (w 0xad2059c1170165 0x45c05541d5822e 0x45e01a86e88157 0x76205dc0350175) (w 0x70401441d7806a 0x766119802e8053 0x2a5a0efc0b90465 0xd43018491007a)))) (q (q (q (w 0x7a60de86fd008a 0x7ee30e81df005d 0xb743b84213806a 0x2a40b5821b03be) (w 0x1fbc32a8603033e 0xcd401f821300ea 0x39c171813483bf 0xcfc0f58307057a)) (q (w 0x1bc419186670d5a 0x1dc2e386430d1a 0x20d400140e781a6 0x4f440080e70142) (w 0x95411382470486 0x1c06981e903b6 0xf40548045001e 0x84c3018677007e))) (q (q (w 0x1d240d681df0d42 0x2fc0e384e102d6 0x190c464403f83f6 0x3e01f803d001e) (w 0x26408980090e59 0x1161538900807f 0xc610f80310441 0x5da050c7e50505)) (q (w 0x158205fc237052e 0xda2073c65303da 0x5b423241138f62 0x5de42684b6826b) (w 0x1c4a0d6c8bf0945 0x16ac064842705e6 0x5e407a80e30352 0xe240a880190b66))))))) (q (q (w 0x1d4076870b0236 0x99413480e5026e 0x1fb40e641a981c2 0x8940de80a90dfa) (w 0x5e407e819f026e 0x39407082650712 0x99407281c10236 0xe1c385417981c2)) (w 0x17b401a870d03bf 0x54a0bcc0e102f2 0x5e40d486e300ea 0x54e070826501ca)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532536),(1,119861197521010),(2,1841990940500246534),(5,810744151738220686),(7,96217670443132),(8,98967590600843),(10,98967590600851),(12,1053922586415644778),(14,8892371076209278574706),(15,94909827478717237681340443),(16,127005874454574),(17,876591),(18,1058459724771876928),(20,8523364141538558345271),(21,12215099446),(22,100063209275446),(23,532540),(24,172627352502283),(25,981890282352541723),(26,1581239),(27,614090803558139176332473483398),(28,14429650968),(29,74962256307210263055564860),(31,129204898619527),(33,106115020071059),(34,1630361895557521419),(36,940945658153299783740753281081),(39,127007485976711),(41,16107331696),(43,14362787926),(44,1425454),(45,563013181447307290),(46,1441218405574606903),(47,93696215596118192817561625),(48,14161666199),(51,8486470661088258408595),(52,1753174),(53,9150666053128802877545),(54,14698274955),(55,85219869163575),(56,4612231017210795745367),(57,119857237426203),(58,1925234),(61,20268302374),(63,517970588104056911),(68,100617461899411),(70,385066),(72,9150449851754151944252),(75,132504104607790),(79,8043748803868984664179),(80,517949695302492186),(82,932341891634405515),(83,131956832059494),(85,284758551490908693119778439197),(86,916150591327488634579128811570),(87,11437526309087280939033),(89,1824007879146037254),(90,517963988618002443),(91,1823976541990764550),(93,963876433331077254),(95,1711540490115325978),(96,119857237573770),(97,276899572657911084732245871725231149004965029429477410),(98,109412398870107955571318831),(99,35738154885145),(100,1099002567986659442),(101,8671005642625155195053),(102,14698430617),(106,7896138809285666750528),(109,8892317038511979356312),(111,873790146729820294),(112,873792345753075846),(113,13893132430),(114,124804368777350),(115,9150512885651294593079),(116,68727597850653),(117,131957100494954),(118,1794162),(119,927842140230492307),(120,132504104542361),(121,1053948427489370284),(123,13651153631026661179447),(124,58830784749615),(125,4612203968122421960726),(128,7158165463545855164462),(133,14757935755252007075892),(134,8633900484195738050732),(135,1085494515534733454),(136,129208120270962),(137,869291496851210408),(139,12953477266),(140,1040455771018829939),(141,8523413684433464967302),(142,9187564043226314186934),(143,15705333875),(144,75264524660117768198791362),(145,921139219441970303187357696050),(146,563012079183962138),(148,9150666030585996492952),(150,4125806661722910743014263376384913609589063714),(151,128658498248873),(152,106115490021547),(153,1117012564825276443),(154,247603725516224686323537100806),(157,58829979639834),(161,1693419988063002680),(162,224307083640908),(163,16443531378),(164,70730646931632093450993728),(165,1693419987928932408),(166,1058472368484507787),(167,11678351531),(168,128654404575370),(169,1040425531965784198),(170,206716307144808),(172,7896134311185476698264),(174,1080990362527227960),(175,103915929821352),(176,1941675),(177,1693419988130267192),(178,544997684231462937),(179,136905372786861),(180,1099004767009914994),(182,1751918947952836614),(187,7637740268269564182666),(190,136904768495797),(191,58034195207588390975832111),(196,968387731620257906),(198,202317723697256),(201,94907798111719942306185266),(202,100615380803631),(203,255045873156951779398740230154),(206,1396163716931960851),(208,11437499287489583964185),(209,1711436585663037500),(210,208915598835772),(211,129208120172751),(213,15436898419),(214,58034896409077262933114944),(215,30790016974870),(217,544983387359035417),(218,413),(219,9150666030035837132860),(220,432),(221,4612231017210325688349),(222,420),(223,416),(225,127005338452103),(227,428),(228,4132561623150076985388),(229,30225174861921610354475014),(231,16174817453),(233,9150666030035837517881),(234,7120893602654348066838),(235,9150458859502760444038),(236,12886179905),(238,8120705049),(239,80273610948673),(240,6912663599),(250,47834259308566),(251,101167351881842),(252,136347763875895),(254,114860719424487788796141597),(255,70730646814484620961644594),(256,1396217599444803639),(257,127005875036275),(259,132505044328562),(260,69519986919880963575038067),(261,824250001341431923),(262,106114617516185),(263,6107512861),(264,517972787932479526),(266,1080930438875078768),(268,1121523313761656947),(270,50033081270342),(273,114860719424487788259270685),(274,63225609928730),(281,12886179901),(285,12214755382),(286,32040297801453765893636102),(287,562999986703712285),(288,869257953692303382),(289,4026875930),(290,175926222970921),(291,63225945579546),(292,136902151151773),(294,21475369016),(295,986402130733948992),(296,131956093378672),(297,136905372328105),(301,7181033510),(313,208915598770205),(314,1116998272919207993),(315,136355616964813),(316,13691846850),(320,136905372786883),(321,21475369020),(323,13893181575),(324,1693422187489157176),(325,8121024568),(326,14430101639),(327,15791237168294919634970),(328,7084369463005371957271),(329,8523413693231168536710),(330,981902925864427635),(332,1695886),(333,136905372475561),(334,13893173446),(338,247615514018881117781284241414),(341,569518312461471699435135221875),(344,1117025214578606280),(345,1666451723256750181),(347,15772278923),(348,981897982156300426),(349,1117005965138223182),(351,63228026216474),(356,131957099675727),(358,68727060914236),(361,129204361674891),(363,3539127),(364,56630687948822),(368,307042076882518938999410982946),(372,4612203994514123972650),(374,7870322672226120318008302663680034),(375,1121523863517569138),(376,1053948427489370269),(378,14430077078),(379,75264524655616365983866994),(380,119860928594035),(381,1360145918250639407),(382,11745337483),(383,70730646814520904912887872),(384,4362567736),(385,126458200121478),(386,968354193495605302),(387,188022327492630),(388,188022327394326),(389,58827227914266),(390,28723617905),(391,9150666051479267770566),(392,8633760840166997958711),(393,16711778498),(399,65894353303266140340469810),(403,9150639022733872717976),(406,11807033228537447759978),(407,190221619118106),(409,1441220608355999799),(411,136903896195275),(412,72544183235002227903135808),(413,74960485185570012660121622),(414,14698479810),(415,13691797657),(417,1040456322922438770),(418,136905372811495),(419,5302206534),(420,1711436585663037505),(421,12685000875),(424,194620672491619),(426,194621209395299),(428,8120705079),(429,517972784711065626),(430,63228026216477),(432,12214345782),(435,1663176),(437,16711696541),(443,108202698242195238399959087),(446,132502896615563),(447,1558308699096408090),(448,100066027642934),(449,14429995165),(450,8855473096552094556231),(451,1024065),(455,106114617548957),(456,14430077122),(457,9187347845152077373612),(459,13020405913),(460,132506654875817),(461,98967926169768),(462,136905372819687),(463,4612231017210325909533),(464,98967590600871),(465,132506722042050),(466,9187564043223227007144),(467,113261375832198),(469,13423362205),(470,16711901378),(473,1630433370859986986),(479,136902151102633),(480,16175153384),(484,71335294362919492103053487),(486,1085468127255666827),(487,9150287690829002579996),(490,7383693401798483610300882081964076),(493,1121528811386962093),(495,131957301805228),(501,132506721984685),(504,579425459663930110099156189318),(505,1035947771532460059),(513,1116979029653635192),(516,9150670556728431042760),(525,103367400792108542871592982),(527,8855473083357954695207),(529,1441283835040071792),(555,9150638971600273023041),(558,110024055992072574198997035),(560,14698537099),(563,15089887040847405711394),(564,1950159254032228399),(566,68727597850680),(568,3547451),(569,1697920285195821078),(577,1035941725963935914),(579,66528037625912),(581,1360143716006092842),(590,1414189110893363247),(591,3547439),(594,15906381997),(596,13893132463),(599,3547447),(601,68723839221802),(603,932341339932147846),(604,58827899002906),(607,1035908187906162790),(610,190221619183645),(611,25569501249),(613,3547457),(614,3285347),(616,3514715),(620,3383639),(624,3514711),(627,106114617548942),(633,1080944184179867760),(634,702641815480746012),(635,1116972981198831736),(638,8634112159971199967296),(639,3449191),(643,68727597850684),(650,7583834172),(651,111830250545370408986271799),(653,100615448510488),(654,1360215743211765807),(656,3449203),(662,128655745876015),(667,1558330689328922698),(670,175930249584696),(674,1414199008578387997),(676,563013732679901244),(677,13893214406),(678,13892935819),(679,1121528813803233487),(682,684627416971264024),(689,108202661326189092844003375),(704,127008023109807),(709,14429569159),(717,126458200187082),(718,1053956124540526727),(720,819735405792378934),(722,8486326530506415587462),(725,927821796849270862),(729,981864992377716826),(731,3506368),(733,1116998822272401560),(741,13892706350),(748,1711436585998639164),(749,12282175630),(750,15705260147),(755,532509),(786,94909310780751780942069807),(857,1360215740527271960),(859,1597518),(860,3088705),(861,10537255051),(868,1080970025790406703),(869,864757656761294912),(870,74962293200719308108980422),(872,127008023109834),(874,13892804747),(876,166033168457775),(878,20267753519),(879,118209782169742),(880,1053962173465329862),(881,1040455772025577647),(882,4237642543515028428393852329292736486841876514),(889,13892968602),(890,963850593868234838),(894,3449143),(895,12765664862997775466522),(898,3416379),(901,80273610948732),(902,864771402066083904),(906,136905372827849),(907,1540278906014588953),(908,13892968595),(910,8486466157489234174016),(911,1058459724167897239),(916,544999330948808760),(921,166041960284207),(922,8486484121853924925523),(928,3416445),(930,13892821131),(935,10336018579),(936,864771402401169472),(940,113811198787734),(945,14698602643),(946,3416411),(955,13893214383),(956,132504104575133),(966,1058451471387484224),(968,15503745190),(980,864792845160399020),(981,1695939),(983,8486484158686758821927),(984,12953493680),(985,1540340481685938263),(989,226507516026905),(996,166033436827686),(999,131955221332032),(1000,132506721984687),(1005,128654740119690),(1008,21475860545),(1009,1116976274834137143),(1012,16645005485),(1022,1040438178900009098),(1027,3416427),(1034,1711436585461702716),(1048,136353804820632),(1052,1204366),(1061,127006680727726),(1066,11745280135),(1076,136905372786864),(1093,13893189767),(1100,12953452605),(1104,1228939),(1108,16174825648),(1109,13355827335),(1110,132506856513737),(1114,1085497260689072184),(1116,119857237680263),(1119,11745304711),(1120,127006881923177),(1125,12282085511),(1131,9150666051479267508390),(1133,16175153353),(1145,14698094739),(1146,927821796849270897),(1157,100067437764751),(1158,1540294300586926102),(1171,1053938531213361290),(1172,13651108582384393183287),(1175,13893157039),(1177,106115020071065),(1183,94909827478771120194125871),(1184,113262583488576),(1187,1396179110161997846),(1191,13892763787),(1192,1053938531213467790),(1194,8486470663288824971398),(1196,7158124910807975280774),(1197,13893034119),(1203,69823804979453883109982342),(1208,1396179110161997862),(1210,1360215744151404591),(1217,1085496166949920910),(1218,1121528813870399654),(1219,981868841540862042),(1231,136355080093864),(1232,8486335539904828006570),(1235,968374534997622918),(1239,119860592779354),(1241,14631379100),(1242,869298093920968847),(1244,16107815036),(1245,1062978720112394410),(1253,229252201160730),(1254,1558304301049831450),(1259,579425459663930110100834369670),(1269,1657391190910009447),(1279,12282208403),(1285,136353267253361),(1287,15772254364),(1288,1121530463808970936),(1290,7158160955548516860042),(1292,1711436585998639133),(1300,100615649910926),(1311,13825441905),(1312,124806650757288),(1321,1040437628540108969),(1328,1053942371987087403),(1330,1035926881885814886),(1333,9150620988537844391975),(1336,128651182333995),(1337,8634112112688173015079),(1338,1360215745762869295),(1340,100063209406518),(1344,123617129618052973334986786),(1348,8523413693231168536719),(1354,1163287),(1373,1360223442612191279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5e602c81370119 0x18e20d4c6b701c1 0x1f6c38582e907de 0x3b40b084410032) (w 0x54c25f80e1026e 0x58613e83468033 0xc6418283330c7d 0x58419481f483d3)) (q (w 0x1dc0f486f504fa 0x8bc12180a9019e 0x190c25f81b50982 0x226412141e98e1a) (w 0x13d406080b102ea 0x6a400c85b303d2 0x4dc070815302f2 0x34411389b48183))) (q (q (w 0x8940cf80a9043e 0x54403a8175826e 0x6e423880c1071e 0x16cc0f480350b42) (w 0x54c0bc81a90032 0x1c5a00cc13701c2 0x62060c56f070a 0xdc41fd40e1802e)) (q (w 0x63c368899e826f 0xc5c18c83a306ce 0x54e16586b71152 0x5e62cc83cf0b25) (w 0xc52098c34b0261 0x249c02c418f85f2 0x7a60bf86148353 0x13ca0f5c4570d59)))) (q (q (q (w 0x78402c41f580a6 0x84e1bd83c283f7 0x5820c2c18500b1 0x8bc06341618546) (w 0xd40c180ca8437 0x60e12980588197 0x88652083a11511 0x1ea037c22700dd)) (q (w 0x5ca03dc1b9093e 0xe7a06cc0d901ae 0x8cc180417385ce 0x8400e81db0463) (w 0x190c1cb401d82d6 0x92e3d982d08487 0x552129c54b0dc1 0xfa41c587e10d72))) (q (q (w 0x131c0d141558822 0x10441178155078a 0x68e1c386ac82ab 0x97630e82330bb1) (w 0x1b8c02c425f8682 0x87e09e821e84c3 0x1cca131c3870d41 0x6e424f826d870e)) (q (w 0x9fe1c386a684fb 0x74e0e981e703d5 0xec20f5c4110691 0x48a09ec13d0796) (w 0x119c287852707aa 0x6f429082290456 0x163c1cb856a8247 0x27ac0ad82e0850b))))) (q (q (q (q (w 0x40adc1ef03e2 0xa5e0da851303df 0x1620f7c1ef0a29 0x102416a42a38b3a) (w 0x90c2ba42a79306 0xabe25986988487 0x161215ac1410b21 0xa2a15ec64d0446)) (q (w 0x1a7a162c0fd1182 0x104433a42d18622 0xc9a16dc3fb0cee 0x99418742e1872e) (w 0xaf2137c26b04de 0xaf63a087650e0a 0x47601a811f0239 0x1a9c174c2e7047d))) (q (q (w 0x64a179c6710b26 0x6bc0e681db01fa 0x6e423881bd0dfa 0xe3c1068a648327) (w 0x29d402c41af9266 0x194c073814a841b 0xc92073c64f0c96 0x3340a983ad11b6)) (q (w 0xbe60c585ba8297 0xaf632382bd0ca9 0xb861b5838305c1 0x94c14c82cf0b35) (w 0x8f4494415382a6 0x4fc112423d810a 0x1c640bb8950859f 0x9520bbc6f300a2)))) (q (q (q (w 0x2a411380cf0402 0x8060cf835b093a 0x1dc12a806f019d 0x67c4b881cd03b6) (w 0x1bcc36a817680df 0xf40bb4255841a 0x259a01ec6f30906 0xc0601a828d0686)) (q (w 0xc3e38c814d096d 0x12da180c5810601 0x13e38c804f056e 0x62c273810f0225) (w 0x22fc2b7405180a2 0x2152087c25109e6 0x414037409b8136 0x962128c4bf0227))) (q (q (w 0xc46065818b0726 0x255214ac2950b15 0x94404a80cf00ca 0x2560dc84af052a) (w 0x3d609880f5029d 0x1ba04ac09500b1 0x6e425780350f5e 0x13ec540846c8263)) (q (w 0x141c1fd823706a2 0x14840cf836f0822 0x24a416d414f837a 0x22ac1c442db833e) (w 0xe9218bca890526 0xa6c1ca83eb02fa 0x3ce0c580f282fb 0x268412c432980b2)))))) (q (q (q (q (q (w 0x95a12cc0350316 0x62c12c87b102be 0x95e111859282bf 0x19d42b281ed0341) (w 0x15440fe85648343 0xbbc0b383a48657 0x58a08ec11d072a 0x67c2088971026e)) (q (w 0x22e4379413780ea 0x29cc0374163861e 0x6e423884af0402 0xcc64e6869085df) (w 0xcc2199c7170ad9 0x302198c66d07e6 0x1a62060c0e705ba 0x44c34b80e79432))) (q (q (w 0x6e40da84af0a72 0xe0c187817900b2 0x9e2146c035051a 0xd41878777050e) (w 0x6e42578112861f 0x1a5c28b8698866b 0xa340348131066a 0xc3c0de852100b2)) (q (w 0x19d2146c44100ea 0x39a187c6ad03fa 0xe0c0bc830f02ca 0x26c0fa831b0072) (w 0x71c2688035029a 0x6d429c81b908e2 0x29ac283869881cf 0x4a4113806f020a)))) (q (q (q (w 0x16404a88a1011e 0x6e4257803501ce 0xb7415d831e811f 0x3dc34c4095833e) (w 0x7d2073c6970e6a 0x26ea04ac8bf012a 0x20c40ba83df0572 0xd4065814d012a)) (q (w 0x16204ac1b908e2 0x39c04a80cb8226 0x6e4257808f00d2 0xa3403a81bd0a42) (w 0x12941ef408f8882 0x99c13880190786 0x9ac0068013002e 0x952047c08f012b))) (q (q (w 0x3de01a81b9093e 0x1b445f88f5021d 0x29c47981fb0146 0x26c47a40a781ee) (w 0x67c02c80ad00da 0x1484076876305de 0x1a2036c0f7037a 0x71c270806d0182)) (q (w 0x29c07b81b50a56 0x1a8428b866e80db 0xd3c16d409b8d3e 0x121a04dc0690136) (w 0x28fc024c3c70092 0x29e0da85390a26 0x13cc11182fd0b25 0x2b602986710d4e))))) (q (q (q (q (w 0x3ac05680a71415 0x11c40e384d1117e 0x29e0da85390372 0x96c03583770c99) (w 0x13fc0538059020a 0xc6c034806d037a 0x6bc02c406b81ee 0x1a6411180c50b1e)) (q (w 0x1a4c336864b0d22 0x11c40e384d100d6 0x201c0da85390372 0x1ae03680f7037e) (w 0x5e418781ed02b9 0x71c26880390706 0x6d429c81b908e2 0x1a404d80e6814f))) (q (q (w 0x1b40de8521014e 0x3dc001409b80d6 0x302036c09b00da 0x1ac0da852b01ee) (w 0x71c270806d00d2 0x190c024863480d7 0x1ac31c863f0c62 0x23c0da85130a72)) (q (w 0x1a640fe858e8093 0x1344238853903c2 0x4c40e381b9036a 0x110403a816300b2) (w 0x752035c03506d6 0x56402c80810152 0xb0c1e1406d80d2 0x11c40ba8313058e)))) (q (q (q (w 0x32c047c1ab0372 0x26e03a81b9095e 0x1a40ac80a9057d 0x1ac04783230632) (w 0x1d404d84410cda 0x1ea047c09500d7 0x163a03dc035007a 0x1ebc34886990446)) (q (w 0xf402c807b020a 0x71c268803506d6 0x6d429c81b908e2 0x19ba03dc3ad011e) (w 0x25635085910a8a 0x26e06888b90175 0x26c02582dd0159 0x1641b582bd0592))) (q (q (w 0x1344191831903c2 0x14e40dc8471038e 0xeb404781bf036a 0xefc53240a780f6) (w 0x163c02c8249071e 0x1a4434c8223018a 0x29c349866d0c96 0x71c26883ad00f6)) (q (w 0x6d429c81b908e2 0x1ee04781bf100e 0x12a4053c2dd0c41 0x18c431a80f900b2) (w 0x124047807b0c72 0x1a7c02f856c8093 0x2ee0dd807480bf 0xe42060c18b1151))))))) (q (q (q (q (q (q (w 0x1bc03a40c584ee 0x6e42578059020a 0x39c03a40cb8182 0x148422080c500d2) (w 0x31602480cb037a 0x832065c14b02a5 0x6e424f80cd01b6 0xb8c0e440db806a)) (q (w 0x131413980bf0542 0x164433780b1041e 0x1a412d80bf8d42 0xaf402c81050636) (w 0xf84078839702be 0x11c40e384d1037e 0x32c0da85390372 0xbe410640e781b6))) (q (q (w 0xd40dc849f0706 0x41412d805e81e3 0x1f4202fc1b9095e 0x17c02c815f025e) (w 0x17e07380f100d2 0x1de41c180f300d9 0x88c142858f0146 0x19e434886990cda)) (q (w 0x11c429c80db00be 0x71c0dc81b509a2 0x17e02480c50196 0x94407c80750c69) (w 0x9640dc8059095e 0x4c00b86310032 0x12402f8019801a 0x1b6090831280bf)))) (q (q (q (w 0x4c405484d106fd 0x1a40368159038e 0x1d402c83230632 0x42a036c0c1075a) (w 0x66426681a505c6 0x2541aa8239098a 0x158c35085910cde 0xaf419880f905de)) (q (w 0x1a4238853909fe 0x6f40df84d100b2 0x57c18c81b9036a 0x32c1d6829b038e) (w 0x1b6214806d06d6 0x66024805f0032 0xc3c1ae80e90ced 0x91a024c39702f2))) (q (q (w 0x4a40d082270166 0x40c1a884f90092 0x148403782db01ae 0x134425784710a72) (w 0x71c0dc81b5037a 0x69c027805900d2 0x1d41d4836f0882 0xde07280368093)) (q (w 0x9ec0a182a50439 0xc5434686770caa 0xdc0fa8065024a 0x1e406788a10152) (w 0x7b44a3807700fa 0x35c1c18179061e 0xa5401c819f00de 0x71c26880490636))))) (q (q (q (q (w 0x14ac0dc8471095e 0x1d422081b50a72 0x19654480d280bf 0xa4a03cc70b0116) (w 0x261c032407d800e 0x6c059406580fa 0x1940a782bf09ee 0x13e406e82b300f2)) (q (w 0x1f41b783a906a2 0x6e4257806f01fa 0x148403482db069a 0x3d200dc075037a) (w 0x3f418b406582ea 0x1a416d806f069a 0x6f4257852100be 0x1d422080490372))) (q (q (w 0x12e02580588093 0x64202fc17b00b1 0x60402c407982d6 0x22e08a805880fb) (w 0x1ea204ac18700b1 0xb4c02c40a382d6 0x3060b582088167 0x162062c16b0b49)) (q (w 0x256402c40cb925e 0x3760b5811a81b7 0x162072c4a900b1 0x1d6402c40e7917e) (w 0x3c650a805881d3 0x162079c3f100b1 0x5ac1d340f58792 0x42e1c7805881ef)))) (q (q (q (w 0x19a087c3cd00b1 0x2c02c406782d6 0x44e1be80588017 0x16208ac6f300b1) (w 0x1c7c02c410d821a 0x48612780588237 0x162012c02500b1 0x5ac0ac412585fa)) (q (w 0x29605280588253 0x162014c02900b1 0x70c02c412f829a 0x50e25b80588263) (w 0x3ba0a5c2f100b1 0x3c02c40ef82d6 0x5360d68058801f 0x1620a9ca5300b1))) (q (q (w 0x1ddc02c415990aa 0xfe01f805882bb 0x212a028c05100b1 0x7402c415f82d6) (w 0x58e12c8058803b 0x1620b2c19300b1 0xc4402c416b82ee 0xf601e805882eb)) (q (w 0x162027c04f00b1 0xefc02c40ad815a 0x3400980e080b3 0xdc021801481c3) (w 0x52c0a880950262 0x2a01bc26f0216 0x164124810b0442 0x1b9411b88148017)))))) (q (q (q (q (q (w 0x2dc05482ce8087 0x16603b8083019e 0x2561a689290221 0x42e1a682db0221) (w 0x334168846d0d3d 0x8043508635075a 0x5ac0dc84af08e2 0x446230844101da)) (q (w 0x251c040832b0ae9 0x86419186c903b6 0x69c024805706d6 0x13440da8539006a) (w 0x6e423884af038e 0x44400c8075009e 0xbac183404f8f56 0xd4427c8059016e))) (q (q (w 0x5bc08182db027e 0x14402b80d902e2 0x148402781a702fa 0x6e40de84e1093e) (w 0xd41d48075038e 0x13e088801906de 0x272a02cc1110bba 0x6fc2c882390162)) (q (w 0xb1205bc6a10cde 0xccc057c0af04f6 0x2dc1cb856d05a2 0x12bc0e384e10d3e) (w 0x16418080570372 0x6402780350222 0x454007816a8297 0x3fc11a81ca801f)))) (q (q (q (w 0x96c25c830b0206 0x166419782a9001e 0x134434680730cee 0xe5c0278111038e) (w 0x3fe0ae833e801f 0x35c02182570ce1 0x3c07f825b127e 0x14e4289836f072e)) (q (w 0x11c40e384d1036a 0x1640df88070372 0x52c00c804f0222 0x5ac35d809a801f) (w 0x3c19340438b96 0x6402780590602 0x7140b8400f8222 0xe2c13d828b0612))) (q (q (w 0x1441e08253127e 0x71c270800f05c2 0x15c0dc8471093e 0xd408880590602) (w 0x10a007c019009e 0xdac19180b70dba 0xc040dc849f001e 0x64027811100b2)) (q (w 0x2a2441c400f8f56 0x1bc085801b01fa 0x3c01a831b00ae 0x6f429081b9095e) (w 0x6e220801900ea 0x4ca021c09700bd 0x1dc120894703da 0xe0c01c829501ee))))) (q (q (q (q (w 0x2a541204039801e 0x4a408580a91512 0x3f4021803900ae 0x110400d806500de) (w 0x6f425784710a42 0x6402480750372 0x26ba00dc00f006a 0x2cc14981f5012a)) (q (w 0x15c0be84410262 0x8f42b24039806a 0x8940408083027e 0x4a40ed80a9128e) (w 0xc6402b80390d92 0x19403780fd01ae 0x12bc23885210646 0x5f410c81b9037a))) (q (q (w 0x1ac1b780750882 0xea400780350036 0x1d40a786428037 0x169c1d4863f0032) (w 0x1d201cc01b0c56 0x34047817504a2 0x6e425780170026 0x1ba01cc0390036)) (q (w 0xe403a879101fa 0x6e00d81b9095e 0x47c00c815311ad 0x80407540398036) (w 0x1bc03280fd0072 0x6e423884af001e 0x127c4ba40398036 0x1b7416440498372)))) (q (q (q (w 0x6e424f800f0092 0x13e01c80ec8093 0x3aa01bc125006d 0x2b2028c01b001e) (w 0x14e4073805985ba 0x13440dc8471036a 0x17e0df82bd038e 0x17c035c0030649)) (q (w 0x3c01b89b300a2 0x13c00c80390036 0xe60578716806f 0x12bc0e384e100ae) (w 0x122027c56d0372 0x10a01bc0370036 0x194037820101fa 0x10e0dc8471095e))) (q (q (w 0x2fc36e81cf0651 0xe5c15e831b00ae 0x14e40df800f019a 0x127c0e384d1036a) (w 0xf8401a81b908e2 0xcf2024c01b006e 0x6400d8037115a 0x53c001804e80bf)) (q (w 0x16e434f86a105a2 0x12402f800f0cfa 0x13e00d80350032 0x17c027804300d5) (w 0x3c01b88ad0092 0xca201bc0190036 0x10c06e80c90fd2 0x5c31a811704de)))))))) (q (q (q (q (q (q (q (w 0x9ac006826904ca 0xd400d8019006e 0xde09882928033 0x3440b2890b1511) (w 0x15c05480810252 0x47c0cf8319048e 0x8e40768323006a 0x3c350856d0b22)) (q (w 0xc8c1a0807b0036 0x3f401b40438032 0x11c4037820100ca 0x47c18c81b9095e) (w 0x3b400c801b001e 0xde00c807b0086 0x26c15e804b00b1 0x14e40df83230016))) (q (q (w 0x11c40e384d1036a 0x6e424f86dd0372 0x1ec01b80510632 0x2e00c801b001e) (w 0x2c03683990239 0x18e2005c0190036 0x3e005800f014e 0xa0431880f902c5)) (q (w 0x2c0708635001e 0x84a005c01b0032 0xe8c1b3829d07ae 0x8ea007c321067e) (w 0x2c03a8019806a 0x180c111802c8037 0x14e426884710032 0x17ec0da81c70372)))) (q (q (q (w 0x2c015857d0036 0x179c2cb400b806a 0x6d429581368033 0x6f429081b9095e) (w 0xb60d1861a8037 0x39c0a680870e19 0xe5c1488056806b 0x184a01bc6070706)) (q (w 0x6e005861d0036 0x3342bf80bb0c19 0x187400d8275072e 0xd640e0800b0c0e) (w 0x10e13b8a0e8037 0x6e00d800b0059 0x8ac36c85b50259 0x91400081b1033e))) (q (q (w 0x127c0da84c10a2a 0x1260de85210372 0x12e1b2835f07f5 0x12c21483870091) (w 0x1260cf81bd0a42 0xa42012c00b0049 0x7f420d857f006a 0xc6402b84410c1a)) (q (w 0x70409780250c12 0x185c18684d109c2 0x6d429c861d0c26 0x6c00581b908e2) (w 0x13e1918574804b 0x1461c3800103ca 0x184a012c0250036 0x6e424f800b0db2))))) (q (q (q (q (w 0x15141b5857e80b3 0x17e303861d0c1a 0x674042803102d9 0x8bc29e82ed039a) (w 0x1a9c2de841f00ae 0x13040e080490632 0x11c4257849f036a 0x14840cf804b0372)) (q (w 0x110402f4031837a 0xea40cf80310016 0x6c01281b908e2 0x4fc05a402580ea) (w 0x15c0ce808502da 0xbb40f28575063a 0x19dc0828971039a 0x127c0e085c70d32))) (q (q (w 0x67c02581b9095e 0xfba018c1bd0a42 0x1261eb82ad01ea 0xc4a018c0310c39) (w 0x6c16586b70092 0x86c1954025804a 0x14e423884d10066 0x6d40dc81c7048e)) (q (w 0xdac11980310646 0xb2c35b800b0882 0x9603a801b004a 0xc60f2808101f5) (w 0x15fa02fc3190035 0x18340fe841b006e 0x17c02b861d0882 0x14e423884e109a2)))) (q (q (q (w 0x18240da81b9038e 0x940e0800b0c26 0x15d411980c6804b 0x8cc039824680bf) (w 0xe1c32183ad06d6 0x1d4012801b0016 0x9609280348037 0x39c201874f09ed)) (q (w 0x11cc1444035824a 0x183406682750522 0x187401481bb00ae 0x1872032c1c10afe) (w 0x168c00d83a9029e 0x2c30d800b0c1e 0x1b63f086ac80d7 0x1be0da84c106b2))) (q (q (w 0x3a2035c07500d6 0x3841e1407b817a 0x15fa040c26b04ce 0x1874306878d047e) (w 0x1ce03980a08107 0xc8c2b282e90aa1 0x8cc04180730062 0x2c0cf80e506d6)) (q (w 0x1ac220831900ae 0xcc15f40318382 0x145417940738c1a 0x67c1b5823300e6) (w 0x15c005803102be 0x6c03584410632 0x1ac00d839d0382 0x1ce00587ce8063)))))) (q (q (q (q (q (w 0xe1c32140318062 0x794117804e8107 0x144018404f805e 0xe7400d403180d6) (w 0x6e03a803100d6 0x70400581d30001 0x7c12340318036 0x11c40da84c100ba)) (q (w 0x7e0cf801b0372 0xbac09381090269 0xffc20c821106e6 0xbfc38e813d008a) (w 0x1874304861509fa 0x13fc0e085a30c26 0x67c02581bf100e 0xaba022c1bd0a42))) (q (q (w 0x1760cf814105f6 0x1f8c11680350b2d 0xd600081e7003e 0x185c2ee81211281) (w 0xd2035c01b0016 0xd60358001009e 0xd4027c00b0a59 0x8c196406b8036)) (q (w 0x127c136806a810b 0xd601a801b0372 0x9401e80ed0671 0xd400d81c10016) (w 0xf413a8486807b 0x70430d86170c26 0x3b4306403d8016 0x1854012857f0446)))) (q (q (q (w 0x156c13a803880d7 0xa402b803980d6 0x11c427084d1007a 0x6e40e38539095e) (w 0xd40e0861b036a 0xf6005861d0036 0xdac30682230afd 0xce2035c6070242)) (q (w 0x181c03580ed06d6 0xf401a861d0c2a 0x6e423881b50a72 0x2c00d81c709a2) (w 0x5aa018c031006b 0x14401a403d824a 0x2c28e40318062 0x6d42608084806b))) (q (q (w 0x6c01881c10016 0x6c027803080a3 0x14541b582328063 0x9fc01880510016) (w 0xc601880830062 0x25c401b80ab0afd 0x183c2d181c1128e 0x1a7a028c1b9095e)) (q (w 0x87c06140838046 0x6e4238834f0246 0x12c0df880709fe 0x78c0de8521033e) (w 0x185407c86128097 0x186c36581fe810b 0x171c0258698810f 0x1a42025c001070e))))) (q (q (q (q (w 0x176042805d03c2 0x70418c804500ad 0x18740cf808700d6 0x6d429c800b0c2a) (w 0x71c26881b908e2 0x10a402540458036 0xe0c0d980568097 0x8cc32186ad0486)) (q (w 0x704005801f045e 0xf84131804b033e 0x7e02280310036 0x6e424f800b00b9) (w 0xf6a00fc01f0036 0x7c0764045830a 0x182416c8056803f 0x15fc01b803d0706))) (q (q (w 0x70400f860d0446 0x11c430986150c0e 0x18740da85390372 0x2c00d81c709a2) (w 0x17a025c1f9003f 0x190c025836b0646 0x7c1c3801f0016 0x29c42458698803f)) (q (w 0x7c00d81b9093e 0x16400f404b870e 0x9419d401f8096 0x704032819f006e) (w 0x15c01c861b0c0e 0x7c30e861b0052 0x6e423884af0a72 0x6d40e384d109c2)))) (q (q (q (w 0x960e0801b0016 0x96012838703f2 0x67c13a83970c49 0x181c00d81c100a2) (w 0x3b401940298016 0x181c1d582330972 0x6c00f88ad0016 0xeac0bf40378062)) (q (w 0x11c401480368073 0x6d4260832d0372 0x940e0801b0016 0xc400f834500de) (w 0xd842f4401b8036 0x6a200fc01b0016 0x1ec06d40258a9a 0x3942e5846101e2))) (q (q (w 0xc6052810c8053 0x962e5802500f9 0x17cc30180b100b5 0x15f4116844100ea) (w 0x172c06940378056 0xb52025c01f0236 0x14602585dd066e 0x144119802f0075)) (q (w 0x12c00585cb007a 0x2744a781428077 0x152430e40518312 0x132c01784230c2a) (w 0x7440b4840f0372 0x104074807d00c2 0x14416a80f30daa 0x172c01e80290466))))))) (q (q (q (q (q (q (w 0x2c00f82a30076 0x12c012403b8096 0xec00f80258116 0xeec38a82788077) (w 0xf602480e305aa 0x32c15682f50605 0x7c08d803f05aa 0x172c01d82a70b96)) (q (w 0xa401e85dc807f 0xec2e5803f12b6 0x6140184029803e 0xc601d810f0022) (w 0x5c02281830029 0x5603a80ed05ee 0x172c01d8075054d 0x50c17b8030807b))) (q (q (w 0x256c00a807501da 0x7c01d8029007a 0x6da00ac01f004a 0x18042fc8387052e) (w 0x17a42cf85f50bfa 0x961d4800b0036 0x302014c38703dd 0x27436f80c500c6)) (q (w 0xa7c29b8a288063 0xadc16a82e70e1a 0x1104306803100d2 0x35201dc00b002a) (w 0x1e0038009013e 0x66c0a282e507f9 0x4e40cb8005082a 0x41c0b782df027e)))) (q (q (q (w 0xec3a8817100aa 0x184c30d860d000e 0x2c2d1860f0c2e 0x71c26884410596) (w 0x6f429081b9093e 0x1452002c015004a 0x13cc126838702b6 0x6d428984c1097e)) (q (w 0x540dc849f01b2 0x1c04980d2800f 0x1bfc0548a28800f 0xa7c003867509ee) (w 0x1a415b82b305aa 0x71c26884410062 0x9400281bd0a42 0x9446580150752))) (q (q (w 0x7cc28d8468800f 0x4fc02a81968013 0x24344869709ee 0x5c40b781b102ae) (w 0x1340238001005e 0x6e424f8005000e 0x1603a8015004a 0x19f434d80290d21)) (q (w 0x127c06c81b50a26 0x13c00a40078372 0x1c34f4009800a 0x5400280090046) (w 0x5c409f8196800b 0x8a4115805502de 0xa6402382830b42 0x6d40dc84c1093e))))) (q (q (q (q (w 0x17e42fa800b0bd2 0xac2003c0150036 0x29842fd888b0766 0x1c4038287006e) (w 0x6c00585e9037e 0x15fa003c005002a 0x110430681fd13fe 0x1d401d87510c3a)) (q (w 0x14e40e384d10596 0x2c0dc8471036a 0x6e424f851d000e 0x1552004c0150016) (w 0x10c1cb89ff0f76 0xa6402382cb0d6e 0x1c0028009036a 0x240da84c100da))) (q (q (w 0x1b3418d83028047 0x2aec0ee86b3019a 0xb2c0dc849f0d6e 0x540118009000a) (w 0x2744a78304800b 0x256c00240098312 0xb0422e4005800e 0xd441fd842b031a)) (q (w 0x119c10b84fb0a1e 0x144c24f852102de 0x8a411581f10982 0x40da81b9037a) (w 0x134414740078a2a 0x27fc3a280de8047 0xd342bf811911ae 0x18741738071073e)))) (q (q (q (w 0x9bc101800b0c1a 0x11c2ed4025800a 0xa602984f30ade 0xe1c2e3868d000d) (w 0x8bc0f98728800f 0x1c35382150052 0x69c2208069004a 0x80c1d4836f002a)) (q (w 0xe6a003c01f000a 0x1ff4454800f040a 0xadc16586b70112 0x1e341cf857e801f) (w 0x1542012c60d0c3a 0xa62ba856502e6 0x13641dd824b0ced 0x7cc3dd88b502aa))) (q (q (w 0x3c4ff80250052 0x69c15b806903ae 0x80c00384410d6e 0x1400f82cb0016) (w 0xd400a400780ea 0x540dc849f04fa 0xdfa003c007001f 0x24c4ff81330046)) (q (w 0x80c33a82b709ee 0x1a411780750882 0x2c30d81a70d5a 0x6c0038601000a) (w 0x1600a80070106 0xd82003c7e10e15 0x24c0ca40238036 0x264ad8008804b)))))) (q (q (q (q (q (w 0x11c430e84d103f9 0xb5c2bf85390b6e 0x17a4306836b036a 0x1400d800b0c0e) (w 0xadc0ef40298882 0x94014802312b6 0x3c00a80290046 0xb32011c075001f)) (q (w 0x185430e836b0466 0x1400586070c2e 0xdac00980068053 0x9fc01285150466) (w 0x2c0da84c10052 0x7c002895b002a 0x8c2ee40078046 0x8e00380050a9e))) (q (q (w 0x3b4103800913ad 0x8c00f895b00ea 0xb2c00d80070d6e 0x8b415a808c8013) (w 0x51c4c24023805e 0x28c03c8a110256 0x1c0b38869001e 0x1400a800b0012)) (q (w 0x1e00581d8800b 0x562004c00500e5 0x4940eb800f8132 0x9c105401593fe) (w 0x274033818f0556 0x144dc4025800a 0x17a2004c009070e 0x9e00d800b0042)))) (q (q (q (w 0x522014c01b0475 0x97a018c0050016 0x2c30d81b50a72 0x12fa01ac341000e) (w 0x1a42d985ab00fe 0xe0c4ff800f024a 0x972007c035000a 0x3c01bc0070016)) (q (w 0x3e01481b50a72 0x8401780150465 0x3e014800b001e 0x3c30d80150031) (w 0x184a007c0290016 0x2c304860d00fe 0x1f841214019800a 0x6d4260800103e6))) (q (q (w 0x9403480190003 0xdc01a800f0052 0x183200cc1b50a72 0x33c03b8001121a) (w 0x3bc03481d70172 0x3c002800b0706 0x6410181c709c2 0x14e401b80350052)) (q (w 0x3e005802d036a 0xc64007401986d6 0x3e1d6800e8043 0x2c306803306fd) (w 0x640058233005e 0x840e384d100d2 0x334048400f801e 0x8600780ec8033))))) (q (q (q (q (w 0xc4000c0011575 0x6e424f80150006 0x3c010800500ea 0x4ec30a4003803e) (w 0x2c304860d0066 0x1c00fc075000a 0xe00780210006 0xac2be822d0031)) (q (w 0x1e00d800b0bd2 0xac2be80b10275 0x17bc00385f314f2 0x1e00780050036) (w 0x9c30680390c29 0x3b4002800b0c12 0xc0048075115a 0x127c0004019801e))) (q (q (w 0x1c03a80150372 0x74000c019001e 0x1c0048003001e 0x6400080230016) (w 0x1832000c00f00ea 0x14005860903d2 0x41b583808007 0x1e00d800b0bd2)) (q (w 0x46089810f0021 0x7a00ac1f70201 0x66000836b001e 0x76c005836b0461) (w 0x1d417b8011002a 0x3c00380ed0032 0xa003c0090002 0x3c0038075005e)))) (q (q (q (w 0x41b580210466 0x179c2c140018016 0x400586070682 0x1e0b086348007) (w 0x269c034807f00e9 0x18c4009800d002e 0x6c2f680050c42 0x1c00080030c52)) (q (w 0x269c03480030c52 0x3400b801b0bda 0x431086310026 0x1f2431a4003800a) (w 0xf140f58642800b 0x14e4303808100ea 0xa0431f800b036a 0x1400080090006))) (w 0xe2407e81b9093e 0x9942f6800304c2 0xd800104d6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h79 h80 h95 h112 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1426,(R u125 Z2943 125),Z4048⟩,⟨Z522,Z1766,Z3452,Z4145⟩,⟨Z924,Z2170,Z3789,Z924⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z3947,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2991,Z4080⟩,⟨Z562,Z1854,Z3553,(R Z4161 u126 126)⟩,⟨Z969,(R u112 (R u108 Z2267 108) 112),Z3837,Z969⟩,⟨Z1259,Z2692,Z3984,Z1259⟩⟩,⟨⟨(R u65 Z239 65),Z1540,(R u127 (R u125 Z3164 125) 127),(R Z4101 u126 126)⟩,⟨(R Z669 u93 93),(R u40 (R u34 Z1917 34) 40),Z3614,(R Z669 u93 93)⟩,⟨(R u29 Z1038 29),(R u112 (R u110 Z2359 110) 112),Z3879,(R u29 Z1038 29)⟩,⟨Z1341,(R u125 Z2744 125),Z4011,Z1341⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),Z3318,Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,Z3722,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2557 18) 34),Z3928,(R u82 Z1109 82)⟩,⟨Z1398,Z2859,Z4030,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1432,(R u125 Z2957 125),Z4067⟩,⟨Z541,Z1780,Z3489,Z4149⟩,⟨Z937,(R (R Z2195 u44 44) u59 59),Z3806,Z937⟩,⟨Z1215,(R (R Z2646 u119 119) u123 123),Z3951,Z1215⟩⟩,⟨⟨(R Z139 u68 68),(R u29 Z1501 29),Z3071,Z4084⟩,⟨Z618,Z1872,Z3575,Z4165⟩,⟨(R u18 Z985 18),Z2294,Z3854,(R u18 Z985 18)⟩,⟨(R Z1282 u93 93),Z2700,Z3992,(R Z1282 u93 93)⟩⟩,⟨⟨Z342,(R (R Z1629 u16 16) u31 31),(R Z3199 u61 61),Z4107⟩,⟨Z703,(R u110 (R u98 Z1949 98) 110),Z3618,Z703⟩,⟨Z1052,(R u63 Z2396 63),Z3883,Z1052⟩,⟨(R (R Z1364 u31 31) u59 59),Z2761,(R Z4016 u126 126),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z460,(R u98 (R u65 Z1694 65) 98),Z3331,Z4125⟩,⟨(R u82 Z901 82),Z2077,Z3737,(R u82 Z901 82)⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2583 82) 98),Z3933,(R u82 Z1120 82)⟩,⟨Z1402,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4035,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1439,Z2966,Z4072⟩,⟨Z548,Z1792,Z3496,Z4153⟩,⟨Z952,(R u108 Z2205 108),Z3823,Z952⟩,⟨(R Z1229 u72 72),Z2665,Z3956,(R Z1229 u72 72)⟩⟩,⟨⟨(R u1 Z211 1),(R u29 Z1506 29),(R (R Z3094 u44 44) u59 59),Z4092⟩,⟨(R u29 Z628 29),Z1887,Z3582,(R u29 Z628 29)⟩,⟨(R u82 Z1007 82),(R Z2302 u61 61),Z3861,(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),(R (R Z2722 u55 55) u61 61),Z3997,(R u18 Z1299 18)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1653 u80 80) u95 95),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4111⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3639,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1074 u93 93),Z2511,Z3918,(R Z1074 u93 93)⟩,⟨Z1381,Z2776,Z4021,Z1381⟩⟩,⟨⟨Z491,(R u98 Z1731 98),Z3339,Z4129⟩,⟨(R u82 Z907 82),Z2103,Z3756,(R u82 Z907 82)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2598,Z3937,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1412,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4039,Z1412⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u29 Z1453 29),Z2972,Z4076⟩,⟨(R u79 Z555 79),(R u108 (R u98 Z1827 98) 108),Z3538,(R Z4157 u126 126)⟩,⟨Z963,(R u112 (R u108 Z2255 108) 112),Z3830,Z963⟩,⟨(R u29 Z1236 29),Z2680,(R Z3960 u126 126),(R u29 Z1236 29)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1510 29),(R u108 Z3117 108),Z4096⟩,⟨(R u79 Z646 79),Z1900,Z3594,(R u79 Z646 79)⟩,⟨(R u29 Z1025 29),(R u125 (R u110 Z2312 110) 125),Z3873,(R u29 Z1025 29)⟩,⟨(R u82 Z1325 82),Z2733,Z4007,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3269 63),Z4116⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),Z3716,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1083 18),Z2537,Z3923,(R u18 Z1083 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2783,Z4026,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z515,(R (R u98 (R Z1745 u66 66) 98) u106 106),Z3432,Z4141⟩,⟨(R u82 Z914 82),(R Z2115 u106 106),Z3773,(R u82 Z914 82)⟩,⟨Z1167,(R (R Z2620 u55 55) u59 59),Z3942,Z1167⟩,⟨Z1421,(R (R Z2933 u59 59) u61 61),Z4044,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1427,(R u125 Z2945 125),(R Z4049 u126 126)⟩,⟨Z528,Z1777,Z3456,Z4146⟩,⟨Z934,Z2183,Z3800,Z934⟩,⟨Z1210,(R (R Z2642 u119 119) u123 123),Z3948,Z1210⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2995,Z4081⟩,⟨Z565,Z1866,Z3561,Z4162⟩,⟨Z970,(R u112 (R u108 Z2268 108) 112),Z3840,Z970⟩,⟨Z1264,Z2696,Z3987,Z1264⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1551 u93 93) u126 126),(R (R u125 (R Z3175 u93 93) 125) u126 126),(R Z4102 u126 126)⟩,⟨Z671,(R u110 (R u98 Z1936 98) 110),Z3615,Z671⟩,⟨Z1039,(R u112 (R u110 Z2370 110) 112),Z3880,Z1039⟩,⟨Z1343,(R Z2749 u119 119),Z4012,Z1343⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),Z3325,Z4121⟩,⟨(R u82 (R u65 Z864 65) 82),Z2065,Z3724,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2560 18) 34),Z3929,(R u82 Z1113 82)⟩,⟨Z1399,(R u40 Z2871 40),Z4031,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1433,Z2958,Z4068⟩,⟨(R u79 Z543 79),Z1789,Z3491,Z4150⟩,⟨Z940,(R Z2196 u59 59),Z3813,Z940⟩,⟨Z1217,Z2647,Z3953,Z1217⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u29 Z1502 29),Z3086,Z4089⟩,⟨(R u29 Z624 29),Z1880,Z3577,(R Z4166 u126 126)⟩,⟨(R u82 Z997 82),(R (R Z2297 u46 46) u61 61),Z3858,(R u82 Z997 82)⟩,⟨(R Z1286 u93 93),Z2707,Z3994,(R Z1286 u93 93)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1630 u16 16) u24 24) u31 31),(R (R Z3200 u46 46) u61 61),Z4108⟩,⟨(R Z718 u80 80),Z1958,Z3619,(R Z718 u80 80)⟩,⟨Z1053,(R u63 Z2399 63),Z3884,Z1053⟩,⟨(R (R Z1366 u31 31) u59 59),Z2762,Z4017,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z471,(R u98 (R u65 Z1695 65) 98),Z3333,Z4126⟩,⟨(R u82 Z902 82),Z2080,Z3738,(R u82 Z902 82)⟩,⟨Z1129,(R u98 (R u82 Z2586 82) 98),Z3934,Z1129⟩,⟨Z1403,(R (R Z2907 u119 119) u128 128),Z4036,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1444,Z2968,Z4073⟩,⟨(R u79 Z550 79),Z1794,Z3498,Z4154⟩,⟨Z960,Z2211,Z3826,Z960⟩,⟨(R Z1231 u72 72),(R Z2673 u36 36),Z3957,(R Z1231 u72 72)⟩⟩,⟨⟨(R u1 Z213 1),(R u29 Z1507 29),(R (R Z3096 u44 44) u59 59),Z4093⟩,⟨(R u29 Z637 29),Z1892,Z3589,(R u29 Z637 29)⟩,⟨(R u82 Z1009 82),(R u110 Z2309 110),Z3864,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),Z3998,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1654 u95 95) u128 128),(R u63 Z3265 63),Z4112⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2006 u104 104) u111 111),Z3641,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1075 u93 93),Z2512,Z3920,(R Z1075 u93 93)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2778,Z4022,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u106 106),(R u98 Z1735 98),Z3341,Z4130⟩,⟨(R u82 Z909 82),Z2106,Z3763,(R u82 Z909 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2615 u55 55) u59 59),Z3938,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1413,(R (R Z2911 u104 104) u128 128),Z4040,Z1413⟩⟩⟩,⟨⟨⟨Z88,(R u29 Z1455 29),Z2977,Z4077⟩,⟨(R u79 Z556 79),(R u98 Z1828 98),Z3539,Z4158⟩,⟨Z964,(R u112 (R u108 Z2256 108) 112),Z3832,Z964⟩,⟨(R u29 Z1242 29),Z2682,Z3981,(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z233 65),Z1516,(R (R Z3119 u123 123) u128 128),Z4097⟩,⟨(R u79 Z648 79),Z1903,Z3595,(R u79 Z648 79)⟩,⟨Z1027,Z2320,Z3874,Z1027⟩,⟨(R u82 Z1329 82),(R u125 Z2734 125),Z4008,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1659,(R u63 Z3271 63),Z4117⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2015 8) 40),Z3718,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1094 18),Z2538,Z3925,(R u18 Z1094 18)⟩,⟨Z1394,Z2795,Z4027,Z1394⟩⟩,⟨⟨Z516,Z1746,Z3433,Z4142⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2125 34),Z3774,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2623,Z3943,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1423,(R (R Z2934 u59 59) u61 61),Z4045,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1428,Z2947,Z4065⟩,⟨Z532,Z1778,Z3458,Z4147⟩,⟨Z935,(R (R Z2191 u44 44) u59 59),Z3801,Z935⟩,⟨Z1212,(R Z2644 u123 123),Z3949,Z1212⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z3016 u106 106) u126 126),Z4082⟩,⟨(R (R Z588 u16 16) u44 44),Z1867,Z3572,Z4163⟩,⟨(R u18 Z972 18),(R u108 (R Z2273 u106 106) 108),Z3847,(R u18 Z972 18)⟩,⟨Z1265,Z2697,Z3988,Z1265⟩⟩,⟨⟨(R u79 Z340 79),Z1606,Z3188,Z4103⟩,⟨(R (R Z694 u16 16) u46 46),(R u98 Z1937 98),Z3616,(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1043 29),(R (R u110 (R Z2380 u106 106) 110) u126 126),Z3881,(R u29 Z1043 29)⟩,⟨Z1349,Z2753,Z4014,Z1349⟩⟩,⟨⟨(R u65 Z450 65),(R u98 (R u65 Z1689 65) 98),Z3327,Z4122⟩,⟨(R u82 (R u65 Z866 65) 82),Z2070,Z3733,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1114 82),(R u34 (R u18 Z2561 18) 34),Z3930,(R u82 Z1114 82)⟩,⟨Z1400,(R (R Z2881 u24 24) u55 55),Z4032,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1437,(R Z2962 u123 123),Z4069⟩,⟨(R u79 Z544 79),Z1790,Z3493,(R Z4151 u126 126)⟩,⟨Z948,(R u108 Z2198 108),Z3816,Z948⟩,⟨Z1223,Z2652,Z3954,Z1223⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u29 Z1503 29),(R (R Z3092 u44 44) u59 59),Z4090⟩,⟨Z625,Z1881,Z3578,(R Z4167 u126 126)⟩,⟨(R u82 Z998 82),(R (R Z2299 u46 46) u61 61),Z3859,(R u82 Z998 82)⟩,⟨Z1288,Z2710,Z3995,Z1288⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1631 u16 16) u24 24) u31 31),(R (R Z3201 u46 46) u61 61),Z4109⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z1984 u7 7) u55 55),Z3620,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1065,Z2488,Z3885,Z1065⟩,⟨(R (R Z1367 u31 31) u59 59),Z2767,Z4019,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z472,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3335,Z4127⟩,⟨(R u82 Z903 82),Z2083,Z3739,(R u82 Z903 82)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),Z3935,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1404,(R (R Z2908 u104 104) u119 119),Z4037,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1446,Z2969,Z4074⟩,⟨(R u79 Z551 79),Z1795,Z3525,Z4155⟩,⟨Z961,(R (R Z2222 u111 111) u123 123),Z3828,Z961⟩,⟨(R Z1234 u72 72),Z2678,Z3958,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1508 29),(R u108 Z3111 108),Z4094⟩,⟨(R u29 Z638 29),Z1893,Z3591,(R u29 Z638 29)⟩,⟨(R u82 Z1011 82),(R u125 (R u110 Z2310 110) 125),Z3866,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),Z4005,(R u82 Z1319 82)⟩⟩,⟨⟨Z406,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3266 63),(R Z4113 u126 126)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3684,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1076,Z2513,Z3921,Z1076⟩,⟨(R (R Z1390 u95 95) u123 123),Z2779,Z4023,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R u98 Z1737 98),Z3412,Z4131⟩,⟨(R u82 Z910 82),(R Z2112 u106 106),Z3765,(R u82 Z910 82)⟩,⟨Z1158,(R (R Z2616 u55 55) u59 59),(R Z3939 u126 126),Z1158⟩,⟨Z1414,Z2912,Z4042,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u29 Z1464 29),Z2978,(R Z4078 u126 126)⟩,⟨(R u79 Z557 79),(R u108 (R u98 Z1839 98) 108),Z3540,Z4159⟩,⟨Z966,(R u108 Z2259 108),Z3833,Z966⟩,⟨(R u29 Z1247 29),Z2690,Z3982,(R u29 Z1247 29)⟩⟩,⟨⟨(R u65 Z237 65),Z1520,(R u127 (R u125 Z3161 125) 127),Z4098⟩,⟨(R u79 Z657 79),Z1905,Z3596,(R u79 Z657 79)⟩,⟨(R u29 Z1032 29),(R u125 Z2321 125),Z3875,(R u29 Z1032 29)⟩,⟨(R u82 Z1331 82),(R u125 Z2735 125),Z4009,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z3273 63),Z4118⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u8 Z2021 8) 40),Z3719,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1103 82),Z2539,Z3926,(R u82 Z1103 82)⟩,⟨Z1395,(R Z2804 u126 126),Z4028,Z1395⟩⟩,⟨⟨Z520,Z1763,Z3437,Z4143⟩,⟨Z917,(R u34 Z2126 34),Z3784,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2630,Z3944,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1424,(R (R Z2935 u59 59) u61 61),Z4046,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1429,(R u125 Z2956 125),Z4066⟩,⟨(R u79 Z539 79),Z1779,Z3488,Z4148⟩,⟨Z936,(R (R Z2193 u44 44) u59 59),Z3803,Z936⟩,⟨Z1213,(R (R Z2645 u119 119) u123 123),Z3950,Z1213⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R (R Z3017 u106 106) u126 126),Z4083⟩,⟨(R (R Z612 u68 68) u80 80),Z1868,Z3574,(R Z4164 u126 126)⟩,⟨(R u18 Z974 18),Z2276,Z3849,(R u18 Z974 18)⟩,⟨Z1277,Z2699,Z3990,Z1277⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1628 u24 24) u31 31),(R (R Z3198 u46 46) u61 61),Z4104⟩,⟨(R (R (R Z695 u6 6) u16 16) u46 46),(R u110 (R u98 Z1948 98) 110),Z3617,(R (R (R Z695 u6 6) u16 16) u46 46)⟩,⟨Z1046,(R u63 Z2394 63),Z3882,Z1046⟩,⟨(R (R Z1363 u31 31) u59 59),Z2755,(R Z4015 u126 126),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 (R u65 Z1692 65) 98),Z3328,(R Z4123 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2076,Z3735,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2577 82) 98),Z3932,(R u82 Z1115 82)⟩,⟨Z1401,Z2898,(R Z4033 u126 126),Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1438,Z2965,Z4071⟩,⟨(R u79 Z545 79),Z1791,Z3495,(R Z4152 u126 126)⟩,⟨Z950,(R u108 Z2200 108),Z3817,Z950⟩,⟨Z1226,Z2656,Z3955,Z1226⟩⟩,⟨⟨Z194,(R u29 Z1504 29),(R Z3093 u59 59),Z4091⟩,⟨(R u29 Z626 29),Z1882,Z3579,(R u29 Z626 29)⟩,⟨(R u82 Z1000 82),(R (R Z2300 u46 46) u61 61),Z3860,(R u82 Z1000 82)⟩,⟨(R u18 Z1297 18),(R (R Z2721 u55 55) u61 61),Z3996,(R u18 Z1297 18)⟩⟩,⟨⟨Z345,Z1643,(R u63 Z3235 63),Z4110⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1997,Z3632,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1070 u93 93),Z2499,Z3886,(R Z1070 u93 93)⟩,⟨Z1375,Z2768,Z4020,Z1375⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z1730 98),Z3337,Z4128⟩,⟨(R u82 Z906 82),Z2102,Z3741,(R u82 Z906 82)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2594,Z3936,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1407,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4038,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u29 Z1452 29),Z2971,Z4075⟩,⟨Z554,Z1796,Z3536,Z4156⟩,⟨Z962,(R u112 (R u108 Z2254 108) 112),Z3829,Z962⟩,⟨Z1235,Z2679,Z3959,Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R u29 Z1509 29),(R u108 Z3113 108),Z4095⟩,⟨(R u79 Z645 79),Z1894,Z3593,(R u79 Z645 79)⟩,⟨Z1023,(R u110 Z2311 110),Z3868,Z1023⟩,⟨(R u82 Z1323 82),(R u125 Z2731 125),Z4006,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3268 63),Z4114⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3686,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1081 18),Z2525,Z3922,(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2782,Z4024,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u98 Z1740 98),Z3418,(R Z4132 u126 126)⟩,⟨(R u82 Z912 82),(R Z2114 u106 106),Z3771,(R u82 Z912 82)⟩,⟨Z1161,(R (R Z2619 u55 55) u59 59),Z3941,Z1161⟩,⟨Z1415,Z2922,Z4043,Z1415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2989,Z4079⟩,⟨Z558,Z1852,Z3543,Z4160⟩,⟨Z967,(R u112 (R u108 Z2266 108) 112),Z3835,Z967⟩,⟨(R u29 Z1248 29),Z2691,Z3983,(R u29 Z1248 29)⟩⟩,⟨⟨(R u65 Z238 65),Z1538,(R u127 (R u125 Z3162 125) 127),Z4100⟩,⟨(R u79 Z659 79),(R u34 Z1911 34),Z3613,(R u79 Z659 79)⟩,⟨(R u29 Z1037 29),(R u112 (R u110 Z2357 110) 112),Z3876,(R u29 Z1037 29)⟩,⟨(R u82 Z1332 82),(R u125 Z2743 125),Z4010,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),Z3317,Z4119⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u8 Z2027 8) 40),Z3721,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1107 82),(R u34 (R u18 Z2551 18) 34),Z3927,(R u82 Z1107 82)⟩,⟨Z1397,(R Z2805 u126 126),Z4029,Z1397⟩⟩,⟨⟨Z521,Z1764,Z3439,Z4144⟩,⟨Z922,(R u34 Z2137 34),Z3787,Z922⟩,⟨(R (R Z1180 u95 95) u119 119),Z2636,Z3946,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1425,(R (R Z2938 u59 59) u61 61),Z4047,Z1425⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
