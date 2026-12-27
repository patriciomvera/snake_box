import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 68725987057749) (lf 3506535)) (node (lf 95667176464522) (lf 3959840811) (lf 131407546245291) (lf 10469228572)) (node (lf 828746454143238280) (lf 15638077641) (lf 1135043461982748884) (lf 15369355310)) (node (lf 1368103) (lf 7852433491) (lf 3326245) (lf 131955757547606))) (node (node (lf 13355786375) (lf 32439284441139) (lf 1859683) (lf 3252619)) (node (lf 3422740499) (lf 139100906021021) (lf 132507057873101) (lf 138548935098396)) (node (lf 12550627475) (lf 6241787981) (lf 1024107) (lf 128655075131446)) (node (lf 8486322024707362447522) (lf 1540279456911474710) (lf 3506487) (lf 16644874360))) (node (node (lf 2885804043) (lf 1499191) (lf 1612345848116297766) (lf 10939924496)) (node (lf 7748434236364146507923) (lf 581699) (lf 1657386792527724592) (lf 16241279006)) (node (lf 2080563215) (lf 1504246261309030414) (lf 139104597409980) (lf 138550948364346)) (node (lf 32438747488267) (lf 66526426882133) (lf 3293515) (lf 32438747488267))) (node (node (lf 112710479093899) (lf 66524279136281) (lf 132506789404841) (lf 10200793112)) (node (lf 118207768879239) (lf 56630687899719) (lf 134156727894226) (lf 1335392)) (node (lf 6510092317) (lf 131955422724240) (lf 3514795) (lf 15435874371)) (node (lf 1360113478899417126) (lf 1117012018962530504) (lf 3244381) (lf 1360113478899417126)))) (node (node (node (lf 1204363) (lf 132503030849705) (lf 16980353237) (lf 3342701)) (node (lf 3288473615) (lf 103916399648939) (lf 131407411962059) (lf 102265050841116)) (node (lf 972878684850667656) (lf 15638012041) (lf 1693419988130267192) (lf 133052584837166)) (node (lf 56628540137479) (lf 16443416787) (lf 3408175) (lf 827488))) (node (node (lf 11208417415) (lf 133603213631667) (lf 1089997568963535010) (lf 3473785)) (node (lf 5570453523) (lf 138551351550108) (lf 1135037413930598604) (lf 12214255646)) (node (lf 103914386186389) (lf 14832738507) (lf 876603) (lf 105565599039546)) (node (lf 11879653543) (lf 119311441748167) (lf 3350935) (lf 138553901154406))) (node (node (lf 9597722763) (lf 1396146674501730326) (lf 1071984270166999238) (lf 105562780467216)) (node (lf 1237015) (lf 696397) (lf 1085498367919587504) (lf 11678277678)) (node (lf 2080612369) (lf 62127843434573) (lf 1958111) (lf 12885688384)) (node (lf 129204361715851) (lf 66526426882121) (lf 3457359) (lf 129204361715851))) (node (node (lf 1171471) (lf 101717107875993) (lf 136905372803241) (lf 102264782405656)) (node (lf 819738705199775878) (lf 118210990497927) (lf 133605831098546) (lf 16241680498)) (node (lf 352291) (lf 12470512450370236071954) (lf 3293455) (lf 16912449603)) (node (lf 792729753094504590) (lf 14832787659) (lf 3473761) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 106114751733905) (lf 16980353181) (lf 3441009)) (node (lf 114910844559501) (lf 103366643826858) (lf 1071986469458493610) (lf 117658213859356)) (node (lf 32437673615379) (lf 15772262603) (lf 136905641107641) (lf 105565330604086)) (node (lf 100616656707719) (lf 14564368533) (lf 3522863) (lf 16107044960))) (node (node (lf 84122371432583) (lf 1089973376620322978) (lf 893029) (lf 3219847)) (node (lf 12013707411) (lf 1441187618913452080) (lf 16175194287) (lf 639006)) (node (lf 121508719730837) (lf 15906513101) (lf 8389501021) (lf 12483035194)) (node (lf 12416589993) (lf 118211661586583) (lf 3522881) (lf 136355548954736))) (node (node (lf 11476787339) (lf 101167352135846) (lf 1071984270166769830) (lf 9664462864)) (node (lf 47832446984211) (lf 1876169) (lf 1990771) (lf 12483584058)) (node (lf 4362330137) (lf 62128917192777) (lf 3195139) (lf 128655746220096)) (node (lf 1053944578863022218) (lf 66526963769369) (lf 3277139) (lf 1053944578863022218))) (node (node (lf 43433863536651) (lf 136902151184553) (lf 9150634525732254580904) (lf 117657945423896)) (node (lf 1253401) (lf 117661167575174) (lf 68727597867061) (lf 100067235512366)) (node (lf 1400995) (lf 16309215443) (lf 3359007) (lf 15435874382)) (node (lf 1071952929991475342) (lf 14966939803) (lf 3162467) (lf 1071952929991475342)))) (node (node (node (lf 4764917767) (lf 1080969475564880040) (lf 1827031) (lf 3539313)) (node (lf 936845489248256140) (lf 1548349) (lf 68727060930637) (lf 128653330300956)) (node (lf 10537361555) (lf 1679437) (lf 136905573990584) (lf 12214599734)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 3359031) (lf 15436914790))) (node (node (lf 110511187435657) (lf 7852171315) (lf 1941733) (lf 3383707)) (node (lf 14161207443) (lf 12953551032) (lf 1080995317913796782) (lf 1875998)) (node (lf 990895282651873428) (lf 15906480269) (lf 139104664527037) (lf 128655343566906)) (node (lf 15637749897) (lf 999917878962077846) (lf 3260741) (lf 15637749897))) (node (node (lf 13624500363) (lf 1515577) (lf 62129454243913) (lf 131951059927056)) (node (lf 84023517438318590189256710) (lf 125358554317000) (lf 134706483716307) (lf 1335374)) (node (lf 6510092319) (lf 132505178546321) (lf 3326211) (lf 138551351017536)) (node (lf 7315365933) (lf 119311441666201) (lf 3424599) (lf 7315365933))) (node (node (lf 81605370651179753903570950) (lf 1531963) (lf 7315742795) (lf 128653061865496)) (node (lf 119307280507029) (lf 14564270279) (lf 139104664576213) (lf 11677581358)) (node (lf 10773348927599370633250) (lf 1089988771796639890) (lf 3522847) (lf 14362124374)) (node (lf 62125695688745) (lf 122060556288154) (lf 3342691) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 91880723694654925561987088) (lf 68725987057741) (lf 3539303)) (node (lf 95667176464518) (lf 3959840795) (lf 130307900334283) (lf 10940022812)) (node (lf 972861642219094152) (lf 14027399305) (lf 2039929) (lf 126455514972206)) (node (lf 30239724216359) (lf 6241853525) (lf 3326251) (lf 133055269191766))) (node (node (lf 10134610055) (lf 32439284424723) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 5570224147) (lf 139101174472861) (lf 139104127639757) (lf 286750)) (node (lf 12550627467) (lf 7315529805) (lf 1024059) (lf 131953610063926)) (node (lf 8486285992611741450374) (lf 1540279456911376406) (lf 3522871) (lf 16912449637))) (node (node (lf 5033287691) (lf 31339772796951) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 86321931657363) (lf 614467) (lf 1657386792259289136) (lf 16643981342)) (node (lf 17044242358287) (lf 1504245711217672206) (lf 139104597278908) (lf 12885450816)) (node (lf 90068884532266470469812234) (lf 53332287348809) (lf 3342667) (lf 90068884532266470469812234))) (node (node (lf 112710479126669) (lf 106115288719529) (lf 136904835915977) (lf 10939990040)) (node (lf 118209782161559) (lf 56630687948871) (lf 134156727894194) (lf 15436374118)) (node (lf 6509764625) (lf 1728595) (lf 3547567) (lf 15704342595)) (node (lf 1360113478899417102) (lf 977398781112287384) (lf 3318163) (lf 1360113478899417102)))) (node (node (node (lf 1335435) (lf 106114751783057) (lf 14832803997) (lf 3285391)) (node (lf 97316511015053) (lf 103916399648923) (lf 129207851638955) (lf 105563585773596)) (node (lf 972878684850651272) (lf 8560262142083443769480) (lf 1693419988130136120) (lf 136351119769646)) (node (lf 100617059377319) (lf 14295916693) (lf 3440943) (lf 1876064))) (node (node (lf 13355901063) (lf 133602945163411) (lf 1089999767986790562) (lf 3506553)) (node (lf 82814444134824463330082835) (lf 1581121) (lf 1135039063399366860) (lf 12482723870)) (node (lf 103914386186381) (lf 15906480331) (lf 2072701) (lf 12482797626)) (node (lf 12416524455) (lf 119311441748119) (lf 3375425) (lf 131957099724906))) (node (node (lf 11476770955) (lf 1396146124410372118) (lf 1071984270166999206) (lf 9664225296)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 1085498367919390896) (lf 12214255651)) (node (lf 4362330141) (lf 62128917192783) (lf 1949918) (lf 12885729344)) (node (lf 129205167022219) (lf 66526426882073) (lf 3490127) (lf 129205167022219))) (node (node (lf 25840603766799) (lf 136901614297257) (lf 132506789159081) (lf 105563317338136)) (node (lf 963853893275631750) (lf 127007083520135) (lf 2007157) (lf 16644333688)) (node (lf 417827) (lf 14430150867) (lf 3391763) (lf 14362001486)) (node (lf 1071953480082866342) (lf 14832787611) (lf 3490145) (lf 1071953480082866342)))) (node (node (node (lf 1543626759) (lf 132504104607913) (lf 139103053717661) (lf 3457393)) (node (lf 792713258540826760) (lf 103366643826842) (lf 1062978719843958954) (lf 10469769244)) (node (lf 32437673615371) (lf 13758980235) (lf 136904835801273) (lf 12214362166)) (node (lf 127005875314855) (lf 16443482325) (lf 3309873) (lf 16241279072))) (node (node (lf 92919001325703) (lf 1089971177395601554) (lf 958565) (lf 3375485)) (node (lf 14161191059) (lf 106115557171377) (lf 16040943847) (lf 14362001438)) (node (lf 121508719730829) (lf 14027432077) (lf 68727329366109) (lf 12483076154)) (node (lf 11879653513) (lf 999917878962176198) (lf 3547567) (lf 138554572243056))) (node (node (lf 13624270987) (lf 101167352135830) (lf 1071983720075411622) (lf 15369109520)) (node (lf 30238650327047) (lf 1745101) (lf 7852679251) (lf 12885426211)) (node (lf 6509813785) (lf 62128917192721) (lf 3227907) (lf 131954281152576)) (node (lf 3288703019) (lf 136903762043093) (lf 3293523) (lf 3288703019))) (node (node (lf 25840603750407) (lf 136902151184537) (lf 9150666052578913616040) (lf 10201333784)) (node (lf 3825410071) (lf 126457260597382) (lf 112434676543674628493180980) (lf 102266258800686)) (node (lf 1466531) (lf 14430134419) (lf 3440927) (lf 16107044942)) (node (lf 1450033) (lf 14161633435) (lf 3228003) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 1080961229026295952) (lf 6510321753) (lf 3277173)) (node (lf 936845489248256136) (lf 33539064438813) (lf 68727060930605) (lf 131951865233436)) (node (lf 102814874558603) (lf 5436448843) (lf 1121530463204868280) (lf 12214640694)) (node (lf 127005338427527) (lf 1761367) (lf 3408183) (lf 15705350250))) (node (node (lf 110512261243017) (lf 7852204085) (lf 2007269) (lf 83572547584016)) (node (lf 12013756563) (lf 12953551024) (lf 1974385) (lf 15435874334)) (node (lf 990895282651873420) (lf 8707854109071898132620) (lf 139104664395965) (lf 131953878499386)) (node (lf 8560118009301034123400) (lf 999917328870719638) (lf 3293509) (lf 8560118009301034123400))) (node (node (lf 7453250302387237781643) (lf 66524279136309) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 100615582834835) (lf 1630279) (lf 134706483716275) (lf 14362001443)) (node (lf 4362313753) (lf 131955422757064) (lf 3350935) (lf 639043)) (node (lf 90673421238059478307651596) (lf 136903762043033) (lf 3473751) (lf 90673421238059478307651596))) (node (node (lf 96216999387275) (lf 4094124083) (lf 7181459531) (lf 131951596797976)) (node (lf 101715094462601) (lf 15638012103) (lf 139104933028053) (lf 117659421818926)) (node (lf 1384611) (lf 1744981) (lf 3178789) (lf 15369683030)) (node (lf 35737416622097) (lf 120960373571738) (lf 3359079) (lf 35737416622097))))) (node (node (node (node (lf 1204359) (lf 106114751783081) (lf 68725987057693) (lf 3342697)) (node (lf 95667109314694) (lf 3959775259) (lf 130307900334251) (lf 95667980976156)) (node (lf 972878684850667668) (lf 15638143177) (lf 66528306077753) (lf 128654538260526)) (node (lf 56628540153895) (lf 14564368595) (lf 3375405) (lf 136353804124246))) (node (node (lf 11208351879) (lf 92487031319405306755432466) (lf 133606435250403) (lf 3424633)) (node (lf 3422773267) (lf 105565801365660) (lf 139104396091597) (lf 1335326)) (node (lf 837755303000948874) (lf 7315628109) (lf 942187) (lf 133053121708086)) (node (lf 1384489) (lf 1540278906820018198) (lf 3391803) (lf 16913309820))) (node (node (lf 5033385995) (lf 1396146674501828646) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 117108525703317) (lf 680003) (lf 132507057856721) (lf 16912449566)) (node (lf 1288046537603203086) (lf 1712209) (lf 139104060407996) (lf 12885540928)) (node (lf 102816082649227) (lf 66526963769431) (lf 3359055) (lf 102816082649227))) (node (node (lf 112159850864778) (lf 106115288719513) (lf 136904835915945) (lf 95667712540696)) (node (lf 118209782145171) (lf 56630151012359) (lf 134156727763122) (lf 15704809578)) (node (lf 6510092313) (lf 47834460741651) (lf 3383707) (lf 16107044931)) (node (lf 1360113478899384334) (lf 14967087315) (lf 3375457) (lf 1360113478899384334)))) (node (node (node (lf 1335443) (lf 132504104607919) (lf 16980353229) (lf 3375473)) (node (lf 114908697059469) (lf 103916399583387) (lf 1071986469458690250) (lf 10469531676)) (node (lf 1269787) (lf 1663051) (lf 1693419987324829752) (lf 138550143057966)) (node (lf 96218610196615) (lf 14832836821) (lf 3457327) (lf 15435874400))) (node (node (lf 13356032135) (lf 133603213598867) (lf 827491) (lf 3539321)) (node (lf 10134659219) (lf 4362575921) (lf 16175194347) (lf 12885426206)) (node (lf 103914386137229) (lf 13758980237) (lf 8389566573) (lf 12482887738)) (node (lf 11342766217) (lf 122610110881943) (lf 3440961) (lf 133056611369066))) (node (node (lf 13624254603) (lf 101717107957911) (lf 8781695141208057757862) (lf 9664315408)) (node (lf 47832447000599) (lf 1679561) (lf 1085498367650955440) (lf 12215148598)) (node (lf 6509813789) (lf 53331750412305) (lf 3162371) (lf 15369502784)) (node (lf 837765199679471754) (lf 66526963769429) (lf 3539279) (lf 837765199679471754))) (node (node (lf 43432789811215) (lf 136901614297241) (lf 136904835670185) (lf 10201096216)) (node (lf 963870386017198226) (lf 127008023044231) (lf 68727597867123) (lf 16912449571)) (node (lf 811043) (lf 133605092925651) (lf 3293463) (lf 786510)) (node (lf 1071953480082866318) (lf 14967005387) (lf 3514795) (lf 1071953480082866318)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 139103053652125) (lf 3482023)) (node (lf 936828446616682632) (lf 103366643761306) (lf 1071985919098699946) (lf 15369207836)) (node (lf 10404224881745549475850) (lf 15772246155) (lf 136905574121688) (lf 12214452278)) (node (lf 127004935774343) (lf 14832803989) (lf 3277107) (lf 16643981408))) (node (node (lf 110511187370119) (lf 1089973376418857106) (lf 1876195) (lf 3391869)) (node (lf 10403111059) (lf 106115490054320) (lf 16040943791) (lf 786462)) (node (lf 846763051944411276) (lf 15906611405) (lf 14020088509751603462204) (lf 15369453626)) (node (lf 15637815465) (lf 8191327264458147414166) (lf 3178821) (lf 138554706460786))) (node (node (lf 11476885643) (lf 101167352037526) (lf 1908841) (lf 126453501706256)) (node (lf 47832447049751) (lf 1876173) (lf 7852679219) (lf 12886237248)) (node (lf 4362330129) (lf 101553310987325458780586000) (lf 3285391) (lf 133053792796736)) (node (lf 4094042157) (lf 119311441764505) (lf 3342675) (lf 4094042157))) (node (node (lf 43433863667727) (lf 136901614182553) (lf 1925227) (lf 15369175064)) (node (lf 84122774184073) (lf 1646665) (lf 139104933028083) (lf 105564793733166)) (node (lf 1859747) (lf 133605092909203) (lf 3473695) (lf 16912449614)) (node (lf 26941189365777) (lf 122060556353738) (lf 3260771) (lf 26941189365777)))) (node (node (node (lf 10134560903) (lf 1080969475564880016) (lf 6510288977) (lf 3309941)) (node (lf 936845489248239752) (lf 106115557187741) (lf 110016824868412175078228012) (lf 133051376877596)) (node (lf 10537361547) (lf 6241755211) (lf 136904768684216) (lf 15369420854)) (node (lf 127005875298439) (lf 47834326425623) (lf 3424567) (lf 16108003440))) (node (node (lf 900803498022609030) (lf 7852236853) (lf 1892455) (lf 85771570872336)) (node (lf 14161240211) (lf 12953518256) (lf 1657386792527921232) (lf 15704342558)) (node (lf 2080595991) (lf 1504246261309063238) (lf 139104127525053) (lf 133053390143546)) (node (lf 1400875) (lf 1777753) (lf 3162443) (lf 1400875))) (node (node (lf 1155085) (lf 66524816023607) (lf 136905372803303) (lf 138548129792016)) (node (lf 118207768879251) (lf 47834058006599) (lf 134706483585203) (lf 14362632278)) (node (lf 6509797401) (lf 114912656949392) (lf 3449251) (lf 14362001475)) (node (lf 1433647) (lf 136903762026649) (lf 3490135) (lf 1433647))) (node (node (lf 96216999387271) (lf 4094124075) (lf 131407546245347) (lf 133051108442136)) (node (lf 119307280507017) (lf 13490512009) (lf 1117027414004498644) (lf 11677728814)) (node (lf 1876137) (lf 5973385299) (lf 3260709) (lf 126458199326806)) (node (lf 62126769446959) (lf 122059885199514) (lf 3424615) (lf 62126769446959))))) (node (node (node (node (lf 1335431) (lf 97318524493969) (lf 12839492372788570325020) (lf 3244397)) (node (lf 1187857) (lf 11584825526706189451290) (lf 130307900137643) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 14564270217) (lf 1693419988130267224) (lf 131953073193006)) (node (lf 56628540203047) (lf 14832804051) (lf 3359023) (lf 138552827412566))) (node (node (lf 13355835527) (lf 102816619585683) (lf 1053968771944571042) (lf 3449251)) (node (lf 5570256915) (lf 138551150198940) (lf 1080994218402152652) (lf 11677319198)) (node (lf 86322065875085) (lf 14027432139) (lf 942139) (lf 138550679928886)) (node (lf 3825606697) (lf 122610110882003) (lf 3522875) (lf 131956831289446))) (node (node (lf 5033517067) (lf 1396146674501828630) (lf 131407143526567) (lf 102264245534736)) (node (lf 116558702747794) (lf 811075) (lf 1085498367919587536) (lf 11677319203)) (node (lf 2080612377) (lf 53331750412365) (lf 1139544861982818492) (lf 117660629778496)) (node (lf 129205167055019) (lf 53332287348761) (lf 3440975) (lf 129205167055019))) (node (node (lf 112160656171146) (lf 136902151184567) (lf 136905372803273) (lf 100065759117336)) (node (lf 118209782145159) (lf 127008023060679) (lf 1099011914909499570) (lf 16107462768)) (node (lf 6510092305) (lf 12470512451469814947906) (lf 3211535) (lf 16643981379)) (node (lf 1360112928808026126) (lf 14967087307) (lf 3440993) (lf 1360112928808026126)))) (node (node (node (lf 89070240874630) (lf 132503030849681) (lf 14832738461) (lf 3408241)) (node (lf 114910844559503) (lf 102816351084699) (lf 1071986469458690218) (lf 10469621788)) (node (lf 32437673631771) (lf 12175328511995280900106) (lf 136905641238745) (lf 102266795671606)) (node (lf 127005338443943) (lf 16443449557) (lf 3506479) (lf 15704342624))) (node (node (lf 7305658333200028598407) (lf 837769598262853778) (lf 860261) (lf 3187075)) (node (lf 10403094675) (lf 4362543153) (lf 16175194343) (lf 548894)) (node (lf 121506572181645) (lf 14832771277) (lf 8389566557) (lf 117660227125306)) (node (lf 15637749927) (lf 119311441649815) (lf 3473729) (lf 138554169589866))) (node (node (lf 10403045515) (lf 100617327796375) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 30238650327059) (lf 1745097) (lf 1085497268139327664) (lf 12482723875)) (node (lf 2080579601) (lf 62127843434513) (lf 3187075) (lf 126456722931776)) (node (lf 1053937981793255562) (lf 66526963769417) (lf 3244369) (lf 1053937981793255562))) (node (node (lf 43433863553039) (lf 106115288604825) (lf 8855486620552901755048) (lf 10201186328)) (node (lf 963870385950048390) (lf 126458200129735) (lf 68727597867093) (lf 16912769148)) (node (lf 1368227) (lf 16309199059) (lf 3326235) (lf 1876046)) (node (lf 1071953480082833550) (lf 14967005339) (lf 3539297) (lf 1071953480082833550)))) (node (node (node (lf 4764852231) (lf 132504104607889) (lf 1135028616360984732) (lf 3506545)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 1941613) (lf 126454307012636)) (node (lf 102814874558611) (lf 128656552321162) (lf 136905574121656) (lf 117659958689846)) (node (lf 100617059360903) (lf 16443416725) (lf 3309875) (lf 16912449632))) (node (node (lf 92919001391241) (lf 3825639475) (lf 1908965) (lf 3416479)) (node (lf 12013723795) (lf 106115490054320) (lf 16040911023) (lf 827422)) (node (lf 990878240020267148) (lf 14832738445) (lf 139104664527069) (lf 126456320278586)) (node (lf 15637881001) (lf 999917878962176150) (lf 3227973) (lf 138555109113976))) (node (node (lf 13624369291) (lf 100617260679318) (lf 66528037642343) (lf 128652524994576)) (node (lf 47832446984199) (lf 1876181) (lf 63228563054643) (lf 1335363)) (node (lf 6509813777) (lf 132505178579089) (lf 3293443) (lf 136352327729216)) (node (lf 7315267629) (lf 136903762043081) (lf 3359063) (lf 7315267629))) (node (node (lf 81604190059559036492267526) (lf 1116994424628641944) (lf 7315742819) (lf 126454038577176)) (node (lf 101715094462613) (lf 14027399367) (lf 136905641320661) (lf 11677491246)) (node (lf 827437) (lf 16309182611) (lf 3490079) (lf 14362083414)) (node (lf 62125695688749) (lf 122060556353690) (lf 3309923) (lf 62125695688749)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 1585320401323098192) (lf 3342709)) (node (lf 1812127763) (lf 139101174472891) (lf 139104396091627) (lf 136349911810076)) (node (lf 12550643867) (lf 7315497035) (lf 1024115) (lf 126456051843126)) (node (lf 6715398561535624495238) (lf 1540279456911474758) (lf 3473719) (lf 16242221170))) (node (node (lf 900812294115631238) (lf 7852171285) (lf 1612345848116297798) (lf 9663922192)) (node (lf 14161436819) (lf 106115490054320) (lf 1657386792527921200) (lf 16107044894)) (node (lf 2080595983) (lf 1504246261309063182) (lf 139104597410012) (lf 136351925076026)) (node (lf 32438747504683) (lf 53332287348821) (lf 3244363) (lf 32438747504683))) (node (node (lf 86321394720907) (lf 66524279136297) (lf 132506789404873) (lf 85772107743256)) (node (lf 100615582834823) (lf 56630151028807) (lf 133605898215603) (lf 786467)) (node (lf 6509797393) (lf 131955422757008) (lf 3482023) (lf 786499)) (node (lf 26941189316623) (lf 136903761928345) (lf 3539287) (lf 26941189316623))) (node (node (lf 79174434898054) (lf 4094124059) (lf 131407546245323) (lf 138548666662936)) (node (lf 119307280490633) (lf 14564335817) (lf 1135041812513980628) (lf 11677769774)) (node (lf 15302197410) (lf 6241820755) (lf 3309861) (lf 128657222615126)) (node (lf 62125695688721) (lf 1810525) (lf 3457383) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12723dcc3710765 0x80437a44318862 0x7f432447bb83fe 0xcf23ddc7bb0c86) (w 0xbfc16c47bd8696 0x1f0631c85fa8f7f 0x162a2b8c6390ae1 0x1f162fe87c38c4e)) (q (w 0x1f1e3c684570f29 0x16c23e4c6390b55 0x189c31245b18ac6 0x18423e6c5ad0f97) (w 0x11223e7c6250c4e 0xf6416c47d1884a 0x1f5631c85868fa7 0x188a3ebc4570a0d))) (q (q (w 0x189428547d98c72 0x1f0431146258aba 0x115c3eb843f0fb7 0x1f7e2af85fe8fbb) (w 0x1f242c347e1888a 0x1f263ec85988b0f 0x1efa3f1c1af08e5 0x18e430647e5864e)) (q (w 0x15e62b185788fcf 0x12742db86210c0d 0x71c0f8449d8596 0x1fa60c381e08c0f) (w 0x18323f5c4d90919 0x8a414847ed8faa 0x163430a85748fdf 0x1a9c0e386aa8fe3)))) (q (q (q (w 0x1fd607083b88fe7 0x5560ac81550ca1 0x1fde0b9822d001d 0x17ea3fcc25d0489) (w 0x127c26347fb8fce 0x1ffe151813a8ffb 0x1472400c6210b6d 0x13d4272480387b6)) (q (w 0x201e24f848c900b 0x20263ac829d0e81 0x202415182a10e51 0x202e15082929013) (w 0x17aa406c2690201 0x18542e4480f8bda 0x204e10982bc9023 0x163c2e5c5ed0b95))) (q (q (w 0x205e2ae859c902b 0x206608c811d001d 0x1e5a2d2c6370b49 0x206240dc7310542) (w 0x3a40ec11f0da2 0x1b54007481f8dde 0x2086370800e8dab 0xae2368c6d1001d)) (q (w 0x9bc0bf4823854e 0x1f4e1ea87d2904b 0x7942c6c55f0b19 0xa942a045af8b5e) (w 0x1662413c4390876 0x1f2412448298c72 0x20b62b085a09057 0x20be21c843b0a7d))))) (q (q (q (q (w 0x15cc418c6270bb1 0x20d631c85d69067 0x20b412548378c46 0x1b3400748398aee) (w 0x16462b185908d9b 0xe8c41dc8310b8d 0x103416c483d8682 0x210641a85e4907f)) (q (w 0x15da31ac6370c69 0x6bc0bf45618ac2 0x1d2412e87948aef 0x1bbc41248438e32) (w 0x5fa422c29f0f4a 0x1652377c7a50dde 0x15562be82250aaa 0x15f637782050e19))) (q (q (w 0x16563bd86dd02fd 0xa4236ec5b50595 0x1502423c17102e6 0x2094424c4390876) (w 0x9bc3778847908e 0x5e42ad85809097 0x160605c83f68ab7 0xa52426c4f50a31)) (q (w 0x10ec2bb484f8246 0x15de0b785190a3a 0x214621a843b09c5 0xeda429c29f0525) (w 0x71c0f5485586e6 0x216610682b690af 0x123a42dc4f509c5 0x18e42e2485d884a)))) (q (q (q (w 0x21862fe844290bf 0x2182431c4f50a29 0x1294265455d8aba 0x63c230845090c3) (w 0x1b843c5817e90cb 0x219e3ef85da8dc3 0x31a2cec7c30b39 0x171a3e1c3950262)) (q (w 0x6640f848698c4e 0x1b0411486aa90d7 0x21b6362851f0a46 0x1d12437c6c9001d) (w 0x3a41ec747107a 0x103c09b46d98db2 0x10d421d84e090e3 0x21d60e281ec90e7))) (q (q (w 0x11c20d1c16f0345 0x21de26584c90602 0x1cdc35d810f0d2d 0x10dc21d851690f3) (w 0x36c113825290f7 0xbfc18284cc90fb 0x184e2af861290ff 0x220637d83c50e15)) (q (w 0x220e21c83310955 0x24a3f6c7ed097d 0x682442c04b00a2 0x6dc18541a18356) (w 0x12a621c84a8910f 0x1532444c59d03cd 0x5e4000857b0c5e 0x22361e8850a9117)))))) (q (q (q (q (q (w 0x31a276c4ed0d85 0xc1c01f488f8722 0x13b627686c4807f 0x15362a7854d0001) (w 0x153e2b28599048d 0x159612487c90a19 0x1666378825d0de9 0x142a2b1c5630b4d)) (q (w 0x98444645a784c2 0x22460c38444911b 0x10a60ba84350851 0x12522afc55f0b3d) (w 0x1252449c05500ae 0x123a44ac05100a6 0x1f9c2e24897893e 0x2266275853e8fcf))) (q (q (w 0x1ab244dc49f0a7d 0x102441f489d84ba 0x78a44fc3f5107f 0xdcc1fe47ed8fda) (w 0x125c44c48a18242 0x22961f582949147 0x17fa453c12107ed 0xe241bc455f8abe)) (q (w 0x22ae10880929153 0x912456c207012d 0x115421f48af830e 0x16f631785bc9163) (w 0x1832459c29f0a85 0xdc41fe48b5906a 0x22e631385fc916f 0xb62415c82b0a11)))) (q (q (q (w 0x1f642e248bb871a 0x132c0da84708fb3 0xc1c16c48bd898e 0xcac18b48bf871e) (w 0x230e02b83169183 0x922462c59d03c1 0x11ba2afc4430abe 0x231e28a8519036e)) (q (w 0x94c464c1ab0345 0x198c00748cb84ae 0x12dc25a84268cc7 0x884111888a919b) (w 0x234629d8500919f 0x9da0bdc17b001d 0x9de15d82b90362 0x145a469c22904ad))) (q (q (w 0x8a414b48d588aa 0x23661c7853e91af 0x145246dc38507e9 0x10d421348dd88da) (w 0x237e17c82f0884f 0xfe2470c5ed0c2d 0x1fd2471c40d0622 0xe4c27047f58fa6)) (q (w 0x1462472c36f07ee 0xeda473c515036e 0x5e2474c3bb05f2 0xcdc04b45558aaa) (w 0x12cc42e48eb865e 0xcac24184a690bb 0xfda476c53f09c2 0x13a2477c3fd0652))))) (q (q (q (q (w 0x109427048f18452 0xfdc46183f491e7 0x23d626e84fc9187 0x173a47bc2130991) (w 0xd561aa82cb1002 0x17aa2e7c4a30919 0x8a4271480191c2 0x11641a884bc91c3)) (q (w 0x23e618a849486a3 0x177247dc4250a92 0x23f6123882d905a 0x102c47fc14d0d09) (w 0xfec37e86a71203 0x24161a584bc9207 0x1a9a483c0d50d4d 0x2064342490982a6))) (q (q (w 0x1bf435386c9029a 0x72c46b48199206 0x242e230844a9207 0x1c32486c2110579) (w 0xfec204890f8a46 0xa8c15c49118de6 0x242648486649227 0x206248ac1530cc9)) (q (w 0x121414b4819862a 0x244648887f709d2 0x48448bc5230de5 0x2ec27284f90e1a) (w 0x1b2440c800f1222 0x13a43fb89169223 0x120c27084f90e1a 0x95240cc8191222)))) (q (q (q (w 0xae2488c19104d2 0x4143324919853a 0x243e27c890e9237 0x244a47fc11f11fd) (w 0x199437a870d104a 0x4940a981590a46 0x24041fd88ff0de6 0xc38086c90d4e)) (q (w 0x49640c86fd000a 0x1384478890f0de5 0x101414e86849203 0x18cc28585350b32) (w 0xa642eb86390c46 0x8bc06a82950746 0xb8c44089010de2 0x1bec37e86f90d4e))) (q (q (w 0x1c2c386841907e2 0x13a427584f709f2 0x494241848709c2 0x1424b86c90e06) (w 0x65448545999032 0x13e4319c17f0956 0x1664169842509c2 0x1c0436485491032)) (q (w 0x206621084948b33 0x240625e87fb087d 0x1772485c4570696 0x72c3fb45dd8bda) (w 0x209641282bc921f 0x12f248ec2f30765 0x1c1c22b87d70f9e 0x16cc2d1491f8e06))))))) (q (q (q (q (q (q (w 0xecc01583b68b47 0x248648382468b67 0x247a23ec47d0a95 0x152a48fc7070696) (w 0x4962cc812508fe 0x16661d186150bb5 0x200625e8801083d 0x2472491c1b70579)) (q (w 0x264321491d8b66 0x226034808903e6 0x68a492c34b0981 0x68e12882530052) (w 0x11141de85990bfd 0x94c0c085770192 0x16660bf826b04a2 0x1bcc493c11f0d09))) (q (q (w 0x1bf4494c523029a 0x1154480492b8d4e 0x24a649486a6925b 0xcd4195892b07f5) (w 0x49416c84a30e1a 0x22d41cf41258e02 0x22d61a582e3097a 0xd02079c0f31235)) (q (w 0x18342e384c10112 0x175c2ec86390c4e 0x24b2044c34b073e 0x9d42fb851d0846) (w 0xb2c2dd817f0bc6 0xf0c1e383bf0cca 0xd2c1718089077a 0x1b2436386f70df2)))) (q (q (q (w 0x11d426887010dfe 0x1c0c0928363092e 0xce425083190e0e 0x1c041b782d90662) (w 0x1bf409283710df6 0x115c45a86f88baf 0x1c1c2eb870b1102 0xdbc37d82d90942)) (q (w 0x125c38086fd06e2 0x175e381812506c6 0xb2c2f8862f0b69 0x53409b86848b6b) (w 0x17c61b782d88bb3 0x2092313c457087d 0x1bd43218665042e 0x1b240ac815702a6))) (q (q (w 0x98c128462f8e02 0x17c625085f0904b 0x147248dc0b904a5 0x24ae232844b0356) (w 0x24be259842502fe 0x24c623281930895 0xefc2dbc5b70595 0x5fa499c6210786)) (q (w 0x22416d844908ca 0x12cc2128363092e 0x1b2438081250bae 0x24d41de892e926b) (w 0x1bf437c83310672 0xdc41b786fb05b2 0x175c09287010d92 0xb4178492f8e0e))))) (q (q (q (q (w 0x24de22489358896 0x1f8e22487e308a5 0xcc419c80890df1 0xdbc37d888105b2) (w 0x4941b1849706e2 0x24bc3f182db0e0e 0x1c042eb84250966 0x117428a40898dfa)) (q (w 0x1c042f880888baf 0x13d429f4089824a 0x3c06e8908824b 0x57433245f18d92) (w 0x1a1448e83db125f 0xb6418883f5081e 0x24e620c86fd0e02 0x1a9a49dc14d0d4d))) (q (q (w 0x24a4477493d91fe 0x24a637e870105b2 0x1c3449fc83f0249 0x22438089291283) (w 0x250e0d7846e9253 0x107a49dc93b0d09 0x80a420c3a31082 0x1834261815902ae)) (q (w 0x24042fd849b0c72 0x164c28e8455087e 0x5fc2f181a504ea 0xefc16586650b76) (w 0x21041de83c3078e 0x1c0437f86c90dee 0xfea101c7030e0e 0x80c1ff8405124e)))) (q (q (q (w 0xd2c06a85230de6 0x80e38182e30e0e 0x1bc448b82290b31 0x1a9c21082e30406) (w 0xc4437e848d0df2 0x1c0416c83190d92 0x1c0c04489390df6 0x2244a089290a92)) (q (w 0x16ec16542038e02 0x15fc21f85e305be 0x69c27081790842 0x130c27584ef09e2) (w 0x180430b87d70a1a 0x126c2f585ed0c56 0xd2c22b8801083e 0xffc18883f485bf))) (q (q (w 0x1be448e83bd05be 0x1bfc36386f70dfa 0x1c0416c83190e06 0x1016101870b0e0e) (w 0x164e275842109c1 0xb7a2ccc50109c1 0xffc37e86f91102 0x1bdc202831107ea)) (q (w 0xc6438186ff0d8e 0x1c2c383870105b2 0xffc44c44058406 0x1794311841f0fae) (w 0x1c34188889e8b77 0x101638082d9080a 0xf3c1e681d70939 0x18342dd84bd0986)))))) (q (q (q (q (q (w 0x1c3422b86ff0dee 0xf3c299841e879f 0x1f742fd86390bca 0xb8c1a5843f1216) (w 0x123437c88810842 0x106437d83110dfa 0x1c2c22b84050a92 0x22423a87070406)) (q (w 0x1c0416c83190e06 0xf3e1ab84ca8407 0xf441db80dd0cc9 0x11a40bf4405877a) (w 0x127638086c9098e 0x16ee1ab81570c85 0x12b437e86a7093a 0x17ae256854a893b))) (q (q (w 0x22f437e85bb0d4d 0xb6410184ad093a 0xfd2101c0890e02 0x12b424488c7071a) (w 0x16ee09183fc893b 0x152a2f6c4090249 0x13dc2708701093a 0xf7448a449d8406)) (q (w 0x245606a82469133 0x148c37982290de2 0x17fc30a859f043e 0x146422a8259087e) (w 0x1a9c17188990a2a 0x1c3437d86fd0df2 0x108424e85ed0832 0x22427b84e109ca)))) (q (q (q (w 0x22f224ec2030e06 0x1f643eb45ed895a 0x32407945ff8f7a 0x176c28583a304b2) (w 0x172431c86150c46 0x22f41a2833d0b8a 0xb8c2ff8707095a 0x1be448e86fb1102)) (q (w 0x22438083f5061a 0x13ac381849d0e16 0x80c1c98397071e 0x126440040f38dfa) (w 0x152c24483f48b93 0x3cc101838d09c2 0x22041a5841e8c2b 0x17941fa83ff0dfa))) (q (q (w 0xb8c21f85fb0c72 0x247438386fb08ae 0x1c0c25684890df2 0x1384210849d0e16) (w 0xe62079c61501e6 0x102429f45fb818a 0x152a44cc70d0c2b 0x189c38340f381e6)) (q (w 0xd2c2e448bd8e06 0x1f7216fc45705be 0xb8c16f890b0a66 0x1ef443485fc85bf) (w 0x22622e4c707117a 0x1b1c37b870705be 0x1c0c27084210dfe 0x18be31786a68bfb))))) (q (q (q (q (w 0x1be437e88810bfa 0x80c24e86fb0e16 0xc3424645fd8112 0xb8c16f85ff0842) (w 0x17fe317870685bf 0x1b1c37b86f905be 0x22042a487030dfe 0x13ac27c870d0dfa)) (q (w 0x1c2c07986fb0bfa 0x106424e80890406 0xa7414940f381e6 0xb7e1ff841e8407) (w 0x141a24ec2e30f79 0x1c2c49b888108aa 0x16cc05b800e8bfb 0x188c2fe8419076e))) (q (q (w 0x1be43de85c50c72 0xb6c383830d0d92 0x171602c87010fc6 0x106449b846102fd) (w 0x171436487010a96 0x13ac37e838f09ee 0x123442e84e909c2 0x3cc2598089084a)) (q (w 0x17f618882d88b8b 0x12cc24687010b8a 0x3ce04480f3084a 0x9422e2c837073d) (w 0x31a31cc2530052 0x5d421346c98162 0x8d60b98234884f 0x13f20cfc16f033d)))) (q (q (q (w 0x10ec27f44fd8876 0x10ae0ba842a89ff 0x732119c1730465 0x5c40e841cd82e2) (w 0x73e0b881ce83a3 0x8ba118c1730461 0x10ec280422f82e6 0x129e21c84a68a03)) (q (w 0x11ca237c43708dd 0x10e42554473886e 0x11c621b84708957 0x6823eec419116d) (w 0x10ec45f41a182de 0x22660ba88cc90d3 0x234245bc43b11e9 0x10bc22d48bf8726))) (q (q (w 0x10ce21984f2885f 0x70a187c2c3061d 0x5ac112416982d2 0x89616283688387) (w 0x108a1b3c2c506cd 0x37c488436982da 0x116e422884a8847 0x2279c0070c65)) (q (w 0x156400045578aae 0x15462a880008ab3 0x2aa000c5530001 0x15ec0bc40ab8ad6) (w 0x5e62bf81788aa7 0xb2a0edc58503b5 0x18dc05542cb8b72 0x154631885508157)))))))) (q (q (q (q (q (q (q (w 0x22b5c6210be5 0x18842db40018c42 0x15fe30585f48af7 0x15a2165c60b0595) (w 0x178c2b645698bc6 0x16162f185c08adb 0x155a2dbc5e30ba5 0x16a42b745578bc6)) (q (w 0x160e2d485828adf 0x3a2acc5a90ab1 0x5d4007416f82de 0x5c60b8800e82eb) (w 0x3a0b9c173001d 0x1a9400745a98dae 0x1706371800e8b73 0x3a2e9c6e9001d))) (q (q (w 0x1a0c00745e38dce 0x17d6375800e8be7 0x3a305c6e5001d 0x1c0bf400f8c82) (w 0x2e005817e800f 0xda2006c00d02fd 0x10aa0bfc42d058e 0x10d444c4369886a)) (q (w 0x10b61c488b68857 0x211a310c43b117d 0x10e42794631853e 0x18ce433843e89e7) (w 0x5ca2e2c5c50fad 0x73a31bc00b000e 0x73c14b464180aa 0x1a962ab85968d07)))) (q (q (q (w 0x1b5e271838909d1 0x17e2371c4af0a95 0x1c43746e58ab2 0x1512373c00b001a) (w 0x9c437346e9853e 0x1f9c19e46eb8e02 0x125c2464847897a 0x22661c485429097)) (q (w 0xe8245bc2a10a85 0x940b748bf819a 0x16cc05a886e919b 0x15c43748d1876e) (w 0x16cc1fa83f7016a 0x242e1b588f5876e 0x244634282a30271 0x141415e81f30985))) (q (q (w 0x1834311850d04b2 0xae248bc6230a0e 0x129c29f491d8532 0xc3408683f8924f) (w 0xd8c18683f49253 0x250613282b89273 0x7cc15d4945853a 0x252601383ba928f)) (q (w 0x14fa4a5c455098d 0xa8c4a0494d89fa 0x5640a986f50cca 0x1b9e38086e6929f) (w 0x1514209841505b1 0x56434286f50546 0x1b9a209c701029a 0x4224a8c2bd04de))))) (q (q (q (q (w 0xe3446c49538372 0x255615182ba91b3 0xaea4abc45f0891 0x190c34282a3042e) (w 0x5940b1815d0dea 0x5344a7868492b3 0xbec17b84c6929f 0x132c18084c892b7)) (q (w 0x257e2db85f692bb 0x16623e8c4b30fa1 0x10942464961884a 0x10ca4b2c4b312c7) (w 0x13824b3c50d0476 0x141a1b6c4f906da 0xc7419e496792ce 0x4c2ac43218642))) (q (q (w 0x25a61a0833d0086 0xe7c1d180a30449 0x190c10b895092d7 0x19940b0815f0dea) (w 0x25a42ea495192b2 0xe7c1d180a3044a 0x22422f87d08147 0x11844ad87d092db)) (q (w 0x13e418886e705b2 0x1c0424f853f12c6 0xbd4165496f895e 0x25ac1b185d101e6) (w 0x1c2437b86ff073e 0xb641b780f292d7 0xbac43749718e02 0x12f4299850692e7)))) (q (q (q (w 0x15ec2f084068a67 0x1284188848c880f 0x25341c7890a8bc3 0x242e20c849f1136) (w 0xd0419e8043061d 0x25de196809492eb 0x24223fec4ad0ff9 0x23d22f8c5f101c2)) (q (w 0x24ea47ac41906e2 0xc444b849798822 0x25b422f896312f7 0x254321497d8fa2) (w 0x21bc1a6804b00a2 0xbf417b82eb083e 0x125441880890bce 0xddc1f4839f12c6))) (q (q (w 0x190e16d842506c6 0x25fe3ee811d082d 0x1c044b082cf01e5 0x1f4418283b29303) (w 0x152a4c1c0f305ce 0xb3c4bf49858832 0xdc40798315059a 0x261e08e87dc92ff)) (q (w 0x152a4c4c93d07ed 0x1494382898b8966 0x48c18a83f8931b 0x26462f58704931f) (w 0xa7c4c9c6310571 0x265e0ac86f5132b 0x2666091831507f5 0x1c324b4c9690b85)))))) (q (q (q (q (q (w 0x149c379851f132e 0x54c33286a70e12 0x265c332499b8d4e 0x26224cbc6a702a6) (w 0x20d448383a106c6 0x72c4b949078bca 0x10944b184950112 0x25cc4b8499d8966)) (q (w 0x1bcc4ce8311062a 0x1c344c0852306ee 0x25be259897d12de 0x258c04482cd0955) (w 0x20dc28349738966 0x107c06a852f0742 0x67437889070d4e 0xbac3e8845308aa))) (q (q (w 0xc4418a897110de 0xddc379897307da 0x1c344c0852306c6 0x109444086fb0e16) (w 0x25bc383834b0966 0xbac22949079336 0x1094115886f033a 0x244437a496f8966)) (q (w 0x2ec0588159029a 0xfea488c42509d2 0x25bc47d831500aa 0x3cc2748911045e) (w 0x1a1247dc6a7084a 0x5640a686f50ffe 0xfbc24a81cd0096 0x262c35388fb07da)))) (q (q (q (w 0x241c4cb84b3084a 0x25b44b947ff9336 0x26041f4864312c6 0xffc25988810df6) (w 0x114c17d844a91f7 0x258c1f3854a920f 0x109425984e10a6e 0x1c1c1a588009223)) (q (w 0x1f444be849708aa 0x24441f4864312c6 0x12cc3ff83ff11f6 0x190e4cd88810df6) (w 0xc5c19582cd0825 0x23fc1fd44138d4e 0x1bcc290870d0826 0x190c35387050a52))) (q (q (w 0xa8406385d88827 0x134476829509f2 0x2409183fb00b2 0x1c04353862f0826) (w 0x1bcc290870d1336 0x104e32187050a52 0xcac29f84dd0d05 0xfe22ecc31707e6)) (q (w 0x148438685d9127a 0x1a0e38285290de6 0xa523ffc1590de9 0x1a9c3ff88ed853e) (w 0x1a0c09183f900b2 0x14a437985210e1a 0x266c20986430e0a 0x150c26e82928d07))))) (q (q (q (q (w 0x24463ff829f11f7 0x104c34183ef0d4e 0x1bcc290870d1336 0x25e432187050a52) (w 0x190c38285210e1a 0x1ff423586e68827 0x11ae1a2834b0e0e 0x20d43838457122d)) (q (w 0x1bd406a83a30c5e 0x11ac4a781590de2 0x1c3438280f30d4e 0xb8c37985230a52) (w 0x104c4c486438e06 0x1c2c37d88811336 0xb3c4a785008d07 0x23c4272842701e6))) (q (q (w 0x266c20986430452 0x1a9c38586fb1102 0x120c4a5843e91e3 0x3cc16785990842) (w 0x1c0438685210e0a 0x127c02c81ce922f 0x1ffc14f8545052a 0xcf43838345122e)) (q (w 0x23fc1fd830d093a 0xe8c2ed88110fbe 0x1a9c47886f101aa 0x1c2c32186830a92) (w 0x1c0c171899b1102 0x1f5a321c6fb0826 0x1f2c051839f0702 0x17942f3885f106a)))) (q (q (q (w 0x1a0e171834b083e 0x17fa3ffc11f0525 0x104c38183ff0d06 0x1c2c37d888109a2) (w 0x190c4cd86f70d8e 0x22c645887fc8c87 0xd2c22b85330d05 0x1bdc386862f0e0e)) (q (w 0x266c268870b0d8e 0x20d431185db0c26 0x22043218363073e 0x1bec209870305c6) (w 0x25c4235833c8a67 0xb8c1fc88e3061a 0x127c3f5889a88d7 0x16144ba462f895a))) (q (q (w 0x1a0c0bf83210bee 0x18bc38388bd0696 0x1bdc382846b07e6 0x1f7c40884d10d8e) (w 0xb8c1b1839f0bb6 0x254434243218e06 0x176402c82950542 0xfe4186849d0e0e)) (q (w 0x1bcc49e85db1022 0xe7c19084750a52 0xc8638182e306c6 0x115c210884b0979) (w 0x18bc38388bd0696 0x2444379446b8e06 0x1a9c23587050a52 0xc842a483ed07de))))))) (q (q (q (q (q (q (w 0x1f7c4cd870b0a66 0xd8c1cf85db0c26 0x1c0c17188810c86 0x2642190c6fb0826) (w 0x1c1c4bc870d0a42 0xc841ff83e50d06 0x134420987030c86 0x1c2c36386f71336)) (q (w 0x2622190c8810df6 0xa8449d44138832 0x125c48f84eb0a86 0xdac4c6870b129a) (w 0x149c379890b0826 0x1c3429287050832 0x11ae19087090a3e 0xa5a299c2ed0771))) (q (q (w 0xba41dc45d98466 0x1c3438084a305b2 0x263c43783bd0a3e 0x1c1420c85270de6) (w 0x3844a687090a4a 0x104c1b9836b10de 0x263c23583d10cca 0x149438686f30e0a)) (q (w 0x1c2c384851f0a4e 0xeea209c3210832 0x3cc17c846b8be2 0x26222f8c5290e0a) (w 0x17c4379841906e2 0x23d41fb83f500ae 0xc8420c841306e2 0x104e4ad83b280af)))) (q (q (q (w 0x187c21882c912cd 0x69c11d855b0c12 0x130c3eb850d03ae 0x17a42f386130f96) (w 0x69e22b841f1002 0x148c11dc9790e19 0xbfc18287fc8bd3 0x1c2428f823a8be3)) (q (w 0x1fdc14b423b80ae 0xc14263461f85d2 0x120c30f83b305fe 0x105c08f87dd0916) (w 0x25fc16682cf0b32 0x148438280f3095a 0xdc420c87010e1a 0x127c2f884128c87))) (q (q (w 0x25643324413895a 0xa52341c3b307b2 0x14ec09187dd00b2 0x109c27484e10fee) (w 0xdc420982e905ce 0x190c41f86830832 0x190e1b884190e02 0xc342e482db08d5)) (q (w 0x105c210811f0fba 0x25fc16682cf0b32 0x148438280f31306 0x106438587010e1a) (w 0xf64497446b86e2 0x11dc2e446838766 0x1bfc0d3880108f2 0x1c0c22b834b0d8e))))) (q (q (q (q (w 0x11dc38241a78e0e 0xc3418a85c9108e 0x101443781230fba 0xb9c3818457034e) (w 0x1a1434182db05d2 0x11ac295883f0822 0xdc432187070696 0x17a4379823b09a2)) (q (w 0x1c0420c805707fe 0xa5202bc3210e16 0x8ee0e581a78236 0xde2060c0c30181) (w 0x1c0a190c3f9017a 0x12ac24644058fa2 0xd2424c84bc88d7 0x11e6114825088ef))) (q (q (w 0xb6202bc0570df9 0x12aa205c40f0816 0x17a624685c9866a 0x25d42dec5bd0db9) (w 0xf0c171831d0c87 0xe0e1c1834b093a 0x67a341c7e70981 0x1b762258449005a)) (q (w 0xf4e1eb83d305b1 0x1254385c0550399 0x10041df841e8fd7 0x112417c893690df) (w 0xf7c1ee82d89103 0x23c613982bc917b 0x1efe1c6832f0f7d 0xfd247fc1b10dcd)))) (q (q (q (w 0x9d437343218642 0x262a488c51d1217 0x128c16c49178832 0x1472497c545123f) (w 0x4641fb493b84e6 0x252e1518544927b 0x1bd22e7c3110b9d 0x9d4375866502ca)) (q (w 0x1bd440482b88dd7 0x1bac0a681590d0a 0x1a1602b86e70dfa 0x128c2a2828d0925) (w 0x8ca146c31111c6 0x253614882950176 0x1c2428f85270d09 0x1bae37586e68d0b))) (q (q (w 0xa32342c6850d4d 0x10a2146c5cf0a92 0x15642e147098966 0x25461138256929f) (w 0x11944acc26b0a39 0x13240d8851c92cf 0x25b624f84ad08d2 0x9d44b7c0370211)) (q (w 0x199406686f092f3 0x3ca4bec26b04ea 0x12cc17c88810752 0xeca1d4c7d1084a) (w 0x1b7217dc0f305f6 0x106417d49819256 0x25ec4b942fb86e2 0xddc274497b88c6)))))) (q (q (q (q (q (w 0x1c04044893e9307 0xcd419583f49313 0x26462068124931b 0x67606f819d04a9) (w 0xdc420c898d07a5 0x265e23286e6931b 0x1c124cdc32f05b1 0xf5c079899d8a42)) (q (w 0x267e342805706e2 0x1614383834b12e9 0x5fc24685f7095a 0x20443ef843f0842) (w 0x1c0c171839f0bb6 0xd8c18c831112ca 0x11d4079808912e2 0x1154182899d09a2))) (q (q (w 0x1bec34283bd0dfa 0xf7c4844585933e 0xd442de490981e6 0x21bc18e853112ea) (w 0x184c2f3849d083e 0xe7c2ed88311022 0x1bfc1a5890906c6 0x11d41de86fd0dee)) (q (w 0x16141d4870305c6 0x267c37d868500ae 0x28a1d4c6fd0bfe 0xea44ce458590de) (w 0x1bac28b43a98e1a 0x1bf44c483050b7b 0x1a141d4805709ea 0xf4c4c689908dd7)))) (q (q (q (w 0x8a449086f09213 0x1b9a378c259043e 0x265c2de492192fa 0x1a141d484f50dfa) (w 0x1ef438345bd80ae 0xb6423d8125094a 0x1154182843f107e 0x14a437986f10a2e)) (q (w 0x176c2d188110fbe 0xd8c1c2839f0bbe 0x109c17184e109c6 0x242437d85bd0e06) (w 0xea427a86eb0e0a 0x15c3428701077a 0xb8c20243a98dfa 0xd944b4440585b6))) (q (q (w 0x20d44b58975073e 0x20042f2849910be 0x1b1c37b841f1082 0x1da23dc34b0e0a) (w 0x15a400a816702b2 0x5fc3e085f70886 0x126423b89010c1a 0x12741a080430c86)) (q (w 0xf0c1a586f70dfe 0x56171847b077e 0x10fc23b85b502fd 0x171c42f88b90c1a) (w 0x13ac48e853480ef 0x183c13986350a32 0x5424c84770dea 0xf1c33280770c86))))) (q (q (q (q (w 0xb8c23d83c3077e 0x12ec1a5897b0e06 0x1c3426886f70dfe 0x1c1417d86fb08aa) (w 0x1de23486e6802b 0x20d440783830b09 0x12f4306861710be 0x54381853105c6)) (q (w 0x1dc383897b0696 0x1bfc22a82fb0df6 0x1c1426886c70dee 0x187a00ac70d0a42) (w 0x1fdc3ee84e90916 0x16cc07983b311a2 0x23d41b8841912fe 0xd944a7830e80ef))) (q (q (w 0xe7c02180130592 0x20d43de83410146 0x107c42085e510be 0x244433240438696) (w 0x13442028043078e 0x1dc37d86f70d8e 0x148438285230de6 0xea437e80150e1a)) (q (w 0x2102079c0570d0a 0x23fc26642c99242 0x242c33242fb895a 0xbec1a282c9078e) (w 0x101407987070a3a 0x148438280770df6 0x5438685230de6 0x15c34286fd0752)))) (q (q (q (w 0xd444b9870280ef 0x184c3de8643061a 0x1c1437b86ff1022 0x25aa079c34b0976) (w 0x134407985db0836 0x101420184010a62 0x1dc1ff88f50df6 0x5438685210e0a)) (q (w 0x1a1402b86fd0752 0x1b9a00ac6fd0bfe 0x1a141d484f511ce 0x68a00ac057002a) (w 0x6d423740578452 0x3ce25082d880ef 0xb2616784fb118d 0xb6217dc38905b1))) (q (q (w 0xf1c45f435189f6 0x1474136898086cb 0xea620583f88707 0x127c2f888d907c1) (w 0x101621685468767 0x138220dc1231205 0xdbc270447789ee 0x17c446c82d888f7)) (q (w 0xb4c1f044bb893e 0xc141f04535859a 0x15a623088f68a8f 0x24f22c2c22d052d) (w 0x9d428e45b586ee 0xb4c25345bd88ca 0x8f611e85088bff 0xa4a307c4570985))))))))) (q (q (q (q (q (q (q (q (w 0x5437c461f8fee 0xb6419a84c6802b 0x19961c784fe8c6b 0x192342c30d0939) (w 0x10943f14065865a 0x1b1e4218508865b 0x1bae01480b902dd 0x1aa2378c1c50529)) (q (w 0x71c14b46f382b2 0x1bfe02a81708dfb 0x1c3a380c4250929 0x148439047038a46) (w 0x44408985588e0b 0x1c361ab88608e0f 0x1c74006800b0d99 0x1f8e08f82948e43))) (q (q (w 0x1382390c0070e41 0x7ba430c38f070a 0x109443048bf80fa 0x23660e881f091a3) (w 0x23d61fc80bd07e9 0xfda47bc18f0895 0x1c7439048ff870a 0x1aa40a987188e43)) (q (w 0x242e13782bc9203 0x8b414949118422 0x14343ed8442923b 0x24863e587d68fb7) (w 0x107c40085e70a5a 0x12ac4b145e788ae 0x220418282d89003 0x24f621284b311a2)))) (q (q (q (w 0xa424a7c18f03d5 0x1c824b1c2950176 0x148c219496984de 0x8e42cb861d0386) (w 0xcf418f84bc8473 0x183430085cb0692 0x8a43c9431f8f82 0xd26291851f0e62)) (q (w 0x231a30ec15f0d01 0xc9c1ae496b89fe 0xb641c683f692e3 0x25ee127829692e7) (w 0x266a4bec0b702e5 0x25fe1fe83f9070e 0xbca4c0c22f09d1 0xeec1db82f385f2))) (q (q (w 0x26361b884e89313 0x25ca4c8c3711301 0x66412a497391de 0x5c40b781f0932f) (w 0x114c0d7819e9337 0x73424a44498892 0x267e43d87a0933b 0x9124d0c58703c1)) (q (w 0x26724d1c5ab1052 0x14ec27f49a5895a 0xedc01382f2934f 0xcd424942f38776) (w 0x114a4d4c31107f2 0x25ca4d5c025004e 0xb9e1dd83b705ce 0xfe24d6c41107f1))))) (q (q (q (q (w 0x26be2dd8379070e 0x222e0df81c11115 0x3ca4d8c1870f19 0x13d447040f390fe) (w 0xfa414484929367 0x22921f4c53f0a82 0x15241fc453d8a7a 0xfb42a548a5892a)) (q (w 0xa2c452447f88fe 0x150a29ec53d0a86 0x1204144854b07ca 0x8bc1f4847f0a7a) (w 0x13d427184e1017e 0x145421b863687d3 0xcac24a447f91ce 0x7f43f64481891e))) (q (q (w 0x1d1445a874e8a7b 0x1fb629e87470e92 0x1e4434d814d0d7d 0x1bc03a863e914b) (w 0x1ac4035864c936b 0x22943f689b7936a 0x20401780f9026a 0x2241f182ef013a)) (q (w 0x12341d384970672 0x11541de83630a96 0x250c270886105b2 0x11bc0da81b9086e) (w 0x23ac1fc4089860a 0xd02177c069136e 0xcdc04e47ed85c6 0x11bc0dc81b507f2)))) (q (q (q (w 0x10dc430830505b2 0xd4c1a5864c866f 0xd3c26143538986 0xd4c3b686510c9b) (w 0x1eec0f187d50c1a 0x541778455066e 0xb6423781b9036a 0xcde21b8861060a)) (q (w 0x92c06a87dd0f01 0x61c0f3858b102e 0xcdc39186bf0f4e 0x138c10f801505de) (w 0x6e421b886105b2 0x1524182846f036a 0xa2415b83110112 0x71c0e5828f121e))) (q (q (w 0x218416c8513037a 0x11bc11781b5086e 0x138c27080bf060a 0xbbe4d887188113) (w 0xb6424085491351 0xcde21b8861060a 0x19221a9c0d50741 0x1eee3a486ad02ae)) (q (w 0x1aec35888b50d69 0x22943dd81550d66 0x124c24b8339013a 0xd8c1888371023e) (w 0xadc0dc8455077a 0x2fc11783370516 0x144c23781b509c6 0x218418282d90112)))))) (q (q (q (q (q (w 0x18da044c43709c2 0xb3416a83e304ea 0x1d340ac86b8866f 0xb6413988b58f16) (w 0x23ae05f833707c6 0xd0c03480ed005d 0xb8c1cf85db1022 0x1d4359402f877a)) (q (w 0x9142cf8811067e 0x1e043bb81870696 0x96401787170df6 0x33447e8364805f) (w 0x1e3438f867701db 0x20b41b248fd8efa 0x1dac3378187048a 0xbc3b686f90e2a))) (q (q (w 0x5cc25a81a111fa 0xc341f683150a96 0x2fc12c8363043e 0x1db4076866e805f) (w 0x52076c7150ed6 0x100c32141a1915e 0x1c9c1a5804310de 0x1c4c38d87230e32)) (q (w 0x20442f281a10d96 0x177c2ed88350b46 0x6861de82e3073e 0x19c43bb81530d65) (w 0x12d447e80ed0342 0xf7c183802f08d6 0xcdc47582f505f2 0xfa4268847506e2)))) (q (q (q (w 0x9644308363043e 0x138405f80890a2e 0x148c3cb402f89c6 0x119431b40898e62) (w 0xfb44b288810872 0x2fc4c584b3074e 0xd6a076c4e309c2 0x15241f6848d0662)) (q (w 0x8ba0d0c2ff09c2 0xcc44bf8493051e 0x23ac1ad887b0622 0x13841b882ff017e) (w 0xbc0d0886109c6 0x6c428b402f81da 0x18dc16c846d10fe 0x17841f6848d0872))) (q (q (w 0x218401785eb095a 0xbe27184e1017e 0x3b604e81550f75 0x138405f802f08fd) (w 0xdc4270402f89c6 0xcde1a5833e8343 0x12fc1a581fd0e89 0x5843404365897a)) (q (w 0x1204255848e874f 0x15762ae85c688ff 0x1ab2365c2e3093a 0x1ef237cc74500ea) (w 0x123c18684970d06 0x1d52341c34b092a 0x174a38dc65b0416 0x22be3cf800b000e))))) (q (q (q (q (w 0x1b42475c205000d 0x23f639a800b000e 0x1c0b8816f03d5 0x1ae400549b18016) (w 0x26ee35c80069373 0x26e64dd89b90b71 0x7b40f5804f1199 0x23f600688fc919b)) (q (w 0x26c24b1c9631199 0x258c14a49b1801a 0x233609088cc92c7 0x26e635c800d1371) (w 0x15142a0839309f9 0x2c00686d49377 0x14024dec74d000e 0x7aa280c4e30dae))) (q (q (w 0xcc425449bf8962 0xbc2254c4c9099a 0x109422949c1920e 0x1d3c17187469387) (w 0x271e212844a938b 0x27260d881ab03d5 0x40a4e5c2db08a5 0x127c26449cd806a)) (q (w 0xff44778316939f 0x274e138800693a3 0x11424eac1b70895 0x13d42a049d78966) (w 0x276e171871493b3 0x24c04d833300cd 0x277e19a84a693bb 0x181a4f0c1ab03dd)))) (q (q (q (w 0xf1c4204607896a 0x279613882bc93c7 0x277e2a089df0a85 0x22fa4f3c29f0575) (w 0x5c44dc88bf831a 0x1ec0b749e9838a 0x27a40f681eb00fa 0x1f403d85b893d3)) (q (w 0x268e4d182b093d7 0xcc418084c506b5 0x8c01481ee898b 0x9444be854913db) (w 0x8244dc49ef84aa 0x27ce41f854493e3 0x145c28c83051285 0xb3c4a1851c93eb))) (q (q (w 0x250e4fa84ff071e 0x27d618a811d07f1 0xd7e1af82cd06c1 0x7421b0c5250d79) (w 0x12fa4fbc1ef00a2 0x26e24fcc1fd08ae 0x136c21449fb842a 0xe7c41d833c93fb)) (q (w 0x27fe15087e29077 0xafa500c29f056d 0x1af215fc1ab0352 0x12bc2384a038a52) (w 0x1b02238c4cb099e 0x281e27a8a058a4a 0x25b64b688e70d7a 0x1ab4504c1650cc1))))))) (q (q (q (q (q (q (w 0x283613882751417 0x281c28b4a0f8d6a 0x1efc3fe86bd141e 0x281e23486b912da) (w 0x145a507c2711401 0xd82506c469141a 0xe9a508c6c1093e 0x28442a28a138542)) (q (w 0x281e5038a0d09ea 0x281c35682131401 0x281e35a8a0d0a22 0x25b21b0c3610d81) (w 0x1b02503c9b9140e 0x20fc2a14a0d8a4e 0x25b64b689b89423 0x20fc287889b1405))) (q (q (w 0x281c35586b908ce 0x1ff45014a1592da 0x59c35a4a178d56 0x84c31f86ad02cf) (w 0x9c428b4a1993f6 0x1ad427d81650d5a 0x129445e82d90cc2 0xbfc35c8a190992)) (q (w 0x12b45014a17942e 0x281c35589b9142e 0x177a4b6ca1512da 0xd6416c4a038b22) (w 0x285608f83f6940f 0x285e18282f90fa1 0x63c11780091339 0x13a448789b90326)))) (q (q (q (w 0x112a50cc4250966 0x244d24a1b88ca 0x112c0c9818f045e 0x200448789b908c2) (w 0x200621284b3092a 0xbc4173c41905cd 0x7340c78907134b 0x109425986b91372)) (q (w 0x2fc05d80b700b2 0x21b41174a1d800a 0xb641b784e109f2 0x28742dc82eb0622) (w 0x287602c84250d72 0xadc35a81071415 0x24f41b784e1072e 0x109435c831105b2))) (q (q (w 0x26e449b81b7036a 0xbb417580210056 0x12cc50e82890fee 0x16e250ec059084a) (w 0x16e21bac2ed06ea 0x1b5c2fe82eb06ee 0x1ae402c8a1d09d2 0xc542dc45fd884a)) (q (w 0x79250fc377143b 0x7f43414a21902a 0x1a9c15b86b50d5a 0x26e40d581a9031e) (w 0x166424f85390d7e 0xbac4838a1f09c2 0x1ac416d86b9059e 0x109425985fd091e))))) (q (q (q (q (w 0x2ec05b89a48d07 0x13cc2dc49a5800a 0xdbc27084f9134a 0xb6436b848f062a) (w 0x12cc2fe84810d06 0x20022fec4250d72 0x109416986d706da 0xdb448f859886db)) (q (w 0x109435c82ed06ea 0x13ca1b6c5fd12ca 0xb4c1b784e109f2 0xf041e4857a8d07) (w 0x20d44ba839f0b7e 0xd3c25e860d10be 0x6d41b180970c7e 0x128c35f84730b32))) (q (q (w 0xc642f083390662 0x26ac010868305b2 0x1acc49b82f108aa 0x11d435b86af0d72) (w 0x125c36186b105b6 0x109425985fd12ca 0x1f7402a836c8793 0x12cc2fe84950792)) (q (w 0x7cc04b436d884a 0xf260f381e1136e 0x26d41a0834d0d69 0x1b1204bc0970c7e) (w 0x6a44dc46838a46 0xf242c785cb012e 0x22540e4804b0d4e 0x12540de86b105b6)))) (q (q (q (w 0x60417e82f70bfa 0x1094259836d120e 0x2ec29b83fa9003 0xddc27084e90b32) (w 0xb3c17588010b72 0x1ae42fe896506da 0x24ac4dc436d884a 0x1094259853785f2)) (q (w 0x11944dc45fd86da 0xdd42fe8801926e 0x17f61b684250966 0x1194225802d1431) (w 0xdb421284b31372 0x1ae416c84810622 0x10941b684f70966 0x1fdc29186aa923f))) (q (q (w 0x17f4274891f05d6 0x20022fec6c5084a 0xdd405f85b905d6 0x12cc2fe84e109c6) (w 0x26e2175c36d084a 0x12cc1f483759262 0xdd41b645fd884a 0xb621bac4250966)) (q (w 0x8bc48784810a6e 0x109425986b909ee 0x17f417580090006 0xdd4017837506da) (w 0xf221bac36d084a 0x6a40d68097102a 0x12c4dc88830d4e 0x60435881bd0392)))))) (q (q (q (q (q (w 0x12cc50f84948097 0xdb42fe82eb0006 0x25e212837509d2 0x259444a82db0095) (w 0x26e4232844b00b2 0xdb42fe82eb012e 0x24aa025c4b3084a 0x12c25082d910fe)) (q (w 0x26e4232844b0352 0x1b5c04b805912ca 0xdb42fe82eb06ea 0x12e21284b30d72) (w 0x12cc22981af1371 0x12e02587d1084a 0x1b0a04bc6830d55 0xbae1de83c50a3a))) (q (q (w 0x8141b6c2630579 0x14602881ea86eb 0x95412880b70469 0x14de25a854a8793) (w 0x26e2028c05103dd 0x12c36045fd8426 0x3ca40ac6bb1003 0x14742548517071e)) (q (w 0x6d40d781ee81e7 0x2c006860a8953 0x243e138879b13a6 0x10d4213818f1361) (w 0x10dc1f18514923f 0x24c6168843b05ae 0x13024d2c4b70a95 0x1794306841f0a62)))) (q (q (q (w 0x14c420f49b590be 0x5a42c185c28a63 0x78c2918047061e 0x126c29885ef0b22) (w 0x5a224cc4c10932 0x170c2bd858302ee 0x11c201830f0b7e 0x78c291886f083e)) (q (w 0x186430b8591101e 0xd0416182dd0932 0x11e1a589b5067e 0x18fa0b4c2731231) (w 0x12420aac15502ce 0x1c820b3c4a10622 0x55c38c41778422 0xe4c4d344038d52))) (q (q (w 0x19602680648933 0x178224dc4190f71 0x9944b44531895a 0x160e0aa87ba8af7) (w 0x18522b4c4af0ad1 0x12bc43245e189f2 0x185600686368bdf 0x253a11cc4d50471)) (q (w 0x12b44e74619896e 0x166643985988c6f 0x20a164c2d70591 0xa32040c0810006) (w 0x12cc1964083881a 0x1e5c0a686a0851b 0x1ee639a88fc865b 0x21aa3ddc0231291))))) (q (q (q (q (w 0x7440f44865896e 0x1f44212893490d7 0x24d64fb81ea91fb 0x1e1a4a4c2e30885) (w 0x10e4264494f8a46 0xb8c3d44969886e 0x8c12a49a78eea 0x273e17186b0936b)) (q (w 0x274e225890708e5 0x1eda50cc34b0d61 0x73250fc7a908ae 0x123c2468a2380b2) (w 0x21745118964944b 0x289e15985409447 0x1db2514c1a90791 0x1b0a515c651069e))) (q (q (w 0x266a516c6bb08ae 0x23ac005899b801a 0x342fa4a2f840a 0x17d63d080070016) (w 0x150a4e0c9c108a5 0xb8c3964a318822 0xeb61d683e29467 0x1322320c6410525)) (q (w 0x8a42804485890a 0x14040c98426946b 0x28e63df83f6946f 0x15e02b81a908f1) (w 0x1c005800d02e9 0x340b74a3b886a 0x28fe1c484fe947b 0x9c415bc205056d)))) (q (q (q (w 0x25ae1c9896a9483 0x258e0e384b512c5 0x16ca3f1c29d0fc5 0x47c1fc4a4386e2) (w 0xaf410889b8948b 0x29262ee83a4948f 0x1ab40af8a470c7d 0x1f40f8415f82c2)) (q (w 0x124438484929497 0x293610886148e13 0x94a527c02b04a9 0x294611484790052) (w 0xedc1dd82f91175 0x295619583f894a7 0x277c4dd85ff09f9 0x26d601289b48bff))) (q (q (w 0x13fa52bc05307f1 0x12d424a44ff8452 0x181c25a889494b3 0x2976072825294b7) (w 0x185252fc19904a1 0x298612982550326 0xaf2531c1931381 0x148435e4a658352)) (q (w 0x29a628f86c094cf 0x5740af826f0cc1 0x57e4dc829d0d02 0x1ad2051c2e30145) (w 0x12c35e415f82be 0x29ae28f85210d82 0x29b628b86650a39 0xac2537c41905e1)))))))) (q (q (q (q (q (q (q (w 0x3433145af8b5e 0x19d400386750016 0x2c003860a8cc7 0x95233ac79b001a) (w 0xac2538c2690316 0x5c22c3c1e30b0e 0x1402539c00d000e 0x99c1318a759476)) (q (w 0x2c00386d894ef 0x1c5253cc76f001a 0x79238ac771030e 0x149c3dc47718f8a) (w 0x216c457829f0f8b 0x267c0068a3b0c2a 0xd7253dc2b90a06 0x10e44b484c7042e))) (q (q (w 0xb5616882d5086e 0x27921aec4f50a2d 0xb6253dca7b0426 0x12bc36e4a7d86ae) (w 0x2a0614f829094ff 0x19d40b885290f72 0x2c30a800d000e 0x29ec1388439093e)) (q (w 0x243c25688969507 0x2a1642d88af0a4a 0x9c451d817302e2 0x7345424a8794f6) (w 0x28ec1338279045e 0x2a160ee8a7b04e2 0x1cd4544c29f0a81 0x2a1c003843b150a)))) (q (q (q (w 0x2a165418a7b04e2 0x14944878a270c6d 0x2a24117885b115e 0x2a14005843b086e) (w 0x9c451d82671506 0x6843cf490f94f6 0xacc31b86750a4a 0x145416b83e31476)) (q (w 0x10ec13982d1086e 0x29ec138890f001a 0x243c006843b0a82 0x150653d82711506) (w 0x243e25889691361 0x9c42a086e7041a 0x149439c454194f6 0x61c2af46e78a4e))) (q (q (w 0x53c0a986508abf 0x289e005800e829f 0x170253dc8170b8d 0x1e64005800d000e) (w 0x2a0e00688ae8f33 0xdc44778a5307ed 0xbfc24d4a858832 0x1d41a14a8785ee)) (q (w 0x922546c2e31517 0x52c35a4a8f81aa 0x2a4e0d486e09523 0x2a5629083150f1d) (w 0x160a4d0c9a10561 0x1d43b64a97840e 0xc3440c4a998d6a 0x2a6e1718a8d088a))))) (q (q (q (q (w 0x168c0f282af0491 0x1d454685cd0b22 0x92a54ec18701aa 0x12aa04fc09f0446) (w 0x99c1284a9f8672 0x37407081709543 0x1e5c28f87929547 0x2a9e2d18a8e954b)) (q (w 0x2aa621d84370a29 0x862555c1b10431 0x26604c80950366 0x1c2a556c20b0575) (w 0x12342498083096a 0x2abe482876a8107 0x1d1c3bb81590d65 0x14343e682b09563))) (q (q (w 0x2ace0e389fe8f9b 0x2ad612f825b0ab5 0x213a55bc0750ed5 0xddc4534ab98396) (w 0x2af60e481ec9577 0x241c22989ab05e1 0x21d603d8874957f 0x29fa560c1570d65)) (q (w 0x44c2a64a7f8352 0x117622e85169587 0x109450dc18f1435 0x9bc2ca4ac5896a) (w 0x12c42a54ac7857a 0x27de4fb86189593 0x19c456382050b29 0x34c2a64ac782a6)))) (q (q (q (w 0x127c294877e8a9b 0x30c0774acb8a8a 0x2b3e0618138959b 0x2ac2568c4f50a85) (w 0x2b1e3598777158e 0x21341ae8305107d 0x253e4a7872e95a7 0x132c43f833505b1)) (q (w 0x97c0c1824490ff 0x2b0e0888ac28307 0x11022a6c0cf0a99 0x128c49f4ad582fe) (w 0x11ea56bc3df117a 0x60448382d909f2 0x2b6621283e888f7 0x233c56dc0710ed5))) (q (q (w 0x231646287f895bb 0x1aca0a1c1430d65 0x12fc3c04adf8a9a 0x25742f08a7c897f) (w 0x193c24f84ad0996 0x1dec0fb81f50f02 0x12b443b41f583e6 0x6940fc8781093e)) (q (w 0x7cc0fa8adb119e 0x1d740f381e10026 0x10f436d877b0ef2 0x84c31b41f7830e) (w 0x29f622a84570f02 0x110c0bf80190dc9 0x29f42ca46e58882 0x15fc30d843294fb)))))) (q (q (q (q (q (w 0x1424286817f079a 0x1f2c45c84338882 0x61c0fb82488aff 0x1f7c311843283ef) (w 0x162c0fb859f1052 0x1dfc3c2852b0afe 0x7de11081870f06 0x233c039c0730d65)) (q (w 0x79c0f08adb03ea 0x97c36d87790eba 0xb943b5457f8f0a 0x2b6c0a286b285cb) (w 0x5fc2fb82e50aae 0x22e42b084410886 0x1d742bf858b0b1e 0xa0c11181870db6))) (q (q (w 0x29f414081f70486 0x14a4293877f0f06 0x1bec4a787771562 0x1c5c3c2872f158e) (w 0x5c38386b283ef 0x1b6c3ae828703ce 0x88e06786b2802f 0x61c36d875d0dca)) (q (w 0x15fe56386fb0e2e 0x15fc17280ab0aad 0xd9c00b81c1050a 0x8fc2fb85f90b6e) (w 0x1434219817f079a 0x188c22084430a12 0x20a42c687df0b4a 0x1d74122859f0b36)))) (q (q (q (w 0x61c3bb852b0db6 0x29f456386fb0e2e 0x1cbc294877f0a4e 0x7dc4a78ab10f0a) (w 0x92c0a18286802f 0x110430185a30ac6 0x7d455a85f902fe 0x1b6c3bc81e703c2)) (q (w 0x2ae0c387830efe 0x17dc089856d01b1 0x27c00c817f0dca 0xa1c12584410886) (w 0x162c2d288171172 0x1b6c3ae80ab0b12 0x79200cc261030e 0x2b7c125409f83e6))) (q (q (w 0x5fc22086030b46 0x6fc55a85530bf2 0x96c12f80190382 0x61c53e81f7002e) (w 0x1c5c36d87790eba 0x2ac44a78ac70df6 0x149c294877f0f0a 0x117c3c040178e5e)) (q (w 0x1bec0d281f90dba 0x2b6c00988ce8033 0x1b6c3bc875d0492 0xbdc04d864e8157) (w 0x10bc3e881ff05fa 0x20a4311850908aa 0x642ad86050156 0x78403481f303ea))))) (q (q (q (q (w 0x1bec36d877903ce 0x8843be84250966 0x42200cc2f50e2e 0x1f4436e82fd04de) (w 0x92422a86710192 0x1f2c40b8509111a 0x285c38b80190b16 0x109425985cf05b2)) (q (w 0x1bea00cc77d0ef6 0x7840fa8add00e6 0x1b6c3bc875d03ce 0x2b1c37d87170e5e) (w 0x2adc0a24073929e 0x90c039858f0ac2 0x1b5c275801904be 0x87c141828109c6))) (q (q (w 0x253c56386fb0e2e 0x1df435984250eee 0x149c3c185290efe 0x1bea00ccab10e5e) (w 0x96c2a94073956e 0x168c0a282450a9a 0x7e419b85cd0af2 0x225c18687810ed6)) (q (w 0x6f40e082850e02 0x1d740f281e703ea 0x12cc3bb86db0ef2 0x1e0c294877f084a) (w 0x1740ed40ab8a4e 0x7d42a2813b092e 0x1a442a982a30822 0xa1c086810f1586)))) (q (q (q (w 0x222c36d87790eba 0x92c12d80d3019e 0x169440b8183048a 0x2ac2c4858b0faa) (w 0x1b6c3bc875d0032 0x1e144a786fb0e2e 0x1df455886b300e6 0x1dfc2938783002e)) (q (w 0x11ec563872f0a52 0x1df425984250b9e 0x149c3bf8783002e 0x253c397877b0a52) (w 0x661388594802f 0x1f0424b860d155d 0x11541828441127e 0x61c00c884d06ba))) (q (q (w 0xfa456c84210efa 0x14a4293877f0f06 0x1dec00b85410f02 0x2b1c37d87170e5e) (w 0x5e5588777129e 0x1760ea81bf03c1 0x134423a8a7d15a9 0x34e05f822e819f)) (q (w 0x20fc16c84f90a85 0x183456584be81b3 0x17434887d50822 0xa640ea81d90536) (w 0x188c11e843280bb 0x9142cf88290fbe 0x88c00985568227 0x168c0f3824b15b6))))))) (q (q (q (q (q (q (w 0x17e406786030b22 0x96c12f8ab502f2 0x61c53e805d0226 0x1c5c36d87790eba) (w 0x4e3c1877f0a56 0xad402ec2110b29 0x205c327824504b2 0x1ddc055858b02ae)) (q (w 0x362055c27b0532 0x1cc0558181120e 0x12cc21285cf0d66 0x1c5c3bd80130efa) (w 0x1ddc4a78ac70df6 0x9f413d82991562 0x1e0c294877f002e 0x2b42009c72f0a4e))) (q (q (w 0x4c3c2801915a6 0x5c14c85270f06 0x253c397877b1562 0x127c25684ca8027) (w 0x661c6887e802f 0x1ce4eb8369089d 0x2702055c7f103c5 0xd5c50340cf884a)) (q (w 0x1444f6897c81b3 0x44e0cc899704a2 0x15120a1c05113dd 0x25744f941798822) (w 0xd7418280768307 0x127c5114077909a 0x6fe0c08442834b 0x70622f83590999)))) (q (q (q (w 0x14720eac5e105b1 0x766136846307be 0x13220edc22b1305 0x98c2ca40f381e6) (w 0xaf20fac0131562 0x17655881f500ba 0x1c9a0fac6a50385 0x7140d341f78e0a)) (q (w 0x2c0b78256834f 0x7e630a800d000e 0x1852110c7f103cd 0x14943d742238846) (w 0x7e613481f8847b 0x89408a856f0ba9 0xb141d240a7814e 0x7bc00a41158582))) (q (q (w 0x7cc034818103be 0x5ac05281f483bf 0x7d6211800682d7 0x1eb211fc87b0c29) (w 0x2242121c5210a3e 0x28ec274424585c6 0x96e13a89b884af 0xba13dc1c71495)) (q (w 0x1472143c4dd09be 0x22fa14dc2d908da 0x9d44de42c5840e 0xbd651781ee85cb) (w 0x18521b3c4650c29 0x147c2e943cd88d2 0xe5c270442f903e 0xef41b1810712c2))))) (q (q (q (q (w 0xac01083a3074a 0x10944e0845305b6 0x14843c740218736 0x112c23286e0872f) (w 0x6f440c4433884a 0x2a340f38445061a 0x2202220c18705c6 0x10cc01785770a1e)) (q (w 0xd243cb402f884a 0x11ee2328450889f 0x1b0425fc51f0d89 0x8f611e87b48993) (w 0x145c1c6830507c5 0x11b416c454d8a32 0x156e10a84cc8aa7 0x19f22b1ca670d89))) (q (q (w 0x7ba2b6c67f0a3e 0x29ca2b7c2070316 0x239c51d457f8016 0x7e60fc82528b13) (w 0xfea2cdc8730f3d 0x190414845a5817e 0x17de3cf8a828b6f 0xd74302c4651379)) (q (w 0x190625188bc8c37 0xfec02c8487039d 0x150c1498545085a 0x27fc20882a1023e) (w 0x16424388c0885b 0x151445483fb090f 0xa8408f854315a2 0x2492352c9ff0822)))) (q (q (q (w 0xc5424846d783fa 0x942372c5490db7 0x1c00586fb82de 0x14943aa47058c2a) (w 0x1dae29287508e2f 0xa5a3bcc5250f35 0x1df630a877b8afe 0x60a3bfc4190e8d)) (q (w 0x16743fc41838a92 0x1dc4221459d83ce 0x61c51087ec8ee3 0x1e1629187748f07) (w 0x1fc60fe896d0d7d 0x197240cc6150345 0x64c1e448738a46 0x222e56b884c90ff))) (q (q (w 0x1854446c57f0521 0x18c45e48c19092 0x24960da809a919f 0x26c04983330aa5) (w 0x147428c81b509ee 0x104456786a4929f 0x129419880989307 0xf7c45e893f0672)) (q (w 0xdc049493f909a 0x4041c886c8932f 0x148430543918212 0x8ec3fb460b903e) (w 0x147c45746c98526 0x1c0068a26915f 0x95400f839093db 0x8f21c8c0df0c72)))))) (q (q (q (q (w 0x148c39d423d8486 0x1e1439642438f66 0x27be234851c8c73 0x21ec0ec846d1031) (w 0x147428c835104da 0xd46136887b117a 0x147442681af0791 0x2c003816e9033)) (q (w 0x21ec42688190792 0x8d40d7835c9033 0x4dc07c825304aa 0x1c14211817b00c2) (w 0x1054136887b1032 0x9540d68100846b 0x8d406180db001a 0x20664398646846b))) (q (q (w 0x46437dc1730df5 0x21ec11a4873823a 0xd440fa887304da 0x1cf20fac26d10f6) (w 0x9a44b742358a3e 0x1c362a4870c86a3 0x89c3cb86a50859 0x2224125496f8692)) (q (w 0x1e4c219878e9113 0x10ce2a4851f0a42 0x47c21989830f2d 0x844ea86148867) (w 0x1e4c3c785dd084a 0x91c28f85210b42 0x10cc21688430f2e 0x22240c081870f1a)))) (q (q (w 0xa4c14a821f037a 0x1ddc3c580150a92 0x1f82010c719023e 0x92c24a859f0842) (w 0x91e2a4821f0512 0x5141be8045014d 0x20c42b083a50746 0x6f40f3858b0b1e)) (w 0x2a741868247052e 0x1d413c818705c6 0xa781aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,15302197383),(5,15302197387),(6,15302197395),(7,657604719695413264),(9,117660227911766),(10,1425454),(11,1139543212648169648),(12,72846562308902719162286256),(16,2486824403247534258494011937494100782700740622),(23,5050921702108115907610719945146464),(31,977373487780929670),(33,155187536811564007439242885925398718726178),(35,20771479608897131179524977966769889294),(37,133606435250206),(40,1071953480082833547),(43,73450729886136926427553966),(46,117660227608662),(50,13624279181),(57,1089998668676251814),(59,76473745663680668939780273),(64,11678122127),(65,76473266012298257213505691),(68,16912957536),(75,16912957470),(76,72543223887199209354543244),(79,1360184397399375886),(81,465561775529117575319551556915063255744546),(83,175868248790399516639241940371967125161115955493068828),(85,1292559484488859662),(96,63475173277808086433841299),(103,73451025250240728497700998),(105,116010960470195),(108,1085492868750647441),(118,7674710322558048206879),(121,623997044324505297013253275824),(137,8781690611767021273263),(138,188022327369750),(146,1139547611231781084),(161,71939314343690258917744806),(167,9663930393),(170,1179713),(175,106115557187614),(179,1085498367852257450),(180,1121502422637977753),(181,282270278373146871828672757766),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,869294795520090166),(188,139104060145821),(189,92918531571846),(191,194621209395299),(193,76473450484243694655865008),(206,1040432681274515591),(207,819750800968704134),(208,134156727894231),(209,8486331036855090659496),(210,76473524293741836458475694),(211,846779546028187787),(223,1612380482799722566),(224,8892402627246401388689),(225,11289920815357093109778),(230,102266259726474),(231,128654538793098),(232,128655344099466),(234,9335147005764158718152),(236,1121523314298642585),(237,133605830877331),(239,130845172359183),(250,76473745406944150339952793),(251,138554170064950),(252,1026921332301045910),(257,869297544366366874),(272,1292558934397468686),(273,1026921332368154759),(274,1522279351851835410),(279,102266796662930),(280,133053390700723),(281,133053122240658),(282,133053390233658),(284,1819518576525467666),(285,1058449279075721355),(286,16913416426),(287,136901547155624),(289,138554572750960),(290,108202661326189092844003375),(299,133604757094568),(301,136901614051358),(315,1116998823077920920),(317,71939757079054428111249543),(323,9187573052623585460403),(326,614091710584585833374241325254),(333,75264044959202359117283497),(347,869298094524981417),(351,106115489931431),(354,1071952929924194439),(356,9335174029561080512725),(357,14794739153262386675778),(362,132507124932801),(367,1585388571379564624),(370,1121501872747913280),(371,8523422700980447428758),(373,8560117965864955469854),(375,1035927976296177703),(377,8486502191235264069775),(378,8781677105915404533902),(381,1103507267192979656),(391,1486246156249423882),(399,13245271208861257801798),(400,8929224051753341321418),(406,138548935098399),(411,12322934001327489499150),(420,100617327452256),(424,7969817691493336531089),(425,12617969311018801094687),(426,2028478670243140771177216585777168),(430,1139547611231748280),(431,16107839632),(432,16242262046),(434,111228259463236327041671215),(435,1121524415823904947),(436,16242262243),(438,106115154444457),(442,106115154436265),(449,616566079210716153310124294297),(456,828762947220349063),(459,15704498272),(467,85768417058846),(468,8412715207792929251482),(470,8228225254555254980759),(473,9335169526511544508630),(484,1089973376754573478),(486,1121528814004633779),(487,8892402629995448893585),(489,1121521666105204940),(500,9335174031210683580598),(513,12214255633),(514,76473708738656327737770163),(515,307039356319737415769300418588),(517,125359158263965),(521,76473450479736795956920521),(525,1094503914618151051),(529,100616656593031),(531,15705358563),(532,16242229475),(533,16040878255),(534,1139547057717362845),(535,1135040156803350662),(536,13429788191944845393964),(544,3992288057962372552351275453032290862875533326),(548,71939609680754869359984774),(551,138550747488352),(557,869297544836096124),(558,1121530463808970936),(565,76171182144862937689981130),(567,1080992019110232232),(568,74962293209714411527602344),(569,1117024664621220008),(571,1121529913046376658),(572,1094477526137757862),(573,9187550532425552830630),(574,130307900334302),(575,9298240007917839073450),(576,1071985919098724522),(578,72846562340433964538658987),(579,15906463915),(588,134706416558269),(589,133605160050886),(590,100949475365906288218857546),(595,131957302051020),(596,1071984816164249742),(597,138554573168844),(605,9335137998015148269772),(607,16912375838),(610,15906709713),(612,16913416222),(630,1135043453391888414),(633,76171108353380844201148551),(638,136355885498580),(639,9298262511619103187123),(640,1135043461848514738),(664,132506923581645),(665,8523395679932774531207),(666,136354006221005),(667,15772401839),(670,34156139369243293977493518),(672,139104932995265),(675,1117020815256895700),(678,9187577548526832779416),(679,1860017436120989718),(680,14499438098204019736582),(681,9187528012779088347305),(682,2312442300355490579888528234397714),(683,14942159955973048975366),(684,15089733908562725388294),(685,8892402627796626907281),(686,1508763056686546982),(687,31435871654542306642878486),(688,3514655),(689,16913350686),(690,36573843362457421347078166),(692,1085497268072095913),(693,3252579),(694,138554706690072),(695,8781474434036165386382),(696,3383583),(699,136903694680231),(700,3547423),(701,106115288473654),(702,1135013220848730158),(703,15302221992),(704,999920073891307667),(705,1573008),(706,1094477525197996179),(707,19647258430254539801444366),(708,136905574080728),(710,3481903),(712,3547439),(713,133604756594787),(714,14362673238),(716,9298276039463033012434),(717,15369650290),(718,299601136580997818180438376462),(721,3547447),(722,990902980709662867),(723,13872496542762075086873),(724,80273610948675),(727,19647258430254539801411598),(728,3547457),(729,999917878962176135),(730,1094496770006950035),(731,1053945679448522926),(732,80273610948638),(733,999914579554689163),(734,1121523315305160857),(736,1035908187906162790),(738,299616552525258930575983132742),(740,138554573168861),(741,3514703),(743,1139541563380875469),(745,1089951383434608754),(747,1121530463808970968),(748,8929066404872709161106),(750,3514711),(752,139104530301141),(753,1080944184179867760),(755,309521583996816496009782427728),(756,76171182144862937690120394),(757,16175161566),(758,614091105974102072920221810888),(759,1085494517078286505),(760,1139543212648243401),(761,702641815480746012),(762,16644374648),(763,16241721458),(765,73752592536779443454320793),(766,132504104607774),(767,9335169527061636006076),(770,1121524415823609920),(771,1058448728514674830),(773,1135035758756839558),(775,13577348635934461657136),(777,3481969),(778,15302287528),(780,1040428282691272873),(781,76473745663675718587318336),(782,85768416772113),(783,8965964399367460831366),(784,136355885326525),(786,1896081971361808440),(787,13208413754460270772294),(791,76473524293741835720483018),(792,1139516821147689113),(793,1544791853705740358),(794,596759038582136555363808968904),(795,1139543212648366256),(796,16912957518),(800,76473745636656322262540441),(801,55497419007051623021921723318199173186),(806,13577312602188029493265),(817,11275534360),(818,138554908754137),(826,15704850538),(833,16911917086),(834,100952795824878851417890895),(850,9335174015264543187090),(867,931005870027791519697861410912),(868,73450914358082910672863366),(869,279805884750272098667825020966),(870,819735405792378934),(872,837749804301860922),(874,864771402066083904),(875,111225344855148633803726895),(876,80273610948686),(877,1071986469458231435),(878,71939646596776408078729384),(880,1376352),(881,16175128798),(882,1062978719642370187),(883,15704998003),(884,1139540462862344379),(885,116009685147786),(887,16912810108),(888,846779546028163211),(889,100062068219958),(892,105557411618831),(893,828762946549137542),(894,1058448728716075162),(895,94018647244934),(896,8966189605742276329642),(897,102266796220470),(898,1026921882392526994),(899,123615100291544634567647238),(900,1090000867967975594),(901,102266259726491),(902,9335137991416534663313),(906,1035927975088218151),(907,133053792739392),(909,8929021365024385925136),(912,12215189558),(949,128655746293824),(952,31435871654537908059422734),(956,15705350259),(957,1026923531324424346),(958,125356876300442),(959,122608432103488),(961,255041945181199821217651351566),(962,16912072763),(972,15436415078),(988,12483625018),(989,999917328870269063),(990,12322934001327489499206),(991,125359158403281),(992,3383655),(993,121508719665298),(994,12483625075),(995,1117019159009239136),(996,3088695),(997,3449209),(998,36573843362462369485094960),(999,3088753),(1000,1094503917638443206),(1001,1026940026482163865),(1002,3383599),(1003,13872496542763753201752),(1004,3088719),(1005,36573843430029008950460454),(1006,133605092835482),(1007,3481959),(1009,106115422830749),(1010,1026940026280878283),(1011,3023183),(1012,11142297321521979711530),(1013,71939757254709658328088731),(1014,12322888959833724805134),(1015,1094478076094898346),(1016,9335173933341664993310),(1017,1058439924568932382),(1018,68916963040788673358667911),(1019,1094477525801844870),(1020,11437526296992653131814),(1021,3023207),(1022,1139543212648366288),(1023,103366643826845),(1024,129208119345182),(1025,1121523864993988761),(1026,1139547611231568050),(1027,9335137999664885547210),(1028,851266649557827642),(1029,1139513522008596634),(1030,6752269523437428572296),(1031,3514721),(1032,3481935),(1033,132504104665257),(1034,129200267509790),(1035,3449143),(1036,138550948528144),(1037,851266649558089786),(1038,86322065752122),(1039,1134987379708313724),(1040,80273610948704),(1041,1135013221453201564),(1042,869295345343209638),(1043,1139536612692541596),(1044,3383607),(1045,36574286156372784414244886),(1046,2810167),(1047,16980418780),(1048,3449175),(1049,2810143),(1050,3383639),(1051,3088727),(1052,1292563332980850710),(1053,26599578134329822517215302),(1054,529896368500471543287483908110),(1055,139103523545288),(1056,29319845722928921377816598),(1057,1116998272918749241),(1058,7121294495598213537916),(1059,34156139369251542462447686),(1060,16980418748),(1061,1071985919098699885),(1062,1139547611231617208),(1063,103366643761291),(1064,16309330098),(1065,1139516821147631770),(1066,999917878961684627),(1067,8781708627814328426662),(1068,1085473625686343855),(1069,1139547611231699122),(1070,1094504467595583658),(1071,3383631),(1072,133605831155925),(1073,1139547611231748312),(1074,1040432130981970062),(1075,2941271),(1076,134704738697353),(1077,70729023428980979499384970),(1078,138550747488286),(1079,12987070831177098764368),(1080,923324245609709708),(1081,828762947287474310),(1082,8781492448984833335435),(1083,614091106047893552814687125672),(1084,1035930179346415643),(1085,16711983288),(1086,842274297670213779),(1087,8929264565456276480169),(1088,8781695141208057913558),(1089,138554573168849),(1090,792727552393306248),(1091,65289669010057027776749704),(1092,16624574905800796888285198),(1093,76473745663677920026493081),(1094,1026924081684299944),(1095,119307481817234),(1096,13208332681418425950255),(1097,1071985919098314891),(1098,1071985919098216587),(1099,9335137999664885547178),(1100,1139531666299707580),(1101,1139544862318485724),(1102,864757652734271518),(1103,9335079444071958790344),(1104,999917328333758611),(1105,139102985822317),(1106,16107405424),(1107,999920077649698963),(1108,1103514963975757970),(1109,7121204400513036157064),(1110,62870599741574576577020040),(1111,133052182446205),(1112,886441541578812005919631360070),(1113,1139544860908855483),(1114,1876160),(1115,1139544860908806301),(1116,3449191),(1117,1026942225639637192),(1118,1121521666105114777),(1119,8781442908838773792903),(1120,139100838912168),(1121,1053964373361049804),(1122,299601136580997818730529767462),(1123,75264635363109006095352008),(1124,1035929630799093894),(1125,8486326530506415587462),(1126,8781492448984833540251),(1127,75264044963675718752018573),(1128,1094503917571219669),(1129,1094477526070509718),(1130,136905573728361),(1131,1094477526070542490),(1132,71939720181062681064751242),(1133,999920078119674058),(1134,1121530462131003561),(1135,119311374540934),(1136,1099011914909311159),(1137,1139539913240846490),(1138,1094498969164882074),(1139,136905573990569),(1140,999917328870744214),(1141,1026926829792256135),(1142,1139516821147566234),(1143,122059885224090),(1144,136902151110809),(1145,1099011915513651410),(1146,122060556288147),(1147,8781695141208057569449),(1148,1071985919098437771),(1149,76473524199153047258488986),(1150,73451025250241279394758856),(1151,999920078119674010),(1152,12214255641),(1153,8966176068551893532811),(1154,13577312604388730871887),(1155,1071983720075436198),(1156,9335174031210213744855),(1157,106114684625049),(1158,106115221495953),(1159,132502963740840),(1160,106114214731921),(1161,139101174431901),(1162,11437373169657520209951),(1163,15772475607),(1164,106115422945437),(1165,950360688727310483),(1166,1094478076094660755),(1167,8781704146204933611687),(1168,15532703509397612847192),(1169,128106058088617),(1170,8597119579989608611976),(1171,9335151511563212128460),(1172,122060555247643),(1173,9187550532427432263849),(1174,70424098443158198967468102),(1175,76473229087281614337671356),(1176,136904567341208),(1177,119989577382464785461379138),(1178,8781704123664945242278),(1179,8781695141208057888968),(1180,122060555313227),(1181,1121523865061171353),(1182,73450914551760238665187532),(1183,42041886288397048695309790914553192590),(1184,106115490046105),(1185,623997044361407791260415492263),(1186,869297544701911193),(1187,12953550897),(1188,13208337187767973437478),(1189,1139540462862344349),(1190,1089974476467519658),(1191,5050921699085100170605421929808008),(1192,842273746773524627),(1193,8597155617034575487126),(1194,139101174366365),(1195,8892402627248079315142),(1196,1121523865061089449),(1197,1085498367919333575),(1198,1085498367919333552),(1199,2908499),(1200,623996742166823858302160109778),(1201,1058449279075877039),(1202,1094504467595583690),(1203,1121523315305275561),(1204,132507124932784),(1205,41875732793879927379801613684080050376),(1206,139104932995102),(1207,64684431255923377996800096),(1208,114912589840528),(1209,8412715216039937900698),(1210,100957481266335730660638790),(1211,7674768884196946591880),(1212,9187451419145870164113),(1213,6899906535768877908119),(1214,98416425255046),(1215,8412715211641354518682),(1216,8966135548799832473746),(1218,1949911),(1219,1094492920508293259),(1220,8486502191235264069766),(1221,15772475614),(1222,133605831139506),(1223,1058467972988231819),(1224,8966135551548611543186),(1225,1139516821214814361),(1226,139101174456473),(1227,6494015106405159256204),(1228,1058466872805515403),(1229,71939498770590350747713670),(1230,71939757254709658328088714),(1231,15369437304),(1232,19647258430254539801444390),(1233,19647258430258388293517350),(1234,15503966383),(1235,1135033558256771143),(1236,8670987650218824384666),(1237,1071983720074961031),(1238,1139532765072695450),(1239,599230082293228958457462407307),(1240,1071982067452338344),(1241,9335174031210079281335),(1242,101167351849095),(1243,9664061455),(1244,1376286),(1245,1139547061408858300),(1246,12886278208),(1247,1085464278964977830),(1248,8781690634858845749382),(1249,8966189605742276296870),(1250,8486466149785069477952),(1251,8966189605742343676070),(1252,1071958427885191337),(1253,1071983720075149383),(1254,7969898747490334834823),(1255,56630687883294),(1256,1053964372689502346),(1257,74962256325246109491724454),(1259,1058473471284658342),(1260,1139547611231781052),(1261,819711762869313590),(1262,6493956555211755569288),(1263,1139544862251368636),(1264,8781483441785578791054),(1265,29319845718421472788291606),(1266,136902151110825),(1267,139101174456496),(1268,71937986142083754751041566),(1269,788210208870621214),(1270,125355601035280),(1271,1121528812863422633),(1272,132503030849566),(1273,1139540463399272636),(1274,1058467972987986059),(1275,589330189383521995011975880870),(1276,111225640025577860217970735),(1277,132503030603806),(1278,134705611301043),(1279,139100771664029),(1280,1139516821147680944),(1281,2810159),(1282,16241221662),(1284,83569393803294),(1285,105563317608478),(1286,16240828446),(1287,9335174003719671251113),(1288,1139544861445783740),(1289,9334903784437453430814),(1290,999920077649698973),(1291,1094503917571219657),(1292,62128917192734),(1293,9187550532427431927977),(1294,1058457522661277726),(1295,9298276032309361516649),(1298,8781713157805590397102),(1300,8929061902373466022057),(1301,79172421288017),(1302,1117019159009239070),(1303,8781677105915538825358),(1304,139104597016733),(1305,837726161378795578),(1306,9298276039463032807607),(1307,623996742166819328310897877159),(1308,8412715216039937974426),(1309,1859752),(1310,1026913085225517190),(1311,138554908754131),(1312,1121502422705234089),(1313,1094496769738989703),(1314,999920077112828061),(1315,106115221299230),(1316,1932092074401251350),(1318,1026926829926490257),(1319,896317493198766215),(1320,1094477526137757831),(1321,68916963067816319242567830),(1322,1067475172243120282),(1323,999920073891242123),(1324,1058470170803429546),(1325,8670987630975357599883),(1326,968375087236792467),(1327,1040432681274720431),(1328,1040456870597681302),(1329,71939609680763665520074886),(1330,106115221495975),(1332,16241369118),(1333,15503171614),(1334,1135044011537268920),(1335,122608969900166),(1336,824254950418882710),(1338,1135043461848121512),(1339,9298253493974353764530),(1340,1376334),(1341,2744631),(1343,596757225156504616630547234983),(1344,1139516821147631786),(1346,1094500068206264470),(1347,133605092892873),(1348,1139544861982597307),(1349,12322780866295170981919),(1351,11437373169657520111647),(1352,6442983453),(1353,11879637088),(1354,111609759375456),(1355,105564995969193),(1356,6442835983),(1357,487339849527403268787955616173232715251743),(1359,138554573168781),(1360,1121502422369714342),(1361,968367938397724810),(1362,16913416288),(1363,15975272211790069809183),(1364,16711983320),(1365,1080969476101775534),(1366,106115489980561),(1368,14362869846),(1369,1139539910891790493),(1370,123617129618052973334986786),(1372,129205234262155),(1373,1094496770007195795),(1374,8781708621766947094667),(1375,8781690634858845749391),(1376,117654254436369),(1378,9187573052624927580329),(1380,16175055023),(1382,64684246671374755394920582),(1384,1139547611231649980),(1388,9335174031210683621558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe2a48275005d 0x120454a84f30fed 0x1404144870110ba 0x29c3c68425005e) (w 0x148437087930f1e 0x8440d82a10a3e 0x1ddc2a4871901aa 0x1db403a811f04f2)) (q (w 0x540ac814b0d26 0x36c48188208043 0x7e43c9878f01be 0xa4c40d851f0a42) (w 0x1a4c08f802112de 0x5643c582790296 0xbe02f80948043 0x512053c5491535))) (q (q (w 0x9fc13e82ad0156 0x16ac140854e8157 0x492123c2b10b0e 0x964421884d0c82) (w 0x25740ea427d8f16 0x1e440eac70d093e 0x9f412381f303fa 0x55434984110156)) (q (w 0x152438c80d50296 0x1e4c294878f0f16 0x1d429187970a4e 0x75432840ab8eda) (w 0x7cc0fe81fb0f22 0x298a123c78b0a92 0x189a13ec549084a 0x125c45c8a250842)))) (q (q (q (w 0x15240f1853d0b16 0x125426f83fa84ff 0x954128897d062a 0x6043b842ad8a92) (w 0x1f1c13f81bd055a 0xb6213fc78d0f2a 0x8544ae85e10e1a 0xb8c13f8791093e)) (q (w 0x108c439827d0f1a 0x7d420886e104d2 0x91c0a581550d26 0x1e5c3b680750156) (w 0x149c291878f0f26 0x1ddc01087310a52 0x5643c580150a92 0x2ae27f85188043))) (q (q (w 0x15240db81ab0895 0x8620c802082ab 0x28a123c0370201 0x20c42e5880f10de) (w 0x253c2c5858f077a 0x6f44dc81e104ea 0x47c36482950062 0x1ac41a581610d02)) (q (w 0x1b0435c86af0d46 0x1aec29086bd0a3e 0x3ca13ec6c514d6 0x27ec4dc846904ea) (w 0x9f435f86b90a92 0x26dc53586bb030e 0x1acc35586a90d8a 0x61c46240f380d2))))) (q (q (q (q (w 0x87c0de8a6b0d76 0x1a0408f8293052a 0x1aa436286c302c2 0x1332079c0f30d56) (w 0x22e4221845513f6 0xd2c2c5863f0d7e 0x1e0c0f28345069a 0x29ac35d818705c6)) (q (w 0x152435986a90d8a 0x8435380f30d62 0x9f62a48abe81e7 0xe9a13fc11f074d) (w 0x2dc08042ad885a 0xdc49f82330162 0x9fc14989b904ea 0x212435389b7055a))) (q (q (w 0x1512219c02100d2 0x115424b82eb05be 0x203c30684c30dae 0x9d42c787d50696) (w 0x25b42bf81e30d7e 0xab413f8295037a 0x10cc35888490d66 0x162213fc0210d4e)) (q (w 0x27641f484a3117a 0x9fc35542df89ea 0x5c2079c02101e6 0xa4c14a82270446) (w 0x1a042b1823b023e 0xd82111c6b902c2 0x8a42db427f8452 0x16e2219c6bd140a)))) (q (q (q (w 0x21f435283911572 0x36c2dc439184da 0x8a40e581f901be 0xe4415641f98fde) (w 0x1aac01082230866 0x3ce20c802101e6 0x88e2b187f10559 0x26e4156c27513dd)) (q (w 0x152425083ce8723 0xe4645e8390879f 0x84219c3cf0d72 0x217c41a80a28887) (w 0x107c297850a8903 0xdec24085e50c46 0x13341a2835905b2 0xb8c0c387db08aa))) (q (q (w 0x147c53586b10d76 0xdee361825d078a 0x1a8c2a486c50886 0x1aa435986b90d5e) (w 0x7ec31f8223079e 0x8435381fd0d7e 0xd644f9444383e6 0x88c2218017093e)) (q (w 0x1aac35c86bf0c7e 0x3cc0fd81fd03e6 0x2522111c0210d4e 0xf142864443830e) (w 0xe5408144f384ba 0x7e4534453d871a 0x1aac35c86c50ac6 0x213a2a7c2230042)))))) (q (q (q (q (q (w 0x108c01b85b9110a 0x1ae42db82270c2a 0x7e424f89ba8b0f 0x1afc31f87f10b0e) (w 0x7f40f986ab0d72 0x1a9c111854f03f6 0x3ce20c80f30042 0xdc04988cf129d)) (q (w 0x26e403489b704ea 0x1a0436086bb0f06 0xd2c0b0851f14d6 0x7e636286b90d62) (w 0x1f3428f84571029 0x1232111c25d078a 0xfec04c84d91106 0x102c188806300d2))) (q (q (w 0x22f4332811f008e 0x147415482eb07be 0x86455581b50a2e 0x1b0c0fc821d0d62) (w 0x1afc29086bd0446 0x1ae414c86a70a92 0xd343c140998d8a 0xe420fcc63f136e)) (q (w 0x29ac35d81f9079e 0x158c36286b90d62 0x27ec0fc42198d66 0x8643588a6b0d76) (w 0x1aa404c86c50d4e 0x155a04cc0210d66 0x28411c80d70082 0x1fe412489a10b5e)))) (q (q (q (w 0x1b0402586bb030e 0x1f2c28584ed09de 0xac42d585ad1052 0x264361825d078a) (w 0x1a8c14c86a70ac6 0x1acc35486c50d5e 0x10cc31f40998042 0x7f435f856303f6)) (q (w 0x2640f980210d4e 0x1afc31f83cf06f6 0x7cc0fe81fb0ac6 0x1ae435486c50132) (w 0x1acc35586a30d5e 0x3cc01086a70a92 0x8660108a128133 0x2c003800d0be5))) (q (q (w 0x8410c86aa843b 0x26620c809901e6 0x148435e890314d1 0x21f408f85b90d8a) (w 0x1a044dc82690846 0x284c04c802102c2 0x8435580f30042 0x149c16f86c08133)) (q (w 0x3ce35c85290d7a 0x125c28587cf0dad 0x10442a1854509d6 0x8661e2825d0d62) (w 0x14a435e849f02f1 0x86635482190d7e 0x2ac20c1c49f0305 0x3cc1d386c30432))))) (q (q (q (q (w 0x26401086a70d06 0x1c00685e281e7 0x1a0c04c42198016 0x7d41d342238042) (w 0xdfc1cf41f584f2 0x130c30688350902 0xf141a584570086 0x10441d3404385c6)) (q (w 0x10c35f849f0a8a 0x1aec35886af0d46 0x8e635e86c10096 0x7cc0fe81830d7d) (w 0x14a429386bd0472 0x1a9c35c81f50d86 0x3cc04c8ab10042 0x1a449f40f38446))) (q (q (w 0x164415881e504b2 0x7e412286030b62 0xfa435d8421030e 0x1af435886c10096) (w 0xa6435485290a4e 0x26455880f30d72 0x8435382230fe2 0x1af444586c08307)) (q (w 0x60c13685290a4e 0x8404c82230d72 0x268414089a28307 0x115c35f863703e6) (w 0x61c17187db08aa 0x1ac4360804b0d76 0x97429485270d7a 0x7d636183c50d52)))) (q (q (q (w 0x94c1fd80db1439 0x108c4fe84d910e6 0x28944dc889b04d2 0x127c02585490822) (w 0x9e402186bf054a 0x1aec35886af0d46 0x10e35e86c10096 0x7ec35f81d50c7d)) (q (w 0x1b0402181f303fa 0x7d429485270d7a 0x152435c81830d86 0x26455880210d4e) (w 0x10e11180f30532 0x138a04cc5491449 0x10a079c4e101a6 0x8601086b50832))) (q (q (w 0xd8c021ca490b41 0x13d410f84e10496 0x534345418390b6 0x60c0fac42d03ab) (w 0x1d1c3a280d5138a 0x1ca43ac87550832 0x109c29485210a4a 0x1d3c0c386ad0ea2)) (q (w 0x1be422041838dea 0x7e635685490e8a 0x225c18683370ea5 0xa6a0fdc549092a) (w 0x26f415682750592 0x7e2111c74d117a 0x176c2c888110fbe 0x173c11141f98bbe))))))) (q (q (q (q (q (q (w 0x96455342238a92 0x10a4122884d0c06 0xf143ab82230842 0x27140fc83a3077a) (w 0x1d3c0c387490e8a 0x1c4435680d50736 0x1f7c05342238efe 0x22242cf81bd1022)) (q (w 0x29e06a81870496 0x18041a385cb0fd9 0x10842e882450596 0x87c05484e9044a) (w 0xf0c1df8363014e 0x3544e283a3074a 0x1d1c3a286f903f2 0x1d6428f87550832))) (q (q (w 0x1d0c3a581830446 0x1d3c37a86ad0e92 0x186a053c0210e22 0x13841f7877d02aa) (w 0x1494394875509ea 0x84053874d0a52 0x556172845c8153 0x534345880913bd)) (q (w 0x5541b484f50a56 0x2a41b484f50a52 0x1d4405386ad0e92 0x27c04d40a98042) (w 0x114c4d5801f0302 0xd3432485490892 0x1ca200fc2db068a 0x1ab4294809f83ea)))) (q (q (q (w 0x843a880a90e92 0xd0c00f833e8153 0x14843ac401f8dea 0x2a601087510152) (w 0x18142a488810705 0x55601080a70832 0x128c2a2880903a9 0x16f41ef88bd107e)) (q (w 0x149c28f8759137a 0x1d340aa84250eaa 0x2a405386ad0e92 0x149c04f41558042) (w 0x13140dc89248307 0x112c13e89d3144a 0xa1414188890302 0x1be42a481450b06))) (q (q (w 0x10643a380d50dea 0x101a0fcc2790d5a 0xb740a6837f063a 0xe841d1801f083e) (w 0x20c42c688110bca 0x7e42b985750ae2 0x9e40d287530696 0x109429587430e96)) (q (w 0x10643a383c501aa 0x1bd437c81830eaa 0x1d5c38886ad0e8a 0x1ab43a4809f0e92) (w 0x241c53f81c0803f 0x26f204fc54908be 0x160c04f88fd08c2 0x27e20c84250a92))))) (q (q (q (q (w 0xb6c23582cd0519 0x109419b8341061a 0x6044e541838696 0x164441881e70746) (w 0x6f40c185cd0b8e 0xf1404f875308fe 0x109420c874701aa 0x7c3ac851f0eaa)) (q (w 0x1d1437c81550eae 0x1bd43a4874d0a92 0x29c01086ad0e22 0x26cc3ac401f8152) (w 0x1d5429485210e52 0x109c3a8801f0a4a 0x7d43ac409f8042 0x14a429080a78e52))) (q (q (w 0x1d4404f87490d5a 0x72c47c409f8042 0x9a4211887d0daa 0x15242938729137a) (w 0x27c00f84290eaa 0x106c36a40a98042 0x148c3948a5110fa 0x1d3444581558eb2)) (q (w 0x60e00f802104da 0xd2c18a88070ea5 0x37c06d883d0daa 0x6963a285490192) (w 0x20440f381bd03f5 0xc0c08441f58b1a 0x1d4c22a85f10ffa 0x13e43eb850705b2)))) (q (q (q (w 0xe7c1b184e109d6 0x6040fa86290bb6 0x15242e781a504aa 0x1d3c171839b0e9a) (w 0x1d4a0d2c3c50e8a 0xd141a587df1162 0xe6c1d1883d0bb6 0x7d63a2874f05c6)) (q (w 0xd141a580170ea5 0x172c0f287ed03e6 0x111430186010b22 0x7d406482550302) (w 0x1d3c17181a50842 0x5560aa83c50e8a 0x5540d2c2691379 0x60c37c87570e92))) (q (q (w 0x1bd400f809f0152 0x27e010877f0042 0x2a613680e314c1 0x24120aac7170ea1) (w 0x181422841839096 0x64c4de41f58a92 0x1d3405482f103ea 0x2a6136819d03b2)) (q (w 0x2a20fac5230e51 0x2a600f809f0042 0x1df20fcc02102a9 0x1ca423c81230326) (w 0x1d3406d86d50a52 0x14a439441fb833a 0x7e40fd82530452 0x843a8809f003e)))))) (q (q (q (q (q (w 0x7e6010801f034a 0x1d54293851f014d 0x8435687490152 0x2a62938728814f) (w 0x15240ce8a631379 0x29c212801f0042 0x7c0d281f9013e 0x1b5200fc4190042)) (q (w 0x14a433a40218236 0x14a43d6409f8f72 0xae2053c6e70e7a 0xa7c460419d853e) (w 0x7e60a6868e834b 0x7ee489826f013d 0x1af4111c14d0d31 0x1a240a686aa8473))) (q (q (w 0x8e611c8529051b 0x28ea0fdc01f03f6 0x28ea14dc2bd0426 0x67a14dc29b04de) (w 0xaa62a489d3000e 0xb2635e85290d55 0xb2e0a681570c79 0x7ee00f899503f5)) (q (w 0x185216ec8491119 0x148c39c42df8876 0x244404f42e58a42 0x191c294865685d7) (w 0xc7616481570607 0x1d02175c01f05d6 0x1b1219bc5290a42 0x185453a4347865a)))) (q (q (q (w 0xdee2908674869b 0xaec15e826f108a 0x9bc1bd845a8707 0x148437743919232) (w 0xb2c0af43a78cea 0xe9c13782110572 0x7ec17583830722 0x14a439841fb803e)) (q (w 0x7ec1c1c78f05d7 0x265429087968723 0xe440fd878f003e 0xe46006870483f7) (w 0xcdc39c85230f5d 0xb2c30e863e874f 0x1cb403a86aa877f 0xf3e03a86c48787))) (q (q (w 0x19421f7c9110dc1 0x1ad41f784078292 0x2a4c12a43ef8d26 0x127c14d8098885b) (w 0x1ee429186ee8537 0xa6c15e82130867 0x174a14dc01f03f6 0x3400580f30a4e)) (q (w 0x26421c8539000e 0x2444220ca3b0f72 0x7ec1df801f0572 0x244c1f7801f1226) (w 0x10e42bf43ef803e 0x28ec04c847f0893 0x55c362445d8a92 0x55c355445f8cba))))) (q (q (q (q (w 0x244422f85230c8e 0xa6c00f81fb08ba 0xa6e1f7808907de 0x9bc24f8a3b0131) (w 0x149c29187b487df 0x11ac11a874088d7 0xfbc1378432846b 0xfbe00f81fb0536)) (q (w 0x7ec15d844108b9 0x7c14d83ef04de 0x106436580128883 0x178c186818708ae) (w 0x2c15484950b82 0x10e42bf8007001a 0x28ec2fa86e1144a 0x86c2a4817714f2))) (q (q (w 0x9cc13783ef0882 0x7c00a81fb0536 0x12541f8877a8027 0x25a451d857f0c2a) (w 0xa6e2a482171222 0x22ba154c6311401 0x9cc422834d001a 0xaa415e82bb04de)) (q (w 0x1b82154c54912d2 0x246414d815f0596 0x4c15482b90426 0x194a1a6c01f03f6) (w 0x47c149861502ae 0xacc37089b9077e 0xa6c1548213069a 0xa6e009801f03f6)))) (q (q (q (w 0x15fc154c14d0d29 0x57c51d86e108fe 0xae41a6c549053e 0x4c00f81fb1232) (w 0xa741a643ef8536 0x1e741e28046869b 0x1d420c857f0b2a 0x28ec37089b908fe)) (q (w 0x18c422d85f514f2 0x251c13984750a92 0x540fd83ef069a 0x11e14d8013003e) (w 0x9bc14dc919077d 0x101c349434d9222 0x24640af834d07df 0x11c488801304de))) (q (q (w 0x11c13782b9003e 0x10e41c84013803e 0x4c1328a3b0132 0x68a023c01f03f6) (w 0x261449b848f0512 0x28ec16884370872 0x11c15c85490722 0x7c009826503f6)) (q (w 0x2660ab8818808f 0x6a4128808910da 0x244413282a3057a 0xfc618a817a869b) (w 0xfbe1df83ef0d69 0x4c0238911069a 0x4c13282b9003e 0x994409434d803e)))))))) (q (q (q (q (q (q (q (w 0x1b9454f805a880f 0x101c0bd81230396 0x99443e83f1053e 0x2041a682b90846) (w 0x4c13280471222 0x41a009c01f03f6 0x5943a9401f81de 0x54c33540478cf6)) (q (w 0x564504405b82b2 0x7ee0a986628103 0xd360a9814d0cbd 0xd34330815d0d01) (w 0x101e24f856887e3 0x19a210cc79d0431 0x14a439d44418a52 0x117617187a688b7))) (q (q (w 0x1aaa235c2631371 0x14a43a8447f941a 0x2a02271c729098b 0x13b642486150afe) (w 0x1eda277c65313d9 0x19f21e8c67f07a2 0x1e7a2a7c6690a4e 0x28ec21d88e10a3e)) (q (w 0x8444f245698dde 0x55c0b186608ae3 0x18fc0a9863a82c7 0x98c409457382c6) (w 0x161e0fa87588aeb 0x216a2c6c1531371 0xf8a2d5ca3b0c2a 0xd74426886108da)))) (q (q (q (w 0x116e22d87aa8b5b 0x16be256849f1449 0xff22dec02311a5 0x28dc41245c1816a) (w 0x1b44291881e8ba3 0x1cfc29187b68be3 0x1d43c283c28c07 0x186e2f5823c8c0b)) (q (w 0x8f230ec51f0ddd 0x1c46546299316 0x1c51e463d8c2a 0x1f142fb46418016) (w 0x194e2b889b88c93 0x18fa332c153012d 0xfc20b1c1630ca6 0x286435f463f9226))) (q (q (w 0x1994078863e8d07 0x1bfa078c15308d6 0xa4c1488253016a 0x13241148a5102be) (w 0x54c235815301e2 0x54c23580f1033a 0x19a4291867e81e3 0xac1d788de833b)) (q (w 0xebe0ab84ee8057 0x26415e82110865 0x1cdc29187a88133 0x26604c809688d7) (w 0x3c404c82650339 0x198a264c9130133 0x2504264863f84c6 0x26604c80f10546))))) (q (q (q (q (w 0x264078834d0cc1 0x1a9629486988993 0x872353ca4d0579 0x1b2615e86950422) (w 0x1fb2165c14d0596 0x26416546cb8696 0xefa165c4c904ca 0x132413282cb148e)) (q (w 0x18fc48c80998132 0x1402165c0f1069a 0x8a423c854b088e 0x111e4d484aa869b) (w 0x1a5410e44c98926 0x18fe28f8786843b 0x26416582650535 0x5344a286c88d2b))) (q (q (w 0x26416582650d2a 0x1a56292867c8597 0x99414d8265148d 0x3c404c82cb0cc2) (w 0x3c620c8a428133 0x70214dc4b30e01 0x12dc08941c1895e 0x50e2a481428227)) (q (w 0x247a165c96910ed 0x21ec4a146c98856 0x9ee25a827a8da3 0x20a00cc9690031) (w 0x14c4d740838946 0xdb6108836c8daf 0x1bc26187e70fd9 0x1b9e04c8aa48dcb)))) (q (q (q (w 0x1aea37ac11f0405 0x28cc39b46ff939e 0x1c1629387308e03 0x1c3632d85270c8d) (w 0x1c5e3c7898b0f19 0x1a82220c4410cf1 0x1b8239cc6c5028e 0xa7c15e80991452)) (q (w 0x1e4a39ec6e70572 0x98c37047058e0a 0x1b8239ec0990e7a 0x8a453b45758aea) (w 0x1d0404c80888e83 0x1d2e39e82b90e83 0xe0a02bc34d00ad 0x15c044434d8132))) (q (q (w 0x1cf43a581dd0566 0x4543ae40578132 0x1d2e04c8730822b 0x1cf402b87410579) (w 0x1cf62f583a680af 0x98c15c829f0705 0x1b8202bc09900ae 0x15e02b87418132)) (q (w 0x1db451586e50ca1 0x1ddc3c887170f8e 0x98c1b682bd03e6 0x15c4c584750132) (w 0x15e04c85750e82 0x1cc22bac22702e5 0x8f2372c72f078a 0x15c00a87178a6e)))))) (q (q (q (q (q (w 0x1dee1e289208e5f 0x1402247c4b5091d 0x8a400a842b8856 0x14dc1d3477d8a96) (w 0x1e5c1e287868eff 0x1df43bf80148f0b 0x1eca397c72f00ae 0x147c3db477d8a3e)) (q (w 0x1e1e0a386928eff 0x8a43d5c4270a01 0x297420d816e8f5b 0x1eb453b8a5108f2) (w 0x5be39786e70452 0x521e8c3d10f2d 0x148c3a5441b8a6e 0x1e5a0b7c16f08f3))) (q (q (w 0x10b20b7c16f0132 0x18a40b7442d81c6 0x1b9e131887e8c53 0x262c11485d114e9) (w 0x1cbe1b883f48ba3 0x5bc31485d108f1 0x1e5a0b7c0990f2e 0x98c2764397872e)) (q (w 0x5be0b7829f0572 0x1b843398211029d 0x26415e842d0d6a 0x1d0202bc01500ae) (w 0x15e02b842d84c6 0x16542fa83c50dc1 0x13b6293873a88f3 0x1ec43c083c50f21)))) (q (q (q (w 0x17d6372873e8ba3 0x27a314c2050579 0x15c1ba816f0a6e 0x5be10882b480af) (w 0x21521bac07b1579 0x16c50540e581ca 0x1ca40b2866880b7 0x10ae114842a8dcb)) (q (w 0x1d2e11489030f55 0x16a3d5c3150971 0x111c38447ad80ae 0x10a409187ab0396) (w 0x1d2a223c23d0a96 0x27143a247ab8246 0x21f446489508f5f 0x111c21747b581b6))) (q (q (w 0x10be38b87ad0f6a 0x5343a5811b0d15 0x1d2a223c6ad0daa 0x5642dc86810236) (w 0x28d2223c44702c2 0x10ac3da87ab02ea 0x10ae3d6842f0a96 0x161c217c159012d)) (q (w 0x1d12215c0570856 0x8ec3b547178696 0x89c11481730eaa 0x53434582a10526) (w 0x45c010423b8d5a 0x8ec356814d0d16 0x5c2010c42b00ae 0x8ee14a8293044e))))) (q (q (q (q (w 0x9fa3a5c7790f3d 0xa54149823b0396 0x58421586810542 0x1a0213fc02102b2) (w 0x45c2dc476b8236 0x56413f876b0d02 0x1d52010c02102c2 0xc54262427f8a4e)) (q (w 0x534345841107f2 0xb22262c7290d5a 0x1a0420883f9062a 0x15c262816102b2) (w 0x26f2262c0210856 0x9a4006476b806e 0x1a2c061876b0202 0x160c35680db029a))) (q (q (w 0x15c3a686d500b6 0x30c080476b898a 0x11fc20885b48ef3 0x5840ac85b90d02) (w 0x8421584c50ed6 0x53408e868a8043 0x754356442b8d5a 0x10ac36a811903ab)) (q (w 0x58408e86808857 0x15c010842b02b2 0x16e408c8680898b 0x10ac0ac8161098a) (w 0x1512010c0570042 0xdc005442b8906 0x12d40e488f8898b 0x1a5634a86788ed7)))) (q (q (q (w 0x7540b081590d01 0x1eae0ac85b883ab 0x1eb63a281590d61 0x1aea3dcc41107ed) (w 0x1b523e6c74f02b2 0xfc08047ab8f56 0x4643d5403f820a 0x12d41ba47cf823a)) (q (w 0x1f560ac86c286eb 0x12c4104818b03d5 0x16400489ae8fc3 0x1bc6378823a8fdf) (w 0x8ee11d87ef0529 0x1c023f7c0bf1235 0x13a2380c9a70a46 0x25a05ec0bb017a))) (q (q (w 0x5644de46058c0a 0x1ed440584468fe3 0x111e0ea805b0452 0x9e411d851f1011) (w 0x1f4c18983a8900f 0xd4431e480b87b2 0x201c31ec0e31016 0x12fa403c74d0eaa)) (q (w 0x18f4360823b0542 0x1eac40381590d72 0x8ee0ea805b0b06 0x8ec13fc27f0e51) (w 0x56423f463d80ae 0x15c11d863d100f 0x18f63da805a8477 0x201c02b823b04fe))))))) (q (q (q (q (q (q (w 0x8ee02b823b0c7a 0x104418a862f07ed 0x148c29487590ea2 0xc544d6463d8e52) (w 0x18f40ac82c9012e 0x36c060463d83aa 0x18f43d583770456 0x16c010823b088e)) (q (w 0x7543e7805703aa 0x3060108ac900ae 0x7c411dc1b10afd 0x48c4d7444783de) (w 0xec41fe463d8012 0xc4c09183f88763 0x1f3e1b988a68f6b 0x40a403c96b118d))) (q (q (w 0x56c344480b818e 0x8c1dc48158cd2 0x53c35a481b804e 0x1b820a7c5730ce6) (w 0x1eb43b64573875e 0x1e3c0ac87508f5b 0x1ab2412c6bd0ea3 0x1a2e345866b028e)) (q (w 0x256232fc1510cbd 0x614124484588d2 0x2444377418584be 0x197e0a5865e84bf) (w 0x18a2425c20513c9 0x213e51d862984de 0x131a3fac2e90fe9 0x2a443494855865e)))) (q (q (q (w 0x7ba42ec1d50e92 0x3740814861841e 0x12b44ae486d8186 0x2ab40a7486f893e) (w 0x11e1a5804690e7 0x197c330815b0d01 0x248c267415b8d16 0x61c322447188e2)) (q (w 0x69c30f46558caa 0x73e02f81ce8c3f 0x11ee25b818f08f5 0x1fdc08b81710521) (w 0x286a0d3c1a70c3e 0x3dc09a4291896e 0x187e3ea8794826b 0x216232fc6f30e31))) (q (q (w 0x1da318c29f0c62 0x11a426340778362 0x18cc1cf44c7895a 0xb60168a4e8c67) (w 0xe92345c1871111 0x28fc2eb46f39066 0x1f56184851c8baf 0x147428c846705f5)) (q (w 0x20ce03a834085f7 0x7a242cc32706b5 0x21de0e2812312f6 0x1b0243ec419076d) (w 0x22ac2fb487f82b2 0x8442fb48838256 0x222e13785f6910b 0x744418885056a))))) (q (q (q (q (w 0x2d408e85d30046 0x1a7432d867d0eaa 0xbfc47f83e09107 0x38404d810b117a) (w 0x174a00ec79f003a 0x4cc00e83e18b02 0x18c02f82b5025a 0x7634e88851116)) (q (w 0x742fb8211132d 0x4dc3df810a803b 0x1f0c52b85d28b03 0x1e7c04e8581015a) (w 0x4cc1f045d38046 0x17dc01b85d30092 0x22144458023056a 0x196c34e8883003a))) (q (q (w 0x54c0ab814d0cfa 0x7643f87550d82 0x27417f87e512fd 0x17dc10880370212) (w 0xf86445879f018a 0x174e08080370bed 0x17da1f0c88b07c2 0x222c096816f82de)) (q (w 0x1a7444583e10ba6 0x1b040ab814d0cb6 0xf8600e887f0eaa 0x5ba2e9c88b0ba5) (w 0x5be44585d30252 0x174e08187bf0139 0x53432d816f0d39 0x7443f875502ae)))) (q (q (q (w 0x1b0200ec6c107c2 0x1e4c00e867d02a6 0x4dc07f809c803b 0xdac04182d881ff) (w 0x20fc20c83f507f2 0x8142c140838f3e 0x25543aa416f840e 0xf860a681590d3a)) (q (w 0x51232dc7e7067d 0x4c1d6469d8de6 0x1bce50183a4875b 0x1e7e00580071335) (w 0x20f243fc2750afd 0x27844d8483d8f5e 0x16c0a887489107 0x4240148acc910b))) (q (q (w 0xdc40181bb0216 0x11a4422821504ea 0x200e0c581428053 0x804260488d84d6) (w 0x9f4254844a8403 0xbd213ec54913a6 0xe741a142f58a92 0xada1cec5cb028a)) (q (w 0x1d40a242b784c6 0x22ae14e8aac912f 0x22be03e80310135 0x9bc338815d0eed) (w 0xaec15e829d0d22 0x2ac402e85950422 0x193c560877680bb 0x37c406405d80ba)))))) (q (q (q (q (q (w 0x9bc48c464f8066 0x49c01181028ce3 0x49e018809d0136 0x1a4623084af0999) (w 0xa523bbc395018d 0x9c1784295853a 0x22c600983e2901b 0xbe617c880d088d)) (q (w 0x8ca223c8bd1099 0x29042bf48c1817e 0xa2c52a48c58bfe 0x13d45688125124e) (w 0x113417b880c918f 0x11840c7869103de 0xfac272444d8962 0xc4452243eb9166))) (q (q (w 0xdcc1b88232901b 0xaec11d82b89167 0x1d4c45580128477 0x56432c869b0cf6) (w 0x1e440ab814d02a6 0xc09186f09157 0x232e0ac87909193 0x104450a811f11f5)) (q (w 0x7860fe81e0919f 0xe8c1d2837d0449 0x237e06a83a486fb 0x1922470c04900cd) (w 0x196c26048f988da 0x196e19389768983 0x1ff247dc4111489 0x106a3fec017036a)))) (q (q (q (w 0x1cb41a584c100ea 0x7cc39a889f061a 0x29c24f873b092e 0x149c208847f1132) (w 0x1c142088545003a 0x1cd4208892e8983 0x54c093854e9133 0x1c1423f81570e1a)) (q (w 0xe3c1fb835b103a 0x127c16984110712 0x13040bc8543014e 0x149c20880a71132) (w 0x5643824179803a 0x14ac404847f0713 0x742938179071f 0x74293838e82f3))) (q (q (w 0xe261c48808871f 0xe3e208838f0a89 0x5e60bc82cf09f9 0x1c14260c1530a9d) (w 0x56439444fd88fe 0x9d423f82b9103b 0x5e4324870509fa 0x74293838f0a72)) (q (w 0xb343fa41799462 0x14ac1c48178871f 0x5e623f801d0a4e 0x40408283071175) (w 0x663df8018820b 0x8f21c4c099089d 0x93c114842914b6 0x13fc16984aa889f))))) (q (q (q (q (w 0xda4015851b0e12 0x113c148847b08ca 0x71412682290fc2 0xc14055436980a6) (w 0x8a4536846f059e 0x9341b4823e8157 0x1e340a98676847f 0x221435a43698d76)) (q (w 0x11be02d844f8ce6 0x37c43d814f0d4e 0x28ea27fc575049a 0x54c34a467788ca) (w 0x160a353c3610d2b 0x133a10ac2150a82 0x21a401e84a506ae 0x8540dd830701fa))) (q (q (w 0x185423488450a2e 0x21ec27f8003049e 0x22f4075403d849a 0x21ec1e640fd87a6) (w 0x934114803d14da 0x14ec1d588dc807b 0xfe42dd800b107e 0x1bc420c8053047e)) (q (w 0x85627f81230006 0x145c07e84990f69 0x21dc30a81b50a3a 0x48c20c86f1042a) (w 0x13fc00182270452 0xc075824d10f6 0x85600a822709fe 0xc1e00a88c909fd)))) (q (q (q (w 0x21940f481b50155 0x9341148a6d047e 0x13fc0e2803d049e 0x7c42a488ee8157) (w 0x93c27f828b038a 0x14c024833a847f 0x22a424c8539047e 0x147428b835f01fa)) (q (w 0x89c11481b5040e 0x854071803d0006 0x13fc126887b0016 0x2ae00a80ab060e) (w 0x2ac44686d703d1 0x8a4183828b0016 0x93443d824f044e 0x13fc0e2821501c6))) (q (q (w 0x1cc25c40ab802a 0x150c2a2850f0946 0xb4c1d6854b081a 0xc07e802b059a) (w 0x4c20c80ea8057 0x3ae25c854b00e7 0xc113861512ce 0x2ac0ee887b09fe)) (q (w 0x774015824d007a 0x13fc01e887b0156 0x9341148227049e 0x128c2a98614842b) (w 0x13ec28e8545042a 0x2ac0ee802b0a32 0x93c27f803d10f6 0x8561268229044e))))))))) (q (q (q (q (q (q (q (q (w 0x854005846d107d 0x89c114802b0a3a 0x93443d84ff049e 0xae01e80ab03ba) (w 0x3aa10ac3ab0b75 0x13fc001822708ca 0x29b401e80ab03ba 0x1854114802b049a)) (q (w 0x13fc55c824d10f6 0x1ecc0fe87588057 0xeb410a863c81d7 0x3f41c683050652) (w 0xc24c85190a2e 0x259c005421590f6 0x1ed44c784b901fa 0x21ec00180730a96))) (q (q (w 0x2ac0ee802b042a 0x89c12684ff007a 0x1d435d402b8452 0x2ae1808858807b) (w 0xae207ec0930b05 0xa7c424861504c6 0x71c24742158712 0x9445328390844f)) (q (w 0x5f42b44215842a 0x85421d84391512 0x9944394215885a 0x8fe42482b70722) (w 0x50a126c3e509c1 0x50e102818b04c6 0x93e29d824d1476 0x15244d882b30721)))) (q (q (q (w 0x20bc127864884c7 0x85411f814304c6 0xd142658682847f 0x50c219424f8a92) (w 0xf220a1c215047e 0x53a11fc1a900ee 0x50c00986e106da 0xd3c1a042638132)) (q (w 0xa2e06683a284cb 0x95202bc26300ad 0x99c550802b8056 0xade01285bc8567) (w 0x1a9a180c1ab1475 0xf82183c7930026 0xd843c985f70412 0xc1c2a54329847a))) (q (q (w 0x152400e43078652 0xf143eb4307860e 0xcee3ea81068653 0xd5e14f88c511d9) (w 0x8cc16e8a410bfd 0xc1c3a583570242 0x29c10a823d053e 0xb74009869485bb)) (q (w 0xb7600e879306c2 0x1e4c16e815902a9 0x12c4266415586c2 0xb3c27d8a1085bb) (w 0xc1e10784cc859f 0x2172015c02b04a1 0xdb61508357853e 0xb721c8c0a7047a))))) (q (q (q (q (w 0x9ac01542dd88d2 0x223c08443ab8322 0xf262088222875b 0xd84053823d0dd2) (w 0xf360aa85250f1e 0xa3e119828f0b49 0xa3c149811f0445 0x129c206832b129a)) (q (w 0x1e3c1c880a7047a 0x88e1b081550a4a 0x29c2db863110e5 0xc5a195c23d0722) (w 0x2534119828f0012 0x88c252832b0792 0xe44053823d079a 0xd840aa85250f1e))) (q (q (w 0x55429283610ea2 0x88c10a87508447 0xd840aa8525014e 0x1ce03983f8814f) (w 0x55614f82a102b5 0x1104164815109c5 0x56e52f801282a3 0xbaa111c7b910b9)) (q (w 0x8f6271875102b2 0xb22147c9290685 0x1a9434442eb847a 0xd860a682c88657) (w 0x4c1c8c2a31559 0x55c220832b0606 0xe0c11e8153029a 0xad211ec3a70592)))) (q (q (q (w 0x27c181c21104de 0xcac17583a70546 0xb2204fc31d06c2 0xe0c04f844102a6) (w 0xcae15087fe863b 0xfbc42e8aad0b6d 0xd5e18e832b06ae 0x7742be820506f5)) (q (w 0x1a640a6878e86c3 0xdee2b183470a42 0xd5c18e8293023e 0xf2414e837a8793) (w 0x1e5a18ec357063a 0x1d642b1837b82b2 0x158a1e4c31d06ae 0xf2429083570ea2))) (q (q (w 0xdec3ac431d863a 0xdee3a8852106af 0x1cba072c41901c9 0x13d427043c98832) (w 0xf8625989c6879b 0x59a216c4190f9d 0xb5c1674167895a 0xb5e25b88f6859f)) (q (w 0x113200cc9690031 0x2aa440344418412 0x71c25a81ec889b 0x123e28180c083db) (w 0x1a1c7c2d1071d 0xc343de44b984de 0x2b605680ee899b 0x1d8c267c5290e55)))))) (q (q (q (q (q (w 0xa7c1f5829289ff 0x143e44e86a887d7 0x8fe02b8267047d 0x99c232835d0dcd) (w 0x8fe3a0823f00ae 0xaf2292c4270b59 0x8fc29dc05704ce 0xac0d48740847f)) (q (w 0x15c133853b047e 0x109c24485c08057 0x1fbc0ed854b04a6 0x64436888210456) (w 0x15c133802b04c6 0x6441a481a28323 0x2643cb805704ce 0xd2455041918056))) (q (q (w 0x1e5c02b81910347 0x15a0c8c02b0132 0xac04c87970346 0x2640c987408133) (w 0x50c29b40998322 0x23ac43541438132 0x140c4cf89b50286 0x15c04c82b304ce)) (q (w 0x2a8412a80b70df6 0x1d020a1c05704ce 0x26604c81430316 0x140c4cf81a90015) (w 0x50c1c48aa08287 0xac02b8267057a 0xd32015c5eb0132 0xae131802b042a)))) (q (q (q (w 0x15e171855d0fd9 0x2663e08701087d 0x19ca0a1c6e50e61 0x69a0c8c3f10f0e) (w 0x279402d41938542 0x68c4f2844e8347 0x14004807e8347 0x5ae11b816a834f)) (q (w 0x21720edc8ab0d7d 0x1f1c36342158276 0x1d5a11fc7910f2a 0x143c36142638c3e) (w 0x1d4c12e87b084cf 0x152445f42b38e46 0x3743bc4349840e 0xe263e9886c869b))) (q (q (w 0x27da227c05b006e 0x143e2a484270d92 0xe7a29dc2090c29 0x112424a455385c6) (w 0x10c1254449891a 0x117622e87728087 0x157638f80d50d75 0x15a632482710549)) (q (w 0x15f638785270e49 0x13f22d2c17d0c91 0x1d5227ec5a5117a 0x4c23f81590c52) (w 0xf8c38283210c92 0xb341698311081a 0x16de11a80a709fa 0xb4c458847b0c91))))) (q (q (q (q (w 0xc4404145bb859a 0x262c1e983d70852 0x8d405385b70832 0x5e411a40838b4a) (w 0x1c2425183d282f3 0xfe41c280550642 0x1c22190c31507ea 0x16de18884a3039a)) (q (w 0x169445e815d0a9d 0x20c29381790d12 0x103419085b68a9f 0xc842a787048643) (w 0x169411a80a70a6e 0xd240ab870c8643 0x10a432485bb05e2 0xb3416985cf1162))) (q (q (w 0x1064355870509fa 0x20c29383210a92 0x16da041c235014e 0x1c2447180550a6e) (w 0x29c18882350946 0x9c0f781cc8643 0x6c44eb82f10006 0x10a4232851d0356)) (q (w 0xc842a484190b9e 0xc4425187090c92 0x20c11a80a7059a 0x13f6138846e85e3) (w 0xb64236851d10fe 0x8d432488e709f6 0x153e17880830b4a 0x1c1423f80130981)))) (q (q (q (w 0x13ec47c82d88983 0x169411a851d0a32 0x19222dbc2f10106 0x13042a485b71392) (w 0x15a428c44c18a9e 0x8d416c84fb059e 0x5e417880830b4a 0x278a167c8f90982)) (q (w 0x149c40a40cd819a 0x9c413f8179003a 0x1474260864904ea 0x542041c083059e) (w 0x150443184bb07be 0x119c16882cd0106 0x9fe381872682a3 0x25a167c5230eb1))) (q (q (w 0x156c21942f180da 0xe9c256846706b2 0x13060a8873c86b3 0x145c00c81b10865) (w 0x18d227dc3a7095a 0x13ec21d838d0f7e 0x215227dc3a7095a 0x102c27b8417066a)) (q (w 0x20c27d8aa90a2a 0x10ca20bc3a7095a 0x18ca20bc41708d2 0x682234c46b0e02) (w 0x20fa27dc83f086a 0x1cf42a08411104e 0x9cc15244c18982 0x13ec4988849133e))))))) (q (q (q (q (q (q (w 0x13d42818411107e 0xf32281c08309f7 0x239c2d543cd9476 0x153e168808309ea) (w 0xfa2023c047083d 0x15342d5826b08fa 0x13d42a783df07ae 0xfa628182d10106)) (q (w 0x27641f482390705 0x9d42d542398106 0x104411c43e985a2 0x9c420882a48473) (w 0x140c16880830b56 0xc1442642398472 0x20c281823906ba 0xb4606580968473))) (q (q (w 0x11f62f288350746 0x140e3d185230e65 0x8e42a6c46d0865 0x109421f846a8a9f) (w 0xb3a2adc3a70842 0x50e0ce814302ca 0x126a0b2c7170ea5 0x1f44380805d07ae)) (q (w 0xb3e1d3808305b6 0x14722b4c315130d 0xd2c12145a58a9e 0x22402e80cd0b6f) (w 0x16941ef83d7033a 0x153c16784c107fe 0x172066c2390c72 0xf5c023819d08fa)))) (q (q (q (w 0x147401583bd07be 0xb3c26083ff0112 0x33413f86390a9e 0x5843ac40478472) (w 0x102c29186a11046 0x22402385230f4a 0x53404b40cd8472 0x33439a840b0d12)) (q (w 0x33602382390112 0x1d641ebc2730339 0x224066816102ba 0x148c3d2840b0d42) (w 0x19940ce447d8472 0x1d622a7c2730983 0x148c044854f085e 0x11e11c847d008e))) (q (q (w 0xb6c380849b00b9 0x54c1eb8728885f 0x224066809702b2 0x10ca023c239008e) (w 0x55c323881d0ae2 0x1122066c0970112 0x9d4219423989b6 0x11f61a5873a87af)) (q (w 0x54c33483e9088d 0x103427d87310d56 0x33604180cd0e6a 0xfa627a88e70799) (w 0x22f41e680770345 0x93421a842507d2 0x13ec0a8840d09ea 0x8f4041804707ca))))) (q (q (q (q (w 0x13040444151808e 0xd1a1e6c1510347 0x11221f2c8bd081e 0x105a1f4c4251256) (w 0x16fa206c15108ce 0x172c4ba841f1266 0x264300831f0bca 0x17a41a584210ab6)) (q (w 0x147422a840d0486 0xfa4235870107ae 0x106402e854907fe 0x1da428183a70a52) (w 0x18e41f380cd0a46 0x20c0a880470112 0x1e941e683e5079a 0x11e066852302a2))) (q (q (w 0x29c418682390a2d 0x9fc3de826d04a6 0x179406480d510be 0x15241d3841f1082) (w 0xd2c0a9819d0026 0x20c20c805d0c72 0x8e204cc0970112 0x35413f825314e2)) (q (w 0x1742a483a70192 0x20c00980970832 0xbd42008758819b 0x111422c81810c86) (w 0x16fc2b5817f087e 0x1ef44ba80690586 0x176c40887df0fda 0xc4406683a302b2)))) (q (q (q (w 0x10ec28888bd0632 0x140c19b83a709a2 0x54c0ce8013077a 0x106402e86390696) (w 0x33604b80890106 0x26406683d70a2d 0x25c0448153033a 0xef420c805d0e02)) (q (w 0x5f4219409988d6 0x5463148582819b 0x29040ea42398692 0xfec08c82a7854e) (w 0x10cc041804706ee 0x2641a5892c85eb 0x12440b384970486 0x5ec3b581c90842))) (q (q (w 0x11ac380823905ea 0x15244588639158a 0x1741ee83df0106 0x22f4188808907b6) (w 0x26621983a7019a 0xe9c02389f5054d 0x28bc54b41678866 0x5fc23484550376)) (q (w 0x25d403485bf0ad6 0x154c2ed88110fda 0x33419b86390e02 0x63423583a7096a) (w 0x9d418c84d10066 0x11c18883f506c6 0x8e61d38083158a 0xd2c121820905b9)))))) (q (q (q (q (q (w 0x5ec11c83450c72 0x10cc044805d02ce 0x11c1d3831111ea 0x8e625084c682cf) (w 0x176c40886050fd9 0x11ac31c85530696 0xc0e682a78536 0x541d3831100ba)) (q (w 0x5ec02a82a685bb 0x20c11c824305ba 0xd8c1fc88f500ba 0x11c1d3831107ea) (w 0x23542344239802a 0xd8c249842109b2 0x1c2c04183a712ca 0xfe40b382390662))) (q (q (w 0x10cc13a809907ea 0xf6c02e83bd008e 0x33445e83110112 0x24e42a94099874e) (w 0x2640d14167893a 0x2d40ba84e88133 0xc541db83f712fa 0x10641e483710b66)) (q (w 0xe9c244854a8473 0xe9c0c3841a854f 0xd601a810885bb 0x206404483590b6d) (w 0xc3419e834305e2 0x50c04442f18c72 0x37c13680348287 0xbd60158142806b)))) (q (q (q (w 0x1743808463059d 0x11c1d380990472 0xd417a42cf8106 0x13a44c082d902e6) (w 0x26406682a708ee 0xe9c18a83110106 0x68c136833a806b 0xb6405780b50132)) (q (w 0xd405d84e509ee 0xc44041804707ee 0x1112057c0cd074e 0xbc42e388b905ba) (w 0x1094217846b0842 0x139427b82d9017a 0x9fc06683110176 0x2641fb8035015e))) (q (q (w 0xd60418047074e 0x171c41882d10749 0x26411c805d05e2 0xb641678363008e) (w 0xc44041803506de 0x2be0ce83a7019a 0x9542358455037d 0x26413681d90a3a)) (q (w 0x9fc06a8096837f 0x22e41d280c9037e 0x2bc17885c71062 0xd8c1b782d9059e) (w 0x8e402e80cd006a 0xc4404180470132 0x9c42194035874e 0x2be04c851d0286))))) (q (q (q (q (w 0x2ba0a1ca7b151d 0x153404c851d07ae 0x32c1e383a2815f 0x9b4300819d0bba) (w 0x10bc22a822f087e 0x146428a80b108d6 0xe64210842509ca 0x2bc16c847709ee)) (q (w 0xd41f680970112 0x8e402e80cd0622 0x20c02383a70132 0x114c0cd8170806b) (w 0x109414d88930fd6 0xfe447a842f0966 0x15241f48700815f 0xe9c04c823900ba))) (q (q (w 0x2bc01a8083008e 0x11c1d3809905b6 0x10ca057c0350106 0x1094449899d0522) (w 0xfe41d380830966 0x12aa058c047006a 0x1a72065c87f05f6 0x66e04b860501aa)) (q (w 0x6fe1d384b50399 0x1a403688ad1031 0x1a740648108839b 0x10cc0198097039a) (w 0x32c43f83310672 0x3340df848d133a 0xe9c04c823900ba 0x43405781a30106)))) (q (q (q (w 0xd41fa836307f2 0x1462065c639008e 0xd41fa84d90132 0x32c43f8083008e) (w 0x10ca065c1a3019a 0x26404184d911ce 0x6fe023803507ea 0x22422187fb1209)) (q (w 0x108c28e827f08aa 0x26411c805d04ea 0x68c0418047074e 0x125c058846b0c72) (w 0x12b400a84330486 0x6fc24a8a590926 0x17c401a83a70196 0x2c6023803511ea))) (q (q (w 0x32e05880cd0015 0x6bc0dc8251003d 0x9d426c84df0a36 0x1374128827e803f) (w 0x5447385770336 0x9d4063801f14b2 0xc4fa80550196 0x4341b1836f0162)) (q (w 0x1741fc83f511ea 0x11c1d380990472 0x2bc0d180350106 0x18342ad8182803f) (w 0xd042e3885f1172 0x1154254834b00d2 0x9d4156851d0486 0xd404c83a70106)))))))) (q (q (q (q (q (q (w 0x68c0098549015e 0x10cc00f80890c72 0x8bc05d83fa803f 0xd4015846e806b) (w 0x16b41c28483100a 0x1064182851307c6 0x239c09284a3117a 0x13d4023882f0b56)) (q (w 0xd7201ac083003e 0x128c45e803509fa 0x20bc2d588e7024a 0x20c00f84f5008e) (w 0x27c1c14035847a 0xd74232852480ab 0xc7430a88e71212 0x7c27a8047105e))) (q (q (w 0xa9202ac0550106 0x9c4135822f0b6a 0x2b4418e861500aa 0x7c023882f0106) (w 0x22f427e4055806a 0x49402a84a311ce 0x11c417808309ea 0x236c16c4099803e)) (q (w 0xd742d683050906 0x239c45e83d30132 0x128c01a84f5105e 0x20c00f812500aa) (w 0x7c41785ab008e 0x157200fc083008e 0xe841cf835313b6 0x95a01ac39f0dfe)))) (q (q (q (w 0x200a023c4390c2a 0x12c51640558412 0x20e164847f003e 0xef41e280f100b9) (w 0x1afc4f886368133 0x25c16484550106 0x27e0a8814e8107 0x127c00b82cb01b2)) (q (w 0x2be25a86b913e2 0x172058c8830579 0xd2416c8167150e 0x24c4dc83330d62) (w 0x75401888af0822 0x217c41a80b100b6 0x141c05786230d7e 0x12d435c809900fa))) (q (q (w 0x12c35d801f0d86 0x20c27c84eb0592 0xfea04cc47f012e 0x113c42f805d0d0a) (w 0x16e431183770232 0xccc28486bf0d62 0x24c13380d900be 0x12d435c856f0136)) (q (w 0x12c35d801f0d86 0x20c27c84eb0592 0x25c0ea841108fe 0x141a025c05b006e) (w 0xf14127833f0fb2 0xfec3598539061a 0x30c08c84190272 0x1ac42dc83770b6a))))) (q (q (q (q (w 0x26e4025806900f6 0x1b0c02d81d50822 0x25c04184eb003e 0xfc2025c09908fe) (w 0xaf44dc82a304de 0x12e04b804b155a 0x12c041c2071371 0x1de405b84e50097)) (q (w 0x138204cc47f06ee 0xfec4e4804b0916 0x16e41bb81190132 0x12d423f8375117e) (w 0x25c20880370592 0x1ad4041846f10ba 0x18a415183f08097 0x25c35a804b155a))) (q (q (w 0x27a446685848097 0x147c3f984b50d82 0x20c0ee86c50ac6 0xdb44b1409984f2) (w 0x2be02580990106 0x18a442e82a1119d 0xc7411689e90a92 0x26404180af014e)) (q (w 0x2ab423740af8096 0x12c04c80af02aa 0x2661f886b48097 0x157a025c04b1371) (w 0x1e0a057c2e301aa 0x1d5a037c06f03fe 0x2c63a9874f0c1e 0x239a05dc8e10135)))) (q (q (q (w 0x15841ce40c789ea 0xac15182768197 0x4361a78200819b 0x31e0638aa90b55) (w 0x1b520a8c4250179 0x270a0aac0dd01c2 0x7cc07641678966 0x10641b887ba81db)) (q (w 0x204414781448307 0xe8c2ef85db0af2 0x5941d987588337 0x20443f68523003e) (w 0x1d143a487470bb6 0x164c31341a38e52 0x1d6425d87530652 0x148c31586010eae))) (q (q (w 0xc3418880cb117a 0x68c2a9836307ea 0x4f438888d30e52 0x1d341de819b01aa) (w 0x1d143a4874f0e8e 0x11c2a241a38f5e 0x1c441fb83510252 0x66c2a980d506c6)) (q (w 0x31c3ab4047878a 0xd8c46f4047808e 0x1d1c15b8a150e22 0x11c3ac81f50306) (w 0x21743a4874f0e8e 0x68c08187af0e8a 0x1ab42c1807d0026 0x9c0b3818308de)))))) (q (q (q (q (q (w 0x1a401180250036 0x18bc5228586808f 0xd0c0b2830d07ea 0x11c2ed88110fda) (w 0x21743a4874f0e8e 0x1f400987af0e8a 0x59c0c1846f0b06 0x11e0348025004e)) (q (w 0x2a3c021804502d5 0x3540c38363028a 0xadc08f871107fa 0xd0c291830d0e52) (w 0x176c2bc85a31022 0x1d0c26880690bbe 0x5ae0c187470022 0x10443ac88d303e9))) (q (q (w 0x1fb412c81428337 0xe8c1de841d0212 0x66c38880d5030e 0x11c208875902d6) (w 0x1d143d780150026 0x160c42e846f00fa 0x1ab40c187470e92 0x6c01381670e9e)) (q (w 0x6e0348023004a 0x11e02781190da9 0x7d40a1c7f70df9 0x1ee43ac801b010a) (w 0x6c02383fd00a6 0xd1407681e482cf 0x204400a87ed030e 0x176c03d80390b22)))) (q (q (q (w 0xe942c1846f0bbe 0x126024806901aa 0x1c440608903003d 0x6c3a287af0092) (w 0x1d2421e839b0d5a 0xddc36a80530752 0x1d34023816706c6 0x1c42024c85d0036)) (q (w 0x20f406480d514e2 0x26f404687fd02ca 0x1d641e28411026e 0x1ca400f85230eae) (w 0x1ec36a81430186 0x11c2c1846f0026 0x10f4024874910ba 0xe6c356801b00d2))) (q (q (w 0x2140c789bc808f 0x12cc21288951382 0x6c1cd80470e9e 0x2dc0a88a84808f) (w 0x109444a898d0daa 0x1d1c00d874d0966 0x2d41794049808e 0x106400d804f0daa)) (q (w 0x124023874706e2 0x55402d87488037 0x6c54287dd00a6 0x6e3a680470e8e) (w 0xfac30a8077141d 0x285c16c404789ea 0x232c35f404991a2 0xc240dc847280b7))))) (q (q (q (q (w 0x12d451781ec80ef 0x2163f3864c80f7 0x23614e823b0529 0x54c33e80130039) (w 0xaf200ec7930d82 0xf141d140c19116 0x12c443040ed85c6 0x59e1e5828a82ab)) (q (w 0x19f43aa871b0181 0x740a9815902ae 0x123a00ec6c10f26 0x992060c1970332) (w 0x12cc0674085810a 0xe4c1c384e4819f 0x142415784c282d7 0x2060408672832f))) (q (q (w 0x7ea0cdc98d0039 0xa8c0d1c2bb0422 0x19ac0d18660835f 0x6720d1c6730102) (w 0x19840d781a3053a 0x53c33980810cd6 0x198a0d1c67307e2 0x8140d241af8ae2)) (q (w 0x1f2448a41b993ce 0x2b6402341bf8a16 0x212401584f513be 0x2532023c541053e) (w 0x2124023802b0476 0xac13b41cd853e 0xa7c4c9829f039a 0x756274801c839b)))) (q (w 0x7520ecc3630de5 0x7b61b1842109ae 0x1be3ba834f00dd 0x1418e87f7014d) (w 0x6dc08541f58012 0xd9a0dbc07708e6 0x8062a48881086e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,15302197383),(5,15302197387),(6,15302197395),(7,657604719695413264),(9,14966702233),(10,1425454),(11,1139543212648169648),(12,1085498366912831664),(13,1094503914953367616),(14,1982578),(15,2039994),(16,74962256289212361784475745),(20,75264524574524632911257745),(21,1581239),(22,109413756493959),(23,7674552679528794251400),(26,12618608874393092939858),(30,1035883994690215951),(31,55616786497414924738887814),(33,26297162157928486757777430),(35,1139547611231428795),(36,8966176092744169758924),(37,11745239070),(40,1071953480082833547),(42,8892335047412259610793),(43,31435871731116696058249230),(45,16107044929),(46,1753174),(50,13624279181),(55,623959260669667791305999507473),(57,66498373347121390960132230),(59,136355549880457),(61,8670996641473952604302),(64,10201079832),(65,97318524297246),(66,34155991682703462462791694),(68,16912957536),(70,1026926830463197338),(75,16912957470),(76,10470227998),(79,11745435792),(81,465561775529117575319551556915063255744546),(83,1982698),(84,105565599457344),(85,131957033410763),(86,963870385950072966),(87,257522661221303457866307723295),(88,911198831170329078187952701488),(93,62871669684262096637894792),(94,133605830647955),(96,8191178623677325320289),(99,139104933011672),(101,1062178850905948235338357096462),(102,1139547058119876760),(103,8966176092743229816966),(105,116010960470195),(108,1085492868750647441),(114,118761685704851),(117,9298239982621621100591),(118,103367622153040725921095702),(120,133605160050823),(121,1099011914909302966),(126,864787895008985224),(127,4462667441651053929332178511077516),(130,68916926097749931902288020),(134,13577312604387052888081),(137,1040432681274704047),(138,188030850195478),(146,1139547611231781084),(147,534852967607865303783185719431),(154,56826339524344657906688140),(161,73450914353572713774268550),(167,1245328),(168,1094503917570711699),(170,1085463728604979342),(173,8523400165938068603033),(175,106115557187614),(177,1121502420288675870),(178,1080969470195408960),(179,12618117929805699014681),(180,1121502422637977753),(181,133605495578802),(183,11879702697),(184,94018043199622),(185,98416089710726),(186,124804368777350),(187,869294795520090166),(188,133055806652573),(189,92918531571846),(191,194621209395299),(193,133605092352135),(194,11437526317883373985814),(200,10470227999),(201,9335146978822566682758),(203,931042135182645058132087799873),(205,124259243802738),(206,138550948593688),(207,819750800968704134),(208,134156727894231),(209,1245208),(210,139101174456488),(211,9866182799),(215,1121502420289069080),(219,74962256302719863272710292),(220,139101174456495),(223,299616551602849651702133833759),(224,1085494517279621265),(225,11289920815357093109778),(230,16980123835),(231,8633859946850014077069),(232,128655344099466),(234,124258908258418),(236,1364706691409035286),(237,131956362141808),(239,130845172359183),(240,11142342363015744405542),(246,97863179329587),(250,15705006227),(251,138554170064950),(252,85768417165343),(253,92369178075167),(256,75264155684708845834911923),(257,869297544366366874),(266,990897483755503756),(268,16107503728),(270,11275567132),(272,1292558934397468686),(273,1139532765609853082),(274,1522279351851835410),(275,1062978719843836079),(279,102266796662930),(280,133053390700723),(281,133053122240658),(282,16913416378),(284,1094503916833013975),(285,125357279117483),(286,15705301178),(287,931005871798895162593184219232),(289,138554572750960),(290,108202661326189092844003375),(291,6789163011584847675537),(294,1099011914909606109),(301,136901614051358),(303,1135013219238289532),(305,16644571256),(307,1116998272918429726),(317,8670811983992216232071),(318,614090803558139192279955792038),(323,9187573052623585460403),(326,102265051160634),(340,125904551157791),(345,9150666030035837517881),(351,106115489931431),(354,1071952929924194439),(356,15704997918),(362,132507124932801),(363,1044962122311000233),(367,16443138216),(370,15704998013),(371,8523422700980447428758),(373,15705047226),(375,1035927976296177703),(380,589328375478409852438967607462),(384,15235227815),(385,869298093518168209),(387,8892402627796626956433),(391,1486246156249423882),(398,1917106),(399,13245271208861257801798),(400,133055806808250),(404,113643491678320666228826199),(405,139100771729565),(406,138548935098399),(419,16912711804),(420,1004398935513636999),(422,7932928700348475007112),(424,7969817691493336531089),(425,12617969311018801094687),(426,2028478670243140771177216585777168),(427,138551351017503),(431,16107839632),(432,1135035761911275695),(434,111228259463236327041671215),(436,15436284006),(442,1058442681200550027),(445,138554170146847),(446,103375628089502813068115986),(449,15704997984),(452,68916704736806203980669064),(455,999917328266371207),(456,1139516820342153361),(459,16913350752),(467,16913350842),(468,8412715207792929251482),(469,1121499123834757255),(470,55616343775557155776774280),(471,92368641204255),(472,8191322753710955905175),(479,10470162529),(481,102258474082319),(484,133605428486346),(487,1134975281120272399),(488,1135043455740772441),(496,1094503917638443174),(503,1278096),(504,10470228065),(513,12214255633),(514,76473708738656327737770163),(515,9335137998015349399721),(517,125359158263965),(521,76473450479736795956920521),(529,100616656593031),(531,15705358563),(532,16242229475),(533,9335110972018800550076),(534,120960708993171),(536,13429788191944845393964),(537,16912957608),(544,8892371099301103132841),(545,108202698242195238399959087),(548,1071985919098699944),(550,623997044361407791259945992392),(557,131957100331120),(558,1080990361923018823),(559,138548129792097),(565,138553901662310),(567,1573016),(568,74962293209714411527741616),(572,136353804517465),(573,1121523314097250473),(574,8855274878243026100282),(575,16241868830),(576,68623707732133345900019043124610875426),(578,72846562340433964538658987),(579,15906463915),(583,8486502173637977514081),(588,134706416558269),(590,100949475365906288218857546),(595,131957302051020),(597,138554573168844),(604,1026926830328946823),(605,9335137998015148269772),(607,16912375838),(610,1026904837411922057),(612,623994324019996186518264037530),(614,12323339334091253866566),(615,12483125315),(625,128655746875456),(630,131953878524016),(631,11275468816),(633,113643491624268673533354039),(639,15704997955),(640,1135043461848514738),(641,16912957541),(647,70730536273670254154342569),(664,132506923581645),(665,8523395679932774531207),(666,136354006221005),(667,15772401839),(669,1085492866535792815),(670,995412625906122888),(672,139104932995265),(675,1117020815256895700),(680,14499438098204019736582),(681,12618036865563303231567),(682,2312442300355490579888528234397714),(683,14942159955973048975366),(684,15089733908562725388294),(687,31435871654542306642878486),(689,16913350686),(690,36573843362457421347078166),(692,1094503916496986251),(694,138554706690072),(695,8781474434036165386382),(696,136902151053457),(697,11275468831),(698,842273747645841542),(700,3547423),(701,106115288473654),(702,133053390700598),(703,15302221992),(704,4624906904185382819165433150668936),(705,1573008),(708,136905574080728),(710,11275083801),(712,3547439),(714,14362673238),(716,9298276039463033012434),(717,15369650290),(718,299601136580997818180438376462),(721,3547447),(723,13872496542762075086873),(724,80273610948675),(727,9335137998015013798062),(728,3547457),(729,999917878962176135),(730,1094496770006950035),(732,80273610948638),(738,299616552525258930575983132742),(740,138554573168861),(741,3514703),(743,1139541563380875469),(744,1117024663345430617),(745,4624936612328326437093035213947016),(747,76171514204273961841918163),(748,8929066404872709161106),(750,3514711),(752,139104530301141),(753,1080944184179867760),(755,309521583996816496009782427728),(756,76171182144862937690120394),(757,16175161566),(758,614091105974102072920221810888),(759,1085494517078286505),(761,702641815480746012),(762,1117010367815032890),(765,73752592536779443454320793),(766,132504104607774),(769,138555109621880),(770,138550947733519),(771,1058448728514674830),(773,1135035758756839558),(777,3481969),(778,15302287528),(780,1040428282691272873),(781,138554707419358),(782,16912810099),(784,136355885326525),(786,1896081971361808440),(787,13208413754460270772294),(788,106114617516185),(796,16912957518),(799,138552827338838),(800,15302197415),(807,824251650810216583),(809,136902150856734),(810,8486322008206566809616),(813,923349533773119624),(815,12214345782),(817,11275534360),(824,869297543762387097),(826,15704850538),(827,136904835916003),(833,131947905556510),(837,31131869222130632009891854),(840,1085494517749383337),(869,100949475365906288218857486),(870,819735405792378934),(874,864771402066083904),(876,80273610948686),(877,1071986469458231435),(878,71939646596776408078729384),(880,1376352),(881,16175128798),(885,116009685147786),(887,16912810108),(890,106115422896285),(892,105557411618831),(894,1058448728716075162),(895,126449676247070),(896,1135033562417520711),(899,123615100291544634567647238),(900,1090000867967975594),(906,1035927975088218151),(912,12215189558),(924,138548935098393),(949,129207784300683),(952,31435871654537908059422734),(955,121506505072786),(957,127243907148985244444270679),(958,138554572169328),(959,138555109081203),(962,1135024762164027481),(972,15436415078),(975,1071982067385172110),(981,864771402066083937),(982,1572942),(983,1035945574924869696),(988,1139532765609566362),(990,12322934001327489499206),(991,125359158403281),(992,3383655),(993,121508719665298),(994,12483625075),(995,1117019159009239136),(997,3449209),(998,126456722931809),(1001,1026940026482163865),(1003,13872496542763753201752),(1004,3088719),(1005,36573843430029008950460454),(1006,133605092835482),(1007,3481959),(1009,106115422830749),(1010,1026940026280878283),(1012,11142297321521979711530),(1014,12322888959833724805134),(1016,105564391350303),(1019,1094477525801844870),(1020,11437526296992653131814),(1022,1139543212648169641),(1024,129208119345182),(1028,851266649557827642),(1029,65289816381322892860866696),(1030,8670969634720803414173),(1031,3514721),(1032,3481935),(1033,132504104665257),(1035,3449143),(1036,138550948528144),(1037,999917878961627271),(1039,1134987379708313724),(1040,80273610948704),(1042,15705047146),(1044,3383607),(1045,36574286156372784414244886),(1046,2810167),(1048,3449175),(1049,12322785372643577421855),(1050,3383639),(1051,3088727),(1052,1292563332980850710),(1053,26599578134329822517215302),(1055,139103523545288),(1056,29319845722928921377816598),(1057,1116998272918749241),(1059,34156139369251542462447686),(1061,136902151102633),(1063,124807523197081),(1064,16309330098),(1065,1139516821147631770),(1067,8781708627814328426662),(1069,1139547611231699122),(1070,1573020),(1071,3383631),(1075,2941271),(1079,1139543212648112304),(1080,923324245609709708),(1082,8781492448984833335435),(1084,1035930179346415643),(1086,118761685926038),(1091,65289669010057027776749704),(1092,16624574905800796888285198),(1096,13208332681418425950255),(1097,1071985919098314891),(1099,10551893420373029634070),(1101,1139544862318485724),(1104,999917328333758611),(1105,139102985822317),(1106,16107405424),(1107,999920077649698963),(1113,118211661447347),(1114,1876160),(1115,1139544860908806301),(1116,3449191),(1118,1121521666105114777),(1120,133055068422323),(1121,1053964373361049804),(1123,5132066197314535769344030648262835),(1126,8781492448984833540251),(1129,1094477526070509718),(1131,1094477526070542490),(1132,71939720181062681064751242),(1137,1139539913240846490),(1138,1094498969164882074),(1139,136905573990569),(1140,999917328870744214),(1142,1139516821147566234),(1143,122059885224090),(1144,136902151110809),(1145,1099011915513651410),(1149,1139532765072941213),(1152,12214255641),(1154,13577312604388730871887),(1155,1071983720075436198),(1157,106114684625049),(1158,106115221495953),(1159,132502963740840),(1160,106114214731921),(1161,139101174431901),(1162,11437373169657520209951),(1163,15772475607),(1164,106115422945437),(1166,1094478076094660755),(1171,9335151511563212128460),(1173,9187550532427432263849),(1178,8781704123664945242278),(1181,1121523865061171353),(1182,73450914551760238665187532),(1189,1139540462862344349),(1190,1089974476467519658),(1193,8597155617034575487126),(1195,8892402627248079315142),(1197,1085498367919333575),(1199,2908499),(1200,623996742166823858302160109778),(1208,114912589840528),(1209,8412715216039937900698),(1210,100957481266335730660638790),(1212,9187451419145870164113),(1215,8412715211641354518682),(1216,8966135548799832473746),(1218,1949911),(1220,8486502191235264069766),(1223,1058467972988231819),(1224,8966135551548611543186),(1226,139101174456473),(1228,1058466872805515403),(1230,71939757254709658328088714),(1234,15503966383),(1235,1135033558256771143),(1240,1071982067452338344),(1243,9664061455),(1244,1376286),(1246,12886278208),(1247,1085464278964977830),(1248,8781690634858845749382),(1252,1071958427885191337),(1254,7969898747490334834823),(1256,1053964372689502346),(1257,74962256325246109491724454),(1262,6493956555211755569288),(1263,1139544862251368636),(1269,788210208870621214),(1274,1058467972987986059),(1276,111225640025577860217970735),(1277,132503030603806),(1279,139100771664029),(1290,999920077649698973),(1295,9298276032309361516649),(1308,8412715216039937974426),(1309,1859752),(1312,1121502422705234089),(1314,999920077112828061),(1321,68916963067816319242567830),(1323,999920073891242123),(1329,71939609680763665520074886),(1335,122608969900166),(1336,824254950418882710),(1346,1094500068206264470),(1347,133605092892873),(1349,12322780866295170981919),(1356,6442835983),(1361,968367938397724810),(1364,16711983320),(1366,106115489980561),(1369,1139539910891790493),(1370,123617129618052973334986786),(1373,1094496770007195795),(1375,8781690634858845749391),(1380,16175055023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fa127c6150639 0x93a128c6790a42 0x15241008aa91256 0x1142100c31d0832) (w 0x17741d182db0602 0x7dc06a89150b42 0xc7410f85490ac6 0x11ba0fbc25900ba)) (q (w 0xbe423d424f8026 0x11c1278a3b031e 0x10642a4851703ee 0x136c21a801f0452) (w 0x19dc1de831d0402 0x80426d85890402 0x22dc42e41f7863a 0x11e02384f5049a))) (q (q (w 0x944009836111e1 0x158c1cb837b02a6 0x7c0fb8427008e 0x206040866a808f) (w 0x53c2b8858d035d 0x7de10588f0835f 0x80610387f10105 0x7202ac26900a9)) (q (w 0x138400e424d86e2 0x956272801c84a3 0x7212bc4e70039 0x1fdc00e4265884a) (w 0x9b626d801c84d7 0x7213ac4df0039 0x1344119427789b2 0x9fe27a801c8467)))) (q (q (q (w 0xde2145c36f0039 0xddc00e428f89a2 0x8a6114801c8523 0x72118c4d10461) (w 0x8b400e429589ee 0x8ae115801c845b 0x10a214dc7dd0039 0x239400e429f89a2)) (q (w 0xa9e2cc801c854b 0x72092c1250039 0x258400e42ad91a6 0xade2f0801c855f) (w 0x72165c5b50039 0x13442ec42cf9322 0xb76268849885a3 0x72178c93d0039))) (q (q (w 0x140400e42f3923a 0xbe642d801c85eb 0x72078c0f10039 0x260400e41a18342) (w 0xc06543801c85f7 0x1c22182ca850039 0x2aec00e430989a2 0xcc6268894c8633)) (q (w 0x186a079c0f30039 0x23cc00e433789a2 0x8d626882348673 0x7219dc4d108fd) (w 0xf2400e40bd817a 0xd06268844c867f 0x175a143c2870039 0x235c00e434f89a2))))) (q (q (q (q (w 0xd76463801c86b3 0x29a1b3c3e10039 0x13442b640a789a2 0xdbe428801c86db) (w 0x72190c4d10641 0x8e400e41938326 0xdc6268857c8473 0x720bcc4d102f1)) (q (w 0x54400e43778ad2 0x126024801c82a3 0x7200dc01b0039 0x50c00e40c7818e) (w 0xde626888c08287 0x720c1c1830039 0x5ac00e40cf819e 0x76023801c82d7))) (q (q (w 0x1aa2023c8390289 0x147c3934387829a 0x1a1c1c387188727 0xe660b08710870f) (w 0x1a1c1cc81cd06e1 0x199a1b8c3930e32 0x2cc14781530fa6 0x104435483850272)) (q (w 0x1c9c47187b90542 0x5e428f80a7023e 0x2ce38c83710e3a 0x230c11c84bb06b5) (w 0xcfc180824d064e 0xd6e48086668473 0x1c421b8c4030c89 0xe660bb83938cbe)))) (q (q (q (w 0xad41c9439b8136 0x28e21cec387025a 0xe1438882b50256 0x42c17f82d90cbe) (w 0xe1c199871d073a 0xe6404940918122 0xcfa17fc39b0122 0x42405585470166)) (q (w 0x1c8401280230376 0x9452b86cc804b 0xad447881310252 0x30c06c865f0e22) (w 0xe1c17f808f018a 0x8c36640258e3a 0x1604080804f016a 0xe1c38e8091004a))) (q (q (w 0x5dc04e402585fe 0xad409983f6811f 0x197c388808f0116 0xe1c36680b9016a) (w 0xbfc0808023004a 0x3bc059829a8117 0x22c0048053009e 0xbfc08581010046)) (q (w 0x941ce809c809f 0x1c442bd8399009e 0xdc39040258cbe 0x1c82012c371004a) (w 0x9400983930c52 0x584398402586b6 0x256c4ab404f8d12 0x1e2c15486b88117)))))) (q (q (q (q (q (w 0xb6401c809c811f 0x1024048c21701b2 0x2ce0048067013b 0xb34252832f08e1) (w 0x64205ac2170a82 0xfbc05a808f0166 0xfc2059c41110ba 0x19c05986b5013a)) (q (w 0x21741f7808f016a 0x42a04ec0090822 0x2a059c4b90062 0x131408540b984de) (w 0xe5405985b90172 0xe405d40b3871a 0x2cc06c82d90122 0x23c04e86b507e2))) (q (q (w 0x21741f780b5042e 0x2ee05c82bc8167 0x4ce410814d0be5 0x24429e802313b9) (w 0x2ec03381330062 0x85c05a80b30322 0x27442e83ef011e 0x20840ab800e8047)) (q (w 0x8e2088022801f 0x67a033c6291371 0x154a047c02b057e 0x20d41a584810702) (w 0x2f405b83048123 0xb6204ec2cf0336 0x14c424f82b70116 0xdfc2a9408b84ca)))) (q (q (q (w 0xce01981008167 0x5f421a84b30db9 0x34c2cd40b5886e 0xac0d287c506de) (w 0x179a05dc17d116a 0xb8c1a585c50a5e 0x11e405a876f0f32 0x22cc11387a10b2a)) (q (w 0x166c3cd8363050e 0x10d430e852106de 0x1bbc45a802b0872 0x10cc3ce817d0176) (w 0xb5405ac0bb02fa 0x14843cd40bd916a 0x2ec37780bd095a 0xaea05ac0b502fa))) (q (q (w 0x2d43c540bb853a 0x2f63d58820816b 0x1eda069c8370a19 0x3c2dc41338f0a) (w 0x1aac0a98668801f 0x5f6117831c82ef 0x21c209ac1350571 0x47405a87d300c2)) (q (w 0xc07480ef01f2 0x6cc15e40618056 0xac00180e901f6 0x3ee05a800a81f3) (w 0x3e605a80f90015 0x3a407c80b90215 0x2d4030802b0006 0x136026813481f3))))) (q (q (q (q (w 0x1ce001812f00e5 0x102c1af83b10615 0x3d402680730276 0x81400981b50606) (w 0x2d407b82b50016 0x3a407c806101de 0xc72005c02b0006 0x3a4314801313ea)) (q (w 0xac14e822f0006 0x3e4005813101f6 0x9bc409400b823a 0xc074800b01f6) (w 0x2d416c400b8056 0x18605a87e4809b 0x20fa039c0b50fa5 0x2d415740e9816a))) (q (q (w 0x3605a800c81eb 0x1efa003c0b5000d 0x2d420540f7816a 0x4be05a88bc81f3) (w 0x185209ac0b512fd 0x2d44b9419b816a 0x69605a82e6833f 0x26c20d9c0b505e1)) (q (w 0x2d452941bb816a 0xaa605a857e850f 0x17b2157c0b50751 0x2d406c42bf816a) (w 0xb3e05a85d281b3 0x8ea16ac0b50f3d 0x2d4082423b816a 0xb6605a8640820b)))) (q (q (q (w 0x14ea173c0b50971 0x2d402442f1816a 0x1ee05a807a8093 0x23211cc0b50471) (w 0x2d41c4408d816a 0x2e605a80b885ff 0x22a04ec0b50139 0x7341cb408b816a)) (q (w 0x29044dc40b58706 0x14da0afc6ab02be 0x35408a43058832 0x14843b4430b8eba) (w 0xcbe23a84ff039a 0x7bc01382f714dd 0x6ec0c785ef0d22 0x11d4257831d05e2))) (q (q (w 0x2a2c3574027934a 0x1d7a178c5cb03df 0x93c37142f782b2 0x952013c32f004e) (w 0x18a4487424f8c42 0x54c3a1866d041a 0x121416b420d82b2 0xb5e25784610c32)) (q (w 0x19b2106c20d0ebd 0x1d7c106801302a6 0x1abc01387630bd6 0x1154183864a804f) (w 0xcf421f806d068a 0x176c40887df0686 0xb0c16080d5022a 0x9c3b0875d058e))))))) (q (q (q (q (q (q (w 0x7bc3ad406d8d5e 0x8361788600822b 0x18042e582c303dd 0xb1c37b8187088a) (w 0x1d6c01387610582 0x12c44c2806c804f 0x2242013c0270eb6 0x1aba036c2c70582)) (q (w 0x1b2178c74305ee 0x1ef43af420d841a 0x1d82183c5cb05ef 0x14843b184b300da) (w 0xb0408a85c71172 0x7343b4406d8586 0x54c3af406d80da 0x45600986af0cda))) (q (q (w 0xbc408a806d0a95 0x8343b0406d8dee 0xb0c160809d04ca 0x133c3b186f70482) (w 0x1b4395852700da 0x45618586ae80db 0x4542ed881103dd 0x1bdc16182c100da)) (q (w 0x219c08a406d8eb6 0xbda0f7c7670c4e 0xc1c300420d9022 0xb0400f87670c4e) (w 0x1d943b082c70586 0x29a17bc75b004e 0x14dc0364305860a 0x68413f8768865f)))) (q (q (q (w 0xcbc3b184270a42 0x22e43138767060a 0x10643af87bd0b8e 0x1b416382c30582) (w 0x1d6c01387650ec2 0x1d7c0b0868c8343 0x741ae43058822 0x1d0c18281ef063a)) (q (w 0x1d8c29087690372 0x9c3b282c70582 0xb04183401d80da 0x1d6c01387650586) (w 0x171c418811483df 0xb0c30380690686 0x68417b875b00da 0x7bc30084450302))) (q (q (w 0x4563b082c1058e 0x72182c5210ec6 0xbdc0d08761022a 0x81c00685a8803b) (w 0x7ac086864b04f6 0x1dac25a81c7092e 0x7414f80a7044e 0xc143b481b90e86)) (q (w 0x180430b84450302 0x1d843ad82f703de 0x9c3b282c70582 0x8342ed401d80da) (w 0xb0c16086af0616 0x12dc4c280270eca 0x763ad806d003a 0xbc2013c3111339))))) (q (q (q (q (w 0x7600e87130056 0x1a036c0d90995 0x54c3cb410d8756 0x147c0d0c6c5022b) (w 0x207c29980e106da 0x6e628f83bd0832 0x17ac05385c90921 0x6e40e58315131e)) (q (w 0x29c25982350832 0x7be0d0836c8373 0xdcc0d2820d81ba 0x147c11a81b90242) (w 0x207c07081ee834b 0x89e28f83730373 0x8340dcc51f0371 0xef443e420d8a3e))) (q (q (w 0xc44157834684f7 0x10641dc82e9009a 0x29c13d836b077a 0x9ec1b9881f0a3e) (w 0x202a106c51f041a 0x52433f865d0062 0xb4c0a3c6a1028e 0x1320a4c51f077a)) (q (w 0xedc1dc836b05d2 0x47c1de84190292 0x147c11a86c50242 0x38439c836c8293) (w 0x48440f814904f7 0x147c11a820d023e 0x72c09182d08243 0x8d405381210012)))) (q (q (q (w 0xc542f584c88243 0x9a41e841238396 0xee40168007021a 0x29c091881f01ce) (w 0x69414f851f0832 0xef409080e5046a 0x1a840a586c4805b 0xac3ac802d023e)) (q (w 0xb628f82350242 0x1b1428f802b06ad 0xa1c21640e58a3e 0xa5c16880b706f2) (w 0xc4407282350832 0x147c1a340e7814e 0x39e11a80e7023e 0x29c18483370955))) (q (q (w 0xd1a086c41901ce 0xc2428f8335101a 0x106411a80e7014e 0x6e41dc40e7821a) (w 0x16cc1b5804d05d2 0x8d40e581710832 0x7ba086c0e7014e 0x1064450810d00e6)) (q (w 0x5c2086c51f046a 0x72c20c88a104f6 0x147c07380a7046a 0x10644508171028e) (w 0x39c05382350396 0x147c362810d05a6 0x10641fc8235023e 0x89c29983408243)))))) (q (q (q (q (q (w 0x22840b885b3059a 0x39c05382350396 0x48608681210832 0x484298834f053d) (w 0x106445081710b66 0x39c05382350396 0x17ac0534121821a 0x61c1e781e68247)) (q (w 0xffc40686a0828f 0x163c407841f02ba 0x261425987a9028e 0x48c3be87750696) (w 0x4841ed879706da 0x6f40728727005a 0x147c20c81c7002a 0x43407380a7046a))) (q (q (w 0x10c455a8608821b 0x8cc37a83468243 0x147c20c88a101ca 0x13543124123846a) (w 0x9740f3859d0b16 0x394393802d079e 0x39c0e38015037a 0x4343bf80a7046a)) (q (w 0x51e28f81230eb2 0x78c07584611475 0x14343168591079e 0xbb4228845308aa) (w 0x6040c387a90966 0x540de802d028e 0x10644508171038e 0x39c05382350396)))) (q (q (q (w 0x1c9c091875904ba 0x4343bf851f01ca 0x80a016c51f0eea 0xcb43ac811f0466) (w 0x39428f823502b2 0x3ae28f8797000a 0x45433f8aa3050d 0x3ac40f842d06e6)) (q (w 0xc4411a81cb0832 0x147c053802d01ce 0x1c52016c51f0d8a 0x152442b403d807a) (w 0x3ae12683ba81cf 0x2292086c1ab05b1 0x16c3a941158232 0x4543dc82428247))) (q (q (w 0xa5a0a3c8a50522 0x1413581d50916 0x45414883fd028e 0x45400489d10012) (w 0x5260ed81478522 0x244c1f789110431 0x96415982610cf6 0x1c8c0df87230f62)) (q (w 0x1afc3c0821f0456 0x106400f85d10f62 0x52412184eb028e 0x19ec42782b2834b) (w 0x9142d3850b002a 0x176c41a87df0c46 0x1ec412080d501da 0x5643a941b98842))))) (q (q (q (q (w 0x1e9c0dc87230056 0x13ac0d281d504ca 0x1e443c087730522 0x7c2e8845b0d7e) (w 0x6960a384190292 0x1f7c48a8505087d 0x3b42ef85db0b46 0x117439180d50372)) (q (w 0x87c11584210f4e 0x69412a82510672 0x7c22d87b10ba2 0x1e043c886bf0292) (w 0xa440a384190ee6 0x51c0e6877c828f 0x9040a382b30462 0xd4c269850a8293))) (q (q (w 0x168441485dd0c46 0x1ec42e88149122a 0x1e0435f821f028e 0x55c32c41498832) (w 0x1d4c0d7801303ee 0x52435f879100b6 0x1c8c2ba84ec80b7 0x14004814700b6)) (q (w 0x526276814680b7 0x1a6c3c881610ea5 0x1df43dc81cd02c3 0x45405f805b0292) (w 0xcac0b0405b828e 0x1df402d811510a6 0x374143405b828e 0x51c02d84ec817f)))) (q (q (q (w 0x600e800080b7 0x156208ac01d0aad 0x742a84147803a 0x58600e87068293) (w 0xd52051c01d0145 0x7404841a5803a 0x24608f8358803b 0x262005c0090015)) (q (w 0x55c04440998322 0x1d620c8c819012e 0x97c3ac41b982b2 0x54c0ac865d0cfe) (w 0x6fe3cb86c502ae 0x196a0edc24d07ed 0x1f40aa41ef8062 0x55631484ee80fb))) (q (q (w 0x1aaa0fbc26505f5 0x1b12101c72902b2 0x28ec22441b98372 0x7260e486da841b) (w 0xaec10583af00cd 0x31402642278c52 0x8c606683f08457 0x25c046c11f0119)) (q (w 0x54c1f882310467 0x8d613c81788463 0x68c0a981630461 0xe5a0d1c6e102c7) (w 0x58c15e8271019a 0x10ac04e41a38346 0x2241518411067e 0xac20c8279046a)))))))) (q (q (q (q (q (q (q (w 0x8c405d87308463 0x1b8205dc1630346 0x2640b180bb0422 0x2c0bd40bb829e) (w 0xc9c09a416381c2 0x4b407f83d900e6 0x40409481090f86 0xdc137834d02c6)) (q (w 0x2ec20c82110606 0x28ec0bc809c81ff 0x1bd2096c02b0832 0x3fc09680ff0336) (w 0x26e40a686e081ff 0x101c14f412d843a 0x244409641358b5e 0x3fe07f80bb0347))) (q (q (w 0x3841738033000d 0x374005800e8067 0x2e07f83ef0176 0x9bc108c5731371) (w 0x47408c800e843b 0x194157423187de 0x40401d8231026e 0xcc005821d007e)) (q (w 0x3fc1f780bb0832 0xf6407089cc8067 0xdcc05c800e8077 0x41408182fd076a) (w 0x103c1ec803b0016 0xfbc05d841901f2 0x17f2019c03301fe 0x3a01dc2130ae6)))) (q (q (q (w 0x242c007c00701f6 0x2ec01980c30076 0x1e5a01fc0ff07de 0x58c4a9406588be) (w 0x3c1ed893b04e6 0xfbc05d80330186 0x384005410181fe 0xc4c157400b8176)) (q (w 0x24642958190820b 0x3a0b1c0ff07de 0x3fc1f780c304de 0x3e05d803302c6) (w 0x149c3b882db01d5 0x106403581ff030e 0x1e3439886510016 0x1ad41c189170f8e))) (q (q (w 0x2ec0078065132a 0x1e4407f802b004a 0x1b82005c101007e 0x3fc0058015013e) (w 0xaec137821a8017 0x2c113803f0572 0x3c03283ef0546 0xbd2005c0bb01fe)) (q (w 0x24a007c17502e6 0x1ca019c09b0666 0xcfc237858303de 0xfe0c180f10016) (w 0xfc07c83d908dd 0xfe005885d01e2 0x11bc42e838f01f1 0xfa032c00b0832))))) (q (q (q (q (w 0x217420c811f02f2 0x14840df406b8016 0x106440682a1104a 0x4ec0bc800b10ba) (w 0x1064039806300d6 0x160c42e8065007e 0x221a01fc00b08de 0x18c026800705d2)) (q (w 0x19440d809480cb 0xfc0818109018a 0x21742c180e10062 0xfe005841908de) (w 0x1cc2032c7cd0f19 0x2c2c1406b8406 0x24c018846e8127 0x6c400340938016))) (q (q (w 0xe3c02680330212 0x38408180c51036 0x106442e846f0126 0xfd2049c00b0b06) (w 0x24c1ea806101ee 0x1064005803f08de 0x1cc190824c812b 0x1064005846f0126)) (q (w 0x3dc42e8a45012a 0x11bc04983d500c2 0xfe20c800b007e 0xdcc08c8223037d) (w 0x186005885d0832 0x52049c1b90f2d 0x27e43a4409583d2 0x2a204fc45706ca)))) (q (q (q (w 0x13e0bc8527009e 0x18441283770179 0x217403585230a52 0xfc0058419009e) (w 0xc04029802e80c3 0x2fc07c80bd0072 0x9340ed829b11de 0x11bc01f8419023e)) (q (w 0x184005858310ba 0xf640828072805f 0x184237811b0832 0xba029c00b10ba) (w 0x217408d800905a2 0xd42004c0610016 0x160c07d800901c6 0x26029800b08de))) (q (q (w 0x106429088fb0125 0x2094005885d00c2 0x18400481cb00b2 0x6c416740098016) (w 0x4dc0068037069a 0x2f408b80dd0186 0x11bc030803f0012 0x26005858310ba)) (q (w 0x2f417f80370019 0x160c004805f00c6 0xfc005846f10ba 0x2e0da80328013) (w 0x19d2017c4a30249 0x195c33c80339222 0xfe35e815702a6 0x2092029c2cb02f9)))))) (q (q (q (q (q (w 0x6d4228403f807e 0x16fc18740618352 0xcc32b40018002 0x7b2019c6bd02ae) (w 0x61c122824b043e 0x2a6208869280e7 0x1a0423780cd0465 0x22205dc15d02a6)) (q (w 0x11bc04c80cd011a 0x20604080bb8176 0x2fe04080cd0131 0x20404c808d0339) (w 0x6fa040c0bb017e 0x1b8205dc51f039a 0x2040d7814f0ae2 0x2acc035408188de))) (q (q (w 0x29c28f8527037e 0x82416b40bf90ba 0x86416285e2818b 0x4a02dc54900b6) (w 0x6ea05fc081017e 0x2702066c20b1222 0x10642a4800705b2 0x2fc31487c481bb)) (q (w 0x2fc05d80810026 0x15602a80808177 0x1064104850f0881 0x1524107806c817f) (w 0x28ec06e40e1856e 0xd24067893481bb 0x10642a4818f040e 0x38e04080130176)))) (q (q (q (w 0x14fa075c1a702f9 0x129c1d380f18822 0x9b40308a6f059a 0x298c0ad8113019e) (w 0x1524134842300aa 0x4c0c784190176 0x31413e40558102 0x63c05d841904ca)) (q (w 0x249a062c0810026 0x29bc1fd82cd04ee 0x7c4001811d00b2 0x2ec20880eb11b2) (w 0x9f442e80e300aa 0x24d40308419017e 0x204009818f018a 0x3141d380dd0a92))) (q (q (w 0x75202ac01f01ba 0x28ec0cd820d07da 0x7aa02cc0bb0a92 0x1524103837502e2) (w 0x36c2c180810026 0x16453884230316 0x92030c0810026 0x127c07040bf81aa)) (q (w 0x31604080130176 0x2ec29c848301e5 0xca43ec849c819f 0x17413187ad00ca) (w 0x31402a805b0832 0x33c07884eb061a 0x30c09c829107f6 0x81c1ba817b0232))))) (q (q (q (q (w 0x4c2c183490176 0x18402c84110102 0x77c1a140e190ba 0x20ac2d8885f0562) (w 0x18b431180bf05c6 0x1e5438c88430f8e 0x1d2435a878d0eda 0x3c427580e1047e)) (q (w 0xfec14c830d019e 0x104408c80c30272 0x16c0bd829110ba 0x164103834906ea) (w 0x4c2a48583018a 0x15420c805d0102 0x1aa02ac0bb00c2 0x7c02a81bf0a46))) (q (q (w 0x64c1bd4055847a 0x63c103834901ce 0x21742c1804b01ba 0x20400980550176) (w 0x1b540a181f480b7 0x8044de88750692 0x160c025854902b2 0x15405d885d023e)) (q (w 0x752025c0810026 0x9ac0a18291084e 0x81c1a48875017a 0x47c02d804b0dc2) (w 0x152402a885d0b06 0x12e04080130176 0x20400985490199 0x148401940558096)))) (q (q (q (w 0x16e10581ba8067 0x18a416f80590639 0x4c05d884f01e6 0x186025802b0102) (w 0x1ddc2e48019020d 0x1dac0e482751332 0x6b437e807f01de 0x69c07388cd031a)) (q (w 0x1ec4e48671040a 0x2ec2a481c700b2 0x12c20c81cd0056 0x18402a80810026) (w 0x4c01980b48027 0x1840e681bf0102 0x51c2fc40138096 0x4c29b401982fe))) (q (q (w 0x1444df81d10067 0x12e10784af0332 0x6da028c0130bd5 0x9941b389070456) (w 0x4c56440558092 0x186019801480b3 0x1ae25980130a95 0xa94145815103ed)) (q (w 0x29a03dc01304ca 0x12c00a407f80d6 0x2ee00989a48097 0x1ac17540c5802a) (w 0x33e02c8014819b 0x37644d82770b5d 0x4c24f8413057d 0x25c406e83f481c3))))))) (q (q (q (q (q (q (w 0x21bc00b806d01d2 0x4c24f82b7095a 0x3840748238802f 0x376009824d11d2) (w 0x32406e80bf00b9 0xc6c022800081bb 0x362000c7ed0686 0x11624f87fd056e)) (q (w 0x17542e3883106f9 0x4fc08881610002 0x2402e82e3027a 0x1dc406f82ee8003) (w 0x6c400a810900ea 0x88c09381f3040e 0xe8c1d283bd06c6 0xb8c2c1846f0062))) (q (q (w 0x4c004805d00ca 0x540b7809a81b3 0x15e40a2889700d2 0x11bc01880d90bbe) (w 0x18ac3eb40698b06 0xc342a180cb09d6 0xd8c11183f50252 0x32e009800900ba)) (q (w 0x184c29f8497013d 0x154c2e285db09d6 0xd4400a83bd0196 0x50405f864f0a6e) (w 0x2f42c1846f0192 0xb8c42e82cb13ea 0x27e009800900ba 0x183429f84eb032d)))) (q (q (q (w 0x171c42f84970f96 0x65a05fc33d108e 0x184c31184bd1146 0xd8c1d285db106a) (w 0xd1405f830d07ea 0xb8c000809f00d2 0x194004805d0eda 0x1cc429486df04c6)) (q (w 0xb2c4fa80bd0022 0x1b8402287910f8e 0x160c42e814b0152 0x56402780890706) (w 0x26f2008c013019a 0x743bd4069808a 0x761e2860d0c22 0x4ac2e283630445))) (q (q (w 0x17429f854509d6 0x3f400984110012 0x2c425e81f3092e 0x1d4c0b28457003a) (w 0x27d436a803100d2 0x6c04984110596 0x1ebc02784e30a46 0x217439486d30e8a)) (q (w 0x160c23780cd0e9e 0x443ab8749078a 0x46009800900ba 0xb5200dc47d0e59) (w 0x17a41fc409f8ade 0x27e25a809e8153 0x92a058c03f0705 0x9a05ec1e70502))))) (q (q (q (q (w 0x241c4e0804d0006 0x1ec04e80bd0302 0x14a405884b304ca 0xb62013c0150056) (w 0xb2c4fa86d9032a 0x18ea04ec0130822 0x14d402440bd82aa 0x81410582108093)) (q (w 0x16c10840bf857a 0x2ac04d405b8c52 0x274c1578031036a 0x241c4e08abf0896) (w 0x5e414640318026 0x26e00985270e62 0x1e3a055c2e70569 0x14a4058403f807e))) (q (q (w 0x2a600980a88163 0x9640ea86eb0211 0x6041258249043e 0x6cc02689070072) (w 0x99425983150622 0x16442d180268197 0xa9c1b183530bbe 0x9406a86050266)) (q (w 0x26c004805d0056 0x9e291801f002a 0x4fc14182851111 0x336004805d01aa) (w 0x11c0a282810441 0x2a6404e81f8808f 0x604066804700ea 0x9c2e7804d120e)))) (q (q (q (w 0x17401280d500f6 0x12cc13280150012 0x2ec015809b0162 0x1ec298804c804f) (w 0xc0c006409d84ca 0xb9418e8809045e 0x5dc146802b0556 0x9c39881570c8e)) (q (w 0x32c4168352801b 0x35407a80a906c6 0x23a054c2650966 0x2a41518303000e) (w 0x23e13284b30062 0x5444ce83f303ed 0x7c2fa808f1126 0x94004805d00f6))) (q (q (w 0x5dc0ab86470056 0x9942598731051a 0x1ee013809b001a 0x1ec10b81c10139) (w 0x191c04d802b001a 0x2694013873102ae 0x10444a5400d8026 0xda43148798804f)) (q (w 0x9cc138866280f7 0x5b400c408f817e 0x1ee006807a8033 0x7c30183910d3d) (w 0xd2c0c480568137 0x17431c86ed0002 0x4fc29185270012 0x6ec13780988003)))))) (q (q (q (q (q (w 0x82c55680bf0546 0x90c50f800080af 0x12d403d80bd00ae 0xac01280b108ea) (w 0x55c291801f001a 0xc0c3cc400182a6 0x21e4235807b8546 0x334345865506d2)) (q (w 0x340ab8001002a 0x94004805d01aa 0xa14141813f0056 0xcc34580148003) (w 0xa0c14280010f1a 0x354058800d027e 0xac012800900ba 0x143455a85c28003))) (q (q (w 0x204431181d712ea 0x20d42618841064a 0x741a589050bb6 0xf1438086390746) (w 0x1bb450f850308d6 0x2f404d80570486 0x11d40ab814d02a6 0x94004805d01aa)) (q (w 0x3425a801f0056 0x15c02d814e8067 0xce25a80330112 0x3432a89b7008d) (w 0x94004805d01aa 0xcc00a80010056 0x55c05885270a46 0x11ac03d869680af)))) (q (q (q (w 0x1b6203dc00d06d2 0xb2c4fa8303000e 0x19bc34784110546 0x11c03a80130c0a) (w 0x54c02b807b030e 0x2402e80d5029a 0x54000802b004a 0x2c429385230066)) (q (w 0xbbc54c804680af 0x4019801500ae 0x9406a85270a46 0xac058800900ba) (w 0x4c5648001801a 0x18140c3804680af 0x374023407588d6 0x16400a82ef1532))) (q (q (w 0x127c0138693021e 0x3401587190112 0x4058801f0a4e 0x1a2c03d8654808f) (w 0x4fc1418285019a 0x3540a68157001a 0x11c012800900ba 0x11e02b80150056)) (q (w 0x1d400b82170075 0x17406a8527001a 0x5401580250012 0x11c00080b100ae) (w 0x14b401980148003 0x188c48288330652 0x176c41a86131022 0x1cb400d80ed05c6))))) (q (q (q (q (w 0x3439b873b08ae 0x17406a801f0e7e 0x5e4015870f0012 0x4c0008731051a) (w 0x1044165822e8037 0x5e400d83a7063a 0x4398802b051a 0x8dc2aa401b8026)) (q (w 0x92c12481d3014a 0x79c0f28897030a 0x177c2c885790b46 0x61c39683c301da) (w 0x16c06a8179002a 0x2402e828d02ee 0x1cdc3678733095a 0x1cc4015870f001a))) (q (q (w 0x6c000801f0e7e 0x8c029400d8026 0x341d380a7051a 0xac00087310036) (w 0x5242b340018026 0x419d400d80f2 0xce00983fc8037 0x67a01dc013114d)) (q (w 0x4c4c440478026 0x15e0098a1480a7 0x123a02cc0130631 0x4c010405b8026) (w 0x1d600987b88043 0x30203cc01313e9 0x4c406407b8026 0x26e00988fa8113)))) (q (q (q (w 0x52009c013009d 0x77436e404f838a 0x2960ee81ce813b 0x52054c3610029) (w 0x20c00a40bb93d6 0x1ee03d80148107 0x52033c0670029 0x77409a40bd82be)) (q (w 0x1f603e8014817f 0x5200bc1dd002d 0x23c00a409f813e 0x564258014811f) (w 0x482060c00900b9 0x61c22187db063e 0x75c013809900ce 0x7448284c3092e))) (q (q (w 0x14ac35886ff0d06 0xf1423a86b70d46 0x1b0c35f84570182 0x435a801b0d76) (w 0x11200dc001012e 0xefc0968067017e 0x1ad424f80270132 0x400d80970002)) (q (w 0x435580b1003e 0x1aa400082c900d6 0x28a000c0010056 0x203c20f80c10166) (w 0x188c315885f106a 0x30200dc4570a1a 0x1ac4341801b078a 0x1ad435186bf0676))))))))) (q (q (q (q (q (q (w 0x4413386bb0d86 0xcea00dc2410002 0x1b2013c0010022 0x127c256858313f6) (w 0x6c013849f056e 0x4404b80010022 0x257c112401b8002 0x142c0bf80d10702)) (q (w 0x188c12283a3073e 0x168441487df0bba 0xf2c06940278b3e 0x26e2022c2e302ce) (w 0x1054017406792f2 0x6a017c0c7025e 0x5ac2fd401b803e 0x1b614a828b07ba))) (q (q (w 0x27200dc06b0035 0x12cc03b8367035a 0x434084407784ca 0xe2c061828e813b) (w 0x28e20880750272 0x6c00080110591 0x74404a401b803e 0x2ec041807b013e)) (q (w 0x6c01280050006 0x130c009801c8007 0x1a0c010800303fa 0x9406086b50b06) (w 0x1ac435686a30036 0x4436186bb08ae 0x4c40040038002 0x400882c90002)))) (q (q (q (w 0x400886bf0006 0x1ec03e4003803e 0x25c00b82c8803b 0x1ad400e805a802f) (w 0x1aa436180030b06 0x7600d80010022 0x742c1804b0005 0x6c00080110d52)) (q (w 0x27ec00980168037 0x4400d80030b06 0x9e4000c01f0002 0x1d424384048007) (w 0xa8404d832b0822 0x4642e8001023e 0x23a009c7e30001 0x72c000401782a6))) (q (q (w 0x7608f80008037 0x200fc29d0001 0xa8400040218526 0x16e14b80008097) (w 0x203ac0030385 0x13c000407b8452 0x1f61168000809f 0x2041c2890001)) (q (w 0xec000408f855a 0x25647680008077 0x204bc2f30001 0x27fc000405780ae) (w 0x2c60b48000813f 0x202cc0590001 0xcc400040b39232 0x2fe16880008177))))) (q (q (q (q (w 0x2061c1cd0001 0x22400040c783ea 0xe00180bc8113 0x2048c0910001) (w 0x234000409b8136 0x23603080a68003 0x9fc17c808313bd 0x460618010817b)) (q (w 0x2a404180ab0cfd 0xc74290860b0342 0x13c030803f018e 0x1484049404f8022) (w 0xfc008804f0107 0x14841a3401180c2 0x4e01f80c30026 0x13e42e809f0105))) (q (q (w 0x18401f80110026 0x2f400a80828023 0x2d2009c03f0552 0x4c0278003002e) (w 0x109c046803f0022 0xe06280cf00c2 0x46148824f00b1 0x1972009c01d10b9)) (q (w 0x1df439387a900de 0x56016863f0a3e 0x244404c801f0475 0x30c00182a9002a) (w 0x287c1308044802b 0xdb439387a90eea 0x24443bf851f0efa 0x16c05b805300ba)))) (q (q (q (w 0x5e04a80bf000a 0x287c4d381ff0109 0x147c3be865d0eea 0x14c02e8017136e) (w 0x66c0028379016e 0x25400180bf00b6 0x9bc1234005802a 0x239c2368046802f)) (q (w 0x9c401d82dd0a2e 0x2fc02d819b06f2 0x1600a80050176 0x7840f187e90079) (w 0x12c051401583fa 0xb6237800910ba 0x24a01dc1bd00b5 0x16002851f005a))) (q (q (w 0x160028051014d 0xe9201ec51f0125 0x4c016403f80e6 0x2c40fd86e0805b) (w 0x147c1964045825a 0x1fc002801d0186 0x1fc0098004808f 0xb40724005808e)) (q (w 0xf2002c0050056 0x15c40224013805a 0x9c405983ee805b 0x4b2016c045005a) (w 0x53a01ec3ef0ae2 0xf601e86530162 0x1400980c3097d 0x4e256808b000b)))))) (q (q (q (q (q (w 0x222016c02d0079 0x14017403d881e 0x6543d5402f8102 0x104403c803100b2) (w 0x160c0048081003a 0x14132885d005e 0x1d244de80130966 0x5943d7883a8027)) (q (w 0x1a41b1830d0f5a 0x2420880570136 0x3043a483c50b06 0x1442e802f04c6) (w 0x127c01185448063 0x4e00980308047 0xd9c55f800b00a9 0x12cc00282650102))) (q (q (w 0x274056810a8017 0x1b8400581950356 0x204001804900ee 0x8c01785830012) (w 0x2e002885d0096 0x27e426183230349 0xb842cf83c10c26 0x157c1248565015e)) (q (w 0x2c03282ef0f8e 0x56412e81fd0f12 0x160c04380d50026 0xbc13180c1004a) (w 0x217402580230246 0x104006400b8006 0xb8c2c881e50fd2 0x1f6c31680d701a2)))) (q (q (q (w 0x61c22b84f30aca 0x1aec13381fd078a 0x1a8c35688010d6a 0x98c01181230016) (w 0x2174001804b005e 0x942c18087000a 0x22e401f400b8182 0x171c2d1800d9062)) (q (w 0x1be43d786cb0b9a 0x30400480030f5a 0x30406a80650e92 0x48a009c02500d6) (w 0x4e009802380a2 0x7942c588170019 0x3043d68a9905c6 0x30406a81fd0006))) (q (q (w 0x4c0ac82ef004a 0x8c001806b00ca 0x15c0ec8014801b 0x8402d8131037a) (w 0x1b402680390216 0xf4097801d0006 0x1440086ff0102 0x204426680328027)) (q (w 0x92c021859f06c6 0x87c12d8012802b 0x1aec0c38081002a 0x200437f801d0006) (w 0x3240334013800a 0x1ab406081230026 0x217401e812f004a 0xa44dc40138102))))) (q (q (q (q (w 0xf409787ad0026 0x1ad42c1885d0102 0xec0f34013801a 0x5610f8003030e) (w 0x13ac1b1842104ad 0x22e42858035048a 0x1400187cb1062 0x188c278850a8043)) (q (w 0x9142cb87c100ea 0x140018019022a 0x6403880148033 0x28406b80210b16) (w 0x9c3fc8249043e 0x11d400e87ad0dfe 0x1a8c005809310ba 0x200435d81870d5a))) (q (q (w 0x99c0018025000a 0x3040098263078a 0x5c2005c00d0d6a 0x3604080db01be) (w 0x34047810d04a5 0x1403d80910036 0x27a005c85d0016 0x742088215014a)) (q (w 0x2174001837b0096 0xc5a001c5830016 0x26c10a805f00c6 0x160c005804b0822) (w 0xc2b1885d003a 0x2e06180038016 0xdc00b801f0759 0x3c07d80b90606)))) (q (q (w 0xc015800501de 0xb4001400d8102 0x1f40088096801f 0x24340034005800a) (w 0x1e040800305ce 0x1600380050019 0x7404081a30005 0x24007800b000a)) (w 0x1400083ee800b 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,Z2341,Z3791⟩,⟨(R (R Z350 u79 79) u103 103),(R u61 Z1465 61),Z2730,(R Z3940 u79 79)⟩,⟨(R Z612 u80 80),(R u98 Z1837 98),(R Z3017 u90 90),Z4027⟩,⟨Z917,(R u34 Z2125 34),Z3496,Z4120⟩⟩,⟨⟨(R u65 Z118 65),Z1236,Z2488,Z3854⟩,⟨(R u1 Z420 1),Z1536,Z2782,Z3960⟩,⟨(R u109 Z663 109),(R u34 Z1916 34),(R u63 (R u61 Z3126 61) 63),Z4045⟩,⟨Z965,(R (R Z2193 u47 47) u59 59),Z3578,Z4150⟩⟩,⟨⟨(R u1 Z206 1),Z1341,(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨Z455,(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u64 64),(R Z3978 u79 79)⟩,⟨(R u16 Z729 16),(R (R Z1983 u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z4064⟩,⟨Z1037,Z2226,Z3668,Z1037⟩⟩,⟨⟨Z282,Z1404,Z2680,(R Z3919 u79 79)⟩,⟨Z547,Z1754,(R (R Z2959 u123 123) u125 125),(R Z4000 u112 112)⟩,⟨(R u16 Z793 16),(R (R Z2062 u103 103) u112 112),Z3337,Z4091⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2270 u112 112),Z3745,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1215,(R u109 Z2361 109),Z3817⟩,⟨(R u16 Z361 16),Z1478,Z2738,Z3945⟩,⟨(R Z616 u80 80),(R u98 Z1841 98),(R (R Z3093 u59 59) u64 64),Z4031⟩,⟨Z937,(R u98 Z2151 98),Z3538,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1274,(R Z2538 u97 97),Z3862⟩,⟨(R u1 Z426 1),(R (R Z1552 u86 86) u90 90),(R Z2804 u86 86),(R Z3964 u79 79)⟩,⟨Z703,(R u98 Z1936 98),(R u63 (R u61 Z3139 61) 63),Z4050⟩,⟨(R u82 Z997 82),Z2198,Z3613,Z4157⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1366 u31 31) u59 59),(R Z2641 u123 123),Z3903⟩,⟨Z512,(R u34 Z1723 34),(R Z2907 u128 128),Z3982⟩,⟨(R u16 Z779 16),Z2014,(R u127 Z3260 127),(R Z4070 u112 112)⟩,⟨Z1065,Z2231,Z3684,Z1065⟩⟩,⟨⟨Z300,Z1428,Z2691,Z3924⟩,⟨(R Z559 u79 79),Z1781,(R (R Z2964 u123 123) u125 125),Z4012⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2089 u45 45),Z3388,Z4101⟩,⟨(R Z1176 u95 95),(R u109 Z2307 109),Z3761,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1225,(R u109 Z2365 109),Z3828⟩,⟨Z395,(R (R Z1495 u95 95) u125 125),(R Z2750 u125 125),Z3950⟩,⟨Z630,(R u109 Z1886 109),Z3113,Z4035⟩,⟨Z951,(R u98 Z2158 98),Z3543,(R Z4137 u112 112)⟩⟩,⟨⟨Z172,(R Z1283 u90 90),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u65 Z440 65),(R (R Z1628 u31 31) u64 64),(R u127 Z2841 127),(R (R Z3969 u79 79) u103 103)⟩,⟨Z716,(R u98 Z1943 98),(R u61 Z3185 61),(R Z4056 u112 112)⟩,⟨(R u82 Z1007 82),Z2211,Z3619,Z4163⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1389 u95 95) u123 123),(R Z2645 u123 123),(R Z3909 u112 112)⟩,⟨Z528,(R u98 Z1737 98),Z2912,Z3986⟩,⟨(R u16 Z783 16),Z2028,Z3319,Z4074⟩,⟨(R Z1074 u86 86),Z2242,Z3703,(R Z1074 u86 86)⟩⟩,⟨⟨Z316,Z1438,Z2697,Z3929⟩,⟨Z565,(R (R Z1794 u97 97) u103 103),Z2978,Z4017⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2102 109),Z3460,(R Z4108 u103 103)⟩,⟨(R Z1181 u95 95),(R u109 Z2317 109),Z3765,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1230 u86 86),(R u127 (R u109 Z2420 109) 127),Z3832⟩,⟨(R Z403 u80 80),Z1500,Z2767,Z3956⟩,⟨(R u109 Z651 109),Z1905,(R (R Z3120 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨Z961,Z2166,Z3572,Z4142⟩⟩,⟨⟨Z185,(R u18 Z1297 18),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u65 Z447 65),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2855 u103 103),(R Z3974 u79 79)⟩,⟨(R Z720 u80 80),(R u98 Z1950 98),Z3221,Z4060⟩,⟨(R u82 Z1012 82),(R Z2221 u123 123),Z3637,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2653,Z3914⟩,⟨Z534,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2946,(R Z3994 u103 103)⟩,⟨(R u16 Z787 16),Z2056,Z3327,Z4078⟩,⟨(R u18 Z1094 18),Z2258,Z3719,(R u18 Z1094 18)⟩⟩,⟨⟨Z322,Z1447,(R u61 Z2708 61),Z3935⟩,⟨Z595,(R u98 Z1827 98),Z2997,(R Z4022 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2114 u97 97),Z3467,Z4116⟩,⟨Z1189,(R (R u109 Z2326 109) u125 125),Z3774,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1203,Z2343,Z3792⟩,⟨(R (R Z351 u79 79) u103 103),(R u61 Z1466 61),Z2732,Z3942⟩,⟨(R Z613 u80 80),(R u98 Z1838 98),Z3071,Z4028⟩,⟨Z922,(R u34 Z2128 34),Z3525,Z4121⟩⟩,⟨⟨(R u65 Z125 65),Z1247,Z2513,Z3858⟩,⟨(R u1 Z421 1),Z1542,Z2787,(R Z3961 u79 79)⟩,⟨(R u109 Z664 109),(R u34 Z1917 34),(R u63 (R u61 Z3128 61) 63),Z4046⟩,⟨Z966,(R (R Z2195 u47 47) u59 59),Z3579,Z4151⟩⟩,⟨⟨(R u1 Z207 1),Z1344,(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨Z486,(R u34 (R u1 Z1666 1) 34),(R (R Z2884 u55 55) u64 64),(R Z3979 u79 79)⟩,⟨Z735,(R (R Z1984 u47 47) u55 55),(R (R Z3226 u125 125) u128 128),Z4065⟩,⟨Z1048,Z2228,Z3670,Z1048⟩⟩,⟨⟨Z288,Z1425,Z2681,Z3921⟩,⟨Z548,Z1763,(R (R Z2960 u123 123) u125 125),Z4006⟩,⟨(R u16 Z795 16),Z2064,Z3339,Z4093⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2271 u112 112),Z3756,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1216,(R u109 Z2362 109),Z3823⟩,⟨Z382,Z1479,Z2745,Z3946⟩,⟨(R Z617 u80 80),Z1850,(R (R Z3094 u59 59) u64 64),Z4032⟩,⟨Z948,(R u98 Z2152 98),Z3539,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1277,(R Z2539 u97 97),Z3863⟩,⟨Z429,Z1606,(R Z2805 u86 86),(R Z3965 u79 79)⟩,⟨Z705,(R u98 Z1937 98),Z3177,Z4051⟩,⟨(R u82 Z998 82),Z2200,Z3614,Z4158⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1367 u31 31) u59 59),(R Z2642 u123 123),Z3904⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),(R Z2909 u128 128),Z3983⟩,⟨(R u16 Z780 16),Z2019,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4071⟩,⟨Z1069,Z2233,Z3686,Z1069⟩⟩,⟨⟨Z308,Z1429,Z2692,Z3925⟩,⟨(R Z560 u79 79),Z1782,Z2965,Z4014⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2091 109),Z3403,(R Z4103 u103 103)⟩,⟨(R Z1177 u95 95),(R u109 Z2309 109),Z3762,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1226,Z2374,Z3829⟩,⟨(R Z400 u80 80),(R (R Z1496 u95 95) u125 125),(R Z2751 u125 125),(R Z3952 u112 112)⟩,⟨Z632,(R u109 Z1887 109),Z3117,Z4036⟩,⟨Z952,(R u98 Z2160 98),Z3550,(R Z4138 u112 112)⟩⟩,⟨⟨Z175,(R Z1285 u90 90),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u65 Z441 65),Z1643,(R u127 Z2843 127),(R Z3970 u79 79)⟩,⟨Z717,(R u98 Z1944 98),Z3194,Z4057⟩,⟨(R u82 Z1008 82),(R Z2217 u123 123),Z3620,Z4164⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1390 u95 95) u123 123),(R Z2646 u123 123),Z3911⟩,⟨Z529,(R u98 Z1739 98),(R u61 Z2918 61),Z3987⟩,⟨(R u16 Z784 16),Z2031,Z3321,Z4075⟩,⟨(R u18 Z1077 18),Z2252,Z3704,(R u18 Z1077 18)⟩⟩,⟨⟨Z317,Z1439,Z2699,(R Z3931 u112 112)⟩,⟨(R u16 Z571 16),(R (R Z1795 u97 97) u103 103),Z2990,Z4018⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2103 109),Z3463,(R Z4110 u103 103)⟩,⟨Z1182,(R u109 Z2320 109),Z3769,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1231 u86 86),(R u16 Z2448 16),Z3847⟩,⟨(R Z404 u80 80),Z1508,Z2768,Z3957⟩,⟨Z652,(R u34 Z1906 34),(R Z3121 u123 123),Z4042⟩,⟨Z962,Z2170,Z3574,Z4144⟩⟩,⟨⟨Z187,(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u65 Z449 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2859,(R Z3975 u79 79)⟩,⟨(R Z721 u80 80),Z1955,Z3222,Z4061⟩,⟨Z1021,(R Z2222 u123 123),Z3639,Z1021⟩⟩,⟨⟨Z244,Z1398,Z2670,Z3915⟩,⟨Z541,Z1746,Z2947,Z3995⟩,⟨(R u16 Z789 16),(R (R Z2058 u103 103) u112 112),Z3328,(R Z4079 u103 103)⟩,⟨Z1100,Z2259,Z3721,Z1100⟩⟩,⟨⟨Z329,(R u61 Z1454 61),(R u61 Z2717 61),Z3936⟩,⟨Z599,(R u98 Z1828 98),Z3003,Z4023⟩,⟨(R u82 Z901 82),Z2117,Z3488,Z4117⟩,⟨Z1190,(R (R u109 Z2327 109) u125 125),Z3784,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1213,Z2345,Z3800⟩,⟨(R (R Z352 u79 79) u103 103),(R u61 Z1467 61),Z2733,Z3943⟩,⟨(R Z614 u80 80),(R u98 Z1839 98),Z3086,Z4029⟩,⟨Z926,(R u98 Z2145 98),Z3527,Z4122⟩⟩,⟨⟨(R u65 Z126 65),Z1260,Z2525,Z3860⟩,⟨(R u1 Z423 1),(R (R Z1547 u86 86) u90 90),Z2793,(R Z3962 u79 79)⟩,⟨(R Z665 u79 79),(R u34 Z1922 34),(R u63 (R u61 Z3135 61) 63),Z4047⟩,⟨Z970,(R (R Z2196 u47 47) u59 59),Z3591,Z4152⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),Z2897,(R Z3980 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),Z2011,(R (R Z3227 u125 125) u128 128),(R Z4067 u103 103)⟩,⟨Z1063,Z2229,Z3680,Z1063⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1426,Z2682,Z3922⟩,⟨Z554,Z1765,(R (R Z2961 u123 123) u125 125),Z4008⟩,⟨(R u16 Z796 16),Z2068,Z3341,Z4095⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2303 109),Z3758,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1217,(R u109 Z2363 109),Z3826⟩,⟨Z383,Z1481,(R Z2747 u125 125),Z3947⟩,⟨Z618,Z1852,(R (R Z3096 u59 59) u64 64),Z4033⟩,⟨Z949,(R u98 Z2154 98),Z3540,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R u65 Z434 65),(R u16 Z1620 16),(R u127 Z2834 127),(R Z3966 u79 79)⟩,⟨Z714,(R u98 Z1938 98),(R u61 Z3182 61),(R Z4053 u103 103)⟩,⟨(R u82 Z999 82),Z2203,Z3616,Z4159⟩⟩,⟨⟨(R u65 Z227 65),Z1370,Z2643,(R Z3906 u103 103)⟩,⟨Z522,(R u98 Z1735 98),(R Z2910 u128 128),Z3984⟩,⟨(R u16 Z781 16),Z2020,Z3317,Z4072⟩,⟨(R Z1070 u86 86),Z2235,Z3688,(R Z1070 u86 86)⟩⟩,⟨⟨Z309,Z1430,Z2693,Z3926⟩,⟨(R Z561 u79 79),Z1792,Z2966,Z4015⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,Z3428,(R (R Z4105 u103 103) u112 112)⟩,⟨(R Z1179 u95 95),(R u109 Z2313 109),Z3763,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,Z2375,Z3830⟩,⟨(R Z401 u80 80),(R (R Z1497 u95 95) u125 125),(R Z2752 u125 125),Z3954⟩,⟨(R Z643 u45 45),(R u109 Z1898 109),(R (R Z3118 u123 123) u128 128),(R Z4038 u103 103)⟩,⟨Z953,(R u98 Z2161 98),Z3559,(R Z4139 u112 112)⟩⟩,⟨⟨Z176,(R Z1286 u90 90),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u65 Z443 65),(R (R Z1653 u80 80) u95 95),(R u127 Z2847 127),(R (R Z3972 u79 79) u112 112)⟩,⟨(R Z718 u80 80),(R u98 Z1948 98),(R Z3203 u64 64),Z4058⟩,⟨(R u82 Z1009 82),Z2218,Z3632,Z4166⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1392 u95 95) u123 123),Z2647,Z3912⟩,⟨Z531,(R u98 Z1740 98),(R u61 Z2919 61),Z3988⟩,⟨(R u16 Z785 16),Z2033,Z3324,Z4076⟩,⟨(R u18 Z1087 18),Z2253,Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨Z320,Z1440,Z2700,Z3933⟩,⟨Z593,Z1799,Z2992,Z4019⟩,⟨(R u82 (R u65 Z866 65) 82),Z2106,Z3464,(R Z4113 u103 103)⟩,⟨Z1185,(R (R u109 Z2323 109) u125 125),Z3771,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1232 u86 86),(R u16 Z2453 16),Z3848⟩,⟨(R Z405 u80 80),Z1529,Z2778,Z3958⟩,⟨(R u109 Z653 109),(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4043⟩,⟨Z963,Z2185,Z3575,Z4146⟩⟩,⟨⟨(R Z189 u66 66),(R u18 Z1306 18),Z2594,Z3896⟩,⟨(R u65 Z450 65),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2880 u55 55) u64 64),(R Z3976 u79 79)⟩,⟨(R u16 Z725 16),(R (R Z1979 u47 47) u55 55),Z3223,Z4062⟩,⟨Z1023,Z2223,Z3661,Z1023⟩⟩,⟨⟨Z247,Z1401,Z2678,Z3917⟩,⟨Z542,Z1751,Z2948,Z3996⟩,⟨(R u16 Z790 16),(R (R Z2059 u103 103) u112 112),Z3333,Z4081⟩,⟨Z1129,Z2265,Z3722,Z1129⟩⟩,⟨⟨Z332,(R u61 Z1456 61),Z2727,Z3937⟩,⟨Z600,(R u98 Z1829 98),(R Z3015 u90 90),(R Z4025 u112 112)⟩,⟨(R u82 Z909 82),(R u34 Z2119 34),Z3493,Z4118⟩,⟨Z1191,(R (R u109 Z2328 109) u125 125),Z3787,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1214,(R Z2354 u45 45),Z3813⟩,⟨Z353,(R Z1468 u31 31),Z2736,Z3944⟩,⟨Z615,(R u98 Z1840 98),(R (R Z3092 u59 59) u64 64),Z4030⟩,⟨Z935,(R u98 Z2148 98),Z3536,Z4123⟩⟩,⟨⟨(R u65 Z127 65),Z1273,(R Z2537 u97 97),Z3861⟩,⟨(R u1 Z424 1),(R (R Z1551 u86 86) u90 90),(R Z2802 u86 86),(R Z3963 u79 79)⟩,⟨Z702,(R u98 Z1932 98),(R u63 (R u61 Z3137 61) 63),Z4049⟩,⟨(R u18 Z981 18),Z2197,Z3596,Z4154⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1364 u31 31) u59 59),Z2633,Z3902⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),(R Z2906 u128 128),Z3981⟩,⟨(R u16 Z778 16),Z2013,(R Z3228 u125 125),Z4068⟩,⟨Z1064,Z2230,Z3683,Z1064⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1427,Z2690,Z3923⟩,⟨Z558,Z1780,(R Z2963 u125 125),Z4010⟩,⟨(R u16 Z797 16),(R Z2085 u45 45),Z3384,Z4099⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2304 109),Z3760,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1218,(R u109 Z2364 109),Z3827⟩,⟨Z389,Z1490,(R Z2748 u125 125),(R Z3949 u103 103)⟩,⟨Z621,(R Z1877 u45 45),Z3111,Z4034⟩,⟨Z950,(R u98 Z2157 98),Z3542,(R Z4136 u112 112)⟩⟩,⟨⟨Z139,(R Z1282 u90 90),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u65 Z437 65),(R u16 Z1623 16),(R u127 Z2837 127),(R Z3967 u79 79)⟩,⟨Z715,(R u98 Z1942 98),(R u61 Z3183 61),Z4054⟩,⟨(R u82 Z1000 82),Z2205,Z3617,Z4161⟩⟩,⟨⟨(R u65 Z231 65),Z1381,(R Z2644 u123 123),Z3907⟩,⟨Z524,(R u98 Z1736 98),(R Z2911 u128 128),Z3985⟩,⟨(R u16 Z782 16),Z2021,Z3318,Z4073⟩,⟨(R Z1072 u86 86),Z2240,Z3691,(R Z1072 u86 86)⟩⟩,⟨⟨Z310,Z1437,Z2696,(R Z3928 u103 103)⟩,⟨(R Z564 u79 79),(R (R Z1793 u97 97) u103 103),Z2977,Z4016⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2096 109),Z3449,(R Z4107 u103 103)⟩,⟨(R Z1180 u95 95),(R u109 Z2315 109),Z3764,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1228,(R Z2381 u112 112),Z3831⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),Z2753,Z3955⟩,⟨Z650,(R (R Z1901 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),Z4039⟩,⟨Z960,(R u98 Z2163 98),Z3560,(R Z4140 u112 112)⟩⟩,⟨⟨Z184,(R u18 Z1290 18),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u65 Z446 65),(R (R Z1654 u95 95) u128 128),(R u127 Z2850 127),(R Z3973 u79 79)⟩,⟨(R Z719 u80 80),(R u98 Z1949 98),Z3220,Z4059⟩,⟨(R u82 Z1011 82),(R Z2219 u123 123),Z3635,Z4167⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2652,Z3913⟩,⟨Z532,(R u98 Z1742 98),Z2932,Z3991⟩,⟨(R u16 Z786 16),Z2053,Z3325,Z4077⟩,⟨(R u18 Z1089 18),Z2257,Z3716,(R u18 Z1089 18)⟩⟩,⟨⟨Z321,(R Z1444 u90 90),(R u61 Z2705 61),Z3934⟩,⟨Z594,(R u98 Z1826 98),Z2994,Z4020⟩,⟨(R u18 Z896 18),(R u109 Z2109 109),Z3465,(R Z4115 u112 112)⟩,⟨Z1186,(R (R u109 Z2325 109) u125 125),Z3773,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R (R Z2456 u47 47) u64 64),Z3849⟩,⟨(R u1 Z417 1),Z1530,Z2781,Z3959⟩,⟨(R u109 Z654 109),(R u34 Z1911 34),(R u63 (R u61 Z3125 61) 63),Z4044⟩,⟨Z964,(R (R Z2191 u47 47) u59 59),Z3577,Z4148⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1308 18),(R (R Z2615 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨(R u65 Z452 65),(R (R Z1658 u80 80) u128 128),(R (R Z2881 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨(R u16 Z726 16),(R (R Z1982 u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z4063⟩,⟨Z1025,Z2224,Z3665,Z1025⟩⟩,⟨⟨Z275,Z1403,Z2679,Z3918⟩,⟨Z546,Z1752,Z2958,(R Z3999 u112 112)⟩,⟨(R u16 Z792 16),(R (R Z2061 u103 103) u112 112),Z3335,(R Z4085 u112 112)⟩,⟨Z1135,Z2269,Z3724,Z1135⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u61 Z1457 61),Z2729,Z3939⟩,⟨Z606,(R u98 Z1836 98),(R Z3016 u90 90),Z4026⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u34 Z2122 34),Z3495,Z4119⟩,⟨Z1192,Z2329,Z3789,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
