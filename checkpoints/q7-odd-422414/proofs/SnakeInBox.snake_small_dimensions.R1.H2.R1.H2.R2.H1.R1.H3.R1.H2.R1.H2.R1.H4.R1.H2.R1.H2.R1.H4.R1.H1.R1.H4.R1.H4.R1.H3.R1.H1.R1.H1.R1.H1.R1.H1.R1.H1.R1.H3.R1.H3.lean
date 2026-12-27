import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 14967005383) (lf 3342661)) (node (lf 783705509597364358) (lf 136902151184567) (lf 133056343859394) (lf 126454307012636)) (node (lf 119309428007061) (lf 106115489988768) (lf 576522881959002192) (lf 13087752250)) (node (lf 53330676293657) (lf 8707854109071898132620) (lf 8389615675) (lf 16643981413))) (node (node (lf 13355835527) (lf 106114751783057) (lf 16711885013) (lf 3252619)) (node (lf 7674638256168252833928) (lf 103916399648939) (lf 127558852821158) (lf 827422)) (node (lf 50031738707987) (lf 1745101) (lf 134706483716275) (lf 126456722931776)) (node (lf 56628540203047) (lf 53331750412361) (lf 4722929499901061201980) (lf 16644014200))) (node (node (lf 10403029131) (lf 133053390676114) (lf 4501428942383386017818) (lf 9664503824)) (node (lf 86321931657363) (lf 68723570860085) (lf 15638257865) (lf 1015843)) (node (lf 121508719763613) (lf 7047159881) (lf 136905641320661) (lf 16241279043)) (node (lf 1368201) (lf 1080978823360118928) (lf 8658034801) (lf 1368201))) (node (node (lf 1171471) (lf 828762948696850582) (lf 6510338079) (lf 10201333784)) (node (lf 12282175639) (lf 4228341791) (lf 1062978719843958954) (lf 102266795671606)) (node (lf 18144022470681) (lf 927853687049044106) (lf 4722911483303528562776) (lf 827482)) (node (lf 102816082649227) (lf 14832804051) (lf 3195173) (lf 102816082649227)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 122060287918278) (lf 3342675)) (node (lf 1187857) (lf 12953526425) (lf 893029) (lf 136349911810076)) (node (lf 7969822186296669536392) (lf 680003) (lf 132506990739664) (lf 12483076154)) (node (lf 106113677893777) (lf 423382350740144142) (lf 8255266907) (lf 133056342933606))) (node (node (lf 7305658333200028598407) (lf 16174817457) (lf 16711884953) (lf 85771570872336)) (node (lf 5570256915) (lf 102816351084699) (lf 1908841) (lf 16241279006)) (node (lf 85772310036618) (lf 12027736542807803314182) (lf 138005018468531) (lf 136352327729216)) (node (lf 11745419399) (lf 62128917192781) (lf 1007735) (lf 11745419399))) (node (node (lf 11476787339) (lf 1499191) (lf 68725987057755) (lf 133050571571216)) (node (lf 116558702747794) (lf 68723839311917) (lf 16712016073) (lf 11677491246)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 8121147495) (lf 1015875)) (node (lf 1908913) (lf 63228026200147) (lf 8657969217) (lf 1908913))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 1827023) (lf 133051108442136)) (node (lf 1253401) (lf 1581121) (lf 1941613) (lf 113261912113206)) (node (lf 18144022437905) (lf 6241755211) (lf 136905641238745) (lf 16241279066)) (node (lf 102266259726474) (lf 16443449557) (lf 3162411) (lf 102266259726474)))) (node (node (node (lf 1543626759) (lf 62126769446959) (lf 122059885166742) (lf 3318163)) (node (lf 97317584773261) (lf 1116998273120780440) (lf 65427989127207) (lf 12214255646)) (node (lf 32437673631771) (lf 1728707) (lf 1085497268139327664) (lf 133053390143546)) (node (lf 105563922071696) (lf 114912858300559) (lf 16846315707) (lf 133056611369066))) (node (node (lf 13490004103) (lf 63225878470707) (lf 51133398278219) (lf 100065222246416)) (node (lf 10403111059) (lf 1126003273486450842) (lf 66528037642313) (lf 12482723875)) (node (lf 1286173) (lf 13490512007) (lf 1126034063570387122) (lf 737347)) (node (lf 15503515783) (lf 114912858316945) (lf 778303) (lf 15503515783))) (node (node (lf 13624500363) (lf 65424633159703) (lf 68725987057741) (lf 10200793112)) (node (lf 30238650343447) (lf 12685099164) (lf 549497984988561450) (lf 11677728814)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 7986798647) (lf 13825253454)) (node (lf 1044936280432230536) (lf 133604958691475) (lf 3227907) (lf 1044936280432230536))) (node (node (lf 43433863667727) (lf 66524816023607) (lf 4722803383716721328160) (lf 95667980976156)) (node (lf 101715094462613) (lf 4722659250934311747616) (lf 68726792478797) (lf 126456051843126)) (node (lf 53328528793617) (lf 15906480331) (lf 136905574121656) (lf 15704342624)) (node (lf 4094009387) (lf 16443416725) (lf 3309875) (lf 4094009387)))) (node (node (node (lf 11208302727) (lf 62126769446929) (lf 66526963769417) (lf 3309929)) (node (lf 7674566190327676371080) (lf 4501284810151336230954) (lf 531481387455791142) (lf 1597470)) (node (lf 50029859659795) (lf 1679555) (lf 4501537042520552914994) (lf 113262583201856)) (node (lf 417827) (lf 999913480378695822) (lf 68727732019261) (lf 136355548954736))) (node (node (lf 1138699) (lf 133602945163411) (lf 67626072629275) (lf 13087408144)) (node (lf 14161240211) (lf 35738222026805) (lf 132506789404873) (lf 15435874339)) (node (lf 103914386186389) (lf 15503777927) (lf 2007157) (lf 15435874371)) (node (lf 127005875298439) (lf 132505178579089) (lf 8658067577) (lf 127005875298439))) (node (node (lf 112710479093899) (lf 101717107957927) (lf 14832730268) (lf 105563317338136)) (node (lf 100615582834835) (lf 4362592303) (lf 138004481728715) (lf 131953073193006)) (node (lf 3468267126628559306766) (lf 113813212455051) (lf 66528440393785) (lf 133054732320846)) (node (lf 58827026554891) (lf 7852433491) (lf 3293449) (lf 58827026554891))) (node (node (lf 113809185431687) (lf 66524816023577) (lf 106994141352965631956762658) (lf 13087506460)) (node (lf 119307280507017) (lf 106115557105825) (lf 16108069098) (lf 136351656640566)) (node (lf 53328528777233) (lf 14027432077) (lf 2056315) (lf 1015904)) (node (lf 279249568330498062) (lf 14564352151) (lf 3195205) (lf 279249568330498062))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 14967005335) (lf 3162439)) (node (lf 927820697673220230) (lf 12416639129) (lf 133056612294850) (lf 128653330300956)) (node (lf 6789122479188201341064) (lf 106115221553312) (lf 576522881959002160) (lf 113262180548666)) (node (lf 53330676293649) (lf 1695823) (lf 8255332459) (lf 1015909))) (node (node (lf 11208417415) (lf 132504104607919) (lf 14564368537) (lf 3187075)) (node (lf 1812127763) (lf 138001394393267) (lf 1044962122311188646) (lf 15435874334)) (node (lf 85232590957988797898440714) (lf 116561924391106) (lf 134706483585203) (lf 128655746220096)) (node (lf 56628003266567) (lf 62128917192783) (lf 4722929499900524331068) (lf 56628003266567))) (node (node (lf 11476770955) (lf 3825639475) (lf 1810525) (lf 126453501706256)) (node (lf 117108257235091) (lf 68723570860077) (lf 136905372803273) (lf 100067235512366)) (node (lf 103914386137229) (lf 14027399367) (lf 16443654356) (lf 16241942642)) (node (lf 1908903) (lf 1080978823360086160) (lf 8658034785) (lf 1908903))) (node (node (lf 25840603766799) (lf 101167352135846) (lf 6376087631) (lf 126454038577176)) (node (lf 12282159251) (lf 4228309039) (lf 1126029664986939562) (lf 105565330604086)) (node (lf 18144022470673) (lf 1053954476615417994) (lf 4722911483303528562744) (lf 15435874394)) (node (lf 129205167055019) (lf 16443416787) (lf 3309861) (lf 129205167055019)))) (node (node (node (lf 1597579) (lf 1450033) (lf 122060287918230) (lf 3178841)) (node (lf 88520417992841) (lf 16711688377) (lf 958565) (lf 10469998620)) (node (lf 7969822190145161576584) (lf 811075) (lf 132506990739632) (lf 126456320278586)) (node (lf 106113677861009) (lf 423382350740111374) (lf 8255266875) (lf 136354877866086))) (node (node (lf 1188989885118226438) (lf 16174686353) (lf 136903762026649) (lf 9663922192)) (node (lf 10134659219) (lf 138001260109995) (lf 66528037642343) (lf 16643981342)) (node (lf 102265051635858) (lf 13893181639) (lf 133605898215603) (lf 12885917760)) (node (lf 15503581351) (lf 62128917192777) (lf 1007679) (lf 15503581351))) (node (node (lf 13624270987) (lf 65424767508519) (lf 53332555816989) (lf 136349106503696)) (node (lf 1237015) (lf 68723839311901) (lf 549498535348551754) (lf 13087653934)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 8121147447) (lf 1597564)) (node (lf 1515657) (lf 12470512450370236071954) (lf 8657838145) (lf 1515657))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 53332287299617) (lf 136349643374616)) (node (lf 48932092846103) (lf 35738356260897) (lf 68727060930667) (lf 12214550582)) (node (lf 35736342749209) (lf 7315628109) (lf 136905641238713) (lf 16643981402)) (node (lf 128655344124075) (lf 14564368533) (lf 3244331) (lf 128655344124075)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 1777753) (lf 3309923)) (node (lf 114909770817677) (lf 1531963) (lf 531481937547378758) (lf 12482723870)) (node (lf 50029859676187) (lf 1859779) (lf 1990771) (lf 136351925076026)) (node (lf 105563922038928) (lf 999913480378728646) (lf 16846250171) (lf 136355146301546))) (node (node (lf 10268844169) (lf 92487031301390908245950482) (lf 51133398278171) (lf 102264245534736)) (node (lf 12013723795) (lf 1126003273486385306) (lf 13282196222757368004680) (lf 12885426211)) (node (lf 88521223397525) (lf 15503843527) (lf 1099011914909499570) (lf 1597530)) (node (lf 100617059360903) (lf 132505178595529) (lf 576527830432333886) (lf 100617059360903))) (node (node (lf 7453250302387237781643) (lf 4353710855362368126998) (lf 68725987057693) (lf 95667712540696)) (node (lf 30238650327059) (lf 12886450332) (lf 130307900334283) (lf 11677769774)) (node (lf 8117414157133615890572) (lf 1663051) (lf 2039929) (lf 126457662455886)) (node (lf 1400875) (lf 16309182611) (lf 3293443) (lf 1400875))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 4722803383716452892704) (lf 100066027552796)) (node (lf 119307280507029) (lf 4722659250934311682080) (lf 68726792478765) (lf 128655075131446)) (node (lf 53330676293663) (lf 13758980237) (lf 136905573990584) (lf 16107044960)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3211577) (lf 1433647)))) (node (node (node (lf 13355786375) (lf 12953460911) (lf 53332287234073) (lf 3342697)) (node (lf 7674638247921714299016) (lf 4501284810151336230938) (lf 128108608643271) (lf 13825064990)) (node (lf 32437673615371) (lf 1745091) (lf 138005152948435) (lf 12885639232)) (node (lf 811043) (lf 999912930287337614) (lf 68727731888189) (lf 16107143280))) (node (node (lf 2885804043) (lf 133603213598867) (lf 4501428942933745877066) (lf 113259361976336)) (node (lf 14161436819) (lf 35738222026797) (lf 16175145191) (lf 16107044899)) (node (lf 121508719730843) (lf 8486430125394151096454) (lf 68727597867123) (lf 15436636262)) (node (lf 1035927981531652230) (lf 132505178546321) (lf 8658067569) (lf 1035927981531652230))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 1826911) (lf 13087473688)) (node (lf 10268893331) (lf 4362592287) (lf 138004481532075) (lf 133052584837166)) (node (lf 3468267126628559273998) (lf 129206375243915) (lf 66528440295513) (lf 136353267253326)) (node (lf 58827831861259) (lf 6241853525) (lf 3162391) (lf 58827831861259))) (node (node (lf 113811198713999) (lf 11511308765289750364184) (lf 106994141370980030466244642) (lf 113260167282716)) (node (lf 119309428007063) (lf 869298094524989600) (lf 15906717900) (lf 12214829110)) (node (lf 53330676293661) (lf 15906611405) (lf 8389615731) (lf 15435874405)) (node (lf 279249568330465294) (lf 14967054535) (lf 3227973) (lf 279249568330465294))))) (node (node (node (node (lf 1204359) (lf 96768768688270) (lf 14161600663) (lf 3162451)) (node (lf 927837190414786698) (lf 16711622839) (lf 827491) (lf 131951865233436)) (node (lf 7969714099905612644488) (lf 581699) (lf 576522881958805552) (lf 12482986042)) (node (lf 88521223381137) (lf 44535523139599) (lf 8255332443) (lf 128658296356966))) (node (node (lf 13355901063) (lf 132503030849681) (lf 16711885001) (lf 3219847)) (node (lf 3422740499) (lf 103916399583387) (lf 127558852591782) (lf 15704342558)) (node (lf 102814874558611) (lf 1630279) (lf 138005018599635) (lf 131954281152576)) (node (lf 10847144912192639614982) (lf 53331750412305) (lf 1056887) (lf 10847144912192639614982))) (node (node (lf 13624254603) (lf 4094107701) (lf 53332555817045) (lf 128652524994576)) (node (lf 117108525703317) (lf 68723570860061) (lf 16712081641) (lf 102266258800686)) (node (lf 121508719730837) (lf 14564270279) (lf 16645005524) (lf 16643981379)) (node (lf 1515697) (lf 1080978823225868432) (lf 8658034753) (lf 1515697))) (node (node (lf 43432789811215) (lf 101167352135830) (lf 6376087583) (lf 128653061865496)) (node (lf 12282159239) (lf 4228309023) (lf 9224435015574619766954) (lf 12214362166)) (node (lf 35736342749213) (lf 1053955576127045770) (lf 4722911483303528431672) (lf 15704342618)) (node (lf 129204361715851) (lf 14295916693) (lf 3326245) (lf 129204361715851)))) (node (node (node (lf 1597587) (lf 35737416622125) (lf 118761350283414) (lf 3211609)) (node (lf 114909770817679) (lf 136902151184537) (lf 1892455) (lf 286750)) (node (lf 7969822190145161560200) (lf 1630403) (lf 132506990543024) (lf 128655343566906)) (node (lf 88521156264080) (lf 423381800648753166) (lf 8255135803) (lf 15436054630))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 136903761928345) (lf 9663963152)) (node (lf 10403094675) (lf 846779546229620890) (lf 62129454243913) (lf 1015838)) (node (lf 102265051635850) (lf 127007486189767) (lf 1126034063570518226) (lf 13825065027)) (node (lf 12282290311) (lf 62128917192721) (lf 974943) (lf 12282290311))) (node (node (lf 11476885643) (lf 65424767508503) (lf 68725718605853) (lf 9664692240)) (node (lf 17044108140563) (lf 106115557187741) (lf 549498535348551722) (lf 113261375242286)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 7986896999) (lf 13825163342)) (node (lf 1908921) (lf 16309199059) (lf 3162371) (lf 1908921))) (node (node (lf 25840603750407) (lf 1515577) (lf 4722803383716721393744) (lf 10201563160)) (node (lf 3246771085906328846344) (lf 35738222010417) (lf 62129722712141) (lf 12214599734)) (node (lf 53328528793625) (lf 14027432139) (lf 136905641107641) (lf 1015898)) (node (lf 128654538793098) (lf 16443482325) (lf 3326251) (lf 128654538793098)))) (node (node (node (lf 4764917767) (lf 35737416605713) (lf 66526963769429) (lf 3342691)) (node (lf 114910844559497) (lf 33539064422427) (lf 531481937547378726) (lf 12885426206)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 4501537042520553046098) (lf 12483264570)) (node (lf 319523) (lf 936862535504150670) (lf 138004951548090) (lf 15704490090))) (node (node (lf 110511187435657) (lf 102816619585683) (lf 67626206978123) (lf 105562780467216)) (node (lf 14161207443) (lf 1126002723126591642) (lf 13282196226605860028488) (lf 13825064995)) (node (lf 103914654638235) (lf 13893165191) (lf 9224471048769685307570) (lf 786499)) (node (lf 127005875364007) (lf 114912858284177) (lf 2056415) (lf 127005875364007))) (node (node (lf 86321394720907) (lf 4353710855362368028694) (lf 14832795852) (lf 100065759117336)) (node (lf 30238650327047) (lf 4362592315) (lf 130307900334251) (lf 126455514972206)) (node (lf 3468132018089646800910) (lf 58829979639883) (lf 66528440393833) (lf 128656685744206)) (node (lf 58827026571307) (lf 1089987672217763986) (lf 3326211) (lf 58827026571307))) (node (node (lf 113809185431691) (lf 35737953542169) (lf 1859683) (lf 102265050841116)) (node (lf 119307817394327) (lf 4722659250934043246624) (lf 68727060930637) (lf 131953610063926)) (node (lf 35736342732825) (lf 14832771277) (lf 1121530463204868280) (lf 16241279072)) (node (lf 26941189349391) (lf 14967054547) (lf 3350935) (lf 26941189349391)))) (node (node (node (lf 10134610055) (lf 11879702673) (lf 66526963769369) (lf 3285391)) (node (lf 7674638256168252850316) (lf 4501284810151336165402) (lf 128108608413863) (lf 737310)) (node (lf 50029859659787) (lf 1679561) (lf 138005152948403) (lf 12885688384)) (node (lf 1315106070263595042) (lf 1712209) (lf 4722929499901061333084) (lf 136355683172466))) (node (node (lf 2885902347) (lf 102266796662930) (lf 4501428942933745877018) (lf 9664413712)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 136904835915977) (lf 16241279011)) (node (lf 103914654638229) (lf 7047028807) (lf 68727597867061) (lf 15705071722)) (node (lf 1450151) (lf 1080978823360118984) (lf 8658067553) (lf 1450151))) (node (node (lf 112159850864778) (lf 101717107859607) (lf 6510338139) (lf 113259898847256)) (node (lf 100615582834823) (lf 4228341815) (lf 1126029664987136202) (lf 136351119769646)) (node (lf 3468267126078467915790) (lf 129206509461643) (lf 66528440164409) (lf 13825441870)) (node (lf 90067113590792198824411146) (lf 7852466261) (lf 3244315) (lf 90067113590792198824411146))) (node (node (lf 113811198697611) (lf 12953526455) (lf 133606435250403) (lf 10469720092)) (node (lf 119307817394325) (lf 106115490054320) (lf 16108069068) (lf 105565599039546)) (node (lf 35736342700049) (lf 14832738445) (lf 8389615723) (lf 16107044965)) (node (lf 279249018239107086) (lf 14967054487) (lf 3260741) (lf 279249018239107086))))) (node (node (node (node (lf 1597575) (lf 96768768655502) (lf 14966907031) (lf 3277139)) (node (lf 927837190414786694) (lf 136901614297241) (lf 860261) (lf 133051376877596)) (node (lf 7969822190145161576596) (lf 614467) (lf 576522881690370096) (lf 12483035194)) (node (lf 106113677893785) (lf 423382350740144198) (lf 8255332411) (lf 131956831289446))) (node (node (lf 13356032135) (lf 12953460881) (lf 14564270233) (lf 83572547584016)) (node (lf 5570224147) (lf 138001394393259) (lf 127008761233574) (lf 16107044894)) (node (lf 102814874558603) (lf 56630151012359) (lf 138005018599603) (lf 133053792796736)) (node (lf 12282355879) (lf 62127843434513) (lf 1056831) (lf 12282355879))) (node (node (lf 10403045515) (lf 7852204085) (lf 53332555817037) (lf 131951059927056)) (node (lf 116558434312338) (lf 68723839311925) (lf 16175145161) (lf 105564793733166)) (node (lf 121508719730829) (lf 15638012103) (lf 8121147507) (lf 16644595832)) (node (lf 1450121) (lf 1728595) (lf 8657969249) (lf 1450121))) (node (node (lf 43433863553039) (lf 828762948696850582) (lf 6375989279) (lf 131951596797976)) (node (lf 819738705199775878) (lf 4228243487) (lf 1126029114627145898) (lf 13087719478)) (node (lf 53328528793629) (lf 1679437) (lf 4722911483302723125304) (lf 16107044954)) (node (lf 129205167022219) (lf 14832836821) (lf 3326247) (lf 129205167022219)))) (node (node (node (lf 106662426919046) (lf 35737416622097) (lf 122060287819926) (lf 3277145)) (node (lf 114908697043081) (lf 16711622809) (lf 65427989127267) (lf 11677319198)) (node (lf 1269787) (lf 1663171) (lf 132506722107568) (lf 131953878499386)) (node (lf 105563922071704) (lf 114912858300615) (lf 16846315755) (lf 131957099724906))) (node (node (lf 10268778631) (lf 1466419) (lf 1117012018828214424) (lf 95667175669776)) (node (lf 12013707411) (lf 1126003273486450858) (lf 66527500755017) (lf 12214255651)) (node (lf 102264984453258) (lf 15503794375) (lf 1126034063570518194) (lf 13826023502)) (node (lf 15503646887) (lf 132505178595533) (lf 974911) (lf 15503646887))) (node (node (lf 13624369291) (lf 65424633258023) (lf 68725987057749) (lf 85772107743256)) (node (lf 17044108140551) (lf 12886450362) (lf 549498535348355114) (lf 11677679662)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 7986896951) (lf 13825212494)) (node (lf 1908873) (lf 14295916691) (lf 3187075) (lf 1908873))) (node (node (lf 43432789794823) (lf 35737953558553) (lf 4722803383716721393696) (lf 10469228572)) (node (lf 84122774184073) (lf 4722659250934311747632) (lf 62129722712109) (lf 12214640694)) (node (lf 35736342749201) (lf 14832738507) (lf 136905574121688) (lf 15435874400)) (node (lf 128655344099466) (lf 14832803989) (lf 3162419) (lf 128655344099466)))) (node (node (node (lf 9597689991) (lf 62126769446957) (lf 53332287332377) (lf 3211625)) (node (lf 6493974569610265067656) (lf 67624059232283) (lf 531481937547149350) (lf 548894)) (node (lf 32437673615379) (lf 1646787) (lf 4501537042520553046066) (lf 13087801408)) (node (lf 352291) (lf 999913480378728590) (lf 68727732084797) (lf 133057014022256))) (node (node (lf 13490069641) (lf 133603213631667) (lf 51133398212635) (lf 9664225296)) (node (lf 12013756563) (lf 1548349) (lf 136905372803303) (lf 737315)) (node (lf 121506840682651) (lf 127007486173319) (lf 1126033512673722546) (lf 1597536)) (node (lf 127005338427527) (lf 132505178595473) (lf 2048222) (lf 127005338427527))) (node (node (lf 112709673787531) (lf 4353710854812276670486) (lf 14832795804) (lf 102264782405656)) (node (lf 10256632912558071889926) (lf 4362592311) (lf 138004616011947) (lf 128654538260526)) (node (lf 3468267126628559306774) (lf 129206509478091) (lf 66528440393817) (lf 131955220676686)) (node (lf 58827831894059) (lf 1744981) (lf 3350935) (lf 58827831894059))) (node (node (lf 96216999387271) (lf 66524816023605) (lf 63229100089443) (lf 105563585773596)) (node (lf 101715094462601) (lf 106115557171361) (lf 132507057873101) (lf 133053121708086)) (node (lf 53328528777241) (lf 15906513101) (lf 136904768684216) (lf 16643981408)) (node (lf 279249568330498086) (lf 14564352199) (lf 3178821) (lf 279249568330498086)))) (node (node (node (lf 11208351879) (lf 16174686383) (lf 12691900403601361141784) (lf 3309941)) (node (lf 7674638256168252850312) (lf 4501284809600976371738) (lf 127558852821190) (lf 786462)) (node (lf 50031738740763) (lf 1745097) (lf 134706483716307) (lf 12885729344)) (node (lf 1368103) (lf 53331750412365) (lf 4722929499901061333052) (lf 16241361010))) (node (node (lf 9597722763) (lf 133053122240658) (lf 4501428942933745811482) (lf 9664462864)) (node (lf 46730922074131) (lf 68723839311931) (lf 16712016103) (lf 16643981347)) (node (lf 103914654638221) (lf 7047094345) (lf 112434528969722038816768052) (lf 16107724912)) (node (lf 1515687) (lf 941365585509941392) (lf 8658067521) (lf 1515687))) (node (node (lf 112160656171146) (lf 100617327796375) (lf 6510338127) (lf 10201284632)) (node (lf 10268893319) (lf 4228341807) (lf 1126029664987136170) (lf 11677958190)) (node (lf 1318945) (lf 1053955576194228418) (lf 66528305946681) (lf 786522)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3178789) (lf 90068884532266470469812234))) (node (node (lf 113811198697607) (lf 106115288719513) (lf 128658297348290) (lf 10469769244)) (node (lf 119307280490633) (lf 106115490054304) (lf 1974385) (lf 12482797626)) (node (lf 53328528744465) (lf 15906480269) (lf 8389615707) (lf 16241279077)) (node (lf 97318524510351) (lf 14564253847) (lf 3293509) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8e31f82130da1 0x1e9610982190d8d 0x1e9431782110c69 0xe8c22f83868f4b) (w 0x1ea61a583228f4f 0x1eae1cd8343072d 0x198a3d6c20f05e9 0x47c0ab47af883a)) (q (w 0x1c4c22e817305b6 0x199a3d8c76b0d56 0x1ece3cc8773083a 0x1ebe3c587af0edd) (w 0x127a3dac11f0e0d 0x109c19147b788fa 0xb6416b86c28f73 0x5cc23084728f77))) (q (q (w 0x1d8c08f870a8f7b 0x1f062c685b28f7f 0x190a3e1c2db02b5 0x9923e2c787075a) (w 0x16ca3e3c26b037e 0x67c24a47c98a92 0x1f3613682648f97 0x1ea23e7c01d0731)) (q (w 0x1f4e1cc87d186da 0x1f561d883b50645 0x8223ebc3810645 0x6cc13447d983c6) (w 0xe7423947db81ba 0x1f7e10882f48fbb 0x1f863b3844b0d09 0x1f8e1d6817f08e5)))) (q (q (q (w 0x1a523f2c2df0d8d 0x103a3f3c6e305ca 0x162c38247e981be 0x47c0ac47eb8b12) (w 0xe6a3f7c1730fdb 0x152c37847d38fa6 0x15443c547f18a92 0x1a723f8c7f10df2)) (q (w 0x1a7a3f9c45d08c2 0x1fce3f9875f08ca 0x18fa3fac1d703f1 0x1b123fbc17302de) (w 0x3a3fcc2d905aa 0x188c2f747fb8476 0x17be0ce82330bbe 0xebc3fec3590725))) (q (q (w 0xafc17747ff8b6a 0x200e10881f69003 0x16e429e82c10b3d 0x143c1bb850a900b) (w 0x15242558496900f 0x1ff62da87fc892f 0xd0c19d83af0645 0x81402584e29013)) (q (w 0x2036068815a9017 0xbc2407c2e502da 0x16f40b98811857e 0x20560da84a09027) (w 0xbca40bc4290aed 0xb3438a481985b6 0xb54179481b8e56 0x207e1148302903b))))) (q (q (q (q (w 0x1a4a0aac46102a9 0x49c007482185ba 0x15fc38a4823824a 0x1de2413c705104b) (w 0x1ccc00748298b7e 0x20b63a5800e9057 0x3a417c717001d 0x1c0400748318e6e)) (q (w 0xc542eb86009067 0xccc1c948358bca 0x1ee621187b8906f 0x4ae09680090255) (w 0x1ba2096c22f0535 0x1a5241cc75b0a96 0x3a41dc2d505c2 0x6d4135483d8dce))) (q (q (w 0x21062148572907f 0x1bb438e82710eed 0x17cc31285e09087 0x86c3614845833a) (w 0x21262bd85a0908f 0x1aaa425c5f70629 0x213e348884d8a96 0x175e0ce85d70bc9)) (q (w 0x17960f0807d0411 0x15da428c2d70d21 0x13415748538386 0x78441848558562) (w 0x78c10148578da2 0xc34188841090b3 0x217617186c690b7 0x217e2c981e309c5)))) (q (q (q (w 0x218638e82d70dd9 0x218e39485470e4d 0x2196371854b0e51 0x219e376854b0eed) (w 0x137a434c22305f9 0x12dc3cd486b88fa 0xccc1cc486d8f1a 0x16f42dc877690df)) (q (w 0x1a7c2e186aa90e3 0x17042e3877690e7 0x1c742e1872890eb 0x172c2e2877690ef) (w 0x12ec252487790ee 0x51406448798356 0x12c040487b87de 0x1d9243ec3990726))) (q (q (w 0x21fe3f5870d0b1a 0x1b12055c0ab10f5 0x1a4a43dc68f05c2 0x220643d82e705be) (w 0x220e36684670d1d 0x822442c1b50949 0x8dc3494887836a 0x1ab42bd85810d52)) (q (w 0xafc15e868a9113 0x22362bd85b29117 0x1a6434985e5001d 0x1a5416c868e8bcb) (w 0xb6c17386c6911f 0xc4c253488f911e 0x211413d4891861a 0x224e365800e908b)))))) (q (q (q (q (q (w 0x3a44ac85b001d 0x11dc35248978e5e 0x44c3af48998d52 0x784102489b8cfe) (w 0xb9c0fd489d80fa 0x2026404850e913f 0x108c1e7c3cf0815 0x228e0e1850e9143)) (q (w 0x69c452c21b040d 0x1dcc2e18798914f 0x8d4132487590ea 0xd3c28748a981b2) (w 0xdb41e248ab8696 0x22b61cc839b0696 0x19fc3bc844d0ebd 0x22c61bb84fc915f))) (q (q (w 0x22ce18f83210789 0xbc245ac3370731 0x75c14e48b78596 0x8c414d48b9858a) (w 0x10c02480969177 0x22fe27584cc917b 0x143c285837709f5 0x1402461c1cd1183)) (q (w 0x13ac2ce48c58956 0x23261178516918f 0x168a465c1cd06a1 0x74c0fe48cd858a) (w 0x23460eb81fc919f 0x42ef86230b99 0x14ec35548d3833a 0x235e1f580c891ab)))) (q (q (q (w 0x246ac8d50d59 0x168a2e6c5cf0b9a 0x941cc45cf89d6 0x236e29d851891b3) (w 0x19aa46ec20b05e5 0xbf246fc26f04e2 0x1b72470c22905a2 0x1682471c71303ae)) (q (w 0xecc19148e588a6 0x23a60d081fc91cf 0x23ae026804f09cd 0x139a476c4e90b45) (w 0xbd2477c0490096 0x78c10248f184e2 0x23d6108850491e7 0x94a47bc1a103f5))) (q (q (w 0x6f410248f981a2 0x23f613e82fc91f7 0x81a47fc227012d 0x188c3024901843a) (w 0x83c32345f78bee 0x7cc10886058db2 0x18163d286049207 0x95a482c2730e51)) (q (w 0xcac20742578196 0x24262758504920f 0x19da485c3330735 0x12ac2b1490d858a) (w 0x24461f38322921f 0x1432489c32b0725 0x104248ac5090392 0x13a42ce4917866a))))) (q (q (q (q (w 0x246e1f083229233 0x15ca48ec5430add 0x15da48fc56f039a 0x79410449218392) (w 0x249627585009247 0x3a493c59309b9 0x71417f49298cb6 0x8dc135492b8602)) (q (w 0x24be2548570925b 0x672498c2370569 0xe9c2824835906a 0x24d629c85a09267) (w 0xc8a49bc44d0b45 0x172c3954037806e 0xc8422c49398b7a 0xeb4239445788ae))) (q (q (w 0x24ee11b87c688b3 0x14b23f4c7b90fd1 0x16343b3493d87da 0x38c072800e927f) (w 0x164411b85369283 0xb8415f829a9287 0x251e2a385b2928b 0x11744a4c5bd0b65)) (q (w 0xd341a184a49297 0x22de2df88b6929b 0x13ea4a7c5c505e1 0x17242d9495186f6) (w 0x2556114850a92a7 0x132a4abc3a30711 0x143a4acc57d09d6 0xb840ab495b896e)))) (q (q (q (w 0x61c17f495d823e 0x258608f843e92bf 0x16241aa8113087d 0x25964a8850892c7) (w 0x5624b3c35509a1 0x4440ab496980ca 0x10742b3496b85c2 0x16442db45678956)) (q (w 0x11a4199841092db 0x15fc224843e92df 0x23ee47d820892e3 0x25ce0278047072d) (w 0x14ba4bac7c90da9 0xeac2804977846e 0x15fc36744ad895a 0x25ee1d1850092f3))) (q (q (w 0x129a4bec5450a59 0x260624f897f8386 0x15fc2ce498388fa 0x1b7c2e189858892) (w 0xc8c29c85410dba 0x1004197852d0da2 0xd6c27486cf1306 0x163c36584e709be)) (q (w 0x79c11e498788fa 0x163c23e89870a6e 0x108c32949898012 0x262e06580d1081a) (w 0xe224c6c11302ad 0x56a4c7c065074a 0x1084206499180ca 0x1504210891e9327))))))) (q (q (q (q (q (q (w 0x265e2dc86de932b 0x11bc4ccc4490dbd 0x16f436f499b82da 0x267e0b6868e933b) (w 0x16cc4d0c57f0dbd 0x1a3c4d2c2e51347 0x1b0c2a8845b0d9e 0x1b724c4c9890daa)) (q (w 0x26264c48997132a 0x19c44d3c05500a5 0x564225862f00c2 0x47c26a846f12d2) (w 0xfa436288810a5a 0x116c2c7840d1276 0x1b3436886cf0d1e 0x79c49849a988d2))) (q (q (w 0x104c4d449ab8b1e 0x47c0ab80cb081a 0x26ac440868f0d8a 0x10324d4c45b0d9e) (w 0x26b632980e10846 0x1b2c19d89a902da 0x1b4434784691312 0x26be25d84a09353)) (q (w 0x11f427e89b1835e 0xe8423949b38642 0x1b1444087c0936b 0xfa42988237136f) (w 0x1b3c22d80cb081a 0x26ee20e846e9373 0x14e415b85a10dbd 0x19c429882af0896)))) (q (q (q (w 0x16ac4408823046e 0x163c36589b902ae 0x1b44367868f08b6 0x26b24dcc10f0a92) (w 0x26a402689b9133e 0x1b444ca86dd0676 0x26cc36a86cb08d2 0x112423749899312)) (q (w 0x26b611383029353 0x16ca4d9c3a508e5 0x267436849b99102 0x167a4c4c989137b) (w 0x26fe11e82b3056e 0x26e24e0c16d0ca5 0x15242bf89bf1356 0x150436e86df132e))) (q (q (w 0x14b429b86d50a72 0x13c26986cf130e 0x163c004898900a2 0xad24c3c45b09d2) (w 0x163c3fd853709aa 0x108c06d840c9313 0x1b1408789889373 0x194c0b6895d02ae)) (q (w 0x1b44172898b1372 0x11a4347833b0d9e 0x1b2c4c3800f08b6 0x262e224859c9313) (w 0x1b3a4dcc45308dd 0x1fec0f44985930a 0x26fe2c7853709ce 0x11a44a0833b0819))))) (q (q (q (q (w 0x1b7c4c286d09387 0x1b0c11c85310a72 0x26fc23e89bd1312 0x261c00784e90b1e) (w 0x262c36849858d96 0x1b144cb85810d9e 0x15043fd86dd0dbe 0x134c29685370a72)) (q (w 0x163c3658987130a 0x266c34744d389d2 0x1b44329845b0d9e 0x150448f84130856) (w 0x5cc136894e930b 0x6b4363888f04c6 0xad415b8129059a 0x250c11b84d5055e))) (q (q (w 0x1a3c00280030b1e 0x26261418268930f 0xb344af499b835a 0x1b3c4c389b6937f) (w 0x1b442a484d308b6 0x152422d89a2930f 0x1b3c4c386c305ca 0x180418a49878d1e)) (q (w 0x26de2c085b28c03 0x1b544c289870db9 0x261e17286c2930b 0x11f427e81b1135d) (w 0x26f44c249c58642 0x16da269c4d3138a 0x134e26989858b1e 0xbc247cc2e511f1)))) (q (q (q (w 0x56a4e2c2bf0302 0xe7423849c780c2 0x272e255897a9393 0x1fea4e6c57f0b65) (w 0x240f449cf83ce 0xb942d949d1847a 0x2756144830293a7 0x275e20480250815)) (q (w 0x25124ecc18108dd 0x841c949db823e 0xe7423649dd872e 0x272e4e586dc93bf) (w 0x10224e9c9d30d1d 0x16724f0c9d70676 0x163c29689e38a72 0x14024f2c6df0b76))) (q (q (w 0x94134492f925e 0x14c24f3c027004b 0xe8c28249e993c6 0x154422e89d293d7) (w 0x1b724e9c6d50d86 0x16ec4e949ed918a 0x274e36f857f0db2 0xe8c4e58285125d)) (q (w 0x279429084690d9a 0x1b642dd84e913a6 0x11242bf84f70daa 0x1b2c26983230dbe) (w 0x163c22489e9130a 0x13dc36c85bb09d2 0x134c19186df0afe 0x8dc361492f8d96)))))) (q (q (q (q (q (w 0x1b424e5c88105ca 0x2742497c6cf125e 0x128401381af139e 0x139c2a284bf093e) (w 0x24bc23e852d0a6e 0x1b2c269832306e2 0x47c21e44d38b1e 0x274e2e3897a925f)) (q (w 0x10ea4f2c45d0875 0x247c4f649e986a6 0x11244bc859d0a72 0x1b3436783a30dbe) (w 0x134c274846907ea 0x1b642e389850daa 0x27b60e2826892f3 0x1b7a4bcc9790da1))) (q (q (w 0x8b44ea49ef8b76 0x5b4363862f0ca6 0x27c60af817302e2 0xc8a4f9c27d04c5) (w 0x27de27b89f5879a 0x25e626986cb12f2 0x9924fcc3a308d9 0x6fc2bb49fb816a)) (q (w 0x25ea4fec4bf0942 0x11a424f86cd0952 0x6bc250497b8802 0xc52500c4bf13ff) (w 0x13a44bd45fb8bf6 0x261436c897908fa 0x14024bcc6d109a6 0xcdc253497b8ab6)))) (q (q (q (w 0x281625b856e9407 0x134c36589f712f1 0x11244f244d3937a 0x26f6087843c92f3) (w 0x1a3a4f2c11f0d89 0x3c06d89c19382 0x15b413249f78d96 0xa7a504c531140f)) (q (w 0x273c3628a0b823e 0xcec2068a09045e 0x1a3c234858f0d96 0x1b0c2d485af0d9e) (w 0x28360e986d50aa2 0x24b450480270819 0xa043634a0f846e 0xa7411782bf04ca))) (q (q (w 0x283c362811f053e 0x1b3c347858f141a 0x154436185a90b5e 0x98a506c1d30daa) (w 0x247c290828510a6 0x13742718a0d07fa 0x154436184d30b1e 0x8e45044a118daa)) (q (w 0x270e4a089c3001e 0x270c50789610d89 0x28441a9835b1282 0x116c2c786cb0892) (w 0x16a436886cf0d1e 0x1b7c36a85510d86 0x98c1fe88529387 0x8dc1408a0984ca))))) (q (q (q (q (w 0x268c507c881111e 0x1b3c4e189a50d86 0xc8c4c2845b0d1e 0x268e36c89ef0d96) (w 0x102420880e1085d 0x17fe2ff8314934b 0x270e1d185c108d9 0x16ca4f7c4490d9d)) (q (w 0x1582508c57f08ca 0x284e25585490b82 0x194c070827f04c9 0x15242e08a10942b) (w 0x28662a28530942f 0x220417286c3046e 0x1b542c7868f142e 0x268c36c86df0dba))) (q (q (w 0xee428649a38d9e 0x286e0b6846e942f 0x5cc3474a1d8d1e 0x28862628508943f) (w 0x1b2c19189a3075e 0x283c4c34a2389a6 0x1941c44a0f8d1e 0x5540f389e4944b)) (q (w 0x5c403280cb1282 0xee4271862f141a 0x15443618a2106da 0xc8c4d186df0b1e) (w 0x288c36684d30d96 0x27344c2868f0daa 0x16f44c2845b141e 0x11c24a0c6d10dbe)))) (q (q (q (w 0x1b742e189e58892 0x10d621a83889447 0x1a3c0b88a230dbd 0xee4368862f08b6) (w 0x26144a08915073a 0x268c365832309a6 0x268e209846e9283 0x1b3a2fbc5f70629)) (q (w 0x8b431749419282 0x288e0b981710d8e 0xcec271800306c1 0x1b0c12d8993141a) (w 0x134c36589cd0aa2 0x15cc507845b0642 0x25042a085310842 0x1b544c284690b1e))) (q (q (w 0x25862c689609327 0x1b4436f85bd1325 0x15fc4ba49938d9e 0x272e4e5868e92eb) (w 0xfca506c2dd0d89 0x5cc23743f3818a 0x13740288360941f 0x261c3474a2789be)) (q (w 0x1b542a48a10930f 0x28ae065840c9453 0x272c4cb8a290dbd 0x28b634786dd0a62) (w 0xb9420e8a150d85 0x1b6451489c3111e 0xbf24e1c4490d1e 0x27c44e44a15856e)))))))) (q (q (q (q (q (q (q (w 0x1b7c22489c3122a 0x1b3c5138a2d0a42 0x11a4368868f0d9a 0x1b744cb898508b6) (w 0x1b2c4a083211326 0xbf24a0c4d30b1e 0xa840f44993839a 0x1443658360932f)) (q (w 0xccc20449c38642 0x270c514c46913e3 0x1374296886b07d2 0x25042c784d308fa) (w 0x270e19287a690d7 0x12fc24f83fb13f9 0x11f4435897d145b 0x163c2db89410b1e))) (q (q (w 0x250625b850890d7 0x253a517c27d04c9 0x9bc17a4a3184f2 0x99401182629467) (w 0x28de1408572946b 0x322240c3130901 0xc441ea40af815e 0xd86187836087ab)) (q (w 0xd8a19dc30d0675 0xc3c1af4363861e 0xd96187836486bf 0x20da3e8c30f0fa1) (w 0xba4302483788d2 0x28e61f685448c0b 0x20123dec5cb0f79 0xc1419448058b02)))) (q (q (q (w 0x77e0cb81de860b 0x12d2194c4870965 0x122c29f44b3890e 0x8ce0cc8232896b) (w 0x7721e5c3090795 0x6540d24197832e 0x7760cd8478834b 0x203a0cdc19b08f5)) (q (w 0x36c450447988c2 0x14fe234891688f7 0x266a407c46512b9 0x11744b848a181ba) (w 0x1f8e2e387e2922f 0x1162400c2d51001 0x11843f744598b8e 0x6660cc85ee8fdf))) (q (q (w 0x252a2f7c5811171 0xb6c40948b98afe 0x252e2bf843a9027 0x25124b8c5cb08dd) (w 0x117c23949458b02 0x25a623389689337 0x55a51dc45d1351 0x171c2804a3d88c2)) (q (w 0x290622e843c947f 0x159a404c30d1011 0xb544e245678b86 0x174e2e98000938b) (w 0x22eac5d50001 0x177c0ce40018ba2 0x177e2f0819c8ba3 0xc520cec5e30339))))) (q (q (q (q (w 0x17f418a45e18bf2 0x178e3118602862b 0x17a22edc6230bb5 0x18942ef45e98c46) (w 0x178631285e08bbf 0x17ea000c6210001 0x187418a45f98c42 0x176630885d8862b)) (q (w 0x17fa2e9c6110ba5 0x17d42f345fb8c22 0x17b62fa85ec8bcf 0x7722eac5f50ba9) (w 0xc2c0cd41dd8616 0x77624281dc8337 0x11fa0cdc4850335 0xc4c007430b8626))) (q (q (w 0x17d634c800e890b 0x3a2fec73b001d 0x1cfc00745ff8e86 0x184633c800e8c07) (w 0x3a30ec747001d 0x18e400746218e7a 0x18962df88008c47 0x17ba31cc2e10fdd)) (q (w 0x117c4ab42df85be 0x19e623289608bdf 0x28ea39ec17112d1 0x16f450847ef8b7a) (w 0x159e2a485669003 0x21aa4abc5c112f5 0x224a4b0c6cb13ea 0x3a4bdc3970092)))) (q (q (q (w 0x24524fac0bb0672 0x96c11e4a1189f6 0x290e059840a9477 0x291636784650d1d) (w 0x10ea523c5890b65 0xdec2864a4986aa 0x293602681ec9497 0x133a527c1ed0569)) (q (w 0xafc40e4a51852a 0x29561aa844094a7 0x14da49ec3e11279 0x256252bc52f07c6) (w 0x12c1b14a5986aa 0x297627d850894b7 0x175a52fc27905e1 0xb1449b4a618592))) (q (q (w 0x298e2a08a04926f 0x2892532c44d12c5 0x11d429b4a25874e 0x29a62a585b294cf) (w 0x14c2535c28905fd 0xf1c5334a6d878e 0x12dc4b24a67845e 0x1f3611787cc94df)) (q (w 0x237625b88dd0a1d 0x29c607180e51125 0x1042539c1bd04c5 0x58c4b44a758672) (w 0x29e613f865294ef 0x16ca4a5c3551295 0x13a42864a7b8a9e 0x16142d94a7d8b46)))))) (q (q (q (q (q (w 0x2a06065840e94ff 0x251a541c01f001d 0x12c4494a858b0a 0x2a2629d8a12950f) (w 0x16ca545c26d05e9 0x13ac2cf4a8d8b0e 0xe1e1aa8386951f 0x1b72548c53b0dbd)) (q (w 0x13ac4624a93928e 0x2a5e2a685b2952b 0x15ca54cc3c70815 0x2b40634a9b8a72) (w 0x104254ec153029e 0x17dc1e54a9f8042 0x27a64f484dc8bef 0x1b62550c3c71491))) (q (q (w 0x16145494aa393f2 0x1434511868e9527 0x288e236846f073a 0x27a2552c3c70875) (w 0x27a6435847d078e 0x2622553c1cf0215 0xfd42db4989835e 0x2aae29d859c9553)) (q (w 0x16dc556c4011301 0x27342a486d508fa 0x1b5c4a386db10d6 0x1022557c57f0dba) (w 0x2ac621d8325078e 0x103c20480b507a9 0xcbc25c849e9567 0x2ad60af84708973)))) (q (q (q (w 0x10f255bc4750a2d 0xcbc24f4ab9878e 0x2abc18e8a269577 0x13ac36b858f08fa) (w 0x15244ab86d509d2 0xe0c36586df0b66 0xe8c54986db0dba 0x11f425c49578db2)) (q (w 0x2af605483ca955f 0x1b7a55fcaaf09a5 0x2b0e2748ac18b3a 0x224c19c81b9094d) (w 0x289c435835b07a6 0x163c23e8aaf09ba 0x2af421d4aaf8d96 0x13c418a8607122e))) (q (q (w 0xd5436486d30b3a 0x2abc36b86df09e3 0x155c36a86c31586 0xe0c2d985490a96) (w 0x2a4c36d84150832 0x27e42abc9570dba 0x255e116850e8c0f 0xf6627483d91581)) (q (w 0x17da557cabf155d 0x10fc21d80a907b2 0xe841cf86c90da6 0x1b5c1aa855708da) (w 0x1b542a586c3155e 0x1b642d986dd0a92 0xe0c54986db0c0e 0x155c30386d91446))))) (q (q (q (q (w 0xf6623e84dc8153 0x2a22abc0e1081d 0x37c4e040a99332 0x39453a460793ee) (w 0xdac1b484ca8d93 0xdae2eb861a86d3 0x231a265c17305e1 0x2a436746d38a76)) (q (w 0x26662bc85b68153 0x4224e0c03303a1 0xe8c23949f7815e 0x2abe13682f09447) (w 0x11f41ec836f144d 0x2af619c840e944f 0xaca55fc2730acd 0x2b0e0f38ac1824e))) (q (q (w 0x2b1606f80db1125 0x2a605489a10d9d 0x16824d0c5930b6d 0x13f4493455f8abe) (w 0x42c055810c958f 0x273436740ab85fe 0x2b2e065815a9593 0x98a054c0a90da1)) (q (w 0xd541c44acd846e 0x2b462298470959f 0x13f2569c22d0605 0x272446e4ad586f6) (w 0x2b5e1d1847091bb 0xbf256cca970da9 0x9041354adb8502 0x2b7e209857295bb)))) (q (q (q (w 0x1f42570c10f02b1 0x7142854ae387be 0x2b9e27b84dc95cb 0x2ba621284210645) (w 0x127a575c4130f79 0x12f455d4aed897a 0x2bbe0728abc9577 0x10ae216842b0645)) (q (w 0x2472216c28d0605 0x12dc5028af187da 0xf9c1ba87a895e7 0xc7c261891c8f53) (w 0x2bde146857695eb 0x2be6207849d04d1 0x2bee14380e10aee 0x1b6a57ec4131335))) (q (q (w 0x24645724aff94fe 0x12dc50285770a72 0x8d413549198dbe 0x1b7c224891895cb) (w 0x1b6c36785850da2 0x127420649198152 0x15dc2b9826907c6 0x2792580c28701c2)) (q (w 0x1b7c36786d90746 0x2c042a185729607 0x2c0c0b68653050e 0x24644e6854f0d86) (w 0x1b3c36886df0d1e 0x273248cc0a90db6 0x1b6c48c86d50a9a 0x15da48cc6cf0dbe))))))) (q (q (q (q (q (q (w 0x2c0e25f8b01850a 0x25a2582c0330215 0xe8c4924b07823e 0x104c25b8aa2924b) (w 0x246405486cf0892 0x60420989709547 0x10a432989570d8e 0xe8c1d286d90c5e)) (q (w 0x2a8c584c46d073a 0x246420986cf0892 0x2b6436886df0152 0x246636d86cf0b0a) (w 0x2a8e435858f1551 0x2a8a503ca070a5d 0x2a8e48c80a9084a 0x16a425e84d313d1))) (q (q (w 0x12f636f84490b1e 0x27a620184c910d5 0x2b6643583470819 0x2b64585c51f123d) (w 0x27a62c785b713d2 0x2b6436289ab14e1 0x10fc1e3810f023e 0x2b662d4868f0876)) (q (w 0x2b641a989e909b9 0x16a421d49e98b1e 0xc7426184fc95b3 0x1b7c22489e909a6) (w 0x12f436a85510d86 0x12f605489191546 0x1b544f4c47d13f9 0x15dc14286c30aa2)))) (q (q (q (w 0x2a8c48c80a9097a 0x28fa25ec6d10d9e 0x992551c3a309d6 0x2aa42964b0d87f2) (w 0x2a8c26286d89553 0x2c3e05486d70952 0x18bc4ab89d90d8d 0xe741d183a50db2)) (q (w 0x2c24054495788da 0x2c2658784130892 0x1b7a587c2bf11b9 0x2c2636884bd1612) (w 0x245a56cc3c715b1 0x250c362868f023e 0x1544361844915b2 0x1b6425b847f0daa))) (q (q (w 0x2a448c86cb124a 0x249625486d706aa 0x255c56cc28f0ca5 0x255e36f84490152) (w 0x144c20d841709e1 0x255c56c84491232 0x15bc29c85770b52 0x2a436b86df124a)) (q (w 0x2a625e86d11612 0xac225ec0cb1479 0x2a436744f1846e 0x2a636f86cf139a) (w 0x2aea48cc1c50a1d 0x15442d9492588fa 0x2aee27b832292af 0x127a56cc5390ae1))))) (q (q (q (q (w 0x28743294b098666 0x2c463688429143b 0x1d44594b138826 0x120c1ae83930736) (w 0x15cc502825d094e 0x2acc20783e314e2 0x1b5436189f10666 0x1b6c365854d0a9e)) (q (w 0xcd43e7840e962b 0x2c5e03a839a8f9f 0x2bfa58cc4bf1611 0x2c4c05486cd162a) (w 0xeb40bc847095ff 0x2c562c185b29627 0xe6257fcaff0d9d 0xccc41b87cf150e))) (q (q (w 0x2c7605982b09637 0x287258fc1c70605 0x2d42074a1d8f72 0x2c6e4f883331636) (w 0x1b3c36d8aff1525 0xc7c1958ab29527 0x2c86024839695ff 0x2b9a555c57b1555)) (q (w 0x25fc5844ae786ae 0x14ec424497f8666 0x181c1e384109093 0xe641a9804b0876) (w 0x85c2eb46078726 0x2c8e195886a842f 0x19c4140818905fd 0x1b1415f82c50d8e)))) (q (q (q (w 0xbfa592c2b70b22 0x2c942d14b278502 0x17ec30f84b4964b 0xc0c0e48af6896b) (w 0x1b1c30fc429051a 0x1b744cf8a1f0ca6 0x287e368846f02be 0x181a594c36f1221)) (q (w 0xccc237846d073a 0x1b7c2bf80a90d9a 0x1b3a236c6cf0da2 0x287c36f846d12ea) (w 0x27c42928b1888db 0x16dc05486cd0826 0x214c13449758dba 0x194c0708287143f))) (q (q (w 0x2a6421e499f933e 0xeb4592862e9533 0x1544361899f08e2 0x163c36b84eb0af2) (w 0x104c36c85790b66 0x25d436a86df0dba 0x267e1ae839692eb 0x2c661e980e30815)) (q (w 0x2c961e685410a59 0x16da591cb230811 0x1b44549846d12ea 0x1b0c199855692eb) (w 0x2b242a4854b0daa 0x194c20980a90d9a 0x11b44ba86df083a 0xdc4284446d8da2)))))) (q (q (q (q (q (w 0x25d61d784b7106e 0xe4a564c5790b65 0x21ae1ab886b07ee 0x239a595c3570725) (w 0x147c58448e7875e 0x2cb625b8a0513e2 0x102c2b9825b0a65 0x2972597c3cd0a82)) (q (w 0x2cc619183b30986 0x18bc34781710fd9 0xe5c367806100ea 0x1f3c4498b3386b2) (w 0x11fc5978b31075e 0x2c644b686c5130a 0x1b4436585510d86 0x11b45888b2d0daa))) (q (q (w 0x2c4605486cd1526 0x138c1d787cf12f5 0x163c36584d30646 0x25ee59183d3079a) (w 0x16ca489c3b31225 0x261459ac6d70afa 0x2c4636f8a931622 0x25ea48cc9190aed)) (q (w 0x246444984c306ba 0x239c59183d30f9e 0x130e3658b23079a 0x224c3628b331661) (w 0x11fc58c896d165e 0x1b742618b2d0d96 0x2a436684130f9e 0x104c2618b349667)))) (q (q (q (w 0x2cde05486cd0dba 0x14cc2c880b30479 0x154459b4b398816 0x1b5436f8b330d86) (w 0x1b3436e8413165a 0x2cbc59c4b338152 0x2cc41e68541164a 0x130c23f8b33075e)) (q (w 0x2a436686cb165a 0x1b4458884130dba 0x130e23686dd1526 0x1494449801f094d) (w 0x1ffc562896f07a6 0xc8436583330fa6 0x1b542a48ac88fff 0xc74190842f0ffe))) (q (q (w 0x154c05486cd08da 0xe623ffca930986 0x296e199883714b6 0x1b4436587ff1439) (w 0x2a944b747ff8826 0xd4c1ac8ac50d9e 0x181c3674ac5906e 0x11fc4be846f07ee)) (q (w 0x10bc36b857d158a 0x1b2c18e832110d6 0x2a43668a930da2 0x1ffc20984c30aa6) (w 0x1b443658a1d0dbe 0x104c36889df0826 0x2c6c1e688e688ff 0x2582303c6cb13e2))))) (q (q (q (q (w 0xe4a365c97b06ae 0xcac3e78399150e 0x2c8c1e986cb0766 0x181c36a8549166a) (w 0x13ea1d9c0a90d9a 0xecc36f460786e2 0x181e30389148767 0xad2365c4bb12a9)) (q (w 0x11fc1d947ff8476 0xece261846d1526 0xeca236c36f1235 0x2a605486cd08d2) (w 0x2c221d9c57b152d 0x6e4501447f896e 0x1b444f786de8987 0xf7c1ea40a98152))) (q (q (w 0x103c05a89f090d7 0x129248dc33308d2 0x2c44b74961837a 0x9742b9497b8172) (w 0x12fc147857693bf 0xcb61968aec93e3 0x1022501c4590c5d 0xac250ec32b07a6)) (q (w 0x112c21f4a878ff6 0x1b444ce80a89527 0x267614585768153 0x2202562c3ad15a1) (w 0x26e43384ac9859a 0x1b6a588cac915db 0x57c58849cb9396 0x2c6e1f485429623)))) (q (q (q (w 0x169c2824b238ae2 0x57c0c48a02965b 0x57c05485a715da 0x2a2576c2ff1407) (w 0x114c2d14b2f9592 0x104c57686d89667 0x18bc0bc845895db 0x2cd63688413044e)) (q (w 0x19c259bc1670d1d 0x1252597cb2f166a 0x2c441814b3588ea 0x2a42d38aed165e) (w 0x2bb620986d10db2 0x1b1416e827d0d85 0x169c42442dd859a 0x2c460e283008d8b))) (q (q (w 0x2a42d38b3708dd 0x2a416e867108a6 0xb745018b1085bb 0x1b4436f86d915da) (w 0x29e436142dd8826 0x11c2361c2e502da 0x59c501c62f075a 0x22041668671044e)) (q (w 0x27bc18185a70d1e 0x29e636c80a905fe 0x57c05485a708dd 0x2bb636f86d114f2) (w 0x1074329818b1405 0xbf44908a038dba 0x2c460af80a90b4e 0x169c54dca9b0b41))))))))) (q (q (q (q (q (q (q (q (w 0x2c4415b80a90b56 0x2a42d38aed1406 0xb7453c815f0db2 0x1b7c4f786df0da2) (w 0x1b0c23742dd8da2 0x27bc34780a90b4e 0xeb40bf84708d87 0x194c13f898693df)) (q (w 0x1b0c14586dd083a 0x1b7c36882dd0152 0x8c05a800e85bb 0x1b0e19a840e8ca7) (w 0x1bea501c4490df5 0xccc3f84a799352 0x2c460e981f895db 0x11ca597c2790df1))) (q (q (w 0x78c15a4b378826 0x2cee026800e9673 0x139a59ec41d0fdd 0xec41b14b3f88fa) (w 0xf7c3e94b418736 0x2d0e29f8335081e 0x11625a2c41d0df1 0x11243754b47883a)) (q (w 0x2d2e10c82f29693 0x7e22e7c57d0b9d 0x1c40ac4b4d80e2 0x2d4610882f2969f) (w 0x2d4e13b82c705e1 0x174a5aac20d0ba1 0x6725abc119023a 0x15345464b59841a)))) (q (q (q (w 0x2d6e5a486fa951b 0x2d761f483df0a59 0x8125afc077040d 0x78c1594b61844a) (w 0x2d961078a5296c7 0x1b825b3c47d16b9 0x1f41cd4b69901e 0x2db623485b696d7)) (q (w 0x81a5b7c1ef0411 0x6ac2504b71844a 0x2dd61b6836296e7 0x139c26f837106c1) (w 0x2de611389d496ef 0x16ca5bdc23b0561 0x2dfe16d8b7d8b96 0x2b60a780ad02a5))) (q (q (w 0xf625c0c1cf0141 0x6ac1014b8389fa 0xacc05b82ae970b 0x2e261bd8914970f) (w 0x10fa5c5c05d0295 0x11940ac4b8d86aa 0x8dc3ba4b8f8226 0x2e462c0857b0e0e)) (q (w 0x13325c9c1790cdd 0x1e41cc4b9583ae 0x67c0fd4b97866a 0x2bc6578856e9733) (w 0x103a5cdc543123d 0x141a5cec4090ca6 0xdb41df4b9f8952 0x2e8e13782f09743))))) (q (q (q (q (w 0x3a5d2c86b081d 0x8f429b4ba78166 0x2dd65ba83989753 0x2b8e1cc8ae3081d) (w 0x104420583450675 0x2eb60f888d29757 0x9a25d7c21914a5 0x60432f4bb1836a)) (q (w 0x2ed6255876a9767 0x103a5dbc1d70ee1 0x2ee619a853f07be 0x83c3b983b70c7d) (w 0xce42534bbb8422 0x2efe0f484e6977b 0xc8a5e0c333094d 0x2e942084bc3865e))) (q (q (w 0x68e0d188d2978b 0x28ca469c2130c65 0xdd41e24bc78422 0x242c571896e9793) (w 0xfdc3e94ae38666 0x75c14c4bcb87be 0x7c01084a6979b 0x2f460cf81fc979f)) (q (w 0x7da5e9c50d0e1d 0x6843b74bd5833e 0xd8e26c836297af 0x145a26cc8ab1575) (w 0xdc42734abb88ee 0x16ec4db4bd989be 0x19c038862a936f 0x1a6c031863a97b7)))) (q (q (q (w 0x220c0544bdd97b6 0x2f7e1d385069107 0x1eee3dd885d0dc5 0x217617382e30d21) (w 0x3445f0c07102b5 0x2f963f7871a97c7 0x288a5ebcbd70dd9 0x3443e14a238b8e)) (q (w 0x2fa6108881897cf 0x1c7434a81710c69 0x197c0b6869c97d7 0x1a6c088867a97db) (w 0x1d744dc867a97df 0x2fce0e2857097e3 0x247a5fac5c90f35 0x16ec2804aa99552))) (q (q (w 0x18404d8bdc97ef 0x2f6427e84de97f3 0x1c64038869497f7 0x16c42d58a9297fb) (w 0x272e17389ca9527 0x2832410c8210d21 0xd542f74a0d85c6 0x16c42d3847097ff)) (q (w 0x80c0238a829803 0xb843704a83840a 0x20864108c0385ca 0x261a602c3551525) (w 0x164411f485d90ba 0x2a0a11fc2b3055a 0x21424c3c2b3170e 0x12523f3c7e705b6)))))) (q (q (q (q (q (w 0x16bc2c985911132 0x1aa446a856290a3 0x1aac2d785a7046e 0x14bc52b85448ac7) (w 0xa2414187e6980f 0x302e22986c49813 0x1c6a606c2a70405 0xe942384c0f86aa)) (q (w 0x16c41d28ace9823 0x1f963f286fc9827 0x1b1260ac355122d 0x11f425046c5889a) (w 0x7140df8202982f 0x306e1aa838c9833 0x30760e281bf0401 0x307e1d283ad0ead))) (q (q (w 0x3086224844b0d15 0x1162611c5670e49 0x10743274c258b62 0x107432f4c278d12) (w 0x1fe43f24c298ed6 0x1fe62b3870e8fcb 0x2eaa615c3a515a1 0x259c3af4c2d87a6)) (q (w 0x6cc1354c2f8e9e 0x30ce2c98b769863 0x1baa61ac4491481 0x26ea61bc6cf05c6) (w 0x16445bd4c3988a6 0x19f4229876c96f7 0x30f62378c3b9842 0x30fe2d785a70ac9)))) (q (q (q (w 0x8fa5e2c5911789 0x17a620c2ad0166 0x310e04b809f06f2 0x235e08588d70205) (w 0x16c42d381771375 0x30244238302988b 0xc0c3f348478caa 0x2174328821b1812)) (q (w 0xb944234c478fce 0x21740f987e7188e 0x311e0df8206908f 0x312641e82e50be9) (w 0x30ca625c3ad13c9 0x78c2734c3383c6 0x29b629c8a6c989b 0x313e37582d70e35))) (q (q (w 0x1bb2457cc3b115d 0x1a9a61dc69f05ca 0x30fa628c6f505ca 0x1aac354841d11aa) (w 0x314e18087e6987f 0x5842d885a71375 0x19cc37d8453108e 0x1f9c62982cd05ca)) (q (w 0x314e1458302908f 0xb9437c88470dd9 0x167a423c7e718a6 0x315627585ab0b4e) (w 0x14c262bc3d30a61 0x31665bd85910172 0x30e262dc4eb0d49 0x230261cc5b10b4e))))) (q (q (q (q (w 0x211a62ec20303c6 0x211e3f3885d0436 0x317e20589d701cd 0x31863f3821b10b9) (w 0x2f3e5e781b7040d 0x3c631c1a916bd 0x3a632c69903c2 0x81403b8c6780e6)) (q (w 0x1a72632c69918ca 0x78c35285cf089a 0x80c35682b70b4e 0x73462e8c51037e) (w 0xc0c166866f037e 0x1f9c4238c610602 0x1dc1004c6990ba 0x81a635c21d0352))) (q (q (w 0x2e9c636c01d0046 0x31c6134826318df 0x138c270858f0901 0x168c224869e89c3) (w 0x70c2b84c738d5a 0x150c1f4885298eb 0xc741e14c7798ea 0xc841df43c18782)) (q (w 0x1d403c85f48787 0x81c02481ee98f3 0x7140df8c1918f7 0x31fe290848098fb) (w 0x142a640c0350209 0x226428b4c83896e 0x321e1fe8268990b 0x7e2644c5cb1465)))) (q (q (q (w 0x14d43544c8b97ba 0x323e1dd8322991b 0x1a8a648c84f0b65 0x1fc5d34c93896e) (w 0x81c131826900fa 0x325e54b86a8992b 0x1a72249c54d0925 0xd143db4c998892)) (q (w 0x245df434f869e 0x326e0d781ab047a 0x163c34c8537139e 0x12fc2504c9d88fa) (w 0x12ec64d84a0993f 0x1a642738b83139e 0x9a25c1c47d0b1e 0x27d44be4c9b839a))) (q (q (w 0x1442c783610642 0x27d623e86990666 0x328619c83d30be9 0x163c02889f50a6e) (w 0x21742d949f588fa 0x12840d781ab109e 0x16e42bf84fd0976 0x2f6434e84630d5a)) (q (w 0x11f42c789f509be 0x27d635583330d36 0x163c1908b8314ad 0x326c2504b8388fa) (w 0x1514297823d035e 0x79c5c1897d080a 0x27d427380030012 0x25f2651c47d0b1e))))))) (q (q (q (q (q (q (w 0x11f419c8ca11706 0x27d6651858f13ea 0xe2c1d3850f0d4d 0x2e0e04d862b17b6) (w 0x12fc25080271939 0x1a7a5edc9f508fa 0x1a9c34d83250f4e 0xd4c1b683711282)) (q (w 0x1a641918bd917b6 0x163c4fa85410666 0x1e9e650832f08fa 0x163c3d38ca10a59) (w 0x28044fa47a788fa 0xd144fe4bdb88fa 0x8f44e78bd90646 0x11f42c786990a82))) (q (q (w 0x27d43d380090006 0x11f42c78aa917b6 0x7045c149cf93ea 0x10c458868f037a) (w 0x2f0a5c1c69b03ca 0x273c52b869917b2 0x2e0a5e1c47d0b1e 0x23bc19983250fe6)) (q (w 0x12fc250805107b2 0x27d42c787a71786 0x22ac4fe4b8388fa 0x6f45c184f70646) (w 0x1441ec84bf0942 0x1e9c4e78a571786 0x11f42c7869913ea 0x13c09747a79306)))) (q (q (q (w 0x1a4c2c086ac939f 0x1de42e187a093eb 0x20a438e4b8390e2 0xa0413148299272) (w 0x2f6e14988209787 0x194264ec2810aed 0xc0a650c69f083a 0x329610d8ca384fa)) (q (w 0x329e29180bb0481 0x17d2654c3550f29 0xd1c4f04cab81c6 0xc2c29b4cad8812) (w 0x32c60248202995f 0x9a413180b30481 0x32d642486aa9967 0x9a265bc21b0605))) (q (q (w 0x2b143374cb9834e 0x57c0c581870c56 0x32ee0708268958b 0x32fe1818cbd837a) (w 0x37c0854cc184fe 0x7944054cc3805e 0x32c665882069017 0x1a4442785511925)) (q (w 0x33163d386a89927 0x15242a38cc78d46 0x15c41f484d89993 0x2aa226cc5771182) (w 0xa8c1314aa98b1e 0x30344104ccb9966 0x81a606cccb10ba 0x333e0e48ccd8386))))) (q (q (q (q (w 0x1a92668c4c51181 0xd1c2bb4cd385ca 0x6ac1854cd58812 0xacc0f08ba699af) (w 0xb3417f4cd98562 0x1a7a66ec28d19b7 0x1fde3fb862b0306 0x337e37a83a30dd1)) (q (w 0x141a670c04500bd 0x44416f4ce3875a 0xb14088829a99cb 0x339e03886e8858b) (w 0x33a615e817b05e5 0x194a241c3130905 0x211c60146538622 0xf662c783d8908f))) (q (q (w 0x242a5b3c58f16cd 0x1fdc5f5490b88d2 0x2fae0c58b788fef 0x11b2594c30f1651) (w 0x61c66e446d8622 0x2b0e2c98ac29807 0x242266ec5bf14a5 0x16443ff4ceb8b76)) (q (w 0x244e23489128fff 0x2ee25cbc469172d 0x16e44244bb988d2 0x173e2dd85ce9093) (w 0x258a618c0e51861 0x118c532496388c6 0x119623287ec94cb 0x2bfa3e7c4690f9d)))) (q (q (q (w 0x1fcc16e47ed88d2 0x2bfe2dc8b5285bb 0x2f125a9c46116fd 0x171c56b4bc58b6a) (w 0x2e562c58b9495af 0x1fa266ac42519a9 0x16f44e247e9800e 0x17de18485f6938b)) (q (w 0x1b4a49bc581126d 0x11a452d46d38b06 0x12d624584b494b7 0x2b8a5d7c5c9175d) (w 0xb5c5e34ae388d2 0x2f2e1888bca978f 0x251a676c1c31935 0x171c2d94cef8b72))) (q (q (w 0x28962338a2499e3 0x1682513c58f144d 0x170c52f4cf38b7e 0x33d622e847094bf) (w 0x28ca67bc2d903f1 0x1c5a14a3385ae 0x6560ca81a29687 0x1f7a0d1c5c308e5)) (q (w 0x171c56247df85b2 0xb5616a8b0e958b 0x21a587c45d08dd 0xd82042c0850006) (w 0x21e26e84df00a2 0x1192256c5c70959 0x11a450e4cf985c2 0x1fb621287ec943b)))))) (q (q (q (q (q (w 0x316256bc45f15ad 0x17043694c598476 0x288e22f8a228da7 0x2f1a5b2c5bf16c9) (w 0xfd45e54bc78b92 0x33be2bd8cee9797 0x291a678c45f19e1 0x16f45684a4788c6)) (q (w 0x294e2e58a5299f7 0x2d0a52fc18114bd 0x153458a4b4388d2 0x1f7e2e487de962b) (w 0x237216ac5cb05a9 0x7454f48dd8b96 0x33f616d85b2953f 0x80267fc2cb19e5))) (q (q (w 0x169c4dc4d0183de 0xe943264d038b62 0x31ec1014d058eba 0x31c2684c1a71a0f) (w 0x812685c5f5001a 0xf1c5d544db89b6 0x343e19d840e9a1b 0x344641d827d17b5)) (q (w 0x342c689c01d04d1 0x220468882071962 0x69c14982e117b6 0xb86149888117b6) (w 0x23962d585a711c9 0x2e429b4bdb8d3e 0x344614988809a17 0x266a68acc7504d1)))) (q (q (q (w 0x134541499b8746 0x34661d1869e9a2f 0x137c26e805103d1 0xdae1b583289a37) (w 0x1d3a68ec20b19d5 0x17d268fc63f074e 0x3442690c07f00fa 0xb8641d82e10436)) (q (w 0x20ee284837f14b9 0x69c10182a104c1 0x1a4c111827d10d2 0x169c53e426185c2) (w 0x1ab422982b70b56 0x21a4166866f0446 0x422688c2e10d26 0x239c06180bd07be))) (q (q (w 0xb3403d818d1a22 0x340e782a1054a 0x80c4348c5d1876 0x88c1708693040e) (w 0x30e432840c384c2 0x30ec06180830316 0x1ab4130815f000a 0x32c410382cd0cde)) (q (w 0x21a462e84c50d56 0x30e11182e10d26 0xa962d885a71855 0x3484315869b1876) (w 0x57c10380c318ca 0xb3433786ad04c2 0x88c170869310d2 0xe745688c3a8187))))) (q (q (q (q (w 0x19bc06181c30a1e 0x169c43482cd0d5a 0xb8434982230b62 0x17d2061c26102be) (w 0x2e1c1028047000e 0x164c0f182b3130e 0xb8434988c304c3 0x30c568c2f70446)) (q (w 0x31761aa84ce8187 0x34461118ca318d1 0x2b46170869315a2 0xad40e185931181) (w 0x30ac34d4d238406 0x319444e862b1876 0x57c2d885a71892 0x21a4166866f0d5a))) (q (q (w 0x34440618c6d15a2 0x30ae11182e10d26 0x239429c88d51919 0x230466884bb0616) (w 0x348c0f182a71876 0x30ac05880b3016a 0x1ab415b8d110186 0x21a4166866f0446)) (q (w 0x30e170869315a2 0x30ae35488d511c9 0xa841314c8d8d3e 0x30c688c1a70406) (w 0xb843498ad110d2 0x69c13140c38446 0x1bac0898c0495a3 0x81437481e30de6)))) (q (q (q (w 0x20840c6808d076e 0x36c17286ed0ce6 0x301606180e30446 0x1bec2628b451a05) (w 0x143c06d8655168b 0xb9433986ed180a 0x38c0af82230186 0xac42c988c2980b)) (q (w 0x208460282cd10d2 0x2cc058822301c6 0xc0c13e8846980b 0x69c65848478446) (w 0x31b417088331a07 0x30c4238c050446 0x88c13e88691a22 0x55408986ea9a23))) (q (q (w 0x18c4376867300ca 0x22740c581870dd2 0x3444410883d01ce 0x88c0658c6d180a) (w 0x30c423815f05ca 0x227460886e882ab 0x14d2602c5b10b4e 0x239c37b830b07a2)) (q (w 0x21240f182a1054e 0x333c37c82030106 0x143436584c50386 0x168c29c84e90a16) (w 0x342d585a70b42 0x19cc2298c051892 0x21a415b86fb030e 0x62c31886ed1812)))))))) (q (q (q (q (q (q (q (w 0xb94423815f1042 0x1ba229ac2230186 0x6a4103807f054a 0x1bb433986fb0a6a) (w 0x88c0c581870c62 0x30c172884702be 0x14d61db818c854b 0x88c16688c310d1)) (q (w 0x2d1461d46cb9042 0x1b2c33985350a1e 0x1954423815f0446 0x14d606182e5054a) (w 0xb9437d8a650dd5 0x19cc06182e50dd2 0x14d437980c305ca 0x14d636580c305ca))) (q (q (w 0x20841668c1910d1 0x211c04688a28d97 0x78c10282030186 0x63411188210a6a) (w 0x208429a81e30d96 0x23615280c3108e 0x232061c1a70405 0x5540468269034e)) (q (w 0x3272046c08d04fa 0xa9626281559646 0x220442e8281046e 0xff42db4535811a) (w 0x15c41f485430b22 0x1314365c281193a 0x2204140853504ca 0x17d229ac08d10ba)))) (q (q (q (w 0x23f2423c89305ce 0x217416688fd8452 0x28ba5a2c08d1102 0x28be0f381290162) (w 0x1aac3378c390d3d 0x134c17386ad0ca2 0x3840af818d0776 0x98c0e1850b0a1e)) (q (w 0xabc17c82f704ca 0x14d442e8237145e 0x2d1404688810b26 0x134e070826485ef) (w 0x21741738a7104d1 0x1a7c5668c2a945f 0x6b451786ad0cde 0x28be42e8881108e))) (q (q (w 0x29c63568c8d0cdd 0x19c43688c0b0dbd 0x29c417389cb0dba 0x2a4a538c85d04c6) (w 0x1b3c33886d10226 0x31cc34e4c0585ce 0x13a42738353180a 0x70c0d7850b0902)) (q (w 0x21742d585a714e2 0x26aa538c8810b26 0x21740f38a7105ee 0xbf415b8b450a6a) (w 0xbde04682291102 0x8d413280e310b9 0xbf415b82f7145e 0x14d4046885d1102))))) (q (q (q (q (w 0x217413e8b450452 0x113442442f7811a 0x217417b8ca2945f 0x217217bc229011a) (w 0x29c6114808d1946 0x301a5a2c591055d 0x70c6064c05846e 0xc2a605c5911182)) (q (w 0x2b34606cc07035e 0x1b1436d89cb1857 0x1b7436786df0ce2 0x30aa362c27d05ce) (w 0x32d435449cb846e 0x1ab4337844d1396 0x2b2460586c50d3a 0xbdc13e82fd056e))) (q (q (w 0x23442e88810b4e 0x16da046c2290a6a 0xe9c67542f79996 0x1b160de8acc8a6b) (w 0x150a564c4eb0a05 0x14ec3cb4c0b87c6 0x11343b54c2b8f36 0x334c3794c738d12)) (q (w 0x16bc2d58aba991b 0x19bc17286729577 0x169c5a48470996b 0xeb4634815f0b62) (w 0x6240468c510c62 0x31a43f38cb51876 0x57c6004b499042 0x2d24172862b075a)))) (q (q (q (w 0x31a465a8c3b0312 0x1f9c0468c511042 0x30ec5a482e51932 0x1a7417286ea9693) (w 0x332e5a4844d1803 0x334e37b853b0df1 0x334c17288d50d51 0x344610d82fc99a7)) (q (w 0x13c0944d238516 0x1a6a5c3cb870566 0x2e6a692c6e905ca 0x12a42804b9b87da) (w 0x23162d388c49a4f 0x34a62c981e3130d 0x2084634815f15ad 0x332c3f3808d18a2))) (q (q (w 0x6a41034d2b9876 0x227462c8d211892 0xbf244ec85d1042 0x334a62cc7e70516) (w 0x349462c8539113a 0x169c2ce82b71a56 0x63244ecccb0b56 0x16c444e8221158a)) (q (w 0x31444108c6910ba 0x2d2409887e7011a 0x348c37c489d9876 0x18c40c58655083a) (w 0xb942378471075a 0x57c2d885a7113a 0x234628882118d2 0x30ec66582b70fce)))))) (q (q (q (q (q (w 0x2e1c42f489d90ba 0x13ac646859303c6 0x2d24098889d09d2 0x314442e8821056e) (w 0x300244ec7e7011a 0x1ffc0878c3b1526 0x2e140d484811892 0xbe465a82031016)) (q (w 0x137c3f38c69059a 0x217c1a9859303c6 0x261a17cc85d1042 0x217c18782f90436) (w 0x13ac646859303c6 0x3144410885d09d2 0x2b1a17cc7e7011a 0x137e189830f0632))) (q (q (w 0xb3465a8b331875 0x164c26f8c61130e 0x208442e85ab0b4e 0xbe444e87e7011a) (w 0x2a4e22485ce85f3 0x2346288c011876 0xbe4646889d0fce 0x2342e78c5085f3)) (q (w 0x78c646889d0fce 0xbe642e882105f2 0xbe617c84491801 0x30ea44ec0cf0ba9) (w 0x169c58942f985f2 0x3840854ac78b62 0x1a52589c4130066 0x2cce0af817b135a)))) (q (q (q (w 0xbe42d88ac51625 0xb2c2e74b139812 0x2ccc2378b130d2a 0x16c42d38ac70c56) (w 0x11a44d04ac79812 0x2fec0d784809627 0x79c17c82370b26 0x13fc35282e10d26)) (q (w 0x223c562810a89ff 0x13fc2fa81b30032 0x22a420985b104be 0x1a4c17c86511812) (w 0x302417c8cbb05c2 0x134c34f8651158e 0x663288c0905f2 0x57c0bc89ad0c55))) (q (q (w 0x11bc0bcc17b0d2a 0x2b1656a84e289ff 0x16c42d3801909fd 0x663288c090d3e) (w 0x30a27fcc0909a5 0xbe40f08ac7843e 0x23444782e10d26 0x22a43ed85f495ab)) (q (w 0x2344478ad51667 0x1a4c17c80190d4e 0x663288c0905c2 0x1a6a56acad70d4d) (w 0xc17085e515ae 0xbe435381a70012 0xb8434981e1158e 0x12045fd45e585f2))))) (q (q (q (q (w 0x173c35285931356 0x1cc4438b610d4e 0x330434a87f705d6 0xbe40f085e502be) (w 0x1a4c09386510d3e 0xbae00c866f05c2 0x223c2f2c1871981 0x19bc32882f905d6)) (q (w 0x2ccc17c42eb8032 0x194460482e10d26 0x26fc44742eb85d6 0x302400c866f05d6) (w 0x6617086930ca2 0x1a9c2d885a713dd 0x9a2175c88f011a 0x2d260d689ef81ca))) (q (q (w 0xa0461f4b6185f2 0xbe411b8b6104da 0x6434f82e10d26 0x6243154b61911e) (w 0x2e1e166830105d6 0x17d417c827d1469 0xbac113862a9803 0x17d45b08c0085d7)) (q (w 0xbac4474b61911e 0x2ba2175c0190d3e 0x2b3424084e506b6 0x15cc2b881c3097e) (w 0x2392272c5930016 0x311435584e50a72 0x1a9c27484eb0d4a 0xb84349827d011a)))) (q (q (q (w 0x168c44782b705f2 0x2d842d585a7056e 0x139600c869f0cde 0x1aaa5a2c2371689) (w 0x139456d89bb9376 0x16c42d3866f02ee 0x223c00c869f05f2 0x62418044e585d6)) (q (w 0xbac5c384e496c3 0x6434f82e10d26 0x38c13242eb911e 0x8d45c3c27d09cb) (w 0xb8434982f905d6 0x2e1c44742eb911e 0xb8434982f9046a 0x30065398ada970f))) (q (q (w 0x9f417f4c3b8502 0xbfc13e82f8987f 0x57c0bb866f059a 0x311644782e10d26) (w 0x6f417e82b70b9d 0x23435382f904c6 0x3272624c6a5111e 0x18ac0e48c250826)) (q (w 0xbf436982270d56 0xbe411b82a10d52 0x1a9c35282e10d26 0x31144478c49011a) (w 0x1b4e34f801905d6 0x12a40dc80250949 0x169c50985610d46 0x8c13240258b5e))))))) (q (q (q (q (q (q (w 0x17d22b0c237159a 0xbe436981e71692 0xbac5c382e10d26 0xbac14089ba85d7) (w 0x16c42d3888f188a 0x6600c869f05f2 0x65a175c1b30be9 0x116434f45eb8bd6)) (q (w 0x23410f888e8da7 0x16ac44c84cc9377 0x284e35686a509d6 0x1f9c5a4c0e315c9) (w 0x1a7a5c3c2e10d26 0x5f42d885a71366 0x348403b869b0c56 0x1a542fa81b3040e))) (q (q (w 0x223c170869303c2 0x26ce3f38c090ca2 0x223a612c41d0d3d 0x26ca622c7e7034e) (w 0x19443558b87184a 0x1f9c1428c451812 0x2e1e60c888e9367 0x104442d83451221)) (q (w 0xadc15743458816 0x309623b84cc9223 0x7140df89b30405 0x32aa4d9c27d111e) (w 0xce42524c499862 0x1ab2630c30b18b3 0x26ce4d98c8d85f2 0x32ae003800b0be9)))) (q (q (q (w 0x80a65ac01f1a25 0x332e2bb8cc18392 0xb843498acd1645 0x62669cc8d1366) (w 0x1ab400cc69f1932 0x150e11b85429a27 0x323466981a71a25 0x349610f820299a7)) (q (w 0x1ab400c8cc119a5 0x26e64dc866e8033 0x332c00c81c319a5 0x344c64681a71366) (w 0x332e11a84e48033 0x323411a89b309c9 0x223a669c2e10d26 0x1a4c166812705d6))) (q (q (w 0x1a72175cc8d05c2 0x21243564a2f945e 0x301a695c0190d56 0x12ac69586a9166a) (w 0x1a9c22681af0d46 0x16bc447808d0d5a 0x67c15b80190d56 0x98c34e82eb0cde)) (q (w 0xad466989b3191a 0x98c0d382e10d26 0x18aa175c9b3191a 0x82c10c820100e6) (w 0x2cd647787d8889b 0x80a695c0e10ca1 0x1a92696c2d30436 0x2cb427484eb09c6))))) (q (q (q (q (w 0x12c039862b074e 0x334c690869b089a 0x113465a85f4889b 0x26cc69682cd0d2a) (w 0x323469286a70d5a 0x113666982e10d26 0x1a8c55dcabb0d49 0x8bc22688870fb2)) (q (w 0xbac11b86a911aa 0x641708693191a 0x1aaa226cc8d034e 0x1ab43548019145e) (w 0x113444782cd0cde 0xb8434982eb046e 0x1a9a175c2b7191a 0x14ec15b808d18aa))) (q (q (w 0x28be29d8c54889b 0x3234131819f10a1 0x214617086931366 0x13cc2fc85eb09a1) (w 0x21242cf83690862 0x14ec17085ab0b4e 0x1a9435086970792 0xb6435486ad0d3a)) (q (w 0x1a4c2c985911132 0x2144257851505c2 0x223c0da86a31132 0x17d401c844d0d2a) (w 0x1ab435480230a76 0xa8c13182650d4a 0xadc17585930b22 0xb8434985af0b56)))) (q (q (q (w 0x643558c8d1366 0xc945e242eb99a6 0x67c156849904be 0x87c6928a83130e) (w 0x323417086930b5e 0x23444782eb1956 0x87c130889919a6 0x1a9c046888f04c3)) (q (w 0x2d1400c86ab0956 0xb843498c8d05d6 0xbac5a28260855b 0x223c1708693191a) (w 0x22643e54261811a 0x16bc157859304c6 0x32341758b451366 0x2aea1b4c2e10d26))) (q (q (w 0xbac5a286a90b26 0x8bc1708693191a 0x32121e4c2ad06d2 0x2d1435485af0b56) (w 0xb843498c8d05d6 0xab61568369045e 0xbf21b4c2130c55 0x2fec15644319366)) (q (w 0xbac5a2848d0902 0x9841708693191a 0x6e44f742618792 0x323413086a31366) (w 0xf2627586ac855b 0x344c0da8cc11029 0x2d1424182610d46 0xb843498c8d05d6)))))) (q (q (q (q (q (w 0xab402785f484c3 0x164c1598cd309ce 0xbac170869304c2 0x3746508024855b) (w 0xab2012cc8d1366 0x164c157822f156e 0x1aa42d785ab04c2 0x1a4c64682eb168a)) (q (w 0x2d1435488d505c2 0xb84349801905d6 0x32d46674019991a 0x8d4624826484c3) (w 0x26cc13085f5055b 0x1a4c44781e1191a 0xab2130c01905c2 0x1a4c0f08c8d1366))) (q (q (w 0x145a156c01905c2 0x26cc2d785ab15b2 0x12ac13c856285d7 0x26ec35382eb0d56) (w 0x32d41318207045e 0x226415685f50366 0x194413088150d46 0x1a5464689b31666)) (q (w 0x78c24186a903c2 0x641708693111e 0xab60da826284c3 0x32ba175c4e50be9) (w 0x2b3413281b50ca6 0x78c13082370b22 0xb84349888f03c2 0x98600c8c8d1366)))) (q (q (q (w 0x32344d981ad05d5 0xbae64689b304c6 0xbac150843104c1 0x10c600c82e10d26) (w 0x8dc35488d50049 0x98404686a70aa6 0x17d40d689b304d2 0x1a4c64682eb046a)) (q (w 0x57c369402585c2 0x1aac64e82ff0826 0x1a9c4d985b1004a 0x72400c82a1011a) (w 0x98421882270c56 0x3234170869305d6 0xbae2348396804b 0x64012804900a2))) (q (q (w 0x6bc1344431873a 0x23468c86a6895f 0xa8417e44f384c2 0x272c22686a88a2b) (w 0x32344d982b10d5a 0x79c352804d04c2 0x641708693004a 0x284c351444d8aa6)) (q (w 0x10c454a86ac8ac7 0x1a9c2d3890b0d46 0x1240288261011a 0x1a4c01281e70d4a) (w 0x1132218c01905c2 0xb8434982370b22 0x6bc2b1444d991a 0x23435381d3191a))))) (q (q (q (q (w 0x1a4c01281e704c2 0x158e226801905c2 0x98404688c50d4d 0x16ae218869b09e6) (w 0x16ac3518d270941 0x1a9c2d383c90ac6 0x13cc3528261011a 0x113424184310d36)) (q (w 0xb84349802503ce 0xa9c60040258032 0x1a4c00c89b30556 0x943558c8d05c2) (w 0x321c64e42a784c2 0xf2656d81c9037a 0x1ab45ed853918e9 0xa8416682630cde))) (q (q (w 0xa9c2db83c9056e 0x6413080250d56 0xb8434989b3191a 0x963f7869c8033) (w 0x98621e8a6d0b41 0x64153c7f31399 0x1a8c2dc85490d5a 0xf26356869d035e)) (q (w 0x9941e486cb0d55 0x9f413181c304fa 0x12fc5918b028793 0x1aac4a4854d0d46) (w 0x9f435680191092 0x8dc44482b70d52 0xb3433786ad08a6 0xf261e487f30d3e)))) (q (q (q (w 0x5dc0bc82890ca1 0x27220bcc2cd0cde 0x1ab422985bd0fe6 0x1a7c0bc82cd0cde) (w 0x10c64e6869c82f3 0x640bc850f1926 0x1ab42de87f30792 0x10c20bcc69f0452)) (q (w 0x223435444318032 0x1fcc2de8430889b 0x1544218c6ad0d3e 0x13ce35183c90d22) (w 0x1aa42b1c7a70d49 0x16c62bd857d0b57 0x1e9c2f5c5cf0d49 0x29ec35445f988a6))) (q (q (w 0x1a9c27985b10bf2 0x1fcc34f85bd02f2 0xb3433782b70032 0x5e61e486910d5a) (w 0xf262b88b1b0aed 0x1292279c28b097e 0xff42038577037e 0xadc42445f9896e)) (q (w 0x1b2e1418cb88d2f 0x1d32369c06519f1 0x6a410147cb88d2 0xb8414e48518452) (w 0x21ee43d80a89113 0x33e444cc1110cf9 0xb843fa48c582b2 0x26ce031889e91ab)))))))))) (q (q (q (q (w 0x26ee2c581d7099d 0x272e3a783550ebd 0x1b824f7c58b0539 0x22ea509c2e105c6) (w 0x47c44c48bb8b0e 0x29b61aa86789133 0x29ee2c385830e19 0x94a54ac5510f11)) (q (w 0x1bca129c2310a9e 0x16ca55bc6e103ae 0x10402e4abb8b86 0x19ba56cc153029a) (w 0x19d2596c115023e 0x2b3c3744b338226 0x5b431f4acf8de6 0xb840fc4bc582d2))) (q (q (w 0x2916522887a97b7 0x2f6a600c063171d 0x1fcc2d94bdb80c6 0x31560eb8bda9893) (w 0x4ba233c4670719 0x26da642c00b001a 0xec5d649b785c2 0x173a01dc1fb03ee)) (q (w 0xb8414d4bad857e 0x32ae0de82089943 0x1512657c1d303ed 0x5ac1784cc187d2) (w 0xdfc27e4cd384de 0x346624883289a27 0x349606d80df001d 0x1d3a693c4bf1339)))) (q (q (w 0x1c444f4d2d80e2 0x1dcc2dd87789a5f 0x34ce2bf87789a63 0x1d7a69ac4690e9d) (w 0x1fcc5f04d379a66 0x19fc5c7875e9a73 0x34f603187c29a77 0x6269fc2db0031)) (w 0x14e456f4d4185ce 0x240c3d2872495bf 0x1bcc0d087848f4b 0x481c1fb0fea))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(12,516126),(18,563003285641101342),(27,954875284208885897),(29,136123914157001050770304436170552747638790),(66,113261375783055),(67,9224435015574619799756),(70,16174817343),(84,95663820357678),(85,66801121396443998319747208),(86,8117414157133615882380),(87,116560246309013),(97,100617126535338),(149,12483526811),(150,6604483851631446155290),(170,9187568547373482705079),(188,106115557187614),(202,2089335797133173826439968242941962),(203,10994520702001000833034),(204,34458075451054643992690706),(205,194621209395299),(206,1819509228529090594),(209,4464548966684519170080),(210,1324114369164140550),(238,194621209362531),(239,10994736881380184383498),(267,123616834470152191827386402),(281,11289920813158069854226),(287,6936818044912077586578),(297,4243030392569445408790),(299,5571448169104866164774),(304,340322745831896290166501745284304586899482),(338,9187568552321285030071),(339,576529479699750974),(342,1040432681274720431),(354,37783433147766762685849629),(362,41377110001486067257503549450413891616),(366,131954348769326),(367,4612167936026263920666),(368,516155),(373,114363102478478),(379,8929224034708897587366),(380,12214837311),(386,1468229558448218118),(389,15705358563),(394,14794739153262386675778),(404,1621361843598311496),(406,1121523315976560841),(413,1035941177416278150),(418,999920627405652118),(423,1094503917571219657),(431,128656686547147),(432,113263389532298),(433,1130528314731618442),(434,128656686538890),(436,648580472037040158),(437,297137347494842340577020051490),(451,3948026620171965292614),(473,4722929496051898105918),(480,131955422773392),(481,959381633421082768),(484,136905439903928),(485,1522279351851835410),(487,999917878827466899),(490,133055135768722),(492,1094504467595583690),(505,73752592536779443454320793),(533,1121515617918664857),(534,1121502421899804825),(536,966686),(538,37177937359920503011794958),(550,73144735016182765631029278),(555,1810588),(556,4169401061505165950993),(562,3357586677029776121870),(563,355825057190371342),(566,121510196502728),(572,436879402505281550),(573,122060086124691),(575,1121528813870399695),(576,16242229475),(577,16242262243),(578,124804368777350),(585,517971138665267270),(587,544997684231585830),(598,508966138433773641),(599,127005942538390),(601,1621361844068098120),(602,297140974714950986839901093940),(604,132506655146185),(606,5571353593511147724826),(609,1040455772629557383),(613,38689205188786497910145055),(617,101167352135833),(620,75264524669134862185595056),(621,9261323982526869790862),(623,131957167513787),(624,1062978720112394410),(626,101167352135827),(632,9224466514930870706330),(633,136905439895745),(639,100617260572735),(650,7121285486749288890539),(666,4612194984014454849553),(671,115462613680263),(673,1103498469489172659),(683,999917877821104281),(687,316950433490470847659435851833),(688,1094477526137757831),(689,133606165790750),(691,4464621029226963206169),(725,127001244287006),(728,127001982623774),(742,14351864145614343323654),(743,563012083009683516),(744,1747451634491162658),(745,14942159955973048975366),(746,15089733908562725388294),(747,1842027226665943074),(748,3318025),(749,3186967),(751,1769969632628015138),(752,14499591248083033849922),(753,3187015),(754,106115154288793),(755,3350823),(756,3186987),(757,8633639238578072944670),(758,3350827),(759,508960089509019662),(762,80273610948638),(763,34458075586179676921987090),(764,1121528813870375063),(765,14942313105852063088706),(766,1035908187906162790),(767,1089951383434608754),(768,15052993570294320398402),(769,1080944184179867760),(770,1080959577744744497),(771,132506856325323),(776,702641815480746012),(782,1116972981198831736),(783,136902150979737),(784,1053922586415644778),(785,657604719695413264),(786,562985691509096496),(796,3579078213603831308302),(809,116009685147786),(828,414381198463688735),(843,851249057170874460),(865,999917878424813703),(866,1094477526137757873),(868,1040453573807628423),(869,100617059246230),(873,3357663238223441420305),(926,3579024168757156331537),(977,783705507583754289),(978,8855301942176215605295),(979,133606435250206),(980,121510599205058),(981,999912930287362190),(982,38688024583651682209234961),(983,1117019161626460249),(984,9150422796067836272662),(985,1117024659184681049),(986,837722313356206107),(987,1094503917638443206),(988,119310703411353),(989,105565331505215),(990,436897547735801887),(991,1035930175721955355),(992,4722897959308828852283),(993,3468280637427441385486),(994,8855473062466563088465),(995,12282380438),(996,4722915988551550877758),(997,14966014030),(998,100615380738099),(999,118761216139399),(1000,119311240405195),(1001,67103389830416842886758542),(1002,954878033860771985),(1003,584374197285134641396436189324),(1004,1058448728514674830),(1005,828762948495417479),(1006,7711315536895518900256),(1007,508942495779250208),(1008,1080949679992873053),(1009,4169401061505165893649),(1010,105565599940671),(1011,12886392895),(1012,999911280751091847),(1013,12483256427),(1014,136905439699145),(1015,563003285842886688),(1016,136354878374007),(1017,95),(1018,3947882487389555646478),(1019,12886081569),(1020,594267438372170602137740836889),(1021,8965991420966902775942),(1022,9261202387537900388491),(1023,1094477525197996179),(1024,4612217496515838984223),(1025,4169256928722152669222),(1026,563016481123033141),(1027,132506722082992),(1028,72846340956976084891861126),(1029,9224435015571264102539),(1030,28412044404924499361996814),(1031,409860003831472150),(1032,38690238206454625577926688),(1033,4612122903329330626591),(1034,1044962122311065775),(1035,136904768422041),(1036,4722659249833994616863),(1037,851266649557827642),(1038,4722659249834732945440),(1039,132504104665248),(1040,12483739711),(1041,873801142584434822),(1042,102262836518970),(1043,12483256378),(1044,1572993),(1045,80273610948698),(1046,80273610948732),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1050,247613398103517356856889933858),(1051,127007553347786),(1052,1117005969500332110),(1053,1085496168627699853),(1054,819735405792378934),(1055,1040432131183337622),(1056,136905573728409),(1057,1116998272918749241),(1058,297135834677153679078179749912),(1059,783706608773414975),(1060,563016481593065532),(1061,14315123807345938333762),(1062,136347428249630),(1063,136351656632350),(1064,1085473624813813895),(1065,136903694680231),(1066,1126003273486450827),(1067,6899852479376994861102),(1068,1058448728581857446),(1069,14899765398),(1070,12215238719),(1071,1062978718233223343),(1072,105565330866239),(1073,1117025761380720704),(1074,1116998272918937664),(1075,136351656632416),(1076,1085473625686343855),(1077,133055471313042),(1078,1121524408642306150),(1079,1040453573673607310),(1080,16644055165),(1081,16644055070),(1082,16644964481),(1083,16644571265),(1084,132506654916783),(1085,102266259095598),(1086,67103057766500568564629638),(1087,15704998011),(1088,12483674175),(1089,113261375111214),(1090,1044962120432017583),(1091,1040432130981970062),(1092,549472143847800858),(1093,85766269542459),(1094,4722929497701970853950),(1095,12886327359),(1096,15503745190),(1097,783706608773414958),(1098,999881590447358086),(1099,927821796849270862),(1100,85765866643483),(1101,85768349671451),(1102,1012654900665982928595003260938),(1103,216198623187427342),(1104,12282175623),(1105,132505111232679),(1106,106114617491598),(1107,106115154436238),(1108,842274297670213779),(1109,132505715417264),(1110,72543740508641409404895374),(1111,1278045),(1112,16108069073),(1113,131955691233424),(1114,8523395675534191083655),(1115,4611978786491785805853),(1116,563014831117656126),(1117,4243030393119402549274),(1118,6494024117452704669832),(1119,4612235519711515525162),(1120,132506856521904),(1121,132506856136880),(1122,47151575232112009846972430),(1123,38690238463189494776291420),(1124,6604483882421530288226),(1125,7969930299079227023496),(1126,38690238463185095320100893),(1127,770149624295243790),(1128,3947882487389488463886),(1129,6862837375892594237487),(1130,481917598943272974),(1131,55616491363022193669849224),(1132,8191291231259122057351),(1133,37783433413511580656222258),(1134,41377110001477604666076760561070604320),(1135,1116976274834137143),(1136,1085473625552126108),(1137,9150422825756194070571),(1138,4612208489314705178653),(1139,1085484072456282306),(1140,3800308532600788828174),(1141,1126029114626760843),(1142,8744333220418295660604),(1143,1126029114626662539),(1144,38690090632502035633012768),(1145,1058448728581857422),(1146,4722875449006535221295),(1147,3800308532600855977998),(1148,4353683833214512390169),(1149,11745443982),(1150,132504104698039),(1151,7121163868116389822600),(1152,96218408689806),(1153,579425458335079908276324130830),(1154,9150449786876590481433),(1155,999917878425231510),(1156,4722929494952654798896),(1157,127007486197902),(1158,7084252354570109820987),(1159,38690090871222506590363704),(1160,1126002723126591549),(1161,132505044336841),(1162,16175169744),(1163,563003285842771994),(1164,1121528813937426640),(1165,127008090218643),(1166,1121529363693240532),(1167,16712106200),(1168,136903694680241),(1169,1058442130840731787),(1170,1121529913650503881),(1171,1062978719843958971),(1172,684627416971264024),(1173,12953551008),(1174,1094477526070509718),(1175,36875705900513246224801823),(1176,9224466514380846350490),(1177,4722875449006467973137),(1178,9039481125597648486460),(1179,4722929492202801815581),(1180,12885958753),(1181,133603213631638),(1182,1126033512673812693),(1183,131949650640955),(1184,1121528814205984976),(1185,1094498968359362743),(1186,4611978784842115702810),(1187,4722915988552356184126),(1188,4612235522459623473214),(1189,37782879889577884168896591),(1190,127007620407462),(1191,4464404833902378024992),(1192,15906717917),(1193,4501537040869876047934),(1194,132506990739649),(1195,4722915978655341985847),(1196,563012083009732682),(1197,1121528813870252208),(1198,3468397745861227175958),(1199,869298094524833945),(1200,127558852591793),(1201,3948017612972643049501),(1202,1085496168627806416),(1203,4501487493027436552234),(1204,2914864804417272758289),(1205,3468253615829677219862),(1206,16309272763),(1207,127007687565462),(1208,3579091739248066830368),(1209,999913480378343563),(1210,1121528813870244045),(1211,9224471048769685119159),(1212,4612235510914348630090),(1213,127007485812883),(1214,9224489063168194805970),(1215,15503999183),(1216,15503999174),(1217,133606435250374),(1218,16309379294),(1219,75565021909394468820607146),(1220,127005875183766),(1221,38690238463189494440665179),(1222,28413114347605971907616790),(1223,3579091732100301447185),(1224,28412671625748202878320657),(1225,128106058186928),(1226,16712098005),(1227,851278747542053002),(1228,1818747),(1229,4722875442959758254112),(1230,136904768684225),(1231,8670969628123867496587),(1232,15772401851),(1233,8006463442074871758880),(1234,74961592125354319019557047),(1235,61057026490673648194666635),(1236,38690238350587407987572768),(1237,8966176068551893532811),(1238,106115221422225),(1239,132506655146150),(1240,132506655146167),(1241,216198623187427345),(1242,38689205319405182030258208),(1243,563014832191422523),(1244,386275982495389233176312545310),(1245,486447588594638895),(1246,5719040153687721467986),(1247,869297544769020057),(1248,8560118009300832690321),(1249,896278454763905098),(1250,4612122903329330626585),(1251,5276192177532912787478),(1252,7711315536895518933024),(1253,113256879095883),(1254,4722929497700561543230),(1255,111612913737874),(1256,837769598262952107),(1257,508966138500882511),(1258,106114684551321),(1259,122060287918215),(1260,38689205319407381657427993),(1261,37783433278374451018612767),(1262,999913480378728583),(1263,9187577545775973195927),(1264,69521425955102886645530818),(1265,9039481125597648617564),(1266,38690238350587407987507232),(1267,109413756493959),(1268,1121529913650503896),(1269,4722875449007676186672),(1270,100617193570454),(1271,3947882487940049616922),(1272,136904701575321),(1273,106115154460838),(1274,12483256350),(1275,534854176828931903333271257224),(1276,38689795628729639025442895),(1277,950360688727310483),(1278,136904701657304),(1279,127558852821175),(1280,136904701657271),(1281,819708464737247286),(1282,1121530463808970968),(1283,619045284241096700763609383062),(1284,1121518915111280818),(1285,36875595084923220812709919),(1286,102266258841655),(1287,38689205319407381657427999),(1288,132506856325324),(1289,102266795712559),(1290,106115221553213),(1291,1085497266327126161),(1292,9224489063167255265458),(1293,38689205319407381657149465),(1294,1094493470600011923),(1295,1121515066820583574),(1296,136905372827856),(1297,508960090113040416),(1298,508950193568473105),(1299,73450951463264434129584322),(1300,127008090243279),(1301,118761350283287),(1302,136904701657311),(1303,37783396492999086156800060),(1304,4464404833902377828377),(1305,4722659247085215547417),(1306,101167352135815),(1307,1121530462130938039),(1308,16645005533),(1309,837771247530205330),(1310,3578947591070816616470),(1311,508966138500882512),(1312,4501442453732627988506),(1313,999917878626377875),(1314,12483674158),(1315,4722897966455654572094),(1316,36876185524866912287866959),(1317,1085489020191482032),(1318,128654538793115),(1319,75566497644411818020651146),(1320,36876222476891957244682267),(1321,4612122903329330561056),(1322,36876185524866361928048666),(1323,1126033512673747122),(1324,4612194984015730270287),(1325,1053969320358043852),(1326,1085496168627699916),(1327,4464548950739855573017),(1328,123617277192009961460629538),(1329,9187573055923462799573),(1330,4612167953620597465117),(1331,1126033504149856307),(1332,4722915988550946635831),(1333,106115489857689),(1334,3948017612972643278879),(1335,9187564044875917402320),(1336,132504104468543),(1337,101167352135857),(1338,1040453573807358087),(1339,2914864803867382726673),(1340,450648863505197826895182741536),(1341,128655343706227),(1342,596749969572003696644192960572),(1343,4722897970853902508094),(1344,122060287819799),(1345,7158129430352400441490),(1346,4722911481652784619582),(1347,619043469044415206315850285190),(1348,4612231017211802476632),(1349,6825871803763126566944),(1350,4722884453457950392379),(1351,38690238463189494776291388),(1352,783692863468625966),(1353,4612194984015663161404),(1354,1089997561647743031),(1355,4722915985253015994430),(1356,549710664971540744981271240730),(1357,616559428347356915480281186364),(1358,66498742345056558871937164),(1359,122059884716167),(1360,63775338472162517446254671),(1361,4612194984016132972623),(1362,7785075489943191248970),(1363,8597155617033971507350),(1364,1121530463943221474),(1365,4722929499351238410332),(1366,127008761438419),(1367,6825871803763126665248),(1368,549710663938396974964391100487),(1369,1089993170111594694),(1370,5940428105819401977936),(1371,8633913996085943459883),(1372,7785075489943191248922),(1373,4501550554417738793022),(1374,1040453574210011271),(1375,4464621029226963197977),(1376,9224218816400468451467),(1377,1058449279075721355),(1378,9224453029972793704618),(1379,132503433502890),(1380,4722929494952654995504),(1381,5571340082712265613326),(1382,1094477526137757862),(1383,579418204780306353283685335054),(1384,101167352135855),(1385,1085473625417711761),(1386,8854874055127276453918),(1387,508960090381475872),(1388,66498447197151379519078544),(1389,1121502422705299632),(1390,8929061901822569136274),(1391,136901546647641),(1392,5718914035301942026254),(1393,127007485771918),(1394,842273746773524627),(1395,9224457533572756660429),(1396,136903761952962),(1397,977334450822586399),(1398,1117006520397512823),(1399,1040453574210281607),(1400,1121529363693281496),(1401,9187568552323835470040),(1402,1121529364297220297),(1403,1121523865061171353),(1404,70428452388232080121061526),(1405,9187519002281566986393),(1406,8006463442073932128288),(1407,4612230989720588820512),(1408,136904768684215),(1409,136904701575351),(1410,7969822190145161576593),(1411,27505977261052074471448593),(1412,127558852821199),(1413,1121529913113510099),(1414,977397129965658290),(1415,4722803382617142657056),(1416,770149624362426382),(1417,15772278971),(1418,4722884455657577889854),(1419,8191286724913869758603),(1420,1094496769738727571),(1421,16443654361),(1422,9224218816399394660499),(1423,106115221422217),(1424,8191291231262544846987),(1425,1121529363693248696),(1426,1126036812349587669),(1427,1121502422705299616),(1428,121510599155912),(1429,8670969628123868012742),(1430,85768014356507),(1431,9150404751430072582169),(1432,75264524655613069059784898),(1433,6862891406993494630427),(1434,75566534713545298776735883),(1435,8006463442074871660576),(1436,9224430485583491883162),(1437,873792346357121158),(1438,4612231007314720849945),(1439,9224466540772346904746),(1440,579423041480217957366827696266),(1441,113809520967815),(1442,1094478076094898346),(1443,36574175444404033942659089),(1444,102816619479187),(1445,38689795484596856615600145),(1446,2914864813214439653407),(1447,28412671625756449282711578),(1448,38689795484596856615723040),(1449,549504032235331615),(1450,117269494144196338226946082),(1451,122407096840658888262115334),(1452,122105197422654854925770786),(1453,100062068449334),(1454,1126033512673779925),(1455,792729752825897095),(1456,869298093987963025),(1457,9224430486133851676826),(1458,4611978784841914384401),(1459,1094503917571219669),(1460,56221765636780341953028118),(1461,8191286724913870004363),(1462,2048207),(1463,8633913992245169733770),(1464,1085463728604979342),(1465,127558852821167),(1466,70730351734181270345859210),(1467,9224430507025847632010),(1468,106113610752145),(1469,1094478076094660755),(1470,4501537032073783025726),(1471,4501537032073783025695),(1472,8597119583838905966732),(1473,2031745),(1474,127005405601962),(1475,105565532799039),(1476,132505983910093),(1477,544755278406032920444406988938),(1478,36876185524866912287842330),(1479,3357586662186302021646),(1480,824257146489102432),(1481,702614870398582801),(1482,486447590205251631),(1483,114363102011527),(1484,752135225852944398),(1485,1121531013631811800),(1486,8191327255111224582282),(1487,1049409089505460272),(1488,941365585442832528),(1489,38688024583653881769361433),(1490,8929224046804464746642),(1491,873796744135131270),(1492,75566829861463123251609746),(1493,8486502188486216564870),(1494,4612194984015327404091),(1495,4612194960923368357905),(1496,1040432681274695830),(1497,684600475714592801),(1498,1116954837042126938),(1499,1053895093322637355),(1500,117111881121927),(1501,7711671320714378879023),(1502,127008760971399),(1503,75566534713553545852207242),(1504,127008761307302),(1505,1121502422369714342),(1506,79167052046361),(1507,4169256924873861890073),(1508,1080985420631179408),(1509,119311173279886),(1510,36876185380734129878220847),(1511,1040455770549117063),(1512,752135225785794574),(1513,8707800053779794886714),(1514,752135225852944426),(1515,1035927976296177703),(1516,1126029114627170474),(1517,2176931999321182953489),(1518,113259361722383),(1519,4722875446807444717585),(1520,28412671625756449282711574),(1521,232756605958232869567396569113),(1522,7084112727590109184032),(1523,28412155085388941619306510),(1524,38689795484595756231557151),(1525,12953264273),(1526,83569394008097),(1527,927827290380263451),(1528,510078449015345027512705597472),(1529,136905574121649),(1530,131950053392449),(1531,563012083076890704),(1532,62871743471229594778329103),(1533,1126031864010391722),(1534,927847080649941007),(1535,4169446099150908809230),(1536,27505350004184730462035985),(1537,1121502422637977753),(1538,9224489063168194601143),(1539,1126036262593773746),(1540,12416393279),(1541,16443654355),(1542,75567014405478247950598311),(1543,864749957629435968),(1544,38689205319407381053177873),(1545,32342344752912631104413710),(1546,4612167956919938048026),(1547,1094503917638443174),(1548,12416573610),(1549,3948026620171898109966),(1550,101716571013262),(1551,1080977166776803345),(1552,85768417288283),(1553,594269251760900024081905549337),(1554,4501523527323087593514),(1555,9150287705671201398812),(1556,1116976276981891161),(1557,1090003059340124272),(1558,73450730043775005798588550),(1559,7600608056353324007466),(1560,100617260753031),(1561,8670987641421523443850),(1562,4612235510914348630042),(1563,100067235807295),(1564,37783396411906800039993369),(1565,1121502422705299634),(1566,5755960665082306428960),(1567,106115490046112),(1568,6936818044912077586583),(1569,53198639723788536736989320),(1570,12886270015),(1571,101716638163086),(1572,70376932425790),(1573,316950433158321369041252646929),(1574,9224430507025579335855),(1575,105565330817087),(1576,131953610063935),(1577,136902151110816),(1578,3947868970543292342289),(1579,1126034063570124947),(1580,127558852329607),(1581,1053911039865626654),(1582,4501492001574866247722),(1583,8191327261707488919698),(1584,1053969871388590215),(1585,96768768483463),(1586,6899875013318856024094),(1587,7158124910808176648326),(1588,102816552321087),(1589,96218677125255),(1590,96768768532615),(1591,7158142941701373878410),(1592,58639691477384140665700490),(1593,1116978477884440669),(1594,136905573728423),(1595,136905439510695),(1596,932325396946477086),(1597,8633913992795529765030),(1598,128655344214191),(1599,134705611301043),(1600,65289410570967669760229521),(1601,1121528814205984944),(1602,13087752347),(1603,1004422026264764582),(1604,29318849481637756416557081),(1605,7600707110802758688810),(1606,12214329374),(1607,8892285521561663324305),(1608,74960116007477667930030110),(1609,1085495615515713566),(1610,62569069330520607659778214),(1611,73144735002663720411709470),(1612,68725987057694),(1613,128105386918038),(1614,1121523865061171383),(1615,136904701657254),(1616,549472143847866394),(1617,106115154444448),(1618,106115154436256),(1619,134704335896755),(1620,1053910488633172043),(1621,97318524502158),(1622,70428415494743934446977218),(1623,770149624362426406),(1624,96768768655499),(1625,1089973376754573478),(1626,101167351849095),(1627,106115221545120),(1628,101167352111254),(1629,101167352037529),(1630,101167352127641),(1631,869295895434494105),(1632,16645005529),(1633,972878685320454279),(1634,129208119345182),(1635,129200267509790),(1636,129200737411102),(1637,102816686727315),(1638,128104917229710),(1639,15637799054),(1640,136905372811440),(1641,38688024583653881769353241),(1642,1121518367100444856),(1643,128658095595687),(1644,619028659481759488027248484486),(1645,869297544769044637),(1646,562985691509030944),(1647,8855364996965891448886),(1648,112163810410637),(1649,4722875446808652677137),(1650,4612167936026263937053),(1651,7600878243190485016591),(1652,38689205188786497842970653),(1653,563012083009585200),(1654,15637864598),(1655,563016481593081918),(1656,4501537040870077489214),(1657,4612235521359776063548),(1658,4722803382617142591520),(1659,292760367212609550),(1660,409860003831472142),(1661,4612122919273658318877),(1662,4722915986901679218719),(1663,4612235521359776063517),(1664,70729023428980979499384970),(1665,100617126535307),(1666,927820696397815889),(1667,1053944579198673062),(1668,1053944579668443311),(1669,9224466535820987424915),(1670,8486502186283435081811),(1671,69521425955100687219212422),(1672,106115490054319),(1673,16108069005),(1674,1121530459983372438),(1675,7158129430351393734795),(1676,13282196230454150496295),(1677,9224435015574619635886),(1678,797205861105492048),(1679,927820695659610193),(1680,932341339932188702),(1681,136902151209135),(1682,106662896787594),(1683,136904701575361),(1684,8670843516337842946223),(1685,100615447625752),(1686,927794302950825999),(1687,355810761995763743),(1688,16107184224),(1689,8255176795),(1690,14966063182),(1691,1007712),(1692,2914864812663677116438),(1693,5755816530648615870478),(1694,28412155049360144600317969),(1695,532543),(1696,516143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2625cac4eb1729 0xc026a1c09d038e 0xc6c4be4d458442 0x14c26a3c3130622) (w 0x163421f4d49846e 0xae413b82ee887f 0x5626a5c5af0b4a 0x33e26a6c11f00c6)) (q (w 0x113c2fd4d4f80c2 0x29861638a609aa3 0x1802247c48f0a05 0x26d26a9c451089e) (w 0x11446a849b58832 0x35562898cb29aa3 0xeac280834108e5 0xd4c33c45018b5a))) (q (q (w 0x355e13687de8b5b 0x81245ac0791169 0x12a44e94d5983ca 0x357603f8b6e9ab7) (w 0x357e03f81b3040d 0x16826b0c55905e1 0x17326b0cd610b52 0x82c66e411b8236)) (q (w 0x327e0d58c9e9ac7 0xafc2df82e105e1 0x359e17085b29acb 0xd5c2714d698b02) (w 0x47c6504d6b89ee 0x35be1388d649adb 0x312a63dcc7b1709 0x3542e64c4b8b76)))) (q (q (q (w 0x35ce12682f09ae3 0xeec2158a630645 0xb126bac95b0772 0x2572162c58105c2) (w 0xb843e0446188c2 0x33a62e58ce892bb 0xe5a45dc2e11175 0x359a5e4c7ab1792)) (q (w 0x84466e4d778b16 0x7dc12782989af3 0x16fc1708aae83ef 0xb840fb424f857e) (w 0x126419e84b283ef 0x16040fb433d892a 0xdec19141f7857e 0x2cfa24ac50d1156))) (q (q (w 0x45c08d44998b1e 0x46e0698d70822f 0x7f2259c19b0679 0x1a42e94b3f80e2) (w 0x2ec11e4d7180da 0x12561f384949af7 0x1604224811f04c1 0x35f62e584ca84c3)) (q (w 0x353c0da8d63040d 0x36066b085b29aff 0xb8408f812d04c1 0x183420f42618b02) (w 0xee4647460d8bc2 0x360e065880e991f 0x2ec41318cb118dd 0xb845464c6f836a))))) (q (q (q (q (w 0x31c66588c709b0b 0x5408b4d87834e 0x27fa6c4c15b02b2 0x67c65749ff839a) (w 0x36360e6850a9b17 0x32ca6c7c07119f1 0x19c67b4d91834e 0x35361708d4c9b27)) (q (w 0x16ca26cc4d90a15 0x9c41784d9585ae 0x15f42bf87649b2f 0x2f965f2872a9b33) (w 0x1daa6cdc57b0ed1 0x367e3d08d9d8892 0x36863d087ef0ed5 0x23c26d1c7ef0dd5))) (q (q (w 0x23c437d4da5841e 0x1c0d98c709b4f 0x2b060f08ac09b53 0xac26d5c3a50345) (w 0x17740914dad85a6 0x83c4d940018002 0x22a41318857033e 0x16d415a82831142)) (q (w 0x218442188b68247 0x17763bc871d0cfe 0x33da430c4c50de9 0x18c31e48a1841e) (w 0x36c6262850e9b5f 0x12926d9c20f1031 0x1f447d41b18362 0x36de2bf85a09b6b)))) (q (q (q (w 0x15fc6cd4db98892 0x36ee56b878e9b37 0x33ca6dec4c509b1 0x12dc3a94dbf8a72) (w 0x30443184dc18eae 0x318e10e8c629b87 0x1db26e2c8af08e1 0x1c6a6e3c79f0b0a)) (q (w 0x1fc1044dc98afe 0x24261d689089b97 0x191a6dec2291b79 0x307e60f863b0746) (w 0xbe464682e50df5 0x371e6cd8dc6991b 0x16d442a4dcd846e 0x373e25f84a490ab))) (q (q (w 0xac26e8c06d16ad 0x374e2da8141026e 0x1dca6eac3ed0a85 0xe943a64dd78b76) (w 0x376623784730892 0x376e262822b0a1d 0x339c3484ddd876e 0x237c597865499cf)) (q (w 0x237c4828658965f 0x241625b857691bf 0x377e10e81a7040d 0x37860d389ed040d) (w 0x378e019828f0211 0x37962c285890f21 0x18aa3eec7dd0a1d 0x379e34886ab1b4a)))))) (q (q (q (q (q (w 0x1dc26f4c28304c9 0x21540f64deb8b12 0x27aa6f6c5b5055e 0x307c23949eb8422) (w 0x29fe53f871a9bdf 0x268a6f8cc1f08e1 0x83c6c94df38886 0x37d652387709b27)) (q (w 0x37de3ad8da50c75 0x20026fcc4c70a1d 0x291c3524dfb8aa2 0x33d62248cf49bfb) (w 0x1c6433d857f19fd 0x37026ffc7cb0eba 0x18ec1078c4b11ee 0x1f2c3ae86e90e32))) (q (q (w 0x11243b34dc197ba 0x112431e4e018f36 0x1c45c74e038c9a 0x1d9c35386851c0b) (w 0xfc40574e0795ae 0x38265c78676815f 0x1a54705c71b17fa 0x326664c86ac9c1b)) (q (w 0x383e34282cb0f35 0x384634281130ecd 0x1d9c37a824d1001 0x56c56b84c50f36) (w 0x1e9417a4e138f76 0x1eec70984c50152 0x385664985b29c27 0x1ab434e86a70afe)))) (q (q (q (w 0x37045ee8ad71c26 0x2b826e0c7bb0152 0xadc6d94ae182be 0x57c2da8ae10566) (w 0x380c64c820f1622 0x57c40b8bdd1b82 0x1c82570c7bb0152 0x15fc2d9855113e2)) (q (w 0x2b84395871b0dc6 0x11a414784290f76 0x27c43b74ae19052 0x18fc214820f11ee) (w 0x2f74570871d0dda 0x2b863dd80a908d2 0xa3c2b985391bfd 0x17ac3534b118852))) (q (q (w 0x1a8c35488dd0f4e 0xb2c2d985510a9e 0x1a4434e866f0afe 0xcec20645eb8d5a) (w 0x205c2628e0691bb 0x2c464578b11051e 0x1a7c3a7889b169d 0x57c57081851622)) (q (w 0x2b863dd80a908d2 0x36ce3748df70e31 0x105416385fb16b1 0x9c43f784cb11e2) (w 0x18b4320864b0c7a 0xe941d0839f0c6e 0x18de2a588008c5b 0x18b66e1862d08e1))))) (q (q (q (q (w 0x1e8437d8da50c99 0x2002316cde70c5a 0x1cac34a871b10ca 0x1dac6d286ea8c83) (w 0x369c3d04da58892 0x18b4701820f1b4a 0x2732316cdb30c82 0x1ddc376875f0a96)) (q (w 0x20a40af862d0ef2 0x190613888b68c5b 0x1ba438c875b0cf6 0x190433e48b78eba) (w 0x2e3c34446418ed6 0x18de320863700e2 0x15fc320c2cb1b01 0x1bac33986f91b4b))) (q (q (w 0x2e3c34546378c6e 0x18de03886370eda 0x1aac34e8da50cdd 0x18de31b8da78d5a) (w 0x1cac38d88651399 0x20a445788b70c6e 0x18b40c285dd0c6f 0x2a4234815f15c2)) (q (w 0x10d42d945dd8f76 0x18b67088b4e886b 0x2e3c3b548b78d4e 0x365c3554ae18d12) (w 0x70c1344b4f8d22 0x205c6e0c0e11b67 0x379e2ee8dc3850e 0x301a6d9cdb3102d)))) (q (q (q (w 0x16d411b8df788fa 0x381e2ae82f49bff 0x83c2bf8dd90b66 0x1d6c31d87cb0eba) (w 0x1dac1d289e49c23 0x16ca709c7a10c96 0x8dc2378dc70aba 0x385e17a826d09a6)) (q (w 0x2d1449681d317a1 0x2f444a3864897a3 0x19342bf8d81056e 0x38470b820f0c7a) (w 0x16ca70bc0a917ba 0x9b42ae84d31b9a 0xe94107847305ea 0x384c0548e171c06))) (q (q (w 0x3a6e6c0a91c22 0x6e44114e11824a 0x8dc496876f0246 0x2a142d987750a92) (w 0x1a7c3bb875f0afe 0x373439b87790c7e 0x3845e8412381c2 0x17740af812297a3)) (q (w 0x11a40c88de710ee 0x57c4f24123911e 0x1c9a6e6c71b13cb 0x37343954e13950a) (w 0x1c7438c8635074a 0x379c43b84690246 0x19ec6d2875c8247 0x3696457875b0f96))))))) (q (q (q (q (q (q (w 0x2f4426982b7155d 0x19043b64dcd846e 0x151c40046418cfa 0x1a1e6c082cb0d0e) (w 0x19043438a850f3d 0xb2c42446419b8e 0x19043ba87790cfe 0x21dc0388ae11b9a)) (q (w 0x22bc6d28da7115e 0x228c134464190ee 0x1902343c2830456 0x223c054846902be) (w 0x48c0c285dd1bce 0x2a409181851c1a 0x48e0af8469111e 0x32822eec11102b1))) (q (q (w 0x35d43ac4641845e 0x16043b648a38ea6 0x36960d78cb295c3 0x5626d3c87f0b65) (w 0x13142bb4297852e 0x379e22487149b9b 0x2792706cb9904d1 0x18cc1d287150b96)) (q (w 0x279623487030e0a 0x11a45ee86390f95 0x83c66e876c9c2f 0x363c31e4e199b1e) (w 0x21ec70b8e191c37 0x207414a81f89c33 0x386c10785cb02b2 0x1f940af89e51c2e)))) (q (q (q (w 0x48c43d846917ba 0x27966c7875e852b 0xa5470bc7070e9e 0x11a4091887b02be) (w 0x1c147028674852b 0x7d414e4e1b8e06 0x163415e829d903a 0x1c43e58bef0cf6)) (q (w 0x2fbe46285cb08d2 0x3876339854b0d11 0x387e136822f09a5 0x21ec0af8bef1c35) (w 0x61423481230fca 0x21ec0af8e17052a 0x1ab214ac4690246 0x1a4c43d820f14a6))) (q (q (w 0xa5434f815f0c56 0x172c2f54bef8246 0x17ae34e866f0896 0x2d4440b84c50d4d) (w 0xaf42e585eb050e 0x4b426945eb8cde 0x17ac5a782f104da 0x6143378b2d057a)) (q (w 0x1a742e5858d17de 0x57c14a869f0d26 0x4b609187e510f6 0x2ff414accf90e35) (w 0x4b42f5c6fd0d2a 0x57c091887b08d2 0x4b637788448247 0x33da422c57f0df5))))) (q (q (q (q (w 0x15fc3264bef83a6 0x371c2d94e178c7a 0x5cc2e588189c37 0xc4c186849e9033) (w 0x172c16d82f4893f 0x15fc3d04e2182e6 0x1d942c187689c47 0xc6422a4de59bca)) (q (w 0x389601980968633 0x172c17685970ac9 0xac456187fa85db 0x1409745978b6a) (w 0x33743cd4e278006 0x38ae08f86e09c53 0x1d5a716c05b0295 0x83c62a4e2f9af2))) (q (q (w 0x38ce2c68ae09c63 0xa5a471c8e30f25 0x55a14bc17305b6 0x67444f806d16ae) (w 0x5cc16d824b049a 0x1f2c3a886b50e5a 0x2d4c17a84690dd2 0x2a43ae82c9058e)) (q (w 0x11a40b985cb05b6 0x5cc2e582db05e6 0x38d62bf875c8e5b 0x1cbc2a8854f1145) (w 0x83c3ab863b16fe 0x1ba4396820b0422 0x1f2c71a82db0152 0xa1c6d9472d88d2)))) (q (q (q (w 0x1cb66e1872c9147 0xbd4125c24b1a5d 0x36ce0b985cb05b6 0xb1c164812d05e9) (w 0x5cc2e582db01d2 0xbcc5a98db30d5e 0x4b60b985cb05b6 0x1d8c0cd81a10679)) (q (w 0x29844f486150c36 0x2a42e5859913d6 0x366c2bd85a905b6 0x15f43b286b70ec2) (w 0x15fc37582f30afe 0x2a40b985cb025a 0x36cc37d412d85b6 0xcf60d08d2e8337))) (q (q (w 0x2b5a30dc4c5102d 0x172c16d83a3086a 0x21b221ac07102e6 0x205c21a86fb11ee) (w 0x172c16d82f504da 0x66c3b6807102e6 0xb6c0548429025a 0x27f41898d74825b)) (q (w 0x153c3b187690337 0x18f45a984358aa2 0x34be21486eb0ece 0x56c0ac811d0235) (w 0x233c159411b96aa 0x56c0ac8251021e 0x2d4c0b982db0b6a 0x233a71bc2b700e2)))))) (q (q (q (q (q (w 0x43c5ab82b30026 0x233e5ac815b02b2 0x38dc37786af0dca 0xb6c2da82b7058e) (w 0x56a71bc07102e6 0x5cc2e582db1ae6 0x218440b4e3980e2 0x38dc71c82f104da)) (q (w 0x5cc2e582db16a6 0x9440fe4e378422 0x16d415981d30152 0x56c0ac810f0df6) (w 0x21b271cc0a900e2 0x2abc40b86fb0aa2 0x38dc5a98e39056e 0x82c0b985cb1a5e))) (q (q (w 0x1cb4096820f0422 0x7f2436c2db0152 0x60d08001007a 0x35400081311621) (w 0x1d8c0ad815901a6 0x15f46cd876513d2 0x10a4149846902e6 0x1cc435b886d00e2)) (q (w 0xb6c054872d0dd6 0x186425940018eda 0x56406a8b570c26 0x27a43c681a102b6) (w 0x1b043a48dc70f2a 0x2a410884290df6 0x16242bf85a905b6 0x4b443680010b0a)))) (q (q (q (w 0x2a4396807102e6 0x2d4a000cdc305b6 0xb1c08d412d9b66 0x1e043a2817305b6) (w 0x46e3ad80710d7e 0xbc45bf824d02b5 0x5cc2e582db0236 0x4b43d0875b00e2)) (q (w 0x2a4234875b0ed6 0x388c00086f905b6 0x1e2a08dc0010ed6 0x4b62a68269035e) (w 0x1e72098c0e11311 0x37a411b8283025a 0x408d80e116a6 0x6000876b1c46))) (q (q (w 0x388208dc54b16fd 0x38d408d412d84e2 0x2d146c5892c8967 0x1cb62a387588c27) (w 0x11a43a2ce350f95 0x27a61418b0490db 0x1d64582c2371bd1 0x2d4c07084690a8e)) (q (w 0x1f2c25986e910da 0xe7c23844b388d2 0x2d6420c84150bf6 0x172c163859b05da) (w 0x1cc435b876102e6 0x2dfc3b6812d0a96 0x2a425986eb0a96 0x1bac6cb800105b6))))) (q (q (q (q (w 0xb6c00081730b96 0x2d4c2ae8a78825b 0x5cc16d82f504e2 0xbd413888450b96) (w 0xbb616d81730b96 0x6843c3847d1779 0x74c30181fd033e 0x56408782b316f6)) (q (w 0x18b43c787971586 0x1c40b982db0b6a 0x12ec62c4415856e 0x7f40cf81a10f1a) (w 0x43c159859703a6 0x371c3ca8d4702b2 0x5cc16d85b50c6e 0xadc038855308d2))) (q (q (w 0x161420a85890afe 0xbb4108811b0b12 0xb6c05484b3025a 0xb1c467411b8002) (w 0x1c40b982db0b6a 0x1bbc37d8415856e 0xbb408d86e50d5e 0x2a400084b3025a)) (q (w 0xb6c6cb411b85b6 0x3602176c1730b96 0x1bec20cc5cb0892 0x4b408d82ed02e6) (w 0xbb442282db0002 0x46e000812d0236 0x1da42a38dc716a5 0x9b42578788825b)))) (q (q (q (w 0x2d4c17a8a850a92 0xbb60b985cb05b6 0x151c3a0877f0829 0x2f4409682ed16a6) (w 0x2a403880e1056e 0x151c3cf412d85b6 0xadc5e8812d16a6 0x4b616d80a900e2)) (q (w 0x4b435e854716a5 0x2a403882b717a2 0xadc5e88dc705b6 0x4b616d80a900e2) (w 0x2d4c2a38b050ed1 0xbb6000811b01c2 0xbb40708b051b8d 0x2c143cf42ed8236))) (q (q (w 0x2d4c2a3841581c2 0x46c09681730832 0xbb400082db0966 0x15fc2c284148003) (w 0x608d82ed0002 0x82c10884350ecd 0x2a470c8b531b66 0x1f2c382817305b6)) (q (w 0x1c143758ae10852 0x1d7208dc76b1b86 0xb6c14e412d857e 0x47c2c681730b96) (w 0x2a4381812d0c72 0x18ca14ec46905b6 0x1c3a176c1731c32 0x363c38587110336)))))))) (q (q (q (q (q (q (q (w 0x82c108820f05da 0x2a46d985510a9e 0x66e214817305b6 0x66c176cd8f0dc1) (w 0x46c14e817316a6 0x66e16d80a90002 0x5cc0cd8d8f0e25 0x2a4000811b053a)) (q (w 0x1634412419b85b6 0x1c4c6c7875a853b 0x46c14e819b1b86 0x11a40b982db0152) (w 0x152c5a9411b8002 0x1c0a20ac6eb0337 0x1b8221ac469025a 0x10d4259cd8f0336))) (q (q (w 0x132a21ac41502e6 0x172c16d86e904e2 0x5cc20a84350966 0x1c414b441588d2) (w 0x1c143758d970f96 0x2a420a81730b96 0x2a420a829d05b6 0xafc3b6429785b6)) (q (w 0xe846c4838a853b 0x172c16d8d811aa6 0x175c3b6807102e6 0x2064106827716aa) (w 0xa743b086b70e62 0x1c1414e82f10f96 0x9de0b985cb05b6 0xbd4070826d1c19)))) (q (q (q (w 0x1c40b985cb05b6 0x77a14ec4690e06 0x5400981fd1836 0x56c2f48b57023a) (w 0xb1c5aa8b5902b2 0x834038817305b6 0x1c24381829d0e2a 0x9dc23486b10dfe)) (q (w 0x5616d80a9052e 0x363c15f84690eb9 0x46c13b8173002a 0x5616d80a90002) (w 0x9dc0b984190e29 0x32820efc2db0152 0x172c16d84cb1c3e 0x9dc00a81df023e))) (q (q (w 0x46c14b82db0152 0x38cc41340158002 0x600080150237 0x5642a8a35001d) (w 0x77e16d85bf0f81 0x26213bc5bf19f9 0x20a467e429780aa 0x1dcc6ba863e853b)) (q (w 0x1cdc1058211041e 0x106621489f0882b 0x1dbc14e854b0eee 0x11a43a7807111ee) (w 0x437682db0152 0x1dbc20a8774853b 0x152c2a8854f0eee 0xee61dc87b8882b))))) (q (q (q (q (w 0x20a414e84150b65 0x437682db0152 0x10d62a18572853b 0x1ddc2a38b050ee9) (w 0x441485b31b86 0xa7438380e105b6 0xee4343429d8002 0x12821dcc0e113d2)) (q (w 0xa72259c1cd037e 0xa76000875f1a66 0x1dbc20c88430c49 0x1c43bc86ed11ee) (w 0x2a414e84690e9e 0x37da265c00105b6 0x151c14d8775045e 0x1ddc67e85490ede))) (q (q (w 0x1dc42c685b51b86 0x1c43bc82bf0fea 0x1d7c08f84690e9e 0x20a426582db0152) (w 0x9da14dc29d0002 0xee43764277882a 0x83c3b9863f04ee 0x48c3bc829b0422)) (q (w 0x163416d80a90e6e 0x6000875f053a 0x1dba13bca690eed 0xb645be429b8f92) (w 0x10562e589cc853b 0x17d2265c5b516ed 0x79c6f480dd01b2 0xa722aecb45046e)))) (q (q (q (w 0x106435145978b12 0x213c348859b8aa2 0x17a6352869d0b2e 0x1a74356857f0539) (w 0x15442a78cc6853b 0x1a442f4829d0c4b 0x165e2cb869c8bd3 0x1aac2a386130d51)) (q (w 0x1a4c16c85971b86 0x1aaa2cbc6a501c2 0xb642e58dc3150a 0x165c34e855d0d52) (w 0x434786930bd2 0x165e1478dcc8abb 0x1e322f4c4f7142d 0x15f43c746138892))) (q (q (w 0x16243ca462d8f36 0x17f231bcd990eda 0x1d9a343c00b001a 0x230237fc79b0afe) (w 0x1a7410584151926 0x18945be44158d5a 0xb64356857f082a 0x1a4434e82110d4e)) (q (w 0x1a64353862b0772 0x1a3c2ae8211041e 0x1d5a091c1230002 0x1d6a1dcc75509d6) (w 0x2b5a20ac6e904e2 0xa74347455d8896 0x166c427429d8002 0x166e0008691053a)))))) (q (q (q (q (q (w 0x1aac4248b050d51 0xadc6e186ad1932 0x48c000869301c2 0xb6417941238b36) (w 0x1aac2a486a28b37 0x20660bd867a8feb 0x1d8435b87311069 0x209e2da8d1a904b)) (q (w 0x16d42968d7b0a5d 0x2c1878bbe906b 0x35d431548438626 0x82c108820f0d4e) (w 0x1aa40eb86ad03ee 0x15442a786a50d46 0x1a64348884f0c4a 0x21565ea8268908b))) (q (q (w 0xa640cc853d0b41 0x75c12482d9041a 0x15642d04299857e 0x10fc090829905de) (w 0xd543568c99057e 0x1aac66485470d4a 0x1a6c34e88451b86 0xa742d484690d42)) (q (w 0x172c34782d90246 0x6000869f0002 0x1caa090c7bb0b65 0x255c39041238afe) (w 0x372439542998dc6 0x43dd8299053b 0x10a44fe42999052 0x21942d942ef8532)))) (q (q (q (w 0x43dd82ef0a7b 0x24442d045598afa 0x281437e85390a42 0x134439281d303ae) (w 0x15f42da842912b2 0x14f4224835508ea 0x1c6c2be87190e3a 0x1eec39585590906)) (q (w 0x436387230532 0x153c090455988d2 0xa64177847d0e4e 0x1a3e00086e30ab2) (w 0x1c9c34785850e35 0x156414c82ef08fa 0x219409042998002 0x20a40008299053a))) (q (q (w 0xa7629085708533 0x1c82177cdc30531 0x1c6c09185598f92 0x223c00082ef0e52) (w 0x1a3e0b386768247 0x282a422c1670bb9 0x20a409148cf83ae 0x8dc46786fc8247)) (q (w 0x258e22589629223 0x8bc4888e130e51 0x1c6c34a857d09a6 0xbbc43b82990506) (w 0x4391872b0d8e 0x21dc53f4911911e 0x417788630e4e 0x285e1a989169417))))) (q (q (q (q (w 0x74c14f4a358932 0x1bf4117811f146a 0x1cac6ff8c070afe 0x282c23e86950e36) (w 0x48c14c871d0b6a 0x6000891105de 0x2091c127105d 0x153c3484001911e)) (q (w 0x153437842998d52 0x2a5437b429f8a9e 0x160c3ca42ef853e 0x22e437d46f18af6) (w 0x282e0c38a6a9223 0xd545124a35859a 0x1c44224a6b8ebe 0x1c343aa86a50d06))) (q (q (w 0x21163f885b28d07 0x1c2c387890f0e25 0x1dac2a586ea921f 0x29fe70e8b8f14f3) (w 0x2f7454ac5b3109e 0x2b860de84a09587 0x2c1614483030392 0x2c46352858b0d25)) (q (w 0x2d560b381710c51 0x2d663c985890ed5 0x10b21b4c3690d4d 0x207c0004b778452) (w 0x2dfe000828916fb 0x2dfc146818711c1 0x21fc5614bbd8002 0x57c0c3818b177a)))) (q (q (q (w 0x2b0e054800116fe 0x1ab4088c11112d1 0x61c0c5868b0c9a 0x1c543ae8b7702be) (w 0x456185bd1706 0x2dde30f80009587 0x2ef62e385bd0f35 0x2efe370858b0de5)) (q (w 0x129420383fb0215 0x6f46d38bd18fe2 0x27545de81c70392 0x1c3c0eb878e97ab) (w 0x2f561448bd49837 0x2f5262cc2d105fd 0x2dde561800116ee 0x2f5638a8cf90d59))) (q (q (w 0x62c60f8bbd1b89 0x2ddc663c15f030e 0x2752561c0011586 0x18dc2d94b778452) (w 0x1bec2a587a09a37 0x2e0c31b8a949a5f 0x8a40c3815f19a2 0x45bf818b17ba)) (q (w 0x2ef42d94a958152 0x89c5ee8b8e96ff 0x2dfc70e8a7902ce 0xa244df82ff02f2) (w 0x2a5430f89d50c6e 0x331c00080a91586 0x14d230fc001152a 0x2de44eac63f0f46))))))) (q (q (q (q (q (q (w 0x1dcc00087790e9e 0x187c3b8800116ee 0x1de4532875e952b 0x2a540c3867f0d3e) (w 0x430f874f0ee2 0x3844fb84d28c3f 0x29960708e0c93ef 0xb4254ac18b15a5)) (q (w 0xc0c17e8ac3830e 0x2dfe000861f04fe 0x2d565aa8b930c55 0x82c0548bdd14c9) (w 0x187c13f8a9516fe 0xe8c6754a958002 0x1c0c038869296ff 0x331e03886ac9727))) (q (q (w 0x1a9a699cbeb0001 0x32fa6bac6ad19d6 0x234c3874cbf830e 0x2b2c134819f11a2) (w 0x3832469cbdd06d2 0x307c4698d751596 0x17945aa868317ba 0x34cc000861f04fe)) (q (w 0x23022f2c0a9152a 0x1a0e114827f1b82 0x1e12469c0010c3e 0x2e3c3b14a958a9a) (w 0x1924314854d095e 0x8dc5aa88b70426 0x84c31d462984ca 0x7ec5ee86290eae)))) (q (q (q (w 0x346c0708269033e 0x2f745de82fd02f2 0x18a613f89bf17d6 0x2f74314820b14c9) (w 0x2a42f288d317d6 0x1796000861f04fe 0x61c33f81110d3d 0x1a0c000411182be)) (q (w 0x446088863e8c53 0x1a7c5f58a6b0c7d 0x1d3c3b886290ee6 0x1796000861f0bca) (w 0x187e5388d4105b9 0x18bc0328c130d9d 0x350436886cd0dae 0x179430f818b0032))) (q (q (w 0x161c35445e58002 0x18a65c787048c3f 0x6f440b8bd10b65 0xc0c08d81c70392) (w 0x2df45de800110ba 0x1dd423e8b048c5f 0x1dbc3af811f1176 0x1c1c34f807111ee)) (q (w 0x82c317874f0dda 0x179417f8303056e 0x18be000885d0152 0x19d2312c6250d21) (w 0x189446286298c52 0x2f740af811b0b66 0x18bc0c3818b0152 0x1a0e00085e510ba))))) (q (q (q (q (w 0x1c5434585dd0d59 0x61c0af86830b7a 0x2a4317818b17ba 0x1c1a2eec00110ba) (w 0x62c2ee874f0222 0x446000885d0c5e 0x17762c385810f3d 0x177438a857b0e21)) (q (w 0x414481108bbb 0x18be53c85b28223 0x1a0e370854b0e25 0x22de16681870601) (w 0x16ca469c4290b2d 0x29965c18bdd14fe 0x34141d2857f0c79 0x2fac457874508e2))) (q (q (w 0x22dc4698b8302be 0x57c5f58a650606 0x22dc17e88d302f2 0x57c0bc8d3b0606) (w 0x2fac5ee830305fa 0x2a41148289116e 0x1d16088800110ba 0x11c2532c57f0ec5)) (q (w 0x26fc5de8c1f16aa 0x29da535cbeb0512 0x1d3c33f863f1136 0x1d144578a6b14e3) (w 0x21745f58289137e 0x29ae088800102f2 0x371253bc55d0d39 0x1a7a53fc875183e)))) (q (q (q (w 0x26fc40b8a7f1a76 0x72417f815f17ba 0xa245f58a6b05fa 0x217405481110e8a) (w 0x58c33f41118002 0x1d163e486aa82c7 0x1b4c3af4a6b8d46 0x1c1c34f8a7f8c7e)) (q (w 0x2b0c1814b058e9e 0x9fc0708269037a 0xbf2561c0010222 0x9fc5618b7d997a) (w 0x27da561c0010222 0xc3c3dc8ba1063e 0x2fec2738bd90a1e 0x70424082fd0542))) (q (q (w 0x262411b81bd0386 0x16d407084d304d2 0x2b0c13f89bf17d6 0x600085e50222) (w 0x2088cc550c95 0x5c46a6400188d2 0x5cc0b686588bcb 0x5cc0c086509313)) (q (w 0x1bd42a587989587 0x19542a886629743 0x5b40b3864e97a3 0x19440bb866e97b3) (w 0x10743ad417797b2 0x2e3c6144cbd8cba 0x2e3e6138cbd00e2 0x1c4a5c6c5891719)))))) (q (q (q (q (q (w 0x1c4a613c76b023e 0x10743134d1b883a 0x11c465e83a50c96 0x11643534d3388de) (w 0x10743d04d3b8c56 0x346c32b4d4d8cda 0x35d622986889a37 0x11bc22484691a09)) (q (w 0x11246994d7b88e6 0x46bd8d4d08d2 0x11246824d7b83e6 0x30a2682c47308de) (w 0x42098c9d1af6 0x11647004d8183e6 0x36046c4c46f1c06 0x57c11382290392))) (q (q (w 0x360613e82ff05fa 0x362e69984491a99 0x34126bacd750f41 0x22bc4244d8b9b16) (w 0x36661148db09b2f 0x366e113818918a5 0x11cc6c4839d1b31 0x56c34e4d999b36)) (q (w 0x32740e182690196 0x2f7413e8d990826 0x1b4c3ae4d999b36 0x112464c8e030e2a) (w 0x32742628c1f08e2 0x366c6cc8d050826 0x2b2a682cd81059a 0x70c0c4826917ba)))) (q (q (q (w 0x9f4114850f0606 0x34146148473073a 0xc0a565c1f30002 0x369e1138d998312) (w 0x9f46d38acb1b11 0x7cc0008d051852 0x1a6c6d586aa9597 0x9f46d38acb0c56)) (q (w 0x7cc0008d051852 0x9f46d38d051af6 0x2b340aa4acb88d2 0x341613e81bd0392) (w 0x36f46bdcad70ecd 0x9f43a688af0e66 0x44c33d4dab9596 0x32c0ad815700e2))) (q (q (w 0x104c64e81c304d2 0xb440bc827d08de 0x36ac5658c211b02 0x1a2c702875c9843) (w 0x30862348c209b57 0x45c78acb1879 0x3604168817903e6 0x1eca565cacb1842)) (q (w 0x11bc2388cbd0746 0x2b2e2348aca971f 0x5fe0b8817f0ca1 0x5fc315816d0c4d) (w 0x36060bb8da71843 0x7cc000827d1596 0x207e13e881e9597 0x168a6d9c3b90eb9))))) (q (q (q (q (w 0x2b2a6e0c75d0772 0x2b5c3924acb9a82 0x53c1f780c69b87 0x13146e143ef8292) (w 0x104c20e87291602 0x1c6c38c844917ca 0x1cac34a898908d2 0x7cc0008acb0cb2)) (q (w 0x2b4e0c48ad29597 0x1d325f2cd410b65 0x37163818dc3901e 0x37261748acb0b6d) (w 0x35046e2cbe11b89 0x37a600e892c9b9b 0x2eaa6fbcde50b65 0x37fe1348411004e))) (q (q (w 0x33aa700c3ad19d5 0x632702c3ad0426 0xb4417f82fd044e 0x384e2248ad69c1b) (w 0x380c3b68c291bb1 0x1db2699cd331b16 0x2c3451b4bd597aa 0x3712586c51b0a52)) (q (w 0x6bc1348d410196 0x369c6994dc584fa 0x329c2b84dd99c1a 0x9a46ff8e198386) (w 0x8a46684dff84ca 0x10242098def1c3f 0x163c5868cd50676 0x366c6ff80e51b92)))) (q (q (q (w 0x9f41748acb1c1a 0x36647064b0d9b8a 0x9f46ec4cd5844e 0x2c360b680e9161a) (w 0x1db26ccc16d101d 0x192a6e2c715023e 0x10743d987931c0a 0x5b40748d891a9a)) (q (w 0xdc61b8850c9bb3 0x8b452dca5b106e 0x312c3254dff876e 0x353420e8c290f66) (w 0x14a44b74e2181d2 0xdd422a4e338b6e 0x38867108d889c6b 0x38de38585490e25))) (q (q (w 0x214c2098cd11b11 0x261413e89f3037a 0x16da71cc2e91596 0x104c51b8e3b8a3a) (w 0x261471c8e1f1b12 0x20aa6c4c2e91596 0x10226ccc8331b32 0x181c1ce838f166e)) (q (w 0xe3c4e38052871f 0x4d40e189f30a52 0xc0c17e88c1027e 0x38346a082290b6e) (w 0x2b2c4c281eb04fa 0x18ca09ac1f305d2 0x55c031863d023e 0x4d4710413f82b6))))))))) (q (q (q (q (q (q (q (q (w 0x3940718d891b32 0x3354586816d0196 0x31d209ac0e904fa 0x23046ec438f9c76) (w 0x9a40e181bd071e 0x261466a813504ca 0x9f407482e91596 0xe3e60689f2826b)) (q (w 0x181e07180e50909 0xba4565896d0269 0x32741898ae8826b 0x11fe25b847f12ea) (w 0x271e2a385490f11 0x192a586c54d0f39 0xa040aa4b378a8e 0x1e84162868882ab))) (q (q (w 0x33e43b34c0d8e26 0x380c1d680630e1e 0x1e526c4c46f08e6 0x2c5a6ccc71503ae) (w 0x70c3ee4b1786ba 0x8a409a816d1966 0x33546c447dd84fa 0x9f43ee816d01d2)) (q (w 0x1ebc54b879c8fbb 0x107465981c3193a 0x9f46d287dd0826 0x4d40748d410bba) (w 0x271c586878a8f5f 0xbda54bc5b30fbb 0x9f411482fd035e 0xa9613e82a485ef)))) (q (q (q (w 0x2b2c4cc82f7152e 0x1d6a586cd4105d2 0x2f845f8472d8e5a 0x37bc11382fd059a) (w 0x32c2418bc11a82 0x2b2c0d784af1342 0x1e1a5f8c27d05d2 0x37663cb8d898a9a)) (q (w 0x37be3a9854d0eb1 0x341456d82cd1879 0x38364d08df6987b 0x30f43ee82e91596) (w 0x1ebc5868d4117e2 0xbea5f8c16d026a 0x262a61ec2cd0312 0xccc2074e2189d6))) (q (q (w 0x1e743ee888c9c73 0x2c3271ecd4d111b 0x22c42714b0d826a 0x164c1ae81e7106e) (w 0x2f843ad8bc10906 0x1d1c06580e5174e 0x6bc69384af04c6 0x1e42257c27d0826)) (q (w 0x15343c64be1952a 0x16cc6e385a10f3e 0xadc16688af1b8e 0x34142b982fd0a72) (w 0x12bc71e827d0826 0x1ebc5f8841d161a 0x5b40748d41026a 0x12be5ed864a826b))))) (q (q (q (q (w 0x1d323d7c11f1479 0x1c3a586c7030b1a 0x1fe4385493f927e 0x6f417e47f98e26) (w 0x1f4e18787d297e3 0x4d471ecc9908dd 0x9601286ac9c7f 0x3352720c54919e1)) (q (w 0x5fc315827d01d2 0x390e09a80e91c7e 0x1aac64e84c515a9 0x1a6c7218413083a) (w 0xda42834ad5826a 0x2b54229866f1b36 0x1a9c1d184a90d5a 0x10743558c9d098a))) (q (q (w 0x4d434d8e430826 0x5fc6cd862a95ab 0x1aac56a8e4582ee 0x4d40748e43083a) (w 0x2b2c4c28e1e95ab 0x11fc3518c9705d2 0x1a4c35685811a82 0x34ea23fcad5026a)) (q (w 0x366c4dc4ad5826a 0x4d423f86ad15aa 0x26e62628c9c88ff 0x12a41b48ce30c55) (w 0x104c4dc86a7193a 0x4d40748e4508fe 0x11fe074828119aa 0x8a456ac4bb1181)))) (q (q (q (w 0x1aac20e8e3c992f 0x18ac13e8cd499c7 0x4d423f8ce302fe 0x2a34354417f81d2) (w 0x9940588b3a88ff 0x15840bc82b1055e 0x2a3634c8591046e 0x1aa42bd8c990b39)) (q (w 0x1a9c27585390d5a 0x1aac64e8573096e 0x1a9471f8413083a 0x1ab41748acb1342) (w 0x2cee09a817f151a 0x2cec0af8cdb02ed 0x113259dc17f01d2 0x1136351854d151a))) (q (q (w 0x350454686a91676 0x2cee09a86ad02fe 0x3504677896d0d51 0x2b2c35682810d56) (w 0x4d459d817f05d2 0x5fe71d8570826b 0x2cee0d784bf1786 0x32ea66dc5e50cbd)) (q (w 0x336c32b4ce3835e 0x1f4c1cd4cdb8c4e 0x34ee25b81548fa7 0x26b271dc5dd0b65) (w 0x4d466d4e3d8316 0x38fe4c282a499b7 0x390e0c381c90859 0x32ca722c2d115b5)))))) (q (q (q (q (q (w 0x7044fb4e4798ee 0x3842058269079a 0x39262ee8a9693ef 0x32fc66accd519b5) (w 0x33541688b7c997f 0x14ec5474b7d997e 0x1a9c700862a951f 0xc0c1058229044e)) (q (w 0x1ab409a8651030e 0x32fe5be87a70d4a 0x134a66ac5cf0d4d 0xd5434d80e11c66) (w 0x1a9434e8b2d087e 0x32fc33784530f4e 0x4d432882e91596 0x36945be86930d5a))) (q (q (w 0x1d147218816997f 0x160409a86511a82 0x32fc35186930d5a 0x10a44fb4cdb96fa) (w 0xba45658cdb0e8a 0x160409a86511a82 0x32fc35186930d5a 0x32fc351847f16fa)) (q (w 0x9f46a08b7d0d26 0x25ac407867c88ff 0x27de1408b3a8e8b 0x62410589090c4d) (w 0xa0416682ff05fa 0x19944fb8d3b0cce 0xba4565847f1342 0x1672484c1350cda)))) (q (q (q (w 0x193c229846f15be 0x34ec33384eb1212 0x2684332857d13ee 0x19b423f82e91596) (w 0x19a2484c281026a 0x2424331896d0766 0xba4565866d0cd6 0xece23f81351a82)) (q (w 0xecc484c27f19c5 0x32744d0838e93ef 0x9940e1830301ea 0x164411b8acd0d8a) (w 0xecc13f82e91596 0x31dc65d40f588fe 0x22343d0438f84fe 0xecc6a080f5071e))) (q (q (w 0xb3459340f593ee 0xe3e0af8bd90cd6 0x1a221d9cd050859 0xe3c13f83b3137e) (w 0x4d407a815f02ce 0x251c33440f588fe 0x2684332857d12da 0x35041748acb0cda)) (q (w 0x3d609a80f508fe 0x12821c7c9850615 0x10b60d783b38392 0x2fc2446c7dd17c9) (w 0x38426982690546 0x11fc07a827f1b92 0x27de0f3800e81eb 0x1ab46a089090899))))) (q (q (q (q (w 0x194413f8a8d0d52 0x3d607a847f026a 0x1d9a09ac5270859 0x1f243c6444d8b9e) (w 0x1fe63fc865688ff 0x24263b185490ed5 0x2546c5490f25 0x16446a4400188b6)) (q (w 0x1e960f987a488b7 0x27ba4bbc59112ed 0x164c59a49ef85c2 0xe1e231838695bf) (w 0x334a593c58912cd 0x117c4da4b3585ae 0x26d622e8c4a88bf 0x2f323d6c2d90f59))) (q (q (w 0x16044664b3b8b16 0x2df62c88c04919b 0x14021b5c48706d5 0xb8446244878b8e) (w 0x171e22e85e48a03 0x34f22f2c2e311ed 0x162446748c582de 0x23de2c98bfa919f)) (q (w 0x240a5e6c5c30ac9 0xb5c478490385c2 0x23c622e898c85af 0x2d3a4c6c5a51ac1) (w 0x11741304b4f8032 0x94e170825284c3 0x36e222ec5c308bd 0x118c5c6445f8b7a)))) (q (q (q (w 0x2cee1708b3a88c7 0x233a4f5c5c913d5 0xb8467448cf85c2 0xb5e2e282d6971b) (w 0x23c25ecc2db1af9 0xb9c69c48f182ce 0x26362d7898c97e3 0xf0a130c5bd04c1)) (q (w 0x137c4fb43c3863e 0x2a7c0108ba493ef 0x30161138ca2974b 0x14d2625c4eb0ee1) (w 0x163431e45358426 0x203c3834c9d8c66 0x32fe6b3870e9947 0x1ddc3ba8d970ef1))) (q (q (w 0x336e0e4815499a7 0x338e38a85cf0e19 0x6f44f981350b6d 0x1b5c51786de826b) (w 0x1b6c36c80a90dba 0x21660d3885893e7 0x1c1a517cda10eed 0xb84387863308b2)) (q (w 0x78c26f898699d3 0x30343554d3b8b26 0x6d44488c6e981b 0x18fc0b1869e9a7b) (w 0x6d4683416396aa 0x341a6a4c21b16ab 0x21ec11188c10386 0x22326b0c98512da))))))) (q (q (q (q (q (q (w 0x12ac564488d9bca 0x1b7436f86d50dae 0x1b56105888d0db2 0x1dcc3bc8a8f0ee1) (w 0x27ca36bcde50eea 0x223416e46d9942a 0x28560b0867e93e7 0x301a4f9c9a113e5)) (q (w 0x25b44f94a8f8616 0xc3418d89a493e7 0x20b461c89289afb 0x80463580730c22) (w 0x2b4411a82a1034e 0x1b5e16682b70dae 0x1e643c98d750b9d 0x63436b87770f42))) (q (q (w 0x86c17e82b7059a 0x27cc65b815f13e6 0xc94540418d84fa 0x37940c685b28daf) (w 0x6364d0896d0fba 0x8dc36a888d0db1 0x69c0c6827f09a6 0x63413f80e104d2)) (q (w 0x6f4659418d9342 0x86c3808d868dab 0x1b660c6888105c2 0x16ca446c3ad1c05) (w 0x1b660c6887f0db2 0xb0c0ce8d510edd 0x1554258859f0b3a 0x15243bd87390d72)))) (q (q (q (w 0x15243858503100a 0x15243c2820b09d6 0x1ce622487628963 0xbf415b85cf0ede) (w 0x15243c687850962 0x12c60c6887f0db2 0x12c43c38549197d 0x12c613e818d10fe)) (q (w 0x233236cc5491acd 0x1c4a402c68918e6 0x23363d08799136e 0x1e4c27588050e25) (w 0x1e82402c7a10f32 0x1e6432583ad1a3a 0xadc6ce85ce93e7 0x6243bb89f305fa))) (q (q (w 0x2e524f9c7990f42 0x32dc105887b091e 0x13ac38989f30606 0x201413e87a10f32) (w 0x12c43c58793119a 0x26d431944b1831a 0xbf2466c221100b 0x21ec38288cd0d2e)) (q (w 0x114e38880f508a6 0x7fe27081ff072d 0x19d40af84530e0d 0x63462c818d0e1e) (w 0x1a5e5f8869e88a7 0x114c170818d1c91 0x38ea229c4b1130a 0x1c54170878d0a92))))) (q (q (q (q (w 0x12c40c68453130a 0x1c4429d890e88a7 0x114c0c687dd04da 0x1f7465f87dd136e) (w 0x1e7a229c18d0bba 0x23363c687151b0a 0x12c44c2818d08a6 0x1c1c5a3863288a7)) (q (w 0x6240c38d670cae 0x243e2ee87dd02be 0x243c36ac6d50605 0x243e13e818d08a6) (w 0x1dcc3d987ef0ecd 0x63436a815f030e 0x9b43d985648dab 0x243c61586d504fe))) (q (q (w 0x63446687dd08a6 0x2a5a13fc4b1130a 0x634389858105c2 0x12c44c2827f0f42) (w 0x37944a38774831b 0xb746a080f51342 0x9f42168c6e84ff 0x120c13f81b51122)) (q (w 0x369213fc18d1342 0x63413f845384fa 0x1a7c672877084ff 0x1c12258c67f0e0e) (w 0x159633a86331802 0x25b443d80f50961 0x3d43bc827f130a 0x9fe13f896d10f6)))) (q (q (q (w 0x2244258c21b18dd 0x9fc36ac27d036a 0x27543b9427f831a 0x3d43bc87710e9e) (w 0x25fc61f818905ba 0x26844b682cd0906 0x251a466c27f031a 0x31543b8490f8b02)) (q (w 0x1e8c4878775130a 0x1a7c3b9863f1a82 0x9fc0c487070ef2 0x9fe466887b01ea) (w 0x114e46684530319 0x63413e81350605 0x12c209ac27f08a6 0x1b5409a427f84fa))) (q (q (w 0x3d43bb4135831a 0x1d1c13f81350dba 0x16ca09ac18d026a 0x4d43ee8999011a) (w 0x114e0658bf0831b 0x63609a82f70319 0x1f2217bc93d12f9 0x3d443f876f011a)) (q (w 0x6344c2896d10f6 0x21ec07a8777026a 0x2352258c18d12da 0x325c25846d58416) (w 0x12c609a818d130a 0x12c40f98d610319 0x2041cd4135826a 0x1c186800b061e)))))) (q (q (q (q (q (w 0x12c64b48642831b 0x33a230fc61f0d25 0x162c3b848cd8442 0x454231490f8e0e) (w 0x1a8c4b58680822b 0x15962b286928d03 0x18fc033c06703f1 0x27564f2869e928f)) (q (w 0xc5e18b83111af9 0x3562272c23909c9 0x9e43ef49e580e6 0x2624561869493e7) (w 0x1cac54487269313 0x6416d87210e4a 0x26ac5474a81826a 0x159a547c2370b22))) (q (q (w 0x1c2c32b8ad184f2 0x4d417086fd0e1e 0x2e5613c8812968f 0x1cac393841d1511) (w 0xb6c32c87210e4a 0x1f1a544c1350032 0x37da600c23501c6 0x2a2654489a10fba)) (q (w 0x2a22615c57f1851 0x34fc37e4a8992da 0x30fe09a8c3985c2 0x198c62cc2bf14bd) (w 0x38dc2a4878d0e42 0x2d1c09a89990b66 0x34fc3924a899512 0x11dc1928492968f)))) (q (q (q (w 0x1c8c070840f0956 0x6416d87210e4e 0x2a042098b471342 0x2b92249ca89026a) (w 0x2a0606c88a9037e 0x124e3ee84931c19 0x59c54781270ced 0x2a3a572c695105e)) (q (w 0x5cc2fa866f024e 0x3a572cae502f6 0x124a5a3c5911a8e 0x30e4724449392da) (w 0x2b72635c1350926 0x1c12639c26b0176 0x1ce44c64cbf8fde 0x32fc15f85b30a92))) (q (q (w 0x5cc3e486a28e73 0x32fc39c847e997f 0x124c61c89990ab2 0x67c24b4559826a) (w 0x3024387870b04d2 0x384207832505c2 0x1ce62a488b8892f 0x32fe390872b0e36)) (q (w 0x13ac4c6846b17ed 0xafc3b187850892 0x16cc71b85490ab6 0x33961d1838688d7) (w 0x261465f846b08fd 0x156420984970236 0x4d4544849318d6 0x1e1c39c876688d7))))) (q (q (q (q (w 0x104c24b846b0f36 0x11ae54484930ab2 0x11fe20e84ff0cb1 0x124e32b82790ff1) (w 0x59c33b81250245 0x2fbc15a41238d2a 0x13fe03a899e892f 0x8442d9855b0a0d)) (q (w 0x3040c281028ab3 0x1fe62c6871a8e73 0x102a347c68f0d29 0x8d415a499f8826) (w 0xc5c0074a8983c6 0x1fe63fc86fc862f 0x1a3c0bd81730cdd 0x2fbe0b985f48d1f))) (q (q (w 0x31ae38c81730d35 0x32fe39081730d45 0x1c8c38d8a550e31 0x33a63e48cbe94ab) (w 0x1a3c091812517dd 0x2fbe5f7882e8247 0x34764fa81730ff1 0x2a5a01ac0350131)) (q (w 0x2a3e36e82d9151e 0x2a3e5478c010c39 0x1ca43898d790f41 0x2a3c3cc86dd026a) (w 0x2a3e23581350e52 0x1ca454bc2db0d55 0x354623581350b66 0x1f74498c5911261)))) (q (q (q (w 0x354654781e11aa2 0x1f7407181a71259 0x354430e8a970b66 0x2a3c23581350e52) (w 0x104c25e8a98951f 0x1aac08f82e108de 0x1e8254bc76b0e26 0x2a3c54b8a998892)) (q (w 0x9aa547c46b0ed6 0x356611c8d51834e 0x2a3c2358e230ed5 0x1c4c2c6876a951f) (w 0x2ae655c89429ac3 0x1f7455c89a10615 0x1dac16d844b0b66 0x1ca409386ab0d12))) (q (q (w 0x2a3c087846b026a 0x1dac54c846b152e 0x25b43ee4a9988d6 0x1ca435582db0b66) (w 0x14ca55cc46b026a 0x1f741c78cc19982 0x2c405b840b1ace 0x2a3c54c861d0172)) (q (w 0xe3e2358ab90e26 0x11ac1c789a116b1 0xe3e235838f1ac2 0xe3c547c1730d55) (w 0xe3e09a846b0e52 0x343a235c3f102a1 0xf7e1ea831f07be 0x2a663fa80190b65)))))))) (q (q (q (q (q (q (q (w 0x1f7409a888f0b65 0x2c860288b209573 0x14ec4d488c908fd 0x1c9c39184770e56) (w 0x1caa16dc2db0e42 0x1f7409a87ef19fa 0x1840d3820888ef 0xcea23fc0cb02b6)) (q (w 0x103c1ea831f1b6a 0x11dc209847f0816 0x2a64004813505b6 0x268455c81e10fba) (w 0x33f438d42db92da 0x1d8c2a48a99026a 0x300418b42db85b6 0xc3c00742db85b6))) (q (q (w 0x164c54481e309ce 0x11de3e48762862f 0x16ca1efc3df1755 0xafc4c6447f987e) (w 0x1e344d4c4491193 0x11fc71b85490e42 0x340a23fc2db026a 0xb8423b4a89843e)) (q (w 0x266416d847f0e0a 0x11de05d89fa85b7 0x152439088c90f19 0xdc1a8447f9c6e) (w 0x239c1c94037898e 0x2a660c98ad893f7 0x1d8a55ccc390b65 0x11fe2a4847f0c26)))) (q (q (q (w 0xd82309c0b71a15 0x118c34d43618722 0x1f7470d43918d4a 0x48a5acc135111e) (w 0x2b92091c68f024e 0x16ca540c9891502 0x30062a48ae59a3a 0x2b9261fc3b709fd)) (q (w 0x223c65f85491502 0x2a065ac82db026a 0x22a2572c93d08a9 0x37943e448a99812) (w 0x2fbc65f83171152 0x300218bc4811312 0x2a2418b81351872 0xe3c16d8a81197e))) (q (q (w 0x2fbc06c8d59026a 0xb6c09a89891512 0x2fba18bc38f1502 0x2c46a848a99a2e) (w 0x89464288a9016e 0x4d418b87f70246 0x2de1c78a8105b6 0x982091c11b1acd)) (q (w 0x20043d042db857e 0x1ca43558d3f0ed6 0xc5e05b87dd026a 0x11243558173152d) (w 0x1c4c3d085810ed6 0x25b405b81350e52 0x1f346504317862e 0x9e43d647cd85e2))))) (q (q (q (q (w 0x22a60d98d5c8f5b 0x14fa540c1c5040d 0x2a5e0028bb907aa 0x99a5acc0051749) (w 0x2f0429584a5039a 0x2e960308cf684cf 0x14da600c04b0731 0x321611c8c0987a6)) (q (w 0x33f6186830f0725 0x342e188830d0811 0xcea687ccdd0e05 0x12145e04347868e) (w 0x246e199891b173a 0x236a68bc9ff1b49 0x9b412948db8462 0x3546065896e9a3b))) (q (q (w 0x278a5cdcb9b123d 0x2a4436d4d5989d6 0x143c0e383509523 0x2e8e1658ba29abb) (w 0x14ca6b0cdbf0add 0x35d62a083cd047a 0x12dc25081bd19a1 0xf841f685329afb)) (q (w 0xc440068ba89b0b 0xa2c17f4d978626 0x36862a586f29b3b 0x1b8a534c7f314d1) (w 0xb7c33948df91be 0x1db216fc6fb0de6 0x19ce3ca875d08c6 0x1d926d2c36f06bd)))) (q (q (q (w 0x74207444d889a 0x15e46b04db98042 0x1d163f987449ac3 0x1e543ae8a6d0ed9) (w 0x70c1354dbf8d5a 0x37262da840b0a52 0x1e626fbcb2d08c5 0x1a92706c5b90b76)) (q (w 0x163c34e869b070e 0x35d40598d849c37 0x10242c8856f0936 0x35d62da83e10816) (w 0x1a526c2c9690c99 0x19431e4e23975e 0x38ce3f987c102b6 0x37f634e8dfd0d35))) (q (q (w 0x291a497c7f3125d 0x15243a94e3b8a96 0x15243b14e438eb6 0x392e1e3892e9c93) (w 0xdec286820b14a5 0x32b41f0845506ea 0x297c3ad8d6105aa 0x1d3c38c865d057e)) (q (w 0x1fcc17085b50886 0x1e4c62c86649ac3 0x393617087710e46 0x393e37185510e41) (w 0x1c8a524c7f31491 0x3946524877114a6 0x291a729c3c31c69 0x2ac41c34e558aa2)))))) (q (q (q (q (q (w 0x1fcc1aa85790b6a 0xafc20a8bd89563 0x29bc4ab8752882b 0xb842bc86e9082a) (w 0x3846e444158fe6 0x1a6c20a87189caf 0x1bb220ac8290e9e 0xb842bc827784ee)) (q (w 0x19e45a74e598fe6 0x15e41aa853d057e 0x191229ec7f305c2 0xb8429e86a5160e) (w 0x1fcc17085790c5e 0x272c33c869e8a7b 0x337438d4e5b8ee2 0x14341058e511cbb))) (q (q (w 0xf1c1f0845506f6 0x105429e8a6f195a 0x25942bc85b50886 0x14f63fb88291ca6) (w 0x1a543558c590ca1 0x1c6a728c2e10d3e 0x38cc536876b1192 0x39346e480cb1ca2)) (q (w 0x1fdc41482e10b1e 0x294c34a48c99cae 0x358426288c89b93 0x110c3fb853d1cae) (w 0x14f62c78e5312ca 0x1a6c3aa8c550c75 0x19845e2869e9193 0x8a42864bc59842)))) (q (q (q (w 0x163c729853d12a2 0x19341aa898e8a7b 0x1ab43ca875d0eda 0x1fcc2c7853d0ef2) (w 0x1a5415f8b4e8a7b 0x2d3e0e1820292a3 0x1bcc3c9854b0f81 0x1fcc41482e114da)) (q (w 0x1c6c13888128f83 0x1f043af86eb0ed6 0x1314414858f12a2 0x163c2218965082a) (w 0x29b42308770882b 0x35d470d8dc30c5e 0x102c4f083250196 0x11541f083ed0812))) (q (q (w 0x10541ce83750776 0x163c2bc85b50886 0x1fcc414853d05c2 0x1f06635874e882b) (w 0x1fcc17085791c29 0x1dc40b987229843 0x35d60b9871a98d7 0x30846358a6d1cb2)) (q (w 0x30863e088290b1e 0x240a649cc931bf9 0x8944418c9300e2 0x11541bd850d0416) (w 0x30845378cad07c2 0x163c2da844312ca 0x1f04414853d05c2 0x35d43af4903882a))))) (q (q (q (q (w 0xc9470d8c6b14da 0xdd422a83e10812 0x10543e08903073a 0x10562c785b50886) (w 0x259472b84c51ca1 0x316432f49038b1e 0x30863af876b0e36 0xb842c78e4d14da)) (q (w 0x110c6b084c51cae 0x240c2c789651cae 0x5ac3304c59882a 0x31644c48c938e3a) (w 0x163c4b28e571206 0xb846104903882a 0x29b43e08d609843 0x28147268e511842))) (q (q (w 0xfb420589e101c2 0xdd41dd845507c2 0x16d422184151206 0x2b4a20ac53d0b1e) (w 0x230e2c7822d1186 0x14f446184151b7d 0x105622b858f0886 0x20a438c82bf1b81)) (q (w 0x240e1d18ab08a7b 0x2042569ce5b0ebd 0x29b4353481185c2 0x316655883a31843) (w 0x15e429e8dbb1af6 0x1a9a656c58f15a6 0x1a526b0c1731206 0xd546b08dbb8cf2)))) (q (q (q (w 0x35d66ba869c9ac3 0x358470dcc6b0d49 0x2b4c65687c11aea 0x32b620a858f0886) (w 0x1d743b689030f35 0x32b46b0c7790f2a 0x32b620a858f0886 0x38ce3f985bd08e1)) (q (w 0x152c3a98d270eb5 0x30143744e4d8aa2 0x38cc60f81891c9a 0x15e43a785bd0b66) (w 0x3162726c7f305c2 0xe8c7194e518886 0x110c72887671c67 0x3944719878e9ca3))) (q (q (w 0x163c2218e4d15a6 0xa240554e3388ae 0x197431d80ab8066 0x1d3c34d816d02e2) (w 0x2de431e4e4d82be 0x1a740b681710cbe 0x191262cc15f18b2 0x5b40b886650156)) (q (w 0x39345698c590d4a 0x163c2218e3302be 0x110c20a8cad1ac2 0xe9455840ab8b1e) (w 0x17dc20b846e882b 0x144c231843b0232 0xe7c1aa87090af2 0x1a4c0b98ab10742))))))) (q (q (q (q (q (w 0x16f438287030e1a 0x163c22187150e0e 0x1fcc2c880ab0cae 0x17de05585910dfa) (w 0x152c3858a6f0e25 0x395c2fb4c598aa2 0x25945238c590dc2 0x110c61c8ab1073a)) (q (w 0x163c38687030e0a 0x2ac38a87070b7a 0x105431945f78b22 0x115c22185f71186) (w 0x163c38687030e0a 0x10562c880ab0e0e 0x1c3420a89030e1d 0x2ac38387050e06))) (q (q (w 0x2ae2c8858f0886 0x10562c7844315a5 0x1a522fbc9570dd9 0x58633b865902c2) (w 0x18ba327c16b0c9d 0x1fcc4db462f85c2 0x1db453686ac8cef 0x2f440c08e4e9187)) (q (w 0x26de5d9871a9207 0x11ba4d1c7f31345 0xafc2264ab18fe6 0x72424a4bb38e36) (w 0x11541ba858f12ca 0x1d7261cc0ab07ce 0x5cc66a453d8a7a 0x386c1aa8dbb057e)))) (q (q (q (w 0x1e5262ccbb31562 0x30e429e8c591186 0x163c2bc84431272 0x230e20a80ab0826) (w 0x24e63f98bbd08dd 0x4d4656cda10f25 0x8a424a4cd58fe6 0x35861f3845506ea)) (q (w 0x24e26d0c8c30156 0x28249cc4130886 0x18ec32e8033044e 0x24e40af817102da) (w 0x11541be83750d36 0x30843b3493987ce 0xd5452884629b77 0x8840c4809c94a3))) (q (q (w 0x37ce3f98df29c67 0x39363f989f91b75 0x33c4332842919a9 0x3934352878f02da) (w 0x15e42da84431be6 0x2ef449c82e10826 0x163c20a88c31b42 0x283c38344158156)) (q (w 0x16fc05584130886 0x105434987150dfa 0x2b5a461c7f30b22 0x38cc319493982e6) (w 0x1845c9806510f6 0x1154383837d0bde 0x1a4c61c870f08ae 0x1c343d483551186))))) (q (q (q (q (w 0xf9c20a87050e06 0x1fcc2c8858f0156 0x10560b587168157 0x2ac18cc31b0631) (w 0x1fcc17089cc8157 0x364a4e6c5511187 0x1c6c31e8a0f83ae 0x16fc3174c398eca)) (q (w 0x47c315462f8fe6 0x75c1aa843f1b26 0x33e434a443f8fe6 0x2d94322443f887e) (w 0x30e45ee843f0e46 0x2d96068880e887f 0x115261cc0ab0b6d 0x10ea66ac31d063e))) (q (q (w 0x75c59d84d114ce 0x304221dc7f306aa 0x26a42d944d18fe6 0xdec6b1850c9353) (w 0x368622a837514cf 0x1e326f9c22918a5 0x392a719c75d1caa 0x83c4644e4d8886)) (q (w 0x1fdc21f87190c76 0x23264c6875a887f 0x393e46182db10cd 0x1c7439488651575) (w 0x393c3174e518fe6 0x1fdc17089511ca2 0x1c846fd86e28c5f 0xb8466e871d0d2a)))) (w 0x14341058e5d0fee 0xc2c49e845506f6 0xa4c08d862f14de 0x18be72987f71052))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(10,552179897360348958132444479634),(12,516126),(18,53332219789342),(26,62871558931738411075223692),(27,4888595568657767060404891605811345),(29,136123914157001050770304436170552747638790),(51,2914864813214439653393),(66,113261375783055),(67,9224435015574619799756),(70,16174817343),(84,95663820357678),(85,138005018550478),(86,8117414157133615882380),(87,134702188167317),(91,5030607101225820640560995740950622),(97,100617126535338),(122,7121267441558950232111),(136,614061785242755238289490698271),(138,3948017612972643278877),(139,117570471193471488694116358),(141,1523835),(144,58035154740041742757576798),(145,837739907354705979),(149,12483526811),(150,927784408554381371),(152,15503646873),(154,9150584965792367902814),(159,460557219411934723787727298582),(170,1121529363693052087),(176,864776900563173409),(177,10470162465),(187,85772108308513),(188,106115557187614),(191,9187573050975056232627),(198,999912929817378960),(202,2089335797133173826439968242941962),(203,10994520702001000833034),(204,34458075451054643992690706),(205,4501550542870718898207),(206,1819509228529090594),(209,4464548966684519170080),(210,1324114369164140550),(216,127558852591751),(238,194621209362531),(239,37783285717946954278199327),(251,309520977762821076142776508458),(255,4787230567801684267853193982386351),(267,123616834470152191827386402),(281,11289920813158069854226),(287,6936818044912077586578),(293,35968457975834282608156703),(295,833234654902837280),(297,517946396499173398),(299,5571448169104866164774),(304,619043466498354643794974433311),(307,601708682344235911528043561110),(315,74960116007477668064510014),(319,1040438179503988911),(330,7083837987118360289294),(331,62870046285209169762017416),(332,133053121749022),(333,69517957543829728626720830),(334,9187573050975391776947),(335,126456051982451),(338,1121529364297031863),(339,576529479699750974),(342,1040432681274720431),(354,562982392370028573),(362,41377110001486067257503549450413891616),(363,544971292731113504),(365,619043466498354643795309977631),(366,131954348769326),(367,70728875764892618084179994),(368,516155),(373,114363102478478),(374,460568704096617163365592334367),(375,133056343490679),(379,9224489063168194879698),(380,12214837311),(386,1468229558448218118),(389,15705358563),(394,14794739153262386675778),(395,614087780911355058662230728798),(396,1810627),(404,1621361843598311496),(406,1121523315976560841),(413,1035941177416278150),(414,3800385093794521276447),(418,999920627405652118),(419,1049465170840576134),(423,1094503917571219657),(431,128656686547147),(432,941364485930737802),(433,1130528314731618442),(434,128656686538890),(436,1080943078694838302),(437,36271648864101102147436578),(440,1085481873164558512),(451,481935193277063238),(455,5030631862445897054113182163673182),(456,8634004018602950508570),(473,127008761061542),(476,8855491110951476633678),(480,131955422773392),(481,117112015798416),(484,136905439903928),(485,1522279351851835410),(487,999917878827466899),(490,133055135768722),(492,1094504467595583690),(495,73148498588871348504903814),(503,56825417187140972361957516),(505,73752592536779443454320793),(522,878307482668359705),(524,16711999641),(533,1121515617918664857),(534,127008761110705),(536,966686),(538,75263602219316446341030067),(541,41543303795902020130075248785017495599),(543,579418205149466433431747911727),(550,8855491066419040960572),(553,680086977596620831),(555,1810588),(556,4169401061505165950993),(557,1099011913835569335),(558,544988886527975456),(559,563013731606028348),(560,3579078210303484485654),(561,481935743771074586),(562,3357586677029776121870),(563,355825057190371342),(565,74054823978158554413744268),(566,121510196502728),(571,116010826260627),(572,436879402505281550),(573,122060086124691),(575,614087779804563917891110182944),(576,16242229475),(577,16242262243),(578,124804368777350),(579,4390834055680904208416),(583,38690017061723814897672240),(585,5030631862444568748921137721253946),(586,8892326058356624605360),(587,619026543492491601684044570638),(588,1094503917571096746),(591,15571148995),(598,508966138433773641),(599,614061785242539059459995811871),(600,569495943164272662598205562906),(601,15503999161),(602,297140974714950986839901093940),(604,132506655146185),(606,5571353593511147724826),(609,1040455772629557383),(613,8670987650768647307402),(616,4722803382616336891921),(617,101167352135833),(620,9187564043773922443440),(621,9261323982526869790862),(623,131957167513787),(624,1062978720112394410),(626,133603012305043),(632,9224466514930870706330),(633,136905439895745),(639,8670969628123867521163),(640,5755807521800093687822),(650,7121285486749288890539),(666,4612194984014454841361),(670,594281948618353304331474288699),(671,115462613680263),(673,1103498469489172659),(683,999917877821104281),(684,21270122686145944600107524537975291951),(686,4169401059855294529565),(687,316950433490470847659435851833),(688,1094477526137757831),(689,133606165790750),(690,56220806644783689098453024),(691,4464621029226963206169),(715,136905372663961),(717,4722659249833994739744),(725,127001244287006),(726,914281307998478367),(728,127001982623774),(739,3579078210304491118609),(742,14351864145614343323654),(743,563012083009683516),(744,1747451634491162658),(745,14942159955973048975366),(746,15089733908562725388294),(747,1842027226665943074),(748,3318025),(749,3186967),(750,16241868923),(751,1769969632628015138),(752,14499591248083033849922),(753,3187015),(754,463901001410535438),(755,3350823),(756,1085496716571312273),(757,7600923351755667136544),(758,3350827),(759,508960089509019662),(762,80273610948638),(763,55010847708444282925596734),(764,1121528813870375063),(765,14942313105852063088706),(766,1035908187906162790),(767,1089951383434608754),(768,15052993570294320398402),(769,1080944184179867760),(770,1080959577744744497),(771,124806851911818),(774,297135835857880420980431011864),(776,702641815480746012),(777,1126033512673271955),(781,136905372401817),(782,1116972981198831736),(783,133053390217246),(784,1053922586415644778),(785,657604719695413264),(786,129204831051806),(788,56220806275486318885855246),(790,131957099815024),(791,340322747109950567502204647768988492734523),(795,1917051),(796,3579078213603831308302),(800,806211407535628314),(807,5756068733877083168796),(809,116009685147786),(825,1053955570824609818),(827,68727396507707),(828,414381198463688735),(832,69518990471411017923690518),(833,1116994974384054330),(835,126456924520550),(839,105563586043937),(843,432388998091243542),(865,999917878424813703),(866,1094477526137757873),(868,1040453573807628423),(869,100617059246230),(873,3357663238223441420305),(874,797195961876471822),(875,122060286779415),(876,4722915988551550877755),(888,15704481907),(895,16107135088),(918,1117025762320244814),(924,55616380669045303061651592),(926,3579024168757156331537),(930,702593979610554390),(977,783705507583754289),(978,1080969473349263407),(979,133606435250206),(980,121510599205058),(981,999912930287362190),(982,38690090632493787752112145),(983,29319808712331787262746646),(984,9150422796067836272662),(985,1117024659184681049),(986,837722313356206107),(987,1094503917638443206),(988,119310703411353),(989,105565331505215),(990,436897547735801887),(991,1035930175721955355),(992,113262583201825),(993,3468280637427441385486),(994,8855473062466563088465),(995,12282380438),(996,4722915988551550877758),(997,14966014030),(998,30409133081970023036149760904057323546),(999,118761216139399),(1000,119311240405195),(1001,8191331766408306016398),(1002,954878033860771985),(1003,584374197285134641396436189324),(1004,1058448728514674830),(1005,828762948495417479),(1006,136355684073591),(1007,508942495779250208),(1008,1080949679992873053),(1009,4169401061505165893649),(1010,105565599940671),(1011,12886392895),(1012,999911280751091847),(1013,12483256427),(1014,136905439699145),(1015,563003285842886688),(1016,136354878374007),(1017,95),(1018,136354877857822),(1019,12886081569),(1020,105565599522880),(1021,8965991420966902775942),(1022,9261202387537900388491),(1023,1094477525197996179),(1024,4612217496515838984223),(1025,4169256928722152669222),(1026,460557220555862567430465732640),(1027,132506722082992),(1028,72846340956976084891861126),(1029,9224435015571264102539),(1030,28412044404924499361996814),(1031,409860003831472150),(1032,4722929468561154310176),(1033,4612122903329330626591),(1034,1044962122311065775),(1035,136904768422041),(1036,7600761173241754034209),(1037,851266649557827642),(1038,4722659249834732945440),(1039,132504104657056),(1040,12483739711),(1041,873801142584434822),(1042,3320792277422692532268),(1043,8707921672963121168558),(1044,1572993),(1045,80273610948698),(1046,80273610948732),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1050,9003105606939492958390),(1051,127007553347786),(1052,1117005969500332110),(1053,1085496168627699853),(1054,819735405792378934),(1055,1040432131183337622),(1056,136905573728409),(1057,1126029112546640046),(1058,74961887138106424339185726),(1059,783706608773414975),(1060,563016481593065532),(1061,14315123807345938333762),(1062,136347428249630),(1063,136351656632350),(1064,1085473624813813895),(1065,136903694680231),(1066,55617339886177951920021546),(1067,6899852479376994861102),(1068,1058448729051627695),(1069,14899765398),(1070,12215238719),(1071,1062978718233223343),(1072,1121524412534620214),(1073,1117025761380720704),(1074,1116998272918937664),(1075,136351656632416),(1076,1085473625686343855),(1077,133055471313042),(1078,14966284366),(1079,1040453573673607310),(1080,16644055165),(1081,16644055070),(1082,16644964481),(1083,16644571265),(1084,132506654916783),(1085,102266259095598),(1086,67103057766500568564629638),(1087,15704998011),(1088,12483674175),(1089,113261375111214),(1090,1044962120432017583),(1091,1040432130981970062),(1092,549472143847800858),(1093,85766269542459),(1094,648580475258642513),(1095,12886327359),(1096,15503745190),(1097,783706608773414958),(1098,999881590447358086),(1099,927821796849270862),(1100,85765866643483),(1101,85768349671451),(1102,1012654900665982928595003260938),(1103,216198623187427342),(1104,292759817121046542),(1105,136901479833750),(1106,106114617491598),(1107,106115154436238),(1108,70729798237272470224715911),(1109,132505715417264),(1110,72543740508641409404895374),(1111,1278045),(1112,16108069073),(1113,131955691233424),(1114,8523395675534191108231),(1115,869297544232149145),(1116,563014831117656126),(1117,517946946456313882),(1118,6494024117452704669832),(1119,4612235519711515525162),(1120,132506856521904),(1121,576529479699750971),(1122,3468280645673778593809),(1123,38690238463189494776291420),(1124,5030547650785122444232932375101472),(1125,7969930299079227023496),(1126,4868256205953146606197418918141984),(1127,3948013091778883608607),(1128,3947882487389488463886),(1129,16712081561),(1130,481917598943272974),(1131,55616491363022193669849224),(1132,8191291231259122057351),(1133,309521886523486868735772811319),(1134,69521204567150204940370054),(1135,9150449851754151936057),(1136,1085473625552126108),(1137,9150639005139001606187),(1138,4612208489314705178653),(1139,1085484072456282306),(1140,3800308532600788828174),(1141,1126029114626760843),(1142,8744333220418295660604),(1143,1126029114626662539),(1144,3579078211952684802070),(1145,1058448728581857422),(1146,4722875449006535221295),(1147,1080993118353318058),(1148,4353683833214512390169),(1149,11745443982),(1150,132504104698039),(1151,7121163868116389822600),(1152,96218408689806),(1153,69520318997304185065316385),(1154,1121528813870317752),(1155,999917878425231510),(1156,136354877857882),(1157,127007486197902),(1158,7084252354570109820987),(1159,128655343706208),(1160,6715146320918727868470),(1161,132505044336841),(1162,16175169744),(1163,563003285842771994),(1164,1121528813937426640),(1165,69823657410004893865951366),(1166,1121529363693240532),(1167,16712106200),(1168,136903694680241),(1169,1058442130840731787),(1170,1121529913650503881),(1171,1062978719843958971),(1172,684627416971264024),(1173,12953551008),(1174,1094477526070509718),(1175,4501419935184131153951),(1176,1094477526070542490),(1177,4722875449006467973137),(1178,9039481125597648486460),(1179,4722929492202801815581),(1180,4169401060405050613791),(1181,133603213631638),(1182,1126033512673812693),(1183,131953878589552),(1184,1121528814205984976),(1185,1094498968359362743),(1186,4611978784842115702810),(1187,43524871636807261167673386),(1188,4612235522459623473214),(1189,37782879889577884168896591),(1190,127007620407462),(1191,4464404833902378024992),(1192,614076294640081490856368144414),(1193,4501537040869876047934),(1194,132506990739649),(1195,4722915978655341985847),(1196,563012083009732682),(1197,1121528813870252208),(1198,576525629798441019),(1199,869298094524833945),(1200,127558852591793),(1201,3948040130970779901981),(1202,1085496168627806416),(1203,4501487493027436552234),(1204,2914864804417272758289),(1205,3468253615829677219862),(1206,16309272763),(1207,127007687565462),(1208,3579091739248066830368),(1209,999913480378343563),(1210,1121528813870244045),(1211,1099011914909311159),(1212,4612235510914348630090),(1213,127007485812883),(1214,9224489063168194805970),(1215,15503999183),(1216,15503999174),(1217,133606435250374),(1218,16309379294),(1219,75565021909394468820607146),(1220,105563317608481),(1221,38690238463189494440665179),(1222,37783396511001936975593504),(1223,3579091732100301447185),(1224,28412671625748202878320657),(1225,128106058186928),(1226,16712098005),(1227,851278747542053002),(1228,1818747),(1229,4722875442959758254112),(1230,136904768684225),(1231,122059884773465),(1232,15772401851),(1233,977351494393888800),(1234,74961592125354319019557047),(1235,61057026490673648194666635),(1236,174245343525708215058692298142391711784992),(1237,8966176068551893532811),(1238,106115221422225),(1239,132506655146150),(1240,132506655146167),(1241,216198623187427345),(1242,4612194978517701885969),(1243,864774697849143329),(1244,1121528812863496375),(1245,486447588594638895),(1246,5719040153687721467986),(1247,869297544769020057),(1248,8560118009300832690321),(1249,896278454763905098),(1250,4612122903329330626585),(1251,133056342990967),(1252,7711315536895518933024),(1253,113256879095883),(1254,4722929489454022746167),(1255,111612913737874),(1256,837769598262952107),(1257,508966138500882511),(1258,432388998896672800),(1259,122060287918215),(1260,38689205319407381657427993),(1261,37783433278374451018612767),(1262,999913480378728583),(1263,9187577545775973195927),(1264,69521425955102886645530818),(1265,9039481125597648617564),(1266,1058442681200550027),(1267,109413756493959),(1268,7969817686545534206097),(1269,4169450602749730758703),(1270,100617193570454),(1271,481918149437243418),(1272,136904701575321),(1273,4464621008332886638617),(1274,12483256350),(1275,8855495604108830851206),(1276,38689795628729639025442895),(1277,72845971941027068830597314),(1278,136904701657304),(1279,127008761127095),(1280,136904701657271),(1281,819708464737247286),(1282,1121530463808970968),(1283,619045284241096700763609383062),(1284,1121518915111280818),(1285,106115489833113),(1286,102266258841655),(1287,3947959051882494025745),(1288,132506856325324),(1289,102266795712559),(1290,702614320642777113),(1291,914299450343251994),(1292,9224489063167255265458),(1293,38689205319407381657149465),(1294,1094493470600011923),(1295,1121515066820583574),(1296,136905372827856),(1297,508960090113040416),(1298,508950193568473105),(1299,73450951463264434129584322),(1300,127008090243279),(1301,118761350283287),(1302,136904701657311),(1303,136347495628832),(1304,4464404833902377828377),(1305,4722659247085215547417),(1306,106115422724249),(1307,1121530462130938039),(1308,16645005533),(1309,837771247530205330),(1310,3578947591070816616470),(1311,508966138500882512),(1312,4501442453732627988506),(1313,999917878626377875),(1314,12483674158),(1315,4722897966455654572094),(1316,4501487489728901693519),(1317,1085489020191482032),(1318,128654538793115),(1319,75566497644411818020651146),(1320,302090014530779995035746672699),(1321,4612122903329330561056),(1322,579418205149367337196844482586),(1323,1126033512673747122),(1324,4612194984015730270287),(1325,8892384612848361922736),(1326,1085496168627699916),(1327,4464548950739855573017),(1328,15089999657227778498594),(1329,9187573055923462799573),(1330,126452226809958),(1331,596753899761855842073904111648),(1332,576527830633398327),(1333,74961886894908744046985246),(1334,3948017612972643278879),(1335,9187564044875917402320),(1336,7600761199081485221919),(1337,101167352135857),(1338,1040453573807358087),(1339,4169401053255070629917),(1340,136351656632410),(1341,128655343706227),(1342,596749969572003696644192960572),(1343,5313094682227247415327),(1344,101716570980494),(1345,7158129430352400441490),(1346,4722911481652784619582),(1347,619043469044415206315850285190),(1348,132503433502859),(1349,6825871803763126566944),(1350,1117021358435156071),(1351,1116958684795641889),(1352,1089966775456407598),(1353,4612194984015663161404),(1354,1053968764628787306),(1355,133054799724679),(1356,544755279586764154399802687632),(1357,616559428347356915480281186364),(1358,66498742345056558871937164),(1359,122059884716167),(1360,63775338472162517446254671),(1361,4612194984016132972623),(1362,7785075489943191248970),(1363,8597155617033971507350),(1364,1121530463943221474),(1365,4722929499351238410332),(1366,127008761438419),(1367,6825871803763126665248),(1368,576514084792107040),(1369,1089993170111594694),(1370,5940428105819401977936),(1371,8633913996085943459883),(1372,7084387464212091158622),(1373,4501550554417738793022),(1374,1040453574210011271),(1375,4464621029226963197977),(1376,9224218816400803995787),(1377,83569393803297),(1378,9224453029972793704618),(1379,132503433502890),(1380,4722929494952654995504),(1381,67404366528360639111888943),(1382,1094477526137757862),(1383,579418204780306353283685335054),(1384,4464621029226963279897),(1385,1053955568945561659),(1386,132506856513712),(1387,508960090381475872),(1388,66498447197151379519078544),(1389,1121502422705299632),(1390,8929061901822569136274),(1391,8670987630975357599883),(1392,127558852821169),(1393,127007485771918),(1394,1126033512673812684),(1395,9224457533572756660429),(1396,136903761952962),(1397,977334450822586399),(1398,1117006520397512823),(1399,1040453574210281607),(1400,1121529363693281496),(1401,9187568552323835470040),(1402,1121529364297220297),(1403,1121523865061171353),(1404,70428452388232080121061526),(1405,9187519002281566986393),(1406,8006463442073932128288),(1407,4612230989720588820512),(1408,136904768684215),(1409,136904701575351),(1410,927843787484168224),(1411,27505977261052074471448593),(1412,127558852821199),(1413,1121529913113510099),(1414,113262180917326),(1415,4722803382617142657056),(1416,128655343706142),(1417,15772278971),(1418,4722884455657577889854),(1419,8670969627573507727499),(1420,1094496769738727571),(1421,16443654361),(1422,9224218816399394660499),(1423,106115221422217),(1424,999913480378474635),(1425,1121529363693248696),(1426,1126036812349587669),(1427,481939042305957930),(1428,121510599155912),(1429,8670969628123868012742),(1430,85768014356507),(1431,1116992773347090489),(1432,75264524655613069059784898),(1433,6862891406993494630427),(1434,4722659249834464370713),(1435,1116971880411979792),(1436,9224430485583491883162),(1437,481918149437308975),(1438,4612231007314720849945),(1439,2914864812664348262431),(1440,579423041480217957366827696266),(1441,113809520967815),(1442,1094478076094898346),(1443,9150679538083524853894),(1444,102816619479187),(1445,38689795484596856615600145),(1446,2914864813214439653407),(1447,128104917229738),(1448,38689795484596856615723040),(1449,549504032235331615),(1450,8634116660276856488111),(1451,122407096840658888262115334),(1452,1089993165681844359),(1453,100062068449334),(1454,1126033512673779925),(1455,792729752825897095),(1456,869298093987963025),(1457,9224430486133851676826),(1458,3357573164031870754841),(1459,1094503917571219669),(1460,56221765636780341953028118),(1461,8191286724913870004363),(1462,2048207),(1463,8633913992245169733770),(1464,1085463728604979342),(1465,127558852821167),(1466,70730351734181270345859210),(1467,132504104468633),(1468,106113610752145),(1469,1094478076094660755),(1470,1117026313418793143),(1471,4612194984015663063088),(1472,8597119583838905966732),(1473,2031745),(1474,127005405601962),(1475,105565532799039),(1476,132505983910093),(1477,544755278406032920444406988938),(1478,436884901942657053),(1479,5030631855189759344536765025976352),(1480,824257146489102432),(1481,927843781712404495),(1482,37783396411907901363576857),(1483,114363102011527),(1484,752135225852944398),(1485,136905439813848),(1486,8191327255111224582282),(1487,1049409089505460272),(1488,1117024661198004336),(1489,316950431387276290533741535257),(1490,644050484063494186),(1491,873796744135131270),(1492,75566829861463123251609746),(1493,8486502188486216564870),(1494,4612194984015327404091),(1495,4612194960923368357905),(1496,1040432681274695830),(1497,72544183117864100659150907),(1498,1116954837042126938),(1499,1053895093322637355),(1500,117111881121927),(1501,7711671320714378879023),(1502,16107184225),(1503,1053944579600900150),(1504,127008761307302),(1505,1121502422369714342),(1506,10201727009),(1507,4169256924873861890073),(1508,72543740526655808182812814),(1509,119311173279886),(1510,4464643554371925901368),(1511,1040455770549117063),(1512,1035927980054863896),(1513,8707800053779794886714),(1514,102262903144462),(1515,1035927976296177703),(1516,436884902009831455),(1517,2176931999321182953489),(1518,113259361722383),(1519,4722875446807444717585),(1520,1089999768120123498),(1521,232756605958232869567396569113),(1522,576527830432333871),(1523,28412155085388941619306510),(1524,38689795484595756231557151),(1525,12953264273),(1526,83569394008097),(1527,7084207325725359611937),(1528,355810211233259542),(1529,136905574121649),(1530,131950053392449),(1531,563012083076890704),(1532,62871743471229594778329103),(1533,1126031864010391722),(1534,927847080649941007),(1535,4169446099150908809230),(1536,8191291231262612177035),(1537,1121502422637977753),(1538,106115154313361),(1539,1126036262593773746),(1540,1126033512673460371),(1541,16443654355),(1542,1116994972639232050),(1543,864749957629435968),(1544,38689205319407381053177873),(1545,32342344752912631104413710),(1546,4612167956919938048026),(1547,1094503917638443174),(1548,12416573610),(1549,8855491099955487432747),(1550,101716571013262),(1551,1080977169931051089),(1552,72539681729486005193007163),(1553,594269251760900024081905549337),(1554,4501523527323087593514),(1555,1116994970222583835),(1556,1116976276981891161),(1557,9150269676431029837913),(1558,73450730043775005798588550),(1559,7600608056353324007466),(1560,100617260753031),(1561,8670987641421523443850),(1562,4612235510914348630042),(1563,100067235807295),(1564,133605562753230),(1565,1121502422705299634),(1566,7121285486749087408273),(1567,8892389111500119351435),(1568,6936818044912077586583),(1569,53198639723788536736989320),(1570,12886270015),(1571,101716638163086),(1572,70376932425790),(1573,1053911039865626720),(1574,9224430507025579335855),(1575,105565330817087),(1576,131953610063935),(1577,136902151110816),(1578,3947868970543292342289),(1579,1126034063570124947),(1580,39881586432802396001930027334749511739),(1581,1053911039865626654),(1582,4501492001574866247722),(1583,8191327261707488919698),(1584,1053969871388590215),(1585,11745239175),(1586,6899875013318856024094),(1587,7158124910808176648326),(1588,102816552321087),(1589,1053947873034772511),(1590,96768768532615),(1591,8523269561548874842287),(1592,7158165463547868733606),(1593,8929174493463661822102),(1594,136905573728423),(1595,136905439510695),(1596,932325396946477086),(1597,8634116660276386717862),(1598,128655344214191),(1599,134705611301043),(1600,65289410570967669760229521),(1601,1121528814205984944),(1602,1126033512673501331),(1603,1004422026264764582),(1604,29318849481637756416557081),(1605,7600707110802758688810),(1606,1491007),(1607,1085484072456175761),(1608,74960116007477667930030110),(1609,864774697781567519),(1610,62569069330520607659778214),(1611,132506856513729),(1612,6510321694),(1613,128105386918038),(1614,102264246067216),(1615,136904701657263),(1616,549472143847866394),(1617,6862621191014107570198),(1618,106115154436256),(1619,134704335896755),(1620,1053910488633172043),(1621,97318524502158),(1622,1117021362663121002),(1623,770149624362426406),(1624,96768768655499),(1625,1089973376754573478),(1626,101167351849095),(1627,106115221545120),(1628,101167352111254),(1629,101167352037529),(1630,9150512885652569923662),(1631,1035933474257379361),(1632,9150679559528766914738),(1633,972878685320454279),(1634,129208119345182),(1635,68175022907407),(1636,129200737411102),(1637,102816686727315),(1638,128104917229710),(1639,15637799054),(1640,136905372811440),(1641,1117025758964613180),(1642,1810633),(1643,128658095595687),(1644,619028659481759488027248484486),(1645,1121529361075724465),(1646,562985691509030944),(1647,8855364996965891448886),(1648,112163810410637),(1649,8633913958155342544954),(1650,4169446099150908809286),(1651,927841582420713487),(1652,4665429616505097561744435315195937),(1653,563012083009585200),(1654,15637864598),(1655,563016481593081918),(1656,4501537040870077489214),(1657,4612235521359776063548),(1658,4722929486155488034848),(1659,292760367212609550),(1660,409860003831472142),(1661,4612122919273658318877),(1662,122059751022787),(1663,4612235521359776063517),(1664,70729023428980979499384970),(1665,100617126535307),(1666,1121502422638190769),(1667,1053944579198673062),(1668,1053944579668443311),(1669,14899937475),(1670,8486502186283435081811),(1671,62266542461941661187833888),(1672,106115490054319),(1673,16108069005),(1674,1121530459983372438),(1675,1089998118584795319),(1676,13282196230454150496295),(1677,9150422813660022513722),(1678,833229156942012438),(1679,927820695659610193),(1680,932341339932188702),(1681,136902151209135),(1682,106662896787594),(1683,136904701575361),(1684,8670843516337842946223),(1685,100615447625752),(1686,927794302950825999),(1687,136351656673399),(1688,16107184224),(1689,614080524773717556881762533408),(1690,14966063182),(1691,1007712),(1692,2914864812663677116438),(1693,8855495604659660652719),(1694,1040432681274704047),(1695,532543),(1696,516143),(1697,936836693155233932),(1698,869298093920878737),(1699,137455598461123),(1700,8634116664125348569263),(1701,4464648029931456340016),(1702,1116976278793887833),(1703,644064778452729887),(1704,127007687565335),(1705,123315045737123898500644930),(1706,837770698042949747),(1707,833228057832972320),(1708,74051429380895937810751580),(1709,1049400842832846927),(1710,8892375597402769924294),(1711,932345739992227975),(1712,1085489020795371713),(1713,797205857883873312),(1714,562985691509096480),(1715,576527830432333883),(1716,576529479699775547),(1717,9224457533571481575594),(1718,4501415414540529975327),(1719,4612230989720387510304),(1720,122406174417886809864421391),(1721,316948617998546871340302073879),(1722,105559626563617),(1723,576525630670880827),(1724,4612194960923368480800),(1725,8854874055128015036448),(1726,1121528814071767266),(1727,4685689757393031021134186086137887),(1728,869295893353603105),(1729,680093575471693855),(1730,43525904654475387828690970),(1731,873799495061995695),(1732,1080990362393010288),(1733,5030547658946294225975398674161696),(1734,132506990354608),(1735,3357663238224448061471),(1736,1089973376754573487),(1737,355820107844632593),(1738,4722915986901679218743),(1739,1126033510593151158),(1740,1053944575707963435),(1741,136902150955153),(1742,136902151209120),(1743,136347495702621),(1744,72845935047493832239702048),(1745,6715177846115918069792),(1746,128657693196491),(1747,106115221397649),(1748,828762948562706567),(1749,510078448867744035730327076895),(1750,9224236830799514796186),(1751,648567827518971919),(1752,136905372598448),(1753,1080992567254687822),(1754,113811198918795),(1755,4722929496600915697724),(1756,122060287369351),(1757,8854941617368897019963),(1758,1121528811387101368),(1759,1053955570824609851),(1760,594281948618065073955322576956),(1761,7600409871577010921494),(1762,102262903136283),(1763,1982587),(1764,58033051464402230443245598),(1765,932341341542989959),(1766,62266542322313028094386198),(1767,136904701427878),(1768,1002758937318736161087940681743),(1769,8228243255208392794269),(1770,1103503417291497651),(1771,131950053400672),(1772,1090003066655006832),(1773,136905372598417),(1774,136905372590225),(1775,100617059180686),(1776,100617059221646),(1777,9187451410349575798929),(1778,16242262139),(1779,837722863246729274),(1780,8965959893569615552647),(1781,128651115626587),(1782,8634080632579617603758),(1783,1089997567486255182),(1784,594273483849931492667354218528),(1785,136905372475552),(1786,70726883345416215060930622),(1787,5755866086741151178811),(1788,132505111437488),(1789,37782732329135541672402975),(1790,8634004038395972010014),(1791,8892384612848294699153),(1792,4612194984015662809105),(1793,79171347521552),(1794,4612194984015662800913),(1795,316949224453826638554708967456),(1796,475416126550146681977375547406),(1797,510089330380590590920371732511),(1798,136355549028477),(1799,1080949679992610877),(1800,7158178960051690094726),(1801,4612194978517702271008),(1802,596757525579737215309902757918),(1803,9664684048),(1804,9187428910495662760103),(1805,128655746220065),(1806,1116992773615968284),(1807,136905372811457),(1808,316950433490448341207379353691),(1809,58033051536459823407415313),(1810,6493974574008512921740),(1811,12483518599),(1812,8854941594276937990176),(1813,6863008500583537827867),(1814,66498483964537087903039633),(1815,594273483148730020290487509024),(1816,3947895998188370518033),(1817,569514682473910067909513166903),(1818,14832795857),(1819,1117019163908300858),(1820,1040453574210478230),(1821,38690090821669164511903799),(1822,106115221364881),(1823,9187564045425069007031),(1824,36876702119275416791932990),(1825,1117019165250478158),(1826,9187347845702302957724),(1827,1121529360605970615),(1828,126451958341722),(1829,7785075488843612250143),(1830,8154411207177313673247),(1832,9150449851752138670142),(1833,121510062309520),(1834,38689574294820702134976567),(1837,8634004020802041372731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c0da8d631a0d 0x299c22a4e4f8fee 0x1fdc727830b127a 0x110c21f887b1ca6) (w 0x1fcc055862f0526 0x1a545838634887f 0x1fdc170843f0e32 0x1d7c608863c887f)) (q (w 0x30e421f87f30f96 0x10fe41484430fee 0x110c66e820b14f9 0x20a4317c2930236) (w 0x8bc6b64a67857e 0xfb4531853112a2 0x299c1ba845507c2 0xafc41482930236))) (q (q (w 0xc2c49e8da092a3 0x1aaa4a8c95114cf 0x1fcc170869f1352 0x77c6c788c89353) (w 0x23263f982bf1352 0x232443d822516a9 0x1fcc149844314de 0x1034010800e94fb)) (q (w 0x6d412d82071962 0x8e443d822518de 0xfb453185311192 0x29f41ba845507c2) (w 0xa4c08d80ab0886 0x2ac4a88a670fe6 0x37f2464c43f1052 0x254635186910aa2)))) (q (q (q (w 0x1fcc237855f17b1 0x12d412388128abf 0x11bc2d083a107ba 0xd9c3f982bf08e2) (w 0xb54185893d08aa 0x1a743a6855f0ed6 0xafc464875f0e62 0x46c05585130886)) (q (w 0x91e3f988290526 0x1a541eeca6d0e45 0x91c38d8719096b 0x38544b242478886) (w 0x298c64848138fe6 0xb84409837508aa 0x204e3f982930236 0x9ac03b8239001d))) (q (q (w 0x6d41038cb11193 0x204e112881301c2 0x2624409843b1105 0x2ac221869f0d4a) (w 0x20a4149811b05c2 0xafc12387c1087e 0x110c5368c6a8877 0x299e00085b69027)) (q (w 0xdd41bd850d044a 0x2624185893d08aa 0x2ac409869f0876 0x10ee12387c1087e) (w 0x103c085801b0675 0x110c21d84b48037 0x1d7a21dc2470f82 0x91c21d843f9aea))))) (q (q (q (q (w 0x11f41bd8ae4848f 0x1904298443b944e 0x46c22188ec896b 0x394c31746418526) (w 0x20a44d4462f857e 0x26a61f6891e9027 0x29f611285e908aa 0x204c11589c91b61)) (q (w 0xa4c08d84430d3e 0x18be3f988290c5e 0x11541f083ed0969 0x2ac6b1850d06ea) (w 0x47c15f82930236 0xafc414862f0c82 0x1fcc1708a6a896b 0x18bc53e8a668c5f))) (q (q (w 0xa4c08d869f1312 0x2ac123843b1052 0x6a320c4b50fee 0x29f414380e10002) (w 0x15443bb86ed0037 0x230c3b786610a92 0x1fdc320817302d6 0x20a466a84b502be)) (q (w 0x12d605582470876 0x220a320c7f31acd 0x1ca4409ca7d1b1e 0x25a431a86410a92) (w 0x20a4149811b05c2 0x91c21d87210e32 0x12d434a811f0156 0xa4c08d86d89107)))) (q (q (q (w 0xa4c09146d98fe6 0x1b8a4e4c7f30247 0x1ca44e485510036 0x57c3fb89890db2) (w 0x12d438e87211106 0x91c21d882919aa 0x9b454d401b8156 0xdd4525424797b2)) (q (w 0x157c123876a896b 0x1a7438d8d75057e 0x46c221801b0ebe 0x102a00dc8290526) (w 0xb846fe4247954a 0x220c64b87f49107 0xbde23a82f69107 0x292e5378a631c69))) (q (q (w 0x24f422a82290969 0x220c525ca4b0616 0x25f2441c01b0156 0x325c185893d1c96) (w 0xa4c08d80ab0886 0x6c05588831496 0x220c2de8e5a9107 0xdd45c448838886)) (q (w 0xa4c08d862e9497 0x18be05588830876 0x11541f6828b0ae5 0x18bc535c229096a) (w 0xa6c3bb462f8036 0x1fcc149811b05c2 0x50413e88688537 0x115c07a887b103e)))))) (q (q (q (q (q (w 0x1fc4320481f8fe6 0xa4c08d829b103e 0x2ac441843b0036 0x26e44e686ec8537) (w 0x220c21d801b0ede 0x1ba253ec29b0156 0x27363a989b9139a 0x3d4140886910f5)) (q (w 0x62432185510c62 0x25a46f987f30282 0x21a608f829305c2 0x21a454dc15f1be5) (w 0xa6c53e89cd0c82 0x115c149811b0c5e 0x2ac441843b0036 0x61c5b286608537))) (q (q (w 0x26e437684570c5f 0x21c454d869f1be6 0xa6e00d829b0b7a 0x21a600280b311b9) (w 0x14c4434881f0479 0x24f45258454903f 0x2ac64b830b10e3 0x6245c085109107)) (q (w 0xdf41bd8375045a 0x23762a886ea8a23 0x46c17087c90ed5 0x16f4441843b0ec6) (w 0x6c14d80ab0ebe 0x25224e6c7f30526 0x1bac2a88a7d8fe6 0x10ec3b189cd1372)))) (q (q (q (w 0x6c14d875f1106 0xa4c08d82e10156 0xa6e2218dbe8037 0x1e82441c4c51601) (w 0x1e344e485491026 0x25a4326829b0876 0x2ac414872b02e6 0x47c3ae877905c2)) (q (w 0x204e00d876d0d5a 0x8f24dcc4430ce5 0x1b643c649cd90d2 0x2e0c3d089b90876) (w 0x1db4356811f0156 0x361254dc01b0db3 0x2a9608f875d05c2 0xfb42988a371399))) (q (q (w 0x5c455249cd87c2 0x273422a85110c9a 0x204c54d89b90876 0x1de43b686ad023e) (w 0x2ac22b8cd50036 0x1fcc4a5401b8526 0x1ca42a487209027 0x48e70681229297)) (q (w 0x46c29e49b98fe6 0x29b46564a378526 0x156c5fb4a9b909e 0x1aac27583a315cb) (w 0x316416d86a50d4e 0x26e47068a3715a6 0x316251bc4430156 0x1c8c1d184eb15ca))))) (q (q (q (q (w 0x1c6438e87250e52 0x383422189b9146e 0x28de00d84431766 0x3d4572cd4910f5) (w 0x38343a78e431072 0x13ac5284b078fe6 0x16742aa8aa294a3 0x38346dd84eb15a6)) (q (w 0x15561498b070236 0xd542aa86790d55 0x1e122aac293160e 0x3d42a4887b1a92) (w 0x2a6c2aa87710f26 0xa4c22189b9160e 0x1fcc51b801b1c1a 0x3d457287628aab))) (q (q (w 0x1d7c6788a790a92 0x15543a687670ed6 0xa4c08d82e1146e 0x15563f9801b1c1a) (w 0x15243b78cbf08fd 0x3834149811b0c82 0x1ca416d86aa88ff 0x10ec23f89b98eee)) (q (w 0x11fe2aa801b0156 0x48e3f9801b0245 0x12c60af81890961 0x1dbc07a887b194a) (w 0x28de3f9829305c2 0x57c0c489690c95 0x1ddc07a887b194a 0x1fd408f8a370a92)))) (q (q (q (w 0x10ec09187f11c86 0xb84055847f08ae 0x155400d8e0d0526 0x23b4513447f8fe6) (w 0xafc32085490ec6 0x3834149811b0886 0x2ac21d48ed8ed6 0x1d8c2a48122944f)) (q (w 0x155423f876b144e 0x1c9452887228247 0x36ea23fc2bf0e32 0x24e435245558b9e) (w 0x14f42aa878f0e46 0x110c21d847f15a6 0x6c149811b0156 0x1d4c2a886e888ff))) (q (q (w 0x1e142a886f28a7b 0x289e0598a3a8aab 0x28de38c82db0d35 0xa1c2694a3b8e9e) (w 0xa4c08d893489a7 0x2946091891f0886 0xf7634a844307b9 0x79419d86070819)) (q (w 0x137443d85211862 0x39344f08acb09c6 0xfb422a837b06de 0x3354149811b0156) (w 0xf7448f87f30e3a 0x1a5439085510dc6 0x11fc51d8a51057e 0xf7609180ab1392))))))) (q (q (q (q (q (q (w 0x11fe2dd85bf0e49 0x14b21eec01b07ba 0x2b5a51dc56f0936 0x316c3534a5182da) (w 0x6246f88ad29537 0xf72572c7f302be 0x18ea583c1231a4e 0x2d563a78757136a)) (q (w 0x1a9c5d9cad70d3d 0x1e1c2a886f497ef 0x179407a86909823 0x1fcc351869f06d2) (w 0xa2c4908c5298b7 0x992572cae51243 0x16cc065853d0502 0x1fcc170815f1b86))) (q (q (w 0x1892635c69b1242 0x1fcc0a085b31876 0x15443184d499242 0x12c44b486411acf) (w 0x6240af811f05c2 0x352449081411876 0x2b9426e852118d6 0x2734191837b06de)) (q (w 0x2c1c22b8cd5123e 0x46c17080ab0886 0x48c1ee801b0526 0x12c62de8dd687bb) (w 0x247a1eec01b07ba 0x110c38d82bf126a 0x16ec09182930236 0x24d600d83dd0ece)))) (q (q (q (w 0x16ec22187f31569 0x27363b3874d0746 0x248255aca510cbd 0xf7449a875f139a) (w 0x1bea091c01b0246 0x5cc23843dd92ae 0x17243bc86ad0746 0x6c3cd84430e56)) (q (w 0x24d63f981230eba 0x27360af81891b09 0x16cc2a489210f41 0x10ec3c687f3139a) (w 0x1ab45de811f0ce6 0x1db449a84570ef2 0x110c00d81230eba 0xa4c08d82e10156))) (q (q (w 0x48e2a488c28037 0x16ca327c1650c9d 0x316456946739072 0x24d662587729187) (w 0x1fba091c1230edd 0x20a4170812319d2 0x1d32091c9b90fe6 0x11ba4dcc74f146e)) (q (w 0x4d443349cd9312 0x286c34d4a378fe6 0x104c2218ae58cba 0x3042583c7f30b7a) (w 0x30ee3f985bd13f2 0x1d9a50dca1b0d39 0x17da625c74d0746 0x17de3f9876f05c2))))) (q (q (q (q (w 0x31660c486d30c7d 0x3122635c53d0b65 0x1fcc5724ce98aa2 0x199c0b686a695cb) (w 0x35263f9846f19e2 0x110c4dc88791185 0x45c183fb0826 0x25f41858cd5085e)) (q (w 0xf9c61c83f50156 0xa2465b48798036 0x1c6a4dcc1871187 0x10ec525812311da) (w 0x10bc00089b910f2 0x115c20982930236 0x30e422a8cd50156 0x14b2091c01b07ce))) (q (q (w 0x29bc284830b0ad2 0x21e6583874e885f 0x1e3a476cdbb0f1d 0x1fcc56989f91842) (w 0x197c50d875e95a7 0x21e456987f30886 0xf9c22a837b085e 0x110c20983f50f52)) (q (w 0x6c61c81230852 0x1ea421784b10156 0x11541bd80ab07ea 0x48c00d83e71872) (w 0x99463f8d14885f 0x1bb4408826d0963 0x1a7c15f816b166a 0x20a44e6871d0cc2)))) (q (q (q (w 0x10a41fe84130886 0x10bc26e843b0246 0xdec66a80ab1652 0x6c1f38c3908aa) (w 0x322c43d48798fe6 0x144424a820b0446 0x12563f9829305c2 0x17da258c2810961)) (q (w 0x1d8a2fbc7730b76 0x30ec6a448dd91ba 0x12c42fb85bd15ca 0x138c0e98879092a) (w 0x10a4217843b09ba 0x1ea4594837b0246 0xff422b8cd508aa 0xb8405584431872))) (q (q (w 0xf9c20982930236 0x34bc2d941238036 0x125609186d8885f 0x125421489d90cd9) (w 0x104c221872b1052 0x1fcc00d81230ef2 0x1b662a886fa8bef 0x27242a884b10df5)) (q (w 0x144455248798f1a 0x1ab40b68879177a 0x10ec2db83fd09ba 0x1254214866d0536) (w 0x1154594837b0bee 0x1db422b8cd50ef2 0x2ac00d83e70246 0x48e0eb89ee8037)))))) (q (q (q (q (q (w 0x1e1214dc7f30879 0x363c43d443d951a 0x1fa224ac7f30526 0x30a423745118662) (w 0x19fa2fbc7f30ebe 0x2b5c4334115822a 0x1fcc5c747859742 0x19fc0b2869e90f3)) (q (w 0x2b5a0b2c68f0e3a 0x2ec2347c7671aea 0x1fcc0ab49c9955e 0x30406d810482af) (w 0x25763f9895c93b3 0x1a9a50dc0cb02ad 0x24ba546c69b0746 0xb8425e492f8b1a))) (q (q (w 0x4543a744bd823e 0x14f208ac7710ebe 0x1bb2552cc1115ae 0x28ec2064aaf8aa2) (w 0x2b4e608895c9477 0x33c2583c1d7164d 0x35145e24b8f94f2 0x455a4c2182be)) (q (w 0x30ee0c48d44956b 0x1a1240cc8190e31 0x2064678872502f6 0x14b20bdc7f308de) (w 0xc2c2aa853d1542 0xc6400d48198fe6 0x2a862a289768037 0x19ba645c7f31089)))) (q (q (q (w 0x584327865102ea 0x1c5452c870e82c3 0x21120bac7030e1a 0x1e940fc464f90ee) (w 0xb645a8484597ba 0x351631b8c4896a3 0x35b63ca8e330df5 0x36163b685bf0e35)) (q (w 0x19e3d280670c69 0x23a25f3c07117cd 0x23a43714da180e2 0x36ee6a08bfd0e42) (w 0x199c353880d0de9 0x25926dfc7f31a82 0x317a4b2ce530976 0x2b045434a439486))) (q (q (w 0x375e06f8abc950f 0x2b52648c7f31921 0x25964b28df18456 0x291a4c7c7f3131d) (w 0x1d3c6fec77110ce 0x38563f986729c1b 0x32b2719c4d10c55 0x38d64c7880106aa)) (q (w 0x38d4325819b0c61 0x39447068e151c66 0x1fcc699419b8fce 0x2d1c0f08c189a67) (w 0x30c41358acd01c6 0x9da706c237036a 0x6dc5af42778fe6 0xa8462b800e96bf))))) (q (q (q (q (w 0x315e0d58b851962 0x1fcc414819b085d 0x5663f981588337 0x10be38c84d10c69) (w 0x19ca268c7fb149d 0x91a71ac7f3111e 0x39449642478fe6 0x3842726c1b91c97)) (q (w 0x393e5a284f1009a 0x1bf438381730d25 0xc2c05588709caf 0x21dc71a487192ca) (w 0x1dbc72a86ec92cb 0xcf434f4e358ee2 0xfba19ec76f0dda 0xfe45034e558326))) (q (q (w 0x1c6c16c8956940f 0x325c18549578fe6 0x1ba4406865c9cb3 0x1dba72dc7f30d36) (w 0xbdc52c4aaf955e 0x1c543878813078e 0xbde22187030e1a 0x39763f388771c29)) (q (w 0x2a1c72fc1250909 0x1fdc0cd4e619582 0x7245af419b8fce 0x315a731c1b718c2) (w 0x398c7308a39043a 0x110c17b8e0d0336 0x2ab6556897c8337 0x66e2db819b127a)))) (q (q (q (w 0x312262bca231741 0x37f44c48ad71742 0x443b863712ca 0x100c4964877911e) (w 0x21dc51c845b035e 0xbdc0cd84431872 0x6c22b863710e2 0x1e14624419b8156)) (q (w 0x1e161d1878e85ef 0x77430a821719d5 0x173c1d182c712b2 0x1bf4387870706aa) (w 0x1c0c38687090e2a 0x1dca10bc48d0d62 0x21de3bc877114b2 0x259614780330219))) (q (q (w 0x37f619c81b71b9d 0x101c0f080bd0909 0x15dc25285211832 0x5140d584bf123e) (w 0x37f66fe8e610276 0x1d743aa83b90999 0x2c2e5858dfc8773 0xfec6fec1ab1b9d)) (q (w 0x144c10b85b71616 0x6dc25342178886 0x38445434b0b8672 0x85c64f4ac19582) (w 0x115c0cd88710036 0x74c1dc42178156 0x6045e343b98566 0x1c643ab86e90cba)))))))) (q (q (q (q (q (q (q (w 0x11bc43b4e0d8e9e 0x121409383ef02be 0x1fcc20984751052 0x397e0938e5e9c23) (w 0xe341c583550f09 0x2a6c4f5438d8fe6 0x1e3c52886648f0b 0x1fcc22189bc9537)) (q (w 0x28ec7088e0c937b 0x39c29585210086 0x2dec15882b3090a 0x373a51dce4f1cbe) (w 0x373e19c840d0046 0x5d46e7852b1bd9 0xe426e7c01b08ea 0x21da1c8c4631536))) (q (q (w 0x373c2098e0d139a 0x40548a3b1c9a 0x5d44148c39111e 0x115c0cd821708ea) (w 0x110c00d88710156 0x20a46e044638fe6 0x290c0048a4e9477 0x2f7467b4a4398be)) (q (w 0x2c9c6a187230f4a 0xad41ba81d30092 0xf84295848508aa 0x5d40558a4307a6) (w 0x11d43dd80a90036 0x125c2174a438fe6 0x1e943fb842f97ba 0x15d408685210066)))) (q (q (q (w 0x1eec0548a43051e 0x21dc25f88290156 0x18dc00d81751476 0x125e3f9844308ea) (w 0x8dc14281af04c5 0x26243d2842e9487 0x21dc52782b5117a 0x383429081c50396)) (q (w 0x125c000891f0aee 0x2a425f88290156 0x11d40ba8a430f76 0x10be3f984430036) (w 0x383443b87f31399 0x20a421784130852 0x5140a3813b056e 0x290c3dd80a90282))) (q (q (w 0x115c23a817508c6 0x66c221801b10e2 0x6c20a3c7f3042e 0x66c25f81470672) (w 0x21ec1088b7e828f 0x1c5437e870f0e0e 0x5d63f987030e1a 0x6c60938125112d)) (q (w 0xee40ee8a610c29 0x1d4424685130362 0x173c6eb875d0d6a 0x1d5438c875d1c1a) (w 0x393a0d8c6cd0eae 0x6c60d883b99c9a 0x110c0d882b71475 0x10be291891e8363))))) (q (q (q (q (w 0xac44f8846398be 0x125e0ba882316f6 0xf1c4de842f0561 0xee40ba849713ae) (w 0x1fcc23843b982ea 0x19142e7864c885f 0x1246c98d430c8e 0x2594042447183a6)) (q (w 0x2415a805308c6 0x350c238806688c7 0x134423181d30092 0xadc3f987bb0152) (w 0x12fc25140679606 0x19c0018339173a 0xee409d81450282 0x5d41be83750362))) (q (q (w 0x208c26840678886 0x19e51680668363 0x1bb434f8be70cc1 0x199a1dcc7f30e3a) (w 0x1fcc37a86a717c6 0x57c23783b888c7 0x6c4411800907de 0x104c3dd80a91c1a)) (q (w 0x20a43f984291c9e 0x19840b583b888df 0x27341dcc71d0d3e 0x1fcc2098e0d08e3) (w 0x11bc72687bb0152 0x10a41be88290886 0x11c4054437d8fe6 0x10a420988290f76)))) (q (q (q (w 0x11be3f986371476 0x11bc11b8a071285 0x5d4033837d056e 0x85c0a3893d08aa) (w 0x6c05584430336 0x21c46d2863708ae 0x6dc6ad84a480cf 0x11320a3cac10672)) (q (w 0x1d942758147056e 0x27ac36741478ece 0x1d9c275875f028e 0x1db4382871b0eca) (w 0x2ac22180670e9a 0x19e43884570036 0x21ec3708a131c75 0x21d4381870d0e26))) (q (q (w 0xb3449541478fe6 0x20cc01c819682eb 0x2c2c30a83d30bda 0x7740f8893d12fa) (w 0x173c4ac84cf08ea 0x1c54387835509d6 0x144c22187030e1a 0x264a0cbc1f3091a)) (q (w 0xce40db84a50436 0x65e0cb82cd1582 0x1c1c43d80f5028d 0x19ca0a3c7f310ea) (w 0xbda0cdc7f310ea 0x110c0cd817502be 0xb34727885d10ea 0x18dc4388197028e)))))) (q (q (q (q (q (w 0x115c03380ab0036 0x7760f682b28337 0x66c001892b026e 0x2ac0cb8147059a) (w 0x21c431b84570036 0x74c4c3414780ce 0x2c2c23a84cd0436 0x2e3a0cbc2cd1582)) (q (w 0x65c36780f5186e 0x1d943b384eb0ebe 0x51c3a6876d0e0a 0x115c00d80ab10ea) (w 0x1fcc03388710c6e 0x30ec4c78632828f 0xd542e782b70d26 0x1c0c5c985ee832f))) (q (q (w 0x1c1c1aa819705ba 0x1c0c38687150e1e 0x66e1668d22832f 0x251a0f6cb550eb9) (w 0x10ba10bc7730f46 0x7b410b8c1f177a 0x10c1f7815f0312 0x6c41598b7b03a6)) (q (w 0x350460182cd1046 0x6246ce41b185ba 0x1a6c32e816d03da 0x7b660182cd0e9e) (w 0x62415981d3042d 0x56210bc2cd026e 0x85c6ce42f7821e 0x77210bcd41059a)))) (q (q (q (w 0x7b410b8391021e 0xb3422181b10006 0x6c60cd82dd1806 0x1a720cbc443032e) (w 0x1d7c601865f14a2 0x1d34382876703bb 0x110c0338147032e 0x21c422b801b0156)) (q (w 0x1c34409871480cf 0x1ba20a3c4430e06 0x32342d941979b2a 0x6c0a38aa10fe2) (w 0xf1c43888750c6e 0xc2c055893d12fa 0x1d7a0a3c7f300ce 0x1dac3b184ab1546))) (q (q (w 0x1d343b687650ece 0x51e0338871028e 0x1bf40f6c9390d25 0x1c1c38787030886) (w 0x15444108a46842f 0x32921bec5bb0dc2 0x3d443d8d230282 0x16ec383821706fa)) (q (w 0x1c3438a870f0e16 0x65a0a0c7f30e06 0x2fd439541978a7a 0x784007421788fe) (w 0x85c0cb871886fb 0x18dc40c41978fe6 0x312460884eb13c6 0xe463f382170c6e))))) (q (q (q (q (w 0x11363b885551a91 0x1bec237c55119e1 0xe443c6879b0ef2 0x18dc2098429089a) (w 0x20021c8c7e7042e 0x38d44a88a490aaa 0xe444f08d6d078e 0x65c10b8cd50fce)) (q (w 0x21c403381470156 0x30421c8c4430c6e 0x11c63f38a47118e 0x1dc42aa88010d49) (w 0x1e32238c7e708e2 0x1fcc3f3821707ba 0x247c29c847087bb 0x14b46ac8c1088e3))) (q (q (w 0x10a41fa844d1892 0x1f9c1ee84710826 0xc2c0cb82170722 0x21c403381470156) (w 0xad20cbc4430c6e 0x30c4727813b06fa 0x100c49d4217846e 0x65c4a1896d06fb)) (q (w 0x115c43881470282 0x6c4033830b0036 0x21c422b801b0282 0x5060a380ab00ce) (w 0x65e627846f0dd5 0x1d7c0cb8c85042d 0x2ac31b84570336 0x1d8c43887670e9a)))) (q (q (q (w 0x51c00d81410e0a 0x1d7a033c0670616 0x13ac3a6871b13d6 0x19c36781dd0eda) (w 0x1d3438287650ece 0x110c43881470282 0x2ae2033c4570036 0x19c055843b1c6e)) (q (w 0x1c5438985b90236 0x207a0a0c7f30036 0x1c1c1f083ed07ce 0x12d422a8cd50876) (w 0x16e405581410446 0x19c00d87150e26 0x1a4c17c8800828f 0x3a0cbc7070e2a))) (q (q (w 0x202c13684e51b52 0x5b427488cd0ace 0x346c32b8e41147e 0x12ac0cb86931372) (w 0x1c1c3858e370746 0x51c38781410876 0x1c0c03384570156 0x1fcc00d87130236)) (q (w 0x10ec71b85b28283 0x1c4c2dc80ab00ce 0x1f9408d801b0e2a 0x16ca0a3c7f30282) (w 0x1c1c71b80f51426 0x50443d81470876 0x1c5408d87130b72 0x1fcc033801b0156))))))) (q (q (q (q (q (q (w 0xdec1b7885e8283 0x1cc729850e828f 0x8140d4800f0386 0x193a0cbc21f0406) (w 0x1ab20cdc7f30fce 0x6c639587791272 0x66c436857f0dfe 0x86c16689868337)) (q (w 0x278411d81970336 0xfb41f3845b0a62 0x10ec0a3845507c2 0x2ac22181e319aa) (w 0x66e0a0806708ae 0x7761f083e713c1 0x1ab210bcb831915 0x1bec0d0875d167e))) (q (q (w 0x74c10b857f0f1a 0x11541bd836f09c6 0x1eec0548cd503ba 0x2ac033843b0336) (w 0x2cbc47c42f98fe6 0x1cac37d86ad0cda 0x14c41178c8b0afe 0x292c22a83e107da)) (q (w 0x66c3dd82f90002 0x19c21d87f11706 0x135448a42f98156 0x4dc0c482b31ca6) (w 0x292c22a893d1256 0x50422b82f9059a 0x1a4209bc0ab00ce 0x1ba437a86ed1272)))) (q (q (q (w 0x1fc45c1812085f3 0x2e0c2d941218fe6 0x6c43ae43918fe2 0x110c090857f0dfe) (w 0x4dc05580670876 0x294433641218336 0x15fc37f87790d5a 0x21741c841b190da)) (q (w 0x28d433643918fe6 0x1d743bc86ad14a2 0x110c1c8857f0dfe 0x484033843b026e) (w 0x66c05584570282 0x79c303893a8243 0x2a841bd836f09c6 0x10ec66a81dd08aa))) (q (q (w 0x116a09bc0ab00ce 0x4da0cdc3e107da 0x66c2a2845b06fa 0x4860a08121026f) (w 0x12d4271820b195d 0x1a9a0a0c36f06f6 0xe463c386f51b42 0xf766248b4d0c49)) (q (w 0x36ec1dc8ac315ad 0x2b943a743b98722 0x30446a4877287cf 0x82c5b087a2889b) (w 0xf9c22689f9067a 0xcf63f9885d059a 0x2d4a1f3cbbd1a61 0x1bf438386930aa2))))) (q (q (q (q (w 0x113608d870b0dc2 0x116e22a8ae91351 0x32346354471828e 0xf7223fc7f31052) (w 0x12d4271820b03a6 0x26a422a837b06de 0xf764148c8d08fe 0x125e57487a91711)) (q (w 0x19b41058ac31465 0x12d439587790df6 0x26a41ee84550afe 0x11c400080a9092e) (w 0x30e42268829191a 0x19c09080ab0876 0x11fa1eec7f30036 0x74c0d88c8d0772))) (q (q (w 0x51c27080010152 0xf7422d837b06de 0x48400d8443089a 0x323405580670876) (w 0x25221dcc7f31872 0x1c2c37087070aa2 0x10ec00d87150236 0x1fcc64680ab00ce)) (q (w 0x11366b08a6a87bb 0x247c63f8dd31241 0x2a40d8833d0826 0xdec1b78147124e) (w 0x300c22683e708b6 0x30e464683b907ba 0x10ec09084570886 0x6c63f980ab00ce)))) (q (q (q (w 0x6c409084971105 0xcf40f6870e867b 0x110c38186fd0e0e 0xa1436241ed8036) (w 0x2684033433d896a 0x158466589f68773 0xdbc19e84e1050a 0x7b40cd845506f6)) (q (w 0x2ac033843b0242 0x79430341ed8362 0xdbc26e84e10962 0x3d443d845b06f6) (w 0x1fcc38a87070b7a 0xb3400a83b887bb 0xa0427283dd046e 0x48421d81b103da))) (q (q (w 0x19c22b801b0156 0x1154525868e802b 0x33543a6844303ba 0x1d7c05580670876) (w 0x78c0cb4121802a 0x447c865e832f 0x14c4117823b032e 0x292c22a83e107da)) (q (w 0x35d46bd8a790dd6 0x9c43af81210d3a 0x19c05584430e36 0x1bac00d87050e9a) (w 0x23e2090c0150ed6 0x22dc17e865f04da 0xfb4298822f0452 0x1bac525845507c2)))))) (q (q (q (q (q (w 0x2b5a0cbc2cd14f2 0x2ad416689b91842 0x1d7c4c281970ece 0x2ac22181210d3a) (w 0x1c143a6806708ae 0x166a090c0150036 0x8446ba89eb0b32 0x5043b341978e36)) (q (w 0x1b3c0d08957032e 0x1d8c22d8705028e 0x3614627843b0ebe 0x1db43a680670156) (w 0x48400a86eb0036 0x294422687668157 0x300c34e865f0ebe 0x115c22181210156))) (q (q (w 0x6c00a87050e9a 0x2b5c19e87668157 0x110c09b84d3136e 0x11543a6875f046e) (w 0x6c38280ab0336 0x16f407a4121802a 0x11540a386cf0242 0x1c14055819b0ebe)) (q (w 0x6c03380150eda 0x1fcc40640158fe6 0x19e3f98aba8037 0x34e2055c3a315f9) (w 0x37d43af412181a2 0x5065478776826f 0x51e37681730d21 0x65e33285890cbd)))) (q (q (q (w 0x66e278804d1689 0x1e7200ac3190029 0x1be20d0c54b0a9e 0x6c60d086f70a8e) (w 0x9ac61880e3001d 0x56e3f9815a83bb 0x5720f6c7f308e5 0x1fcc3f1415d8fe6)) (q (w 0xc663f9844084e3 0xe2a19ec7f30711 0x1fcc3e143898fe6 0xee63f989708717) (w 0x33ba1eec7f308b1 0x1fcc4b543ed8fe6 0x11063f98a848877 0x33ea16ac7f305a9))) (q (q (w 0x1fcc054444d8fe6 0x115e3f98b148153 0x35da0d1c7f30345 0x1fcc56744598fe6) (w 0x11c63f9850088b7 0x2312239c7f31ad1 0x1fcc4c8447f8fe6 0x128e3f98d8a892f)) (q (w 0x2b2a0efc7f303bd 0x1fcc4a944ab8fe6 0x12d63f987c88963 0x4fa07ac7f301e9) (w 0x1fcc5f2413f8fe6 0x13463f98dcc899f 0x2da09ac7f30269 0x1fcc52a40b78fe6))))) (q (q (q (q (w 0xe3e3f9838e89e3 0x1a02280c7f30ab1 0x1fcc18b45598fe6 0x69c60c8268862f) (w 0x16260e48cb08acf 0x1e7a2ccc1a71602 0x13144ce45b38b7a 0x13141458b230bdb)) (q (w 0x193e065815a8c2b 0x1a743528df70d25 0x11c431446738d36 0x2cca339c6730d03) (w 0x56a347c157101e 0x2ba448d46cd80c6 0x20dc23483b100ea 0x13cc0d046cf9216))) (q (q (w 0x2d623ddc24905de 0xd8c2db47c3803a 0x8c1cc84a706da 0xccc2348a97003a) (w 0xd8e001824905de 0x26023e4c0d10715 0x1f961ae87e38906 0x246c57483570fc5)) (q (w 0x1f9419984690e86 0xbbc19981a106c6 0x39c4b743638492 0x1f8e210842907aa) (w 0x1f8c20780cb08fd 0xa6432487bb0e4e 0x245b580750db6 0x242c19984690006)))) (q (q (q (w 0x68412482ef06c6 0x11a46dc891a8f77 0x1e5c13886488fc7 0x1dd44fd86690762) (w 0x104c210842915d2 0xccc23481a10e86 0x9241778363106e 0x1fce0cf889e8fcb)) (q (w 0x242c3f287bb0fc5 0x924177874306c6 0x84412587de86c7 0x9244f882ee8f77) (w 0xe223f2c1a10852 0x302c50246d78dae 0x206602a814a901b 0xe1a40fc4490ed1))) (q (q (w 0x125c3244823864a 0x1d642d78d3890bb 0x19a40b580d106c6 0x135460c48718fca) (w 0x24144fe848310f7 0x320c287837715d2 0x6843a184b7044a 0x16bc14c88710152)) (q (w 0x1802438c24905de 0x7b245bc4170836 0x169417a48c58b4a 0x354c21748c78b5e) (w 0x2cd43cf85a514c2 0x1af40b583a30b4a 0x1f9433487750f2e 0x1dfc3a083630eb2))))))))) (q (q (q (q (q (q (q (q (w 0x1f9433487750836 0x21c43cb83a303da 0x5ac1b187590b4a 0xa643ba87e50cd2) (w 0x16bc0b5885d0492 0xa6406883630eb2 0x21763f286690492 0x682438c6150341)) (q (w 0x1c9c12482ef1a4e 0x5b44cd41a190ba 0x16940d084130eea 0x1f9433483630eb2) (w 0x217439388710f2e 0x10ba0d0c2490532 0x31bc0544299903e 0x56a177c26d0416))) (q (q (w 0xbbc178436380c2 0xe2a177c2f316a2 0xf8c1ea47e580c2 0x27fc42c848290bb) (w 0xe62438cbb1038a 0x1b5c0ad48cd80ea 0x7d444446d78b5e 0x1c4437875883eb)) (q (w 0x38c1e7486f80c2 0x3d41088726879f 0x1dd40d086f70b4a 0x4c05180d691f3) (w 0x35e0ad81fb02b2 0xcac19183e51bc5 0x18c03886490eb2 0x176c18a836701ae)))) (q (q (q (w 0x102c207860b0c1e 0x3a40708001083e 0x16bc3a0877f0e86 0x1c9c0b981f30826) (w 0x68437b85a501ea 0x35e2a987750d52 0xc5623480e50d85 0x11a42058c0b123d)) (q (w 0x107e35480710eb2 0xea428284f50f3d 0x1da21d4c7750b4a 0xea442585cd0232) (w 0x1dfc20f80cb02ae 0x5cc2d786bd0e82 0x1dd42d280f50e4e 0x1bdc354806900da))) (q (q (w 0x3ac17a43a98342 0x35c33483a902b6 0x1c9c0b984130b5e 0x68437b85a501ea) (w 0x38e206bc7750d52 0x19a43ac80e10002 0x1e74280841d0746 0x16a42d780d70fba)) (q (w 0x3d439381f30826 0x1dd40d086f70b4a 0x16bc703879c81af 0x169407a872702e6) (w 0xea635481a10dee 0x1c41c4441f8eea 0x1e5c441841e89eb 0x104c0d086f701ae))))) (q (q (q (q (w 0x107e065838a81af 0xa042edcc7704d1 0x86c63b8c708c17 0x169407a80a90e86) (w 0x1bdc14085af0eea 0x1f72307c7270342 0x2a43a1860f04fe 0x1bdc2d2872701ea)) (q (w 0x183e2d787750342 0x1b0e35485af0c9d 0x21a643484690815 0x1ef2493c0e30bfd) (w 0x340c2ff49398746 0x68437b80e501c6 0x6842ed86f6927b 0x784120493d927a))) (q (q (w 0x1f400482630412 0x9060d086f7034e 0x904493c0e5124d 0x15da120c1a10dee) (w 0xe8c49c8413173e 0x1aa449e820b0b4a 0x9043ac87750c1e 0x192403286c29273)) (q (w 0x1d6449c8797044a 0x1aa40b9893d0482 0x1bdc65c87750c1e 0x3342ea42418342) (w 0x1bdc14282408d87 0x7146c842418342 0x1aa44c4838a9273 0x1dd45d880cb01c2)))) (q (q (q (w 0x221c030860f05d2 0x68437b82410fba 0x1f740da8203038a 0x24f60d086f70482) (w 0x21c438888110f3d 0x6d4134826d0b4a 0x68437b82410fba 0x5cc35447118c1e)) (q (w 0x183c3ba87111023 0x78449c8cb08e23 0x6d449e8711124e 0x68437b82410fba) (w 0x131414284d88483 0x7b420d80d68e23 0x1e5c19188f907ae 0xe740f643d78762))) (q (q (w 0x183c4088774927b 0xedc1da83d6928f 0x1dd42d28743073a 0x1bdc0708669128e) (w 0x1b6c03887590342 0x35a1dac6a90482 0x1b6c3ba841b082e 0x123c26640d78482)) (q (w 0x16a42d281d509de 0x1d045ab876883ab 0x9d40ce43d78d7a 0x1af43bf83d70fbe) (w 0x90436d806d0c1e 0x68437b80e10cd2 0x7540ab89470d52 0x251c06585af11f2)))))) (q (q (q (q (q (w 0x11a41da84ff0f22 0x1d640d086f7124e 0x1aa412086db00e2 0x7546ee879683ab) (w 0x1c43ac87890fba 0x21bc35482410db6 0x1c43ac8469076a 0x56c35482410db6)) (q (w 0x1aa44a380cb0b5e 0x754366864883ab 0x16bc06589470d52 0x271a0eac2410db6) (w 0x17cc066827b15c6 0x1dfc2e885df0b9a 0x7540d086bd0e82 0x16bc0f88854876b))) (q (q (w 0x90436d81a10dee 0xf42ea41f183aa 0x7ec0fc80a30026 0x4e0388d3902b2) (w 0x2ac43cf881f0ee9 0x2ac201ec7750b4a 0x2ba42bb40a38b4a 0x1bdc44187dc87af)) (q (w 0x123e01e84130342 0x4205880d0751 0x1b6c3ba80d70cd2 0xea620981d50482) (w 0x6bc25d82831381 0x1e7420e8669099b 0x83c324877512b6 0x82c30782410db6)))) (q (q (q (w 0x1bdc247803d0752 0x436b43a98342 0x1c420980d70cd2 0x123e35482410db6) (w 0xea41ce82990f3d 0x38e214cc7750b4a 0x14040f643a988d2 0x13be2d485af0b4a)) (q (w 0x23e43ba83a3091d 0x90436d82990f2e 0xea43ac448f807a 0x75401e8413091e) (w 0xa1c06b8668807b 0x68437b8413143e 0xa643cb88f903aa 0xf43ee82410db6))) (q (q (w 0x1bdc6ab8a1e891f 0x90436d860f0342 0x1f7414c879703aa 0x2fc07644ff807a) (w 0x23141d586010056 0x175c0ce83b50bb2 0x9a40cf81f10076 0xbd4179826d04ea)) (q (w 0x169435e87410efe 0x183c0d086f70b5e 0x1a4036836703aa 0x23e4247866904e2) (w 0x90436d82990f2e 0x1d0c27f8ae90eea 0x1aa401e80610fba 0x9b43f982688057))))) (q (q (q (q (w 0x1e5c47c86a905ea 0x90436d81d50532 0x16bc0d086f70c1e 0x1bdc451802b0b4a) (w 0xf43ee81d50342 0x169406b81ec8057 0x1d641d186db11f2 0x19a43cb87750056)) (q (w 0xa6401e87dd1146 0x68437b824103aa 0xae3ba860f1022 0xee113828905f5) (w 0xf60a587a90219 0x57205fcb831891 0x371c62440d780e2 0x68603a829681db))) (q (q (w 0x16c0a580ff0141 0x7c616c84b083ab 0xd82120c07108cd 0xf74392427186da) (w 0x1ca431a841d1512 0x19644c4859900e6 0x741fe80e1105e 0x2d2444785670412)) (q (w 0xb8437e87e7188a 0x1dc6098634852f 0x3941348a8100c2 0x78c0f0800f0e46) (w 0x1c5c6228b49052e 0x1f9c44782e10dfa 0x3a14bc4690e32 0xa5c38d429980fa)))) (q (q (q (w 0x5a432c42978e3a 0xd865ba839a82d3 0x24ca1b3c3a70711 0x82c42f863509d2) (w 0x1f6442c804b00e6 0x36d438c81a70b4e 0x1bf40f08ac70e4a 0xeae3f3888f05c2)) (q (w 0xe9c1dacc0f0679 0xe9a233c635074f 0x1a5410e863500ca 0x2b1c3928db50e32) (w 0x1f9c17086fd03c2 0x1cc23343a7911e 0x1c8c1d3820100c2 0x2b1c38c87250756))) (q (q (w 0x39441781e11b6a 0x1bf40d38ccb04d2 0xe9e3f3888f05c2 0xeae3f38c4504d5) (w 0xe9c1d582591501 0x3c5ac888f0fce 0x1c5c1d58237046a 0xa5c3f382e10dfa)) (q (w 0x1bf443883de84b3 0xc14b87e705c2 0x964447807d0012 0x7843f380471262) (w 0x223c17086fd04b2 0x1bf412c81e1183a 0x9661d3888f05c2 0x77214bcb87074d))))))) (q (q (q (q (q (q (w 0x1bf438b829703c2 0x96c12e888f05c2 0x9661d387e704b2 0x99214bc5931671) (w 0x6d425343a7850a 0xf7e1ce81a28757 0x15ca233c4ab0e39 0x1614624448f9346)) (q (w 0x13145f9850e894f 0x10ae21585968963 0xe1a18cc3550631 0x315434f44ff873a) (w 0x127a280c63f0ee2 0xb5c325449f896e 0x159e59788de85af 0xcf22c2c8bb0dc5))) (q (q (w 0x9bc129459780ca 0x26240b5871c84df 0x174669f82588b33 0x31222ecc06302b1) (w 0x160c62446019052 0x1d1434787048b07 0x13741b680868c1f 0x19a616c8c488c93)) (q (w 0x1a3e17085871891 0x361a354ca650f19 0x16ec3ae46bd850a 0x16ec62446d78eae) (w 0x20a42e88c488b77 0x1d0613e8d108db7 0x229c0d38cb10105 0x1d161668c3a8e87)))) (q (q (q (w 0x263a3acc06102b1 0x12ec287476986aa 0x1e26060814a8eff 0x1a6c34f8a770d4d) (w 0x92c46347918cde 0x15f62be85ba8497 0xece0d583b31709 0x372a2ddc4e913a5)) (q (w 0x323c28741b7836e 0xac452682ae8f2f 0xb8463486e0855f 0x1e7e17486008f3b) (w 0x1a9a3f3c3550679 0x1d14000481182b2 0x191c34286670e4a 0x5c40b3816d02e6))) (q (q (w 0x5ac0ad46478ee6 0x2c0c1ff8dfc8e8b 0x1d9c08f870e903f 0x21be2a7864090ab) (w 0xc0a438c5a9117d 0x2e12451c2811a0a 0xf9c62448a7843e 0x23162a6802a917f)) (q (w 0x2c72463c2e50031 0x61464048df8162 0x8140de87d891f3 0x13041a8492783c6) (w 0x42404581068983 0x9c602582708117 0x24ce64788e70109 0xadc10c8d3f05e5))))) (q (q (q (q (w 0x251e173815a85e7 0xbf44a4c17905ba 0x32c4518cdb02be 0x8dc152825b00c2) (w 0x348c1508202854b 0xa9612f82a50436 0x31224a8c15b0be9 0x56c3518953918a)) (q (w 0x2b7c6f285d11052 0x97c06582370902 0xa9403987f700c2 0x17442c1481f903e) (w 0x2fbc39b45839052 0xa942e8895112af 0x18411a800f0196 0x160e2c1862092a3))) (q (q (w 0x11a40b68bf1112d 0x224c41880011252 0x188611a85f50196 0x188462688a50b05) (w 0x16d444885fd118a 0x8dc2ff848504be 0x254411a800f061e 0x17fe2de874a8b07)) (q (w 0x3122310c83101ea 0x224c3108829108e 0x822310c235001e 0x97c31085b70556) (w 0x1a1a2c1c58312a2 0x371c2c188c51122 0x8d4007823704be 0x1744422458381ca)))) (q (q (q (w 0x16d445886488c43 0x1dbc0b686628d0f 0x166434f48458d46 0x22464c488478cc2) (w 0x224e0af8bc5135a 0x802452c21119d5 0x18fa100c21b0a2a 0x338228ac69f0d9a)) (q (w 0x13141e448b186e6 0x150a4a8c23704b6 0x3d2235cdd508d6 0x37bc36d454387ce) (w 0x97c10449599b8e 0x160c40f858303c2 0x223c4a882dc8413 0x10d240fc2090152))) (q (q (w 0x1540a480c501e6 0x224c0b287f7024e 0x96c2c1815f05fe 0x2b5c0ac869e886b) (w 0x1c45fb48119022 0x1a5a408cd411022 0x1d3a247c3e7091e 0x15cc209848f1562)) (q (w 0x32c2218dd5091f 0xf9c12d8435103e 0xfac063469792a2 0x5440a7857301fa) (w 0x102207ec23508d6 0xacc2b983e30b6a 0x1640218ae90646 0x1a5c005812701fa)))))) (q (q (q (q (q (w 0xc26484bf0676 0x96c11b83c90b06 0x302c58d840881fb 0xf9c2da88af091e) (w 0x74c45e862088d7 0xacc0878810891f 0x63c4578959091e 0x3f423585b70002)) (q (w 0x13240e7833b05fa 0xc06584bf0392 0x10d440f81f30b06 0x8dc12d83c912a2) (w 0x1e6c108872a81fb 0x21ac42e8572886b 0x123e1ad84e288d7 0x1a5e3538bb30d35))) (q (q (w 0x1dcc34288f10ecd 0x1a145f48e0a8d0b 0x350406581650d2e 0x3f445783e7056e) (w 0x2522342c951103e 0x5e43a7815f00e2 0x32c34285431146 0x254440f81f301fa)) (q (w 0x1a1664c86968a87 0x37bc0f846978d3e 0x1d5a0f8cad70e32 0x11240f8481197e2) (w 0x34e43ae874d0e9e 0x371c6a086971022 0x7c4533889283e3 0x150c16683c9097e)))) (q (q (q (w 0x7cc07e82a30196 0x8dc12d8951103e 0x7c664c869e81fb 0x5943fb81271031) (w 0x72404b454382be 0x5943fb8055039e 0x347c3b9481182be 0x1e14356481f983e)) (q (w 0x1a9c34d869f0d2a 0x57c04b87f68f0b 0x2314217876e90bb 0x1fdc03a8810911f) (w 0x160c12d82370792 0x20460af88a301fa 0x1de43b78b9112a5 0xf9c16e80f51a82))) (q (q (w 0xa94100895109e6 0x80612d823704be 0x2f04485835d0905 0x224e4a9876e854b) (w 0x1dbc3e28449111d 0x20a4462878d0ec6 0x97c03a8c491782 0x174441488110b06)) (q (w 0x8dc6f284830402 0x20464a880fd1342 0x1c843c682111591 0x20a44628dd917c2) (w 0xf2425488291892 0x8042e880a904b6 0x8244d082371bca 0x97c40882a512a2))))) (q (q (q (q (w 0x11a411b80fd0b06 0x79c47b40fd81fa 0x82641484668403 0x3f411b82850bb5) (w 0xb7404680a888cf 0x9a4031864e8b07 0x6f431f8d410d3e 0xbf45c180f5044e)) (q (w 0xb7217fc2ff02be 0xbfe47e82ff0e82 0x8dc2edc0f519a5 0x204616682b71706) (w 0x19c436e8a9111c9 0x204405486df0da2 0x2b1c16682b7046e 0x86c06146718542))) (q (q (w 0x30c2ed82dc8187 0xadc15082cd0ce2 0x9f45c1823705fe 0xff458040c388ce) (w 0x30c5e182650386 0xa9c3af42ff8502 0x1ddc3bc876f0a92 0x6bc2c18d4101ea)) (q (w 0x98c17f81a71706 0x151c62440c38186 0x30e13e80c285ff 0x52233cb8301e9) (w 0x31c22edc5b516da 0x69c13e8d911a8e 0x7b213ec5b50436 0x21fc6244671983e)))) (q (q (q (w 0x1b7608d8c488da3 0x34d209bc1370e9d 0x57c34f875f0da6 0x10ec33f46df8c7e) (w 0x1c5440287048877 0x366c3a148058e1e 0x1d0410d82d11b52 0x30c13e84690502)) (q (w 0x1a7c03188d084fb 0x3d43b887070c7e 0x55429083e7104e 0x67c0e1857112aa) (w 0x9f452283a704d2 0x1b7a031c2810186 0x3d416887071b36 0x220c0e483e705fa))) (q (q (w 0x9f452283fd1602 0x2f6a36fc0c30502 0x1dcc31f81d30f46 0x3d462d8bfb0e0e) (w 0x29142da83e709f2 0x1c423a0c0c304fa 0x18c3a08cd11086 0x14841688d9b17ba)) (q (w 0x6f42b8815505fa 0xe9c13481c3035e 0x16d423488810dbe 0xa04061827d148a) (w 0xe9e0de8c8680c7 0xa04031892118a6 0x1b7e6c78d3480c7 0x26ca3a0c2c50ef1)))))))) (q (q (q (q (q (q (w 0x3d23a1c63f0f46 0x2f12408c69f10e6 0x1d7a413c15f180a 0x441346df8dbe) (w 0x1b7c408484384fa 0x30c3838a4500c6 0x18c233884304fa 0x119e13e80c3148a)) (q (w 0x45645781150e0d 0x1ba236fc5bd0d59 0xdaa408c6ed1c26 0x231c0ae433f867e) (w 0xdae457842e82bb 0x174404682e705b9 0x9f42db48438032 0x210e0d38842911f))) (q (q (w 0x2f0c451c4670269 0x228a472c5d10b4e 0x228e2e885a701fa 0x210e451884311c9) (w 0x1c0c380821b1929 0xa04421888105c2 0x69c2e885a7026a 0x220413e88431102)) (q (w 0x210e64685d11086 0x16d42c8860b0269 0x17446468843111e 0x174417385830b4e) (w 0x1474723460b8032 0x4d41408d1504ca 0x182c440888f0b6a 0x169c2e88843191a)))) (q (q (q (w 0x34222d3cc490a3b 0x4d41408e47130a 0xc3c1cd460b8436 0xdb41cc4843861a) (w 0xa0453948818736 0x140212fc25f026a 0x163c38387730f46 0x70c16883c90312)) (q (w 0xa0412f830305fa 0x16dc05480f5026a 0x1e8c44f869e84bf 0x10ec38347a38ee6) (w 0x30140af81890d3e 0x1452447c0cb01ea 0x223c065815f01ea 0x7240bf45158152))) (q (q (w 0x2f0c28a83031966 0x5fe09a828104be 0x1d0212fc1bd0605 0x1a7c33f8265045e) (w 0x5fc60281890e0e 0x2a407a81350502 0x67c3b9869f0e86 0x4d4140817f04d2)) (q (w 0x147430580a901ea 0x2e0c09a417f87ce 0x18544c28cd0826b 0x119c0bf8229026a) (w 0x145606185b682ff 0xa8c13181c302a9 0x164406181350502 0x55466d8ada82ab))))) (q (q (q (q (w 0x30c09a85150b22 0x9a20aac17f0187 0xa045e180fd81fa 0x239c60089fa82ff) (w 0xccc51483cd0547 0xf4c07184108a2b 0x7c6f4460b8666 0x12141888942803f)) (q (w 0x164446f8741801e 0x223e4f9875a8e87 0x98a366c6cd0c69 0x6b414280fd81fa) (w 0x21f6466887c913f 0x1d7a451c2111835 0x2342e848df9bd6 0x20a2472cc51011b))) (q (q (w 0x16440cd48fd88ce 0x25262c98b628337 0x16624a8c5931899 0x62c01d40e981d2) (w 0x62e2d28a368077 0x1d0a266c22b0999 0x342c5ce419b8336 0x1d0e17088d08b33)) (q (w 0x2b0205bc5c3016d 0xc7428845c38b22 0x1f260b587c88a23 0x278216cc2d91005) (w 0xa2c6de48039a16 0x254e17381f891a3 0x168209fc2e7027d 0x11a448d45a18b7a)))) (q (q (q (w 0xb9617281569237 0x21f205dc0bb10d1 0x1b5c6e048698006 0x21f61738daa8daf) (w 0x118a01bc31f006d 0x1724177446391ca 0x7560c281d485df 0x25ba2e4c5cb1891)) (q (w 0x35042b2426784ce 0x239612c8e088acb 0x5ea28ac4690a29 0x172c2af417b9052) (w 0x172e28e8e5a8abf 0x27223e6c2e10f99 0x1714624495985c2 0x2de2a980b68b8b))) (q (q (w 0x23a22e0c5c10969 0x2cc05d42e385c6 0x16e62dc8aaa8177 0x2a1a01bc3bb006d) (w 0xccc13343bb8b22 0x23a612c8e5084cf 0x1452009c2e70025 0x35041c842e78016)) (q (w 0x145603089008723 0xd82480c7d5172d 0x147c204496580c2 0x11e6038847892d7) (w 0x1ab209ac4670269 0x2e640544971854e 0x264e2548bde9323 0x57c3838c5905a1)))))) (q (q (q (q (q (w 0x2b6c181869f12da 0x5540de8c7700c6 0xb7407a81350502 0xb7407a875f07ce) (w 0x209c5f8499b87ce 0x32c5d3869f01ba 0x5544cd8bc304d2 0x3d439b81350502)) (q (w 0x301206ec3e705ba 0x1dc429a863f0312 0x19fc0318cb3130a 0x8bc383869f058a) (w 0xa040aa8bc302fe 0x3d43bc8773026a 0x31b2031c3e705ba 0xa0413480dd0436))) (q (q (w 0xa0472342c5826a 0x3402413c13502fe 0x18420bfc13502fe 0x57c22680830312) (w 0xe8c10d830302fe 0x2614418882d0c06 0x9a40598827058a 0xa040aa83831786)) (q (w 0x69c06e827d026a 0x160438340dd81ba 0x29fc0aa417f8ef2 0xe0c4e5859684fb) (w 0x1c1c13e869e858b 0x2eac6538d1484fb 0xa040aa838304ca 0x113606e8003026a)))) (q (q (q (w 0x55403282e10c9e 0x1184065844c8c23 0x113613e86110c7a 0x11341f38c99085d) (w 0x5541c1827d183e 0x9f6233827d100a 0xb7407a8bdd0f45 0x67c1f381550706)) (q (w 0x4d4140827d01fa 0xa0413e80fd034e 0x114c49d427d826a 0xb7407a869f18ee) (w 0xa0407e83e702aa 0xa0407e81a7026a 0x624168444d826a 0xa041108adb0606))) (q (q (w 0x114e226827d026a 0x32c0c4843b0d3d 0x4d41408269180a 0x366c72242818e0e) (w 0xb7407a8281037a 0x4d413e844d08a6 0x10a45e2427d87ce 0x9f40af8c051242)) (q (w 0x9fc031427d826a 0x6bc13e80dd0016 0x4d471f806384fa 0x3743a1879481bb) (w 0x30c2338715198e 0x1c43a1427d82aa 0xa0634f870704ff 0x1dc207ac5bd01e9))))) (q (q (q (q (w 0x9f407a81550502 0x119c06e80c3033e 0x37623380dc82ab 0x2cea13ec22900c5) (w 0x9f613e8adb056e 0x3d438a80dd0f2a 0x5545e1822f0186 0x8bc13e40f5826a)) (q (w 0x4d406187071786 0x18520aac0f502aa 0x3d40aa8771130a 0x3d609a806308ce) (w 0x291411180dd19a1 0x4d403180c301ea 0x30e1b6835e80c7 0x18fa06ecde51125))) (q (q (w 0x1dc43a7869f058a 0x4d6513853081eb 0x174423488af0ce5 0x1c6a0aac06302ca) (w 0x2854330427d91ca 0x2cf4355428182ee 0x1a743f7869e858b 0x2b5c44186a685bb)) (q (w 0x112c34d82dd0826 0x11a40bb86ad058a 0x194434e869f0cde 0x16f400c8ba285bb) (w 0x17b4353435f8d22 0xb741af869515ae 0x1ab4162869b0896 0x1a7c337846902ee)))) (q (q (q (w 0x1fbc20986510d3a 0x1a7434f81770d5a 0x17440318c8c85bb 0x30cc477892686bf) (w 0x112e25d8b728877 0x2b52226c87b0a15 0x32f43f74453843e 0x18461008c3288cf)) (q (w 0x245230ac4fd010d 0x1d72324c4f70c92 0x1d343a7886d1316 0x13d4337cb8308d2) (w 0x6f4192877f073a 0x2a425d8c170f6e 0x14e4592808d0896 0x21c27483cd0a5a))) (w 0x1e9c19084690b6a 0x11a42da808709fa 0x44b8642 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(9,1012658830855564870146263875615),(10,16309264590),(12,516126),(13,2287643980713756401678),(15,1094477526070321287),(18,53332219789342),(21,16241320050),(26,62871558931738411075223692),(27,72845750544066088493662353),(29,106115489800337),(30,34730016632954332886450009156426498184),(49,1581239),(51,549505682912321598),(66,113261375783055),(67,9224435015574619799756),(69,65288783350142316842197135),(70,1974335),(81,535981688145772576),(84,11677450286),(85,8006463450871166001184),(86,8117414157133615882380),(87,134702188167317),(91,8486502173637977514081),(93,1035946674974253203),(95,136347630092350),(97,128656887890123),(107,2914864812663609966614),(110,8929278100440655593534),(116,105555331112985),(118,133049497862206),(122,1053955572166819920),(126,1121499123901980838),(136,614061785242755238289490698271),(138,1053955574985883744),(139,117570471193471488694116358),(141,1523835),(144,23878572581377886361215001),(145,481918149437284378),(149,12483526811),(150,927784408554381371),(152,15503646873),(154,75566866831512464336035991),(155,8634004038395972288574),(159,6862837339606965542934),(160,136347495440417),(163,100059920646177),(170,8634080631479837360142),(171,279240771163602966),(172,279240771163602958),(173,279240771163570190),(174,247715023680618510),(176,105563586494497),(177,10470162465),(178,12886179873),(180,7084234306634415071249),(186,106115422748829),(187,85772108308513),(188,106115557187614),(189,39881018525341956125309573114901495870),(191,12483256416),(197,1117014766331551840),(198,999912929817378960),(202,2089335797133173826439968242941962),(203,128653062004760),(204,34458075451054643992690706),(205,8965964399369407094918),(206,1819509228529090594),(208,62871780292669494613074056),(209,544988887132012576),(210,1324114369164140550),(216,136355683680375),(219,1040445325121503367),(234,4462667441652123926058495919726737),(238,7158160957199395111050),(239,4612217493215559245855),(246,576514084523606048),(248,761886),(250,36874451373274354178801679),(251,309520977762821076142776508458),(255,4787230567801684267853193982386351),(256,1080993118353318027),(260,1004408282301333551),(267,1117019163639889982),(281,11289920813158069854226),(287,6936818044912077586578),(288,355825057190502431),(291,67103352657658782212120650),(293,294653608033182348305372545055),(295,833234654902837280),(297,517946396499173398),(299,5571448169104866164774),(300,12885426239),(303,106115221479584),(304,619043466498354643794974433311),(307,8966158065148500426902),(311,4243043903368260165654),(312,14027415695),(315,9150404786069051277374),(318,7084252321032857444366),(319,3947959048583153762335),(320,85772107784223),(330,7083837987118360289294),(331,1058448728716075162),(332,7637825841060530741382),(333,549489738181656602),(334,9187573050975391776947),(335,126456051982451),(337,72845971941027068562129035),(338,8929264576999940276363),(339,576529479699750974),(342,1040432681274720431),(343,9224425982534224330926),(354,74958012939024630001418265),(362,5050916748228279694518374927654944),(363,74958713771164452752982032),(364,508942495175229478),(365,619043466498354643795309977631),(366,122606016725022),(367,70728875764892618084179994),(368,516155),(369,463901001343385614),(370,247715573772009494),(371,8966203114341128593547),(373,114363102478478),(374,460568704096617163365592334367),(375,571986937804114269992246542368),(377,6973445782741283242001),(379,698092029250625550),(380,8855364996965555773494),(383,576527830633832510),(386,1468229558448218118),(389,15705358563),(394,118761148833927),(395,74961887318280646809354337),(396,4501487489178541875226),(404,1621361843598311496),(406,1121523315976560841),(413,1035941177416278150),(414,43985767317518),(415,36271648864106049949761570),(418,999920627405652118),(419,1049465170840576134),(423,1094503917571219657),(431,63),(432,8634076139426088599690),(433,644048833722179606),(434,128656686538890),(435,508950193299922958),(436,1080943078694838302),(437,702631917124190240),(440,1085481873164558512),(446,1094497319159029943),(451,481935193277063238),(452,43985767284750),(453,292751570045681678),(454,72544182690003443488702478),(455,614090803521227667738425557089),(456,72544035498868367010684970),(467,1004422026264764593),(468,127008090218646),(469,1040455772025577647),(473,127008761045162),(474,7084031653450363699214),(476,436899747295928352),(477,601697498931764164178862096518),(480,131955422773392),(481,117112015798416),(484,136905439903928),(485,1522279351851835410),(487,999917878827737235),(490,133055135768722),(491,1121523864255873208),(492,1094504467595583690),(494,508960090112655377),(495,941318849084194848),(499,1966209),(502,68727597850686),(503,56825417187140972361957516),(505,73752592536779443454320793),(522,878307482668359705),(524,16711999641),(527,680079280008585230),(533,1121528812058198169),(534,127008761110705),(535,576514084792041504),(536,966686),(538,1080969472007086127),(541,9224430507025847771311),(542,1117021365884346474),(543,12885639201),(544,576527280475168830),(549,8966176092744035590357),(550,72846451646455971801596079),(553,132506856513711),(555,576523981403512894),(556,70376663900219),(557,70729761325719340385222670),(558,544988886527975456),(559,563013731606028348),(560,3579078210303484485654),(561,72542264476329302072614944),(562,3357586677029776121870),(563,614080524773631971446009479200),(565,1121529362283692178),(566,121510196502728),(567,36876406926330941422420023),(568,702593979610554382),(569,70377133752379),(571,116010826260627),(572,3579024164909939417113),(573,122060086124691),(575,292759816382890001),(576,16242229475),(577,16242262243),(578,124804368777350),(579,4390834055680904208416),(583,9224435015573210218635),(585,5030631862444568748921137721253946),(586,6419876808651683659807),(587,2914864804417272725521),(588,1094503917571096746),(591,136905372786883),(593,614080524773717556881762508832),(595,576525631207727166),(597,8228072085981523083311),(598,508966138433773641),(599,614061785242539059459995811871),(600,136905574195408),(601,15503999161),(602,576527830633734206),(604,132506655146185),(606,5571353609455878275103),(608,8523368653936024666248),(609,1040455772629557383),(613,8670987650768647307402),(614,1085494516071473297),(615,70376932425775),(616,7600896253739697168406),(617,136901480038553),(620,9187564043773922443440),(621,9261323982526869790862),(623,131957167513787),(624,1062978720112394410),(626,133603012305043),(631,299617459219596615550576746528),(632,70729761370772379223457818),(633,136905439895745),(634,360331405596942367),(639,941311152100073542),(640,8633724797622929457199),(648,122059280818311),(650,96218408689679),(654,639039),(666,4612194984014454841361),(670,1035941176207663182),(671,115462613680263),(673,8117432186374928293921),(682,1053968768856678506),(683,999917877821104281),(684,8486204891527316242454),(686,4169401059855294529565),(687,2535603294399629561840217857720351),(688,1094477526137757831),(689,133606165790750),(690,6862891436130552897568),(691,1116998272919207993),(702,563014832191529022),(705,12953436206),(706,58035154474294176209395738),(708,128104850047115),(715,360331405865246737),(716,999917877820973194),(717,4722659249833994739744),(720,4612235521360111829052),(723,70376932425806),(725,127001244287006),(726,914281307998478367),(728,127001982623774),(729,133049564938337),(732,563016481593196636),(733,1067415241073893455),(736,549505682576826430),(737,73449401725068867697614982),(738,549505682912059454),(739,3579078210304491118609),(740,549504032235331646),(741,7600878297068635160590),(742,14351864145614343323654),(743,563012083009683516),(744,1572927),(745,14942159955973048975366),(746,15089733908562725388294),(747,1842027226665943074),(748,2287607951916737445905),(749,16309280989),(750,16241868923),(751,1769969632628015138),(752,14499591248083033849922),(753,3187015),(754,463901001410535438),(755,3350823),(756,1085496716571312273),(757,7600923351755667136544),(758,136905372664001),(759,508960089509019662),(762,80273610948638),(763,9150269678078216847392),(764,1121528813870375063),(765,14942313105852063088706),(766,1035908187906162790),(767,13087285345),(768,105561304514622),(769,1080944184179867760),(770,1080959577744744497),(771,124806851911818),(773,8966158073396448387219),(774,297135835857880420980431011864),(775,6862891391048831197206),(776,8855495625551656738991),(777,1126033512673271955),(778,9224453029973129281740),(781,136905372401817),(782,1116972981198831736),(783,133053390217246),(784,8855365002466603425834),(785,657604719695413264),(786,129204831051806),(788,56220806275486318885855246),(790,131957099815024),(791,3914903717651302888866689732313119),(795,1917051),(796,3579078213603831308302),(800,70376932425787),(803,8855441560909342056479),(804,9224457533572756652237),(807,680077630741143566),(809,116009685147786),(820,576527830432096303),(823,1117015310919893070),(824,72543149884024840413446176),(827,68727396507707),(828,414381198463688735),(832,6862891391048831197198),(833,1116994974384054330),(834,1080977166776401950),(835,8855495625552797769934),(839,70376663965755),(843,131955220021278),(852,15436046438),(862,1121502972125511855),(865,1012654900665982928595003195398),(866,1094477526137757873),(868,1040453573807628423),(869,100617059246230),(870,475412498776554642663943692310),(871,75264155599128906498711686),(872,1053944575976980542),(873,3357663238223441420305),(874,797195961876471822),(875,72544183180912846174797884),(876,100063880601703),(877,12885901430),(878,102263172284478),(879,8657838110),(888,15704481907),(895,16107135088),(904,1121528811387019440),(918,1117025762320244814),(924,55616380669045303061651592),(926,3579024168757156331537),(928,8965959893568273334406),(929,481917598876090382),(930,2398355969803246813198),(940,644048833722179610),(948,3948040130970779901969),(959,132506654998704),(962,8855491110955972419614),(964,66496823744058005826723980),(968,1080977170735824926),(971,8892375595202806939793),(974,100066296062006),(975,67078128672830),(978,1080969473349263407),(980,121510599205058),(981,999912930287362190),(982,38690090632493787752112145),(983,29319808712331787262746646),(984,9150422796067836272662),(985,1117024659184681049),(986,837722313356206107),(988,119310703411353),(989,294663884419202946561789394975),(990,436897547735801887),(991,1035930175721955355),(992,113262583201825),(993,133055806300295),(994,8855473062466563088465),(995,12282380438),(996,292764214429425678),(997,14966014030),(998,3712052378170168827653900531400730),(999,118761216139399),(1000,119311240405195),(1001,8191331766408306016398),(1002,954878033860771985),(1003,584374197285134641396436189324),(1004,1058448728514674830),(1005,828762948495417479),(1006,136355684073591),(1007,508942495779250208),(1008,1080949679992873053),(1009,8523368653385798639754),(1010,644050482989621270),(1011,481935193277063182),(1012,999911280751091847),(1013,12483256427),(1014,136905439699145),(1015,563003285842886688),(1016,136354878374007),(1017,752127529204310030),(1018,136354877857822),(1019,12886081569),(1020,105565599522880),(1021,8965991420966902775942),(1022,9261202387537900388491),(1023,1094477525197996179),(1024,4612217496515838984223),(1025,8486502191785020342472),(1026,8855274904082622922784),(1027,132506722082992),(1028,72846340956976084891861126),(1029,9224435015571264102539),(1030,9187568552323835429075),(1031,409860003831472150),(1032,62266394888008314709786656),(1033,4612167954171159003215),(1034,1044962122311065775),(1035,136904768422041),(1036,66496823744058005491163275),(1037,851266649557827642),(1038,4722659249834732945440),(1039,131955220938833),(1040,12483739711),(1041,896275155826376783),(1042,3320792277422692532268),(1044,1572993),(1045,80273610948698),(1046,80273610948732),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1050,9003105606939492958390),(1051,127007553347786),(1052,1117005969500332110),(1053,1085496168627699853),(1054,819735405792378934),(1055,1040432131183337622),(1056,136905573728409),(1057,122059683815566),(1058,126454038577185),(1059,105563317600289),(1060,563016481593065532),(1061,14315123807345938333762),(1062,136347428249630),(1063,136351656632350),(1064,1085473624813813895),(1065,136903694680231),(1066,1080966172666748955),(1067,6899852479376994861102),(1068,1058448729051627695),(1069,14899765398),(1070,7084342435913606955041),(1071,1062978718233223343),(1072,1121524412534620214),(1073,1117025761380720704),(1074,1116998272918937664),(1075,136351656632416),(1076,8191291231262276436107),(1077,133055471313042),(1078,14966284366),(1079,576527830230720567),(1080,4612222008912633413674),(1081,16644055070),(1082,16644964481),(1083,8855491051575902429263),(1084,614090802635468669987398058016),(1086,62265435652800784604856351),(1087,15704998011),(1088,999912930488664206),(1089,136905372663991),(1090,1044962120432017583),(1091,1040432130981970062),(1092,549472143847800858),(1093,85766269542459),(1094,648580475258642513),(1095,614080523334574246919038828569),(1096,12886147105),(1098,999881590447358086),(1099,927821796849270862),(1100,85765866643483),(1101,85768349671451),(1102,1012654900665982928595003260938),(1103,136901748514951),(1104,292759817121046542),(1105,72544183090809514660061227),(1106,4612194984014522097711),(1107,132506654728362),(1108,70729798237272470224715911),(1109,132505715417264),(1110,72543740508641409404895374),(1111,1278045),(1112,13624377485),(1113,131955691233424),(1114,8523395675534191108231),(1115,123314123386405014953541657),(1116,563014831117656126),(1117,517946946456313882),(1118,6494024117452704669832),(1119,131949583581246),(1120,132506856521904),(1121,106114617442457),(1122,16241320039),(1123,516151),(1124,4929105909737411996040937256116362),(1125,7969930299079227023496),(1126,8191291231262276198539),(1127,3948013091778883608607),(1128,136905372483777),(1129,16712081561),(1130,481917598943272974),(1131,55616491363022193669849224),(1132,8191291231259122057351),(1133,309521886523486868735772811319),(1134,126456051982426),(1135,15704481888),(1136,1085473625552126108),(1137,9150639005139001606187),(1139,1085484072456282306),(1140,1116998272918962240),(1141,1126029114626760843),(1142,8855491059272215289915),(1143,1126029114626662539),(1144,3579078211952684802070),(1145,1058448728581857422),(1146,4722875449006535221295),(1147,1080993118353318058),(1148,65289410557456870878118033),(1149,11745443982),(1150,14966775937),(1151,7121163868116389822600),(1152,954876933476327559),(1153,69520318997304185065316385),(1154,1121528813870317752),(1155,999917878425231510),(1156,136354877857882),(1157,127007486197902),(1158,7084252354570109820987),(1159,128655343706208),(1160,6715146320918727868470),(1161,132505044336841),(1162,16175169744),(1163,563003285842771994),(1164,1121528813937426640),(1165,8523368653385798598790),(1166,1121529363693240532),(1167,16712106200),(1168,136903694753952),(1169,1058442130840731787),(1170,1121529913650503881),(1171,129205167054990),(1172,684627416971264024),(1173,12953551008),(1174,1094477526070509718),(1175,414381199000559647),(1176,1094477526070542490),(1177,8892285521560992071823),(1178,1080992561818869856),(1179,4722929492202801815581),(1180,1089973376687415471),(1182,941322697374892064),(1183,131953878589552),(1184,1121528814205984976),(1185,1094498968359362743),(1186,4611978784842115702810),(1187,211686776753012750),(1188,1058449279075868826),(1189,1117019164310954048),(1190,127007620407462),(1191,4464404833902378024992),(1192,1058470170803527855),(1193,216198623455862798),(1194,132506990739649),(1195,7195094960148791214113),(1196,4685689757393953524971057843757088),(1197,1121528813870252208),(1198,70376663769147),(1199,869298094524833945),(1200,127558852591793),(1201,3948040130970779901981),(1202,8634076139426088566799),(1203,4501487493027436552234),(1204,2914864804417272758289),(1205,9039999095636601012422),(1206,16309272763),(1207,127007687565462),(1208,576525629596876830),(1209,999913480378343563),(1210,1121528813870244045),(1211,1099011914909311159),(1212,4612235510914348630090),(1213,127007485812883),(1214,9224489063168194805970),(1215,15503999183),(1216,15503999174),(1217,133606435250374),(1218,16309379294),(1219,75565021909394468820607146),(1220,105563317608481),(1222,37783396511001936975593504),(1223,436892599530545169),(1224,783718148544528398),(1225,8596759261228663439377),(1226,16712098005),(1227,851278747542053002),(1228,1818747),(1231,122059884773465),(1232,15772401851),(1234,74961592125354319019557047),(1235,61057026490673648194666635),(1237,8966176068551893532811),(1239,132506655146150),(1240,132506655146167),(1242,4612194978517701885969),(1244,106114617417881),(1245,486447588594638895),(1247,869297544769020057),(1249,896278454763905098),(1250,4612122903329330626585),(1255,111612913737874),(1256,837769598262952107),(1258,432388998896672800),(1260,7969714102104837218440),(1261,37783433278374451018612767),(1262,999913480378728583),(1263,9187577545775973195927),(1266,1058442681200550027),(1267,109413756493959),(1268,7969817686545534206097),(1269,4169450602749730758703),(1270,100617193570454),(1271,481918149437243418),(1274,12483256350),(1277,72845971941027068830597314),(1278,136904701657304),(1280,136904701657271),(1281,819708464737247286),(1282,1121530463808970968),(1284,1121518915111280818),(1285,106115489833113),(1286,102266258841655),(1287,3947959051882494025745),(1288,132506856325324),(1291,914299450343251994),(1292,9224489063167255265458),(1293,680077630741143578),(1294,1094493470600011923),(1296,136905372827856),(1297,508960090113040416),(1298,508950193568473105),(1299,102266997989527),(1300,127008090243279),(1301,118761350283287),(1302,136904701657311),(1303,136347495628832),(1304,4464404833902377828377),(1308,16645005533),(1310,3578947591070816616470),(1311,508966138500882512),(1312,4501442453732627988506),(1314,12483674158),(1315,4722897966455654572094),(1321,4612122903329330561056),(1323,1126033512673747122),(1324,4612194984015730270287),(1325,8892384612848361922736),(1326,1085496168627699916),(1327,4464548950739855573017),(1328,15089999657227778498594),(1329,9187573055923462799573),(1332,576527830633398327),(1334,3948017612972643278879),(1335,9187564044875917402320),(1336,7600761199081485221919),(1338,1040453573807358087),(1340,136351656632410),(1341,128655343706227),(1342,563017031550246974),(1344,101716570980494),(1345,7158129430352400441490),(1348,132503433502859),(1349,6825871803763126566944),(1350,1080977166776803358),(1353,4612194984015663161404),(1354,1053968764628787306),(1355,133054799724679),(1356,544755279586764154399802687632),(1358,66498742345056558871937164),(1359,122059884716167),(1362,594280739692488652057094094880),(1363,8597155617033971507350),(1364,1121530463943221474),(1366,75567014405476601569206484),(1367,126456051982432),(1368,576514084792107040),(1369,1089993170111594694),(1371,8633913996085943459883),(1374,1040453574210011271),(1375,4464621029226963197977),(1378,9224453029972793704618),(1379,132503433502890),(1382,1094477526137757862),(1384,4464621029226963279897),(1385,72544035498877165318660155),(1386,132506856513712),(1387,508960090381475872),(1388,66498447197151379519078544),(1390,8929061901822569136274),(1392,127558852821169),(1393,127007485771918),(1395,9224457533572756660429),(1396,136903761952962),(1397,977334450822586399),(1398,1117006520397512823),(1399,1040453574210281607),(1400,1121529363693281496),(1401,9187568552323835470040),(1402,1121529364297220297),(1403,1121523865061171353),(1404,70428452388232080121061526),(1405,9187519002281566986393),(1407,4612230989720588820512),(1408,136904768684215),(1410,927843787484168224),(1411,3948044634570407501871),(1412,127558852821199),(1413,127008761045127),(1414,113262180917326),(1415,4722803382617142657056),(1416,128655343706142),(1417,15772278971),(1419,8670969627573507727499),(1420,1094496769738727571),(1423,106115221422217),(1424,999913480378474635),(1426,1126036812349587669),(1427,481939042305957930),(1428,121510599155912),(1429,8670969628123868012742),(1430,85768014356507),(1432,75264524655613069059784898),(1434,4722659249834464370713),(1435,1116971880411979792),(1437,481918149437308975),(1440,579423041480217957366827696266),(1441,113809520967815),(1442,1094478076094898346),(1443,9150679538083524853894),(1444,102816619479187),(1445,38689795484596856615600145),(1447,128104917229738),(1451,122407096840658888262115334),(1453,100062068449334),(1454,1126033512673779925),(1455,1040428282691068039),(1458,3357573164031870754841),(1459,1094503917571219669),(1460,56221765636780341953028118),(1461,8191286724913870004363),(1462,2048207),(1463,8633913992245169733770),(1464,1085463728604979342),(1466,70730351734181270345859210),(1467,132504104468633),(1468,106113610752145),(1470,1117026313418793143),(1471,4612194984015663063088),(1472,8597119583838905966732),(1473,2031745),(1474,127005405601962),(1477,544755278406032920444406988938),(1478,436884901942657053),(1481,927843781712404495),(1482,37783396411907901363576857),(1483,114363102011527),(1485,136905439813848),(1488,1117024661198004336),(1490,644050484063494186),(1492,75566829861463123251609746),(1494,4612194984015327404091),(1495,4612194960923368357905),(1496,1040432681274695830),(1498,1116954837042126938),(1499,1053895093322637355),(1500,117111881121927),(1501,7711671320714378879023),(1503,1053944579600900150),(1504,127008761307302),(1506,10201727009),(1507,4169256924873861890073),(1508,72543740526655808182812814),(1509,119311173279886),(1510,4464643554371925901368),(1511,1040455770549117063),(1512,1035927980054863896),(1513,8707800053779794886714),(1514,102262903144462),(1515,1035927976296177703),(1516,436884902009831455),(1518,113259361722383),(1525,12953264273),(1526,83569394008097),(1527,7084207325725359611937),(1528,355810211233259542),(1532,62871743471229594778329103),(1533,1126031864010391722),(1534,927847080649941007),(1535,4169446099150908809230),(1539,1126036262593773746),(1540,1126033512673460371),(1542,1116994972639232050),(1544,1080990366620901488),(1546,4612167956919938048026),(1547,1094503917638443174),(1548,12416573610),(1549,8855491099955487432747),(1553,594269251760900024081905549337),(1554,4501523527323087593514),(1555,1116994970222583835),(1556,1116976276981891161),(1557,9150269676431029837913),(1558,73450730043775005798588550),(1559,7600608056353324007466),(1560,100617260753031),(1561,8670987641421523443850),(1562,4612235510914348630042),(1566,7121285486749087408273),(1567,8892389111500119351435),(1568,6936818044912077586583),(1569,53198639723788536736989320),(1571,101716638163086),(1572,70376932425790),(1573,1080977166776877137),(1577,136902151110816),(1579,614090801749876318618602037280),(1582,4501492001574866247722),(1584,1053969871388590215),(1585,11745239175),(1586,6899875013318856024094),(1587,7158124910808176648326),(1588,102816552321087),(1590,96768768532615),(1592,7158165463547868733606),(1593,8929174493463661822102),(1594,136905573728423),(1595,136905439510695),(1596,932325396946477086),(1597,8634116660276386717862),(1598,128655344214191),(1601,1121528814205984944),(1602,1126033512673501331),(1603,1004422026264764582),(1604,29318849481637756416557081),(1605,9150620988538381877310),(1606,1491007),(1607,1085484072456175761),(1608,9150404786069050998814),(1609,864774697781567519),(1611,132506856513729),(1612,6510321694),(1613,128105386918038),(1614,102264246067216),(1615,136904701657263),(1616,549472143847866394),(1617,6862621191014107570198),(1619,134704335896755),(1620,1053910488633172043),(1621,97318524502158),(1622,1117021362663121002),(1624,96768768655499),(1626,101167351849095),(1627,106115221545120),(1629,101167352037529),(1630,9150512885652569923662),(1631,1035933474257379361),(1632,9150679559528766914738),(1633,972878685320454279),(1634,129208119345182),(1636,129200737411102),(1637,102816686727315),(1638,128104917229710),(1639,15637799054),(1640,136905372811440),(1643,128658095595687),(1644,619028659481759488027248484486),(1646,562985691509030944),(1647,8855364996965891448886),(1649,8633913958155342544954),(1650,4169446099150908809286),(1651,927841582420713487),(1652,576527829425438775),(1654,15637864598),(1656,4501537040870077489214),(1657,4612235521359776063548),(1658,4722929486155488034848),(1659,292760367212609550),(1660,409860003831472142),(1662,122059751022787),(1663,4612235521359776063517),(1667,1053944579198673062),(1668,1053944579668443311),(1669,14899937475),(1670,8486502186283435081811),(1671,62266542461941661187833888),(1673,16108069005),(1675,1089998118584795319),(1676,13282196230454150496295),(1677,9150422813660022513722),(1678,833229156942012438),(1679,927820695659610193),(1680,932341339932188702),(1681,136902151209135),(1682,106662896787594),(1683,136904701575361),(1684,8670843516337842946223),(1685,100615447625752),(1686,927794302950825999),(1687,136351656673399),(1689,74961001559291693955293216),(1691,1007712),(1693,8855495604659660652719),(1694,1040432681274704047),(1697,936836693155233932),(1698,128651451351102),(1699,137455598461123),(1701,4464648029931456340016),(1702,1116976278793887833),(1703,644064778452729887),(1704,127007687565335),(1705,123315045737123898500644930),(1706,837770698042949747),(1710,8892375597402769924294),(1711,932345739992227975),(1713,797205857883873312),(1714,562985691509096480),(1715,819734305005428752),(1717,9224457533571481575594),(1719,4612230989720387510304),(1720,122406174417886809864421391),(1721,316948617998546871340302073879),(1722,105559626563617),(1724,4612194960923368480800),(1726,1121528814071767266),(1727,4685689757393031021134186086137887),(1728,869295893353603105),(1729,680093575471693855),(1732,1080990362393010288),(1734,132506990354608),(1735,3357663238224448061471),(1736,1089973376754573487),(1739,1126033510593151158),(1740,1053944575707963435),(1741,136902150955153),(1743,136347495702621),(1745,6715177846115918069792),(1747,106115221397649),(1750,9224236830799514796186),(1751,648567827518971919),(1752,136905372598448),(1753,1080992567254687822),(1754,113811198918795),(1755,4722929496600915697724),(1756,122060287369351),(1757,69520835551190734189486122),(1759,72542264476329299925008398),(1761,7600409871577010921494),(1762,102262903136283),(1763,1982587),(1764,58033051464402230443245598),(1765,932341341542989959),(1768,1002758937318736161087940681743),(1773,136905372598417),(1775,100617059180686),(1776,100617059221646),(1778,16242262139),(1779,837722863246729274),(1783,1089997567486255182),(1784,132506856513681),(1785,136905372475552),(1788,132505111437488),(1789,37782732329135541672402975),(1790,136904701427887),(1791,8892384612848294699153),(1792,4612194984015662809105),(1793,79171347521552),(1794,4612194984015662800913),(1799,1080949679992610877),(1801,4612194978517702271008),(1802,74961001694390886280577086),(1803,9664684048),(1804,9187428910495662760103),(1805,128655746220065),(1806,1116992773615968284),(1807,136905372811457),(1808,316950433490448341207379353691),(1809,58033051536459823407415313),(1810,6493974574008512921740),(1811,12483518599),(1812,8854941594276937990176),(1813,6863008500583537827867),(1814,66498483964537087903039633),(1815,594273483148730020290487509024),(1816,3947895998188370518033),(1817,43526052309509266626314270),(1818,579425458335377166195581640766),(1819,1117019163908300858),(1822,106115221364881),(1825,1117019165250478158),(1828,126451958341722),(1829,1094477526070509703),(1830,1094501715594895495),(1834,475425800392079190192571941004),(1835,105565598990369),(1836,132506856480961),(1838,9150512907648507002958),(1839,1022419930287661190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574537 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d419084690c29 0x15242ac8e368ce7 0x303420680cb099e 0xc267c1510676) (w 0x139c2658045139e 0x46c5c184690b6a 0x23ac02184ce8ab3 0x16d42ac81e90006)) (q (w 0x7cc08d8b8308d2 0x1a4c13c89c4899f 0x194434f86ad0d56 0x133c0b98c928ab3) (w 0x7cc10480010ab2 0x8420644cf80c6 0x81c638800f04b6 0x2a410f81a71512))) (q (q (w 0x18c11b82cf099e 0x8bc592831b0bb6 0x2ec1e6852d07e2 0x2d7418f8a570896) (w 0x133e2da8673011a 0x5860af814d02c1 0x1a7434f82c50d59 0x34437542c58ca2)) (q (w 0x34437d47a38cbe 0x1e8c15387a78cda 0x5841628bf10f6f 0x209e3f88b830552) (w 0x16d426588eb047d 0x1e846a68bcc847f 0x2fc43d182a70ef2 0xbf40af826d058a)))) (q (q (q (w 0x8fc41382290602 0x2a400087f11706 0x8fe04685b50876 0xc19d80e70819) (w 0x411f82a10996 0x133c3378ba90876 0x13a422580bb0ce6 0xc7c2ed8469010e)) (q (w 0x2c9452b8b5d0642 0xf3429683f10a72 0x323405f423f8b6a 0x21e41ce8a10817f) (w 0x3234645444b885e 0x18dc59284cf9706 0x1c72337c5b5047e 0x1de43af870713b6))) (q (q (w 0x112453646738d3e 0x1524724878d104f 0x1e84224844a90f7 0x10f471b887b0ed6) (w 0x26245c187f51c86 0x174431b8b831892 0x9c0018b6e887b 0x384206833b0042)) (q (w 0x8dc339843d0002 0xc7c234866f00c6 0x8bc5928b5d0642 0x18dc2da83cd14ae) (w 0x4c60988027847e 0x2dbc04181cd0115 0x2405981ab0942 0x458581311752))))) (q (q (q (q (w 0xfc452b8b5d08d2 0x8fc2da83cd0a5a 0x1124697408b804e 0x128a059c0bf14f2) (w 0x2cc2fb88791be2 0x16d45928b8308d2 0x2624013823f0c6e 0x1040a941318116)) (q (w 0x34ca020c12f0256 0x26245928b8308d2 0x552095c5b50116 0x55616e80a900e2) (w 0x10f640a8073199d 0x5541048cff0cf5 0x112e2e884690152 0x10f6585843d001d))) (q (q (w 0x11a40aa844b0eb9 0x5320aac5d10c6e 0x1c4232444b859e 0x1d74356876d0e2a) (w 0x2b5c27d8bd28947 0x54438180910126 0x24667982b7057e 0x1dac23280710eb5)) (q (w 0x24e15f898d0d56 0xadc08780910299 0x1c4c5c9898d02b2 0x176c0aa80930d26) (w 0x2a425182090c6e 0x312423485d11312 0xc8418d812b087a 0xfc429c8b251706)))) (q (q (q (w 0x8fc31b83cd0a5a 0x321404585d1004e 0x1c12048c5b50262 0x128c224865f172a) (w 0x7c44c485d10412 0x6d42c4800e8127 0x24c0548b0b102a 0x4c464280911b3e)) (q (w 0xc6c23485d10116 0x22e01385b5164a 0x325c2598d8110f1 0x2c9423480b31706) (w 0x18c013823f0c6e 0x2e12048c5b50116 0x244000821b03de 0x22c0318ba90012))) (q (q (w 0x9c11f85b5079a 0xb8403182768117 0xafc65040918e0e 0x1c1c08f80910e3a) (w 0x22c34f87790ebe 0x2c945c18a57045e 0x22e11f86370b6a 0x2c94048cb8304ed)) (q (w 0x8dc646823f0c6e 0x24e2da8a570116 0x219205fc237017d 0x170c10d8e1d0596) (w 0x34bc22f82b7130e 0x8dc31b85b5017e 0x312205fc7fb03c2 0x2c2c05f812b94f2)))))) (q (q (q (q (q (w 0x14e45928b830636 0x8fc31b83cd0a5a 0x22c11b8c8d004e 0x2fe04985b514ae) (w 0x57c4c4817502ed 0x26bc0de8ad48263 0x4059813110f2 0x22c11b8093017e)) (q (w 0x2e0c11f8637004e 0x11a42da8a57164a 0x9c2da8aac804f 0x24e20e8a228117) (w 0x199432e8ce50ccd 0x28b404540b38cbe 0x1a4c6e486ac8117 0x1d3408f8702817f))) (q (q (w 0x52c0bb41558d36 0x1e8c4a3423f82be 0xc6608f831884ef 0xc6e2b28bdd08e1) (w 0x254a1f8cd1b1445 0x137220ec7a517ba 0x22f4458805f06fe 0x74c0c7841d1702)) (q (w 0x1a2a20ec1c9039e 0x1d3221ec67d1b6e 0x56444d811315ae 0xa40308dbf087a) (w 0x100c1e98401001e 0x80426f82a10a6e 0x107417e82b705a2 0xf9c45782dd0502)))) (q (q (q (w 0x1a1c64680a90002 0x16d45fd856910a6 0x2aa42b581c9039e 0x314c4c4441d88d2) (w 0x314c423443d82be 0xb8a21ec15f087a 0x1d3c3b786ed00e2 0x2b5c2e542e38d3e)) (q (w 0x11a4171843d1b7e 0x16c689808688cb 0x1845ee809b010f 0x380c10989528967) (w 0x162623485ca8427 0x7e43d184490869 0x32341098d9b02b6 0xd4c2dd84dc8427))) (q (q (w 0x119410981f08b77 0x10f417184b31b7e 0x74c0e781c9083a 0x40548bfb0d0e) (w 0x323404584690b6a 0xe8c2dd833c8427 0x1d9c569870e883b 0x1c1c2a8895c88cb)) (q (w 0x12ce3af876f0dda 0x16241f38465083a 0x87421e441d8b6a 0x11a4308841d178a) (w 0x2bc60480c8883b 0x6140af8b04815f 0x112436987148b77 0x1c6c2a8879e8b97))))) (q (q (q (q (w 0x380c2e587630dd6 0x1c922e5c11b15ae 0x17de3b3870f0c72 0x1d3429e88010eb9) (w 0x16ec34285f70b96 0x57c0578185030e 0x107469281090216 0x2aa4646808b004e)) (q (w 0x16d423486111b2e 0x73c6678cb100c2 0x15ac10981c90386 0x73e55484a90ad2) (w 0x1372109cd670c85 0xdfe2da837f06e6 0x26c20ec6710965 0x107226ec061087a))) (q (q (w 0xdfc26e821d178a 0x205c2098ae90d0e 0x11a430883e70aee 0x13760e28c46883b) (w 0x10740e081c7040d 0x19c220ec06109ba 0x1fdc2bb84b30826 0xf9c10d821d038a)) (q (w 0x137604584690c22 0x7b42b5c3a308c9 0x104c21e85890966 0x18441f38577102e) (w 0x2ec29b45bb88d2 0x5441b545cb87a6 0xdfc2e580c7025e 0x12cc2b58615063a)))) (q (q (q (w 0xa2c21e82cf0b12 0x7942dd856d051e 0x365c20e84dd17f6 0x176c23485b50c22) (w 0x2aa41f3808b004e 0x36ec3ef8390883b 0x10f45fc84690b12 0x9b40e581c50516)) (q (w 0xdfc5fd81d30d0e 0xe462da84690c2a 0x544457823f1561 0x8ec15082a9018e) (w 0x104c1fa853713a2 0xdfc17183910aee 0x16d45fd861503a6 0x22c01385db08d2))) (q (q (w 0x1074054800107ce 0x17bc2c4423f991a 0x73e0e7823e8723 0x54411fc8af10f1) (w 0xb8c30a813106fe 0x2a40e982a9018e 0x184426589970002 0x25f441a83d30402)) (q (w 0x32340e78c070a8a 0x9c2ed84690b6a 0x15120e7c3e70116 0x25dc007841d913e) (w 0x188226ec20109be 0x23bc0a8818f1a86 0x7a4167837f11d6 0x2a42ed86870c2a))))))) (q (q (q (q (q (q (w 0x406380630ba2 0x73c2da8c8509ba 0x2fec0e98469004e 0x1846f044dd8b6a) (w 0xb7430786810196 0x18440e780630ba2 0x4ba26fc46909ba 0x21c0a8456b91d6)) (q (w 0x137a043c44b0326 0x176c063808702c2 0x16d4642856b004e 0x13742348611059e) (w 0x1b2a26fc1cf00c6 0x137426f85bb81c2 0x1b2c41a41cf839e 0x1a0226ec0010c22))) (q (q (w 0x58416e8de100c2 0x15ac03182cf010e 0x176c1af8611106a 0x11a420184dd018e) (w 0x14e429683d3004e 0x21e226fc5b5039e 0x54417188af02ee 0x7a44cb82370552)) (q (w 0x2a41f385db08d2 0x58411f456b83a6 0x18c1678673010e 0x804475811b106a) (w 0x185448f837f0ad6 0x8bc1f3808b17f6 0x137406383f50a5e 0xf4c01384690806)))) (q (q (q (w 0xd7c26f85b50a5a 0x21e2ed81cf0a72 0x32144bb841d0e81 0x265c56c836a839f) (w 0xe7401484030a6e 0x6fc4c480850326 0x15dc171803706a2 0x2ba441480310662)) (q (w 0x1c06388d10646 0x404585db000a 0x73c0e9808d0152 0x131401384cb03d2) (w 0x11a404385b50c92 0x17d423c89288063 0x80641e8831112e 0xdfe1e9823b0a6d))) (q (q (w 0xb8c01b81311a65 0x25f45c1833107ea 0x80400380310646 0x7a40e981cf06fe) (w 0x192404580270996 0x2a400084690b6a 0xb72018c087011a 0x2a645ee856508e2)) (q (w 0x234401b82cf02c2 0x2ea42a283f50802 0x23405485db106a 0x1924005832311d6) (w 0x31c2da8469010e 0x79c00080270012 0xdc18d41cf8062 0x11a4100c3f50802))))) (q (q (q (q (w 0xc6e5748b0085c7 0x54416e82e312fa 0x73c03182cf02c2 0x2a42ed81e70086) (w 0x2406388eb011a 0x2c19184c70002 0x16d432480270062 0x25f20e7c08708d2)) (q (w 0x54416e831b0402 0x18c4d582cf02c2 0x23ac04680a90bb6 0x131c0008009018e) (w 0x1924013800b0646 0x139c022808708d2 0x58601885b5039e 0x11a45ee833d0b11))) (q (q (w 0xdc6ae839d178a 0x23405483f50802 0x2c19184c70002 0x21c2348649004e) (w 0x16d40e784e706a6 0x202201bc03102c2 0x2ba42bb840d038a 0x584073803712fa)) (q (w 0x2c0048323098e 0x9c00080310006 0x21c2da86490116 0xfbc1b5403188d2) (w 0x1740c980051c4e 0x12cc0f282070106 0x30640df839d191e 0x36c421e8829059e)))) (q (q (q (w 0x22ac21588d10aee 0x20d41918545098e 0x87c04580271b2e 0x21c32480310876) (w 0x19ca01bc5b508d2 0x1dc1178bc51a66 0x31c400781dd0506 0x321447e811b0e22)) (q (w 0x81c21d80631512 0xc410f8037034e 0x17604384690b6a 0x1a6439b86390e2d) (w 0x18402e87010e66 0xdc03181a7040e 0x21c018821f0876 0x220a018c4690b6a))) (q (q (w 0x334401bc285074e 0x21e0de89ec80bb 0x100c0438ced1181 0x1762da805d12fa) (w 0x25f421e84d10f09 0x32c07084030152 0x16d456682691a12 0x17403185d108d2)) (q (w 0x17da0b0c0270062 0x77c3ae41cf8fbe 0x1c45c9874d1c86 0x8244c48785039e) (w 0x342411780a90ce6 0xa0c1428b7d180e 0x174431b85b504da 0x1f0471741cf80c6)))))) (q (q (q (q (q (w 0x8060388b930eba 0x1dca171c5d103f5 0x844171436b8bee 0x11a43c2820106d6) (w 0x18c2e880a90412 0xb8c1be894285c7 0xc402e819f034e 0x7240b042e3804e)) (q (w 0x14dc4be825b0aee 0x9c2da83fd0806 0x73c134416185c6 0x1741718161010e) (w 0xc4045802708d2 0x5861a887d680bb 0x1c8a0e7c047025d 0x1a943b2870d0c72))) (q (q (w 0x20bc31c883285c7 0x1cc418882b0bea 0x1da446e437d80c2 0xfbe6468d44874f) (w 0xb921fec1ed0965 0x56a172cdc501a2 0x2404144018f46 0x33a4348441d800a)) (q (w 0x1db2215cc8d0d46 0x1b7c34f443b9952 0x4f409983ba898f 0x18dc0458c8a8777) (w 0xc41f3805d191a 0x7240e288168997 0x4cc15844cb8996 0x42429180af027a)))) (q (q (q (w 0xa3c206891f1986 0x37c01385b50852 0x4de1f38136815f 0x137634d88010e99) (w 0x5c01080af1915 0x132c1038cb10106 0x18dc045846907ce 0x402e8c8d0062)) (q (w 0x155453e8794802f 0xfba057cc8d0c6e 0x234c3f843ef8b7a 0x10ec4c7864c8997) (w 0x1d7221dc3ef0d5a 0x10ee646843b09ba 0x87c6688b83148d 0x10ec3af874f0ee2))) (q (q (w 0x22c23480170996 0x402e8c8d0062 0x80c03b8856802f 0x132e0f9821d040e) (w 0x351c0ad84291455 0x3c5f78311061a 0x32c4632806100ee 0x16d410e8beb040e)) (q (w 0x5c2658001191a 0x16d41bf805d0002 0x20f40b6801a802f 0x319403080771252) (w 0x323410e82071962 0xf9c4688b8280ef 0x3445f844dd9052 0x1ab423c866c89bf))))) (q (q (q (q (w 0x18dc2348a7d0eba 0x244437544e7991a 0x139e64684e70a47 0x3044430822b1181) (w 0x1c40b683550722 0x2f443f886910dd6 0xe462aa84690a7a 0x154435188450241)) (q (w 0x139c5e8853d0722 0xdfc64680770152 0x22c018805d002e 0x10aa03bc5b508d2) (w 0x169429e8213074e 0xe4664685228243 0x1dc05781210875 0xc431b808b08d2))) (q (q (w 0x132c054407780ba 0x2be24b8bf10c7e 0x57c07481750501 0x1bb433080d1015e) (w 0x5c03b869f0e9e 0xdfc02e8c8d08d2 0x230409b40178b6a 0x1bb40e181bd0aa2)) (q (w 0x1de64684690ede 0x214a057c6d90f19 0x1fc429e8c110156 0x6fc46083e71892) (w 0x323431b81c3037a 0x70c0de88c08157 0x5d632386a681d3 0x1a44356855107dd)))) (q (q (q (w 0x11bc371437f8d46 0x6fc18187c1197e 0x323431b8469037a 0x5d41bf817302be) (w 0x5c03b80ab01d2 0x174018808b08d2 0x6fc40b843c802f 0xdf203bc1c3037a)) (q (w 0x10a410389d91986 0x5940008033051e 0x57c629843d0fee 0x26246d381768157) (w 0x7240e28817178a 0x2372055c0770156 0x3a6368853d1c26 0x18dc07480af1891))) (q (q (w 0x304436840e9991a 0x323423480ab01d2 0x38d43a740ab87ce 0x11a41f380ab0ebe) (w 0x1e7c38e40ab991a 0x1dbc37688d10aa2 0x3122074cc8d0c6e 0x4820bacc8d09ba)) (q (w 0x18dc2aa8cd10456 0x11a42da8d9701d2 0x20d42a280ab02ea 0x18dc02e80171b2e) (w 0x22c01385b50062 0x2d3c3cb841c802f 0x2422013c21f040a 0x323c6fc4031823e)))))))) (q (q (q (q (q (q (q (w 0x16ec000405d8646 0x57c0a781648117 0x3a60a087288157 0x1c1c3bb854912b9) (w 0x2a0a090c75f0ede 0xad409480471956 0x1ca461186588253 0x31220a0c71d0e42)) (q (w 0x347c2cb4175832e 0x1a7c3a787730c7e 0x20e452c8cac832f 0xdf65d08a791a5e) (w 0x1d3c3b88355032d 0x200461441978ebe 0x18c410437f83da 0x108c50c43a78ba2))) (q (q (w 0x38ca1f7c5b507ea 0xfd634d81f1098e 0x10ee3a789d50e0d 0x1ba432e80d109a1) (w 0x1e8c5f8446f8d36 0x1b842a8870a892f 0x132e14082dc898f 0x1c62273c3a70d01)) (q (w 0x1a7a291c75d1a1e 0xdac35343f587ea 0x14be2638c488a5b 0x1c742b5c7c90cc1) (w 0xafc59a45978dda 0x1c0c38c865d0b77 0x1bca2e5c8290dd2 0x11822f7c6eb1526)))) (q (q (q (w 0x1c6c32c85f781a2 0x1db459387948c23 0x257230acd990eba 0x18863a687031072) (w 0x19aa23cc4791489 0x11e643f847914d2 0x1a5442785c50d55 0x1be2323c3a713ea)) (q (w 0x19be53c871316ca 0x19c6335854b0f3d 0x1aaa33dccdd0ef1 0x2a4c52f86a705aa) (w 0x1a543288563057e 0x1a7c35681f10d26 0x19f644883a70d3a 0xdac1088b7f0a45))) (q (q (w 0x1fba100c20105c6 0xb8e2a987051a36 0x1a5435382190c55 0x181c464436b817e) (w 0x5c18981a71bbe 0x1a1e06d87388a47 0xb4c0b28d3b0d01 0x397c3ff46818ba2)) (q (w 0x33e420046cb83c6 0x174441488910a5e 0x16c3dc44018236 0xcc0c280ad13b2) (w 0x1a0436582cf0802 0x3c291847d0bb6 0x279400b831318c6 0x288c3104401843a))))) (q (q (q (q (w 0x24f404d452f9052 0x104c2978ae900b6 0x346a2edc8290626 0x5046a68c2905b6) (w 0x176c42985670a5e 0x16d434388910966 0x6fc414801708d2 0x5ec33941418382)) (q (w 0x10342988413045e 0xc74190833b0a8a 0x46c2e884690b6a 0xd0c1de42db915e) (w 0x17c3dc809b081a 0x36c40b87f105b6 0x7040a08c43031e 0x333c4798207037e))) (q (q (w 0x11f4234840100c2 0x318c00783d30a46 0x8744f280170626 0x34ec130870e80bf) (w 0x1c943cd82d31c1e 0x5060c289d88137 0x1d9c04d86cb08c9 0x20a42da805f0ee6)) (q (w 0x318c007852308fa 0x8744f280170626 0x143c26a8b4e80bf 0x46c36d409b8a1a) (w 0x2c414b86dc831f 0x174441480bb081a 0xc7c19d800f07a6 0x26543f8846918c6)))) (q (q (q (w 0x17c18985e900ba 0x2794291801708fa 0x8ec1fe40bb843a 0x108c1f488910a62) (w 0x26c1ce80bb0826 0x16d402f85e900ba 0xf4c291847d1052 0x5c1898c63001e)) (q (w 0xa9a02ec21d13ca 0x17434e86ad0c4a 0x20a410e89e50a46 0x15fc215405d8ba2) (w 0x20a402fc69d0d5a 0x1bf205dc01708fa 0x1c6c38c86350da6 0x1c6c6fd87208477))) (q (q (w 0xb6e38e872b0dc6 0x304410989b5155d 0x1de21f4c0af11ba 0x25221fec75f054e) (w 0xbcc200c5d105ee 0x19340328cf90e2a 0xff4400875d0f36 0x20a42e8805d0fee)) (q (w 0xadc20042f388d2 0x86466e87051696 0x1db43b3863d00ca 0xb6c1f482f30e9a) (w 0x11f42e8882908d2 0x17405d87f7002e 0x21640e28acc8177 0x1fdc58242f3834e)))))) (q (q (q (q (q (w 0x47c2e8873c87d3 0x8642348a530eba 0x98c0e4829c8433 0x69c18982850d7a) (w 0x197c568876a84c7 0x2b44313429d8ec6 0x3122200c64b0c86 0x163420082190fea)) (q (w 0x11f42e88829053a 0x1a5210cc7f7002e 0x1ecc0d1429d8476 0x207c3fb82190f32) (w 0x124c38941a388d2 0xfa4131829d0346 0x11a405d808b05e6 0x1743fb801708fa))) (q (q (w 0x31c426a8d8c8177 0x87c18981a7158e 0x80c0f1818e8347 0xff210cc47d0fe2) (w 0x95c20642639052 0x63a12bc22f0a56 0x98c1c88257052e 0x9c1df8a830696)) (q (w 0x142c40484d509ee 0x8640cf81c30352 0xf0c2e883130fe2 0x2ec10f81a30136) (w 0x174234801708fa 0x131422684d8804f 0x9c10f80170626 0xdfc6a640278176)))) (q (q (q (w 0x17c3f8805d83da 0x174400088911052 0x1bb426f86608177 0x17c05d818f8e9e) (w 0x1744054882908d2 0x2ee000847d1122 0x68e3d188010f4d 0x2ee01380bb002d)) (q (w 0x70c0e68acd059d 0x397c0d68e4a8433 0xb4c16784d51262 0x86600b82190a16) (w 0x38dc038803102b1 0x4842ac805d1c86 0x20a428584d5168a 0x824448847d0ba2))) (q (q (w 0x32c26882c48063 0x70c0e68269159a 0x11a405d82190062 0x22442e880a9002e) (w 0x2fa018c0270002 0x1b14065812109a2 0x2a423e8829010e 0x82c00088910ba2)) (q (w 0x68c1c540bb838a 0x20a402f82db031e 0x2ec3f888910ba2 0x11a4018822b17ba) (w 0x2a4000801708fa 0x254a018c5d1004e 0x14243e884e303a6 0x15dc5ee8ae909ee))))) (q (q (q (q (w 0x16d410581c50456 0x131400b831308d2 0x193c20640bb932a 0xc8c48f83430a3e) (w 0x323c27b8bdd15d2 0x17c05d850f0a16 0x11f4414831308d2 0x22442e880a9002e)) (q (w 0x265426280270002 0xdc38840bb8062 0x5c18980310176 0x288427b831a8063) (w 0xe2c2ac4037898a 0x21c3628bdd0196 0x2ee00081c50456 0x9a42ac80cb09a1))) (q (q (w 0x8640e181cd168a 0x11a426a80bb0a1e 0x2a410480011122 0xe7401b85d1004e) (w 0xde00b83130062 0x2fc43a684670eb9 0x22441628469031e 0x13143f882c50f6e)) (q (w 0x1744054847d1052 0x5c01380011122 0xc41ce8915006e 0xb14699818e8177) (w 0x8ac1eb88911052 0xdc05d850f038a 0xc41ce891509ee 0x2a400b831308d2)))) (q (q (q (w 0xc601380010ba2 0x1dcc3b38c111001 0xde16d84350422 0x2ee37d87c90cd9) (w 0x197a05fc56b0dd9 0x68e12587c91002 0x68c375844905f1 0xb6c01b80bb017e)) (q (w 0x22442e8882900be 0x2fe2cb869e806f 0x224423480370b11 0x68e696869e806f) (w 0x20a429e886d1891 0x17c03884690ba2 0x197201bc829006e 0xda10cc757111e))) (q (q (w 0x1744054801708fa 0xde01880270002 0x321a131c4690d2d 0x282214bc91f18ea) (w 0x5c14282970a42 0xa7644884d0852f 0x26ac0f3804f09c1 0x151419084fd053a)) (q (w 0x32c20186070a62 0x224413184690b6a 0x174401380a90002 0x11f40188037052e) (w 0xa7601b87c7002e 0x1742778d9f085d 0x864038852d0746 0xa5c14e82370242))))))) (q (q (q (q (q (q (w 0xc401b820904c6 0x9c00080a91122 0x20a400b846908fa 0x80425140278ba2) (w 0xc621d85d10f0a 0x3424522820915aa 0x6bc2348087125a 0x224400b80270616)) (q (w 0xc410440378116 0x7346588acd0152 0x181c25284bb0392 0x6bc4488037080e) (w 0xc2c2e884690116 0x1baa018c017004e 0xde374869105da 0x2f1c32887bb0f3d))) (q (q (w 0x21fc2e8846f08c6 0x9c0188891006e 0x6c32c412188d2 0xdc090869517fa) (w 0x224401885d108d2 0x1bf406887ae8037 0x1c74371871b0cb2 0x48644885d10d2a)) (q (w 0x8066fe83fb0aed 0x152c3374209897e 0x86643f88291892 0x86610c887f0ce1) (w 0x1bb432a80930de9 0x174409082190df2 0x82431086471122 0x11a400d80a918fa)))) (q (q (q (w 0x9c18585d11052 0x18c200dc031002e 0x81c105821d05ae 0x4aa049c06100ca) (w 0x4862e8882919f2 0x1c143868bff0e1d 0x397404981210e0e 0x17444148c9110fe)) (q (w 0x145411d409390fe 0x1a5438d86fd19f2 0x1a1c00740938126 0x8745af80331962) (w 0x24c3fb81650243 0x463e81ab0412 0xc2c18984690036 0x6e0188017004e))) (q (q (w 0x1fdc0b281211121 0x9f434a40938356 0x4ae51187e08243 0x4ae0958c5702f5) (w 0x4ac43385c50eed 0x104c70a85d10242 0xf4c343849b081a 0xcc00781d10c6e)) (q (w 0x1744414846916be 0x32c469280930062 0x6ac10380610626 0x48600b80270616) (w 0x1d3a095c19111ad 0x315c433417b83da 0x237c511862c8433 0x20a40bd82190c02))))) (q (q (q (q (w 0x4f41584219903e 0x103408481330a56 0x4ac10c84131986 0x20c20e8339005e) (w 0x32c41038d250242 0xc42e884690b6a 0xc2c04981ab0036 0x48600b8313004e)) (q (w 0x42c08483bb0321 0x1294630840707f6 0x4840e481c7043a 0xc2c0d5801b0626) (w 0x4da090c017004e 0x207c1be83f500ba 0x1744414847508d2 0x9c18580930062))) (q (q (w 0x4ae09080170626 0x56c37180d10cb1 0xb1409b8bd90267 0xc4c2e182b706fa) (w 0x4de2b385d108ea 0x32b470e896314f1 0x4f631b8c491072 0x4f40c8cc2f0ee1)) (q (w 0x18409b82dd027b 0x2e14103863703a6 0x11d4234821d16be 0x6ac00d85d11052) (w 0xc4c013830b0126 0x4ac0188121002e 0x1a744b385628127 0x18dc0a0813d0d36)))) (q (q (q (w 0x74c1fd84850106 0x2a0465884a518c2 0x7340e582911832 0x11d42348093038a) (w 0x6ac01885d11052 0x24e00b80270616 0x16d416e82f71b59 0x18414788910ba2)) (q (w 0x6c0d582091502 0x37f41fd891f0a42 0x5c04980270616 0x1c94549881a8243) (w 0xadc178871b0e46 0x174441481210b86 0x2244189826d0526 0x318400d8209051e))) (q (q (w 0xc2c0d58093097e 0x1dc200dc017004e 0x6c3af874f164e 0x24c1048c1903a6) (w 0x9c185847508d2 0x4cc34a401b802e 0x1eec0ba40938ba2 0x116c37541218f92)) (q (w 0x322432841218242 0x844090812b8d22 0x174441484690746 0x118c44880bf0126) (w 0x17440548891004e 0x24e018801b0002 0x1ba438c87c90cb9 0xc423480930d36)))))) (q (q (q (q (q (w 0x1d72049c01b0002 0x2f1c32e40bf8892 0x1c409541218dd2 0x22442e882110242) (w 0x48623481a317fa 0x4ae35380710ead 0x405480930242 0xc42e884690036)) (q (w 0x11a46f88bdc8037 0xc2c00d84530152 0x24e2e88027002e 0x2b540f8822b1c65) (w 0x444888290d3e 0x5c185801b08a6 0x34cc2cb4121804e 0x8ac25283fb120a))) (q (q (w 0x11a456a81c5037a 0x48444884bb1052 0x114c00080310126 0x9c00b830b0036) (w 0x265465e817a8127 0x8ac287839d191e 0x1974068847f0c76 0x1a6c3a786e90e32)) (q (w 0x405488910126 0xc400d84bb08a6 0x20a42e880270616 0x6e00b831308d2) (w 0x9e00d8e59002d 0x23434e887312e1 0x2344013847d0fe2 0x6c03180170626)))) (q (q (q (w 0x18c3f886dc8063 0x6c46882cd011a 0xc4c26e802708fa 0x30ac6a64093802e) (w 0x132c64588af1562 0x9c23e84dd0126 0x23400b831311a2 0x322c69b801b00c6)) (q (w 0x6c468808d00c6 0xc4c26e802708fa 0x1740c74093802e 0x13541ce82030152) (w 0x6fc0e689550a1e 0x24c18082fd02be 0x8a4046846909ba 0x2344013847d0fe2))) (q (q (w 0x6c03180170626 0xe4437640318062 0x202427b87b904ae 0x214442f8129033e) (w 0x9c420e8b4f0406 0xf0c470892703c6 0x2fac14489b90136 0x11f43f880310002)) (q (w 0x23411488d1004e 0x5c18984690b6a 0x28fa013c01b00c6 0x1cf44c78439176a) (w 0x1aa443686ff1c2e 0x1374646881f1892 0x70c40b87f102f2 0x1fec40584e900c6))))) (q (q (q (q (w 0x2fac493841d0252 0x6a401385b50626 0x26e416881e30406 0x6c10d828905fa) (w 0x11a400b847d0002 0x32345f5846914e2 0x26e4168817900c6 0x410d828905fa)) (q (w 0xf3406440318036 0xce40178109081a 0xa84041841d07de 0x82465882071a4a) (w 0xc41858cd7170a 0x2fac189846905a2 0xa2417e80171372 0xc600d80010436))) (q (q (w 0x86c1858cd718f5 0x21d423c862080bb 0x236522843b074e 0x117c6cd8daf04ed) (w 0x6f417e82b705a2 0x15c41fd8539094a 0x23425f8d270516 0x160c21d80630c2a)) (q (w 0x14d4315408d88d2 0x1a9c16286ad1b36 0x23434d87910ac6 0x9c23a8469006e) (w 0x160c18580630062 0xde00d801700ba 0x158c3538a930d59 0x2ca046c69d0d3e)))) (q (q (q (w 0x2edc0c8409382da 0xc9404680930e0e 0x6fc0e682b7094a 0x132c1138da70602) (w 0x160c01b815f178a 0x9c23a846900ba 0x5c185801b0062 0x21dc3a740378c6e)) (q (w 0x1db202ec4750ebe 0xb3445785a110fa 0x160c1578077056e 0x82429c8521094a) (w 0x349c145857107f6 0x18dc18585b5097e 0x6c013803700ba 0x34ca03bc469002e))) (q (q (w 0x8fc166892b0312 0x11a402e80770262 0x137400d8031004e 0xde01b80170626) (w 0x158c3538a590d59 0xc2c01b869b0d3a 0x5c013847508d2 0x6c031805e806f)) (q (w 0xdc23e831309ba 0x98432b405d802e 0x89c1808131056e 0x16d40af8bc502da) (w 0x17e02e801b0062 0x112402f8aa5054d 0x18c646802708d2 0x11f418984dd0036))))))))) (q (q (q (q (q (q (q (q (w 0x81a02fc017006e 0x104c030821b10a6 0x125c511815b0152 0x197c0b680630f46) (w 0x2afc3b540778516 0x1d8c3b3865f00ee 0x1de031874d0dd6 0x1a2c054881b1a45)) (q (w 0x2afc3d088f117e2 0x2bc068816d12ba 0x1e6c336875d0f1a 0x11a403b805f0df6) (w 0x3234018802705d2 0xc4c26e801b00c6 0x17400b803708fa 0x1de42a882a6804f))) (q (q (w 0x9c3af86ed0ede 0x323426e803708fa 0x5c189801b00c6 0x20a42dd871c802f) (w 0x9e20987ee8037 0x1c52018c0db0179 0xde44586750596 0x1d32020c0410299)) (q (w 0x16445b6405d817e 0x1de107863c80bf 0x2360c2805b029d 0x141c28183a31b65) (w 0x1bf42c387268127 0x2ce1d1870e8137 0x354a05ec21f1b61 0x2fe55881ed0742)))) (q (q (q (w 0x32632882790d55 0x1ab2084cde505fd 0x15b429941219ac6 0x16d458c823909ca) (w 0x18ac0eb88a08253 0x646908c790152 0x4a4660401980c2 0xf4c305830b0a6e)) (q (w 0x4a600b8b190472 0x4a434a80190d25 0x1a9400b806312da 0x3841438af88033) (w 0x44c59686748263 0x183a089c8990e0a 0x38ac3754133874e 0xe64025891a826f))) (q (q (w 0x30b209ec7cf106e 0x2bd20a0c005002e 0x5c2db414d8a26 0x320c1bb895a82eb) (w 0x5ee2ad8d1882f3 0x2c611c80b1107d 0x63e23e858f0c25 0x6462d7816f0bb1)) (q (w 0x5c1e684230815 0x1cac03880ba8347 0x312205dc6ad0eba 0x16720d4c1d703ee) (w 0x5c4c241cb8b7a 0x86600b8dc68413 0xc8a11dc35d16d5 0x224211fcb67069e))))) (q (q (q (q (w 0x5a40ad425780c6 0x98e22485b882d3 0x1de2138cd790f19 0x9de38387731af2) (w 0xc3038267152d 0x23620dcc4c30372 0x11c400c4267803a 0x389c063814b0aca)) (q (w 0x95c054886b12da 0x1fc0c98b2b06e6 0x10a4212846d00c2 0x2d0c5cb89dd15d2) (w 0x39419a853f1772 0xe0c28e8469062a 0x660318007000a 0xebc0038ae90629))) (q (q (w 0x104c18a40198032 0x1f14031882903da 0x9920dcc1b90032 0x1474545427d9c32) (w 0x6430288290706 0x9f4134428f80c6 0x39429f828f04fb 0x6e40f988c500be)) (q (w 0x11a44cc8c488373 0x20a41c1851d0372 0x9f429f41b980c6 0x3945a1427d81ca) (w 0x6e60dc8079051f 0x22b401480950731 0x11a418a80e5066a 0x6403f81b3040e)))) (q (q (q (w 0x1c1c12787788053 0x14435896d04fa 0xc54072853f08d2 0x147401480a90372) (w 0xeb40f640298706 0x2ee420989010c6a 0x1c9438e831501ca 0x18c41480070052)) (q (w 0x10a418a40198032 0x266200cc01904ae 0x22a2014cdc7002e 0x15fc33640958006) (w 0x88c66841b98cbe 0x15c5908052849f 0x15e03a897306b2 0x19a2051c4130145))) (q (q (w 0x734250425789de 0xa460f18bfa84fb 0x9ea14bce230d4d 0x174c2f98547019e) (w 0x90c0ce85df0332 0x1bbc0ed8945014a 0x222410a86e50d5e 0xafc40e82bf0b16)) (q (w 0x116415f82e105e2 0x66617081570b7e 0x11640cc8d7302ad 0x66615f85bf05c2) (w 0x76e11e8a390a61 0x85624f897515d1 0xc8c1a1896b0971 0xc8c492801714ba)))))) (q (q (q (q (q (w 0x5e45748a63140a 0x24120bcc4b7093e 0x23543914243838a 0x19f42e580710496) (w 0xac12488910176 0x16bc05482930a9e 0x10a4105847d192e 0xac0bc8243042a)) (q (w 0x5e425b8ae10a9e 0x5e410f854f0056 0x337205dc54f0056 0x192c3948d2f02de) (w 0x1aac12482250446 0x856105854b0176 0x6a4432822d0221 0x9242d485a51a5e))) (q (q (w 0x2a43c9820b0d56 0xac23e80bb0b5e 0x12ba088c54b0a9e 0x442116c865045a) (w 0x5c44334111842a 0x261447142158492 0x7dc116424b802e 0xac1248d2f0496)) (q (w 0x2ec35582930a9e 0x16bc054820b0a96 0x6f60de8bc083ef 0x47c0de89690eb5) (w 0x192c394816f14f2 0x4440fb82250446 0x2ec35582490b5e 0x245c43341118a96)))) (q (q (q (w 0x152c3c983551a5e 0x5c4c2824914f2 0x29e408f854f0056 0x152c05d86ab0492) (w 0x6f61268d6482df 0x3a40b688c30cd5 0x1aac124815f10ce 0x5bc3ad41f78a96)) (q (w 0x2d0a116c54b0176 0x2204191424b8046 0x8b425d8b0884f7 0x219c5e28a3c845b) (w 0x16bc1d783b70f72 0x152c3a386ab0492 0x153c015847d14b6 0x4441168a79023e))) (q (q (w 0x9242a580bb0d56 0x4464b78a290196 0x1aac4338d9f14d9 0x11f43c981110eb6) (w 0x29e42a5854f0056 0x44612480bb045a 0x3a46ff8b070eb5 0x8540fb864b0152)) (q (w 0x1e4c23a86ab0b5e 0x2ec53c854b08fa 0x8b42a7802b0492 0x8566a7839883ef) (w 0x5bc3ad833311ce 0x29e408883cd03ee 0x153c0158249002e 0x152c05d87470d56))))) (q (q (q (q (w 0x44609a85728177 0x4d605481a90e41 0x5be2b98a270a65 0x2a20d4c58f1ad5) (w 0x237403e86a30b8e 0x15c1cb82130ede 0x5c2d783af06b2 0x2ec124854f0056)) (q (w 0x44420541f78aa2 0xc8c088c3cd0a82 0x5c2c7835d1226 0x5bc205422d95d2) (w 0xc2c59883cd0a82 0x7dc574822d02df 0xa4c2a7802b002e 0x2ec3f885510e76))) (q (q (w 0x5c0b741f78492 0x5c088416f95d2 0x1f3c50e85fc8223 0x163c08888e70646) (w 0x44639d8ae902de 0x13dc28681ff03d1 0x5be1d781a906ae 0x2f4114820b0269)) (q (w 0x16942588569100e 0x15543c685a90b5e 0x4441d7801702de 0x153c01582930fe2) (w 0x15440fb80bb0492 0x5be2628918826b 0x7dc08883af026a 0xa4c2a7802b0aa2)))) (q (q (q (w 0x44612480bb0fe2 0x2ec124816f0fe1 0x237422480a2826b 0x9243b781350f1a) (w 0x240a051c5510176 0x28c0af81a99be6 0x1fc43b781350852 0x28e2a880bb0492)) (q (w 0x57c12481a90fe1 0x10841e68802826b 0x1c820d4c017063e 0x1fc42a881830bda) (w 0x1e34224842f0492 0x84c3b7839d0b4a 0x1fc408881a9191e 0x1cec051854f0056))) (q (q (w 0x44605d85510492 0x104c214813503d9 0x1dbc1ce85a50222 0x2ec3f885510146) (w 0x92405d88dd0492 0x10a42a888448147 0x1fc205dc2490fe2 0x2ac2088c249123e)) (q (w 0x112408884130176 0x92446e85a50ede 0x1dba05dc5510f1a 0x30442d485a51c42) (w 0x1e3412488dd0146 0x15542a880bb0a72 0x153c01582490b1e 0x153c0ba802a8177))))))) (q (q (q (q (q (q (w 0x35e441740bb8176 0x9ea088c82d0c06 0x384c38d41358666 0x28a41e6813482eb) (w 0x28343ce41e9802e 0x20a43e641f798d2 0x1e4c2c580630e52 0x174435581570196)) (q (w 0xafc3d0421380c6 0x1daa114c0630e52 0x8a4109422d823e 0x3122109c6ab045a) (w 0x164c148422986be 0x18c46386f6845b 0x16cc076427b8ba2 0x1eb2015c27b0056))) (q (q (w 0x743ec427b8302 0x1441b042918046 0x1b0c45b42938736 0xabe666850e853b) (w 0x1dd2158c1c912c1 0x20a459a402b8056 0x306415642c585d2 0x1ca460c80fc8597)) (q (w 0xb2c11785170a76 0x6d42bd822d08ea 0x8b603181e3114e 0x78c0da81c50405) (w 0x218c116872a85a3 0x8dc01582d101fa 0x78c1658063036a 0x7240e68d3c845b)))) (q (q (q (w 0x24e2165c1b5182e 0x1902168c2cb045a 0xb4469e828510c6 0x8b437e82cb0136) (w 0x26e03186c71052 0x8b604d84831a2d 0x326c66c842d18d9 0x8b415582a10552)) (q (w 0x120c40a81b50e2e 0x8b603186c70136 0x120c116827d0559 0x18c36381b50136) (w 0x26c36384830766 0x3640b4422d80c6 0x20bc11c883f0196 0x96403f807d0d2a))) (q (q (w 0x36611680630d8e 0x22140108a890105 0x18d406c86c7039a 0x87c69e402180c6) (w 0x18c36380210107 0x1cac43886768043 0x2f3c00f84750dfa 0x80c65881d3105e)) (q (w 0x26c39186c7036a 0x7e0318725045a 0x18d439288291325 0x80e192836682d3) (w 0x1b1c1058169110a 0x36438c80210e4a 0x107400f80630c6a 0x18c31a80d90042))))) (q (q (q (q (w 0x80c1998718803f 0x18d439281c9110a 0x1b1c0da801f040e 0x7c103821f00c6) (w 0x7e03186c7036a 0x1a5419980650e31 0x81c03181c9110a 0x18d400f81b500c2)) (q (w 0x1b1a00fc0630d8e 0x8600f8063043a 0x2d7c417823903b9 0x8b400f80211962) (w 0x18c38b86c7036a 0x86084802a803f 0x4f206cc9850055 0x2e420541098666))) (q (q (w 0x22ec219851882d3 0x152c29d82311092 0x111c42541dd8b02 0x9840154203888a) (w 0x192c032875a845b 0xc4c18789508463 0x192c0b8877684b3 0x47c06b42618d56)) (q (w 0xa862c8802a81af 0x20a2154c96d0055 0xaae1f38b831c3e 0x1cda156cca70815) (w 0x2ba42f642cb8bfe 0x2552165c8290596 0xaac16584f7098a 0x82401542ab9052)))) (q (q (q (w 0x2e0c15583e68413 0xb2e5b486ea8557 0xccc30e804f16d5 0xa4a168c97b08d2) (w 0x11a419a807f03c6 0xb4c1258dca85a7 0xaac624424b80fe 0x92e1258e2685a7)) (q (w 0x1aac1c1851d0eb1 0x1dda16bc10f11f6 0x1aac16b868902ce 0x6dc1684167824a) (w 0x115c4a8879285a3 0x13c4b6802b0902 0xaac3c583830a3a 0xb5c125861c85af))) (q (q (w 0x1474076424b85a2 0x18740b387ff0706 0xaac47d8db500fe 0x92e234824a85a3) (w 0xb5e49888870fb9 0x6c40db87ff0c39 0x6de6da82d10fe2 0x1fc0da8b490c39)) (q (w 0x6dc49882d70fba 0x92a0dbc2d11b6a 0x8a20b3c1b702ce 0x18dc11441b78556) (w 0x5060a0802a8453 0x2f12125c2ab054d 0x8a2153c1771b36 0x5f414b42298556)))))) (q (q (q (q (q (w 0x1a54356862b0d26 0x1cc4d3417d8ca2 0xb46155886e852f 0x169a16bc2ab0d1d) (w 0xaac53442db8556 0xb86298802a85bb 0xaa174c5330055 0x11f401542ed8b1e)) (q (w 0xbde3fd802a85e7 0xaa17cc5130905 0x149401542fd8a56 0xc3e293802a85ff) (w 0xf5217ac2ab05e9 0xaac0f6431b8a26 0xd2e1558ab083db 0xaa1a7c3cd0055))) (q (q (w 0xf4c015436187a2 0xdce294802a86cf 0x14121bec51b0055 0xaac2d1437f8556) (w 0xe8615585028723 0x10ba1ddc2ab0b3d 0x144c2ca43bf8556 0x8de11b802a879b)) (q (w 0xaa1e8c5410055 0xaac17842398472 0xf4e155850685e3 0x218a1eac2ab1039) (w 0x144c24043d78a26 0xfa6289891c87cf 0xaa1f7c9ab0055 0x144c55943f5925a)))) (q (q (q (w 0xff6531802a87f7 0x24da200c2ab0c81 0xaac22044038556 0x10ae2898af2880f) (w 0xaa1ecc3d90055 0x144c3f6442f9306 0x10d61558b0e8867 0x2bc221cc51315b9)) (q (w 0x144c63b443b8a26 0x11365be802a8883 0xaa229cc070055 0x351c01544578ac2) (w 0x117e28984f288b7 0x1162231cba90055 0xaac23944598556 0x119e155895c88cb))) (q (q (w 0x166a236c4990055 0xaac255446f8556 0x11ce15584b488e3 0x37ba23ac5130fb9) (w 0x144c39644798a26 0x120628985dc88fb 0xe3a241c5131b21 0xaac3e6438f8556)) (q (w 0x125e272802a8927 0x31ca24cc5130f85 0x144c30f449b8a26 0x128e5a3802a8943) (w 0x345a18bc2ab062d 0xaac4ac44ab8a26 0x6c628981b0895f 0xaa00ac0150055))))) (q (q (q (q (w 0x144c5cd44b19c9a 0x12e6289880c896b 0xaa25dc9310055 0xaac25344c3982e) (w 0x132e2898dc6894f 0x11aa1e4c5130791 0xb9c015446b8a26 0x66e0cd802a85cf)) (q (w 0x372268c51310d5 0x1b4206ec2ab0a26 0x144c15244d98556 0x1376305802a854b) (w 0xaa02fc05f0055 0xaac05f4017802e 0x12ce15584b2817f 0x24a094c1290055))) (q (q (w 0xaac67a40938556 0x63e0c7802a89bf 0x9ea11fc23f0055 0x76c015427b8556) (w 0x95e155825683b7 0xaa0f4c1e90055 0x2c401541a38346 0x138615588f48163)) (q (w 0xaa0bcc1790055 0x144c076402b8352 0xaac01040ed8556 0x9dc38e40218a26) (w 0x38421482ac8353 0x16d4143884109a6 0xaae2a682d284ef 0xb4a156c54f05a5)))) (q (q (q (w 0x154416944e5853e 0xe4227ec5fd09e7 0xe741df450389d2 0x141e0d882d28a0b) (w 0x1d8a284c47905b5 0x15e42748c5d184a 0x142e2bc850903a6 0x142c2bc8a95036d)) (q (w 0x10a4073450b89ae 0x14560d881b68a27 0xbe42bc85179afa 0x146626b84f90a16) (w 0x146228dc35f0151 0x135c17c84f91362 0x29e4169450b8a16 0x7ac54481ee8a33))) (q (q (w 0x147e26b84f90542 0x147c1af85790a31 0x317441c45198a16 0x13a42bc82d3195a) (w 0x147c1af84d703a6 0xddc05e85190a16 0xa840f584fb09f2 0xb6a0f5c4d70a16)) (q (w 0x4bc0a742db8706 0xcfc1d040ad815a 0x1534233433f86fe 0x135e1d281ec86ff) (w 0x141a27dc0ff0131 0x1a42283c4cb0f3a 0x5c4348450b82da 0x2fac37145198dda)))))))) (q (q (q (q (q (q (w 0x14643184147828e 0x142c3764147828e 0x52285c1470caa 0x359437d45198362) (w 0x1a0a28fc90504da 0x46c16945218146 0x2c00689568a47 0x32fc3b74525800e)) (q (w 0x20c40b886228a4f 0x14ae46382ac8a53 0x1bea0bbc1770d3d 0x1bb428584131b46) (w 0xbe01781028a5b 0x34a2297cd9f0eed 0x2434395425984b2 0x151c1694531806e))) (q (q (w 0xa8400b85b68a67 0x14de14388168a6b 0x20c229fc2cd0601 0x1fdc03a854197de) (w 0xd3c4fd836a8ab3 0xc4420282ab0552 0x14742fa804b0052 0x1a5431581830706)) (q (w 0x2d423486a300c6 0x22cc1fd455b803a 0x9ec35583330972 0x12c41b862b1a56) (w 0x147405486950bea 0xe0c00e846907f2 0x18c05a8d210ab6 0xaa4173836a84f7)))) (q (q (q (w 0x60c2ad83f904f6 0x17d431580630d2a 0x60e05a801d08d2 0xa9213dc02905b5) (w 0x28141e2807513be 0x151c35186ab0212 0x1722084c4690a9a 0x1a5401483830a3a)) (q (w 0xf8c08480630d3e 0x17d418f8321069e 0xc441fc80b5062a 0xa8e23482a28213) (w 0x5f423487d51199 0x144027831b0976 0x42415180e100c6 0x2d41fc83150bea))) (q (q (w 0xe6a0bec311080a 0x11a40be869f0306 0x1f541ca4183880a 0x5f40c182e780ea) (w 0xc5420285f50212 0x42605a831107f2 0x24a20bec4690735 0x18403a882f0e8a)) (q (w 0x32c1c1851d02fa 0xfe418a8063016a 0xc4414c417d81c2 0x60e1fc8315016a) (w 0x60c05487f7128d 0x18c06583830a3a 0xe6c030810902fa 0xaac154417d88d2))))) (q (q (q (q (w 0xe0c28e8643027e 0x3f423a41838052 0x11fc0c142998552 0xe0c28e86cd08d2) (w 0x1474366418380c6 0x42403187f70706 0x25340f443958196 0x2cdc16941e9854a)) (q (w 0x97409f82a908d6 0x246c1ca81e908fe 0xc441c1851d0306 0xe6403187f70052) (w 0x2d408483f9062a 0x36d20c1c4690196 0xc54188800f00a2 0x60c05480b507f2))) (q (q (w 0x60e1c1817d0a3a 0x184025838b105d 0x2d406587f70306 0xfe418a810900c6) (w 0xc44007418382fa 0xa9605a83f9062a 0xb4a1c5c2ab0e15 0xd3c1f1891f08ea)) (q (w 0x14741cc87d503d2 0x11a401483110706 0x60c03a825d07f2 0x203c385425d854a) (w 0xb4c2a682990ec6 0x32c1c1851d03d2 0xfe423480290622 0xc5c06e41e9869e)))) (q (q (q (w 0x7a44bf81c30aea 0xc5423483830a3a 0xd3c17c83e307f2 0xc441cc87d51122) (w 0x384234810900c6 0xd740c1807504ba 0xfe418a800f02fa 0x52a06ec0b50622)) (q (w 0x2062084c045009e 0x101406e417d830a 0x60e31b82d281bb 0xde29880370df9) (w 0xefa0c2c7b10e51 0x99a0f4c63f1c06 0x99e224825d8a0a 0xa662db822309b5))) (q (q (w 0x1a44328826f0d25 0x64c5c5860f0d2a 0x32c148812f0532 0x39c00e8003178a) (w 0x326412e412f816a 0x32c09f425d8d3e 0x3740738bc504ba 0x2a44d08469016a)) (q (w 0x1f3c1cd88b3025e 0xe0c28e80e7003a 0xf9419080b501ba 0x101410483fb07c2) (w 0x52a097c46907f2 0xefc651425d830e 0x20c43d7883284df 0x2c4c09f80a90476)))))) (q (q (q (q (w 0x4fe23483830a3a 0x20ac1ae83630735 0x11a41c1851d027e 0xd742828392827f) (w 0x4fc34f8c990bea 0xfc12e413f88d2 0xfe1ae839b008e 0xfc11dc5290be9)) (q (w 0x37c09f87f702c6 0xf9405a80cb025e 0x101410483fb07c2 0x349201fc46907f2) (w 0x132c16d412f8622 0x99c15686fa827f 0x1bb2133c3830a3a 0xe0c28e8267055a))) (q (q (w 0xab437542678996 0x132c1c1851d04ce 0x37409780e70412 0x4fa097c469016a) (w 0x4bc06e850b0a9e 0x11a401f8b170412 0x13cc351403f880a 0xfc31b80dd0d22)) (q (w 0x4d2097c3830a3a 0x4f432987e3129a 0x11a4188840507f2 0x1fdc15a836a827f) (w 0xbf4169884d15ee 0x13c1a68b0905fe 0x1474485813500a2 0x239c34f84690706)))) (w 0x146188834f0faa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14966702233),(9,1012658830855564870146263875615),(10,14832746610),(11,1826930),(12,136903090692231),(13,58033051459898631285628953),(15,127005874454574),(16,128650981564478),(18,53332219789342),(19,977349845126438944),(20,123),(21,1121522765348323442),(23,6789122479188201341063),(24,7748434236364347834515),(26,62871558931738411075223692),(27,105565599793213),(29,106115489800337),(30,34730016632954332886450009156426498184),(31,129206777929879),(32,66497856892333821558685842),(40,2576030109457934588667550079357300725835554846),(43,8191291231262745960587),(46,113256207982670),(47,13893066866),(49,1581239),(51,549505682912321598),(59,648567828727078959),(65,1085494516138827951),(66,113261375783055),(67,12282372246),(69,14966775961),(70,66498484090637877469454481),(72,1116992771334078526),(73,72544183180907899177934896),(74,8634008573885799587975),(77,1058472918306521134),(81,132499137585207),(84,11677450286),(85,8117432186925086769185),(86,66497856892333821558620298),(87,126456052023415),(88,8523220017003292156018),(89,8855274878243026100282),(91,8486502173637977514081),(93,126451823632439),(94,136905372598447),(95,1010196854678518973768973959200),(97,128656887890123),(100,1116976274834137118),(107,27505977261052075478081558),(108,15772401778),(110,116012369764503),(116,136352327729185),(118,7919788094),(122,1053955572166819920),(126,1121499123901980838),(132,8117481711128026448011),(136,594269252683394874094970593312),(137,102265050619931),(138,1053955574985883744),(139,117570471193471488694116358),(141,1523835),(144,797172872132165662),(145,481918149437284378),(148,1053956124540297330),(149,1080977167783157775),(150,927784408554381371),(151,1035943926664716318),(152,75264229494202588986794137),(153,837755294745616406),(154,69823657391990495759581326),(155,837769589873172507),(158,69823657410005444494672066),(159,8523350641187184894090),(160,1035941174060408946),(163,100065826226209),(166,1121528812863561843),(170,113262180548635),(171,279240771163602966),(172,279240771163602958),(173,279240771163570190),(174,247715023680618510),(176,321265106447908639050821812313487859351688),(177,10470162465),(178,12886179873),(179,9150517408498885935224),(180,999917874935152787),(183,136905372664016),(186,58033051536480717282738208),(187,85772107784222),(188,1121528813869990002),(189,13282191719156867989543),(190,66496713050082214595928203),(191,12483256416),(193,15704440894),(194,9150449853951027978262),(197,1117014766331551840),(198,999912929817378960),(199,1058472916428152946),(200,4390617849359256207377),(202,2089335797133173826439968242941962),(203,1080992567254974560),(204,3691708065215589379378009461702673),(205,6936818045460558168178),(206,1819509228529090594),(208,62871780292669494613074056),(209,117108257243250),(210,1324114369164140550),(212,8855301948770064130080),(216,136351656632435),(219,999542),(220,10201554968),(222,37783322480813119646203927),(229,4612235521360850067548),(231,102264984453263),(234,4462667441652123926058495919726737),(237,619044981197912983226559905906),(238,37783396492986988374745143),(239,4612217493215559245855),(244,79170206171152),(245,138004615774379),(246,53332220182560),(248,761886),(250,36874451373274354178801679),(251,100067236380735),(255,4787230567801684267853193982386351),(256,9187523510829466452143),(257,117269494288334069109948482),(260,1925234),(265,9150639003486109786144),(266,549708249223172612046008352799),(267,1117019163639889982),(268,1826939),(276,1917046),(278,619007802780847642612710465567),(280,9150512881256066441231),(281,11289920813158069854226),(283,102816619585650),(284,100617327632498),(285,657604719695413281),(287,8671010165468115255410),(288,355825057190502431),(289,1121528813870317745),(291,67103352657658782212120650),(293,68727396327486),(295,1121528814071455919),(297,517946396499173398),(299,302093943761077183414962348064),(300,1058449279075877039),(302,66498041229166870657138828),(303,106115221479584),(304,136349106503713),(305,4612231017211466883163),(311,56218445222861367884898326),(312,69517404051404735983771680),(315,1130540408151400601),(317,1695862),(318,127008761127078),(319,3947959048583153762335),(320,85772107784223),(327,113811735560327),(329,8634076139426088837262),(330,7083837987118360289294),(331,61057211016662830317445259),(333,549489738181656602),(334,136129065463146919049809389030130734678022),(335,126456051982451),(336,16845856882),(337,8892285520461749043339),(339,1121502420288675873),(340,14899699826),(341,67077927657534),(343,1085481871218172046),(344,15503769777),(354,292766964819157017),(357,6863008480241096318998),(360,67077927297079),(361,8188248126),(362,5050916748228279694518374927654944),(363,7919788091),(364,508942495175229478),(365,13892534390),(366,67078329974839),(367,70728875764892618084179994),(368,1126034061355532402),(369,56220658985295144712355872),(370,6862747272012464644121),(371,64080706301457851414093963),(372,1099002567986659442),(373,114363102478478),(374,16846250098),(375,571986937804114269992246542368),(376,292768064666533920),(377,129208120270962),(378,292768064398032928),(379,7158178972145177116786),(380,15705333875),(382,124808731189362),(386,1468229558448218118),(389,15705358563),(391,138003944464498),(395,9150621010532305518689),(396,36876185511350615042121759),(397,116562393710707),(404,1621361843598311496),(406,1121523315976560841),(413,1035941177416278150),(414,43985767317518),(415,297139765567851494923754111010),(418,999920627405652118),(419,1049465170840576134),(421,53332488683552),(423,14295916658),(431,63),(432,117112149532786),(434,128656686538890),(435,14161174642),(436,1080943078694838302),(437,72542633564350756988125214),(440,1085481873164558512),(441,138002870722674),(446,138005152686194),(447,63228831555643),(451,481935193277063238),(452,43985767284750),(453,8486340010515011977274),(454,72544182690003443488702478),(455,74962256289212361784475745),(456,563017030879117372),(464,62129655578672),(467,1523775),(468,127008090218646),(469,1040455772025577647),(473,127008761045162),(474,7084031653450363699214),(476,436899747295928352),(477,563017031416119356),(479,53332488618016),(480,131955422773392),(481,117112015798416),(484,136904768422003),(485,1522279351851835410),(486,138004414283891),(487,999917878827737235),(488,136905641074802),(489,62129386946608),(490,292766965087731744),(491,1116998268691046464),(492,1062978720179503218),(494,508960090112655377),(495,941318849084194848),(499,15436898419),(500,1121523865061326963),(502,68727597850686),(503,8670811988389457387634),(504,614074480144479855103802032160),(505,73752592536779443454320793),(506,842273746773524594),(509,999917878760751219),(510,9187564043225643262066),(512,8188248123),(513,563009333156601885),(515,66528171745342),(522,878307482668359705),(524,16711999641),(526,113259563843727),(527,680079280008585230),(533,9187564043225978830963),(534,127008761110705),(535,129208120033394),(536,966686),(537,136903090839667),(538,436899747497443360),(540,6863013045421294633075),(541,1121523865396904051),(542,136901010063393),(543,12885639201),(544,136901547057267),(549,66498004466286411235147924),(550,1117016964952678514),(553,1126036261452529778),(555,842274297670066290),(556,7919722555),(557,137455598067826),(558,544988886527975456),(559,136904701386867),(560,3579078210303484485654),(561,75566202600093828680663154),(562,8389574715),(563,7919591483),(565,1121512318041210995),(566,1058472919582457970),(567,292766964349526048),(568,1004403328727646255),(569,67078330310718),(570,136354877857907),(571,116010826260627),(572,1035941171979771982),(573,122060086124691),(574,1117005965272440910),(576,12483256435),(577,837770698043023475),(578,124804368777350),(579,4390834055680904208416),(583,9224435015573210218635),(585,453131393597983050157349142554),(586,6419876808651683659807),(587,101167351881842),(588,122055388356723),(589,7785363769252576936051),(591,136905372786883),(592,102262836715550),(593,9150427313963866833010),(595,64878904303678),(597,1040455771220271219),(598,508966138433773641),(599,571983612963129057768741756960),(600,1040434330541809778),(601,126456320933984),(602,136904030486643),(604,9187564043225643245683),(605,842273747041992818),(606,5571353609455878275103),(608,8523368653936024666248),(609,1058473471284396146),(611,1035930181091385402),(613,1007731),(614,1085494516071473297),(615,136354878374010),(616,119311172780147),(617,136901480038553),(619,436897547668422673),(620,128655343665214),(622,8523395674982824697970),(623,563003285842821152),(624,508966136890007599),(626,1035927978041565246),(627,837755294745616398),(631,299617459219596615550576746528),(632,70729761370772379223457818),(634,360331405596942367),(637,537328847096122236276697055372),(638,69518621698681124778655799),(639,941311152100073542),(640,8633724797622929457199),(641,1067421839351578684),(642,114905475416096),(643,1116992773884370998),(644,1035941172181098574),(645,12214255649),(648,122059280818311),(649,9187455929892188864646),(650,136351656657011),(651,72846414748463674797539443),(652,1117014217448669303),(653,1425454),(654,639039),(655,5050916748231637384730914582872096),(656,9150670530336930062391),(657,12483215422),(658,13087801377),(659,126456722931745),(660,5387097863744825597983),(661,8188223543),(662,14564114486),(663,16643981405),(665,67078330409022),(666,1532018),(667,136904768413849),(670,1035941176207663182),(671,869297544232173725),(672,864771402066083873),(673,8117432186374928293921),(682,1053968768856678506),(683,999917877821104281),(684,7637816817918155997217),(686,4169401059855294529565),(687,2535603294399629561840217857720351),(691,1116998272919207993),(702,563014832191529022),(706,58035154474294176209395738),(716,999917877820973194),(725,127001244287006),(726,914281307998478367),(728,127001982623774),(736,549505682576826430),(738,549505682912059454),(739,3579078210304491118609),(740,549504032235331646),(742,14351864145614343323654),(743,563012083009683516),(744,1572927),(745,14942159955973048975366),(746,15089733908562725388294),(747,1842027226665943074),(748,2287607951916737445905),(752,14499591248083033849922),(753,3187015),(754,463901001410535438),(755,3350823),(757,7600923351755667136544),(759,70728875625310719335432246),(762,80273610948638),(763,29319808698818789357379609),(764,1121528813870375063),(765,14942313105852063088706),(766,1035908187906162790),(769,1080944184179867760),(771,124806851911818),(774,297135835857880420980431011864),(776,475414917845687994584991531039),(781,136905372401817),(785,657604719695413264),(786,129204831051806),(788,56220806275486318885855246),(791,3914903717651302888866689732313119),(795,1917051),(796,3579078213603831308302),(804,9224457533572756652237),(827,68727396507707),(828,414381198463688735),(829,432381302315286560),(833,1116994974384054330),(834,1080977166776401950),(835,6789108968389117878408),(868,1040453573807628423),(871,75264155599128906498711686),(874,797195961876471822),(875,72544183180912846174797884),(888,15704481907),(926,3579024168757156331537),(929,481917598876090382),(948,3948040130970779901969),(959,132506654998704),(964,66496823744058005826723980),(975,67078128672830),(977,819738701105192983),(978,1080969473349263407),(980,121510599205058),(981,999912930287362190),(986,837722313356206107),(988,119310703411353),(990,436897547735801887),(991,1035930175721955355),(992,113262583201825),(996,292764214429425678),(997,14966014030),(1000,119311240405195),(1001,8191331766408306016398),(1002,954878033860771985),(1005,828762948495417479),(1007,508942495779250208),(1010,644050482989621270),(1011,481935193277063182),(1012,999911280751091847),(1013,12483256427),(1015,563003285842886688),(1016,136354878374007),(1017,752127529204310030),(1018,136354877857822),(1019,12886081569),(1020,105565599522880),(1022,9261202387537900388491),(1026,8855274904082622922784),(1031,409860003831472150),(1032,62266394888008314709786656),(1033,4612167954171159003215),(1035,136904768422041),(1039,131955220938833),(1041,896275155826376783),(1042,3320792277422692532268),(1043,37782879903088132489699359),(1045,80273610948698),(1046,80273610948732),(1047,864771402066083904),(1048,80273610948704),(1049,837749804301860922),(1051,127007553347786),(1052,1117005969500332110),(1053,1085496168627699853),(1054,819735405792378934),(1055,1040432131183337622),(1057,122059683815566),(1060,563016481593065532),(1061,14315123807345938333762),(1062,136347428249630),(1063,136351656632350),(1066,1080966172666748955),(1069,14899765398),(1070,7084342435913606955041),(1072,1121524412534620214),(1074,1116998272918937664),(1075,136351656632416),(1076,8191291231262276436107),(1087,15704998011),(1088,999912930488664206),(1089,136905372663991),(1091,1040432130981970062),(1094,648580475258642513),(1096,12886147105),(1098,999881590447358086),(1102,1012654900665982928595003260938),(1103,136901748514951),(1105,72544183090809514660061227),(1106,4612194984014522097711),(1110,72543740508641409404895374),(1111,1278045),(1113,131955691233424),(1114,8523395675534191108231),(1115,123314123386405014953541657),(1116,563014831117656126),(1117,517946946456313882),(1118,6494024117452704669832),(1119,131949583581246),(1121,106114617442457),(1123,516151),(1125,7969930299079227023496),(1127,3948013091778883608607),(1130,481917598943272974),(1133,309521886523486868735772811319),(1134,126456051982426),(1139,1085484072456282306),(1140,1116998272918962240),(1142,8855491059272215289915),(1147,1080993118353318058),(1148,65289410557456870878118033),(1149,11745443982),(1151,7121163868116389822600),(1152,954876933476327559),(1154,1121528813870317752),(1155,999917878425231510),(1157,127007486197902),(1159,128655343706208),(1163,563003285842771994),(1168,136903694753952),(1169,1058442130840731787),(1172,684627416971264024),(1175,414381199000559647),(1177,8892285521560992071823),(1178,1080992561818869856),(1183,131953878589552),(1184,1121528814205984976),(1189,1117019164310954048),(1191,4464404833902378024992),(1197,1121528813870252208),(1199,869298094524833945),(1202,8634076139426088566799),(1207,127007687565462),(1210,1121528813870244045),(1212,4612235510914348630090),(1213,127007485812883),(1215,15503999183),(1216,15503999174),(1222,37783396511001936975593504),(1224,783718148544528398),(1228,1818747),(1231,122059884773465),(1232,15772401851),(1234,74961592125354319019557047),(1242,4612194978517701885969),(1245,486447588594638895),(1247,869297544769020057),(1249,896278454763905098),(1255,111612913737874),(1260,7969714102104837218440),(1267,109413756493959),(1268,7969817686545534206097),(1269,4169450602749730758703),(1271,481918149437243418),(1274,12483256350),(1278,136904701657304),(1280,136904701657271),(1281,819708464737247286),(1282,1121530463808970968),(1285,106115489833113),(1287,3947959051882494025745),(1291,914299450343251994),(1293,680077630741143578),(1297,508960090113040416),(1298,508950193568473105),(1300,127008090243279),(1303,136347495628832),(1304,4464404833902377828377),(1310,3578947591070816616470),(1312,4501442453732627988506),(1321,4612122903329330561056),(1326,1085496168627699916),(1328,15089999657227778498594),(1334,3948017612972643278879),(1335,9187564044875917402320),(1338,1040453573807358087),(1340,136351656632410),(1341,128655343706227),(1344,101716570980494),(1348,132503433502859),(1350,1080977166776803358),(1353,4612194984015663161404),(1354,1053968764628787306),(1358,66498742345056558871937164),(1359,122059884716167),(1363,8597155617033971507350),(1367,126456051982432),(1371,8633913996085943459883),(1374,1040453574210011271),(1378,9224453029972793704618),(1387,508960090381475872),(1393,127007485771918),(1395,9224457533572756660429),(1396,136903761952962),(1397,977334450822586399),(1398,1117006520397512823),(1399,1040453574210281607),(1403,1121523865061171353),(1405,9187519002281566986393),(1407,4612230989720588820512),(1412,127558852821199),(1413,127008761045127),(1414,113262180917326),(1416,128655343706142),(1423,106115221422217),(1428,121510599155912),(1429,8670969628123868012742),(1432,75264524655613069059784898),(1437,481918149437308975),(1440,579423041480217957366827696266),(1451,122407096840658888262115334),(1453,100062068449334),(1462,2048207),(1463,8633913992245169733770),(1464,1085463728604979342),(1466,70730351734181270345859210),(1467,132504104468633),(1468,106113610752145),(1478,436884901942657053),(1483,114363102011527),(1488,1117024661198004336),(1490,644050484063494186),(1494,4612194984015327404091),(1495,4612194960923368357905),(1496,1040432681274695830),(1501,7711671320714378879023),(1503,1053944579600900150),(1504,127008761307302),(1506,10201727009),(1508,72543740526655808182812814),(1509,119311173279886),(1514,102262903144462),(1515,1035927976296177703),(1518,113259361722383),(1525,12953264273),(1526,83569394008097),(1527,7084207325725359611937),(1528,355810211233259542),(1534,927847080649941007),(1546,4612167956919938048026),(1549,8855491099955487432747),(1555,1116994970222583835),(1556,1116976276981891161),(1560,100617260753031),(1561,8670987641421523443850),(1562,4612235510914348630042),(1566,7121285486749087408273),(1567,8892389111500119351435),(1568,6936818044912077586583),(1573,1080977166776877137),(1585,11745239175),(1587,7158124910808176648326),(1601,1121528814205984944),(1607,1085484072456175761),(1612,6510321694),(1614,102264246067216),(1615,136904701657263),(1619,134704335896755),(1622,1117021362663121002),(1624,96768768655499),(1626,101167351849095),(1627,106115221545120),(1629,101167352037529),(1634,129208119345182),(1636,129200737411102),(1637,102816686727315),(1640,136905372811440),(1646,562985691509030944),(1647,8855364996965891448886),(1649,8633913958155342544954),(1651,927841582420713487),(1656,4501537040870077489214),(1659,292760367212609550),(1660,409860003831472142),(1662,122059751022787),(1667,1053944579198673062),(1668,1053944579668443311),(1669,14899937475),(1670,8486502186283435081811),(1678,833229156942012438),(1680,932341339932188702),(1681,136902151209135),(1683,136904701575361),(1687,136351656673399),(1694,1040432681274704047),(1701,4464648029931456340016),(1703,644064778452729887),(1704,127007687565335),(1706,837770698042949747),(1711,932345739992227975),(1714,562985691509096480),(1719,4612230989720387510304),(1720,122406174417886809864421391),(1722,105559626563617),(1724,4612194960923368480800),(1727,4685689757393031021134186086137887),(1729,680093575471693855),(1732,1080990362393010288),(1735,3357663238224448061471),(1740,1053944575707963435),(1741,136902150955153),(1756,122060287369351),(1761,7600409871577010921494),(1762,102262903136283),(1768,1002758937318736161087940681743),(1773,136905372598417),(1779,837722863246729274),(1792,4612194984015662809105),(1793,79171347521552),(1794,4612194984015662800913),(1801,4612194978517702271008),(1805,128655746220065),(1806,1116992773615968284),(1810,6493974574008512921740),(1812,8854941594276937990176),(1814,66498483964537087903039633),(1816,3947895998188370518033),(1819,1117019163908300858),(1822,106115221364881),(1834,475425800392079190192571941004),(1835,105565598990369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574537 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264425284a907a5 0x18469080a906d2 0x4fc00180e700a2 0xd3c47387d50d4e) (w 0x18dc05a83830a3a 0xe7401f80dd0d22 0x4bc20283f9027a 0x25fa028c4690622)) (q (w 0x4bc028826785f2 0xa4c47d4051807e 0x166413381bb00fa 0xfc06e802308d2) (w 0x592097c3f9080a 0xb6a084c15f0212 0x2f0414f82918c6e 0x37401f82f9025e))) (q (q (w 0x237202fc05f025f 0x1d7a14cc4c7101e 0x4f41ce826f077e 0x9be18884690532) (w 0x380c5d78d270e35 0x29e409e87d50eda 0x1d7c38288dd0ece 0xc441a782a308d2)) (q (w 0x144097805f04de 0x32c06e83f9080a 0x203c6f38706827b 0x14402f826f027a) (w 0x32c06e83f9080a 0xe0c28e88be80bf 0xfc02f8290827b 0x11401a832280bf)))) (q (q (q (w 0xd603a82e706b2 0xa8c01f86370279 0xc44202812f069e 0xd63ea8034827b) (w 0x16da137c0bb098d 0x984146857306fa 0xd43fb813d0a96 0x39c02f815f0a16)) (q (w 0x37405a83110006 0xd3c20283f908d2 0x37c5e24035825e 0x25940ad405f8a52) (w 0x32c02f83830a3a 0xfc2028469016a 0xc44480803500a2 0x20f2028c12f069e))) (q (q (w 0xe0c28e805109fa 0xfc31b80dd016a 0x4bc1a78035027e 0xfe201867e806b) (w 0x88465881c1012d 0x1f4a028c043030e 0x17e23483ff0846 0x18c05ac4cb09c9)) (q (w 0x1a4428582ca81bb 0xbb418582e8825f 0x18c11e80dd027b 0x4340628545059a) (w 0xa241818921038e 0x14740c38b6d1416 0xd451480e70706 0x76a06ec0630006))))) (q (q (q (q (w 0xb3441b87fd016a 0x18c0a4825d007a 0xe0c28e800b030e 0x17a09fc05906b2) (w 0x3e43dc813f008e 0xffc07980fb0852 0x39c005803501ba 0xb8206ec0630006)) (q (w 0x4fe031823d0a8a 0x706023805911fd 0x85a0edc4f90701 0xa4626583a700c6) (w 0xdec24782f91301 0x5743494299809a 0x248a0aecbdd1176 0xadc0ae80a90356))) (q (q (w 0xa4414c804103b6 0x164031813f0a0e 0xe9c0278047021e 0xbb2023c3c1024e) (w 0x97c0ed84a5016a 0xc0c4af81c90276 0xe9c0e083c1008e 0x61c031804f024e)) (q (w 0x1ee402c84230852 0xac405a40478016 0xe9c00a80630606 0x61c0a482cd04ba) (w 0x11c00587b900b2 0xfe407980fb01f2 0xc07380cb07fe 0xb4a023c0dd00c6)))) (q (q (q (w 0x432027c54f074e 0x61c58f40f3963e 0x18c00180e701ee 0x3dc144810c81ef) (w 0x18c00180e7030e 0x2bdc0d840f7808e 0x18c62040f980c6 0x132c07c82d281f7)) (q (w 0xb4c1c48b0c81f3 0xd44192832f0fe2 0xf0440f80fb0646 0x53c57b804300b2) (w 0x2a45ee80f9002a 0xec0e4821b03ee 0x3740c3800b05f6 0x31407780f1008e))) (q (q (w 0x18c00180e701ee 0x205c3f885228077 0x85a021c0630392 0x6ec02181d10992) (w 0xb341d3800300c6 0x10c19784c08087 0x1da432540438782 0x32b4433883914f2)) (q (w 0xe9c169884f0a96 0x135402784528153 0xd6c029838103d6 0xf040428d270152) (w 0xb4a027c063025e 0xc8c097804f04de 0x32c031811b0086 0x230c16683a70016)))))) (q (q (q (q (q (w 0x11c07780c50286 0x39c0c380f101ba 0x8f407b81450006 0x38f401d82cd00c6) (w 0xc07380f701e2 0xa24079403b80c6 0x52021c1870272 0xe9c078804101da)) (q (w 0x49c021818712be 0x39c06e80470076 0x102027c0630006 0x61c078828d0a32) (w 0x11c01d8043024e 0x18c00180e701ba 0xec021895f009e 0x18c00180e7008e))) (q (q (w 0xec0c38b768077 0xee031800301ce 0x72a021cae70c91 0x13e27480478892) (w 0x1002021c2ed0085 0xa2c65b40858146 0x1bb446381828153 0x2a406ec06310ce)) (q (w 0x1bb446380908153 0x372078c0630123 0x231c2be40f3849e 0x1dc43b980630dda) (w 0x14d207bc0f30ef2 0x18c37680f70a9e 0x18bc01f875e81ef 0x1bb43bc89350ebe)))) (q (q (q (w 0x1c1c0af869f00c6 0xfe05480f301ee 0xea2054c13d05c1 0x2ba4079ca29006a) (w 0x1f2207cc97501ef 0x112449740fb80c2 0xc241838978821b 0x4f623481fe8273)) (q (w 0x1cd439881390e91 0x3cc3d488368273 0x4e60148138827f 0x50e035811d02b1) (w 0x51609c80cd1139 0x526150859305f1 0x57625f82850791 0x11340d6860707e9))) (q (q (w 0x5ac50d4183913e 0x134c00b8929112a 0x43c2fa882f0946 0x18c2e88127024a) (w 0x5ae0938183046e 0xd9c208832b0281 0x61e1db8b968307 0xd120d5c5330d55)) (q (w 0x196a0d6c45507c2 0x18da0ddc699082a 0x30d438d41c18412 0x37440ab41cb8e3a) (w 0x92a0e8c13902b6 0x110407e41db86be 0x1d8c08f870b050a 0x7ae23a829f0d46))))) (q (q (q (q (w 0x242a05ac35f0169 0x5cc3b941f796ea 0x23da0ffc7250d4e 0x6da10bc1e705e6) (w 0xafc162421b9b12 0xf342db423d8e1e 0x55e1af81568497 0x7ea018c3670061)) (q (w 0xd7c0fe41fb86be 0x93e1af82f483fb 0x5620adc35f02b5 0xd7c12a415986be) (w 0x9761af82f084ab 0x22e212fc35f129d 0xd7c1f6429186be 0xa8e1af873c8533))) (q (q (w 0x33c2152c35f1479 0x4e42e942ad86be 0xad609c85d48563 0x212a169c1390bf5) (w 0x4e42f042db8272 0xb9e09c85cc85c3 0x2d5a174c35f080d 0xd7c57f42f18272)) (q (w 0x65609c819485eb 0x19a0fcc35f03f1 0x4e46b8406786be 0x45e09c811685ff) (w 0x1702183c35f08e5 0xd7c2e4430986be 0xc561af85c48623 0x22da177c35f05dd)))) (q (q (q (w 0x4e400943458272 0xd361af879e8027 0x17621a8c35f0c51 0x4e4306435b86be) (w 0xda61af84a686c7 0x13621bdc35f0af9 0xd7c16e439386be 0x2fe09c80be85bb)) (q (w 0x3b21cac35f1461 0xd7c06b40ed86be 0x80e09c820281af 0x8209cc1390539) (w 0xd7c155402186be 0xaae1af838a853b 0x6aa0a1c35f0285 0xd7c29141ab86be))) (q (q (w 0x7461af81d08717 0x180a0b5c16b0975 0x924137435f80fa 0xee004803a84df) (w 0x5da1cdc2490a41 0x11a426e41778502 0xd6e0b8835a8503 0xe9e07984d112dd)) (q (w 0x146a1d4cce30e1d 0x11d40db41918322 0xf362c286fc8783 0x142a1f0c29f036d) (w 0x5c40bf43e38a56 0x1caa1f2cc9d13ea 0x5cc326866d17d6 0x1de4356817102da))))))) (q (q (q (q (q (q (w 0xfb614e878c82e3 0xb921fac4cb0539 0x10a433686ad02e2 0x1bec0578d2f157a) (w 0xc2c17e86c885cb 0x2a7c5b742fd802e 0x16da185c0170006 0x30c40d9830b06e6)) (q (w 0x6ce00b82e5002e 0x6cc00e802316dd 0x7600b80d90006 0x604356807117a9) (w 0x10a428d87790cda 0x394154840f003a 0x1d74031872b002e 0xa144f340238032))) (q (q (w 0x394011839281cb 0x8e10480170552 0x1e342a482850f41 0x2a2400740e5815e) (w 0x1d2c01180e5092e 0x1e342a487a1015e 0x396136825c8047 0x8dc22b819b04c9)) (q (w 0x66e16986188303 0x1840ac41b38652 0x93e105824e846f 0x230a132c481036d) (w 0xbcc23142d382be 0x1ab40b9872a85cb 0xb46168850a82e7 0x3c18684851301)))) (q (q (q (w 0x3840dd880e8617 0x18c44a85f50196 0x20ac23380bb0dce 0x3c00b830b1066) (w 0x1cca0ddc0170552 0xfd40dd42a999f2 0x18aa0ddc30b0bfa 0xefc1d28a8d0456)) (q (w 0x7c434f84690d36 0x19e2a380668617 0xdce34f8c99077d 0xdcc1ce895b1519) (w 0x19c355854d0d46 0x5c10c869f0616 0x1ab434e81db08d2 0x7140e4820080cf))) (q (q (w 0x87e10f851a8403 0x6da12fc2bf04bd 0x8640db430b88fa 0x8061008d3c86e7) (w 0x153c23e86e9050a 0x6dc234801708f2 0xae40ce43f98432 0x11c435a87510576)) (q (w 0x1c0c0db854f0dd2 0xfe428d80170432 0xbfc24984690e9e 0x11c435a80cb019a) (w 0x5540db854f0dd2 0x864000865d0e06 0x19c234874f002e 0x5540ab83f90a36))))) (q (q (q (q (w 0x1c0c67c846900ce 0x55623487cb00ce 0x55414281af01f9 0xffe1fa875282ab) (w 0x556234801702aa 0x55423e83150eb5 0x1d3c10c801708e2 0x55623483f90a36)) (q (w 0x5c0aa852b0dd1 0xb9a0aac21908d2 0x8ac3bf42e78232 0x151c6ed87a0862b) (w 0x1fbc3cd8e03002e 0x21a1fcc3730696 0xfe2043c95b0bf2 0x55451181ed073a))) (q (q (w 0x5621fcc15509ae 0xe8c19e83bf086e 0x185c19483d28803 0x106c20b844705c2) (w 0xb861d183bf0746 0x111c09cc13902ad 0x6d435c81eb077e 0x146c170820b040e)) (q (w 0x184038806b00de 0x151c2a683a30802 0x111c035813883d7 0x47417341398712) (w 0x80c2f183050272 0x33c0ad41398836 0xdcc2a6813900de 0xfe400b806702aa)))) (q (q (q (w 0x4e61df84490d82 0xd140a1814502ad 0x5541fc8139073e 0x34f428d414380ce) (w 0xad4037815a8407 0x50c08e8119028a 0x4e41cf834500ce 0x1afa08cc3f902aa)) (q (w 0x46435d86b9010e 0xfe40f58139073a 0x151c2a6815500ce 0x1bea033c01706e6) (w 0x14e40e28c83009e 0x13e37a8a05120a 0x13c0aa8a0315ad 0x19c14f81b10a5a))) (q (q (w 0x86400b83730a9e 0x1d8c0ae876a809f 0x153c2a6804f0dd6 0x13e00b83730a8e) (w 0x12243b080470f05 0x11e10c804f0916 0x13e00082870401 0x384c3338505010d)) (q (w 0x13c32f866d0892 0x198a033c04702aa 0x11dc235408787ea 0x205c2148347081a) (w 0x407082870fb6 0x11a400b8067010e 0x312c1c44067808e 0x47c37e4087871a)))))) (q (q (q (q (q (w 0xba433541198e36 0x5c033808b0cbe 0x14ac32a4067808e 0x5c2a78b5a8117) (w 0x4760338373077e 0x145437a88610a1d 0x11c0458001044a 0xe9431880170432)) (q (w 0x4741d186f5073a 0x5c295806702aa 0x84428d40478432 0x1ddc0ae876e80cf) (w 0x5c0db82e90a9a 0x22e023875f0432 0x5c045852b0dd9 0x1c1a023c0470432))) (q (q (w 0x89c29f83031a3a 0x2f14031850b01a2 0x57c44881770cc2 0x13c3bb408b8d3e) (w 0x153c2a3876f0dda 0x5c023808b0a9a 0x318c5f7404f86e6 0x2172045c0010fee)) (q (w 0x1fdc02a80730066 0x11c3fb821d02ca 0x11c0af88c30002 0xb4c000411d8002) (w 0x22c01986868003 0x43fb8165023a 0x35d2045c047009e 0x13c00b800105d2)))) (q (q (q (w 0xa1c1f1411d808e 0x4045811d01d2 0x60238219002e 0x22e335816d0d55) (w 0x22c00b82e917d9 0x13c0238891054e 0x213421840018002 0x5e031850b02da)) (q (w 0x3b2023c9f5036d 0xa9c00b404f8a9e 0x19aa045c1b9002f 0x18c28582a705ba) (w 0x6da00bc0170116 0x153c132408b955e 0x4e61668258823b 0x1ddc13982530411))) (q (q (w 0x4e438386611b36 0x1a7c068803f0442 0x18c2858bc502ee 0x37209cc0170cc2) (w 0x10f404840dd8516 0x18c06e8c3d121e 0x117c1044091802e 0x18c00b80f10116)) (q (w 0x24400b8c3d02fe 0x130c5eb825481bb 0xa2c0c58063009e 0x37413681cd037e) (w 0x434f80d10122 0x5c33080630a16 0x5dc11381390a36 0x42db4017978a))))) (q (q (q (q (w 0x37c01d800e8123 0x57c5bc801681bb 0x216042869281e3 0x17e571805f01e5) (w 0x2c00685290d31 0xa240174139800e 0xec11d402f81be 0x3c40b1801701b6)) (q (w 0x40c0e382fa8077 0x57c017803b0512 0xb741304103802e 0x142c14481070852) (w 0xec166811b00c6 0x3c40b18103005e 0x142a017c15f002e 0x374553403b85ba))) (q (q (w 0x57c2148af7051a 0x5c01780c10272 0xea017c0f102c6 0xbc13083e500c6) (w 0x5c0788163137e 0x6da00bc0170512 0x380c31f402f9c6e 0x3c613781b681bb)) (q (w 0x27e04f8379012d 0x232a081c1c50141 0x1c02d83230662 0xb46dc8098820f) (w 0x5c3fb815f0002 0x224209cc0171122 0x3140834143802e 0x1fdc016810b020a)))) (q (q (q (w 0x57c09c814301be 0x41e00b8165002e 0x32d209cc22b0141 0x16c0af80990206) (w 0x6da081c7f702ca 0x40c285854b0382 0x10a407480010932 0x16c0af802d0132)) (q (w 0x1fdc0b280070f72 0x5c4488107002e 0x41e00b87f68207 0x5c083802d1121) (w 0x41e0e2810a805b 0x36e42888323013e 0xb406f8105018a 0x400381651122))) (q (q (w 0xb60af80170fee 0xea04fc017059d 0x3a418485270962 0x1fdc64781ff0852) (w 0x40c0168423000e 0x27e00b809f1122 0x27c29384d114e9 0x5c421f857f0612)) (q (w 0x10a407480df000a 0xb42118c8f03fe 0x40c00387f71122 0xea04fc001002e) (w 0xce4208831b0302 0x10fc2bf83090a4e 0x3a406f800502e2 0x464781ff0852)))))))) (q (q (q (q (q (q (q (w 0x54c08087f70846 0xde40af87a9013e 0x59408180070f72 0x2b400b8891005a) (w 0x1ea43dc8379013e 0x40c4488165005a 0x5c0af8003000e 0xb60b98778800b)) (q (w 0x27e02a82cf029d 0x772056c41301e5 0x1e2418d40df857e 0x406190837506f2) (w 0xf3c062817d0a81 0x40808323035a 0x1fdc0b2800502be 0x40e00b889101c2))) (q (q (w 0x3a442484f503e1 0x221c1de851b0972 0xc6c0e7804d0642 0x82408180b90a82) (w 0xe7415f83871c36 0xc943e0843f1cae 0xd0c002833b061a 0x386a026c3f7002e)) (q (w 0x1340164103870e 0x13fc21f404d802e 0x41600b83250f82 0x41470d82e90411) (w 0x134205842901d2 0x10fc448800101c2 0x774104404d802e 0x10a407483871c36)))) (q (q (q (w 0xc943e08891073a 0x236a082c017005a 0x42058209078e 0xbb4172410b8a96) (w 0x36c20280df0287 0x10fc72b88910216 0x37e00b802d0a16 0x50a085c2cf0081)) (q (w 0x142c06d8405009e 0xd0c002833b009a 0xc6a0a1c0171122 0xc84080c1010172) (w 0x102c10484b9077a 0x406f80e90286 0xcec0b2889102be 0xafc0828343000a))) (q (q (w 0x10fc026850b005a 0xe7408180171cae 0xc9400b87c1087e 0x37e0008410809b) (w 0x224421482dd01d1 0x8746584105802e 0x13ac4dd851b036a 0xd9c70d854106aa)) (q (w 0x10fc3fb80050412 0x4142858017005a 0x3a40ff83090a4e 0x40400b88910852) (w 0x323c0b2815f01be 0x22443dc84230fee 0x38401d40df802e 0x1343e08e5701be))))) (q (q (q (q (w 0x5c448842901d2 0x41a7840881bf 0x41600085568203 0x3892080c04f0201) (w 0x22440af8073043a 0x50e3fb816500aa 0x5560f888130b55 0x55406b81430a35)) (q (w 0xfec0db826f005a 0x41428587c1087e 0x395c00285411122 0x10241e3840f0196) (w 0x400b852501be 0x4142858101009a 0x2244026852501be 0x36c20740d7802e))) (q (q (w 0x402680df01ae 0x13600b85251122 0xc8c1ba81690295 0x44ec88f9011e) (w 0x23e06080db02be 0x35e1e684f5003d 0xcec06b818f0205 0x10fc1ce8005064a)) (q (w 0x13434a81190f82 0x54c15b814b084e 0x14943dc83790f52 0x59444880c102be) (w 0x52c05c8411002e 0x23c3dc87a906f2 0x57c00080db0182 0x14943fb81651122)))) (q (q (q (w 0xf5c156408f802e 0x2244214871d01af 0x10bc27840df802e 0x3a418485268203) (w 0x269443282ac820b 0x37c0828101078e 0x1a5408c871d0002 0x1f040268c8f0e4a)) (q (w 0x224421484270fee 0x40a06fc0170a4a 0x1f0421f810187b2 0x37c192833b01ae) (w 0x10a43e887b906ee 0x1f04448839d084e 0x1fdc64787250e3a 0x5c002804d0a4a))) (q (q (w 0x102c07082d081af 0xddc08080010636 0xd0c19d832306da 0x395c448839d064a) (w 0x23c29287c1087e 0x23e06b8017000a 0x10fc72b810d0059 0x5c02686950e3a)) (q (w 0x406b8409078e 0xa74293408f811e 0x3841e640d7802e 0x449783c70816) (w 0x5c34a8e571122 0x37c224802c81bf 0x10fc0af8041056e 0x59434a81190e3a)))))) (q (q (q (q (q (w 0xba40744041802e 0x10fc020842b01bf 0x406b847b002e 0x59444880c50846) (w 0x21941484041802e 0xb41f980e107a2 0x10400a834f0346 0xc7c1908423077a)) (q (w 0x10fc026871d011e 0x10600b889102ca 0x15340a380e10345 0x3cc29381b70aa2) (w 0x23e1e880a8809b 0x1ee402640a9869e 0x1fdc29283b10faa 0x10602080171122))) (q (q (w 0x146a01ac0350811 0x1ec157404d80f6 0x40e1b3840a8203 0x5c293830701d1) (w 0xeec15f871c820b 0x146a086c53b04c6 0x82c10e80610bca 0x15407780a10132)) (q (w 0x51e01981a08287 0x1fdc0b2889102be 0x150406d810282ab 0x14000801502aa) (w 0x40e00b88910852 0x5c44884290969 0x2e471641038206 0x30423d840b0646)))) (q (q (q (w 0x150205cc00101b6 0x594448815f028e 0x60c05c41478fee 0x142a0aac00101b6) (w 0x50e0af80e10286 0xd2404c81cf013d 0x42c0a1840f0676 0x5542a0814700aa)) (q (w 0x14000810301ae 0x149c29287f702ca 0x57c02088910852 0x276206bc105002e) (w 0x3a2081c15f0066 0x5408184290532 0xc8c016836f027e 0x35c23d800d002e))) (q (q (w 0x109c47c41038002 0x146c058803a820b 0xd541c084e91376 0x240c78e1b06ca) (w 0x3a417487c1087e 0x10a44bd8e57087e 0x40c02d80b90296 0x5c0af81050646)) (q (w 0x11ec06d800d0082 0x1fdc060800101ae 0xee00b8165002e 0xb4202dc01701bd) (w 0x5402d843b0262 0x5c21f8e570002 0x2bea02dc0d701e6 0x2c606b83e30002))))) (q (q (q (q (w 0x3a400b82e9087d 0x2c600b80b10173 0x26ec06dc2250a35 0x73c019809881bf) (w 0x154020815f0296 0x594002803b0a82 0x16e02d80170fee 0x146c23688d51c35)) (q (w 0x874030804b0092 0x3bc05080990416 0x35c72b804102be 0x1401d854100aa) (w 0x59402d80b10fee 0x41c050405b802e 0x1040af805b0066 0x1401d854100aa))) (q (q (w 0x16e00b81650fee 0x2ac0a981cf09f5 0x2c63fb816502be 0x2ca409f82e90029) (w 0x109c06b80410162 0x10a40748525087e 0x1401d854100aa 0x5c02d87f702ca)) (q (w 0x110c424802c8163 0x1fdc0b2815f013e 0x75436a8e1a813f 0x146c04f801508da) (w 0x12c0248073039e 0x35c02080610ab2 0x108c21383231cae 0x150421480e90a4a)))) (q (q (q (w 0x1fdc0b280050076 0x2c415b801700b6 0x13a406f84f880e7 0x42470d838106aa) (w 0x15421f80150412 0x5c3e087f702ca 0x5c274810c81bf 0x154084838081df)) (q (w 0x27a081c7f702ca 0x37c07781030276 0x26404e80ff005a 0x2c415b8073026a) (w 0x150419180e900aa 0x1fdc72b843f0a4a 0x108c213842902ca 0x57c000803b00b6))) (q (q (w 0x35c0208005002e 0xee08d80171122 0xbdc09280c10061 0x224401d80050a82) (w 0xc600b852502ca 0x11b42938551036d 0x149c2a882908083 0x26464782170116)) (q (w 0x15fc01980410096 0x1494448815f005a 0x79c3fb8055087e 0xc409383ef0a16) (w 0x10601d801702ca 0x541ae8c3f1589 0x79c02080c50a86 0xec15088910002))))))) (q (q (q (q (q (q (w 0x5c3fb81650062 0x58419785268083 0x7243dc83230bca 0x57c05083810416) (w 0x146c0b5850b0a4a 0x150c0628061052e 0x14c2ac80150066 0x1540938009000a)) (q (w 0x224401d81650062 0x1f9a02dc0170fee 0x10fc27c805b073a 0x1f0403080411c36) (w 0x2400280530ab2 0x1fdc0188055024e 0x16e00b81650076 0xcc02d8c8f0271))) (q (q (w 0x156400a8543018a 0x2244002815f00a6 0xec09380090a4a 0x1fdc0b2803100aa) (w 0x173c0164005802e 0x2ac03882b703e2 0x1f543e0801503f2 0x7140ff803d018a)) (q (w 0x22f404c820b0456 0x784024851b0066 0x10470d852503a6 0xc409387f700aa) (w 0xec00b889102ca 0x31401e402d82be 0x25c06181c50faa 0x1402580330132)))) (q (q (q (w 0x49c02a8041005a 0x224401d815f0062 0x5c29287f702ca 0xb62a380ec800b) (w 0x5c44884290171 0x3844f44031800a 0x1fdc265803107c6 0x57c00b8891000a)) (q (w 0x103c5e58410800b 0xcdc5a040178002 0x349a018c003116a 0x18c2aa8cad0852) (w 0x1a92019c637036e 0x153c29a870d0bee 0x1bcc00287650452 0xce019866500c6))) (q (q (w 0x1ab201dc029036d 0x7c421a403d84be 0xbba020c69d0d3e 0x12e3b98049857e) (w 0x146a029c0330ee1 0x1ed43af4055817a 0x1ce6b7876c80b7 0x124a04bca031481)) (q (w 0x2a045d840998196 0x27e6b28778813b 0x7ea050c1db0e29 0x272055c1fd1146) (w 0x1841a8409d836a 0x55c065809d095e 0x2c60f98113003e 0x219437d855f0df1))))) (q (q (q (q (w 0x22bc01b80b110ce 0xde1cd81650b52 0xdc28d807109cd 0x8c201bc38b02ca) (w 0x6d467c806116e2 0x3a438984950706 0x6dc2a381b10ed6 0x89468340b18996)) (q (w 0x82438687690c66 0x16c08f8137036a 0x1845b840b98736 0x6d4151863302b2) (w 0x2632060c7070d06 0x34bc15f88670892 0x29b2061c8650df2 0x1945b8864501ba))) (q (q (w 0x6d4104815900c2 0x2c405c80c10186 0x2343dc40b98736 0xd543b482470c66) (w 0xadc07082090e1a 0x11244c682e3002a 0x4dc6e287010e26 0x43c02d8119023e)) (q (w 0x56400085a90706 0xe6c05c851b00e2 0x141c580b1006e 0xafc0728082806f) (w 0x2092046c76d0e0a 0x33dc106845d05ea 0x1c4104876503ae 0x113c228808d0a36)))) (q (q (q (w 0x29e43b682bf131a 0x1c6c1c5876b0e0a 0x2c401b875f087e 0x2c61748712806f) (w 0x2e604e841d0871 0x272060c49b133d 0x197a061c0cb046e 0x355206bc76b072a)) (q (w 0x359206ec1b50506 0x1db406e865f04f2 0x1baa06ec76b0e0a 0xdc185407380e6) (w 0x9c07940df8996 0x3962a387770f42 0x37c07284670141 0x1ee4068866a8143))) (q (q (w 0x37e3bb8747054a 0x1c1a072c0cb0549 0x3cc074c4130fde 0xedc0c640ef8e2a) (w 0x263207fc00119fa 0x77c3a7875d00ba 0x1c643ae82bf0eb6 0x3ca081c0370e06)) (q (w 0xbb4573845b047e 0xa4c443410585e6 0x3bc081410780fa 0xeac083848481df) (w 0x852083c001012a 0x1402084c0010666 0x25bc06582a51776 0x4241db88e7069e)))))) (q (q (q (q (q (w 0x171c38e410b823e 0x42408583b70c6a 0xccc14081070a36 0x3bc0508103020a) (w 0xc341d580fe81df 0x3be08180ef0626 0x27a074c0e90e29 0x159c4b780cb054a)) (q (w 0xebc47387b9069e 0x27e08f80f30212 0x72c1e38d510549 0x27c395811f0e3a) (w 0x46c05080f301d2 0x210a04fc0ef0206 0x40c04f87011a9e 0x24cc595409f8002))) (q (q (w 0x35c02f87b90846 0x439980f30666 0x1d92050c705057e 0x151c06e80a108b2) (w 0x286382876d0ed6 0x35e1998281020d 0x20ac67b818700ed 0x146c1cc886900c2)) (q (w 0x104c3af83df0002 0x1c6c07983330502 0x23428d81d70ed6 0x1d3405081050eca) (w 0x27c38d8705006e 0x1c1438d876b00e6 0x1c1201bc005013e 0x30c15240738162)))) (q (q (q (w 0x2362a381b680ef 0x146c07081b50181 0xe8c51182571852 0x1d343b587670ebe) (w 0x1e8204fc0010996 0x363c28d8d7f011a 0x27c265830b0996 0x132c28a803700e6)) (q (w 0x411b88ac811b 0x242c1ae8606813f 0x25fc17c8d4f15c6 0x1cc04685470ed6) (w 0xc44383407381da 0x1cc0d884cb08ce 0x28629680f2811b 0x132c04683110ebd))) (q (q (w 0x180a039c0730362 0x14039408d80ea 0x1bf4233871a80e7 0x1cc1eb80ec8163) (w 0x146c6bf879a80e7 0x6dc5d080c19b1e 0x1d5c387893f0ece 0xc3c2db40c3806e)) (q (w 0x3765d8883f04fa 0xfc2074c001036a 0x95c28d80e901c2 0x1c0c38987070746) (w 0x18404e40e98b52 0xd546c7833d0a36 0x40e04e851a81df 0x32c07782090f25))))) (q (q (q (q (w 0x1d6c3bb83a3101e 0x41e40780e8820b 0x3bc28d8d7f0f29 0x8242d483a304ae) (w 0x8e417e8c668217 0x2ec441f809d04fa 0x65c6c7851b036a 0x32c42d82090216)) (q (w 0x40748105020e 0x8cc15885f0820f 0x1a44678d4b014a 0x1d5404e851b0422) (w 0x18400880cb0412 0x41c35a8cf9101e 0x4612480e9020a 0xc62034c80f0d05))) (q (q (w 0x1ac15a86090796 0xd5433c833d088a 0x82406a80d30f26 0x16a435f86f900d2) (w 0x1a0c41c88670746 0x104c4e1840e80d3 0x288c000880f0196 0x152c10486f306aa)) (q (w 0x219c41c868300d2 0x30a451140118022 0x3843f2809c80d3 0x32c06e406980d2) (w 0x95c28d81b500d2 0x1dac3af8a791896 0x42d480110e9a 0x1a6104887e8023)))) (q (q (q (w 0x1cc0618011036e 0x4b41774011806e 0x5a035c72f0e06 0x33e415280610196) (w 0x1c3c42a87730666 0x18cc03c8832802f 0xe741d6839910d2 0xbcc06b851b04ae)) (q (w 0x1c1c19982811302 0x27600080290e26 0x2b8a052c0730411 0x61431c80cb00c2) (w 0x4400b809d0eee 0x19fa061c03700e6 0xaf44e7804502a2 0xf5448581f7056e))) (q (q (w 0x1f5467c83eb00c2 0x84427787a90a02 0x260428d839d0626 0xccc14080d70212) (w 0x27405280c301e6 0x440398037002e 0x1e441540178002 0xeb443483990c7a)) (q (w 0x428d8257073a 0x260417980d70ebe 0x1dac3b383330502 0xa40398037002e) (w 0x39a00bc03b0022 0x2b8c02f81f70012 0xc6000807b0062 0x1be201dcaed013d))))))))) (q (q (q (q (q (q (q (q (w 0xe741d884ef01be 0xec018851b0212 0x3cc5768ba110ce 0x26041798a79023e) (w 0x1cc01b868315da 0x21fc0db80170022 0x1fc1af4011814a 0x1c6c6c7801e802f)) (q (w 0x1fe438c88e90dfa 0x39438e40378022 0x1c6c67c806115c6 0xdc00886fd0232) (w 0x6d405c4011800a 0xee28184e2806f 0x17e1cf8451077d 0x175c039c345017d))) (q (q (w 0x6da03cc05f04ea 0x441e0407b8d06 0x12041e0409d8996 0x296008802e813f) (w 0x82205cc3070ec5 0x21fa061c87f013a 0x30c05240d381b2 0x406c8212814b)) (q (w 0x29404e8011099e 0x294183878c814b 0x1a604e80690022 0x203a04ac0950a35) (w 0xafc08d809d8132 0x1c4c3b5811f00d2 0x296008811b099e 0x2e2017c11b005d)))) (q (q (q (w 0x2e608d802f023e 0x1d8c04ec2bf0139 0x46c01781b70a92 0x4403480a50172) (w 0xbe08d8011099e 0x8b2034cd5f0a35 0x2e617680a5857e 0xc8a061c22d0dd5)) (q (w 0x2c206ac7b9120e 0x14008802f1296 0x13dc57482428023 0xbe24f895b1282) (w 0x1d743268dc50545 0x35fc0c840dd8ef2 0x1ef4383875f00b6 0x104c29680dd03d2))) (q (q (w 0xbc1ce83c307d2 0x6dc00884b70a9e 0x220c097402f8236 0x108425c840b0196) (w 0x127c2a78315191e 0xbc1c580010022 0x452017c0010496 0x27f206ec8af0772)) (q (w 0x127c1798043047e 0xb3c54e80dc8087 0xc8441d8a6f0326 0x104c25b804314ba) (w 0x440b7842902de 0x9b4127817881bb 0x2bac008802f120a 0x10c06e839d01ea))))) (q (q (q (q (w 0xc54021c011005e 0x323c21083fc81bb 0x127c017804301ba 0x153c1a6402f8022) (w 0x337a06ec6ed0087 0x35fc24a40df8a56 0xe8c3cd870f01cb 0x1ae035875681cf)) (q (w 0x1de2073cc4b01ce 0x12e38387370096 0x1c14074c4df0e29 0x306060876681eb) (w 0x1de24a811f00ed 0x1dc39980490ed9 0x39c03580f50182 0x14ac37d406b8096))) (q (q (w 0x137c02186ea80ef 0x1ac06e80df00ee 0x1c0a021c02f0236 0x4ac31c406b8166) (w 0x1de3cd8d7f0a36 0x82407780e50f29 0x19c52940b3897a 0x2cc3ae40679afe)) (q (w 0x19e074807700ce 0x1ccc3b680490ecd 0x12c07380670e0a 0x245a024c02f0086) (w 0xe8c3cd8639070a 0x82436b404b823e 0x12c02e875d057e 0x1bca025cc4b00d6)))) (q (q (q (w 0xafc22485cf0412 0x1182033c6fb0dea 0x1ae0ed8d65049a 0x19b42148823081d) (w 0x32c10480d10f2a 0x1d74000806b101e 0x12c074806700d6 0x121c1b140678236)) (q (w 0x113c3de82bf058a 0x1d9427583bf08a2 0x46c2a9834d0412 0x1c143b387610022) (w 0x12c033876d0dd6 0x4401780430236 0x6f41bd404b8092 0x1bb440782090ee2))) (q (q (w 0x1c1c3af87790ee6 0xbc02180490096 0x10e08d82aa805f 0x10c024c37f0f19) (w 0x9b4241851a8097 0x119423c8d6500e2 0x12e021804b19f2 0x1c54033c0271105)) (q (w 0x1d74011849480d7 0x2f424a402388ce 0x2f4091851a80ef 0xafc08f80770eaa) (w 0x8c22485050172 0x44017804b00d6 0x12e1fa87628047 0x2f2035c023005e)))))) (q (q (q (q (q (w 0x323c05e4077873a 0x502059c7330c7a 0x112c08940b981c6 0x64c0638159021e) (w 0x9dc059808900ca 0x22600080110b6e 0x9b403c861b0cbd 0x8346b287610d6e)) (q (w 0x146c03881d719ee 0x5401580b90112 0x1d94382876d0e9a 0x44017806b0412) (w 0x46c1f640158046 0x6dc56b8d888047 0xffc08d80230892 0xc640658d0c8047))) (q (q (w 0x8a035c001101e 0xbc0258015005e 0x12e70987148047 0x1c3a044c0230411) (w 0x6da025c7030096 0x763ca806b003a 0x742248ad711d9 0x12c24a804b0236)) (q (w 0x1d7402e8bac803b 0x12c00e87550eae 0x8c00a802f0112 0x12e04c8156803b) (w 0x17608b84ad05b5 0x1ae0378327010d 0x113c035805d0095 0xafc1df84eb08a2)))) (q (q (q (w 0x1d343b387050eda 0x1d8c35b87611896 0x7410487650236 0x5601780150046) (w 0x16c3af809d0ef1 0x5608d80150e0e 0xbc00ec11b07c1 0x131c0db4023802a)) (q (w 0x6da02dc11b0097 0x294057405d91ba 0x17402d82ed08ce 0x54017811b0046) (w 0x14f441380ae8047 0x17402d84670aaa 0x54017811b0046 0x5601780150966))) (q (q (w 0x120a011c4250299 0x14b428f402f850a 0x216c2898d0a80b7 0x1760008007001a) (w 0x203c0998d9b0c79 0x1ae6e1815b00ca 0xa345408d4f0f45 0xdf42b78573093a)) (q (w 0x103c13f851b0b6e 0x14c06580630816 0x209c336406f8002 0x1bc21487a30cc2) (w 0x1972037c05300c6 0x344128806f0832 0x349a035c06b0412 0x1c1c38a8705004e))))) (q (q (q (q (w 0x9c03581b6804f 0x1440f740278236 0x1c428d8221040a 0xcf470e864b00c2) (w 0x19ac1aa855d144a 0x55c10480d10f26 0x29e45d08c270746 0x62c1cd854b1072)) (q (w 0x9e000802700c6 0x401380d3036d 0x14603182ca804f 0x1bcc1aa89170df5) (w 0x1ba437586ed0412 0x9e0318027026e 0xf1c04b406b809e 0x14b437584cb0816))) (q (q (w 0x1b846c1800100c6 0x1ac37686eb026e 0x243a013c063004e 0x33e432b40338066) (w 0x2b8c21480610f46 0x1ae06580d101e6 0x210c07984210269 0x13c050406f8002)) (q (w 0x422043c02700c6 0x3cc20981ed073a 0x2b8c09b82368113 0x14403180270196) (w 0xccc217863680a3 0x9c04381b7012f 0x18c0448a788133 0x401380990316)))) (q (q (q (w 0x9c031809700f6 0x1ac028407b810e 0x56c013807b00c6 0x17407b888100c2) (w 0x9c199807b00c6 0x127c07c40278002 0x9e002802680a3 0xc02019c58b0065)) (q (w 0x18c415b8189044e 0x13ac16f835b0722 0x14c01986fb0892 0x4dc37586ed0a36) (w 0x9c07880630dea 0xcc0db405d8066 0x1fc415b8d2280d7 0x18c02e806b004e))) (q (q (w 0xfc22480330722 0x1bec27586eb00ba 0x3c403186f500a6 0xb5a019c033004e) (w 0x3640138063053e 0x3c2019c0010066 0x18c09b403f804e 0x6dc66887f080a7)) (q (w 0xcc111802700c6 0x1ae1db810080bb 0x18c2029c03f00a5 0xe5a03dc51b0b8e) (w 0x18467383b7142e 0x1bec03d8cf90002 0x146c01f80530dd6 0xce019806300ba))))))) (q (q (q (q (q (q (w 0x18c01383e101b1 0x22a019c0010066 0x14013803300c6 0x12a019c0011332) (w 0x9e0198063004e 0x1ee401a800101a9 0xce00083230656 0x9e0008999004d)) (q (w 0x9bc07984130082 0x18c3488029036e 0x18940234035804e 0x2b5a01fc02700c6) (w 0x9c34240419932 0x12e7028632808f 0x9c34f8035008d 0x21fc0138084806b))) (q (q (w 0x18c348803f006a 0x10cc0374027804e 0xfe08d80f0806b 0x102a023c001081d) (w 0x423d40538002 0x1ee000889480bb 0x1f4a042c0010fd1 0x457740878002)) (q (w 0x22e00089a08113 0x2f2204bc0010f55 0x405b40998002 0x296000838e813b) (w 0x210a057c001062d 0x444040b38002 0x60008056816f 0x146a02bc1a70a35)))) (q (q (q (w 0x78c28d40b983ca 0x1fe03f851a817b 0x146a040c1f30101 0x1f428d40c1836a) (w 0x31e619851a80fb 0x146a068ccb10a35 0x4f428d40d39a42 0x366544851a81ab)) (q (w 0x146a06ecc9f0a35 0x20fc28d40df9616 0x396684851a81c7 0x146a073c3b30a35) (w 0x20c28d40e982ce 0x3be10e851a8107 0x3fa03bc0770a35 0x1ac28d40f183e6))) (q (q (w 0xde01b851a80d7 0x146a00bc0170a35 0xc428d402f805e 0x3d647d851a8063) (w 0x9a06bc0d70a35 0x35e43564027800a 0xcd404240f98d4e 0x1f405c80f4810b)) (q (w 0xd5c06a850c8173 0x1c7206ac4f7075e 0x21400740f58c22 0x36c035405d80ba) (w 0x21600a869280d7 0x395c06dc0270dfa 0xdac34f40ff804e 0x112416a4101804e))))) (q (q (q (q (w 0x9c00a86fc820b 0x42608e8208820f 0x42e2098325008d 0x43627582c9067d) (w 0x6dc08487eb0e19 0x21c07d8656822b 0x3cc19984290842 0x1a0c01386fd020e)) (q (w 0x1a4c1248115098e 0x9c00a4087800a 0x45621480f2820f 0x213408bc1090725) (w 0x3d208ec0270022 0x46460a40f5822a 0x1a5407a87190e36 0x1c8c08e8087007e))) (q (q (w 0x9c38e872b0212 0x8f433340f5800a 0x20dc2d6863c8247 0x7b41ce83ad111a) (w 0xccc07980310826 0x3d40848027002a 0x4960438249007e 0x42419980310201)) (q (w 0x1a6a018c249007e 0xc609280310082 0x1a9c00a81150245 0x9c01f80310f36) (w 0x1982018c0f5023a 0x21c01381150036 0x1a7c00a8779023a 0x1dc43bc837b0176)))) (q (q (q (w 0x21c01380310ee6 0x2da00dc0f50212 0xccc33686ad01f6 0xc63a5811501ee) (w 0xf6c16c819b02f5 0x288c56b84ed0682 0xc43ae809313d6 0x4743ca87831b32)) (q (w 0x3d4108803f0212 0x84466e81170036 0xc600d80f5010e 0x454333823d0d4d) (w 0x1063cd80f5023a 0xc402081070d4d 0x6c0d480f5007e 0x17aa00dc005004e))) (q (q (w 0x1440424031804e 0x3d401381170146 0x1408e803f0036 0xfe6b286ac8037) (w 0x10635681050d39 0x27c10440858d3e 0x1fc45df81b6810f 0xc1c3bb40938036)) (q (w 0xa404a80a50ede 0xc42043c0870126 0x1a5434f84a11992 0x24e01380110d56) (w 0x145204ac01b0141 0x24c53d82f90956 0x35c3484093810e 0x4404380930412)))))) (q (q (q (q (q (w 0xbc043c01b004e 0xbb4061401d803a 0xafc34886ed003a 0x9c37186e10df6) (w 0x1bb437a85ef0036 0x1b8c37086fb057e 0x822049c01b004e 0x3804319409f803a)) (q (w 0x1c54383820b01de 0x1a2a050c70d0e1e 0x31401940a3971a 0x110c0a781510326) (w 0x273c02283590cf2 0x15d2019c02706a6 0x9a402981c3194e 0x134c14380e10852))) (q (q (w 0x1140c98a9c808b 0x26445983c506f2 0x28c019809705d6 0x2cc013872b0eda) (w 0x1c8c70086348067 0x404013803319ba 0xcc71487248067 0x19ec38e4033804e)) (q (w 0xb3c07780a10066 0x4a400780e50416 0x27c00c80b3004e 0xce0498087003a) (w 0x20b441889b50c45 0x1f402680171056 0x64019809f0252 0x5e043801d0126)))) (q (q (q (w 0x21c017801d812a 0x3dc18e806e8067 0x7410480d6808b 0x5e0028033002e) (w 0x20ca00ec11b0539 0xce41580d319f2 0xee432a80eb1ac9 0xc8c230844900ba)) (q (w 0x4437d80230dd6 0x1b8437380170d22 0x6c37680270dc6 0x82405c801701aa) (w 0x4dc0cc4023812a 0x5c03586310df6 0x1bcc37080270dc6 0x6c34880230036))) (q (q (w 0x27409080688047 0x1a4c34a86ab0046 0x4434f80270022 0xbc011404d804e) (w 0xaa434c405d809a 0x1ae06c801680d3 0x1f60598129001d 0x152043c361011d)) (q (w 0x3411c808711ce 0x1ac03e80610066 0x17402680190412 0x1a4a019c023002e) (w 0x20c136801f007e 0x8c00b80270022 0xcc04182850066 0x5e00280170046))))) (q (q (q (q (w 0x9c00887f504f5 0x1a7c05680248047 0x1401380110046 0x14b407983e08047) (w 0x9600d811b0412 0x1bec15f813713dd 0x2adc37080270dc6 0x6c01286f3002e)) (q (w 0x1c82012c01b0d22 0x46c019c027053a 0x36242a68270807f 0x10c01f80170716) (w 0x13603a8804807f 0xd202ec03f0411 0x1bf434a871b1a9e 0x1ae02e8023004e))) (q (q (w 0xd5c02686cf0101 0x1c0438380f7006a 0x8c0128019002e 0x107c1d3404d80ba) (w 0xd5c36780810012 0xd4030806901ee 0x8c0128019002e 0x3e4026806b00ba)) (q (w 0x2600b806b009a 0x17400482f31401 0x260028023004a 0x67201ac29d0d45) (w 0x1360ca874305fe 0x1c6c37e80a7125d 0x9c08c8157004e 0xe4416182c1009a)))) (q (q (q (w 0xe439584eb0892 0x1c7438d8129105e 0x1c7c39287210e46 0x46c01386fd0d66) (w 0xfc00b80230032 0xa6a02ec0250012 0xbc417f81d1014e 0x12440ce80ab00da)) (q (w 0xea416482c70742 0x84438a84eb0892 0x1c3c38587070e0a 0x46c35887090e1a) (w 0x1e52034c393002e 0xa1c65d406b99ba 0x19b4066815680db 0xb64026819f00da))) (q (q (w 0x75c3c186c10072 0x37141ea82b90576 0x35e400b82110046 0x8c00c80270222) (w 0x1ac1388129002e 0x17403480170422 0xe60128009007e 0x21543cd82bf13dd)) (q (w 0x1a401c8c1b0f1e 0xe6004801700ba 0xfe34980f90d29 0xe600b80270072) (w 0x33e4026c0610089 0x9c37e87170e36 0x43202ec0390046 0x1840554069848a)))))))) (q (q (q (q (q (q (w 0xcb45e0806f033e 0x17400b802305f2 0x20ca035c0090072 0x12c140804500ea) (w 0x1c0438687070e2a 0x2401180250032 0x2600b806b0072 0x3712025c2370089)) (q (w 0x444005804b1af2 0x5c0118019004e 0x9401c805d0012 0x1ac01c80250502) (w 0x8c42a804a8013 0xfc01c80090e7e 0x260028017004e 0x337201cc0490ed9))) (q (q (w 0x1efc3b18cf903ea 0xcc15f838b0a9a 0x46c00b80430072 0xe6004802300a2) (w 0x96c029403f8412 0xf442b980a9069e 0x1c12021cb3115d2 0x8c383871500ce)) (q (w 0x1932024c0250012 0x20b43ca8e310002 0x171c31a404b8e56 0x1c7438d882f0002) (w 0x1240948043075e 0x2401c803f01e2 0x5c01180250032 0xdc41754053804e)))) (q (q (q (w 0x56466e80610416 0xb3c72a405d875e 0x16400082850c36 0x43c08f81131056) (w 0xebc025805300ba 0xfc02481290086 0x8c0128019004e 0xe4004801701e2)) (q (w 0xe6011800900a2 0x7601c801d0d45 0x83c5d2403f8412 0x41ac862b05d6) (w 0x4a402188e70bea 0xafc59d822f0152 0x1a940eb801d0d5a 0x3c40128019007e))) (q (q (w 0x1a4c0118009002e 0x10401c80270d2a 0xe434986950d3e 0x140048023004e) (w 0x1b8c00a86908003 0x26000801b004e 0x24240809b0065 0x153417786a2802f)) (q (w 0x1a9c35682bf0cee 0x9c06d80150d32 0x82400b80090002 0x5e00080310013) (w 0x3fc00b801501f1 0x260008009004e 0x9c00083b50e31 0x1c740ba872a802f))))) (q (q (q (q (w 0x543928719003b 0x1a72011c001004e 0x1a4c35682bf1526 0x2435280270d2a) (w 0x2601186a70d3e 0x18d43918065002d 0x401386950e32 0x9c00887f4802f)) (q (w 0x9600080308047 0xc62508cc51621 0x7ea004c0050011 0x8c0db4033833e) (w 0x8e013801113ea 0x9c00884cd0d21 0xe601180090036 0x324349803d0d55))) (q (q (w 0x9c0088695007b 0xbf406f40398072 0x107466280d1001e 0x40c0718037043e) (w 0x304004800101c2 0x4401c801b0d22 0x1a5401e8023004e 0x16aa007c0270022)) (q (w 0x1aac0db8547141e 0x1a6c01180310d26 0x18ac34a800f0002 0x1401380110072) (w 0x460008106801f 0x2c2011c2870c35 0x323c02a4031804e 0x8240158077002e)))) (q (q (q (w 0x9c39080310a9a 0x44004800f0002 0x960088024802f 0x1dc1df4017802e) (w 0x5c00780091932 0x1942015c0170d3e 0x83466e40318046 0x1a843468d6500f2)) (q (w 0x1a54349869f0d5a 0xc4000869b004e 0x5c00d86910056 0x1b8200bc009001e) (w 0x1b8a015c01b005e 0x7e00d8027003e 0xac00f802f00b5 0xa5200dc0090036))) (q (q (w 0x17c039401f804e 0x9c5fe801e8057 0x3c00b801b01fe 0x22008c0110002) (w 0x940048179043e 0x4600b800f0022 0x3c00b80850011 0x4401386950d26)) (q (w 0x5434c4009800a 0x9c38b80010a4a 0x262c980018012 0x2007c1e70001) (w 0xacc0004011817a 0x5e11a8000802b 0x200dc5350001 0x31c000401f8116)))))) (q (q (q (q (w 0x9e6658000804b 0x2017c0fd0001 0x524000403181d2 0xde03f828e8003) (w 0xe61428057005d 0xc201ec0b50035 0x2ba018c037013a 0x4401880250006)) (q (w 0xc1b4875e8007 0x6c01e83e708ea 0xe400d84750452 0x6c40764003807a) (w 0x10b410140258036 0x242018c0c104fa 0xc01280310002 0x4417c80dc8003))) (q (q (w 0x1baa000c0010006 0x4637a86fb1022 0xc00f82f901cd 0x7c13340018002) (w 0x6000801a8007 0x145c008402597e2 0x15ec05a801f05f2 0x14b4079804f0df6)) (q (w 0x42a008c0b5009e 0x2fc451184f50196 0xcc01740318746 0xba019c7df04da) (w 0x9aa01bc285035e 0xc438e4039835e 0xf639280318e32 0xf6c27683410365)))) (q (q (q (w 0x7b41df84e107a6 0x1e4c3c087770746 0x84437881b70a8e 0x7201fc30b091a) (w 0x1c4019401d80c6 0x1a43ef40338422 0x72020c21108de 0x1043aa401d8066)) (q (w 0x1ad43ae80630e32 0x740008553091a 0x7600f80010022 0x153435c80410f19) (w 0xf437881b7152a 0x440318553003a 0xc200ec01f0002 0xf043788063007e))) (q (q (w 0x1bc40008011003a 0x1274017401d803e 0x199c02382870a6e 0x1df405f83450826) (w 0x97439240318ee6 0x384333403380c6 0x1df405f83450062 0xca018c77300be)) (q (w 0x1aec3be803114c2 0x1d5c03187250f36 0x38424e80468067 0x199a01ec4290a6e) (w 0x9b4017803d00f2 0x1df4000820d0066 0x1c943cd87570d76 0x19c77300c6))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(1,15503843443),(2,33),(4,2056427),(7,15771984011),(8,12214755360),(9,123615579857358102141861919),(10,137451571331226),(11,12282388627),(12,136903090692231),(13,114),(14,8855364960133325258783),(15,235),(16,15704465523),(17,136905372393625),(18,43432857034774),(19,12349530259),(20,123),(21,123315045737123897560793113),(22,991347),(23,136901547188390),(24,8275839684973518049214641386151968),(25,616566683636619858840127938592),(26,126452025417758),(27,16711999671),(28,127005875388566),(29,619041051487842783356552708156),(34,1121523314701385870),(35,14497136790),(38,1121523314701385743),(40,136905372786895),(49,1581239),(61,82473171107974),(68,127008090022023),(70,72543186786529536023511152),(118,966771),(121,15503917263),(162,15089589791725851959306),(172,17594266632206),(210,1324114369164140550),(213,136347630067742),(221,9799024774),(254,25841342136334),(269,1080990362594336880),(288,355825057190502431),(317,1695862),(380,15705333875),(421,53332488683552),(480,136354877882483),(484,136904768422003),(494,508960090112655377),(506,942183),(544,136901547057267),(570,136354877857907),(644,1035941172181098574),(663,16643981405),(728,127001982623774),(755,3350823),(888,15704481907),(978,1080969473349263407),(1007,508942495779250208),(1017,752127529204310030),(1047,864771402066083904),(1106,4612194984014522097711),(1303,136347495628832),(1350,1080977166776803358),(1354,1053968764628787306),(1412,127558852821199),(1504,127008761307302),(1528,355810211233259542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2574537 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x401980130061 0x86c3cd87570d76 0x843cc40138de2 0x7c008801d0026) (w 0x2a3445286ac8027 0x1a5400f86a50d3e 0x4c353801100c6 0xdc00840138002)) (q (w 0x6940ec81fc803b 0xac06785e7028a 0x8c331807117e2 0x1ae43bd878d0ede) (w 0x9240768a950a9a 0x7c3788509003e 0x4c0088001003a 0xd4c15b803a8027))) (q (q (w 0xc940078241002a 0x104c044804700f6 0xe400b852f0696 0x2fc40ac80cb021e) (w 0x16a400080710012 0x262a387a10eee 0xc943b583550481 0x14bc1a58413008e)) (q (w 0x1e4c01280cb0eee 0x4c07685470012 0x1d6a004c0010022 0x260048013005a) (w 0x24009847501d9 0x16c400e81aa8013 0x1a8a007c0090d5a 0x26004800f07ea)))) (q (q (q (w 0x1d431a400f84f6 0x73401383dd105e 0x2c2438e87250826 0x1c8402880f3008a) (w 0x4e2a6801900c6 0x5600087f31781 0xbe400980010422 0x1e94013808c802f)) (q (w 0x1145848015039a 0x640318001002e 0x7c007804d05f2 0x2402880110012) (w 0x9b4220802e802b 0xbe400987870fbe 0x442a68001003e 0x600780150012))) (q (q (w 0x414284c50791 0x104c51740018022 0x413d854701e6 0xa400083c10012) (w 0xd400180088003 0x6c00280290002 0x2001c0070003 0x3400040058016)) (w 0x280030376 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h55 h79 h84 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1176 u95 95),(R u107 Z2207 107),Z3641⟩,⟨(R Z347 u79 79),Z1427,(R (R Z2538 u81 81) u114 114),Z3955⟩,⟨Z607,(R (R Z1656 u95 95) u128 128),(R (R Z2880 u55 55) u184 184),Z4052⟩,⟨Z796,Z1955,(R u63 Z3128 63),Z4149⟩⟩,⟨⟨(R u65 Z127 65),Z1216,(R u107 Z2252 107),Z3854⟩,⟨Z405,Z1478,(R (R Z2642 u119 119) u123 123),(R Z3973 u79 79)⟩,⟨Z637,(R u98 Z1739 98),Z2947,Z4073⟩,⟨Z935,Z2016,(R Z3200 u190 190),(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1286 u81 81) u90 90),(R Z2302 u173 173),Z3910⟩,⟨Z486,Z1507,(R u84 Z2683 84),(R Z4015 u126 126)⟩,⟨Z713,(R u34 Z1813 34),Z2994,Z4097⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2061 u112 112),(R u63 Z3269 63),(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R u63 Z2392 63),(R Z3931 u112 112)⟩,⟨(R u107 Z548 107),(R u63 Z1569 63),(R Z2749 u119 119),Z4034⟩,⟨Z778,(R Z1900 u109 109),(R Z3092 u188 188),(R Z4125 u109 109)⟩,⟨Z1063,(R u98 Z2148 98),Z3489,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),(R (R u107 Z2217 107) u123 123),Z3706⟩,⟨Z353,(R u84 Z1437 84),(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R (R Z2906 u119 119) u128 128),Z4057⟩,⟨Z817,(R (R Z1982 u55 55) u167 167),(R u63 Z3138 63),Z4155⟩⟩,⟨⟨Z139,(R u84 Z1226 84),(R u107 Z2259 107),Z3896⟩,⟨(R u1 Z424 1),Z1490,Z2647,(R Z3978 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1770 u43 43),Z2957,Z4077⟩,⟨(R u84 Z949 84),Z2025,(R u63 Z3237 63),(R u84 Z949 84)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,Z2332,Z3915⟩,⟨(R (R Z510 u66 66) u90 90),Z1515,(R u84 Z2693 84),Z4020⟩,⟨Z718,(R u98 Z1829 98),(R u63 Z3023 63),(R Z4101 u126 126)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2070,(R u63 Z3273 63),(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),(R u127 (R u107 Z2425 107) 127),Z3937⟩,⟨Z565,Z1606,Z2753,Z4038⟩,⟨Z782,(R u34 Z1910 34),Z3111,(R Z4130 u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2157 98),Z3517,(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1191,(R (R u107 Z2222 107) u123 123),Z3756⟩,⟨Z393,(R Z1443 u90 90),Z2603,(R Z3964 u79 79)⟩,⟨Z621,(R u98 (R u65 Z1694 65) 98),(R Z2911 u128 128),Z4062⟩,⟨(R (R Z827 u79 79) u112 112),Z1988,(R u127 Z3163 127),Z4159⟩⟩,⟨⟨(R u84 Z177 84),Z1248,Z2281,Z3901⟩,⟨(R u65 Z443 65),(R Z1496 u95 95),Z2664,Z3985⟩,⟨Z671,(R u107 Z1781 107),(R Z2961 u123 123),(R Z4083 u109 109)⟩,⟨(R u84 Z953 84),Z2041,(R u63 Z3246 63),(R u84 Z953 84)⟩⟩,⟨⟨(R u65 Z239 65),Z1361,Z2343,(R Z3919 u79 79)⟩,⟨Z518,(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R Z2726 u55 55) u181 181),(R Z4025 u112 112)⟩,⟨Z722,Z1850,(R u63 Z3036 63),Z4106⟩,⟨(R u84 Z1021 84),Z2100,Z3321,(R u84 Z1021 84)⟩⟩,⟨⟨Z320,Z1401,(R Z2459 u176 176),Z3943⟩,⟨Z594,(R Z1629 u160 160),Z2761,Z4044⟩,⟨Z786,(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),(R Z4136 u112 112)⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3560,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1202,Z2240,Z3799⟩,⟨Z401,(R Z1469 u157 157),(R (R Z2620 u55 55) u179 179),(R Z3968 u79 79)⟩,⟨Z631,(R u98 Z1731 98),(R Z2935 u185 185),Z4067⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2009 u119 119),Z3186,Z4163⟩⟩,⟨⟨Z194,Z1277,Z2296,Z3905⟩,⟨(R u65 Z450 65),Z1501,Z2679,Z4005⟩,⟨Z703,(R u107 Z1792 107),Z2965,Z4091⟩,⟨Z963,Z2053,(R u63 Z3265 63),Z963⟩⟩,⟨⟨Z282,Z1369,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3925⟩,⟨Z541,(R u63 Z1562 63),Z2743,Z4030⟩,⟨(R Z748 u143 143),Z1882,Z3075,Z4111⟩,⟨Z1039,(R u34 Z2125 34),Z3357,Z1039⟩⟩,⟨⟨Z333,Z1413,Z2512,Z3948⟩,⟨Z600,Z1646,(R (R (R Z2801 u86 86) u114 114) u126 126),Z4048⟩,⟨Z792,(R u98 Z1944 98),Z3124,(R (R Z4140 u112 112) u126 126)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u107 Z2200 107),Z3633,(R (R Z1153 u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R u107 Z2209 107),Z3642⟩,⟨(R Z348 u79 79),(R u84 Z1428 84),(R (R Z2539 u81 81) u114 114),Z3956⟩,⟨Z612,(R (R Z1657 u95 95) u128 128),(R (R Z2881 u55 55) u184 184),Z4053⟩,⟨Z797,Z1958,(R u63 Z3135 63),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1217,(R u107 Z2253 107),Z3866⟩,⟨(R u1 Z417 1),Z1480,(R Z2644 u123 123),(R Z3975 u79 79)⟩,⟨Z643,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2948,Z4074⟩,⟨Z936,Z2019,(R Z3201 u190 190),Z936⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1290 18),Z2329,Z3912⟩,⟨Z489,Z1509,Z2690,Z4017⟩,⟨Z714,(R u98 Z1826 98),(R (R (R Z3016 u90 90) u114 114) u126 126),Z4098⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2062 u112 112),(R u63 Z3270 63),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z308,(R (R Z1389 u95 95) u123 123),(R u63 Z2396 63),Z3934⟩,⟨(R u107 Z554 107),(R u63 Z1571 63),(R Z2750 u119 119),Z4035⟩,⟨Z779,(R Z1903 u109 109),(R Z3093 u188 188),(R Z4127 u109 109)⟩,⟨Z1064,(R u98 Z2151 98),Z3495,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1182,(R (R u107 Z2219 107) u123 123),Z3725⟩,⟨Z384,(R u84 Z1438 84),(R u34 (R u18 Z2561 18) 34),(R Z3960 u126 126)⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),(R (R Z2907 u119 119) u128 128),Z4059⟩,⟨Z820,(R (R Z1983 u55 55) u167 167),(R u63 Z3139 63),Z4156⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),(R u84 Z1227 84),Z2265,(R Z3897 u79 79)⟩,⟨(R u65 Z434 65),Z1491,Z2652,(R Z3979 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),(R u107 Z1777 107),Z2958,(R Z4078 u126 126)⟩,⟨(R u84 Z950 84),Z2028,(R u63 Z3240 63),(R u84 Z950 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1350,Z2333,Z3916⟩,⟨Z512,Z1516,(R (R Z2721 u55 55) u181 181),Z4021⟩,⟨Z719,(R u98 Z1836 98),(R u63 Z3025 63),(R Z4102 u126 126)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2088 u43 43),(R u63 Z3274 63),(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),Z2453,Z3938⟩,⟨Z575,Z1609,Z2755,(R Z4040 u109 109)⟩,⟨Z783,(R u34 Z1922 34),Z3112,(R Z4131 u109 109)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u98 Z2158 98),Z3521,(R (R Z1071 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2223,Z3773⟩,⟨Z394,Z1447,(R (R Z2615 u55 55) u179 179),(R Z3965 u79 79)⟩,⟨Z622,(R u98 (R u65 Z1695 65) 98),Z2912,Z4063⟩,⟨(R (R Z828 u79 79) u112 112),(R Z2005 u119 119),(R u127 Z3165 127),Z4160⟩⟩,⟨⟨(R u84 Z184 84),Z1259,Z2283,Z3902⟩,⟨(R u65 Z446 65),(R Z1497 u95 95),(R Z2671 u20 20),Z3987⟩,⟨Z698,(R u107 Z1789 107),(R Z2962 u123 123),(R Z4084 u109 109)⟩,⟨Z960,Z2043,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z960⟩⟩,⟨⟨Z244,(R Z1364 u155 155),Z2345,Z3922⟩,⟨Z524,(R (R (R Z1552 u86 86) u90 90) u126 126),Z2732,Z4026⟩,⟨Z723,Z1852,Z3071,Z4108⟩,⟨Z1023,(R u107 Z2106 107),Z3325,Z1023⟩⟩,⟨⟨Z329,Z1404,(R Z2460 u176 176),Z3944⟩,⟨Z595,(R Z1630 u160 160),Z2762,Z4045⟩,⟨Z787,(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128),(R Z4137 u112 112)⟩,⟨Z1129,Z2166,Z3582,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u84 Z1213 84),Z2241,Z3800⟩,⟨Z402,(R Z1470 u157 157),Z2623,(R Z3969 u79 79)⟩,⟨Z632,(R u98 Z1732 98),Z2944,(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2010 u119 119),Z3187,(R Z4164 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R Z2297 u173 173),Z3906⟩,⟨(R u65 Z452 65),Z1502,(R u84 Z2680 84),Z4009⟩,⟨Z707,Z1795,Z2966,Z4092⟩,⟨(R Z969 u81 81),Z2056,(R u63 Z3266 63),(R Z969 u81 81)⟩⟩,⟨⟨Z288,Z1370,Z2382,Z3927⟩,⟨(R u107 Z542 107),(R u63 Z1563 63),Z2746,Z4031⟩,⟨(R Z749 u143 143),Z1888,Z3079,Z4112⟩,⟨Z1043,(R u34 Z2128 34),Z3422,Z1043⟩⟩,⟨⟨Z336,(R Z1418 u20 20),Z2513,Z3949⟩,⟨Z601,(R Z1653 u95 95),(R (R (R Z2804 u86 86) u114 114) u126 126),(R Z4049 u126 126)⟩,⟨Z793,(R u98 Z1948 98),(R u63 Z3125 63),Z4141⟩,⟨(R (R Z1154 u55 55) u151 151),(R u107 Z2201 107),Z3635,(R (R Z1154 u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u107 Z2211 107),Z3697⟩,⟨(R Z350 u79 79),(R u84 Z1429 84),(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u184 184),(R Z4055 u109 109)⟩,⟨Z814,Z1962,(R u63 Z3136 63),Z4153⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R u107 Z2257 107),Z3868⟩,⟨(R u1 Z420 1),Z1481,(R (R Z2645 u119 119) u123 123),(R Z3976 u79 79)⟩,⟨Z650,Z1746,Z2955,Z4075⟩,⟨(R Z941 u20 20),Z2020,(R u63 Z3233 63),(R Z941 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),Z2330,Z3913⟩,⟨Z498,Z1510,(R u84 Z2691 84),Z4018⟩,⟨Z716,(R u98 Z1827 98),(R (R (R Z3017 u90 90) u114 114) u126 126),Z4099⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2063 u112 112),(R u63 Z3271 63),(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z309,(R (R Z1390 u95 95) u123 123),(R u63 Z2398 63),Z3935⟩,⟨(R u107 Z558 107),(R u63 Z1572 63),Z2751,Z4036⟩,⟨Z780,(R Z1904 u109 109),(R Z3094 u188 188),(R Z4128 u109 109)⟩,⟨Z1065,(R u98 Z2152 98),Z3496,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1184,(R (R u107 Z2220 107) u123 123),Z3726⟩,⟨Z388,Z1439,Z2594,(R Z3961 u79 79)⟩,⟨Z617,(R u98 (R u65 Z1689 65) 98),(R (R Z2909 u119 119) u128 128),Z4060⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1984 u55 55) u167 167),(R u63 Z3140 63),(R Z4157 u126 126)⟩⟩,⟨⟨Z172,Z1228,Z2269,Z3898⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),Z2653,(R (R Z3980 u79 79) u126 126)⟩,⟨(R (R Z668 u79 79) u109 109),Z1778,(R Z2959 u123 123),Z4079⟩,⟨(R u84 Z951 84),Z2031,(R u63 Z3242 63),(R u84 Z951 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1351,Z2339,(R Z3917 u126 126)⟩,⟨Z513,Z1529,(R (R Z2722 u55 55) u181 181),Z4022⟩,⟨Z720,(R u98 Z1837 98),(R u63 Z3029 63),(R Z4104 u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u107 Z2093 107),Z3317,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨Z317,Z1394,(R Z2456 u176 176),(R Z3939 u126 126)⟩,⟨(R Z587 u140 140),Z1617,Z2756,(R Z4041 u112 112)⟩,⟨Z784,(R u98 Z1932 98),Z3113,(R (R Z4132 u109 109) u126 126)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2160 98),Z3525,(R (R Z1072 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1196,Z2235,Z3774⟩,⟨Z398,Z1455,(R (R Z2616 u55 55) u179 179),(R Z3966 u79 79)⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R Z2933 u185 185),(R Z4064 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2007 u119 119),(R (R Z3175 u109 109) u126 126),(R Z4161 u126 126)⟩⟩,⟨⟨Z185,Z1273,Z2284,Z3903⟩,⟨(R u65 Z447 65),(R Z1499 u95 95),(R Z2673 u20 20),Z3993⟩,⟨Z700,(R u107 Z1790 107),Z2963,(R Z4085 u112 112)⟩,⟨Z961,Z2044,(R u127 Z3255 127),Z961⟩⟩,⟨⟨Z275,(R Z1366 u155 155),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3923⟩,⟨Z529,(R u63 Z1557 63),Z2733,Z4028⟩,⟨(R Z746 u143 143),Z1866,Z3073,Z4109⟩,⟨Z1027,(R Z2115 u109 109),Z3327,Z1027⟩⟩,⟨⟨Z330,Z1406,Z2488,Z3945⟩,⟨Z598,(R Z1631 u160 160),Z2767,Z4046⟩,⟨Z789,(R u98 Z1942 98),(R Z3121 u123 123),(R Z4138 u112 112)⟩,⟨Z1132,(R u107 Z2197 107),Z3613,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u84 Z1214 84),Z2242,Z3823⟩,⟨Z403,(R Z1471 u157 157),Z2630,(R (R Z3971 u79 79) u109 109)⟩,⟨Z633,(R u98 Z1735 98),Z2945,(R Z4070 u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2011,(R Z3198 u190 190),Z4165⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1282 u81 81) u90 90),(R Z2299 u173 173),(R Z3908 u109 109)⟩,⟨Z455,Z1503,Z2681,Z4011⟩,⟨Z709,(R u34 Z1802 34),Z2978,Z4094⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2058 u112 112),(R u63 Z3267 63),(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1375,(R u63 Z2385 63),Z3928⟩,⟨Z546,(R u63 Z1566 63),(R Z2747 u119 119),Z4032⟩,⟨(R Z750 u143 143),Z1894,Z3081,(R Z4113 u126 126)⟩,⟨Z1044,(R u34 Z2131 34),Z3445,Z1044⟩⟩,⟨⟨Z342,(R u84 Z1425 84),Z2525,(R Z3951 u109 109)⟩,⟨Z604,(R (R Z1654 u95 95) u128 128),(R (R (R Z2805 u86 86) u114 114) u126 126),Z4050⟩,⟨Z794,(R u98 Z1949 98),(R u63 Z3126 63),Z4145⟩,⟨(R (R Z1155 u55 55) u151 151),(R u107 Z2203 107),Z3637,(R (R Z1155 u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1180 u95 95) u119 119),(R u107 Z2214 107),Z3703⟩,⟨(R Z351 u79 79),Z1430,(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R (R Z2884 u55 55) u184 184),(R Z4056 u112 112)⟩,⟨Z815,(R (R Z1979 u55 55) u167 167),(R u63 Z3137 63),Z4154⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1225 84),(R u107 Z2258 107),Z3895⟩,⟨(R u1 Z421 1),Z1482,(R (R Z2646 u119 119) u123 123),(R Z3977 u79 79)⟩,⟨Z652,Z1765,Z2956,Z4076⟩,⟨(R u84 Z948 84),Z2021,(R u63 Z3236 63),(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),Z2331,Z3914⟩,⟨(R (R Z509 u66 66) u90 90),Z1513,(R u84 Z2692 84),Z4019⟩,⟨Z717,(R u98 Z1828 98),(R u63 Z3019 63),Z4100⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2064,(R u63 Z3272 63),(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z310,(R Z1391 u123 123),(R u63 Z2402 63),Z3936⟩,⟨(R Z559 u79 79),(R u63 Z1573 63),(R Z2752 u119 119),Z4037⟩,⟨Z781,Z1905,(R Z3096 u188 188),(R Z4129 u109 109)⟩,⟨Z1069,(R u98 Z2154 98),Z3506,Z1069⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1190,(R (R u107 Z2221 107) u123 123),Z3729⟩,⟨Z392,(R u84 Z1440 84),Z2596,(R Z3963 u79 79)⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),(R (R Z2910 u119 119) u128 128),Z4061⟩,⟨(R (R Z826 u79 79) u112 112),Z1985,(R u127 Z3161 127),Z4158⟩⟩,⟨⟨(R u84 Z175 84),Z1235,(R Z2275 u112 112),Z3900⟩,⟨(R u65 Z440 65),(R Z1495 u95 95),Z2655,Z3983⟩,⟨(R (R Z670 u79 79) u109 109),(R u107 Z1780 107),(R Z2960 u123 123),Z4080⟩,⟨(R u84 Z952 84),Z2040,(R u63 Z3243 63),(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1356,Z2341,Z3918⟩,⟨Z517,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R Z2724 u55 55) u181 181),(R Z4024 u109 109)⟩,⟨Z721,(R u98 Z1839 98),(R u63 Z3031 63),(R Z4105 u112 112)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u107 Z2094 107),Z3318,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z318,Z1400,(R Z2458 u176 176),(R Z3940 u79 79)⟩,⟨Z593,(R Z1628 u160 160),Z2757,Z4042⟩,⟨Z785,(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R Z4135 u112 112)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2161 98),Z3553,(R (R Z1074 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1197,Z2236,Z3794⟩,⟨Z400,Z1457,(R (R Z2619 u55 55) u179 179),(R Z3967 u79 79)⟩,⟨Z630,(R u98 Z1730 98),(R Z2934 u185 185),Z4066⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2008 u119 119),Z3184,Z4162⟩⟩,⟨⟨(R u84 Z186 84),Z1274,Z2285,Z3904⟩,⟨(R u65 Z449 65),Z1500,Z2678,(R Z3997 u109 109)⟩,⟨Z701,Z1791,(R Z2964 u123 123),(R Z4086 u112 112)⟩,⟨Z962,Z2047,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z962⟩⟩,⟨⟨Z277,(R Z1367 u155 155),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3924⟩,⟨(R Z536 u43 43),(R u63 Z1560 63),Z2735,Z4029⟩,⟨(R Z747 u143 143),Z1881,Z3074,Z4110⟩,⟨Z1038,Z2117,Z3328,Z1038⟩⟩,⟨⟨Z332,Z1407,Z2499,Z3946⟩,⟨Z599,Z1644,Z2782,Z4047⟩,⟨Z790,(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),(R Z4139 u112 112)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u107 Z2198 107),Z3632,(R (R Z1151 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u84 Z1215 84),(R Z2247 u43 43),Z3848⟩,⟨Z404,(R Z1473 u157 157),(R (R Z2641 u119 119) u123 123),(R (R Z3972 u79 79) u112 112)⟩,⟨Z634,(R u98 Z1736 98),Z2946,Z4071⟩,⟨Z917,Z2013,(R Z3199 u190 190),(R Z4166 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1285 u81 81) u90 90),(R Z2300 u173 173),(R Z3909 u112 112)⟩,⟨Z463,Z1504,(R u84 Z2682 84),Z4013⟩,⟨Z711,(R u34 Z1811 34),Z2989,Z4096⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2059 u112 112),(R u63 Z3268 63),(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1381,(R u63 Z2390 63),(R Z3930 u109 109)⟩,⟨(R u107 Z547 107),(R u63 Z1568 63),(R Z2748 u119 119),(R Z4033 u126 126)⟩,⟨Z777,(R Z1899 u109 109),Z3087,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1048,(R u98 Z2145 98),Z3488,Z1048⟩⟩,⟨⟨Z345,Z1426,(R (R Z2537 u81 81) u114 114),(R Z3952 u112 112)⟩,⟨Z606,(R (R Z1655 u95 95) u128 128),Z2859,Z4051⟩,⟨Z795,(R u98 Z1950 98),(R u63 Z3127 63),Z4147⟩,⟨Z1158,(R u107 Z2205 107),Z3639,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
