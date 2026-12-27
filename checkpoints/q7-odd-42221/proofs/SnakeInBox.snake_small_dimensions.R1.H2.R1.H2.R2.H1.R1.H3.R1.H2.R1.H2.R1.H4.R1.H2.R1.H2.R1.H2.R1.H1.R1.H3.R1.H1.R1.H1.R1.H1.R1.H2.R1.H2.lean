import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2444095 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044950) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8120508441) (lf 12986944728738600517664) (lf 3522841)) (node (lf 29139004465171) (lf 56630687899719) (lf 128108608659657) (lf 3490135)) (node (lf 1826975) (lf 53331750363153) (lf 110621361574202983892762670) (lf 15033171975)) (node (lf 11611234467) (lf 1794139) (lf 1711436586065690716) (lf 136350985551916))) (node (node (node (lf 73735) (lf 136354877866086) (lf 73735) (lf 73735)) (lf 12685058221) (lf 7181475939) (lf 3457325)) (node (lf 99516339626117) (lf 128106595131529) (lf 16040960235) (lf 3359079)) (node (lf 10805813393) (lf 51132995510293) (lf 13577312605488510992464) (lf 125354526933016)) (node (lf 130304812884139) (lf 53332555767837) (lf 14093884496544365527102) (lf 14227767363))) (node (node (lf 86321394720901) (lf 17248526513) (lf 129757741613220) (lf 3227973)) (node (lf 1269787) (lf 1925339) (lf 68726792429645) (lf 3252619)) (node (lf 55528357437477) (lf 1540295950055694406) (lf 9445818464107209818288) (lf 125354795368476)) (node (lf 1958063) (lf 139103322218701) (lf 141304224751841) (lf 131954818023496))) (node (node (lf 1187857) (lf 55530236715013) (lf 62129454243881) (lf 3342667)) (node (lf 121506572230805) (lf 14832738445) (lf 139104127590605) (lf 3539325)) (node (lf 1026919682631049378) (lf 48933972287513) (lf 2039929) (lf 15435874344)) (node (lf 1080961229026328720) (lf 69825498701911) (lf 3350935) (lf 16644694136)))) (node (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 12617859226) (lf 123710025212121) (lf 3227941)) (node (lf 46731190542357) (lf 13826064583) (lf 136905372803301) (lf 3408225)) (node (lf 53328528777241) (lf 101553901283135817486237712) (lf 132507192058031) (lf 16643981319)) (node (lf 26941055131685) (lf 14832853147) (lf 1711436585126035516) (lf 109963242962996))) (node (node (node (lf 40134926082057) (lf 138554572243056) (lf 40134926082057) (lf 40134926082057)) (lf 16980091053) (lf 1876069) (lf 3473717)) (node (lf 954848893111279748) (lf 8560262138234951729288) (lf 62129722712165) (lf 3506535)) (node (lf 15100813465) (lf 1531272257522401300) (lf 13577312604388730732592) (lf 138548666662936)) (node (lf 8707709976289488486564) (lf 68725718556749) (lf 17181958366) (lf 15435874371))) (node (node (lf 112711552966797) (lf 17181409440) (lf 13208400242012188368994) (lf 3227975)) (node (lf 119857371906203) (lf 7315529805) (lf 132507057873125) (lf 3449251)) (node (lf 55528894341157) (lf 66526426882133) (lf 974947) (lf 138548935098396)) (node (lf 26941055115281) (lf 121510330736797) (lf 17249050849) (lf 14227767375))) (node (node (lf 3288473609) (lf 97926681079912863791333380) (lf 66528037642341) (lf 3293521)) (node (lf 8117414157133615939732) (lf 647239) (lf 8855504637150434525356) (lf 3441023)) (node (lf 1892515) (lf 123709622493385) (lf 140754200363224) (lf 17046683688)) (node (lf 4094074917) (lf 69825364418591) (lf 3514795) (lf 17047347326)))) (node (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 68723570810925) (lf 141302345474209) (lf 3522857)) (node (lf 46732801187861) (lf 57729259987013) (lf 1080992019110461640) (lf 3514795)) (node (lf 88521357631641) (lf 123709085524113) (lf 8855513644349823500462) (lf 94568200896536)) (node (lf 90673421238059478307651620) (lf 1810525) (lf 140754468700348) (lf 12080300084))) (node (node (node (lf 110511187435657) (lf 139654889193596) (lf 110511187435657) (lf 110511187435657)) (lf 16980091061) (lf 13134550210374361710628) (lf 3277117)) (node (lf 1253401) (lf 745551) (lf 59930565189677) (lf 3375473)) (node (lf 11476967587) (lf 121510599237781) (lf 141303419347177) (lf 98966515908636)) (node (lf 4228259887) (lf 139103322218715) (lf 141304359002353) (lf 17046683715))) (node (node (lf 647215) (lf 565315) (lf 130857454854342) (lf 3424585)) (node (lf 33537319477269) (lf 5167947789) (lf 130307900350637) (lf 3187075)) (node (lf 99517413499043) (lf 53332287348761) (lf 811059) (lf 548904)) (node (lf 11215841098488869093392) (lf 8265136760400524181660) (lf 9482770506747171700960) (lf 15034081376))) (node (node (lf 5436219409) (lf 117111478853765) (lf 66527500738601) (lf 3424597)) (node (lf 4228128799) (lf 1695943) (lf 62129856929895) (lf 10469212167)) (node (lf 7046766629) (lf 119311307448473) (lf 140754200363224) (lf 11543371820)) (node (lf 103366241058964) (lf 1144036915530023070) (lf 3178765) (lf 126458065109076)))) (node (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (lf 1548469) (lf 9445746397716005126304) (lf 3309867)) (node (lf 117108525703317) (lf 99135754527523827993837576) (lf 7449976939) (lf 3424613)) (node (lf 15100813471) (lf 1794261) (lf 62129856913489) (lf 13892780056)) (node (lf 97318390292621) (lf 68725718605909) (lf 69826438225983) (lf 131953475846196))) (node (node (lf 24740957921293) (lf 139100905971885) (lf 128108474179749) (lf 3350935)) (node (lf 10805780629) (lf 1794253) (lf 62129722662957) (lf 3482023)) (node (lf 55528088969251) (lf 1540282755513507910) (lf 141303419314353) (lf 13892812828)) (node (lf 1450159) (lf 139103053766813) (lf 17249067257) (lf 13422477384))) (node (node (lf 1433759) (lf 46734412161093) (lf 57731273498697) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 132507057823917) (lf 3416479)) (node (lf 125906229502117) (lf 53332287332425) (lf 8121147479) (lf 14227767336)) (node (lf 11879686289) (lf 9298167940976408625308) (lf 3227907) (lf 15436734566))) (node (node (lf 11879587985) (lf 954875284611965060) (lf 62129453998121) (lf 3359063)) (node (lf 1319071) (lf 53331750395977) (lf 69826572574767) (lf 13422362631)) (node (lf 1400875) (lf 136904298930329) (lf 8389615707) (lf 123156845821996)) (node (lf 103366241058964) (lf 53332690018385) (lf 3260687) (lf 139652204838996))))) (node (node (node (node (node (lf 1335429) (lf 16643981398) (lf 1335429) (lf 1335429)) (lf 1540266) (lf 12986944728738600452128) (lf 3522845)) (node (lf 46731190509587) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3359067)) (node (lf 1318945) (lf 62127843385361) (lf 132507192090855) (lf 15301640199)) (node (lf 15772000427) (lf 12765696389844770185242) (lf 1711436586065690684) (lf 138550008840236))) (node (node (node (lf 581639) (lf 138553901154406) (lf 581639) (lf 581639)) (lf 12685058205) (lf 6778806307) (lf 3522861)) (node (lf 117108525670533) (lf 8560262142083443769540) (lf 15906726059) (lf 3408231)) (node (lf 15100813469) (lf 1531274456747122756) (lf 13577312605488510992432) (lf 126454038577176)) (node (lf 130303739125901) (lf 68725987057741) (lf 14093884494345342271550) (lf 704579))) (node (node (lf 95117487743109) (lf 17248526497) (lf 1062977070777794724) (lf 3342661)) (node (lf 50029859659795) (lf 128657491869900) (lf 68726792429613) (lf 3375481)) (node (lf 29139809902597) (lf 1777753) (lf 9445818464106941382832) (lf 126454307012636)) (node (lf 1450033) (lf 123709890863261) (lf 17249050873) (lf 136352864600136))) (node (node (lf 2214731789) (lf 55531042086981) (lf 66527500755017) (lf 3178833)) (node (lf 121506572230797) (lf 15906480269) (lf 139104127590573) (lf 3359103)) (node (lf 1026915284114751620) (lf 66526426865689) (lf 8121032793) (lf 16107044904)) (node (lf 3557187603) (lf 53332690001951) (lf 3416479) (lf 16912449615)))) (node (node (node (node (lf 1409392645) (lf 126458870415456) (lf 1409392645) (lf 1409392645)) (lf 1392794) (lf 123710025212113) (lf 3408169)) (node (lf 46730922074117) (lf 15436726471) (lf 132506789388489) (lf 3440993)) (node (lf 53328528777233) (lf 132505178579145) (lf 140203907735727) (lf 16912449543)) (node (lf 33538393350181) (lf 1827035) (lf 139104127525053) (lf 12080242740))) (node (node (node (lf 79791760533807327459983364) (lf 139654083887216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16980091037) (lf 57731139264581) (lf 3506485)) (node (lf 954862087519248516) (lf 8560262142083443769480) (lf 68727060930667) (lf 3359083)) (node (lf 15100813457) (lf 1531274456545656852) (lf 132507192107217) (lf 139648178307096)) (node (lf 8707709976289488486540) (lf 51132995575837) (lf 140754603065566) (lf 16107044931))) (node (node (lf 918828892453707908) (lf 140750106263712) (lf 13208400238713586335814) (lf 3342663)) (node (lf 1286173) (lf 5436448781) (lf 139104396091627) (lf 3473785)) (node (lf 55528357404677) (lf 48934106603545) (lf 974899) (lf 139648446742556)) (node (lf 62125695672361) (lf 139103053717661) (lf 17249018097) (lf 14228774996))) (node (node (lf 5435957257) (lf 97926681115943859833552900) (lf 62129454227529) (lf 3342673)) (node (lf 8117414157133615939724) (lf 778319) (lf 9298240007368015970476) (lf 3473791)) (node (lf 1892527) (lf 136904298930389) (lf 17181909224) (lf 98967589650476)) (node (lf 3557072917) (lf 140202833862875) (lf 3547567) (lf 14227783764)))) (node (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (lf 68723570810909) (lf 123709622460577) (lf 3162411)) (node (lf 46732801122309) (lf 48933703852101) (lf 1117024664621465800) (lf 3539297)) (node (lf 10805829789) (lf 132505178546321) (lf 9372026984762365821102) (lf 98966247473176)) (node (lf 90673421184014633310388236) (lf 53332555817045) (lf 1153060608667254972) (lf 123157382692916))) (node (node (lf 83572548509828) (lf 12684992669) (lf 13134568224772871192612) (lf 3326269)) (node (lf 2214797333) (lf 876623) (lf 68726792478765) (lf 3408241)) (node (lf 1400995) (lf 990910679573102740) (lf 132507057856689) (lf 10469531676)) (node (lf 7449485359) (lf 123709890977949) (lf 17249067261) (lf 13422420040))) (node (node (lf 9961593105864873607174) (lf 581699) (lf 1908841) (lf 3457353)) (node (lf 51129505521685) (lf 7315628109) (lf 139104127639725) (lf 3219847)) (node (lf 125905692565667) (lf 66526426882121) (lf 1666398940256026674) (lf 13422362664)) (node (lf 11879702701) (lf 9298167940976811344028) (lf 3162371) (lf 15301640271))) (node (node (lf 11879456909) (lf 125907571875973) (lf 57731139051561) (lf 3473749)) (node (lf 6375612447) (lf 1827023) (lf 69826572574827) (lf 327687)) (node (lf 3288670217) (lf 136903762026649) (lf 140754200363224) (lf 13892943916)) (node (lf 12617949348) (lf 1843297) (lf 3162383) (lf 131955623329876)))) (node (node (node (node (lf 11074183301) (lf 138553766936676) (lf 11074183301) (lf 11074183301)) (lf 1548461) (lf 9445746397715736690848) (lf 3326251)) (node (lf 99516071190661) (lf 99135754527527676485877768) (lf 7449960547) (lf 3457381)) (node (lf 88521223381137) (lf 1786068) (lf 62129856716849) (lf 116558433779736)) (node (lf 130304007577771) (lf 51133398294557) (lf 14093884496544902529118) (lf 136351522422836))) (node (node (lf 24740957888517) (lf 139100905971869) (lf 129757943210180) (lf 3547567)) (node (lf 14563877013) (lf 1925325) (lf 68727060930637) (lf 3506545)) (node (lf 55528357404707) (lf 1540295950055702615) (lf 132506789224625) (lf 116558702215196)) (node (lf 16040468655) (lf 123709890928845) (lf 17249067249) (lf 123158724870216))) (node (node (lf 1695903) (lf 55530505183301) (lf 57731273498665) (lf 3244363)) (node (lf 88521223397525) (lf 14832738501) (lf 139104396091597) (lf 3441021)) (node (lf 125905692565637) (lf 66526963769429) (lf 8523800679) (lf 704552)) (node (lf 16174686381) (lf 1826911) (lf 3252619) (lf 16107044943))) (node (node (lf 7674638256168252833928) (lf 1026932878649892996) (lf 66527500509225) (lf 3408215)) (node (lf 14966595743) (lf 62127843418185) (lf 69826438324327) (lf 1695751)) (node (lf 58826892337187) (lf 136903761928345) (lf 8523833451) (lf 125355869110316)) (node (lf 3557105689) (lf 53332689952801) (lf 3293455) (lf 15033172054))))) (node (node (node (node (node (lf 1327236) (lf 16912449622) (lf 1327236) (lf 1327236)) (lf 1540250) (lf 12986944728738332016672) (lf 3178785)) (node (lf 46732801122323) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3318163)) (node (lf 53328528793629) (lf 62128917192721) (lf 140203907735787) (lf 15435874311)) (node (lf 1053937981860438178) (lf 14967087323) (lf 1711436586065559612) (lf 139649520484396))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 16980091061) (lf 7181492323) (lf 3178801)) (node (lf 117110136348821) (lf 7969930299079227113608) (lf 16040943787) (lf 3424615)) (node (lf 10805780625) (lf 12544200349672429617172) (lf 111225344864161882050265136) (lf 131951596797976)) (node (lf 130304812916909) (lf 53332555702301) (lf 140754603065566) (lf 15033172035))) (node (node (lf 95118293082253) (lf 12617908384) (lf 1892455) (lf 3162439)) (node (lf 10671595675) (lf 1679437) (lf 59930162339885) (lf 3408249)) (node (lf 55528894308389) (lf 53332287348821) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 62125695688749) (lf 139103322218653) (lf 141304224686305) (lf 138551887888456))) (node (node (lf 5435957261) (lf 55531042021381) (lf 66527500754985) (lf 3211601)) (node (lf 121508719730837) (lf 8707854109071898083468) (lf 130307497500845) (lf 3383707)) (node (lf 1026919682631049348) (lf 66526963769417) (lf 1693419988264484952) (lf 16643981352)) (node (lf 1482805) (lf 69825498701855) (lf 3449251) (lf 16913129596)))) (node (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 1548349) (lf 123710025179297) (lf 3424553)) (node (lf 46732801155093) (lf 1646665) (lf 136904835899593) (lf 3473761)) (node (lf 53328528744465) (lf 132506252353741) (lf 140203773485287) (lf 85772107743256)) (node (lf 59927477755949) (lf 14967070875) (lf 140754468831452) (lf 13893009460))) (node (node (node (lf 84122371432581) (lf 138555109113976) (lf 84122371432581) (lf 84122371432581)) (lf 12685058221) (lf 13134568226422340206660) (lf 3522869)) (node (lf 1302681) (lf 8560262142083443753096) (lf 62129722712109) (lf 3211631)) (node (lf 2885984291) (lf 14832836821) (lf 132507192074417) (lf 10469310492)) (node (lf 8707709976289488437388) (lf 68725718556701) (lf 17114710238) (lf 16643981379))) (node (node (lf 647185) (lf 17181311136) (lf 13208400242012188368966) (lf 3375433)) (node (lf 15944730714125) (lf 6241755205) (lf 132507057873069) (lf 3506553)) (node (lf 55528894275589) (lf 53332287348809) (lf 1007715) (lf 11543085096)) (node (lf 62125695672337) (lf 139103053652125) (lf 17249018081) (lf 704591))) (node (node (lf 3288604689) (lf 125907840344261) (lf 62129454227497) (lf 3375445)) (node (lf 8117414157133615890572) (lf 909391) (lf 9298226494919463764140) (lf 3506559)) (node (lf 15436464290) (lf 123709622493337) (lf 17181909208) (lf 11543273516)) (node (lf 33538661720085) (lf 140202833862815) (lf 3383707) (lf 123159530176596)))) (node (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 68723570745373) (lf 9445746397716005191888) (lf 3195179)) (node (lf 86321931657349) (lf 44535120437257) (lf 1117024664621449416) (lf 3375461)) (node (lf 10805829785) (lf 8265082710607389065360) (lf 1974385) (lf 109961363914776)) (node (lf 90673421238059478307602444) (lf 68725987057755) (lf 139104060407996) (lf 125356405981236))) (node (node (lf 109960827576452) (lf 16980091053) (lf 13134568226422339960868) (lf 3211583)) (node (lf 1677893641) (lf 12175328519692063703106) (lf 68727060930661) (lf 3441009)) (node (lf 1351717) (lf 52232775721031) (lf 141303419347153) (lf 109961632350236)) (node (lf 7449600047) (lf 139103053766869) (lf 141304358969585) (lf 13893173320))) (node (node (lf 1302673) (lf 811075) (lf 62129454243941) (lf 3490121)) (node (lf 51129237020685) (lf 14027432133) (lf 139104396091621) (lf 3375485)) (node (lf 125906229436579) (lf 48934106505241) (lf 8523817079) (lf 647208)) (node (lf 132503030849709) (lf 9298167940976811278492) (lf 3187075) (lf 15302516836))) (node (node (lf 11879456905) (lf 125908377247941) (lf 66528037642313) (lf 3490133)) (node (lf 6375858207) (lf 1958095) (lf 69826572574823) (lf 11543085063)) (node (lf 7046832169) (lf 136904298930377) (lf 8523849851) (lf 116559775957036)) (node (lf 12617949332) (lf 53332690051161) (lf 3211535) (lf 136353669906516)))) (node (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 1548445) (lf 9445746396616225063072) (lf 3391789)) (node (lf 117108257235077) (lf 99135754527527676485861384) (lf 7449960491) (lf 3506533)) (node (lf 10805813401) (lf 1744981) (lf 62129722695761) (lf 10201251864)) (node (lf 103915460059301) (lf 53332555767885) (lf 14093884496544902529086) (lf 138550545711156))) (node (node (lf 42334217805837) (lf 139100905906333) (lf 129757943210148) (lf 3178821)) (node (lf 14563942553) (lf 1794255) (lf 68727060930605) (lf 3539313)) (node (lf 55528894275619) (lf 1540295949653041222) (lf 9445818464107210014928) (lf 10469687324)) (node (lf 1433771) (lf 139103322218709) (lf 17249067233) (lf 125357748158536))) (node (node (lf 1695919) (lf 55531042054213) (lf 66528037642343) (lf 3260747)) (node (lf 88521223397517) (lf 15906480325) (lf 139104396091565) (lf 3473789)) (node (lf 125906229436549) (lf 53332287332377) (lf 8523800663) (lf 15033172008)) (node (lf 132503030833297) (lf 53332690034775) (lf 3285391) (lf 16107823216))) (node (node (lf 1220629) (lf 1026937276964839556) (lf 132506789404901) (lf 3424599)) (node (lf 1302683) (lf 62128917192781) (lf 69826438291503) (lf 14227767303)) (node (lf 1342130966160039970) (lf 1117015867454554312) (lf 8523833435) (lf 126455380754476)) (node (lf 8120606761) (lf 12986944728738600517712) (lf 3326223) (lf 15301640278))))) (node (node (node (node (node (lf 1089541) (lf 17046683734) (lf 1089541) (lf 1089541)) (lf 12617859226) (lf 12986944727638820388896) (lf 3211553)) (node (lf 29139004497941) (lf 98531217821735768159698950) (lf 136904835915977) (lf 3375457)) (node (lf 53328528793625) (lf 101553310987325458780586000) (lf 140203907735783) (lf 16107044871)) (node (lf 1417261) (lf 1810651) (lf 14020088513050138345532) (lf 12080144436))) (node (node (node (lf 40134926016521) (lf 136355548954736) (lf 40134926016521) (lf 40134926016521)) (lf 12684992669) (lf 6913024035) (lf 3424565)) (node (lf 117110136283269) (lf 8560226109437932765320) (lf 1941613) (lf 3457383)) (node (lf 123705863905425) (lf 1531274456747122708) (lf 13577312605488242360368) (lf 136349643374616)) (node (lf 6936768500368374268044) (lf 68725987057693) (lf 17181958382) (lf 15301640259))) (node (node (lf 95118293049477) (lf 17181409456) (lf 108203214782563847118798918) (lf 3211591)) (node (lf 14698127515) (lf 5436448837) (lf 68726792233005) (lf 3424633)) (node (lf 55528088969221) (lf 48934106603593) (lf 1007735) (lf 136349911810076)) (node (lf 62125695688745) (lf 139103053717709) (lf 17249050865) (lf 139651399532616))) (node (node (lf 2214731785) (lf 97926090784102505085681668) (lf 57731273269289) (lf 3244369)) (node (lf 6936696433977169445004) (lf 663631) (lf 139104127393965) (lf 3408255)) (node (lf 1433763) (lf 53332287234073) (lf 141303956185305) (lf 16912449576)) (node (lf 3557187605) (lf 69825364451415) (lf 3482023) (lf 17046683727)))) (node (node (node (node (lf 4630683653) (lf 136354475212896) (lf 4630683653) (lf 4630683653)) (lf 33538661785629) (lf 141302345474257) (lf 3506473)) (node (lf 29139004465157) (lf 44535120453701) (lf 136905372803273) (lf 3490145)) (node (lf 10625473221738958618640) (lf 132506252353737) (lf 140203773452463) (lf 10200875032)) (node (lf 59927477723173) (lf 1794203) (lf 140754468831420) (lf 116560312827956))) (node (node (node (lf 110511187370117) (lf 139654620758136) (lf 110511187370117) (lf 110511187370117)) (lf 12685058205) (lf 13134568226422340206628) (lf 3244349)) (node (lf 1294488) (lf 647245) (lf 68726792478821) (lf 3285391)) (node (lf 1351843) (lf 14564368581) (lf 132507191877809) (lf 94568469331996)) (node (lf 1433647) (lf 123709890978005) (lf 141304359002361) (lf 16912449603))) (node (node (lf 647199) (lf 140750106263712) (lf 16040927463) (lf 3408201)) (node (lf 18143888187405) (lf 7315497029) (lf 139104127639781) (lf 3539321)) (node (lf 88253503491431971867082756) (lf 66526963769431) (lf 1007667) (lf 12080021544)) (node (lf 62125695639569) (lf 9298167940976811344076) (lf 17248952545) (lf 1695830))) (node (node (lf 5436088337) (lf 125908377215173) (lf 66527500738633) (lf 3391829)) (node (lf 1302559) (lf 1712335) (lf 1957999) (lf 10200743943)) (node (lf 3288670245) (lf 136903762026697) (lf 16712007896) (lf 109962706092076)) (node (lf 11363464594523139899412) (lf 1008928926708908190) (lf 3227913) (lf 125358553464916)))) (node (node (node (node (lf 13221568645) (lf 131956697071716) (lf 13221568645) (lf 13221568645)) (lf 1423171020843745308) (lf 9445746397716005191840) (lf 3244331)) (node (lf 99516339658901) (lf 99135754527527676485877828) (lf 1925227) (lf 3391845)) (node (lf 123705863954585) (lf 8855446076609906966672) (lf 62129856946257) (lf 10201194520)) (node (lf 97318390292645) (lf 53332555816989) (lf 2089087) (lf 126455917625396))) (node (node (lf 1155085) (lf 16980091037) (lf 130307766132901) (lf 3277119)) (node (lf 10330573015638421438472) (lf 1695949) (lf 62129722662989) (lf 3457393)) (node (lf 29139809902627) (lf 12618104422856315822150) (lf 132507057660081) (lf 10469629980)) (node (lf 11879702699) (lf 121510733455517) (lf 141304358969569) (lf 116561655005256))) (node (node (lf 1433745) (lf 1613893) (lf 66527500755045) (lf 3162443)) (node (lf 51131384569877) (lf 14832771277) (lf 132507057823949) (lf 3391869)) (node (lf 99517413499013) (lf 66526426882073) (lf 8121147495) (lf 1695784)) (node (lf 16174686383) (lf 9298154428528259072156) (lf 3195139) (lf 15435874383))) (node (node (lf 14026940553) (lf 125908377182341) (lf 66528037642281) (lf 3539285)) (node (lf 10805829787) (lf 1712209) (lf 62129856897071) (lf 12080021511)) (node (lf 10920940892388331913224) (lf 123709622395033) (lf 8389615723) (lf 11543429164)) (node (lf 12148048020) (lf 53332690051153) (lf 3244303) (lf 138552693194836)))) (node (node (node (node (lf 7231862348606289805445) (lf 131956831289446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2072765) (lf 6913040483) (lf 3440941)) (node (lf 117110136316053) (lf 114912455598217) (lf 109412288176133265261609002) (lf 3539301)) (node (lf 123705863938201) (lf 48933972254741) (lf 62129722499121) (lf 123155503644696)) (node (lf 130303739125925) (lf 68725987057749) (lf 14093884496544902398014) (lf 139650057355316))) (node (node (lf 9887797112474236461060) (lf 174826577051678) (lf 127558718357668) (lf 3195205)) (node (lf 972865490711117960) (lf 1925327) (lf 62129722466349) (lf 3359091)) (node (lf 29140078370853) (lf 12618104422856315822150) (lf 8892402629997261095088) (lf 123155772080156)) (node (lf 16040452267) (lf 123709890928797) (lf 141304224751857) (lf 126457259802696))) (node (node (lf 113261375897744) (lf 46734143692805) (lf 62129454243913) (lf 3293515)) (node (lf 121506840682651) (lf 15906611405) (lf 132507057627309) (lf 3506557)) (node (lf 810742502000967812) (lf 66526426865737) (lf 7986798679) (lf 15301640232)) (node (lf 16174686353) (lf 69825498701915) (lf 3326211) (lf 16643981391))) (node (node (lf 46730922074131) (lf 1630279) (lf 136904835916005) (lf 3473751)) (node (lf 14966579355) (lf 62128917192777) (lf 110620845065368920025317422) (lf 704519)) (node (lf 11745468587) (lf 1008925627771322520) (lf 2072701) (lf 131952938975276)) (node (lf 8120606745) (lf 106389051217826615441096736) (lf 3375385) (lf 15435874390))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ce17e83a5080d 0x189241ac1230495 0x1b12312c5f30da2 0x20e636b88378db2) (w 0x189a41dc20d0b05 0xb041eb483d8bca 0x2106118858e907f 0xad42ec86c10cb5)) (q (w 0x1b6433748438002 0x1efc2328752908b 0x212635c869a908f 0x176600085db0bb1) (w 0x1a542edc6e50d41 0x21361b9856c9097 0x19d2427c6d90dad 0x56421e48518bd2))) (q (q (w 0x95c194485389b2 0x215e1d3840090ab 0x178602985e10bf9 0x1140d645fd8c96) (w 0x216e35f855290b3 0x18aa42ec3490f71 0x17ac316462b90a2 0xf0c1d982c28c5b)) (q (w 0x2186253858e90bf 0x19f2431c4e10585 0x219e37488658d92 0x12434c3cb0b29) (w 0x1002435c15502ba 0x19e419d486d87c2 0x176c36145ed8bda 0x21c636486c690df)))) (q (q (q (w 0x1ba2439c01b0009 0xcea43ac6a50d92 0x1ba443bc5e50cfa 0x21ee37286e290f3) (w 0x27c43ec22503e9 0x220643581f290ff 0x7da441c4530add 0x221e04f888590d6)) (q (w 0x21ac444c22503e5 0x1a9636486a49117 0x166c446c87b0d61 0x213c359488f8a46) (w 0x224e36c86889123 0x225e20088958dae 0x1a3a44cc3730add 0x11fc2b5468f8d22))) (q (q (w 0x22761e585909137 0x10fa44fc4890ad1 0x1b4c32c48a1865e 0x228e02982b50bea) (w 0x21ca452c6e50d61 0x229e0f981f5025e 0x22a62cd887b0d0d 0x200a431c4cf10c5)) (q (w 0x170c3cd48ab86f6 0x1b2434c48ad8f3a 0x22c63e5805e915f 0x22ce1bd83710fe9) (w 0x15ca45ac5c30ae5 0x211436245738b82 0x18563698614916f 0x19ba45cc4e30b1d))))) (q (q (q (q (w 0x1b6430e48939126 0x22ee2f2868a8c3b 0x1a5a45ec4dd0b1d 0x230635988bf8db2) (w 0x10fa461c529086a 0x20dc34b48c584de 0x1b7435c86208d2f 0x180e2f586028c43)) (q (w 0xaaa41bc37b1169 0x1b7a155c2ef05e2 0x1ae433948b58d22 0x172412748c78d36) (w 0x232e35c86dc9193 0x18860ca86210b05 0x23362ba84c30b05 0x178c467c6c50ac9))) (q (q (w 0x234e28385a691a3 0x163211cc23903e5 0x163216ec2dd05b6 0x8e246ac4a70722) (w 0x15643ad48d782a2 0x236e31581ee91b3 0x6a246ec37b0ae1 0x229435048df8302)) (q (w 0x22961cf84068d43 0x1b52470c5b30491 0x8dc2c848e390f6 0x15a2473c3cb11cb) (w 0xf842cf48e9891e 0x178c337832891d7 0x23b62d785908bc7 0x163a477c6590569)))) (q (q (q (w 0x13d429048f18b66 0x23d6137843a91e7 0x81247bc17f0405 0x23e647b805f018a) (w 0x232247dc54f0b09 0x19d419548c98252 0x1b24338432b8bd2 0x168247ec6db0bd3)) (q (w 0xa5a2d0c5a30a8e 0x160a2d1c29900d6 0xc1429448ff8aea 0x240e20f842e9203) (w 0x17562ea86570569 0x241603c81bb00bd 0x132c483c4db0585 0x77c0eb805e9213))) (q (q (w 0x243610f85909217 0x10ea487c3490e79 0x2b402f49118992 0x245628184509227) (w 0x169a48bc4d50b19 0x120446249198a0a 0x247611885909237 0x247e0ad81530009)) (q (w 0x160a490c07900bd 0x12d42b289239072 0x1abc31b492588d2 0x8640f945f98bf2) (w 0x1abe1c480c88c6f 0x249e16f84a30585 0x5860b0800302c9 0x17c20b2c6e50cf1)))))) (q (q (q (q (q (w 0xad401f86570da2 0x15aa494c2fd060a 0x24b6244892b8b96 0x82c18c80fd0191) (w 0x10bc2a68582925f 0x5240a2874c9263 0xa6a499c453086a 0x10ba49ac47905fe)) (q (w 0x1b6c34d85870a9a 0x189c31485e50bce 0x179e139843e8bcb 0x177615a85dd0cb9) (w 0xca2171c2e301d9 0x4740764627811a 0x8d42e185928cbb 0x24e61bc856c926f))) (q (q (w 0xc9249dc48d0ad1 0x974194493d84ba 0x24f61ac893c927f 0x250620f84b9085d) (w 0x2444a1c3a11279 0x9742358434928b 0x25261bd856e928f 0xad24a5c41f0859)) (q (w 0xbfc203465b8cb6 0x253e23e843c929b 0xc9a306c6c90c19 0x170c2b548b7916e) (w 0x159434b890292a3 0x25561bd856c92a7 0x7d24abc4870ad1 0x27c0fa4959814a)))) (q (q (q (w 0x257620f844692b7 0x18022fac5f500a5 0x12d42c145eb8bd6 0x257e11681f28c03) (w 0x1a6a4a6c3671299 0x232e2c0869b9196 0x14a4b0c109080d 0x17a0e8c1d10c4a)) (q (w 0x112a312c1d903a6 0x224429449638502 0x10b24b3c58312cb 0x23f41934969915e) (w 0xc9a4b6c58712d7 0x9744a5496f8cde 0x25c61cf83269297 0x109e21284271085))) (q (q (w 0x97419488c70859 0x1a6c2174973868e 0x153c2a8858712eb 0x25c447e858492ef) (w 0x25ee180829a92f3 0x82a4bec4a70b29 0x198415a497f830a 0x26061d385848cc3)) (q (w 0xc9a4c1c091064d 0x136c2c6462b8c56 0x19f645d867c930b 0x22ee19b81650c99) (w 0x117c1408987852e 0x262e28384509313 0xc8a2f7c6c10bdd 0x1b2435a466f8cde))))) (q (q (q (q (w 0x244087498d8d8e 0x11a42b2498f811a 0x19024c9c5591323 0x174c00046418d82) (w 0x46c07645d38da2 0x15642b24995808a 0x26662ba859e932f 0x10024cdc3dd066d)) (q (w 0xc2415a806f072a 0x1b4c36886650cae 0x61232bc63f0c7a 0x19d4193499d894a) (w 0x7f43ae499f8d22 0xf6415c83d29343 0xf66245843a87a7 0x14a24d1c21d0491))) (q (q (w 0xb041e749a585fe 0x1442275c2df09d6 0x10f42d681c1089e 0xf3c16082bd070a) (w 0x15fc18e818709d6 0x269c16d8440934f 0x15fc18e818709d6 0x269e41c858889d7)) (q (w 0x1d8c3ad84bd132e 0x18144c749a988a6 0x101c18b86d100c2 0xa1417b82d70c8a) (w 0xf8c13f845d054e 0xcec19e899712e2 0x19e434486c50ce2 0x1b6c37286d90d92)))) (q (q (q (w 0x162414686d50dae 0x2fc25e855906fa 0x1d5437987630eb6 0x5400e87570ea2) (w 0x26a40978005012a 0x7f41e982110ac2 0x15fc18e839106b6 0xc741e9811d09d6)) (q (w 0x10ba153c9a10afe 0x1a643b1875f097a 0x15242c286db0d92 0x8440fe85650a8e) (w 0x12f440b43178722 0x11a43af44eb8986 0x1b6436283170ec6 0xa9c27585890dae))) (q (q (w 0x26841ad81fd0422 0x7ac19342a78722 0xc5e36d86c90ce2 0x19ba34cc1fd0ebd) (w 0x22d42c4466f8db2 0x12f43b146758cea 0x84418b8589116b 0x1b243388322862f)) (q (w 0xc5c153498f8db6 0xe444d0835b03fa 0x10bc2a48564854f 0xa9c387431788d2) (w 0x268a153c1fd03fe 0xc741e9811d0b76 0x7f40ff870f0afe 0xbbc2a142a7854e))))))) (q (q (q (q (q (q (w 0xaec41f49a385ea 0xbcc1f6805e907f 0x7f438749a98836 0x6124d6c1ff1357) (w 0x1abc055820b0006 0x1d405f80e5107e 0x10241f681bb1352 0x9342d485a70816)) (q (w 0x7942de81290492 0x26b40c3831d0afe 0x118c3b040e5854e 0x1d7a153c84708f6) (w 0x2fa357c149027e 0x7f43ab4847812a 0x26be0fe875a9353 0x2b402f81c108a1))) (q (q (w 0xc419e876104fe 0x114c22e807d017e 0xd240fe8565064e 0xddc4d489af0ab2) (w 0x1b5437286790252 0x19c436b86d90d8a 0x12f42c486db0d92 0xa8a4d8c3910422)) (q (w 0x26aa4d9c2db05ae 0xff24d8c1ff1362 0x15d41f0859b0a32 0x7f42b2875d0ed2) (w 0x26c44d785590692 0x1b5437286e301ca 0x1b5c36c86c50d12 0xe4410884bd0b12)))) (q (q (q (w 0x26d623a87529363 0xd244dbc1fd0aca 0x1b5c36c86c50ab2 0x26e610884bd0b12) (w 0x1b5c36c86c5136d 0x26de10884bd0b12 0x26e44db8555100d 0x26dc1af87b8936f)) (q (w 0x3941c889b11372 0x26de0fe87629363 0x26da4dcc3491001 0x4a41e949b19362) (w 0x195c13449bb823a 0x166c1fe849b058e 0xfc224dc57507c2 0x173c187841b015a))) (q (q (w 0x126c3ae83770766 0x2442a9872d0856 0xc9c19181e70126 0x1afc37186890ce2) (w 0x1b6c37286d90d92 0x15d42c286d50dae 0x1d5c3b487510eaa 0x14541c883490aca)) (q (w 0x15fc18e89bb051a 0x126e0fe875b03fa 0x151416f84a10585 0x84424d45538a86) (w 0x7f43b4449b9356 0x1b6c2c285750caf 0x8441c886c70d92 0x1b1e2ac88068d7f))))) (q (q (q (q (w 0x1afc24d46e38aaa 0x234436b449b8dc6 0x1b8e1af885c8d7f 0x1d6c19e82910645) (w 0x1b8c2b281fd0ea6 0x1b2433c86c50ce2 0x1b5c36d86e50db2 0x15d42aa85850daa)) (q (w 0x8441c8849b0cae 0x39607281ff1362 0x92a148c0cb07ad 0x86c125449b8206) (w 0xb8402283d68caf 0xaf41e7467180f6 0xe241024679856e 0x1b5e0a2877a8713))) (q (q (w 0x14a371c17f040d 0xaf41eb45f98bf2 0x15d42c243d7856e 0xbcc177841a90bb) (w 0x26ae28685a691a3 0x43c2f986d10c09 0xa3c19b45f380a6 0xf9c451428f87fa)) (q (w 0x32410243e787d2 0x181625085a687d3 0x19c60d680150ce1 0x19c40cb8075003d) (w 0xf3c00282db05ae 0x249c06f80e101c6 0x81447c83890302 0xc7411386790406)))) (q (q (q (w 0x60400240e18afe 0x155c22e8564879f 0x19e636c896e8ce3 0x80a36cc8390b01) (w 0x8cc42f88f98306 0x1612070c0e11352 0x86c122485f92d6 0x9142088246924f)) (q (w 0x15fc18e83d30436 0xb7c17081aa8823 0x25be1c285a885c3 0x15fc18e83d71225) (w 0xf5e20881d903a6 0x10461a483630e39 0x38607083d71359 0x3841ebc1fd0e99))) (q (q (w 0x21ec36140e181ca 0x196436986ac81cb 0xb0a32cc2b509fe 0xf3a4d4c4e509a2) (w 0x26c60d681a9008e 0x144ddc1810405 0x26fe1138095137b 0x7560ee81d500bd)) (q (w 0x120eec6e510b5 0x118c2b2485b808e 0x270e2a8842e9383 0x10d24e2c6db0b0d) (w 0x11224e3c6cb1092 0x73c45149c989de 0x272e290852909e6 0x27362388477102d)))))) (q (q (q (q (q (w 0x24e7c25d0531 0x17e411f45d78bae 0x13d420f84488bf3 0x274e2dd824c93a3) (w 0xfba4cec1bf1339 0xbcc1f843ef85e6 0x144e17a851287e3 0xc52288c2f50a21)) (q (w 0xbd4482431585de 0xc1e1738306920b 0xa12141c0230505 0x8c14342858046) (w 0xae010802a850f 0x9aa133c25104cd 0xbb4280426b84a2 0x13fe17684fe8a03))) (q (q (w 0xc22134c25104d1 0x115c481430985ce 0x265e1a7899693ab 0x1962213c255084d) (w 0xb9c494465985da 0x26262af89889253 0xa3a2a9c9a30aa5 0x177c000428f869a)) (q (w 0x177e2fb80528003 0xad2029c5fb00a5 0x1a0c1c142b58cbe 0x127e355849e8707) (w 0x127a1c1c6e50705 0x1ae4329449f8dca 0x17ee35c86a68bef 0x1952329c6b90d6d)))) (q (q (q (w 0x1a4434046558d22 0x194636486508cbf 0x1842311c63b0c45 0x1b4432246118c76) (w 0x184e36886128c77 0x175a31fc6d30c7d 0x1b4c47745d78da6 0x192636086488c8b)) (q (w 0x19a2304c6c10c11 0x1a1402946698d0a 0xad634282b480a7 0x18ca30dc6390c35) (w 0x18e400046338c72 0xa0e12982828003 0xa1a142c2530509 0xba4141428784a6))) (q (q (w 0xa1617482848507 0xa22143c2e9050d 0xbc4145428985e2 0x1cb40a287408517) (w 0x17c06282068c73 0x1d7c25a87628d03 0x74c0ec86808d07 0xc4c03d46818436)) (q (w 0xd3c3e746858062 0x1ed41b287d08d23 0x1a4634887d08d4f 0x86c12280ad0c49) (w 0x1ade28684508d57 0x15a235cc05503c1 0x5044a045698906 0xba42fe82868d83))))) (q (q (q (q (w 0x1b260e585288bfb 0x24d2368c3db0b51 0x15aa369c02906ce 0x23be2df86e58906) (w 0x228a4a0c473139d 0x5440f949cf85fa 0x276625c894693af 0x16424edc0a10009)) (q (w 0x241c3bf49dd846a 0xe40ca49df8ee6 0xf9445140398392 0x107c22541c987be) (w 0x278e32886b493c3 0x27962ef86490509 0x279e2ad84f50b39 0xa5a475c55d11d5))) (q (q (w 0x10ec228825704fe 0x14a429384a709de 0x19124f4c5f70ca6 0x97421849eb89e6) (w 0x6ee0dd851093db 0x72c25c82ff1185 0x219e43383369187 0x8dc07649ef8b36)) (q (w 0x214049884293e3 0x11440e085128127 0x27ce23f843c8a27 0xd7404483a1064d) (w 0x27de34786ba93eb 0x10ba4fcc8c10a45 0x1e3416149fb8282 0x27fe27084cf13fb)))) (q (q (q (w 0x193a500c8c7085d 0xa642188a03917e 0x19aa503c25d140b 0x17543314a098002) (w 0x116c21745d58612 0x13bc2284663883e 0x189a506c27f1417 0x4fc36b4a0f90a2)) (q (w 0x10c4507869c8daf 0x284611d8590941f 0x1652509c4ef0b4d 0x22342914a15899e) (w 0x28662ae8802942f 0x223e23084f5111d 0x148a136c26d07b1 0x10ba1ecc4f30952))) (q (q (w 0x166a254c4a90842 0x1e0a50dc4f50ab6 0x4d40a081f3045a 0x287e11a8248943b) (w 0x7c2510c3e50bf9 0x1d5c1614a2382ae 0x10d41318644944b 0xbf44f54a278952)) (q (w 0x166a4f5c5290a46 0x167a514c2ed05d6 0xe0a079c0f101e6 0x1f9a515c39307be) (w 0xbac2024a2d8b66 0x19041344a2f85ce 0xb9c17685269463 0x28d610681f89467)))))))) (q (q (q (q (q (q (q (w 0x17d251bc3930801 0x27ae29489eb060a 0xcea09cc139085d 0x13543ca4a398ab2) (w 0x1f544834a3b8f32 0x1f741614907902e 0x28fe26a84e1147b 0x137626e84e71479)) (q (w 0xb0a483ca3f120d 0x1f941614a3d8f96 0x140635685009483 0x12a451384b70c89) (w 0x289e2458278896f 0x228a521c1650679 0x29163e987a70e06 0x4e242ac07d10a9))) (q (q (w 0xbb429041398846 0x9441914a4785ce 0xb9c17583fc9493 0x293625d85809497) (w 0x276c39f4a4f8752 0x8bc116872e94a3 0x29560e1852294a7 0x295e42282650651)) (q (w 0x228a52cc15912bd 0x176252dc6f10e66 0x169252ec65b0846 0x108421645058a0a) (w 0x13fe35684fe94bf 0x2162356c42113f5 0x17a4192485983b2 0x213c2c24a618db6)))) (q (q (q (w 0x29960a8800494c7 0x29a60f98a6782ae 0x29ae3c484870f2d 0x25c2536c5b90491) (w 0x2992537c1f500fa 0x1b6a538c1f50036 0xbfc2c0829d0ca2 0x17a45374a73873e)) (q (w 0x29be1cf85810db6 0x288253ac5b90ad5 0xff40e381cf09ea 0x1a3c49a85290a42) (w 0x1b7436f86510ca6 0xbfc23c85810db6 0x29de1f0833a9443 0xd2c1934a798aba))) (q (q (w 0x29f62fb867294f7 0xba451989e30535 0x29842c04a7f85ce 0xca2530c35d073e) (w 0x294c4404a818696 0x1cc4119876a9507 0x29e4046879e950b 0x1b6c0b285e9064e)) (q (w 0xd2c1cf85810daa 0x22a645483fc950f 0x259a544c22d0491 0x7d2545c4bd0396) (w 0x130c4fd4a8d845e 0x76c116824e951f 0xcdc506859a9523 0x28362ae816510f6))))) (q (q (q (q (w 0x160c549c8910a41 0x15741f0859a952b 0x212436e8582952f 0x2a6e54784c31533) (w 0x111a54ec2330495 0x95c21d4a9f89de 0x2a8e44885229543 0x22342904aa591fe)) (q (w 0x12c4356488d8b36 0x244e0b589128d5b 0x10c2553ca7b1009 0x7ec424879d143a) (w 0x107c49e825d0ce6 0x1d9c41187c51036 0x114c241848f0912 0x2da554c3a10112))) (q (q (w 0xbfc20386930bd6 0x2aae414835d0052 0x10bc20385170891 0x17a42ed88490d16) (w 0x28742af866d0ce6 0x206c402841f154e 0x1f14243848d1046 0x114c0fd879d1556)) (q (w 0xe84084835d0112 0x20443b38aa91052 0x2aa62e5856c954f 0x201421888c71501) (w 0x283a555c79d143a 0xd840448aab028a 0x1f1440d841f04ba 0x123c24488230ece)))) (q (q (q (w 0x196a507c4530906 0x15b2555c2830c92 0x2a9c222849106ea 0x2012556c429141e) (w 0x2a0604488511502 0x9741b080890651 0x251c28f8176955f 0x19cc2fb829d143a)) (q (w 0x2a04307869d155e 0xa412e81fb0f3a 0x208c24387c506c2 0x283c4148453155a) (w 0x106408080ae8c1f 0x2240588a7b0722 0x157c19e867b108a 0x19fc2fb829b05ee))) (q (q (w 0x114c05b833d0206 0xa41b08aa70112 0x208c40282810abe 0x206c24687c508fe) (w 0x290c2ff4a0f8c1e 0x20142af8281141e 0x1f141b0847f1046 0x17fe307881b091a)) (q (w 0x2a2307c2810679 0x17342ff4a0f8036 0x6122ffc767154e 0x10d250ec1bd0266) (w 0x974239893d118e 0x2a9e0e085a69503 0x82c101821d0191 0x2abe014829c955b)))))) (q (q (q (q (q (w 0x1a3254fca9f0b49 0x16bc2b64ab18bee 0x2ad632f86a89567 0x1baa55bc4d50b1d) (w 0xdac2b649e993d2 0x2aee46383229573 0xcdc55ec8450cf5 0x2b061d08abf864e)) (q (w 0x2b0e354865f066d 0x17ec2254ac5888e 0x1a842234ac78cfe 0x2b261f083fc8d43) (w 0x1642565c36f12ad 0x12e42914acd876a 0xbfc23c8526959f 0x116420f8ac695a3))) (q (q (w 0x2b4e00e8278958f 0x24e1c9839d0125 0x273a331c1450cc5 0x15f42cd49cf860a) (w 0x2b5e04b81f495ab 0x72256cc57d1145 0x13d44f385a10af6 0x111c2ed864c95b7)) (q (w 0x15ec56c4add852e 0x2b7e449832295b3 0x27cc569cad30875 0x224e449840095c3) (w 0x91a571c2ff0809 0x1652572c1130c4a 0x1592573c5910a62 0x15242a686d98db2)))) (q (q (q (w 0x274622a89d095d3 0x11542ad84f512b9 0x19f633e833692bb 0x2bae2c0889507f9) (w 0x2bb6347828f0645 0x2bbe22f82810535 0x23fa43ac8750899 0x96414b4af191c6)) (q (w 0x12d4235896695e7 0x2bd633c868892cf 0x11ac53080b514e5 0xa7205ac4b504ba) (w 0x42442b4a6194fa 0xbfc22f88f294e7 0x225e44b858494fb 0x25e257bc08d12e1))) (q (q (w 0x13cc4514979873e 0xdbc2b74af989f2 0x12ac2bb858295f7 0x2bfe2f4832695fb) (w 0x1602580c4890ad5 0x2c162168b038a9a 0x169a4b2c9650b11 0x514481452d8a5a)) (q (w 0x72c4b24903896a 0x2c261d38964960f 0x228a54fc3db153d 0xff2585c3e307ba) (w 0x213c33d467d8cfa 0x2c3e2dc856c961b 0x2132588c025017d 0x9744c34b138b72))))) (q (q (q (q (w 0x2c5e23f856e962b 0x2c662c0889111e5 0x1a8a58dc1030489 0xe5432d4b1d8cde) (w 0x2c7e2c2858305a6 0x15e44cd8b0d0b09 0x10b450182969337 0x2c362da856a9407)) (q (w 0x278e29489e30539 0x2c8603f808b0bad 0x7ca50bca170b39 0x59419f4b23841a) (w 0x2c9e140833e964b 0x20d2594c69b11fd 0x40c12648358b9a 0x15dc25985829657))) (q (q (w 0x21be437844c8967 0x2412596c47d1315 0x2cbe124824701f2 0x1ae034806b0a51) (w 0x17a598c5bb0b4d 0x1652599c1210226 0x214a26dc3cd09b6 0x51421a485388fa)) (q (w 0x2cde23e843a966b 0x234a09ec13d0bb1 0xd7c19448d38b62 0x1c407a85de8653) (w 0x177e0d884070802 0x10ba59cc50f0b4d 0x20e447f4b3b8d2e 0x174c31e8266967b)))) (q (q (q (w 0xa3e1ee828e967f 0xe5e1cb83df07f9 0x2cc24bac9751199 0xf6c42b4b318a0e) (w 0x29762108a5c90af 0x7ca5a0c2ff07f9 0x138c478415582aa 0x23c63f0890889c7)) (q (w 0x218a484c0f71241 0x15344f748638fc2 0x15741a683e1158a 0x7400249218502) (w 0x2b7e56f83fc958b 0x1e7a39cc7390585 0x20743e387f9128a 0x26062ba89809687))) (q (q (w 0x1c6a44bc3a7112d 0x29ea5a2c091010e 0x5c13e4b47875a 0x270e4e181ee84fb) (w 0x13d447983f90b35 0x194c36a887b08aa 0x3f405743f98dba 0x273c28d849e9693)) (q (w 0xbc413e82a28a37 0x112213ec2b705de 0xcea4e7c41f08aa 0x13d44e786a90cbe) (w 0x176c4e74b4b87c2 0x2d3e27a86d5169b 0x16925a8c84f1199 0x2d3a5a9c2f505e6))))))) (q (q (q (q (q (q (w 0x1fca5aac5810ab6 0x172c4064b578b96 0x16e42e5882a96b3 0x2d762ad89d096b7) (w 0x15d45aa4b5f8bb6 0x11542174b55896a 0x2d8e25a8b61883e 0x169a5b2c3db0675)) (q (w 0x16bc2b54b678a16 0x17b62f6868696d3 0x1fda5b5c5c31021 0x172c4004b6d8b86) (w 0x2af655e833a96df 0x2dc61ae83e115ee 0x20a2315c62b03dd 0x2d2a5b9c5cb0b86))) (q (q (w 0x2ca45b14b4b8aba 0x17b42004b75896a 0x25c25bbc351073e 0x2ce5bb80b3157a) (w 0x217a55ec3910b21 0xc9a5bbc089075a 0x19d604483ad0cea 0xf425bcc4b51549)) (q (w 0xf840594b7b8582 0x145c54b4b7d8aba 0x1a2c374858107fa 0xe7c1f085750db6) (w 0x23f44b84b7f868a 0xe7c0f481eb0b12 0x2246448858083d7 0x11542918b4d0d61)))) (q (q (q (w 0x2e062ad84f5096a 0x10ea5c1c4bd11fd 0xd445be4b85894e 0x12d454c8b62970f) (w 0x112c55a833c9713 0x2e362af854d1717 0x16225c7cb490415 0x4241d38407112a)) (q (w 0x1a863508520880f 0x2e4639e82330eed 0x2e4e108814903dd 0x101a4c7c98f0b0d) (w 0x1a72203c36705fe 0xaec5bd4b958cbe 0xbfc530893c96f7 0x1a2c1ff4a6184ba))) (q (q (w 0xeb4044896c87ff 0x212e4258446972f 0x2e2a5ccc5750b35 0xcda5c5c459083e) (w 0x9844214b9b87c2 0x107c4b1426184b6 0xc04202496388b2 0x278622c89e0973b)) (q (w 0x250a5a8cb510dcd 0x13d449049438112 0x15d405a4b9f88be 0x7a447f40b586ce) (w 0x2e86106824483d3 0x2e8e0a484b916c1 0x2e963a981fb0f11 0x1d6c04383a114f5))))) (q (q (q (q (w 0x2b941b7872d0eb2 0x170c11a8a1f0ada 0x7a45b14ba78eae 0x1d345d387670d06) (w 0x19b434a86d51746 0x2d3421481fb0a2a 0x1d620f4c4f50ab6 0xdbc1f087670166)) (q (w 0x15bc3ad89510686 0x156c0f4875f091a 0x2e1c3ad40b383f6 0x1d9c57d875903d3) (w 0x2cc3b0848712a2 0xe7c5aa40b383f6 0x29ac3ca856d115a 0x2cc2b0856f091a))) (q (q (w 0x5bc2914683974a 0x176c45f86b116c6 0x13d425a89cf0d46 0x29ac45687950ab6) (w 0x2bec2b68453091a 0x1d3c2b086830f1e 0x1e520b7cba50166 0x15ac2468a6b1696)) (q (w 0x1e3c3c88b7d115a 0x2cc0b7834306de 0x1e42059c561174a 0x2d24102416f973e) (w 0x2c45a6c21f0d07 0x2e9e0fd879d16fb 0x1a3c08183e115c5 0x83435d82490f22)))) (q (q (q (w 0x1e5425a89670a52 0x15d423c82ff06ce 0x1e5a4b3c1fb0166 0x2eae23f8ba982de) (w 0x93e5428ae5049d 0xbfc51083e115d5 0x72c5424a218aea 0x95c00c89e301da)) (q (w 0x2ccc00280a30666 0x11e417f816b02d2 0xe4405a878f0f1a 0x12d451083a70e62) (w 0x159c5d48b170f2a 0x2cc1b380290dee 0x2ca00cc1fb174e 0x1daa05ac1fb1756))) (q (q (w 0x1cc40e181cb049e 0x12d451083a712ce 0x2e9c00c80b50f2a 0x1bdc059802906ce) (w 0x223200cc1fb0f1a 0x2e7c1f087971416 0x12d43c882890aba 0x11e417f828d0f2a)) (q (w 0x25443ce85750166 0x1e5a05ac01903f6 0x93e5cf8a971416 0x2e7c12789e90f2d) (w 0xd9c14687910512 0x15d4059847905fe 0x7ec00c89510f3a 0x2a8414e4967816a)))))) (q (q (q (q (q (w 0x1bb4289865509a2 0x2e7c1448797049e 0xbfc14685150b2e 0x259c0e5876b0f22) (w 0x25443ce8575016a 0xa40fd84790032 0x10ea00cc0b306ce 0x144c25080b5865e)) (q (w 0x93e1bf828908a2 0x144c15d84a115c1 0x2304479496788a2 0x2e62460c4b91746) (w 0x278e1d1839515f2 0x4344f18b4d0ecd 0x15741f08405020e 0x1bcc3aa80b10eb6))) (q (q (w 0xbfc1b386e90ea2 0x278e53c875a820f 0x41e1b3810710ca 0xd9c343816513c5) (w 0xff41f0875a93c7 0xbfc1b389e3020e 0x278e4a88766820f 0x9224f4c4cf0b1d)) (q (w 0x2e7c3ad4a0b843e 0x2cc00c81069543 0x1d940ff874e8033 0x8040fd879a8167) (w 0x2b860518004820f 0x2e9e25c81c50a45 0x2aae1f083df1555 0x64059c1070165)))) (q (q (q (w 0x41e1408a428033 0x2ab25d4c34d1005 0x32207ec20b01fa 0x81403d82e501be) (w 0x540ce8197033e 0x10ba021c043003a 0x146a0cec41f08b2 0x5bc3c442e58a3e)) (q (w 0x146e3f482c282df 0xa5a28fc69b0b0d 0x163a5d5c2ff08be 0x170c2c84bad89a6) (w 0x2ec6337864e975f 0x22f25d9c38507e1 0x8c455b4bb58b7e 0x2ee6099816c976f))) (q (q (w 0xb0a5ddc85b01d9 0x133c51f4bbd8fc2 0x137626984dc947f 0x2cda542ca531509) (w 0x17345ac4b3789aa 0x277e26e89de96b3 0x28e22fec0230bf9 0x8cc42c4a398692)) (q (w 0x9b626b826c90b3 0x262a515c57d1455 0x16ec5b3498b8906 0x9f613e82aa977f) (w 0x2bda155c4591295 0x1cdc52d494b86ba 0x26f611389bc94b7 0x240a57bc251167d))))) (q (q (q (q (w 0xd144bc490388c2 0x2aae1758aaa92f3 0x722521c55f1485 0x15744f741c985d6) (w 0xf9e17583e693df 0x2c2a447c55b111d 0xbb457c4b0b85d6 0x2b961198ae495f3)) (q (w 0x298259fc55d1735 0x9441304a6188d6 0x230e23c88c284c3 0x14b25cdc34514f1) (w 0x28bc2ef452d8a72 0xb9617382e48bbf 0x29e24e5ca471395 0x161436a834502ca))) (q (q (w 0x2aaa517c39f0aea 0xd645304a7984a6 0x230e0a088c294c3 0x2d2a1fcc55b07f1) (w 0xed42c64aab868a 0x2f06251820a9697 0x2f0e26f84cd1481 0x125e2c1570009)) (q (w 0x4dc2ec4bc7825e 0x173455c41378286 0x2f262478afa8287 0x125e5c0971519) (w 0xd1c42f4bcd82d2 0xe8c2c44bcf875a 0x2f4e265858e97a3 0x8125eac4a30405)))) (q (q (q (w 0x5fc0d34bd7818e 0x10f416d8a2697b3 0x9744c74a278882 0xde42b84bdb8986) (w 0x167c0da859a97bb 0x130c0a0862097bf 0xc961cf832497c3 0xca25f1c0c701d5)) (q (w 0xd6c36c432984ba 0x115c2b24be5873e 0x20e641c88cc97cf 0x27e25f4c25d1185) (w 0x3944754beb89ea 0x166c28b83fc97db 0x72228bc57d07be 0xc9a5f7c1cf038e))) (q (q (w 0x22c52b4bf180fe 0x2fce046832694af 0x16424bdc02712f5 0x16bc5fac58f05be) (w 0x2fe61bd828897ef 0x1f025fdc4b50869 0x1ef25fec81708e6 0x2ff65fe846d08f2)) (q (w 0x1d7c3b184550ec1 0x116c236881e97ff 0x205423088169803 0x1e5a5ffcbff1802) (w 0x1d7a600c79913ce 0x300e28a8bfd08d6 0x26ea602c57511d5 0x12d44164c07844e))))))))) (q (q (q (q (q (q (q (q (w 0x198a604c819104e 0x1e42605c46d17d6 0x25ac2c04c0d8aba 0x303e1cf835d12d7) (w 0x11c43fa4c11811a 0x24c2609c7590fde 0x18a441e88490db6 0x305603e86788c53)) (q (w 0x11b40a3826517f5 0x20540a28796982f 0x75426f81aa9833 0x2fae5f58b6083ab) (w 0x1e543a784710f35 0x1d8c4e688269837 0x1ad417f8520983b 0x307e4a3846b115e))) (q (q (w 0x27e2610cafb0511 0x27e625c8ba308aa 0x4743e883a70e71 0xaf415f82b70252) (w 0xd7c13e87b49847 0x3b213ec7cb0686 0x136450e4c2595c2 0xbc42284c27857e)) (q (w 0x14c41234c2985ea 0x66c0d08c291857 0xadc3ec8c2709da 0x12613c7dd057e) (w 0x30be0fc8c2d814e 0x1f740d0819b1855 0xd0c15186a69857 0x21c4216856504ae)))) (q (q (q (w 0x30c617882ef115e 0x309461181ff0e31 0x160410983910e72 0x1e3461886db11fe) (w 0x115c5f287cb185e 0x1f443f085750ab6 0x16ec2e785cb0fd2 0x1f5420f8c2b1346)) (q (w 0x66c0d184d90342 0xafc15b8181033e 0x1f743f284a7057a 0x1a9c4e04181984e) (w 0x18dc3c6419b8f6a 0x28720cfc75703fa 0x28720c0c2bf0302 0xaf415f818109ba))) (q (q (w 0x6862d88b528303 0x155c3f48b2d0fb1 0x7ca0d1c2f10aaa 0x2d4c3f445b19076) (w 0x27062d687e89077 0x309617982f50aea 0x1f6433182210f19 0x172c4d14c278906)) (q (w 0x23fc36d88af184e 0x16d42d549a3841a 0xbd40d289a30fd2 0xaf45e184a705e6) (w 0x268e2e58246834b 0x232c1554bc383b6 0x13740d28bc29197 0x6963ab87dd057a))))) (q (q (q (q (w 0x32226ec5bf0ad5 0x16c101820b0456 0x10a40d284ed057a 0x6960c082bf056e) (w 0x1f740d2892d0fa9 0x844440878c834b 0x4a44684bc3841a 0x15941a1869111a3)) (q (w 0x1b6c10088710e32 0x2f0e2328bc311fe 0x1f62613c8d10e31 0xbd45e18c2b88a2) (w 0x1ce2617c1a305e2 0x84410a878d12b2 0xafc15b8583041a 0x1f3a618c773057a))) (q (q (w 0x30c436d8871132e 0x1f642328be50f96 0x30bc2e787d11852 0x68e2ba87730346) (w 0x1fa4617c5bb16a5 0x136451f87e50346 0x1d5c25387dd057a 0x10520d1c1a50fc2)) (q (w 0xbcc1a1827d077a 0x1a442b2427d85de 0x22fc619c6c51863 0x1f54238855713aa) (w 0x22fc13e88ce986b 0x1f642ab89d5186a 0x1dcc27681411852 0xadc17a854303b6)))) (q (q (q (w 0x11c425382bf05de 0x257c3c6427d8faa 0x30d461bc135028a 0x171c2768c2b0faa) (w 0xbd40d1827d0b9e 0x1f7417882bf056e 0x6943f08757094e 0x9f60fd87188347)) (q (w 0x3b40ab8c230f1a 0x1402380a3034e 0x8341c883a70e72 0x22fc42789310b02) (w 0x15943e586c5186e 0xadc3e886a717ca 0x1c6261bc2bd057e 0xe4420c8c230402))) (q (q (w 0xbcc362884f0b02 0x309a611cc2505de 0x309e2b282010686 0x5a46128c371846) (w 0x12145a987e90aaa 0x4d42d84c2388a6 0x213c33189d50f1a 0x30cc2d8cc25117e)) (q (w 0x309c2d886c49867 0x155461187d91866 0x13b42298b530fd2 0x129c15f82b70fca) (w 0x6943f087570302 0x1f740d185310a66 0x309c61841818faa 0x5044ea88bf0d8a)))))) (q (q (q (q (q (w 0x13b65a987e90aaa 0x1ce43e583a11501 0x1f404b809f0fa2 0x1e3411881f51192) (w 0xadc10081fd0e32 0x12143da82bd057e 0x277c0a084ed0fb2 0x129c15e82bf0302)) (q (w 0x114c0d287e10eae 0x1f740d185310a66 0x15643e741818faa 0x60421b819e89db) (w 0x6060d287e10346 0x13b423e8bc30fb1 0x68e08e8248833f 0xadc10682150e72))) (q (q (w 0x1a9a0d2c2bd057e 0x1594242834311a2 0x1b6c20f88710fb2 0x1f540d288cd1536) (w 0x76c3f48773033e 0xbd42a084ed16a6 0x114c0c087dd05de 0x67e61282010e32)) (q (w 0x7d44cb820d1245 0x2f943e5809f0f9e 0x173c3f487d10aaa 0x1f74612819f0b76) (w 0x1e34100871908a6 0x171c420419f83fa 0x298a298c1810fba 0x309c20c86c50722)))) (q (q (q (w 0x13b417782f30252 0xe9c5e587388a67 0x1b14427885d0b63 0x1f6429987d10336) (w 0x130c3ea848b08fa 0x76c3f48773034a 0xbd42a084ed16a6 0xaf415f82ef056e)) (q (w 0x309422981810fba 0x1e3429887e5033e 0x66e100871903fa 0xaf415f82b70b61) (w 0xf8458d8400833f 0x217410687cf09db 0x1b14366884f0d1e 0x15540cf86910aca))) (q (q (w 0x16ec2e787e90fa2 0x14c43f2819b0a72 0x8040fe87190f1a 0x7d20cdc4530fba) (w 0x2a320cfc1f3141e 0x66c3f04531814a 0x275c002419b8eae 0x66c2e3853c8a67)) (q (w 0xbd417781810fba 0x1f542618c348a73 0x5a40aa87d90eae 0x4d453380050ee6) (w 0x16c60fa81f30136 0x1a9e3ab81fd0fc1 0x1f9435385b10f19 0x14f429f82410fc2))))) (q (q (q (q (w 0xbbc0c087dd0336 0x14f42e7853905ea 0xbbc0c087dd0336 0x9cc002419b85ea) (w 0x1c6410087568483 0x14f20cdc7e10336 0xbbc17a84890b96 0x14e60cd81810fba)) (q (w 0xf841408ac7066d 0x309454d45b18f9e 0x1dcc3ab8453034a 0x1f6420f854103b6) (w 0x6042e5853d0906 0x66c3ee82f505de 0x16c20d2c5390faa 0x14e43ea856d0686))) (q (q (w 0x1fa42ad848f0f6a 0x1f640d287e50342 0x6042e5853d0906 0x66c3ee82f505de) (w 0x1a520d2cb4d0343 0xd9c20f8a8f164a 0x16c61f082810abe 0x1fa42d881a50fc9)) (q (w 0x114c29c87d5185e 0x1ed424187d90eae 0x76c3b9853d091e 0xbd40cd85cb0a82) (w 0x1c643ee82ef0302 0x1f2a0d0c7cf0342 0xa41aa8143140e 0x1dcc0a0841f08a6)))) (q (q (q (w 0x14e43ea854103b6 0x1f443e782810eae 0x1ed424187d90342 0x6042e5853d091e) (w 0x1f740cd82f505de 0x6961bc88d08303 0x6843e881810e32 0x6060cd87dd0b96)) (q (w 0x2ba0cdc47f1851 0x6860d2805b80b6 0x1f9202dc0b100b5 0xe841cf873911ca) (w 0x1f5412e8adf0722 0xbfc5cf87d90336 0x1f2c1a289550f6a 0xf8402d8719109a))) (q (q (w 0xadc3e781a10fa2 0x20ec0c082bd057e 0x686533895e80b7 0x16020d2c23b15ad) (w 0xbbe191823b91fa 0x2f1a29cc25d096a 0x2a342d8c1f30142 0x1f7609781628d4f)) (q (w 0x1f740cd815502d9 0x1740f981f50036 0x1f720d0c1a10432 0x21060fa883b8036) (w 0x196a464c5c300b5 0x25dc0f74137826e 0xdcc2b7845311a3 0x60425a89790f96))))))) (q (q (q (q (q (q (w 0x95c1b9833291fb 0x11b45fd807d0f96 0x1f540a288fd145e 0x2a5c27a87d90336) (w 0x22bc0fd87190f9e 0x1b8436d887b0c5a 0xe9c2ba885d0daa 0x16e43e883d50fd2)) (q (w 0x23243f282130b9a 0xaf415f82b70e72 0x6843c6805b0302 0x1ed41a6833a856f) (w 0x1f6436a848702ca 0x60425a8b7511fe 0x1ed215ec3e10aba 0x66c24687d9173e))) (q (q (w 0x51415e419b8302 0x1f442b7819b0faa 0x6843c6805b0b9a 0x66e0cd856e857b) (w 0xe443da834d1441 0x2fc0768025005e 0x5a40028095008e 0x1f5425a8b810fb2)) (q (w 0x1f4412281c30336 0x8443b985cd023a 0x60437d82bd041a 0xadc0d0878d00b6) (w 0x66c2e187e48337 0xbcc17a89c100b6 0xbd45cf8c2a8337 0x1f444e0818105e2)))) (q (q (q (w 0x159c1bd83790f6a 0x16c17982f50336 0x1f3c0d0878d04fa 0x66e25d8bee80b7) (w 0x1a0a064c0cb0191 0xf3c0c241a18162 0x7cc0fa81310036 0x87c101805d057e)) (q (w 0x1740fe878c80bb 0x17602d87e10fca 0x100213ec11d0489 0x4da068c0d701a2) (w 0x7d43c640d78976 0x4de02d87e103fa 0xd0c3488129017d 0x1f543ee8317002a))) (q (q (w 0x21c40fb813510d6 0x12f42c186db115e 0x4dc106822d0ee6 0x309410087190302) (w 0x1f840fe878d00ba 0x26c5e3405d80b6 0x1e34100871900ba 0x18dc02d87e103fa)) (q (w 0x16c3f081fd0f1a 0x299c43587dc80b7 0x2f4202ec1f30036 0x16c3ab41378976) (w 0xe7c2ba8b1880b7 0x2f920c0c2ff08be 0x163a15bc4b508d2 0xafe2e182bd843e))))) (q (q (q (q (w 0xcca178c25d0c4d 0x15743fd42f384de 0x15742ad87fe85eb 0x189e12b8b84879f) (w 0x27ea312c05b0c49 0x10ba341c4b908da 0x1524341469188da 0x1bee37288008d07)) (q (w 0x93a38cc1c3048d 0x93e23f8b1715f6 0x1ffa3abc48715f5 0x1d4a37dcb6f0df6) (w 0x15743ad4773890e 0x12d454a478d83f6 0x212421647b588d6 0x9ee00b827a8f97))) (q (q (w 0x1f3e02d83890585 0x69c170801b01d9 0x12d421741a78092 0x84441842e1828a) (w 0xe7c29c47d18f0a 0x16c02f47d58a8e 0x1f6602d890a80bf 0xb0a355c05b0d55)) (q (w 0x16c34042c380b6 0x1f7602d89128d03 0x2b923f0c05b1665 0x16c48447e580b6) (w 0x232602d89a88fd3 0x1d3202dc05b03a9 0x1df20eac6af0dae 0x1d6a357c7770abe)))) (q (q (q (w 0x1efa36bc7610abe 0x1d8247ec47308b6 0x23f647e875308b2 0xffa484c3910665) (w 0xd9c36986510212 0xd8417843ff85fe 0x20942af880685e3 0x244e0fd87589217)) (q (w 0x16e43c681fb0ed1 0x17342dc88129353 0x242612b89089383 0x28924efc44f0b4d) (w 0x169a503c3b909a6 0x277c3b44a21965e 0x26a42b5878d03f6 0x1f3e26787ce8f1b))) (q (q (w 0x26a615588c705e1 0x92236bc1fb0dad 0x1e3436b47e58fca 0x204c3ea87c68daf) (w 0x20c440e87f91056 0x298e18c88628f1b 0x2b9623d84770f81 0x2c66410855f1005)) (q (w 0x2012138c2710665 0x8342c84b1b8ab2 0x2cce2ac8800965f 0x16445fa83b51779) (w 0x77c189855296a7 0xb862a482e09703 0xb0a5c2c5b311cd 0xc241fe427584ea)))))) (q (q (q (q (q (w 0x11ec23887bc9787 0x308e1dc859097a3 0x1ef2612c22b0409 0x1f02613c47508d2) (w 0x309e613881708de 0x1ffa614c3c70585 0x2c6658c85570ab2 0x30ae1dc83cd1779)) (q (w 0x2ca617c5b31441 0x165236bc1e50dae 0x93a618c4e7079a 0x1c72127cb1706e6) (w 0x259a619c72b0aba 0x242a61ac37b17f2 0x157440243cf879e 0x30de50c882e9217))) (q (q (w 0x30e612e83590645 0x2fa551caa30b05 0xc402f4c3b8236 0x30ee0188c3a987b) (w 0x2fa61fc0ad00bd 0xd343db4c41805a 0xd643dc4c438fd6 0x1f52621cc43068a)) (q (w 0x157c39147d586b2 0x2540024c458e3a 0x1cb4503874c988f 0x3126114858e940f) (w 0x312e27284d11779 0x313626b84c91779 0x1e0426f84cd1779 0x30cc1278c3489bf)))) (q (q (q (w 0x172c2e68b1708fe 0x20c2127c6d70b72 0x15743bb490b9216 0x1f7409286ab0fa2) (w 0x242c36b8c330422 0x2ca261ac5b90b86 0x1d6c3fe82e1096a 0x12d454c4b29900e)) (q (w 0x157440e876905c2 0x151c2b784531652 0x313e01880be9653 0x2ca217ac2f51025) (w 0x30d42e1890b049e 0x15745b74b298b72 0x1ee2594cb2916b6 0x2dbc3eac7fd0faa))) (q (q (w 0xdcc3c6855d0fd6 0x30cc48582f506f6 0x17341278b290686 0x1b5c2dc85c30b96) (w 0x30e2127c5b9079e 0x1a7411a8851157a 0x5145f484310eee 0x1ff43dc875b04ba)) (q (w 0x239255ec5490fd6 0x2d0c61c874b0722 0x514218869d10a2 0x1f1c3fc876904ba) (w 0x2ca60f28549103a 0x2ca42ae8abd1001 0x120c243837905ea 0x226c4a8856d08a6))))) (q (q (q (q (w 0x2af636b8c33109a 0x1e342ae87d50fd5 0xbd648582f51886 0x1f56415855d1001) (w 0x1e3217ac51505e9 0x15ac37d84830aba 0xdec44d82f5088a 0x2af42b6834306f2)) (q (w 0xbd636b8c33109a 0xbd617a89df14ea 0x93237dc6d7188a 0xb0409285110a5a) (w 0x2b40e083ef00be 0xf3c2b585a70b52 0x24e412782f50df6 0x17a127c24f0df6))) (q (q (w 0x30da17ac125022a 0x84454543cf849e 0x56c22046fb8a8e 0x1f72485c2770f1b) (w 0x1f724efc0991876 0x7bc03e80bf0062 0x84c2c086e10c5a 0x129c4ef8747074e)) (q (w 0x1f0c47a817113bf 0x151c2a5845308f2 0x2af636b824f0e4e 0x246c47a813513bd) (w 0x1c9c2a3854b0902 0x1e024efc6d7049e 0xbfc594c6fb0d56 0x1c9c55e89df0f86)))) (q (q (q (w 0x1f724efc6d7049e 0x277c3b24abd824a 0x203c36b8727157a 0x20b42dd88270b7a) (w 0x277e1e7824f0b66 0x1e0436b86ab0e4d 0x93c17f84790df6 0x1f0c05e87650df7)) (q (w 0x1b5c39389df1166 0x16ec41385bd101e 0x1fd41e785b3105a 0xb43ee49df849e) (w 0x2f3404e80bf1687 0x93c5948726986b 0xbfc23587650dae 0x1c9c61a88b30f86))) (q (q (w 0x20643fa88270dae 0x1b5c3938abd049e 0x16f440789df049e 0xf3c2d9882d0b76) (w 0x84c3a349df849e 0x1f404a8979157b 0x151c5e68b43017e 0x93c40186d70e4e)) (q (w 0x91431287809653 0x196a61ac20d0422 0xa140bd833907ba 0x18f4320863b0ba6) (w 0x6540c882d104d2 0x56c25387810396 0x1f7c21f843b026a 0x1c21487090f5a)))))))) (q (q (q (q (q (q (q (w 0x17a41918765088a 0x1b8436d81650c46 0x25e42c280850daa 0x2b45e68273186a) (w 0xe7c36b87270a8e 0xa341278803068a 0x203c594837d0902 0x16ec413831d049e)) (q (w 0x16f42d9882d13be 0x200a003c24f079e 0x1d1c048821312f2 0x1c9c2a38007023a) (w 0x16cc41689df0dae 0x93c1e785bd101e 0x1d9423682e0800f 0x30242c086db115e))) (q (q (w 0x277c1cf80071032 0x16cc4078827105a 0x151c1e785bd0b76 0x1e1278b19049e) (w 0xf3c003821f1441 0x12fc01e819482f7 0xdf61278a188673 0x27121e7c4bd12c9)) (q (w 0x1fd43a3883d075a 0x1f404e809503de 0x209c05f813f097a 0x1f645a187810eca) (w 0x152c0568bcd0c4a 0x20b436b87270a8e 0x924106824d02f6 0x209a2a5c007049e)))) (q (q (q (w 0xa244078b2d0df6 0x1fd4459836d0f86 0x20bc3b2817b105a 0x93c36b872706fa) (w 0x8743a345d38a96 0x18ea31ec3ad0c77 0x12f431e896d0122 0x174c05686250f02)) (q (w 0x20b42a3854b0686 0x209c124820d02f6 0x20bc003824d1662 0x93c36b872706fa) (w 0x11b454c82e08a97 0x209c2a58c091032 0x92410687651662 0x5ec41680070a8e))) (q (q (w 0x5ee127837d105e 0x20bc0bd8b3905e9 0x1b5c127872706fa 0x1e1278b19000e) (w 0x2b420bdc0270535 0x7f4003424f9426 0xdf611a88b885c3 0x1e17088d9000d)) (q (w 0xb860038c0d0f3d 0x2442a5c57510bd 0x18ee2ba88968ba7 0x2bb231ec47f12cd) (w 0x1b9c37688450cbe 0x2f7c32c859a8daf 0x1d6c51787588cb3 0x8e653382388ddb))))) (q (q (q (q (w 0x7d237dc09b0009 0x744a748b9841a 0x7659b84d504f2 0x24a13cc25d0cdd) (w 0x9e449f84210846 0x22fc42281450862 0x311c5dd409384ba 0xb6c00e48d9980e)) (q (w 0x259e1f08a3885b7 0x25e6011833d0dfd 0x20124e2c2e913c9 0xe844c1496792ce) (w 0x277e0858b9c9307 0x279611286fb03e9 0x2212509c4710ac9 0xee407440bb8176))) (q (q (w 0x28661408734910b 0x39a51cc3cd0a35 0x6f45dc4aed8222 0x1faa594c203037b) (w 0x1cea598c80306e6 0x174a5a1c74706e6 0x2aec21845d3875a 0x219a5cec41f04ba)) (q (w 0x1bec0fb48678502 0x302622b86be9773 0x2b02606c16f0f31 0x2e8c3c24ac18122) (w 0x1afc2c24c359056 0x28de1ef8a368d7f 0x1012622c02d0009 0x122c47a407180e2)))) (q (q (q (w 0x311662280be98a3 0x314e137848b0545 0x315620f845b151d 0x2bb262bc8b70ac9) (w 0x59453b4aed818a 0x316e5e5873a98b3 0x8241c7c38f0635 0x279411281f30262)) (q (w 0x279618c82c28413 0x317647a826d0992 0x1ddc3b78b9f0efd 0x31865cf87ea98bf) (w 0x1d0c3a28b9f0e69 0x219e1a6886698c7 0x258c1a682811585 0x82643f82089587))) (q (q (w 0x1594632cb250d85 0x31a604e800498cf 0x31ae231828118cd 0x21ec224854d1435) (w 0xd143fa4c6d8bb6 0x17dc3654c6f869e 0x31ce08386c298e3 0x1dba63ac27f0679)) (q (w 0x10c263bc77b04ba 0x1b4038426584ca 0x19cc2a687ca80db 0x1f2e21b858e80e3) (w 0x10d2442c0c71109 0x2aec59a4c7985a6 0x163c2c884a70722 0x208423387c29577)))))) (q (q (q (q (q (w 0xed46144c7b854e 0x51e0a382649853 0x27f2132c15111bd 0x16442c783b90996) (w 0x252226dc5bf09b6 0xd6404948df890e 0x7cc04d8a648127 0x26c5114a6583ea)) (q (w 0x31f604283269447 0x11ac12e8bb1052d 0x2bce2fe8af29763 0x1d4a636c4f518d9) (w 0x123447a4c7f86ca 0xf841a68b409903 0x160434d8b349907 0x7e234dc4b508da))) (q (q (w 0x13d44fc41f9978a 0x2216115888493f3 0x246a5e2cc630e79 0x5740f84c6390d6) (w 0x554002809b190b 0x3226246843c990f 0x9a2166c2cd18f1 0x31c612463f8c7e)) (q (w 0x31e62738594984b 0x2f8a645c54f03dd 0xb6c59b4be38772 0x19ac5e142db922e) (w 0x1c72335c5e10392 0x17443e4bc387c2 0x2874101405d844a 0x94421987a6991b)))) (q (q (q (w 0x5e41014c8f84aa 0x324e03e81f49923 0x276a64ac0cb0151 0x325e396874d180e) (w 0x7ca528c12f14a1 0x9741774a0f941e 0x326e47185809933 0x1a9a64eca2f0e39)) (q (w 0x5544ed42238446 0x32864ed8746993f 0x1d32651c13503e5 0x88c0544a6794ce) (w 0xae01581768447 0x1d6a652c349064d 0x116c4fd4ca78692 0x12e45f549fb883e))) (q (q (w 0x2ad42264ca98282 0x2ad61a38281067a 0x32ae37d81310405 0x12f4656c4f51549) (w 0xfa616083e8995f 0x21bc2b24cb1943a 0x31ac23182810b32 0x21be1cc85848b33)) (q (w 0x111a659c347164d 0x1592129c25304aa 0x119c3b24cb586be 0x394338446388c6) (w 0x2a645fd4cb793ce 0x276254cc25d096a 0x170449c4cb99092 0x32f600a80be9977))))) (q (q (q (q (w 0x211a54cc46b1531 0x11846544847805e 0x2c8e09a8b229953 0x2eea65fca6703e5) (w 0x9542164bbb980e 0x89c5dd4cc184a2 0xbb417589ee9987 0x1d9a662c7cd05d2)) (q (w 0x33263948cc783f6 0x15aa665c3b10585 0x164a666c4450922 0x13a2667c3c109ce) (w 0x2d3c47f4cd197aa 0xd1c49f4b4f896a 0x139426889fc99a7 0x13964358bb889a3))) (q (q (w 0x2ee60fa8cab03e5 0x1c3a655c9ff0b29 0x2f7266ac72708ee 0xa346014bdd8b9a) (w 0x138e11a84e29807 0x9925d4c3651751 0x157c4b142658442 0x271601189c492c7)) (q (w 0x2f8a659c55f1965 0x8f46184be38456 0x30c62dd8248847b 0x2dc2503c2df140d) (w 0x11544604b718aba 0x41e2af81069183 0x2b02561c55f1585 0x95452e4ac1868a)))) (q (q (q (w 0x174e10985d294bb 0x31b2433c55f10cd 0x157c55a4c6d8ab6 0x18ee109863a956b) (w 0x266a5f5c45517d5 0xd3436b499b872a 0x24e23980928daf 0x19aa021c0550085)) (q (w 0x171c5db466b9496 0x2cfe1a28b3e976f 0x2b024c1c3451305 0x11645ce4ac1800e) (w 0x32a60e58ca8973b 0x32aa021c2b90085 0x8a43974885910a 0x299c0f842298456))) (q (q (w 0x2f540c38a1c94cf 0x1e9c23484309957 0x112a66bc25104aa 0x5740fb444b8046) (w 0x14c43864cd98136 0x337614a817699b7 0x337e37585fb16b9 0x2ba5a7c55b169d)) (q (w 0x17044264ce181f2 0x339604e8c4099c7 0x2b12673c87b17bd 0x11f44a7843b02d2) (w 0x9dc04e833299d3 0x9c604e827099d7 0x2f1a4bac4c312e9 0x33b60f98bc7814e))))))) (q (q (q (q (q (q (w 0x33be2028ab10535 0x7d2678cc2d03e9 0x8414d4ced99da 0x28c0764cf38046) (w 0x33de4f981bc99eb 0x33e622f84610ea5 0x33e43b084790f7d 0x33f6212844699f7)) (q (w 0x10ea67fc31904e9 0x5244ba4d0189ae 0x340e1cc885e92eb 0x1802682c3b513f9) (w 0x12342b54d078aea 0x342e1b7856c9a13 0x2312686c059015d 0xa8c03b8033002a))) (q (q (w 0x3084019c26f0552 0x5443bf4077891a 0x123401942a3800a 0x8942ca403386de) (w 0x21b61a8886c8553 0xcf2462c5510865 0xd243c84d0f850a 0x344e1cc83229a23)) (q (w 0x345623783530ac9 0x10c2569cad30879 0x15d43f14d1794ba 0x15e44374d199452) (w 0x346e5b285a890df 0x25c250ec4a51439 0x1bfc4514d1d8bd2 0xe3c1024d1f8f46)))) (q (q (q (w 0x348e19b87cc9a43 0x312c3c04d2585d2 0x349e0fd875a9897 0x82a68fc7cd1a3d) (w 0x34a6252838f871e 0x146a695c2eb1a49 0x34be1138d2d97ae 0x34c63a483c31021)) (q (w 0x6fe25281bf0a21 0x10ea171c2e30b29 0x5b216ec2dd09c2 0x123c58644a59a1a) (w 0x1b0623086c09a1b 0x1002586c4831619 0x132c40b4d3386ba 0x251a483ca3f120e))) (q (q (w 0x7ec3ae4a3f8292 0x34de59c805e9a6b 0x2d1a68dc67b1a35 0xd0c2b64b478112) (w 0x19263248d0e9a73 0x343e2c0854d0d21 0x110269dcb03085d 0xc8468b48c99192)) (q (w 0x27f2190c39d0726 0x53409e43938772 0x196c2bc8b1e827b 0xe762988758829b) (w 0x340258fcbd316a5 0x12d42034b5384ea 0x345e25a87ee9a03 0x11324c8c3631321))))) (q (q (q (q (w 0xd5c3ad4d3d8bb6 0x350650a89e49a7f 0x1e02498c4c31261 0xe9c35f4d438b86) (w 0xf841a8833a9a8b 0x16840d88ad89a8f 0x231c66945a18b36 0xae416084e895b3)) (q (w 0x22bc2a886909a93 0x18a46454d4b83de 0x12344a44c8b9712 0x353e2348bfa9a9b) (w 0x1b8e11386e30fc1 0x35460c186810355 0x326267ec4f119f9 0x171c55b4c998986))) (q (q (w 0x354e4c68564956f 0x1c4242dcc0710b5 0x11145944d55980e 0x356632086669aaf) (w 0x356e2bb84af0b01 0x357625e82150b11 0x357e5ac8a2f16b5 0x2e726b0c1090c75)) (q (w 0x1a2c4364d6386b2 0x116c425866290db 0x2782331c007083e 0xe7c5ce484b8bb6) (w 0x24fc03f832093c3 0x295c45f884504f2 0xa04502432188e6 0x28c13b833294af)))) (q (q (q (w 0x13d417f89c09acb 0x11326b3c5230a52 0xb4421a4d6989ee 0x190a168c4c5032a) (w 0x1316133817d0c36 0x186e00385590f21 0x3012321c2351769 0xd3443c486790ce)) (q (w 0x2dbc3ea83e1180a 0x2d643e08b131056 0x21323eac84d1052 0x1f563ea8bb58b86) (w 0x2ae64068b591571 0x2ca26b5cb731099 0x2a3c3bf86ab0486 0x205c373841f117e))) (q (q (w 0x2dcc229848d1332 0x156c1b9856d15f6 0x1f5455c83e1103e 0x2004589882b0ec6) (w 0x1b9c42789809333 0x266255ccc050426 0x1d5e3f987d50eae 0x213228fc4c30a3d)) (q (w 0x4a412647d58b96 0x1fac39d8ab90fda 0x47454e49998b96 0x1fdc2e581db1332) (w 0x2a765a88c049333 0x2a743f685cb1271 0x1fdc4cc87750422 0xb5c18a49998fd6)))))) (q (q (q (q (q (w 0x2a7605688b0862b 0x75c2a0858b048d 0x93218ac315153a 0x13bc18a812503be) (w 0x198c25382be862b 0xc5410f8ae68a83 0x32ec3f882810a82 0x1edc4cc895111de)) (q (w 0xc562e587eb0eb2 0xc542a0c48f11b9 0x1f6412643158b96 0x15c405e8999815a) (w 0x2efc17a4a9d8b96 0x2a7429689d315cf 0xc5618a87f916a3 0x22c408a85cb0491))) (q (q (w 0x2a6a458c1df03ae 0x83411887f70aea 0x1edc239841f1162 0x2d443fc85cb0a82) (w 0x1dd43ac83150f1e 0x8c412348b183b6 0x219c3fb4d6d8b96 0x1fb43f583e11ada)) (q (w 0x1b943f888b11272 0xc543c78b510ff2 0xc562e585410f6e 0x1f5418a892d0fdd) (w 0x147c62a43158eae 0x1d5e1d38d5c8a3f 0x10b23eacae9085d 0x163a433c4b508d6)))) (q (q (q (w 0x50449848b18b8e 0x1b52498c84f117e 0x2ba62ba885d19ce 0xc061a6830107f9) (w 0xa724f8c09913e1 0x1b8c0754b51804a 0x16e42d44ce7844e 0x33d60238cf49adb)) (q (w 0xefc6b7cc07000a 0x84c3be87430246 0x35c6411820d0422 0x217a537c4b514dd) (w 0xeb46524d738a8e 0x21b62f4886c9aeb 0x25826bbc2191651 0x1841834d798742))) (q (q (w 0x35ee0eb824680c3 0x15b42b5837b0921 0x2b6656c89d89afb 0x16026bfc4bd0d91) (w 0xfba6c0c579072a 0x135415e4d8387e6 0x361e49688209b0b 0x6aa6c4c2370b1d)) (q (w 0x1f84371817f01ba 0x1e5c0fe8d869b17 0x87413e4d879aee 0x20546c3876084fb) (w 0x1f6407c82489b0f 0x15044104d8d848e 0x1e5c0fd81fd0e46 0x1fc26c7c7611aee))))) (q (q (q (q (w 0x2443918821109a 0x17940f781fb03fa 0x5146c788fd12ee 0xe9c6bb87970ec2) (w 0x208c3be8d870986 0x3634106821f0436 0x8740d148fd8e86 0x8743f082489b0f)) (q (w 0x23f410e8d7b11fa 0x9246bd87e091fb 0x7f44104d7b843a 0x1e5c3b088fd0b96) (w 0x7f43b048fd9aee 0x2640de892e9b1f 0x364610f8bae925f 0x35dc3cb81fb0ec1))) (q (q (w 0x24be4978d938e46 0x252e5bf85e91295 0x208c2dc88250ffe 0x24bc3f887230b86) (w 0x35dc3cb88fd103e 0x2c1e25e8b069b2b 0x15e46814d978422 0x1df44df87429a07)) (q (w 0x35dc3cb82110426 0x18ac06b81ea937f 0x340c1cf854f0aee 0x1f5c3d4870510be) (w 0x23f440f8d770f2e 0x16e441240d7873e 0x208c4df87ff145e 0x36543d4c7f10b86)))) (q (q (q (w 0x346c41247d7925e 0x1ffc1a28a2f0cf2 0x3644411839f137e 0x1fc403e8797000e) (w 0x1f5e3eb8d77125e 0x364a06dc0db0dc5 0x363c3cb47d78fae 0x340e410892f9aee)) (q (w 0x191428047d78fae 0x2bf447f85890746 0x168429345019b02 0x10144ef810515f2) (w 0xe5c64183e1074a 0x7b42c443a585fe 0xe7c25a89710faa 0x1b1442788bf108a))) (q (q (w 0x1ffa0f6c0070aca 0x4745dd49df869a 0x84c10887430efa 0x170c2b64d1b841a) (w 0x1fc41a287fe9b2b 0x366e1a887fe9b33 0xa8405f816705e9 0xccc13880050ade)) (q (w 0xd0c49788210fae 0x366c39189df0f7e 0x346c3cb47239b32 0x86c59449df9aee) (w 0x36666cb877d1a37 0x1e5c3df8cfb05fe 0xe7c47e881f1aee 0x59c02f4d9b8ec2)))))))))) (q (q (q (q (q (w 0x2fc01780ad000a 0x322261dc11d1876 0x4d40f58c19094e 0x24406b81e30c56) (w 0x366c1bd8c3b0e86 0x1f5c1cf89df0ec2 0x20846bb87970e46 0x364441140d7925e)) (q (w 0x35e497882101ae 0x10e405f88590069 0x47461d877d1aca 0x1d0c25384bd102a) (w 0x1b544c088ff1a0e 0x209441189df18b2 0x213458988990b86 0x207c6bb8797000e))) (q (q (w 0xccc3ff872311fa 0x35c3f887d706e6 0x35e6c9892f1042 0x91a0f1c8f70fc1) (w 0x8cc3f244398c4a 0x1f5e11a8bac8e47 0x216636f869d1a1d 0x277e18281cf0a51)) (q (w 0x17a594c21d1651 0x23dc17a407b80f6 0x18925d6c2350d56 0x2f41244d0f815a) (w 0x252467d4d65843e 0xe446cc4cfb88a6 0xbfc6bb879701ae 0x366647e881f0f7e)))) (q (q (q (w 0x1ea661d80990f51 0x2bdc18c82c507a9 0xc740f7808f0102 0x1ea43a183d30426) (w 0x22bc34881390aa2 0x160437086db0c5a 0x30642ba869b096a 0x16e42468825102a)) (q (w 0x207c382856d0ade 0xa3406b839111fa 0xfcc6ca88231b32 0x1d844418d770f2e) (w 0x15fc59483d2858b 0x35c162837307e6 0xb0c2678d8887a7 0x1d0c40a83b9079a))) (q (q (w 0x1e5c191898304ba 0x1a6e06b83911aee 0x2dec1f780590a21 0x28844b782371ada) (w 0x1a2c64188250b4e 0x208c2e1869b0bd2 0x1fc43df87ff07a6 0xb141a1837306f6)) (q (w 0xe4447e881f07e6 0x16cc2d440d781ae 0x35c6c78820858b 0x35e6c98d770f2e) (w 0x202a1e9cccb0b21 0xf4a1f7c0d70b9a 0x202c11a87d7199e 0x8445c143d381ae))))) (q (q (q (q (w 0x202c2e483d28d37 0xeb433c43d381ae 0x18940628ce68e0b 0x4a446c476190b6) (w 0x1ea606b880b1b26 0x17246c981291415 0x202c1bc8d028f7f 0x1d0a3ffcd9301ae)) (q (w 0x844109877d0f52 0x8346bb879701c2 0x83c1e9877c8f53 0x35dc3cb83c50e86) (w 0x172459780d71016 0x20d21e9c0d71016 0x216c4108aed0c4a 0x1fc43be87430f52))) (q (q (w 0x35c44df82110426 0x1e5c10683d31046 0x364c06b880b1aee 0x202c094824887a7) (w 0x1e5e6c983ef01ae 0x1f640dd85a707e1 0x1ffc20e841b070a 0x35c4058d930252)) (q (w 0x20fc080824d07de 0x4a420e841b043a 0x202c1f7831d0ffe 0x6ee3cb8d9301ae) (w 0x70c29d83cf103d 0x93417b845307a6 0x86c3a1877d075a 0x2f741f78129043a)))) (q (q (w 0x1e5c6c980d71016 0x1f620ddc8230376 0x6ec68143cf8202 0x24bc0a188208377) (w 0x35c40581bb0fe2 0x35c3df880a8287 0x11d465a40d78286 0x6ee67e83e68287)) (w 0x14f21e9c4b50a41 0x1c419143ef8992 0xd641cf853900e3 0x4c984ba)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(3,974901),(12,810717759499149337),(14,76473450461726245536760008),(21,49186790657690541945617042262533996548),(25,9187509990133503410328),(28,742796666782169733297973993489),(33,62871706564247692854304901),(41,14942214005766452543494),(45,72845344643623477803466892),(46,2072757),(47,11678236816),(48,12396865092260781981768),(53,13577312604388730216457),(54,12986944728738331762705),(56,304565894498710824090293936196),(59,9187509991783576182936),(61,62870636657588969543925896),(73,69288058043844768866875220448814374918),(89,16644472857),(90,1062977070777966805),(93,125908645486745),(100,119857371897885),(104,106389051217824414605484053),(107,1884262),(109,95118561616021),(112,995364245246484533),(114,3137913),(121,14093884496544901898271),(126,1786026),(131,1860043276859138121),(155,14020088508101597700156),(156,13134568226422339739683),(158,119989614136321549866778630),(161,13872496543863264682057),(163,107598235323386772274356229),(166,8032775075258761386484872887418940),(170,125906699329699),(176,125356406571173),(178,3383639),(183,60452932380617276169920564),(189,812120101089506725772310945809),(192,314474553079800153035560886345),(205,172884213875453066931224709382847091515398),(206,13134568225872584187940),(207,954866487243538584),(208,1540121),(209,140750106108057),(210,139100368904345),(211,507612242114560930430376452229),(221,267899006101349286962184155010003196098551049095348230),(222,1884331),(223,131957436235947),(228,2576128492272046993798200480104454),(232,193133457167108237248782532614),(234,125355868725285),(238,1860053724232958002),(241,103365704163485),(244,4686035998007665950745),(245,37782916796574631043964965),(246,2535600816101957646817432355643445),(252,846776247359127700),(260,16980025497),(273,954862637006626948),(276,139100904849436),(284,16980025517),(285,1535796200598241372),(286,139101979648157),(288,125907571876002),(295,911201249574843656273914101801),(297,13208400242012188368963),(304,2150185509078721673959301611405318),(306,1062949029674328227),(307,11953868503918762827780),(308,11953940561512800755716),(309,11953940565911115702276),(310,132506520756425),(312,8117540287063193231493),(314,1053968221517553861),(316,15385039471619571621961),(317,1026932878649893001),(318,11812446361),(321,179226167279687),(322,179227241021511),(323,179227241136199),(324,1638599),(325,1884359),(327,7140254967139149950700523096711237),(328,9298154428528259072029),(337,8855252397631707414572),(339,126457259958377),(340,139104060407989),(341,13134568225872584286281),(346,14942340130748496445506),(347,309521886523486867637536563285),(350,17181941996),(351,16980582636),(353,15705260236),(354,17114833118),(358,13134550210374026240036),(360,7221280614359363798183568682098724),(365,77380587593332083373277384),(366,1153060608398893261),(368,17047126135),(369,76472675581359015945543828),(370,37726371512884956802973384372658518878577282498566),(375,37783433354950490037329988),(376,12544240880419003080729),(377,8449599696438547783828),(378,11678261401),(384,106389051217826615373930513),(387,12396644407632368042000),(388,12396716465226405969936),(394,1121480427371659326),(395,931038508405172700696701239332),(400,567607771495183776313482201483274891763718),(402,102763306790159455309299732),(404,12544330961208448983060),(405,1932094823381630996),(412,742798178566701107933872422941),(446,140754468774061),(449,15237560095721850101786),(452,14832853180),(455,1736874),(457,76473192162259471286116404),(459,106390158035981287140491293),(462,99516339093544),(466,2341928588890029794207816059751869780010189632209170964486),(487,16175063217),(489,111225787599531549473415248),(491,94566120595500),(492,111225861386506195044180016),(499,2576128491667288936085706539925510),(500,129205234024604),(503,77380144857965714686648528),(504,139652943790238),(508,7727912532637671866965966688362585),(511,2292152473993411412333976445231129),(515,309519165960682791220285775897),(520,83571004612693),(531,255045572327589054522597621764),(540,140750106239134),(549,13208400238713586335751),(561,136346489118793),(589,140750106263585),(591,124826092376219787239112746),(594,15436365976),(596,13134590746069945851940),(601,1711436585058664493),(603,65305546110558776927524043133746167844),(610,2150143414885924223422826126000132),(612,309519165960714331813323645001),(616,8744788135111843749940),(621,76473745654644879027052596),(622,139104932995304),(623,9150670558376892497964),(625,140204712960173),(626,125906229411993),(629,1080989263283986477),(630,871566613664255525531121549399),(639,14462751817976563679278),(640,517249969199447744320964339886745266389038),(642,1153061708514549982),(648,1080995317913796782),(649,9372026982013452738758),(651,63477776521382655778766344296101273688),(653,1144042962843959422),(655,309521885859327508242703425577),(662,140203907686577),(664,14295670941),(665,103366241132676),(668,309521886228262389718773833801),(672,1153058409979388057),(677,38388006873162453619277844),(681,77380144830936419401334960),(692,1153058409979633880),(697,1139547610493493464),(716,314473344338425452898336448575),(720,4259615215970089092412976636790541391918923782),(721,99135754527523827993837585),(728,103366241001621),(745,4686035993059863732253),(746,2271892346101135253292025345753104),(747,14499438098204019703812),(748,14647012050793696116740),(749,3383655),(750,14794766178158820032578),(751,8032705742153564118512365650313222),(752,15089787958356128956422),(753,1878049428829929492),(754,765084727195193116863389728804),(755,1044961021121560709),(756,3449173),(757,3547417),(758,1589835545956778071),(759,3252489),(761,193132549993065123368197554182),(762,14462598659850004201478),(763,3481929),(764,2877975827565995229190),(765,3481959),(766,3763523139640452431888),(767,76171514163677233965932569),(768,14020088513050473963580),(769,3547421),(770,140754603057387),(772,3252517),(774,3449129),(775,12618104427804118147145),(776,3547433),(777,3186987),(778,3219755),(781,12080586871),(782,3416365),(784,309521886043610277204814233612),(785,3547437),(786,11879686302),(787,127558717644869),(788,93394131737694472273100836),(789,227807566732758230071962271764),(790,3547445),(793,3350845),(795,1482916),(796,1026906480504512540),(797,314474552489441284032781615133),(798,628948804444721803117698023622),(799,14499591243684718878724),(800,3252549),(801,139104932995245),(802,14499618272979467206722),(804,119998505701179199951921224),(808,3449161),(809,3481969),(810,3514697),(811,140749300932768),(812,519972560624373217060128007931353023217730),(813,14610298737421724516418),(814,8117414155484080013452),(815,3514711),(816,15053020595190753755202),(817,33249445000048515221987369),(820,3318097),(821,263409273004556988532299159350387844598478189591920646),(823,1878051628054650948),(824,1693419987928932440),(826,37782916756040583452270617),(828,1878051628054650900),(830,292183169190877665041144479814),(832,97318390284445),(833,13134617770966043172905),(834,72845197015620544632070284),(839,3514721),(840,107598567396306946577735716),(843,3088741),(844,125352446558261),(845,14020097521898995753005),(848,2393604140929220610521119094079558),(850,3449191),(851,12617949341),(853,11611144345),(854,13134563722822712401961),(855,126455380893740),(859,1148547113166889158),(860,1080961229026328735),(863,309521886523486862689130184764),(864,13134590743870720811049),(867,139646433435767),(868,111225344855152482161369129),(872,17181958239),(873,99136086609449551411879961),(875,948297736983371661381382873161),(876,309521886523486864888958779480),(881,95118561616026),(882,140754200436967),(886,7821991513131512725544),(893,99516675203221),(898,15385147555811403472916),(908,17181409329),(913,17181286557),(924,1053962173263609884),(939,14020088508101597437981),(944,120958158741661),(953,1121524415822626856),(966,1062975419295572101),(986,309521886228302927062685524028),(997,9445872504553489268901),(999,9335119980317634035900),(1000,9372080991117005791285),(1002,7220847340483807024486292795359268),(1003,140754468823213),(1004,16174686366),(1006,15503401104),(1008,11678261405),(1010,140750106239133),(1012,97318457319579),(1049,106389641527145573267013661),(1051,1139547610493296793),(1052,13909417057455933194285),(1053,125355869642901),(1054,3449141),(1056,1026924081281597605),(1057,2150158270771006118228631549427716),(1058,3416405),(1059,7969898751339095335045),(1060,3481957),(1061,15237542086271746777158),(1062,140754200207513),(1063,3416445),(1064,3514709),(1065,1085494519158710445),(1066,1531332185201246293),(1067,106393699936947527475265565),(1068,1059714456729599077424986136612),(1070,1711437685778513980),(1071,37783433282890696774615060),(1072,140754468438125),(1073,9335169524312118607992),(1074,3449175),(1075,107599010140682713744089156),(1076,1139540462392541341),(1077,15369412773),(1078,103065612032041606598361113),(1079,1711436583985127484),(1080,3449209),(1081,11074289813),(1082,14130737445697665949766),(1083,1896080320617971799),(1084,1724943534777892951),(1085,3383679),(1086,16980025492),(1087,139102516584601),(1088,15369470133),(1090,5132016672759722186736782168719412),(1091,125908377051289),(1092,16980025508),(1093,16980418741),(1094,2576168112700828914875934930878544),(1095,314473646385435442063478226985),(1096,1661896990164615260),(1097,12581116359116990382112),(1098,3121505),(1099,309521885637935051961773850653),(1100,136904768659609),(1101,140754200355045),(1102,1153060607123488925),(1103,1153058409979617496),(1104,1044961022195703972),(1105,2150158270771006118235229424582662),(1106,106390084249003342833516576),(1107,1540277),(1108,2576168112700718175857000131002448),(1109,977391630326628438),(1110,1157524068603199540),(1111,3449189),(1112,139104396083388),(1113,977391630326628436),(1114,1080932637360889896),(1115,1697907642959831060),(1116,12147916861),(1117,12138489076939867480134),(1118,1153060609002537133),(1119,3416421),(1120,38387564200851426981093421),(1121,34155881083305464107999273),(1122,13134568224770857787428),(1123,2924885),(1124,1031444174590025892),(1125,309521886043803961129003819081),(1126,14020097521898190503981),(1127,1873563973359304792),(1128,51177813406346201849208352007910621204),(1129,140204713058535),(1130,140754467790941),(1131,139100369035427),(1132,8117414164280642871449),(1133,12580949703387970306068),(1134,1153058409375408281),(1135,136904701452441),(1136,140204712624288),(1137,3137917),(1138,140754468700317),(1139,140754468642973),(1140,1153058409979510985),(1141,14093884496543493054526),(1142,1148557009912299708),(1143,139104932995303),(1144,9335169526511678734456),(1145,111225861386506744800010320),(1146,1062977070777934025),(1147,12617900205),(1148,15772123309),(1149,1711436584052031539),(1151,1711437685778645052),(1152,111225344855152483302244369),(1153,107599010140683813456879657),(1154,131403519107230),(1155,1139541012483276900),(1156,972894627433259077),(1157,1062975420436422789),(1158,17181941980),(1159,702628068296663068),(1160,1085496718383685828),(1161,116553870123033),(1162,1085496718383702214),(1163,1153060609002873052),(1164,140754603090155),(1165,1040457422299799716),(1166,140754468700341),(1167,15369347237),(1168,38387453524891685003911241),(1169,1697925787183579196),(1170,309521886523486867637536489532),(1171,11812577440),(1172,2292174757820739162940198795452420),(1173,16712081640),(1174,16712081637),(1176,126035128849273409461657641),(1177,107602994903118861514080309),(1178,812122821504678280811744927752),(1179,1139547610761887917),(1180,140754200305817),(1181,1153058409174204617),(1182,102762421346446116274118676),(1183,12544240882069075992596),(1184,812119194395164532798566768648),(1185,102762421346442267177754649),(1186,102762421346442267177951261),(1187,107598567396306945705582628),(1188,136904768561305),(1189,314474553079750604642761220121),(1190,106389641527147772021833753),(1191,1085497268072390820),(1192,16980582632),(1193,299617156803705809000379121700),(1194,140754200109209),(1195,1153058409308422345),(1196,117110606307485),(1197,117110606307481),(1198,13208440776058035019846),(1199,12148121764),(1200,106389051208817216625811481),(1201,1612345298226176073),(1202,309519165960714326864380264496),(1203,103372455308089274569334869),(1204,15532644956004581916740),(1205,37783433354950490037329940),(1206,309521886043754414385807196180),(1207,140754602926299),(1208,12544348973408136634388),(1209,267426484283635823224025587732),(1210,314474552747727231760135004205),(1211,309517654655852345188011106340),(1212,188024407916551),(1213,812120101421584147896101838865),(1214,139102986403949),(1215,1053937981860364442),(1216,14020097521897922068509),(1217,12544222867120810532893),(1218,1153060609002799309),(1219,2393581853172072248880866102132804),(1220,279805582186735269287180181572),(1221,1148554810352263366),(1222,3088753),(1223,309521886043754414385807261756),(1224,113643491687327865349251097),(1225,13872496541113680330839),(1226,66497856833785376866992273),(1227,1693419987324903511),(1228,140753662902425),(1229,309520676712101926535529283644),(1230,131403183644834),(1231,1932094823583096852),(1232,123153423269941),(1233,136905372434608),(1234,111225344855152483302449200),(1235,1697925786243924028),(1236,32644797613784468392681497),(1237,140754603040999),(1238,10201538613),(1239,8120877109),(1240,8707709976289488437405),(1241,8560284664479895593158),(1242,900786453511741480),(1243,131949516423221),(1244,1080930438539321429),(1245,12617883811),(1246,11611119748),(1248,141303955308640),(1249,7221300422609028972433429892464660),(1250,3763460089245669244944),(1251,13909331477518141128740),(1252,13208945181965146710114),(1253,33615953909756450349054972688480033772165342150662),(1254,1080989263015518249),(1255,13208400243661858463845),(1256,13208440778807485194341),(1257,140203907219616),(1258,13134626775416653520932),(1259,103366241132707),(1260,107598567364772951415431204),(1261,99516675235989),(1262,140754468700333),(1263,111225344855152483302187025),(1264,309516143387879345863430578212),(1265,136904767930408),(1266,15705219276),(1267,14093884496544566927422),(1268,1153060608600219836),(1269,33615953909756450349072306871418365109981552033798),(1270,107598235323386772274618404),(1271,38387896273766103391068230),(1272,76472675617372419600359564),(1273,1121526065091354788),(1274,1531277205324406809),(1275,3023201),(1276,38387564200851425169113133),(1277,13134568225872583958569),(1278,1053962173263806516),(1279,9335119980317432512564),(1280,12581165904211053658148),(1281,2190757759251544668352068463411268),(1282,2109620692289638907222691686940680),(1283,9335119975907707912220),(1284,12433402761948549922820),(1285,17181941920),(1286,1022608598670229541841816715351),(1287,7822266263499068080277),(1288,1153060607593193629),(1289,13872496543862459400233),(1290,1139539913710731452),(1291,2576168112700828914875934930616368),(1292,7379400247656378327068),(1293,14093884496544566927454),(1294,16040427691),(1295,140754468315296),(1296,17181958332),(1297,846776247359053957),(1298,128657491853352),(1299,72846488526430023615545476),(1300,1720444884832141391),(1301,15237582615369187237914),(1302,141304223744079),(1303,4686035998007800537148),(1304,14647165196274395291652),(1305,1657386792259280944),(1306,99516809379901),(1307,106390158035981287140532256),(1308,76776124651994073097543806),(1309,9335119953372283437108),(1310,1053962173800874068),(1311,881447464110546499220133027885),(1312,1135035763589218428),(1313,1860043276859138118),(1314,564532698138107373520033136656),(1315,1657386792527921231),(1316,1531274456747122755),(1317,1585320401323098191),(1318,14020088513050473889869),(1319,14020088513050473832525),(1320,8264956587274142482460),(1321,103915995889692),(1322,13577600837514064396392),(1323,17282053283486592335049342572130762760),(1324,15369412781),(1325,386269332112014665571836854288),(1326,250093812170447533423001124868),(1327,13134568228071808999492),(1328,279804977834523939713377796104),(1329,9335169524312118567032),(1330,103366241132697),(1331,846776245680439336),(1332,12617949357),(1333,9187527986383426224180),(1334,140204444188832),(1335,3813541177564168724835033305251925),(1336,103366241132709),(1337,106390084249006641569308697),(1338,17114800360),(1339,12618144968447705677911),(1340,38387305919409498479984711),(1341,12544200349122673451028),(1342,111225861386506744732852297),(1343,34155991723240808589426696),(1344,2190750330402161762012256058769428),(1345,125906228445212),(1346,103907338846236),(1347,5152177735525100379534804260659225),(1348,140749636477088),(1349,309521886228275893918706802729),(1350,12147990676),(1351,107599010100150317097525289),(1352,1153054007906115744),(1353,14056927951404959334480),(1354,309521886228302930912586891324),(1355,14093884496544365551703),(1356,309521886228262385869476298788),(1357,309521885896220999688657412137),(1358,136905372795033),(1359,7261736540480787026938862326505542),(1360,4685981958111477964840),(1361,309521886228302930912586727472),(1362,314474553079809162984064254000),(1363,17181958319),(1364,16712081624),(1365,38387564200851428122222677),(1366,14631125150),(1367,812120101089506725772176728089),(1368,2892105),(1369,140204713124056),(1370,4058752127208035885129),(1371,139104396026044),(1372,38388006895679900456755229),(1373,42540427780243922374790714694505504809),(1374,9150287690829337698357),(1375,292182262422707962826025648148),(1376,29319919505400516405796893),(1377,3800484196079154946121),(1378,13221798050),(1379,12654997915952409550918),(1380,106390158035981836896362576),(1381,1153058409308397769),(1382,1153060607526346940),(1383,111225344864159682825420845),(1384,111225344864155832655675433),(1385,8707908163812768448712),(1386,14093884494345342271579),(1387,103366241001625),(1388,279804977465557526442846486548),(1389,4259615215139179625607818890244983145778774022),(1390,19608344260406572436250161416688418884),(1391,29319919527920164816945220),(1392,117108861280405),(1393,106389641527148872540430368),(1394,1080973869852729385),(1395,140203907096729),(1396,38388006990259342935556143),(1397,309521886043776935682948923472),(1398,6936691930377474965644),(1399,812122821726039217393512292360),(1400,1724948484660756540),(1401,3657463786973103316866836669649957531953643536),(1402,1589821251902939156),(1403,207996898847158477818741964804),(1404,2576145827663652890332513010057222),(1405,136904768659657),(1406,1711436585461702716),(1407,1896066026564132884),(1408,140754200436965),(1409,1711436585126092892),(1410,940942028867007175288410570820),(1411,309519165813086324480763338793),(1412,2535581007550171788191001263603741),(1413,2150175607069896720337866078683142),(1414,140204444623079),(1415,17114800344),(1416,972865490711117833),(1417,140204444393625),(1418,19608222558518589838481820843573321798),(1419,136904701681880),(1420,16644882551),(1421,138546787590263),(1422,1616842849667162180),(1423,77380587624862777249071224),(1424,118780098020886115820675078),(1425,12147204133),(1426,15237542081323072151622),(1427,103367511472574634463518793),(1429,17181311009),(1430,1148550411634647238),(1432,977365239832690772),(1433,131949516480624),(1434,107598382910851808959569961),(1435,1139543212379906244),(1436,140754603008175),(1437,13909331477518141374500),(1438,1697926886896533564),(1439,12618144956902162473030),(1440,106389641527148872808988745),(1441,8006589573652508475420),(1442,954846687443263509),(1443,12544348967910376710169),(1444,1269912),(1445,1153060608667246805),(1446,2072728),(1447,4686036006804967432252),(1448,99136972084698533870510148),(1449,72846414752968926109016269),(1450,4686036006804967432284),(1451,1157562007659872340),(1452,141303955193952),(1453,141303955308656),(1454,1612358493171146853),(1455,1860056472676524133),(1456,13134590746619634556964),(1457,13134644792563942072356),(1458,1540353676026773591),(1459,140754603090095),(1460,140204713124072),(1461,1157562008465277024),(1462,1157562007659970644),(1463,141303955193942),(1464,38388006895679902000259097),(1465,141303955292272),(1466,38388006967746293205008420),(1467,37783433264874647319715865),(1468,314474553079809160784839671856),(1470,2072601),(1471,126941897095542867908812885),(1472,77380144830936419401277585),(1474,140204712829085),(1475,4686035998007800537113),(1476,37783433377474536360345636),(1477,35667112162822691536576582),(1478,4538367473124551352390),(1479,1392792),(1480,103909620547612),(1481,93091900251237576618647572),(1482,2924887),(1483,309521886043736398336352296985),(1484,14093884498194169970782),(1485,1540300898059346005),(1486,31133566511759140512669732),(1487,4685981958111478079561),(1488,11812470845),(1489,13134590743870720876589),(1490,109963242962969),(1491,111225344864159682825412653),(1492,136345952133193),(1493,812122821726079750339444654148),(1494,16979959961),(1495,139104932823228),(1496,279804977650038484578242994246),(1497,139652943814814),(1498,139104932765849),(1499,139104396026037),(1500,12617949337),(1501,8117414164280642871444),(1502,1117021365079736440),(1503,17114734767),(1504,15906726042),(1505,684616968859017240),(1506,72544035579957352780800028),(1507,117110136414357),(1508,136905372639433),(1509,12147990681),(1510,1892484),(1511,309521885268959629844599250964),(1512,1026930674324283433),(1513,1153060609002922172),(1514,15906726076),(1515,14698381469),(1516,6936768501468087222412),(1517,2535603288354815978322932368113709),(1518,136904768757913),(1519,14093884496544902397999),(1520,309521885785355860172880551948),(1521,1139531112986681484),(1522,309521886523486864888958820437),(1523,13872496543862593724504),(1524,34155881083312061513310249),(1525,38387564223370526038818852),(1526,13909417055806397538366),(1527,21103786607843360405955800021114101766),(1528,12544200349672429264915),(1529,12544200349672429494297),(1530,140754468577468),(1531,1148557009912176828),(1532,136903761911961),(1533,107599010140684363212816420),(1534,1080989268317118505),(1535,131956832239721),(1536,945858734049520399439909863476),(1537,125351909728329),(1538,14093884498192760496190),(1539,11611168925),(1540,14056963984599689240664),(1541,314470926117851349310339678249),(1542,72542928685224993131077684),(1543,37783433354953238614581268),(1544,37783433354953238614810649),(1545,1117018066141388884),(1546,1878082964404502613),(1547,107599010140682712871411717),(1549,1117018063993905204),(1550,1117024664284954729),(1551,279807698323486981245152862244),(1552,136904768659655),(1553,1153060607526142109),(1554,16980336797),(1555,1080989268317249641),(1556,139103926198485),(1557,9335169522662313795704),(1558,117110136389781),(1559,17114833084),(1560,140203907317920),(1561,139648178249752),(1562,881490083615948128473408380981),(1563,139654620708983),(1564,12544240887017348177993),(1566,905319193217540233),(1567,11678195856),(1568,7969714099905478402181),(1569,116561655111769),(1570,7969723110953359409297),(1571,89070979195029),(1572,140754468831405),(1573,9150652539580336504876),(1574,9150670558377631498360),(1575,7969898751338826858641),(1576,1085497267938042057),(1577,72846230213461798211363014),(1578,13134644787066249257001),(1579,36574359943368872676728852),(1580,15237582626914462007383),(1581,954862637073203228),(1582,1085495068914786505),(1583,72542928649196196112113708),(1584,64077754421533457737482313),(1585,1040457422299799733),(1586,13909376508015984435270),(1587,36574359943369972188373062),(1588,117108861247637),(1589,36574359938866372561002569),(1590,15237582624166152822878),(1591,1117009262330716247),(1592,3088713),(1593,13909376512963786760265),(1594,1540340481887240279),(1595,8412616112100734443564),(1596,1139531665762648237),(1597,1117019164847710249),(1598,12544200349672429494291),(1599,900786452437868584),(1600,1121526064957006025),(1601,106390158108042179981795401),(1602,1031427680908771461),(1603,125906699329689),(1604,1121526064956907684),(1605,20771479613851007510316186828466847764),(1606,15705014444),(1607,1603406818917769252),(1608,1540139),(1609,12617949205),(1610,954846693886558237),(1611,815233449123446812),(1612,309521885785499997353873580077),(1613,1724947384947802204),(1614,45943867181353916304949272),(1615,1031427680908845205),(1616,9150400301162933714972),(1617,12617949221),(1618,12544330956260780974100),(1619,66526426865704),(1620,4685981958111746170921),(1621,130304745758765),(1622,314474553079800153585719148592),(1623,314474553079782138634568073261),(1624,846771299422552220),(1625,12618036868861838139465),(1626,13872496543862660702281),(1627,38387896323316145659248702),(1628,128452537753125304679112740),(1629,139104932864153),(1630,7969736621752241520773),(1631,103366240075816),(1632,1603340847951945795),(1633,990887036516016276),(1634,69827176366159),(1635,138546787033113),(1636,138548666662965),(1638,9445854494003203473511),(1640,8855504633850288898220),(1641,12544240881519320178708),(1642,1116976278055755800),(1643,13135108667724278554660),(1644,125906229338245),(1645,959366236633006104),(1646,732891938316956443748942028836),(1647,1724948483855409253),(1648,1319064),(1649,1139547610023633049),(1650,7969952794534355280005),(1651,990887036314665100),(1652,132506990731493),(1653,8449599696438547390597),(1654,14295728309),(1655,2109610787560398836092710112460808),(1656,117110606307490),(1657,12101532535098593320967),(1658,66498779238551853317988485),(1659,1121526064956661924),(1660,109958746939495),(1661,1121522761321029737),(1662,108203214796076295335501894),(1663,128658230124741),(1664,309519165702428374188352053273),(1666,76473192162264420699242548),(1667,14020097521898996146236),(1668,140754200338633),(1669,140754200207561),(1670,140204444623049),(1671,11879686297),(1672,810714459353554996),(1673,12544348970109601751108),(1674,13872496543862459392073),(1675,8412670129459619012692),(1676,1720513604644421711),(1677,1884333),(1678,15532721513349083996180),(1679,32039855021072293331976208),(1680,1736892),(1681,12618104422856315756614),(1682,1540295950055702607),(1683,5771796505),(1684,16040943828),(1685,188024407916623),(1686,9371999943920060702846),(1687,9371999943919054069886),(1688,9298154421375527026716),(1689,106389051217826615239376921),(1690,123151745196057),(1691,1153061707842830480),(1692,17181909081),(1693,940942028867007175288410570788),(1694,15237542090120239046726),(1695,66526426497049),(1696,9335083946572275876028),(1697,1157564203998838828),(1698,2535603294400404379152103252656157),(1699,12618144968447705669657),(1700,1080994217999425708),(1701,69956870540146216128191507422349918228),(1702,136904567234713),(1703,107599010176718108034105380),(1704,8707921652069044560012),(1705,1661894790872891480),(1706,734173061125079064),(1707,1540199),(1708,2761029),(1709,1711436585059000412),(1710,14020088508101261893661),(1711,77682670951800163743211580),(1712,314474552489441284032781590553),(1713,31133566534279337672777764),(1714,140754468675737),(1715,7464563110583809123091152380698672),(1716,108203214796074646000681007),(1717,1121513415472283760),(1718,17114800350),(1719,8117526762518536781981),(1721,37783322602426254517305364),(1722,102763306898245296610058260),(1724,106389051190801168848887833),(1725,17181843613),(1726,9445854494003337920665),(1727,111225787599528249327460393),(1728,1711436585126076507),(1729,122610177523809),(1730,140754468872421),(1731,17181155481),(1732,140754468831389),(1733,8707709976289488412829),(1734,17181843644),(1736,16980582620),(1738,16980582616),(1739,309519165813086324480293576745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444095,get4 s2444095 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444095 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124a3a1c89b01ad 0x120c06b4493888a 0x11f623e80d68907 0x35a145c4450515) (w 0x114406b45078a0e 0x1446222851088a3 0x35a0b6c44502d9 0x120406b4485890a)) (q (w 0x121e24380d68903 0x124223fc47f01ad 0x140c06b4491888a 0x143628680d68a07) (w 0x35a287c50f01ad 0x142406b444f889e 0x5a60b480d68a13 0x35a0b5c16b01ad))) (q (q (w 0x1114153477d9236 0x1ade35b80d6854f 0x35a3cbc9f301ad 0x283406b47a98fba) (w 0x1f7659680d68f7f 0x35a3f8c8d301ad 0x2c5c06b47ff9316 0x205659b80d69017)) (q (w 0x35a40fcacb01ad 0x144c06b4821929e 0x208e42980d68a27 0x3002412cb3901ad) (w 0x11145ff4835888a 0x6f622281bc907f 0x35a3b9c77301ad 0x2f3406b485391de)))) (q (q (q (w 0x220e4d580d690b7 0x2c62357c4450d5d 0x7406b489b888a 0x18f631e80d6803b) (w 0x2f12469c44518f5 0xb6c06b48ef888a 0x23f663180d685b7 0x35a48dc95701ad)) (q (w 0x15a406b492f99d2 0x245648a80d68ad3 0x35a4a7cb0d01ad 0x111425249579a6e) (w 0x237e46f80d6894b 0x6fa06bc6e501ad 0x11146be41bf888a 0x262e2228d1a8dcb))) (q (q (w 0x1322222c44519f5 0x25b2264c46b096a 0x244109862b0a9e 0x72c291454f875a) (w 0x172c2b385128c57 0xf9407984008acf 0x5fc021805e92db 0x37c31281a7035a)) (q (w 0xb5c16f8047018a 0x345c3f94043844e 0x28415181f281bf 0x1e62151c77f0466) (w 0xc5439242d7936e 0xf846b04315904e 0x1d14603877e9357 0x18924dfc2130422))))) (q (q (q (q (w 0x27ce1248247022a 0x6e407c807900bd 0x1203cc2470492 0xf844004a0d99ca) (w 0x2c3610989809597 0x157c19e8b950555 0x2ac43694b178502 0x29445464ab1929a)) (q (w 0x2c6669a871e94a3 0x1f3a594cb6b109a 0x364415f821f17ea 0x19cc65c880c8f9f) (w 0xd1c5ce832310a6 0x5244aa87bb04ba 0x8d44f94b2d8ff6 0x20241c88b2d0ef2))) (q (q (w 0x1fb43e78b4d1b22 0x36423e7c8111652 0xdec48d4b298722 0x20442e187ce965b) (w 0x63c0c585228f9f 0x26864d0880e831f 0x133c2c647cf8f9e 0x8d42e388bc965f)) (q (w 0x26162e38984966f 0x2ce63e786fb0f25 0x2ce25b5c4d51041 0x1c7c0fa81f3025e) (w 0x1f3c3c982310402 0x7e25bdc75d1022 0x2ce46424b839672 0x1e4c1188155000a)))) (q (q (q (w 0x2e0a59cc8110f9e 0x22f25c1c77911ae 0x4543ec48bd8462 0xf2c18d4b95848e) (w 0x170c50888110772 0x1e4c5bd880f1022 0x20ec43e431b8f9e 0x204241dc23103e6)) (q (w 0x28465bd880f1b22 0x2044118833103e9 0x2f1650887cf0f26 0x25444084bcd86fe) (w 0x1de25ffcb7b101e 0x123c40686c10472 0x19cc4248bff090e 0x2241c8880914f6))) (q (q (w 0x1d743fd873f0fda 0xc6c38f8bc5179a 0x1e4c5bd880f1422 0x2f3468488110f9e) (w 0x2dec40788110b86 0x203c40885c30ada 0x5045ce423996f6 0x1fb445e87bb0ef2)) (q (w 0x2134372834306f6 0x1d7450883910ada 0x1e4c11c8b391012 0x203c40885c30f9e) (w 0x5044ec431b96f6 0x19cc4248b830d83 0xd0c3f6825d0646 0x15b4426880d0f76)))))) (q (q (q (q (q (w 0x202418d8853165a 0xe4411c8b390eba 0x1e4c2e182311422 0x2dec40788110f9e) (w 0xc6e0e58cae8473 0x5da372c86b1141 0x1f3e0e589310c16 0x33b2408c02902ed)) (q (w 0xeb45ed48a18432 0xeb411d8b46917b 0x1fb411c87fb0477 0x2d6406b4a119142) (w 0x29440f94b39901a 0x12d4508873f045e 0x922508cb390472 0x86410282470fd2))) (q (q (w 0x15d440989c1104a 0x26723f4c2391422 0x91c2d38131032e 0x864098c1f30406) (w 0x1de41d6851e933b 0x834117822d0e7e 0x204c4e0899c9423 0x28465088238933b)) (q (w 0x22bc36d84c30b01 0x2032528c23918aa 0xeb439f8ca91af6 0x8e44ce857514a2) (w 0x22843f6875d0fd2 0x2944538877894a3 0x8e44ce85751422 0x22843f6875d0fd2)))) (q (q (q (w 0x29a43bc4a518c6e 0x28445288b591952 0x8e43f4899d0aea 0x1fa63ae88a10fda) (w 0x8643f488811011 0x72c27a8a168fd3 0x26762ba8461097a 0x1c7c10c809b03e9)) (q (w 0xcac34e4a118fd2 0xcae12e8473086a 0xcac3dd8d5711bd 0x20243bc83ad0986) (w 0x5544eb873f00fa 0x28440028ad703ea 0x1fb43ae8239026a 0x1fa438f821912b6))) (q (q (w 0x7ba195c21903e6 0xdec31e45e58bca 0x6ea39fc80b17f2 0x7342ed8b2505f6) (w 0x32b436a8a95038a 0x12f42ba88ff09ea 0x1d720ddc28108be 0x15ba3f4ccad0396)) (q (w 0x8445ba89d7890e 0x2552508c1490472 0x28461bd8a111382 0x113c528caa70a21) (w 0x204c2d38d2914ea 0x21343f68a990aea 0x52428a82390422 0x1de458c8a110f76))))) (q (q (q (q (w 0x35fc14a87ce94d3 0x194c44c89330eba 0x1b6c36e87ed115e 0x8442ba88ff1532) (w 0x11ac0a48239097a 0x1de458c8a110f76 0xa544e08a68852b 0x117c1408b8c852b)) (q (w 0x5a40c2838e8f9f 0x1f3c23f86b702d6 0xe3e14682890ff6 0x59430789c10e85) (w 0xd1c1c785830daa 0x12f410880070ff6 0xa5440482390ef2 0x1fb21c7c31d1026))) (q (q (w 0x2c64409838f1626 0x160e0e58cac871f 0x15bc40584530fd1 0x183e11c84bd0422) (w 0xdcc31e81bb0ff5 0x165c307834317f2 0x20246a687bb071e 0x1e943808515052a)) (q (w 0x8e43bc8211000e 0x2c5c06b41bb9632 0x1fec3dd84c3068e 0x21342a088090fda) (w 0x6ec4068b591602 0x268458c82390ef2 0x8e641c8d148377 0x84422b841f12e9)))) (q (q (q (w 0xe3e49886c4852b 0x2f2c3c9460f9426 0x4943d446b78376 0x86465882028e03) (w 0x6ec3c980ad0d6e 0x1de62378cb48d6f 0x91a3d2c21903e9 0x8043ae47bb8432)) (q (w 0xcac40786b70e3e 0x15920ddc1bb0f26 0x1ade2a3854d1676 0xb1c1338d59060d) (w 0x61c1168cbe858f 0x153442488668f9f 0x59c0fc47e98ce6 0x8b412282f50172))) (q (q (w 0x1c7c3c98d0f0376 0x6ec407820103fa 0x16e412640b98eba 0x18f45fc880a82cf) (w 0x1c7c35581ba83f3 0x1d74195879303f6 0x25dc2f247ed8172 0xbd44c5816a8bcb)) (q (w 0x7ec38f81bb0fda 0x2e43ae832b0f26 0x6ee10d82468173 0x912195c1970d01) (w 0x2f6238fc32b1b16 0x86c08987e10c4a 0x1e4e1aa8aee8ebb 0xcea3f6c1e319e9))))))) (q (q (q (q (q (q (w 0x86c4f947fb87ce 0x144c250843a9013 0xbb4223480d88a2 0xd3c3e6480f85d2) (w 0x20e60fe87549027 0xba41a78c65132d 0x213438b49a185d6 0xb9c59483fc93e7)) (q (w 0x20e43ef87e305d6 0xba40038d229423 0x2844343816505d6 0xef46c887de9423) (w 0x20e43f18a110172 0x29a62b687de9423 0x22ec14d4a719072 0xba4173802908ce))) (q (q (w 0x2a9e3aa88bb85d6 0x27ca58bc7b30f9a 0x170c4aa49f39176 0x1c5c5948bf29633) (w 0x211441c87df1632 0x1c1758d250cf6 0x1ecc233844c9633 0x349433f85fb1632)) (q (w 0xbac17682e9000e 0x1f8c50887c90eaa 0x2e41a887cc9423 0x31243b84b199422) (w 0x1f4c33184a70972 0x12343aa8b398fb6 0x170417682e9091e 0x2c642b988390fbe)))) (q (q (q (w 0x20e43ef87e30e2e 0x2ce22b9ca110686 0x170c41b848f091a 0xbb417485730eaa) (w 0x15ce41c87df0fc6 0x284405c834d0f99 0x1f7a58cc5730f66 0x1f3259cc83919c6)) (q (w 0x1f8c59c87c9068e 0x2c642b987b31422 0x1c5c1aa87cc9633 0x28442b987b31632) (w 0x28462e687de8ae7 0x2c5a553caa70f65 0x1f7c003834306ea 0x20e45088a711072))) (q (q (w 0x107c3504a718e2e 0x23455f87cc8d43 0xba4003835d073e 0x12d43314b1785d6) (w 0x123c24687db0fa6 0x20e43ef82ed05d2 0x2bec58b87c88cc7 0x2e441c87df0cc6)) (q (w 0x15cc38b8a710eaa 0xa6c69e864c8ae7 0x1ecc1b384670052 0xb9c00387550ae6) (w 0x2e438b82ed05d2 0x1184226457394e2 0x2e41cf867c94e3 0xb9c1a183790f9a))))) (q (q (q (q (w 0x2c5e2b682eb05d2 0x2c662dc8b130f92 0x21d643a857f1a31 0x1f9c51082370e6d) (w 0x1f343e48b9f1582 0x32ec2e180b9109a 0x24b43ed82eb05d2 0x20e43ef8d4d0f66)) (q (w 0x2c6443a87e69443 0x1f6c2308a210fc6 0xba40038755125a 0x21d641c87df05da) (w 0x21d438b81fb0ea9 0x36541a18d2a90eb 0x197c3748b990fc6 0x116c40786a90d4a))) (q (q (w 0xbac17680070eaa 0x1f4c20f88390fbe 0x198c3f14a2190ea 0x1ecc1bd88dd1566) (w 0x1a8c45f843104ba 0x1d5422d8145101e 0x1f9c2dc8b130f92 0x20e43ef80071442)) (q (w 0x15cc43a87d3083e 0x1f9c43d8d188ae7 0x198e52585b90d0e 0x284405c857f073e) (w 0x16e43f348758ac2 0x21943748d1911bb 0x21d61ae88749443 0x353453a889903f1)))) (q (q (q (w 0x223259cc47f1633 0xbac17682e70aea 0x1cdc391877096f7 0x24e239bc2130422) (w 0x2cb43d949398b72 0x1f2449c80b90992 0x2dec3f385b91626 0x2ce43e984b508da)) (q (w 0x1d542b980070a2a 0x2e451787cc9273 0x1f9c2e58bdd0e6e 0x120c44c87c9129e) (w 0x1cde2b989390fb6 0xd0c3e48b150f99 0x36543d987d3109a 0x114c243847f0b86))) (q (q (w 0x1c39b87e312a2 0x15cc17582e905ce 0x1cdc0fd87168e6f 0xdd405c47378eaa) (w 0x284443a80b886eb 0x288419b48758ac2 0x28461a987cc9273 0x288639b81fd0fbd)) (q (w 0xd9423a8d53148d 0xe4410f8594965b 0x21ec3478d1907fa 0x159425386c30d9a) (w 0xbac1738475165a 0x28843aa4b3986ca 0xda61b480b89443 0x2e22e4c5c90171)))))) (q (q (q (q (q (w 0x170405c45b78b6e 0x48e09180b88b83 0x2e21b5c36b0171 0x173405c45bd8b7a) (w 0x17162e280b88b9b 0x2e21bcc3790171 0xdb405c43bd877a 0x173e2e780b886db)) (q (w 0x2e2204c4090171 0x47c05c43c5878a 0xefe1df80b8823f 0x2e21e0c3c10171) (w 0xeec05c43c38786 0xc3618680b88777 0x2e21f5c3eb0171 0x102c05c43ed87da))) (q (q (w 0xc3e18780b88817 0x2e2188c3110171 0x103c05c44138826 0xdde1bb80b8881f) (w 0x2e2206c40d0171 0xebc05c41298252 0xec61d880b8875f 0x2e21d9c3b30171)) (q (w 0x45c05c41198232 0x4ae09580b8822f 0x2e2093c1270171 0x105405c441d883a) (w 0x105e20b80b8882b 0x2e220cc4190171 0xfcc1bf40b98836 0xf461f983d086ff)))) (q (q (q (w 0x17421eac3f307a9 0xdc413843f387e6 0x106e02b82f484e3 0x35a22e8c4b9147d) (w 0x4744f84a3f88c2 0x2c9e2af8b2693e3 0x2672098c5b90261 0x8444ba499d8ab6)) (q (w 0xae615c8b5292eb 0x24a5a9c5b90e85 0x117c6b340939442 0x159e2dc85669707) (w 0x31aa42cc4b510b1 0x156c2cc4b8d8ab6 0xddc094841c8b33 0x1f642848542973b))) (q (q (w 0x11dc3aa450980be 0x1b2c3298a470a87 0x1f6c118897d178b 0xd3c68f497d8b8e) (w 0x1a3c1c88a4a979b 0x17242b286cd12fa 0x28843c58a2d0aaa 0x2f342e387db0a86)) (q (w 0x144027804d0b92 0x25f615982b1055e 0x347a5e6c3bd0b21 0x2f343e48bd98692) (w 0x144027804d1026 0x8c415982b1055e 0x2f764be8a210f16 0x22fc4388ca3062d))))) (q (q (q (q (w 0x150c52386b30d6a 0x132c26787db0fa6 0x1e2c118858f094e 0x2ffe5ee897d1442) (w 0x2fd4600c3b10585 0x8c45ff8c198b22 0x2ffe4be8a210f16 0x1f9a61dc4710ea9)) (q (w 0x15943ed85550fe2 0x21c42c784a7148e 0xff434686530d16 0x164417582e70722) (w 0x8c44be8bdd17fe 0x29123f8ca210f16 0x30ec3ed897d976e 0x13c02687f10a86))) (q (q (w 0xacc15882af00a2 0x25422a1ca210f16 0x150c3ef87f1890e 0x2f76053885a8a87) (w 0x347a1a0c1650681 0x28843c54bff8ab2 0x2884445878a9893 0x318e2e187429117)) (q (w 0xac4027888b1489 0xacc0268051055e 0x8c44308bc498d7 0x2f1668a8d1e90c3) (w 0x13459c85c910c2 0xac41578051009e 0x1554510878b0566 0x13c0268bc490c3)))) (q (q (q (w 0xacc15882af00a2 0x17141b28a4a9673 0x894154858f0722 0x28a42a6842f094e) (w 0x1b3443d88bf0d1e 0x28843c586c30d8a 0x4d459c846f0aaa 0x31ac43087db0aaa)) (q (w 0x91a154c5430f66 0x218612481190fb2 0x1f3412e855d130d 0xba4173836b0f92) (w 0x9e2514c34305d6 0x129c49b864f0722 0x97460f8771052e 0xbb417482e717d2))) (q (q (w 0x33bc0e1849a84f3 0x213438b802914fe 0x1f6c51482790f92 0x35c3aa834308a6) (w 0x8c42e1856d12a2 0xb9c09a82a90fbe 0x28843c582eb05d2 0x9e663585430f66)) (q (w 0x9e451081f30f15 0x9e6510878b044a 0x3062154c4cb0fb5 0xb6c26787db165a) (w 0x31c465a42db894e 0xb9c237825d052e 0x163a514c35f05d2 0x1f245148a4505b6)))))))) (q (q (q (q (q (q (q (w 0xac402785430f66 0xacc0268051055e 0x28b216dc279145a 0x2cb43ed4a2984f2) (w 0xef41da82c30996 0x2fd42c78591094e 0x150c3d982db1452 0x296c1ff82a885b7)) (q (w 0xed41e587170586 0xbac174895b077a 0xabc028804f009a 0x28843c582b30562) (w 0xb9c5d842a98722 0x1d0c52243ff85d2 0x1f6c69c83ff1453 0x1d5415487c910a6))) (q (q (w 0x23b42d783910b1e 0x144027804d17ee 0x1ecc15982b1055e 0x9e613c87e70a86) (w 0x9e43ef8bff05b5 0xabc028804f009a 0x1e2c11282b30562 0xb9c58a42799442)) (q (w 0x2c9a154c2eb05d2 0xba459242db82ca 0x15b21ffc55f05d6 0xdd455345438b92) (w 0x9e42af85430686 0x28b61bc856c8a87 0x1f342e485430e2e 0x29fe09482488a87)))) (q (q (q (w 0x2c561188aa78b92 0x2c9613c85730f16 0x25f2596c67104f1 0x21843ed497d88ae) (w 0xcdc0b286c3165a 0x1f7c592871706ae 0xba411885c90a86 0x157c2b9878b05d6)) (q (w 0x25f22a1c2790f9a 0xabc028804f009a 0x15cc3c582b30562 0x19c42b287db04f2) (w 0x157c1ff86c304f2 0x1f342a1834f04f2 0x2c96230875492fb 0x13743ed4b2d84f2))) (q (q (w 0x25f43ef8453165a 0xba41a28336965b 0x13743ef4b3985d6 0xd344f944dd92fa) (w 0x137424787b30eaa 0x1aa432f8b390f92 0x157c3e9841f101e 0x2cb42a182790f9a)) (q (w 0x2edc4be87df0b7e 0x137613c85730f16 0x1f9c5cf88370f65 0x150c3e6827916d2) (w 0x13743ed897d0fbe 0x170c1c8891c8b7f 0x1e2c17582e707fa 0x1a1c4be87df0ae6))))) (q (q (q (q (w 0x16fc38b835107fe 0xffe13c87cd0a86 0x1f7c2b9c36f1b29 0x197c59c87c912fa) (w 0x1f4c20f880f0d52 0x157c2a18b2d1116 0x137424887cd04f2 0x9e613c888b07fe)) (q (w 0x56422082770a65 0x12d43b88a45045a 0x155444684a7097a 0xbac17682e70aea) (w 0xabc028804f009a 0x9e43f182b30562 0xb9c25a86a087ff 0x9e43f182ed05d2))) (q (q (w 0x14ce24088f489bb 0x23f43d984790ea9 0x150e5928a210f16 0x11543ef881f0f65) (w 0x150c3e9846908d6 0xefc6ae8a5a8a87 0x2a2420b87710722 0xd0c1ab87170252)) (q (w 0x1ad442788711326 0xbb417385210d66 0xabc028804f009a 0x1e2c3e682b30562) (w 0x1f6c25a85431442 0x15b22dfc2790fc6 0x20de3ef86a186d6 0x16aa2dfc7d30b7e)))) (q (q (q (w 0x56411681a9037e 0x129c25e81c30ee2 0xbb417385211466 0x5663ed82790fc6) (w 0xba40ac83410d61 0x150c510878b05d6 0x1a843ef87cd0ab2 0x319a0acc7db0b7e)) (q (w 0x56447e87b306a6 0x28843c582eb05d2 0x1f7c3e685590a86 0x5663ed85bf0d42) (w 0x1e2c0ac83ff0fcd 0x1a843ef85431442 0x8043aa41598fb6 0xdb43ef81a98e2e))) (q (q (w 0xba4632434186d6 0xffe68a835305d6 0xd040ac85690fbe 0xc341dd84148a87) (w 0x1342a18d1e861b 0xac41578051009e 0x2ffc3d987d30566 0x13c02685690fbe)) (q (w 0xacc15882af00a2 0x34621ddc1590682 0x129c3f385751936 0x1f3429e85ab0ab2) (w 0xe441d782c30a06 0x121418787df082a 0xd0418683bb103e 0xeee13c87e302b2)))))) (q (q (q (q (q (w 0x10541d785050585 0x5641a0830d061e 0x1a943748d190fce 0x1f4c22b841f101e) (w 0x14f613c83bb0aae 0xbac1748353067d 0x155c40786a90cbe 0x1ecc68f8457083e)) (q (w 0x144027804d0a7a 0xeec15982b1055e 0xeee1a08a690fa6 0x1eca29ec89f0fbd) (w 0x119423d854391fa 0x24441d782c28ad3 0xc3c137848b082a 0xeec0ac8341061a))) (q (q (w 0x16fe50887b2882b 0x15942b4c5690ea9 0x155468c86e910e2 0x16fc13c85050fce) (w 0x14f420a8a210f16 0x27941a083bb02b2 0x5660ac8341061a 0x144027804d17fd)) (q (w 0xc3615982b1055e 0x1d5410088870e2d 0xd0641b8a210f16 0x4a405f88251879) (w 0xd5c3d98717013e 0x1f342b28d150686 0x1f9c35a83ed10e2 0x12d45bd852109ba)))) (q (q (q (w 0xd043e982ed05ce 0x56418682790fc6 0xebc3ec85528777 0xc3c094841d0202) (w 0x1f6c0ac84850352 0xd5c19f43af8776 0x93219fc2eb05d2 0xcfc38b84158252)) (q (w 0x34643f383ed0fb2 0x1aa4352865f0dd2 0xba41d7841f088e 0x9e41a087d305da) (w 0xeec3ed8159061a 0x5641ff87b282b3 0x1f3418683410fa6 0x5641b681a882b3))) (q (q (w 0x5661a087d31876 0x20dc0ac88390f15 0x6a62e687de82b3 0x6a422e84750a85) (w 0x2914510878b02b2 0x144027804d08d2 0x6a415982b1055e 0x2964522433f82b2)) (q (w 0x1e2c25e84b50ee2 0x1554510833f111a 0x173c3f387db0aea 0xb9c0ac81a90b7a) (w 0x13c02682eb05da 0xacc15882af00a2 0x1f720acc2790fc6 0x594691433f8512))))) (q (q (q (q (w 0xba42b286c30683 0x204c0ac43af85d6 0xeec2b483ae8777 0x292c1a086868777) (w 0x31221a0c2eb05d2 0x26843e643bb8776 0xeec3e98c3b02b2 0x144027804d17fe)) (q (w 0xeee15982b1055e 0x13468f855f13ad 0xac41578051009e 0xeec3ef836f0566) (w 0x114c26e87da87ff 0x1f7c1b7856f1792 0xdbc4eb83ff0776 0x29121ffc3bb0fbe))) (q (q (w 0x13405883ff00ee 0xac41578051009e 0xeec3ef836f0566 0x13742a38a9480ef) (w 0x2f2422987db096a 0x83444387d31132 0x1dc38b895b11be 0x9e43f182ed05ce)) (q (w 0xeec3ef87370f16 0x15744a787e680ef 0x13468f83bb0fbe 0xac41578051009e) (w 0xb9c3da43ff8566 0x151c13c87e305da 0x14141ff87da8a0b 0x347a1ffc0770f66)))) (q (q (q (w 0x1341ff85058abe 0xac41578051009e 0x13428243ff8566 0xac41578051009e) (w 0x1b942b745058566 0xffc522850508fe 0xabc028804f009a 0x1cdc3c582b30562)) (q (w 0x33c21ffc3bb0fbe 0x1f7c39b878b02d2 0xffc10685050776 0x261c484867c87ff) (w 0xdcc04f889908a6 0x1e2c17582e905ce 0xffc1dd87df0e6e 0x1dc3d987cd069a))) (q (q (w 0x1ad41e9450582b2 0x11fc32887db0fa6 0xa445d829b0906 0xba417384530eaa) (w 0x1f7c13c87e305da 0x1f341a683ff0776 0x1c5c0ac80770f66 0x24e42b543d38a0a)) (q (w 0xeec3ef827907a6 0x1dc3d987cd069a 0xbac17483ff02b2 0x22ec58b871680ef) (w 0x1f2469c82790fc6 0x12d43ed415980ee 0x15242af8a0301ae 0xba417382a904ba))))))) (q (q (q (q (q (q (w 0x9e43f180770f92 0x13721ddcd1f0553 0x121c3ed87d30abe 0x15ac229848f091a) (w 0x224452343d38f9a 0x1f4c26e84b50a8e 0x123c24684870fb6 0xf4c0d4839f08a6)) (q (w 0x1f2413c87e30ac2 0x331446e43ff80ee 0xf4c2a3856f0686 0x252438b44dd87fe) (w 0xf4c1ff84dd10ea 0x1dc3e482790fc6 0x1f8c1cf834087a7 0x15ac0d4835904f2))) (q (q (w 0x1ecc03b87c90ac2 0x189c522434187a6 0x151c61c8aeb15be 0x292c34488450682) (w 0x15ac0d4839f06b2 0x13c02682eb05ce 0xacc15882af00a2 0x9e43f180770f92)) (q (w 0xb9e1e987b30ac2 0x25c42c2807d1171 0x292c3448845109e 0x1dc3e4839f06b2) (w 0x1cdc3c582790fc6 0xd062a383d30f66 0x1f342af82a91451 0x1341a081a91a72)))) (q (q (q (w 0xac41578051009e 0xf4c3d985610566 0xeea154c2e708a6 0xabc028804f009a) (w 0xf4c3d982b30562 0x347a173c2e708a6 0x144027804d02b2 0x1ecc15982b1055e)) (q (w 0xb9c51482a907a6 0xabc028804f009a 0x34e43aa82b30562 0xe7c1ac866282b3) (w 0x1ecc15481590352 0x9e43f1856107a6 0x1f7a0acc0770f92 0x1e2a0d4c159061a))) (q (q (w 0x5643ef81fd09ca 0x1c5a13cc1690eaa 0x5643ef82790402 0xebc3ef42798eaa) (w 0x1f7c0d48c3b02b2 0x2f6413c87d302b2 0xabc028804f009a 0x1dc3e482b30562)) (q (w 0x1132026c1590fbe 0x19fc2fd875508ca 0xba43e68349066e 0x1dc3e482eb05da) (w 0x1340ac87df0aae 0x162409a8a34809b 0xd6c1cf8c56809f 0x13dc0e2852680a3))))) (q (q (q (q (w 0x1e0c53782a280ef 0x79454285c30b96 0xd740658a830ef6 0xa920acc0970e22) (w 0x2e5412441a98622 0xa8e1f08a1a84f3 0x5b2154c0590d71 0x13421342af825e)) (q (w 0xace026865a8563 0x17d2029c04d00a5 0x1342f042e7809a 0xbae026866085d3) (w 0x1772176c04d0c89 0x13415a430d809a 0xd0602684b6856b 0x27aa1d7c04d1145))) (q (q (w 0x13456d43bb809a 0x986026826087a7 0x17ca0e8c04d03a1 0x1342fc43ff809a) (w 0x12de0268a5c884f 0xc8226ec04d1085 0x1342ea4321809a 0x13de02685a089cb)) (q (w 0xe92280c04d0a01 0x1340a643a5809a 0x5361a38326809b 0x99c193c6410565) (w 0xfbe28183ee84cf 0x146a282c14d100d 0x804417453d870e 0x4ac08c85088a87)))) (q (q (q (w 0x48c12445098b9e 0x5ac02f4549845e 0x49402586848ad3 0x336413681df1046) (w 0x20ac3e387a91796 0x119423b847b0f3e 0x284c2b281fd103a 0x9b601887a88097)) (q (w 0x8644ad45a1817e 0x1cac0fe879f0b7f 0xd2440345d58402 0x17562ea85dd8ff2) (w 0x20742ea86c71425 0x178636385648bab 0x1fe40fe88870f3d 0x80439588070692))) (q (q (w 0x17722f0c5e10baa 0x20ac3e3804b18ba 0x1784229847708f6 0x80439585d50d8e) (w 0x175666c885a8097 0x17761d883c10585 0x5ea2f0c3750511 0x4ac0b3417b8502)) (q (w 0x35b41f687d900be 0x17d629689d28be7 0x1eec3ec81150151 0x35ec12481f50036) (w 0x1e3c2e5821903e6 0x9322fcc71b03f6 0x17e43ac44138826 0x93405e856c8bf3)))))) (q (q (q (q (q (w 0x189e2fc85cb017b 0x189c320c0ad0fb1 0x86464345f98bf2 0x191610f8bd28c4f) (w 0x17a072c0e50b35 0x1642095c1190256 0x3e4312465b870e 0x3e61108249048e)) (q (w 0x10e232ec0970cb9 0xa2422844398232 0x13a416083d08cc3 0x3fe07f8d828cc7) (w 0x2102342c2190261 0x1a9607c86370432 0x1ae61a983e11719 0x9e2363c3c10b19))) (q (q (w 0x8043ac47178462 0x8646c647378e36 0x1a9405d856c8eab 0x129400182228177) (w 0x11fc05d886b03ee 0xe3fa86a50ad6 0x8bc05dcc9f1519 0x11fc0aa84a48447)) (q (w 0x189c100871a894b 0x1a9600187590d4a 0x14a23b8c2190491 0x194c4248435058e) (w 0x1e2e4e485a6858f 0xbaa3d9c3bd0b19 0xc8c000839b0756 0x297c211800d0106)))) (q (q (q (w 0x9742168329086a 0x1f52000c35f08de 0x173c548400d809e 0xe6e2e78412809f) (w 0xeae41880e10ff1 0xeaa209cbe3076e 0x104c28d83c9079a 0x39c67389db0f3e)) (q (w 0x28e21d5cc070436 0x132c6c444138772 0x1f5c5fa853c8f6b 0x1e7a3ddc8310b22) (w 0x29ec5f9807d03ea 0x20744fd869d10a2 0x12342438343100e 0x342c3fc89510ada))) (q (q (w 0x129c1c887bb0f0a 0x20c43b4858f0b22 0x21623ddc831043e 0xe7c0468145133e) (w 0xedc28d47c986ba 0x33dc40e47cd8792 0xeac418882f096a 0x44c062882b0826)) (q (w 0x18940ed81830332 0x129c19587610d02 0x301c02180048657 0x1c7e10d871e8d03) (w 0x1a0606386810a35 0x11843e386b31349 0xcac3cb8c890cf2 0xf0c1ae87c9103a))))) (q (q (q (q (w 0x76c41581c30722 0x34bc10d89b10ed2 0x20bc3cf8c470e56 0x39c1d5807d13b6) (w 0x1c7c4d882070332 0x104c4188c070436 0x1a0437187cd0ff2 0xcac16f853c8657)) (q (w 0x1fb43e487f88657 0x1e7c40e87691062 0x55c0ad84e71056 0x1d74002851b00b6) (w 0x37439580c702fe 0x48c07b8d8b0fc2 0x86c661811d0dc6 0x16e1958761180e))) (q (q (w 0x6b40bf82d900f5 0x1400d81a70026 0x301c02480eb018a 0x1d8402d80db1a5a) (w 0x86c47c821b0656 0x16e17a80be8027 0x10b40a3826309b9 0x356c09c85810a9a)) (q (w 0x36e2e681ba80f7 0x50425c8b3b1425 0x3de2ab8461083e 0x84c3e880130e95) (w 0x172c06b41478afe 0xb661408bb0834f 0xbd2195c20d0491 0x15921d5c5b9104a)))) (q (q (q (w 0xf84036441386ca 0x10562e7841480db 0x1012037c06f07f9 0x30a2031c06300ca) (w 0x171c15e85910996 0x137610f871b0e4a 0x22c2037c06f0801 0x241a340c7991476)) (q (w 0x87c2c882bd0712 0x100406883fe8713 0x19b4343897100de 0xe7439646e3873e) (w 0x1c7e66d871a873b 0x1d763868d5515c1 0x1e5e03783ff0801 0x16a23e6c5090831))) (q (q (w 0xf3417147d187d6 0x45c02f42e38586 0x124c0b44117824e 0x1f4e0488ad88927) (w 0x360a3eacc690fe9 0x2af451747db870a 0x1bec3ea8c470f36 0x1f7645587b88fab)) (q (w 0x206a3efc8ef0e95 0x11644f647e3945e 0x84451747e7883e 0x4a41b680be8fdb) (w 0x204e61a879e901f 0x208e1bc85b70ad9 0xac241bc7571009 0x192415940838106))))))))) (q (q (q (q (q (q (q (q (w 0x30f463a81a88563 0x24446d41a980be 0xd8445e42b39306 0xd2c2618b968c93) (w 0x21061a889aa9073 0x1f0a421c45912e9 0x2c7a43ac803173e 0xdd448d488b8b8e)) (q (w 0x162c6c88780911b 0x227e46a8a028b17 0x228e1a283e10f7d 0x172c2dc8c5f0f09) (w 0x13d454b87769157 0x12d446848b18f0a 0x22c4405877b03aa 0x21ec316889908a6))) (q (q (w 0x15d44c086d50dc2 0x16e42e68785074e 0x84c03e878106e6 0x264397809f0ed6) (w 0x22f62e587809177 0x24ca468cd430f05 0xccc12b8c590d2a 0xf841a68aeb0722)) (q (w 0x1dec00385750eee 0x121c3b783731016 0x24242c048d59132 0x236e34a86d5166a) (w 0x12d43b782ff11a9 0x202c44c877b090e 0x21ec45848d586e6 0x123445548b18b2e)))) (q (q (q (w 0x240c3bd88990b9a 0x1d3446a88b10d2a 0x1daa458c5cd0aea 0x22ec3c088b10b7e) (w 0x22c645e877f11a2 0x1c444588b130f09 0x1c443c0884d0f02 0x22ee2b687809163)) (q (w 0x176c2b589630905 0x1dec63b83230cda 0xe7c3bb876f1602 0x22ec1a1837906f6) (w 0x1e0c38887810efe 0x22ea46ac8b10eea 0x1dd4264876f06f6 0x1c4446a87831162))) (q (q (w 0x15ac3c048bb8f02 0x19f41ed8d6c91bb 0x317c35782810f0a 0x1e0c1cf85150eee) (w 0xd6446a82ff08fe 0x1dec46e848d0ede 0x22c43ba87811176 0x22ee3888781145a)) (q (w 0x23563c08a2d0e21 0x2cfc5808ac70ef5 0x1ddc14086af18be 0x2b0439749098ede) (w 0x30bc11882370ed6 0x28fc67e82591616 0x17dc2fd8bab12f6 0xa043b686f50cfe))))) (q (q (q (q (w 0xcf6140877f067a 0x2b7422383f71639 0x32cc1ed85a509de 0x31dc20f86f5958e) (w 0x1e1419e8b010ef6 0xd0c35782811212 0xdec3b7856b08a6 0x163219ec7770ada)) (q (w 0x22ec1c885910b16 0x1abe1188c2e8b17 0x154415982370e5d 0x75455d8431041a) (w 0x19cc42486af0ed6 0xd0c3c2858b0646 0x31dc2b5877708a6 0x1d0c3bd856d06f6))) (q (q (w 0x1d3445d88d5067a 0x22c43ba87110f02 0xf845948ade83ab 0x1dfc63b82ff03aa) (w 0x1dbc19e84830e86 0x15ac1a1837b0eee 0x1dd4388874d0ada 0x23543c088bb1162)) (q (w 0xafc16f866283ab 0x2d744eb433d9b22 0x1dbc36a837b0bb6 0x1dfc25a84c90b02) (w 0x22c43ba839f117a 0x16e43c285750e22 0x10c60ea88d10f02 0x1dec39f8d4d1155)))) (q (q (q (w 0x1c443c085b90862 0x17340ea88bd1162 0x2a8a0eac78103aa 0x15aa218c57709e2) (w 0x752278c9d30a5a 0x17342b5457783f6 0x1daa331c7810b17 0x17342bb86af8eaa)) (q (w 0x1c463a6877f0f02 0x1cbc39fc9db1519 0x2c8c2c348b18ed6 0x212436d854d128e) (w 0x22433985e912e6 0x5a44588b47075a 0x7ec3b5856b0922 0x1ddc28a85cd03aa))) (q (q (w 0x1dbc235836b0eea 0x1dec25a878106ea 0x12922c3c74d0e22 0x198c0fd876b0432) (w 0x75405885870e9a 0x17342b644a58f02 0x129625287810b0f 0x2c42528b4d0f05)) (q (w 0x1f2c44444a583aa 0x2df40ea46638462 0x22c609788b08e23 0x22ee1d0808914c1) (w 0x23460ea81fb0ed5 0x23563978a8512b1 0x12940ea894d0212 0x2426468877503ca)))))) (q (q (q (q (q (w 0x1dd448483a711a9 0x7943888783094a 0x2a1464948d591a2 0x1a2c46a8d79064a) (w 0xa743278651108a 0xbfc1b387110f06 0x11e40ea8029094a 0x7d2192c8d103ca)) (q (w 0x1f40f28089150a 0x71c45c85009213 0x1dec25a89a50a42 0x19443298aef0e86) (w 0x1a2c3468777109e 0x1f448488d50d12 0xd9c38887830eda 0x75401484a505fe))) (q (q (w 0x22e63c088d108f2 0x1404106849b016d 0x269429081c3038e 0x2bbc3a1877b096a) (w 0x17ac42786510ca6 0x1a24345868d0eee 0x1e0c3b688d50d26 0x129417f83670e22)) (q (w 0x1e0423c81d50052 0xe7c57a40b79172 0x71e25287110f06 0x71c6bc89db0e5d) (w 0xbfc1b381f502aa 0x31dc45c81d5094a 0x2344192828d016e 0x2de3a688d10432)))) (q (q (q (w 0x1dac54288b103e5 0x1d3425281d50f92 0x1dd20e3c7110f06 0x1e040e383259a16) (w 0x1e120e3c0b70ede 0x19d42ba820d0262 0x1e043e4823b0ed6 0xd443888783096a)) (q (w 0x71c19284a503aa 0x1dbc3c0874d0eee 0x123446e4131816e 0x1dbc3c081310ef6) (w 0x15dc3a640b7816e 0x2de05b877f0d5e 0x1e142528a2f0eed 0x1e0c05b87810b72))) (q (q (w 0x2d543bd41318e22 0xdbc57d89d7091a 0x22f43bf87110f06 0x12920e3c781016e) (w 0xc9605b87811156 0x1d3412b8479155d 0x1944192847f0876 0x101c3bd868b094e)) (q (w 0xd9c17f8d01129a 0xe9c08481c70ede 0x1e0c25281d50e5e 0x1e1445e877f0e22) (w 0x4c43ba80b70b72 0x14c400c41c78f02 0x1e140988775038e 0x1dfc25281d50b72))))) (q (q (q (q (w 0x4c63c080b7117a 0x7542dc80190f09 0x2dc45e877f094a 0x4c41068ced0f02) (w 0x4c4106819e838f 0x5640ea80b1038e 0x4c410684a503ea 0x1dd42dc87850aea)) (q (w 0x1e0c05b8781038e 0x2dc43bb41318e22 0x16e43c281310ed6 0x7543c081c70eea) (w 0x2dc3888783094a 0x4c61b789d6816f 0xffa05bc3d7016d 0x28dc5ef806f12da))) (q (q (w 0x25fa0acc3df0afa 0x67e0578b4900b2 0x24320e3c5c91799 0x19820eac3bd0b92) (w 0x8346ab4325892a 0xb3c164829c87af 0x126e4b684268593 0x18da252c21f04f1)) (q (w 0x18dc3b5450190d6 0x190420a4577816e 0x2dc10c876a8afb 0x6a442a80be8bd7) (w 0x6a61bb80570062 0x32d2346c5cf10c1 0x17ac0fa469388f6 0x4bc05b876b10e6)))) (q (q (q (w 0x86403c40b78aee 0x17ae2e782488aef 0x164a357c50d0b59 0xe3407f47118b92) (w 0x27c018805a81ff 0xe361d3896080b7 0x1cbe1bb8129017d 0x14a23a6c3f70a41)) (q (w 0x52421a476b8606 0x1dbe1e58d408edb 0x1dd61e585c70b21 0x11423bbc5c311cd) (w 0x1e7c60684a1092a 0xc6443f82e310d2 0x26408e8775170a 0x474442828d0512))) (q (q (w 0xf2c4ac80b30e26 0x71e11b81c70eee 0x264171c0b30e25 0x71e3bb81c7014a) (w 0x2cc3bac9ad0e4d 0x6dc0f0477b83ca 0x8dc13e820300e6 0x239c2e383cb13e2)) (q (w 0x6de0e387770ef6 0x8043c78ad70e35 0x1c6a0e3c23703fa 0x1a943c781fb0346) (w 0x1d640e387f516da 0x6de0db82370afe 0x1c6a0e3c1c70eb1 0x22cc2b643cb9226))))))) (q (q (q (q (q (q (w 0x2db4352878f0796 0x15fc3db81c70fea 0x334443441b7836e 0x1dde15d8c8c838f) (w 0x71e3b785c7038d 0x24023b7c4690ed9 0x71c0db477f839a 0x6de0db88e70eee)) (q (w 0x6da0e3c1fd0ea5 0x22fc4e141b78456 0x8ae36786c50c5a 0x9bc13b84930009) (w 0x9de435843d0882 0x1c4a0dac1b50891 0x62c4ea44938e3e 0xf7c56a418b831a))) (q (q (w 0x1dde1128d56831b 0x9ae128832704d5 0x1cea193c8131039 0x227c16c47818d42) (w 0xa0422a841f04ba 0x1e0e11a80b685b3 0x1e1625384b90b1e 0x32623e4cb9b0e95)) (q (w 0x204e2ba8359073e 0x2a5a42ac5cb11d1 0x15d427a879119be 0x1e742dc85cd0f3e) (w 0x12343ca856d1b2a 0x1e643c4856f14d6 0x21a61a2832290c3 0x213c5f88d8100f5)))) (q (q (q (w 0x1ee1cf8845117e 0x2fdc2c8896f13f9 0x1bc5ef866a90e7 0x1e2442a88608cd7) (w 0x21541468c0c90ab 0x21fe2b088ac90c3 0x14e2096c12d029d 0xd1c12e83230fd2)) (q (w 0x1ea4016885a829f 0x1cc408e8099017e 0xd341f08aeb074e 0x1e7c2ba88610f22) (w 0x13243c782ff096a 0x21fc2e587990b9a 0x15b42dc88550ada 0x643cc402d8f2a))) (q (q (w 0x1c4c2dc879f0b96 0x2da29cc5cd005a 0x14e42b6421b8436 0x218643f856c8fd3) (w 0x224442c8e50e61 0x22ae4ee80b6913f 0x19cc424874f0d82 0x21fc3ce889f127e)) (q (w 0x1e3c1bc87130686 0x1d3a44fc86106d6 0x212421a80b70282 0x27f433987850fae) (w 0xe441d883c10646 0xdac3c7825d113e 0x11ac3ce88610686 0xde4016478590fe))))) (q (q (q (q (w 0x227e350878e90c3 0x2612458c91913f9 0xc6445888b9878e 0x136a43fc79d10fe) (w 0x21444a18731046e 0x9fc3ff87e70d3a 0x504190864f1282 0x21fc3c78643016e)) (q (w 0x1bdc1b3874f0052 0x157c37a43218f3a 0x974239841f0502 0x1e243c78791129e) (w 0x21841a1837b06e6 0x1e5226dc429005a 0x1e742d784db1602 0x76c05b44db8e9e))) (q (q (w 0xc8c425866c8b5f 0x22fc62a821a8deb 0x169c27784470d46 0x157c140852d048e) (w 0x107c2b5874f0f22 0x1e54686878908b2 0x14b60d385b51602 0x1c4c5df83210be5)) (q (w 0x34343c4852d09b6 0xc862da8b010f2a 0x16e4190824f0f31 0x136e1408790849f) (w 0x93c35a86510da6 0x14b65a983210f32 0x195a195c5b90655 0x24c41c880b70ec2)))) (q (q (q (w 0x1cc43f0832b0b12 0x1aec34784b5071a 0x11e417f8795104a 0x1acc42783210f32) (w 0xcae2dc83430a5a 0x8d405b814102ed 0x27f22f9c02911da 0xed41e385a70a1a)) (q (w 0x1e3c195879d0be6 0x1844328829d04ba 0xd0c2dc86bd0d6a 0xc843cc847905fe) (w 0xcae29687950052 0x1e421dac4b51349 0x1ad4195865115de 0xbfc1a18029049e))) (q (q (w 0x93e3a783210f32 0x3332195c5b90b4d 0xc84214828d0b72 0x8f41c985908a5b) (w 0x22ec3ce8731150a 0x92a11ec0b70992 0x1482119c2330fc2 0x92e25a838d13ee)) (q (w 0x8d42c88bf71a09 0x8cc398824b0f3a 0x143c286823d0f1e 0x72c05b832b09de) (w 0x11ac296874f0052 0x1e6417f83430b72 0x8ce12781c30642 0xe9c55884db16a5)))))) (q (q (q (q (q (w 0x2dc271879d0212 0x1e54127874f0396 0x8ce19087990466 0x2dc11987230e61) (w 0x1e64127874f0396 0x2942119c5b90642 0x35b40808d830582 0xc84195823d8b72)) (q (w 0x16e411b88728497 0x92c5358a74849f 0xea425b42338466 0x344c433808b00fe) (w 0x211445f8cd30646 0x6145c7424b84ba 0x59c4ab862500ae 0x5a4441840d07da))) (q (q (w 0x1d3c01489410502 0x1e14125864f0b72 0xd0c1b5878f0f2a 0x1e4437b83210f32) (w 0x2c411983750f12 0x1cc20b3c5b90b52 0x1632195cb47043a 0x2114195879d13fe)) (q (w 0xfac6598a6d0cf6 0x35b41ed840d0812 0x1e243c881670e86 0x8cc1b583750f1e) (w 0x1aca0b3cb0f0b72 0x101c5428d7f1262 0x8ce17f84b5041a 0xcae1c883a11109)))) (q (q (q (w 0x1b0405b823511c1 0xcac19186731092 0x1e7416c83ab0e9e 0x1e44264825d05fe) (w 0x21841a1837b0f12 0xc843cc8795005a 0x1c4c589878f0b72 0xf6c162423582ce)) (q (w 0x32ca162c2ff1312 0xa040b285db153e 0x8dc1e842d98abe 0xaec16089e9165e) (w 0x2c2c32f8cb2871b 0x111c0d784ad0d52 0xbfc27785110a4a 0x25ec2d3855f0502))) (q (q (w 0x1bdc16c864d0d62 0x1e640e582810f0e 0x2afc1c08082835f 0x16a439883db1b06) (w 0x169c2888059049e 0x96412f838d035e 0x138c19580b7058a 0x1d3c589878f0dee)) (q (w 0xd0c1908799088a 0x1e24140856d06f2 0x1d0c3c8855f1a9a 0x16e40b38713046a) (w 0xe7c368867c80b3 0xbfc1a180590f3a 0xc843cc856d06f2 0x1e241408b130f1e))))) (q (q (q (q (w 0x1d0c3c8855f1a9a 0x16e40b38713046a 0x1e241bd885480b3 0x22c03f84b68107) (w 0x22e247892a80ff 0x15d454384b50f32 0x1c4c1ba80590f3e 0x1e441b7878f0106)) (q (w 0x1e62041c8550f12 0x15ac535848f1556 0xdbc3c7879106ea 0x20c45688550f12) (w 0x20e2b080590f3e 0x22b45bf88651735 0x1584496856b0f32 0x1e441ba80590f3e))) (q (q (w 0x123442a836f0f1e 0x20e3c480830f2a 0x11420b3c39f0b01 0x14e20d7c5130942) (w 0x1c8c0db42359016 0x16400c879e849f 0x9741958ade84b3 0x1d0c42687950f1e)) (q (w 0x1e440b7834d07c2 0xbfc146879d115a 0x1e7c12c87130106 0x1e3a12fc56100b2) (w 0x1d0c42687950992 0x97c12c87130106 0x7e42648794858b 0xb1411a83730f1e)))) (q (q (q (w 0x1c4c28a8083051a 0x303412f805904b2 0x20c14680590f3e 0x173451642358a2a) (w 0x117c27a8ab484b3 0xb1650f80b684bf 0x20a16cc78d016d 0x1643cf879104be)) (q (w 0x97e11a85cd113e 0xa7417b8b650831 0x1cc433d864f0246 0x8ec12e824b0722) (w 0x1e44170878f029e 0xa43f4834306d6 0x1e143898575096a 0x11e437b879510c2))) (q (q (w 0x1e7c11a85cd0e9e 0x97c3a1808300b2 0x1e620a7c2350b9a 0x2cfa11ac14f125a) (w 0x1e3c11dc281158e 0x218401683730f22 0x156c11a87950106 0x258a016c0590f3e)) (q (w 0x8d43ca867f0bf6 0x1e7c1f08b270106 0x1c4c041836700b2 0x6ea02cc791005a) (w 0x6ee05b81db0b96 0x28120edc14f0f32 0xa420f845909b6 0xb438983610e9e)))))))) (q (q (q (q (q (q (q (w 0x20c11a879504ba 0xb40a081da805b 0x227c3a782350f2a 0x53c3cc85cb00b2) (w 0xb60a78799034e 0x1665ef806f05cd 0xb43cd83570f21 0xed4452826a8107)) (q (w 0xa6c034800900ce 0xebc32382870b46 0x2932033c2ff05da 0x2a143f240698746) (w 0x1cc44d284bd016e 0x19c1d783a500da 0x11d42aa87870dee 0x149a0a7c02d0f36))) (q (q (w 0x155427c859d0362 0x145c6c041b18aea 0x6c40a781db872a 0x213c32a868f0ca6) (w 0x1b1436686cb10f6 0x11d417f84130d86 0xfcc3cd879d0aaa 0x53e2cb802d0a2a)) (q (w 0x213c361887b03b5 0x76e366868f0d8a 0xebc1dd806d0f21 0x6c2036c7870dee) (w 0x16040368bdf07ee 0x213c361887b0aea 0x194c366868f0d8a 0x1e742b281db0d96)))) (q (q (q (w 0x1b6016879b0aaa 0x23d43c78b7f0f21 0x129c25a87950902 0x15542b2887100da) (w 0x1e243ce802d0f36 0xe7c034896d029e 0x1b0c43d857f0aea 0x1b3434786c5109e)) (q (w 0x1e6c2aa835b0aca 0xf8c19d4069805a 0xf8c078840480db 0x6c623a8412829f) (w 0x11d40d8898d1349 0x155460488cc846b 0x97e25e85228497 0x9ae52083c50e71))) (q (q (w 0x9ae13583c11a61 0x13b214ec2150ce9 0x1f9405b4321868a 0x1edc1cf87c48657) (w 0xe06449898286af 0xb0a1c6c66f0cf5 0xe4e179831905be 0x225a0a9c153016d)) (q (w 0x15d408483e106a2 0xeae1878b9c874b 0x15d41f0834513dd 0xf8e2fc87f28777) (w 0x2e21f5c1df0a7d 0xddc28483ab070a 0xecc13543ed861e 0x103637d81f084d7))))) (q (q (q (q (w 0xe2640b85c70711 0x191c01382c905d9 0x28fa013c2870bfa 0x112421281c914f2) (w 0x13d417f830505fa 0x176c63682c988c2 0xe3419d442588c2 0x3942b2438d800e)) (q (w 0x14a40d9852081cb 0x11161de85948367 0x1a1a223c2151261 0x136405b444985b6) (w 0x11d646b80b688b3 0x123e0ae84810bcd 0xaf226cc4110e35 0x16442ee84cb0b8a))) (q (q (w 0x121428444cb8b8a 0x87c2654485861e 0x16444f485dc8997 0x2124360870e89b7) (w 0xc8c3eb8673016e 0x132c39283910bba 0x1c5412e83430b82 0x36541b5871b06ea)) (q (w 0x1c345a28ad889c7 0x164438982370292 0x132c392871b123a 0x1c741ba87150b82) (w 0x22ac2718d9506d6 0x136a271c5c109c6 0x17042718721043e 0x13b6350871a89c7)))) (q (q (q (w 0x1daa271c4e30ee9 0x138c3894509839a 0x276434b8cb489c7 0x32a40b4451388d2) (w 0x1c8439280b702c6 0x10e4124452d8e1e 0x22240fa801b0a5a 0x138c265823109b6)) (q (w 0x18142ee44398b92 0x10e4395858f0b22 0x89627182250b92 0x1b2221cc21f1aad) (w 0x1d5438944db8972 0x14b60e58ace89c7 0x2e3c0e0813302d9 0x9c29441338b4e))) (q (q (w 0x9e17f897b039e 0x5b648e8bf507a1 0x1e3a0e7c8c9016d 0x2b9c61845398d4a) (w 0x170610f82048b47 0x1516187848b0a89 0x1342027c04f016d 0x9bc18c8441110e)) (q (w 0x1e3c1168c868b8b 0x20c38945c58b8a 0x17764df80048107 0xe022f3c34f135d) (w 0x2da1c0c3a107c2 0x7ec3b1417f82fe 0x17ee6af88008be7 0x5341bc893b0f81)))))) (q (q (q (q (q (w 0x2442fd88011306 0x20020a6c3ad0426 0x209c0a68725168e 0x20044c18a2c829b) (w 0x5345b985f30e4a 0x964413414d904e 0x20a4275854e8bf7 0x200405b833d068a)) (q (w 0x209c18e80cb1012 0x1d8c0a284290bf6 0x84c51788008bfb 0x209c2fe8b7316b6) (w 0x2c345ad45fd8bf6 0x35b4415460596e6 0x200465983db07c2 0x59436d86050e86))) (q (q (w 0x353433685e90f82 0x209c2fe8817029a 0x97437a414d8bf6 0x17ee1408345073e) (w 0x2da132c265016d 0x8043b145fd92be 0x181410487248c0b 0x19361cf866e8413)) (q (w 0x1d8c4e689971001 0x22fc60a800c8c9f 0x2dc1168a64801b 0x1b1400684eb045b) (w 0x1d8c4e6864f073e 0x213c40b835b0e4a 0x1c94313864f0d8a 0x2ccc509464f9052)))) (q (q (q (w 0x195e3b18627102e 0x1c9233ac1290ee1 0x16f433a46978c4e 0x9f4039865c8ceb) (w 0x1ea410687450722 0x31544668447001a 0x19d4415822d09d6 0x1d8c34b8817139a)) (q (w 0x1b1442788bf1052 0x26e4392864f0cae 0x8263f986050412 0x229a110c221016d) (w 0x89c05b46058432 0x7660ec80b6844f 0x2da0adc15b016d 0x54405b415782ae))) (q (q (w 0x133626680b682a3 0x5820d6c1ad016d 0x139c05b4161830e 0x12602480b689cf) (w 0x6120d5c1ab016d 0x61c0f04185830e 0x57e0c3815e83c3 0x2da0b1c18702c5)) (q (w 0x61c2744047808e 0x134e26980b689d3 0x2da0c1c183016d 0x66405b41d383a6) (w 0x65e0cb80b68333 0x2da022c045016d 0x24dc05b464f91ee 0x19764ca80b68caf))))) (q (q (q (q (w 0x2da33ac8f9016d 0x1aac05b4697924e 0x189631280b68d47 0x2da354ca59016d) (w 0x247c05b46ab937a 0x1b464dd80b68d93 0x2872369cc07016d 0x190c05b46f5830e)) (q (w 0x1bee6a880b68c87 0x2da021c043016d 0x2eb405b47399316 0x1dae3eb80b68ec3) (w 0x2da3b8cb37016d 0x61c41d47758f9e 0x1e3651180b68f0b 0x2da3e7c809016d))) (q (q (w 0x61c15447238e46 0x3e607c80b68553 0x2da3ebc90b016d 0x2eec05b47e194ca) (w 0x36e06d80b68fcb 0x2da3f3cc79016d 0x4c05b47e991b2 0xc9e0c383268027)) (q (w 0xcf20dbc187036d 0x61c6a4433d830e 0x134626880b68fff 0x2da0c3c187033d) (w 0x78c05b419f9ade 0x17162e280b683c7 0x5b205bc37d016d 0xc741188591070e)))) (q (q (q (w 0x8c4353437d8196 0x20a45b9837d0e8a 0xdf618e8209104e 0x12353c221114d) (w 0x544002415782ae 0x20962e187c49013 0x1ca241dc86d14f5 0x157c2fd484b969a)) (q (w 0x8f611e85a68bf7 0x21342fc8c4313c1 0x1f1c0a281fb0e56 0x7ec39540d781ae) (w 0x207406b854110ab 0x338427840d78ed2 0x2a7417a85f489e3 0x13c62d384f10a16))) (q (q (w 0x13c206bcb0101ae 0x1f8c40e44f18b6a 0x2b43ec80bc8a83 0x1f6420a40bd8b96) (w 0x17d6261854e8b6b 0x190a3f1c6a70059 0x7ec01646438f0a 0x24b43b4864310c3)) (q (w 0x2f4278872b1062 0x219e10682468c87 0x7ec01685cb0ea9 0x24ac3c285fe90db) (w 0x2d343e245ff8d4e 0x156c11d871c90e7 0x214c045871509ba 0x145405e886d0e52))))))) (q (q (q (w 0x2d3211dc7670c86 0x8ee11d84dd817a 0x190e11d892d1035 0x8dc61189070b1d) (w 0x24b428a838890a7 0x206a11dc23b0c86 0xe262e58b0109ba 0xb226ec4dd0ecd)) (q (w 0x1ca43a481fb0a92 0x1a9a321c5cb017a 0x7ec436c02d0f0a 0x10a405e8643044a) (w 0x190e11d838909ba 0x10a40fd85ff0059 0xf8c1c480bd1096 0x190c28a823b06d6))) (w 0x8ee2e5856d09ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,59157542131308132142980326755477463046),(1,1153038064987078740),(3,974901),(6,567654130025350800405636476327076513382485),(9,139648513851436),(12,810717759499149337),(14,76473450452709699896279142),(19,18481798227694326552456368328659710141129787159352632529895441),(21,49186790657690541945617042262533996548),(22,16711581748),(25,9187509990133503410328),(28,742796666782169733297973993489),(33,8154384204825298509868),(34,86321394720812),(35,86321126219820),(36,112710479093804),(37,1693493106324742185),(38,980563363679048020811007410236),(39,1085467026736807980),(40,37783396506504936565678100),(41,1823983139865886726),(44,4371466068857265312362171464153744434354438150),(45,65289853477488418285101201),(46,2072757),(47,11678236816),(48,12396865092260781981768),(49,12986944728738331500557),(51,1240302367561854982677797937566896793278957961113087802116304250585094),(52,29910206080699436789406856225462329396),(53,13577312604388730216457),(54,12618104424505583263775),(55,12986944728738600517649),(56,304565894498710824090293936196),(59,111225344837137533896089645),(60,2097340),(61,4649875533023782958030280638858654600973721606),(63,250093812170479058620862603270),(65,98966247776308),(69,16712081609),(73,8458014897930269614547881758629894),(89,16644472857),(90,1062977070777966805),(91,140754468773932),(92,9445732883617782431840),(93,125906699329693),(94,16712081561),(100,119857371897885),(104,106389051217824414605484053),(107,77380440019321762356142133),(109,136901009604652),(111,8855464092652247294036),(112,995364245246484533),(114,314473646680628387088066920536),(121,14093884496544901898271),(123,36574175471429483755839529),(124,17181351980),(126,1786026),(127,14966546529),(131,1860043276859138121),(139,95668317397088),(140,10805829728),(143,88521223381088),(145,10805813344),(147,88520954880096),(148,10805780576),(149,11678261344),(150,88253503491433621335875588),(152,136903493492838),(153,140754602360935),(155,14020088508101597700156),(156,13134568226422339739683),(158,119989614136321549866778630),(161,13872496543863264682057),(163,1143983582973763637),(166,72541194421057839245467677),(167,106389051190802268360794143),(168,99516876611628),(169,125905155678252),(170,125906699329699),(171,99516876603436),(172,4259921471595861698996825273899758549804974086),(173,125905155432492),(175,810738653508698157),(176,125356406513709),(177,1026911435622481965),(178,3383639),(179,14020088513050138386517),(180,1335398),(181,1433702),(182,633901772715940608668259811425),(183,60452932380617276169920564),(189,6652887872659006132042704515047441),(191,11745452076),(192,314474553079800153035560886345),(193,15771983916),(194,1053937981793255469),(195,128653733330989),(197,107598862521694125310746669),(198,14093884494345342296155),(199,111225344864159680141041701),(203,97318256025644),(204,97318255829036),(205,172884213875453066931224709382847091515398),(206,13134568225872584187940),(207,8117526762517664342060),(208,1540121),(209,140750106108057),(210,139100368904345),(211,16712081510),(212,3813890246367848004380812764932646320359530581),(213,8707709976289286914092),(214,8707709976288884260908),(215,9372026983662719909990),(216,13872496543863264780361),(217,13577312604388730732591),(218,108203214755541699262930991),(219,139098757693485),(221,16712081452),(222,1400935),(223,131957435752551),(227,109959283540021),(228,2576128492272046993798200480104454),(231,1031444174589952044),(232,14811038588914364519153670),(233,11879702572),(234,16980287584),(236,11879456812),(237,933445177628166997062571483224),(238,1860053724232958002),(240,1080961229026099245),(241,103364898824236),(244,4686035998007665950745),(245,37782916796574631043964965),(246,2535600816101957646817432355643445),(252,628948804444712786571788755046),(260,1080980470949159024),(269,1548332),(272,12685058092),(273,15369412765),(274,139098422247448),(275,12684861484),(276,139100904849436),(277,933439434455683986144513785876),(278,12147957804),(281,31405546981424978632640549880127103001),(282,36574359983910066019967024),(284,2576175541247943418765349703090221),(285,16712081532),(286,9445881520549574533217),(288,125907571876002),(293,314474553374925539116661047341),(295,140754468184148),(297,13208400242012188368963),(300,16711360608),(303,111225787599531549472981037),(304,262473817026188621641226010630),(306,1062949029674246188),(307,262470492258837264976979705860),(308,11953940561512800755716),(309,8634071608333704101916),(310,110511187370086),(312,990909029500002437),(314,1053968221517553861),(315,9150666054228248273077),(316,140753663131801),(317,1026932878649893001),(318,11812446361),(321,179226167279687),(322,179227241021511),(323,179227241136199),(324,1638599),(325,1630311),(327,7140254967139149950700523096711237),(328,9298154428528259072029),(330,38388007003775090223915053),(334,37782916756040582445637657),(337,115457101795693092269727831),(339,109959283810407),(340,131953274904621),(341,13134568225872584286281),(343,11678294119),(344,56826890406612503721458866793990389826),(345,240186664894157129163659837469),(346,1824016129241743426),(347,309521886523486867637536563285),(348,8892384613399527071949),(350,17181941996),(351,16980582636),(353,15705260236),(354,140754468208684),(355,4739062180264293245549874890880678384057319428),(356,487305453318821104032229343060777035440134),(358,13134550210374026240036),(360,7221280614359363798183568682098724),(363,131953475919984),(364,1062975419295244332),(365,15237474527328661594185),(366,1153060608398893261),(368,17047126135),(369,136351522684980),(370,37726371512884956802973384372658518878577282498566),(371,1765436344710070278),(372,1841997538375368710),(373,1837526928123854914),(374,1769972933713297474),(375,37783433354950490037329988),(376,12544240880419003080729),(377,8449599696438547783828),(378,11678261401),(384,106389051217826615373930513),(387,12396644407632368042000),(388,12396716465226405969936),(390,1806001730732261442),(391,132505178546272),(392,114912455172192),(394,8854977648914158043160),(395,931038508405172700696701239332),(397,314474553079782138634568048681),(400,871566613664255525531121541205),(402,9150666055327692685414),(403,881490083616200359740898598957),(404,12544330961208448983060),(405,140750106107948),(412,742798178566701107933872422941),(414,626472924366137522419409887277),(415,1148550411500191846),(416,7971868421699069449160649796501540),(427,9298113886228289658952),(436,119311307448416),(437,136903762026592),(438,119311307055200),(442,136903761928288),(443,119310501748832),(444,136903761535072),(446,8855252375090376745045),(447,977397680794959969),(448,314466089676631061455127707677),(449,15237560095721850101786),(454,28413151358217949832314933),(455,113945870653127117714595881),(457,71637488919836350890975380),(459,106390158035981287140491293),(461,1085486821235097696),(462,99511439786012),(466,38388006895679900322340889),(469,9445818454209255907424),(471,262470491963644309505084358662),(472,139103053766752),(473,121510732996704),(474,911161652015335430038917554224),(477,38388006954232194848694342),(478,139103053717600),(479,121510330343520),(480,139103053652064),(481,121509793472608),(482,139103053258848),(485,116558433779765),(487,16175063217),(488,8154442781860312612961),(489,519972560441794387891505622361117085007878),(490,9298154428527721807969),(491,843837),(492,111225861386506195044180016),(497,136903425654868),(499,2576128491667288936085706539925510),(500,129205234024604),(501,8892402629997261095057),(502,633898146455022131186940821600),(503,77380144844453266335596646),(504,139652943790238),(505,9482770506747171700833),(508,7727912532637671866965966688362585),(511,13903864545800483934175238),(515,309519165960682791220285775897),(516,122610379333728),(517,122610379268192),(518,846776246755147929),(519,141302076940384),(520,83571004612693),(521,13872496543862660800585),(522,132502963560544),(523,9445732885817342558304),(524,9445732885816805687392),(525,10805780625),(526,9445723876418527690848),(530,68623971440603950927022911820937895942),(531,283752067305177094),(536,309519165960727844261875646512),(540,2072679),(546,1139540462392541280),(547,126035128849273408454991901),(548,13023865238483515400265),(549,13208400238713586335751),(551,16040927334),(552,130857454583910),(556,132507057823788),(561,136346489118793),(570,139100368953388),(574,132506789388390),(575,136904835899494),(576,128108474212454),(577,136905372803174),(578,1085478021920243808),(579,136904835670118),(583,1031434827734229094),(584,1080992018976014439),(585,684593326338572312),(589,4259921471595942880630232724735420225040809990),(591,124826092376219787239112746),(594,140754468872345),(596,13134590746069945851940),(601,1711436585058664493),(603,30529029805961730265759748),(610,2150143414885924223422826126000132),(612,4612194980717128228937),(613,16980516960),(614,132507057872940),(616,8744788135111842758700),(617,139104127639596),(620,954846692007157784),(621,111225344837136434384445481),(623,9150670558376892497964),(625,1153054005958967320),(626,277330608654923735874344075280),(627,139104127393836),(628,8855504637150434525229),(629,1080989263283986477),(630,9445854445615832530968),(632,17114800369),(635,519972560543223766163619605086582148825094),(639,14462751817976563679278),(640,1876149),(641,132507192090726),(642,102768066180737060590657556),(643,140203907735654),(644,111225344855152481691607057),(646,140203773485158),(647,140203772993638),(648,1080995317913337959),(649,299617156988159729041108475940),(651,63477776521382655778766344296101273688),(653,1144042962843959422),(655,309521885859327508242703425577),(662,111225344864159682825396265),(664,14295670941),(665,1062975420436652134),(668,140751716122676),(670,1144042963045286014),(672,628949710695774612193207296060),(673,1144050653250002969),(674,77380144848955214816215136),(676,140749636345952),(677,38388006873162453619277844),(679,37782916756040582982565917),(681,77380144830936419401334960),(691,9482747978851349479526),(692,10604380262),(697,139104932765897),(699,2097333),(702,16174489696),(705,2576175538829722858174211265241129),(707,16711876704),(709,16712007776),(716,38387859348749459978264639),(720,7969898751338826858598),(721,140203907317913),(727,16174686252),(728,103366241001621),(730,132501755600992),(731,141304358969440),(734,17249067104),(735,14295670937),(736,2072730),(738,69218419502729608657535020),(740,17249050720),(742,17249017952),(743,17248952416),(744,107598567364772951415496749),(745,4686035993059863732253),(746,125906229338214),(747,14499438098204019703812),(748,14647012050793696116740),(749,3383655),(750,8855031699258391109685),(751,8032705742153564118512365650313222),(752,136903761911904),(753,1878049428829929492),(754,2535568626940742411780187117355028),(755,66526963769397),(756,3449173),(757,132503768924256),(758,1589835545956778071),(759,3252489),(761,131948911960089),(762,309515538445300130192728293405),(763,3481929),(764,136905372631124),(765,37782732347153240394735689),(766,12148047916),(768,14020088513050473963580),(769,3547421),(770,181),(772,3252517),(774,3449129),(775,2535600817613114921330769142325289),(776,3547433),(777,3186987),(778,3219755),(781,12080586871),(782,3416365),(784,309521886043610277204814233612),(785,3547437),(786,11879563308),(787,15369412761),(788,93394131737694472273100836),(789,111225344864161882049978409),(790,3547445),(793,3350845),(795,1482916),(796,1026906480504512540),(797,314474552489441284032781615133),(798,628948804444712786571789123686),(799,14499591243684718878724),(800,16174686361),(802,140754468872427),(804,2535603288354557656338160249184281),(806,15385147560759407583300),(807,12617900076),(808,3449161),(809,3481969),(810,3514697),(811,1139547610761887788),(812,519972560624373217060128007931353023217730),(813,140754468692156),(814,66497856761725583470239788),(815,3514711),(816,130857454600294),(817,1153060608466002101),(820,3318097),(821,19184980752107063317480451345890478286796806539945834707140614),(823,1878051628054650948),(824,1693419987928932440),(826,15772123180),(828,1878051628054650900),(830,292183169190877665041144479814),(832,9334899276990542282804),(833,13134617770966043172905),(834,17114800309),(838,16174776416),(839,3514721),(840,107598567396306946577735716),(841,13872496543861385535529),(843,11812470828),(844,125352446558261),(845,14020097521898995753005),(848,140754200207456),(849,10738671660),(850,140751716917332),(851,1482796),(852,15369412652),(853,10537173036),(854,13134563722822712401961),(855,140203504943206),(859,37178933551661625973080100),(860,4686017986908497043529),(863,309521886523486862689130184764),(864,107598567364772951415431209),(867,1153060608667132000),(868,15369281580),(872,12617801772),(873,10940031020),(875,948297736983371661381382873161),(876,309521886523486864888958779480),(881,560806111840767217979257410406675820773382),(882,1044961022195703989),(886,7821991513131512725544),(890,16040419373),(893,8707921652067970678828),(896,10805780582),(898,15385147555811403472916),(904,1139540462862303328),(907,1153060609002479769),(908,17181409329),(911,815235101075144728),(913,17181155372),(919,905307647674220640),(923,116558434082900),(924,843820),(927,12148031645),(929,140754200338534),(934,911158025127214137756913229917),(938,17181843637),(939,14020088508101597437981),(942,7858997604460198592536),(944,16979796012),(949,140754468823084),(950,107598382910851808959569965),(951,881449882146684703208727027757),(952,16980516908),(953,1121524407165583400),(954,12147064872),(955,16980025447),(956,13872496543862459375689),(957,16644243509),(958,1031441426146426982),(959,111225344855152483302219793),(960,9445854447814855786524),(961,16980090924),(962,139103523217453),(965,108208306736957833572311138),(966,846776246016712748),(969,812122821726034709945124069384),(971,58487999441028388546135400738057289734),(978,1482900),(980,10268835942),(985,1153060608667197536),(986,1153060609002922141),(989,77380624522832528223993881),(991,1022608594833284245516976848983),(996,103372529225655112912511004),(997,9445872504553489268901),(998,633898146455035652434874384480),(999,17181122604),(1000,140754602909792),(1001,2292162375397847256624197068423197),(1002,5030438720525253030367397220720727),(1003,1062975420436095020),(1004,16174686366),(1005,122610378850401),(1006,977365239832690760),(1007,76775644883490027472691228),(1008,103366240968748),(1009,16710533164),(1010,8117414157133615890476),(1011,1139531665762648108),(1012,8117414157133615931436),(1014,38388006895679902000259117),(1016,139104932667494),(1021,465527381835863706676182528848321086357510),(1023,1080994217999425581),(1028,99516876357676),(1029,136904567357542),(1030,76775645027645354099114086),(1031,959350843202666592),(1032,89464347903039054343864345),(1033,38388006913699798068043821),(1034,1139543212245418086),(1039,1153058408100339814),(1040,1085497267937640550),(1041,140204443902048),(1042,1157562006854664264),(1049,106389641527145573267013661),(1050,945858732204607298538649927732),(1051,114857250531363011189645341),(1052,2535603288354631497357650615836697),(1053,314466089824205014043394777108),(1054,3449141),(1055,131956697014375),(1056,38388006895679899852578841),(1057,314474552710833743613588316205),(1058,3416405),(1059,7969898751339095335045),(1060,3481957),(1061,10201563160),(1062,140754200207513),(1063,3416445),(1064,3514709),(1065,1153060603364769892),(1066,1143997876691968041),(1067,106393699936947527475265565),(1068,129359674893746038485884964),(1069,1081446),(1070,1711437685778513980),(1071,37783433282890696774615060),(1072,136901277589529),(1073,9335169524312118607992),(1074,3449175),(1075,17181311037),(1076,12544222869869724082244),(1077,15369412773),(1078,139104932888628),(1079,1711436583985127484),(1080,3449209),(1081,109961364340808),(1082,74960780085759623610294369),(1083,1896080320617971799),(1084,1724943534777892951),(1085,3383679),(1086,16980025492),(1088,15369470133),(1091,125908377051289),(1092,16980025508),(1093,9335169526510067875960),(1094,1153058407294222432),(1095,314473646385435442063478226985),(1096,1661896990164615260),(1098,3121505),(1100,136904768659609),(1101,16643973223),(1102,1153060607123488925),(1104,1745077),(1105,1022608594833284245517178167381),(1106,106390084249003342833516576),(1108,2576168112700718175857000131002448),(1111,3449189),(1113,977391630326628436),(1114,1080932637360889896),(1115,1697907642959831060),(1116,139104395894989),(1119,3416421),(1120,38387564200851426981093421),(1121,34155881083305464107999273),(1122,13134568224770857787428),(1123,2924885),(1125,309521886043803961129003819081),(1126,14020097521898190503981),(1127,1873563973359304792),(1129,1117002665797935145),(1133,560821234162112494129077383657404225724457),(1135,136902687793254),(1137,3137917),(1141,14093884496543493054526),(1143,72542928577138602074185756),(1144,9335169526511678734456),(1145,111225861386506744800010320),(1149,1711436584052031539),(1150,1031441426146566246),(1151,1711437685778645052),(1153,107599010140683813456879657),(1154,131403519107230),(1159,702628068296663068),(1160,1085496718383685828),(1162,1085496718383431782),(1163,1153060609002873052),(1165,1153058408301666406),(1166,140754468700341),(1168,38387453524891685003911241),(1169,1697925787183579196),(1170,309521886523486867637536489532),(1172,2292174757820739162940198795452420),(1173,16712081640),(1174,16712081637),(1175,132506990714982),(1176,126035128849273409461657641),(1178,812122821504678280811744927752),(1182,102762421346446116274118676),(1186,102762421346442267177951261),(1189,314474553079750604642761220121),(1192,16980582632),(1193,299617156803705809000379121700),(1194,140754200109209),(1197,117110606307481),(1198,13208440776058035019846),(1202,309519165960714326864380264496),(1203,103372455308089274569334869),(1204,15532644956004581916740),(1205,37783433354950490037329940),(1206,7748752016770491319457928920629279),(1208,12544348973408136634388),(1210,38388006927212796845662253),(1211,309517654655852345188011106340),(1212,188024407916551),(1213,812120101421584147896101838865),(1216,14020097521897922068509),(1217,12544222867120810532893),(1222,3088753),(1223,309521886043754414385807261756),(1224,113643491687327865349251097),(1225,13872496541113680330839),(1227,1693419987324903511),(1228,140753662902425),(1229,309520676712101926535529283644),(1230,38388006967746290587639849),(1233,136905372434608),(1234,111225344855152483302449200),(1235,1697925786243924028),(1236,32644797613784468392681497),(1238,10201538613),(1239,8120877109),(1241,8560284664479895593158),(1242,900786453511741480),(1243,131949516423221),(1248,141303955308640),(1250,3763460089245669244944),(1251,13909331477518141128740),(1253,33615953909756450349054972688480033772165342150662),(1255,13208400243661858463845),(1256,13208440778807485194341),(1259,136903694819430),(1263,111225344855152483302187025),(1265,136904767930408),(1266,15705219276),(1267,14093884496544566927422),(1268,1153060608600219836),(1274,1531277205324406809),(1275,3023201),(1276,38387564200851425169113133),(1278,1053962173263806516),(1279,9335119980317432512564),(1280,12581165904211053658148),(1283,9335119975907707912220),(1284,12433402761948549922820),(1285,17181941920),(1286,7969952795634336735377),(1287,7822266263499068080277),(1289,13872496543862459400233),(1290,1139539913710731452),(1291,2576168112700828914875934930616368),(1292,7379400247656378327068),(1293,14093884496544566927454),(1298,128657491853352),(1299,72846488526430023615545476),(1301,15237582615369187237914),(1302,140754199715936),(1303,4686035998007800537148),(1304,14647165196274395291652),(1309,9335119953372283437108),(1310,1053962173800874068),(1313,1860043276859138118),(1316,1531274456747122755),(1319,14020088513050473832525),(1321,103915995889692),(1322,13577600837514064396392),(1323,17282053283486592335049342572130762760),(1327,13134568228071808999492),(1329,9335169524312118567032),(1331,846776245680439336),(1336,108203214796077944535564329),(1337,106390084249006641569308697),(1338,17114800360),(1339,12618144968447705677911),(1342,111225861386506744732852297),(1343,140750106075232),(1344,2190750330402161762012256058769428),(1345,125906228445212),(1346,103907338846236),(1349,309521886228275893918706802729),(1350,12147990676),(1351,107599010100150317097525289),(1353,14056927951404959334480),(1354,309521886228302930912586891324),(1355,14093884496544365551703),(1356,309521886228262385869476298788),(1357,309521885896220999688657412137),(1360,4685981958111477964840),(1362,314474553079809162984064254000),(1363,139100838633568),(1364,16712081624),(1365,38387564200851428122222677),(1366,14631125150),(1369,140204713124056),(1371,139104396026044),(1372,38388006895679900456755229),(1373,42540427780243922374790714694505504809),(1375,292182262422707962826025648148),(1376,29319919505400516405796893),(1377,3800484196079154946121),(1378,13221798050),(1380,106390158035981836896362576),(1381,1080933737074270303),(1382,1153060607526346940),(1384,111225344864155832655675433),(1385,8707908163812768448712),(1388,279804977465557526442846486548),(1393,106389641527148872540430368),(1394,1080973869852729385),(1396,38388006990259342935556143),(1397,309521886043776935682948923472),(1398,6936691930377474965644),(1400,1724948484660756540),(1401,3657463786973103316866836669649957531953643536),(1403,207996898847158477818741964804),(1404,2576145827663652890332513010057222),(1405,136904768659657),(1406,1711436585461702716),(1407,1896066026564132884),(1408,140754200436965),(1409,1711436585126092892),(1410,940942028867007175288410570820),(1411,309519165813086324480763338793),(1412,2535581007550171788191001263603741),(1414,14020097521897922011165),(1416,972865490711117833),(1417,140204444393625),(1418,139100368871520),(1420,9187559540176643629158),(1421,138546787590263),(1423,77380587624862777249071224),(1424,118780098020886115820675078),(1427,12618036868861905264713),(1429,17181311009),(1432,977365239832690772),(1434,107598382910851808959569961),(1438,1697926886896533564),(1439,12618144956902162473030),(1440,106389641527148872808988745),(1441,8006589573652508475420),(1442,954846687443263509),(1443,12544348967910376710169),(1444,1269912),(1445,1153060608667246805),(1446,2072728),(1447,4686036006804967432252),(1448,99136972084698533870510148),(1450,4686036006804967432284),(1451,1157562007659872340),(1452,141303955193952),(1455,1860056472676524133),(1456,13134590746619634556964),(1457,13134644792563942072356),(1459,140754603090095),(1460,140204713124072),(1461,1139543212245155942),(1462,1157562007659970644),(1463,141303955193942),(1464,38388006895679902000259097),(1465,141303955292272),(1466,38388006967746293205008420),(1467,37783433264874647319715865),(1468,314474553079809160784839671856),(1471,126941897095542867908812885),(1472,77380144830936419401277585),(1473,911201551584937637096020582448),(1475,4686035998007800537113),(1476,37783433377474536360345636),(1477,35667112162822691536576582),(1478,38387859348752758580371529),(1480,103909620547612),(1481,93091900251237576618647572),(1483,309521886043736398336352296985),(1484,14093884498194169970782),(1486,9445723872020011360352),(1487,4685981958111478079561),(1488,11812470845),(1489,13134590743870720876589),(1490,109963242962969),(1491,111225344864159682825412653),(1492,136345952133193),(1495,139104932823228),(1497,139652943814814),(1498,139104932765849),(1500,12617949337),(1502,1117021365079736440),(1504,15906726042),(1505,684616968859017240),(1507,117110136414357),(1509,12147990681),(1511,309521885268959629844599250964),(1512,1026930674324283433),(1514,15906726076),(1515,14698381469),(1517,2535603288354815978322932368113709),(1518,117110136283238),(1519,14093884496544902397999),(1520,309521885785355860172880551948),(1522,309521886523486864888958820437),(1523,13872496543862593724504),(1524,34155881083312061513310249),(1525,38387564223370526038818852),(1526,13909417055806397538366),(1527,21103786607843360405955800021114101766),(1530,140754468577468),(1532,136903761911961),(1533,107599010140684363212816420),(1534,1080989268317118505),(1536,1139539363417915488),(1537,125351909728329),(1538,14093884498192760496190),(1541,314470926117851349310339678249),(1543,37783433354953238614581268),(1544,37783433354953238614810649),(1545,1117018066141388884),(1547,107599010140682712871411717),(1549,1117018063993905204),(1550,1117024664284954729),(1552,136904768659655),(1553,1153060607526142109),(1554,16980336797),(1555,1080989268317249641),(1557,9335169522662313795704),(1558,117110136389781),(1561,139648178249752),(1563,139654620708983),(1567,11678195856),(1568,7969714099905478402181),(1569,116561655111769),(1570,7969723110953359409297),(1571,89070979195029),(1573,9150652539580336504876),(1574,9150670558377631498360),(1575,7969898751338826858641),(1576,1085497267938042057),(1577,72846230213461798211363014),(1578,13134644787066249257001),(1580,15237582626914462007383),(1581,954862637073203228),(1582,1085495068914786505),(1584,64077754421533457737482313),(1585,139104932896870),(1591,1117009262330716247),(1593,13909376512963786760265),(1598,12544200349672429494291),(1599,900786452437868584),(1600,1121526064957006025),(1601,106390158108042179981795401),(1603,125906699329689),(1605,20771479613851007510316186828466847764),(1607,1603406818917769252),(1608,1540139),(1609,12617949205),(1610,954846693886558237),(1611,815233449123446812),(1614,45943867181353916304949272),(1616,9150400301162933714972),(1618,12544330956260780974100),(1619,66526426865704),(1620,4685981958111746170921),(1621,130304745758765),(1622,314474553079800153585719148592),(1626,13872496543862660702281),(1627,38387896323316145659248702),(1630,7969736621752241520773),(1632,1603340847951945795),(1635,138546787033113),(1636,138548666662965),(1642,1116976278055755800),(1643,13135108667724278554660),(1644,125906229338245),(1646,732891938316956443748942028836),(1647,1724948483855409253),(1650,7969952794534355280005),(1653,8449599696438547390597),(1657,12101532535098593320967),(1660,109958746939495),(1663,128658230124741),(1664,309519165702428374188352053273),(1667,14020097521898996146236),(1672,810714459353554996),(1678,15532721513349083996180),(1680,1736892),(1683,5771796505),(1689,106389051217826615239376921),(1692,17181909081),(1693,940942028867007175288410570788),(1695,66526426497049),(1698,2535603294400404379152103252656157),(1699,12618144968447705669657),(1701,69956870540146216128191507422349918228),(1702,136904567234713),(1703,107599010176718108034105380),(1707,1540199),(1708,2761029),(1709,1711436585059000412),(1710,14020088508101261893661),(1711,77682670951800163743211580),(1713,31133566534279337672777764),(1714,140754468675737),(1717,1121513415472283760),(1721,37783322602426254517305364),(1722,102763306898245296610058260),(1725,17181843613),(1727,111225787599528249327460393),(1728,1711436585126076507),(1729,122610177523809),(1730,140754468872421),(1731,17181155481),(1736,16980582620),(1738,16980582616),(1739,309519165813086324480293576745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444095 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec1c4c2151071 0x2c043de41bb8476 0x2aa41b583e30376 0x2f438a85150b96) (w 0x13c411d87c70aea 0x172c6bd87350f72 0x13761d287b88377 0x137410a82130fc5)) (q (w 0x13746bd873489bb 0x6ec05e87150b96 0x6ee27887c70476 0x6ea26ec2150749) (w 0x1d54016408b8116 0x35e11d85cb01ae 0x1a9c0a08a57100d 0x107c01481fb005a))) (q (q (w 0x24ac22984830ed2 0x1a841f1836104ba 0x1cac496881d01ae 0x14542e580bd09e2) (w 0x85432440d78116 0x17fe106868c8377 0xa6414085490e79 0x152439642998052)) (q (w 0x1a7432a81bb0532 0xb435384c30556 0x8ec06b85750b96 0x974241845306c2) (w 0x130c4d441bb8116 0xa642d780da8533 0x120c045823b0376 0x15245bb874081b7)))) (q (q (q (w 0x36c3af81fb005a 0x35c2ba85cb0912 0x22c1b0823b0bfe 0x1d0206dc5cb0ad6) (w 0x23145c941bb9af6 0x19dc339862d1092 0x23417881490986 0x1a842fc429984ba)) (q (w 0x29ca06dc5cb01b6 0xf840dd83670892 0x35c11d80db0b96 0x24b43fe808b125a) (w 0x219c42e41bb834e 0x24f42d785e90db6 0xa661cf808d0532 0xb435384c31195))) (q (q (w 0x22c2e5839f0532 0x6ec06b80db0aea 0x18da14cc1a70476 0x1b6c457819d026a) (w 0x22c06b85750b02 0x6ec35384c3034e 0x2b0c39e419d8476 0x69c06b873d07c2)) (q (w 0x6741d3808b0376 0x17e4298823b01b6 0x16bc4d140db8532 0x107c06d802d1086) (w 0x22c11d80d70376 0xb4421821b034e 0x6ec0d3841f01b6 0x36e06b808b0476))))) (q (q (q (q (w 0x67614083471715 0x69c0ce8b010e41 0x30cc38e808b0b96 0x13b406d80bd09e2) (w 0x67606d80bd0b96 0x2a6c01682150e3d 0x18ea0ddc57512ea 0x1c8c016870d1656)) (q (w 0x107c0dd86a70b5e 0x69c233892d0e42 0xf8411d870f0b96 0x1c740ce834d01ae) (w 0x35e04580bd01b6 0x122424185fb0e41 0x35c18e837f0ae2 0x8ec2e5871d033a))) (q (q (w 0x2f406d808b051a 0x87c25384448117 0x1da4045854281af 0x17f4053880881b7) (w 0x67611080a783ea 0x201a0d3c5cf0ea9 0x54c0e741bb968e 0xd340988734839f)) (q (w 0x1cf454b8c5909ea 0x2d0c00388db10f6 0x12d423685cd063a 0x1d242ba80bd0e8a) (w 0x2c4c3a5884d0b86 0x1ce211dc1fd0e8e 0x140b482999952 0x1d143a5823b013a)))) (q (q (q (w 0x7f43a380bd1626 0x1a8c39c8700817b 0x2832155c2110477 0xbc63d48169024a) (w 0x90c0978c4102c5 0x1a9c0fa81f70f52 0x1d413e41f78ada 0x5a40928c4480eb)) (q (w 0x1c04351427d8f52 0xd9e235875286c3 0x1bea222c42f0d22 0x31c02182c3099a) (w 0x311c002804701ce 0x10e08e86d30fd2 0xbd2224c08b0e4e 0x1a8c10682110c9e))) (q (q (w 0x122603784268907 0xcbe610832f1019 0x1cb4276c1fb0e19 0x11fc0458b1909e3) (w 0x66e255819a8a87 0x8f22e5c1fb0e59 0x1f3a11ec5b90116 0x15b45a1839f1b2e)) (q (w 0x1cb42a184610ac2 0x22c3a2882305fe 0x16e42788d4d0e6a 0x353447782588bf3) (w 0x1d2c27885fb8116 0x2e222a1c5430bf2 0x150c3a0863907ae 0x22c3a2874b0aea)))))) (q (q (q (q (q (w 0x2a6446f873487af 0x13c415580bd0e76 0x18e43a5857507ae 0x1d142a187410e5a) (w 0x176c3c540bd8116 0x1c481841f0d2a 0x29d21ebc5b908da 0x16e41eb85a7089e)) (q (w 0x1d142a18741017a 0x2d0a05ec72d0116 0x1d142b08a2d0992 0x1e021ebc56d0116) (w 0x22fc35a86c1076a 0x1a9c0e5860b0c1a 0x1d1423680bd005a 0xa40bb872d0116))) (q (q (w 0x121c39a83d70e1a 0x1d1423681cb0ad6 0xb435381410116 0x216a1ebc72d017a) (w 0x113e0f981f50036 0x2f401685cd0466 0x1cb4045874508da 0x16e43e4423387ae)) (q (w 0xdd439e807b0cf6 0x4c44eb873b0686 0x1ccc37882330e6a 0x22c3a2846d097a) (w 0x1cb405e802d0d4e 0x16fc39d407b87ae 0x22c3a285cd0992 0x1c3446f873507ae)))) (q (q (q (w 0x1ee05e802d00f6 0x1ec65486850e95 0x1cb405e802d0d4e 0x1cf203dc08b0e8a) (w 0x1d2c2ba888f07c2 0x12f439681cb0b72 0x1d1405e802d0d4e 0x290a119c5cd0116)) (q (w 0x123439a8a1906aa 0x1cf42fd870d0b16 0x1d2c27a85230d62 0xb435384bd0396) (w 0x118403d8741017a 0xd5604587450e5a 0x8cc1aa88230265 0xa43c9873c8267))) (q (q (w 0x269435a865105fe 0x8cc2b5848d0e6a 0x4cc230807b0e82 0xb435381cb097a) (w 0x22c3a2872d017a 0x19e403e87a486ab 0xd543868b43073e 0xd0c39a89a50d66)) (q (w 0x4cc2b5856d091a 0x12f40e585610466 0x1d0405e802d0d4e 0x1d14396846100f6) (w 0x178431e41338116 0x22c2db837506d6 0x11fc045832e8467 0x228c39e432f9016))))) (q (q (q (q (w 0xcbc39d81670daa 0x1a9c25e874b0aea 0x22c3a280bd005a 0x202c3a1823308fe) (w 0x16e403d87410266 0x1ec3a081330e86 0x1ec2e1874880f7 0x1ec3c28748817b)) (q (w 0x4ce05e86a70e86 0x4cc42684ed0059 0x2aea099c0bd0e5a 0x1c341bc88c30f06) (w 0x1cb4045874503f6 0x974229856d0686 0x1d0c3a081330e76 0x2f42b584870e6a))) (q (q (w 0x1d24436807b0e92 0x4ce05e874300f6 0x172c016423d847a 0xde4248870d0cc6) (w 0x2da4559823d06ea 0x2f403d87490116 0x2d343a4423d8266 0xde46ca435580f6)) (q (w 0x1ec3a4835507af 0x1d242b987de86ab 0x8f41aa813300f6 0x12343ef407b8116) (w 0x22c11e83550266 0x1cf205ec0bd0ad6 0x1cec05e87411556 0x8f43a5835500f6)))) (q (q (q (w 0x1ee04587450266 0xb1417a81d3048d 0x7f439640bd8f06 0x1cc2099c07b0e8e) (w 0x1cb211ec1330eee 0xb1603d87470402 0x16f409985770e61 0x12d4354874086ab)) (q (w 0x1b14649867889db 0xe7c09987310ce2 0xd541ad823d0e92 0xd5603d87470e96) (w 0x1d2c1aa85a30e89 0x1cc410c82c50e1a 0x99400243558266 0x130c3c685af04cb))) (q (q (w 0x4cc3988c870e82 0x13c6253823d0e92 0x4cc398831d141d 0x4cc39884f103ea) (w 0x1d1425e84ec89e3 0x1cc411e874909e2 0x4cc39882190266 0x1b0c5af874489db)) (q (w 0x115c5f285650d1a 0x15d42ab8a830e82 0x13b411e874906aa 0x86403d874706c6) (w 0x13c638681330e62 0x194c27a818f16c5 0x1b143658745117e 0x92c5f285650d1a))))))) (q (q (q (q (q (q (w 0x1ec3a3855708ae 0x8f43a483550aea 0x574054418f89da 0x63c3a081f503e6) (w 0x1cc418e821909e2 0x1d1c38683630266 0x295412240a980f6 0x155c2b286cb0ca6)) (q (w 0x1d14487815d89ea 0x115c5f28129009e 0x155c5428c870e82 0x1ec3a381330e62) (w 0x8f43a483550aea 0x1d1a027c0a909da 0x1d120c7c07b121e 0x92c106815d0bd6))) (q (q (w 0x115c5f28129031e 0x15d403d87470aae 0x13b411e874906aa 0x1d02027c04f0152) (w 0x1cc4054804f0c4e 0x173c1d5404f8266 0x85c31982ea8153 0x63e02a81a882bb)) (q (w 0x1b0c0b281a900bd 0x1a8a0d4c6c5108a 0x130c581423d8252 0x92e42788bf151e) (w 0x216a175c2210d19 0x614351409b8136 0x2b4101812507d2 0x8643d4816b02d2)))) (q (q (q (w 0x4cc398804f024b 0x2082027c2c50e1a 0x1f5c002418588b2 0x52c09d8af6858b) (w 0x16a09dc42f085a 0x864398405b80ae 0x1c3404f81f50266 0x13c39d872d0402)) (q (w 0x1ec3a381330e62 0x4ce237841280f7 0x1cea0a5c4710c1d 0xa8a027c04f185a) (w 0x86c36842a38aea 0x1cac0d2879e86ab 0xc1a0d2c20103fa 0x14a4035c17700d6))) (q (q (w 0x914332882b0386 0x97409182ed0d1a 0xea41cc807b041a 0x111c4988435073e) (w 0x50426186ad0496 0x22fc36786110f62 0xfa636586530d8a 0xd6c1b1823d0e55)) (q (w 0x4c03d83ad001a 0xfa4362884f096a 0x11be418804b08e2 0x20ac06d87e10e55) (w 0x11c41f4822108de 0x13a06dc8310096 0x7d405d807d0e0a 0x1cac1b1821902aa))))) (q (q (q (q (w 0x1b1406d881d0c4e 0x1f1a027c8310096 0x11b462a83b511be 0x1da4045882b0396) (w 0x11e44d240bb8d4e 0x20746a687c701b7 0x1b7445786530176 0x72c25e87570db6)) (q (w 0x1a9c3b4808b1056 0x55421b840c8177 0x256c2c7816d0ffe 0x20c411885c312a2) (w 0x32c353808b0176 0x5565e5807a8177 0x1ea05dc2590176 0x2a043e3416d951a))) (q (q (w 0x15fc5d787bb0722 0x16c40b643e980fa 0x1fe20b6c07b045e 0x22bc0dd8c550262) (w 0x216436d87c710a2 0x8541d387571a02 0x22c41585c31062 0x8be3b486a70282)) (q (w 0x1f1c4578c55090d 0x8543ab8d010db6 0xa206c08b1056 0x8c45d783e90662) (w 0x15ac2b6840d1062 0x1da40a084b9045e 0x20bc045882b0d4e 0x198c2b5400382da)))) (q (q (q (w 0x12f410a84068663 0x12343e383311062 0x22c41586a70ad6 0x6ec57d87f88663) (w 0x1b6c3e385e9091a 0x12f410a8757080e 0xcc42e188310377 0x20ac3538003103a)) (q (w 0xe0b6882f0116 0x22c41581bb0d4d 0x25443e581f08377 0x6ec41882310b86) (w 0x10343c288308377 0x6ec40e822f0ad6 0x1a9c3b4816d0006 0x27042bb4003905e))) (q (q (w 0x1caa001c82f0006 0xe41780030176 0x1fe205dc3c10fcd 0xc3b4804f014e) (w 0x48c03d40a78442 0x222423a81568247 0x69402740a7814e 0xc3b485310ff2)) (q (w 0x1da43c2804e82af 0x1fe2027c0a70006 0x1caa027c04f12b6 0x1da4118804f0402) (w 0x8541c7404f8006 0x1ec02788310096 0x207423880a702ae 0x14f2001c0030ed2)))))) (q (q (q (q (q (w 0x1404001404b93d2 0x72c09f83388007 0x64410f8c90809f 0xc0fe879e814f) (w 0x7ec5da872a82af 0x1f1a0b6c0030f3e 0x255405e880715b2 0x7ec39585c3034b)) (q (w 0x1e7c0a2808b1056 0x69441541bb8006 0x1e7c0a288550116 0x6963fc882f0006) (w 0x5b43fc80910375 0x20bc001879f103a 0x6ee2e1882e82db 0x6ec5fa804b0b21))) (q (q (w 0x355c197404b82da 0x35346ab81f882db 0x1e7c04581fb0e56 0x20bc0b6882f0006) (w 0xeb404885e482db 0x240c13e41bb8426 0x179436d807d115e 0xdcc4e083a70b12)) (q (w 0x1cac0dd87f9109a 0x11b40a284b503f6 0x84c0b6881d045f 0xc3cf804b1062) (w 0x12e417808b1056 0x1e7c045822f1055 0x2c4449a416d8006 0x20ac4e08243069a)))) (q (q (q (w 0x1f1c40382810116 0x21341b98d4d1016 0x24404387f90e56 0x2074001879f00fa) (w 0x20bc025820d02da 0x8be36d865102ae 0xd3414081730535 0x27044038b8305fe)) (q (w 0x22c415832f109a 0x7ec3958d4d0f8e 0x1fe20b9c0030f3e 0x35343e381730a0a) (w 0x194c11781fb0e56 0x1b6c36e86510bd2 0x2074001879f0b12 0x20bc025820d02da))) (q (q (w 0x86c025417382ae 0x20bc045882b097a 0x5ce0b9824382ae 0x1b6c117834315fd) (w 0xcbc2c4856f0ff2 0x5cc22984610486 0x5b440e808b1056 0x55c417804b041a)) (q (w 0xdac4e0856c82db 0xe9c1d687f902e7 0x5b60ab882f02da 0x12c0b6821f1061) (w 0x2554395404b82ae 0x6945f4808d0f8e 0x146c1e284cf103a 0x2fd444e8c230b22))))) (q (q (q (q (w 0x170c195824f0b1e 0x1584001879f046e 0x2c1a046c08b1056 0x1fe43e3839f05fe) (w 0x21344aa837908a6 0x22c415856d0ad6 0x55e001879f028e 0x36e0e584bd01b5)) (q (w 0x35341bd832713ad 0x22bc32980db0f8e 0x20ac00186db0dba 0xdcc13e416d8116) (w 0x1fe410e8d570132 0x27040b68589073e 0xc3cf814702ae 0x20c4045882b097a))) (q (q (w 0x215403d8013011a 0x4e02580030f3e 0x1e7c00981fd105d 0x1aac03d40038006) (w 0x12e11b82488027 0x23622a84b51915 0x1da20a3c3bf00f5 0x6dc03d40038006)) (q (w 0x89c03d4157841e 0x69604c807a82db 0x8be1c883a70666 0x1602121c25716aa) (w 0x1b6c35a859b0e9a 0x10b434a88af10f6 0x12d420f84550486 0x90e27a855b0aea)))) (q (q (q (w 0x176c32982c90a4d 0x13d42ad86d50dba 0x11c576424f88c2 0x8340f186a28537) (w 0x21741c887e483c7 0x2640f18b91023a 0xb41278b0d00f6 0x12ec25586a717de)) (q (w 0xc9e37f87a3097a 0x1ad405f865116a1 0x23cc04c811d0f72 0xfd403d825704de) (w 0xcae1d3822f07ee 0x176c32982c90a41 0xcac2c086d50dba 0x1bfc3d18575064e))) (q (q (w 0x202c23084f50ab6 0x8bc13787b88593 0xc9e2ba858114fa 0x33ac640865d0069) (w 0x2fc0f1885d0722 0x1ec5c88099023a 0x12f4353802d161a 0x213c3298327094e)) (q (w 0xb2450d86e70dd6 0x2dbc3ad87fd1016 0x89c0cf41e38aea 0xe441d3807b023a) (w 0x11c37d82c28593 0x67c1e483b70d56 0x67e25e84a7023a 0x320c19781310f79)))))))) (q (q (q (q (q (q (q (w 0x1b7c43d868f0546 0x67a193c0030daa 0x2c342c2807b041a 0x1a9c01682c9064e) (w 0x67e0018575097a 0xc2ba83270b01 0xa8403a80348593 0x47405f80171132)) (q (w 0xe9c03d40178132 0x1d61178017006b 0x5e04c80170665 0x26603a819f0591) (w 0x1a1c374897b0935 0x19fc0b288650bee 0xa041a6855d0aea 0x67e233892109fa))) (q (q (w 0x2c9a150c2f9075d 0x1d8c1f0834d033e 0x1f020cfc08b0e0e 0x202c045819f1a9a) (w 0x78c04c8315102e 0x1d400185610162 0x27c0fb40998116 0x1d4c641875a813f)) (q (w 0x1f415585e4833f 0xb40cf814504fa 0x22643478453013e 0x90c2c081310dbe) (w 0x1d40018575096a 0x18920cfc0990852 0x109a0f1cba10422 0x3c405681e315d2)))) (q (q (q (w 0xd3418084010206 0x1ec08e86a283c7 0x213c1258b0d03ef 0x200456581e30d12) (w 0x124404f802d05c2 0x1c1c03a80031132 0x1d8c2148bfd0f82 0x25d439c40758116)) (q (w 0x116c00185bf005a 0x4c420f808b0ec6 0x2640cf831500ea 0x1d604585610162) (w 0xc5ab8c610f6d 0xed43db409980ea 0x237c0e5846d0ca6 0x8545ba87590dba))) (q (q (w 0x1ec09a83a71aba 0x189c5e586370fde 0x100a04fc02d0d4e 0x914081811d006a) (w 0x96c10d81c317de 0x12a459a80db076a 0x1b7c45786530d1e 0x11b40a286db0dba)) (q (w 0x4743f4403585fe 0x834108807b0722 0x15d43008b0d0b02 0xd44eb87b6833f) (w 0x202c3f780df033e 0x27c3d086fd0116 0xa8c3f541e38eb2 0x67a121c6d510f6))))) (q (q (q (q (w 0x90c6a687ef01be 0x2d5c04f81e30132 0x1d6001808b00ea 0x8443ac858303c5) (w 0x22c3f987cf097a 0xc2b884530a72 0x1d603a884d00ea 0x2e204cc5cd1099)) (q (w 0x161a04fc41d1766 0xd4683407580ea 0x8443f440358006 0x1e8437e8035041a) (w 0x1ec08e83910fde 0xbfc06f8aeb074e 0x2cc45cf81f907c2 0x22c1bd87b70fe6))) (q (q (w 0xdcc1bc83430aea 0xd6001856100ea 0x1ec01a8bcb0059 0xbfc06f8aeb074e) (w 0x2cc45cf81f907c2 0x15841bd87b70fe6 0xc2ba83730116 0x1d6403a83790686)) (q (w 0xb201ac07506e6 0xd43b340758b7e 0x37e3ac83731b2a 0x1fac3f98b9f1459) (w 0xcf20cfc08b0f6e 0xde43e7808b036e 0x1fdc0cf81f90ada 0xd40018b6d0116)))) (q (q (q (w 0x67e01a8b6d12aa 0x35ac06f82990005 0x20920dbc19f006a 0x6dc1b9856d0262) (w 0x206a0dbc19f006a 0x6dc5da87c51a9a 0x20120dbc19f006a 0x206c40581e3973e)) (q (w 0x26404580031052 0x6dc0cf8373006a 0x90e0cf83731b2a 0x10142a880d303dd) (w 0x22fc34784451906 0x1af435986bb0c5a 0xd341f082ff051a 0x9f65da819e81a7))) (q (q (w 0x12e410780d309b5 0xd8417f8473028a 0x20a41218805173e 0xd413e80990116) (w 0x6dc0cf80df0006 0x17b464140d380f6 0xe4440283e1069a 0x22c4148373002e)) (q (w 0x6dc13e809901a6 0x67c01a8003000e 0xd60f187c4802f 0x5e0cf801700e9) (w 0x5c18e803503f1 0x161c001808b1052 0x2a843a940759036 0x1d66ca80748133)))))) (q (q (q (q (q (w 0x34e5bf83e110ed 0x310c2ad87c10f72 0x213c58640df863a 0x474452807b0d12) (w 0x12f4351419f8206 0x12f4353802d033e 0xc74621818105fe 0x1b8a0c0c08b01be)) (q (w 0x13f40b2868712da 0xa0449083370dae 0x20042338a2f07c2 0x37c0c087630e0e) (w 0x15d418e80b11886 0xc2ad839f0116 0x229206fc01700ea 0x1a3c4bd8b0d021e))) (q (q (w 0x1aec143884f0ca2 0x191c30386b30d6a 0xf7c5f782ed0a4e 0x1c45483e507c2) (w 0x12ec25586a700d2 0xbfc1cf8575097a 0x2a4c2c0406986b2 0xbfc1cf857500d2)) (q (w 0x272c0138af280d3 0xf841ef86510ca6 0x2bac36d86dd07ca 0xbfc1cf85750b02) (w 0x145c033402786b2 0x19443478c8312da 0x1b5436d86df10f6 0xa6a033c4bb0aea)))) (q (q (q (w 0x9140028625012a 0x2c34106807b0da6 0x19a087c5750b0a 0x67c08786dd0ca6) (w 0x12f4353802d000e 0x1a427c84f3004e 0x300c3af82ff06b2 0x205c3de87030f4e)) (q (w 0x2c400180df03f2 0x1d41cf808b063a 0x205a013c587002e 0x34a033c08b1a9a) (w 0x206c0038003068a 0x19c6a68d950ffa 0x223a034c017004e 0x15d425e8167049e))) (q (q (w 0x365440d40758396 0x1c0c3d3875f00ea 0x353446f86a700ce 0x5c0138069005a) (w 0x30042c840678006 0x1a63c1876b0176 0x9c03385cd12a9 0x1c144c18804804f)) (q (w 0x7e2033c091108a 0x5c1bd831d0132 0xde4001808b0ec6 0x1a8a03ac0270ebe) (w 0xbfc2a0819f0422 0xd0c3de87fd1036 0xc00b802d06f6 0xd205dc02706f2))))) (q (q (q (q (w 0x34e1bc837b0906 0x29f4568819b1681 0x1e8c37f86530d1e 0x28bc36e86df0fba) (w 0xe7c27a834310ba 0x37c10880d281bf 0xc05d81f9006a 0xdec18e808b0ac2)) (q (w 0x5c016802706f2 0x10e40fc40bb80ea 0x5c1bd831d0116 0x14a44fb83fc81a7) (w 0x1f3c25383910396 0xf842e182bf1b22 0x1ef43fe8bfd05fe 0x22c00180bb01a6))) (q (q (w 0x9c1bc837b0686 0x170c429407580ea 0x2f7c4b687968177 0x2ec4148575073e) (w 0x59443286870dd2 0xa041f0807b167e 0x205c400814d03f2 0xb8403a87070f82)) (q (w 0x158404580b1005a 0xd0c00b831d0006 0x1814013837906f6 0x1d610a8154804f) (w 0x1d9a05dc6a7145e 0x1d9a069c7c517d2 0x34e06988df1952 0x201405dc6a70176)))) (q (q (q (w 0x2ec26487b881bf 0xf9417240bb81be 0x6d40c685230312 0x286c4f3844b04a6) (w 0x107c27a8b6111e6 0x2ec46f883f0ab6 0x176c43d88af0ca6 0x59c36a86db0dba)) (q (w 0x10a404580df0aea 0x2ee12c86a70972 0x8ea06fc11f00f5 0x96400b802701a6) (w 0x2f7c3cb40d38006 0x25b41f08983021f 0x2c41a187dd12f2 0x175c02c411f800e))) (q (q (w 0x4e41f08c7d12da 0x1be43dc8c43182e 0x114c24387731982 0xc742b0811f0ade) (w 0xe7c05d802d000e 0x1b5443d81650992 0x1a3c36d88af0bd2 0x5c2ba81670dbe)) (q (w 0x96401380d3096a 0xc140e8411f8006 0x23cc29183e5036a 0x240c2258a1b13ce) (w 0x107c22a84f51746 0x21ec4578653023e 0x1b5436d86dd0bb6 0x34c2ba84b502ce))))))) (q (q (q (q (q (q (w 0x2ec016800704b2 0x2ee01380170006 0x2f410f81a30679 0xf5c214831d0116) (w 0x170c05d8017004e 0x170c02540bb8176 0x361c03d404b823a 0x1814016814d01a7)) (q (w 0x5c05d85610116 0x8446af8b6e823f 0x97442387c08303 0xf841a2838d0bba) (w 0xe7c08e8801145e 0x1ec025882916b2 0x6260458561029a 0xf8434486e7021d))) (q (q (w 0xdec3e088010126 0x2c407781890686 0x1c38387ab0ec6 0x20a45ac839f0aea) (w 0x15840a6807b0096 0x189412240938116 0x1ec08e82270126 0x6042b0808b029a)) (q (w 0x1ec0258829023e 0x2ec302802d029a 0x15840458017004e 0x26dc41340178006) (w 0x1fb43b34027802e 0x7f42e385cf0eb6 0x200a025c003004e 0x2ee1088093945e)))) (q (q (q (w 0x5c025882d0b9e 0x9e01385c70006 0x17d2025c1fd0ecd 0x171c252410f8292) (w 0x43c0c0c767023f 0x11a411585648313 0x52400381890ec6 0x6264d6820f0122)) (q (w 0x16220cdc26d0559 0xc640e7419f873e 0xd4c3ad41a384de 0x16e02d87a8836b) (w 0x1d8a052c0a500f5 0x73e3b281b78116 0x1d7c3ac84c90ea5 0x78e3b181d18ece))) (q (q (w 0x1e6a0fcc0cb04d5 0x70c5954243805a 0x1084258842e849f 0x9f61a3880284d7) (w 0x1dea143c15f144d 0xca43c442998116 0x1f44001429b8f2a 0xafe5b380028547)) (q (w 0x2792164c27305b1 0x119414489150572 0xb662298ae517a2 0x1ea170cce50f51) (w 0x7e403d42e5876e 0x9060b4824083f3 0x12180c3b900f5 0xdc402d431585c2))))) (q (q (q (q (w 0x77c5d0854080b7 0x1ea43fe8c130836 0x11ec3de846500b6 0x306c3908477102e) (w 0x15fc238856103fa 0x206c2e38716864f 0x11dc40b8721064e 0x15840fe8c1b08e2)) (q (w 0x40404f43278402 0x152403d41018172 0xfb45c087a88653 0x173c10087210756) (w 0x114c3de8817064e 0x11dc238846508f6 0x8042ea8714864f 0xcc618983ea8657))) (q (q (w 0x119419cc48f10b5 0x1194193847b0656 0x10e11380428657 0x1e3a113c1df0f51) (w 0xb3c31f433d83fa 0xc8c0b38647001e 0x19b436a8285194a 0xd6c2ba88a30776)) (q (w 0x11442778791073e 0xb3c24c84e4850b 0x1bc0b386e902b2 0x219406882010646) (w 0x19f433686870daa 0x228c1dd8b3f157e 0x9fc3c883e1145e 0xd6c2ba8555050a)))) (q (q (q (w 0x7f437b8787073e 0x119423d800308a6 0xcac19e847708e2 0x5665eb807a81a3) (w 0x2dc139812f050d 0x205426a8b6b122e 0x1e743c487990b8e 0x11dc23d80d103fa)) (q (w 0x2de1958465064e 0x34603d85cf1af5 0xb8a142c3630ba5 0x158426b89fd07da) (w 0xa1e2e7830f07de 0x1f6410080ad0e25 0x1e642e782870a8a 0xcac05b81fd0f12))) (q (q (w 0x11dc232847b08a6 0x221c39240b7864e 0x8040fe8c5d0f32 0x114c23b8327016e) (w 0x216a05bc0b705b2 0xb66094828785c2 0xb862338cf90f81 0x22c3e184731031)) (q (w 0xc64626432397fa 0xc9e05b83230116 0x198421d850319fd 0x114c04588d3064e) (w 0x209a193c0b70646 0xcbc195c7c308f2 0x2dc191832705c2 0xc9c2298afa864f)))))) (q (q (q (q (q (w 0x2ef410e8bd4865f 0xb7e2bf82df07aa 0xcbc2e3821f163d 0x298c299433d816e) (w 0xcf4413846d1032 0xcf61978327016e 0xdce3be886b0165 0x143ea81031979)) (q (w 0x2a5c28c81690806 0x1b5436f887b0d1e 0x8bc121821111fe 0xdcc66a888706e2) (w 0x20b42ba83191896 0x14cc253877d067a 0x2064137880307c2 0x2dc193882708da))) (q (q (w 0x1ea1bcc003065e 0x137c26e838d8a62 0xc6440180b3105a 0xcf400183790e4e) (w 0x2ca1c7c32f016e 0x20b426e807b0a62 0x2dc4018003067a 0x125c1d743b7865e)) (q (w 0x2ef408683950746 0xc2c20283fd029e 0x2a5c277853f05ee 0x1a1c374859f17be) (w 0x1c243d6816510ca 0x351c1a883e10aea 0x30dc40183b70b5e 0x20b4193800308a6)))) (q (q (q (w 0x2dc3938379067a 0x43618c838f065e 0x13bc0a7c3310f51 0x2c3436a887b152e) (w 0x15d4229804300f6 0x137c0018803021a 0x20b41bc83270632 0x10e19780b7067a)) (q (w 0x434021822d0485 0x31342994043816e 0xb7c1388004845b 0x21ec54b84ef029e) (w 0x20640b488cd0daa 0xde42ba8453045a 0x200c02d82430422 0xc193810d0632))) (q (q (w 0x2dc19e882d0086 0x11b440c4043865e 0xab42e7826f104e 0x1541888031013e) (w 0xc9c1b484530f52 0x10c05b832f0252 0xab400a885a813f 0x11b440c826f0efa)) (q (w 0xcbc05b8453104e 0x436193804306d2 0x4342e784850201 0x406193804306d2) (w 0x209c23683731031 0x27c3938101061e 0x2dc19783270086 0xc646268c508087))))) (q (q (q (q (w 0x118440c8827013f 0xc9c197804308b6 0x171c6c24043816e 0x1dec1214101905a) (w 0x154a0a7c0b7021b 0xeac05c8385079e 0x173c187812906ee 0xb7e155809284e3)) (q (w 0x114c080814f04e2 0x118441387f50006 0x140405b82430086 0x53e04585f28203) (w 0x9c639286050486 0x1184080808b002e 0x2dc1384101816e 0x2232138c0170116))) (q (q (w 0xce4016430b8b9a 0x59a193c10103f6 0x1a1c36a83fd0a3a 0x114c1a283e11146) (w 0x1ca2197c39f0aea 0xc9c38e832f18c6 0xc2c13880170006 0x225453943278202)) (q (w 0x1a9c111807b0eae 0xcc622987be8447 0x25443fb82230031 0x1fac38d83e106a2) (w 0x114c138830b064e 0x40400b80430006 0x10ec0b48ac48447 0xc9e6268271887a)))) (q (q (q (w 0x173c242830f0831 0x21ac1218211145e 0x13544168241087e 0xe1c1c5827108b2) (w 0xc40187f5064e 0x2dc08082230086 0x3094431424188a6 0xcbc560882d00f6)) (q (w 0x1dec401872f07c2 0x10fc12180150036 0x5a40028273091e 0x40402187f50006) (w 0x2dc120882708a6 0x9c40d7827f0446 0x40608084530482 0x1dec13c82df0b9d))) (q (q (w 0x20b43fa88810486 0xcac0218003156e 0x1ea0d7c0b70202 0x9f42a74223843a) (w 0x24bc03d8243094e 0x1f0c10c8171043a 0x234c02187f50656 0x5c60d780b70202)) (q (w 0x20b42e382dd0039 0x234c021845302e2 0x7605b81010656 0x22c17082890c79) (w 0x760218101003a 0x406390846d0e49 0x15ac2e1894b1035 0x1814121800308a6))))))))) (q (q (q (q (q (q (q (q (w 0x22c00b8101016e 0x74021846d0fde 0xc2c00e846d0ffa 0x22c05b883f0646) (w 0x2dc45b94171803a 0xc2c00184530ad6 0x4040b8804307c6 0x22c41f86050486)) (q (w 0x2dc00e8323002e 0x40604581711002 0x171c11b8c2b0b21 0x19120b8c5c70f6a) (w 0x4043bd41af8b8e 0x5c441642418162 0x5c61d0839f00f6 0x224138c83b1005))) (q (q (w 0x5a439f807b0212 0x8643fa868d02e2 0x11b460e82410486 0x10c00e881908b6) (w 0x5c608080b70006 0x2f2c121802704f1 0x10c3fa821d0892 0x7440c846d183a)) (q (w 0x40405b81710e4e 0x2b451785b4804f 0x47c416421d9006 0x8744164241945e) (w 0x20b210ec2410996 0x83410982790b8e 0x1ec0018803043a 0x11b460e80430fea)))) (q (q (q (w 0x5c4393801d1032 0x10e0138101016e 0x9c02181250485 0x206422d81710e4e) (w 0x7605b801d0202 0x9e0188127017d 0x9a021c0ed00f5 0x15043fe402786ee)) (q (w 0x2de2bf85970fde 0x1602076c4f304bd 0x28c2080c3a9098e 0x2bf409b804d001e) (w 0x1361cf884f0cde 0x122c48882b90585 0x24a2092c31904de 0x169c00141278016))) (q (q (w 0x5c62d48002826f 0x209c195846111f9 0x906469833e843b 0x27e00e821d013e) (w 0x87609282410039 0x61c35780ff1781 0x61e413801d08c2 0x22cc1c984a301f9)) (q (w 0x57c00d831d030e 0x1184299877d1896 0x27c10e832b104e 0x103c20585a4830f) (w 0xe4c15682f30a1a 0x61c299826f06d2 0x114c0af80150036 0x312c3be801d013e))))) (q (q (q (q (w 0xcac41384610a66 0x11843be812f043a 0xc6410e832b104e 0x762e4891c802b) (w 0xb0a04fc64f00bd 0x22c3d5415f8cea 0x22c39241878f5a 0x1b240c2421d8e4e)) (q (w 0x1c240458706830b 0x1f0c04587c08483 0x5e589801684fb 0x23c213fcbd10645) (w 0xb460d42b98116 0xb86110878c85bb 0x72179c08b1899 0x11f41f7401d8762))) (q (q (w 0xc8e045888a8617 0x1672193c5551321 0x12e43b7432b8aea 0xce6236852c865f) (w 0xed219ec46d09b5 0x944133433f88d6 0x13e107804e84a3 0x2e5a0f6c35b03d9)) (q (w 0x156411c42678696 0xda623b862a8473 0xe021b9c5cf07d9 0x118418d4379868a) (w 0x1a62e480688637 0x10c21c0c5cf0f99 0x155407243878956 0xe3e1a98b8c81cb)))) (q (q (q (w 0x10921c9c55f18e5 0xa6c12143958ab6 0xeae1a985988537 0x3202cc96d00b1) (w 0x45c0d4400d909e 0x6a62dc8002822f 0xa1dac5b30005 0x141c00143b78b76)) (q (w 0xeee28580028773 0xa1dfc50f0005 0x16f400143c18a1a 0xf5e2d58002879f) (w 0xfc2001c5ad0005 0x165c1f943df8b2e 0x37606e807a87d3 0x1ea062c0c500f5))) (q (q (w 0x31c03d40e381c6 0xf361e6807a818f 0x1ea1e4c3c900f5 0x25c03d40498092) (w 0x8de11b807a812f 0x1ea08ec11d00f5 0x48403d411b8236 0x286050807a8243)) (q (w 0x1ea051c0a300f5 0x10403d4095812a 0x11e023807a8083 0x1ea022c04500f5) (w 0x44403d41138226 0xece1d9807a8223 0x1ea1e1c3c300f5 0x3a403d43c5878a)))))) (q (q (q (q (q (w 0x3ae075807a81d3 0x2aa03dc0e700f5 0x32c1ea40ab8196 0x32e06583d081cf) (w 0x5da1e8c0950009 0xa4360869f0c22 0xf561ed81708053 0x2fa0d6c0490359)) (q (w 0x2fe42d802f012a 0xf5a1f5c4ef026d 0x1b421f6c4ef07b6 0x51c19943ef82da) (w 0xbfc6cb4333834a 0x121f9c3a707e3 0xf0409b40a38146 0x11e02380048783))) (q (q (w 0xa3c13043ef87de 0x3ac0cc820684c3 0x2f9c3ca40eb818a 0x171c48b41998486) (w 0xfd611b8592851f 0x171c10f82790531 0x171c2528b4c87ef 0x10060fe875887fb)) (q (w 0xc8a202c5d709fd 0x6c64a440b843e 0x2ca0f9c1f310fa 0x138c0d3c08b034e) (w 0x1036045877b0b9e 0x11c412586c51425 0x3600688ce8497 0x103e2aa85750d7d)))) (q (q (q (w 0x1592206c57d0819 0x15d436c441b934e 0x10c62658766884b 0x196221bc38502e1) (w 0x2940fa443b8706 0xfbe1f78042814b 0x216a21ec4770ecd 0x1592222c805020e)) (q (w 0x3364222443d887a 0x1b1445f86c11036 0x1d9c58d843d0d86 0x11160fe879c887b) (w 0x93221ec767087a 0xedc09b4449879e 0xefc0f043b98772 0x11861dc8137049a))) (q (q (w 0x119e0ef83b70499 0x1f0a222c4450ecd 0x309c60e881908d6 0x7c604b81f088d7) (w 0x39a237c34f0f21 0x39e16082bb035e 0x19aa0d7c34f1591 0x21ec366868f12da)) (q (w 0x2fb40cc44738d86 0x6661218557069e 0x1e543cc8cdf1069 0x22fc62a823c88eb) (w 0x120e265879d0dce 0x2e609485cf0171 0xc3c241859f07b6 0xd0c1a9878908ea))))) (q (q (q (q (w 0x66412187950aae 0x69e0d3871288eb 0x32dc241c40d0f31 0x20a0ccc1990486) (w 0xb120ccc19908ea 0x17140a982c589a2 0x1e7223ac78f0632 0x72c4ce8a1701ae)) (q (w 0x13d4232855708ea 0x90c3c781250f32 0xd3c1a983490f12 0x35e0cc82430106) (w 0x90c2658cb70f31 0xf8443c88ea8333 0x35c12185570332 0x1e2417b817a8333))) (q (q (w 0xb4c054841907ce 0x83442e88ff0722 0x1e1c09485cf04f2 0x1954362884f0dee) (w 0x155c23285650d9a 0x13ec27e83db0486 0x21ec602832b0b3e 0x32dc3cc85650d86)) (q (w 0x11942ab81990f3a 0x1c4a06bc0d70486 0x90c06b817b8402 0x31410240d78e9e) (w 0x25c0fa419982da 0x11e023804285a7 0x32a195ccab0405 0x163c5fa80cb8ffe)))) (q (q (q (w 0x8c4353808b123a 0x6a42b643e78b86 0x113e10c844e88eb 0x91c12481d30255) (w 0x44c312824683a7 0x31402f44858492 0x263412f448f840a 0x125e22e84f50ce2)) (q (w 0x1261e480490085 0x8641e4c11d0491 0x58c00d887c8933 0x1e611880788937) (w 0x1702251c5c90aed 0x1e52252c17101fe 0xfd2255c6050d32 0x196c16143f5878a))) (q (q (w 0x1e0c15e876b09ce 0x12ee6b2856c8963 0x92417a81b9048d 0xfae1f585248373) (w 0x6e65a6821f0371 0x10a0d6c4e70359 0x4841e681ad0036 0x12ac40c4045808a)) (q (w 0x1c820d6c1b90b86 0x48c12441b984b2 0x20641e6c5cd02da 0x13460b680468957) (w 0x38434b80eb0c49 0x6b440d86050f2a 0x3ae091816d0956 0x1b44255c0a309a1))))))) (q (q (q (q (q (q (w 0x1fbc0a3812302da 0x6a412440eb81d6 0x44c482824689ab 0x6a40b6813709aa) (w 0x135e0ff872089ab 0x1b4408e83d109a1 0x18143ca84d702da 0x206407084d51032)) (q (w 0x206c302879509aa 0x1ff2268c7ef035a 0x206c302879516e2 0x1c843f780eb035a) (w 0x27a075c4d103ee 0x57a04fc1210226 0x12436884ab05ca 0x1b44051816d01d6))) (q (q (w 0x5b404f80eb02da 0x57e0b6848481d7 0x44402f816d0c9d 0x88c12441118236) (w 0x9e208dc123079e 0x12161db82e58446 0x6e2172c5cf05c9 0x1e540fe881903f6)) (q (w 0x11d20dcc75f0c0a 0x1ef446f837b0636 0x67c36e865301b6 0x205c27587ef0372) (w 0x2064390808b002e 0x8443af81fd03f6 0x1e540d6881b01d6 0x86c0e940eb8c0a)))) (q (q (q (w 0x7f440c437b879e 0x12ae1ea8abe88eb 0x1f3a268c1fb0e41 0x1ef417f8d970352) (w 0x3ac1d386050f2a 0x1d7c13f81ad1036 0x13440dc808b102e 0x135e3af86050f2a)) (q (w 0x134426dc1a912a9 0x1d7c302879509ae 0x135e1db87ce89a3 0x1e5426886991031) (w 0x5c05b44d18c0a 0x1e540dc84d10426 0x3ac0d6881b0c0a 0x1c841d287fc816f))) (q (q (w 0x6e42688213016e 0x6b440d86050f2a 0x1e543af847501d6 0xd9c3b140b78c0a) (w 0x572075c0b704fe 0x16046ad82630af2 0x57642788bf160a 0x6b6327819900bd)) (q (w 0x16220dcc09714cd 0x1ca20aec84f02ba 0x940bb4263844a 0x9740388bda86cf) (w 0x1bd410540718986 0x134c512420b826e 0x11d61d88a24874b 0x12d42f1807f0859))))) (q (q (q (q (w 0x1fe45f836308d2 0xd8c006854712d5 0x11a425a83ad0112 0x211445f8000801b) (w 0x85403840018d8a 0x5243e94071875a 0xa761b1829c885b 0x106a0d6c16d0359)) (q (w 0x1c6a268c469096a 0xa7c13d44d384b2 0xccc20e880f05aa 0x51c091836d034a) (w 0x11b425a81ba828f 0x53410e427b828a 0x237c387429f84f6 0xa7c41f80eb05ab))) (q (q (w 0x52404584d30376 0x90c1bd80b70986 0xd2c3ad41bb8236 0x6ec0fd8759021e) (w 0xdec121811b016e 0x6ee0fd8262821f 0x43c3b3834b84b2 0x1534500410f8486)) (q (w 0x1c543dc8389168e 0x1814087407180e2 0x9ec2068826821f 0x15dc3b280b70486) (w 0xf3c087882d0fea 0x1892087c1730236 0x4a42248173815a 0xe26087872706f7)))) (q (q (q (w 0xf3c1c480f90165 0xa8c0644389821e 0x9342be82a90416 0x1c9c064c3cf0252) (w 0xe261c4810f0236 0xe22206c2190405 0xf3c2bb810f0166 0xc461888b9c821f)) (q (w 0x1c4a1c4c5af0829 0xdec07c841d935a 0x46a07cc10f079e 0x1c4a07cc0f90192) (w 0xf3c07c89ad0aee 0x15dc05940f9821e 0x3e40878561079e 0x43e100876681f3))) (q (q (w 0x92412381191209 0x2dc2348c1c8233 0x1284274437b8ac2 0x90a269c58f17ea) (w 0x46409b44dd83f6 0xefc09b4119879e 0x3e410f8118877f 0x1240638bbc81f3)) (q (w 0x313c0d640c7840a 0x4460d283710222 0x27f208cc6530679 0x134c09b40e781ce) (w 0x163c0658590835b 0x281c2c840cb97ea 0xe92114c2290b1e 0x15344b443a589ce)))))) (q (q (q (q (q (w 0x137e2c4898f0db6 0xbfc57183ed0a41 0x138e4198af687db 0x13962b286b71245) (w 0x1f0c41682ff1611 0x254a274c51508d6 0x106a275c4570aae 0x13b62618215074e)) (q (w 0x524278c5e709d5 0x8440cf44ff8972 0x140e1db89988a03 0x141624284db104d) (w 0x141e1da82370491 0x1216282848505ad 0x1d9c00b85010eb1 0x49c0ca45058eca))) (q (q (w 0x2341c38d81067a 0x1eb441681cb0422 0x1ad426d87650a0e 0x1a7c45786230db6) (w 0x47412181491746 0x3da046c4550972 0x49e27f874f08de 0x3e405b8485011a)) (q (w 0xbd42338c3e811b 0xedc15fc2bf070f 0x136c242c82708cf 0x4dc27789ce8a0f) (w 0x1d5c26d882d076a 0x1a5445785db0db6 0x90c00385071746 0x141e233876289b7)))) (q (q (q (w 0x136a1c3c3bb070d 0x119c3cc43bb83fa 0x3e404685070776 0x23426d8127016e) (w 0x23630280f9016e 0x1d94093c49112a1 0x1f0c19f882c8777 0x3e41dd8504867f)) (q (w 0x1b6c25c8515011a 0x73c05b8ba3115e 0x9e441343bb8486 0x49a26dc237076a) (w 0xe846b141278116 0x102c3fa45058292 0x9f441384db0a0a 0x1ad41f5440b8486))) (q (q (w 0x2e8c0e582ff115e 0x49c20587c30972 0x90c04680f9076a 0x49e05b83bb08b6) (w 0xd64261821109bd 0xf8c414839f04ba 0x9f4242808b002e 0x15aa1acc45b0486)) (q (w 0x1ad419f83eb8352 0x2e8c0e58491115e 0xeec09383590a2a 0x23407c80b70486) (w 0xafe1da82be824f 0xafc3cc433f8ec6 0x49c15fc33f03fa 0xd9407b874e867f))))) (q (q (q (q (w 0x3e419f84ff0f12 0x3de09380b7011a 0x524261821109c9 0x1d4c3a7876706ca) (w 0x7f419fc55708ae 0xd9426184ea86b3 0x5041ac87890f3a 0x2dc09380f7067e)) (q (w 0x236302808d01f2 0xae207bc21903e1 0x49e2c785910602 0x92412380fb1209) (w 0x3ee111813702e2 0x22c09b821f09a5 0x355a0f8c7650352 0x7c43b387570446))) (q (q (w 0x73c5d188af0db6 0xae605b824301f2 0x2d32180c1fb0e49 0x22c180433f811a) (w 0xd660d480fa8603 0x1d5c39443bb8ef6 0x2e8c45786db03f6 0xcfc1dd877b0602)) (q (w 0x3e405b82430572 0x7fc38742b9811a 0x23415c833f8e9e 0x116e0fe817a8817) (w 0x23615c808d0816 0x103215cc1a90ec9 0x236046840b837a 0xff41da82370359)))) (q (q (q (w 0x5c46f81e2835b 0x1d92206c08b01f2 0x304105435986b2 0x424043860301b2) (w 0xe9c3ab870f0dc2 0x73c3b381a9081a 0x7c41ac820f0eca 0x7c6121808d01f2)) (q (w 0x82e6c186f50005 0x91415481590406 0x23407c82230772 0xd6612183bb023a) (w 0xed41df82f51415 0xeee121877b011a 0xf742a680cd0705 0x200c09d84b7032a))) (q (q (w 0x188c457828d05fa 0x13a46cb808f0102 0x179436a86e10db6 0xa7c0e5846d0eae) (w 0x23405883b9104e 0x130c384820f0292 0x20b407c83a7016e 0x90c0f883590776)) (q (w 0xf8a09dc2430ef6 0x32a0a6c08b029a 0xd6407c8017043e 0x2d3409d81a90116) (w 0x1fdc1f987b68197 0x24454087c48707 0x12e41c1829f0742 0x5c46f814d01d6)))))))) (q (q (q (q (q (q (w 0x52404680f90162 0x1c521c1c08b016e 0x259438d82ff103e 0x7ec39483a7053e) (w 0xc0425c81cb08da 0x22c0d480cb0706 0x7c41ac820f0276 0x23407c80b70486)) (q (w 0x4ee1f684e28197 0x33c17381c50329 0x108c2eb813b020a 0x335c197842f0efe) (w 0x194c048808f0102 0x8ac31188bf0d1e 0x1b3c36286cd0d96 0x12e42f385650de6))) (q (q (w 0x52400380f90ec6 0x7f4107837b016e 0x6b406583fd076a 0xedc0ef8460819f) (w 0x4ee08e83b7049a 0x1adc22282111249 0x4ec1bd87630972 0x32c04680f90bce)) (q (w 0x33c05b8149000e 0x32c0fe80cb135a 0xdec27684448277 0x3e405b85e70772) (w 0x33c00380cb011a 0x33e3a7808d8276 0x80c0ac80ad0415 0x33c11182010e26)))) (q (q (q (w 0x4ee04680cb01f2 0x22fc438846f062d 0x12e41b486b30d6a 0xff409b879909de) (w 0x1e420d6c141076a 0x111c36281df932e 0x33c23881ad0f3a 0x2dc065808d0276)) (q (w 0x20a2046c60501f2 0x20b2065c82d0116 0x3a2067c1a9076a 0xc15480ff0fb6) (w 0x23405e4003848a 0x2340fb40bd876a 0x2f605e8b4c8277 0x1e7402580cf0f9d))) (q (q (w 0x23405e879d1992 0x33e6ab8360817b 0x2f20d6c23b0e51 0x1c3a05ec08d0d4e) (w 0xae40f8c16d0792 0xdea173c08d0457 0xc5e05b84570772 0xedc3b181ed0e9d)) (q (w 0x3e4173831703e2 0x7b605b80bd011a 0x9143a981c30469 0x1d8c0b687590222) (w 0x12d43a78007023a 0x7c41db870f0ec6 0x3e405b81ed0456 0x1f3a088c0bd011a))))) (q (q (q (q (w 0x7b6387808d0572 0x7c600385e709a1 0x84c0f884d70ec5 0x3e405b874f074e) (w 0x7b438780bd011a 0x5c0a641118222 0x90c09d848503db 0x240c046836083e3)) (q (w 0x84c2c486db115e 0x2f425a80f9074e 0x90c09d81f1016e 0x7c626a87268277) (w 0x4e41b782610e29 0x15b438e84a917f6 0x1a3c36d8081115e 0x16242f2871b0cbe))) (q (q (w 0xe9c109827b10b2 0x6a423684b503e2 0x4ec3778727043a 0x3e41218007028a) (w 0x44405b80bd011a 0x213c45f8d3a8277 0x7f411d871283e3 0x44604681110276)) (q (w 0x68206ec0dd040d 0x4ee088808d02da 0x73a0d0c21b0409 0x3040d0420583fe) (w 0x1624370860301b2 0x4241d38205096a 0x2340fd80870426 0x4ec05e80f9016e)))) (q (q (q (w 0x8043a780878222 0x21e08880870486 0x2f645f8cc102b9 0x21e04686a7010d) (w 0x49a046c25d0c99 0x1fd2060c5c7046e 0x30441340d987c6 0xf245a640c18196)) (q (w 0x32c11b8b7301f3 0x1fd2060c0c10223 0x21a093c8270646 0x344108813b8126) (w 0x34641382430182 0x87428f88df04f9 0x2dc0fd839f1026 0x57610880870aea))) (q (q (w 0x17340fd80d30439 0x90c0e780c102ba 0x22cc2d040d181a2 0x34e3fa81a5023a) (w 0xa1c1a18a771005 0x5943fa8007023a 0x1b6c4578c550daa 0x2dc1088087119a)) (q (w 0x51c3bd415d8ef6 0x209c3fa815d0b9e 0x34412180c1039e 0x57600b83008183) (w 0xf8a0d0c5cd0d41 0x73c06880c102ba 0xfdc41340c18486 0x7ec10e40d18486)))))) (q (q (q (q (w 0x3440db814d02bb 0x32c0608243063a 0x49e10f812681a3 0x5720a6c0d10196) (w 0x5340db83e3002e 0x1c9a068c24301a2 0x147c1d381fb0afa 0x21c2ba80b7041e)) (q (w 0x83c049414d904e 0x33421d4205810e 0x6440ca849d007a 0x1ab4202403d90f6) (w 0x2f7c01e81750272 0x21c05b83e1152e 0x23c040880310f6 0x1c12081871726))) (q (q (w 0x15d4261820f0292 0x22bc31186d5074e 0x2c34370862d0db6 0xf6043814d016e) (w 0xc4c12b88b30559 0x10cc229827f0062 0xf42a889770f52 0x22bc0fd8727040a)) (q (w 0x21c58683a70db6 0x2dc261820f0292 0x73c2be814d104e 0x209c12180c101a2) (w 0x572018c2430ef6 0x30401881b703da 0x171c12440318486 0x1d8c08e8767046e)))) (q (q (w 0xf414c8762807b 0x8dc2e38278807b 0x33611b8aa68183 0xf601881fd0079) (w 0x152c21581e703b9 0x155405b839f05de 0x3462f380870aea 0x3443ac8371050d)) (q (w 0x4742f381c70aca 0x4cc36a82950986 0x84446686db10e2 0x1c3c0438555016e) (w 0x346018803d03fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7646768034710910566598621299712006),(1,4868367621160517889351371152793628),(3,974901),(6,448172077617791644801838587929),(9,8858730524),(10,9150616501980647727145),(11,16711852185),(12,810717759499149337),(14,139102919237728),(19,905307647674294368),(20,18777455061150296781244823925650915353),(21,49186790657690541945617042262533996548),(22,16711581748),(24,1026919679140954157),(25,9187509990133503410328),(26,76169705905376451808256097),(28,742796666782169733297973993489),(30,68915413104408328399069212),(32,79724056453148),(33,8117414157133011845148),(34,626459624263426153816888016924),(35,66497856784247429896962076),(36,64382863906313925277614108),(37,138546787590197),(38,567611759503719398907616936599811019735061),(39,90673605782064157847527453),(40,37783396506504936565678100),(41,1823983139865886726),(44,533626229108552894575460383807830131146758),(45,959377233696464998),(46,2072757),(47,11678236816),(48,12396865092260781981768),(49,12986944728738331500557),(51,126039814290735789148381213),(52,16979329068),(53,33618284586717220233961889570244766338440092786724),(54,12618104424505583263775),(55,12986944728738600517649),(56,272251151404239311113027252059091862061085),(58,815235653582692397),(59,111225344837137533896089645),(60,17181941941),(61,6936696432327499284508),(63,567611759666010863386851326471659577352198),(65,98966247776308),(67,1867902),(69,2040049),(70,126035128835760413435666505),(73,74958086852117661687128124),(74,84122639835164),(75,99516071190556),(76,7379269648765816676392),(77,99516071190630),(79,103364897898524),(80,99515802624028),(81,117108861214748),(82,117110606307356),(83,90678771010020233462521892),(84,1085488469965480032),(85,954862087049347101),(89,16644472857),(90,1062977070777966805),(91,1867876),(92,8892330561406495826016),(93,614056647492547884540953534509),(94,69288544848915680617522736948058619932),(95,7969898751338826481692),(96,139104395403292),(98,10671579164),(99,5030617002026236414015601746739228),(100,689120018663055389),(101,138546787582064),(102,139098489356316),(103,12617719852),(104,564555063708523614481735286812),(105,74960817096341360602677276),(107,54406347905148820314898484),(108,116556286525524),(109,111225787599524400567001129),(110,846770199239696412),(111,88520954478620),(112,995364245246484533),(113,121506437898268),(114,38387896323314496458965080),(115,596753900130786250187184963613),(116,8117414157133414563868),(117,131956697792617),(118,911162256921007630818184921133),(121,14093884496544901898271),(123,99516809420828),(124,140754468438044),(125,17180901404),(126,1786026),(127,14966546529),(128,14020088513048594718765),(131,1860043276859138121),(134,136351522685048),(135,138546787590169),(136,1121464484990156828),(137,10805829660),(139,62643946496545386382769398724132790357),(140,15680241424941718020137),(141,8456503324),(142,10805780508),(143,16980517017),(144,10805714972),(145,10805313564),(146,132506520821961),(147,1139547053220560980),(148,10805780576),(149,11678261344),(150,88253503491433621335875588),(152,136903493492838),(153,13872496543862459473993),(155,17181819006),(156,13134568226422339739683),(157,74961813094420551016554556),(158,119989614136321549866778630),(161,13872496543863264682057),(163,9445759903562587701276),(165,309521584181274924597673041961),(167,136896714285081),(168,99516876611628),(169,125905155678252),(170,12147957788),(171,1139456889307177005),(172,14698381340),(173,125905155432492),(175,17180229660),(176,125356406513709),(177,1026911435622481965),(178,3383639),(179,14020088513050138386517),(180,1335398),(181,1433702),(182,12683935772),(183,60452932380617276169920564),(184,17181687934),(185,11879522348),(189,810731503930998825),(191,11745452076),(192,132501419819048),(193,15771983916),(194,132506519912492),(196,2454438987618961718498463563710493),(197,107598862521694125310746669),(198,14093884494345342296155),(199,465562774214825194335814639186566252781653),(203,97318256025644),(204,10670669852),(205,70125667467947571225501798),(206,14295670828),(207,14020088505352818696252),(208,16711852128),(209,1031441426146418732),(210,117108257234972),(211,1085466476444123188),(212,17249017982),(213,8707709976289286914092),(214,138546786959384),(215,106390158144070977000759376),(216,13872496543863264780361),(217,13577312604388730732591),(218,66526426767400),(219,16711024680),(220,6936791007362938109980),(221,684615319524122665),(222,1400935),(223,131957435752551),(227,109959283540021),(228,2576128492272046993798200480104454),(231,8053981224),(232,76170739305892329311445032),(233,140750105608236),(234,16980287584),(236,11879456812),(237,933445177628166997062571483224),(239,13872762257889943101492),(240,1080961229026099245),(241,76171182099814295286849576),(244,4686035998007665950745),(245,37782916796574631043964965),(246,9187167665428558684189),(248,126035128867289459990429732),(249,9335007367784276623389),(251,10268016668),(252,1053963817161850908),(260,1080980470949159024),(261,8043550618543519965229),(269,1548332),(270,83570937692184),(272,12685058092),(273,1548316),(274,139098422247448),(275,132503030669414),(276,1153060595780878364),(278,614091105715771085346961293414),(279,65289853454955023696666717),(281,9482747976102569623648),(282,36574359983910066019967024),(283,16980090908),(284,314474553374916524219818278957),(285,1253420),(286,10268442668),(289,12080578612),(293,309521584181274926798575345705),(295,17180270625),(296,32039855012065095822385156),(297,13208400242012188368963),(300,16711360608),(303,111225787599531549472981037),(305,83571205996568),(306,1062949029673992236),(307,309521886043731894736724926489),(308,11953940561512800755716),(309,13134563722822712401956),(310,110511187370086),(312,5030352054746946422895814700638228),(314,1053968221517553861),(315,9150666054228248273077),(316,140753663131801),(318,109959216758856),(321,179226167279687),(322,38388007003765191397842969),(323,972894628239056998),(324,1638599),(325,1630311),(327,139104396026076),(328,9298154428528259072029),(330,38388007003775090223915053),(332,16174481461),(333,102767107283359978630840340),(334,37783396461458491441389593),(335,4868087826157723460392937796640792),(336,17614238560735380040744109782501294086),(337,140752186228832),(339,109959283810407),(340,131953274904621),(341,84121028632629),(343,11678294119),(344,56826890406612503721458866793990389826),(345,240186664894157129163659837469),(346,1824016129241743426),(347,309521886523486867637536563285),(350,17181941996),(351,9334863233351056040048),(353,15705260236),(354,69219046912719345164910636),(355,4739062180264293245549874890880678384057319428),(356,1062975419630788652),(358,13134550210374026240036),(360,7221280614359363798183568682098724),(361,103366240968732),(362,1121506814979276824),(363,131953475919984),(364,972894627768877152),(365,15237474527328661594185),(366,125356406022196),(367,614064505584184886568753471541),(368,99516071059500),(369,136351522684980),(370,132501419589660),(372,1841997538375368710),(373,132503298637868),(374,1769972933713297474),(376,118761551241318),(377,1085497817693896824),(378,11678261401),(387,12396644407632368042000),(388,12396716465226405969936),(389,9445818462457472614502),(390,1806001730732261442),(391,132505178546272),(392,9445723868168499372128),(394,7969952795634336735334),(397,38388006967746290453422121),(400,871566613664255525531121541205),(402,9150666055327692685414),(403,113643713061767548745981977),(404,140749635846172),(405,15906340909),(407,107598862566730122054246445),(408,1022576860345975359570379997271),(409,7969952814325564178460),(412,13577312605488040747049),(414,13577312600538829135913),(415,98966248038440),(416,7971868421699069449160649796501540),(421,1121464483379060777),(426,1335340),(427,9298113886228289658952),(432,10268491820),(435,10921089541962830520356),(436,111225640025578960064978985),(437,136903762026592),(438,119311307055200),(441,72846340907430438589218912),(442,136903761928288),(443,119310501748832),(444,38386973832974676332380189),(445,131956697145449),(446,8855252375090376745045),(447,977397680794959969),(448,72846340920951686522781792),(451,132507191419006),(452,132501419589676),(454,14295670812),(455,4686017986908295716937),(457,1697913690273800265),(458,8376949637234073241966196017143814),(459,106390158035981287140491293),(461,1085486821235097696),(462,99511439786012),(466,1139541012482719784),(469,4686017986907825840191),(471,262470491963644309505084358662),(472,139103053766752),(473,121510732496924),(474,17249050750),(475,17248952446),(476,16174268518),(478,139103053717600),(480,140753259970662),(481,121509792972828),(482,139103052759068),(485,116558433779765),(486,136895640469532),(487,17248010336),(488,89070710726684),(489,519972560441794387891505622361117085007878),(490,17180901471),(491,140753462083710),(492,111225861386506195044180016),(495,122610177523839),(497,136903425654868),(499,76473745596111278077386781),(500,9482761497348355907681),(501,16712007806),(503,8117414157133011058716),(504,2535581006340987691637493257838633),(506,1153060608666239004),(508,7727912532637671866965966688362585),(510,2072817),(511,13903864545800483934175238),(512,116556353404981),(515,309519165960682791220285775897),(516,122610379333728),(517,1482855),(519,38388007003775639376035900),(520,83571004612693),(521,13872496543862660800585),(522,132502963560544),(523,9445732885817342558304),(524,9445732885816805687392),(525,309521584181306458593305493564),(526,98966248038424),(530,314474553374993096960436306008),(531,283752067305177094),(534,279804977465557526443383431197),(536,132499473432616),(539,140752321208446),(540,2072679),(542,5111546067253407302273310692810797),(546,138550545711225),(547,126035128849273408454991901),(548,96767761694816),(549,13208400238713586335751),(551,1482854),(552,130857454583910),(556,132507057823788),(557,98966248038441),(561,136346489118793),(563,16174489726),(565,1117024664285675625),(567,810714459890458676),(569,282116494073912607924158114082611096969015573237743622),(570,9335106465119563677736),(574,132506789388390),(575,136904835899494),(576,128108474212454),(577,98963563479092),(579,136904835670118),(580,7139648369266160711207515958001670),(583,103365771132956),(585,684593326338572312),(587,314474553374970576212446281773),(588,140749636313116),(589,9335079421528950194221),(591,124826092376219787239112746),(593,16980025440),(594,140754467930209),(596,13134590746069945851940),(597,5192608855091433820265495789092884),(600,17181941804),(601,1711436585058664493),(605,140754468937881),(610,2150143414885924223422826126000132),(612,4612194980717128228937),(613,16980516960),(614,132507057872940),(620,954846692007157784),(622,98964099899417),(627,139104127393836),(632,36573991003988747264368676),(635,519972560543223766163619605086582148825094),(640,114852565035850290759639085),(641,132501889818750),(643,84121096159272),(644,111225344855152481691607057),(648,1080995317913337959),(649,299617156988159729041108475940),(665,1062975420436652134),(677,38388006873162453619277844),(679,37782916756040582982565917),(691,9482747978851349479526),(692,10604380262),(702,16174489696),(707,16711876704),(727,16174686252),(730,132501755600992),(735,14295670937),(740,17249050720),(742,17249017952),(743,17248952416),(744,107598567364772951415496749),(748,14647012050793696116740),(749,3383655),(751,8032705742153564118512365650313222),(752,136903761911904),(755,66526963769397),(756,3449173),(759,3252489),(766,12148047916),(767,16174022717),(768,14020088513050473963580),(770,181),(772,3252517),(776,3547433),(777,3186987),(778,3219755),(781,12080586871),(782,3416365),(784,309521886043610277204814233612),(785,3547437),(786,11879563308),(788,93394131737694472273100836),(795,1482916),(797,314474552489441284032781615133),(800,16174686361),(807,12617900076),(809,3481969),(810,3514697),(811,1139547610761887788),(812,519972560624373217060128007931353023217730),(816,130857454600294),(820,3318097),(824,1693419987928932440),(826,15772123180),(828,1878051628054650900),(830,292183169190877665041144479814),(832,9334899276990542282804),(833,13134617770966043172905),(839,3514721),(840,107598567396306946577735716),(841,13872496543861385535529),(845,14020097521898995753005),(848,140754200207456),(849,10738671660),(850,140751716917332),(851,1482796),(854,13134563722822712401961),(859,37178933551661625973080100),(860,4686017986908497043529),(863,309521886523486862689130184764),(864,107598567364772951415431209),(867,1153060608667132000),(868,15369281580),(872,12617801772),(882,1044961022195703989),(886,7821991513131512725544),(890,16040419373),(904,1139540462862303328),(908,17181409329),(919,905307647674220640),(923,116558434082900),(924,843820),(939,14020088508101597437981),(942,7858997604460198592536),(944,16979796012),(949,140754468823084),(950,107598382910851808959569965),(952,16980516908),(954,12147064872),(956,13872496543862459375689),(957,16644243509),(958,1031441426146426982),(959,111225344855152483302219793),(961,16980090924),(962,139103523217453),(978,1482900),(980,10268835942),(985,1153060608667197536),(991,1022608594833284245516976848983),(999,17181122604),(1004,16174686366),(1014,38388006895679902000259117),(1016,139104932667494),(1021,465527381835863706676182528848321086357510),(1023,1080994217999425581),(1032,89464347903039054343864345),(1042,1157562006854664264),(1051,114857250531363011189645341),(1053,314466089824205014043394777108),(1054,3449141),(1056,38388006895679899852578841),(1058,3416405),(1061,10201563160),(1063,3416445),(1064,3514709),(1067,106393699936947527475265565),(1069,1081446),(1070,1711437685778513980),(1071,37783433282890696774615060),(1072,136901277589529),(1073,9335169524312118607992),(1076,12544222869869724082244),(1077,15369412773),(1079,1711436583985127484),(1080,3449209),(1081,109961364340808),(1082,74960780085759623610294369),(1085,3383679),(1086,16980025492),(1092,16980025508),(1096,1661896990164615260),(1100,136904768659609),(1101,16643973223),(1104,1745077),(1105,1022608594833284245517178167381),(1111,3449189),(1114,1080932637360889896),(1115,1697907642959831060),(1116,139104395894989),(1119,3416421),(1120,38387564200851426981093421),(1123,2924885),(1126,14020097521898190503981),(1135,136902687793254),(1137,3137917),(1145,111225861386506744800010320),(1149,1711436584052031539),(1151,1711437685778645052),(1153,107599010140683813456879657),(1165,1153058408301666406),(1168,38387453524891685003911241),(1170,309521886523486867637536489532),(1175,132506990714982),(1176,126035128849273409461657641),(1186,102762421346442267177951261),(1198,13208440776058035019846),(1203,103372455308089274569334869),(1206,7748752016770491319457928920629279),(1208,12544348973408136634388),(1210,38388006927212796845662253),(1216,14020097521897922068509),(1217,12544222867120810532893),(1225,13872496541113680330839),(1227,1693419987324903511),(1229,309520676712101926535529283644),(1238,10201538613),(1239,8120877109),(1241,8560284664479895593158),(1242,900786453511741480),(1243,131949516423221),(1250,3763460089245669244944),(1251,13909331477518141128740),(1256,13208440778807485194341),(1263,111225344855152483302187025),(1265,136904767930408),(1266,15705219276),(1267,14093884496544566927422),(1268,1153060608600219836),(1274,1531277205324406809),(1276,38387564200851425169113133),(1278,1053962173263806516),(1279,9335119980317432512564),(1284,12433402761948549922820),(1289,13872496543862459400233),(1290,1139539913710731452),(1293,14093884496544566927454),(1298,128657491853352),(1301,15237582615369187237914),(1303,4686035998007800537148),(1309,9335119953372283437108),(1310,1053962173800874068),(1316,1531274456747122755),(1319,14020088513050473832525),(1321,103915995889692),(1327,13134568228071808999492),(1336,108203214796077944535564329),(1342,111225861386506744732852297),(1343,140750106075232),(1349,309521886228275893918706802729),(1354,309521886228302930912586891324),(1355,14093884496544365551703),(1356,309521886228262385869476298788),(1362,314474553079809162984064254000),(1366,14631125150),(1372,38388006895679900456755229),(1376,29319919505400516405796893),(1382,1153060607526346940),(1385,8707908163812768448712),(1393,106389641527148872540430368),(1394,1080973869852729385),(1396,38388006990259342935556143),(1397,309521886043776935682948923472),(1400,1724948484660756540),(1403,207996898847158477818741964804),(1404,2576145827663652890332513010057222),(1411,309519165813086324480763338793),(1414,14020097521897922011165),(1418,139100368871520),(1424,118780098020886115820675078),(1429,17181311009),(1432,977365239832690772),(1434,107598382910851808959569961),(1438,1697926886896533564),(1442,954846687443263509),(1443,12544348967910376710169),(1444,1269912),(1445,1153060608667246805),(1446,2072728),(1447,4686036006804967432252),(1456,13134590746619634556964),(1457,13134644792563942072356),(1461,1139543212245155942),(1462,1157562007659970644),(1468,314474553079809160784839671856),(1475,4686035998007800537113),(1476,37783433377474536360345636),(1481,93091900251237576618647572),(1484,14093884498194169970782),(1487,4685981958111478079561),(1489,13134590743870720876589),(1490,109963242962969),(1491,111225344864159682825412653),(1492,136345952133193),(1500,12617949337),(1505,684616968859017240),(1507,117110136414357),(1511,309521885268959629844599250964),(1518,117110136283238),(1519,14093884496544902397999),(1520,309521885785355860172880551948),(1522,309521886523486864888958820437),(1524,34155881083312061513310249),(1525,38387564223370526038818852),(1532,136903761911961),(1533,107599010140684363212816420),(1541,314470926117851349310339678249),(1543,37783433354953238614581268),(1544,37783433354953238614810649),(1547,107599010140682712871411717),(1552,136904768659655),(1558,117110136389781),(1573,9150652539580336504876),(1576,1085497267938042057),(1577,72846230213461798211363014),(1581,954862637073203228),(1582,1085495068914786505),(1585,139104932896870),(1591,1117009262330716247),(1598,12544200349672429494291),(1599,900786452437868584),(1601,106390158108042179981795401),(1607,1603406818917769252),(1611,815233449123446812),(1614,45943867181353916304949272),(1616,9150400301162933714972),(1618,12544330956260780974100),(1619,66526426865704),(1620,4685981958111746170921),(1622,314474553079800153585719148592),(1626,13872496543862660702281),(1632,1603340847951945795),(1635,138546787033113),(1646,732891938316956443748942028836),(1650,7969952794534355280005),(1657,12101532535098593320967),(1664,309519165702428374188352053273),(1672,810714459353554996),(1678,15532721513349083996180),(1680,1736892),(1683,5771796505),(1689,106389051217826615239376921),(1692,17181909081),(1695,66526426497049),(1698,2535603294400404379152103252656157),(1701,69956870540146216128191507422349918228),(1702,136904567234713),(1703,107599010176718108034105380),(1707,1540199),(1708,2761029),(1710,14020088508101261893661),(1721,37783322602426254517305364),(1722,102763306898245296610058260),(1727,111225787599528249327460393),(1729,122610177523809),(1736,16980582620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444095 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3840548779038d 0x5340a38758829b 0x1b6c43885550b9e 0x21c0fe8211119a) (w 0x1d8c06889ad016e 0xf6018803d03fa 0x15843ce80c105c5 0x30601e87990062)) (q (w 0x3a406287d90489 0x52c125820d0722 0x2f943c781a508de 0x155408e874f05ba) (w 0x15d405b84c30f32 0xc401e80c1010e 0xc401e856105c6 0x51c688878e81a3))) (q (q (w 0x17fc47f40e98b9e 0xb740748564828f 0x51c36d88710aaa 0x69c04380b70986) (w 0xf43cc80c101a2 0x7f40c0403d8062 0xc40fe8763135a 0xf8457484888183)) (q (w 0x1b5443d896d1572 0x2c3436f868f074e 0x179c379875b0aea 0x155410780c103fa) (w 0x3060188087007a 0x3043cc811f0f39 0x304018856105c6 0x21c416e81de81a3)))) (q (q (q (w 0x21c10a88cd0db6 0xc406080d1016e 0x87c53f403d807a 0x3461ef84168183) (w 0xdb41de8319015a 0x47e218876281d3 0xc40fe857d0ec5 0x7fc1314147807a)) (q (w 0xc40a389ac829b 0xc6302803d0906 0xf612e89c71969 0xba42bd83e51435) (w 0x51e323864b05da 0xd141118b6d048d 0xf8427b806d0eca 0x94c0c681470506))) (q (q (w 0x176c43d895d0896 0x1a540e181c502ca 0x2d844fc830505fa 0x12e446084f5083e) (w 0x52400380870062 0x1d920aec0b70486 0x11b422a817585aa 0x2dc654815c8303)) (q (w 0xf420aec0870062 0x10400f418782d2 0x10d412b885b0f52 0x9b419d867b117e) (w 0x200c1f08c6f030e 0x52400384b911be 0x6040ae81610486 0xc4043828d016e))))) (q (q (q (q (w 0xc404380191096 0x1062e18728803f 0x34a00fc605003d 0x1d94654877b063a) (w 0x90c00f80870062 0x104123415d816e 0x13dc03683510446 0x6340a3828307c2)) (q (w 0x21ec225895d04a6 0x71434a81650bb6 0x2e8c18282fd0386 0x13d420f845513f2) (w 0xa3405b81311182 0x5c12180070062 0xe3400f808702ba 0xcac1fa401f803e))) (q (q (w 0x20b4020c2370b92 0xdd42c3415d803e 0x7e00f815d02c3 0x7c3fa80bb0485) (w 0x2c8402c40bb810e 0x1264393835d181e 0x9ac17e84f90392 0x1a0c09c89df0672)) (q (w 0x1d940a0846d1afe 0x22bc329868f0176 0x1b6c36e86df10f6 0x1fd41cf81670daa) (w 0x1eb42ba80b70972 0x15fc04383e90e12 0x2ee0188515003e 0x90a069c0d30ef5)))) (q (q (q (w 0x32a411180d3014a 0x2ec052c31d0eca 0x2ee0188087016e 0x8445c4801902e9) (w 0x15d405b82430292 0x34e3028031010e 0x32741e5415d803e 0x5d6043821103f6)) (q (w 0x2840b1c16902c5 0x5d412187a50c6e 0x2dc0ae8ca911be 0x2ec0188087003e) (w 0x8445c481308143 0xe34121415d8292 0x2dc05d80a102ba 0xc4043801f0aea))) (q (q (w 0x5f430985f08143 0xb4427c8065007e 0x35fc19c86210322 0x11b460b81390d5a) (w 0x22bc32987650396 0x1b8436d86dd0c46 0x90c0a482110c02 0x7c2ba80b70972)) (q (w 0x1ea01fc0870062 0x32840f080731692 0x5540b4816b048a 0xfc10c87651952) (w 0xc428a80b70fea 0x29404380a10246 0xfe0438031016e 0x5241088b891235)))))) (q (q (q (q (q (w 0x17341ba86050486 0x15d4050803f00f7 0x21c01880b7003e 0xfe41e8d4a803f) (w 0x24401f861f014d 0x50441684b90fea 0xc43b281cb016e 0x28600f8243041e)) (q (w 0x20419e82fd15ed 0x1acc09c8b35011e 0x187c30e88af007e 0x87c10181790322) (w 0x72c0a0882d0972 0x83c05b803108da 0x1d9412180a1063a 0x754146801f0e12))) (q (q (w 0x7ca040c82d0142 0x12e45f5887d0136 0x72c05b8141003e 0x20411880310eca) (w 0x2da047c087105a 0xc43b2809b9952 0x2f7443e40a1810e 0x20b4040808f0142)) (q (w 0x30c51583068103 0x17643348053056a 0x13e40be86170c32 0xce40c882d104d6) (w 0x2a2c01c8c170272 0x1d940a081cb08da 0x1eb414684b90fea 0x1b8431186d50e12)))) (q (q (q (w 0x1b7432986db115e 0x2dc00f82150c02 0x20404385750062 0x13e401d84c480a7) (w 0x644356843505a2 0x11b409c833917c2 0xc743b281410396 0x188c457865300a6)) (q (w 0x180437086db0dba 0x21c0408575042a 0xa3405b80310972 0x260c3ac4053803e) (w 0x94c0c681470506 0x21ec428844b12ba 0xc1417e81c50bb6 0x23044fc86950d3a))) (q (q (w 0x107c27a828d1746 0x156c05b803108aa 0x18141214081810e 0x20600f8081011f) (w 0x278a050c83b1009 0x5840298081090e 0x2db4352408180a6 0x7240848d32814b)) (q (w 0x1fc438587af0e52 0x1dfc1ec804f09f2 0x1a2c35a861f0a46 0x12e41078091007e) (w 0x237c23681cb0282 0xc404080b71952 0x7c1d08053010e 0x42404480a0809f))))) (q (q (q (q (w 0x13c12183e71096 0x32a446f801f0742 0x21c0188081016e 0x2db42b5404f80a6) (w 0x2dc6548487009e 0x14c04080870062 0x23a027c05302c2 0x180436d88af1746)) (q (w 0xc405b801f042a 0x13a040c0870aea 0x14c05b807b01a6 0xc4043804f0aea) (w 0xe9c0e4805880f7 0x5f41a185e10c2a 0x5dc0108025055a 0x13bc27c825708a2))) (q (q (w 0x323c168843505ee 0x4e435683390322 0x11b454580390d06 0x121c03d81410396) (w 0x22bc329868f0102 0x1b7c43d86230c22 0x1b5437086db0dba 0x13c2ba82150c02)) (q (w 0x2dc01884b9010e 0x1c3a00fc053003e 0x7c010c0170032 0x1814043803100a6) (w 0x14c00f836f0b0e 0x21c04d8030804b 0x7c09880528073 0x33200fc0250072)))) (q (q (q (w 0x7c3e1803117d2 0x10b44014025816e 0x20b40fd8263004a 0x2dc3fa876517d2) (w 0x9600f87c30062 0x172401280790485 0x2dc416876517d2 0x1fd400f87c30062)) (q (w 0x5241088a98804b 0x17c03980428073 0x5a40b582451942 0xe641818af901de) (w 0x16046bf83390722 0x1b6c35a8123149e 0x2a64457820d042a 0x1d9465481410d82))) (q (q (w 0x15d426480390486 0x2dc25c87f5004a 0x11ac38487ad010e 0x7c3e180310a2a) (w 0xf841a687be804b 0x302c348854d1006 0x22fc35884950282 0x72c04385290d66)) (q (w 0xbfc28a846b0eca 0xc425c801f0f86 0x2f1c43e404f816e 0x9402782431112) (w 0x9441681d5105a 0x2de42778324809f 0x7c28a846b0422 0x2dc3b281cb1952))))))) (q (q (q (q (q (q (w 0x13e0278031010e 0x9402788a10485 0x13e28a80ea804b 0x14a2029c01f0ea5) (w 0x174445786b50e32 0x14c11b82ff0eb2 0x90c02780b70972 0x942e18031003e)) (q (w 0x17444638944809f 0x2dc02787530eb2 0x1d9c121801f0062 0x1d642168d26809f) (w 0x10412c8753044a 0x9400f8031016e 0x106121804f0ece 0x21c01280310042))) (q (q (w 0x10601280410342 0xc42bf801f03a1 0x21c01880210082 0xe43ac4021804a) (w 0x842e686a10ea6 0xc412180410aea 0x9400f8087016e 0x12ec01240218c0a)) (q (w 0xe400c87148073 0x9400f87c5104a 0xffa01cc031010e 0x2f7c03180d500da) (w 0x2cc41f08c8315c6 0x1a4400c854d169a 0x1a3c01f8d39032a 0x59443d8623117e)))) (q (q (q (w 0x1ad435d81570ada 0x2db435886bd0d66 0x2fa419e86fd0fee 0x50425c803905fe) (w 0x2dc0438243000e 0x9401880210396 0xfe00c87288073 0x9401c8017169a)) (q (w 0x1e201cc0870062 0x2945f487c5104a 0xc401080b7003e 0x126a020c0250072) (w 0x1f145f5888902d2 0x2dc0a0801f0972 0xe401880210396 0x5c5a64039810e))) (q (q (w 0x2044394404f804a 0xcf435e8611009e 0x10400b803905fe 0x11b40e58141004a) (w 0xe601880b70042 0xe4010834b0049 0x1f1412c8b4c8083 0xa40128039003e)) (q (w 0x15b4131836b014a 0x1734020824304b2 0x72c0a080250072 0xc405b802108da) (w 0x185418f80588053 0x5c0be87b706ae 0x1c540e481910eda 0x13e431188af0df2))))) (q (q (q (q (w 0x19417f86890dce 0x7bc37086db0596 0x2a2c4988aa50c52 0x108421188ff17c2) (w 0x84400c855104aa 0x12e4121800712ea 0x72c0a08025003e 0x2dc2bf802108da)) (q (w 0xc404380290aea 0x7d400d81628073 0x2dc65486370432 0xe404380210062) (w 0xc1c0428a088073 0x1db466e86f9058e 0x194305800b115e 0x7bc36d86dd0596))) (q (q (w 0x2f8454589310c52 0x154412a842311fe 0x7c25c89750422 0x15d423681cb0282) (w 0x8401880b70052 0xca2005c0870072 0x1a841a186a500e2 0x2c12182590ada)) (q (w 0x11b401480390b9a 0x7c01280210282 0x2e05b80310972 0x1dfc19b806d1389) (w 0x3940b2865309f2 0x264c35b86c30d96 0x155400fc3e1069e 0x524278851506f6)))) (q (q (q (w 0x2c01884b9010e 0x863a7875b016e 0x7a012c1fd0015 0x14541bd85550972) (w 0xc40438ca90282 0x1e4400fc0b70016 0x8da010c021004a 0x17241a48a7f0312)) (q (w 0x7fc13187670eb6 0x2dc01884b90016 0xaa412640258042 0x105c3ff83df0053) (w 0x1d9c2e483bd0f66 0x21c3ac836d0252 0x2c0a680310a2a 0x2c0fe8021004a))) (q (q (w 0x1c4a01cc74f004b 0x172400582010182 0x84012879d0072 0xffc1cb83ae8043) (w 0x1bcc0e48ae301e6 0x6cc12d81ff05fe 0x330419784a90efe 0x21ec45f868f0ca6)) (q (w 0x1b0c36286cd0d96 0xd9409982ff0d6e 0x52428a837b0972 0xc4043800b0aaa) (w 0xc640684025816e 0x1d9c05685c9077a 0x144c3ac812906da 0x21c00585550292)))))) (q (q (q (q (q (w 0x53401280b70062 0x2c0fe800b004a 0x194c19e874e804b 0x2dc09982ff0d96) (w 0xc4043800b0aaa 0x1e3c09480e88073 0x50410085130e26 0x1e7401c85c90e9e)) (q (w 0x155405b8021004a 0x8604380310016 0x82012c4f9174d 0x201201cc76700ba) (w 0x8401c801f0f0a 0x842518766803f 0x45c5094041803e 0x16c3fb404f8692))) (q (q (w 0x201402b8055009e 0x155458a87c50f52 0x104654801f0042 0x2dc0058031010e) (w 0x13c1008262809f 0x7e005801f0082 0x2da000c0011969 0x2c28a837b004a)) (q (w 0x3da012c031010e 0x601e8001026a 0x4cc17f81190d95 0x1fdc1b682868083) (w 0x1041318b150252 0x5041008ca90a26 0x2dc010801f0072 0xc4043800b0aaa)))) (q (q (q (w 0x24940c58496803f 0x2c2aa80b70062 0x86043801f0aea 0x249201cc1c70f11) (w 0x9c3d4404f994e 0x24945c985e700fa 0x25d410886290aa2 0xe43a78149052a)) (q (w 0xdec2aa80b70972 0x15d4018800b0a2a 0x1a92013c087003e 0x15542b08be507d2) (w 0x2da01cc5750afe 0xc40058555009e 0x1d4043801f0aea 0x16fc013801f0eb2))) (q (q (w 0xcfc0054027804e 0xf64158404f804e 0x843ad82450386 0xea40b288bf0ca6) (w 0x1b0c36286cb0732 0xa7419384250246 0x8643ac870f06c6 0x2dc25c80390ea2)) (q (w 0x2c28a837b0aaa 0x9c043801f0062 0x34fc0054021809e 0xe72013c0270e1e) (w 0xc740138925042a 0x155405b804f0042 0x7c2ba80310016 0x8e43ad4021810e))))) (q (q (q (q (w 0x2c05b874f0422 0x9e0108087003e 0xe641d4807f0e1d 0x1bcc3a8825d0002) (w 0xe740da85650d8a 0x6d42128925042a 0x2dc25c8021004e 0x2c28a837b0aaa)) (q (w 0x21c00f85750062 0x40fe8d108003 0x4ac67240218016 0x5ac3d4834f000a) (w 0x843c7879102d2 0x21c65481fd0106 0x2c0188001016e 0x17bc01540218686))) (q (q (w 0x19401d83070cce 0x2f84545860b0596 0x14541bd8215088e 0x72c0a0801f0aea) (w 0x2c01880870002 0x5540104027816e 0xa4c4578bfa8057 0x9c3008a8b0db6)) (q (w 0x15d4058802b042a 0x8401c80010282 0x12e4005837b003e 0x21c0188515016e) (w 0x9c10084d8804f 0x8445080010016 0x199403087a88043 0x8041cc87130682)))) (q (q (q (w 0x15d43c782b7007a 0x12e46608ca903fa 0x50436288bf059a 0x1b2c3298d7f0496) (w 0x155405b80211426 0x1454005837b010e 0x9e000801f0062 0x186415a839918b5)) (q (w 0x10c01b819302fa 0xe440e5809701be 0x188c0a58215041a 0x1ab409c8cc10d9e) (w 0x50436288bf059a 0x1b2c32980250496 0x155400080211426 0xdec00f80270072))) (q (q (w 0x145405b84b90016 0x1aa012c0870062 0x1c6c1cc83410cca 0x330436786110396) (w 0x50436288bf059a 0x1b2c3298d7f0496 0x155400080211426 0xdec00f80270072)) (q (w 0x145405b84b90016 0x9e01280870062 0xae00582010001 0xac38d803d004d) (w 0xdec2aa84b9004a 0xc4043800b0a2a 0x9605b80010282 0x76c128800902ed)))))))) (q (q (q (q (q (q (q (w 0x1b3c30881cb0082 0x22fc1668d4f0d5a 0x50428a837b0d8a 0x84509801f0496) (w 0x155405b80010062 0x9418e80870016 0x124c1b683328013 0x9418e80090056)) (q (w 0x85445f8d4f04ae 0x84509814b0d8a 0x7c000814103fa 0x2dc018800b0aaa) (w 0x170c3e74001810e 0x2600087650ece 0xfec63e813d0bbd 0x279c50d8b630a46))) (q (q (w 0x1a3c47984f507f2 0x21ec2f488af0ca6 0x1b7436f818111be 0x59c0f186d50db6) (w 0x1d6428a84b5073e 0x73c3b287510de6 0x90c004857f0aea 0x405b80b10d4e)) (q (w 0xde43ad4009810e 0x90c2e182290212 0x18143b387590e1e 0x2404380010eca) (w 0x12d460882428017 0x73c30287590e1e 0x2dc004800b0aea 0x1dc43b34009810e)))) (q (q (q (w 0x1bb200fc7630002 0x8600f80870556 0x84012c7750e9d 0x7a404340218002) (w 0x8600f80210e1e 0x1642013c1a10ec9 0x1244f2402b8b92 0x44d680248063)) (q (w 0x43514027804e 0x9e01380378252 0x1c4a01cc0f5084d 0x4100803b833a) (w 0x1dea013c9ad004e 0x40ce82430342 0x1d8a013c037004e 0xe44015403d8712))) (q (q (w 0xae00087670f06 0x2dc04388b7064d 0xdc131808906c6 0x804015c11f0056) (w 0x1092020c03704c6 0x1c3a021c4b50822 0xa143a74049806e 0x116c02080870092)) (q (w 0xe943884049806e 0x1d8a00ec221003a 0x2dc006804f85d6 0x1c3c01580490002) (w 0x1dac161400d806e 0x14e17582088057 0x11c401b85550085 0xeb404380b7001a))))) (q (q (q (q (w 0x402480530082 0x9c3ac800d804e 0x21c4e880b68083 0x80411e871a8087) (w 0x104013800d0002 0x1d9c1e2801c801b 0x4b200ec001001a 0x297c279849f0022)) (q (w 0x182418684210952 0x4043862f0c62 0x22fc10b80b71982 0x1b0c1cc83a90d8a) (w 0xd8c1938425124a 0x12d423481e50aaa 0x21c00e8575016e 0x6e4387800d0002))) (q (q (w 0x13c006800114a6 0x8f43bd40118002 0x442b080010e9e 0xd240c787a88023) (w 0x1b0c0b281230f22 0x11a00ec6c5108a 0x7414d816900fa 0x11e10487988083)) (q (w 0x172413182d30f39 0xb4a024c16d03a6 0x4006804f82da 0x2114021804080a7) (w 0x21c09185550d8a 0x5b40e985cf008e 0x14c0138001001a 0x1062ed801103fa)))) (q (q (q (w 0x1b0a021cd111425 0x1b1405e83910082 0x21c2aa80530086 0x80402484b508e2) (w 0x74c2e78047016e 0x7f4000800d02da 0x17f2020c0270022 0x18940628207032e)) (q (w 0x7f40208713048a 0x40b681230402 0x6aa008c011001a 0x443ac404181ba) (w 0x13c3c74043804e 0x10c10081fd0e36 0x9c000800d0022 0x462e681d2801b))) (q (q (w 0x1c9c05980010d4d 0x57a021c00d006e 0x22c05b81fb053e 0x1a9c016800d0b9a) (w 0x1d6a024c0010086 0x15d4109870f04ce 0x2dc353802d096a 0x40438037079a)) (q (w 0x1260218049036e 0x7ec3b387830021 0x12413186a7005a 0x10e0008043006e) (w 0x1c6c00086a710c1 0x10c00687f5006e 0x10c0138759004e 0x90c155813b001b)))))) (q (q (q (q (q (w 0x992013c0010d4e 0xaac190879105c2 0x15fc00083e90b5e 0x1afc1068425094e) (w 0x1a3c2ba839f08e2 0x341ad8a130d9a 0x21c0138555016e 0x10e000815e806f)) (q (w 0x10c5868279008d 0x1b14106884f006e 0xadc2388a130d7e 0xc74013855506b6) (w 0xe7c0438575016e 0x155415b4027801a 0x3405b80090042 0x860438575063a))) (q (q (w 0x2e1c4014027804e 0x340138727010e 0x2345e18472806f 0x130425782b70dde) (w 0x21145248471084a 0x284c2ba839f0d8a 0x155405b802106b6 0x84100800d010e)) (q (w 0x7da013c027006e 0x228c38e40378002 0x1b6c4578903090e 0x12d438a81670daa) (w 0xa7c01b821d0992 0x158400680870aea 0x9c353802d0116 0x7ec05b80210002)))) (q (q (q (w 0x8401386a7005a 0x1d8441640218002 0x9e39380210002 0x222443e81511941) (w 0x84416800b09ba 0x340138001063a 0xe8413880868087 0x3402181090112)) (q (w 0x840d64027804e 0x170c25840438002 0x9c00080430093 0x9c353802d03f6) (w 0xc74010800b0002 0x9e0fe800b801a 0x1b0c0b2802112cd 0x341ad84690aca))) (q (q (w 0x21c0058555016e 0x212c00087610087 0x1144fe404f8042 0x5642478625000a) (w 0x193c33a81990da2 0x13c100800a808b 0x15e64b887c80a7 0x16600581ff009d)) (q (w 0x1640b680570089 0x27d400080530086 0x11a42b286c5108a 0x155405b800d06b6) (w 0x10e02780870016 0x34000877106f9 0x259a022c0430042 0xd6c50986c302ca))))) (q (q (q (q (w 0x10c00f80870aaa 0x2c05b800d0042 0x171c13c817a809f 0x11c0278783008a) (w 0x10c00f8001004e 0x2e005831d0042 0x1fdc39480171059 0x861b0871a803f)) (q (w 0x9e08981210ad1 0x5b433a809f0061 0x1c6c000875d0002 0x102018c00b006e) (w 0x484312805f02fe 0x81a01bc16d0226 0x13340c181ab01c6 0x16bc0b683ef018e))) (q (q (w 0x7fc00080248083 0x10e01882010062 0x116098808b01d5 0x43538019036d) (w 0x10c0068765010e 0x1a9c00c404f8062 0x9e013824480a7 0xc4000819d09b9)) (q (w 0x362027c04f0086 0x21c005800100a6 0x10c018804f001a 0x10e0b68d568063) (w 0x401d82010049 0x964d6800b0e6e 0x9601280010475 0x427383c70cad)))) (q (q (q (w 0x2dc1098d008077 0x2892027c031001a 0x1e0c01d8acd0ed6 0x1d4c02787670b86) (w 0x67412181310e1e 0x1d9400b81b70002 0x2b34015404f804a 0xae2e187830076)) (q (w 0x84c5a7403b8002 0x6dc027803b0ece 0x90c01880b70eca 0x940008087033a) (w 0x67412181fb0077 0x1c9a027c0250002 0x94000804f06c2 0x1a24641871c80a7))) (q (q (w 0x7c25a83a703e2 0x34027821d0e2a 0xec0a280310016 0x2dc000819d0486) (w 0x14c0228131002e 0x14c0158087004a 0x439c401f8002 0x7ec010401f803e)) (q (w 0x1a9c016800d0012 0x2c012801f0fea 0x84c5c440218002 0x21c06c80310aea) (w 0xb40068009028a 0x9400f87f50d4e 0x8405b80010016 0x1fdc5b684b08013))))))) (q (q (q (q (q (q (w 0x400f87f50012 0x10a4000c0250016 0x12f410a88fe8013 0xc6436882c48017) (w 0xa8a006c0010436 0x614000401f879e 0x36c23e87988043 0x1b2c277865308a2)) (q (w 0xa2423d841301ca 0xd3c2ba861b0f12 0x43c883e10486 0x109423b8798804b) (w 0xdc411784a718ba 0x9413785330902 0x90c30d874f069e 0xb62012c0010f22))) (q (q (w 0x96012802b86da 0x1d5c097811d0629 0x1e24427877d06e2 0x186c4cb82350d8a) (w 0x72c12184770f22 0xc600084bd0e9e 0x3241e082750665 0xc41b683cf003e)) (q (w 0xd8401283b90f32 0x96000879d05c6 0x2018c86b0001 0x9bc000403b891a) (w 0x13e22c8000808b 0x2029c4430001 0x138400040578882 0x16e004826880b3)))) (q (q (q (w 0x202fc2730001 0x10fc00040618916 0x196267800080c7 0x2035c0091475) (w 0x2854000406d93fe 0x1ce431800080e3 0x203ac2750001 0x314c000407998a2)) (q (w 0xce019800080f7 0x203fcad30001 0x24bc0004081816a 0x21623f80008107) (w 0x2043c47d0001 0x1204000408d8efa 0x25e6318000811f 0x204dcb6b0001))) (q (q (w 0xc2c000409f8dca 0x29e0048680814b 0x2058c1250001 0x27a400040b584ee) (w 0x2ee2998000816f 0x205ec1530001 0x1b2400040c19896 0x31617980008187)) (q (w 0x2063c15b0001 0x8cc00040cd8346 0x26004804c81a3 0x200ac0150001) (w 0xb24000404d845a 0x356147800081a7 0x1e92000cd4d0001 0x960128169185a))))) (q (q (q (q (w 0x15ba057c2a9015d 0x940168085013e 0x1d8c57289b4804b 0x5ec3a7409f95ca) (w 0x3761da84b081b3 0x12046c0c30119 0x1dec01240bd817a 0x37e18c80c08187)) (q (w 0x26a02ec05d01b1 0x30a018c0b50062 0x1cc018405d80ba 0x30c02e82430632) (w 0x16416140318ef6 0x159c250808080bb 0x15ac610856f08a2 0x57a018c031010a))) (q (q (w 0xc2040c3e9161a 0x334002409b86c2 0x30e25e8b3c816b 0xd4c04f87630aca) (w 0x155405d81c70106 0x2ee0fe875b0422 0x179c1f08331132d 0xac0fe875b0aea)) (q (w 0x23fc36a86db10e2 0x26c10880bb094e 0x9205dc0250062 0x1f0a05dc0bb0096) (w 0x1a3c1d38c83011a 0x2041f486df02be 0x844138803004a 0xc401580bb105a)))) (q (q (q (w 0x13618c804c8043 0x13bc2538af1152d 0x13414484510106 0x1362ba8803010e) (w 0x1141b8808f0335 0x2a2c17b82ff0f86 0x15d4018804d104e 0x8440158765002a)) (q (w 0x2ec41680250042 0x82c07e40218062 0x26c0188319015a 0x5cc01840258042) (w 0x93403a83330192 0x7c1e781290782 0x84018802506da 0x1654038805c8043))) (q (q (w 0x860108319043e 0xc4010832d05e1 0x8404288988043 0x8645dc40218062) (w 0xae25e8500804b 0xc606d84bd1121 0xdcc05283c313f9 0x23c2e780a9061e)) (q (w 0x7e40708a3c809b 0x1b202ec3b30786 0x87c15e85910762 0x164363406d8b92) (w 0x1c6059841c80b3 0x16a03ac8a30f21 0xb3c00783091ab2 0x32940d7806f02ce)))))) (q (q (q (q (q (w 0x19b434386d510d2 0xa343c883e11146 0xe7c1ad8575011e 0x57a007c0210f1e) (w 0x11dc1f48be5097a 0x15d42aa800f0a2a 0x16e3a780210f1e 0x1e641a484770ac9)) (q (w 0x16c026801d0f22 0x1c4010878f0e9e 0x84200404d8aaa 0xaac0fe86ec80b7) (w 0x134037c0710042 0x2060ec87a8809b 0x134041c377017d 0x1362228071023a))) (q (q (w 0x4740b680810489 0x83427780028103 0x194c0cf807d06d2 0x1b14365884f0cf2) (w 0x1e6425e874f023a 0x74046c39f06b6 0x2043c883490aca 0x1e3c3a7879908ee)) (q (w 0x7630d83b90042 0x88c10186f50005 0x17a44b8807d0007 0x1d8c040802b0db6) (w 0x47400e805b06b6 0xae00e81fd0772 0xf040f0805d0621 0xac1e7844902be)))) (q (q (q (w 0xee408e8021003a 0x1c4026844502d6 0x1e3c0438074803b 0xae3ce85750042) (w 0x1e641f4803102bd 0x1b0c2ba839f0056 0x1e3c3ce874f0d26 0x155400e87890042)) (q (w 0x105429786608057 0x19641c883db0702 0x40442e886f0966 0x173c13c815f041a) (w 0x15d43c38515010e 0x1b1442786c310f6 0x843c7874f0d26 0x1fea026c5550f12))) (q (q (w 0x12f428480ed09f2 0x1e441b081cb04be 0xac0268799149e 0x1b2c0b2884f0ca6) (w 0x1a4c1af86c30d8a 0x1d3c3c4857508f6 0x1e3c3c386f70f3a 0x155400e80710042)) (q (w 0xac025806f0057 0x1d8c0618142809b 0x10040fe85550ea6 0x841b0821105ca) (w 0x20a421e836080b7 0x1f1402a835f0b6a 0x13402d87f70f52 0x7403880210056))))) (q (q (q (q (w 0xc42a381b08057 0x1e641cf8081011a 0x1e3c3ce874f0f12 0xac1dc801d0042) (w 0x22d420d403180e2 0x10041ad839f03fa 0x10f2026c0070422 0x1fdc3e2882906b6)) (q (w 0x840188081009a 0x7401583b9013e 0x76015811b00e2 0x103c1f482150f9d) (w 0xd6c1cf851508ee 0x1e3c3ce874f001e 0x3e00e80710042 0x10041ad809110bd))) (q (q (w 0x842ba8213074e 0x3e00e800f0096 0x8543cc8477081d 0xeb41a483610afa) (w 0x1e3c3ce874f0f22 0x35d44d7402b8042 0xeb442e86db0bd2 0xc610784010122)) (q (w 0x3c01583610096 0x3e00e80710042 0x3514015c21506c1 0x1e241ad857508f6) (w 0x843c7879d0e9e 0x24468e40558aaa 0x260420086db06b6 0x1541b0820f0096)))) (q (q (q (w 0xac20740558042 0x1e241d6847b06be 0x843c7879d0e9e 0x84018823c8057) (w 0x154015804b0056 0x3e00e8071001e 0x1b144278d5d06c1 0x186c3c883490aca)) (q (w 0x1d3c1dc879908ee 0x1e74010878f075a 0x12f40f5854e8057 0x10042b181fd0ec6) (w 0xd8406483b9009a 0xac025802b0042 0x113c038801d001e 0xd6c6b98050801f))) (q (q (w 0x8410f8d20803b 0x2f2007c00f0057 0x31c031404b81a6 0x3c086404d80be) (w 0x200a02ac36100a3 0x254001405b801e 0xbd441384bd0a9e 0x28bc0b583b910b6)) (q (w 0x1d9409f805b068a 0x3c3fa82430422 0x4a404140038042 0x17c00d806280b7) (w 0x23c010805b0156 0x154001826d0e5e 0xe028800f105a 0x3c01080930fe9))))))))) (q (q (q (q (q (q (q (w 0x14623c83f08037 0x209c1dc82110035 0x843fa839f00a2 0x20b400187c300aa) (w 0x6e00787650486 0x1fea02dc2270829 0xc0c27c84f302ca 0x2a2c55286d505f6)) (q (w 0x12f41a3857511fe 0x209c08d81cb08f2 0x1eb4384880300b6 0x1f0c00380210fea) (w 0x1543bd82110eca 0x3c121882d0006 0x2f3c401405b8036 0x16c04880c90aea))) (q (q (w 0x1f0c01087f50ef6 0x90c02a82110006 0xac00d800f105a 0x16441d880728007) (w 0x113c001400f8b1e 0x21402680128007 0x2bc01340138006 0x4c001808b0446)) (q (w 0x15ba009c00311be 0x15ac2e6802106fe 0x6e0098003010a 0x159c15d84a100fd) (w 0x6c013cbf908a2 0x842b5856f0026 0xf2a009c003010a 0x84c2a5401b8042)))) (q (q (q (w 0x201408483788057 0x6c1d0802b0e52 0x4c01088df168a 0x15ac0d480d1005a) (w 0xc042856f0686 0x1c6c00c87f28037 0x13600180210116 0x32a015c3a10055)) (q (w 0x2d14026802b007e 0xb400985610042 0xd0c2b581a901a2 0x9c00180850ade) (w 0x842b5856f0036 0x25c3028003010a 0x6fc10340038006 0x1e43cc401381fe))) (q (q (w 0x91200dc4a7097a 0xa010c11d0c82 0xd9a013c2231aae 0xbdc37082a50c22) (w 0xcc14580028057 0x136038810c807f 0x2ab202ac0030816 0x15418c80ad037a)) (q (w 0x19c4283405b8006 0x1d6437680670d8a 0x1d3c1a7821300b6 0xc02a80270eb6) (w 0x1760fe879080b7 0xc232840f069e 0x7f400d800c80bf 0xe9c02e834f0836))))) (q (q (q (q (w 0x33a006c00308ca 0x3400dc20d042a 0x242338046801b 0xd3c4cb801d0d8a) (w 0xe9c3c387910f1e 0x11941d3805f03fa 0x16c006801b0006 0x226c02a8027051a)) (q (w 0x2602a80250006 0x314295838b07ad 0xdc41db807900f6 0x14dc5958402801b) (w 0x1e403d82f70a6a 0x21ec3478a1b104e 0x21741f086d50dbe 0x90c10983a70aea))) (q (q (w 0x1ce4001401b8006 0x1140258056803b 0xac583404b81be 0x12c09f87570396) (w 0x5400d800d104e 0x84c1d3804506e2 0x72006c2430eca 0xe9c47d82b3027e)) (q (w 0x260c2f486db0426 0x1d9400687f5002b 0x2440186050486 0xc1458055004e) (w 0x36222882c8013 0x2602a80250012 0xfaa00dc28b0065 0xfc109803b0dda)))) (q (q (q (w 0x1c72015c0270012 0x28bc38d403383f6 0xcc1f582131082 0x2401d803f0056) (w 0x1814016402b804e 0x22015c0090056 0xfaa00dc0030036 0x424004803b0142)) (q (w 0x6c3fb80890742 0x4013802b0e52 0xa6412140018012 0x2c416b4009904e) (w 0x2e41c282908037 0x2a418780611366 0xae0008377004e 0xa2c01589b7008d))) (q (q (w 0x279a00dc0030036 0x71443d8a1b0072 0x2a9437986d5039a 0x85425e831b0016) (w 0x15d4013802f016a 0xc00d845d09ea 0x85425e8a948017 0xa9404e82f7016a)) (q (w 0x114145800b0e5e 0x15d40008377004e 0xc00d845d09ea 0xc418d874e8017) (w 0x6c00586a3042a 0xc0008129004e 0x30406980048017 0x1d94413831b019a)))))) (q (q (q (q (q (w 0x1600183190162 0xc413828b0055 0xcd453887648037 0x21ec50d880310be) (w 0x13d442e86d50bb6 0x1fd41d680910036 0x2c1218213000a 0x154013855b0aea)) (q (w 0x32435140058006 0x6e013800b8252 0x15400280010015 0x20b2002c605004e) (w 0xae0028729021e 0xac01280050019 0x149a000c00102c2 0x1c72002c3950396))) (q (q (w 0x3e2006c79103fe 0x87c0074025846e 0xc27a8004801f 0xc21c8000800b) (w 0xa608a80288003 0xae25e82111529 0xdc1aa80a30081 0x1ae43c8402f809e)) (q (w 0xc600182430f12 0x84c207805f18fd 0xde00182a7074e 0xe63e286b91009) (w 0x401881f7006e 0x414150403b8006 0x18ec33e899b0216 0x13ec01783a70426)))) (q (q (q (w 0xa041f0892109fa 0x209c40184631752 0x1c243d6882d0f86 0x4018855b0076) (w 0x40e3402f8006 0x8611180208077 0xfe00186b91002 0x1ae401f80371009)) (q (w 0xc00080310076 0xe8c17c8aea806f 0x41411f403f898e 0x18d40108ab90c76) (w 0x13f427d803f05da 0xa041f089211336 0x15d410884631752 0x20b43e188271006))) (q (q (w 0xc401780370f5a 0xc2ad8001009a 0xbe5cf88028043 0x5bc01bc1fd0131) (w 0x8443a80030002 0x1faa010c0030002 0xfe3fa87b70d72 0x8600180010042)) (q (w 0x35445c8b4b01cd 0x1ac3cc82370b8e 0xc000816f014e 0x41fe87c08083) (w 0x1ae41fe8800808b 0xdc022c003008a 0xde00180010082 0x49a020c2db0005))))) (q (q (q (q (w 0xdc3e18803173e 0xfc00180210002 0xc2010c0030002 0xaac20740318002) (w 0x4153835b073e 0xc400080390006 0xc6001802100e2 0x20b412182df0012)) (q (w 0x1f0c01780310042 0x2600180310002 0x143a74031808a 0x1bdc00c87130ec2) (w 0x176c12986cb0ca6 0xd6c33886c308ba 0xde001855b09ea 0xe600081ff0e29))) (q (q (w 0xdc01c8b9f0019 0xc01080090062 0x7240788ae2801b 0x12b40e683d3075e) (w 0x33cc2938077097e 0x13d40c682ff14fa 0x1d4a01bc0030ab6 0x1d8401b86f9000a)) (q (w 0x1a3c3298253001a 0x1b2c2ed887b0caa 0x117433886c30d9a 0x41ad803109ea) (w 0xc00480210ab6 0x241fe8826800b 0x143e1802f000a 0x215a002c0030002)))) (q (q (q (w 0xf5c081811d0d1e 0xedc28183870d9a 0x1e243cc83650826 0x415385570f3a) (w 0x119c4db40098006 0x2600280710012 0x244138467021a 0xafc0384009800a)) (q (w 0x2d32006c009000a 0x24006882708ce 0x36c00e4009800a 0x1d3c0d886cb0ca6) (w 0x155c000879d0f12 0x41c41b400d8006 0x1b0c362884f003a 0x9c01d83650362))) (q (q (w 0xc0048557001a 0x1ac40208790801b 0xd9417f81cb0a4e 0xc22e87890e9e) (w 0x2b8c12785268043 0x1b34365868f0ca6 0xec1b282ff0362 0x4dc1ed84ef0042)) (q (w 0x341da80dd02e2 0x14000855708ba 0x1ca006c0030012 0x87c15e8591086e) (w 0x14400e4021876a 0x1f0c01383a70eca 0x34121882d0002 0x1400680210012))))))) (q (q (q (q (q (w 0x26036879c800b 0x1d4c1a983930ce1 0xf40018001001b 0x95c1578052803b) (w 0xe6c14b81d70a76 0xf6c20b841905ee 0x195447f84a7071e 0x1b143668391109e)) (q (w 0xd4c1408565081e 0x410882a70ea6 0x173c00e81290aae 0x1d9c00187630e9e) (w 0x1c400687630996 0xc00280010eb6 0x1e441d580d6801b 0xc00087890aea))) (q (q (w 0x2200ec00d03fa 0x14006801d03fa 0x2e00580fa8013 0x14004801b00e1) (w 0xc108831a8013 0x242be8826801b 0x20b200dc04d000a 0x1724007401d801a)) (q (w 0x1d9400d823d003a 0x241218005009a 0xf3c005804c8013 0x1c92002c0050012) (w 0xb4004c08b029e 0x2104021400b800a 0x2c01a87150f72 0x1401680010092)))) (q (q (q (w 0x6438e400f8006 0x2c0078019973e 0x238c34d400f8006 0xc27a80071732) (w 0x6c5a680348037 0x1401687b907c2 0xc005800f0002 0x3e001800b0032)) (q (w 0x1200cc5c30049 0xf34002401b8342 0x2d1c3dc401d801e 0xeb442e86db0bd2) (w 0x6c3db801d0426 0x3c01680690f8a 0x6e0008715000a 0x6c3a9800d10e5))) (q (q (w 0xb42b0800104fa 0x86c008401b800a 0x1132008c005001e 0x279c07a84270046) (w 0x7142ed887b1436 0xac65686d50606 0x15d410884bd0d36 0x13d4002802d000e)) (q (w 0x4400d800b08be 0x331c016401b8006 0x2dc23a401d800a 0x173402c821f1b22) (w 0xb400d801d03f6 0x1c3a00dc005001e 0x4400d8263001a 0x14016800f0016))))) (q (q (q (q (w 0x3e10986ec8017 0x4600180350195 0x44200dc23b0015 0x34007401d8ac2) (w 0x743f68800801f 0x5c016808b07c6 0x2c002801b04b2 0x3400c8010803b)) (q (w 0xb42b0801d0132 0x4002801b04b2 0x42006c0030016 0x340f6800f0872) (w 0x2c00b82590036 0x1401685610002 0x4c0b8400b8006 0x2c0d4808b026e))) (q (q (w 0x3610d8003000a 0x1c3c3a98407097a 0xb401380090426 0x12007c001000a) (w 0x144006401190c2 0x2400780110e2a 0xb401383a70002 0xf545604009800a)) (q (w 0x1d4c3ad87590502 0x9c00581a90002 0x140048017005a 0x543db400f8006) (w 0x9c01680010f72 0x3c0028009002e 0x4402887ce8023 0xe9c00481ed001e)))) (q (q (q (w 0x2c0d4802d0ac2 0x1d9a004c027000a 0x2c0d48009094a 0x7ec394400f800a) (w 0x14004802d169a 0x7042884009801e 0x5c409b8d830582 0x24045800d0052)) (q (w 0xc00580050352 0x361d684aa8013 0xd0c0138b45000e 0x1d6c14082590ada) (w 0x6843ac80010ea6 0xb400581a90012 0x1632007c003000a 0x5c4512840900ca))) (q (q (w 0x7c007876700b2 0x2c0d4856d0012 0x2e9438a400f800a 0x1400482590002) (w 0x2412c80328003 0x46002802d001e 0x1401681fb001d 0x4c006871a8027)) (q (w 0x1c00080110502 0x2412c81a1168a 0x15b41a18027005a 0xc002800b0352) (w 0x2412c800f0376 0x3028005005a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h84 h89 h91 h92 h93 h95 h96 h105 h107 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2444095 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4143 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1414 28),(R Z2458 u64 64),Z3439⟩,⟨Z446,Z1773,Z2676,Z3722⟩,⟨(R u75 (R u71 Z749 71) 75),Z2029,Z2832,Z3925⟩,⟨(R u93 Z1054 93),Z2276,(R (R Z3179 u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4159,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1531 93),(R u57 Z2493 57),Z3531⟩,⟨Z483,Z1860,(R u101 Z2729 101),Z3784⟩,⟨(R u96 Z798 96),Z2135,(R Z2880 u64 64),Z3954⟩,⟨Z1111,Z2342,(R Z3235 u64 64),Z4085⟩⟩,⟨⟨Z284,(R u96 Z1647 96),(R (R Z2592 u113 113) u122 122),Z3635⟩,⟨Z599,(R u101 Z1901 101),Z2770,Z3854⟩,⟨Z877,(R (R Z2196 u11 11) u41 41),Z2909,Z3974⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2369,Z3302,Z4110⟩⟩,⟨⟨Z334,Z1728,Z2654,Z3670⟩,⟨Z685,(R u101 Z1940 101),Z2796,Z3879⟩,⟨(R Z912 u84 84),Z2238,Z3052,(R Z3994 u84 84)⟩,⟨(R Z1231 u84 84),Z2388,Z3328,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2462,Z3491⟩,⟨Z453,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2684,Z3759⟩,⟨Z771,Z2034,Z2839,Z3933⟩,⟨Z1077,(R u101 Z2311 101),(R (R Z3184 u58 58) u64 64),Z4022⟩⟩,⟨⟨⟨Z161,Z4163,Z161,Z161⟩,(R u93 Z1535 93),Z2541,Z3568⟩,⟨(R Z488 u73 73),Z1868,Z2754,Z3791⟩,⟨(R u96 Z803 96),(R (R Z2141 u41 41) u58 58),(R Z2885 u64 64),Z3958⟩,⟨Z1124,Z2346,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4093⟩⟩,⟨⟨Z293,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z2616 u19 19),Z3645⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1908 37),Z2780,Z3861⟩,⟨Z882,Z2226,(R u57 Z2920 57),Z3978⟩,⟨Z1194,Z2373,(R u96 Z3306 96),Z4114⟩⟩,⟨⟨(R u7 Z340 7),Z1735,Z2658,Z3694⟩,⟨Z701,(R u37 (R u7 Z1971 7) 37),Z2802,Z3883⟩,⟨(R u91 (R u83 Z958 83) 91),Z2260,(R (R Z3099 u122 122) u123 123),(R Z3998 u84 84)⟩,⟨(R u28 Z1299 28),Z2401,Z3337,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1518,Z2477,Z3515⟩,⟨Z459,Z1821,(R Z2696 u84 84),Z3763⟩,⟨Z785,Z2055,Z2855,Z3941⟩,⟨Z1098,Z2329,(R (R Z3207 u122 122) u125 125),(R Z4026 u107 107)⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,(R u96 Z1539 96),(R Z2565 u58 58),Z3602⟩,⟨Z546,(R u37 Z1879 37),Z2760,Z3826⟩,⟨(R u65 Z843 65),Z2156,Z2896,Z3962⟩,⟨(R u7 Z1137 7),Z2358,Z3292,Z4101⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u123 123),Z3654⟩,⟨Z664,(R u37 Z1912 37),Z2786,Z3866⟩,⟨Z895,Z2230,(R u57 Z2927 57),(R Z3985 u84 84)⟩,⟨(R Z1203 u32 32),Z2377,Z3311,Z4119⟩⟩,⟨⟨(R u7 Z344 7),Z1753,Z2662,Z3710⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),Z2807,Z3897⟩,⟨(R u28 Z985 28),Z2264,(R (R Z3103 u92 92) u123 123),Z4006⟩,⟨(R (R Z1335 u89 89) u92 92),(R Z2434 u107 107),Z3372,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 (R u93 Z1527 93) 96),Z2485,Z3524⟩,⟨Z479,Z1842,(R u37 Z2703 37),Z3778⟩,⟨(R u96 Z794 96),(R u121 (R u105 Z2096 105) 121),Z2865,Z3950⟩,⟨Z1105,Z2335,Z3231,Z4030⟩⟩,⟨⟨Z261,Z1544,Z2583,Z3613⟩,⟨(R u75 Z573 75),(R u101 Z1891 101),Z2766,Z3830⟩,⟨Z868,(R (R Z2192 u11 11) u41 41),Z2903,Z3970⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2365,(R u96 Z3297 96),(R Z4106 u107 107)⟩⟩,⟨⟨(R u71 Z330 71),Z1723,Z2650,Z3663⟩,⟨Z675,(R u101 Z1934 101),Z2792,Z3875⟩,⟨Z908,Z2234,(R u57 Z3002 57),(R Z3990 u84 84)⟩,⟨(R u96 Z1222 96),Z2381,Z3321,Z4123⟩⟩,⟨⟨(R u71 Z368 71),(R Z1760 u97 97),Z2666,Z3716⟩,⟨(R u75 (R u71 Z736 71) 75),Z2022,Z2815,Z3915⟩,⟨Z1023,Z2268,(R u57 Z3111 57),Z4010⟩,⟨(R (R Z1339 u89 89) u122 122),Z2440,Z3386,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2459 u64 64),Z3458⟩,⟨Z447,Z1787,Z2678,Z3733⟩,⟨Z758,Z2030,Z2833,Z3927⟩,⟨(R u93 Z1058 93),(R Z2299 u41 41),(R (R Z3180 u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4160,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1532 93),(R u57 Z2497 57),Z3534⟩,⟨Z484,Z1865,(R u101 Z2736 101),Z3786⟩,⟨(R u96 Z800 96),(R (R Z2138 u41 41) u58 58),(R Z2881 u64 64),Z3955⟩,⟨Z1112,Z2343,(R Z3236 u64 64),(R Z4087 u107 107)⟩⟩,⟨⟨Z285,(R u96 Z1648 96),(R Z2593 u122 122),Z3641⟩,⟨Z612,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2771,Z3858⟩,⟨Z878,Z2223,Z2910,Z3975⟩,⟨Z1182,Z2370,(R u96 Z3303 96),Z4111⟩⟩,⟨⟨(R u7 Z336 7),Z1729,Z2655,Z3689⟩,⟨Z687,(R u101 Z1941 101),Z2797,Z3880⟩,⟨(R Z913 u84 84),Z2239,(R u28 Z3072 28),(R Z3995 u84 84)⟩,⟨(R u57 Z1245 57),Z2389,Z3331,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4148,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2463,Z3509⟩,⟨Z455,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2685,Z3760⟩,⟨Z773,Z2049,Z2841,Z3935⟩,⟨Z1087,(R u105 (R u101 Z2313 101) 105),Z3204,Z4023⟩⟩,⟨⟨⟨Z163,Z4164,Z163,Z163⟩,(R u93 Z1536 93),Z2544,Z3569⟩,⟨(R Z491 u73 73),Z1869,Z2755,Z3801⟩,⟨(R u96 Z804 96),(R (R Z2142 u41 41) u58 58),Z2888,Z3959⟩,⟨Z1126,Z2347,(R (R Z3262 u95 95) u123 123),Z4095⟩⟩,⟨⟨(R Z298 u69 69),(R u96 (R Z1656 u95 95) 96),(R Z2618 u19 19),Z3651⟩,⟨Z652,(R u37 Z1909 37),Z2781,Z3862⟩,⟨Z883,Z2227,(R u57 Z2922 57),Z3979⟩,⟨Z1195,Z2374,(R u96 Z3308 96),Z4115⟩⟩,⟨⟨(R u7 Z341 7),Z1737,Z2659,Z3696⟩,⟨Z702,(R u37 (R u7 Z1973 7) 37),Z2803,Z3884⟩,⟨(R u91 (R u83 Z961 83) 91),Z2261,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3999⟩,⟨(R u28 Z1302 28),Z2411,Z3339,(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1519,Z2479,Z3517⟩,⟨Z460,Z1829,(R Z2698 u84 84),Z3764⟩,⟨(R u96 Z787 96),Z2056,Z2856,Z3942⟩,⟨Z1099,Z2330,(R Z3208 u125 125),Z4027⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u96 Z1540 96),(R Z2566 u58 58),Z3604⟩,⟨(R u28 Z558 28),(R u37 Z1880 37),Z2762,Z3827⟩,⟨(R u83 (R u65 Z849 65) 83),(R Z2169 u122 122),Z2898,Z3966⟩,⟨(R u7 Z1139 7),Z2359,(R u96 Z3294 96),Z4103⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1672 1) 37),Z2647,Z3656⟩,⟨Z665,(R u37 Z1913 37),Z2788,Z3868⟩,⟨Z897,Z2231,(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z3987 u84 84)⟩,⟨(R u96 Z1210 96),Z2378,Z3317,Z4120⟩⟩,⟨⟨(R u71 Z363 71),Z1754,Z2663,Z3712⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1999 71) 101),Z2808,(R Z3899 u84 84)⟩,⟨(R u28 Z987 28),Z2265,(R (R Z3104 u92 92) u122 122),Z4007⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2435,Z3382,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 (R u93 Z1528 93) 96),Z2486,Z3525⟩,⟨Z480,Z1843,(R u37 Z2712 37),Z3780⟩,⟨Z795,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z2869,Z3951⟩,⟨Z1106,Z2336,(R Z3232 u64 64),Z4031⟩⟩,⟨⟨Z264,Z1545,(R (R Z2588 u113 113) u122 122),Z3620⟩,⟨(R u75 Z576 75),(R u101 Z1892 101),Z2767,Z3831⟩,⟨Z871,(R (R Z2193 u11 11) u41 41),Z2904,Z3971⟩,⟨(R u71 Z1165 71),Z2366,(R u96 Z3299 96),Z4107⟩⟩,⟨⟨(R u71 Z331 71),Z1724,Z2651,Z3665⟩,⟨Z679,(R u101 Z1936 101),Z2793,Z3876⟩,⟨Z909,Z2235,(R u57 Z3010 57),(R (R Z3991 u84 84) u107 107)⟩,⟨(R u96 Z1223 96),Z2382,Z3322,Z4124⟩⟩,⟨⟨Z386,(R Z1761 u97 97),Z2667,Z3718⟩,⟨(R u71 Z740 71),Z2023,Z2817,Z3918⟩,⟨Z1030,Z2269,(R u57 Z3116 57),Z4011⟩,⟨(R u28 Z1408 28),Z2444,Z3388,(R Z4140 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z4145 u107 107),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R Z2460 u64 64),Z3469⟩,⟨Z450,Z1788,Z2679,Z3756⟩,⟨Z762,Z2031,Z2834,Z3929⟩,⟨(R Z1072 u69 69),(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R u93 Z1533 93),(R u57 Z2499 57),Z3545⟩,⟨Z485,Z1866,(R u101 Z2742 101),Z3787⟩,⟨(R u96 Z801 96),(R Z2139 u41 41),Z2882,Z3956⟩,⟨Z1117,Z2344,(R (R Z3258 u123 123) u125 125),Z4089⟩⟩,⟨⟨Z287,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2594,Z3642⟩,⟨(R u93 Z628 93),Z1905,Z2772,Z3859⟩,⟨Z879,Z2224,Z2911,Z3976⟩,⟨Z1186,Z2371,Z3304,Z4112⟩⟩,⟨⟨(R u7 Z338 7),Z1732,Z2656,Z3690⟩,⟨Z697,Z1957,Z2798,Z3881⟩,⟨(R Z916 u84 84),Z2240,(R (R Z3073 u58 58) u64 64),(R Z3996 u84 84)⟩,⟨Z1288,Z2392,Z3333,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1500,Z2468,Z3510⟩,⟨Z456,Z1818,Z2687,Z3761⟩,⟨Z776,Z2051,Z2843,Z3939⟩,⟨Z1091,(R u101 Z2317 101),(R (R Z3205 u122 122) u125 125),Z4024⟩⟩,⟨⟨⟨Z178,Z4165,Z178,Z178⟩,(R u96 Z1537 96),(R Z2562 u58 58),Z3570⟩,⟨(R u91 (R u75 Z525 75) 91),Z1870,Z2757,Z3820⟩,⟨(R u1 Z817 1),(R u105 Z2144 105),Z2892,(R Z3960 u84 84)⟩,⟨Z1128,Z2348,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4097⟩⟩,⟨⟨(R u7 Z306 7),(R u96 (R (R Z1657 u92 92) u95 95) 96),(R Z2619 u19 19),Z3652⟩,⟨Z657,(R u37 Z1910 37),Z2783,Z3863⟩,⟨Z884,Z2228,(R u57 Z2923 57),(R Z3980 u84 84)⟩,⟨Z1198,Z2375,(R u96 Z3309 96),(R Z4116 u107 107)⟩⟩,⟨⟨(R u7 Z342 7),Z1750,Z2660,Z3707⟩,⟨Z704,(R u37 (R u7 Z1974 7) 37),Z2804,Z3885⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2262,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4003⟩,⟨Z1305,Z2418,Z3341,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1520,Z2482,Z3519⟩,⟨Z477,Z1831,(R Z2699 u84 84),Z3775⟩,⟨(R u96 Z790 96),Z2059,Z2859,Z3948⟩,⟨Z1102,Z2332,(R (R Z3209 u122 122) u125 125),Z4028⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u96 Z1541 96),(R Z2567 u58 58),Z3608⟩,⟨(R u28 Z560 28),(R u37 (R Z1888 u5 5) 37),Z2764,Z3828⟩,⟨Z864,Z2175,Z2899,Z3968⟩,⟨(R u7 Z1149 7),Z2361,Z3295,Z4104⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1678 1) 37),Z2648,Z3658⟩,⟨Z670,(R u101 Z1932 101),Z2790,Z3873⟩,⟨Z899,Z2232,(R u57 Z3000 57),(R Z3988 u84 84)⟩,⟨Z1212,Z2379,Z3318,Z4121⟩⟩,⟨⟨(R u71 Z366 71),Z1755,Z2664,Z3713⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z2000 71) 101),Z2811,Z3901⟩,⟨(R u28 Z988 28),Z2266,(R u57 Z3106 57),Z4008⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2436,Z3384,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4157,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 (R u93 Z1529 93) 96),Z2487,Z3528⟩,⟨Z481,Z1844,(R u37 Z2716 37),Z3782⟩,⟨(R u96 Z796 96),Z2117,Z2871,(R Z3952 u107 107)⟩,⟨Z1107,Z2340,(R Z3233 u64 64),Z4032⟩⟩,⟨⟨Z267,Z1546,(R (R Z2589 u113 113) u122 122),Z3632⟩,⟨(R u75 Z579 75),(R u101 Z1895 101),Z2768,Z3832⟩,⟨Z873,(R (R Z2194 u11 11) u41 41),Z2906,(R Z3972 u107 107)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2367,(R u96 Z3300 96),Z4108⟩⟩,⟨⟨(R u71 Z332 71),Z1726,Z2652,Z3666⟩,⟨Z680,(R u101 Z1937 101),Z2794,Z3877⟩,⟨Z910,Z2236,(R u57 Z3011 57),(R Z3992 u84 84)⟩,⟨Z1224,Z2383,Z3324,Z4125⟩⟩,⟨⟨Z440,(R Z1763 u97 97),Z2674,Z3719⟩,⟨(R u75 (R u71 Z742 71) 75),Z2025,Z2824,Z3921⟩,⟨(R (R Z1049 u5 5) u29 29),(R Z2270 u107 107),(R u57 Z3117 57),Z4012⟩,⟨(R u28 Z1409 28),(R Z2456 u64 64),Z3390,(R Z4141 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,(R Z4146 u107 107),Z35,Z35⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2461 u64 64),Z3470⟩,⟨Z452,Z1791,Z2681,Z3758⟩,⟨Z765,Z2033,Z2837,Z3931⟩,⟨Z1076,(R u105 (R u101 Z2307 101) 105),(R Z3183 u58 58),Z4020⟩⟩,⟨⟨⟨Z160,Z4162,Z160,Z160⟩,(R u93 Z1534 93),(R u57 Z2503 57),Z3566⟩,⟨Z486,Z1867,Z2753,Z3789⟩,⟨Z802,(R (R Z2140 u41 41) u58 58),(R Z2884 u64 64),Z3957⟩,⟨Z1123,Z2345,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4091⟩⟩,⟨⟨Z290,(R u96 (R (R Z1654 u92 92) u95 95) 96),Z2615,Z3644⟩,⟨(R u93 Z635 93),(R u37 Z1906 37),Z2773,Z3860⟩,⟨Z880,Z2225,(R u57 Z2919 57),Z3977⟩,⟨Z1189,Z2372,(R u96 Z3305 96),Z4113⟩⟩,⟨⟨(R u7 Z339 7),Z1734,Z2657,Z3691⟩,⟨Z699,(R u37 (R u7 Z1962 7) 37),Z2799,Z3882⟩,⟨(R u91 (R u83 Z954 83) 91),Z2241,Z3095,(R Z3997 u84 84)⟩,⟨(R u28 Z1291 28),Z2394,Z3335,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1517,Z2475,Z3514⟩,⟨Z457,Z1819,Z2690,Z3762⟩,⟨(R Z779 u32 32),Z2054,Z2850,(R Z3940 u84 84)⟩,⟨Z1094,(R u105 (R u101 Z2320 101) 105),(R (R Z3206 u122 122) u125 125),Z4025⟩⟩,⟨⟨⟨Z182,Z4166,Z182,Z182⟩,(R u96 Z1538 96),(R Z2563 u58 58),Z3601⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u37 Z1873 37),Z2758,Z3823⟩,⟨(R u83 (R u65 Z840 65) 83),(R u105 Z2145 105),Z2895,Z3961⟩,⟨Z1129,Z2356,Z3291,Z4099⟩⟩,⟨⟨(R u7 Z315 7),(R u96 (R Z1658 u92 92) 96),(R u83 Z2627 83),Z3653⟩,⟨Z663,(R u37 Z1911 37),Z2784,Z3864⟩,⟨Z885,Z2229,(R u57 Z2925 57),(R Z3981 u84 84)⟩,⟨Z1201,Z2376,(R u96 Z3310 96),(R Z4117 u107 107)⟩⟩,⟨⟨(R u7 Z343 7),Z1752,Z2661,Z3708⟩,⟨Z705,(R u101 (R u71 Z1988 71) 101),Z2806,Z3895⟩,⟨(R u28 Z981 28),Z2263,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4005⟩,⟨(R Z1313 u58 58),(R Z2430 u107 107),Z3353,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4154,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1521 u29 29) u32 32),Z2484,Z3521⟩,⟨Z478,Z1839,Z2700,Z3776⟩,⟨Z791,Z2061,Z2862,Z3949⟩,⟨Z1103,Z2333,Z3211,Z4029⟩⟩,⟨⟨Z247,(R u96 Z1542 96),Z2580,Z3610⟩,⟨(R Z568 u11 11),(R u101 Z1889 101),Z2765,Z3829⟩,⟨Z866,(R Z2191 u41 41),Z2901,Z3969⟩,⟨(R u71 Z1158 71),Z2362,Z3296,Z4105⟩⟩,⟨⟨(R u71 Z321 71),Z1712,Z2649,Z3661⟩,⟨Z671,(R u101 Z1933 101),Z2791,Z3874⟩,⟨Z907,Z2233,(R u57 Z3001 57),(R Z3989 u84 84)⟩,⟨(R u96 Z1217 96),Z2380,Z3319,Z4122⟩⟩,⟨⟨(R u71 Z367 71),Z1758,Z2665,Z3715⟩,⟨(R u71 Z733 71),Z2011,Z2813,Z3903⟩,⟨(R Z993 u19 19),Z2267,(R u57 Z3110 57),(R Z4009 u107 107)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2437,Z3385,Z4138⟩⟩⟩,⟨⟨⟨⟨Z87,Z4158,Z87,Z87⟩,(R u96 (R u93 Z1530 93) 96),(R u57 Z2490 57),Z3530⟩,⟨Z482,Z1857,Z2722,Z3783⟩,⟨Z797,Z2132,Z2875,Z3953⟩,⟨Z1109,Z2341,(R Z3234 u64 64),Z4033⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R Z2591 u113 113) u122 122),Z3633⟩,⟨(R Z598 u92 92),(R u101 Z1896 101),Z2769,Z3833⟩,⟨Z875,(R Z2195 u11 11),Z2908,Z3973⟩,⟨(R u71 Z1171 71),Z2368,Z3301,Z4109⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1727,Z2653,Z3668⟩,⟨Z682,(R u101 Z1939 101),Z2795,Z3878⟩,⟨(R Z911 u84 84),Z2237,(R u57 Z3013 57),(R Z3993 u84 84)⟩,⟨(R u96 Z1228 96),Z2385,Z3327,Z4126⟩⟩,⟨⟨Z444,Z1765,Z2675,Z3721⟩,⟨(R u71 Z746 71),Z2028,Z2829,(R Z3923 u107 107)⟩,⟨(R u93 Z1051 93),(R Z2271 u107 107),Z3158,Z4013⟩,⟨(R u28 Z1410 28),Z2457,Z3432,(R Z4142 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
