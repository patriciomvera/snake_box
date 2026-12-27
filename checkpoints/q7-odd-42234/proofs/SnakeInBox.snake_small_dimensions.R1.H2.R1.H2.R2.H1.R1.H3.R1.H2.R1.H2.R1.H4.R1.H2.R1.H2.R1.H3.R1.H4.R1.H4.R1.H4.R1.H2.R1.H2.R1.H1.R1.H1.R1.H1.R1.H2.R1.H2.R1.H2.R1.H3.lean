import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2311898 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16175161551) (lf 155653) (lf 155653)) (node (lf 3020234789) (lf 15033491552) (lf 3020234789) (lf 3020234789)) (lf 139101174472891) (lf 16443449557)) (node (node (lf 647215) (lf 1024060) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 125355600674856) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744817) (lf 14698586269)) (node (node (lf 100615985504407) (lf 3244303) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 15436873824) (lf 132504104607919) (lf 132504104607919)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 2214846491) (lf 3211615) (lf 2214846491) (lf 2214846491)) (lf 35737953558553) (lf 6376005711) (lf 132506789404841))) (node (node (node (lf 73733) (lf 1080992568866095278) (lf 73733) (lf 73733)) (node (lf 30239724199971) (lf 11275477032) (lf 30239724199971) (lf 30239724199971)) (lf 35738356211743) (lf 729173)) (node (node (lf 663569) (lf 8523595838) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 138550679928886) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 53332690034767)) (node (node (lf 119307817394327) (lf 3277083) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840803) (lf 139653681234026) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 55531981545509)) (node (node (lf 14966579355) (lf 11274616837) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 53331750412365) (lf 59380809351210))) (node (node (node (lf 1630343) (lf 16175145169) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 15302008932) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 5973286937)) (node (node (lf 12013707411) (lf 141304358772929) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 123158187999296) (lf 15906349229) (lf 15906349229)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 10404369013426501156891) (lf 3309867) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 32989107339300) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 106113677910169) (lf 15301640197) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559987) (lf 132505178579145) (lf 68726792478797))) (node (node (node (lf 9887797121271134814212) (lf 2023603) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751483038) (lf 14967070931)) (node (node (lf 83418980732527781374738436) (lf 3293443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433771) (lf 119860995244116) (lf 1433771) (lf 1433771)) (lf 117111747322053) (lf 53332622901280)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (lf 100617327796375) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 3615787041520735256611) (lf 10201653272) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311931) (lf 14295916739) (lf 130307900350637)))) (node (node (node (node (lf 9518817198302440767492) (lf 16175128751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 1884295) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 9002984002601856041108)) (node (node (lf 1695889) (lf 17249050861) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 16980386005)) (node (node (lf 819738705199775878) (lf 3178773) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132504104607913) (lf 139653010145376) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 15369789635)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 4362543145) (lf 423382350740144198) (lf 128108474212521))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 12483436602) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148527) (lf 6510288921)) (node (node (lf 1712273) (lf 17249067231) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 6644392003) (lf 8523620447)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388627) (lf 128107668906181) (lf 486445941139456068)) (node (node (lf 8191210140627843104918) (lf 12482723845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717040758936) (lf 62128917192783) (lf 15906726059))) (node (node (node (lf 79791760533807327459983364) (lf 132507057856689) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2066251531580122365960) (lf 15704662122) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 14161207443) (lf 141303419248833) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 131954281152576) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3244337) (lf 120409073885339) (lf 120409073885339)) (lf 32989107224596) (lf 120410282221763) (lf 8707908163813707907236)) (node (node (lf 123708011454621) (lf 15704342533) (lf 123708011454621) (lf 123708011454621)) (lf 105015911276699) (lf 8855446076609906966672) (lf 62129722662957))) (node (node (node (lf 1286277) (lf 1108019663920054450) (lf 1286277) (lf 1286277)) (node (lf 128105521160329) (lf 15436283928) (lf 128105521160329) (lf 128105521160329)) (lf 35738356260913) (lf 14698569883)) (node (node (lf 117108525703317) (lf 3178761) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 7822338331541218279556) (lf 15101321377)) (node (node (lf 270233571774644244) (lf 3162439) (lf 270233571774644244) (lf 270233571774644244)) (lf 7010591510958326464662) (lf 13758980293) (lf 62129454227497)) (node (node (lf 15235063971) (lf 12214919222) (lf 15235063971) (lf 15235063971)) (lf 68723570860077) (lf 981901281160872082) (lf 132507057823949)))) (node (node (node (node (lf 1204359) (lf 15772475599) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429847708) (lf 51682952757318)) (node (node (lf 1433759) (lf 16980549821) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 109963377180726) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 16980287693)) (node (node (lf 18143619768341) (lf 3162391) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497287824) (lf 138553766936676) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 48933703852103) (lf 15504007331)) (node (node (lf 6375596055) (lf 1105925) (lf 6375596055) (lf 6375596055)) (lf 466985) (lf 1712335) (lf 1049465172316979368))) (node (node (node (lf 1105927) (lf 62129655382064) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 13422960712) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705567) (lf 53332287332425)) (node (node (lf 3422724115) (lf 140204310257855) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 15436562490) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 6376087631)) (node (node (lf 7969822190145161576584) (lf 3309861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825623077) (lf 8560226109437932765320) (lf 486445941139210276)) (node (node (lf 35736342732825) (lf 13422362629) (lf 35736342732825) (lf 35736342732825)) (lf 33539064487963) (lf 62128917192777) (lf 1941613))) (node (node (node (lf 7379382255801213173892) (lf 679987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325256) (lf 16912621692) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 105015911309487) (lf 123159866572952)) (node (node (lf 1220629) (lf 1157563658807279808) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 120409073868947) (lf 3195197) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913945622) (lf 129207314768067) (lf 15638257891)) (node (node (lf 8265006124671490523280) (lf 16912449541) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 855787295844221082) (lf 5704933443) (lf 68726792429613))) (node (node (node (lf 1679517) (lf 138554908639444) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 139648178307096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064666533936) (lf 120410684874907)) (node (node (lf 1677910035) (lf 3178765) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446957) (lf 123159932829786) (lf 62126769446957) (lf 62126769446957)) (lf 1630279) (lf 15101206689)) (node (node (lf 1286299) (lf 3162443) (lf 1286299) (lf 1286299)) (lf 9076653869361651826838) (lf 1712333) (lf 7584161865)) (node (node (lf 12013887651) (lf 12886007872) (lf 12013887651) (lf 12013887651)) (lf 8389140541) (lf 48384216547348) (lf 139104127590605)))) (node (node (node (node (lf 1597587) (lf 17114652879) (lf 1597587) (lf 1597587)) (node (lf 1026915284316102788) (lf 17046757502) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356244527) (lf 51682550005782)) (node (node (lf 1187857) (lf 1040478) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 125356540198966) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 1135026967093543068)) (node (node (lf 3246879176145877778452) (lf 3326231) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 417827) (lf 16913318012) (lf 417827) (lf 417827)) (lf 3837319124235667931144) (lf 1876069)) (node (node (lf 12819112095) (lf 1089553) (lf 12819112095) (lf 12819112095)) (lf 4362543129) (lf 14966972615) (lf 59930565173323))) (node (node (node (lf 581639) (lf 17248952557) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 14630920282) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96114251527134608856891422) (lf 48933972287513)) (node (node (lf 3422773267) (lf 141304359002337) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 3309863) (lf 50031738740763) (lf 50031738740763)) (lf 3422855189) (lf 1663051) (lf 130307766132901)) (node (node (lf 87045020344130017658339344) (lf 14630469637) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205636650) (lf 123709085573321) (lf 62129722712109))) (node (node (node (lf 630801) (lf 2007251) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 100065759117336) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866527) (lf 423388398255423514)) (node (node (lf 1946361877) (lf 3219847) (lf 1946361877) (lf 1946361877)) (node (lf 12819243183) (lf 128656283091016) (lf 12819243183) (lf 12819243183)) (lf 117111478853827) (lf 1843297)) (node (node (lf 981886983818403986) (lf 3211583) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015777091751) (lf 1679437) (lf 135805324288167)) (node (node (lf 6644080675) (lf 1187847) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 679955) (lf 132507057873125))) (node (node (node (lf 385041) (lf 139654554501302) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 109962437656616) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 16980386011)) (node (node (lf 3691241495) (lf 3293453) (lf 3691241495) (lf 3691241495)) (node (lf 91882494649641645491191824) (lf 131956025983066) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12027628456416746422278) (lf 1859683)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 1941709) (lf 132506789404901)) (node (node (lf 2751766563) (lf 14228185172) (lf 2751766563) (lf 2751766563)) (lf 8389107741) (lf 14564368595) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 286739) (lf 16175161519) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 14564368533)) (node (node (lf 9961593105864873607174) (lf 8389492796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 15436415016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171377) (lf 16980336845)) (node (node (lf 100615985488019) (lf 3260687) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766697) (lf 128657893703776) (lf 106114751766697) (lf 106114751766697)) (lf 927851487757353094) (lf 7181459491)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 4362543159) (lf 5302214727) (lf 128108608430249))) (node (node (node (lf 172037) (lf 1144046262452601006) (lf 172037) (lf 172037)) (node (lf 10846892702916925472774) (lf 12214255633) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956087) (lf 5973385241)) (node (node (lf 1187977) (lf 17249067255) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 139650191573046) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 101715094462601) (lf 3178785) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 138554572243056) (lf 3959840787) (lf 3959840787)) (lf 128107668906183) (lf 59930430971941)) (node (node (lf 12819095703) (lf 11275378728) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 62127843434573) (lf 59380809154602))) (node (node (node (lf 1122313) (lf 16175145137) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1884177) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 123709622493385)) (node (node (lf 14161191059) (lf 141304224686305) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486564) (lf 125357211287616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 87421711769747) (lf 3326251) (lf 87421711769747) (lf 87421711769747)) (lf 32989107339284) (lf 12175328513094859710530) (lf 134705543946405)) (node (node (lf 123705863954585) (lf 15301910628) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 132506252353741) (lf 68726792478765))) (node (node (node (lf 1286289) (lf 1859795) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 119856968712216) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588483047582) (lf 14967070923)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 436900846807679008)) (node (node (lf 2214830101) (lf 3195205) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 7315529805) (lf 1908841)) (node (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 4094124077) (lf 14295916691) (lf 139104127639757)))) (node (node (node (node (lf 1204357) (lf 17114734799) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 15704342535) (lf 95119098552483) (lf 95119098552483)) (lf 864795044787617948) (lf 6376071191)) (node (node (lf 1302663) (lf 17249050813) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 139649252048936) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695665) (lf 15101239453)) (node (node (lf 819742003801809030) (lf 3195157) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7084346957107568115856) (lf 15436906596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453701) (lf 15369789603)) (node (node (lf 4228112411) (lf 3252619) (lf 4228112411) (lf 4228112411)) (lf 4362543129) (lf 14027448523) (lf 132506789159081))) (node (node (node (lf 1220741) (lf 62129722499121) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 12885426193) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148511) (lf 729161)) (node (node (lf 1204243) (lf 17249067199) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 119859250413626) (lf 7315234853) (lf 7315234853)) (lf 3615931174303144902723) (lf 6510338079)) (node (node (lf 7969714099905612644488) (lf 3178789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 128106595131529) (lf 486445941139456036)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 105565532782744) (lf 53331750395977) (lf 15772442827))) (node (node (node (lf 79791760605864921497911300) (lf 9445818463007429755056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325284) (lf 16107044881) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200686117047) (lf 123159866671304)) (node (node (lf 12013756563) (lf 1157564759124345056) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 138551351017536) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3260721) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 129207314784459) (lf 9003056068993060733092)) (node (node (lf 123708011454617) (lf 15704563818) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 1728595) (lf 68727060930637))) (node (node (node (lf 1417349) (lf 16980549861) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 128653061865496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260897) (lf 14698504347)) (node (node (lf 702645114753925252) (lf 3211529) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62125695688745) (lf 131955623329876) (lf 62125695688745) (lf 62125695688745)) (lf 8412634141899923931268) (lf 123710025179297)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651925158) (lf 1679563) (lf 7047258185)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 1744981) (lf 132507057823917)))) (node (node (node (node (lf 1335431) (lf 15772475567) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 16912449543) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135012671898615964) (lf 51682952757270)) (node (node (lf 1695903) (lf 16980484285) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 116560447045686) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 16980287645)) (node (node (lf 13745439023113) (lf 3211543) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (lf 44535120453641) (lf 15772442819)) (node (node (lf 6375858207) (lf 1089543) (lf 6375858207) (lf 6375858207)) (lf 466969) (lf 13893198023) (lf 1080992019110232232))) (node (node (node (lf 73735) (lf 62129386946608) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 14227767313) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 6510288981)) (node (node (lf 5570207763) (lf 17114587327) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 8523604059)) (node (node (lf 7969822190145161560200) (lf 3162407) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825623061) (lf 8560262138234951729288) (lf 128108474425541)) (node (node (lf 53328528777241) (lf 13422862408) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115755) (lf 101553310987325458780586000) (lf 62129722712165))) (node (node (node (lf 7379454313395251101828) (lf 6577340466) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750308872) (lf 17046683665) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 105015911309471) (lf 1794139)) (node (node (lf 1677893651) (lf 3162371) (lf 1677893651) (lf 1677893651)) (node (lf 279249568330498086) (lf 123158724870216) (lf 279249568330498086) (lf 279249568330498086)) (lf 97926090784102505085681668) (lf 1144037465621479582)) (node (node (lf 837756402579759250) (lf 3277117) (lf 837756402579759250) (lf 837756402579759250)) (lf 252231819058266134) (lf 981897982156300482) (lf 16577798375)) (node (node (lf 1335331) (lf 16912523388) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 5704933395) (lf 110016382146554406048989228))) (node (node (node (lf 1679533) (lf 17114783975) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 100066832859176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064666533920) (lf 999919527894007962)) (node (node (lf 2080579607) (lf 3195149) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 125358956118106) (lf 62126769446953) (lf 62126769446953)) (lf 4899528771) (lf 17248821409)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (lf 9076653868811560468630) (lf 15906513101) (lf 7584161833)) (node (node (lf 15235113123) (lf 13422362631) (lf 15235113123) (lf 15235113123)) (lf 68723839311917) (lf 396363501956268052) (lf 139104127590573)))) (node (node (node (node (lf 1597603) (lf 17114652847) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 1777753)) (node (node (lf 139273) (lf 1040446) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 15436529718) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 1135030265628426396)) (node (node (lf 3246879172297385738248) (lf 3162395) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 417811) (lf 17047535742) (lf 417811) (lf 417811)) (lf 3837319128084159971336) (lf 57731139264549)) (node (node (lf 14966595743) (lf 1187973) (lf 14966595743) (lf 14966595743)) (lf 3825541145) (lf 1695943) (lf 59930565173291))) (node (node (node (lf 1122439) (lf 16175177937) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 15033171985) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96114251527134608856825886) (lf 5973385241)) (node (node (lf 3025491222364862709779) (lf 141304359002305) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 15906250925) (lf 109964048269376) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 8523604047)) (node (node (lf 50031738707987) (lf 3162411) (lf 50031738707987) (lf 50031738707987)) (lf 4094107685) (lf 58829979623499) (lf 134705812644037)) (node (node (lf 87046200935750735069642768) (lf 14630821978) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279256166205636634) (lf 132505178595529) (lf 68726792478821))) (node (node (node (lf 368669) (lf 2007219) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (lf 140200551833775) (lf 51683154083866)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450159) (lf 131954818023496) (lf 1450159) (lf 1450159)) (lf 125907571876035) (lf 53332690018337)) (node (node (lf 1286173) (lf 3277119) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 5436448843) (lf 15504007335)) (node (node (lf 2886000675) (lf 1105937) (lf 2886000675) (lf 2886000675)) (lf 4362575931) (lf 6107586627) (lf 139104396091627))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 116559507521576) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 15101288605)) (node (node (lf 84022336846697872777953286) (lf 3326221) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 138553095848026) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 1286293) (lf 3178833) (lf 1286293) (lf 1286293)) (lf 3825655833) (lf 1695823) (lf 128108608659657)) (node (node (lf 3020202019) (lf 14630469639) (lf 3020202019) (lf 3020202019)) (lf 95509714830349899919622172) (lf 14295916741) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 548883) (lf 17114734823) (lf 548883) (lf 548883)) (node (lf 6778331173) (lf 15301927012) (lf 6778331173) (lf 6778331173)) (lf 139100906021021) (lf 16443416773)) (node (node (lf 1302673) (lf 17249050869) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 128654135607336) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 16980336797)) (node (node (lf 6715326495144419672198) (lf 3293455) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 131956428636256) (lf 132503030833321) (lf 132503030833321)) (lf 1035941177416278150) (lf 15504023779)) (node (node (lf 4228128799) (lf 3309933) (lf 4228128799) (lf 4228128799)) (lf 3825655849) (lf 6375989323) (lf 132506789388489))) (node (node (node (lf 303109) (lf 1144046262184165550) (lf 303109) (lf 303109)) (node (lf 10846928735012479320070) (lf 12215001142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823350956079) (lf 6510288969)) (node (node (lf 1319057) (lf 141304358953183) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 105565599039546) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550856883) (lf 139654083887216) (lf 12550856883) (lf 12550856883)) (lf 119310502125705) (lf 57731139018789)) (node (node (lf 14966579351) (lf 12214255621) (lf 14966579351) (lf 14966579351)) (lf 105565532897448) (lf 53331750412361) (lf 58830449360938))) (node (node (node (lf 40134926082057) (lf 17248952529) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 1884305) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117051) (lf 123709622493337)) (node (node (lf 10403111059) (lf 141304224686273) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 15436611648) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 102815008792731) (lf 3178801) (lf 102815008792731) (lf 102815008792731)) (lf 30789681315860) (lf 12175328519692063703115) (lf 9003074085041039229124)) (node (node (lf 123708011454623) (lf 1884165) (lf 123708011454623) (lf 123708011454623)) (lf 103916399648939) (lf 132506252353737) (lf 68727060930661))) (node (node (node (lf 1417361) (lf 1859763) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 123155503644696) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 14967070875)) (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433767) (lf 125358553464916) (lf 1433767) (lf 1433767)) (lf 125908377215173) (lf 53332220182560)) (node (node (lf 4093911069) (lf 3227973) (lf 4093911069) (lf 4093911069)) (lf 135802505322663) (lf 7315497029) (lf 7584161893)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 4094124061) (lf 14698569923) (lf 139104127639725)))) (node (node (node (node (lf 1335429) (lf 17114734767) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 1135012671898730668) (lf 6376022039)) (node (node (lf 1433735) (lf 16980549869) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 102266795671606) (lf 129205167038635) (lf 129205167038635)) (lf 141300197630113) (lf 16980385997)) (node (node (lf 819742003734659206) (lf 3227925) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855234388183685070992) (lf 128658162139236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 48933166964805) (lf 15772475619)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 532537) (lf 14027448519) (lf 1080992019110461640))) (node (node (node (lf 1351813) (lf 62129655578704) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 12886089792) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705591) (lf 5973286937)) (node (node (lf 1543675923) (lf 141304358756543) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 123157785346106) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 7969822190145161576596) (lf 3195173) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 8560262142083443769540) (lf 468429893160960036)) (node (node (lf 53328528793625) (lf 12885426181) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 62127843418185) (lf 15772442795))) (node (node (node (lf 110512261243017) (lf 811091) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837138962656239321096) (lf 16107315312) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 140200686117039) (lf 123159866671256)) (node (node (lf 14161240211) (lf 1157564759124345024) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 139650862661696) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 120410416439491) (lf 9003074083391570215076)) (node (node (lf 8264866511433774596240) (lf 16107044869) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 102816351084699) (lf 696403) (lf 68727060930605))) (node (node (node (lf 1679493) (lf 16980549845) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 131951596797976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356162593) (lf 122610245066907)) (node (node (lf 954848892909928580) (lf 3227913) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62126769446959) (lf 138552693194836) (lf 62126769446959) (lf 62126769446959)) (lf 8412670172895966150788) (lf 17248821465)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651925142) (lf 15906480331) (lf 7047258153)) (node (node (lf 12013854883) (lf 12483354682) (lf 12013854883) (lf 12013854883)) (lf 4362575917) (lf 46734814781461) (lf 139104396091597)))) (node (node (node (node (lf 1597575) (lf 17114685647) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 16912539772) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1564735) (lf 48384015122454)) (node (node (lf 1695919) (lf 1153060609204256956) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 119858981978166) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 1008926177527169180)) (node (node (lf 48930482233367) (lf 3227927) (lf 48930482233367) (lf 48930482233367)) (node (lf 450611) (lf 15705358442) (lf 450611) (lf 450611)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 10805829787) (lf 1106053) (lf 10805829787) (lf 10805829787)) (lf 35737953443865) (lf 14966972619) (lf 1080992018976014504))) (node (node (node (lf 188423) (lf 508966138500743216) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 14228267092) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 53332287332377)) (node (node (lf 1812127763) (lf 1153061708849987774) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 6376087583)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (lf 4094058533) (lf 8560262142083443769480) (lf 128108474425509)) (node (node (lf 53330676293661) (lf 14227767301) (lf 53330676293661) (lf 53330676293661)) (lf 34638576050203) (lf 101553901283135817486237712) (lf 68727060930667))) (node (node (node (lf 237585) (lf 2023669) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 17046839422) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866551) (lf 52232909905947)) (node (node (lf 1946329107) (lf 3187075) (lf 1946329107) (lf 1946329107)) (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (lf 97926681079912863791333380) (lf 1144037465621381278)) (node (node (lf 981871590655615122) (lf 3309885) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091763) (lf 1053955576194228418) (lf 15638257863)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 745555) (lf 110016824881924623630434348))) (node (node (node (lf 918828892453732484) (lf 17114783927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 102265856147496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064398032928) (lf 15101288661)) (node (node (lf 3691192343) (lf 3244301) (lf 3691192343) (lf 3691192343)) (node (lf 91880723694654925561987088) (lf 15436824666) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5302198343) (lf 141302345441441)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 1679557) (lf 62129453998121)) (node (node (lf 8338730055520019054755) (lf 13422878792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 46734747664404) (lf 9298240007368016167116)))) (node (node (node (node (lf 873787397950718084) (lf 1144046262452797646) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 10201735192) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956091) (lf 6510288981)) (node (node (lf 270353) (lf 8523595838) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 1826911)) (node (node (lf 3246879176145877778440) (lf 3195163) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3959873587) (lf 131957099724906) (lf 3959873587) (lf 3959873587)) (lf 3837319128084159954952) (lf 59930162520133)) (node (node (lf 10671579287) (lf 10200743941) (lf 10671579287) (lf 10671579287)) (lf 106115288719529) (lf 1827023) (lf 58830516477995))) (node (node (node (lf 1237127) (lf 16175177905) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 15033573472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96114251522628260181950494) (lf 6510288969)) (node (node (lf 10134659219) (lf 141304358904033) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 116561118134336) (lf 12684992677) (lf 12684992677)) (lf 8338874188302428700867) (lf 8523603999)) (node (node (lf 10404224882845128286226) (lf 3195179) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825508373) (lf 58829979639883) (lf 134705812644005)) (node (node (lf 87046201075363972919820304) (lf 15033171973) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 270248416591036442) (lf 132506252353743) (lf 59930565189709))) (node (node (node (lf 630813) (lf 2023651) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 105563317338136) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 50033282596890)) (node (node (lf 5704458261) (lf 3252619) (lf 5704458261) (lf 5704458261)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 2214830107) (lf 3309887) (lf 2214830107) (lf 2214830107)) (lf 105015642841255) (lf 5167996997) (lf 16577781959)) (node (node (lf 3422871587) (lf 1187975) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 6107586579) (lf 139104127639781))) (node (node (node (lf 385055) (lf 1024108) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 119858042454056) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 14698586317)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 139652607492186) (lf 106114751783081) (lf 106114751783081)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 1548445) (lf 3211601) (lf 1548445) (lf 1548445)) (lf 466999) (lf 5436465227) (lf 128108608659625)) (node (node (lf 55528357404707) (lf 14630838362) (lf 55528357404707) (lf 55528357404707)) (lf 106115557187757) (lf 14295916693) (lf 16175161575))))) (node (node (node (node (node (lf 548899) (lf 16175128783) (lf 548899) (lf 548899)) (node (lf 6778363941) (lf 1884167) (lf 6778363941) (lf 6778363941)) (lf 139101174472877) (lf 14295802005)) (node (node (lf 1433745) (lf 141304224719037) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 15101239501)) (node (node (lf 711652314142883974) (lf 3326223) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607917) (lf 138553498501216) (lf 132504104607917) (lf 132504104607917)) (lf 1035941177349128326) (lf 15772459235)) (node (node (lf 6375612447) (lf 3342701) (lf 6375612447) (lf 6375612447)) (lf 3825655833) (lf 6375989319) (lf 132506789388457))) (node (node (node (lf 565253) (lf 1144042963649282222) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 12482723857) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 794713)) (node (node (lf 1450129) (lf 141304358953151) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 109963645616186) (lf 7315267629) (lf 7315267629)) (lf 6644359235) (lf 6510338127)) (node (node (lf 119309428072601) (lf 3244321) (lf 119309428072601) (lf 119309428072601)) (node (lf 12282388643) (lf 139654889193596) (lf 12282388643) (lf 12282388643)) (lf 128106595147913) (lf 59930162274341)) (node (node (lf 14966841503) (lf 12214902838) (lf 14966841503) (lf 14966841503)) (lf 105565532897432) (lf 62127843434569) (lf 15906726091))) (node (node (node (lf 79790579942186610048679940) (lf 16174948529) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 15704342545) (lf 26940786647049) (lf 26940786647049)) (lf 106115691372719) (lf 119311307448473)) (node (node (lf 12013723795) (lf 141304224555201) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 128655746220096) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 140202833862863)) (node (node (lf 102814874558611) (lf 3211569) (lf 102814874558611) (lf 102814874558611)) (lf 32988704571412) (lf 113813212455107) (lf 9003074085041039229092)) (node (node (lf 106113677893785) (lf 1884293) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276715) (lf 8265082710607389065360) (lf 62129722662989))) (node (node (node (lf 1679505) (lf 1728691) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 125354526933016) (lf 128104447385737) (lf 128104447385737)) (lf 1581121) (lf 14698569931)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564847) (lf 15436775508) (lf 1564847) (lf 1564847)) (lf 125908377247941) (lf 15101321433)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (lf 135802505322647) (lf 14027432139) (lf 62129454227529)) (node (node (lf 12013838499) (lf 12214255623) (lf 12013838499) (lf 12013838499)) (lf 8389107771) (lf 14698569875) (lf 139104396091621)))) (node (node (node (node (lf 1597573) (lf 17114685671) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 16107044871) (lf 125905692565667) (lf 125905692565667)) (lf 1135012671898730652) (lf 6375923735)) (node (node (lf 1695879) (lf 139104664527037) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 105565330604086) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 16980385949)) (node (node (lf 1253401) (lf 3277077) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 131956697071716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 40136939708425) (lf 15504007363)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 14966989007) (lf 1080992019110461608))) (node (node (node (lf 1613957) (lf 62129655578672) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 13422362641) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705583) (lf 729113)) (node (node (lf 1812111379) (lf 17114783935) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 125356808634426) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 837769598262853778) (lf 7969930299079227113608) (lf 486444291670442020)) (node (node (lf 53330676293663) (lf 12885991488) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 62128917192781) (lf 1062978719843958954))) (node (node (node (lf 6198790635083801870468) (lf 811059) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174991453258285064) (lf 16912449553) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200686117023) (lf 119311240331416)) (node (node (lf 7748434236364146507923) (lf 1157564758318907584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 1144037465621479630)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945638) (lf 129207314800843) (lf 9003074085041038983332)) (node (node (lf 8265006124671624773776) (lf 16107217008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844221098) (lf 6107603027) (lf 68726792429645))) (node (node (node (lf 1417373) (lf 16443547861) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738221944865) (lf 122610245001371)) (node (node (lf 1237015) (lf 3260681) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172896167501956) (lf 15101272225)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 9076626847213796245654) (lf 14027432133) (lf 57731139051561)) (node (node (lf 15235080355) (lf 12885426183) (lf 15235080355) (lf 15235080355)) (lf 4362575901) (lf 48384216547396) (lf 139104396091565)))) (node (node (node (node (lf 1335443) (lf 17114685615) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 17046683655) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 35738356244535) (lf 51682952658966)) (node (node (lf 927837191354318982) (lf 2089087) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 123157516910646) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 1135030266031079580)) (node (node (lf 18143619751945) (lf 3277079) (lf 18143619751945) (lf 18143619751945)) (node (lf 483379) (lf 16108011632) (lf 483379) (lf 483379)) (lf 3837319128084159971396) (lf 8634112179769926238370)) (node (node (lf 10805829783) (lf 1187845) (lf 10805829783) (lf 10805829783)) (lf 4362543145) (lf 1695947) (lf 1925227))) (node (node (node (lf 319495) (lf 16175177961) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 14630469649) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96111964126363120197550110) (lf 5973385289)) (node (node (lf 3422740499) (lf 141304359002353) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 14161600707) (lf 69825364451407)) (node (node (lf 50031738724379) (lf 3227943) (lf 50031738724379) (lf 50031738724379)) (lf 4094058517) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 53330676293657) (lf 14228168788) (lf 53330676293657) (lf 53330676293657)) (lf 2287666513556575436826) (lf 114912858317001) (lf 62129722712141))) (node (node (node (lf 368657) (lf 2007267) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866543) (lf 51683154083914)) (node (node (lf 5704425491) (lf 3195139) (lf 5704425491) (lf 5704425491)) (node (lf 11879702695) (lf 15436677192) (lf 11879702695) (lf 11879702695)) (lf 97926681115943859833552900) (lf 1144036915530023070)) (node (node (lf 981886983952629915) (lf 3162431) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107957927) (lf 1053962173398221003) (lf 15638257831)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 680003) (lf 110016824868412175078228012))) (node (node (node (lf 253969) (lf 16577781943) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (lf 292766964886405152) (lf 15101288653)) (node (node (lf 3691175955) (lf 3260685) (lf 3691175955) (lf 3691175955)) (node (lf 91882494582086001678942224) (lf 128657491050586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5302181955) (lf 9445746397715736690848)) (node (node (lf 1319069) (lf 3293515) (lf 1319069) (lf 1319069)) (lf 4362543159) (lf 15906480325) (lf 7047028777)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 8389107757) (lf 48384216432660) (lf 9298240007368016167084)))) (node (node (node (node (lf 1089541) (lf 1144046262452797614) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 11274616849) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211759) (lf 5973385289)) (node (node (lf 401425) (lf 8523595838) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 131953610063926) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 6510338139)) (node (node (lf 3246879176145877762056) (lf 3244315) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3691405347) (lf 138554169589866) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 12819095707) (lf 10201636888) (lf 12819095707) (lf 12819095707)) (lf 106115288719513) (lf 1712209) (lf 59380809351242))) (node (node (node (lf 1368199) (lf 17248952553) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 15301640209) (lf 1384489) (lf 1384489)) (lf 106115691405495) (lf 6510288921)) (node (node (lf 10403094675) (lf 141304358904001) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 119859653066816) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 105785658228184424664121374)) (node (node (lf 10404368998033204142098) (lf 3260715) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4093943829) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 106113677910173) (lf 15033475168) (lf 106113677910173) (lf 106113677910173)) (lf 279255615845777434) (lf 123709085556937) (lf 59930565189677))) (node (node (node (lf 630829) (lf 2023635) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 109961363914776) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 423388398255423514)) (node (node (lf 5704491029) (lf 3260675) (lf 5704491029) (lf 5704491029)) (node (lf 12819226795) (lf 139651399532616) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 53332622901328)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (lf 105015642841239) (lf 7315497035) (lf 15503777959)) (node (node (lf 6644097059) (lf 10200743943) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 14698586323) (lf 130307900350669))) (node (node (node (lf 647199) (lf 8389492796) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 123156577386536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691323553) (lf 16980336853)) (node (node (lf 100615582834835) (lf 3211535) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849705) (lf 125359358771296) (lf 132503030849705) (lf 132503030849705)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 5436465223) (lf 132506789404873)) (node (node (lf 6778298403) (lf 15033171975) (lf 6778298403) (lf 6778298403)) (lf 106115557187741) (lf 14564368581) (lf 17114734827))))))
set_option maxRecDepth 524288 in
private def p2311898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc5b74c39938e270c61ac7050e9530ce60f87ef16dd307e44a840716dd30461c78bd9808a047a5e8c197034612525b7c68516dd2e8622588b48c1f0e8c0e581308c17183c4d083910c1526c632486f68c17182c4d68bd3136226725cfc8630c1126c65ec89a5073e30f2305c60f1342182c4d8862b186a2e7a305c60f134230d43058b9f872e009c0128023183e2f944e689b506920d141ec83f1109e274443688950f621f9c608460b8c1e26841cb86210c4e182c4da89bd183e27345e88997003e1d8c3b689c1138a1c14272886f0e961d1415f87e90d1601d25cbc809173d183e0778c3306ea0e344d6837d134a2e5c4d88ba10c5631044e2860f045e0dc4225889913a930ce5ec89a517a626741d08c3a986305dc5f94bc597b226925cbcbd3133a30fc5cb4bc3861212425cbcc2d17a6267402680ef186a30cc098802500462f0c61c81cb135a0d241a28bcd07b20fc4189884f135227444368b96978730c40778c3317a62674026812f01ca04c40b98bc3135a30f41be89a5178a13646238532978b264400f8bc4988f30cc5e9899d009a03bc098812f02e62f0c4d681c1188d30f60778c48978b00745e28c3c988f311c4e24c4997b226945f38c18988f265c4c884ff012e08b4622c2db04e52f0e1c68467132e073c5ec809317862692619cbd318662672621c37d17b130ce012802306ea30ca61fc61b0c8e305261ec22706dd2e86077899713221dc44e689c5045e0dc42248ba0986b30d461f8c3c9883009c0108518987f30d41ba80ef071a0df44d689a5138a08bc1b884150896226c4ea4c3d8722268261cc37517a62674077813103960e344d64c3597b2269461c8c3d134230d43b989c5139a201c5e14c3d98722f644d28c3b81de0094011834506260dbc11789c4978703bc0128023068a2f345e14c3997b226945e9899d004a008c1cf83a1135a268460f89cd06920fc44e888c3116e26f44ea8c378d5222625e8c0ef004a008c0108345179a093c18983151352086c4d28373082a11545e84c3581de00940118021068a093c189831504360dbc4d24c3387422f5c4d24c318f062712617c42d17dd30b64da8c2b8c422f92614c2bd00e9309e211889a983f00940108773183d30963d8883098471aa46104bc3862626a45e1836c9843108c44e4c1f85e6094a5e9c39317a5304639789c097a703d46088bd2983b020c21b8c1b920626244ad4c11934a21dc4e24bd381ea269431780ef18222f4a4a8c98f12a130665e689a897a726b40128023003e2f944da8345179a0c4c4d48be7087e0e741b989a104362f4c3b1876d0eee27144e089b1046621bc38284e50e961d1415f8212982f1acc609c41d113930463178c111826275260acbe51369304e012802300422f9408f89b5036e26f41a28349179a0c4c42783d907e226a44e8886d11722e5a608c62f004a008c010811f069211ac44d4c0f8e0e21a2606c5811131302e17e848e920f020c4738906981316c43714b97932e009c012801f172e22540b887b10af201d439787f31381301e2ea869f0cb530162d8851c980705441eb4c018fd201d25ffc74d0f6221fa5fec4e50e891fb63f6884a97f71fa44254bf38fda2fca5f3c43f17cd2fe6192845507a12fde171809697eb1ab444c4bf38fde01d25f8c31d069d246e4c6891a923b263c48e4bed864a2fb25f7c6a911392fb620083d097d71acc44e4be98612125a5f3c32506d92f96013802317c52e5e4cb801f172d2f8e2e685f297c30f844404bdf8a9e19ca5eec7f300e92f6e34e8898976b009c0118bb497b300940118bd7862a0d125eac6a311392f4e0128021049d2f4644e89d4979f101c03a4bcd862e2f2e012802306892f2646187e711292f1e2e58852972f0f5444a868f0af22e5a5e2c991003e0ca4193801c926f262c49b4bc3932e26442298451012d2f06041857b012d2efe2728536977b1f7444a4bbb89e218425dcc0250042094a5dbc98b12d92ed62e785f2927f24844c4893e97670c5c1f3834086f30c541bc83449763133c3964baf8f961f340304bad8b9e214a5d5c49f0aba150426a8ba992e226344b045778e961d1c2bb87eb00e92e9e3a587470aee13a25cdc59b17352e9640d859b012d2e8e37d87b30f412e861738b9f900e025a5cec6fb0f761e7a5cdc2e7012d2e66388801c972f0ad403a4b95851e0f5a5c9c28507a52e462f784f1097e12f25c7c70b10d12e363d98728971703745324b89828a0f425c3c1f706812e161a08b8383ee1d325c0c0d106892dfe07a835096fb2254451886896f71ea445988a907a2216c44a4b798d9a1b2c04b4b7781ae0d0a5bac8730e1a21a25b9c8d700112dc606b85f096af00241038b5696df1a0c03a4b6d86560cb400e4b6b902e205404b4b6991fe2d9e0308b6591b223ca5b1c8d501ae2d86469800896bf1c4c2a887ae96bb1c4c38a801c96b7037c5acc00916af0184469898d11e12d563b2872a96a723f44c6897a8fc71f943f1807496a321944308b34969f10b444d4b4d8f8a2d2e1f8887e9693133c5694b4789f62d162a684bc9687002404188d7131e23fa5a0c8d9167f23fc0414b3d81a2033a59dc31d10a52ce61d08130966f08a43b04b35845e1d82599c6270c562b4a598c62b15212cbe1be838d151d2cb65858765162d2cae310862715c52ca60a9800b00e9) (q (ReplayFast.packedGroup 6 0x2e443084cfd8696173434e8a2911aa33f4680ca4919ff203c5224cfd8e062cea46ecceb18ee19340878a350626021404486d10ca628f434e81d306560c9c51488d5944a18742e689d9132e026430986110bde32fc05680f9093a037c00488d311b6235446e8923123e04fc67e846703721b8267eca25145a105c67dc3db077533d60618085011233ac36886650d3a33d267cc31510a533d667a886899ef02a4051808913ba019c4cd850709da14c267aca35147a18742e68613197e03bc06880cf148a2e664ee899b0e1e2e62675ca35014a028c3738ceb0c4233ce65f8cf181a204ac66ec0dd143931de51a862119d631dc31080a501463372677c1b70dc133b6179825099d703bc51a8cdf8b9a1a7466f4ce98c42339e2e6861299bb337409540c38cc2019c03186950dce28d434e80c319cb338c50e4c9b8df6326a671c62318e933860428063019a0552061ca350b9a029405180c3025603bc66fc6210c2533760688cbe99b704c407786128187018c4cd80c301d9336607a861299af0bcc4174cd5899e17ba669c5cd0bdd334637d87b30e55333e3b58bb0999b30dc52a4ccb8eca239a664c31d1919331e1198760998b173c2f84cc38aaa19ca660c8b7112932fe2e685f0980b133c6024cbd863a0d4265dc5b11069238e4718205144132e62eb8b60996f03d46584cb58f7621fa659c5d10ba62d62658c41706a132a637d87bd09a21ca2473ca45100a2932471ca4503ee292405380a311c6239c137821b045e09d45248cad149a201452a8a25195232c46138a2c99630e8c07a8a1c995b1bec3d987650e51239e37d87630f021ca43d98a4c91c729140fb8a490c3627644cb80a7014602644738a4d11c6289443b822f04de09ac3c18375073a0e845188a2d143a133426181ff040e32b4657806111e2235446980090bb2034c30a850f023532be0d880d9023132b64ec8997013203bc078800911a623544788061036203641f7834308e60c4c20a83729957002449a8b73931e235a471c8e3147a1c943938a4503ee029c0518b73043609bc3c18a31194b16c44164b7386fa07dc3938725194a03d450e80f701f203bc51e89d9132e026418a834f19560e8c51681ff083e20b42d885a91462020c32388ff146a236646c84c916e52da65b480829957105451e80a7014a028c13a81290f06034451885b1106a0d0c1ec8469091e28b2652cca519530dd46514ca5814e028c135875704e9238e30d87250e4e291411f86fb194a1e0c5188c5f098628d43228a1d070e03d465180f503aa238c30a850b1059238e4ec899710a217641a8800905a2238411188e31271329625f81f70c3602a405380a304de09d410d8ca491cf07dc52284bf0c3602a405380a30f0209bc13a821b045e28944738a3d194b32942678a310c9214c450e84f10b9a250e07a861491cf29244028a550e4e1bec3d0879f1132226c5a782a103ae0b3c13f849f0aba1ab435189430a82239c4bc4ca785520a8c23b4ca5946a0dd43228a1d01ea328e18a8352994303d41a94c9f862a0d4264ec7a50f42157c2a04c998f762d2a639c0a7014a0e341be8c731459322e06c834298df03745f14c6387b611ca447c61b18c6322c516888f18de2912649c38d062e0f6c1a04c6f90d629045248c6f0ec61d94526880514aa21ac52086fb10b6324c4618c97986e28f2649c0a9014e212c3d887a1113609dc20a841d192531be4358a4110da28d442d838d14921bec05380a318de07dc1028c991442325c13787810f0629345188c9b8f66317a64bc08700ca086c114822f052e28941a78415082e324e1e78a2898df1bec05480a701462ec4395872d14621ec43d984bf149a324c4258531116e230c2788a55147a17343548610911f318c6458a2d071a29244358a410df621b451a861b13b2265c05480a701320f64443888f18de325c5228c990e561ecc5268c931095326618a8a2510a2029c05181f7040a0ce451085f3045e09bc26787831461322e63188911915325e37d885306860d042e985d10bda037c0ff820700121ca446987bd11aa3256478806098df02a405387630eca31ba645ca491916318a649c7630efe1e045188a21040a2ec2648c7250be5322e645886d146a21ac52084150df6226c52a84451452323e18b8c8d8b9a214a645c0a7014a221424a4c8984ee1e82643c0a7014a0dd41be848f087e2892642c3d91101320e1f388809903111424a4c5f8ed6317a5a0cb4111e531fe20a83ce96c323545b04c7d87b2125263dc89914a931e63dd887c98c7294430d806700c6180451a869b0dda318c518864918ef287463ac5cd18e131ce6358a2498e303742f84c6f90962932631c0a9014e318c3b18771149a212c636c7b110f9318e631887c98d7112c24b4c63949202a405387b10f6a2934631884a98d30fc44404c639492318c5208c678ef22912632c0dd0685318e37d87bb18bd31863da887c98bf133c3944c5d84f209f432d8657026e04ec29f853b16b1316e4c68970881f12bc2b484ec881b103c037840c98b3231462b8691179d315e43688950d262fca5fdc5c317f53156063810498a70e74628c22f04e52f3e2048bce989f15cc2b78744989b0e741b54c4b8d1a2f7444a868f179d31262b585528ff715e403a868f0ff5311e2ba84e8988315d42764c3f900a291261ecc1f1877) (ReplayFast.packedGroup 6 0xc641a048e3900a293440788e29aa3020c07d89031312245a6a7c3170681353607786149a9711541b94d49862a2dfa6a3c2f31069346620a8d189a8b0c541be83509a8700640628cc29a7f03bc64f4d358196054a693c4cf0bed34761d1848e98ab105444d4105820a3154685c0c507a1209e20a847488f3030c05480a500c6019c51c8479104e1a5434c8d271a69209e23c8a39018602a405280a3104e1a2451e8d3f149a348c52a85d50d3e189c6848d1d14622874308861309e203bc6854d41840a0d1269fc8270d1228f451c869f148a201463d4d3d865e21a269dc7bb0ffa2922413c0c3015211e4052806300ce1a5c37b8a3914a2209c5208d0d149a22f469a4b5d808a093a413c0c3015211e4052806300ce209c34b86f70d3221bc5288d3b14aa23045ae8a2d17c228a269dcd25147134e63b18771177e28c269aca551a4b1acc44c4d178baa1a7c3138610977f02a40518bbe91cf16c428b4827904e34945268479018602a405280a3010e018c044806711ce1ec444487dd0dee208c4108a3d0d2a34d468b8a310ef614da69ac4e51462345e68b8ca49a4b021c04487070e0a2082473c827149a21ac23c8a39018602a405280a300c6019c52288e714aa349451a86950b9e1bdc4638a2d1a6a12fc69c8d37146214d427886210d66184269cc77b146234de31b85ee9a6b1d143a687630ef61df40fb8a31144218dc1cb82f30bde20cc28a82529a4b1a2469248e788f221ac0618a45147234d43a2877b11cd34d623c806700c6029405480c31a4e1a5451c84e511cf28c405280a91a4e28f434f88e69a4f22e437b4cdd8d3e3422413c4791472030c05480a5104e1ffc52a8d2511861bda413c7e7147202a405388270ef220144258a5511863492413c087011230fc4134901897e17ba46ac41d1135234e00b801b0bd111e651c8d270dda030c031806708f21acc52a88d5146a1a644808a2510ea22d468a841508aa234c5148a2d0c3632fc66e8a449a071e144254cdd900a203c526888f19ba238c5208d3514420bcc4178d0308e134d605380a30efa08bc1378d3383ee324a471ca490f66238c698c6fb0e5533763b88a310c923372480ca390d66295435a86b10baa186c4698cbf0bde291443988b5100a203c20a8a4d193e03d44808a1d0ee2192451849019472292444784bf0baa276404c899701ea02b450e86491462133c2608a410e0a0c54429834f0e06002446d898b1202020c164821f105e28843d88d2f8efa1d12639c9010105235651c84790d66295469386ed0c0217fc321868914a230fc5268c61149221f43d887c514821c1c3a2874d149a3184524880f0f26099446a447988f231ea4b8c7790e89234e1ba8c7288f3349c51c85d50dda186c06180a50146184430980ef11a61a2451a8cbf0bde034425f8d2f0c9204a451884cf1a2e142c5208a450e0a21ac43988b5187e2934419882d0f6222543a284790efa25c45164d2f99ba28d24b8c2f31441234e51c85d50c36184c3088d2713b20264031899700ce294434c864510fa220432b865b143a157c1ec8161055a160c2528135016a33640308a2511e22fe44c68a2911a625c41d880090a8634b638188529a5703d46734d279472018c0338a3d0d2a1a5c693864714621a7c6918a5511cf34244734d298fce3302693cd2514aa287451e861b018634762ea869f19b21b8451281b710ea3472692ca3d1a471a8c44c4d218baa184a68fc42d1139347668a8a2c9a2f1dc44734d1591762e82688c5d50d3e184a67fc5b10dc92e4634f8cfc96bb1eb42228b9091bb00640a88cc28f5b1eb445b88bf17211eb646e8d11010e0214032806319fe0f3c1e88b5d02aa338400b87ad10d12d76334815116ba21a267fccff117223045c84cff865a0cac6888087010a01940318a3d1a2a222468b815507a633fc14b4d17865627744cd8b6d10ce219452680c30112021c032867f146a345c5248821052e0f4c3358d1d148232b425f84cf097a13f45184d1d8c66344c68dc4bf19a5346607783509a2f219c2a88b5f079a19ca68ac9dd13362db443380c300ce018c528869b0d2e34542a88673079a31b45af4d1594a20cac4ee899b16da219c4328a4d0112021c033806510421fe414b83d31a1a19ac52084df1a271d143aa84bc97331f143944b5d8112021c4ee899b17322d744104d119116321452847ad8f5a0a5a36bc7b10e8d030e6888a2d0dae030c5288c831452111405380a511020f6445484949a17342c0954d118186343e6348a508187030c04480850cfe1a2436846d78186022404286d50cea1b5a686c7c510f9235605380a511020f6424c88d49a17181c2974d098b6218f436f4d07862a0d02682c325079d340e1ec87b1112933f631f8cee99ef08143964cf581ba0d12675c205068131de31d8c708187022404280c319d61b525c8ca5111ab31a451640c380ce018c061869b0d861a62061c8d5018623764398a4491ab02140448ceb0da219943318653146a28f463b869d014e028c043806510ae223c435888d11221ffc325864d0f5e043c4078b7b14520a5418b801b03a607940f58cf70f1e09ac1d088d4818702140448ceb0da2198c3298a35147a31dc0618cf50c9a2374432861d0d3a27744cd8cfd144a0ca45c8801c99fb043c43283130c3a1a744ee899b17222db467e4b918b9a))) (q (q (ReplayFast.packedGroup 6 0xffc0e384929b3326dc244804d1b2a2a4c24683150f1227e451a837d1b460bf41818d991b4e071c0e08075012e138c2db853109fe2b9a6d3c4931b9a0f6406883429b4712446d88274891b12245728dc510aa3654549848d14c203d431783871b46369a4b1c98f12c5369e6ca8a930922125c1ec81ab1b3e0c541a08da706a512366e2885515ca12242468da385d20c245758ddb105d2e060268b811b45376e3d887c515da375e20088949b8b2b942448a35136e375c174830906062bac5738dc515de370c6d58dd99aee2bb26ebcd951526375c53080f50912124424b83d903560c541bd862f06820d4c6cf8da783ee369a6ebcae5091a0ba418482fd15d636646d18ae315ce37446e2c80f105e366e3d98ae89b33122402689f9146a26dc6cc8aef1b862e0632481cb0266366c249448d809a12246ca8a9309220f6418a837d068207dc6e28274891336545498509091a1224174830915d6372c5c04dcd809a04a26dac1ab091d12366ca8a930a121224174830915d612345c0caef1b86231c576882f10661f2c5a9448d9b2a2a4c5c084891b9a2b9417e8303090e36841be831506122bac24682e908ce0eb451989b5112e22ec4608aed15c636d453080f506a60d441688dd31b3e06cc0d6843b12b2263c4798baf105d374e10d8dd30f1227e44db8271041a2b9c3b084fd101e2db46e74db595260c543c489f9146a26dc026812901a20d140fb82711baa08f46da801909b613f4076853100e216442e44dd583da07ac1e74dd390ca1c1c3858dcf852e0f3a6e6c48906122bac1748dcf15de370c4638dcc9b6b2db46da801c9ba330dc5774dcf9176373657689698f8a20ba244cd95152625a43c483151b9a0f642444b87862a2e1c13a4dcd9b2a2a4c4b483150f122e0451989b5146a26dc24781ab1b420df46cf827504e607dc108821b06820d141a9816701ea03dc53080e11b46071c4868ae300ea262c2ac88f500c20fdc57688bb15de371e35486e092d336545498dc512d20f6418a848986fa0d0424481f7043609d41a9804d1b7f03d4530496995ca37145c08d951526123c0d58da11b3e09d413981f71b7e2bbc10d81ab0a1208fc51989b513ee371c53080f5070e04741a9804b109e2144474872d0c2618544c686bb093a25a427c4dc79b46370a6dfc8bf11762bac57687c515ce371c3954d9f8086013453080f5070e04725c0cd9515262e0418a878901de27e44db8d9f05fa0c0c2438d0b021a04240ce804d06fa0d4c10d8271041a007438484db07a20f4c42d82970f521d126cfcd9515262e0418a878901de27e41be8353043609cc244804d091e065c0854b819b3e0bf4181848713f236546858109009a37140778a931b7e2e043248dc99b862bba6dfc9f91b2a342c086819d07a20f4c573880f1b7d367e5728dc915de367c57588c91b85367e4fc8d951b9a2bb44db88290f8a232c6e7810b032e367a6e7c04d0c92072c099848f1b3702f46cd4dcd8802123c68581970219372e4398ae69b932b946e280ef1b2a2a4c45f88bb15d62bb43e28ae71b8e1cac0fb826d04ea086c0268a61070e328a6e3c6fb101e2ba26e2c78315cd370e61b8ae29b83086c1a94dbf86560a5a6deccb515d1367e6cf848e9b7721ac44a474f946a26dc1ec840107fe0ff41a08aed00ea07dc271887f0f621d263a488570e9d2d4e5778a3313ee232c36c8899113630342d9819308662d4a60dc083183610ea6dccda507a12d4e5a980829b6f0a4c1e74db5817e0f426d9c30915d536c61ec8b8697030df418a8353043609cc138848d03ee2e040994daf89b61d12244c3d9090e12226d6c7b515d136ae3e2882f10fe0ba41ec849089130d040fb826c820b065c24481049a170cb46854da9897e1cb26d3c21b04d536566ca887715cd36960ca816b0399368e02681cb0c9204c26d0c61b165618bc530804d0c1d367e1ec887e9b3b1f1443f4d9b87fe03b26ccc8b50b3a069404b4d978baa2b826cac39d064a0dac1178ae69b27051c1e84d9189c61d12600c7b110691fde3f58c008feb1fd403987f69b1f020c47189449b1b26344b44d8b845e0daa6c4c76919ad361e5a7889b083a2a3a6c2c23306e50dc638284ff0ec10da61b8886106d1360e44081650dc1360621a86bd1139331e3888877198d35fe2cd85029afb114c5cd4d7b85c20a5a6bcc6930d2201d26bbc68d0d1e01d26bac6a70dc635ce2bf861088fb121423e836a9ae301c4039840a9adf1ed44164d6d8c3a334a6b5c44902020db26b4cab307c22b1a5d3cba71acf00bc3a54d65863a358e20b834e9ac308343a34bf7807e2fda6afc02b005e18226aec6310b9e33526adc45d1169356615c840a9aaf0c5c18a8a8c9aab006400d8d3c9a771bec58a48e3931a23f246bc4af0aa91d56522875514a2290443e87c51a7629323aaca4108f219e451e8a450eaa1d94526880519991d5623c8679148a19fc51a85cd165602a405185ef11ae12fc267864d146214bc3aa853691af291423c867f146a173433c8b2b147a02a405280a30bde12fc26884cf099228c42f880d111ae1aa452a88e30a5e354e095896d89e2353246bc0d11462043c52289d9015202940518099132e184430986df0dc213c407780ad0afe060c0b18531025213e43c1837512d625b4510898f131623cc46b892700c200240dc820107da) (ReplayFast.packedGroup 6 0x367e04b814500e9364e27187f898631d143a384db041a2db46c9801c975f1f0c3e0806096d7136c25e4b6589fe13f46f84b41832a0f4247ec1a107a112265b28a35136e2d041d1848915d60c245b58aed08021254478885b11fa367a5b5cc8516d612245758309186e2b8c5b2849511fb07144fc8a35172e2b9a478cc31112912262448acf16820e8c5308d9515260dd45b58b6508ce08fc51989b513ee28d44db88f115da10045d78ae311fa2ba43478daa91fb28cc4fb88991136064c47e87b30f6236ec57248fd862a20bc4168b870b4e020c47e898d128a0bd46e0c2a505460d026d5c7e3112a216c6bb8da3851a0f3a478c31511e12d065b28d95152612244fc8a35136e37945718b4115d60c2424b81cb00a20c541be8dc11b452d066f28ae316d636545498489159e28cc4da89f7146a26dc6d582e9060620cc41785a71bb2226c2198435168136ae6ca8a9306fa0c546f28ae316ca12244fc8a35136e124424b840103962bb40288dab1bde368a6f2cb6b16ca36545498a33136a27dc51a89b71c0e2bac184849107b210041ff83fd15da01d418a837d068221fc2ac82ab1b9637e444d8bf51bc9238e47180829c0f36545498489159e18f45b58b65146626d44fb85b1062a0df4416883305d22e1c2488497080206ac57686e30d5a372c5a0cdf91681378642a88b498370ad414b4b6b95de2d946ca8a9309122b3c5b583a314c2190460d8ae31bc2175457086c31b65378666c869d1b672b9c43988b4983712245678aef16d60e8c53086411b2a2a4c1ba8b65062a27e451a89b700a2119c1d6823f146627dc36c8baf15d60c2407a835106a60b4410d8c1b1b660f641a081f704de37063c08ae69b67367c24a8861035622d408e869d0a26185a5d7c6d9062a29842338a33136a28d42d8882d10661ec417482a7170e0bd44a3898f11e62ebc5768401112a216c6cf4baf9bf62eba5b5cb651b2a2a4c244837d1bc22b8c6e082e9060636cc18a8a35136e20bc6ec87b113f228d44db87c50f6a2b945748e07038a2daa703c70709260f641ff834100ea07dc5b586c9116a21542ba874c9b830c544fc8a35136e124424b83d903960d04530805103ee03d46e0826a9bc33784575880515cd37862448acf16ca381c2008de115d9381e24882e906122bac702c5b110652d965b28aeb1c07232457188bf1ba138060d586e49bff0aac1a044d78a36147424e84d69b9710d46dac6af11392d966ca8a9309122b3c233823f146626d44fb8db506ea0e8c53083151b9603d41a88433086a370c4638aed1bf622645b286bb16832d045d748f1913610cc21a8b650f9a37ec5d788f111e626344c788fd128e020c17a8dfd8b4e20ca6fdc0d907f20d0a6f2c43316d1372e2448acf1b6a0e8c53086411b2a2a4c18a837508ce0eb451989f715de230457185b101ea0d441a982d11837372c35586a71835372e3718617035a13d460d4db59b2a2a4c2448acf08ce08fc51989b513ee37945778db5118e2bb46c0889b113210cc35d808311fe23f44c7898d11e625146e58baf1bf30fe44404db58c562bbc4148ae3119616c4354840110661b8c1748db49bef21441a94df1812e2db46f84df583ca0f3a6f9c6a90dc537c66f383d096cb21fc4168dcb07f20fdc2d68b6491f301844c188f89bdf2b943be8ae69bdb1acc6f5c5d50c2137a642687289bcf052c00e4de589122b3c45d88c115da37845714de38f621d326f0c5b1105a1ed46efcae91bbb203c5734ddb95d2374e3da887e9b9720bc43f83f705e937160cd84969b730c5407a837b06a52de610d8b5381de0d4a244cd951526119c11f8a33136a27dc284848906ea0e8c530831516a62de4577862f01ea0d442198435113236c635486bb0106240c47e8989131a24a4474804b0236047406c81bc9b5b0bf4181825b0ec2219438687111b9d369e4358c3c96f318bc6e58b7896e72dcc0044d9f9b7212525bcc9f9146a22d434e8cd90baa2b845bc881b15cd2d4e6ca8a9309120c541d18a6106ea1424233823f146627dc07a835306a20b446cf8aef086a22646e186bb1192231c0418aeb15da23f46d3898d0f9a1f2c4a28b5305ea20ca6cfc48906ea365454983a314c2119c45f88bb11822bac5768ae3062a03d41a8835305a208fc573880f1b5a367a6d3c87d15d9367e51989b5105e20b443f85af07f20fdc6ccc2f516cb01845b2894692cb262c4b24bc1833a19ca5c3c2cb05920d3a246c291079d12266ca8a93146a26dc2468789062a3664530837b170e0c0c5e0885d10aa12241ec83ff068201d40fb84e30e9512266ca8a931b32298407a848d06f60c542448789170e0c0c5e083530436218442a885d05fa28d44db849307a20f3c0d5816b1b3e01d413884e3041a1d143ef829697833654549848d1b3229841bd83150f1212245e08d9f03561d3c2494c4b90d6312a5e0c509047e28cc4fb89b51b32298424684890c5e3654549837b01ea0c543c48353043609c40fb834107b2124c0d5811d009623a44c688fd06a20b445c3830305fa27e451a8dd315de370c21a81c517812e1e6ca8a93091a3664530837b0f121224248849707b206ac5c38d9f8c5e367a6cccd951526123418a8789091228d44db804d1b32217442a886106fa368c17e83031b4e01d427187450e961f7c0fb820d052e0d041ec83ce9b4f)) (q (ReplayFast.packedGroup 6 0x36560d2810c80a7028c0294d938f6a1f145864d8b801600341974d8594c603d454a4d6b8c4e18bc5324ceb8e261c5400e4c4b82f618225f6c3e710fd2e0631389e094330cbc01e803f06d127f60f289fc942b08145d94a11862e0e246754a0d882e0dfc2384a098e0e177c26f8a058aa212f2500c1b7072a11da4fec2b1042527c64638c4a803b273c00e49ed936e27c24f4c9af13d927964d389e893a7274c4f249e1937e27824eec9d713b9276e4e589da932326cc4c8498f933e263a4c6c9c71319262e4e1898a9313268c4c449839356260a4bbc9bb12ed27e643b8d6a93eb10fc5f640979336025a4b9c99b12e5257e4cc895e807700a401d4031932600c24abc01f12ad265616a8b8080a700a4029404f8052013a028c02900a1012604d8048808f026c023404b8136012a024c0330091011e0198046809700cc0254097932a025a00ac015012d004e00980968023004404b401d942200724f8c9f9003927b64f8801c93d327a400e49e5942a00724f0ca010039277650c801c93b7283400e499193ea00724c7c9e100392636504801c9317281400e498993ca00724c1c9ed003925de4fe801c92e7277400e495f93b60072046c08d0039022e045801c8083010400e403f807e007201dc03b003900c6018801c92af264400e408f811e007201ec03d003901864af80608013257c004491992be2462041c983010523864c188e09297260c4bb48f7931223da472c98911c9237e4c488de927b26244a548ef931223ba46dc98b11b524be4c5892e922b262c48a490d93162432476c98b11d924ee4c789729267263c49e492d931e24b2485c98f121524464c68956920b263449d4903931a24ca47dc98d1221020e482808291ef240c041406191f6018247ac8f500c1239647b80608013239400448e191c2002246fc8df0011236e46d80089a271c3c68948f1814a23c26bfc0411afd350e2f38d4291bb179c46e4c33918a30ca657c38b195d35f60208d7c86e31dec1b84d6b864e36125b6c87716d9345643b8d8a9a170e7c6b54ba580822e9217cc09f05f10bde04f82f6837302740dc41bd813a06f20ddc09d0375038601180e085eb027c17a4209804a082207dc03501f5088e01b8222844b00dc11244f9807213e226ac02709a92eae0138baa89a7009c26945b3814216ca024c0210091011e01080468b6b02842da404b8042012a5c0c0a71701311e0178c46988321d468a4c31805e3102283c0410a0d140e02085028a0b010428240538076014a2e3c0a90b8d172605485c881d700ac07540ed805603b2186c0a706190c2e053830a8623029c188404f8076013a0e8c0a503a1014601d8050839b02940e64b9b80822e6a083c03d020d042e01e810a821300f4084423b807e08ea11bc03f046d043601e810c89d300bc274430f814e0c3a10cc02d0431073e05281ce847b00fc11e4239807e08e2276c02f09d913ae01784ea89df00bc2774217805a085a10ac02d0429084e0168212975f02946d248d78ad2235a207c02f081d2e5e3178cd897030abc1874b6d864a362a5b2c1b7071611ca47fc17d0d3623ce03984128e9f013409844898a9e1eba12ac59110950416082844518aa2bba0dfc41517dd04162448105159e06fc184877115d506fe0828acf15ce12243b18d95152627e451a89b704aa1dc43b58aeb15ca201c5cb837d062a06fc1ec83ff07fa0d043fb807503ee212c2b78748837f28d44db8495037e07143fb884b0ae2171a12ac105159e2b9c2448d95152627e451989b513ee28d43b88aeb100a1ff45cb88c511922bbc574817f15da2b8c44d889908661ab404188ff131e23cc43e8df9175d041612a8aef020a0ff451a89b707fe01d46e188990d6619dc5704255820a100457683d915ce20144078ddb15d504160828ae709121d8c4fc8a35136e2e043a7830905fa0c0c12d826115d61d945728b6504aa2db442a8d771b252db6382876106e213f44118b6d07a236841e74255936e28d44fc84890ec62b9c0828b810e9e2d941848aeb0eca2b94382826104b60c0c17e825510aa21846188d9307a21fc46d381710d2909561b8825510462ef64358bbc96cb0bf440c8873012e22d46d681a116ca0cac1e8474f946a27e45738105092a1d3c6858b808e9f206c3a74b81946a2b9c0828d95152627e44db849109260bf41be874f15de36ec5c081c51b3d36ee51a89f915ce0414249849105fa1d3c6e4425593f228d44db82548e9f20644398097033622d212cc2590a610416082848915ce0f642008aed1b2a2a4c1be8dbb15ca0c543b1874e9b771d9457587fd1b79041670181049b3f298454989f91bb10416573848915d61d9457287050ec627e451a89b71b7623044638d0b020a0bf4181825510aa21846188d93079e367c1068c1a84ab09546c9885b07a20f3c6d08823052e08a41b84da18f5220441498749012e136c6f34d938e0a30c46cf8d929a172bbc6ca8a9306fa27e41d18a611b42342c0844dd9821636826d8c4db1869367e3f087a90fbe20446cf83d2820b23045778d9515260df44fc848f039629840828da18a12119c11f8a33136a27dc6d080f511321af46d88dd18866226a6c9c7051862364c61a42558e0a083412a8b650ec136ee5718aeb1ba22b9c45d880f15da31845744dab809a04ca618c7450e8e30c4271821100e9) (ReplayFast.packedGroup 6 0x2dc446d4ed59dbe1aa476a4ee58c660c5c102876d1d5a38825b8c5d316e113162e884c50bdd3b662f786f9097e1d3276ac317113a10c4217841d145a28ac4f786331d9a1b8477181b91daa3b62771c92311c63b8660686de9db303741a28205158621ac76c4edf91aa29da76ec0d70be53b6e2678730927f04fc49f82809db322541ec8c649daf20bc41682eb1c1d3b563d88685135e2dbc3f18bf30fe62b1c5648ac30df608143b4872a9da70f6c768c1af08e53b3e1f189a314420c5c10382a115020ee46d3841d14ed3b3618b83e51d97037c1a149459b66251461b8b269d93066c24a4ec7802a004401f4ec5808a0942761c7a10abe1e92760c7070fc21d3275fc0450a39304e38287790e8d25164a28bd18cfe2bba4a2c67f146a26dc53d89b5146627dc1c88c1310aa216c4358ae5040a1db475d83d907b60f941f18abd11321abc356889b169e10542178a93167e238c5b389451d7a2bac3428bd116dd3af63e385af10592f46414830705f21254248824b073e086c0e68bd106e5304e53d86a918253aee1028d4e9d7308143984c13936e28d475c8ae51b4e304c55e4eb9936e28d41028a11157a30cc575876919a22ba46efc6830d0a377a75bc7e311293ad615e82129d671ae435b8e970e062dcc59f8eb1885e226a757c3911d0f0c5c7434ead868a3aae42685ed0e593aa60fc820119653a9e2e78ea09d4b07943a64ea38ba2174c5b04ea18c6a31c274fc5dd11b5386e4368e1a8fab1f5403089869d3b290c5038b689d371ddc56a4e99836e0472286c50d0a161b7a74bc7010bb6214a74ac3db06853a4e47189609d231fcc44a4e8f8b561b7a746c1ab09293a2e3a58745057e084a744c2f308e13a1e1f18e4f84020d02715c25304a207541124d8d9b1a2582500c2f3140131266248d789c3b2c742d88ad898931fcc4378707112a0af4159874d0f5e137c2cb8c489b6736cc72787191c222cac70e8b091c562bba62ecc5d0771245e46f89169d0b08dc00d81e3174d18963128ae30c3e2b4a312c61d0c4a2b3a741c2f3071211c2740c42d06a139fe48480e09cfb2b644d98a311c35393e6d98e111cd2384418b8e1d16122a2c57e85d510a61be47278c9303ee39d443787470e961ec43f384e5164a2b7c73dc7731cf30bcc65d4e4f8baa0c5c584862710a6184425386130df2295450b89d513ae21bc5668e4f1c361c0c58d8e7518b22c9473c8877154603dc7378e769cf32c9458d84f1142e27543b082e5104615ec2cb8e6d1cee02ac07b89dd04662a8a73bc00912de342427c4e7596361de43bd8b251ce7342456f4e7185d62da2737c5a90dbd39b62f084df097939ae3dc8b669b6738446d988991625397e17588329b671b3c1d68db31c22397c734c899164d397e7088e5f1cc6399e44c8afc9ccb10c42178b689cc70c5c730c5d510a5397e70886fb113221b45458a111c9d39765818e5b8df6214a72cc0e111be243a72bc41d17dd395609d8b589ca72dcc728c91301f5393e4eb8a551642386c5664e438b62146a71fc0a1013a1b8a70dc6930d22377e3f18bcf112936ce6d984151c36377c5568aa9135227ac5578aab0b9e187434f85ef099e13242f880df01ae38a632d8e3f0cad389637d8ab1101e2aca6efcddf1c52393c5958e250b9a390a712c5cf0d3e3892727caff0d3e2bca51cca39002a004400989769bbf2cac6ef8ae515fe38ae18b85cd10a6184472486de9bbf2cac7158ae10baa0c5c6ef88529c5717347158e249c8726e44fd8a3714fa08141c88e209c570c5c2e688531c8617347154e25862e38944294e4d89aa00244b34e4b92ea150a724c4a70afe17bc28585611c71377e37d8dde9c8f1bec57a8e45901e2bda721c6fb1506203c5424e258df6389270dce11113a386a720c31710a538fe30886131c760624429813d0632236c48f4e3d830602d40ae813c9c771bfc7134e3989aa258471bcd8d09f138d62178d509c670c9c11c4e318ad615d425e4e2f837238b647289289c4f00e42c184f9001225ba710c31710a60d146a786fd0dfe037c06b83e316c2325470fc4d10bdd36ce70f8b2b1c4e36cc45a8873156136ce6d98e211c5a22d44398b009c5b173c71688b510e62c2a716ce2b116a21cc5414e2b862e0e441028c2b0bde13442648853197e0d0437f86110dbe037c06b83e3007202845ac4e279c3e38a47138aad0d3e2aaa713c3171c4d38a6571869f15c1389e71085cf10a6389c34f8afe9c4f1bec34f8e259602388e4078b029c4322d44398af49c3f386c70ece111131386e7088b2b1626275450b8a5315162ae45778afd040a17541c883170bde214c26884c90be20d0432d86ff015e057c1f18b589c331bfc5a14e179276150a70ac38d072229da709c39106fa29ca508c3db1421384670886a90d662bc2708cb090d3e2bf22c7c58f0b3214d2707c5af0b522da2706c61314d603d454e4e0b931632d44ed4e09953a1eec54c4e07873601141294e0396261db45454df1833607326f7c2e105ca07d26f3c08b011e1b426f2c41d085a2a3a6eccdd91bb72c843dd8b129bb32c846dd8b129b9334ec3dd87289b7b276c4c58dbb8df61ca26c9cd93163a1eec5874d67805a359a369c0910da91b3e36980930d9d36b6047808b0da936962f0871310d136860d281069b3f367c31e864114c9367e569863f14bd)))) (q (q (ReplayFast.packedGroup 6 0x3e7633f8abc9f37231c7cacf9511353e6606e8d409f2f03742f94f959f2e3abc1c889d1149e284c3598afb1f2a001e35d8ecd0c422dc40034f978c5e1acc57d8c751f2b19d45764f939f160fac64a8f918f9621f21f5c3eb11013e3e17788349f1b360c7478c949f170fa47c4c7cd10fd3e1e155887e9f0b139443787449f071f0c43f4f8189ca21bc7454395872a3dfe0db84749efb12bc2b484ea9dcb1aa46844bfd8ef62ff273acc831ce93b8e47688f49db316a42d781af08322da273ace351516294c50b89d516120e4473a8aef1db23b945894ed99c6a2c9c5848e75076a3b8c4628acd1db2324a7bdc5cd15dd3b6657781f70fce21ac31983170b9a3b62771ce35164e39d45848a8b15de3ccc7578317076a22243198b7115162c943b98b2710d6294c50b89d51dc61c6452989d50b9a214c2f784a31ef223d447c8965130a13543eb8ca49ef316bc2b2882c9dc7173442985ef0df21c0c38084bf11b62c6c3a288f50ef63b8a7adc6e5030e06e276cced910a53d3638088529ceb38d45938f4d1c6a2c245458b27076a39d44628acd0bd6285c4ea8cfd0cfe2bf41ed8391062e189c2ea885319260d0c7a4861103f23c542538e589ea313cc7b64e77836a1b8273ace35164e3d3471a83b5119e2c9c73a8e35164a119c584867f15fa189c4eb8a5514a627542ea8f491ea2184a73ace3515160e445928b27142e275458483170c7e39d45898205068a19fc57e80d3062e175430888530c261bf437f8e769ceb38d45848a8b164a1dcc1c8863f14aa043c0278eaf1ef2275452985eb19161c647bd8adf1eb61b7c2cf85d50c2213c473a85309ef716c4747804511ea259426b4f79964e3dde33f8afc9eeb1c143c94f5b897e13947ad8ade9ee725942694f459e8a06ea7b8c5df1c213dbe27286089edb175c3084f6b8952150a7b4c0a11c1d3d9e0778ce69ecb17343084f63894e13e27b0c329064e27a27afc3db1d053d762c685c89eb716c475f490d921a03827accb731e5d38d66418e349eaf1d344fe87ae9eab179c19488689ea71de438287e70e8d3d466bc829d1c5b1b8436f8183037216bc7164e77822235d473b4e359c6a30dc44c8e110cfe2c1a7a7c5ad0f6e20b27a6c67f1c213d2e38a88689e9304dc32d4f4783723d1647b89289e8703bc08d4f4182da02fc0754f3f8c4e38fa721c0390066390c4f94f3d951e231454f4e35986e22645718ce315c6188453f8ae31e663abc5b8889b147626f44ff86bb000f10bc21684311e5e38d477c8c7316ce001c5db85cd0c2a17bc79dc4cb09f13ce60fc83449e6f1f743a64c8b862e0f946454f35814202743724f3387223b32798c8c5139d3cbe218842f167d3cb62d284f50a353cae37086df0372158c7164e81863a3a02794c56316d13c9e265851c9e4b32cc2f74bfd8e0a2ff2791c6b711313c860c480b5027d3c7e0c7818502393c760c98f1b8d4e2cfa78cc01313113c5e05780e09887310c4d248fb91f603ea78ac0ad0bb2184a789cb671c322cfa788c30710953c3e2d286e29e1b24a40dc4f0b804600845e9811a9e1313943a44f079a9e3a1c782c1f916b13c0e2ec80b50c253b8e2658ade876b320c1da4ee18d76226270cc6ad1dc130ee61d88949b6724ec59f4945922e214c396832111b1245e37f86fd16e50ed66d983b5160e245c33f8ae2922f29fc584891711aa2b0248bca3d137e369c57f8205062e0e4475d83d9068a035c06e8a6511361db42f58a3b137a27fc20a8431085a10bc54b839f09220ba4125821b06d203bc59585cd0c26185442986bb094e38621dac945076a2a245938ee3122e29ba780cea11dff17442e98b729dfb1c1c3a34ef991c631cc46d84c51929245e06e838f13a2293c50983171d0e245c1a24ee983d60a52771ca8907223b8a71ac4311c693b8e5448ee311aa2b2a771c9d1149e284c7748d4f13a2293c3198e8708ce284c0878ee9113610bc2188ecd1dc61ab44718c9511d23b9c2168aa1073e105418b83d90b9a214c24881df05d209242f784cb00913ba6743891783f23ba21dac9451b660ed448b8a8a9de70f6c5b24ecf959a105c551491794aa294c50b89d513ae0c5c32983910c663b947668e871626369c56683db19260d0c0fc80d71d9e245c769813f0775245e1c88633062e29544eb8a53142e27547728b131b4e2b341ed834301ba035c64981f91d0e3b3420b841908363b9c35385cd0c26184407d84f7122d3b3e48f892111b613144724e21864e0ca44ee43b59c423bcc7098e1517de18cc1ba8415076a215442d836d01de307e3548ce6876b10bc2188a211346369c54089e31342287c18b86851866307c54387b10fc61d9454286fb10a632b43958ba3105a22642f6833b1d9e0ed436e81691c1d3bce1c88e209dab133c2f94e21862e3b542338e211de63b341a280dd1df23bbc778889b086210bc3548ee38c663b8c77dc1b90dc13be618b8bcb0eda3bdc7728033006e093a77bc09b013e094a77ac4cf0ede17bc4268bb09de7009410281f904023bbc7788ee89dcf18cc7734ef1932627646d38a029ddf266404c8da7147d3bb625188529c43287c51089a11346278c6d3863315023bb42e68e209ddb28844d18da71502278c4d08a1f1d9e07fc7744eeb91c6325426885f69dd318cc766889911361abc356842f1dcf238c6398c95098a) (q (ReplayFast.packedGroup 6 0x26aa824c313005600a4211835108e6411e07781ab02514116007800d001619fc34489770d4626fa821c9a320830c2413a503f8ec2202411b5035840a26644c9801f1f4a40d45d8503d8dfa1bfc5b0503b80d600a4016827104ea0b5c18750399882275a81bc2f3049540d637e86ff16b128361798a0ca06722d44eb50318d66275a817c5cd0c463362816c133025e065c0e7502b8a663d7429b5029833e19ca813cb71040e07fc812c0df204713442648b58a0431ec43e2901f8e9a270a695c61d1a554076015802903820404094501b805600a41b4812905ca070404b5019801a002c200832ea02f066c0e74d31840e34c23f0c7e10fbe01d280ac0f711b5404e25b858d0a0d30a644a874702fa30a2808c5cd1f2f188c7cb500f8b8a14d2806c4ad0a0d402e0b883d4a0130f4415983d6a00f0bcc802c7731065400e1a88fdd0842238a800c72b1fff213c1a04ffd88aa0f3a7fdc55d09a53fe642d8dd69fef28f4009801113c13fd642c867302fa15ac03a4b5783fe2d5a7f9c3f70fa221fa7f8c6ff1fdf0c644294fed80722d9c7f34feb87ce0d0a7f4c70f0e22276a7f3c5871fcb064c59f4fdd86a20b441a94faf8bae13cc30a4f5981a60c6c1a14f338f1201342994ebb8026005401e4eb3839604ca4ddc3911d7525166418224885f120c5fd4225883a10b47e58829062e39d44a2861b044a0f642178a13149e27445508acb07220d041a181f901a226ec5768c6501ae29bc32481cb073e014c56e81290b9a03bc67386150d7613cc7ac49bb9d5e0e443228a6f19163aca273c4e712e110be1ec841d07223aec2178ac3138629047d7442f87220c5c1ec861b1fba0d040fb841d0fce21ac6098ac507220c5c1ec834301ae3ccc1a081f917963abc2178431080e19e423c8d77132626644dd88990d6e3be27efc0a1013614745174fdd883a3ef6344868d0cf211e44db8bcf1579089620e842d082a20a41128fdf07223abc6458eb31f57338c5764eb393a2293c509861b083a10bc21684310c862b743bb80451d6613d46398083126e253417c8e2a9d67146c28c8c0d1f550896461841d085e10b420a88291d5e3f741128eb310d6338c7de4eb3885a107430d8391062e2f2c46184150dde19e4347847916e23f9455f89af145627bc2e788991d6e214c7598ac69fcb19e423c88c3092a0c1c6bb89a713763e742e78c77133d3f76461841d1fba26bc5168c5715793f7646184150d121bbc33c8479136e12541838d769de308143b68d3097931acc57949459f9639d47ee841d085a105418b83ad072225141ec8c6517922a845658a6f1192072c1cf8497057205f42084bc987220f6475d841d1de221ac5e44ef19186030c56189c31f5d2f2646180c3062e0e441ec8c65083a10b43f3868d1de22f3c014802b134e267c0e5839f026525161c8841d085a105418b89451d7631947ef88c31f7a21ac5e44fbd95862a647ce8a669de30d040fb8c131589251620e842d082a25146718fde928b20a4216842f083a0f8c11284151186030c778886b1586270c54c86791aee2bcc18385cf09220e7c63b8a66844b0e4418b8719040a1db45e583451f6a035c7558945044a214a778c8c301860ebc1f183e5083a22645e48ac31382280c4e18a3f1f7a30cc57985cf0d6e3bc27f0c5cf0cb53f7620e8fcb1cea0e4444c8fe115da28d44db8abd0d1e2fcc7ee8ebb13e22b927eecaed136a27dc5198391083a10b420a831707b20f941f18fdd1fce2b94102876d068a034c33c8fe515c13f9e461841d157a26dc51a84151aee0c1c24a86f110961de45734fe18d123f827f2c6b71e5e399448b872b0aca1cb27f1c6411d7d3f8633a86b315f53f7e5508acb14de23247ce4fdd95da29845498abd11863e727edc1cb0925089637f8935128e089417c824a9fb30ee40eb82a105013f5e15082089fab1d94540411981ba04627e9c1d904111b5e0fb86d69fa3037408d4fcf8f8a20d27e6c2b906193f2e64180069f93129c5b04fc78c423d927e2c2ed08e13f0e1c58c649f83173453d4fbf87b2353a7dec9c31f622c327ddc4b50b26140a7dbc70311b53b7e1028cd0800f001c76f8007151239d44638fb711313ee64bd85b29f6f278c4d189a11442287c54483170d7a1aec3598a7d1b4e19fc5408a7b0b9a18844298eb1167e2dc448b4fb18d1e3ec27dac033006e280c102824e9f67028404f883297bb1fc45ee4f9f9dee081451f4f9d83960e7c2494f9b840a3bd27cac68915c11026435840916c71c1c3ee802d005e1d32061c0c316c53a1e34489b6800f001c1c88e8716463e7c5654e879f3a2262003cf9b1cea22647438e751f2a001c73a4fb19d6e3ebe2038d769f5b173c18b80d7027602ea778ce650a7619725b1c0a501521bda003c391062e2f2c3b986b31f5a17343108853000e08147d286fd0dfe3bdc5b18eef807200d430a40078c421acc63a8eef000e3bc44fd4eef9dde28da003c3911d5e0c5c5e5800711353eb6344867915c13eae2b08e649d0f3a1c5914fa980923e9e129824f05920be2743c6b30cf22be25b1c3171d0e3b341a28b6319293e9626887c71d7110265de840913e13e8e26585ee9f3f10747d04f9b9cea22647cd88cd1f3b3e7c44d83911d5e10744f78a2b135a1acc0038f9d157d3e7e7cf889a9f430f6c7444f9f883a18bc3598abf18ea) (ReplayFast.packedGroup 6 0xb4117827104d61e0c1748e0513652dde40d809693372ddc4db800f001600344cd898f16522dc25bbc00f0016003482589e5064a26ac34489d320422fb2594c00f001a002c433885b005e00ac30d863b20dd266e1b0800f001a002c82589e5064a26ac189886710b600bc015899b135e0f6c5bb860916512dde006800b001e412c4f283251356266c4d783db06c20c4c3228b2996ee26da4cdc00f001a002c82589e5005600a41cf81cb0266186c4cd4361a106186c1c9899f06c226fc4cdc64520f50d86841861b133601a4035806d0016003c006904b13ca0c941ba838d13d20e4c4cf901d16520e444d18867005600a40169087025203bc1b0826b0bb2184c17e869d0d3e025c4bb85970ce5421e841861b001a003c0058393133e0ed400e81ab210e27b4323908999fe26ca843d0830c362dc2842c22b088e0da2841c00b001e00341ba838d13d20e4c4cf886710b600bc01580290c1204cc4db81cb01ae2e0465f504b86fa03dc82589bf20fe26dc310904b137e41fc83d508190c222d434e8612a0ff003c006800b0d12416a825c861062641cc8258351082a1764309869d0d5240ca83ec00f001a002c3bd898c9acf003c006800b076a007442d88650ec61d946b3504ba09641cc83dcb71136d41e620b89aaa097003c006800b10ce216c6af86ed137e412c4e9867f12ee177434f861b0c25416642d802f001e00340058865005a1d343d8888920b141de7b4882ca0db03dc1a8505b93a6412e43e9021801e003400583b5003a216c432802f005a40821dad06d13ae0ed4005800d001e416c4e988c5135e21241da800b001a003c82d89d3118a26bc836904b13ad418e10383ed0681416e1da905b137e2324831505b9102416c1f389aaa0b741b44eb907310fa2204156905b13861f3c44c86af1c3226644c9801f064a269c6fc8b6720eb374459f5073801e0034005886710b600bc015861b0c6641ba838c00f001a002c3fe898ca0df18244f6506d876a22fc4d7800b001a003c45b906b98d2274a834c00f001a002c2ea85cd20cf25dc33f89ec822b06ac077802b0052186c08a812b133d4196211834e876b0ed4831c9af001e0034005904913ae23544c183251093309c4d343b5801e003400583b51092275a38ec71d10f9418642986eb8e4217ca1dac3b510ce216c017802b0c36182431089b6876b003c006800b06261bac4db905b13860ed44e9905390fa173438ec8530e3a17ba66fc3450e4e17da1dac00f001a002c1da83750dd626dc189885b20a622541ec9019073e337a82fc6fb191941760d986e4a0b7216c432802f001e0034005802d0e9a1ec43f3905990fa274a6b3cd671385410e37d8e608dd7003c006800b11321bac33a86b312ed1bae35489be876b003c006800b10ce216c4328999005e007c01686eb13da357c82489d720b227a482183b513a621f44408c830f620ab41ec83f913061d3419289c3134e1f3c1be8b6718aa186c4cc8993001e0034005849109260ba418486ef131226fc1028e191b96092c10f8b3e876b0034007800b0dd627b482489d720b227a442d88671abe186c8228689137e227437084150356125c249830908020ed44d55059801e0034005905913060c944d38c6913a641146105059801e003400583db083a220444e904513a54126005800f001a2126402898c8dd72184375884913ae412482688b5101a202c41e8dc5012d4136222844b1b154126375884913ae17ac826885b00d201b466090191016112c6209049101a1a543668096a09b4164432802f10b600b43a689c31092275c375800d0016003c0358069209a0e441be89a313ca0c24192844b08221242826c00f001a002c1898341040a413282cc84913ae1bac006800b001e218442d83d9112a274c1f38983088a203445a84931016066c04b4849801e003400586eb10920e44826c9a320ae4102424c00d0016003c826884920af1e044c64849801a002c007831310b62194017802d131221241ec8341040a270c3a687b10fce21fc4e94849801a002c00786eb208641344c48849062612640d59057131e037431d8c11068a264410287851385415e375800d0016003c821904d131221242488499082a225c2f58313005600a40e583b513060c944d38351138e03bc3bf864b025d2126189885b10ca264c017801f005a0ba4424874d138608141a2825301ba035c7558853122e23ac02486371de94136006800b001e1bac189885b10ca00ac0148d67138641044c4820506820d141ec80dd133e415c82c81cb092604a4826835f021941662f5885b00d201b441e88950d35415e007800d0016410444b84910932072c0e083b51306110404b8807138d4106014802d2081410e42d8865005200b43b18d6713861db482150558b8a14da375c00f001a002c42d89af0dd60f641f889d3112a414e3ed87e71396270c37d8313191941463b682050e55413e0d381a107a5413601580290386068c094504990c222d4406880b0d92025a375c00d0016003c4d7838d06261bac66fcc65131d1bae4d7904913ae0e3466f89af10c20c4c034802b00521bac09480ef19d21a7445a841506be0d444d346eb90c206ac2398415116a1bac80b4cdf801621840158029026604bc0cb80ef021a0d7c66f88b4a093003c006800b071a0c4c632899f20922794825c32511aa))) (q (q (ReplayFast.packedGroup 6 0x2c007800d13ca0c944d5901b06c20c4c4cc899300d601a400f846707b6324c20581d90e422dcc4e18913177a03ec4e5818f03223172373c3251356406c45c88c713ae23544d7435fa0fe26dc005800f001a406c33c89770b9e04544f285ef064a26ac1898853094624744cf8b2906c20ed400e8993003e0d7c4d783db192623540ec872113ae2d84840892b082a3e847eb83b886bf002c007800d203619e44bb907f136e21840158029073e072c094813319d20d7c37386b320652ca683f89b70b9e406c007800d001600ac0148375071a27a446381cb025203bc1af8ce9210240c248ed07f136e406c59480dd03fb003c006800b0cf233144bb4115923a406c006800f001604544f4831306fa400c1a880ef069e07f407c80f5213a275c83490891bfa2e043108e86a113267c006800f001627a44cc8993005600a40d58f470252087c1d189a2a0d31aec44f4dfd83fa0034007800b022a27a480d831306fa400c1a880f5133e42744eb906901de42244db85ef1bfa264484c8dc79b8e26fa84ed01b10c222ec82688b4a13300ac01481cb0c9204aa6fec313001e0034005837d20060d4407c891d069e0d846b383b5003a216c4328999132600bc00f802d0996133c26089c30e96271c3be8989043e08745b088db192a31cc1778dfca113003c006800b076a0074433885b1abe41fc3239088923b42640b28167123a26dc84dc621197d422684489bea1330c4c1be9099123a3b2c4db491d801e0034005901b20fe19fc4df89770d3e247284cc37d02c60c4c1a1509788ea0594238508b8efa263208ac00f001a002c1da801d1ace04540fe908b137e0d2c80d886110b620b43d8909713ae22e445a889507820cba84bd0031135421e1768832822b003c006800b06fa422c4df907f136e421c233831320060d3c1a88d67076a007442d88651332264c017801f005a425c17690210442423423a84710f62158c4d9811502ca1d3464a89c31d46335284bc31306fa400c1a8908b137e03e483f89b7210e406c4cc8993003e18848349093212a325447185811ae542562b08cd2a12742442398163197d42460b38cbea117421c2338313001e0034005837d20060d441a783b5003a264c00f908b0b622644846909101f23da2848d00306fa423e0da83ef08e5423610d806b005200b4162821f061e268c4e3878304dd422e1be907b136e41cc843831320060d3c1b089991326007c37286df030e06d48458b8708de0d040ea86a71df1422e007800d0016359c1da88330039421e801800f001a002c1be83b5003a0bc41f68470a0f741cc80d800f001a002c33f897720b71a7c36f505981be17c2822c00f001a002c1da801d062626644c9801f05e211a47658e0ea03320cc23686e4a007400c4eb901b03fa218420a88b5062641644e1901920d2214a80cc00f001a002c37d89db101e271a801c415001e0034005901b076a0074433885b0866108c21a89e9200627b46af907f208a186c4df8d091322191c4c7906919b1400e007800d0016406c1a5901906fa359c1da801d0626216c4328999132600bc00f802d20b61d3444a89c3118e26fc8398e191d7a2cfc47190030f92337c06f8c94a0b7003c006800b1132406c1a58d67076a007442d88651332264c017802d0f622224417882d05d2160482d8b3f2006270c3a5907d136616c44df8679039625dc4c7906f8b9e31da801c3611ace0c4c4c9801f2005412e44c89d6a007245c429872b03fe3bfa0fec1fd1b172f6c4eb41fd86fa003c006800b076a007442d886500d600bc01681fd0f621d344e187b313b6362c2ca87af102e0f161e282948b2b003c03685949b17406c42d88a9112916562ca86630aa507f6007800d0016359c1da801d03fa20bc82689af001e00340058313076a00741788b87034e1a741a58d8b08ae025c36389bf17021b8436f81b5200507f60fe800f001a002c34e834b1ace0ed400e882f105a0ba482589bf20e641bc83d89e920b6420e0d586e0a0f7003c006800b06262e1c1da801d05e2400a82dd05b203541be80d800f001a002c48e81ab036a27a482dd0190929412e2ce800f001a002c36480971036263248ed0730dc107f634e901b117622e44d789bf20e639dc189800f001a002c1da801d1ace406c45d89af204222e44df907300d2405c34e83611332264c00f904b05e232ec41a85a907da11c423b841703fa10840db8977167e31cc1a18341123a242c07081fb027a173c46d8659093e17ba0fec00f001600344c8805f0d3a0d2c80d8361062626644c9802b0052007c366810d20d233643098611133e03e40958b3f18e6191c4b189b70bde12741a088db03fa1352825c00f001a002c1da801d1ace406c45d89af204222e44df90730d3a1b7c801c00f001a002c1da801d062626644c9801f0b5216bc7b48c9501f2400a810c2ed105d406e005800f001a416a1b0c00f001a002c82589e5064a26ac1b0899b9906274a1b0c00f001a002c4cd89bf06c20ed400e904b13ca0c944d5831310ce216c80d89af07b63d641a1899f01ae27b46af86470cfe26cc66e8976a037003c006800b133626fc839904b13ca4084620904d0d3a16742ec861301de03c44cf839f20354086005800f001a412c4f2899b064a26ac4eb8e35131a002c007800d209627941ce899b137e359c1da801d0052) (ReplayFast.packedGroup 6 0x100408a806b00d200bc007800d001600b437c874d0e961ec43f387dd0ec6007441689c70ef6226c4d984150b620f3c1e889bf052e19e40488154886b0eb4007800d00163a344e98401086a25ec4a789230016003400782050eda0df418a8467068a0d040b383fb00be0a94156825320a23ae469886fd138e276c0c89073137e41ec703863d0a2a06e4372507b92c223a402480dd09a541ce007800d00161b643fe801d106a303428a85b2a0d308144c9801f1d721cac1a284a30dfe2d8406b8e86886b002c006800f13a608143b6837d062a264c00f8345068210d482886ff0dfa2d8406b891d93da3a1c33f891d137d10d60b3800b001a003c4e984671332264c00f87b1055a0fec4aa88f90f8e15944e7872d118a1bfc37e889516c221b406b89b6832310d41a88191113941163e7887ca06702bc09e4e8d90fa34344e7800f001a002c7464f8987ee3e22818c78313190d7e61b89be83fb07f41af802f001e0034005802d003a34344e1887d0f62422c3a4435fa062270c636835ea063003c006800b10fa3a363dd847fa0e2276a1afc02f005a1e1c3a441fd847e269c1be83151fd60eb41da89d708ce003c006800b13a6100423f898f06be273c46283091d1a26dc31d80dd03fa19e44df8c650be217dc1a28dcb1c320aa4819894f12f60fec02e81650dca047c28a85b483fb26dc06e863b00d201b40fe86949d1b003c006800b0cfe25dc34489bf0c7e1a8c44e86e1082a3a321afc00b001a003c4e983ad08ce40c44df904513da0d7c33f89770d462e5a826c6a3113a196c20a813507a10d7e007800d001619fc1af50458c7e0df418a80dd18ca0d1463b8dcb0552386481988e9129e41140d983faa08b1b9408f85b1009540ce4cc8993003e3a8c47181d503ae10cc5c382d2a063002c006800f2036274a80fc3fb11ca254a80dc00f001a002c33c89770d1241bc4db4c3998721d9443589c288ff003c006800b07463fac20089a706fa0c5408a806b005600a480d81290382407c23f82fd079e0a5c04b88111319407e0068feb0802269c08a806b005200b4135821b069e10541e782dd052e025c408823c978723145e1501b9fd610044d3837d062a045400580ef06a210541e8819d0219001e00389d6a0071df461a4eb3805600a47594feb876a275c4d58b4f134d3f5e24f85409f930f9c6ce4f2b990a0f42769c5d5172d2ca607c8612876b269c1da8b291e563b4a61cc763005e00b43b28c389db330d44e34ed3801a003c0058ed3062a113c034806d1fae3fac7e486950d9a3b627e4c11511463f227f5c44f00d2003c036800b10be17a436688b511761a6a7ebc00f001a002c5c089bf1da600ac0148fd70bbe25dc34f8b970c26267c07781c10bf204aa7ebc315022a271c4398fc990d23e8637c88529f27012c08d4f2b876a003c006800b089e23043648ed99ace22d2769c855001e0034005844f02fe119c034806d1da6267c76c88b50d3a1b243668b811e56274c43686949e5726fc4cc801f1b06220443e82ad1e553b660e0837d062a113c44b802b0052003c006800b118222ec45f88a9137e2e044e9801d1db2184c30880ef01ee04a40d483a3026a26247c98983029e196c4bb4f939332264c00f83e71a9e214c7c981f91f913b660e0837d062a05fc233800f001a002c34f86a712ee3b6407781a9029e3c9664189aa9db326644c9801f1fba3b641a84ed390aa003c006800b06fa0c54227817f112e119c4cc8993003e18bc07a8fdd06a23b4c45a88c1117622fc4df89d3003a33643538ed991ee238c4ad8f9308753b4e34e8b969bfb1da476f4de381ba3faa594c3b51bc62ca4227800f001a002c45a88bb117e274c00e898d101e31844e54de3801e00340058d6790e62632594c00f001a002c366835e876b0ed440d800f001a002c4c6482b88020f3a2cac6370c7a3a1c4df43b5812e003c006800b103226321afc5d512ed04566b3800f001a002c1da801d10b62194017802d06be26fc59489a3022a270c3a5874d0f121ec465289b2822b003c006800b06be26fc08a89e5064a26ac2ca89af19260f6c1c68d67076a0074433885b1326007c1038de305da20ac41685b1132237f4239841b208a3da44f68c8b1abe191c4cf4dfd9332264c00f81b5035e383a415c00d0016003c08a89e506be26fc8398325135616544d78c93040e378c0ff83b5003a359c75e89991326007c393882b20f61b944db81b51e49378e006800b001e04544f28325135616544d783db071a0d7c4df8d67076a00744cc8993003e11dc4198471036a3b62594c595135e003c006800b022a279419289ab1ace0ed400e885b10ca00bc01682f3142220bc6f189c28b2b0d7c4df9073001e0034005811513ca0c944d5901b076a216c432806b005e00b459488bb1882413434e86e1035616544c48db5092a0f6444989bb203d36d616d830c8b2b0d7c4df90730016003c006811513ca406c5948c410d3a1b840d58595209a22ec1928d67076a007442d886500d600bc016839d0926125c44982e905fa1d34417829513861ecc3d789da96530d7c4df8c3713ad247669189768dcf106c7694431886236d21b0c39318c90d7e83f89b70c42002c007800d022a2794373907f136e406c33c89770b9e17bc48e899f062600ac014885306be03bc1b089e9073e072c09443618946)) (q (ReplayFast.packedGroup 6 0x1a7434f88b512ee201433f88d098c7269c0fd81fd135e0ddc005800f001a09044c18119133e0c5408a8069005600a407780f7025203840e7819506860f641e84245934e07ec4df81fd135e0ddc08c899f062a01a4015802906a203bc8478245047e0e9409487218356073c0cc81950e4109164d3831503fa26bc1bb81fb137e189c1a880f7069e17ac37789991326003c006801f001609141f883ed13a619fc4bb85d50d3e3a3c3088b6711ea13d42798b3f0442236a122c9a7062a07f44d7837703f626fc313835101ee0d3c37781191332264c1a1824508e109064d381fb137e04644cf831503fa26bc1bb89991326003c006800b082e0f6c63189ed1b7a186c32389b308e606d40d78d4f06862fc41a88471015a0904122c245170e0384484890f11c623bc0238f2c98c7318c6dec1fd00d601a41d6840b135e0f6c4d384170232267c1bb802b005241f2631c1fd135e269c1bb83db1a9e105c5f8821b03f617ac014800f001a002c016864b08e20ba412089a3206209ba390c1fd135e269c1bb8115001e0034005847318c60f643904b77925e082238dc81916ed17a60ef907a85070b9c23141fb9b7a26dc4d386d90232267c18a81fd135e0ddc141864913661c6c4eb8feb20aa1bbc0fd841f170e11d40dd8925124e23b42f446ef862a0ddc21080f906a107ee0fe8dbd136e188408c899f0506192438d89d71fd626cc2e68999132600ac01481fb11d62cfc27a86110c2a1604077851b008e08fc1d286ef02513c161008f0483f707f44d789a706ee0c546de89b70c4204644cf82830c921c6c4eb8feb20aa26cc2e689991326007c2f488e911da238c27a86110c2a160407b85170996130447a8b7307da07ec1a0505587de3b2a2f4c6211332007c2f483ed16ce132c6694feb93661dc44e38f27900a273a2f4c62106860d0406b89991326007c7938b7303f207ec02385e89e4f13046694d679326007c1a681d51fd50916174821b005200b43b1824504de268a424c6bb09ea184238dc1fd109226ba2f4cb67212a3c9a141cdbd001e003400589a70232267c18a81fd135e0ddc01580290506217c2f48d6713ae108c38d4d6783fa26bc4d3811500d601a4007800d00161b0c6b38415082e22d44c188b908260f441e7814f20a941f62398c3920e706ac0954d67934e04644cf831503fa26bc1bb802b0052003c006800b0e370d44077812b035611cc1f8867913a50a0e0fe8119133e41cc1d28283047e36f44db86210b9a269c08c899f062a07f44d783771332264c015802900161c6c6b3812b01de043461c8fdd06a6184c30a817f07b2161c1a08c7303aa41ee49b82229acf07f44d789a7001e003400581ab18c6359c4c14c6386ee105c6314d678232267c0e181ab134e07f44d78377022a01ac034800d0016359c1ec8473082a108c4eb867902aa0f5c82ac2e1012e205414b4d678232267c0e18d6720aa41e644d89d6a0ab04540358069001e0034005867902aa0f441ea8457052e2dd44c64d67822a01a4005841507a219e40aa471b83fa26bc4d383770232267c0358069005600a4007800d0016274c20983f1187204ac0d584730846275c6b3871a9873269c18a81fd135e0ddc08a800f001a002c077810d033a0d440d184170e430f444c14283801e003400589a70232267c18a81fd135e0ddc08a806b00d200ac01488550506270c43589d308260fc438d812b01de04340ce835103460f4483c471b8232267c0fe89af134e0ddc08a8069001e003400581ab038611cc20a84170846260c4eb83d102aa1b0c37988b4850707f408c899f20e60e946de871910e230e46de89b70c42269c18a81fd135e0ddc4cc8993003e1c6c1a0834519260fb41f780d719a6134426488f911ea250446d86ff0e560a0c26789b285071bfc4d3831503fa26bc0358029001e0034005802d0e4200743d990550b3e421c14181e10436271c3c1826f05b60c3a82ac02f0052003c006800b206214da61cc00f001a002c61c876b139e1c844c8471b934e36f44db83150b9a1c6c4294721805e00a43c590548e3707fc1038dbd136e188411f85cd023226644c9802f0052003c006801f00161c8437e871f0e3617cc4e380df01ae2dcc5b088eb192a011c84a851d13221e0c29b85c5105a0072743ce8720d541ce0158029001604bc099819702193fae7d78b729e53108c5bf41198232338c4db4119823226fc6dec00f001a002c0fe89af0d1241aa08cc00b001a003c6de89d303fa26bc67e811913da3c3e33f869f12ed3b6634f8b969b7b269c0fe89af036e0c541bb83f11bf60d045b28ca7083e10840db863f1332264c00f8cfd11061b942c08f2898cb0fc46324d278d4e3c3a63fc2e107ad04664d380f50c5207f44d781b706ee046221ac3ed1fd90ed631c8d2685231eec6de41fd801e0034005898d005a269c1da89d71fd6003c006800b03fa262421a89c3005e31fc4e98c6d0e920c541be81910ef2007444d8899082a10cc7c481151332264c007800d003e002c43e8c6111021f2c4ed83d907f20f441e78b6705222cfc2bd86b7012e053c4bb4e8d805e00b43b18ed898ff003c006800b131210d474689c310d6100463f87b120e6225263fc9c310d6100463f888920e72314017802d0e921d34382907d0f2531fe4e18115177a272c3d0889b04ee31fa746c9c310d6) (ReplayFast.packedGroup 6 0x34005800f135e04640158029138e21dc6b38645137e048409480ef1a2225dc33f906a8243046408a80690242073c0cc836c9acf0034005800f0bd626bc034802b005204cc09781971d0e073a5d0c8751741349e69389be8e37003438d833e9abf167404b4d27823210542258bef13ad30e668a898c8b4b003c006800b0b4a273c4c68375023200a40168c39135e0e5c4d18781045e09c261cc3750722268c3c090408b4b0dd408c8115001e003400589c70b4a345469345a5905230e42d281189a4f0e444c44cab8b9a185261cc375023204540358029005a26bc1cb89a30f5308bc68a8bff04d511ae3248eb2848b0914007800d001621ac4e9887d001a002c007846b005e00b43d887490eae2632235c46b001e0034005824510d6274c42a8119022a0dcc1b587a9020e0e7c63489ae92db06140c3889c8f53003c006800b048a21bc4db86210232040463a898e88d71054007800d0016091443589d30f520074235896d135e0e341f88c391d12262261cc06b17fe0464014802d20760d641374bff85b20c3a4b6c02d005e11ac3a487b1001e0034005824510d6274c4b6811888d71054007800d001604645ff846b13d12ffe007800d0016091443589d30f5200741c683f108e20bcc84589a28f53003c006800b0f5226325b1c83f1169269e06e8cc48f530914007800d001621ac4e9802f005a1de43a487b10f522d2c4d747a9801a002c007824510d6274c016802f0ef21d243d881190f5225b621f8bed13551ea6006800b001e091443589d3005a00bc3bc87490fb21ec40358809052e21fc005800d001e091443589d3022a0f641f383cf130516561718238867f0b9411c42458b2a105419f89c7005a00bc61a800f001a002c3bc801d048a26241c881190f52275c2258e89135d1ea662a8595805e00b44e387050e9a1ec461a877b1366003c006800b0ef2007408c8877048a2624746811500d61d5c6da836b06e61ea407783910232003c006800b0b2a20bc41682f30b6227a44df839f118e263c022811d023606ac06e8fbd0929242e4b683728f53274c19f802f005a271c3828bfe867f271c016802f186a1dec4d9800f001a002c3bc87050e9a046412289891d1a04541ec833f13b62d8c4e983f107ce27a44c1843f0f520f3a390c39f0396123a2d5c19d020d0cfe006800b001e1ec400e811910ee0e44035806d0f2e1fe42ca8cd713d220bc41682e90b6226fc46385a507b2046408a800f001a002c7ce8495131e06ac022811f023a0cfc077824f04360dca2d2c41508d7112c83c4245801e00340058245131910d6168843483bb07740ea8340886b0b242384245805e00b480141fd8e0e3cda0fdc937129104660fe89af03f6269c08c89d7184626fa120c2f31c090466005800f001a09044c181fb137e04644cf81fd022a01ac034802b0052189c1228721082a10d44f6846b025606ac0e781950dc23c3c1e8446b848a002c007800d086a27b40fe8721082a01ac0348d951872104c4458891116a217c6af443583fa26bc0fd89bf134e189c1bb82450e42242c18a89991326007c2e690550b560d4c67386150b4a3c7423580d719a6359c2658435068116ae005800f001a09044c181fb137e189c12287210232267c015802901de04ac2d590828e43269c0fd8119133e0c540fe89af06ee01a4015802906a203bc390812a9217269c08c899f062a07f44d78377005600a420f8b871fba11d40779072848b269c0fd89bf03fa26bc1bb8119133e0c5412289b7121608fc1d28cab1a4e107c10f834e9a4f07f44d789a706ee0c540fd89bf0c4e265482a86ef0016003c0068241130626644c9801f167e3b9c5b3821d212a0d3c2d586de99571734313802b00521a9c6ba904719d126561f68e4e921707ec122864b134e07f44d78377062a242c20f834f20924232485c9a303fa26bc4d38377062a07ec4df800f001a002c12289b720aa192c3778241130604540358029005a242c1a8834f01ee086c67f8cab03aa0d044e383d90f0609bc4028995061e115c1e74cab8b9a189c4cc8993003e3b9c353861109ef13dc655822299ff0fb41a08c63854611c2485c1fb048a192c4df800f001a002c31389b70b9a09044c185ab0c2213c44c6802f005201b43c18531100a20642e445ab882a0454035800f001a002c34f8977138e1c6c40d880f029e0a5c1eb45a583fa26bc4d381fb137e189c2e686ef1332264c67386150d4e31cc5db8cd3093a13e2235c627197d02ee06b80ba848b269c0fe89af03f626fc31383770dde04644cf83151332264c32389b3048a107c631846b0006176407b83530c261a9c83d8c7288d7189c4cc899308d63c7459f85a50dbd11ae2f589991326242c2358d271b1e16aa235c1b508d603841a145ab921617ac4cc800f001a007c005805b01c20d0c1f883ed13a62d9c33f85ab12ee1a7c371405b80b60fbc23b8cff05ed318e0fe89af134e091420f81fb137e189c3778119133e26644c9802b005208fc1d28c631e3a2cfc27a8d27208e185a631c1fd047e0e94005800f001a09044c18245082a17ac0fd89bf0c4e26bc08c899f022a01ac034802b0052242c6de80ef18c604a40e7819507a239dc787cf0f082536f6005800f001a091420a89a703f626fc31381fd135e0ddc18a8993003e0d4c7d7821d138e2dcc43985d90c26))))) (q (q (q (ReplayFast.packedGroup 6 0xd8e2d280dd048a270c235834520aa07fc5f184d1099e13241b1446b81ba09144e18999003e21442f984d1099e13247f588e9192a012c0d8811e86c726644c9801f192a2d9c5b088eb01e23e4a112c3ed040e0d22090c59f1c0101b607986b519cd01ae12289c31332007c2b2802f89923fac64a402d801e003400589d30cfe26dc06e83450057214463b40298232003c006800b1f3600ac08c8115024200b44eb844b06da0dac0358225005222d40d2871a8053003c006800b117e23044c6802f005201b43af88190b9214c2112c02b023200b44eb844b001a0484035811506d608944e7877f067d089608c811508960dac12288290eae1e3a035c00f0016003408a802b023200b44eb844b187100b6090800f001a002c0359031005901ae007800d001609144e18225003a34340354225801e00340058989105201ac01584670b4a046408a800f001a002c1128983087e0dac10d824513861db44cc801f040a41147f98df9049623e44a682f906bf0b2c44d422580d609144e185a5142901ae015800f001a002c4e987a913ae0d8c03589ab005a2624112889a805b0464014800f001a002c0168f2c80d7003c006800b00560d7c08c811500d610fc4fa8401079e0dac16e89a3175e124c24788c51e4a0c321b1c02b0f520034005800f024204641af89b3137e0d8c235843f135640c473a436380561ea44eb8119022a11241b680ef033a0d8c60f89b68f53046408a844b18821ea40d2836c93670d7c4d1c00f0016003480d898e88d7046408a800b020e0db21afc1210056046480e87a908d60d7a3d4c119022a112c620836b05ca357a1afc9bf001a002c007802b023204544eb8d2706da03bc78e8c1f20cd048612289c3136604844db825d899e334a090c02b0232045412e899b024203bc693836c824300ac12e899b137e046480e800f001a002c090811506be275c225836b1a221ea44bb499b8c8a3aca3d4c7a902321b2c04b8235138d1ea608c844b048a268a1afc00f001a002c78e89770cea0d7a1b1c00b001a003c78e89770cfe274c08c81151336260c21f8f2a84bb003c006800b024200ac08c81150f52392c07781071b420d8c0ce819704ba27d479589d2934722d445f87570f190976006800b001e00ac2d282451386046403580691356266c4eb8c4113a6104450a848f04ba268a4cdc00f001a002c4cd8f1d8baa3c72725c00f001a002c0158119022a2f9c1b689ab082a112c4eb8beb133725dc33f899a8f53046408a800b06d60dbc224810688ff08146a0884f1761048608c8029001e0034005802d1e6e26cc09085a5048a270c3b5802b040a1ea423f872a8f5309144e1820513661dac08c8115001e003400587b120e2272c3dd89d3118a271c3d4836d06d6086c11a824b05d2095424b8197012d1ea608c84470892201c04b447f848a270c007800d00161bec23f41618ffa276a090c23f0b4a09144e1876b0056003c006800b003a04844f682051dbe1ea43d887c70f8a1f244e9886d0cfe058426186fd0e590586005800f001a25dc4e98993003e400c81a83450692214418d831902c2196c32e88db0b0a392a81ac11900d2003c006800b02ce03646a7899f130640740aa89f4a007266400f8c9511ca254c7f5800706813fae4c9801f0636359e18c8b60800f002c006800f13a6119c1ec83fb112a22ec00347a9801e0034005824513861dac00e85a5024227b41028999003e1cc439584c3099a213c1a0834502ce1ea44e9867f12ee359c64a82a51f7b094c28a88349acf09144e182050e56213c1a286ff1326007c8348b61137e1a7c78a47a9801a002c007801d048a34344e14121848a270c3b584cf1d7209144e184cf0f9208145d8884d0be6035c06f9034805700ac09089b2805726bc007800d00161ea4015801d207626246b3802f005214c42cf90069acf359c4db85cd1f7a046408a84f10c2a271c07784ff06da3a348014f0f8b3e14c2015cfbd005626ac4d7800d0016003c1ed8317048a270c6b389b70b4a046408a812113223fac801836d06d628441a189a301ba08ac787899ea00726ac4d783db0f5209144e185a5005200b420a89bb134609d417484709fd71ea4007800d001600bc01485bb0a6213fc4c64e8d8232114c228809682431ea4007800d0016359c4db8119005200b4090402b801a002c007802d0f52359c4db8119005200ac4d981219d1a3cda015cd67136e17347de87a90232045401584f10c2a03bc4e3836d06de08d427f8453012d00ae4db8119005e00ac01485310a6617142dd864d024226fc09480ef0202307c04b880d13ad3ef6006800b001e04647cdc87713193cde4d18f2d84e23c96117898c9e3b1acc3094f0f8202025a3d4c00f001a002c6b389b70f52273c787905713453c3e007800d00163a344c8877f13193a361228f9b13851ea62d2800f001a002c3b18245138626bc08c811510521ea44c4878f040a0bcc76f8a1110ee092c4ed898304360dac22984511022025a3d4c829001e0034005898d023204540358029005a1ea2744c2ed1ed13a1e4288ea09acf003c005800d135e359c8354e4f884e2da26b3c689001e002c0068d67131e26bc4df8c6913a619fc5c889769b7b0fc45b24d95916e22d26c7c0ef001a002c007811500d601a408381a3033a34444bb867f13a6104c1e88f249acf) (q (ReplayFast.packedGroup 6 0xf441eb817d056601d26d6c57902fa01d26d3c5db1d3d368634789bf135e363e2018894886f0f9c1fb8437122232526c5c44f116935e65128013002200544f24d77918a0c244254d5f95962adc6b18aa09a4f009c012873098bb01844c387d298b31c7c7ff4c5781923682624ca1d00260054008898e987b0c541bb834e9877219c42f836b06de068c0834c398a6e404c2994c338a52311a614c2f116d12fce24e8f6c97c7021c04280890b96177c308869f1471001e0038ff497bb001c75d4bcf800e2f723f0c0070fc12dbe0038eb696b3001c70d4b57800e30a250cc007187527c60038dde93af001c76349cf800e3122046c0070119272e0038dac8117001c045403d800e00f24e3c0071431023e003808e807f001c01f4041800e0102478c00711e1270e0038d788fef001c3fb49bf800e35da4dbc0071b4d26ce0038c568ff7001c3fd49af800e2fca4d5c00718b1268e0038c3c933f001c4f8499b800e2f3a4ccc0071865264e0038b6e8aef001c2bb4075800e01d23f1c0070fc524762e68cf8913f03740db802d023e3c04475804a912705f40b883d28a8b409c65f418b800e062c189885b12e622244498d790cfe1a4c75b87f312ee276c821898a8317001c0c5801d0d1227845c0808f0d22172433f897712e635e414e803d008200ec018895f12ae175434f8de71a22342437086df132206ac0c185450f52263c0db81b319b227a470789e5064a31044c18eb113b91ea6323812a8edf15a42a943c585660f1238dc2b9061d062e003868913c225cc62c89e910b600c44af89571af219fc14e89770e3633044ee86a31702175432d8657113a386436f86e10316156c212815d16d11c6e00389731af21a244f08c5913d2100c4c1871b1cae277238dc007011e1a4433f855310ca25cc6bc82b30f5e276c201898307b21a24003897713c22184189803112be255c6f385d50d3e365420a8c5c8b4b0a6c161454582f61a5430386030a5d0a561588294895718cc2f8446b86fa341a1b1c5811fc9025e0038096849f1af4122c427113d058626884c916ad04662a284aa822b17143bf853081b318542c38612812f231c7d8406b8b9a17cc102802d09920d141a4884f0636424439588db055a23d2034c39d087e2db2017c007007e00f41898315062e27944c188751a9500b60ff8319068900a6225800f873a0da2006c3171cb5002e06e846a800f001c310800b001a003c00389ed005a00a44d7402d805a0464317899f073e266a014c00b001e00344f68007005241aa016c00f001a002c5c04029801e003400586891701001e12289c30232003c006800b0b4a00a4003899f07420e7c4c489af040a1db401689d700d2272c37d90510f761efc4e9891d048a270c396802f1d56037c035885280d3002c007800d048a270c08c8029000e267c1d08989040a0e7c4d78c931306271c03488111d1901a64e3806901b2204440980970232001c4cf800f00160034014839f135e09144e183a1131200b44eb82051926260c080814f035206ac0e18dc681b3002c007800d12ee00b44eb86b3005a412a034cd8b005b271c793800b001e003412289c3023200a4003899f074226243b689c71dbe203c4ed401f8fa20fcc43f4007801e0034005836313da001c016801f135d00b612289c3040e04644e3887700521694007800d00160e744c4876d1d5e260c0168ff313a500b608c843f022a01a4005867f080227d40aa819d032a0dcc10d824b05d20bbc7988494800f001c00fc00b001e00341b189ed003e274c08c89c710ee04540168161049e0dcc20a8b6501b1093e0878467138e00a408c822f07550586005800f001a0d8c4f6810f003e274c2338d8f01b31a244df402d8016003c006836313da045408c89c710ee043c00f89d30cfe25dc233802907b20f6c4c183ab045e00b41b985ab07a100b608c841508aa2fac4eb401f938e1c6c5a540078016003c006836313da09144e18119138e00a42d289e9073a26243b68205000e0d046a7884f10a2260c39587b1003e32d43e28160803f0034007800b13d2274c200802c800f1694007800d001600a408c89e9048a270c1ce89890eda08141b189ed138e21dc08a8999003e1dbc1a280d901a6001c2e5884d0e561cb42b284a116ce23d44a3896509a60114703824f05920be476f87c513b6274c38683af90da21a2003c00f001a002c014811913d209144e1839d13121db43d489d310da0ebc3d888530016003400789d307b209144e18993003e1bfc37e88e112aa001c4628894875f002c007800d13a619fc4bb8245138608144f481191332264c00f8eb90e561bfc37e88e111b6255447a83fb0aba197432b83af0d3a2fac81c47a9801e00340058029023209144e1839d13121db410289c71332264c00f871b0e561bfc37e904516b11c6e005800f001a091438d89c28edf0f642d2800f001a002c014811913d209144e1839d13121db4102836313da271c4278851062e1cac4c187b1005a1c6e3e287bb02c305844e7402d801a003c00589e9022a274c016886d112a25dc45d88c713ae41344df4363848a270c01485a50232003c006800b01ba0d8c4f4839d131208141a2847f90a217c21b1c0dd048a270c2d2822508ce043c0148363047e0eaa235c76f08fd00be12289c31332007c1a2834910a20fbc2f984d1005d) (ReplayFast.packedGroup 6 0x29043bc8a4d18ea1d543a687b10186329451e4c75818614246658a4110d621bc528864b10fa1ed46799099149125ce6658a410f621f744b949d990ea0c9422a836a932f332c52087b10fce25ce43e8a508e4b00640a941898112021c04280c3147a18cc5b885eb1996290443e8a5110d61d5403285cd18ea35b465f8a1d097e037c4cb8a4d192e29544ec8725145a219c78d8a2912e61f74524904721561d2c1069049052e28e4670869f1a223f8432b83d707aa1b7c0c4853b0afa10541ec904108e125ce6658a4110fa294443580c3147a1d543a289730ec628841798cbb1d8e28c2392c87d14a2030c51e8633132e293465f80df1ada17345b889d9145a3c6c5148725208f3db45104ec7999629043aa874518cf1dec5224997818628f46b684bf1996290443587550fce319c3a24099818628f43198099132e1dcc1798d471976094c84a90668e4b030c51e863318ea28746658a4110d61c924b9cccb1482030c3aa87450e9a1e24132864b208d1c960618a3d1ada12fc2f58ccb14821d5405480a321561d2c1068a45214a3b1c1968a2512e61c9432584fd0a6142ae6658a410efa291278dc31707b642ac42949d9818628f43198cbf01be35b463a8a1d0b9a2dc46658a4110d6276405380a50132265c23388bb16f228a418b8853094642ac1ec83e3177a225424c849514921f9c1d1839f082a1c0c5268a21144a2fc41a88b73043e03e478d8e2ca157128c18b84bf19962904435875513b202644cb834103ee1d2c522877d0ef6288451884cb1e0d2de645d840116f142a60778c1ea14f332c52080a701461df46294b378a062cda852c87310d1428e2118c3ca1430aa4152824aa13f0c94607509d83da08da84cc80f14a94236077908b8c4e3442844c22706d5421e1178a44a103005c0764cbd882e32f217bc47308ee0b2c17b4de99bd217ba83fc5b10ed620b25f1c0c317c628f283ec5b120f71ecc416507988963132668c76519a141de19583cea0e716a44165071814e02941ce843f091d41ae0838e00a0d3158c37242458d5e0912833cb6711d6012264bc0c3192d415e6918a38983f187460f504b8f923252824c5e70bca25ca81cc27504e6078c10b500d847a09aa7c9c7b51695030e0618a350cea11e2780c89d19cb063c3094c7b9ba23e245b440c3a072295463d86bb0d7a030a1f9cc550929030e81c8a5519ca3c0406183f3145a3e4c52889d9014e02644cb887d11020ab41ec9091192a238c6e88eb1144a28a421f872098f740e463d4f01a072295430d8cf281873e4c528887d1f2629441f98a2d0f96159452688c90186186c66943f39f2629446728f010c36192451885cd07ea3e8c1f943f587ea22021f9d03914aa3e4c5288ee10132265c1f98b6720190fce1f9887f0f861f345248a4d0ffa2912780d0391e01411e05280a300c604cc09880bd01d941064ec8099132e30a61768c289c670db47198368a077188466950399f26294461f8a4d18c2340281ac71d09a940c60f583d6a04f188c80ec0dd023d4036806889aa0370d7c4195013873a3452806c9d9013210942138b3ea007127430a4ff5897e1d127f5c3e110fd3f962c0882c9f630c541a74b358efa2cd27cdc2f308ed3e4e33c84789edb1dcc66b44b98972141a12fc37304be0db279cc21b04dd3cde33f84789e6302a405184e50a613cb66b68a348eab291438287549e5705441ea4f278f761caa792c86510ba0e741b64f0199e6295269cc97d0b6933c625984ec990312cc2754b79814e029464047ad8192031c434472586963c94392846707491c961a58f2506ea33cc52a83a3145a2de41f88a510e4a28f445c80c28e4b33cc52a834b1e4a0e8c51683750e4a2de41f88a5107b628a41f783ed07b21bbc678875510d622ac3d64cf1900a29344ec89971996290443588950f62408483b4ccb8e321d525bcc315014e0294051846b068607dc068826f16f204aa392c34b1e4a0c541d18a2d06ea33cc52a80a501463c04077812b01a21c9451a88051996293469c8a408e4b18846788343068a12fc39283f103ee2904528870510d61d2a792c0a50146021476f4f0199e6295405480a3100a29343b28771148228c45df8535146a13c475dc621195533ce5228cf30c4218ac51a8a311d761d52763c0a7014608bc1d082729d771dec5df4d1b86323ce2679c8991a3603bc23c80a501461aa451e867519e628d2732cd25147133c605280a30b9a33c42f94d1b9d7628d42e68ec71a3628c452289d9014e028c04c8087010a265c04488990d761acc3548615147228f43aa86790bde1c1452884bf099621f4440889b0f620f641569091082a3fb421987450e9239942128a2510b628a451683cf18a627f276fc133026202f40864ebb9d7611e2763cd1b146229143aa8779149a3b7c7638a349dbf29143aa8779149a1df451087631a3628c44ec8099010e02144cb80890b9a184c78e861501b2307c35e8a39147a19e42f78a510996142c440887d055a42445b38e5f167d3b1e23c86751dca28f275dc8990d5219d451e4d418722350275bc87710d13ace1028e8c9a371d5452280a901461dec5df85371a3628d274fc6a919f93a36396884f0689395e29a900d0a6d392e26e8e1b8b3612f2707c7b30f3d335631b8cd49c030dbc2ca836c9bcf0a4c3d74ddf86560cb44f24dc790c2))) (q (q (ReplayFast.packedGroup 6 0x18c3f14fe795f62fac5934fcb85da20c27dfc0630d0219f403a4f278df63c9a7d2c2bd042d3e661c58f589e8f319c1b94f3780c6270c3fc4f3190ba217c7364f1980c6005478c4c9780c621dc1b78c970ec13ca60b88bdc91fb069c47e4ee990c2219411bc76105ca08da763c019002e13b403982169d53018c343868b00e93a760318013002200544c14e7d80c61f9c6c88b569cdb018c27287450e96312c2bc82bf00e9392e00c810697bb06745ee4c7583ee0b0a495c78b18e9240e481892a9c930bc42384e3b992a40844714e3583961bda716c04d0c9938a632e8657031a40ca713c78b10952e2613b82c289070c1c24c430b8122216c037830b0886120c5c44e0f81fa022a703c85b10aa06940d3836c817302e409e4599845209c2044c5990111379e15e83ce9bc715ac2aa4dc98c3a416a6a9caaf040a29d26a4c1a308bd34c642c8d198ce605c40a94d0f80de1a6a683cab50f8a2aba5eec0c502a5239e6348ac28ecf31a456446318ece133c31888e696b7018c0088bdc8b1717440ff8b5a8acf162c2b385c89a03103c339817119c315d434d4ccd85ce2082665c0630026005400889d2992f068c5cd4c87809a09d263ac04d04e5319e172808780c6021a632c84d1c9110de1f88436987708fc5224bfd871e3e622a3c7130a8d2fde1c08f2897c71e5c6e44bbf86f63522273c86f09cd207e3df8d30903b207404a881e94ab17547144a518b9e195a526ce3f1c5910de1fc8436928b08fc4a24a45912e3f2a0b0c02502c129060128ea8947b225c71a45478a8e392a51ac3171bc528c604e8f46945b271474e4a298df6383a510c38b18c901b6311806c932b0e244ca44e78fd2139a3b4c7691f4928763188e8e93af12947134997895238ea4b9c7771c0d24464368e7c86c702841b1475580723f9a3a1c7151bcd1ce61ce90848b5721bc5fe4479893e3fea1e2c3251ff90a563848e6c83130b74774412583e20f12061c1e5052902a63868fe8814f14cc2c68536814b018c0098011002a2632051c0630026004400a89e8813303142d5408980c62fda043c01313ad0196024825280c7332c52080631a1e1ce45188ccb1482319c032408584261d32032c063071a28b43a180630e7228c46658a41018628f43aa8065146a2efc798861b09e2324c61b8be314522954192887510d101960618a3d00c628b43a1834b0e720294051863312e606241898851062e28a40328a4d01320d2406880dd143a029c0428129074228843b982f304a6092c23b8471009210d40d788e91222325c21e4085818628f43aa8087010a02240778125183e344452a8a3910ea276443481e32091029e39c8a31015202940518d530a6901960328a51018628f405480a7132e212c45b8ccc8313030c51e8ccb14821d540c48a4d132e341a0c4ca2d0682026641489730e86018c2338ccb14821d541ed8a29064a062443484790132005c10681e3021e0eac61d418980ca294403183d90e86119c43a81891a01026604c84798e86018c1ed8a29064a1d54434904908f10266031874307b628a4192806514a20fb41f783d9105225cc51684671996290410681e514423ff404c87b11a0125ce6658a410eaa25ca516cccb14821ce4518875503ee1d2c2728a3512e706243a34743818628f43a18a35111e25ca512cc3d08da20c24b9ca2500c60ddc3a18a35199629043aa874503131ec40c4474380ca3cdc5284067897e17da032cc6900c71ce45188ccb14820194033806314421e243a18a351f7e265c4b98f370ff11d0e6658a410e7228c40318a210f12029c051874306ea0df4139908714491d0e516806314421d0c51290a714891d0e0618a3d1996290439c8a310f121d0c528886b0c661d5405380a318ea07dc13a874b074612fc6378a1c98eb0c5439c8a31014e02947fa83450682287406883d90746373468c848e8e87030c51e86331996290439c8a310f12029c05280a310fa1ec43a18c75144a0c546438a1d074609d413981f704360d140688b531b99321e6658a4101ba33d42fb81f7097e1d2263acc83145232148384743990628a46428c8680c733840318a511d8e030c51e887d0f623efc51a823f199629043a18749111f12fc6b64743818628f439c8a311996290405480a300ca02243a182130a6e14c400d888f18ea141a7fac0c3147a3a1e7438cf49f7f1ce45188ccb14821d547c2406399c23cdc1c880630f62062451a4f2d8e023c1a031cccb148221ac3aa80630e89338639c8a311996319c52040639996290439c8a3109ca12fc061806300ce338434d4f1b885a2fc2763c87d0f621ce45188ccb14821d543a28ec709ca28d2763cccb1482030c51e875510fa1ec4683cff51ad930fe1bb8d068e73030c51e8ccd187e1ce25bcc32b10d11ce639c8b789a03030c46788948e731ce46804d0f90d6343a39cca4d18c21ce45284cf38b621dc44164ce1818628f479b8f2c8e733cdc51a85cd0e7212fc69b4b798186333451e4739818628f43aa8ccb14821ce45bc8745132e29342d88771132e29343d8882c96f3332c520886b018621bc03380630d3529264fe83ce8e73030c51e876319962904522877d0ef22934670873916f2292463ac80f19992de60fb8a2118ea030c51e85b1072230dc52a9007105a28b43da8a5116f222ec5148fbf112933863b18a451996) (ReplayFast.packedGroup 6 0x461c8eec5df1efa470c27551db9cea2acc5578ab71aa63c9a8eccbdd0ce5474e45991d2a3af332c148c0150026004414851d3a30e177c33f84bf05ce474c8e651d5864e0ca404751d38ec6202c5c68819225147463138b06a39f22045838acb16ca29ba8e6d1c911ae472e00891c0a393024c0cf91b991ae19ca4c7c41508ba112c43a81cf10d20d6c19383291ec2263c4c189d313c20f845b25187881e30c400c85e5236e46e433988b3034e461c8e3c59d0029461e0d38679230d34f64488d3ca37330c42078415097e1d8c8dc91412389453634e84152299471661885e5081e470e00c91c1a36e19ca8dfd03b15d946f631085eea377456443e51b9803246dc2f288b30ce52e368ac887d171946de0b8819f02a546d63a98824a3671dec05251b18ef2208a8cfce75233e2ada8d7c89b163546b65228ab0a3572c9c5908c61164944168828e68a3532cac36080150022467631089eca20b467444e9104a343468455b51a78c56188456751a597de2ab22b4c569095e13a28d1cab7164e468661d8a88a33f226c55c8b2121ba2c928cec87f113a465a8cdc2e708c13c2e785899ca3332acc3da8ab4a32f2c843da8b24a32b3a746418cca99f70c5c67d435b82560d6c09951939cea2ae28c8c317231f0f6c1b0518d862e288289fc69d227d462e22a869d082a44fe25f913ea313235c257808ea30f025436a51858f0639d28c1c37d068546065508bbf14dd45fe1be8aa2a2fb12b4281517b818a041a8bcc7bb1de145de25f91752222364c5f6517595662abc6568ab4a2e7165c46b5171881a0b0a8b7c215058545b6008801ca2d7276c4c58cad00390a464ed8291131505b62f285e7011d02fe05f816ca2d317942f3808c971b2c4458f8b8d1645459e8918dd8a2cb2b6431b8ae8a2c72adc5658a1115110b8e385873f05c545861f88ac2a2a71a748a9515f85e62b0a8accd9322b22c42171c32b05c6457614781f4a2b7115c22c8012a2b32c7c3d98b22a2af2c4c5908cad1649455609590e2a2a7227458d515188ba116c009514f9cea2ac20b6c16d02a545363b1913ea29729d475c8aae847721a40fa8875047545265418ab11ebe2b120b9d0e3025e04c40b980eca1c72c0455890e31589451e2e68ae6a28b173457551438b9a2aa28a0c69d227f22746ec4be3a2521cb45f18205150944f63dd9050a27744dc1615139913637627bfcac716063dfc5354dd99bb22c9a89bc1f7226b44a43968b0aa2671cb45884cf7a2522a0c67b8b0aa26330dc580512f964e1aa4583512d8d522c02895cb250d522c12894cd3b1615449e5939125986e2c1a891cbef160144865848d6d15dd447e58e8a871de22c3a88ec6271611444e8898b04a2372c8c58f8cd1162144663548afea22f1bec396511595ca2ba46568aeaa2272bfc6568b028c5337f453d46238c4629843148ae28c4718743118a64a2232c8c58f8cad1621443e4f68361189144360d1819d07ad442e0ce80c5021944260388073082138d64648e34a20f1e147c2442b885210ac59f510587ce2ae24cfc68f133d432600990c8a207111c24b510186121e04139458b899e32a45d88b710bee162c2f750ff9002200c5ad49b18b8a26c2869c6431cd93956382822921a525761068ba6887b257421e4137826e395287ec40f0a6143ee07f83aaa1f30ca4193818a9cdb21bc382877b1cd943de6fc8f891dad43d67aa808aa1e716c480350f183420c941eb88fd05660a5a877ca7f0ee62c12876c327011543ae48d813ca1d30e7c1b44c4b88b6117400a40eb8c12312c07550e78f0613f45a850e587424382871cef314d1438622e90df82020da286ec7b517d9436e31d863714bd43661f88472a1af0e84029812aa1ab319c3b04b358e0a2cd2869c77d0ec143461ce90b0a19f10fc1e850cd845e0e743c090cb992e404a864c011002a2772863c4bf19594316409881116b5430e403880916b5430649788f4a17f1ed441743df87be3da285ec8d111690c3e1398271056e0c3a85dc7110e1e00f25aec39b16b942e615b830c8deb206440d8b5a8c97014c09781290dea192a85bcabd15522a4c573806914f542d64378e6c9207075416682a1120542ce1cf8be6a16308bc43b836e9207088c4818208a15f17942f3898c9b47100c6d14c4d845e21dc2258029189a04045d28b5085330acc14c50ad8ee620b2855c20d0e950e5617983949aff35fc3b050a79016004a84cc41517a9421e20e8bd4a10b08cc1138792a0e30ffc1fe8074a0cf24a40dd506590b2218c2fd874ca09310142018074a08f10145e750418a762da2819c403138536864618da09ffb10fc1b54c638552318a7fdc37f063e08748324ff582aa01d40cf840305120f3a7f4c76d150536b6588876d1511018e0318dac9b8f018c6e34da180c6368204bc063012d001e0318006979f018c5e747e180c61f825b7c06316dd2d660318b588813018c2044b5780c62d5a50cc063143127c603189f0939f018c4e7401380c6004a008c0630021005603180149387018c4e147f780c61fda6bec0631af926fe03189be936f018c4db49b380c626ca3fdc0630ff526be03189ae9357018c4d549a380c6268a4cfc063133d266e031899a9333018c4cc499380c6264a5d2c063174915de0318576809f018c027405180c601425cdc063173501d603180748fc7)) (q (ReplayFast.packedGroup 6 0x11541b2898f0c0a116461984e500a619d42228681039e181c1d281330cfe177c05f8455082a460405f8733088a22bc196832b18d227a2619c98f0cea02fc222868108b2073c22a84571f7e19fc30386050bbe0d942ba8415097e1d8c275852b19d630cc7b0878304ca441409988151892028c7fb8ccb1af20dec0db90d89ec31e3c8cc821506564292675c45508b2111422b87631ec230cc8cc8783220a0a34244823d102a2d6c665812b10ca1be41d3826b0e360f540a8898b173233aa8ccc8650df21d8c3c78b7517193d8622c844508ae10543b18c331ec21e0c882881501463fdc5ad8ccb13470fc409589a2a20b44a45c64f61888a115c3c7831101824292619c7630efe1e2c58c87ff17c72f8c585498f897e30c4623877b0c3d22b6173828d0f5e153c412461fa0762b9a23dca9d0f6a2a7a230cc6915890f1e4c9840314310d7681d89ec81830f1c1e082c2817f02fc173835d0182117e2ce81a700290d7622f80bf131e1ccc1738575097e0d742ef8667188e1ebc3bd87890f0a20940b6828b00ea19ec8f5435d88c219d41ae446188be263c25f8c470f121e141b3d03b22810d962ff8c3286bb117c05f898f0e661cfc39d84150c3e139430385ff0cfe3efc1ae88ad0efa469464191e486bb0b9c20a8f610f0e46d42448461073a0c0c1ae886906ce0d941358051007604b4067847b026a0b0c13b9105232b2ab4887cc371571441618b83be86bb0ca41ae803b04d53d8620a88ad9cea2ab45f78ab88c3f12fc623878923d5117e45980bf131e1ccc39d8575097e030422f867b0cea19e403a8c470ef6187c2e585e70cce1ebc14591bd13d9187e03a861f115a113c58c8bdf97be36f63108d4999062aa25efd1e919a62f8455e48ad85ce2f7a30fc2e708ba21d4456848910d20ca48ce445f817e03044c7873305ce1cec30f85df09ca1a0430385ff0cfe3efc7b0880f220a117c2278bdf89122f7c457c8af10d12f7e1978d3517be004222fc41508be35246de8199025609a40965105817e1ffc3c94f6185ce105422e844b10ea073c244886923aa0ca41aa8f611d3a3fdc01d813307b6268e5b28c4881831794060461f965602fc4c782e70e7612fc62387890f0a44142f388151346113c009861ea20b0b9c2ba89a3089e479c34d81710ce6153c8ca49a3882a12fc5958cd3155229ec5758f5f157922b643a8869064e0ca430fccd313d9030600c8551238102fe456898f0182137c26d801b017e069c39f873b0aea12fc30f89930cf21b5404a84610536268c4cd84810585438e36082e70029405e44e8adf1612342459248b18cf601d2060c8ad018219fc4c78675017e1a7420a88b1229e1e1c88248b1915a030433f898f0cea10543bc919e915b22cc05f41739906466443e40c1817e263c399873b097e311c619852b0ef61e243c280c102e619e48f541738d3a105488240c78b9a2bb2060c1a70cc2105425f86c3115a22c436588690626470c34291e71432405c1ec81730652031c06083a50252438a0b9c41501da443c08683a502e5443e22d915106b6443a8e1c6c3165647a46418aed1ada2c1a8a0caa9148a2bba30fc61f1906450205fc0bf0bca12bc8e1461f95522a9c30f91e8a2832bb456e861f19a502fe4c780bf2282471433a8415239a45d28cfc77d233d47363be867f0cea10548cf51c5a28202fc4c786750f0e1de48a75141817e263c2ef87330e7647148a091cd23e719fc8f8cb19162e320c6308ab2a3df03d452d51cd8bbe47248f7844d103247328f7c2e708bd45064c7873b0e6602fc2ef91c50e7e45028f6c3d911022c628a0cfbf0cfe177c8a0844d101647328a0c5df2392450422f51c588b621d48e240bf931e1ccc39d8415188e30cc295877b0f121e1405f91710cf245d28f5cb2b1cea47a655491b9a28617ba8bad123163545c658c915599062ac28a0c2df05b245c205fc4bf228219e43428b2b22ea479c8aa91e92392117c05f80952371455659584bf22aa47a62e585ef15cd479e45d89a2a2ab472420a81cf08be025446b867317ba45528bac67916561a1425f845d0896116c43a81cf238a179c076841506b6172c2f78aeb15c629ec53083951579450625f8b19110245d43109140a3c718bc3108a60a3bf274c8e7c01d238f31844ed51c5a39a4754434517599a645061f38aa8931f263c17381a7228219d4459859d0da945068e38c30931f45048ba91c50bbe1814303867f1f7e13644c791df239e19d433f91e3156e47965838aa1185e2c9a8f1c87d1906341a8f0cd0710f9473e8e791b5812602448c383270e2a46d443451cf882a0b9c24491cf002220448d751cf9316473c4e944898516004c38a8488a3bf19d420a877f0f1639d48d2d1a51635461e0d1819f01160ca4067498fa28245d48e284d90cfe181c302852b0a52461c4c7844f089a205400991dd9996474e008898b239f343400e498f8cfe1a0433a85df131e19fc33a841505ce117c6a48199025636f66de8ab7160e2b2c7798a6e9b7b473c5568aa51b7a296a8e7c3e7239d472e067808a931f116c22e898f102a1eac8e551878ffe45028c2caaf17c22b0a8bac57523ba13ba8b3d15910fa44428a0c763097e10548e991870cfe45048c391d30cfe19d420a84bf0ec6477c8f09167230a45d28f0d18723be474c3b1867f0cea1e2c8ed51df8aea) (ReplayFast.packedGroup 6 0x43fe73a91f721fd13ae275889a850f0a1c8fcc2fb058547de3548aaca3eb0e3456251e9871a2b328f2d12323bb2b1420e8ab0a3ab22648bf4e9f8d3a3a7a8e6cb271a3e2a8289dc0932275472e66c8a68a3933364535519f90ce217c1b98087233e00fa8e2c833054e20b28e1cae3238331bc5324f9b958a3e6c5414281877a0eec1678280a37b0f9c1f88aa4a36b203c8d2c817014937be6f78012a33f219c42f823106e546766698ae69c7f38fc51d5199892212541d18bae8783117c1e0518b9592105c54f43c987922a4a8c2d1292307355c429515f905e457c54040bd817a00f21e4c41715790f061e483c0a2ef0b843d7517586fa0e4c52c51539a3e2ad28a6d1831531452e8c18a9ea27f2bb46378a6ea2770244412513799062ad289ac30303e2082c0f682c3090a09aa876c32921d90f0689a9137078244e65858b1915623f2458b51378f060d6a89ad135078212fc3c7880f0ec6468c73a8d07229544d61e09176a2672a94275c42315190f061e08575079213ac171877f229d445638a828b0f5d43ee1b9836b21f600f287fce7511322ae2871ce7523294366566906b986e2b0280bc7fd0f210f063ff83c09eff22646ec43c188be0f027b0c62b14bd3a7e44c8b1a885b2adc2168aa087830f241e04d69955e107456143c186b61e2c1e0876323b51656559841d158d0f061e085df18610f061e0845f8cfe30c21e0c35b07920f0405f84bf0ec60f0c22f852b901a120636586cd23ad117e45f878b0a563404406880b1086235c34086070ce6442c1e58195092e1ea41d443cb8022054a1e4c67518610f0e40280c116310f0605f887516c61b34365835b0f1612fc3b1880d0026004478c89db05be262a1d3cd6911010d6e2ba84ea85bf081488b4283882e2b0a060d185110231e46b440bf817e105406085e5095e0a0c39d873f09b60b7c4c98679080628641ad88ab119e120416183cb0ce61a7480b435b818202fc14182df1326100c39d867909be105425f87791982448c4c742df81820a0c26f84db0e7e1cec05f85e508be2e3425984af0aea12fc1d385950cf601d41ad8e9f05be21e443483c9078219cc16c86c100290b7e33d80750bca0f0c16c80150d8219cc1e4875310d10b6616f82d905850f0e20a83c30ce61a7444e898e9d3f12cc2f2843f134622be2308b1886b717941ad8673079222ba675d0db19a516562f284150d360524339869d06b6405a1d3c2830e7e02fc06085e508be2e342578575074e19ec03a90e30bca19cc1e583c30b290e9e14187790aea02fc06084af0bca137c1d384150d3605248a98672850702fc060845f097e0a0c6758d3f8cfe459a22fc4b3095e17943d782e70796117c3394ceb850612fc5ccd03b22290d6e22b86cb00290a0e06084b3095e02fc1ad8fbf0a5203041ad867f0c0a12cc25785e5017e10543b183a717320a0c21f913f10f219cc1e4886898eb0df454c428386b63efc06084d917321e4418284bf017e12bc33f85e5171a0e9c3b18283231619cc89a83cb078631d25ccc35b0cfe02fc06084af1f7e17945c683a70c0a12cc00d84150ec61e044d1828307fa0c1c89f8673079645ba4d1c3251d6d122616181f722661cb4473435b818212cc25780bf0912264c1ad8529851a1eba1adc489017e264c20186850cf215d4277878b0efe14ac29480c1095e179400d84bf171a0d6c22080150b3a085433983cb0b290d6e20183a70ec6268c231801b0032114c19281cf17322154076835b075641aa5ccc83f1129268e16f82d9227512262ba84ef0efe02fc06084af0bca12fc3b184891a0219cc33d83cb078601d45af91370b29263e81d8aee8b2b210c1614489817e03041d384bf034e4534173880100290e9e22b845904d3202c00a40c1817e15d420a898f0cea19fc7df826901820b8c1d387330efa22b489191aa874f263c134857501820b8c05f84bf0ec613ac3c1867f0cea3efc8b388ad0df210548918b13164a2e6459342e38f0e1e2c27540c1931e19fc33a8269017e10541d380c10882110c17184e50f26122440890c91fee1aa480b4489913646aa171c0bf0182263c7df844308820e9c33f84bf0f1e459c408848923b903061d38269131e3efc33f86750c0a177c05f85750b2a268c39f84e50f260b8c40983110ea6030460742e385c6118c5c6c1a723910b8e04a809105c61b5446e808c934702fc4c7860504d219fc1d385950bbe12fc3c791670e1a204c231875310d20cb4195808a8b2b177c19285950e66139443488770f25165619284bf0ec61e3c43b88690df21c345c643a7931e0e9c3bc867504d210548ba43a7931e19fc7df80bf0aea12fc3b184eb0efe0e9c220844307fa0c1c58c8be3051a12248b743a78aea13ac3bf852b04d2263c7df867f0c0e1a0433a86050bbe0d9405f84bf0ec60b9c1d3887908c6068c0a781a72392268c434859518670cac10a49a390ca1c548e5459590d2210c06043a7882a114c19281cf06b60eac89c828d0912165487f836f10ba1ebc2a780a321923fdc74f8c4884d3263c7df867f0c0e1a0433a8365017e105422b8455088a11640e78c330e7e1394675877d0f0e09a424488150022028c7fb8b5b199600ec4d14269874e0144134812d15362cbc69f43a796322a6c597831506a20d3c077821b02560e9c13582e91efe31843b34ceb817e)))) (q (q (ReplayFast.packedGroup 6 0x16c4567435d80260d72244c8c9060e41c424a849103960ea216fc2df097e187a206d03b15d10b7e33f845f0aea02fc25f876305be2784206878d09b20d948828fbf18664212206c2df13c219fc7df86810bbe117c05f8cf70032006c25784d90ce642f40a98091032a1ffc14d91290f220c1425f87632352103424451a98f220c1445f91ed092942f622f82df19ee12bc40585df0ce6053c92f4cf785be02fc22f8b6310ba15d44f0867f1f7e12fc3b183651b8e2c64335814f0a522034405829093c30b7c33f8fbf0bbe117c2ba80bf0e66137c1b28cf7210a2c647bf8151239e0cac14489e0a10b19d433f8fbf051a14a43358dc70da642f216fc67f017e12fc3b182df210a1e3426c8365220a3efc61982e2a10b0b7c33f8fbf0bbe117c05f87330e7e139426f836505c642147bf8151003a276c74fcc6116310b8e294866b0a9e49cc92b900885bf19fc67b86751f7e0b7c1718e9f23132c6443e8b0b0f7643666348ac69d3f12cc257852917c7487486c8b2685c719fc67b8575017e12fc3b1836505c63a7c5f14f7f8ce649cc804832d23113a7e7df828d13ba30ce43287151d3e402216fc67f19ee19d47df85df08be02fc25f876305be12bc26c86730f2230cc6ec8b1910fa2c2c3dd8b030d523dfa619c30716be20fc159919885bf33dc33f8fbf0d0215d405f84bf0ec60d941719071235230cc1e883cf02a20a2416f4c3398660cac1969269011e2c640458290a35341c41468db7042a46aa67bc67f0bbe02fc26f836523522c6467b886113c332141e749dd8cea3efc3d7866b24e64024196923113c21aa44ee51ab860e41c416151a989be3efc2ef8575051233dc6e38e9f82a2263267bd1a9065a49624e5c2b30f5d1b4e83883d28cdf29ec5748dfd15c9198644c8b248a57206c00a445f8a56272c33084bf173214ac22f84bf0cde1b2c36680151036187a16bc2dd05ad19be33786790a56272c330869d017e12fc67b86d323d61df490746d38cc2272c33786790da612fc05f857508be006c2958cf705361cfc4c9899b05860c0c8f54cf7932619949388b9388062e4a4e5ccf70cde264c29586610cca15d405f89ca99ef117c36586cd24bd272e25f8763139633dc27749cb8d3a1cec3bc8999241e402419292368cdf14ac33084bf0cde272c734cb2b237e49746309212939715d4295866f08be2cac25f89cb09de1dfc8ce49cb897e136c3bc92148cdf19bc33086c3235519be22f926f10121b0c74f452b8cfe117c26f8661097e459c33f845f09be198425f87630a5619fc22f84df24a6198622f84b30cc616748bb80150d9a198434e84bf1132263a330c45f0cc612cc8bb859d002a1b340cd926f16be1a7405f8fbf0cfe0a3415982af0cde232c330466f88be198c25991770b3a0054366867f16be3efc15782b3051a066c34e80bf107e198624a921d1cd1117e33286610aea02fc25f83651b8e19bc4e5845f132619fc92c9273065a0d724e5c5750cca371c33089cb09da13a492c877b065a49524e5c5750cca371c3308fbf0cea49cc804832d13b6274c630801d097e1d8c8d489caa4e70cac14483d69397023424089caa35349643bc92548cdf02fc1b28663097e19bc9398865065a1ebc8bb808b051a3efc4f691a919a549ce2ba86651b8e19841eb9259051a3efc61852718b3a208a937c6c10d8a0052936cdbb1d722a12935c3cf05aa1242934d07123f201d2933c301092933de3bf8cf699432a4c6508a60a4cb32545b0832319190a0e1418aaea3b71e048ed526395463364538520fa41e2c6a930c20514f548de91b8b1aa4bf203400a42d785ae0b0a8d5cbdb2355497681d8aeaa3f30a148fc525b9586308454c52538d3a494a695cb0515d62a7c6958a6ca4b31cec39988688cdf1d0c33792329b6f0cac6db5257865a02344125233865648ca92ac32b1319494e25f87631efd494658587bb16292f8e5f18b18a47f0c541b0508586560a2492483cf210a0ff491f50178efe1e0480b5231865a48c2927d1171b761eec921524d961a2a1454e820508d5492e40d8012a4930a240fa5247986e2c12920c32b248149166fe8a7299ef1e2c67b5237a46e227216fc98b13120b7c4ed5243840a2a22778cb1115123bc458f5241811a023c411523f963648f691b889aa4772c545628f93162d48e68919237958a108c54d5235851201d2919c29307ad48c644c89dca45f2b0c3dd8ac6a45b2c5c6308b14a2bb4574009522b91324322914c743011e489e8bb88248da702543695225846a0daa8a4ca731ebe2a3a75fd14917832b1420b8a9a878312fc8f5436587820d9433f8c470ef612fc33f861e86cb0d941e091710ef21dec62386750efa39d48c98aa7155a3b9455a436586ca45c41e0877b188e203c3b187790bbe19d4303877d166605cc02984bf15122c8c5838add1a1216c434e8ebf0dca206c53781ab103245cc6658bc10255488e81d8abca44307041d4521f963248768de8880a43704045ad514f8f0e453a8f2d1e5163543e643b90f910d148668ee889a9ec318bc7b05217954e107455d521596664672909ccd315d14846008898ca41f477444e520d810e2d6c1b4520b9ef617ca904c7b5240f2fb4558520596962a928cfc5e7233d480e5228ab4a403031401e4ecf9d9e2ae28ffca9b169e2ac286cd0d923fb23548fdcc371559) (q (ReplayFast.packedGroup 6 0x453e8488880a24713443e78728a1ff235455750e98b0a3f5a86dc8c91363072c4d850a7a14e436644c90cf8cf244b2853cb1905ae429c58a50af92ce134a853d129150644f45854f27840a3c9a70dd0db14c2190456742d796360b7c70d82d70fba21ac383874d219e350e1088992994b2b144dbcc931561122e55488d515790b5e85790a705ae386c86790d9136e231c3c487631136226420a869d09161ec456b8b17194a2c02245c2df136e21ac341899311160844181874d05861c2c792848b053602546a150d985ae4862867c2d71c3648644db88c721fd42be8ff82d79c360b5c3428bcea14f386c33c87e705ae453a80bc0ff0079386e58c8e1b22a93e0e1be8a909eff0df45494f2b81de3aea5c1cb8306890b7e39b82de9cd341c46874e1b85ae37be3d88d009bcf44bc44c4ddf87fa0ad41e74dd995ba2c8c6528b069a1f0c948674d0190fa2c62678c6cb19031b3416c4c3388ae22b622c80a485b32034052426985ae0b6442a885b10de1cf44568759101a202c13488ff088a2d8c33286cd07ae004c14b426990162f7c22c915b101a0a5c5f1826897bf0f443328b62915b01cc27686c316c6203422c880b1bde237400a898c85b302fc3a6878705ae27f445682d904263efc1958bdf11fe11141eb880d029e429a5efc32b079e202c8ad42d98f0e27f416b82bd041e2f8c16c845708b209a6134898c85b327f41b3866505b122b63c389fd0d861d6415e82d90ce3115c22c82e39016029216cc3cf10c22d8a16bc0bf05ae0b6438383c7107e19c44c98707115a0b8a1e3c86b078d29262018992903b114c228801285b3207458d8bdf0e6a1c2c384886505ae21ac6d08c331492264c3328403201223f416c921098671c2c384886514921a0c46e848a9493023c0a88993149240225efcb1b017e0b5c435874d17be083c4c94be3865a3caa5efc0bf05ae21ac3a68da113321e1c10982bd13fa48e419283cf1493105489146718bca320216bcbdf0e0e0b5c338859d0cc6489a338cbdf0e0e0b5c52485e50bce48a42a78671215e48cc1738824949302fc16b8bdf18661c1c6408a4924522f8c2a5854f0526083c03a882505ce224a524c32d02a21a6c33988ad05ce152c2a78075149200425f1c0bf17c530ce383874d18662c62640c551097a166c9134c3390b6320442c8c3317c532063a1829303ea153c17288249867216c42c81510d3619cc173854f002231a42218ac497c72f8c2a78e1b011d2f8e913855113191a6e0a8900907a219cc7df875902fa15ac34d400790b640240034bdf85ae20725a3cb47011d001e42d800707a10d9e4fe8367042529260d1817b019d27760098015002218ac4c848b186e6279243cc3251bbd1236173848c8eb319dc45847539bce084a3a8c43f21d11cfe22092668e770fdc7c1464b87ee22022d2d0091f7d0b5e16b84efa2622c6a276c0731a1d122e384870b1319122615e841285af19dc33d80750f0e02fc457907109160b5c20a91ae85af0c1c4649071091212541928721038a40241e7917b05120ac416b83728917217442a886110f21d3421f8a4888bf3aec5734367857a0f4a1b2cc69159902fe16f845f017e12fc1b3880f10e62d8c1b2867f17320d9c22f80bf05be21cc45a83651176222c33f8993101e45cc40c8b6310361cfc3bd877d188e0c4400d83c10b490d9605f82df08be0d9c407887322e61d443ab8819116a2d8c40d848b09de0d9400c801b0bca0054339819d09da181433a84d910d223443ca8029065d13b625f84ec89df12fc3b183c11862177c339814f23ad122e05f82df08be0d9c407887322e6206445a8b63103612fc245836509be13b65ef8e6889171dec2ba88dd0782311c2ef867324b2053c19583cda39e332a1e0c5e5002a053c339436785be0d9c33f8575091613bc3c18679079a0f02245c3670cfe19e416f83cd097e1df48f543cd86ce19fc4c982df0aea12fc1e6840f19e213bc29484ec879b02fc1b38993210a100c33f86790d0a0b7c22f8575097e1cec399873f0ef21dec3be8a19134615a427488cf0ce60064076875324b20f34161848b1656442c325898f186e470a259cadf16123814592436785be117c2ba80bf0eb212cc1b280190bca12bc339817102a601d40ca89dd16be405c15982af06ce19d4465849517c50d9e25f84ef0f060d9a4eec575097e1d8c4ee867523b6459a4eec4bf09de13b63bf8b988967117c05f84ed0bbe3efc25984af0cd640247bf886513b912ce27685df05be117c3ac8fbf097e19cc0a88c33190212cc386871122d532062949166986713b42ef845f0ce6053c16f85750eb219d43028fbf097e1d8c80b877f0f0237641ad8c810036268c10a8c3320e247e44038014986730cc92790d9163d30ce88c925a89db1d642ba82df08be12fc2078cf109de13b43bf85e51a0246fc33d80750a5246ea3acc45f017e1ccc61985df1f7e137c1b287590cd63dfc4eec28d13b91d6661982df09be0d942ef87331f7e1de439f845f0ce614a40a8924124b21d6492491de98670b7c3bc877d0ef61ccc22f8575097e15a427485e50ce605c41b380750a5246fc2068c6115b62bac31b8c32a20b22d442a8894a17b2d8c42a8cc097bf23045ef42d785ae08e26f2cde51d9d2f7e5ef91bea10b219c334900899ef02344104c3395d645142f749e195c6) (ReplayFast.packedGroup 6 0x28ac55e893f158d27a60138aaf13d62ad45138aa9156624fe2a28cd086bb45c4134835d0f1e007c43591e70e0e1f7416f88918e9a07dc652435da2e20d7416f886b2442264a1aed1710cf245c400f8815102e0d74333c8bb13e2215475588b486bb007c8b88815102e0d742ef8b2b0bbe179c2f289930cce1f9488a898301164a1c4f4435d86ba45c442a801f132622144468891116a10549448ab08f1b4a2c1dd435da2e2264c3f2829d0d0a19fc00f8817102a1e5c329835d16562dbc1ec82b316be1e346ab8b2f15624a2c1dd83b906820d0c0eb80af02be1eac56189ef14562af40b092228f5711c423982c7030224fa3c6c875116a11748a8801101464a1c74e435da2e2264c3f2888b06ba2ac4945928886bb45c433f8ab1165645c433f888b003e228c45589930fca1a1440b881504d21e3411f87ab16fa0c9c19480ed158a324c502802506b928164c987e5017e14248768551140a19cc2918527033a0654095925716150d7600a835d1316257c01892848f5721943d591d904bd4a3667d8ac4a5172f04558528997122b1285ec4c921792e2618b8c9307b648540fb83b905d22e22943cc9306ba262c4af803112ae4a162a289eca5070f6c5645281963a2a148038ac6a1f72194384870b21f546368c68a6ca4ff166c2cb84bd011d49f60498091104149964608ba09b1723046c5522184223b025efcec10e9a2f7c161502990ea22d417392809f93390455b4cc98332068c0984b3ba28a2cec54f4b63889a113c6654837962e2c2c7e48ab087d70c0c24742d9956e2bb46648aa084d30fac00f8b63205209a436686cb05b2007a134c3eb16c6007c3ff9265244220dc1345221803e1c24385880d24414996405801ea44302948c4c45901161a6e2f3869aa05322dc1e34c818fd63efa5b1c01f19e20fac16f801f190221ac3f387ff1982202c4c986830d0a0af43a6885d10c61c244068b63198615548144c8187d61e1c16f801f23122d8c42e8855190220dc421874d1632202c4068875244105ae0ca816b079548860fb921d1aae384c1a083d91a7a12549108490a3132c648c4801ea42715ac339518991024874227844d101634f61f38e9c99032c6400f88bf24392f7e385829a87d72c2c93e83eb0cf2320225dcae91566332454e43eb803e12ec1f584451a7a2664200885510b62f7a640cb1518f22c621f5c01f09760fac4cc885519013aae22780a49903202c6408b63089e0b621f5ceab0ec62cac93e912907d631e455b8c8f15d90fae5238a0b13922ba458f92131566448c2e6887d09920fac38e87d1217b0c849324eab961619fc69ecb1918f249f458a46718c422bb22c5c013002a262a25dc01f19e2007c25d858b13261fbc20186712179169633285a48f232b1c1f8924c8b1749f48c444bba4fe19e493f927d09761e2c33f912915620c5c6468ae514f6284455e44bb803e33c400f879124fe19fc3b18b2b24fa44a44c9829d060a162c25d88751aae323457344bb93261fbc33f876310162d8c40684bb0b96390225dc6850d06264c661819f08ba19cc5978d570aaa214c00c801b09760a6c69e82c303ee324c1a28abd1d562b0a661c3cb002a330a2c5caaf135227ac5138ab3154e162c554528188ba332a93fcb1924fa4944902527d8ffe007a93dc3a3092d48165f69204940b1794502401f803e2c6a93cca4d19cd49de06b8160a4eb1f1c6595271830606ea937d14510a549a67eb894b1299499e34287e2a4af29a41c989c5140e290c33f89930cf22b9c14e8b0124ae037463b802d0bee3bfc75184d111d6325402581b3023d43661c98a5a97c70a345f1401fa1b2007a92fc2bd057209aa6c3c3db156913ae6c384eb154949762e4852ea4b7446444c52598c4e2c0292bcb010c7e29a216bc3390e59007e16b8b0b003e2c6492acd0d162d494e14981f4a49f2d34562524994b629745f08a6ea4831004220919907a13a4e74984d2803f007c58d523786560f52764c1a71d9148c614283cea45317345494ff7802a3fda90cd07108821252756cead10a5433e2678fde803f2264867801ea42b0f6c1c68470a4230c5c556520f8d522b4a844c3272111429e83890a6803f007c44c5207867217ca659c5f70bde037c659401f85ae2c2c58c801f18f22c528ffd2071631007e58c801f22a947e66418aaca3db082c14582c2a3b70e8c0e58498a357133c81d4def95622f84562401f9bde0b5c8ed801f0d3a446458886770eb247b41468c6911022b0c1ec91ab17c6082c4c551db8d3a47b400f91db1f7e0a3458c807318d2220456283d923562f8c105898ca3b7476c89651ed8aa2200440183c0a3b7007c3c5875915ce2b5c31b8b19099e0c141468b5f0bde21348ed51eb98d22af28edcc8505862f8c0fb820b199e26428ebc14f0b491a6e196869a9c9f226c2128e4e803f226400f8675225946a604e809f08e9007e00f88989e33004478c45b592f616d28b5ce3f146618cc51d50a787a20f3c0a491be803f433c8d490a71632007c896461f91360b2c168824a803f187c00f8ac48c3f232442188011006226c0528415038a321424a401f803e2b9c4e28a0714861aec30f916b239f109444d461f95ce134430f4a058e2628128dfc28d00e946be1c88f9ea3530b5c585517b8aca21f2727c3f51c9d45ae35e8621167e453c5b351678c42))) (q (q (ReplayFast.packedGroup 6 0x4a98dc2af052d4c668a28610a5974b2c1eb531795de2c945908b1319362b7a98acaa3177e29c2989d0850eb123760a888dc91e701c4479521385120f5246ed21311b94c465cd90d4a61f053c00341d1821207440d4403f807e01043b0530996062c749848b0c968b14045a2530d986e2b4a985c31515314b3e341904913261a143f1828d259d41fe54b8a9120fe2a62984c63115b141de2cd8760a08f41dc8238744a60f140c01f8760a4ff165c5bc867302a24bf493f53058cee429a981c5930a59405680a88f4a60300540098011014600747c989daa5ff1c24385808ca5fb1c24385808ea5f74b4c96b52f982da136c0474c03865a300a83bc74b1d1627f483b52f780363a2a90cc2fb24314bd6383828d0fc21eba2b6d2f30e8a15b403a52f38e960afc3a252f18aa2053c34d92330115154604880930aa14bbe22288b4a5db27245058a4716d14bae4e08a03147e2da2974c5790ff14b9e5508315154229bc1bdc37b19e94b960498091029e022c1e082970ad61b4a17fc2ff045609ca5bcc70b16f12ff618a8bfc80172bb45378b111512002c56e4f4b86563d2a971c5d10bee4b8603092df92ce13522b7c5350a6615bc2e4528b95fe2c145698c9b1605378e553824114e90c3e043830e913f378c33946358c6a227a337c66f15d5327e564928b15850dde1bb8c9ea5bb2a6454e87b3153d4b6e3428993179e4b66108874684330af410c52d78582104a933d26714914b3e9678528a56f205c009915b256d4b563f48d90a5a701c403787f8a5a31d3405f8746a59f19ac1e952cd902e205495b80a49a97021c00a8b5b1af221e46a552cba0120a5a964c2f315154b1e20f82ed08e94b162d88c2910654b0e4748c950092080412952c181ee328a95fc7b51606205c40a92b91fed4af636692bb88b222d2524ca4911294ae622c92b7829e48cc04886cd0aa2462295ac45708b2028a2a8c55107814ace16f8340a563299c66c8a98a55f0ca40834541945232a42a052ad959a3f0c53852ab95863f0c53352a9802200549544991802200540098990a553004c4f64e5986ee30fc1a181ff1cb115ce2b985c887130c0c1088c86868f325447a8b61125e035c1a1834707120822953c41b19f51fb62e087ec8a8b18842a24159802e05625aec77716b94a9636c8a3c9cfb069c73e4b578f0a2d5a951c5cf0cb902ee18d80ba939f19fc4e752798d1a266a71dcd271c75227e1c5889e80d72f94035405b836a016a920c61d24f13b5e7d98ed68a8b009c2a251c385fa490275fc03b1d7d3fd631191c282b33fd40ac4f4790ea3d1a4a2c897128949ae220926aa1f321b487c50f18ee232ea73ec09121e12d5e4358e7c968f21ac5ab416d82da2d1a8cfc5e5233d4576195915ca1af435c0964ee980363ba2950c38d211d02ee2e980ba9b171b246c5522590ee489283cc87520f13cde2bc8f369e6321547984d1b8722346a6f2c3ad1bc917b638585eca1d3157487451e790d6479a59ac87716693f5e2ae8fd689cf1c142734409918e102250cc86b14311dbe257876e80c70b040314c878746321a7adc5cd1d423d6c36f529f9ef21352653c2a30556329c36e88349da3106c768529d81be426a94dc09d013e11da94ac7dd2529422643a9089044e116c18752998d564a5e0d786e0a52b21ac77e529388ba3a72934c86b24d10e3e38387dd0e8a0e3c3a3529187b630fa947d12910a53c3e2788f0ea51b472c54d528b95822b1c55d92898f6641fa943c2b9250b212c12a85c6a4ef133c55352698d061f9c5ab4cb98bb232e265bc5750e890e3e2b480c3a2ee030c3d74381863a0e0465b400b871e002a698c011002a34c45bfc56b16fd497615e8074a4af15e42b8884aa44729fc7798a56a3b300642f38b7f0ce5451e2678adaa22b3eac53750fb95de338c5384f298116023c0468cc29d7f0104047925c9d57004c8b64cf7899e2b7a2c5c0110b152f7e0f1803e97bb0adc15e849493d318845754891857a1d323c6cf290ce515f610882c286bb1edc64a431182020dca16fc0df24ed0a6e8b8826906ba19e414d82df0622218c2be89930bdb21ac3f9820f0e990c4613485ed003e45c433c829b10d6479c1888ab11d7e2c5a188c01f22e219e414d82df10d6479c4c987f30622224239acc93158d0c462f6801f22e209a41ae867905360b7c43591e70d06264c3f988750e121cd45bf8673026a2ac418882e705ca43ea188c70b062208e45ef90fb07b210544f445ed803e45c41ae867905360b7c43591e713261a0c34287f304221d3442e88650e122dfc33981350bda1e325bfc5970aa917b609a8bdd0bda105412f49e9862e0eea49fcab514ea3a0c552479f96fe29aa3c7c4170bdb4a34558457d8bce17940b68cf689772ac48948e40853709a43c7835d22e2007c3b185ed0cfe2cac45d867f1882119c11f89931732101c181829d24fa44a432989e90afa1ec444a9105199a0b9c2cb8d31002e0a6c16181f7097639047558cd10b9a2b922bed129162a3aac3cf87a1105e20b42ae857d04f649a417a45ed84d20d748b8867f16562e645589129062e390449f838d07b617b41a14eaba28a39023c6c78d15620f6c5624b7da2522ac45afd1471c8128165648cd1158527c66688ab48f1b2ac46ab878c927f009c49f45ed8bda2b9a25dd129097524fe5648ac313de) (ReplayFast.packedGroup 6 0x19cc369853904ee1e8a1adc67f21b90a56384870b23bd06ce7df829d0cfe120436686cb0d3a0a541ad8d6b0a4600441628173164627445098b07036629ba291c6cd0d96032c291932d0026332c00e89db1a7a374a291c4e510de4bfc979877b23e10d6e14a867f019612042ef86471cda47c214ac6650cfa3efc065848109ca21bc14a84450da6169415882b510ca1d3214ac67f1f7e032c24084e510de1b3436585df0a4e2ea422b8285180603ac3318fbf01961394437845725fe0d6c97985230529149e2938455265d149e33f84810d9a1b2c2938ba9a602332a293c0cb09ca21bc2ef86470c12039433186cd08ae4bfc1ad90b5052a1e2429383a519712e7638290a487cf0f9c55841b38dbe1b840d981ad835a3da2240c6cd0d96032c28485eb0ca619fc99b932d1fee0044009858b003a276c3b2907b173a12042d4847988f22ea47eb533790360b84459933686b719947df927306b54cde33f9159227219941e983d911062c62916c5831fad3bc643e8ef0988b1bec6228e40a1eb158436f509d963e1bec5884efd89fa12f2504c6f9214a44a22e3c873075d032e33a85c70ffe032a282c70725e5032e06585c7213a48b499b867f26720294282829b0bbe2b5c5808b1716323bf43b885b1105a21d43e28b0b10de1c1c6788a0921e94ce640a85c69dfb2c5c5588b1907ce2a6c235887f03ee1ec43e28b0b10de3bf299bd22d0b8e19fc06592d3902a492e95c80a4a45b205c2e3515b91762d626a5cd4b10ea35e284ec0cb0b8e1b3436591a49a6b2ac469a8b168b8f19d42e3460388aa456a2e3c67f0b8e032c301829b0cfa3efc84e921f117e0c1c58c8c6d2509427633f80cb23e2171e06586031f7e19f484e85c70cfe47622e3c44504d222fc18388b5101621842e38ddf109547669168b18a3af05448ec515b869621d41929009101a202c0a78d4aa13b19fc065909d158943768ac8d00a13b032c6348b1897671b5c5d94e0b8e16083c3a34dd98026382c0514d6f835e30a2678c875171d180e30180cb19e119461958013051e456c1e746038d861a7433f86030cca3efc365865122b649ca328c0cb0d9614143288663052a1b344c6835b002134d686e8b1887cf0f9c58c4b378ee22b5a328c6c30d3a19421e0cb1120a22a220c5c14d113d032e40788050cfe21cc6ec87050bbe21bc4348d6f0782062c40d91630ce61a047df80cb1a6a4bcc04984df22fa43b459b909d0ec1458e382859711ae1d14969856c9bb319d433f818b100a37640b982c29bb345640b98dd8a0fb1dc456a4b379ce22cdc04542c396461d9458842578606123c12b82c29ce31c3c388808a9adf0f040c588730bbe1d8c83e886f0e0a1de43be8869062602fc3408fbf0cfa19fc33a829d10362064661817f1ade1ec43a681f702e627445278a1316462c1c56e8b1f151234242d88f4f07220d141a086a71066059c738516196462a2466b8aca8e6f2b2c1c08aa0817f1cdc05f507d900a41f2856ccb5156541f63b1867f0cea45646b7c87d1bb11e565918b1f14522c421e0c80507810f36060916316210f061e693390781194633f865087831b2c366924b0f2a1c3c40d86c30d9a1b2c7fb89910022162c3b583c0968b2a5c6b28ac08f2b0f3436686cb10e64cda301c1730c0519468ac887d0c072c8c5838d0915b90f363b186c30d961b34925881b265a3fdc4c88011078300744ed85b10d961b3433f8d6f1995062e407880503150d6e22b86030119062e1ad88730bbe206c0c5886f0e0a2de43be8869065a3efc33e867f0cea20648ef85df10de2de426f8015257a11640a788d106ce1b4c15a874c83170d6c0c580bf0cfe1fd20c5c67506b61e540c5881b0bbe0f0433f881911ba227c0a7924b07990f060c5881b10e6177c00c870f168a0f0400a8549257a11640a780071f7e19fc4689071060619420c5c35b10e6177c36586cd0d86492c83e886f0e0a1df4434832d10364cb47fb89911e32062c00e89db0b62332c3da90ac85f70ff417d848ea0fb0d6c36186cd0d96492c3b1881b265a162c0088ff71322007483e89da86b721cc2ef91d71efa45841ad4f7d90de1c1426f8b79267e21a21adc81b06b63df440c83c0a3af20148eb479198f21e428ebd1d7268619d499e51d7903621cc1a58455064a20648eb8d4a973b162c5ce8ccaa68721bc382874526834bcc79b533f865a00fa99ec67f22c24c1c22285df22c2206446e881b1f7e19f41fe933d029e001c369889f0ce6402415784b51dd2194668e865101d534760e08d1ca67b492c00a83cca60f177c439881911ba206c46892bd249600542c58ccb18f2276a8b0d339260d4536588916122994cee3b5876d14f14ce636686cb10e61c1499bcba521a94c1e99b844510e61b2c366924b1f7e19f433285a50da621941968285265a4c1a99bc67f0d961b34925881b265a028c0088e0b99960fc4705533595862b1c6fe8a76a6672b546848afea31313f42964603865a1692085c5df00320cb40a891890216180c06741d188b2053c0e84cb999723b7a998c09906e54cbe19285a4971f0c9c5c7532d8d961b3400a532b8022005401d4cb982ee073a622c1ff19710c3e1878c6718894ca65f68aa4a64f140c86a53258b2e12d486a5323956a2fc454f452b807e2064295532185ba300a98fc09101160cb4965531d9012)) (q (ReplayFast.packedGroup 6 0x5ac8ec4665866e220225dce9f1629062e59d8ab482d7206c28285cd02d6206c0c591e70975062e226818a8ca33904552460595620c5c720928f0df249a2301cad70ed62c2a0b5c80d02d518065748ae5196a2bb22c9cab3155e2a9c6a986fb199d14965748abd15ca326457645239cee2b5c50e84f5094e1ee451644a78b6213d465d8d6f0dc50f365a28aac82d7206c0b58b16865f0c94197886882d705ac40d80cb15ce1734580869d16562f947b28eef253a2c5434e8ce90ca6173456291f515620f6c76883171c8246441a184a70e06035c5b988db1226247c07d8f210f1d05ae40d816b16290cbe97f932106e505ae0658b2b1036194c34e832f079a14145808ac51f261a7467480cb22d6115c0b58509163221ac1e388a51cde03bc7b285cd1dde0b145bc852309f2126c5f9808d0be605441968b3c8a4725bc94c89068a1b0c4c18a8373153514160658ae6879b2cac59683c116f90f2e2e683c39c822ac21e0c2c5162e082e58a916b15ce2c2c66881ff0f66349c654881f075a3d9494e8c95120a316c13f820a874b003455a437996062bfc6fe8a7e865f1a7440d8b171602342456b429196562e64093916b0dbe387411d837926660cbc37d829086f32b6c2869318865f1ecc999429185220a6656d8c5f161d0a469998e430a8a1caa11dc9e115d5082e3d1922d1b75074656b8771162d062e4c98665172505ae433866d172a45a2093d28b15c503ae65f8ae2819719d407587ff0195048631386e28217047450d40cb8b26032c07586010cfe177c08584d909c2049c40688bf03a245cc33986811f7e1814183880b079605ac0c58b8d0116125c40288b5092a21744308299057a08ec1d1812083a303ac45f880d0196138427284bf0cfe177c8388445100a45cc40586731f7e053c183858b19960a448cc8fe8824f032c08584e109b213942c980eb0cfe177c0e8860722e6203440586730f1a05ac34083cb079a062c5c68f290416049c43a90ed044e0dca105c04d0f510746065810b09b213942c980eb0cfe177c8b9880d101619cc46e814f1bb1042e2c980cb01d6180433f85df0a4a042c0e888bf1742201440586811f7e19f41838cc3089e22d442e885525e6180410581219ad62c6443e888123f21ec41ec884b02421252105c1c1092e12541d183d90a4644a41e0820b2499074608585250b26032c07586010bbe1a047df867d03a221bc3fb8e0b25e61c24794880b0317062c66141d1821603ac33f83c2824f19fc282410d829a19ca085c5250b26032c075860103a2043445f8ba1088a042c45a880b10c21a047df830707fa120424a86510922005499581cd0082049c29941d181d6032c3008c810b561d247c28fbf0cfa083c38491d7131904362928593019603ac300867f021a1a047df86030216202c0e88794821703ac33f80cb0bbe042c197410d8b26032c07586010bbe191c33e832f021a053c22c86731b8e22d40a688450a590cbe46e81510e6e19ca086c0eb019618042928fbf0c061a0433f8647039e1e542dd8537009a0cbc1d280d1021a04b2197c32f0f22490c544837915411e5600a8dd88e6f16ec9814505a492030428246018efe09a22e4d05114e516963fb91068b271b3436580eb0a4a149e40280a4878321f41e0423190ea116c118832706e5149640680ea8a472204588432fa6164532105c7bb163103ae33a80ea82db1db454340eb81d6205407580cb041605b433f92b9065e139489c45058e6e2ada105c0eb0416203c33f867d0196148c28286010a4e00642d2829b102a172429245278a0a1804075880f0cfa19fc29185930a4d1d3e43a8f548b4b205495c80108a0b03ac105880f1f7e169414d850501d61694407867f2271198e5378db915411696075880f0a4619fc969459381d6032c40a92b725721692293c86f22711496283852c8a47205c07544b58f1242aa197c80f01d5082e36686cb02db03ac40791a501d719d406580eb09ca12fc69f40eb819603ac7df816d0cfe21bc8f881b38ef61c14979414d8b2612d444f40eb82da47cc0d985df01d619cc29c867f22b221f43ca40eb903605342ef80cb0cd603ac42b8efd0c02216c33f91590cfa3efc75f835b041608a40fa827710fa07b658f909d0f4103ae40d80eb029b053440c801081d719ac06581b310e605b433f87f51f7e177c68c8e71236e21a477e88b521da0cbc46881e703da0d6c3c18303226a1d84643852501d50d6e8ac8ef082a70e8c3a7407180e21524045815285f7115c918429590ba22d20b6c1b306b619fc0b685230196139443785df10ea0c9422a886924fe208434d92fe82db06cc1ad8523019621bc2728fbf0bbe0a5430482fb02da054407286730ace164c296852f0f12013a17dc0cb06b6139443785df052a182406881b30a4e19f446e82fb0f6211ec1be831517061c2c3848ebe8b4b005475f429583660d6c29180cb10de139433f8fbf0d02191c085816d05f60a543d8885d10c23e143a6878913fa0af461983ce8217032c3238017021505b604a80cb09ca21bc2ef92fd02da4bcc107828906561e2411d42fb86b621f42934295a4fa20846668295039a22d497988d10f120ea417d45278a4619fc58c4523819613943bd9342890311640a7900886b70d6c33f915910fa06cc33f88191036456433e85df163e332c22c814f260e) (ReplayFast.packedGroup 6 0x2d1239ac735158e1e7e56188a515491cd65978d57179641543558cff23522d145598a9d0f3e1cd490a8bf1009a07dc1748f38968b2d145c18765155e280c5be4b838b262ddc5578b7d9532173490a82ed0a452dde3d9907b1d1220ba5a2caad114a2bfa355c6cb05061d942c983cb0cfb2acc20b8a9c8b2700e401a8eba85070a0c54c43cb8f6641ec40f882f05963da21e0c011002a004c74e858b0b9a00344ed427d91ba0f2c5a288a902fe09f420b83c1156509f659588dd0d56049c1e5827d047e3d7c2c943cb8ca22b1a13ecb2f1c8646a413e8ab326122c3456c85cd242a13d470f82ed079509f65978d5720aa33fc7218bcb078219f490a83db19260bb41dc83431ed209f406b813f123e41ec5bb48dd965e355c5e589f715c62aa45748abd07922a4c572838125420d4466883db188a03dc73f8342807f0bec01f834b064a20646a58481132500fe01f88dd11560f1a594c7710ee629e246ec03f08b2201417d88dd103200443c748dd807e116440282fb103222a600888a88cdf1bec48e403f807e42144c9416d881e05b4587440f8ee63f52148c013165107865758b0f15b605362678b98807f21cc0b5881911ba0a440a6886b16f21dec3828737007e136c823414d852221cc0b5881911ba22d440280cb16560bec3c7814f1ce219cc003889f029a222c4c9886909360f4c14e831304ee103c3c18b7d173219bc5258a0f139a2c7454f9145161e2a1c2f886fb09a20b7c5b880df192a2d8410e81e0881f103c7744b7d8a122cac3b18783173219bc2e680270be20de47d98f791dde2dc406f8061192a259c5b08ff109a91e3e40c80a3174a0054009858b2656276c00e87b3195a36243b2882d097e3c642cf878e852321cc0b5881911ba22d440282fb052221ac5bc87051652053c98f8673132612bc444888b0e9a0ac41e94b298e0a028c7fb801513224c9c00e85b10efa401c78c429182d6237417d80cb1152053c4c9829d052227863558b0f0ed62b6a148cb9905222bac8a38b0e85232cac5cc88b3004e05fc4f08c9f05222d1459481ab0dba06a480c8b4981de35125a2d2dd20fd2ca61be8e430dca4b1c94e8f6893c32ba44f0907b15c922ce5718b4915fd22a67fb8015002626442c589db251200722b3caa90c662ab2207c40f0ace22a4716852c8d972ab454b841715811aae3b2907c8cfb0f0467d86519576326c56143c1954e326c55742fb901a0bea197c7f70fd205246e342fb85f6206c40b91d8861f15dc108807485b31aac59440c18182427416c42fb9036203418782fb23ce2b1217dc81b11660bec406830f102e44a40b585cd0ca231048c142fb82d6206c406830f158a115c45d8401116a218417d430f9036205c58b881b11660cbc1e08b0102d621ac14d8b15156219f43b8877315ae2a0c5038a43138a119c2e682c5012202548c8852314d22a6c1d0804d061d19f658a85cd058a13da291c383082e0c746b1835110a603dc07c87010e062dcc49a8b3f0cfa088a27bca071486271423391f5062e0f6c3738e4119260d0c37c87010e0607dc06b8b730e8e2cfc3d890728783205c1e043cb97ca1b2c59f429f88ce2cbc6ab85cd14862c045588a9b082e358c3778ecd20da0a7c27b86108783206c459832f22520f2a197c45710360f041708c0325fe0cbc58b87710ee62b5c39b8a82865f0f0422b82e118064bfc45988170b9a206c0658b2b17ca3bbc19782c514862c545808b170d561a9c94e850d15ae1cdc5418cd7200e1ee47b4450d9e9e4b12197c0cb1656206c45985cd1dde0f0422b82e118064bfc1e388a3012a0244633886b102e184c30880ef065e38fc5808b17153614343778522865f024404a919f065d148e73b8b1517ca0b14291873715062cf64ca898d9ed2401a1e0c8b3102e173440d80cb16560b143298b2d17ca3bbc4c683c094332f942e68eef131b290c58a8b0b19522c545808b0b0d561a9c40f929d16d122ce40d85049153159c87e42fb85f6264a39bc86b0f124b6a365d0930e6d0a7e35386ab0b9a0e0c5f28eef212646a447b8b3f11c6248409f86cb063a2fc414f88a919290a7e1ee8471053e0eda454c05f1df207546494737a35230a45b383dd08e11b2e55a8aaf0eca387c48b8b67194e1f24395406585e601920b5c16b0d961b34052816b0d961b347fb8013265a0044407873719961fd63fa87918022004c8e34737a65a1b3436580110026203c4ed80cb25521cdc1a58d4b1d3a1e4405191e70b16229618b905e8f234cb436686cb0022004c40789db0696352c74e80cb255218744ab803116b61a744598f47241a0c4c1ba8c8d07b64644380870306863b4478a8e5319d11cde99686cd0d960044009880f13b635e439b8e9d063a1e5405187910feb201400e479581964aa48f3905f0b151e4618e932d0d9a1b2c0088013010e010440789db10e6032c9548417191a1be437d87610b1622a43be8a191e320f6474147378d9a1b2c99680110026010440789db0076201400e87370146479c2c587650f661bec4169051195a4a242cf8f19097e26443c7c7830a611cde36686cb1af2032c954869d0c3a33a407c8e77265a0044009880f13b6257c01888a9078e162c3b287b3195241ec41785a905e238ea33ec5a9200d13de01c83db19fe3d7c0ee84f71dcd19b653a8d53206d05ae40b880d1036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c454403f81960bec0b5803f041622ec8f38c4104fa0b34171899910aa22d4227880b1a610b8e894818a859b032c17d803f02d6082c8f3882924fa2cb413e80a50af6194c5738321156109f645d8445080222d488288611bbe264a105c20b007e0bec0658ae7162e0b342e688b704d21812105c03f04fa082c0b5829b10520bec5808ab1158a208417187710ee62cb456b8a8310d62b140658ae710520c5c8c88c8d14d21be41d0804d0e9e422497c42e38af6032c57385cd15620a6c1714323893a17ca190cb150b9a281c4e28b0b251e32b41918321099200244bc854085c72c5450389c5071a0c5c214928f083221ac27b427d8196082c01f8b2b10520bec0b588210af611541a580cb15ce2c0458a8ac5253209f4171450d85620a5a13ec0cb15ce20a43b88773165a2b5c13e8a8285c74a742e68a071486271411083c10a1a2ddc3db8b6711ea244c4b28b7119c640ec07d9003253d082e105803f05c605ac14d85050b9a2c5c45b860485c70bec01f820b059b2c5c45b8685135e292442a92bd05c5082e01f8b15007e032c595820b15ce2c045f285930b9a290c5588ac51536148c5e08383010210a2110c2f10f7220ba105c03f158a00fc597816b01962cac105850516022e545f285cd0e3220a417d865304421d8c3b8877315362b5c541929d05b20c54410857b04fa105461e8cff0e6e0b3466984bf17561e8c3d88d430e911cde5218ee7145a3da40ee87b708df20c41aec46f0dc909f61ae886b1326334c84284bf24fd088601f8b2f01962cac105850516022e5438c82fb04fa15ec39b857b1536424c7d98be50b9a0b6418a8c3d0a1a0f0467f87b716ce30a40308b3f106611d44b382210dba32cc5f9929e8e6f173454d90591f662f942e682d9083e2cfc1e087b71cd50f067d98be5105e20b484a8c2886bb217439b420b81962cac414803f165a2b9c56280cb0ca62c2c3d9882f05da2864105427d9052208201fc2fb02d621cc01f88bb188222d440c8445089e35e474e80130022005418e879513b500fe40280cb165600fc13e835d15d62c1455a8b1d228a0f021e4c45d22a2312c8b643c1959227345078a4b06964a0c1c68317253a3b4464683610df61c043818a6d06862c3c29580d7150e2dcc783891312d603ec66980d91e7618521aec03f01962cac17d83c1157a2b045638aa507922d1453b8773062e28ac4d689ef191a1c04381929d1d5e1e7c0bf835d16e22d823cfc81901450f263cf8abc87830e341e0827d007e201406583c915d227245058b0315664a748c886e714d614ac5428f5f1d5e10647b492808a572cd411790e517490f260658b2b078221ac13e834b007e05ac40282fb0a5605fc22e8b450792240c8d48b9502fe0d2c4c6877305e63d7c8038b8308ea425c5f28aad0dba06dc1ae8ce916e223ea4c6ca7507b633ec9118473026a04040d581a892072e54481877305e6401c66b8b831f66158c4c68317179a0f6c766841906c2239423b8f6920cd263666b87b105e61c148a18aad135241646f18f690ef60b443a381f70495240e5ca8a751f82268450f831707b6464420c8b92879326d44fb8ae3155229ec1e483db05e63abc803841908ee3da436e8e768a57206414843c995523d7c53d43c1871a032c13e803f16560bec3298819078205fc48183c9131a2ea48d48b9502fe14ac5cc8765195a41ec5148ba30b523f5c13d8db297330c5c1ed8f5f25562e64540452b972a2bfc3b2852a931b05fc4c68ba9961a28448c88a8514d62e6611790e4931b2e541a5898c972b00e401a8caa931b10642e68be5131a28fc18b83db23222e4e72083430e021c0c06b88db16e631cc4898b8d81f603624c6c5cd0df62e8c1d98852879328cc4fb8ae315d22b941e48765195a1064514907b1d7a127c2d485b11d25240e5549143155a26a44f58a2715662abc3b287b3195241ec41785a920b230a2295d09317ca46a437d8cd1195a32a46468c63217910a68d4831707b61b9c67d92151c820d0c05782ed0e021c0c5a143c9936a27dc5718ae915ca334418b92a107b63bcc6228cfb0686242478b43c187824aa213ec03f100a032c595865304fa2bac50789cd156a2b2458e918b153e0c741c18c8d0e021c0c1a8909301ee236c48f8f2119f509f659783c901960bec402881904fa0a44595852b12062b04547842917e22d144c6821f14ed10a6214898c97071ee45bec2ef105d0d761ae8ed6967b238c5b080f701b12636563831d0b9a214c3818701145626b44f7817f168a29dc94e87731d5e3b9c76b80d90f6e4052481c03f1aae14ac1e482fb100a00fc40c827d052226344818b452291240e01f827d05f6201440c8291079214ac481898d8d96105c20c89a513ce05fc5a28a73253a3abc4c6452b807e2cf455242918e0a21cc00880130a561dec1484b3d807e355c17d803f10323a745468aad079209f45be834f168a29d410f8b3c96fb107c59ec17f13d626a494e8b45167a29d25a2c70510d61df496d43c981962af45498383007e2aa418e83c904fa240e38c88dd869e22961ed8c930e6b3d7c48183b884fb00fc40280cb04fa2bac55a8b1d153e1cd4587427d807e201413e47358b9a1aae18e8e5a84fb032c40c82fb0ca6355c5978bcb11ba09f41e0817f0d562acc56383db249a1e0c39a46ab8f3e41543558cff2352) (q (ReplayFast.packedGroup 6 0xc742a88fea8317062c0038429065e199440c8b14831710a405f800718c2062c19780a510162c5a1d3c87508aa22d20c5c32f1032005400880130fe9001e05f800703160e9a332c0150022004c4ed43a7807e23041d3418b817e001c0c5803f118222f456487b526510d1e17588e2831702fc0038429068e0e3401f88bd01962ad41f0887b118221fc8ac87c107ea062c3328819162d19961f080cb228a27345078a4b15d620843328a870ccf0c5c720834301ae3cb2332c52b2319062e55a8a9f0316462c18e85518f360ee2206cfe51ae620b2003c007081a2c52240c62115cd1036003803f11822b14003803f117a2c5c1a3cf93017d001e40c803f117a10a40038820864318845744007819602fc01f88bd118210a41908459029e0d1c36184810aa2001c3bd877d0de62b64940840d0352142c7954551807e230456388bd10f645645a5448198d200fc46088bd06cf3184564434795d22bac7c98abc864300fc46088bd260102fe21480bf0a820c82197c03f08b2053c95e86771b8d0c8658c80cb15da00fc3618873103222d46659029100a2d8c22c832e817f00fc45c8b19017e00fc45c8ab7117a032c57688c115960cbc18b80cb15da17345918b1f0642396c1b38a89072e1dcc50989d1149e032c5768c8d0e021c0c66b8b830f6e0d1a1b3c52b231e29ba1a3c3db1d9a0d1a197c5cd156e2c8c5658aa107060cbc18e84170e3222946af40bf885202fc01f88b9064a206466584810eb102fe065803f11722bb42e68429154222ac40c8ccb029e02fc00383150641001e01f86c3000e22e445e9163262619ca05fc0cb007e22e457688c1117a1d8c05f9159213a15448b040bf8ec600fc36188b91996053c003869b1ce2230445e877d017e45843ac87b124e60d9c3a6460585e6087c7a284748aa31df43c191591622317c56e4549a5ce2bb225dc87508b622d2214c81b0852203458b442990362c5440d8549241210a401f86c308ae0b8445a8861079e12ec33b9070897710a42a4803f0d86115c17088b510c20f5c1e7816f07b2203443d887f0f62456424484ba8a93206c2a2cb190a8319e401f44ed9f262a7a214c03f117a230440d923b085112ee42a885d25a110a601f88b910362c62197cab7063a0c8217dc1c124f50b8e43a86cd1ab501c6008889f1a32004403885548523053c44f4269a26e2c8a0b5cab5155e343455b40c1a56617ba01fc03f018205ac407917082d700fc40a816a841707dc948416b807e05ac060820b04d2032c620880f10d61c1c14d929503ee0a443ee8745053f12fc81d42919552324c55e4269807e082c1348593018205ac4078b0115622c2c6208ac5148635b42a28c9284d3032c6ee803e841700fc0b580c101962cac407829b041621ac38387dd0e8a12fc8ce420b807e203c0b582fb0cce00fc3ff880f01962cac060820b0ca62a6c5628be515620c741c1841704d22e1c90a4269853e2c5a105c0cb1bb905ce1a58455102a4bc46a540c1807e20540b980c105f61164665844518d24ad20b9c0c1007e203c96640c1807e205417d880f115a05ac06082fb101e22d40528551029e48cc045899311162f8a060c85510c2499c4c988a71b4500fe060820b02e605ac5d088bf007e4762105c173041600fc8b8420b819605ac595803f018205cc573844516320a4410582e304d222fc45a885d10aa217c40584bb08520cbc3a244bb8196235c339814919c110a62e691292136199442942e388522c72105c44505f605ac58288bf116a217c405820b1fed0a4601f8173097509f61fb88828417053c6e3889f0a9219ca0b9c2fb018209f40b58ba1100a2064105817305210b362958a7e84170d2c1058d4a84fb0a4413e880502e509f6148827d0182032c01f8b2b103205ac222869b100a0bec06591bb0e0a0b8c2148b1d09ee053c00384ed25d24b941668d6c8a470df454f44f7802a1e42214c5cd0be2008c630887d172a3cd454f831516e2037c3e087c3191a23d43808fb685c72c1495f887c852309f40b580c1100a119c065803f16560bec583829117422064665820b156e17345918b1f1426274418b83210e320c5c1718c8c8417112c4398325029e082c965823308f90a4613e803f0182032c5958290879723d464a88db167a03dc7ee4321a13a214a148c5cd100a2c8c58f8b071426274423382911f921bec171c7010e060b8a13ccb6111b6325448f827907c604fc1de42e3a53a2dc46698b6112463d6c84a85b11c990a465838aa10b9a032c16c929d02d6201417d84450d362064665814f1ce2001c14884ed25d2334c97282cd897e0cac75283d685232a845918b1f142627445278b110586444488d8161079603dc6a2427d818200fc0658aed15d22b8c17d880515d61ed45f68aa913ee28cc4da8105100a29ec57588190f6a1dcc954817f21ed030601f80c104fa487a060c03f01820bec0b58291100a21d44688819116a312c22e879107910a4601f80c102d620144688819205109f606088750696032c01f82fb02d6115419288b511a2202c6a588ff0417053c22c83d0818300fc45780c1007e20145648c691645030601f84bb007e20a446880cb02d621cc45a820b018209f41d38b1e84fb09f46308aca84fb1c6420a827d18c22a841c1831d11b909f66308ab6841700fc468887310320bec95e82910022) (ReplayFast.packedGroup 6 0x214c05288730df2004c00a80110082021c40787610cca1df437d898a9143004c00a80110082021c3b187650b16029438288730ec11ea600980150022010404380a51a4a25dc33c8ccb0f522cd43be87051af21d84430889b169e10544c1930503b51ea600980150022262c3d487fd18f219923d4c0150026474a307c44b06d100ee4c4801300220054505861b008200ec5ad89dd1702188431789ed1892228430781cb1e3204c43d4839f01a235e450c83150a660d1410291b30b1522860518013002a004431089ed170227744ed801d1142262c3448b4d1995228600a8013002222846348cca943312fc2728eb3131526264c4838d014526260098015002228644c4860f8c360054009801100762d6c5c0862f0c1e312250cc3750c36004c00a801100762d6c1cd8c490262072c5c049db8c36276c0524a0b814a004400980150082186c3b1803b13ba276c3108533003a27b43b284e50b15276e00980150022010401d89dd170217143bf853491431394020808b011e023401d88a10c8646cc29948a189ca0104045808f011a00ec7fb88a10f0a14cc32389ab1892028c33f8b9114712286047808d01163fdc272886f0cfe270c3488a390fe63afc34f8647189233f40518407112a22ec915460d8b9e00320edcee11b02199418a89cb06fa0044009801512be255c01881db06a60d3c07b8433167e2dcc38188530c1a22620edcd810cca0c544e5837d10c20044009801512be255c01881db0e06374459f8b7301ee3514740841513064b2c09a80bb13da226435986a912ee19d47fb41db9396214c2ea81db167e10cc7ee860d1141272e2eb8f4c83b724ec4298c9d0bb2076c5b949a182fa1a621acc7b91f1d036e06d85f086ab21441c9834283eb0d641aa841519260f6c18b81f707720d0c13b80d1230e1c440fa499999322b32257c06302fa1c4c3a68575095e272c03a498d800e2be43ff8af6930f28dc0038a528ccf173c440887d0bde0ab40b38565192a01844b389871332268419b898d0cce214a4d0c005016240d24ccc5cf0bde13044c6c5ef0aca2dc42e08b60920f001405792a31fc2240e2c2854291ff1aa434f8aa3000e2a5247dc27b077123764038b5a915f1c3c256903e915b173457148a98d663d92453cf7b114b001c3cf489f9d9e37948994883955e42b455b48459c122a8241bcddb164d1fd65798afb0f762bda3f2cadd099e2c423e9ca9508462afa3cfc5cd1b2d1e566f28bf08f2308ac83c478f8656484a3a7c7c720951cde3f289be8dab037431c85f28da3078c6bf46cd8fce441a361c31517591a6e44a8403137d199e81e87010fa517067f883191a5a1f4a2c8c1a509d915de483896f0b9a339c3088d51000a13e22a8d20b15dd085e13982710606085a2a2cb3508922e6a12bc4fd09b614c207ec86b00ea2f3c6c840e3809a0e8c11683092202321c04381c101c601bc15f82b1057a084412b84991992068c323812901da3b1c3af88450a61038e02683090746440464382290a8a070403a821701c62f7c27e84db0a62211417d8499034605e409440e38746038c07e454580e6170410b84e30ebe14c22a0cc372191141645d844f092513b636880070da910a62bc869485fb071c6d5401f800e007a116c22d05fa09ca1facaf91a222c121b3c69f06cd0f8625f912081fb03f40e08dcc87931c143bd874486cf18846b68d170dbe12fc78742a38b22167437b41fb8b9e2bf20eac1d505920a8c11181fb05e90cbe0b085f285c7119c90e42c18baa3b6214dc6fb19f106167bd82d882e706140c18350817f42441a140b58c422af201fcaef19ee2c4a003c007102a001c01f880f0ffe2c5a038c2bb0582125201fc007017e150401f86c3101e05cc197807105360b8c05a885d10aa0d9c4148a9b06fa47fc5d9883686cf203c0388ab0816b194c01f880f00e215040b9832f016a205c276432f902e0f22171c80f0a8905ce2a0807108ce203c32980b5102e0b8c05240718a8201c205fc007102a00fc45e8007101e02fc58b40cb802a3aaa05fc007007e203c4608ac5007e001c05f88b902e623041978367007e205c40786d901962b9c05285cd062e05fc52189c507c2214c7f58f8b1f220fd43e28b6711ea24944978ca523ea28840ec8209037608fc7cd4367807e22e44078b18831742540c5882c865f203c5584173807e1b0c40b8172817f00fc45e8007017e2c5c01f88c1117201c432980b58f2e2c6454d8ac5016a0c7455840b587062ac41f084171f16358c65883f507720eec0ed80b50f55062e2b2903a817f203c0034071902e203c9254007800e206458a8007101602fc0c58007103221ec69a4007817e062c21480070cca00fc55980711b1621cc58a407197c22b1a003c18b06ce10a4003832f00e202fa1f3c2110aed01c601f83c90aa2217c5628505007e01c40e2927d089e2a6c1f38375070a125c1848a8287cf21ec038844f24fa2ac42e6869b1506281c52189c510f647fc1f387c122ce199a34dca9b06120bec1f3923f14d101c601f86c3002a004c0384551958a13b66c580a486cf0cbc1b343c9807e1b0c93282e301450d9e01f842910e602fc40283671b160054008801318c20072197c0bf03160cbc2338dee865f10a405f80cb000e062c01f86c310e622d420a8805065e3e4c1e4432f89da3e4c55a8b3b07c2))) (q (q (ReplayFast.packedGroup 6 0xae607f8a7f0726295c70a8e1306ea0ae40038c3715150ae653e8ca314fe189c34f830d064a29d473a82b905aa2a2215ccca3117631042ce84ed03820ae2186ca7f14fa1a7c3138ca305aa2a241ff8e7514ea100418643ff90ea31046858998861b29f434f862721060aba16ac6e11102320c0d583d9055e29d207fce1301fe21dc54140ff9c2a0dd47098393193e23244608a8b148a29d46518a57064a072c15783fd07fe342c859836b01fe0b543ac815485ab0f5c0f582dd0472431496542af864a123c16a82af079d0b56192830d05aa0f3a64fca570396327c65182b9892e124c15c8db49947112c21f8a8b148a29d264fca570396327c241c483137d327e52b81cb1512327c249843f190629d264fc3d911022a22241c40709050c061809102867b0cf42f94c8190ea2e846c58c808d8f21d46208d8b0d8e0b6c0084c9d900a202c2c88e3287bf485c44d43dd8832106c1ee83de99331c3475b4c878e8e1d243848c46835b1b840d686de97e32fc4294442988522252640c6c70021318e385821292e31c144b84c4b800e22e434a4c499526108c5f5432d8d8e0cb25e3d27d1333167427646c98ad615d450c432d8d9200420fac32d011502363c088770ffa08bc0468e2103460e8453881f506e6266485d810321852666710887706e603bc3b084f1131606740d2862f0c2a172c2ea810d15f907d60468e2103460e745668b130ffa2c8437d822f10ee1e044cc876120ee4c446be8ab9062e0dd45e381f49333218c0468e2103460e7456683751316114c0fa8ab88347345485881a3218502363c08877045e1c3c3b084fd1316202400d87fd162602344cc8acc98670e8486f408d845e1e04184839d042e112404680511f4a34724cccb210df6119c4cc8b2718662ae472088a7188b17547bb4c33864a35f41b9819d2595300e00d87111afd2fc62cb876e97d31c1c7a58c0f1d160cb426f808a97cb41dc3b08d7f22fa4bda401c801100600425f1c225068a00b41a4831b07de408a5f0ccc70b36208a0fec86b03f92f7e0cc819706e5131e5b984c716cd28d651a8aee979b165c3d74bb38c22185434f8d8497530e745f3423b84762b8a231c3d5079e067c2314b7b96f6413a22bc45908ae00425cdc3d11bbe05c403a40e781ce022a1bdc31506f52e661499236972b178c2f0808b10b2218c25ac4e509692e4e27e84d90a592e46536863b15d52e062ce90d496772cec5794b779a4e270211dc23b0dbd2d8e22183ce96b720444098010968b110c008426384c612622f3d077104517962f385e501152cee3b28af894931754355408f95e62bdc6688af8811b1e04184826c8117022c047808d002128e620a89ed90fa3f9a4f2c87d164d274e2ea8bba932741c422184949323072c324815293172024403801093132b943b28aea93071924026898892ef1e1485a495f959a001c55f495788b622c622e88a190320042448c7990cad21e601a80371946279a332c3a317d1162e31386e08adf1e247c24527902a004227bc69b096f1a3c5e742419a4a2a8a054c7070fba02963a280a38aea2d1a043cfc3247e2a3a020c45d002100c63478b6e805f163c2b7401d9afe12dc3b0401595aa1ecc56c40139b362b92008c01100260054020802f1e32029401890c910e6021c00e88a10152162c38290d50ef6264406589d310d6076c0518cd704821ec47fb88b90d1226fc346889509d222420edc0a90b16004c00a80110196274c43580312192029443980410e0a43543bd8991010e0074450802f1176267c7fb85b1105a1ec444a899b080e15d404240cb814a005401890c90022004c043801d101e13da054c0312192004c0088015010e0074052880f0cca00bc6fe8f18810f00c429390c880630294009801500222d6c04388790152332c44b80a5005e3c64018866522f2162c065887703b635e2065c0a50e0a004c00a8011008246c486a403b8f8221f2018c0a9199600ec0098011002a029438680cb0ffa007404380410ec21d8c44d8b5b01462cec51c84331132064c4af8957006230dc69286bb1fee25dc59f88b10cea27b2458cf8922ce062c5b340cb9136105459d80a3002a004c0088861186e34947fb930512ed02a60178f19002a004c0088a490022262c05180a5019602a4332889b082a22c442d8da313263992458c097259e415c7fb47a9868a0d040b382ad203d032e0178f1900220054009898b0146226c44c8415128a260c20080cb0b16267c3d440cb805e3c64008801500260e445ad80870eda1bec82882051bfa1ec406588c5135622544f6885511623ab243cc8d51136260c20a842313ca21e443b8372967b43d42f74a3994722792458c313062a22c259dc02f1e32005400980111493260c4a2889a947310fc43c83729443190c8074a1990d61f743838f56941721cc4eec77d0e0a1d82361c6fb0d851cde5e787f30fba10146e745418e6e1a6a017c541005e43224c5c015002600445ad80871316226a4edc5d50d66195c30884a50a85262e20a841d0846260c4c589e485ef06c417b45418a82028c5ad80150026021c00889db13ca226c20a841d1306262e43c898a93b7150461380a293170dcc43b80a48f531aa47fb45418f523fdc2a0802f800e28e40098015002200ba4c4c5c50f1614d23d4c015002600443d490c9000e28e4017c5d5005e) (ReplayFast.packedGroup 6 0x41542f7831b11b112ee436886f156e2d34557445d954a2a3442d87d5156a117404a809108b6205c25d8f4715661a740778ce9155221b47c98ab688bb0b8c5468855065a22d422e8e9d10322ac23eac2e3151a2154406832d116a11744058e9c865f1abc4b686e085c70b8c554886f155e0cbc5568c7910fa2acc68387d51a461ffc55c47d5865e2ab41718aa910fa21bc5578c790f8a263488746678a8a404a171c32f05c62a3231ac66719890b8e55685eb22863a8452d863305c62a94887839f10b62154003844b155632941b6432f955a2a3455b886d10d62aa45578633065e18d453a8d530eda0e446b98e1f20b20a9e1c8876d1b1e26a451389eb0faa133c62c80dd054e1cac37f8d6f1ffd0a9e26484cf1b1e35cc4d48a2713d60a9c7f89022854f0ab415383411ace4b0a62cc3911a360d141a49023109e0ab482847d587221db475c872d222e1f541568c588c6b2ad455b886d15522ab4319886b155e18d455c80071556173c2f880dd14b63574553878b06cf01341b34635956a18d442d8857219a2ac231acab710da2aa4556823f10d62abc4d489eb154a35b41d08a5b0c6a133c8084d6d956e21b45548c1f01de216c42a81bf06d90cbe55b886d155a2a346b68d7922860cba6bccaad1ada29d4546885b21b20e345528d7907fe2ae26bcc38d154a21b455490a910b64344558432f956e21b4554886b155e18cc82c8a751af20cbc18d80d720c10cbe5138ab710da2aa44358aaf0c6641644d48e1f1af2081c64a89eb207a0cbc19c88529af32adc4358aaf0eca21b455489a9144e27ac6bc8b550e5a1d3c2648d8f1b122d826c7c31b01ae0d126c4cab710d63fc45574d7990d62abc3b2886d1552216c42a88571352289c4f5884f068a33d455880d714b608bc81e83a10e9e0dac76d8c970f062a9a6b6c86d10d62abc42a82051ada443a6b9c84d10a23ab26b6cdfd15662aa454689a913d6001c55585cf0a4e2ab42b390591dea17bc5b884c90d3e2952293c8b90a4e205c336c32d1169103e55b8315072208fc435840f1aa62abc4368aa91352289c4f58d6d0ed20d141bd816701ae19b45aa8eb91db61bfc6b7d03d20460a94961466d956e21b4554823f10d6354c1c88315068a035c2078d6d02ce2abc3b489a9144e27ac3d487c90e9e19b481e821d20461cb26b6c86b1aa611aa47dc9390445131e48b872b0e5207fc263460595321d9454f442b863a236c5b98c73085623ea288cbf309a9142e28585110bdd0dfe1bf8604818b001c062479586961e52457c01b115d358e3b2907a9abf0c548364d518c6e35424aec01b12b9302631e8c089ab7052c98f45e3a1ce03b2194c0071c8d051e2f0832881db0c9c076408b828e022a0a1c1430115052e0a5808a81cb0394045415182a2022a066c0cd01150ca62f1808a81db0ca404540c98192022a055c0ab0115006600c80ec82ab00640aa41098032042200bc01702a9041e00b81069aa3173c7d14c819182205c6404b39809a2ce26a5c6b51a8703e46744d3f83ea303a664ccc915cd141e00d85068f5b1eb40844527902e117429349f7986e464a2c9c59313ed34f67e38aec8a8f19cc0b8815100ea151c04541f5865607d269ac4db231134c640880108957214425542bb8af2124c2488177057601d25c0c6d90d3e34d489549c78c4e3d946b6858b0dbe2fcc0dc857f1c6e248a282c85d10ca0dbc0f78e00846b2c5c54f8877073e189c36c8c37164a001c2258af907ea345c07784f10c1e2f9c4fc836d046a2ad443288670652271c6418b23188234c47188b81133607042824c4d82ca162a1f4cb1715b6189c36c8467021e292c4e6800715f2175434f8c4d164634f41f4887d1102196c1fa858b055a38f448d8f8c9a7b2a7c034913687d31a7c2ea86271b06220416c8e8f0b160fa47174c4d90e6001c40d88bb22b62c746268a9f06fa0c5454f8af90baa21b431386d91496283c4e6885313961be438186fb1a2e0fd458784f109ea03dc3be84050ec22dcc55a821b08564c8a626c3a31a62313269ac00715f12dbe3498b6e9a63112c3ab881921c2483268ec1a7262134660da86e299ef300c10b48ff91fe2a5a673cacd16122a2c73c8ade880b270c3f98d8e818b0c9422a83a70b3a49f44108f4705c20f141eb8405018a0552670cabd15823a8452e4ccd902a46d2665caff16061ecc582495d8e162572664ca691d422c02661c53d20811b5652b84cf0da923c647884989973004408084491c6532c62ea8a949297202c4a5880d008132ae18b8a74994f2afc20e8aaa819f033c045494b901a0cb46ca46b9889e12520f8c17111260f440f8829682070c5c55c403d820600f20fdc1fb15dd16162c2827f1282252c04186b921d1328e45a844f002132760e588c909312e6e3c292d48573203464040ff81fe3854709837505722e6c53a8e7510ea112c6418a891882203464e4b9b973629f407f8a7f1c2a384c192843f0d3e1754651882b1512220432d83d9026a0f4a651c0ff14fe384c70a839314ae189c5cd8a7d194621dc8598ca581de3442651c3751c26385421f80ff14fe189c5cd8a7d194e32940f58ca2994b3854709843f173603fc1ba8ca4994f0b746514ca594fe29f4313823919470da44ec80ef1e3a2a2a64fca850f762a025cdc0ff000e2a2c186cc3714fd0b562bc80631735)) (q (ReplayFast.packedGroup 6 0x377643d85cd0baa31ac33a87f49adb36ec6c98dd90202013c4028d930efe35b451081151bb70a7c6354d6d90f635b441b4dd99316364a6ddcd931b760e746e7cc69245d36ee2f181a2979314246c9889b113210545e491190eb235a46dd88c9038a2a04332839d045e01448804759864a053c80487589b7725145574db9924238a26bcc87b1b2635b4696c805106d0c7e18f8d2c98f731ec57f4d6d98fa22623e8cd6d161a1f449764d6d8f861eec9754c7d8d52446463dc7bb160531c635e8f0098d72ba43dd8ae493e32b643dd8ad4888f111c2248010936329ac3dd8a66931b0c1c03a496d92da067400b496da40206740aa47d5918231aa35cc1c50d7117066bc8e34881f0c147134387992a1d3c103873080d7325c1b5401f9352289c4f5806b154e0e1c31b840f003e21ac55784cf0bde0a9e267876b0c6e21343968c5f040a081c0ff8ea311d232542b185f70a3a0374023401f956e103c0358aa7070e18dc4d48a2713d6007c5468d5706fa2dc4440887d07ee0a9c7d185ef10a623d447c84c111b626142e0870303be2acc1a783531562063c3ea880f15711f567708c7a854f0e1c2f59142803f0e1c2f58871156e103c0358aa70c6e26a451389eb16e221f43d882a714b6436406e85f10bee331442885d1097e132c5558cf503ee3c1400f42a780d62a9c1c38637156e31a4552839f10aa216c685888107ee2dc420789a9144e27ac2e68cbf19a63e8c19b84c111ea323446d870315622acc40882a7244a3a72293c96d0379007e3a48a750efa007a207c387081e2abc4359167156d103e1c385eb00d62a9c26780df0c6e450c2f943878faa2ac2171c3151cc10a9e22384491d3901ae1c38ab10ef61dfc0358aa910da05aa035c5eb070e2ac43bf8ab50f0629d43bd8aaf0ec6216c42a8a2713d6450c31083911bfa1da463b806b10e22acc52d80d110f6103c54682e3054e0e7c6858649039643140964387870e2ac222ec1cb119219921c3cc71131a2ae4293845d1352289c4f58d81136221bc4358aa9156e18847709167097631ec55a8387131526c6638852708ba27c4310862f1552296c43681cb02d623244c585c513623aa40d3830700e2212a4f8caaf18e2263455c85271352289c4f589f1156a1d940b5886d1552450c1be8d8918fa34c684d85ef16e2409263ec29d0eb2349455549f198e2263455c852708ba0d2c464898b0b8a07144f88ab7070e2aa432186f71d52069c440830718f90e1e55b88c9105226a451389eb070e26c43628635155527c64368d571552323437d89f098e32ab4887898d8a4e14240038aab0baa0d2c4c6880f15662d366ab8e5a931b17544d48a2713d62abc437886b15522adc310891d0be240ec06f84a3110221f431a83f70f964b8222ecaa5131a1174557498d931a2aa448e8e25069613ac55c498d954a21b44378ab7155e46f45a6898d156927c63fe8ab28a4f149c3ea498d8ffa42b23eacaa910da2adc4378aaf18f22acc3fe91e08a4f2a3442d88550bd618844c68ab710d62abc1538db31b7231c46a98d0b1566262c4f842a78a4e2ae44358aaf05c626a451389eb154a0a9c3ea88c3156931c631085eb151a216c42a8db91a160e7c698844724491f562e6838d0fa9149e1718a8d10aa149c6b7498d931a31a4552498d951a0b8c43d8c711ada2ae46dd85c51192262c4c681c5113a1a7437b4dbb85c62a346d98a751ada2ae477086d90a1226a451389eb156a3e443b991671f12018464a897f0b66397c47186bd19d2063c44e4d6d918235b2638c2e30c862aa430d864918e136e65548c71a28631c452d4db390b6215c1179013073a325a6cdcb9521691dd63ba8d469b2f078c1094d8983fe35cc7f84d6f9b1235ba6c8c1cb073e125a6b7cd6f156221cc40c8d8b1d3935be6b78d9115622acc55786fb000e2aac2ea88b91ada460a6c8c8b915621dec382868f0d1a2f3c5a34d8990362ac26bcc80d065935be3448aa9154e001c5558aa511722acc4d48a2713d62ac46b68a8d1aae35bc4028ab49adf0e3431585d50ee2354448e86ef1d2e41543818221079535b6439881b065a206494988b49acf21d429340bf81be02fa652c22f10ee178c1b949078b9e196c32b8907027a01fc2a14c5988960e74248494b861217143c5884b0ff71f6c3f387ef0ff5143e10889be893b21d44a54387956e47bc51389eb19d21af435d907523de296c1c385cd0c42185425d89a9144e258c62c8ca50be6046c24e850f09a9329606e8a5a98b3173431080db09763fcc5b3498d882a2adc15382e3151a220467183d91f3a296a441c82f10621dc42d944bba2f640ea153caa5054e1176435898c854f2ac45468aa508ba12ec1c6882905c6215442b82a7045e1ff43c0876109e22ae45578ab30df631646528aa910da220a652c5eb1f8e21c435986791555316655289a9144e27ac8de83ed07de2adc4368aa922861884646831b06320cdc81185f2854f2abc55289a9144e27ac53a8d53054e46f41f683ef156e21b455491430c42363c7f890230bdd0a9e3b683491ffe41443968565054e2aa4436898d98d22ada153c0df18d20a9a25dc45d154a2ad41c684bb1552450c55c89a9144e27ac6348ab710d62abc3eac8d90eca18847708ff1239e093c59f87d500ba1f1c2688edd098d23663e483ed040e3ffc5aa47d596ce) (ReplayFast.packedGroup 6 0x3424372818702ca239449481b9008a045c54585f715de38443838c7d25a1098e59387cd0f961ec45848adf0b6218f43b88b130e0e2c9c2338a5313aa342437281ab030e22041ec816511ea23944b289290372043c87d8b1313aa17ac43784d70e8a1d340228a8b04ca098a644c74525e61fe21f0c3e10e89273e3d885ab1635016e02d8acd164e0fc46c94931a1ea2fcc27c8d8d09a51e56352929681fb16a46b1405b80b62ae456688cf1612464c8f4810301fa2bbc64981f70f2a273c58989310cfe2b3458483db068644747088afd0a1227542ea8d171e2a214c622c9970cad24c656f88cf1612016c8c991e9020603f45778b250cfe384468447959642016c58488cf232647a408180fd15de2c943ca8b130df63114429479590da2c6c382877d186a1d1c27287b1096733cc56f426d9262082207ecab9159a0f6c592836114e2324c1a180d701fa2c4c1368b1a885321ac5de80a903fa12bc3c48c4684db21ac55c8acd07b60d0c06b81f70dce17ac382877d01521d1c59087b105a609b438188a71c8109b64ea8a17085209b2169c2ed086a106413d82d288532dcc77f8f4c84db08fc5298a17126a2cfc11185a90f2a20c455182e9074208bc13640fd959a2ae47668c930c662c9452989d5142e1d9446c81ff02c210a202dcacd164a2c2452989d5142e03f4589876500b621b457791e90c66236425985ef085207fc6b944b396122b348f484b3164a2c4c46c863316e21d9452989d5142e362481144b381be12ac82a4429a4ea37a21e3c7831635016e467805b1642499c0b481fb15de2c2431980fd164a17c421491e9159a035c1e3442982d2037c57743c7a4ce05a40fd8b130eca2bbc58486330bde2bf41d68a5313aa285c70f85f111b236244aa4169a0662dba07ec05b16422c2446783ad159a2c9452989d5142e21ac1e389cf177a02a457e8aef03f60f64824876323d218cc2ac856b0aea17bc5b885f1143207f406f878903ee12cc1a082f10632255202dcb09119e0eb45668b2514a6275450b805b162621ac1e3840515fa2bbc0fd863316e217c406f85ef01fa0cdc1f68e9710a61c0c4aa88df0aba36e207ec86b080a2bbc5848633078e07ec56691e90bde12fc2f880df15fa294c4ea8a1708521d8c3b88b1b15be1c1461a81b3079203f40fb87b100c605c41a0831302d110a6435840515de2c2431983c703f62b348f485ef097e17c406f8b7115fa0eb452989d5142e10a482480630ab232244aa87031fdd322617887b919762c6c1e48ade970b21941898b84885321ac1e3840515fa2b345848a5313aa285c44a84290f6205c40b4886506260d040fb8b1b0e961df43bd8ce682d30f441ea841504ee11c423982ed05e206bc66187a280b72b3459286fb0f661d9452989d5142e0e346568b5502d21bec52989d5142e214c02d85dd0ba62f465e88afc80b70e3465686fb0eca214c25087b316aa07fc103905111c200244a689671ef236ec1f79055036a134c23b863d05da016a0b4c1ff040e0c4c18d8339066a05a47bc8dba82d31bec3d981b508e605a420a813519120f5a6ddc8f511b6127c514495591ca23d449088db093e38a2032c2050ee60e4403287f1054a40f4961406591f223d44aa88ed00ca0fea6c9c881164d35e643b922524360db26b6c16502ce047a696ca7d18762aaa67bc0e50c11336e6418ab88e43111c3904c9f80361c545a14c7d84223efa63dc5bf09c614da637c4bf03f9067e0cf801696871ebc2cb855288a30f3c2298451002103ce07980f1168531ae1608a908cc32a5c5a78b0887d31ff458d426987ee3e1c7ff4235846a2be40038660846b2b6c315839f069617541348053046a2c140e5864519b509a658b83e904d22c121f4c3e90cc109a6034868904d13146223801107d608ac92f495f8f063142336c81b0cd9146634f86a912bd044e27984a31f5e044c28c44b790d612dc44a4c4d8d621ad46394bc983ea2e72458c87311620dca5c9c4df0e99288631f869f1a2204442c547f18f922d522d0c6a10b421b7a042c0730fe202124f8c32d257600424d8c15503e925162678a78908f3a145f2484594c6037457048379e8218223e8c5d50d6a03cc30947bb81ca04ba1d8c69f11020ab431385d50c2631342c58f3510a6196c0c180b7192a0ec4875475991920c242e28e268d6f0454928452d838a232442385c3132504564a2887b022a211435b8007106e37442968dd902fe37e435d87d08d6f364c43d8d2d11321d643dd801102fe21ec3fa8d93022a21142968805106e1adc6e88df90fa1251643d8d93113234b23ddc8071b251d664048d928a5b1f3c3e08b0c822b21ec6c98805106e262c08a850910ee2f243dd8c371136349463d84150fea1d64559852d0b2a1e041178c33073a014467b452d928a327a08acd93100e27c4637887b1b26201441b8115136230dc63d8d9309fa1dfc2e286490a5a2e4c6ed411590f6364c27e877f100a20dc6dd810f009e30dc63d8115144212fc8088c6a98df27c46b68dbb18fa013c4d88d930efe18bc6bc8115144212fc6378c6a98fb31f407688771bba0db41cf8dce9bbb111c6c9898b08a648726b6c9f101da31f443d88771b2620143af883718aa0dca63ecd931ada13c427f84fd1bbe26c4077887b0c5e18542ea87f50c2e001c41b8ddd18f9377e080931d202d)))) (q (q (ReplayFast.packedGroup 6 0x72c1ce86490f1201346d5838918f62f760bd80748e83199c0868a1f0c4e18bc310862b1476286c5198a2f0f120e24754410b81de042a333c07b00f201dc02c805500ae4bac333885b064a289c6418a4f0e8228ec04b92ed0df639042ea8679146d1d063338325144e320c3a0466780ae016403b807900f60154516810d143e199c1ce81a291531a7c3548986870b0e1451d8627070a28ec04e80a10dc622a434f898691530e144544b598c4e28ea457c7651c611d065278f3f0d3a31043548a52870b0e141be8a22870b0e141c98a1a8e7b1e1c5fd4385871a28ac1c2866794963ecc31cc10d143e1dc43b28a2f147e290c28fc5e30ccd0e161ba838d1456043450f807b00f201dc02c805500ae0c24464845d088e31f46c6434d946628bc3b590ce846f0c947fe410d80ee01e402b807b00aa01640868a2c842b037431c8c10821b027c050873d046e28ac1c882150ef2043471d824c821b08dc5158391021a0936527812187e24a6a086c23f021a079c10982bd042a1de4432885b1d161d040518cc1118604845294215821a216c02b807b00b201e402a80771c4a4bb411f8214846f043442d805700f6016403c805500ee3894976823f069a292c11b8215a5d645e45278e4303ce085211bc34d14960434430885b10ca08fc3bc824d0eee28bc1c281e71d16084c3a084db056e07d40768a27100a08dc529851f147a23244254385821a216c71d8c35149e136c0fa8c83144d09361a68a4b0ef20e44086886110ce216c432823f049a1f9c5278c831dee289c0fb89a303ea22bc61a424d869a292c1c8810d10b60934609434d8722043442d886500ae01ec02c807900aa01dc71292ed013e02843b98f9f1c6e30045278e1d0ef6267c0fb8a2f147618f46f1429181360274713410d80ae016403b807900f6015408692eb0eda46ba126c1f71ded04360868a2f0eee0a440fb8e08821b0a440868705069a09345cd838510e621dc5298a231316226c5a78d25082a289c51b814f1b8d0e161a68291021a0934382877b0ec2078c402838514a527965ee8212870b22643598a370bca21a2126c10d03ee292c3bd87050ee6093443b8a23070a3002126c09f01361d8410d824c869b027c050834d0e7b4014525434d8eba0d3439e880514a51cf639e861b0c8622a65ac8a3a8e7b39b42ef8dda869b28cc2e6862109e20a440fb809f01360e441248615043603bc4028a53113610541a683731445043638281f700ae01ec02c807900aa01dc71292ed013e026c42a886b0e7a21bc5278a33072238dc5258ef704921ddc10d8a2f021a1d82148c05700f6016403c805500ee38949768e3f149e38dc5259179147e391c6418a2713162014529889b1132105434e86b3261e28da086cc83144e216427884ff09fa18847b2869d021a22a451b410d8522043498e815091533d9444088a90d3e0fc45298a3b13ca28aa723c05700f6016403c805500ee38949768e3f149e38dc5258c130f6238fc43e8a4e9c6f027c05087731c6d38fe1c8809f014238ec3b18e3f1c86292c7cf87050ef6391c6f1cde31fbd391e1c88e3b0ec63e7c3bd8dee9c7f1d8c4358f9e9c770e4402b807b00b201e402a80771c76292c721886b1c7d390e1c8805700f6016403c805500ee3d4c71fd2eb040a1db477b4e3b87221dcc7cf886b0e0a300271bc7b5106938d635b887c9c63027c0508fce9c5b12fc7ef4e2781ea0472600c09f01421dcc70e81f718021d1a712c7fd14961dcc7d94e218ffa292a70ec7731ded38261c88ef69be715ac3d74def8c5628ba6f4c621146537963b18fb29bc712fc600874c9bbf43141b74ddd8136028428d4dd9913622640c986bb1bb22cfc6edcd25146d376669289fa85eb0d7c17a4347905e10341a34dcf838a200a6ddcb090c662bba6dcc6c508864bc26c9c7eb1d51176e01288e511ea273c49088db10a6176c09f412d825204b432480529b1b32744d0c06304a9210618488c91b2117fe45e880d065a378414a880b00221d1c2ff874c857322f415c444d900a4a3a0edc44d1016076a2ffc8bd038a15d4003884310821ae437b85ff13413476453885299cf298c661c52b15e9273e15590c1139d32ee2ce8d1c824328ec04e80a10d52048263ec78114592d6604e80a11be5279603d807900ee016402a805710aa362c4c58a2c939f1c7c7e94997800e27ea250c4a11dd925964638b588b5301cc03786988abb128c32b8f650aba265c2c18e388a8f18cc69844d7874202621f3cfbf0d020f9a1f0c3911515099619b84aa83f716a435086de830f045c5938d0d1649045e58989e5022e273c08b8b13164e27948cb8b2500b6061c0fd82638ef62c6a0fdc7070f620f820c3cb13030e2c9c3e687cb16122bbc4ea8a530a1207ec8b38467248107ee31980dd0be2459c97141878d3a216c42c8b0915de18cc3838b270f9a1ed43e587b114a627548b38c951236316c66d8c83030e07ec13180110a9e14a43a1854684c711048bb854b214d07ee5778afd03f633143508e290bde127c2a141878d3a110c9788e10822f2c9c4f29197164a1f343e58b131196016c2338b0914a6275456f863d0b62098c25f811710de2bbc2fb91671a121b9406e88e5030e3c3208bcb0915be18f459285b10ee2016c46589e5164e465c13184bf0a3a2c4c3e687cb0f62119c52989d51b26) (q (ReplayFast.packedGroup 6 0x1ae650385e30b263294858841506ea0e844ef824d17d617fc4ff4667940e1e0c11788770ec2331c387866718aa3292333c593006a405c4ef8399049a18bc4ff86179e3a17fe33a89fa870b21ac7a942e587263f42148c0350072185c68886a9132e285a126c033006a18fc74c414b871a21e2090c4df01d904367848211138502a643580a8821718bc77740a18e161c2467b409f8c422a4a04ec459079e0a341e8814500ea15646db814b0e26126c09a88fd101e001c3cb87e3220a1ffc45c88a31386221443485cb16562c0458b8af519ba07ec34f8d1709f2196470b896a81371d8c3a28b2c80f70244049845108c501e60e08e0f02a501de139827504523e9202cc74b095a2e9a010c05500423b8c025405780aa00840198b6880ab0274525805700b201dc03c807b00aa026c975809f25da02846f18a2b0df6042c511810d149e26ac48e8a32821b015c02c807700f201ec02a809b25d6027c63c92ec814302745258a5300ae016403b807900f601544028a2c813f015c02c807700f201ec02a8a2d1c42027602b805900ee01e403d8055013636e4975409b80f601e403b805900aa015c516824d1496026c51787711f65026e04f8385013602742d58a33130e042c511810d143e027c18a829104360e143338a3b06a603bc4c88a2b1bc635940908a53144e293c43588ae813f0934525809f01423092126c3850bfe28ac17287e704990b962ff8a2b0d7228cc4378741021a287c3c3829102160e1404f809d1046294c41382e4904717fc6f242e5917a0b941968805052a208c11e45ff8d7228cc3a0829102161a2442e8a531436202c1728c67100a113c11e81e30bfd286e3a086b91b2628ca42ec7410d7228cc0868a1f0f0e23241848689149e0a4410d810b14460e1442e87b10fee072443f83d9092a10547d8485d9192043450f83090522042c51182551096319c2968b4f144d1ae62f58741021a287c3c382910436042c51183850136027442e8a2b061223245fd86b91e36289c83891db130f409c50d46b98e82043450f85eb10ba28ac464830914a6261c35c899f145e293c31b8cc511020f648ed80dd14352176148821b0216288c1c28d652352378c51384151b1a27c4529482383c61d1a31cc99b1129146e42b871119ed0d364358da0852301ec03c807700b2015402b8a2d0522208c517862b0c72026c050834d003a1d8c28d401d90c600721a6c29110c618e40868a1f00f601e403b805900aa015c2788a370ec2291c9754291904628bc3158667147618e40868a1f013601ec03c807700b20154050805710ba4bac3b5834d1fbe290c28d8291097e13c450d8645147e291e3c08db9149528fe601876110ae1c3c67b485d904628bc3158667147618e40868a1f013602841488a1b146e146c3b88a4314962014529889b1bc6105442e4a37821a287c27889dd1485208e3a0810d143e290c3c1809f00f601e403b805900aa028402b8b591496291c04980911b7228fc51b870525da208c41887b10f6a293c63dc8b910d6028c1e44a3796b2292c6dc8a3f148e043450f8a430f0618e404f80a1101e1c34529876109e230940858a23070a28dc63d8a2a9b731d947d94a37881216ac5278a331f8e1acc6418a371b72289a523ca431bd22d6c5234de996b2292c6f48a2b013e02846b18a3f10621ed44cf8a4e9bd3290c6f78011103237a26f7c81b1bd3378c5294de59bc628aa5acc10d143e290c4028a531bc62d6451546b9901a1d64184880b0022018c35c4de38216288c1c28c7b884646a24f8c8bd101a202c4f84b599256286c3178c7a92570c24495463980f601e403b805900aa015c5168639144e042c5118873169e294a31cc639082a2d6451584451bc524ae1d1892a8c7301ec03c807700b2015402b8a2d0c7221cc6f1c89b14a53776200886110aa376e16a889496b30e148d446398c7236345ac8dee9b1b37a431c4b598c722d6431c810b144636342118a2b10c21a1c83883d10216043450f862f2216264450d4d8d80f601e403b805900aa015c6c6463980f601e403b805900aa015c31c8d8d94a621cc51648af91721a6a454c56b2091217622e8a2a8523042c5118385052118e604e80a10c7228ec45486e28c73042c511842314560e140868a1f00f601e403b805900aa015c31c8a4f115e0f6443f87b1062a0d040fb885d25d61f14391872714961d647ef485d90aa21740868a1f0e8e1d343b187891c5922be0858a23084628ac31c8a4f10c20f441e78d8d1192292c16a8171115d36360858a23084628ac0868a1f18f631f61d18fda98f7042c5118385013602747138a1a915f215442e88af18c228fc523828d00ea15d46f287448c73218442a88c705aa1a6a085c385013e01ec03c807700b2027402a80570c7228ac63d929b08ea0f6c20a8a27064a31f408588771459042e0868a1f013602741b583730742042a63ec10d143e01ec03c807700b2015402b822f1459135e1b584d706e531ee3108a330e8218e4515838502421a2452747419476199e3138f348c731d0431c8f35147518e63a08667070a043450f809b013a31ec50d8639023e034406e8a33172a21bc27286430c1118e63a08667021a287c1ce8a2f00a2290c1178b35220213c452586391bb931ee3a08667021a287c6008a2f14862cd427885451bba210431c8a4a9803) (ReplayFast.packedGroup 6 0x327a115c70b0b49073e35b8b4a81c7189c0718a7e83330e8c17e41958742405c1b7412f9a4a4472071c627165635ac07183a307422a5c09781950cfe2bc42ea8b33021a2bfc18a861b10a601bc0398ac1009a1be437d8b0116061e0c3f187fd205613645f88b43155a1b2c1598b88832b189c27f8ac0825f189c6b580e3074616da071cd6b166601343138b2b0c360adc07189c300ea474427085710a6e1e243c58aff1a1a2c12071c1950c362ccc5958d6b0c4e038c580830300e601343c1895f04e240ac54b821b0c0e0c541be8b53025d038e0ca8d6b1666013430d878b24b208ac07141958c362ccc5958d6b056e01343138ac1071a40b406886070b761eec09881cf0332065459c830505620af41e992111d2a2ab259cc07316711eee6b58b33009a186c59582b7205a181c2dd807301a2189c56087bb060a2ce6815878316010c163c5830504e91eee1c68627165607dc15882bd18d2474433f896d068a0c4c1ea92108b77189c2dbcac11656270c27fcc6923a10ade07481771b5508ae27f85bb0a6906560ca819d0261028643780a0814f01341d080a7002208ac138807509c209ce2b88536844f040459c40a7809a0e842db8075014e13641388227202e1eea138c271056e09ca2dbc4e10b6e14da2c7c58f0b2213b40cd8130989f0e846d54c3980e60c1c1468c9f22dd26c65c389f28ff34bcc3a285371362313c3fc49b18e8a14dc29987df1eb9141638587050a091d4e4fe8752930b025404884ec8d9b001c36983cf24fa26c2095c1c31c1e04aa1b5c7050d9a0daa368c7050da21d1a1b5c7e7118a139c3bc868906d51636531869f14c9065e0cb836c834f01844b34089834e022225cc4e50a6614dc2c684b9187242d23ebc399130a1f5a62ec7b31585315e34889c311164a1a086c7890d262f3c08645058e12405c28243ff90ce22ec2258ba107fe315c4fc4c4d88aa4cc45fc4c29826e0eea612c4df03e917b630489c30bda051a60ec70f1df9302e43b814704660072601c85f028e08a4601445b900a2c62020c45b00812f8e3a68f750e912dce68b8b0696d31c1c061874c96cf17fc7dc4b619516421c53a4b598f0a3c2259fc8950d22266a52ac7150f5d294e04a839d088e302a521c32514860042527c20107ee11aa525c62f14d1291e35b887e9487114c9654a4186fa2a7251fc28d0da528ee5bc8d3f1ab528de8ba8340946722ec2228ddc9463208c4904a2f8d22270c4cd8e9094571ae410b43478bfe085a02ac0d30e4100ce0198055068d176e01980550bb5273e02a89ce944f015462e4547806601542a34a2380aa38ba4aac03300aa2552032c05500660192153c03300aa0a9a50fc03300aa313231ac03300aa18d2079c03300aa03ca1c3c055070d286e02a80331a6110ae01980550855131e02a8033098d285e01980551839161601980550b090f7601983dc8e9f01543a741ad806606b2509c05500663c12507c05500662f8a2bbc03300aa15da503c03300aa408a3d4c0550f5109e602a803304f10f2e019805507950dfe02a803306fd030602a80330181129e02a8033094d0f0601983c0940700cc02a92c493ff00cc72c49fb806639324f9c0551b3127be02a92c293d700cc02a8c2885bf015401982de93cf00cc02a8e4e93c701540198cb2826f00cc02a813693bf00cc81e49978066015487b49878066369a21bc055086d0586019805502c10d8e01983628eab01543aa491780aa3fb247cc0331dfd23de0198ea291eb00cc48b48e580aa00cc78348e380663b5a470c03300aa3b9a46fc05500663baa46dc03300aa3cba45ec03300aa2902457c03300aa3c4a442c033146121e601980551df121760198f68904f00cc470400980660022411c03311bd1d060198b728e4300cc46d46b980662d82333c03300aa2cfa30bc03300aa31ca2ffc0550066238a2c9c03300aa23da041c03300aa020a28cc05511c90e6602a88f880c30154030429180aa23d2124c05516cd085e02a8c9483d300cc52a414b8a322b0208ad33b1d362a0201cc1e903ca00e2085c11510f900e66f98c9e806f087c541403592de13e2019c03306ea0a4408589ef140e0e441be839313c6279c4ef8783009a178c28f822f20260e6410b40338cce0a440a58a13021627bc2c98a07006e00cc01a80390c8617fc4f186170e0a21bc2d584e50ef63cc473687b10e96172c0a381f70c2a078c124862f06e221fc17489df10f20f6439046178bfe1ae44f145ff8296284c08589ef140e320c4f5806910f10a464f98593006a00e431582910c2a27fc2ea85fe86d74a1418389c2849b1fcc4e1414b8c2e27fc34485928217052c1c68a070b26042c0a3824d142e119c01b803306d618ac31789f313be2014507874113c61dcc67647418f0601341d0908886d7042c2e58eee82170e3408589df049a285c333800713f6175450388770b2600d401c86450c2a18ac4f98e6d0d72278c11783a112ae178c1b5410b849a285c00389fb0baa042a126c24d0ccf27fc30bc627052109361268593006a185a126c24d13c60e5c33386b994061db47da46678c5627cc2c98a070b561a2c3d887f71eda283a126c24d13e6164c01c862b05221d02126ca07045e1e0c2f1866709fe13f435c824d13be0e846bc901707331c4464b424d8b2600e41cc824d0c5e1d064ff8ded0bfd))) (q (q (ReplayFast.packedGroup 6 0x1dec3828f8506e21fdc08b90b509ca1f9c25a864721a621bc0d987b110d209642f1898b09fa1eb40a18fbf02ee20143678a39035109661b8877b10de139461a87051f0a277441d825887ff165c2ab43718ef61c1408b90d310de139461a8f8506e21fdc1ff81e503ce2014871806320150ffe3bd87051f010dc63bd8705022e42d4323804f10de13940d98c351f0a3a2c0f38f370ef61c1408b90d309ca3e14437881110d215cc3ae8530822f21bc27281b30ef630d43828f85172a177c4fe85fd07fe045c0cf8ea91e6e15e434b880f06e1045e43786430ef61c142728c35172a217c0d98d970ec2045c323861b09e2177c2e5858d17662a5a2c6c5df0b96184430a80f50b190ffe5ca886f09ca06cc3bd8c3513fa1c147c287e70fee20141b8c8670f623aa403181711cea0f541ff411790be2e5443784e503661dec61a8d9706e227f40a388670e0a3e143d88599022e1f9c2738805263a20e441d883d17be1fe429b8ea900c6013c73a8451073e481455b47f98c86191c73a83ab13260ffe43e8ab6822f219c2cc85fd10be1dec3828b9510de13940d98c351b2e1d8427883710bbe051c7c287b1022e013c3fc86430756111c1b9810701222dcc3ee83ff17c12dce43e8b7315f51fe643784e503661dec382819f1d521fe208bc5fd10de13940d9877b0e0a3e1438c8647033e3aa479b880f1ee2226408b49ed8d0227b22ccc77b0e0a21dc035886f09ca06cc3bd8c35045e365a25ac86f0e1612d2106c20d0efa1662095c0e50255224630d8c871122191c3218b5791fe2a5c54e8b570b572a7c0038cb1153a327c52c85ab117633f4547443d810610f22d5ca9f000e2a5468b8509153a17ac2d58853192e2a64498c0fd126232b264bc86d080a355a2d5c86d153a1be437d8a99153613942d5877b26812d5e0038cb119662a8445b8c9710a61be437d8b57153132ce54b8007152a23fc65889a50763195c29d83b0912322444028a9a9123321c54e8a9f1122327e6308aa091231a2447f8a9715222a6c6848890992f22dc6ab89b3a06626ca448c805153d0ec643e8891076130964378c2517091b8e42e86e2992b21f45504c87901e2a6a050c647014131ce4cc8ba0800b39f481883728003001400081a6876b10840b9847286ab26e457080dd076a2bcc1c9884d10a217442e983551bf60d141fb8c8715f231cc2658c9514261e1c53e4c9583ee26e425f84cb0e920a443d887d90e422bdc0eb87a0990f2b8406e839310a20d140fb8dfb0ba617444dc83b515e63e446398a13097e29f443e87b10e921df457a4c7395c2037431b879f0be531964358c86982f06ec23b4b6587363b12486c383062a0d0c67f8d4516ca0a44056890c97e321544f8458b8d3e162a5cfd129000e398457a4b99901600425c4c30713252e0618a8fdc96a7020c4a64b398f0a139432185c51d5214dc108804e94f321bc7b7450f8a1e4a5250ac53b0cad26be4268ae70bde17c425084cb09c21c0c58a497f8612476a4bbc0dd14d5259605683508387070c0808130921f208c487493d8a8638a20d3c1a709a924ce0da89ea8c3b18747b28c651b9123ee6f08e07133123be057815f027923ae518813c8dab1b5453c47e989a2334a2dacc0d0b691f3e4ef872c8b6b17fc2da47bb8b6601844bf477583c608e23a1cfcd092518260488459259517b63f48cb68bc316b43ba45bb9266199a2dbcb81160916960b7896c89ff27ac23b44e181ae037c515436f904e23ea182c44f05f50ade1c98a688517298c5558393191506666918b00825f456c58d8965226103a6074819881c70e742f1822f219500e630d8b33165635ac31380e315fe139401c812f033d08ae2fe819f90de17b2097c0e9179e16ac580403996562ccc31380e315fe13940cf8b050c36474401c85fd1cda2c0201cc86f0c12218c2ef814710fa31843d88b0300721d32071c627033e2c140718d0d23a1038e31380e30e322c040cf8b05047e0de44078627165619fc0978af0833f188459985090c4e26f4071819f0936186c5958d6b0516028457f85e109b208ac436860901a20ada17ec84f06320c6c3968009215d0ade102876d1a82213c18c831b20a21cb435c856512c2134a115c0e30c4e186c5998b2b1ad60a2c0508aff040a1db44148391137a043c115428b85162caa0cfcb2b033e0a2e1458c6d23a10a2e34989ae833f038c3138d6b16562ccc30d819f0626213c90880a115fe1db4102828b10da1a4c0ac81471b5233da145c0e30c4e2bfc102876d10520e444de8d6b021e2ccc115c50923a2220443e83f907ee0fc43e78399049225344758fa882b31a444e1867f209205643c740a189ca441c43180a0833f038c3138b331656186c115819f16060a2c8e8917915fe13944378b9f220d0a2e436867f15e2175415b860910c6441c14542b789ca0a2e72d8afe833f189c6b58b2b0c36067c4368691138619fc4d5828b15e22b040a385d519ee3e845788bf116862ab41598c1719822c220cfc0e30c4e35ac3108b2b1666186c8e8819f028e0adc57f84e5014225da15bc0ab1052043c28482050eda0e441a2834102ce0fdc1f880e1121e24f44778fa8833f0e4438a910715fe08141a08a1507b22ab45cc8db70e8605c4335819e8457038c3138d6b16562ccc06880e901ca08ac6a08afe85171a444e1867f0516) (ReplayFast.packedGroup 6 0x103e0658abf015e2aac6d0885513e22bf4211834d15e6230c18a838307e626e42e285a919fe17344df888d1436103c7fd8a7c8b5318841f945a5819615ce6348abe87e7032c55f8f9507e5131e065846d871a2afa219c64117b10fce6348afa82230ddc18a847306860ed408880ad0376131c49243d388060552072c0bd01ca38021aac89b15f9039607283aa86170c9422881c98b4a0f5a09fcbdb027e2bf20d3c0cb157e21ac27b8155815e2aaa065caf50dc60c2c57c89b907e62bec43e87cd0f9637e4124889b06160fcc57d8af910fa1ed457b857308da07240aa81a715ea204416d8a950866204c065817f1dc2199a16dc39f064a35e20d3c30b15f21ed457b87c50ae611b43e587cd15e61c1c3768c85034e36dc754886f028e0a3429483d30b2e1dbc41b415586162be41f98afb10fa1ed457b87c515e61c1c2b9846d0f961f340e482db190a069c754868b0d0e21bc146852907a62d0c2cb876f02aa48847608091038a42e44c941a794c626e457088450c7617c42e883550bee459c0d342db86162be41f98afb10fa1ed457b87c515e615cc23681c903963214383849509260b6c1d18db5217216a4294886f0b2e1dbc760446d8882204457a43f387e6072c531868915c2211431d879f0be10fce46381c906162be41f98a7d1a5a1a6c7fc899f10ae2bcc4df8dfd15ee368c294859708810fce46389bf080e0c0c1f941c98f6221f457d830b15f2119c23681c90fc62f3c57b8af3167637f444c889b103e20bc7f28193059614c65a982f488db1ec443e8afb118e26fc62a807086170c2c3fd8afb18da0c2e2368afb06162b443ac85c51192320c555871f0a623aa418383fd10fa212c3c28c390d6d1c7e1858ad10b8a436c32485c10d3a399a298cae114c61e7c63b446d86162b442e288c9137e0c1c38f884a86172bd44c5830b06fa0e441c98a9514fa298c224884086171ff457b830b08da2bec579876b13721a244df8ae1053a18dc2678d891952278a236caf508131ff471a430b861614c21f3c3090e790c2e1858af71192119c36c89b915ea20143bc898b15fa05fc0e28c830e762aac221852d10960c24183887d110229f475487c107b20fe45708249092624940de821514c60e7c54a8dd11bb10c2e38c88c91052119c4dc879708121c1c4018afb038a320c555844311020f641fc83f707ce124c24a8db70ab2210c184830708da01d418587468e3f1dfc57a444188822d12371c0e915f91b6e54a8a631b0a37dc5cb464381160f42074c8731036362c45040a78c8e03a405382278382089a2edc33b10fd168e322804d0f0603a4343827100e915ce6418aaa88db31a41098abf0612232439f899304aa0042210c1ff16a9106e2108666876f1e243838d9a830329f442283a116da2bd20b1c5a5079d02ce45c88751ace19b406240af88ce0eb46418afb015e1054653841715fa2a5443a80b3117222d409fc32d10362bd2059c573075a02bc20c841b01660edc09f40b395e20c5c1ed8573075a119c0578ca715fa105c54a8163071a11dc05986db0dba40620b1c7730c8629f209fc46d05e204fa059c0b315e202bc20b8a95075a119c6538afd0832106c1c6831707b60d0c2b989b908ee058c0c08a7d132a217401c86de830311dc0db8ce681672bc4057841908360e3418b83db0686324c2b989b915e626ec0ff8207027e058c236885d106a1d3c3e3871f120a214c3d982810166176a09fcaf1137200e473b86e2815f0f6c1c68473062e0d0c0b185731ebe11c467f8c9313720ee467d81d7030202bc16387ab027e247c490892f0a32164c10485a31ac515ce57c83ad0ae51d766468ae08d2f20cc41782ab0ac60922321c8290ee22cec57a8ad1022e14ac570836114c50ede55583db071a2bc401c8e111da21a9c2b98af9076e105c54a864308ee06dc36e8a632032401c59d8cc314f9190e5558417152a10641c6831707b62bc41a180d10ae62be4768803908ce0bcc178846d14fa190c0ad929d05162b8437283a10b622b4402686472059190e57c89b910ba1b921dbc38d062e0f6c1a18c93211e33fc2388ef305da0edc0578cfa876f164c49085ff12120c5c4dc80e1027e23840eb83b68ae715cc2338afd194e226a2ccc8231251163643a8d95101601022bccc8315f515ce4028af4800b115443a8325101626642c881a1000914c64cf8afa896b2c6c0038af487ff2bcc0038b1287cf1464513895310fa0fea1a8c0f906a20dc60c98ce886473b842ff84bb042d096618a8dd110a609a48b383510976185448b8ce882ef045c2848aef114e2a8c53880f501ba18ec8ba93151702498c06c86150326185c5db832309f105c61959252828747ac57641178ef61c147c287b102861f743f08117082a203c4f6411782ee0f9c3bd87051f0a0dc40a187e100c61f643ef87dd09ca045c869886f186a1ec41ff88cb02e105de3bd87051f0a050c08b84e50f4e3bf20b8c17110de05dc4f68259113e371c69f43ff901e050a1f3c371022e1c1443788770bc621a20d9c315146d050e272877b0e0a21bc0d98f8502863cda130c3ff1df9096624982610929050e3bd8705022e434c7c287b10fce1fdc031814310c221cc43b825907ce38440b883d1232a21f48e643e78ef61c141b8886f07cd09663bd87051f0a1f9c0a188730fee1ec420a89ec8287)) (q (ReplayFast.packedGroup 6 0x22ac449432795fa023c55f80af03aa2bec57a8af30196201457c886b10e6074e1f9832711a5032e0478abf071a2bd45798afd015e075457d880515f221ac0148a95062a21cc4dc87b10da2203c57b87b90f6e1b340e983f30b96032c4298ae10e02415451546cd901e201457c886b0d991b8e0148a95062a023c55f8031015e2aac1c689b91792172c0a38039063e2b844e586ef20aa0f2a366caf7011e2afc1c68029152a0c540578aab1372206440d801108b2356c24d86cd15c2415414887210db71e7c18f4403900a2be4435870510e6206c14b807300de100c1588819112a1d3400888ab189617ec3668a3a8da3201457c8af30f6221ac0478abf00622bc40578aab0d9e2b843668bc9019602aa367c63316e11b36382808f157e00c4578811709be2b443a290f30efa29f234dc7091725001622a8875000a3652347c75d0d1b22dc4d9459f90d6303a2b9c31b0e4107562b9808f95ea023c57d81d515ee11b457e88050b3d131e357889883ab2bd440784c6811f1a3c3468af500621b3c45d8805101e2be44cc8af70d9a1a6c579808f0f66075459d882e83ab29f457a8029152a0df423382e903aa0c1436d469b8d1e00c43678af5133205fc4028af915e200a454a868d08ce15e4570902f253a1a6a366c0310d1e1b3c57a880f15ee201457c8af100522a54346846713721dcc5c18dfd15e615e4570902f253a490234dcd09138d1a3e57a860f15fa2264346caf500621a74708860f9176206c4398819194517f64628401088a28cc6ca899911fa3b2441e8ff88bf3100445d8a3325de26640d08b7a856b26ac436840122b622ec222889513861a4434982b50d99169645d886b0fba2ef44cd856b09c62da22bcc86b117628ba1aec63d0b620d7487843f396f22aaa065c3f315f615e455f8b4b01962bdc1f98afb10be2164431801b0f621fd43da8af9220e2bd43bc86d08af3032c57b885f07e62bec26385790d3a320c55592ef117e167e6308af88af3119c263803100720fcc57d80cb0b962bdc0e98af1137215e454a802915e915e63098d8305b22e5c07b831513961d044928efa898f11b457e447f81de27e2236c031186e2bc21f9c5cb01962bdc1f98aab08d2003457944698bfa17e42fd819e87e7219c0ac432780622bc408b8cf315a1056634981588197032c57a428b82de005a065c80f00622bc457e81bf15fa032c54a828b15f600c41938aab006230bc578432790da0cac14981690ffa20ac467428b969e2aac6428db681970a2c38a801b064e27e407783f315f6320c555829301950fce01890f90b963dc4309428b806200e20aac1a10c1100a64028af900522bec6308e44805300c443983f315e226e42348155157e112c45d8c73101e20140bf81a1034a2bdc57c89f513f22aac014822f0eae1d6c53e87731bfa3abc579886b1d16028c3d88bcf02b6238a014c03115e222ec2258c73034227d45558317139606940bf89b9081e00a41b9839f14fa216c531828b0ee63abc47187b10f6e22541ec8f5911c905561f9887302aa11fc0578aab064a11b41b9447f88fe0d5c1178a7d0466086c0aa803115e211a41f98985015e2aac3a984c715c2201457c877305e6092c1028af30e0a21ac39b888f0e9913fe4358b9c898f051c3ad85c688ff05541f98873015e2aac192836d08db069437a415588aa0552234c3f300620dd41c88a7d045e11b4207c8bb0c1e069463943f387e62aac2078abf188215e2207c15507e721cc0188af11372206c1928455074e203c40c880500222be40bf803907e627641b9837501de06740808bf90c12298c1ec84850e222afc46881b7110e41244d185590b96036465784fe87e7201457c822f14fa1dcc018832510362064008887308aa203c11992cb033a0db41ba8d5b0eae086c0bf8af715e226e46fe8af307e62afc6208afb0f6a265a1f9c77300622bc48038ced21e6167c021825715a10f4e31b838d06e3415406f847e86ab133c1538d368197443486240318b4a2bec0658af30d1a00c2065c0cb157e0e341f9840f0c4217344dc88d9027f3fc450d403181962afc0578aab0b4a2bec8248031096e22e41aa40318062103c41480cb027e233457d8abf15ea203c7c98af6831f063c1b8413f87e6032c01884150bd622e457e87d3194e0c9409f886b0d1e26fc44486f30dda40ec84d9009097e0344422896d21ae0f2457a413f81962afc01888b915fa109c212842307e6103c26386210b9a26e4579813f11b21f1c0c082491226199c6718b711719069e3b183c0827f032c01888b915fa329c55f8427084a1f4c1f9840f098e105431085cd105226e45798b3b11b2103409f8667212211a41249095106900c60658abf0b4a2bec01883d3137d06062f780df0e4e283a09fc3f30bd640041028181213500c62d28afb07e610542e6813f137e1a6c6f081a7220a00c457988b5056a2bdc4308875079e2d3234dc415081e032c57e87d3194e0c941e78da3096e09dc57b8ba315e5103e2d2840e8ba323dc429831b140e0b5e16b85f2881f2bec2078a9515f2127457e80cb07e62afc4dc85d1084a109c653834d15e617343108ee11fe2185c84d80d70e42132466945d195f2103c54a849d06a916a65f88da0881f0c540658abf07062be41f989b9015e2aac2d28afb069a2bcc2078ad10c6e133c82a82a70bdd) (ReplayFast.packedGroup 6 0x136c79941c3809a19240e181f2800f0dd45978e1505160e4c52e800723d208bc1478c5518650a3e1ba8b2f1c2a0a2c1c98a5d000e47a41178877051e2b1c4c58ac91a4a226c44c8001082a1a7468a8b6d06d2219443380ed0f1a14e49928a290efa2b0a147c37507262974003822f10ee0a3c55283251bbd0a3e11783ad233643141b44007845e001c000852b13b217545618aa5062e214c37d8c83158e359c56541f3809a07ca145ce15165e0dd41c6839315822974562822f186e2b3400380010a5627642ea8ac3154a0c5c407826f9cb62b1a0c6c04d0f06063212fc7ff012907ce2f187832162063417f88dc83db19cc000418d845e178c4af827117fe345205cc6570cba063405c41c99e06196a0b1c6fd0dfe0f2a0a2cf612519041e026858e812b02540834123865a499204ac123000e025422a82e10615048e0838123074e0694196899882470c940038455020e051419489d903da0f44242812303e6058c13b81e5075604040e441ed864a001c22a8107028a0ca409181f302c609dc0f2819d0393457440c80171016456489487a1150a414458641638392058c5fc41c988aa0c94003812304ee005c1ec8a4708b6456443f81ec82c7115443a8325000e0ca426b4145a59605140b14107820e21d4192845506e608bc00b81c8820f005c08381c99c6a2c62083c017100a0d6a00bc455064a21d400b837304de37541e28bf905ba306c21a828b020e08e438290a50e9a12c40664107802e0c9422a887506e609bc6ea83c505ba0a5c039806f05160724083822f175248ea0e4c32508aa21d41b981c904be0c3c431870914762e62145c32508aa21d400b837304de0f146ea82dd052e01cc003806f10de1a62137c3d91102041a0e4c8050471005e22a8325000e005c0e483ce802f005c22a8325000e0b840a241558e122164258874c828b4b2c14b806f12d9005e22a8325000e048c1478016824744340aa401782460cb49328289000e11540a28101002d0516091832d24ca0a24192800708aa0ca443a835d1899048e1928455000e0ca44ec8107028a0e9c09180ef000e00046888b0301de001c4408c6107b20fd45fc880b033a0042091c61b1ad62cac599839f0246045c25c883f11a10516077869d000e000401c8d20820f051422a8325020e09bc1458c7f25950a2e003896d00de05bc6bd83c484df1154192887506e6319c40c8b18820f051422a832510ea001c0aa81eb020e0dca0aac3cf05160f5a083c325000e115419489d9028a0a241708107073e005e1ae81f1002e2fe20a2c455064a21d40038093012205140d2819d061604048148a4307a210d400d832913b211f422d927d0e360eac72a877d04de140c97d85210e91051622a81451ab627e458c414590ea0c9422a836d06e60244049801b02aa182481481450a1a1d7c3ab8b350b76174c60d83cf090a4b5a2ddc0070b7600022e9c7530e9116ee2ea84bf09be2bb433885ee8a1b024c048845b10411236406801088df191c25c446d8e86125a00ac01515b5118e0038000886b0794286427f8b7609fa210c31513fd104e58e8403961e0fce2ea829a87bb0b0452b439589521c821aec17d08250ca60f581c91ba905c638a8170864f0c9464c42f1812602445214261835e109c23941dd8a7e14ec51541d5804a081c0ff820503aa09840ee889f17aa2ae43fe8acd15460f6c67d8b210dce04ec74b842b0b4204da130cb1b23ba2f520eec7190ffa02345ea90430b2907565b08a7682d321b40b441d3891a1ebc231859708a106de1c6906281fb092469c400188da0002065d201194902c6834887c815f02c44b2408f8ee6094a018c84d0dd500a631f81b7072a28041ee86e4800743d4269400195fa023c55f80af1556075457d8af500522a5418a800103a62be401888530006032c210403186522bf2001c08f157e00c457880af155600a454a831503a62be44dc8719167621cc42680cb20421ca4250880f15ee000c388870f01561c8437780fd0c2d000e57b87191676023c55f838d15f2213439484bf00622bc42e589b9062a000c570886d015e2aac43481f50d220984568863d21e216c4266835d01fa1b941da893281971ecc7224003871a415446c80cb1b12000c47b874e83a71ffc34786fb15ed032e1c690550eca23646c48003109a174c5038728800736242a3400195fa2bd443981d515f6023c55f80af15e621ac4028af901960c9c0e98af30fe6270c5798bcf02b61f7457b808f157e0e340188af1015e2aac4028af910d600a454a831515c2000c61f83b503ee077400082f119fe2654878841514fa206c56887370efa36c40fa41dd862a023c55f838d0686035c0188af10c662be402f85af0dbe1b94512803115e218cc0478abf071a26e40ee84350d4e21e2001c03115e22b84319808f157e0fb400085af08dd0006570808f157e2bcc0148a9500622bc44dc821705221b8c497849b00021b6c35c40018c660e3400180d71b1e174c2f982091cf60002193c0cb011e2afc57a8af315fa00c457881d515f60c9c1f9855908062b8436883ed0d9e1b32368c08f157e0e34435870500522a5418a8c3f068607dc06b87470d9a1df44ca8a7c880701cc4e143f3811e2afc0188af1015e2aac1c6880515f2203c201886b209222541f98c4b022e051c56884ff06ba30921f9c86b112a))))) (q (q (q (ReplayFast.packedGroup 6 0x111426684c3067607fc1988c29151908f659780e9153504ce0ed81330a45076e03b91751c262cbc1ba8309047a2a8c45f830503b6124211ed17506ea01dc5978e13047a070462a8bc31542200c71a423da2ea0dd403b8b2f1c260c2464e8a97037e123a03bce1300ee08f454f8781153508f611e822980323e0c03cca9711fe342203bca9b18ea45d459780770452072c0e08a97131601e2114c07718ea45d47098b2f04522a5c29980790a0e199203cc0191f0618f402183d90ed62cbc29185b100f214744cd84cf0d222a4a299c3d90a66148c44580788a672cbc1ec88c5154232d43fe8a4084532cbc11486cd0a0f10544028271913645fa11ec3d918ea01e493c8b2e80ef384c597837500ee0ba41848c750a4600647c1876b0452381454b4229965e31d41ec852324f201e66ce8aa0803345d400c8a9700f230dc8bf417b99062a32099cd0d18e901e68ba80790356006454b858b08c501e6231807901a204cc84d8f7e826700642318e13165e191c0a980ef007223fc690407980322a5c7098375211a373200cc0791c262cbc1ba80190b7e2a6c0268649039604cc3c1827117b901e67098b2f06ea00642dc8649039605ec03c85350a0e08f203cce13009a2cbc32480190b720dd40e5817b002204cc0688a9b0f0608a42998079097e13647bf809f245217ca0bdc04d0a6d00668ba8e13165e0dd400c817a8a6f024476f40198c9201340e5813300322a6c29ac6490396013411484fd00f23b7a0bdc649009a072c0998a9b0f0609c429b89bf0b4605ec2ba86530e150066324804d0a6a14bc0bd86070f12006461847ab9a4a19fa1c8cd250bc903fe1c880fe821b04343d543af90ea0eba3d5c1171632045c58a8b170f6a3402237c789022e013423747a79542025455b47a18e0a21dc87c8b8f1d6a0b823cfc705166a1df48be87448bcf1c14020877d0bcd1e366628676833b06741b9470b8cea19e403a47098a6a166c72b45ed82fa1de460985ed24b91ba646489bf0dd20c1c2ce844709291bc6117800e87cf23241f344e98cea19e44c688c909d11b6e1d4849284271c04109452d918e10044df830709d3212c12a852d0de21cfc00843ab8b8a340a188c78711920c240e28bfb1325084e38184e083cf22e425b89bf057a01cc36d870510e61c9c5f1878d09d1039607680e483c721d445f88650e121c2c639880d04721e7a037c0410e0a118c3a380a303c603b40f384df09ba01bc10941e391761c14439846310d21e840f18cc70c5a2e941d588ab06211e86109814700e601be037869480831c14439877d0e8608bc59a8745103212b45d2804101da1e7e01e83728f1b12c46aa476f88c6056434881471792206426f85531a251d7e5bf81ec8bcf21dc11785e68ebb225434190488eb31c245b5464383ea1de4382830f0e86190a3abc4e720e21d5c221898a8eaf1de439e81f510de304c6fa873d03ea1d4a3a1c70b1ac109fe167827e8e7b21bc38484df0e891c9e382877d25b109de2ac82771d851c7e1eb89a2879f1a1437a427784ee41241e7471b8f721edc10b4715887e0f3c11b926b0922375498d46f58d0601d221ac091086a01ea1c5c0dd0716415467a802d042e1bce39388f70be51bb644a8683133505460d081508dd72b2462e8ac68dcf2ca4543877715b519b645c866c8dc7004c575466d90e619b236dc77b0e0a31ea0e4c57f0baa13e44b78919039203ea0d7c63d0ee230240d785b11a32118c7478d1709ea280a345c8530baa118a050c6db0d161fdc05046db96723aa43f58b588da31d143a6878913f91b3e4b580f70e811b368ba845d1c2516964cf85f90b491b161898d570802376a1d8c5d507611b061c990d9190629ba316c8770e2208cc0354563905e158c4194007800e2b120b1c84d02c5187634f861c822718b408940b990a202e2157c43f055d16a643a85a883e301bc0f844b98e1e12e21fac8bb07e902ce22a80b28d3301bc97a46538ca61a6234ac6530d29155e32988d28aa7194c2ab41578ca6154a0a8c65302ad00060a880008a9b153400046818d020002342c685000119ae335800082930524000414f829e0002334c669000119fe33f80008d071a0c00046a78d8a000233dc6c1000119e633d80008cef19e400046758cee00022f2c6750001153e2a780008a97152c00045df8bca00021ebc5df00010b7643a844517520c941b983d703d60b7411c89f5101e02520b1c84f02c51a6e011895484f30c5c13c4697977227ba347c70517c9030606083428ce7009434b460990b62e12157c39f055d17f60138a0e8b7716dc69545a9864a3132042c86b0109163e1ce8c508a430e3446c451b873e32e206dc63b01b507c60be81f0834703b40d1450d94964a32281ca4b23950c3e3c3830e89ef173c50a44338eee2d921cdc39b0865138601184e0832b03b40ca44b990c6146a242c7771fc501ee5b1807a81e72f4c079438f90d60e3a241c025142511f6463848288a3009c50340eb965603aa202c02713f50fd64368b3e87a316a42fe42db888e0b6a059c5a90165038e3c180e2878b22fc5d043a7804a273a00ec85f00390e2619284508577018c15d43698ef634d21aec86d16dd0d6e43584048657231c4a543298f120e2212bc77b04ad0c2e039921885ff21ac69442e190de1a6a0acc32b02b10a3e43584f683e7) (q (ReplayFast.packedGroup 6 0x756231908b10e6182c07785d50c2214247f880ab03aa09fc13740ab88c60c944d1845513f21c3c96580ab026a275c32f427f8a42118c0da85d51fe2422c439860b03aa214c72d86fd14122a740fa86ef079615641fe41d586260c5485285ab153a224486384b8806b1a240ae80cb03621a3423180390baa184458b868d161e3fc4284886d1036203c4e68463163a1bec4298313062a0c6c8528a9f13ae1c4422a865f026a4b2a004cb010072118c2ea85090d1a203c57f8ff10c222c143b289bd1606444c6658e5b17e6103418d80090069032e34481b102ba1a34231886d0b6e1a7c5808aff103607541898315214a2dd447f87110e1e0de422a80cb2595075623185d503a906c6344815d0d1a06c455d814b9582052c6848ac883631a240ae868d10da06c413f85a913822b540d78b0e8b5321b4344815d0d1a06c413f85a9138a2c5c0d78ad68b5321b4344815d0d1a06c413f8463103616a419283271346115438885db259516a6344815d10da1a3414589e1036209fc599868d08c617547f885a9036b06d42c545a9901e118c2ea8c430b5206bc32aca9105362b622d4c5d518862b6c58e8a9f1ea23a3c40f83150dde0f2a13fcb3308c62bfc5828d2101de2c04439827f152e0c94193845506e608bc1bc427f88c617542d441b182ba118c34f8689160205743448aff0d1a118c2ea8ff10d621ad42db8521075a06c413f880f17462c0a0d8c15d10e61a2457f868d0b6e0a2c43681b10caa0c9c4d183790e221c3c3ad81948cab118c2ea88ff0b530c540eace5b1c4506c623186b10d6a26f45328bbf036223fc2d4875b134505760ae87ab1626040c8f48ab9159a1a24649805b161244740ea867e8ab7195467d415d82ba1424344855b07ae3dc43e6805b1612196c1f48b208f9b156c3448f711131129630b84a5176e13e22adc6890f562c4c02d882916122b340ae850910da00e433f869f0cb62c842ad83271635156e34f8d170baa27542848aa3062a06dc2c5905b036a15fc07e855b0cad196e68b85d516261bec7f88853063627544eb865682d305a44e1888b0cb60a3409a83d4894b129432b46af8d5e2b020aec7cd02ba1eac1f4415d93860a7433f868916661eac4ea8b2116262c2437d869f0baa398418c831b180e195c370815d03b91f4e0a788028f9b1a243d5805a8f5b2c4c0819043164106361d0818c8e631c144d1438d9a4a2c6a003c38d000d1c4e5898b2107e62a8a369c27f17451b3657f8aad152e1aac58146af9612107455642038f7e080a356cb25083a2ad2332cf2315be13d43588dea8c272c3c55a8b1d14922a7a303d18b1569154e53685b719f900a65628b1716022ac4541802914d10ff61fe85970aa5179e5f7805a8bc3214432e45db826a301a2d1cb0905822a8a101c2030e5515f646a8aac872f2b341cb8a8a8a6b1bec29a45378206398229ace41157114ce8038a8a8a533e4c58d8b271ac620b48038b130f622a2c435833086a72c9456f862b0ee22c6c590838d075a1754294853106a614f435884f50b4e1622298c19319c914a620a8705164a0b1481082ed083e0b443d88aa30bce0c944d18a8b049607dc83281550aae033496543538baa18ac1c689d50c2e199c2ff843d126e0c5418f8e970e8203dc1a986130c2a088c4ca852907de03541a145298e36178448b41b187b2412423884730ab206c44f545239a4619fa283c86d0e4e270a20dc41f083513661c6908f12191246231848f8b9e17ba246c5cf1f2d10e656186eb0e510ff626c8c1c876f152c3d74363876e04321aec35d179a0cea1aec8650e260cf600083d486770a3429484410cd61b4a198c7051a5d0afe6e8889906c6226a13ac30307fa0a342be427183960954220870b07fa0faa12ac54f0d321c2a11ec14f035100661be801880f3072c3248078841b3e446e8824903e73b846c0866683b701343c59039057e09d20a9c5db0e6102f619e8eda80f301346d58153041a02f427e81f280ef21644ae85de80332cbc709917500ee006454f83090f0e01e455188bf060a04cc3d887e7192904ce45f830904aa123203ccc3700f22a84709807700322a7c597830922ea0dd454b8c9d07ce076a03cce1300ee006454f8b2f061245d423383751e7a21ac3f386ed1a462a5c93c8c9c803300647c1807922ea2cbc0e5807706ea04cc551899f154223046418a8d088a08a664284928267226c03b8b2f0266267c114413380323e0c3b889a51c2608fc5978467154204cc54b85b1190637e47c48d09032608f421c895910fa1f2c1244133882a45d45978375039604cc138849311824752138cc851541076e838817a83570ff47544133832645d459781cb154210544d2846706ea320c7c48a8d02662a8c21c88c112b237e424982490ab241c2099c897154245d459781cb082a0dd40998c85091d04ce5978e1306060904385407780323e0c8ba8b2f06ea31d43b5807703b6148c0d581cb02661054249848f118e0ba44b48aa0826704cc13841ab83b6148c099917f00ee00647c18c751c2608fc5978375152e0cc420a81aa866304cc8bf88ff113906ae2d8876b08ce08f460481ab091e0ba4419423d8d5e1ab441991c506be14c2099c1db0a4601dc00c8f8318ea1dac4d28b2f06ea118c0998aa1117608f454b8d5d15260d741fa8a41057632b4668881f082a) (ReplayFast.packedGroup 6 0x4c572814d8df62d5410381ff0219005656d8aeb0c6e2c7458786fb00290396072886b0db2000c8d3814b13aa2b348f48b21114e2bbc5928b1b15be0f4c3b8814d0cee0d4c6a881511546056435a8ce91f8e060c2788475166a4b220acc9eb08ea11c41f68249124a31dc0dd4151862a352c18f8e9719fe0f2a0a6cadf09ea169c28b84bf0a51052e692867681cb0eb400193170296053200ac0e510a6005466783391da9052e003814b109e1bec5e58ac715b22ba41e98354829b278498b89c115862c3456a8b0f15ca3d3c1278ee1239e0f4c11083468297039400a814d0dc503964f0872b040e07fc072810d15b2317c574410d9132226c7f281930da5039614c8aea81372b0c5898c27153101ee40c8456807b34cc1c240298efa0cc46018f7c8007000c014803d022e2b1201ec029158a00a455d86890052000c03d814b0e0a22dc3f381b28053000c04d803d09ca045c01481fd03ee26da014c0030d120a2c03d809b007a0394086811709ca3064558831707b60d0c068819f0c8e00a2072c2ff0fce270c15e8b58807b026c03d8689051605440ac803d1832002456b403d81ca00f20acc151007a01ec3ff880f0361054601e868916020396407807a813b165c0ab403d80f61a2404e8b01007a20a40d78ad6807b1a2403d809b013a2c04231800310da056443a81b105fe1f9c2c689c30d26315c15e82e102a21674276878708d203b45c780e5007a033a0d8c1af15b5056603d86890516026c01c8c19013a2c0423180030bd6355c0ac82ff07b22b5c34f81b515363a3c5588bc11219027604d807b0d120a2c2f5809d0362051c01c80ab1aae08ac11841b183620274001809b00f61a24145824d0e0a171c1898039183208ac87c84df0c120f6c0048aa6849b06c4126809c82b3273455a8b1d15b6181c54f83db0c7a056426c855b1d1d0936001870500f6171c189809b0d120a2c43685eb0462010487c87a109be0bfc6c38608846300e460c8463100a181c54f8ab5163a17540ac422b9832118c2f58009154e2b6454885d5082e0562004c00908c50276001870500f61a240d8809d160a22dc0d9c4e70ef22d1a04ec09b0d122ab490880030e0a0a2c38c886d192607dc04e82e10e9a17ec87c41b1849a000a04ecaad07b61b2c39a83cc813701ec344828b000621b41ad823109ca045c0d887dd0e0e205c0fe856f0da2228c66688ab03ee1dd413f809b10ce08ac04e864711220f640d9409b8d1a045c3ee87070ade1394436809b03fa07dc368835b1146333445588170eea09fc580879708c61c6443d859f13860c4c612829d17960d141f780d114f2191c448855307ba401c66b85af0fad09fe192910d06e506c60d8800300f61a34118810d022e14241d684630d120a2c58b8a8305e61dcc313869f1a2206d42c58c070dbe33f471e85af12361a5a0d8c0030462045c0d8423180060d6c03d8463050208c43ee880f11560a0c2e5814705262954919869f0a7204d432f423184622b5c03d823105021a340d7c4630d3e27140d78b16846301ec001827f0462000a140c07b0d12000c1408b0085070d6c346886d05061e4c4518be885071c1c3ee846310da270c348828d0d3248845e684df02ad0a06118880f04ff21b43b7423191120d6a03dc07b0d122b342918ac080f719fc03d838c83df0c642b941b18d122c0203dc689000606c41c281f700f619fc6498ab91a462ab203dc0030ef21f9c39e838509ce41240fa89c3056201ec4c541b18d12000c02d88cf06b606c420e85e70af906c62918aac82bb04e4953403588323f12001c035161600d456280350d120a2c001815d08c607bc3cb87ff138a2c04118831707b607540db83430dfe06c458b4231800600d455841efa2522ac40eac3170d1500d60ae880f006906c60d880ad211506c637e8765104e25041408ebd026d05661ed83b509b20c7c74b85a106860ddc056842a806b000c344828b02ba118c2f5803902b206c401a801b0e2243e42e581d50157006c07684631a2203bc11880aa836300e460c8ac315fe2abc586869f036a175418b8c9307b639044e5834303b23c5435c890919de038201ac14702ba20140ac8689051600e4001815d08c617540ea8035154a0034563403588c6345c278869f0baa06c460c886d0bd606bc01a893115660c5c5088853150a28243c18b5083ab484472e41b1956a003458e415982ba1a2414580030072306423185eb1aae20140ac8ac315fe2abc1418b0f161a2a641ed8d110baa3d7c61e82d3063e272c07b836e82b300e460c85d510a61b3472d86fd0d3e34445598ac7153a336407b8f4907b61082001c00302b2051a0b4cb0b15360c5472d8b14819700e45ab83151cb64722055c233116100d64988ad880131a7c0d7400381562c2c0ae80ab0d1200e44e280350362032c004846321161754308850900060754192816883ab118c2ea850903aa214c54d80f718890756231831302d1000e0ae84630baa3fc43468b2d138a422c07785eb2252214c189831506362a6c43a8455075e0dcc0f7871709361ae44b080030e5210e40da874e815700d434480390516057423185d5019618440d88009211603bc284868d075a21b4439881b101e182c0ea8ac3161a06d413f8325015628247f7427f8baa2a6498586ef01ee09be18f8e9713ae1c8432f891f0279))) (q (q (ReplayFast.packedGroup 6 0x4e051802b00b6000c92d801500b6004c61b8cca802b41ac02d401380b60eb400989e11a4e0052009cc37002500562e68039024e278498680151c3e4a7431886a9094d028e015805b0006370a01ec853240e1cba015c02b007a028c31082b0814700ac01e82d3014508c618b83db1fb2324a051c0a3056219dc2e78b0b1fe21fa411842d380561ff401e40a38fb6230c05142b1800602763fe8ae6807b052c58d814b005602741a68ab9007a2b3204ec14b013a2c6a14cc31b08a20b5a04ec02b013a052c0018aef0c4202345458e0316262c8433b8293840a173c37d8e5b06320c6c40f872d04c61142141c2630fd20a0640f821684c7173c82c4231937e1e342f7829d09921382112cc8f1549082e29f85e0814721ac1a68707177a35c44df867705660af45e687af095e055a04ec09d163648f404ec02b0ffa028c58d802b013a0d3427540a3805602743f3886b11861de438280a312e10276001809d0191063e57486fb15c9027633b8003013a226c211824081932bbc5898aa30cde2c8204ecabd158e2b0c3378a8e80b331dc538402b800e00ac02c814b0192063c58d809d0ced063e0a58b1b029603240018aef031e01645908ab9164a2b344ea834b0a12040c64689cb07b61c0c7e18343255a00d406b818d0d721d0454588e9126a1dcc17980491c550326001814b031e00ac02c867716362bbc31088a710d61dec38287310aae03244808e8a81932cd46be80c883a742543dd409d8e0e1f74435877b07924a5427184db013a030a064c731166a32942ab84fd0191063e00c802b00b2063c0e98225159a2a8c1318ab904164a52112c4eb03a7063c0e98b1b031e074c562867700b2142400182310449074e01587070fba21ac02c877b07924a5427184db2092143c0fa89fd03a508c62e786b31f8e3b8412791cf094908966248676831f063c0a58acc831f1b64001818f113e13ac4ea8b2115de2c944538aa31572188418e89cb063e424c65e8d65070203dc39087410d72249c49a871b044a3db4111418f8006052c57786211546229c5928b2113aa0eb402c85090cee352c18f8315123a415474b8151027f04fc29e86b101b2197c07b88ea827f107c09f841a82a30c5482a831f1a9618846a2815119fe03dc3db853b09ee42543d186b110f20b1c418413f8c2e1d045db80f71ec61852015c14b23d2063c0a5800316262c943b28aef0c42229c5668059027e01fc20687c90f8e08c41269007151600ac58d424d8afe16047e3402b964a2b344ea818d005629c2118cab90c422b344ea889f1546424c18e8163191904fe09f814b1626063c55c8003164a2bbc5668059046205fc5ad8b1a84631d9431089d50a121b64766819f833e1f1c1e0422b820632320c7c14b00062c4c453813f04562a8c58d8003164a1d945778621159a275402c85090db219dc0c787e90462067c2bd86b101b23f1c077857f1026401c0088a8b08a63292118c17f16b508ae001814b1626229c1d68003164a1d945778621159a275402c85090db219dc6a587e9031e067c358840d01b23f1c3a780f70b06246c09e8658831f000c94e8aee8307063c0c1847480d71c3443b8783045e178c035422585da4b1c84b927083bf077c11141598ac60562104c56519a5060616f8342827f060402c86d9000604fc5908b13114e14d209fc20913122cb4118813f0449082611585090502093456386eb0411093612688d515650936140850904990a0658e9145074909363d9820884631d94115d0ff1585082644c8cad105a16042b085b312f628a46928c5b21d100ae3e387c90c7600ac1c541e18dfa1382086cd890219060602c86d90006004c0c08b21164a1ecc589418180061b6402c8013000e1b8c3758509027e06043108b0d0f721edc1278ee1239e4bac33385ff2122415406f892d12f60d2418c85b3200e08220c0cc2b0b9a18843d987c90f8e060477091cf049e4bb209fcc2b0b9a188458e8b0f01371efc09f404b8e460d22009c3ad0a12012c58d8b171616004c562404b875a012c4ea8acd16422bbc5928b13114e47a437d86210eca455c5aa840d040e07fc8108e5b0992188418d81ef08a2185c0c79092809708940258abd158e2b0c2e68e5b140a1d9418c82070219012e112850900262b9431080071dc2093c04d889b239e185c20a88ed009605b48af404b8a1208fc0c68a67194a012c06e8f4280271d9400986210b9a20bc416824f05da42540f0401380262ba2112cac9139a2c745758b0f223e1bec11f8007123a323454f831b031a29b480880dd099217f411281ef066a05844a482f683c310345b3408f90a6481c5d8405983c2052c59280591636000c4538aef15be34dc3ee886b159a12fc0fe833103ee0e5c54582f3011e14542994221870635920f0c14b000600fc5778adf0c6e229c2f741b3829201d20d8cda3137d067e1e089eb0f9205663dd883281cb1af46a1405981ca01645908595113501660a58adf01ca05640cf800315de1dc431b8ab9159a21ac4538b1b04423d3c0d8834b00b20e5c54582f3200e169c7af818f0832185c49b8e2b0a2a17ba02cc705166a1df4699805883632ae456689d5113e2a8c1c1831d063e0d4484981af93960f2a0c1c6b5030633a20cfcac90d5a226c592415981ca000c0ac931707be226c6b48c9b0915056600181e08027) (ReplayFast.packedGroup 6 0x4c33684151172001414784b707b20324231880f1ade355c36c800710d6225c00181e7179e056c453800d10a62ed4043834106860ee41dd81d901ae0a8409c802b151e2b1c74b821308561ac427b402b877604e41dc847308e206ec1638923120a1ae474b8230801b26d455e8a9315d62ba474b831f00550016006800316560af456282bd16160b4c006828b057a02cc009846302c2004c23185cf0ffe34ec00283c282c3098c2e78b2d05ae426c3ca8b710bde058464982e105ee06dc13f42f78b9e17bc26487e904c62ed40f78025123e25d4350893c85c3098c5da802685af173c16b8b0485a7000c57382bd81660d2c006801308c6000c45282bd05a62b0c1158afe85a70af4001801301660034402828b101e0b4a16bc52104ff098c13f8ff10532214a169c8a505a62b1c5648651266a063467042d388c60d2c16987650456098c5da802716050b4e1a5846304562c1215ec003002602cc452800d15ca000c00982bd100a2baa15ec80f05032b8c43a8ae90df6396c7208cd106262aa49308455045e206c26b80ab259502ce0068013000602cc59587ff0516118c621880f16162b9c56285cf05010ace0fd85ef0d3e345c66e8bf3167a38e2140cff104fe214c18a8a97153e14842a3427f909e1fa40db8ff10dfa04462708031068902ce0098003112e0444059800d0303000c59540b38006004c231800d112e229c0598181100a213c1458c4304c6098437d8e5d0fd22c7454e8ac705b214840b142618c3a2bfa0c0c0030026225c453846310a60c54547822b152d02ce5748a9305362b92006c013001a359c0598d6f062e03248948897000634720b4c003090100360068013000e118c44b800302d21ffc0c08d57138a229c58b885316161bfc37e8ac515362ac41ed8417005700ac6b241819172150440b832d199a11646f04169801a004c44b80030223229c0b4407b90a60c5454d400d801a004c03d8d570c42000c009880f112e229c130400d802609fc407807b1ade19b420a880508c6173c0888ac7001a2b0a088c4630b9e001c08889c1161a2a640a88b0e82230f6c2318d5702224b74248818108d504461ed85cf1aae1b6430987651cb6310c1a18a9d01be1484088427f802601ec6ab88970006229c0018013101e098203dc07b0cd909865748e5b15c90976562822b8f2a07262f785f10d3e345c8458dc914422fcc28581c88277000c7b68abc8193255c336402b863a00d450683bb02760dba012cb7104fd004e0158003165600ac115825d002600943ed800304c22bbc2e785ef097e032443587070e8a07f43c389fd232628645e688a9071103265778b090b9e17bc84d80d7159a1e544ea8b1305be324c064827f8b9e17bc2648ff1146202da130c8990d66097612e8013004a1ff4562425d802600941f48013004a08ac122825d083a1ff4558425d97de08ac0158013004a15f4122c7d30d060c9482483d5051a1a1403a422b848a08ac58d4245a47a08ae01287fd002508963428683237d00960158003165608940128b1a83cb173c32b80b70a7e07bc48f402583ca000c112802515dd08960f28d23044902de2e780b6844b08940158b00844b0794012802b00062b8c69181e4804b173c009822b004907960158003165607941128245004a00ac12e91e483cb0984012801303ca2c6c009802504c20794015913083cb21ac0f2838484c3091400980250fce21ac13f8261163509fe1128245004a00ac91c825d80262134115c7e710d624044b84225844a091412e8b1b00260094435838503ca08aa112c25d048a00940159131002621ac015838503ee07941128899192647da0f2c7050ef221dc4d185df04660794663898b1afa09fa12ec24504ba0a0458d42b190ca36bc0fa4281802600943f3886b04c30a7c4b8425d848a30dc015891d152d09161228003004a2b9c0018abd15de00ac571886b00260e143bc870503ee324c55489a30b96177c66386a9177509160018aef157a00ac5718c231525080e67a80dd1921032634f8b08804f009c40f86fb1b1223dc429831b08a217cc19c9116804b00940648b1a833f1bec10140c9804a2c8456680130056000c064808d072e02345458e0315de2c243198b130df6229c42983711fe20c6c40f820508a2445a064c003004a032205bc5f111de3f8202dcc1f191a02dc07d4025804a2262013cca905010096354802b160600ac35e86bb00062bfc37d8ae3158226f4646889b084a185c0f784c92075004e009802b119e016c0018025177a05f40138ac11a46028c552840b254a0af421440278056233c009802501521d8c001828b0fba2ef40be83d90e0e067c02d8b0104c2348c46a80a309162ad42b389a908160dc414e82b3057a2f342148825127e0b1442e9018804b067c56280030056016c0cf828b16022714573863304ba09145854023804e008c0128e8c833f067c0158c3700b50976015924700b5067e009802b119e016c0cf8bbd01521df451e8aad0d9241220cfc02b00b62c140018ae31582004c57f889b0d5e226c20a8423152e0c946d184270eca26f401c8d2504ba3b840cf815b0de900561588cac802700ac009801485633f5c5144015802a47f402d42458eca14848e7824517ea362433388e111f24162093c10d1605004e015805b1a4a00ac4678013014721ac3ae8685179d)) (q (ReplayFast.packedGroup 6 0x97458b4087810e032492d4087810e049c08780c9049a0eb4001801906f2086c09f814b03bd08c61708a9c84371d9400c8023075a17ac10d867f00323c8c6fe8231153909363b2808700060eb40648019049a19fc0828253021a2a72129c0c9075a0534001824d0cfe04140a5c6330eca008c5fa8dd11b9617fc0a58666849b348c0a6c7651606332c0a64087810e0934342825d161509360648d2315fd021e00c8087024e032412682531a461a1412e8a9a84a703240938087049a0eb40878d230cfe1d940118bf51ba2372c12985ff0cce18cc0a5c94f029509763f180030e1a2044341833b00e9052e18a8d8911f24164429814b11e9094e3b28023046229ea126c765075a043c001846710f62a5c4de8a7f062a08141188c0d105a1f1c3d442319ba21d94001846710f60c546c082051a8217fc2358167129e0fec152874f00be094c41a8eb90a2a1a5a043c0c9040e021c6918a96810f081c69180c91ba20c546c080391dc2199c10389bd010d08ae88c8d1e8443173c826421b94fe2a1444c8a29195a1ecc5fa86a319e611e20efd245153906de5fe8a6a824f226406481270f561aa457f8a9715c629945fe8a7e824f03240db81df0f56032400c8003075a041461b8126821b1ecc40f810c824f2bfc5828b0319961d9440f812683bf03240ef87ab0192000c08282070c46173c691801915fe2a5c5328b8b062a418467a42078006100434286830fc601d4146830323da0d720f3c623116647020dbc899036e23fc61791f683cb03240efc89911fe2d3c8fb41dd8baa14320ebca9f0b6e454a0dbc661155904fe09f8ae48363000c04b885b088206c2064c003133e032203cc3a300f106d618e85cf13960c7c1318d4b036a06dc358853d14a106de35c871b0e4210ac30b83e304f607743d141b581ee3eb20d3c2d10865060618b86b31c82272c1318eaf09ee1c0c5288249026e14f43ce88db077d05a661d81df1e3505562678ed5070e035c4ef415199a232b4514889b11322e8c72d81d7059e0a841d985848297000c233887b01ae363c1a182a907f504fe57481050c5103c62248b5a819b1bec7208dfd157201a454540c98d1219dc4df85d5053a052c5778b13213640ec06f80d71fe21142012cd4b04c61fa418a88531b121bf40b1820706820d146c783e30e42009448f89750d6224f2055cee1062a03943b28c8d1ba2362437e8617176e1c847b180f71d75021e2ea885311ea01b607b8f1c808301141cd811b037a03c42cc4013961e2c7455a86fb1cc500264cf8002800b410c58e4003800606040044003800a004c02082ff02fa1f9c45b800910d6000c6d08d590756469a020c00900062cac00980410012000c0648480808300240018b2b008201b40b4800880db001400988b9096e21ac001806303cd010600480031656001400988b9051d00ae2e785f10bde2dc401584c50d3500ae2e78b710be21c840ee891f1c51003605b8b7114610026009802b08c6003400485cf00820d2c12e4041802600ac0028463001a1c64004813f153500ae0048ac500122c04009804110ea0d2c6b3800d0026118c2e788b9000a0a3c6b78317096e0f64004800706c2214c1318bb506820d0c0ae81d901ae00ac20a88b50d3a2c5438087411ca233a2020c0091602003400984630b9e001445c84b707b20a3c6ab800706c2214c1318341068607640fb80d7008201b448081fc80db004c0038c43000a22e425b83d908c60a3c6ab8d6f0cfa00aa020c005002622e425b83d9051e355c003834103b2310c23180090f2e35bc54d841700550036004800315cd0026002886b00261c14004808705fd00260068013000a1c6423180090b9e06d405580130696118c00485cf045605440068b0300260014003800d001202ac582806d08c61c14435879702aa0104066406d88c601b40c18a6505e60b320aac24d0d6214f42c4900709e22cd453f40cd8b9e214c38189cb176a098c066805f0f6e42545b88fcb10f103364f580cd1b1e035c0fb85f3097e1d343a587b1034d03363a086b912fa1c6c441404180260014435846300060c4c90884ff08aa206c2ab873725960104066875302a902ae0098463001a00242e780050e3202ac0dacac105662b220b0c6a502e61b82055c01308c600245da82630b9e001438c80ab21361e5406b85ef02a2058454f8a9d03f606d474b88530e061d0435c86670e360bb487888310b5e10120dac01308c6001c0fd85cf0bde426c06b8795176a098c44b8313109e355c18b831904ca07940da82ed08ee11c436e8415106209dc3dc869a836b238421e8e4882c31c6409f4151901e004a09fc3150277173c30e88528157004c0068a970156388a09cc40d078102ce10487d707da37fa055c01308c600246a5800d160a004c2318009000e01be2e7831f062a3a5c4298bb504c601bc3b88151082e04fa037c3151d2e2ed413185cf16e21ae409c871b081900260018013001a0014382886b08c626d45718abd15d602cc452869f001202ac3088acf09e21dec59a8e8b14f601bc3d8813a8167000c0598a9282731c8435c86170e364082059c013062a000c5758abd001a2b8c4da80050e0a21cc2318897114e1a7c0da80090dde422c3088acf01ee13c43bd8761101e086c574822104dd0036002870510d6004c45c84b7001a021e3f385ec801b) (ReplayFast.packedGroup 6 0x2c94589876513aa000c2f5802d1642455c40f8cd1163607fc0668851006100b600a80c91612009c0f291930cfe000c84580ef163603c43784027802a2c945898765019227545518019005a2c840328aef1b764a7401340659626077c59040318cfe18fc3b28e971d7a396c2ee89870d720a444b0905d0b62134a016c015164a2c4c3b280c915460c5400c89d510f600c4087813f15de36ec0168a8b1cea08146a087690682363c6b980df024d00b60648015162600c409f8dbb15de01940878b250eca2a8c18a80191612275400184670746081c55c8ecd029a2b7c02688a7030a387c58d8783045a055441787c90e9e2044511802d002235d406881c10bfe37340778fdc82ab08fc1748b8720720a744f9402d97ae00b4379414d8eca0a9c4298e1f02a904fe032867e82631ec46794065821e005459280c915460c5400c8b0913aa21ec0988a8b1cea08146a0834102ce04fc5778dbb1aba1fa46c78064827f032400a8aa3062a04c45458d41003208141a08167021e2c244ea85eb00721a7c2ea8f1510a63fc407086fd121d04c63cb8015164a1d940648aa3003227540988aef1b76173c012413180060e8c00a80c916122c9401c869f211603bc0758647009a420c09840eb8d3e39ca018c01516262a8c538804300622a2c5fe8bd08063010c0648015161229c431f8b2516261d945518315003227541038ab91916011c577923f01ba33d41f1802d006203ac39484c909a2229c0c283ca81d7037466f405d95de2c4c4ea803f15be0a9c7cb40478cfe010e00a8a710192168a00ac0c9248e30dc02e80c90006010c00a80470a3e2c0202ec0430f56349400a80c90312094a023c0c915a6017458187710f562b8c7a786251132226c0c989bd008634940018b71008e2ab490888ad01d6214c4e580df0e0609e202ec0c90086005443580030fba04fc1108b0080871eac0ad810f0192000c2338043160a2bac54f86331b9637440a685090b6e386436f86e10b6a0174442414d80861eac5758a9f01922c143198dcb1a4a37441e78e190bfe0a7456d85b7153e0c544e68a1d0dc2085c06f81652295010e61b814d0086349400a886b01922a5c58182531602226c0518705082a0f3c0eb877b0562382c3a9874683af03248778a7f17060c543d58ae315a63d3c45680eb063e272c270414d986e34940ad80150006030c0a640a39112028a0a6c0c9152e0c540218b03137a08fc00c8d25002a21ac56987711e9e226c0a683cf0e4e2c02021cd25002a032412e81d7002a349412e87dd0f56056c43580c9008639d48a082530ace09348d683c9097e46e2126c24d04bb1f7400183cf0d06079a021c0030746010c061c329079d010e103800310d61f7437687070c4a0e3c3be8ad7160216c402180c3079e084418191ed050e4032021c7630086099c637851c84a72914556413f819239d409f8aac8313062400189f5064a052c0a783cf0cd619a414282890022000427d8758831321ac00189f5064a052c0a489fd179e31945f186690e66268c3c940c38006266c2038487076e152c0c480c304d5088628f88110f3d019e06e806706f5086e53682c1153d056e61b80c90f56056a0f3c7070676153c34c406783ee019c0fe41bf8c4629944d38ae282b729946718ae2825f1f740018507025d053600184670f622f3c417815b059637044f94015802a0324923414b800610fc4154015986e0052043c06923f5005600a808701922bfc5818ccb0df6414453f814b155a48444de8cd11cb607fc2eb85d90e823b8446d889a8297000c023c0691601005604380150192011c0a58aaf1cea2bfc58581bf0435052e064804715fe05340434047802a021c0648003029608840f38e751656011c087834b1d6210c45fa8ae70d523b942bb4047847e1d941cf810f00d600e4758843117ea17fc474804704a60974602920e84bb227420a8f670de1094e7728ace849b3b9455342218192021c00a814b00062fbc20a81e71cea04bc10dc003045e1bc461990c483cf03240a5808723f60536691810c8297005404380c9000604fc5568e750f560e7c5808ae300d622b466a8ad2827f349408640158192005492d410d800610fc4fa83251b4609da00ac0c90f56000c0f3814b002a39d4137813f0eca03fc0868977150a12ac6a0401581921eac0f3814b010e348c1108bf51136053486c88db127600541c98a6a829b03243d5862303ce000c043814b029a348c110821b15610886001839d080210fc4fa8baf02920fac37a414d847e188c3b2834b08ce01a45fa814d1d6210c433385ff1276086c1268393133a29ac141801484371d942188bf51d62199c49d802304423b3410d802714d508865748d230029053686c8ab3021a42da0a5c6230eca26f45818a6515c605341c9814a83cf03243d580870006079c73a825304de100421f89f5064a368c12e827704422b9a13bc1490de909be07f8d5322823a1c52d425d800627d4691814904b9094e3b280ff14ca2b8c53f82051ae631da126c39314c1079e06480870f56000c1ce8c3703cd086e18b8ecd01ba0d841f188de83cf2b8c0f3806b16010796001843f080221b46db8147064e04ba043c08703c9052e7668026824f214c0aa8064810f021c5878127163a1bec54f8315029649ba0efc3f30cfd052e58e84030cfd049e0438d250d0a)))) (q (q (q (ReplayFast.packedGroup 6 0x267c01280430af2225c45380390032009c38c846316021a7c0184043800622ec6ab84450d8900c636f85af1a12119c5738ea704c617bc54d802f8dc205840dc892512c61442013c015000600144cf85791176118c44b881b0c1e229c013834b08960094639817f033611b41cf81bf0c9a013c01c81c90d3a08ec308877b09e200ba013c015000a203c001860f0d3a15e444b88a7133e00e443588bb08c6009c4cc817f089e1b1401889cd153e2a1c58e8aeb063e3a5c65f84f709c23abc006403180060054002899f0c1e2664227801508c6000c0028579133e225c453860f0d3a203c018803903f6310c68488bb10d61c6436282b315262ba43088d21063e3a5c36784f8806300e454b89bd16062b8c18a831f1d2e352c0da800c804f000c00a860f0d3a00144cf80390e0a21cc40d88bb08c61df465d859d0022066c00982bb00c6125412d89d31415004e435800311760292002c015000622ec44b80270026001489480c5006235bc18b8d1d0d1200c60028003002a004c013927d13323102002c0050026000c00a8027188221d42ce88971902456c40b88a7005b146c6644013800600540138c410b3a118c074881b101e00442c881a105ba004c00a8005000603a401c80271882167440d801102fe203c1a5846306f217540e4802d05022b92016c0150006009c62088bb0896167440d801103360fd403889c2804f000c00a802701d2011c0018015004e03a402e8030804f009c0169129002a000c2318043056a355c730402d804e0054001915b0085009e00a800502da000c23184670c1e00e434e880f004e1ec466592dd07ea3b4c61685d50dc641640168b0f150e0a4c58e402da116175415987c91499009e0b6802708262a7a013c039004e1754016884f26160c542e4402d96ee00b454c8b0d1d2e0c7c2068deb2116214c07b874112d633cc7b1402d96ee03fc9368e5b21ea2a74542924d1a82414416c816716fa058a002c003002a22ec002844b10ea009409186c71b161e4439c8d91255d00960018c41004a2f1c00188bb073a112c62088750b3a205c666859103360aec1b68f25092604943d7856b13350096001839d188208bc2074005804a2c5c00a8025153e0c545878463101e0012012c02d004a011e00a8043008e0176001809710aa362c6664043802a2c044e28043008f44a42318ae70b9e01ea021c0190006118c44b84670072229c2fc8d5715ce010c130885280871fa40608a9b1d4e41640b0858b14460f8c5584025805a006400a800308c6225c074860f0072229c34e8025101e010c3c180470eca0acc4c44047807200940238a9904622a4a023c039062a011c72d885304c22b92023cae906ce4722021c0430caa2b52021c5b11b921b8c679402580722bfc54b89bd15c6009c3b28797004900b600a800322b600b4018c2b51aae2e7a016c0150006456c23180e90c1e009c01683a300621e0c32381068063005400183f50f6222ec2318cf315aa24441f98a90805b005400180e908c6456c013860f0d3a00b401c8b5708c6175416080cb14cd00b600a800301d2118c8ad802707ea1ec46798c6b14bd009e57f8a9707e62c0a00ac0150192009c01680312326010c33f8188808700c401680150192464c192814b13fa000c200802710d62c240218aef1b76173c75385ef14e212fc1cf8505055e1d340e38bce808700c401680150192464c001843f004e21ac5848b1b0e0a268c0a3847f211500c6016802710d600540648b09164a000c58d8b350a3e166c56f8cf30f621e7a016c02710d6005406480030062011c8c9840116361c14016877b01460f243a382b109b60f3c4fe820f067900b60648015004e00b40218031008e2c945908a8b1546006433f8dbb15de000c3b9810f062a21ac58489d508ce2b7c2d88e5f06b204c468486e502e6017425f84cb17c6288c0fb80df17ad017628b85f70b0e037c4424047802a2c6c00180430062009c0618027002a0324018886b16122c9456f81310e4e0f3a018c0151546009c38c80c916122c940188315161204ec5774043802a0064551802701922c245928a710c7e010c0238a8b163605dc56f85b1008a121433f8aef247e0dec2658d6d117a3a82023c0c9002a2c24538863f1546009c435804715de0dec0fb8b1b14e22bbc06e877d186a12fc2a8402d804e005406480030fba1c1c016919304ba01745778dbb0b9e17bc25f81fd143227f42b58bcd0d2a1104449405d802a2c94064802d004e464c12e8b09006303ac08b8b1a805b00b401387070fba005443580c91612000c0978aef1b7600c4061886b04ba032400a812f16122c9456f838f0efa0f3c3428d0924421a742b48c47096207b489d872480632c942e785ef097e1d143c480ea805b009c00a8aa301922c24538863f00ce2bbc160867e804f005459280031626009c016806b002a03245848027000600c48c9810d0bb627d2018c015164a2c4c0648b09005a2bbc6dd8003004e00c41cf8065021a040c02e89d5253a0532032c39f1aba01760328ade805b00c40138015164a2c4c0648b09000600b459086fb0f66414454584b3078e029a018c027002a2c4c592800300620174035cb211636229c066405d819200545848a7100622bbc7538393004e000c0868ab92326322c1ce805d00cb01ac58d4031819200545848a71004e) (ReplayFast.packedGroup 6 0xfcc0db8ae8804b0d2c6ab90428027003400a80030026072c013802514e5009e00680030026072c01380251531009e00680030026072c01380251539009e009800d0006072c0168621004d00b63b6800303960a4c013ca93004b0e7c23e4013802a004c53d85cf002a31dc52b4013802a03fc0128013161a2ba45598a6b040a0c5c67a4013804a004c5308a670c1a296a009c025004e005407f88290026478c284876d00461db40cf86fb040a0a4c396872b15521ef418b8c8b1d2e3dcc14840138eda005407f8e1b00461db40cf86fb0006119c102829300261cb45678c8b099a00b2012c02515d241bc5354025804a2984533876d23c60a4a012c02515322a4c3b6863b05250096012802795ca173c63b8ae4804b005407f8829004a478c284876d000627d409a80230df61db400183ad08ce21ec14982050e561ef43d4820b05f900963b683ad002a03fc70d802300271db40cf86fb0006119c43d8293040a1cb4567872b16ba25cc26684c305920be43d481ef12910036002800313562cac002800d00ba000c462886b0fce00fc0098d57004a006400a802705fe20142ea83d91336101c2ac8575156200c43c2885315062f2c757834315ce26bc1098ad880631d146318748804f00c40138005001a000c462886b0fce00fc0128015008e25c425f848f15dd00c60138005001a21ac6918024804f0014006886b0fce00945718b0112e212fc247400d800a000c4d58005002a00342318025004e00c4012885b000610043e9822507a9009e01c800d08c6004c00c80150006119c43d8027162627545518a8b1c06229c5778b21062a08143558e1f0df6010a013c013002a30dc01340639f8208146b940438f521caa013c01915fe29fc54b8ae3160608143b683150df63ab2006c0050026000c2ea800d07a21ffc033400d801a175401c801300321a7c6928b1313aa2a8c57783152076030484d804317e6133c8488f15075a07a2006c039000a004c00c801515fe26f453f8a9715c61db41028293062a3ab45818d890dfa1ffc6a58b0900861acc1d6800c8027001401380630006231443587e7007e0054009857906d6011a009c005004e018c43587e700d61de43828971002612fc61b898e80d7018c00188c510d61f9c01f8025002a011c22582ff03c6266c2ba80850aae33c2031c00310d61f9c580836b12e20a7c571405d8006231400a8bbd0d92266a023cb1b254a2ac201fcdd7000500b61cc8045129a3e9a013c003000a231401f8027080210fc4fa832502963774023839f01322ebc1b9873f092a07ac1838296804f009c01f8003000a005402e8875101a26ac40285d5101600b202ecd250f59009e01f8005002a118c0128027006100fe0018005118a00544d587ff007e010c200843f13ea0c946db8ddd0ffa200c19f819c8087175401c80151a4a2c4c4ea8b0907c22bbc5458e0302061a7c102903b2136133c06b855d1d5900fe00287ff002a091401280319cea007a013c02510b6215400188c5080210fc4fa80470292053c1cf81cd092a0c1c1e74015800600544cf8003000a00543f387871aee21ac462830900ba1fb431c4015806200140018015004e010c2ea803f0e260f4402cc0e9230900fe001832b13561ffc031803e808719dc00a4031800a0054013849d000a01c458d4015800a009c018801500861754001805907a2019e6ab844c80b300c40028027002a1c4c021c7ff07d100560138003000a0c24462846307fe00944d5885b114e010c02c91c3002a201c58d40598a6a2c82021c0050ffa12d2018c027000a000c184839d00b201c401885d5008644a4002806b0a6d016600188c50b1a112c6e28c728087000c18488c513561ffc577880308920bec02c4031800a01c425a8027800a000c01880430656018c013867700f61754033407b9b42000c3c0888d0a59019e3598144804f019c35985d5004e00140018043065600c40318f611aae214c70686fb2561019e33b804280c7000c46280628087349402140158006100400a844116820042021c0050062009c00189ab004a010c08285cd186e2bfc58186fb006233e454b4043803e010c0338d5710a61bec54e8c2f1605019e1158a98804f00c40018005118a26ac3fe8ae7153618840338063004d019e00287fd160244b468f8ab11a46081a021c8ad185e48a2018c00500ce01ac018807100f619dc5588ae7062e010a03dc00500e200c40338003073a0c24462807b0baa2c2c5808ae719aa2b5c3c587ed133642645e1407180060e7418487811b6601c203dc06b0006009442b885b003e43348948b5e80e3000c462807124ae266a038c003118a23c2012c003118a0092018c00500060e7418488c50fb6200c01884490dda125c42a885b032d01ae001839d080210fc5e14031800a00c43fe819880cf000c032c9ab0009018e93c897e80bb000c46287e70ae24a12023c00308021c52021c5cf251d00fe577803f091a29c2018c003061223141ce8803005f07142248496804f2b9c53480dd0f19009637687ef079d0056001840108821252002c015000a009c0128031005e2c5a018c003133e22ec639927d015216943c9402f802a000c002899f004e009407f80390af221ac38c846308ce010c5808ae704c63a9c54d869f0c66173c2f78d09167a00ba012c027162e0054002886b0006)) (q (ReplayFast.packedGroup 6 0x459c0018b1113823e2410640638c42000c5878b111382142436c8c8322ce3e245578069150205b402ec5cd1dc2074c72f804080a3000c00c80ff10ee01a4071822f0e221c3c0ca86c0807b1884009c0090a12004c01e80231fe61814031891c807b000c6158b23164e02ac55040138012004c0118c8302da1d940348ab48027000c004887116462c9c0638151163e1c3407191a1087e0c9c69285df046636dc10c8170801b0e7403d4009800600240288aed19062aa4009800d0515004e001805115ca0024571803d159e189400987ff15de050c0018aed1fe637e44da904519062aa43b5810514f6498430f84c7115d01460018009007a1894414805113822c4431a925b07fd0146004805d0516006401e80ff0086005600a8051045e262c2248c3280bb000c004803d0c4a20a402e89c116222bfc56a8c6919062b0c55791671c6a220443e87970ffe0f641fb8a271626132c834832f1c32348c2fb87d301ba343c4428dd115310176004803d0c4a017423187ff0b9e2014042405d8006002401e862500e2180c58c80239fe6018c011805c80c7213c031403d8006002401e828b00ce2bb407f81051a91019e01e80090516025c07f83930f160c24533806724b62c4c45f83050265025e0048b2b001200f41ba828b003203fc03d8059007a0024145801901fe0dd403d8b0120a60ccc255407b81c61c3c0d1403d807a0274009403d800620a401e89c11622459c4408e3510fa0fdc3cb84bb144d00f6001803d08c61ffc2e78e35213a214c18a807b012a2a8201ec03d00e20226230805880e31024038403d8012142401e8b2b1052022423187ff0b9e02168948853010a0162044c46700b23fcc8b3808517962c0458d887d208a0cbc70c8cdf01fa037451186e4810b459c7f9885106320c6c22885ee807b00245958805007901ee0018317156e426c35b833710fd00f601e80711fe63234031c84d0dfe018a038c00900db000c89340638dfa387c088403d8012213c4288317062a0c6418d806300d63fcc8b38451007a1ff435b406b80062adc0348aa080c7018c3b6830d1c05018e0018851109e018c893406786120e8c0ed406587f23b2a031cd8910a63fcc8b38298801b041407f4009801a0024573400d80122c2c004800d008746ac56b400d801a0194004804300c5019600380ff21b6260c495808908b901766c4805c8087271402186490b8a2a0c3c5804d0e11018e00180091631003600491e300b2018c53483930b9a080c8088ff30019018e4e282b71b120174426884f0e3901767f991672246174410b405980062c62023cf1f1139002600487fd0025010e3b682051b123fcc8b390451b1e085c22887ce808331c4191403f8b9a12ec7708c710492279c3338dd1151d00263fe8621001100b66218634801338d40018009163e42740638003162200fc01687e515ba1dac047402d8006247455083a1005900fe0018b1113a22a2404d9050805b00140e1401380062bb435b8ae5031e414453d860117da0fc455481051579002600487fd1c6a000c550909d018e33e2004c0090ffa000c292802d00623fcc35b8b4b14ba2b1c80885cd0df6004a018c003222900b60018ac3039e2c42012c14f20121c2a004c7fd0011002e00191e301fe002c7859167004a2a045338ad501ba40442e6802798e2346c2608040804b000c8f1800b022a459c07f8f0b00c61b547f98e1f040a085c6388ee10c3e17fa004c0030012014400a810b00150056184878118a50026001800500122b9453d8ae9031e44f45764009800600140048b1f161a2a144bb86b720a2213c6a0400980060014004801510fa2c4200ac00323c61bec8288a891f8221fc1fb803d14ae004e429800d81b60c6418d84508013000c2e2877f1192478c3d886b710962c446d68a89060e0a4c385400591920c241ce802f1315000e00180090019000e0018065000a000c00688c7002a004c3ff8677005a00945408a7b0b9e49e44df803118ee0c1c52b8dcf092a0b9c2328ec921b6251481d40258006003446380130ffe025c012802d003e19dc0138ae51626173c93c89bf006231dc14e83071532299c6e7849505ce119476490db2076426c56a84cb0982138410e8f1a804f004c001800d012e00b400f8677118e00540138205136a49e44df83071b9e126424a841500622a4c1d4810f0baa0c5c6a7834507ca02bc070890913be3902018c003137e0c1c93c88c71b9e12542248802805b20040d84027801a000c33b87ff118e00541d683170062186c93c89bf060e373c24c849505ce009c23283a91d92436c8d340278006231c37486f70b7a111a009c00d002619da012c01501fd004e00680150006004c0138025151629ec1e880e90b9e32ac9474027802600340018ae51626173c1e8849d00b1004e00a8013004e2a0454286c314f5009e009834b0032003400a802513822c349858ae50b9e1884359928f005a045456a8bad0e021c0c13184f71a9601b442483cb0e82120c3338341043e4282012c01306960064001846710f61db4013810f004a0eb410283150baa0a6c19089c915d23ab43f482631b1e0d044ef87a9042e0a9476d8696804b0034009834b0032355c0128ae91566173c0189165005a4a3a018c2050b9e1db46c48e410fd23abc0f08344805b000c46385c50efe26fc3fd8f10804f) (ReplayFast.packedGroup 6 0x5603580630ffa02bc05e88c90e3208fc00a897f0152032c1ec8d5f062e272c18f8d4f0772209c150826c80fb23243bc85c50cf21c2c3fb8f108077179403187fd08ce1b6438c8c83022a30ac8b38ab3228600ec39d862100c2146410b804112ce24a403e80810a4e043444d8a8d082a0b3c0028a750116296c80882150261022e46481cb073e08a2000c4e309b641c47348111029248d400040899636022407383ad0116006c36c80630e32119c0938125138a016458a8a8315ce173425d86211dc2459c39d8c710492085c0308323124a246c0868967037a050444d8a9b059e04bc0298ad70eee085430f8a6903f204a40778faf01761ae2097c509025e29a480881319756135438087a4825310fc46481cb073e1d441808129092608e40bc9080825f232486d81cb0cf61a9c385830b0021049e3ec867503ce1c2a092c3e70f0e41c433c87f709d1048e66d809681cf455402c408b8bca006e045809b003631a4560408b803630dc036c365012d006e0368b091a4a01b458489bd0136018c277808b16562b8c6419167155a048c3fe8b03115a1cec63883231ba2226454b869d01ce21644c5814f05e2006c3af412381362cac6418aad15c6459c4de87fd00d22c0c54b873b115a3744020408b80da13bc031808b1cea048c556408b80c6139c43787050d020c3a036c06d09de1ff40458b2b186e2bbc59088a70be2220443e87c1066e0ab4109885281cf10fc19288770ef21c1439885df046618b44fc868f073e02645cd8e688117022c03184ef01ce21f43d8875682471d5c34087f681cf27dc045c4ef01162cac61b8aef0ffa320c440887d22ce0fdc1328b2115721f040348aa313aa229c0c280cf863e06ba045c06309de1de4382886f09ce045c1878c03002a30dc5518c83157241c443e87b10e7a1d0c0fa80e70c86022c20a8b49019d04566a480a2822310fc682410d9ba217fa001c0030ca5042e0018d3c820f000c36040958006025200bc003002d040e001845a81fb000c0c340f180063222075c0030a91031e00180c681c7000c33140e1800623ca06fc00322c1036e001867081af000c7d540d180061222066c003225d032e001842c8193000c8c040c5800644fa061c003234503060019108817b000c4e840af80062c7a055c003119502a60018aa0814f000c56540a5800629ba051c00315d902760018b228137000c583409780062c9a047c00315b902360018410810b000c544406b80062ada031c0131616000c009806b00c6004c27740638026018c001806b9632495400187ff22522c642318c831562097c1718a9a80c700242f2838d0027004c407800300c638d4588406380d63434009880f0006118c84e806280f7000c03d406b80d6004c4078e3480d7000c0098b230ffe4274035407b90a6390418a87a680d7000c59187ff08c6018e0ea8ab7012a0b8c55040138006004c0318b271a1a2c4a033c9b1105d018e026925b002634340019125009b0e44004404b857e20ca021c35f086d004e001801316262c945938c790ffa2c8201ec62b1575008e0018acb11aa2ada009c013004600f42049246807b000c6f3800900261792011c5e50011004e0098d25164a1ff40468712801b374400640138026349458940139a4a380c0018b2715163c9c59087fd164900366c08f230ccd002e00680148013004c573801316160024009800b004600f423185cf1fe227147f9887d0a8e1f14582403d80062c0461b81868047000c58c80138006004c5768ae50012343457540138006002400588710026000c5888aff0c662c3c641816b22ce3e247c88e350046203c589402380062c4444083d91c6a2fd419792eb1ba2226454c86a30085004e0018009001600f4009828b003203fc0348c8302d5004e01e80090016012c23180131656018c011404b9a1a273458286330c69004e01e800900162cac011801313c100f60018009001600f4145801901fe0df4035831700ce031c42986f901c500f6001800900160b0c5838b2313a2012c231803c8097362431985cf2136098c17087e903f62dc42f7854705be13243f88fff0e420f8c48f8975127900f6036800b80162b940048aeb00063434576400b8006002c01e88e7162100f6004800b007a01649278b16807b002c004804b000e013401e80638eca1d9a026c00308c6173c1618b2315961484338827e809700240058007009a00f40b689e10eca2b2459283f1009606346138a9e80971d9453680dd009621fa01ec0070079013600180090016001c1618acb164614840018d8913a219c40638a1a80870c9c2ef8db710222072005c00b008603a458540438012010c92a8058808703a4005c00b161601340058042809b0024005804d00c62c2a038c08106be0562026c00b003203fc1c98a690c92072c1138991009a313c07780d10b9a188422f85f309e212fc29785b90b7e00442c7807502f2294a031cb2d00b200f6310802280171b640318b13007a000c588800913c22b5431b9167161e3e244e08c83155e119c2e680411ba20d7c54c90bf00d22c3440882db0015018e01e800900c6006407f806913c2019c6418d0724ee054a033c00313c2469c56e87e51646031c05e8ed5011e3fc43e387c903c1018e01e8003001227848d380230fca031c2f7403d80060024028803d16222c3c58980631532))) (q (q (ReplayFast.packedGroup 6 0x28625d80938bca2b9a004c23f096a10fc4e286d908ce14641248929128e25f40de8009166e1dc460080210b6629a452582f5023e047441880dd01de1ec45738f250add002611f84b508c6119c17a90bf105e2c543d8870704aa09d4913854b0011024633382eb02b1022e7c48f9122ce0922044cc81002d01f61d1827080ef01dc4f4862b08de2b6a03bc61b14da2e44320836315b5002e0058058805f21d484f809480172c0403b8463001600bc03e8d6b1886320c6fc8f8900eb01d443e407d80ee118c005802f0006086a03bc00301fa002c0178b011ad6310c6fc80531f122a6c534912d1ba206b202ac3f710fe0aac51b402f801613bc0178b0101fe118c0018d6b1906192c6fc887d11023c2c1ec805500eb1f2c036c2171236301c6888e3d0b15015623191370bb62fe2017c4ef001622041ec915510ea2ea404c8bf8801701640058b0080571a6403a400b88ce00bc005810f0056014c02a84628057000c07e8b0100a62a6c5418dd11bf2293c6e58bf51f2228b2005c4ef001600ac8fc400b90ea002a015c02f09de03fc225887508c60e7c0158817211a38ca01dc003186e03f2017c059160200ec231802f021e119c02980558072310c6fc864b0d3e2934845405380062c5a01dc05900762c02025c24913e6012a01dc02f000603f4233810f01ce00ec58b8df91f122fd454d8dd11b9622140588a2c8077018c001861b0c6618f4082836315ad00be277887501ce002e04a83251a163332004c1b31cd1000e00180070012000c00c800b01fd00260018007005e002400182b9003100be001828b0076000c00480ff000600641ba88bf089623ec3ff80950612316424b80c102ea0c3c0178df1052900ee001828b0012000c00c88bf0ffe0e4c07f830918b20f6401780a514d632d4533402f861222fc1e28305133100262778003072603fc0038a6911920c24001801908ba25fc0e5844713421e1c0048645054500b661586348037320c8fd400380362014001401b80b21184001802f003603a402c401b805e000c074802f005a000c231803b0baa006c5738c7714d1006e23185d50ffe271458a8ae71536188418a806500a62b5c5d68c83135e1f0c00d40538b8a19242e0403b805e00b400187ff08c6018c050803b162a014c7b089c515362b5c5348a83062a03d40228e610e061c047ee81dd0236015450f4053805e01f48aa403b805e018c00191550f0e11144f8831110c20b54099402f8006040c00188051052018c38c800308c61ffc01789c5002a2c02017c0391606272434f85d510fa360c32586570abe289a016c003100a016400182b900061ffc04a84630057320c60c8aad1566005634f83b08007022404b803b00a617540018aa3062a2bbc310806513aa00541d680d10ffa2c845d6870300361f0c015401b863e09f401540158006014c01d801b002a227c5f581228037349403b401581a21ff401d8053002a048c41485d5003602f403580db0195006e6de80ba802b006c06880030076014c091806300f2175441491a7022a00b400a401f845e2cd46be890a8007000c036803a800b2cd41d08d7d16d9000e029806301a21de401d801b11920014049898b0122071422480c50c9e007c19287fd03e2000c16a85c30aea1bdc2e981a513f1007e062805300c6006c0688093007600bc00f85d51906022c051402f9192262c22481c5000a21dc3bc87050d1e08cc4f28e8b18262e9c2588869107a0d5c01740c580c6006c06888c90126262c2248005009e1de42e2825701da03143fe8d5b13f218b404c8d0f085e39a2062c01b0b8a018c06880050126013c12b80ed00a621dc01d87fd00ee018c3bc87051052031400f91e30baa20a406480bd0197028c0578181010903268f180ba818b478c43485571d1612fc05d91e30189024e00288c903960e7c4c58093089204040178493025a0c1c0bc82db0119014e01d805300db3494036405381a2018c273801b119204240e2805301960324188844320e21b6a064c0630036034408480cb00a603240448cda80a72324273886f0e0a014c4bf817d061d014e322811710de1de40298d931d521cf4705812a821b18ac55340cb8ef2001408640c9812e032c064410d822e21bc382887718162e3c43481211d1504264c580d08177320c4d48635155101f605d807c81a3022458d40bb838a23243438b891d510226692803a80fb232432281cb0d0e41c439f82a3002101de04b8ab9146a29c201dc06301121de4382801b007601f44c586a7029e034403b81ed0bca19e43858569006222043fb92f30e920f6442d80ba81a3053c353809300c6171408b86750cf21c2c01888810fee0f643c785df03da034402787fd04ae1552068c77904221ff446b874880ef1de41eb880900ed01f603e87790e0a17944c580910d4e053c084807703da19e42b4856d0fee1d2442d80d101771ff421a407780ee02ea084c14f0d4e024c3bc85c50c920da433c87f70cea1c2c3fe855503da216470585de81771c1442c885f0bbe0074119884680fb01f44c581c50d4e110c0a78025035207d4192810880fb23240e5898b0cea2e24385403b8246022400d803b0046006c044921d007700ec2f280a3018e01f4045cc77014901f601d80630ffa01ac2f280a300fa023c06d80c7015e00540428e411d5e426c66984cb0425) (ReplayFast.packedGroup 6 0xc4e68aeb00ca247407282691ba20c8a00ec00300162914087800900021b641a5800f240629d44d487731f120074553810d0bca45048a1808b22ce31c4489804111360d7c80d82d104a2145428985f30c2a02b407d401d8006480c5228a751f121dcc4d480130a12045c8a086210037459c02e400f83960abc33a90708017002c0048013000600040078b2514e227543178c831f122ae4034817715464c5456f831501ea37ec5c0801b0bca1f447c88665068d006e31788a715de3e8c29880d900ae0b92007c00b1a4a0024009823f0002119c00d800f003a310c01680371ba21794082808b03e500de2338009047e004c00d8001001e00740168a590bca338c082402d9f12320c6218d5702f62a9c52d8dd103221dc47708dfb0106199c4a6824905ea158a00ec0090002004c007801b047e1b642338509022e478c6218f89003a04140458f9122ce24940108527203a020452c401da3c6320c0bd8aa923de450c12c400f8efa1c1443b822f0a3e151459a8d7f001e00747dd80991c961a9c0f6401b8012000400189cd14da320c55a8069153e0c546c08dd11bf6015444c86bb0cce092425d85e515d5002e00480130002072c03c80110006002c59289d515be2a8c3b883150c5637e46418f891572006c2ea8f910cca39841248061042e25ac4bc891b00fe199c7ee8b8701ee42fc09e8f6b0cb9006e03c8adf0c5627542f2807d114e04145908fa306a2033a005c009002600040e580790022006c00580150481002e00d8009002600040e58079002208fc23380030bca320c621800b020a3e24045916700fa3e44016877101022a42016c94705ea009c6e8804a804f11ec417400b954e1dc400540118efa1c14001887700d208bc2a28b351b6630cc6bf9077095a2d6c00880f10182294a00dcd2500060024009807719062ad40348a9f1ba22734000807d163a1cec2f28aeb228a453c02040159bf23e245e2801480172a346e88df90015005e4818906802b37446c08042801b022c00640018006000404e809b002a023c00b8cdd08c5005e000809b0006027400a808f019a342200ac0090006000404e809b00261c6408b80390146031c61b80970566118a000c00908ce0004231801b002e00640098719004e367c6218c831bf200547c48037152e2ab4532831520de00ec57140278026118c00181170c46320c01385ba802f006c0008009005a005c07f8069020d005e01c846300261c646418f0b002a005c01bcf8908c637e46418074804f009c0df401b8002118c0048467021e00b400d801900261c6401c8c43190637e400a80371f122a5c5568ad3062a17547308f9100c2085c4b78979123601fc01d8ae3198a34dc05b8e290426130435885428077118c01c8e6115a61dc47c8806112de01fc10b85d5002600a453f80330f6a388a014c86f10e608fc01487b100cd00560018df900722c1456d85b70c9621f47478015144d006e0048001007200b408784630006119c0098c830036005c01bc4631bf221cc325869f1a22182c526401b8b6e08d400d402d8002118c44b80030012142401680130e32045c01c88a71886320c00d8df91f12009c54b8ae31f2224742f7806109464b7a016c00108c6000c0048013022e00e4641801b004e005e556880f002d009e6fc864b10fa1f2c60a806c803700b457540018012000400c80ff00d2000c00d80fc800300e400180fd01123c2c000803b160a2a5c5328f89062a37446c08ee11bf600da000c039000602247858c830012004c07e8467010e00ec5568a6514fe00045698d2501262b8c4568ff522ce037401340018012000c07e80131906021c01d8089009e045c0df800081271c14437871e8003045c3bd801b0c9a0004139902a8113000c07e8089178a30dc5828a971f1202366e88d811bf23b8401b40898072000c641800900261c1405580fd10ee0e7c01d8aad064a2f9c11b82db01de08cc78e85df202e14042a684bd09ba41c44088714810337440f940539f1237e45fa803680873c8c01bcf91068d002e7c48f910095002602c800b00120dd400c80ff072629a40e580431636230422587d5006e31f4181817d0119010e0058009003203fc1c98a690696014c00180811802074456b8c83156234944e2807d162a226444d90bf1e9e374c35e804281030134005403799020252004d155075a018c029800b0db2119c00189c5001217540498b1b118211140448a9b062a02845418773149e214c7c88df900c2092437c896f00fe020434e86b11bc228b4048803705d61424125882f0f261b5a040c9c500c225bc03f851912b624841488a83062a175405d8081087635141a780f7043a04f41ca865e817727141248a830ee60c545168091006e0bac7ee862b01633d4412580f7090501fe2ea807f0d6a03e469086190c563d8a050c00b00c645540498b1b01122a6c22288c10012014c11f83150baa27147c888531bf23e2412480a107b231f45348a4b0a0603d45df86151fba1d52050c46b074e21fa049cd250013002c0298009153637e425a88990d7a1aec6e880a11f1228b2004c4b522aa118c1d6806300a6002c233800306960024541877311323b8444d86bd142e0b2c162882f217e1ec458a870704aa489c008854b029e39a2004c0030016018c8aa84b500a6226435e86bb01423e2400491670125)) (q (ReplayFast.packedGroup 6 0x3c1f683ef1e9e0f2a007c0050002001c0318009022e000c04e808f0ee2002c009809708c617540548015015e0c7c18a89cb1cc218ac05386ef017a11ac1a18017081a40842ff86670c2e248c3a0893701ee03547cc801d2116003a00bc5d50f6e0aac3cc83cb02be197200ac0050012002c00a8013815200040538897084630845f585e50199002e00080070006001404e80630012045c0478771014e02f43158013012e118c00585d500d60f6c18b80351926057473081d9002e02bc4e58019081a199c3a08f59014a14ac06f401983b21edc155879b026e0ef200bc00500c600240098015901e025a009c009004e00460008022801b203c04a400598d20004031800900062b244d680110ee22aec08b8abd000a2a3c009800d002d004e00280030002018c0048ac900221dc455d8117157a459c4d68463159a02d47c4803e800b0004031800900062b2400887711576045c55e877314ee001459a818d09e202d452e85cd0c2a0d8407791bd1afa3292008c00300022b24004800700262a3c0088015002f3184566880f158d00460008013151e000c56489ad00222af4045846301022b32009c001135a00140018df915923e240088abd1f221464490806112f2320c00985cf18c2426c81d80171c51004e000800319062a941928ac9135a004455e8f891bf200242318acd016a30dc2e68ac100820d7c44d90bf082a2b1c0128b5a80230004003800319062a945648f89000a37e44d680630012045c0098f910522085c5db8011151e0054566803d0baa398403f802914ee006456387b50065006640780088023000464180111549004e00080630012000c6418aa5159226b42318093159a2a3c6e88d8100a60e44560400580060004564800900c60c4c4288317062a2a94547887700261dcc3b88a77157608bc59a8005022e35f41b984f123c63532009c001062a2a3c18b8aa506360c6442889ad00062b247c48011157a3e448b382910a321c844908013110202e419b849f0be9004e00089ad0006213c18b8aa5062a2a3c0088abd22ce2b247c48f9100c225e418d831905221c844288463159a02d461b8ee100820d7c03890bf098213cc08c40118002018c004800b01263494566400f85e6305a005c3250002025422a887508c621bc6d2802f028e36dc919881501c205bc0ab802a801301646348ac50003002c00080e90011002e00080090016025c007801901fe0044026400f8016025c001809d08ce00840428a451dc2003c0548d811ba2199c00d80db0146031c016891d1dc236046e88617176e023c7b18943002500b63b98315017e2544016805f0412425426583fb106a1474123846a805b1dcc05f80bd04920bbc100903b0f523ef2009c773062a02fc7708d811ba2199c2ff80bd0a12062c34b82ef0491003e001800b012e008406180010026349400780308027000c00580210186025c0048013004f349404940218012004c0058097000602f4000823f002202a418a801b01b6028c64680e51dc237443338083127624e40b4806b003a02bc010807900fa023c6a889da804303ac07181d90445007618a89cb0e061d0411192c08037002c04b8d25007500463be870510ee08bc2a28b350a3e36cc83b86f122fa023c97980ef0c563c74385400b8012002c00c801101fe01a466d401180160064000800900a203fc034810703960044026400b803a006c87d800300362c9400e8a711f12002c54587730c5e2754004801300021b64233811715be3e442f286651bf21f4412489250cce06f41758c1112e6034c19c84830226398200dcd2500021b64005801d0006119c01d91e31e1600e47c4802100363b847c491e31e16142401b83151b02374433385ff0116248c5308a7b1b7e32846fd87730a4e047412181588043000c01c8f8923c63c2c52280010db2008400dc6e70086006c6fc8f0b004e29842e6804106be406c44d82d104a2145467540279dc201147c88027049200b200dc01b159d010e52b8a7b1f8231da010cf8923c63c2c23385091bf2010c3b98a5714f6022c25d89250042149c80e40438a12010c77080710696119c50b889a80871af444c4039800629b48a28c7715d500b6333889b06be069a013c6bd008d007600e8003004e2c944ea85d519063e447c48df900c214644bc8921005a2bbc3108cc51102318481d8e29066e005e2508016805b009c4ea8003164a002c5458f89003a1dcc7c88df90a322484124896b19062ae42ea80090026000408b8adf0c5619940168aa3062a214c03f86671fba2e1c10f80f7049604f424184a90cb900b60e581ab055d009e692801d8002072c00580030db2007459289d515161dcc6418ab9001e2a8c18a8df9005a2b7c31585e5114e2bbc0138fa301160d4433389811fba2e1c10f86bf016100b60018b2500162a2c3b98df9062a3e246418ab913aa002400980010db2142408b8aef01160d44048802795de18844538003164a002c5458773000200242bd80d9081a1104077919716b61a9c11e401d8016007401680391f122f14046802680771794000402780061b9c5e28f89148a00240008b31151a17949148a9322ce01041af889b004e10545ad870b029e01cc51f4039805a0074000800b0012004c36c8509022e3e245e2808d006f29cc04f8a930ee6006a016c01d0002000c54f85e5062a) (ReplayFast.packedGroup 4 0x480030002001c0318005014e027400580a301b600343b98085001e025c23180150152203c377806f015d003e0028003013a00343b980850016028c00080db018e029c031800f0152004c48e400f8012003c008400d800a002c0518001000e000c04e80a7001a02a418a891d0dde415400b8ee108462fdc61190a306fe004a00bc001000e001400580a3014e000c00680a9062a415437780db018e027405e80630e32025c231806f016604e2009c6ef1dc2473c85185e90c2d0036002800b01460004003800301b6031c04e80a700c61c640048013012e118c13182b3002a02141798183002e0034035401787b60c5c649847706c206ec3398924802b118c06d80c70006027400080a700122cd4295800f101e13c4052806b015e01ec085861507b600d438087030d6203ca009c34b000a002c0518001000e000c06d80c7013a029c05e80630012093c77091cf0022185c2c98667122a24dc494800f010a0bcc715801307a6011400a8249041216b46a34015849e0fb410084771ffe016c0dd40138002001400580a7239e093c770861711da035c024400f864a21dc00f400b8006001404e8001014e02f400380630012045c0478771001602a418a86ef0c56004c04b84630baa005405789cb063e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311898 : (runProg 6 (evenMask 217) (s2311898,get4 s2311898 0) p2311898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h51 h58 h59 h60 h61 h64 h90 h107 h110 h119 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311898 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u119 Z2835 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z856 26),Z3964,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1511,(R u110 Z2155 110)⟩,⟨⟨(R u7 Z297 7),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4041,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1622,(R u110 Z2362 110)⟩,⟨⟨Z506,Z3385,Z506,Z506⟩,⟨Z1198,(R Z4141 u51 51),Z1198,Z1198⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z688 7),Z3752,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1381,(R u7 Z1967 7),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u119 Z2855 119),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z909,Z3982,Z909,Z909⟩,Z1540,(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4075,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2384⟩,⟨⟨Z560,Z3446,Z560,Z560⟩,⟨(R u57 Z1234 57),Z4161,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,Z2551⟩,⟨⟨(R u71 Z727 71),Z3905,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,Z2013,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u119 Z2891 119),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4002,Z952,Z952⟩,Z1562,(R u60 Z2243 60)⟩,⟨⟨(R u65 Z402 65),Z3300,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4094,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1695,Z2410⟩,⟨⟨(R Z604 u5 5),Z3524,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R Z1874 u5 5),Z2586⟩,⟨⟨Z771,Z3925,Z771,Z771⟩,Z1455,Z2049,Z2761⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2938 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z4021,Z988,Z988⟩,Z1584,(R u110 Z2303 110)⟩,⟨⟨Z443,Z3325,Z443,Z443⟩,⟨(R u119 (R u71 Z1152 71) 119),Z4114,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,Z1730,(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1362,(R u6 Z1918 6),Z2644⟩,⟨⟨(R Z814 u145 145),Z3944,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1485,(R u121 Z2098 121),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u119 Z2839 119),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,(R Z3968 u51 51),Z868,Z868⟩,Z1523,Z2167⟩,⟨⟨(R u71 Z303 71),(R u110 Z3198 110),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,Z1629,(R u110 Z2367 110)⟩,⟨⟨(R Z524 u107 107),Z3412,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1207,Z4146,Z1207,Z1207⟩,Z1799,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1386 26),(R (R Z1979 u55 55) u167 167),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3988,Z928,Z928⟩,Z1545,(R u43 Z2230 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u119 Z3245 119),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1659 1),(R u43 Z2388 43)⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,(R u121 Z1258 121),Z1839,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,(R (R Z1425 u90 90) u124 124),Z2019,(R u119 Z2730 119)⟩⟩,⟨⟨⟨Z163,Z2898,Z163,Z163⟩,⟨(R Z972 u148 148),Z4006,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1566,Z2267⟩,⟨⟨(R u65 Z409 65),Z3310,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z4098,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2418⟩,⟨⟨Z616,Z3547,Z616,Z616⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1883,Z2590⟩,⟨⟨Z781,Z3929,Z781,Z781⟩,Z1466,Z2061,Z2766⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u121 Z2945 121) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z997,(R Z4026 u51 51),Z997,Z997⟩,Z1589,(R u110 Z2309 110)⟩,⟨⟨Z460,Z3351,Z460,Z460⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,Z1741,(R u110 Z2465 110)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3642,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1369,(R u70 Z1938 70),Z2660⟩,⟨⟨(R u65 Z828 65),Z3950,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1490,(R Z2112 u107 107),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u119 Z2844 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3972,Z884,Z884⟩,(R Z1532 u90 90),(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),(R u110 Z3203 110),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4065,Z1045,Z1045⟩,Z1635,(R u110 Z2372 110)⟩,⟨⟨Z528,Z3422,Z528,Z528⟩,⟨Z1214,Z4151,Z1214,Z1214⟩,Z1804,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z704 7),Z3896,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 (R u26 Z1390 26) 60),(R u119 (R u71 Z1994 71) 119),(R Z2697 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z2883 u55 55) u64 64) u184 184),Z88,Z88⟩,⟨Z935,Z3992,Z935,Z935⟩,Z1550,Z2234⟩,⟨⟨(R u1 Z376 1),Z3256,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),(R Z4084 u51 51),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),(R u43 Z2393 43)⟩,⟨⟨Z578,Z3495,Z578,Z578⟩,(R u26 Z1271 26),Z1848,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z751,Z3915,Z751,Z751⟩,Z1434,Z2028,Z2753⟩⟩,⟨⟨⟨Z189,(R u57 Z2928 57),Z189,Z189⟩,⟨(R Z976 u148 148),Z4012,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1571,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨Z421,(R Z3316 u124 124),Z421,Z421⟩,⟨(R u7 Z1127 7),Z4104,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,(R Z2430 u107 107)⟩,⟨⟨Z625,Z3599,Z625,Z625⟩,(R (R Z1345 u59 59) u155 155),Z1895,(R u119 Z2621 119)⟩,⟨⟨Z791,Z3935,Z791,Z791⟩,(R Z1477 u125 125),(R u57 Z2072 57),Z2771⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2998 u90 90) u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4031,Z1001,Z1001⟩,(R (R Z1609 u64 64) u160 160),Z2320⟩,⟨⟨(R u43 Z478 43),Z3372,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1178,Z4132,Z1178,Z1178⟩,Z1746,(R u110 Z2476 110)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3661,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1373,(R u110 (R u70 Z1946 70) 110),(R u60 Z2664 60)⟩,⟨⟨(R u65 Z835 65),Z3954,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u26 Z1494 26),(R (R (R Z2140 u46 46) u58 58) u170 170),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u119 Z2849 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u90 90),Z3978,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1536,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨Z315,(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z315,Z315⟩,⟨(R Z1054 u69 69),Z4070,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,(R u110 Z2380 110)⟩,⟨⟨(R Z550 u140 140),Z3430,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 (R u26 Z1225 26) 57),(R Z4156 u51 51),(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R Z1823 u164 164),Z2541⟩,⟨⟨(R u71 Z720 71),Z3901,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 Z1394 60),(R u71 Z2002 71),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u119 Z2887 119),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z3998,Z947,Z947⟩,Z1557,Z2238⟩,⟨⟨(R u1 Z385 1),Z3293,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),Z2398⟩,⟨⟨Z596,Z3505,Z596,Z596⟩,(R u26 Z1277 26),Z1852,Z2580⟩,⟨⟨Z760,Z3921,Z760,Z760⟩,(R (R Z1450 u61 61) u157 157),Z2042,Z2757⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2933 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,Z4017,Z980,Z980⟩,Z1576,(R (R Z2298 u46 46) u173 173)⟩,⟨⟨(R u26 Z433 26),Z3320,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1144 71),Z4108,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1721,Z2435⟩,⟨⟨(R Z631 u69 69),Z3608,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1353,Z1905,Z2629⟩,⟨⟨(R u1 Z802 1),Z3940,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,(R u57 (R u43 Z2080 43) 57),Z2780⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3050 u107 107) u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4036,Z1013,Z1013⟩,Z1614,(R u110 Z2358 110)⟩,⟨⟨(R u43 Z493 43),Z3378,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨Z1187,Z4136,Z1187,Z1187⟩,(R Z1769 u51 51),Z2488⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1377 26),(R u110 (R u70 Z1951 70) 110),Z2674⟩,⟨⟨(R u26 Z847 26),Z3958,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1500 26),(R u110 Z2144 110),Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u119 Z2836 119),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3965,Z858,Z858⟩,Z1516,(R u110 Z2156 110)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),(R Z4042 u51 51),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1624,(R u110 Z2363 110)⟩,⟨⟨Z512,Z3386,Z512,Z512⟩,⟨Z1200,Z4142,Z1200,Z1200⟩,(R Z1794 u107 107),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u60 Z1382 60),(R u7 Z1971 7),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u119 Z2856 119),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z921 u51 51),Z3985,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1541,(R u43 Z2227 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u119 Z3242 119),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4076,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨Z561,Z3469,Z561,Z561⟩,⟨(R u57 Z1235 57),Z4163,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1833,Z2554⟩,⟨⟨(R u71 Z729 71),Z3906,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2014,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨Z141,(R u119 Z2892 119),Z141,Z141⟩,⟨Z957,(R Z4003 u51 51),Z957,Z957⟩,Z1563,Z2260⟩,⟨⟨(R u65 Z403 65),Z3304,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1105,Z4095,Z1105,Z1105⟩,Z1696,Z2411⟩,⟨⟨Z607,Z3525,Z607,Z607⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R Z1875 u5 5),Z2587⟩,⟨⟨Z772,Z3926,Z772,Z772⟩,Z1457,Z2051,Z2762⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2942 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z4023,Z990,Z990⟩,Z1585,(R u110 Z2304 110)⟩,⟨⟨Z448,Z3326,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4115,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3633,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R u6 Z1921 6),Z2647⟩,⟨⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1486 26),(R u121 Z2100 121),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u119 Z2840 119),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3969,Z872,Z872⟩,(R Z1528 u90 90),(R u43 Z2177 43)⟩,⟨⟨(R u71 Z308 71),(R u110 Z3200 110),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4047,Z1037,Z1037⟩,Z1631,(R u110 Z2368 110)⟩,⟨⟨(R Z525 u107 107),Z3413,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1210,(R Z4147 u51 51),Z1210,Z1210⟩,Z1800,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z700 7),Z3854,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1387 26),(R u71 Z1988 71),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2875,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3989,Z929,Z929⟩,Z1546,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨Z368,(R u119 Z3246 119),Z368,Z368⟩,⟨(R u6 Z1076 6),Z4081,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1661 u161 161),(R u43 Z2389 43)⟩,⟨⟨Z575,Z3488,Z575,Z575⟩,(R u121 Z1260 121),Z1841,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,(R (R Z1427 u90 90) u124 124),Z2022,(R u119 Z2738 119)⟩⟩,⟨⟨⟨Z164,Z2911,Z164,Z164⟩,⟨(R Z973 u148 148),Z4007,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1567,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u65 Z411 65),(R Z3311 u124 124),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z4100,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2422⟩,⟨⟨Z618,Z3548,Z618,Z618⟩,Z1322,Z1886,Z2591⟩,⟨⟨Z784,Z3930,Z784,Z784⟩,Z1468,Z2064,Z2767⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2977 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4027,Z998,Z998⟩,Z1590,(R u110 Z2311 110)⟩,⟨⟨(R Z468 u90 90),Z3352,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1170,Z4119,Z1170,Z1170⟩,Z1742,Z2468⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1370,(R u110 (R u70 Z1940 70) 110),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2117,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u119 Z2845 119),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u90 90),Z3975,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1533 u90 90),(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),(R u110 Z3204 110),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4066,Z1048,Z1048⟩,Z1636,(R u110 Z2374 110)⟩,⟨⟨Z529,Z3424,Z529,Z529⟩,⟨Z1216,Z4152,Z1216,Z1216⟩,Z1806,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z706 7),Z3897,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u60 (R u26 Z1391 26) 60),(R u71 Z1997 71),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z3993,Z939,Z939⟩,Z1552,(R u60 Z2235 60)⟩,⟨⟨(R u1 Z377 1),(R u119 Z3257 119),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R u43 Z2394 43)⟩,⟨⟨Z579,Z3498,Z579,Z579⟩,(R u26 Z1272 26),Z1849,Z2570⟩,⟨⟨Z752,Z3916,Z752,Z752⟩,Z1439,Z2033,Z2754⟩⟩,⟨⟨⟨Z190,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z190,Z190⟩,⟨(R Z977 u148 148),Z4013,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1572,Z2276⟩,⟨⟨(R u26 Z424 26),Z3317,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R (R Z1132 u55 55) u151 151),Z4105,(R (R Z1132 u55 55) u151 151),(R (R Z1132 u55 55) u151 151)⟩,Z1715,(R Z2431 u107 107)⟩,⟨⟨(R Z627 u69 69),Z3602,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R Z1900 u69 69),(R u119 Z2625 119)⟩,⟨⟨Z792,Z3936,Z792,Z792⟩,(R Z1478 u125 125),(R u57 Z2074 57),Z2776⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3036 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4033,Z1002,Z1002⟩,(R (R Z1610 u64 64) u160 160),(R Z2328 u125 125)⟩,⟨⟨(R u43 Z481 43),Z3373,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1181,Z4133,Z1181,Z1181⟩,(R u43 Z1748 43),(R u110 Z2477 110)⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1374,(R u70 Z1947 70),(R u60 Z2665 60)⟩,⟨⟨(R u65 Z837 65),Z3955,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1496,(R (R Z2141 u58 58) u170 170),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u119 Z2850 119),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3979,Z898,Z898⟩,Z1537,Z2223⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4071 u51 51),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,(R u110 Z2381 110)⟩,⟨⟨(R Z551 u140 140),Z3441,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 (R u26 Z1226 26) 57),(R Z4157 u51 51),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R Z1824 u164 164),Z2545⟩,⟨⟨(R u71 Z721 71),Z3902,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1395 60),(R u119 (R u71 Z2003 71) 119),Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u119 Z2888 119),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,Z3999,Z949,Z949⟩,Z1558,(R u60 Z2239 60)⟩,⟨⟨(R Z391 u137 137),Z3294,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1099 70),Z4090,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),(R u43 Z2399 43)⟩,⟨⟨Z599,Z3517,Z599,Z599⟩,(R u26 Z1280 26),Z1860,Z2581⟩,⟨⟨Z761,Z3922,Z761,Z761⟩,(R (R Z1451 u61 61) u157 157),Z2043,Z2758⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2934 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z4018,Z982,Z982⟩,Z1578,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4109,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,Z1722,Z2442⟩,⟨⟨Z633,Z3610,Z633,Z633⟩,Z1354,(R u6 Z1909 6),(R u119 Z2633 119)⟩,⟨⟨(R u1 Z804 1),Z3941,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1482 26),(R u57 Z2081 57),Z2781⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4037,Z1019,Z1019⟩,Z1616,(R u110 Z2359 110)⟩,⟨⟨Z495,Z3380,Z495,Z495⟩,⟨Z1191,Z4138,Z1191,Z1191⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3689,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u26 Z1378 26),Z1958,Z2676⟩,⟨⟨(R u26 Z850 26),Z3961,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1505,(R u110 Z2148 110),Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u119 Z2837 119),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z860 26),Z3966,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1517,(R u110 Z2160 110)⟩,⟨⟨(R u71 Z301 71),(R u110 Z3196 110),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4043,Z1032,Z1032⟩,Z1626,(R u110 Z2365 110)⟩,⟨⟨Z521,Z3388,Z521,Z521⟩,⟨Z1202,Z4143,Z1202,Z1202⟩,(R Z1797 u107 107),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z694 7),Z3816,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1384 60),(R u7 Z1973 7),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u119 Z2857 119),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z924 u51 51),Z3986,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1543,(R u43 Z2228 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3243,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4077,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,⟨(R u121 Z1255 121),Z4164,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1834,Z2557⟩,⟨⟨(R u71 Z730 71),Z3909,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1423 u90 90) u124 124),Z2016,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨Z161,(R u119 Z2893 119),Z161,Z161⟩,⟨Z958,(R Z4004 u51 51),Z958,Z958⟩,Z1564,Z2262⟩,⟨⟨(R u65 Z405 65),Z3305,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,(R Z4096 u51 51),Z1110,Z1110⟩,Z1698,Z2412⟩,⟨⟨Z609,Z3545,Z609,Z609⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R Z1876 u5 5),Z2588⟩,⟨⟨Z775,(R Z3927 u51 51),Z775,Z775⟩,Z1459,Z2054,Z2764⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2943 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4024,Z992,Z992⟩,Z1586,(R u110 Z2306 110)⟩,⟨⟨Z451,Z3327,Z451,Z451⟩,⟨(R u119 (R u71 Z1155 71) 119),Z4116,(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1733,(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3635,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1366,(R u6 Z1924 6),(R u60 Z2658 60)⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1487 26),(R u121 Z2107 121),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u119 Z2841 119),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3970,Z875,Z875⟩,(R Z1529 u90 90),(R u43 Z2183 43)⟩,⟨⟨(R u71 Z309 71),(R u110 Z3201 110),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z4063,Z1039,Z1039⟩,Z1633,(R u110 Z2369 110)⟩,⟨⟨(R Z526 u107 107),Z3415,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1212,Z4148,Z1212,Z1212⟩,Z1801,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 (R u26 Z1388 26) 60),(R u71 Z1991 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3990,Z931,Z931⟩,Z1547,(R u43 Z2232 43)⟩,⟨⟨(R u1 Z370 1),Z3247,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4082,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨Z576,Z3489,Z576,Z576⟩,(R u121 Z1261 121),Z1846,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z746,Z3913,Z746,Z746⟩,Z1428,Z2023,(R u119 Z2739 119)⟩⟩,⟨⟨⟨Z187,(R u57 Z2926 57),Z187,Z187⟩,⟨(R Z974 u148 148),Z4008,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1569,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u65 Z412 65),(R Z3312 u124 124),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1122 7),Z4101,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,Z2424⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,Z1339,Z1889,Z2592⟩,⟨⟨Z787,Z3931,Z787,Z787⟩,Z1471,(R u57 (R u43 Z2067 43) 57),Z2768⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2978 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4028,Z999,Z999⟩,Z1595,Z2315⟩,⟨⟨(R Z472 u90 90),Z3353,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1172,Z4121,Z1172,Z1172⟩,Z1744,(R u110 Z2473 110)⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1371,(R u70 Z1941 70),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z832 65),Z3952,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u26 Z1492 26),Z2126,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u119 Z2846 119),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u90 90),Z3976,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1534,(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),(R Z3206 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4068,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,(R u110 Z2377 110)⟩,⟨⟨Z534,Z3425,Z534,Z534⟩,⟨(R u57 (R u26 Z1220 26) 57),(R Z4153 u51 51),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z714 71),Z3898,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1392,(R u71 Z1999 71),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z3994,Z942,Z942⟩,Z1553,Z2236⟩,⟨⟨(R u1 Z379 1),(R Z3260 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4086,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R u43 Z2395 43)⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,(R u26 Z1274 26),Z1850,Z2571⟩,⟨⟨Z755,Z3917,Z755,Z755⟩,Z1442,Z2034,Z2755⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2930 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4014,Z978,Z978⟩,Z1573,Z2289⟩,⟨⟨(R u26 Z427 26),Z3318,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u71 Z1139 71),Z4106,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1716,(R Z2433 u107 107)⟩,⟨⟨(R Z628 u69 69),Z3603,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1349,(R Z1901 u69 69),(R u119 Z2626 119)⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R u57 (R u43 Z2076 43) 57),Z2777⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z3038 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4034,Z1003,Z1003⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2356 110)⟩,⟨⟨(R u43 Z484 43),Z3375,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1184,(R Z4134 u51 51),Z1184,Z1184⟩,(R u43 Z1751 43),Z2480⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u110 (R u70 Z1949 70) 110),Z2666⟩,⟨⟨Z840,Z3956,Z840,Z840⟩,Z1497,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2800⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u119 Z2853 119),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3980,Z900,Z900⟩,Z1538,(R u43 Z2224 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4072,Z1057,Z1057⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨(R Z552 u140 140),Z3443,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1229 57),Z4158,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1825 u164 164),Z2547⟩,⟨⟨(R u71 Z723 71),Z3903,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1406,(R u119 (R u71 Z2004 71) 119),Z2719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u119 Z2889 119),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4000,Z950,Z950⟩,Z1560,(R u60 Z2240 60)⟩,⟨⟨(R u65 Z396 65),Z3298,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4091,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1687,(R u43 Z2401 43)⟩,⟨⟨(R Z601 u5 5),Z3519,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1283 26),Z1866,Z2582⟩,⟨⟨Z763,Z3923,Z763,Z763⟩,(R (R Z1453 u61 61) u157 157),Z2045,Z2759⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2936 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z4019,Z984,Z984⟩,Z1579,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨(R u26 Z437 26),Z3322,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1148 71),Z4111,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,Z2444⟩,⟨⟨(R u6 Z635 6),Z3611,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1359,(R u6 Z1912 6),(R u119 Z2637 119)⟩,⟨⟨(R u1 Z806 1),Z3942,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,(R u57 Z2083 57),Z2784⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4039,Z1022,Z1022⟩,Z1617,(R u110 Z2360 110)⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,⟨Z1194,Z4139,Z1194,Z1194⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3690,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u60 (R u26 Z1379 26) 60),(R u7 Z1962 7),Z2677⟩,⟨⟨Z852,Z3962,Z852,Z852⟩,Z1509,(R u110 Z2150 110),(R u119 Z2833 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u119 Z2838 119),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z863 26),(R Z3967 u51 51),(R u26 Z863 26),(R u26 Z863 26)⟩,Z1522,(R u110 Z2161 110)⟩,⟨⟨(R u71 Z302 71),Z3197,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4044,Z1034,Z1034⟩,Z1628,(R u110 Z2366 110)⟩,⟨⟨(R Z522 u107 107),Z3390,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1204,Z4145,Z1204,Z1204⟩,(R Z1798 u107 107),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z695 7),Z3817,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1385 60),(R u7 Z1976 7),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u119 Z2858 119),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3987,Z926,Z926⟩,Z1544,(R u60 (R u43 Z2229 43) 60)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3244,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4078,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1656 1),(R u43 Z2387 43)⟩,⟨⟨Z572,Z3471,Z572,Z572⟩,⟨(R u121 Z1257 121),Z4167,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1835,Z2560⟩,⟨⟨(R u71 Z732 71),Z3910,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1424 u90 90) u124 124),Z2017,(R u119 Z2729 119)⟩⟩,⟨⟨⟨Z162,(R u119 Z2895 119),Z162,Z162⟩,⟨Z963,Z4005,Z963,Z963⟩,Z1565,Z2264⟩,⟨⟨(R u65 Z408 65),Z3306,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),Z4097,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,Z2416⟩,⟨⟨Z612,Z3546,Z612,Z612⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1879,Z2589⟩,⟨⟨Z777,(R Z3928 u51 51),Z777,Z777⟩,Z1465,Z2059,Z2765⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2944 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z4025,Z993,Z993⟩,Z1587,(R u110 Z2307 110)⟩,⟨⟨Z454,Z3328,Z454,Z454⟩,⟨(R u119 (R u71 Z1156 71) 119),(R Z4117 u51 51),(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1736,(R u110 Z2462 110)⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1367,(R u70 Z1935 70),Z2659⟩,⟨⟨(R u65 Z826 65),Z3949,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u26 Z1488 26),(R u121 Z2109 121),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u119 Z2843 119),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3971,Z878,Z878⟩,(R Z1530 u90 90),(R u43 Z2188 43)⟩,⟨⟨(R u71 Z310 71),Z3202,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4064,Z1041,Z1041⟩,Z1634,(R u110 Z2371 110)⟩,⟨⟨Z527,Z3417,Z527,Z527⟩,⟨Z1213,Z4149,Z1213,Z1213⟩,Z1803,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1389 26),(R u71 Z1993 71),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z3991,Z933,Z933⟩,Z1549,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R u1 Z373 1),(R u119 Z3255 119),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z4083,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨Z577,Z3491,Z577,Z577⟩,(R Z1263 u90 90),Z1847,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z749,Z3914,Z749,Z749⟩,Z1431,Z2025,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z188,(R u57 Z2927 57),Z188,Z188⟩,⟨(R Z975 u148 148),Z4011,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1570,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z417,(R Z3315 u124 124),Z417,Z417⟩,⟨(R u7 Z1124 7),Z4102,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,(R Z2429 u107 107)⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,(R (R Z1344 u59 59) u155 155),Z1892,Z2593⟩,⟨⟨Z789,Z3932,Z789,Z789⟩,(R Z1476 u125 125),(R u57 Z2070 57),Z2770⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2980 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4030,Z1000,Z1000⟩,Z1601,Z2317⟩,⟨⟨Z474,Z3355,Z474,Z474⟩,⟨Z1176,Z4122,Z1176,Z1176⟩,Z1745,(R u110 Z2474 110)⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1372,(R u70 Z1944 70),Z2663⟩,⟨⟨(R u65 Z834 65),Z3953,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u26 Z1493 26),(R (R (R Z2138 u46 46) u58 58) u170 170),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u119 Z2847 119),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z896 u90 90),Z3977,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1535,(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3211,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4069,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,(R u110 Z2379 110)⟩,⟨⟨Z538,Z3427,Z538,Z538⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z4154 u51 51),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R Z1820 u164 164),Z2537⟩,⟨⟨(R u71 Z717 71),Z3900,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1393 60),(R u119 (R u71 Z2000 71) 119),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u119 Z2886 119),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z3997,Z945,Z945⟩,Z1555,(R u60 Z2237 60)⟩,⟨⟨(R u1 Z382 1),Z3292,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1681 65),Z2396⟩,⟨⟨Z590,Z3501,Z590,Z590⟩,(R u26 Z1275 26),Z1851,Z2579⟩,⟨⟨Z758,Z3918,Z758,Z758⟩,(R Z1449 u157 157),Z2038,Z2756⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2932 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4015,Z979,Z979⟩,Z1575,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨(R u26 Z431 26),Z3319,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u71 Z1142 71),(R Z4107 u51 51),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1718,(R Z2434 u107 107)⟩,⟨⟨(R Z630 u69 69),Z3606,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1350,(R Z1902 u69 69),(R u119 Z2627 119)⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),(R u57 (R u43 Z2078 43) 57),Z2778⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z3040 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4035,Z1004,Z1004⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2357 110)⟩,⟨⟨(R u43 Z490 43),Z3376,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨Z1186,Z4135,Z1186,Z1186⟩,(R u43 Z1757 43),Z2486⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3668,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u26 Z1376 26),(R u70 Z1950 70),(R u60 Z2667 60)⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,(R u26 Z1499 26),(R (R (R Z2143 u46 46) u58 58) u170 170),Z2801⟩⟩⟩,⟨⟨⟨⟨Z35,(R u119 Z2854 119),Z35,Z35⟩,⟨Z903,Z3981,Z903,Z903⟩,Z1539,(R u43 Z2225 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4073,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R u43 Z2383 43)⟩,⟨⟨(R Z553 u140 140),Z3445,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1231 57),Z4160,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,Z2548⟩,⟨⟨(R u71 Z726 71),Z3904,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1407,Z2011,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u119 Z2890 119),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4001,Z951,Z951⟩,Z1561,(R u60 Z2242 60)⟩,⟨⟨(R u65 Z399 65),Z3299,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4093,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2406⟩,⟨⟨(R Z602 u5 5),Z3522,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1286 26),Z1869,Z2583⟩,⟨⟨Z768,Z3924,Z768,Z768⟩,(R (R Z1454 u61 61) u157 157),Z2048,Z2760⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2937 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z4020,Z986,Z986⟩,Z1581,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u26 Z440 26),Z3323,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1150 71),Z4112,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3613,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1360,(R u6 Z1915 6),(R u119 Z2639 119)⟩,⟨⟨(R u1 Z808 1),Z3943,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,(R u121 Z2096 121),Z2785⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4040,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1621,(R u110 Z2361 110)⟩,⟨⟨Z503,Z3384,Z503,Z503⟩,⟨Z1196,Z4140,Z1196,Z1196⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,Z1380,(R u7 Z1965 7),Z2679⟩,⟨⟨(R u26 Z854 26),Z3963,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1510,(R u110 Z2154 110),(R u119 Z2834 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311898 ok2311898)
