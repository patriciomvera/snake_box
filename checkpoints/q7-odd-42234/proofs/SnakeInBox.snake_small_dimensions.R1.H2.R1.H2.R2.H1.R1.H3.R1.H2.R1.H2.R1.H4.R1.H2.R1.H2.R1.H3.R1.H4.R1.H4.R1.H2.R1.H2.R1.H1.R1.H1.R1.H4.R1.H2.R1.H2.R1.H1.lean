import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2464240 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735759) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 11274616839) (lf 3422855203) (lf 3422855203)) (lf 103366643761306) (lf 712787)) (node (node (lf 647175) (lf 1007707) (lf 647175) (lf 647175)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (lf 9371806279240076607646) (lf 9150593986187843141784)) (node (node (lf 118207768879251) (lf 3260687) (lf 118207768879251) (lf 118207768879251)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 1876069)) (node (node (lf 1946378261) (lf 3244369) (lf 1946378261) (lf 1946378261)) (lf 30239992635415) (lf 129207314800843) (lf 132506789404841))) (node (node (node (lf 1089541) (lf 62129856716849) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 15033171975) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115557138605) (lf 52232641470487)) (node (node (lf 139273) (lf 69827176546366) (lf 139273) (lf 139273)) (node (lf 128105521160359) (lf 105564391079976) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 123160135155868)) (node (node (lf 48930482233365) (lf 3178785) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819226795) (lf 136352864600136) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 15369543845)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515577) (lf 14832771277) (lf 9150666052578913616040))) (node (node (node (lf 1368199) (lf 141303419347153) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 5973401673)) (node (node (lf 3422773267) (lf 141303956250849) (lf 3422773267) (lf 3422773267)) (node (lf 1342104577880981547) (lf 14631207002) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1597507) (lf 69825364451359)) (node (node (lf 119307280490633) (lf 3309867) (lf 119307280490633) (lf 119307280490633)) (node (lf 91882494649641645491191824) (lf 139652607492186) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 114912455614661) (lf 130857454854310)) (node (node (lf 10671579287) (lf 12214255621) (lf 10671579287) (lf 10671579287)) (lf 106115288719529) (lf 7449862223) (lf 7315693645))) (node (node (node (lf 630829) (lf 811091) (lf 630829) (lf 630829)) (node (lf 100617059377319) (lf 15033171985) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 53332287234073)) (node (node (lf 810733704834072708) (lf 3293443) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3288703013) (lf 15704965174) (lf 3288703013) (lf 3288703013)) (lf 5167947843) (lf 141302345474257)) (node (node (lf 10404369013426366930962) (lf 3309887) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3959873587) (lf 16108044400) (lf 3959873587) (lf 3959873587)) (lf 8560226109437932765320) (lf 66528037642341)) (node (node (lf 106113677910173) (lf 15435874309) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405299277976) (lf 101553310987325458780586000) (lf 62129856897103)))) (node (node (node (node (lf 548899) (lf 131407411994799) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 12214255623) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 6107619411)) (node (node (lf 9961593105864873607174) (lf 8255135803) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128457) (lf 117657945423896) (lf 57727649128457) (lf 57727649128457)) (lf 35738222010401) (lf 549490837693284378)) (node (node (lf 100615985488019) (lf 3195157) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 59930430971941)) (node (node (lf 4093878293) (lf 3244383) (lf 4093878293) (lf 4093878293)) (lf 252231819058266134) (lf 1053962173398221003) (lf 136905372803301))) (node (node (node (lf 565253) (lf 508967238012370992) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 864795044787617948) (lf 3468384250458863616022)) (node (node (lf 1187977) (lf 17181958382) (lf 1187977) (lf 1187977)) (node (lf 128104447385737) (lf 123156577386536) (lf 128104447385737) (lf 128104447385737)) (lf 106115557105825) (lf 53332690034767)) (node (node (lf 3246879176145877778440) (lf 3326241) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 16040583343) (lf 125358687682646) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 61029808365639)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 31339772715033) (lf 15906611405) (lf 131407411765419))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 66526963769431)) (node (node (lf 10403111059) (lf 1157564758855909600) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498147) (lf 1917108) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030849709) (lf 131956428636256) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035271) (lf 130857387475110)) (node (node (lf 1318945) (lf 12885426181) (lf 1318945) (lf 1318945)) (lf 136901614297257) (lf 13893198023) (lf 132507057873101))) (node (node (node (lf 1679505) (lf 2040037) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 15435874321) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 136904298930391)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315234853) (lf 105565599039546) (lf 7315234853) (lf 7315234853)) (lf 6778593349) (lf 141302345441441)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (lf 1663051) (lf 66527500738601)) (node (node (lf 123708011454623) (lf 16107044869) (lf 123708011454623) (lf 123708011454623)) (lf 33539064487963) (lf 132505178595533) (lf 69826438291535)))) (node (node (node (node (lf 1597573) (lf 140203773452463) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 12885426183) (lf 11476967587) (lf 11476967587)) (lf 4362575917) (lf 6107586579)) (node (node (lf 1302663) (lf 999484) (lf 1302663) (lf 1302663)) (node (lf 3837174995301750308872) (lf 126454038577176) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666468384) (lf 14765744330)) (node (node (lf 6715326495144419672198) (lf 3162391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243495) (lf 139650862661696) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 468429893160960036)) (node (node (lf 12684861595) (lf 3195245) (lf 12684861595) (lf 12684861595)) (lf 105015777091735) (lf 5436448837) (lf 136905372803273))) (node (node (node (lf 1613957) (lf 132507192107185) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 16107044871) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 119311441649815)) (node (node (lf 1204243) (lf 140754603065534) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197695649) (lf 69825498701911)) (node (node (lf 101715094462613) (lf 3309861) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 136353804124246) (lf 62125695688745) (lf 62125695688745)) (lf 8486466157489704943750) (lf 495453140528414790)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 66524816023593) (lf 5436465223) (lf 129758144315562))) (node (node (node (lf 6198790635083801870468) (lf 9445818464107210014896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540137507) (lf 12885426193) (lf 56628540137507) (lf 56628540137507)) (lf 96111964126363120197550110) (lf 66526426882073)) (node (node (lf 1946329107) (lf 1157561459784024256) (lf 1946329107) (lf 1946329107)) (node (lf 129205167055019) (lf 102266795671606) (lf 129205167055019) (lf 129205167055019)) (lf 3615931174303144902723) (lf 53332689952801)) (node (node (lf 1269787) (lf 3309875) (lf 1269787) (lf 1269787)) (node (lf 106114751766697) (lf 15705342052) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147913) (lf 57731273498697)) (node (node (lf 35736342732825) (lf 14362001413) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 1712209) (lf 132507057823949))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 8486285992611741450374) (lf 16107044881) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866527) (lf 136903762043033)) (node (node (lf 30238650327059) (lf 3195149) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 1153045214430625952)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 113813212455107) (lf 62129453998121)) (node (node (lf 123708011454617) (lf 17046683653) (lf 123708011454617) (lf 123708011454617)) (lf 4501275802401721630746) (lf 123709085556937) (lf 13503584176538181550126)))) (node (node (node (node (lf 1335443) (lf 9372022478413690945710) (lf 1335443) (lf 1335443)) (node (lf 24741763391523) (lf 14362001415) (lf 24741763391523) (lf 24741763391523)) (lf 106115557187757) (lf 48384015106068)) (node (node (lf 1695903) (lf 69827243663423) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 14698496154)) (node (node (lf 18143619768341) (lf 3162395) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 15638241477)) (node (node (lf 14832378013) (lf 3211631) (lf 14832378013) (lf 14832378013)) (lf 104465954168982) (lf 13758980293) (lf 9150666052579048063176))) (node (node (node (lf 319495) (lf 141303419363537) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211759) (lf 118761685827734)) (node (node (lf 5570207763) (lf 141304358969537) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123400) (lf 12483723322) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545760) (lf 52232909938767)) (node (node (lf 119307280507017) (lf 3309863) (lf 119307280507017) (lf 119307280507017)) (node (lf 62126769446957) (lf 126458467762266) (lf 62126769446957) (lf 62126769446957)) (lf 3837319128084159971396) (lf 131407277777095)) (node (node (lf 3468267126628559306774) (lf 11274616837) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288719541) (lf 6375989323) (lf 62129722662989))) (node (node (node (lf 368657) (lf 9445818463007429755056) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 14362001425) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405487) (lf 8120901705)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 53332220182560)) (node (node (lf 50031738740763) (lf 3178813) (lf 50031738740763) (lf 50031738740763)) (node (lf 7084346957107568115856) (lf 15705358438) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595131529) (lf 62129454243881)) (node (node (lf 87045020344130017658339344) (lf 15033171973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433594024) (lf 53331750395977) (lf 1067481769849749676))) (node (node (node (lf 253969) (lf 16712016089) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 17046683665) (lf 1384489) (lf 1384489)) (lf 9371810785588751548590) (lf 136903761928345)) (node (node (lf 84023517438318590189256710) (lf 3326221) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 3195211) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930791) (lf 129206375243971) (lf 128108608659657)) (node (node (lf 8265006124671490523280) (lf 1105937) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911211163) (lf 8265082710607389065360) (lf 132507192090799))))) (node (node (node (node (node (lf 548869) (lf 140203907735727) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 104466155389082) (lf 745555)) (node (node (lf 385055) (lf 1007675) (lf 385055) (lf 385055)) (node (lf 31338833174537) (lf 102264782405656) (lf 31338833174537) (lf 31338833174537)) (lf 1581121) (lf 1117015867454455960)) (node (node (lf 100615985504407) (lf 3293455) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 59930162520133)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (lf 34638307581975) (lf 129207314768067) (lf 136904835915977))) (node (node (node (lf 73733) (lf 62129722695761) (lf 73733) (lf 73733)) (node (lf 10773348923200854310916) (lf 15033491552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557138589) (lf 47834326425623)) (node (node (lf 270353) (lf 69827176415294) (lf 270353) (lf 270353)) (node (lf 97318121808009) (lf 109962437656616) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744817) (lf 121510666272924)) (node (node (lf 2066179465188917542920) (lf 3211553) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 16040452267) (lf 139651399532616) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 1062977070777794724)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 15906513101) (lf 131407546245323))) (node (node (node (lf 1630343) (lf 141303419347121) (lf 1630343) (lf 1630343)) (node (lf 25841275035683) (lf 11275477032) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148527) (lf 8120901719)) (node (node (lf 3025491222364862709779) (lf 141303956250817) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102816082665643) (lf 15033860192) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 119309428007061) (lf 3178801) (lf 119309428007061) (lf 119309428007061)) (node (lf 91882494649641645356941328) (lf 125359358771296) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119310502125765) (lf 1071984270166769830)) (node (node (lf 12819095707) (lf 12214902838) (lf 12819095707) (lf 12819095707)) (lf 106115288719513) (lf 14027448523) (lf 7315693613))) (node (node (node (lf 9887797121271134814212) (lf 811059) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 15033573472) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 66526963769369)) (node (node (lf 810733705035423876) (lf 3326211) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4094042157) (lf 131953610063926) (lf 4094042157) (lf 4094042157)) (lf 6778560579) (lf 123709890896033)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405347) (lf 16644915320) (lf 3691405347) (lf 3691405347)) (lf 8560262138234951729288) (lf 62129454227529)) (node (node (lf 123705863954589) (lf 15436128358) (lf 123705863954589) (lf 123705863954589)) (lf 1531963) (lf 101553901283135817486237712) (lf 62129856897071)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485263) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 12214919222) (lf 3422904355) (lf 3422904355)) (lf 4362575931) (lf 5839151171)) (node (node (lf 1302673) (lf 8255283261) (lf 1302673) (lf 1302673)) (node (lf 3837174995301750325284) (lf 119856968712216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738221944865) (lf 549490837693218842)) (node (node (lf 118208171532435) (lf 3227925) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449485359) (lf 15705047104) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 270233571774644244) (lf 3318163) (lf 270233571774644244) (lf 270233571774644244)) (lf 279253966913847318) (lf 1053962173263995074) (lf 132506789388489))) (node (node (node (lf 1122437) (lf 508966138500743216) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 423386749323591702)) (node (node (lf 1319057) (lf 140754603065534) (lf 1319057) (lf 1319057)) (node (lf 101716705222793) (lf 125355600674856) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728433) (lf 69825498701915)) (node (node (lf 3246879176145877762056) (lf 3178789) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 8781505959783715651750) (lf 126458199326806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 6375612447) (lf 1106053) (lf 6375612447) (lf 6375612447)) (lf 66524279136297) (lf 8707854109071898132676) (lf 130857723322570))) (node (node (node (lf 79791760533807327459983364) (lf 132506789224625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 53332287348761)) (node (node (lf 84672462880915) (lf 1157564758855909568) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167038635) (lf 16107602032) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 105785658223678075989245982)) (node (node (lf 7969822186296669536392) (lf 3162419) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614601) (lf 1908841)) (node (node (lf 35736342749209) (lf 12885991488) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297241) (lf 16040714443) (lf 132507057873069))) (node (node (node (lf 1286277) (lf 2039989) (lf 1286277) (lf 1286277)) (node (lf 127005875298467) (lf 15436226662) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 123709622509721)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 6778626117) (lf 1153045214430691536)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (node (lf 11289668611578869858322) (lf 139654620758136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 50032947060803) (lf 57731139051561)) (node (node (lf 106113677893785) (lf 16107217008) (lf 106113677893785) (lf 106113677893785)) (lf 4501284810151336230954) (lf 123709085573321) (lf 69826438291503)))) (node (node (node (node (lf 1204359) (lf 8855513644349823500462) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 12886007872) (lf 11476983971) (lf 11476983971)) (lf 4362575901) (lf 5570600981)) (node (node (lf 1433735) (lf 8188166204) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 15704719384) (lf 97318121824421) (lf 97318121824421)) (lf 292768064398032928) (lf 120960977551514)) (node (node (lf 7895918115861830975622) (lf 3211543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 98531217785703672605851654) (lf 486445941139210276)) (node (node (lf 14832345243) (lf 3309933) (lf 14832345243) (lf 14832345243)) (lf 101717107859607) (lf 7315529805) (lf 136905372803241))) (node (node (node (lf 1105927) (lf 141303419363561) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 14497276102)) (node (node (lf 1543675923) (lf 17114710206) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 136350717116456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197630113) (lf 53332690001951)) (node (node (lf 119307280507029) (lf 3326245) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 139652339056726) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 495453140528414758)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 66524816023577) (lf 6376005711) (lf 130857655943338))) (node (node (node (lf 7379382255801213173892) (lf 8892402629997261095088) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 12886089792) (lf 56628540203047) (lf 56628540203047)) (lf 96114251527134608856825886) (lf 6510288969)) (node (node (lf 1946361877) (lf 3162371) (lf 1946361877) (lf 1946361877)) (node (lf 129205167022243) (lf 105565330604086) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 53332622901328)) (node (node (lf 32437539397651) (lf 3178809) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013061) (lf 57731273498665)) (node (node (lf 53328528777241) (lf 14362386518) (lf 53328528777241) (lf 53328528777241)) (lf 101716973658265) (lf 53331750412361) (lf 132507057823917))) (node (node (node (lf 1679517) (lf 17249018089) (lf 1679517) (lf 1679517)) (node (lf 8486322021408760414342) (lf 16107315312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833775) (lf 136904298930377)) (node (node (lf 47832446984211) (lf 3244301) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 1153045214162190496)) (node (node (lf 120409073901723) (lf 3260743) (lf 120409073901723) (lf 120409073901723)) (lf 12148056213) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4501284809600976371738) (lf 132505178579145) (lf 132507192090855)))) (node (node (node (node (lf 1597587) (lf 1974385) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 14362402902) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 5503483924)) (node (node (lf 1695919) (lf 69827243532351) (lf 1695919) (lf 1695919)) (node (lf 101716705222823) (lf 12080971816) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744829) (lf 123709890977997)) (node (node (lf 13745439023113) (lf 3195163) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (lf 127007083520195) (lf 15638241445)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 101167352037526) (lf 14832738507) (lf 9150666052579048063144))) (node (node (node (lf 581639) (lf 132507191877809) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211743) (lf 14430027926)) (node (node (lf 1812127763) (lf 141304358904033) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 12886376512) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595480224) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 3326247) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446953) (lf 15705260122) (lf 62126769446953) (lf 62126769446953)) (lf 3837319124235667931144) (lf 128108608413863)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 7449731147) (lf 62129722662957))) (node (node (node (lf 630801) (lf 1007715) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 5973286937)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703019) (lf 123157516910646) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 123709890961617)) (node (node (lf 50031738707987) (lf 3277117) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855234388183685070992) (lf 131956831289446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668971721) (lf 66527500755017)) (node (node (lf 87046200935750735069642768) (lf 15033475168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150449853405433594008) (lf 62127843418185) (lf 1080994217999302828))) (node (node (node (lf 385041) (lf 16711884985) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 17046839422) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548574) (lf 1117015867454570696)) (node (node (lf 84023517546408279781031942) (lf 3162383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 1026930679425286276) (lf 6778806307)) (node (node (lf 981886983952629915) (lf 3342667) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638441930775) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 8855378520966094717072) (lf 140203907735783))))) (node (node (node (node (node (lf 286739) (lf 140203773485287) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1474567) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 680003)) (node (node (lf 647199) (lf 8523833435) (lf 647199) (lf 647199)) (node (lf 31339370061861) (lf 105563317338136) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260913) (lf 1794139)) (node (node (lf 118208171548823) (lf 3326223) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 55531981545509)) (node (node (lf 2214830101) (lf 3162463) (lf 2214830101) (lf 2214830101)) (lf 279253966913945638) (lf 981897982156300482) (lf 136904835915945))) (node (node (node (lf 172037) (lf 508967238281003088) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 864795044787683500) (lf 52232641372183)) (node (node (lf 401425) (lf 69826371108926) (lf 401425) (lf 401425)) (node (lf 128104984289445) (lf 117659019165736) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744801) (lf 123160135041180)) (node (node (lf 3246879176145877778452) (lf 3277089) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 1892455)) (node (node (lf 2214846491) (lf 3219847) (lf 2214846491) (lf 2214846491)) (lf 35737953558553) (lf 14832738501) (lf 131407546245291))) (node (node (node (lf 1122313) (lf 132507057660081) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 1474577) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 5973401625)) (node (node (lf 10134659219) (lf 141303956119745) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 15302295652) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 14027448519) (lf 13429734148748914294828))) (node (node (node (lf 1286289) (lf 679987) (lf 1286289) (lf 1286289)) (node (lf 127005875314855) (lf 15301640209) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 66526426767385)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 136351656640566) (lf 7315267629) (lf 7315267629)) (lf 5167980613) (lf 141302345474209)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 17047568510) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 106113677910169) (lf 1916933) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399027) (lf 101553901350691461298487312) (lf 69826572574799)))) (node (node (node (node (lf 1204357) (lf 140203773485231) (lf 1204357) (lf 1204357)) (node (lf 3615787041520735256611) (lf 12482723847) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4094124077) (lf 5839151123)) (node (node (lf 1433745) (lf 999532) (lf 1433745) (lf 1433745)) (node (lf 3837174991453258285064) (lf 123155503644696) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666533936) (lf 549489187821797402)) (node (node (lf 118209782145171) (lf 3277077) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243499) (lf 131954281152576) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 3342687) (lf 10805813403) (lf 10805813403)) (lf 279253416822489110) (lf 1679437) (lf 132506789388457))) (node (node (node (lf 1220741) (lf 141303419363565) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 1916935) (lf 125905692565667) (lf 125905692565667)) (lf 864795044384964764) (lf 396364601467912214)) (node (node (lf 1450129) (lf 17181958334) (lf 1450129) (lf 1450129)) (node (lf 128105521225897) (lf 126455112319016) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728417) (lf 53332690034719)) (node (node (lf 88520954929301) (lf 3195173) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 15705227350) (lf 1450033) (lf 1450033)) (lf 8486430125394151096454) (lf 56631493189671)) (node (node (lf 2080595991) (lf 139269) (lf 2080595991) (lf 2080595991)) (lf 66524279136281) (lf 1695823) (lf 130857723322538))) (node (node (node (lf 79791760605864921497911300) (lf 141303419117745) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 66526426882121)) (node (node (lf 1220629) (lf 1157564758855778496) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 16644472952) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3227955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030849705) (lf 139653010145376) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906183) (lf 62129454243941)) (node (node (lf 53328528793625) (lf 13422362629) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703145) (lf 16040714439) (lf 130307900350669))) (node (node (node (lf 1417349) (lf 1876149) (lf 1417349) (lf 1417349)) (node (lf 127005875364007) (lf 1916945) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 136903762043081)) (node (node (lf 47830836387863) (lf 3293449) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 1013430876934635680)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (lf 12685090997) (lf 1486230763086635074) (lf 66528037642313)) (node (node (lf 123705863938201) (lf 16643981317) (lf 123705863938201) (lf 123705863938201)) (lf 4501284810151336230938) (lf 132505178595529) (lf 13503521126143398363182)))) (node (node (node (node (lf 1335431) (lf 9372026984762365821102) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 13422362631) (lf 93469629776035) (lf 93469629776035)) (lf 11658630518499585654812) (lf 5906251844)) (node (node (lf 1695879) (lf 884796) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 131951596797976) (lf 101716168335525) (lf 101716168335525)) (lf 292766964886405152) (lf 14765744282)) (node (node (lf 7896026205551422750854) (lf 3227927) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 98531217821735768159698950) (lf 15906709733)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 7315497029) (lf 132506789159081))) (node (node (node (lf 73735) (lf 132507192074449) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 14497276054)) (node (node (lf 1812111379) (lf 141304358969585) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 69825498701903)) (node (node (lf 88520954929289) (lf 3162407) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416605737) (lf 123159932829786) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 468430992672604198)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 66524279021593) (lf 7449747535) (lf 1941613))) (node (node (node (lf 7379454313395251101828) (lf 9445818464107209818288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 13422362641) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251522628260181950494) (lf 8120967257)) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 837765199746654370) (lf 109963377180726) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 53332622901280)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 66528037642343)) (node (node (lf 53330676293661) (lf 14630469637) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280857) (lf 62127843434569) (lf 1080994218402152652))) (node (node (node (lf 1679533) (lf 17249018073) (lf 1679533) (lf 1679533)) (node (lf 8486322024707362447494) (lf 16643981329) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833759) (lf 123709622395033)) (node (node (lf 47832447049751) (lf 3260685) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 9445746396616225063072)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 8264866511433774596240) (lf 139271) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559979) (lf 132506252353741) (lf 140203907735787)))) (node (node (node (node (lf 1597603) (lf 62129856946257) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 14630469639) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665325) (lf 5906137108)) (node (node (lf 927837191354318982) (lf 69826438225983) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824393) (lf 100066832859176) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 18143619768329) (lf 3244315) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 15705112648) (lf 16040468655) (lf 16040468655)) (lf 118211393167559) (lf 15906676901)) (node (node (lf 14832345237) (lf 3309935) (lf 14832345237) (lf 14832345237)) (lf 855785096552431766) (lf 15906480331) (lf 9150634525732254580904))) (node (node (node (lf 1122439) (lf 141303419347177) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 10200743953) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956087) (lf 1777753)) (node (node (lf 3422740499) (lf 141304358904001) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 13423247432) (lf 1400875) (lf 1400875)) (lf 9445602264933327044768) (lf 52232909938719)) (node (node (lf 88520954912905) (lf 3162411) (lf 88520954912905) (lf 88520954912905)) (node (lf 91880723694654925561987088) (lf 131956025983066) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 3837319128084159971336) (lf 131407143297191)) (node (node (lf 10805829783) (lf 1474565) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 6375989319) (lf 7584194637))) (node (node (node (lf 368669) (lf 1007699) (lf 368669) (lf 368669)) (node (lf 100616656707747) (lf 14630469649) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 8120901657)) (node (node (lf 99516339658901) (lf 3260675) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009387) (lf 125356540198966) (lf 4094009387) (lf 4094009387)) (lf 4899512387) (lf 141302345474265)) (node (node (lf 10404224882845128286226) (lf 3162431) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827497320592) (lf 136354877866086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769540) (lf 66527500754985)) (node (node (lf 87046201075363972919820304) (lf 15301640197) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9150418326558640242840) (lf 62128917192781) (lf 1957999))) (node (node (node (lf 647185) (lf 1153058409375531192) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588751483038) (lf 1117015867454570648)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 6913024067)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 120410416439491) (lf 136905372803303)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 8855446076609906966672) (lf 132507192058063))))) (node (node (node (node (node (lf 548883) (lf 131407411994831) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 1474695) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 679955)) (node (node (lf 647215) (lf 8523833403) (lf 647215) (lf 647215)) (node (lf 26940786647049) (lf 109961363914776) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260897) (lf 549490837693284426)) (node (node (lf 118209782161559) (lf 3178773) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (lf 47834058006599) (lf 59930430971973)) (node (node (lf 4093911069) (lf 3211615) (lf 4093911069) (lf 4093911069)) (lf 279253966913945622) (lf 1053955576194228418) (lf 128108608430249))) (node (node (node (lf 303109) (lf 508967238281003056) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 864795044787683484) (lf 423386749323591750)) (node (node (lf 663569) (lf 141304358887615) (lf 663569) (lf 663569)) (node (lf 128105521160357) (lf 119858042454056) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728441) (lf 53332690034775)) (node (node (lf 3246879172297385738248) (lf 3293473) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 16040452263) (lf 123159664394326) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 61029942616135)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 66524816023607) (lf 15906480325) (lf 130307900137643))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 1474705) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 53332287348809)) (node (node (lf 10403094675) (lf 141303419248833) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 15436513382) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 3244337) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783085) (lf 15705309280) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 1071984270166769830)) (node (node (lf 855771900802187414) (lf 12483338298) (lf 855771900802187414) (lf 855771900802187414)) (lf 101717107875993) (lf 16040730831) (lf 132507057873125))) (node (node (node (lf 1417361) (lf 67076786634802) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 15302008932) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 123709622509769)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009381) (lf 139650191573046) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 123709622460577)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 136355548954736) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 123705863954585) (lf 1917061) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399003) (lf 114912858317001) (lf 69826572574767)))) (node (node (node (node (lf 1335429) (lf 140203773452495) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 4094124061) (lf 6107586627)) (node (node (lf 1695889) (lf 8188166204) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750325256) (lf 125354526933016) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533920) (lf 121510733373595)) (node (node (lf 118209782210711) (lf 3326229) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468971) (lf 136352327729216) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 3178861) (lf 10537361557) (lf 10537361557)) (lf 105015777091751) (lf 7315497035) (lf 128108474212521))) (node (node (node (lf 1351813) (lf 132507192107217) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 1917063) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 423386749323493398)) (node (node (lf 1712273) (lf 140754603065534) (lf 1712273) (lf 1712273)) (node (lf 128104984289417) (lf 15704850472) (lf 128104984289417) (lf 128104984289417)) (lf 106115288670369) (lf 53332690001999)) (node (node (lf 84122774184073) (lf 3227941) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 131955757547606) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489772093574) (lf 61029808136231)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 5436465227) (lf 1071986469458493610))) (node (node (node (lf 110512261243017) (lf 9445818464107210014928) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 12483436602) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672799) (lf 48934106505241)) (node (node (lf 1677893651) (lf 1157564758318907584) (lf 1677893651) (lf 1677893651)) (node (lf 129204361715875) (lf 17047126142) (lf 129204361715875) (lf 129204361715875)) (lf 5570650179) (lf 53332690018385)) (node (node (lf 7969822190145161560200) (lf 3277107) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125705) (lf 66527500755045)) (node (node (lf 53330676293663) (lf 13422862408) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 1071971074416656582) (lf 130307900350637))) (node (node (node (lf 1679493) (lf 16644866228) (lf 1679493) (lf 1679493)) (node (lf 6715398561535624495238) (lf 1917073) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 119311441666201)) (node (node (lf 47832447000599) (lf 3178765) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 1153045214430691488)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (lf 12416622757) (lf 1486237360290627659) (lf 66528037642281)) (node (node (lf 123708011454621) (lf 16644087928) (lf 123708011454621) (lf 123708011454621)) (lf 4501284810151336165402) (lf 132506252353743) (lf 13503584177088541343790)))) (node (node (node (node (lf 1597575) (lf 9372026984762097385646) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 13422878792) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 5906251796)) (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 92919941079177) (lf 136349643374616) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 120960977551514)) (node (node (lf 1253401) (lf 3277079) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 123158724870216) (lf 11879702699) (lf 11879702699)) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 12684894365) (lf 3162479) (lf 12684894365) (lf 12684894365)) (lf 104465954168998) (lf 14027432139) (lf 136904835670185))) (node (node (node (lf 188423) (lf 132507192074417) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 16644104312) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 118761685827734)) (node (node (lf 3422724115) (lf 141304358969569) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 12215287862) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545776) (lf 69825498701855)) (node (node (lf 119307817394327) (lf 3227943) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695672361) (lf 125358956118106) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453641) (lf 495453140528185382)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 11511056563710617518104) (lf 5302214727) (lf 7584194661))) (node (node (node (lf 237585) (lf 9445818464106941382832) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 13422960712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 6510288921)) (node (node (lf 86321931657363) (lf 3195139) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053937981860438178) (lf 117659958689846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 436900846807679008)) (node (node (lf 32437673615379) (lf 3309881) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607913) (lf 139653278580836) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906181) (lf 62129454243913)) (node (node (lf 53330676293657) (lf 14630821978) (lf 53330676293657) (lf 53330676293657)) (lf 106115288604825) (lf 62128917192783) (lf 1080994218402152620))) (node (node (node (lf 918828892453732484) (lf 17249018041) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322024707295297670) (lf 16644186232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7084410014100092207262) (lf 136904298930329)) (node (node (lf 84022336846697872777953286) (lf 3293453) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685025453) (lf 15704997946) (lf 12685025453) (lf 12685025453)) (lf 918844288368394372) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 8265006124671624741008) (lf 1187847) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105016045559963) (lf 132506252353737) (lf 132507192090831)))) (node (node (node (node (lf 873787397950718084) (lf 62129856946225) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 1761367)) (node (node (lf 1187857) (lf 69827176546398) (lf 1187857) (lf 1187857)) (node (lf 128104984289447) (lf 102265856147496) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 123160135155916)) (node (node (lf 18143619751945) (lf 3277083) (lf 18143619751945) (lf 18143619751945)) (node (lf 11745452199) (lf 131954818023496) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3342703) (lf 14832607389) (lf 14832607389)) (lf 104465886920854) (lf 14027432133) (lf 9150666052579047833768))) (node (node (node (lf 1237127) (lf 132507057856721) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 10201735192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 6510288983)) (node (node (lf 5570224147) (lf 141304358772929) (lf 5570224147) (lf 5570224147)) (node (lf 1342097980676988962) (lf 14362771542) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602263833815416992) (lf 69825364451407)) (node (node (lf 119307817394325) (lf 3260715) (lf 119307817394325) (lf 119307817394325)) (node (lf 91882494582086001678942224) (lf 136354072559706) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 3837319128084159954952) (lf 130857454854342)) (node (node (lf 12819112095) (lf 1474693) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 7449731143) (lf 7584194605))) (node (node (node (lf 630813) (lf 1007667) (lf 630813) (lf 630813)) (node (lf 127004935774371) (lf 14630920282) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 66526963769417)) (node (node (lf 702645114753925252) (lf 3285391) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 123709890961569)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827497287824) (lf 139653412798566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 88521357631641) (lf 15301910628) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405433495704) (lf 62128917192777) (lf 69826572574823))) (node (node (node (lf 385031) (lf 1040507) (lf 385031) (lf 385031)) (node (lf 26940786663433) (lf 12080840728) (lf 26940786663433) (lf 26940786663433)) (lf 9371810785588483047582) (lf 1117012018962432152)) (node (node (lf 100615582834835) (lf 3244303) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 1026932878649892996) (lf 6913024035)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (lf 34638307680279) (lf 129206509461699) (lf 132506789404873)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 8855446076609906933904) (lf 132507192058031))))))
set_option maxRecDepth 524288 in
private def p2464240 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34d620288909a670934698c33b051d34be280855e9a5b21ac5234d2b83ae1b52694c86d14cd349e3218d258c0218aa691c0ef0c553486072862a9a3f0cec4134d1d89d2185268dc7dd10a5346630086149a2f1f743984d15815a02a41e48cc09a2714042b04cd9815a02a41d083ad19b1344613587489a1f09ac3a24d0d8b0e1a62685c6b1113d342630086169a0f0d841c34d058bbe20aa681c0ad01520f2415d4d01815a02a413282b099ff0ee425f4cfd89ce1c3267dc60b11a533e6218838699ef0da44334cf5849a1cd2679c6050c0e2e62678c287025533be3028ced93ee26bc04f80cf01a62e6246bc9a511ad33ae290856099d3075447ec8fd0111339e280862c99cb02bc056806900ce1fec3ec885299c70b9c170849499c3177c4124cdf84821cca66ec7870e7d23be477806299b7117425d4cd9857209945254cd788c633561328cbc99a71e1c1da8a4291ab1d9c66448d391aa234a668c42f080a12ea667ca67199b21b45234ccb8a16189a664c4e90e19331e04487ed1206262c4ce4977934625da213c4d50b3213f2212c42700e21092662c87f112131562fa8c5499870f04660c265057132fe3ff82690e8132f61e08396991714a46454cbb8b521f6265cc5a509ed32de2938cb70e7e18ec3ff87fd021e027265bc01d0a4e1cfc3a287ff04dd32d62d284fc99671ffc42b4cb180ce01a405787d910b132be023812a995b18d42a3863a9163119440188b0995720042f688569953118c4564ca787ae07c40a64ca58cea1bca651c51f0e7d32863bf8740993f22144514c9d86ae12da64dc9d1193332145f14c9784c60ae418e8740992b22146384c93844e324612d82b6991f09741cd4c8d8a3a18e2645c7fd0e7d32263ee889e990f09043a44c858c863062641c26b07353206280874898cb319431e8c5898ff111c6114c7d8616124a632cc6518f630644e84c7b81ca18d2632cbe301ca190c6324c79887a228263bc2410e812f163fa8bc498eb1ac46384c738fbe227a638c43d114531be11a82b698db0224228895f9202266c4af4c6b8a161cc2619c5b3186531a61e68c1a98030f346004985934626125e9cbd318b1319e1e68357096924164c688e5811223944824c658c6a2742410c8a50926208436b4c638c121a9c3444c6182ea1a6262cc029004a18725e9cbd318b1317e3e8807698bb1f1c4294c5b8fd2227a62cc65d13d9315e35a88a498ab1f4442c4c5388c6301a628c6f710cd313e3ef8c4d8dee1cc2625c6f70e69312622b8398988f09943a04c4588da0ff2621c80f11513106290873e987f1fac4504c3d84ca2ff261dc241073d30e6192809c986f14043984c358d6a1b5c619c5b5113d30c63338634985f0eb40954c2d8a4218e2615c40507f930a61b083849233268c48c4c2791461704450491b934a246a612c7b70e9a2f32611c6b11145308621788a2983f189c2df889e983b1f9444f4c1b86ae12f260cc029004a180430c4c178816224260ac5810d31304e1e0839c98231fec4554c0f8a4e18ea606c2650735302e22e8b9298131aac4514c0787720e62602c3c11807118c1ce4c0186ae12fa5ffc5830d312ff61dd839a97f727745f689e097f3140431d4bf7879a08d41594bf58fbe22825f6c6f717d92fce3ca878f13d22fc63db89dc97df218430c4bed8052009c38848df91be057a5f5c5090e612fa618988a097cf10bc1cf4937934224da5f2c7fb0e8d2f8e5e989ec97c3143c31385c10e612f7e290874497bb23fc4b8c9a112e12f6e30486b90a1e189a5ecc029004a180c30c4bd7917e2f5633386f297a721ac4de493f8052008c5e948df923e237c49f82be97a714ec2d8853e97a31bf43058866979f13a43884bcd8dee1c3a5e3c5cd178d2f2e16987b297931fcc3d94bc7865202725e2c8b511512f0e2c182d3003d2e7e5cf8b469783167434b4bbf849a1cca5dec0f501e62e1a5ddc0cd0c2d2ee60b283fc976f11c44594ba583260ff25cfcb9f174a0b4416982cb14c6288c4ed887f11022d3459a85830b0215ec00f809d00ee2edc0ba8471033e0ff25dbcb9f174a0b4c51189db11022cd42c1801f176b05d434a4bb389c61c325d8c0ef070d2e8e3208614974309341c24b9f97462e845d282cb14c6288c4ed8881166a05cc0b68b9f00ee1a445d7c5a90f552e8634c8ba097571fd44554ba59446298c43f8b4d17562e7c3d98ba511022cd42c0809d175b11bc2014bab90fe2d345d2847108052e965318a2313b62e940c88ba102e62e9c5cf8ba2974f1eb43d982ff0b3a01da5d2ca6314462e840b983fb174a1ecc2c0809d10fe2e9a5d4c32504292e9e2378b4c974b070c5318a23065202744058ba390fe2d325d0c88116692e7e406880b013923c603181db11e2269449148fd91fa2e7603188d991b223c2469c8d300152e6e2c187b09733002c03188d3134623ba5cbc8fb134625f25cac5810d212e4e20b83fc9723111c4504b8f8a4218ca5c6c4e9162d2e2e28b8b898afa13625c3c25104a62e16005808911ae269447e4b8391fa02225c0c4d50f552dfe2908b7d84ca1d125bdcac70eaa2b2a5bccad307622a725bbcb77164e197c5894b778c92193458b4b75956e2dce1d38aba96e32dc45aa8b5d0e9a2d9a5b8cb71169e1d545a94b718e9e1d845ad4b6d96da2dbe32a8643164d2db6598863f1695) (ReplayFast.packedGroup 6 0x38e616983fa9c6f105c4374e318a0238c271ac1bb031a07d2710ce210e6138ce26d8e318ba2157a717c405111d38b63db888e9c571edc4134e298a4618ca713c7c710dd38962bf84d89c47140426c4e2190c218b270fc8c70bee215a6b9cd73113d387620183fb03222e9a70dc417096938664158c5f8f6a1eb23ebc7d318bd1f563ea80750fad25b64d1896c9c2f1bdc3ef87329c2b09941cb4e138eca347a708c361088e0fb2707cb911142383621b8ad288f709ac1cf447988f6025c23c4e0b8a1618ba704c0ef0c5d381e44881870da938162278e038d8a228a327c0ef0c9e18b2700c46b178d37fe3558d549bfb16c431344a7894e126c1cb4dfb8c7e34626fcc74f0e6937de2308df582060e626f9caf708162c2a6f8c5a30bf1332637b8cc89bdf0d846f6c431070937ae30188669bd313a458a4c39808230e26f3c80308de22aa6f2c34d1006215a6f1c6531bc3180c68e4ddf88ea22b26eec1c50c75375e37b8b5891f7268c47d4dd589aa161a6e9c7fb14e52f0e5358dd514f6364c6968a7714ce33bc03389b313f601a46eb87db0c02190c6e9885f1106293c53788050c2e1eb43d588b3019a0fe45e1842f08ba11b40658a53149603946edc3a7070d376645988a908ba23426ebca6b1baa29ec03280690ff622a445d86a49bab29ac6968a7714ce33bc43f86010c86374e30a84e914ae22343db8a731ba31dfc6cf49979346265a6e7c08901ee24044cd89169b9b10bc4594dcb88da0e7a6e4c87f1a1536ae19d882a9af702bc05485010a1635ea6c3c74d0e19357e3e38a6e98bb02bc05687f318b9353e42d888c9a7f189429e4cef99de34a66968a7699df296c6af8cef0c7a18d4083865d147d33be69f8d5f00ca01a43528d8714f621fc446889105d61ed46a78a731b2626cc4fd86dd118e18d43198a53021a041c6b88a3f149e291c69485270a4221b400f8a5714ce07ec27487c10c2a33bc30e4d298a0229ac6d5874f1a5136ae4d989fb1b5629bc3d58bc30f5936ae53587dd0e621bdc6944d3f9b0e29ec43f8d4f14e6364c05780ad0156023403289b313f6023c034888d11221ed46e4840510aa216453588190fba1d2c450842f0976294c6b88d3f149e291c347817507f60b4c436801f14ce1a9437b86f30e62199c28084ff09b1357e6c38a7b1a9e29cc5258dab10fe02bc05680ab111a22443da840510aa1f74450842f087a357a6e4c0af015a1ed46e44dab9496361c53d887f1a9e29cc05780ad00ca01a46e68dab0d4a1b7446386350c66294c0728521087a295c32c888d1b5a0e1c3da87dd10ca214c6d7c6150eea36ba6d5ca4b1b0e29ec6a78a7300ca01a46d5843d1b9537366a78a7300ca01a41d38dcb8d4a231c5294dab9b56039403280690c6a1b743524dab9b0e29ec438808d0116372c529847f119a1b7431a8a4b074e35c4527887f112210145238dab071629ac05680ab015209041268a4307a60ac41b9814e9b97353c539806500d2231c3524dc994de1fcc42a4dc781ca18ea6c3cdc71a9e29cc45d8d869a1b006c0648d0c9b8f019403486a49b7328fc0838a4a9b6f13a429c4d4f9a9e019403486a50dba199c52b8db71b7229aa6e2c87f111936e65378dc11b71370e00d8527022218ea6e0c805115136de3b68ccf1b671bdc3db8cc89a9f353c6d986350c66041c2808a3f1b6e29ac523865d10da299c37b87b70e6a1c344468bcd112a13ac271885d03fa0b9c67686169a2f345c3d54dbf848232f26dbcdb30c6a041c51f86330a42295c3328a4710da299c27487b70c2a218446a4db38c6a36cc53586330a42295c52580ab015236dc1d083ad147e291c32c814f10da03345338dbd89d218726dbca6f01ca292c6db8db994f621fc6dd4db7900a36f26d9ca4b0c6a03946a786331b6629ec6dc8db70fba36f6459842f070e217c6ddcd65199d36e605780ab00ca01a41d386a514a622fc3794db78a021cc437b8cce9b6b0f4c5234db38a02292c05680ab10fe1f7c448873711422e44202824d085e10f45278a431b56294c6d8c3d7096936be2748a669b5b0e1c42f88a09b57022c4fd81111b5303241fe4da7885e124a6d2c1d70db1353e3b68d4f14ad368e28086329b43221444f4c4f8e9a313a6a2c6471a89367e05780ad0f6a36244294d9d84be1d026cdc047051934fe21784371a7d353e05780a90e961d546a785649b33142c2ef85389b2f196430a4d95886e22826c9c06500d21a8a6c8c78b10b1363e1c187369b1b0e1c5de838491ff23fc0444d8b8a1618b26c4c7f314dd361e6b488a89b0b1e345214d83899615b26c0c7dd10a935fe4028a6e99b30ed466c8a429afb006c0ba8d0c9af7157c52b4d798b0629ba6bbc7b70e1935d63048d229ae721743154d719106305a6b5c0af015a35aa6b7c7b51ad221526b6c77f0f1629ac37b8a669ad7215c6b4c7f514dd359e448842f080a12d26b2c7b71119358e2058a4e9ac302ac0548107079605326afc4bb14a5357621783849ab7177c32f86d29ab3140468b4d57890e1b526aac6631a55354e3be88569aa31ed43864d4f8a4229aa6a6c51117bb2f740444d4b815e02a429087830cda15926a4c6f7177d351e3298d458bbe1b4a6a1c107078605326a0c7dd0f5629ba69fc3fd149d34f628086269a7718046654d39815602a41d083b3029a28fa69bc8831121)) (q (ReplayFast.packedGroup 6 0x1232773c2d31c393b962ee85d711f9154e2a9855710a53b8e7718a9d076a2a02771c3ad075629f2770c4d50d2d3b7e1da804705213b765ab876915693b6e191832704293b661698e750f593b5e73a87aa9dab1dfc39f4ed391062bda768c043007e18da766c881167538367068ecc9d9f10dc2238ad29c1b228c7658e0c9d9b2ba46388ad09d873b0c5b04ecb888e228a764cb57156a2d7c57386f719e93b1e419883d0f553b164418eb790fe2bf2756ceb71d591d963b2876f16a9015605480549d871edc5a84ec19686198c5474ebf951603bc56c4eb79d6e2c9c3288a8c9d7b04341cc4ebb9102220c5774eb985da1eb275bc6490cc62a2275ac9fb0c92281a759c8831d632234757c7b715893ab65a58b310c962a5a724cac3157e19245664a3b80e605da51bc04300821d22519c6f7049a28be43387350c47188c1c44a2b8f56288c3ed4a1b8422286a513c58309b1288e3d582f30f65287e0eb83af0929286e1778238942f0d8421883a31741284e10f8bcc941f190469d4a0b8e9e2fb200fc9eb003d281e4e98a0e9407272c50549ff9386281a4fdc9db140527e64f789fe93af27cc4fd49b393ce27e24d3c9cf134d26964df89a4934726dc4d149a193c626824cdc9df133526464dd89909317271c4c5497993ae25e204ec9b3013925ce4d9897292c726c44b1403d805600f2019c9a900652576010895c935700bc724405580560152028c02b00a1014e015805280970284025404981420122026c0a10099012e01a804a809300d4024404d806a013204ec9ab0139005e00b809c802b005404e40138026027200fca33003d283e50d801e9417284c00f4a079416007a501ca23003d27fe51b801e93f728ec00f49f9945e007a4d3ca17003d2696503801e934727fc00f49a19456007a4cdca27003d2646501801e9317283c00f4979943e007a4b9c9fb003d258e4fc801e8127024c00f40918122007a021c043003d0106020801e807b00f400f40338066007a4aec9a7003d025604a801e807f00fc00f406392c6018a005c963001524a64b189289267258c499493b92c624ea487c963121d02264c5808891c3262c47049279316249a476c98b11d923d64cd88f491c7266c47148dd933623724a8c99b12e524064d0890091b7268446d492f934224ba48ac9a11229242e4d0890a91d72684475494f934a26424a6c9a512f124b64d2892c9213269448449039346240a4a5c9a312b924f64d1893c926b268c49a4911934624421b5c94f06d5240e4a5836a920325341b548f992a20daa044c903011123d6480808880c723e403148f391e6018a471c8f500c5002e471800a91c3238400548dd91ba002a46dc8db0015339e1d68ce69c1719347054cc98ea2332265bc017196d2ef601b8bbc970f00e45c34db38eae36ca6e1c0171b8537e637b8df8996302b46584c7f910e31fa70bc74d1c2d38060218e009d570f0c6fb48b1917a22c207cc03701f10d060528340867f029419f4343814a0d0a0ecc0a303b1077605181dc83b7028c0ed4b91910e2e4219ec0a50679088e01382228443009c11040fb806e03ea07bc03701ed095e01c825684ab00e412a425980720962288c03b0a21145601d85148a2700ec28944ed805213b22f0c0a70bc1012e011804a8093008c02445e5814e17922f1c0a70bc50136011804c81ab009406a4e4985de39226f8c0af1be135863388d6098bb1dd462e4cb9806232e268ac7851a2932d60188cb48bff02bc2ff4531808614c2295c0430a5514be021852e8a5b010c29644fb806213ea02ac03d00a917e605785f88bfb02bc2fe45fb815e17ea06fc02d01bd038601680e086b702b41ad4359815a0d621afc0ad06bd07ce05581f283ef02ac0fb4051807a01420fcc0ab03f1014e01e805283eb02ac0fa4bc780862f1a088c03f0221044e01f811284eb010413a426f808209ba08ac03f022913de01884f681c700b4071435d815a0d72139c04104e509de020827684e3010413844fd806213f227cc03109f113fe01884fe847f00bc11f423b805e08ea11ec02f047908e601782389c6b02ac71a4e4b805a392a6eac5991ba9109e018842699cf1944077838b070e09044328ce70e8d3aa6113823105ad3a9e3288d229d4b218c1b182210e1d3a8e0cf86a500ea10b2750c04f02993a7e2c087b09d3b179c2af4e9b8b8a1cfa74cc5290e913a5e37886eb03e219fa74ac5810f553a4e0f584be9d2321442e388589d1f160440387aa9d1b013c2b24e8b8b02173a744c42f1d093a1e3ef8e8590fe2282741c6670c653a06027814e9cff173431d4e7d82e60ff273dc2930e8139e60c684b89cef13c426c4e758f921f2c03b4e7385960fea47dc8fb011139c62ba87aa9cdf0bcc16b4e218a163882736c72f070939ae69a84b49cd3072436c4e67862a0c4c1c24e65889e398e35b88a29cc317243d548f780c6262c47b4e5f8d7618243134e5d90c21c3272dc19d0dd9396642885a310ad395e43f888e9cab148466e495f92be022246bc8d70015394e07285010c71236619e806311b225124b4c9a112d1394618483070709393e20283fa92cf26944b34e4d871221943164e4b818e063c0704e49842208fa723c04f0289391610983fa9c8722044464e41900a22ca71fc7dd116538f612886ff0e6538ee2f18b97972e02226d0c6ab1b41) (ReplayFast.packedGroup 6 0x10dc7ed504191d623ca81fc6d303561b6281ec5dd0b2a209281dc6030c2940e60ea86d4a06f02cc07c503586120a3a808d01103b540ce3008d3ca063221c451502f8c16189a816c3370f7e209a772c0a71dc940ae4c987c4a0531f04813c7c3173940963008626a0471e0c62050219ed604241cc501f816a0fca80ec26d1d563daa80dc6d50da6069c0ec85dd1dfd40660aa8688a02f09046405015808e14ea809c1d9202323d44924ff58ee6011c7fa500f84da1d22806c68b0ad21eaa805c267072d40262df8538a00f011c79fc53d1e7e14fa802c03b006a3c4450a5003849a30a2800c77918813ffe47380490a793ff615e87ac9ff7029c05186d89de70f8c7628ef3159d3fe6206888f05be0faa78bc7e71e2d3fde225844917053fd661985bf0a793fce3e18a129e430d847904fed88be3f827f3c8a30892112c448888d0da63dcc206859311f93f8e1f583ef06d2057a7c6cf271c913bce7c68ac10c062b0c35588a31de622427e1c40d11213e365618fc3159a3e347f388a29f873f0c5618a9b1dea0ec41da8fed14fe2b0c32a8a45140a26f461188a11146309c55f87dd0d6e041c31a863b0cde2244446840d081e1ed47988fe30fd61f9c5638ac9159614a43ba8ff1909e1eac7f7c5970bf13fb6224844b0caa291450289bd1fd72244446840d081e3cc27f4c40b1fb7075c2474fc395862a6c7ed8acd1f1a3f0c4514fe1948e004c00b801513493f0e5618a9b1fb62b34448840f081a22347c688a115861ac455f86b50d6e1ed45228a05137a3f0c5c18fe117393f9e56186b1157e1ad435b888d0f6a2244207840d148a28144de8fe1173a2e0c4508fc38fba1fac3f38ac715922b2c3be8fc29f1b10dc55d8447156e0f14224844b085e291450289bd11222234202840d081e12e40e48f8d0cae3f845ce8b831fcb1ad436a4fe18f8221a45624f8d888e2adc53f8f8d157e1ac431f86d49fb72b0c5228a05137a1954448888d1ae23dcc202840d081e1ed455d8fdb184622844518abf0fba1adc7f08fe31ece1fac3f38ac715922b2c3ba8fc38f56213c6458c411f853d9e32a8b8311f602247d08b9d1286267400280090f7a164c2ca83410fda1b6430e875d1e5e3d9a7f1c7dd148a28144de8ac51d661f047ef8acb173a2af45c187eb1f4e2b1a7f0c88d0caa3dcc4488405081a103c6b88abb1fb6308c55f88a30d6e22843ee8a45140a26f453f8f3106061fac18987e7158e2b245658fe118522ada7f0c7b5148a28144de83e31f462af47ef8ac50eea1d0413587ad10a20bb416a4f319ee623ec7e389210b263cc27efcf7909d21f0410d8fdd99e618527edc7b50caa291450289bd07c610bc225844917062e7427087bd0b2616545658ac90da61b6430a889d039221843038f93097607ec1aa834f05aa1eb43f98ac70eba3f667978732801715b44bd806313ea002a7ebc1ad0176057a7eac04702513f4e0d981a902513f460db86af17053f3e37b87530e210c3618682be9f9b00544c84fcb802a27e205fc62f0c4e02fc07b4fc9816618343154fc7973a3dcc5c14fc58ba61b5a7e1c57b0bf13f0630680bb0c553efe48c88ee9f7b19e43c1887c9f771e4443e4c1f8d86307a7dcc5bf0c4d3ede3618c5a9ee71ad47b94fb589d623f27d9cacb0fbe2b1a7d8c1d714fd3ebe27485010a713eb632a88fb17063e4c30b861509d6138c47780d111ad3eae1268ab69f5313a429d4fa78efe31027d2cf930c293e8e337863501ca041c6838ab69f43195447d8b831f3a3e7e7c986169f3b034c06788ef09c2235a7cdc94d17053e66290863a9f2f14843a44f958df61be446b4f938c0a181c46b4f9191f623fc46d84e111dd3e3e10982d49f1b19c479a4f8b80960a327c4c60116653e1e588843115cd3e160838f7e9f071ac46924f819efa18ea7bfc66f18593df613585291ed53dee05080a505213de6274876b0c2a21845e74f7786160c4c1454f758992219a270c60509c21852781c3871cce3c0c07c4f7398661b4a6b0ca4b147e358452d4f7189d21c4a7b7c7df16113db616487ac9ed7005c00980409ed3011c1474f67823e0a3a7b2c5d91ec7011c29f4f618f723d7e2ee88249ebb0bec11c4f5b8dfa3d6637f8b849eaf14843bf8f558fe61cfa7a9cb450fbe2d227a8c5910db13d3e19688288c27218430987109e9b0f147934f4b8fbe2e427a4c6050c0e234a7a3c76b179d3d162ef86610da53d0e30888da9e8310dc4514f3f8986145279eca69145223f279dc77316313ce60238f3783ae04a279ac1070c693cce30788669e63076436c4f2f8496091c5c24f2d8bb21b4a795c33b09193ca61e18f27820e0e6212cc291051e07f412c4f2592da2592791cb610bbe2c72487c4ed01aa243c4b54f21888e0e1a78fc5cd0a553c766918ae29e371ddc39f4f198b8a17e278bc33110513c56225844911f93c4e48588f29e23177c29e4f0f814e028c36b4f0d96863c2e59486a7166d297e52f8017002600544bc4f0989da002c4b54f07900a2cea0bfc1a7017605fc0ae4f0589c6144a781c91511fd3c060ec8eff91c6249277ec4eb0c293bee56086a7157d3be64a6856c9def2aec1d88a9a9deb2a6c1d58ab69de70f9c3444ef1910e22145774eef910e3832776ceed1dde2cd435d8b269ddf1aac3588b249ddb2d3459986a716813bae2188ee98816))) (q (q (ReplayFast.packedGroup 6 0xfea894c31d06b5449e443844b1cc5315e3f28c569ca3394441451258c863422891c047139d448624981870919447e2c88d18a23b446c24781851a11446e0c48d08a23319bc31a51178022003c00686f7136620144f151158fca1ad444f51138666399c4134c1d8d863072888c263221f0d2c195510d8d4e3512885c26108be0e72884c44d1cce2282883c2d10f59441621e83849b2b221c6ca5103911a440643387030c2943fe2f181d30db130462318c10a1fb3e9c4f150fb838a051287cc1c9028943de4018801013943d67a4892b044143ce3a0831906b143c637c86fb11a543be19d828aa1db1f7c41350eb8df21bec5cc50e98c02191469150e78d763252872c80d13cd438e3fa89e6a1c3027440589e6a1bf217444650dd8f6e007a86dc4eb09c62e6269bcd37138d436631f86011a45435e0e08694a1ab070c23b50d3900a279a777c6b11ddd43463e184111129433e3e787cd00ed433612686fd0712432e07988daa19301cc03887d8a18f1e442b350c58a1a143c5c250c3885e0ff2860c5f70ac942fe2698530a17b192c3578e08a17703bc54c50b987fa0bc420150b786761dbc41450b58826074424a50b3870e426c21d88faa16311b41fd50af910642b65cf8af0a157298c00a801313f542a634a8699033e166c03b45358dee1d343ef85350e61385e01d90a88a6b21fc3ef889f0b7a14d401d88a11c2e06dc3a686f70f6e41d441288fb11ca25f44ba870d0b7a130c2c885110d621782854cb9d213d14d63ef874d0dee1edc41285350e19385e1888e16a14f219c1c383850dfa039c0758b86a14b203c45950a38cc6033c3038616a1430704088509f8b7a42760db8b82a1370e1c18883888a07182c281862ca1331e3c0278562a12f005400b803ea12b07c40a750938d7e316a848c7f30e81423e05380a10a7e2952846c5f50de9422e3018688a1130d5442a508783e212e2842c3410515420e289862ca1031d84555507f8f6e20aa815c8f7205538b67168b54a0fb190c81244f98a8a134c27c506da0da2e0a83dc9050d8d41e626b85c90a5541de0668618a0eb029c0528828a0e702ac0578cef0de141c644384492095176e2ed906f89ca14e2836cf9510cd350e0f8866b1a8541ae05580af0de541a601d80370c59419e473804aa0cb018c4c1506389ca1852830c66b1e69417e32680bea0bb30cc82dc5bd0a7934fe69f81289de7081415f48cf8cce2e3a05ccef30172233c46190579ae22aea82acabb209f10dc81850218e62218431348cf959e221c5228a05137a2b0c56588cf0d6e1ad4810901d20971f9c45050218d6a1adc4438a45140a26f4224901d91f63d367c68f1b929e23bc759c7bd1119253e2078890919f2b3c8188acf110e227c5678447156e10bc54d8ac301723bcc4678acb129e3c6c55f8f4d14fe19847594fed8f7e3fae19b882a9e37191c224844b140a29143f288fb110e26f47c68fa29d671f7c56387dd0bbe1dc4023853d0a023c6c7594fa39c0e3cb44774f8d881a3cc63df888e929f221c55e88a3110e10bc2238ab7078a227c52389bf0fba1f7c56387830e821cfc135826d0a36147c810804081732b3c4438a45140a26f45618a9b1de62b3446688c90906206c05c8f8d0d6e1ad43588abf1e622af432f88a1129e2adc77a8361070e30a47338ff901ca09145c188fb1286415c31d8501209e24b43b980471dbe039c29d822309be235a4a7c65f0d622afc35a86b70906221c5228a05137a3e8c3f58b8311f6253c4a190571fd61dcc32f83b5008e3b7c147872f0a7614f42c88891111a103438587c49f470ddc2418a45140a2b1c7d18fed14fd3e8e3b983b5008e3e8c7fbc30b06260a3a7d1c8fb11fe250c49b905704b13cc65668887148a28144de8ac3153622847988ab71dea0d846148e671f463fe41228fa114fd3cc62418887148a28144de8a9b203a2b1c3f58891111a10342078ff70caa3cc27fbc3b51ecd3f0e3ee8e849f1b40c405cc81b09062b344438a45140a26f45618a9b0896111c2248ab71f1a1ad4358889d1fee23ec47f8abf125a250c49b9055209629fc1da86631f862af402390571dbe0964147904501721bdc111840d05d2223a05cc0470e621404282863b1e5e03941b481270172219a82bc34105ca10344474fc3953641545228a05137a407456390451f863e8280eca470efe407282aca4715361d2c3b9875d157a2b1c80ec521196e343c31d810d13493e365668887148a28144de8ac31f1a197c82a4f8d910e2a6c55e9057113e111c55b842f159a221c5228a05137a2b0c80e83a1076a29fc7c69054a03b111c55b8449089610bc40d8483159a29145028ac320ba29fc1e1901d0fd223ec47f88e712862454025905b051e0a341708340a0b729fc55b82410e5e0e740838e49017e2afa80eca7f157a111c55b881b148a2814563905b0efe1f7452389bf0b5a1d04135901ca0bb221c5228a05137a198c82a505b8892112c6635059933e1fb282bc88719122a6c566875d158e1d2c4438a45140a26f45618c411c9241567038fe6a0a70ebc0eb8492a0a309f429d504f8caa413a7f6c1071fda14a431d504f86c20e1c7818607209b02cc30b4fed87863c9c2308feca09710bc2238f29156d41263378f349f47221c6118fa3157d411e10d8fa0a08b1bfc1238732a08713542cc84f89fb7) (ReplayFast.packedGroup 6 0x4420284130042104487e87c1173a25fc479890b1116270c8b789f922a218f467589a71a26276c8c289b70cde274c3008d0922020d9406a518583ae35548b6c6d90b66178a87ec06f139600340078011080a104420989c322de27e48a8863d212a33ac4f589e7136226a4010888d10b6217442f887f11aa185c30a8387070a27cc4d989a709c613ac05987f51a2623cc4ed88db22da094487e8a069a2726fc016802f001a003c008837519d627ac4e1916f22a218f403780310056199c33a85f713a6268c1ef860101de1e54689862ca2e7216c6b24ef389ba2e625f7c4e917de2352675c011001e00348b789f900de272c4e191510c7a279c84a89bf136226a4010886d13be1d843db8ceb1792434442d885d10be104c387870d0c2e0e1c1c284e309d602cc77949e78022003c006916f13f226fc4f3886d13be461400f87610f6e45ca8c2c9e7080a0034008800f138601bc4e58431131610f44f9842f07f601b445988030fea0b5a4f3c9e7230a27ac03789cb138610f44f9842f22d546164df886d1792277a8a8c00d001e00444df915110be21ac43689f913be22444e1836306ca219442f806f139626c44d480210826104444687c111e6242c46d84e30c2a186c32e80d4a307217c6b2518190da277a8bfc9a322fb03bc1c5517b917645e63fa88a8a2ef138c30a5175880a0044007800d179245dc4f5516b8fea22ca8a8d151001a004400789c300de272c8b5843d13e610bc4df886b22ea45de45987f51365438e87188aaa2eb10bc8b8c8d11159454603789cb138645ac21e89f3001a004400789bf22e227e48a888bb003e21b44ef87b70ec22f248b9c9c300de272c21e89f3085e121471f8826a2a345ac4e1806f139610f48a889f2a2e3270c03789cb087a27cc45b9150a2d745ac84ac9bf00de272c4e183a7212904864d889a900421cd439985bf17062e742758fcf04363e4c30a81210c3545be43589bea2d726fc8b59094a2db01bc4e589c31362008407780f3223a37ec6848f1389d63c4c06a516b937e21b44ef800d001e00444e1838701ca0e1403789cb136226a40168021005e45ac2478405082610441ba863513a603bc0798643136e0f4c4c8824521b634628b5c0e5005a00ac008800f001a07240a389a301de18d450351698c06185a8b3c5df10514596170848c8e8f098c3a3516383aa123a8b0c7f511a1457e3c08740a2bb2204448515b85a2100a8acd0410091455e2de8730a2ab0c7c3d65153865211fa5d6c2d11759454621788aca29f09241c2514d917622a2140c32d048200ac017874b05020ad44dd45078d86141c313514b89d2273a8a4c6350c76199c2808fa9139d451e4d889a9228b228c613907a9f77235c84f4ef383fa2e626dec6a71d4d2f263db889493df196c6de44ab8cd218d2037c00f001a004403789ef10d6269224ec8c31f7501be77989c3095627cc241802d0022003c006802f137e105c1ba887f10da0e841e683cf13be26444d1876900de268437b824d111a1ccc3da86f710fe0f8c008800f001a1f743f487eb13661eb415e88910f821f0c32e89b1135200845e480d3030e185c30e812510ca1c2c075820d1f262e0a037c4ab13e63bcc006800f002226fc017802d082e0dd443689df079a26441e789a3228627ac3b4865d093a01ba8a1c87f1ac92f264d88021226512760368011001e003424e89a70efe2f2416b87ff063e1d025e4c2d10fe609bc3a0449d8022003c006899113be13a4023853b0a02279c16887f304de1d22037c4ab13e6003c4df802f005a3bcc20b8375079a21b443f887100da01bc1fd842f08b2116c24f849d114209bc04e87dd0e821d2428f85c90b8a1e845e487d910a9450661985e0a27f113c1c381b5114544f605a815ca277113c0758386a27300c401585f70cce159a89bc6ab110a228c344842f1ecf05441fe4ef3938e3d9c4df8ef3212b21ac4f74ef3938612ac4df89f31de60e841d689b710da425433a89df0c7a19ac4e789d3226b13a468c4ef3910e111c1b089b1135200847fc8e851d96309c1c383851cce06d404488fb128221b44ef8ef3081e23bc896c7c111193bce77983eaa12b00b40159094a22f19dc84a4f678022003c00689db134a12ac4f989c7110e270c2238361090626c44d4802d0022003c010800d005e21ac4fc8d3506ea0e841e683cf1322268c446894f1ff239944508c271cce3d9a675c86d1aca277a255c4ab19d5438607a862aa1a70fec3d684051d6b1ed444a4ceb801e003400889a5005a00bc45988a90936127c1ba44aba1c2119c255912d0022003c00690d313f2119c67589d31d6a22b44df8483136200440078021001a22f400f886d13be445c3b087b70c2a13ac3878895111a0b9c88d913499d7276c4df84670132120c4d88011001e0084037800d115a22f400f85fd19d621b44ef86550c2a445c27587b70e1e185c44a888d05ce062489ac8832267238c4ad8414a25f05cc897869899d700c40158011001e00343a587550eda278c67589a6a26305cc34a512f8f52100a896c8bf11593d364418f4ca1a7119c45c88ac8957270c3ee90e108ce025c008800f001a22b445e801f21a6268413b84ab21ca277a255c74d10c20044007800d177e26ec4d2802d005600bc1e6837509560ac2872c011001e003443689a4a1c34394870512b882e)) (q (ReplayFast.packedGroup 6 0x272c01690e513be01bc4d889a90022003c010800d077e0ef44fc89a303ae21fc6aa86d9111a434444886b70b26104c47e4c3790fe227a4e1c06f21ca277c008800f001a26443a986f7005a270c1c88c370c75270e4e389f300de43944ef8011001e00344c8875323aa272c37b872522ea26c44d480211386026c138839f01ca041c4d181d710fe1ccc3988e85113e04a4125909f04fe223485a902893871c944e189c713e601bc87289df0022003c00689910ea647544e586f722ea26c44d48021013a0c0c8a389a303ae21fc39987311d0a227c120909f073e223407287c30f8204a45ce827f2169451e0378011020e3cd431d866f0a5943de007800d002226927edc9c300da003c7ed809b0fee173416b86330c760fec09d887b06da0f827edc06d00d6027419183fb06da10b24e3c18b00de0044007800d13221c9423689c311661f7487b801f23aa272c87289df0f6e384a0c5c18b0d0a01bc30f8011001e00348ea89cb005a45d44e389bf077a268c7ed91c313e53f6e2058437110e36547ed848f0fd6072c8a351c3a2ea47544e589c708160044007800d005a01bc4c8818b137e0ef44d190e513be1d4c392806b2386475c4ed8667139e011c8a48391021e22b40bb86dd0d29475e008800f001a26440eb8a1f091e0cec21789eb138643dc45951c380de43944ef86f70c6618d428083911c7e1cc20c5d1d51396470c4e3840b0022003c00689792386271c8eb90e513be1f0c008800f001a25e48e1818b207546be02391ae8317271c44490e513be1bdc4df818b06ce37aa0c5c9c700de47544e590e513be1bdc0168011001e00341de818b1345475e8ea89cb08162224447418b911243944ef89b11352008430184eb09c6219c1b488db11e605540e880d30315470e0068011001e25e403791d7085e11b48e189f30b5a22148ea89cb21ca277c4d889a90042228c45086c10fd623ec44687c30f8223bc8ecc4131121475e006806b0e4a270c0bc800d0022003c4bc88811a6a0ff28eac02d00de0044007800d077226924e1c06f001e025c08789c2a3a71b0445151d1821e0e7a8e7c30304e146de07680e92189468629a801ea2ab34d41ba4d37a2aa09c2017c1770d2900b68db802d0022003c006802f1a6e46828aac32722a9473625c84b5109223228dfc609237d472e71f8732a39317448e3c32d10a547162e88560a38701bc2358469013947062808df8a37f1aec31551bd8bde213a8ddc405198946e661985e4a36f0044007800d005e00b44df8375080a43944ef89b300d601b4214806f112221fc4f9846d179245ac4f551b5912246ce42e8614937726ec46a51b191ce01228d7c5050a7546b623688aca357110447e51a9910a1aec45151a788da262a8d2c6090d4e18aa8d1c5810fee1eaa8bad0e513be0e84037806d00d600b401791a3137e0dd42028429112221fc4f9846d22e9468e69b83a1001e0034008802f005a46861ba89a4a33f118c70a50e38c02219a69bcd37080a43944ef806f00da01ac2158891112a115c43f87b713e627ac45e90e29a6f101420b8d36a33b041c3358636a3370dd4202841723333b1444851978c0218b28cac80b1165464e0d481ab1145464639e863aa31f1d241ca863aa31b0c6c1ae518b88da46064598833115945fe1e19151820e312284ac46d1165304645e8c109d4f0e7c1e181129a270c941384ceb900a27ca4f3c3c303e212d24e1c271073d251e45e84e788c622aa140c311060e1232037c9bf23020044007800d19d627ac4f389c3212a26fc03789cb005600bc689848d091e0cb427389a7231e274c1408795128e0aec12083d322fd0a0603789cb212a279c008800f001a454431e8d13091e139c4d3918f13a64634246828105ca26c44d4802113220cbc8c58ea7136e19d44ed81cf232223fc47986af0b261b4a8c8c011001e00348b789f91386454431e909500de272c4f38d13091e0a0424682e509ce269c8c6918f13a62644197918b1d4e18043b489a9004223ac485804b01aa186438584e3051a091446d4ea78c02279c4e18011001e00348b789f922a218f484a806f139626c44d4802101de072c753838b0c5a16f41228f90a31f454403789cb0022003c006866f0cce268c0eb89daa31b279c4e18011001e00348a8909506ca0e1c07380f3136e19bc503518b8022003c00691510c7a42544f3806f1396075488e89db0cce281a8c3c3650c0e219a140c011001a003c27389a7212a01bc4e589e71a2612341968ceb13d6462c1208281128e264413d90fd8e1e26ee42d888e928f00ac01787950569139e84a806f1396279c008800f001a45bc4fc8d13091a33ac3b3918723160c1c4dd90fd09ce1c4c38681fd04f61bdc12b833f126e251a4ddc011001e00348b789f91a26461c8c582410ece425403789cb13ce12341968ceb13d600ac01782e1066a2f344dd89e30f020ad28c5c9c3212a279c1c2885f111d46262d885e4a30f425403789cb13ce344c24682e50f8243f6008800f001a45bc4fc876700de272c84a89e71386454431e8d13091e26c44d4802109d2187430a818510ca181c302861311e60e140fe88da9a27270c008800f001a45bc4fc91510c7a42544f3806f139626c44d480210826104487e87c111de344c3b384e90c3a185443286131e9207f41c24d13936201bc4e5800d001e) (ReplayFast.packedGroup 6 0x2bb2817c33911f940a6261902ea04f1ed43d68a6e801b00348544fdb801a425a7ddc00d219d3df60068f7c9ed700347b54f81801a3e0276cc00d1db13b9e0068ee6812700340494ed7801a3b5a048c00d012100fe006803e812b003404a4041801a0102768c00d1da1010e0068042946f003451b47d7801a1f5a70ec00d1c3939d60068e7480ef003403b4ba7801a2e9a7cec19f03260ffa718c8850d76227a675c7870e89278e3ee874893bf0bbc16a49cf801a273a4edc1950975274e2d9909c939f1f743ef8a371341272e1028256938f1ac436949bf90be218c05b889f11421cc439984c3040e0c447dd49b790fe2234448889f1142062417586150b2a23dc4c987c5220606dc43180b707ca1cc439985bd040e0c441be808911f126c6006804100861d2c3a789a10fe61d0a037c56f09a1004637b8021002200b403749a98bee1dfc2b043bf8c5a16f43154011979a284c008406f9e5e2e0c14582e5173900b61258f770e65008610f801184362e62007c3c108ae3852006c06f0022003c0068021137e00b41df83bd13f219744d141d19012441a010c00d0022003c037802d004207444db406d900a22aa015c5b50bc1008603689bf005600340078011005a01bc1dc89cb0826271c1df89f921ca277c1dd89910ed226c44d48021111a216c42e870f0e1a185c10d84eb09c6033c5cc406d937e00ac006800f002200b403783b91396104c4e390e513be0eec4c889b1135200844d98fdf00da269a015c00d001e00444e39175005a01bc4df83bf13f243944ef83bb13221da41dc89cb0056278c4d880211366274c71890b5143e276c3db87c10e1601b45ce89cf13e725fc4f5c0471ec6462429d49db911e27cc43f8cea80db00ac4f1806f005a26fc1dd83b921ca277c03687b50f6e27ac3f9877f21e6276a718c011001e0034016806f137e0ee44e583bb132226cc01589e3067627ac3f98e3113e701bc008800f001a223c43f888313e642544c54e31a1ca277c4e9870b2369274e01589e30022003c006802d00de26fc8ba83bf13f243944ef83bb13221da44d990fd0f6a1edc4f587f313a60cb463b87112296276e016806f137e0ee44e5802b13c61dfc42985d10bee36944ed4c7790b622424e9d0e513be1da4008800f001a3b7c14589a7048232824e3c011001e0034016806f137e0efc4fc90e513be0eec4c887690772272c10f87c3082243f24e1c85b0e1d257e3f987aa906b0704089482f905e1bc21c8c781188d062e3ee8c76805700b40378011001e003401583bb1349046e296863a80d703941cf40318ba239a2015c06b13a60044007800d132247544e590e513be00c4015811b13b618048b789c7134619f40eb818b134e0e443138e310dad0e46008800d001e43944ef899100d6274c8b789f9138e268c0c589a7023619f44ed8725006200ac35886a713e6270c280855f0ac61e6c4238835115104864af845482370044007800d024225e487289df00d6274c3048011001e00344c8875323aa272c37b802d22ea01bc4e389a30236086c4df83bf13f22f847da83911bf21ccc8b490e513be1d4c4d889a90042033c862832f062a0a3c08f8492872343944ef821b043e26c44d48021049609f45c188fb1f3a0e4208dd0e513be0044007800d13223f3c27187530dee271c4d1806b13a618248ea89cb22ea2f847ed811b1a113f6e03589d321ca277c7da86090022003c00689910ea61bdc5f089b11352008479780cf22d13ed60768fda8237034c146828b02363ed47edc6bd1a49271e008800f001a00b40e8806e82430044007800d005a01bc09081d1877a2692090c06b13a643944ef86850022003c00689910ea61bdc016917500de268c87b83bf13f2270c7ed8733024207444e3821b051a046c68441d18fba44e2090d0e513be45d48ea89cb0022003c00689910ea600b403790f7077e27e434289a31fb6448c03589d30dee1ccc3ee89c30c022f8469290272052074409091398fd61f8c4f9914d13d5448e19a821f051540a603589d321ca277c008800f001a26443a991d5139645d44d889a90042049406980cf1f6a124c1458315043643127dad0e513be26c44d48021066a0cbc7da8d18a04f01bc008800f001a072c36281b713e6123c459840b234d3f6e4e1806b13a6180487289df0022003c00689910ea61bdc5f091d5139645d41258247138e34947ed81cb036e04a413f84929fb7092c12389c70c0243944ef8753136226a40108b83218a033c30c8391024a13ac13e81d1204e2f324e3c9b1135200848db49c380d6274c30090e513be0044007800d13221d4c37b8be1136226a4010862d1bf203b4074824b1e5e2e0c27184d1129a1c342c7856e872343944ef86010c32138c3a986f7136226a40108127025603b407481d11e5e0a34147821f065e04820c5c7530a160276274901480d743944ef8011001e003403789c313b641844d189910ea601ac31a91490cce448a035d0e513be0044007800d005a01bc8ba91d5138e27cc4e189db20c243dc1df89f9031614d44f5887f134626443a986f70e4a26c4035802101ca0e441c9810f1fb607cc04e89cf09d22f3c02388d51ec60ba409387c12372034c832409d8022003c0068667227217dc31986f30a3a212404e832b05a226ca4e1c9c713e60044007800d13861fac3f489a523aa)))) (q (q (q (ReplayFast.packedGroup 6 0x35b43ee89bf10cd37465238a3f242219143008d2d14ee450443f8c1f02c241ac30f867f0a661b3405780ab0de2482c6e2889114d61ef4175911b0fbe1d546e8523f811e02340458fe0a47b21ac7f0523b8fce113474251ed91ca26343644f3188223cc28a0c0ed0d8a18aa7dcc2e3104d37464fb809f135e018c5ce8983170645048e18828999b17047dc490593ee027c21f8441170506e642f89f7013e24120b0d2110c0228fc32286cd13ee027c666816110b6217c43f888314f6293c53788bb117e22dc5298a770766291c30a84db03723744525890581de348c84d8bb1077e06dc48291ec9ba329dc53980af015222cc3ee880514d61d54399873104821404285839714ae0eec2b08dbb90da1e6a0dcc42f08da2ec45254161999a48443008a3f0c8a187c04f89af1b7629cc46088c7117629dc5298a7b0c1619fc30b80cf01a61854448888d1ae2165417588e3173a247c0b081b924723744535523993ee027c7db8b83246f10fc918c7eb1d0906e607686c5232611040dc4ccd9102333453d88bb1b7629ca666d2110d7622043008a3f0c8a333453389f7013e26bc9185211815e02ac52d8cef242229dc33486eca4671ed43d55211947e33349088a66a463185c30a889f09c645d2908c65d20e648c46778a5b015e02ac046808b011e1bb43338a570ece13a49198a7b111a1edc3e087c314e6231c52992352446484481d8a5ea423296c0558cef015e1bb43338a5709d21f043e18a6f0f6e1a54348858313de1b3404f89af01a6018c47b8983126246e47b1822103f625cc0ba9210a46b218437c86fb19da1862919c8bb1aca29ca918ccef14b602bc055885b10fe29ec45d86ed14e6199c3db88d514ad36e62c18db8a45f220c205888ea45b1044246522b8b6617044125229887a2ec2913c5830d212df63bd8b7ca44b311c5214db983f625ca69cc3a71a720ecc6dc52238ece2f3a910c0eb039a04a290fc1cd0da94876172848ca4370e7c1508398a43305d420052178c8633ba90ac4e914ad0b0648580d4841b0b04106521394a648466b88a4ea41f41942f1520d92fe178a902c1750d2d35be05780ad1add336e05680ab19b547ee722826e9b6b0ddc8fd88710c3e0ddc9028db509060f6405780ab24161bb28fdca6300ca01a435286490c3e02ac054808d0116023c3008617019a051c0728115234a03248fd520b8e4a21b45e14db58c3e0ddc6da9205815602a40458d84a407190c8cb52018a023d52305c6430c150cc605680a904ca0f1c15c42438662090c1475033815602a41de814c8a0f141c3f2885d113d182e3058a57199a44d45334fd990da3f826c2c14f029a031408a49b78f6a214a305c9b714d627dc05780a9135e14cc6c28a6717863f64900874b0f0e1dfc5218a73206618bc3158d730a022184306860b0fca157c28984db12de1c4410d88d6a06726dc6c2920101ca29ac3bf8a730f0e290c3a58bc31fb2299c05780ab0152481451f81472412292c07a80f32406136c819855ea40703349018618a41302a4055814d011a022c0479207877a3f82902c0e514d61dfc539878714861d2c5e18fd914ce02bc05480ef01da03a452592050abe136c9018614a40b140439d862710ba30841cf520393ee027c4d7885d10c2182c44f87110fce1f9410d8b84a403361405780a900d215942b391ff89a613f27ecc0af01561ac43768a629b0b26dc53580af01521de42b384db1a3126de30f89f7015e02a404f89af240247fc32189b71b0a295c3008d270c4e1404286850f1af6159426d878f0f1618645218a731f921f7c44f88a510b606cc7ec4d8593ee02bc056809f135e142c665862f20422174430860d0c161f743ef87e911461cd45398a6f03661f1c7978d8510a547fe30f91ff24031c9405780a9011e1d2c3ad91fd14ad47fe300864310fe1b0c36289f7013e26bc30a84db1af6185c6e28891031216541758b9d17061fac39b83111d0926de4db8a66a3f71a5452f49b78a6a1d3c392861f13ee02bc054809f135e023c6e287b514de190c30086170c2a26dc26d84e90fba295c8fd855ea3fb159485f8566a3f714c426b87aaa3f3022449c82549c3702b40558e1aa3ef1f3427991f58f56173426c51f388ae47cc0c78b92a3e721b4038845707720dd41cb83fb07fa084c0c6823b052612d28f8c40b15a147be1ab88508c4721943114f8b90be0e2407980ef070a06cc42d87330a16399c86288fb0436239c7c551ed91361b228f5c85b19e947a642e91e78cb234728f2c39b1a260e628f1c01b01bd478616987b0a3bf107420f8076a3bb23944cf51db91021aac3454ba98f460bf45d48e1ca3af11bc40688b2a3ab0b441fd83290f59470e184904a9e8716a40cf80768c1f183c7a151b7831a05e28d3c7fd0b9d45d644286872116228c2dd81af016a060418a88f511fe2e0c48f88db1f2a05748b7c36710cd38ee44286ab0caa368430a84eb09d2422c4518f730da606bc18a8e3aa2971e048a4c2630e8133f63e08cfca28f3cb436986d50ba6061c47e51398a361d12883c467115943de4088465115543ce52580150026005c4ff50e586ae2162867c8a1184e464c1858b8297df19645f746f58bee231c37a50b58052009c38950a9a30e0d8c46d4c87888e2e441c287dd190d268e51f8015002e004c4d1509d8bba271a84bcb2b2006) (ReplayFast.packedGroup 6 0x27c29985df0d021b5c08b81cf11fe245405f85010e7e1d2413287a099df29dc30581610c3e0db43ee8483112e14543bf867a96ff1d2c3b4922486db13341b6874b1a5a29dc3b4874f0ec2290c5358a731b12311a1e4c74b0e02019c6778b7f14ee352c535875314860f246818c5798ae08fa6a5cb7f14ee34546a58a430ed6295a5bfc74b0ed21d3c3b38a4314d62dfc52b4cef8e9602b4054886b14ee1da43a78a4314d60eec660436d82c2298c6e48c3702c2298c2668e85086e293c2178cef011a022c04786ab14be1a5434881751af20e5c1b683fb14de41ce2c18dac86db0234045808f06da3f826bcc24120d629ac1358d7912e541ae37b8732a05f1edc539877d1b3d3e0e31f8f829ba3083c11d4d418f7623ba266ca4b087a05842418897015e02b443f8db5099a1edc539920b10aa34b446644cd94de022c046808f02c2298c5258c9514be36d42668a430e02374453985351786384c3ee8d410f5a3ffe2c18e559b5a1a526e8c1611496291c6da887f087a120c44b80af015a482c42a886b119936d63da8dc49b5f10142058e39149d13362668d2898af02b405482bb041e0ae2410c0ad0152019c435887705760ae4107823e899b05845318a4b099a29cc41087dd10e2120c44b89f7013e26bc62b8a6b0dee1d3c3f487eb0a2a1e5452b887f19fa399447d88910822104c4774dad811601946d6801905a605da6d6c08d00ce25cc0ba82d4992b1aac64a4d7b89ae14b228ac161015e02b428a4c578906225c0b080af015a1e0428ac8cd10ad133613c8a4b087a058453189f7013e26bc6968a77074e1d8462b84cd0cc6075c28a848f09260b8c19988fb11fe2e0c495893710421f7c40f8ea5070e441407382571f2a354e0fe870e9043292c21e8e84899b29dc1d3843d14ee05845318655099a296c35886010c16189c452867b0a021f743ef8cdd14d5133651f82790c3e133452b866f104231ec6d648218fba1f7c72a8a6a8a2b10f435b81cf104113360b08a630caa315c3b085df09d214fc29c804911ce25b4266851523d22fd2266c4e902c2298c32a84cd0c2933663f3882899a7334c66c4c5d8c121aec6654a67803205da198c0471a6105861988161015e02ac3008a5b19de19ac37649bf914606cc31545d588ae386a248c8c71d2d0cc62ea8a7b02c226fc3358a5b0662294c53386c30d8a124453988c713cf21fc05780ad0156371444887b5080a215425d89058fba3a22248c5d514f605843358a5b120a12441988a5310fe27dc056809f135e371444882eb080a446c47788fb247641c45258a4f08ae279a533c90502c226fc3358a5b0baa29ec248887f13ee027c4d78a6714e630746e28891113e228c31582eb22361f9c0d988fc94cf175453d833114a6231c43f80ad0156224466888a2920b0cc452980af015618f483588c514ee485c37644918baa29ec43f888d0662294c0b087bd0b2a29cc463906b0c7a19ac68c8a5a8663175453d887f02c226fc31e866b0cea296c52b860123b2418c0b089bf0cd6296c31e86010baa29ec6968a7710fe307c6a981170d9a27dc04f89af0922299c4718b9d11f62494482923903b63a1453587e7061629cc24983b1074e290c52587810661299e208887f13ee027c60f888f11f61f0c3df843f14ce29bc5398e8518ba1fac53544919af605844df867514ae19ac52d863d0baa29ec6968a771aa621fc08b86cd013e26bc473892112fa23bc0ed84111b260ec41d38a430092292c6d78a6b1c2a0cc4217878114e60ce42484daf90fe1d6c285888f0a7a1efc8dc4d938822223c17284949af705844df866b14b6180433a8a570c7a175453d8d2d14ee354c43f81170d9a27dc04f89af0742307c6bd843d1d0a447452383d314861dcc8318d93170623ec5ce83350921364e04f89af065e3ddc249848d05ce23c26bdc161011a022c0479207149526fe2ea8a7b1a5a29dc05780ab0c1626fa6a9c5d514f6110443f88a30baa29ec0b086c51aa535ae1d3838a89231b3404f89af124223bc0ed84110921357e199902e990335fc3a446778f7e0ce441345d58baa05846a986011abe22dc53b88bf14a635ac26d8d7b190219dc5354c819b6a292c30080ab0152185c0668147029e35fc0728393190218b26bdc1611aa635ac33a8a5709d2333a6a9ca5b0cd6354a6b5cd191abf175445b8a770c7a190c6a9c0af015626fe67786ec8cef02ac05486431af6342431680cd01ca051a2eac161022e27dc04f89af20d641cc31e86770cea180453b8a57137e29cc3b68d9714de137430b8dc114d6142c665862d036a02cc6e88a4b11521f7439b8e3d049a2e1c46985d51ffd33b6343888d0ad248ca4dfd07302c241ac33a8a570c0218f46b589bf1b5e29aa4dfc16120d619d452b8d69015a02bc42a87b51992357c53341b9815e02b43fd8d5282c334b40b089bf14f602bc05586f11b26374452592110c0228fc3228615148e484c31684c30c2e034c342906b0c3e1b3404f89af14ee19fc29983ad03722244446859505d6018c676896b06c6490688184ec9ba322b42318dd0a42703940778a4b115a314c6e8c46d242526fe0b080af01561bc40b0906b2422187c696867f1ba229cc3008a3f0c8a0234045808f137e3f82905c7dd114126fe43f89f7015e02b404f89af0c2e18546e2920b0f6a29ac42c88550e96)) (q (ReplayFast.packedGroup 6 0x1a0452b816114c6198453985df048220847d7874899a71bec6a94ca193ee027c4f34c8182c2298c4fb809f01d6047436b922b13cf47743f84821817e35fc53d4793817e29ec6bf868114ae1e4c53b8d151486011c3b5816114c6198412087490e8214043be8f1114e51e4e047808d01161e4c5298241017e29ec231839707723f823c9c68114ae208402380bf14f61e4c0b08a630cc209040eb812901ca0e7c217846d1ac6123a461c46319792086047808d0116290c7f080bf14f61e4c0b08a6304820eec1cb842f08da118c5278fe914a51e4e1d083b50766290c8cf8a528d0309043408a4b0f2629dc669816114c602fc53d85d514e61e4c53b866311862084072839f085e118c52981d70926291c19d8bfd1485230e05f8c8114f520862908a5b0c02230a340c681017e29ec12080ef10411a0605f8a7b10e609040b08a630d0221943c98a770cc63204461c5010a4218b452d4873875a34a2410ca5b0a423202340c387085e1a023c9c0bf14f61e0c6bf87408d0302fc53d8e4114dd17563fd8ca0817f0234045808f017e3f8228ac7eb1d0a0c44835436d81ca303205fc36d14ee058443f8d6514e601a403286a5017e294c0558515082e1754525868118ce290c3b48dc50f6a29bc1fd8b930f261eac3ee87f31a9229aa3c9c15102c2298c046808b011e15a48ed907314bd1a060b08a6310fe0234045808f085e3a1445187dd0d56297c34a83f9204e37122eac3b90ba914560b0806900ca1a94531836d14ee195443f80bf14a602b40558a4f0a2a292c1dc86810fba359c450468182c2298c43f8d6514e602fc52989f7015e02b404f89af13ce37144a787b514de3f9c42987ad20123b1a28ac16114c6293c893887f017e294c44b80ad01560234045837717223b2c24086b50a2a0e847354515888e0d8443f89f7013e26bc6e2894f1ff2399c3e088fc899b085c387436d86da29ac8178dc486db0db405f8a53011a022c047853514e6230c26683d11fc1133643f80ad015612f41e4c42f11410db605f8a53015e02b43ee87df14e6230c42a88570f6a1e446648a56817f1c0405780ad099a0db43ee80bf0792345453587df14e61e4c41088568793290c3408a5b017e0db438080af015201a41e48a6b0fbe29cc28a8a570cda1e4486391ff0ac9145605f836d079229ac3ef8a730fba02bc0568cc90f6a21544398852879313341bb80bf0d02358452d83c906da14543ee816114c6408c52b804709d23d8c29d85df0a0229cc69cc77d0e7d33c63da870e8d0305845318681147e075c35884cd017e14540b086d514c51a06266836d017e14543ee868114d633c48a18a7299e30584531877d0e7e140435890248d0302fc0b08a630d62187c1b680af0152023c39287df14e6283c52b86790f22182e86390bf0ac914560b08a630c7e0ddc0b08a630cae358205fc16114c629dc32a816114c61a0452d86b114ee182c53584cd06ee0db43f487eb0fbe29cc44b84830fba145467886d50e9e058453189f7013e26bc0ea81d7039e23fc47d891511de02fc397850b14ae1e5452183b1224533c63008efc8d0305845318a770c1629ac3a786f70d0228fc0eb8fc50e1a3d440b08a6314ee182c535874f0d0228fc1d981d71f8a2f34671836d0fd61fa43ef89f7013e26bc69c86b7113a022447d8493091e2524477833f031233c269cc16114c629dc3058a6b0e9e1a0451f83b303ae3f145e68ce31a720db43f487df013e26bc36b9033173a25fc2f185330d0540ce0b0903914c540260b08a63011a022c04786ab1ffe297a7e2c1610c1629ac1b687df14e61f742418897015e02b47e24d3982c2298c53b860b14d61a0451f81d707660db43ef8a730fba120c44b80af015a18d407281251a723f163da88989b130b9417584949af3164c36c4d398766058453181d70e9e1bdc04f89af179a1c3467184e901a613ac83291849133233442a4681899a041c90484cd020e19bc6bc8a568c1729dc1b684cd02c2298c046808b011e182c52d86811a7233bc44c843f0616124c0eb8a3f020e40cc7f04cef82c2195453148998c16296c53b86811a72058453184cd13ee027c44c887f1146309c35b808912923cd431a8633147e039429081d70252295c249848f008e33bc5bfc2e3067d22663058a5b14ee1a0469c844106da227444c816114c613343ee8b7f0e4a27dc04f89af207236247e28a5709d23cb480488e511f6267c47782e905c234143f650098ba640227e2c16114c613341b687dd16fe27dc04f89af0a4231047d387490f0e29cc1208a430fca448c10d8fac9b13362452b852118823e9c3a4878714e609048778a429b132f3c7b88d4b90c2218c88046818c16296c53b84cd0c7a1a0452b8d4b147e041c6bcc4e90c3a133405580a9011a022c04780cd240e05126a5ca770c16296c3408161022e1a0a681c6b51f8933be0b08a6303ae177c36c468182c2298c266836d0fba2dfc4fb809f135e14846208fa70cde1d243c38a73147e090452187e50fce0ecc19d905322460a2c22090468c1705845318a77099a0db43ee87010c3e1ac43058cef14e61f943f386811a06045c33e4d0394ae058453186490d6213341b687dd16fe027c4d786012072427431385010e7e1d243c3824114860ec419d9123051e2e74474804a8d0329cc0b08a6314ee192430f837713ee) (ReplayFast.packedGroup 6 0x2ac53980af106629bc41e87ad1d8e0cc4046808b011e291c52180671102220c0568a5f149e1dfc2c182d314d636b44b980d9019603fc525895b23d5019e05580bf14f622f452980a90f861f0453780af1d8e019451f8a7719de0cc452d8a43106620f43d6870113ee027c03389af112235c42028413149e238c5ce82d3121a23a411d8375077a292c7ef8a57009635b43bf918714d60354126861d0e160a3252dc065147e27dc04f808d011626bc04780cd01b2476430b916911de3d246dc8a5e948f019451f8a77247e33bc53980af06621e043ca83d314d6295c37b80ad112210145e789c389d226c610b85d98c3a114e0668374815b295c8f48a7681530234045808f1fc202fc53d80ab117a294c53b8331245e293c0578833107a019451f80ad015202342298a4b0bb20e9c5358bcd1786085c52183d3056209dc53788b585a61eb22ecca77015e1dfc4108a5688a702fc84a8a7a815f02bc53b8cef08a502be05f8a7b015e02b43da8d6910a5114e05f8a7b015622f45298065147e02349178a4f0bb2292c2368453148e0ef44468399072e225442e80e5020e29bc6d78a5b04e221ce900862c88a7019451f8701015a02a40338453078e315c15d45d9912a02fc53d80ab117a294c53b83a706ee0cc49178a4f011a1014523845314862f0c53587fb0e82223412091fb10be3572229c33100ca28fc05680a907a60aec446821713850cc60558a7700ca02fc53d870102c2298c04f89af0e961d3c3b387610ed229ac52b8a731486367c6728f55117a1754290851b14a6097c52d89b10c9202c444a90d11a1237ec2098f12815729dc055874b0ec20cc2055ca7700ca28fc05f8a7b015a02ac2ec923f10e6114c1e78a4f097e220c717487394a6176405f8a7b10e6290c1d88065147e22d41de8a4b178629ac6e08a6e978709346fc888d12b71404126906b0b7e27dc04f89af10be3e2c1c48dc714b522d62ec922f149e02fc53d887314860ec4446885f14de22d45258dc114d6093483583850fba10bc45748b5817e29ec2368397115601b412087dd20d629aa439c5d900ca28fc1e988b5074e292c917888d149e216c266887291730994083839a916b17649178a4f111a019451f83d30bb202b405580a910b6217442f870f042e0ac4120887314960e24072814d028a18f45dd4873815202b41588241017e29ec680846d14d622ac3ee906a8d0309741cb46618862341a198c33114e5176605f8a7b0f6e35bc5394453882e336a0dcc7f5117a01a622e88aa80cb019453981b914d61bdc05f8a7b00d222d46b783310e961e4490a870c866302fc53d8701015e02b442b87f5196101a60b08a630cae019453981b9022e02fc53d809f135e023c53b8a6f0fea01a43da87c30f8235bc3d588bd14a60b845ce897f230a14cc2748d7b0d0634643198a5a85c3034c8ec885d0c2d01a60b08a630cae06e4535874f00ca1bdc04f89af19922f343868895111a13ac173885d1106185c0698b9d11c625fc4ad9185082901960b0806500d21a94046808b011e48f453787b70e02019c40d80690fb60234045808f14ee359417088810fba297c3d68fff14550b860dc8a6b0e9a058453186f70e6214048358871022e02bc0548bcd11aa1c34412882719a6295c26d84e30bae0b8413d82210abe24ac33e896d0c3e14420dcc16114c634b453b81b914ae0cc43c38a430efe29cc3a5865713ee027c4d787b708a6223427584e310b6217438790a30c2e034c01044538f6e0f4672e8614866334b40dc8a57017e29ec08b87011afe0cc21d7c01d09f90cc60b080af015201a439f8c410a3619f427e85668373114c3808725178602fc53d806700d217640dc8a730cc229dc1e88a530662290c3c287db14de0234033808f00d220143d687ab0e821cfc26b825f1f1e25cc5da858486630ebc19843d18cc229dc340902f07a11a0605f8a7b117201b453743d18cc229dc05f8a7b117202b4055845d149e220c52383d11c5e12fa330c16114c606e453988710bbe176405f8a7b0f6e198446888250fba22a2330c70110e214cc0dc86810f4229cc3db816114c6177c2ec80bf14f6335c525882510560c2c0dc8a730f6e058453185df0bb219842298725017e21cc6508c81071234a642f888c9943058453186610a7a16fc9108ca09a2b03ac0944681837229cc3db870100ce01a43ed816114c6177c2ec87251786023c41287dd0e7e34a453741b9817e29ec0dc8a770d02290c3c08d9f104347a444647938822338c87e46818bb21a0405f8a7b037229dc45e8a530766058453181d70cc2114c023912302560584531866113ee027c4d780d323d23f7c4464681817e29ec0dc8a770ff617640b08a630cc2114c05780ad10ae21543c087b514860ed4023828d043e23542748f652469176605f8a7b0ece1d8c53b8a73037322d40dc4453817e29ec120868114ae114c3a587631ba61d02229c0bf14f61e4c525887302c2298c3408a570cc2090405780ad10421d243a085011a2a1e043be8a4314ee091412480470a7a14ec2e985d909be352409481d708a6294c3da88bd10a935264fb809f135e03ac0738b8488a705845318661008e02fc4fb809f135e075c0e681d3170602245ce88d712c2087c07383651dbe1c3c093838705c60b6c42d80b507e2114a694c7ab0f5a135c72a85849a2b))) (q (q (ReplayFast.packedGroup 6 0x43c08581c5156e3b4477390a2893b0aac435918515961df41f28abf19162b243f98741178a2b3c5238fe11c3a09b455c8c39156d0f96435918515960aac3be8ac91eaa1fcc1f2863d0c8a18fc3208a7f15862af446090570a3e17dc7f081e70de50f964358ac9230a2b2c30082ab0efa34f47aa42ab90d6127455f8ac9230a2b2c5e28acf055621a456289bd148a2b1c6e487dd10fe308c217863f0d62180437b8a0510ce34646848dc51122138c8ba87b5080a0f9456087ab157241941fe42ab80ca1274435918515962b244348ac5158623044d58abd0f2219cc2fb887d0dd61bcc0cc8e75109e216486287f71fc2079c3058065055601424d5c86b093a2afc3208869226a2b12338c449187d12764358ac9230a2b2c5e28acf158e19c424e8dc490f748bc55d487990d62b248c28acb178a19b66e28ace893b19b431985190a3a18d44358ac9230a2b2c5e28acf10d22b143da849d0f561ec43ee90c51fc2043c0858ab71da20b4c68b449d8f6a19b431985190a3a21ac8c28acb0f222b245e288691f561eb443c89ab10f6127443e88c1158646d47f082d1063e0c5c55c82b3017146d643586351592043c0858ed105a63e327d5c66d0c66147431a886b159246145658bc5159e21a456287dd218a1ea47f0810f0382071455b84031a2f2e4455c487b8cda18cc28c851d0c6a21ac564810502023f841678ed090f301944358ac90f6a1eb44348ac50f861f0433686330a32147431a918515961e445e28acf0dee21fc52289bd140a21dc42788510be60c5c176858500ee3f840be8167021e042c0e288ef001a2adc76883fd03f62ae47a4875186c2219a338c06510d62b1c8c28acb10d22b1455e8751236a1ed48ee8d1710f221d443d867100a63eac537863b23d6213c8fbc5c31fdd47ae4358869158a1d44564918515962f1456786f710fe29144de87dd218a1fdc7f0873120d6068c08785090a0a2adc8c38b869f5721ac5649185159621a456286f70f561ec43ee90c50fee26ac7f0873120d61404120863b056e043c7d58a9a9a2f21ac55e8ac710d22b143a88ac90dee345a8eec86b158e21a45628abd0ea22b2437b86691a2f18cc2808a6f1a2d46d64358ac710d246d456251db8dee1c328daccc91579467e5c88ab6a30b206c8c2886b159221a4441887f11022ae45678ac1233e11c42378fe110162e542c087ab0b5228aa8cfc86b11022b0443f8acf11062ae45648869158a22cc8979195218a3f828c2c86b10d23ac28a5c447156d448e22383610719442e07e8090a1fb02e455c50ef90fe31c2862c809101a1fe45638acf217f14d456550a985da0d62851cc39157132f61308cbc818303040ae50a18f6a332284fc25f056d424e0858171019541ce1368740a0cb01940ba816d02e616042bd85831fc201dc4d282cf17521eb41948edb05f60fea82bc86b11522b3c43f88a3085e415a5d4c0650b0615ec0b6817500ee2ea4049505780ca21ac70e8ab91872413c55b8abb078a0e5c18f8319096e12f40cb8ba6a08f415c55c503390d62b22817c7ad1591409e43f88a3113e1a1c18a85bb198d408e28587511899406e23390199fc2202c564501395720d8455b50098b36161a803c63f0d4e1b4a7ffc8831ff30d848814ff3838a11da7efc6990d22064c0bb4fc580e21a92757ceaf1f893f1e57c87b715e53f16446888315713ebe06481769f1f01944568dad11513e3655d8ab714fe2ae47b5c3a508623fa2757ceaf15953d9603280131fb53d4644688811581361e37b8d869e7b3c4c34c869103263cbe2d086a49e27170c2cb85fc9e23109c34c8691032616943524eef84c20e5a70ec06505a2387276fc19b08593b2e120906a9cd711cc72a4e5d901622a272ac80d115538be40f848c9a7718fc69d4e1b8652204a708c51d0c65383e2988dd38ac615942cf84fc9b731ed43d58ec29b5f0c6c15c4dad838a2f1a6cfc04f057535fe02782b89af70c9c5214d6f821e18d2521c065148528ce3a98a32990f0d846434d6d89063bba6b4c3a524511a86032818f00ed1a7e34f80730d41359e43f8fc69ac73c3c80d4d6190c642a26aec65b200d008601380209aa71d745df4d4980764312696c8831ff1341e01c8f2e9a0315c48fb4cef8146404a674c9e11e7933964438e0e99b7220c4a74cd991063e32667c8892031194e3298f2c94271d4c5094cb18ee63b7a651c7531fe532863ff914a93a7029c4e94c81910a424a62bc03b213d30e64438eca9787221c7084a7b900a1d2253bc3c1221529ce18f8f8e94df17246bd49df8422277a535c0c92141298e26d855c94b7158c2e2856694af019400a8013002e2682529c7b7245d293e03280150026005c5014a4b994628da41ac0c9106928de0328013002e005451b4a4780ca30e2521c0151ed528fe32a91b493ef0ee42318396935f111c6144973839e33a24adc8910daa0bac8c9914686631aac3694161a386336205fc4d509ed02be2368396815b041c1de839a8157218430b409f8cde159a032c065199d023e43f8c74811b1ad462d408b85ce0b8c1454065811e02340458fe110d60192033c21104750196046808b011e3f84055816100ce206c46887b700ca28fc05f8a7b079e027c52780a99106223204fc45d1c35019e0558a77017e29ec53988bd14a6019c1d88a471485019e0328a3f247e) (ReplayFast.packedGroup 6 0x2b3c73082ab085e21fc45186ab15823a143ee886f0cda1ed482b8abf0d9a3e5c0e281c30c761a6434a8a6f09ae166c3528587197206743d69093134a0b4c1088ab90e461dec05c4e6189be2b3c6e287b51cc22b0456184df159e10bc5228a0510fe3a1461388a30fba44f456587e715921eb41908fe10346070c4728695131a45d4363513d8556137c567842f1d0a1f744378e6115822b0c7cb91b5038a070c89e86950c7645d455f51b589be2b3c2178e850fba40be7f08321205d46163ba8740a27b019404b81c30d321a5453784d70d3a32e434d87750b0e01dc39187ad0596277a730cac305562b347cb8abd0cb2137c567842f148a26f450288852352180c61388a111462afc36091851cc219ac53f866d10de428e8b4915d20c6428c38080d305d62e0c031913c8cdb137c3364db78cb21d9c6db518589be2b3c1558acd085e221445186c1184e3e5c55e8659148a26f450283031706428e301916922ba418c6e282eb1fe306245ce4f979f2e2afc85190571586137c567842f23522b0415591750d2a070c7f08a47064221bc8178ff10e2a1d04563517580ca0aac566864309be2b3c21791a9158229144de8a050d3a1a6c68c807710de0b6443f8e851b8a1c0461388a311221654362911b11de018c47d913d932a1f9c3e250c590fe228a851c4df120a2b3a832c16d0801415e26f8acf085e407e43f8c229f2f3e5c80f866709be2b3c2178fe1038a18ec65685210a8615345638fc309be2b3c2178ac905563a947f887230f5a21fc4ef8bf508b62b2c466884ea03f39847cbc329064a0c847cb8ac715921eb47528ff189be2b3c2178ac90f8e3eae7438aca9d4b0aac4374e619fc2071431a4e49820e32326bfc7951afd37ae1d68ab69a43231c8f74ce790f62ae25e2cd21073523863da8e4290eb1f8c6a445db86c222246f544df89be118c55d846d187d137e43a8acb085e2f142ed84df157211c4237845d1fc22aec80d88e096e70934128822091c301941558ab91bb22b2c4378ac911c222045608b950b021a747dd87aa91c32b2455c8a45137a476444687b50f7a1eac3d688e30ad216042bf82d3123e2b0404a86030d1a1a1c05881b102b9137e2ed84df158e2adc5e288a910ea2b2c2178a45137a28141b08cd91ae230a41c38abb04a622fc233846515863f847248f4d19b616b447d81b501d6358a2edc4df158e2adc5e288a905562b3443a8acb085e29144de8b73075a22fc233845d08ca29fc5618fe115723d342d6888306c23364470888d157e2b243da8e610bb5238644189bd148a3d341558acd140a1804892888d10ce2b243da86fd0dfe1eb446982bd203d176e49e836111060aac5668a45140a18cc31d866f01ca2af41c6825304a20afc6ad88fb03620fca26fcab7178a22a41558acd10ea2b2c2178a45137a137c45f846708ba11945618fe1157239247a68cdb1f5633644708ef507560eb467385010a3e2af42ef85da99cf1cfc3bd886e8bb729144de85db22b214f2470c3611f5616b452289bd140a30a41c382410e921404294851f157e2af45d880f50bbe176c47d853d11e60924475804889bf2adc5e288a905562b3443a8acb085e29144de88d115762dcc3668d71157211c42378fe10b5a3eac7f884df0a0214a455f864d2036176c88e8ea511c60cec492849310de0aac566864d11c2339c30081db01ea18b2752ca9b05562b343268a45137a281447988eb1d4a2b143bd874119ce090402483850a76217c26e8d609d4b1edc752501b88220ce4246501988262252752ceff11e603d44978ea5070d3bfe47788f311f624bc752911291c30aac566864d148a26f43bd8a9b0c02418c88e833b0c5a193c249848d01ea076c2088efe89bf0aac5668acb148a26f439f874904820e141c5885f10c621941b1836501ca18ec55f864d1e62137c380877b15364764831833b11e60a2c497822289bf14cc56589bd140a0aac56287a10f6e1c34387827909be088447089309fe32af428f873f0e921de41208ac523060e127d5c2ab159a1d2c3b6873f0a3e2af25e2c32920362f127a8c1f10de52f1655d83291ae22ae4238901890eb21d445488bd15762f142388c3e978b22a445e8f51178a3f82724cac305562b3431e86631c92197c31a8a7f0c662af4082851d1fc13d4655d846f187f35c455c4bc5915222f445d8ac305562b345e28ac50caa30fc5644d3d8d1a1a1c0d8913c987f019455d8d71157229144de87c70f5a1eac16582d30ad216042ba857f00ee26945608f5102fa02c4440860322ba1a34343861505d606c40ae85951f7d2f16155870110dd26ae40088a890f31e5442c48758fea2b22334c46708ca3f821f2c6010ea10aae435918515960aac3be8ac90fe61d047aa8bc5159e0f94334887511822b0c3588abf1916149c31a88790f6a1eb418f82131fc221f608580908cd321ac8c28acb15920aac3f9877d0cd221f4427466990d646145658ac9178a2b3c6da806510d6461456582ab0efa2b247aa85c50fe61d043d587ad10a2135c2cb831f04260bb453985851fc2024403b90650d2a00340ce83fd093b071406543e590d6461456582ab0efa2b243f983e5157e322c7d3849d0cd221d47f8886b230a2b2c564887d978a182e6da8ace893b019424e886b07ca2afc8c28acb15920aac3f9877d1eaa149c5e28acf0c6a)) (q (ReplayFast.packedGroup 6 0x3829bcc601165d49369268aa8a6ef118c95853758c022bb22a2c5570a8a18ca9b9c2171bae1c445a853718e222d5a44cc35911314d8e9b18b28a6df2d143588b2aa6db2da459786b116914dae2858b1c9baf375c5a85367a6ce2cca9b4c87f16c94d9e6fd8b4ca6cb2cc43588b4aa6c71ac45a15361a6c218fc3228a8ca6c32c9c32b8a88a14f1c6421386909eb7429c433844d1eb54d7e5c38384a6bb4b7c8798a57002642ac7e5899b12ba258c019887f0e9e22344488c271cca14549adc7c126b30bac47e51a1a342266a9abc07726ab15ec76b53538f5a1f2473a9351a3be41929a7c1c50382100a9a6c1c1019204529a5c8c71ea14d263a7906aa68f110c2228b82a68b08d41e68374839b073436a81b502514b7e00a92dea11b231c84653438f6e1c3a9a0c45f09793e2e1ab878105712f76126906b0b7e217c7c58389070a399c28881b317b94cfe3fb87f91ec94cf668c86150c062c9299dc4ef0ac24ce62cb84d8a66f089c84f4ca58bee329299ac6090d4e1924313533384be4bc2998c73f0e921dec137532f821618ea996c80518814cae3b6833b1a094ca61188374a2b307540eb9158a64f258422a5325830a33ba991c7b71c854c863bd87409e570ec4795531f864a09ba98ec4270ac14c6e4368ab6a63311d44595317872a1d2298ad04915214c4e45e88aca62324640ae530f820e0f0c1ce530d84c2230a985c47308ea005a984c34b05614c1e00b85230c754c163c38740a60711d4084839ea4bb203c92e530184ca2f7a97fc47525fb040c1ce515f8ff6457a97dc5830f554be62938042a5ef197432c8a86a3a311d48e852f58a523804234846b146d4bce0eb8b4ca5e31dec3a252ef8e921ff43ff8014a5db043c230839ea5b314a4230845f25b14bae2938748a5d30f0460652e788ae0ff2972c26507821e046d68cd4a5c70c6c42a52e190aa1ed446a52df8026005c4eb5165a2ca0cd414852dd821a18ea96dc461148e0ee422f8f6507354b6600a92c2a5af033c01052d59012201c7b252d38ffa1ffc7b252d190ae213c17c8358a59f24bc4795191821e4642966c7fb259722f445752c98b06484a963c3bb1c294b1640289b2a587149c294801300854b060cb81f2a57f005c0098015140d3e061368f809dcb20046bd440988123b922b8c5710b9e167c26c41f5884607d28c4c53b231214fa95ec40506e90d7615c82b705ea0d7295dc3bb1ddd4ae61da8047024d366e1da8d9aa56f1d041368a4aa56b359459752b3901e20447b252b191a222a2957c0550cf6052a956c86d16ad4aae3fc92a9869a214a953c31906b541be88f906ea54b0f0c6244d578c921ac443f88911aae308a951c675015a041c7938eab191a291a950c849107a0c0294fc423084201da94ec241049a02b456e529b8d2a1a440b692998af601da94bd295150a0e9c540529587660eb4569529395260ecc58552918ede2092947c3f307de0d9c1b4840f081a2e62945c33b20a53c7e3a08f1f0e893c6e444907125163c6c946c7e50d7e227a78dc44b19b2222478d528ba0e2336444488a3184e1b0478dc8fb1e354a26028855ea50f1234199833b103e095415f873310c60faa942c2cf00294a0e3a487410ef214aa940c811115549fe42386eea4fb106c20c8076a4f71de4525527988ae0e5a93bcaa507622c0293ac8a1184e331a90ec2eb243945961739164a4e70e8c1b18245220949c61fc9206a4df1fdc3fc8012a4db1a14935cebb112149a67a18aab0eba2d3a7a1c74f0ed22ab2032c0651e850036032800c9fb701947ed4fbb80ca3eea7bec0651ef93e060328f809db3019476c4ee780ca3b9a76bc0651dad0056032801480270194009401780ca005a3ebc0650fad38060328e009ceb019473a4cb780ca32da028c06500a1014e0328052978f01945e3407780ca01da5d3c065174d499e1759132a4cb0aac566886d16a9498e3028607170d498603283fb07fa0b2c0b68076a4bf1dfc3fe925d8a3e1d0a92dc0651486004c00b801500861d0a92cc6f70e9e1c3292bc6090d4e332a6c5c64d1b1549561e38f26a4a722ec4564fcb80ca005c7e5525196d210f4586524fa402218c1c4524d95b609345a251df80ca477a925c2ff05fa0dd2924c6b10c0219246e4887f1b8a185470388a31122165418a82eb1acd491e3699039241d20be319863b0cde0442416c82d105d3f3603280171f9936b6032839b0e8a36b43a052458b96490e34c863b0d2248fe0c98f96a47b0314088523988de0fec19188b2a46b0c9c13752338036006427e8075047d48a64798d6190be3582912c6471995488643f88811681485e43f8b68a42b2d545838b3716ae37fc54752138f621eac19182d4a423019400a8013002e262a904c3a71b19481e19082d4a40309343af8734a3ff172426b8584a3d71a7434a51dd803a15fc16b51b580ca15ec03b91a78d3a45d60b3869482a72e7446b80d102a6030a5efc78717bd44f6086839ea14708a476d50578036044a817c81111653ebe37786f10cce17ea71dcda10c061f7c71d4f9783823eba730c5290bde469a336c4df159e36d415584df159e10bc43f88a31d0a1f7433685ad148a26f45028ac90f5616042e48ac123521aac3608abf158618cc31e86670cd62af44378a7f0c06428c6e2466d89be2b3c217866d0f6a3a143ee902f09be) (q (ReplayFast.packedGroup 6 0x429c2d2871909fa3c4434e84270d32006c27f85590aae4e6c27c84db29d23e5c0bb8633013206ec379947f1d8e523aa3fd47f0f364f444658ca727b951fe463947ea9d3429c2d2871929d2109c788869d00ee53ae9b994d4a9d3429c2d2871909fe155c27c86329d9f3b3c7c343d980aa0f62a73cafb29cb35c4587547f96c651f6a3f8d7128f9538e9bc8614a9c322b4a6fc6dd0c6553767e593cd257d4dae9b587368f071fd45c047778eee1e0c27f54dba4fa0ffa3c4c7890f2213faa6ccaf129af35c458254d589b64ffaa69c65916354ff69fe8b6aa9a30fec18b84b6a8af49f4a2b8076a99f0d3c25d54cd8c82191454354cb86ae0f0425a527fa4fe1bb2a64cec3298f3b4c6f9888ea98b102c58854c3863e0c8c3a454578586515aa60cae5087a2c3aa5fcb0718e22b727d1c7ed132e3e8aa5ec659162d52ee9ce861c96f32de4a5cc3a707562a82a5bc2ed07f552d639a8861244952ce3ef8c36a963227439b54af8d221a542cc816d00ed257e3bf878112bd52b69c98269002952ae3998b58a953494457154a7961210f456f54a585a6100aa51cae1087a2c2aa50cb6d293f3464594549d8c3a0624448549b8a2a23f2a4cd39304b64682a4bc643165552565b693d0a7274e4c00a54938fea4d5aa48d1e1012a523e3d5943d102d523657b836115c1522e049809501224682a44c53515e5521e1368396a90b2ae4a41cacb158e3d2c55b53b9a77218d245bc8b711595206762947aa8ff4f34576547da79a2c02a3dd477112151e631988b30b9a14b2a3bd3d9157151d6448947390b6220c5758af518d62bb2a38c1031ec951be42d8883153e2bd46a98ad0a8db221c8278f6f113d51ae6ca8aba82630e5c098839ea8d3290c7b2839ca8cf3e2430c546597222b82a31c0c9007d3e1e7c38afca8c32bd421b8b08a8bf10f45745365a6ca2daaa2ec1c10d25516ea1c889ea7d337245a34d0b9a1636549f48af0a39b473415684baa8b30b14a2bc347060151561b0941987565062a29d28527bd51469428214982700fc0208c12a89f2bc43588aec9edf3dbc58653df8f5a35ec9ef88169b332af45618d99158d513641482e510494f769ee8b310c8a2a5a186c3f1061a0fb273cc1911cf10f661ec8144a8972bb456b8b010862425a4edc19b13b55126038816b01260b52a23cf0f14c1511625b84bb07ae38d2967d2cf04414e569ca8aaaa8870d84572544181e63522062c0c5007d50fe9df889ea87b1eac19187b0a8772bcc5c88adca87350d43ef8ae3286f30e457c543595ea30e456f51a18026295c00a91a125bd50ce162809304b60852a18c7b724b150be1128214a85b025c40b542b912a22444418fc6a8532034a13c2c50f5950960b880909aef2d545ae8d7716cd4ebe1308397073e0f1c9d7542391961bc40dd81f2a8432b7429a8ae2a83f14d4586541d8b963752a0dcae9087a2b42a0cc4471741505e94287aca82b0b243d854138032484aa07c16702e2503c03b5043849a4d22685cb1116022c147628d0a92bf410c4af879ca823109c3d5540f9eda0242a06c399072e00fc1338f64a8171ffc1a7938a8caf2d2c32b8a96a8132bac32f8af08aab155c2aa86eaa80f2bcc21b8b06a80b1694348540195ee10dc58553cb802605da971ccb50dd53e367c68ac2847b1c649e593f32802135497190a70b4a13fc3c8879727f20074237845d06be1a640c983f907ee01dc180886b04794b8e38c92e2a8070c8418d8300a5c74f2c9f992e3280313543d883f90d314ffe59693d3a79a2d8a971d3cb27e64f4c85385a509fe155c9cd92e309a6135426d93f90e9611bc31980170b9e203c6eb8ec30e1a2ca49e68b54a6e70b2c3d852e3a14e169427f877f27964fcc26a84d32736136c3a58f110d321a740b983f907ee01dc5cd937325c54ff659993dd1a314b8e950830125c620dc2e78016a7f71ac45a353f9a6d24f229fbc633178e22a29fac80b1d154fce853871919694fc69c682cb0f5a1ec42c08816a7df07147b253ed85960c029e5c71927954fae56693cd157d4fa66e48aeca7cf0eac5d053c78036160c9e353e58d3a01da9eac09927a94f8e57680ef15054f8619488a8a7bf085404953dd8cba190c5444f51917e3d4274fc2c91d3e00529edc1c50386032c04853d988162aea6bbc6f71aed4f5e5798d71160d4b8e19492e2a7ab026c24053ab802e00549d553d38132070c6ea8698a7a3346459653cf9be622429e5d0a7196a109c9e553cd8c02190c30a53cb80364f1e9e38698a7933b0c44653c78326070c0bb53c5972a004a9cfcb5516d64e7c5ae53c395ba0eb454753c186521eaa9dfcb590fbe2d829dec643257d02fe2cc80bea7772bd43ef8af8a7733e5c349509795ae425c55253b797a626d29dac09b08ed4ece46688550f314ec67b2810d0a46010a9d7c0c902254eb6009801ea757004c4d953a996ca221c57b53a7842e0ac29d2c0c727054e8e0648a6b2706053a9d0cec3111d4e7e29a8b66a73b196458e539b8aaa167c27f539980e601d4214539784560c029cac33b160d4e4e1668214a72311bc2388014a71f228c450936d0fbe4dba9c6c32906421eb29c5c8c710a94e260e18692a70f11d42398014a70b2bf45798af50a6a2be29c1c18f02ed4e065bb8b211662191c5a5537f844e08529bec64316594dee0a5814d032a) (ReplayFast.packedGroup 6 0x492a9ec24d24e654b639a838b0c4a06d4a9653d393ca28b4536889d0e6254bc70b84eb27a554ee4638ca583e23292a9cc1bb031a07caa9bc5f70cce1baaa9ac6850c3e54cc3ee952eaa67231c2fb8667211254c69f286eaaa5f227c39890451d0a16f40db952d9f5a41eaa95c45707f554a65558bbf15b9549e0728128aa4b4b6c25b5523a5b60e62a8ec5f500ed546e32c8aea94fb0ec41d98a7c9e472d845a38f23104951aea358ab89a9b0e846a68ee2a9072be45c88ae2845b08b4a7854539d7a50328a5c69903263eea116c22d29dd407607f803e845b21b41164d4d81ba0dd2683c6fd0e6108b61168ec51a0e1c5c3a58ac9229614cc3c78d4d1572407438a871b27be514a80eca05137a29145658ec5157e547432186010892112c60f901ca8a7514c8fcc63b0a9a18d26a6cacb20263bd4a418a0d149a2bd454f8ad10fbe354c126923b227e227c37e83890e6e18942de8d4ca2972b24683822d0e2e1e7c8a5951b0e2a1c6c9ef879f1d8a1d2ca8e842f2436514c7d9827906ee47e444f5453821a043ca29803eaa4316047ef51f9948a28145638abd23f22afaa8fc1930d31546e76287170e962bac57a8af90fbe1c5438d93df0cb22284217921b01ca3884576810d021e262ca29cfdf0b02514a8a5cd07045a3b14a8d914b2a3947e636191f8aa3b3ecc450551b845a2ae26c7c64d0a16363c7104d07a9e221b468355178122280c04983b928d154460b586949a0f341c566550f91ca260ca874d07845a08f43e391a30f161e343a58d06a33f06d4a884d079d8a467c55c9517158e341c54d51f98a163a1463587370892112c37f91f89a0f341c3ee87ad2a322af43368abf0a160e7c0729202aa33084c69b4d079d0a10bc2258437148a26f455e8abb157e142c3268c6b1f6e388439b86fd01ca0904683839d01d20f0c53f5517958e2a6c77a901322962e8455b551591fe4fe637f90cca33f2b1c8cf861f1d8a1a1455c80b90d9a418454d93f90fba1eac2c18a6f25ba18ec0879417007d4fe645093f91579544e1da8a7ea7f311242258a45140a29fc3328047113e41ec61985090a7940d61259034a33f467c9fc8af4a33f3bd48cf87dd0f5629bc31d80e51e422ada9fcd0131dea2a7c568824d07120394a8987dd27f1544e0728bf90e6d54460d58128aa1f14ec29e85910bc9543654f83ab15a11c5e38b8558845b1c54116550ba4fa4b9aa54c8a3113e52a43ef94a6a99f106417983faa983232425f542391961bac33a9422a92353045b551f5869e0caa7cec80110a92dde2f48854902f11ac2348014845b05dc5bb823d045a205c9ef94cf13ad08b68f082d32a1615ec2c0822c902f21b40bb8b77047a47d49ef94cf292254342bd858105a608b611687ad253601dc40b938d1f39533e0ba9501176a1a649f8938d0af6160403b94cf002554360bb89a527bf160c26c87ab0b9a523a8fad50b27be47d2a85d1e105a608542c087ad064e205a9efc66d2a0147d69ef858123ea02529efd48f0b06010c0488093007e268400f93df0c761f7c1658a07253637249f290aa92bf05d44af8bb4aa13146426c550783e21bb2a82d0611509540e34a869102da15dc03b550182ea2ed485c83fd0d324f940cf94ff8b361a92a7ed369287d53ee0b994f9a17253d2a7bd3e529e553d600683fca9e71bc42ad86ee97172e2c04a4b7796ee53c64368ace96ef2ddca77c86d1599533e0e294cea9db067c20054e980263f2a5bbc86d16ed533e0ce80caa25f18046c54b77847a4fcc8d1878b0f1a1d2c89794cf16ee53a40b9869527ca0b2c85c89050f5953a600a801700264afc32689a6a99f533c0b986990af653a2a75c7dd1ed953a643f8891080a19b493054cf94ae290c00a80171eca004c95f8991134e142c3008ccb0d6242aca6787dd0f5a538e16594d5a7ca4a6aa67ce850e6e10bc12694bd873e27fa9f2c69b27c9527e335934aa25f1e2ca3f887f225d51fe8d193f3023605cc34c8a6f0c66507631d81050d054fce9c693f2a25f468c897842f271a228408d87dd038a4fe63d591eb94de18ea897d3f3023605cc89791eb21724d5a9f9c7f91c39046e00b8f6502354fae22c94ce92b7228c44f8315288e28b44f28b1d168e256c6e253a98fd623ea1a0c8fb12860d02853c57d002d3f1603a8fc49aef1954a5e495f8d32166c8ef877787fa100419082d68aaf0bec21644f982ea2e4a11ec86d159105de85385a50ab21ddc11e855902ee3904459941d101e1ce4456902f09f2490c2ab4719a53e0c022abc4db16c6525445f947c89f31a640b993aa89ab005c0b9869882ef156485385a5047a1c6427c94e927e6006c26a869903263e5c0bb8077037618ec6bb8b9b12be0bc417684db273613fc78885570de64fac46584b5079e4f749fe94e32286527a6bbc5a509f2135434c81931f2e18eca6a48c58f82371245bc6330cd6370a3c4d3cd1655156638c823d0ab21e2445b8f108f1335dc85385a50e3213fc2ac878909fa006c2ab939b084e3c4434c869d02ee02640dd948f0de64ea446293ce9aef429c2d287190ab21e242138f110d3a01dc9b993f88ab31c6485385a509fa006c27f85572736109c27c823d09b61d2c78886990d3a1564a70947f02ee06ec37988bb117e51f46bb547f847a429c2d287191e2213e42ac94e10d3a01dc21394ea8ab3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc40d874b0d0a1564a9a95312a672a844638cf112c21f7416c872b1d0954c628a88c510fe4764745872b11ee2e74613894917060cfc0d5c1ab09253a2e3e184111cad284e2fb86670c6a043c99f95330f9620f4a9841238246017437b822d06d61e7440d874b0ab2284c1d583b52a0a328caa088c510fe1bdc7d28bed0a661a14a97872b1d16309ca9e8b26aa5f21fc35a86b70caa23ec6b388912a5b25f40c394538bc61b62745cadb20922a32509ca132a82328c462887f0e96541437b8fa517da14cc342952f160a1cac7428c272a5a1f74a9e855515b62c9c0d18ac325ba18cc2ad8e8aa5bb0ee428e851925b6514a745c3b91d164b7496d8a27281954ce31986350a3a146408694171da154bea8286f71f4a2fb435886b50d6e54bca9988fe9427120c4668a132a83029c051952594c2195436c4a139946231443f874b2a0a1bdc7d28bed0a661a146d1872b1426309c2a4855b2a7a18cc5934da390fe1ad435b8b8323b22e72509cca3118a21fca8286f71f4a2fb434291d914262e743958e85184e1f745c181ab09260cb46da8854824708b43ce85f700ba1bdc1b585591b4654d48428122aa0b092c3f5906aa4ff477c93041238bee54d409150858bee3fc41d883b514a2421451e4ff1814a02843a5828f049a29247f88a51118e0ee494f8cf1106e1fdca924ff1814a028c7f88492824723143a58515194621fc37b8fa517da1b34342872b1142309c3ee953d0aaa464c678812307620eac1da8b0104f75414569412399e206d40d18ca30e961bdc7d28bed0d0a54b4091827b160133c62fb88c712c21f2c844496180ee07bca7b4903a53e115c8f983fb04fb0b2c03b427b83461bdc333896115a641843198635150a140428e8519021a197439a8a03233e505c13e8cf08247328c3a586f71f4a2fb429991d90926123c5ce88ef081625bcaa08f4910ce240c05b80b1000e144439a827b04fe1c3c09187b50c2e18f4aa18aed1512551c9f2807703da49faaa3c2cb1eda2e6c50355438c66147428c9417008554d63e4857b28d31a6c2d54ff1814a028c2178437092a293420283fb1c720ff4165817527ca489c4b14da3948a1d2c37b8da31f4b00ec01c87349b4721fc34286cd19461cac45087dd184e1bdca9f851517da1554a9e9193036a2afc4b08ef72a5a145443f8bed0dee54d43338abb1f4a368c39a4fa589262adc13f906114fe3e8632e81288e571bdca9f851517da22740db906b0e6200e42de855590fe54f483d405d845a0dac3ce8b4f155621bc43f8a2514ca27743a5855510c23e9402e8b430d6a1adc32a8dc51122185430b8b8305d616547f8405d90fe3e9437f86fd10c21a143958fa100b93e9618187eb114210bc224843f089a2bcc5838add082e2e4c8f983b902e639d48d194689f4316b46138fb70b8216f42178b290e6e199c120824d15ba18cc89e8635072e1464021810f06de5142395c86310fe068c8c981b70d8a06d44508b290fba1cac3338961071a2c1c56e83b1091e18cc20586350a3a1464579810d007e4a149a9405d8bee1b3443f8a2514ca2774299907b11fe23d4321954512d2236c492805d00c213b430c80cf151e076c33a934b160e0ec46c9455590fe289453289dd0a66206c3a5855516864d8c35886b50d6e19546e2889105d63e843f5808911fe2e0c4c989710f8a55042ca8fa49f43289453289dd208a1ccc125929d1f422a3a2aac5f70aaa0ec41da8b07151e421633a934a8aab21fc342874b13ba299451286cd2a8622843f58c270bee4214aa282d927ca48b458388c729ee15540f78e7500ee15ec2d5522d866a48b2842c8a10fd61f7461386cd144a29943428b2920f6199c4b09193210a2c1c2498add20c218cc54785010cba1cd413f919eaa8b21fc5128a6513ba190ca9e8d190b2a2232aa1c87f113a06dc82287330e62092c2de8c5720f63e4c3218d4910ce02dc684553392e255024b0c8c70bee199ca9986eb0f964f921b5c22d0f3a1d2c1b589609aa3018c5ce89831706178c8c986d68ab31d2c26d8d510ab125865578b5916a2375c4b053d385de019a4b0d3691146227c3f58c5b13ca28b45368ca32a7e3eb48d58b4714da28b44f28c5b1146227c3f58ca32a7e3eb45859535165a1146693864321c618040d980bd0c4e0dfc0448d4912c20d9c22851ab8caa37147038fe724ce22427d6d1d923550dae5ac822d16a2375c1b5879c94270ec435b86b50d624f4c45087eb11fe25c4aa08fad243a284a9e9c3b10d6e1ad444e843f208a54bc47f8a13043e0b9417588eb0522287c025436ba6d22abc3a5836aa10b093439a8e5307150dae28a8ca313ca28b4536953f06d60e841d583b515c22a4c8428c272a7a4124596508593ca28b4536842f113a3c9c3988b2d0b7a54f21b5d53f0a2a328c4f28a2d14da14cc40d868506d62c2c9e98c272a7a2cb4a9a8b470d6e54bc044821b048e2524842553d8d8a190c5c18975173954d66518db52a6954be35b8facaa5b2e8412683632a594f4e65189e5145a29b444e93d32a5e190c4bad11b11210daea9f8515194627945168a6d0d0a47649e98063173a309c4ba8b832a7a1b14596836b2a83002412385110e6954fe27587c10e190dae5708c2723b227945168a6d11c62e744778b831e92464c35b81b510ce123c5a3840b20c20dac54980b70cba) (ReplayFast.packedGroup 6 0x423c2aa872b184d55beab78aeaaae3546c32c956f9ae22bfaab2c17123464f2aaacc98b0122025401e80411ae20ac41e68a4e9d9736d41168ecb00ba5564562555d8af64782aacc87f2ada554c44884052536559416982d1133605d434c8c15093a53b62bd935d833a01da765c05d0f2a5564765947f26dd3b2e3a5805d2ab23b2c9ae929b2ada53b416982d12aba1a942bd869902ea2692aaec19d02da1a642c089a5093b540424e8012a9db53b4aae86a4a9db05b4a76535d8e960174aac8ecb2ada4d7494d556d8b06468c9f984d4a6bb1d2c02e95591d964d7441b82a5055a55a4ab5c07326ad55a603b91df2ab706741ba535d8dee1d2c02e8795045a5564765955b079a105cab282d305a24d742bd8c61134e00f40209567a74e488a9aec07724fe240c0be842f08b6468c9ae5565a6a20fec2bd842f1f861ebaaadc74b00ba5564765955f05a20b4caac88cd0e9601743ca86f71f4a2fb476595650af6168434c88550fee556aab2c0772ac2558e0b68698aac308b42c087a90bf24ecaaafd3512abb15ec3d8555b82ea05cc855896306d6280a9a8d35100ed3b2e7e29553244e2ed456382cb134a3db4a1787dd1d955566116805d2aaa21baaabc7dd04824d22aaad55329a954d62fa9534aaa710741a982cb04620c0244ccc3915c901766da805d11322d8a97dcee725f627e244cc899045a21baaa5d1e11c7215ec93e4c89887e3eb24b0c7e90a1e1cc244cc05d045a2d545ae8ab30f3a1d2c44c8c8915f6258443f8c5b2a9555361dc8396aa97328c37b953f19e321fc53a8a3513da4d54451496180ba2d741168b5515661e7437b889912c22d2c6518c8915f61d2ca9f8a75146a27b435a86b719e13f2e120839699e354145c18cdb1739322620b8c8924fe2e4c1fd857b2a9a05cc16891a3002d32268d1845908b653a24b0c5f70f124a7c463874b12c233c41aa87dd0fee1fe4a7481e919fe2efc572489995662c3caa58899209e2bea44cc87f1f96554c93f80750af617cc64488cd1131554e43f8c20aaa311ac23494e89f9717dc3c48fcaaa9705dcaa5857b0be61e249b295470d32553caa6d1e102ea27e2aa5cca302ee1bdc3a5954b16964d9435a86b72a8e54fcaa6954f9ae22beaaa6c87f24fe0f2453a8a3513da1f743f58b83173a05f403b86a51eda2ed44fc554b9f962becaa4c40b23313f2e8ef9549176a489c34889f90b020b4c9f9840102e63f2aaa4d3e505962e6c90c840113f21a3c8f0539785924e5aaa3c5832a113d068bf8ab88fdb49f4930436b918a3a2c28a8da284f7028c052849280bb0dac116879d00ba09ec5a789e1145229a4299881b10fe1fb42c685f30f122d1432a8e071b8a227c4518f732a8d1fb643f89e1145229a4299881b1e822c243f68b450caa381c6e2889f11463dcc3e095478f860c546a84f4190fe3d0457a88a3085e49848ef8ac6a15b004c7e650858b621cc27f8c57b0be616aa13dc05d045a0dac3ce8533103609ec4ee8a65144a21fc7f88b430caa381c6e28891113e316c36982eb0fd6164c6a84ff190fe17dc3c48ff1210a2c1a7f8c87f1e822bcc451842f24c2477c562427b80ba08b41b5879d0a66206c3a5827b13722804520887f1fe22aa432a8e07118a371428a8c5b0f8635427f8c87f1fe22a84842c5f70f12227c3ee8cf09fe3290450089b910fe227c3f487eb1d1642b213dc05d04f642147f8535599b63c527f8c87f1fe14c564be85e29fe3017444f87dd06d63fc403993549fe31d2c02e827b1fe2551c44f87e906d6228c21786f71f4a2fb44628ca323562b0c98a8af1129e3c52aa3c6f717da3e945829543918a46aa7f8c27b00ba1d2c7f89085a88e284e32a8a609133226442a83170f5d09ee02e822d06d61e7450983b107560ed42fb878904f64214522427b8dee1d2c7d2950510fe17dc3c4889f18b6228c3ee8cf104f62c0469386010366219c47f80bd122a03da98ad29f2a8e2e4a7f8c87f19464c52509c22d06d61e7402e8ff12a8621fc3a595050dee3e945f685f70f12227c62d88a30fba33c450984511601284e451842f0bee1e245098e0d24fe2aeaaa3c3fb02da09f27f8c5f70f123fc4522554399461d2c43f9315aa0a1bdc7d28bed18b642b64518f05918a3eb2091c1d70cc635e436c859124b1047e44390ac80bb0174116836b0f3a14cc40d874b024629a451489e1155a21fc08f8b4526de371435a86b70caa22443e087c31e0a54b4a9983ab076a4c5456f55339eee3a141848311051554b610d870b0c3a18540c48cf29e0b28a453488fb2a5a33a208fc7ed16120ec408f47ed8bee1e2443f88c719e21f7441b87f70ff23a1452b842f03d234d425d47898f9205dca9a411f8d9a21fc4f08a2914d214cc40d874b0d0a120c8ec8e8b023e187c5098adf294e3a1461387ed0106399c36388630f12261a3f6c87f20f61fb489f899910c61e26a9f8b9c823f3a2c43f91d913c228a45348b2b0d861b1432186010f122e74a9e892312de0cbc21f84931d0a076c189828f023e047430c8f0524051e26275878882470174116836b0f3a14cc40d874b024626e45008a412a662aa44628dc50a2a1f0ca975533aa8617dc3668a410dee1d2c34285592a6a54cc3a58515118a1b3443f8a41140226e434283a71d162a743958a13184e54f455255438bee1b345208a011372)) (q (ReplayFast.packedGroup 6 0x1e54590887f0dee316c2748bcf2a7e1c3417487b510fe29d451a89ed113e228c3ee87eb085e3eb497d84f9161d0646116819110dd20fe2df85b51b6d194e67e886120c506460c88ec5005e08b402e87950ca620fc5348a2913c22c6c57a86590416227c451842f062a51842258ecb168a451c8cc46538f2a27745328a2516322bcc451904f085e501c7658b430ca646aa765c789139920fe0c88ec5005e01743ca874b0dee20fc62d8ecb1aee2fb428a8fa5288e49ba9aac20b26a949be45188c50dee23543e18f05235649bc5784ecb907e0644762802f00ba1e543a58789275201dc0be8c5b113e228c3f5842f139a1bdc32c84e92446009c46288d5211e3e943e18f151d954ea616c8ec518b6227c45187eb085e0a84765904f142229444e488c524df3c54850c40f23313b2e4e28a0d149a3c1457442a186a60a8241fc6f703223b14017805d0f2a1d2c575883f0f12413c4518aff085e27361ab83cd118e4a7c25b47898bea1e2241fca55142a273458b8d712a7e46aa150c3cd0842231c25b419190fe01748d3802f113e228c3ee842f2ad649fa017c02f16c600bc566802f107e2bec02e8795164208b45aa8b5d14ea28d44f6874b21422d2c0c8802f0e96017411689ed146a29d45ae8b550f2a2c8441f8afb21422d2c76582ad0541428637b953f19921f0c8ba42a182ee4f941504ecb805e20fc02e879500e23b2c9b28fc524dd3b2e02e823106a601c457d887f1d96489cab88b0f2b0227e47b687dd1b2920fe01790a11599064641e883f0f96064473a529986222282850c02f00ba1e54590822d16aa2d74850805d0f2a00bcaaa947f26c9469e3e59552a2eb21fc35a86b719b64d5447793a911410a86a9a8077054254444fc4ecb9a6a35c49d98b0e8aab037c1ba420b8f86103472b402f805e08b45a8822d005e01743ca820b0aa9176632c8afe8aab2b249b48dd7163a488c10b85d8841700bc9b4822d1bae01743ca827910361d2c564953f07c615546bb8b471b8a31645368a2d16b22c74448836b09d2082ca5d45558d9a0f8c3428891163a101491182170aa9176669a93cf163a4e741e684e90bb120de5da8075083a08c418082c7058620da4d8c8e912fe01248c448378d2a1a440b990a7012a161a2aac88d112229b451689e516b22c749ce87c109d21874066818906ea499c1d09530805f00bc3da8ecb07df3b144464191a7ca1bc40c68694805f08b40c88ac503223b2c01782ad045a0fbc9b185550d2a1a442bd807702ce05aca4d899a8aab01741168795055a0fbc9eb83cd1d8a22442028555282615ec537868f00ee067468580ca8aab1e54156899b044e468c1ba852d033a20da1f7c1772a6a4f9403b82a12a22266a150d1a729350646765802f1d8a1d2c0c882a111223714175855485430ab40bb953527ca01dca889175134906460178ecb1d8a01740c882a107de1a54348816b25310fbe3a587951d8a0fbc156827913621ad435b874b0f2a0ab466d8ec51122371420282eb0f82561c8d1852d106e45d68ba949ba3464b26ac28014936335dc5a28b1713b228844fd86f709d207ec46a8bcf0f8643d430a43ef95d62bd466483ef11210a8602e87951d963b1401781911aee0ab43a582a11122371420282eb0f820fbc6b8840f13621ac435a86b7282615ec537868f00ee06740658d0b26de29644e88a192935342e08086830c6526c65a28b17160a1bdc27483cd13622f3a38cc21708a50ab600e92c885433b2c76288910e9601743ca802f032237141f7840f0f820bac20287190d6a1adcac38227234614b441b8073032606741ba8699079a0a841569561042920de03b857b26ae3b1c3ee88371d0a1a642178f97288a18ec6855587934200cc4b1895d29351c666bb8b1713b2298451089fb09d223bc0fd8f490c290fbe3e08d7715d62bc44e28a0d149a2bd4274836b0c3a082e0c49266832305dc3ca82790e9654d49f28077244e1c64a8881772a6a01dc0be93e5244e1a445ca8695236a05440c8818d29d6561c21b922f08163a2c6ca87c107de0fb43ee830f04160afca0b894112c6257447b55879406293cac2c7f9282d53ae4638c008e3305f457589c5149a2bd427486f7118a1c4492c82e911ee24c411081fb2a22262a017cecb1d8a08b402e802f29d608b438c8ac4a9d72b14579835300e208c4ac292272ae22c1cac08d9529d6266aac2cd3527ae4ece1e688c7180255ec1ba957d01bd15564488dc50f822b0c35a86b71572103c5638a45137a2814a4d402f9d961554017526f8d2a1a447cb91ea805f01747e2922700e23b149379581005d49be1a98d352b051c667e2922700ba0d4c03a822d0f2a08c4ac286950d2205c42c0926f278a17e416287192765561676282311a6a560c0499558805f02440175583844a0b24180557184620d4c0388075079a231c94f95712af651641ba93c501bd560634a8b9502e2004c93794268aab08b42aa886eaaff012429f557d83d21b8c937938aaaf70f5c0f884beaaf3160c51155779da2040431a45558d0a1d2c02e87951d963b1416c86cd04620d4c69a957706020b148d18555002d55de11886cd06a601c416c8ec50d0a34d418082c9058a5564ab286990b02004c2aac1a32ae21554abacaf52ae735c45845571918e07a46004555aade1bdc7d2851517da37143e0957109d2) (ReplayFast.packedGroup 6 0x3b2e1e684171d6a0ff4a808ecb06e93dbe74281b7085e0f34333861f144a2994366868503e2013c830814d15ba50ec082923b082e0ff483d8f6f0b5a3d9285fc58d24c11146017845110fe35945ad4f6f869607c4027814f096a11649d2425b84b64c22395c675079a07c4027814f0abe03742e885f1105201dc196914688a307cc017822d273e1e643cd872b10fe1bdc241874b0ab2145444f943f1146316c3ee842f08a242fcaa383c11ede50e2228c535146227a4538887f0dee11444e150bf8fba199caa38f6f287218cc75e868100853dbe773950129151cae017853514e21bdc36681f3045a4e7c3cc879b0e961a144628b610ab214543958f6f10dd1cae37b8e8512b61caa7b7c535146227a4538887f0dee1f743f4889d1ede270c4ad953c9edf28c4538887f0d9a1a1430f86672a8e41ec0d181b523263dbc85f8a95075a49bc57150bf8cce0f340f8804f2546329c0a78ae30202031411390bf15f24e0c8918c150482514285fcbcb0b0252627b7c1b513d229c429982791ede2a5432e919f024a256c02680d320813dbe33383cd03e2013c9518ca7029e2b8c0628f210716089c57c82411e0b0b4c10a436b8f7a37120f9c22d005e07cca11874b06d627745328a2516a62d0c58387df10fe371433b8e85113e1ef421f8da286d71d2c29a887f14e227a45188b0d16920dac62d8bed0dee227c4518f6f0fbe1fac538895b1e0907ce0f98ac703e608b456281f3005e42fa0f9c02f045a07cca11cb5b27fb450c5a741f3845a07cc9eb81f3005e14d49dfcaf91ae22c329b8c6670dd615243194345950635c454241f3805e232c116939f0f321e6c3a5834516a62c1c3ef93711652199c75a86331c22152428c91f90dd61bcc0de869d03e65264abb537190fe18043218c1f0cee227c742843f2a890d1601788cb045a4e7c3cc879b1d6a4dc44e193bf176a1a4434a816d02e6508c2f885eb00ee4ff43ea88370b0e0d1485353fda44e50cc8d053bf8d364f9489291df019a0dd41dd93bf27e33b0c6e253bfa3be49fc165840102e61a3c8a98a2aa6e31bdc3a5866718c218cc28085490e62313c37593bf242e4f9493f888d0f6a4fc2765c16d01bd3ad6118822727ca540c5da948a98c31a6c2f886ea938714d459747898c0e0352017c02f18c22bf47628eb5045a2d5c5af86f716d61e245a686552332270c5674789805e2b3c017822d16ae3ad46308ec515fa3b2c9b88b6b16be1bdc5ab8795164623545b287b50f1255c494f807703de53aa9b8c8c716ae2d7c37b8b6b147227c453c874b0f3a2ad4a7985f703e21bac54c866716663e24433953f19460d9c9fe912509c6034c67b88ee9d9700bc567802f18c22bf47628eb5045a2d5c5af86f716d63b2c5a686552332270e20293710f2a0f344e15371969a1d2c5b58cdb16ae2d7c37b953f13e229e420688ef12da223432a8a390f3a2ad4299952d26e2138c67b824706ce411462591030b7e18042884cf79e9233dc4694ecb805e318475a88c70d364f9494f83552aaa1e54abd80531d962d92aaaceb527ca0d5434d929f118e00bc6308afd1d8a08b45ab8b5f0dee2dac3a5879d0bee55540f881e90dbe01442ac855f0a023b2439883b925ba1f74599938b224a033492555558de633fc3338ae71f121d42a3fc5011895501e3e4955c98c300bc5678eb5082e00bca3f802f1d6a105c1168b5716be1bdc5b59407169a3f1432a8b652ac22b9c63083a107562ad43ca89c39646270c9114c61805e08b45ab874b16d62d945af86f72a7e3ad424195550f2a2c8c66484e90f86318451f55559d6a08b40178b6b0e961e742999554aac3105c22b890325ce38e42d481752ada275aaaacb5f16ae2ad46518b650dee54fc32a8417090628e44f88a7918c2224444a8a3f10ba1ed42718617019a554c1ba83b915ce2f74764555384760844aaf4c6187c627c453c913302fa39d4ab6817d18c201daa03d40716c954d61b388d2a82723bc5ce88fb12fe073ca2952a1858e08ac9504eb5805e504ca9a84052aa63ad45b29227176a275c898949aaaa72d940cf8e752ada2b3c8ef8c618b36478463089d6a827504ca9ac02f2a632c446b88afca82700bca09947f96ca2ed491389d705a638e420081c302da39d4a4d541396222d946b88afd282616a43e58e7503262b3c9a887a70d31504ea03956d28fe526ca0989d70b023182a5dc2cb080151fe0b983fd0802071416989d701961a640ce94fea827526c96f89d705a24862a03c69d27ca39d4a0382cb0fee1fe496f81730801501e165956d1eda48644eb53b3862e21529d4d06502da4bee19083fca4df4b743194ecba7ca0d5c34e8e752b063b2ca759147278e55f402050ab802e42aa8d5d27d08b212ea8a3c3cd04620ac2150c795163906461e086811d7a304a017c191005e2d8a02ec3bb159100be0c8802f00ba1e5411682a092b71f0c38782e71cad0a865a8936905422d646eb889f1146316c3ee87eb085e29b451689e5163a4e744ad88d515921a443da87c31e0a2c2c1ab89cd0b2e4e2a150d36916b2227c4518c5b0fd610bc5368a2d13ca2c749ce8cc90f863c14564895b16160a849f25055a0aa2ae27d6ca47272533c605380a114b2142c29e44f988ae1fb20c8c02f045a01740c88b5d16aa2b3427c86f715f61d2c43f8c5b2a7e082c67844f98e96))) (q (q (ReplayFast.packedGroup 6 0x2fb4aac4d0b805e1fd40bb80670f3a3fc403b8f6d08a61eaca14858314062fb6ab286949407262c6b88a0288a7019c727802f0fea1d2c229807302fa01c420f816d24fe4d445d68c45085e11c43d582d3176a16042c189fb134200cc4ae89631406266c01f804313fe195437b863b074e281ca6e860109d6138c8688be111e635846c64453805e1fd4a4982cb26a5019e727802f0fea019c7e288bd00d21eb4457920708ce526a033ce4f1f8a00bc3fa80670f3a114c3418bed055a0d1475a819d033e468c3d6852d0c66342c1138375074246042178f9f279a55bc27493d69f3f2c9c5768fe91601342e903918097db3f1475a80730326067c9309351175a311423882d32346046c00b89a314ae004c87992bf01de44bc4d344539f8a0f4c22982ad1d6a06740cf819906ea089c154814f028a19ec4c8c101007d114e1e98fc51d6a01cc0c9819d033e06649309569175a11c4154814f028a468c33d86311a163f6a033ce4f1f8a00bc3fa879508a62fb44c8819d033e468c3d6806706ea0f7c8c09387240d2fb63ca8fc5005e554c4c880730326067cab48c4507bd26467e29493005d114e3ca8e4f1f8a00bc3fa874b08a61eb4a49806702fa06740cf837523020e841de842f271a481c7f981fb2aea47e45b6947d289634247cf827b27ae1bdc5f68fa52a7e138c4c84f9f95a62ba48018aa0932343446b888f3153e2b4446d80b71741114e0178e4f13223ad40c9819d033e114c9d491a32ada12744cd4eb59f8a524a4c8c7951c9e3f14aa9802f0fea4fcc8d187ad0f56524c16985830d1e05f40ce819f29ea425475a849d085e11c46a690f329ba2684019895d12c626445d08ca309d6138c9144f6f9e1e282c6518be1248d3b2e93886989d6b19bc768810123f1393e8bd802e9aa31f8c8358307104d338e3f1881d207e2e0a365c2cb0d962e6c4eb495b874e10ec6c648759586198c53f46cb859648622bbc31f042609da229c2d320c908b60ba809483e715cc2bb8530818719d41e980dd03da3a02017c22d005e1e6c3a580c303e61b2c2298ace8f2718b42868b870711114e5a68b6916ae2d7c37b939f079a19546b2934310ba3b1410b8617082e114a365c0c316222b3c06181f3169a00bc5b4822d16ae2d7c9cf87990f3609e43a5887515321b2c59981d70f6e0ecc3c986f70cc64d0c10b8a3913e229e413c860105c254fc30b8be11792355406684050d660dd477f83bb15cd1b2e0eb87b707661e4c37b89f114f214cc342861f0766198c3db82e12a7e355447788f32456261447586cb009a073243ac0c303e62d341168b57005e2da49cf879b07a621d2497c0cd257921d63db8b5f184a085c32a8bc9111a101442e872b97760dd20f9c0c3159e030c0f98b33045a2d5c5af802f16d2309410b87b7273e1e643cd8875079a1cac54c8651111a3b1420b892e8e570f340f88675009e053c321872a90eb030c0f98b33045a2d5c5af802f16d2309410b86f70d9a1edc51c89f114f24e7c3cc85330f3609e43a58b11119648bc57e8f890c8654fc5f0895b15320ecc1708ce31a4a189c07680e91aa219dc10e88749aa323bc5ce88fb12fe1f8c697c5e11049338e36685330d0a34bc16c8ce3039253da697c8ef173a261447486c9009a467a4adc67507a631848ef892f86ea1cae0668d0883e7030c0f98ace88a310bc72741f3845a00bc3cc866701862d5c5af8b69184a085c37b85590f6e1e6c0f98451111a3b14765845b08b2384496f4451879a199c0f8804f029a041444693691d8a551cabb8e11293107ce116802f0f32199c0618b5716be1bdc2ac8b69184a1edc4f88a790f3609e43a58b11119648bc6308afd23be4dc4a9f93e517924344446841326d223ccaa382cb125e18cc90c822103f6010a061c02f045a030c2288b53169e1f7c43f81f326c6227a0f9c22d08a221fc0178b53169e1f7c0618b4303e64e7c3cc879b0e96227c74286b7085e1cac5a987df10fe227c5a18a2514ca27744648dc511221efc3de840522ea47344ad8af28e5721fc5a191150fbe289453289dd090619bc79a8add1b8a1954448923b1c7a2e443de926703123e7c5c14451845a00bc3a587990a664e7c06184511a5e1caa4adce3507f91cae53889e914622d6c90b8b4926da2cbc37b8649118a381c4ad89610a2a3542228c22d005e1e6c3cc939f03e6030c228872b1a5f14d4a11472ba42e2d242418a3113d229c4aa144518a661d2c228914314e227a45188b5b16922a5437b86b50d6e198c462895b0a2a23ec4be90ff11dd114602784512845155629a8b4888a31bdc337853308a215646278f3d1a5d11463a58b5b169214545ad86f7146227a4538874b118a256ca9740c3805e08b42288b53169e1f7c43f889f08a208b45628451045a00bc3cd8799273e07cc7b78b29169e2d4c3ef874b0e562d3c5a987df273e2ca45478e85085e1b1436180c30aaa2bcc8388cd92a8915561e6841723e63ad4a808554818718043ef8e85085e29944ee8add287603bc71e923b082e0ff49018d4902a20d9406780c28e570f343a581f10cea013c0a7814d0c86180406680e50c32480c26d85011d0a157c395842f0be20a7c94f84b49edf21fc5a78b530fbe227c7b78ac4a4df19745474f6f879a199c5a78b530fbe120c742842f1ede3b2ca1d86331d7a147428c86812a2d) (ReplayFast.packedGroup 6 0x11d47559170a00b19f49444275aa8e47e47b281c10216043c01f869904ea1ea410a4ff1a44e3f367e2914a934b484452b8f65002e005495f8013134a220c501895d1f9a258c019801f19b6314c446902d208a43cc3de83610756354c6ccd0cd11e5046e1538717260600bc405880d00ce1e7c08d852f144e21b43a587dd134a51cca3d874b1aee2afca398bdd28ea22345658ac3080a0bac3de90051fe22b1c6cc80291572103c55e8ab711e6388426e8e3d21953fc623388c3053e49c208dd37f02363f14348869503823fc29bfc02f023643fc8a5852d283a51e28a5c583244e452c15653778dfe234a981c02f054e486e436866d1165462e11e82a6934b00544d24f61949a44ca6dfc581144531469bb88b297e7119c2a2d21114ae005c00a92bf002643cc441899b06c21804628449f8b0228aa153c2a700ce1e64017874b115a22a421787dd0652127c8f5880b17e6151423380171b7d2fce98584751b7d15169eb854518ca55d45f9906b0dee220c3988a4d15da2b44287850d1779127e19490ff23f22f1c9228f64854f00bc24f88bf00ce3d8415394c89ec32d6c5a78b0914a62bd2153c02f093e22fc8c580670f321e6c7b088a70fba1b34299874b28664dfc15393d68ab30efc36442a7901a1f743a586f720d6156439882410a02289ca11839724364c0c153803f042a1ea416493e528b950ce3a586670c661404214cc4d27ad0bc65d382f108514dfe9eb8bf310b6217442f88831f4a2bcc4e28af9149a2ba47e38aed15a23544a9f92590c862f842719209087623944c185e110561214a154f61805e127c45f918b00ce1d2c4598f6126fd50a60df81c502994dfe459937f1bb5508e9088a4f21ba48ba9bfc42f10b6217442f88831f4a2bcc4e28a4d15d23f1c57692590c862f84271920915a24c6423992109ec310bc0338799005e43fc8fc80e51eca11cc2a2c5451bb74f5c5f9c88d11223f1c3db840b1619151642f888315d2376c568449f80ce47ac0338799231600bc24f880d114e1f7446884830f361d2c9d48545244e36fc7b0937f110614cc3a58bf328554dfe34a81c123f13d865788fc70caa50ac4468f6110ba4dc60c486169b7f484486e80a88a8b1f7424185330e9650ac2a28b6d26e2220c5f9c40f081a22345f98dbf14ca2d4ca5087bd11e625a427684c909861cc26dfc8830dee1edc8358dbf27054376009801521ba266a2a2d42b080a20343ee84830e9647e42a295471eca042c0e080910d3215ec3d486a502fa06747b08883111a4dfc56293cf879a089c1ba537f8f6e41ac565824126fd3d863ee8af3138a2be45268af1184a3d849e5c2e722654ea65ad8b4f15ea4e9e3db80a8a7074de43a88ae2a6e32bcc4e28af9149a4dd437b93432a7e185ca15930985ce4c1e0c49132975f15ec5d7449f80ce462c3cd802f0e96127c4594225812210941128215053e560a950c351096949c61e084b5037a0e6224fc8d108ca119c251849f002e004c52b8a43002a266c01e801f0dee4e9c9a1518b80ce462c8f5cec31da622328c5c067005e202c2c0918b145647362d48690a3171604017880b0f55460623895010121019e01780672301419634a86f1037606349e548378b361a62033c02f00ce21b426f4067805e4604033802f106e11bc23894e920ca26aa8bac5811ffa547c5ca5065805e019c41b846f08e253a441e91a316c5212620e92a087cb119c23283e4906f019c0178837117a21240338837005e119c23294e9117a26aa7fece752345212645787f516c520de03394e687cb26aca7442a18816220c91783eb0f6a3ff2033c02f106e22f442480671bae0f9422e88bd115e1f743a58b59165a419463582a1155d0f960178837117a32a442480671bae3b4c5968af707ca2b82832cca9115e41945704a2f875609341b08a2ea0cb1f745df4bdd94d233c452a4837805e41948c588371092019c6eb874b16a22d645368a2d13ca2c2c5968ae1074e54fc89a8b1d0f2a2abc651824d27fe1cd42718bdd23b248a487151358c8644d24d9c015002e266a424d1cd22e920de017883311764194033881b0e96425441b85330f2a49c442489b29edf09ec52849b396da375c5a88b5914da28b44f28b0b168e2abc5708b2d27fe0e9ca9f860109c6328c1268f6f0e6a18945ee838b23b210e470b4849a12a2edc45991f908de3d9428e882f00322ed47e2895e906f00bc8328833107a212445d80671bae1d2c3ce91eb24e220dc4d952bd8e6a0e04433527180ce2b228f5c02f106622ec83280671bae1d2c7e28ac9136735dc5a88a6d145a27945858b1d21a247a4a9f91d909d2224447788f327a2185430e84051e92242c5db860703f6035484a923912be1ddc4d9811714d64c1a8e6c8a923f226ac8c0880327dd45d645489ab2302200c87f811a915711cc45550ff838a070c7f88698a0cb019c81fced3279d400e8cf8047067d3fc68fc91ea9fb707bc3784f9f87ae12f27b6c46f1dce024a75ac013002e280a033c06710dd393e0098a02934b004c4d242a987a6053c154837480cf00bc3fa8067107a22a25f6c6d529b1019e033802f0fea114e45e88a880cf2fb4038802f0fea1eb422982ad00e6019c727949b281e1a52727d4490d2936365808d7115d9342e4328a3297db114c033802f1a16524c3fa8f6d04620d4c3d594290b06)) (q (ReplayFast.packedGroup 6 0x1edc5ab542da85a2b1aadac9e5145a29b447e55b393ba289453288fca14f429c34c55b1808600fc31d55af984a2d5aad6c34d2b57098415c4bed868a075c5f652fba5f61002ad4cb0518e22b6aad3c10f1ec956961a682b8ab47260c2f155a1863e0c941fd559f8aca158c2cf85fca8bf0e1c790945ea0131a6480486949ddf11a477743a387462a6aacec2330e45566e5358698ab3318cc537869086bb11a41ae4c8f820e323aacbc5a709fd565601f804107353aa675493d2ab272d5ca0e8dc8a3034e448c092beab0b561c9d5540785a656149a987f7002a05cc200940723bd564606c80fd019556163fc82d126a54e467b6801527225612ac7cbaf00ed2f063ed940d1781481690289d6a2cf1d5c8b3558d9eda4654ac28a569b97290c7b28dcb21e53b2e76587b2ab1742e416b4d078a1a341aac4c4391a91561e23888ac9ebf1ef47af543388e256124d9d4332b0a26cc7b6cf6d02ea2eb2ac2c173294a4602a19c46f272211c400b9432a303025cabe9180ab0311bc2388a4eaafb160c26a4f6d901a0b447b685830f6555c68ca858110161a4434c8fc5281a0fe43d7556d877e144aab5cfc528195596280855caac7228c44f842f0fba3b9aab0c5812ac63ff2aaec58305a602424e1c9c31651510607a9440aab339d49c5541fa83e2c1aaa9c2ab2aa62dac57d8acd26ca21b45b68b5d16aa2cc430088871f6e28d453a89ed11463bf49aa5553aa860aac5668afb10da554aaaac0f311a63d3246fc8ad11be22a2aa9cb5511060f946b28b6687cb22f41f288acaa8b0aec15b831904ed550e15594e69be3215c6f888509cab119472a49a78026005c00a89a6aa7b1f1c9c6552f8b4617f2a96c67503ce1bba746c6750bee3a32923c025248d363e3ad8d8ea71f225c9c751598146456295cc6652571547e3b98d9aaa33180c9e351f3883e47ca9afc38701ea03cc9af5287a43a4a1a77fd0b51dfd00463a980109fcf3c3c7f352479e1e491a644c87f1911054e7c981529feb19947fa528f91064a3a517c75d145d12760ba849c85c3197417050cf814a433a837c64120dd141e3618506a2970ee48a54d518e9a35427b0c9c51ec10d060528340a1eb009c87a48b78a4e22daa68c45929a14e8e0e093a2a75f025c9d751a1802e46828acc02322b12ea63d38ba8a49f093492751af8e9e145284ec63f21391d7e3af91aea9331bfca4c50dd802e4372a82c7532a0935366a68ef4aa2f0254a8b4c09910a3022951c3bd25454d0e3b09342a78f22043464d6d87c635b27b6c80d1ed9451e1a89146a4af4f1c91346478c8e495a724c66f1c913df61368f7c9d9f0f8c76751dd81364772a7bc8971d8946de0dd91b680cb0bfc03254f5973a23bc5c1949911a5367e1eb8d9ea9e740f427654dd8146029424a54c98d6652860e786d4a9331f8c1278732a9271f8c14087328adf1f845c144d189a2189c357856ea91311d4908547d8f8e468a9b0c8b30732200c4009470a38b14048e24f1da6c24de45978a9526da3c72a3cc91902bd33ee3068cfaa8eb219c6848f4d0dfa1bfca39c0cf11a551be2f08828a897085c1ba5449a87a277c3d84fe98a0217442ae455586c22b4c7f48a8081bf2d0c5a285551699031e063818f01bd50fe6b88b10a87716a42d08858a87302e457a537b9eca004c9bd54338026266aa16cacb159e14d45625423864a09daa0ecb530fbe2d5aa0ac099285950362d487daa76b50ec5ab537f802a4eb2981c4e9164538ae19c8e2aa5134a2457e49b3802626ca944d48915f149c64358ace82370aac08d5245841e010291fc6011549462e63f8aa4a2974b6ca0650ff8c6a18cc5378e20a1af1a6c2b9869091bf202c46f50cd86c21bdc300870d09d6138c39887331c7a143c1298bbd02a62e0a832c8a920ca22b2865c5f5253d41964d28e1aa00b1a448658e218d2248fc34c411b823653bc08d80671b332d545b387b701522bea46fc46508ce53a23cfc5cb0b0d1c6e58583a715c11c5e8718b008a5f02649da44df88e622ca0d2c48d091e0c140d288de884b2b1437b8ac686bf0ef4089411b8236462a153c099012e204a13ac8bf195105c633581108237046c153871700ce00bc3a581710f3e137c38a871b10da4c0c4068275101a1f747f08ff105b21b941af8ef7084a0c043d495190d22433434c93c703820e7c809852f28951b9645f91068a5f2b2c83a946f111a1ef44488ef52aea4f643218d9889bf202c2c08dbf044b4f943484171805e4c0c40682a70e2a3a54436878f00ce046c38b8fe11fe201d42fd90050a5e289c86687a909be1a548328171117e089226fd303005e0a9c38a874b02361e3c4368e95101a3f847f88717200a14bc51390cd0f521f7438d84df115a22fc37284250d1e0c040e3829f01ca50bc04880fd27ba55bcaba94751c424f6457650cd8d325054a125005a1fe22b48028a6f0d321a440e090cb8dba18d2802c63b29c2435a74ac80b1d293fc69f291b50d2134360b3869282370a9c436811b159126962e692448193032468686990b361a5208dd303054e1c5c033802f0e96202c406811b0f1e1c6c4368f3d04ea3fc4298900516da203440587dd157e26948658ef5190a404ca378acb1122223483a8ac705d61ef46cc8cdb15362adc50288f3208a43348714d99990a283454f8ad1208a438c88d8d98a197) (q (ReplayFast.packedGroup 6 0x58946bd831d0fba2d643aa8e1b1fbe375409c900914761e7a09cd06502360074b3f82ff0c7618cc3418f23026e04e409d87b5096a0ae4391886d1eb953ce0368b2d2c4a1f74408809b012e2d643aa8dd729e61cc40648bf8ac1b025cb068092ac0718f46bb86330c6a1464b0c50e18ec258a2253c46f2d0a11bc04b809b116622b46bd832311a2129c7b68b6108de01b47b690e1165a22cc04b87dd2a02580c11e94f38eaa375c3988501105e588a870d6031eda2d6217fc519105d01b630f806d05fe554c7b68b6285ff438417f94f311625a34441886d28f55a364018af70f8e4e3445954f3ad0e01b4870968d0606026cb1287dd1c362d84769861f16da1d5445688d109062d1c9e88af719b659bc81e8cd929e55a36b438b5885ff01b4870861f16da0c0c342968d1036200c45884df05fe55d43c9c7932d1f1d3c9eb47938c025a249eb879315d23ffc56947939bf6138c27584e91a12180483486b30d5e30646b890d1149a2b44a0988e511fe0e9c068897b09a335842688792ad1b4384b4391eaad171bdca9f8c251aca0b9c4418f60ad1342bc5788b4315b61d4637b8750ad0f2034b1250e188de4384b42c80311655a0e3a78b50ac63306488d88ef05d64c96173870ea1c33db403690e116b21d545b05171968a1d545a450e180da3db4870861f16da0c0c5ac9171168e2d84585932510b62234448966f0f7a1efc88d94f38d661abcada53259eda29b430090690e020c0c5f096310fba341c63594f3264945c6237848322e143861f1861f16da375c7618b71183243842418a6d27a22d4427588950e1e446c9e550e188de45c21c0c62d07021cd2817c6b321c101b630f902f1022580c232903f205e0c9404b809b2cd2175403644d18d661bdc300862501e61cd45c384e309a10d7e1cb835f073d53ce35988e512d653cc9e6531d9e264c72b40c0d50c2d59fe26b8fdea9eb18fc30087551ab61854814964d1a12349c8128d231f921b5407a850f030a33bca7a94991e1159f67f08bfd215953d6079850f0a1a03d45c387550c7e180437b8efd29ea1f8c835567b948659e653d93aaa58b004c00a92c4acef35945834dcf806e373a3c2c785229159d64368b7aacdf18047038d09204a349c83486d30daa16c4b3a54418c02219c37f90252882349aad1cb2917a321b455f490995e610ae4368ab885ff3634181860105fe2c145288a1115d22b4c584836111062f44b3791031c0e143c28589090c550bfe40d83031ae22bc45068a4d15ea59bc287850b1bf6532436988e52c9a568a0cbc4b7097a49f494f82ff032e10aa992c483145a2d1c5ac8d091a4e409436a81190a1e069c9925675834e04646775673ac662c6cb38c767169d59be8128d8c9213348c07a80f3170624244b380d50c32593427654f58a1a03d407994f51a921eec10e870eacdb21b45a8566b8eaa2d623a3c7870e8d58deb1b8b1b0eda2d6ab34c097013657a4720563b908658eab33c5ed10a55996132925cacab595434c56638efe019ab30c47304ce0e7ab2fc3c7009e56b2b2ec45d0fd9596e3b48ab0acb31edc558552181325482b12d6251165595e5ba8acc9bd737ac53f56558b92135c804565387ae3a82b28cb610ec22d42b27c2ed096959362c886d2ac97146c26c56498f3601442b05647a86653a2a07d2270d221a542bd81671cea503ab22c8b31152119c46850bd8a1e42f2b21d2270d2a14b4b20c1c10c7558fe5939023168558f647d8f4cac770c5c3d65639877a0e62b1bc7550eb62c7a832c8d120c958d61a982310575346e2e88d1aac671d3c3ad8b18ac472dc4b1144a7894e42c2b18c46f116558be3e18b50ac5b0d4c15d82fd10a558ae294873e9d8f119c51b406d900a3b1c2c1852b14f6291c18f806d107a1eb2763d60b1d8e0c8403656298eda2c62b13c76316a90a561a884b5052a0c02408c811205e5896454846511a1588e7618f22ac432aac1d58adcabc3578400b4db183ca36c2b0fc7670ed22a8ab0ec2632641586e28d855cac3338842c3900900e63e5a940c4732501585e0eb8a82ac2b1edc56e4daf8a5e11dc5238daea29320248a45613900e127ab08cdad1c29583eaed84d72bb958362c18fdeac1720243d9560995f230a4571560788e253eab02c17308e257f2962d2c5146d580e237902eac03149439f55ff84da1d0aafec0972b1532fe65f8014abf7169427f55f99d460ff2ac5d58b080557de18e83190e8157d618f83230e8157ce1159350a99b533468c55f182e64022af7c2cb0f961eb241bc175106e2ed2af6c73d10a557ae2c08807179535f62e585c91a210b1e1638400906f20dc6be55e9abba291c5e38740abcf067497d849cabcb0ca440a55e38082010c3a255e18a4a2e22aefc017002a56c2aeec7451af61cfaaedc5cb0b921cfaaecc7410b9a1d12aebc173038a53e2aead5d10fd92e8e3008ba2aba73a24add55d180ea1a6c94d533fa67e39d43d755cf96be2c8cae6cb691b662d5a3acc7591a3d2e2e5c584f10129572e2f7885706aa12849f286f0ab930d6417682f707f5571e17e823eab8b1f1c9f95503976a0b3416195030125570e1658fbb0f6157063008ad69387270c59555bf95222a5429a8a8ea83f507c58455bda326123aa10cae728422b7aaddd57d02e65404a528090aafb025c04c957cab73117445655b796d2) (ReplayFast.packedGroup 6 0x1e4c45987dd17a23d74215908110da2db444186011832185c5658b7b148a28147a68eab14fe51d40678d072a6942068408fe0995b0f0c6fa4669849e2f445f9824f195a21b43344cad96da03444d9824f17e601b47638f5d0f2632b4215931b0f2659d43008b8d279a00a4436902f1ff62b2c4598f4d0fba43828b0cbbf153d32b630089d9144229848578af115b642ac8b88b4906c2068c43386fd0dfe3d3487087e3195943861b08e3d1a0e33ec65688d304a6110c079838c9d8f39044028ec697e70344127854509a321b4336424f9366034403684d11d962fcc231879311661f741278aed165e4e9c594424f96e22db49d48b8d0906341c60c87511c9e1abc4418dfb19b63feca15888d081a43742ca8b9d00c623bc0d18b8312d6093c56284ed180e0394897424f8dee41ac1278cf69c9f42bc5a18d6516912fce03680d109a226cc2a29257270e11d472745459166458445644d1936601b4342936b09a22fcc342806d01a226cc9b584d10f264ea42a28aed1b1a2ca22a2d36b01a21a1403689b309a21e4c5b68b7127522e34241860118325a2435787510a8a220c6fd942b19b6068c7fd888d081a16545ce8b831b1a2d4c56e8ce329320d849a382531a0e55541c64d8d91061bdc6b2938297571f8c87047518ea244923c9c8bd17551d46579874f28562be40c4968a89a32db46c695750c0213445698b0715d2220c3a844d19ae22bc44e28a0d149a2b449088af303461d3c37b93cd09d6434435784d108722e0c47d8b9d2c6240e45e48792a6d726cc0688b6d00da39044028a37085e119c6c6860126d62b4c5838fff15d14dae6b884d0a6272b6c984c361054113463008af1138a28345268ad115e60e9c30b84d11bf548a68098b75070a46065698d7115a145d6109826e9d9739044028475146d26ce068806d13663b2cb2349b381a201b45c589b323023b2e40585810d221a647e2816d2b1d2e2e1bb846d232a56ec6e549b381a226cc40591751bb126ce5c5847100da03445b690f3215611c422e95811bf60e9c217911d0c02185c0098015002e258c019895d1fc248a443689b29d4f2ebc3524b8baa020344add806d054e56348ca88b3115a005c00a90ab0fba1fd44ae801f12c623443aa93cd0906449481e8fd907c626cc86e86f726864c2444a42a79c8220142388a370b0257ac6df8eca81a32d8c068806d27824c4c2318ca9116622f43ee88130b962cb4153823d27fe0904710839e854f034498993c1195222f423188b3054e540475382410fba4ffc5ac950100da22cc40982410fba2d843aa936b0e662e2c42d8d351c894ffe6eb8b7129553a9e2318ea7015d4c4e59693c12626180411e93fea91b367c1078276a7ff3b4c6eb948d10cd4f465b08b6d27a14c4e59680d108ba4ffc9898b60a7ff2db49e093d1968e08f440d86011d864ffc8928b59112a1abc5708b51031240bc6a88c2509d60b9cada53c181a2114c5b093c1159221b47698d6516a14f0606884531bb2203c22e806d29f64eaa985c8f311de236c65680f32135114e3fd845281a303445b15247916622b43fd88d0a41321b45834fd188ea4c2c0099594947711d47ef40d1a07e03441bb806d212a11b445688d1100228ea068cb2d16da48249e0823d01a13d764368ac681a32c2c5708b591bae1a147ae9683074e30643008be1168e37ec30b8a6d16a23bf486884e9248e0344268d11d245103461d38dfb09c643443008efd14da185c81784391fa256d447f894d01a213429e0d03f165a2db49e087fb116610bc5c68c1914da2c2c570871b27a2449488e8ac92cda48a63008efd21a2138c47188f3121a35841c38bb101e60352904d4d72cd62cb45b694d7103623445ac8b8d183229b45a38b0b15c21c6c9e886af299222b4217911d203648a43f188ff2b6a13846b09208a453341c81e92292411535e40d903f27832344621806d2b094eb617782d68d5f143c35753779abe1232987d0751832209c412911f1abd4386129906aa103004c521835ea0cb11d49c3930b27593fbe13293209fbf040cb1c4f5d807600dc8cb8a189c370d9c67b4cad91f6234c07983be8d5f1abc8124b8d807600dc9018a18947753ec6e549318eca2d9cb2d8b528ecb1d948408ab290231e7c5b38b530ece2c7a3cfd0e12c4e2c82253cb2109d22d5217fcb8d168501b6155806d05fe1194459880d16c50bfe0368b0f05fe11bcaa742ff915a22cc40188d08273006c17f406d894e01b4064813911621954a6b40c98caa2bc2036c0c902722034459953d094e032440684df027222c40368d8d116610bc454879f02360c6c04b809b102202a43da949b2782214cb068fef195a0394080929729b235c42aa838715a5204640684df116222cc21788a90f3e55d408d89c5149a2ba45688af3074e1bdc3a7953f21a220443da9019111a1c3c47b885f12622dcc1c2481195e20c6c04b809b29364f04429960d1fde174465686d90202585a3cfd669107a4e3209cd6870193129c06488b1207d032604d84a700da2cb404b88112c4a046c8328e1b1af60324987913d1fbe375409c809b2c32598404941399e7a59fc31986830ac2230c02840c996c2129c4088af700da2cb4b12809b0fba580c5ac875520ea04e405880c90c76140439b873118b23d3401c86fd26ed04e6a79809b094e01b45968811012e))))) (q (q (q (ReplayFast.packedGroup 6 0x19c45f88bb1026257c5b08b590eaa1d641d0871b015e425456482410fba41acb36475980ce22ec5b088bf16162e6c5c4875897e7341c276475990b62cb43aa809909c22b8423690952a021f74399875904822abc057839f078e044a270c85f0c861d542d6911314da279444a841308222fcc88f84e1105612149af4bf394da28b44f288ef2b6a03d48594b9b80ce22ec4468b89847a3b0a1fbca0f13f244ba1c0d1d90c86180447983f71ac2218c286838093f306d4364495fa6fa204c4078067116610bc84a85ad013222fc45d852f0d9a27945168a6d16c22b845968b0b0e36180488e901b0c2a27e493d895f20c62c724fccb611d862d44446876109d6217c1c3911301ea56d24afd01b173a248c13d88ab01ea03bc6af895b83b6124a455c62d202e0e2a409c52f2c0e4eaa401c46d212a172c2e694e10d211f4e19d82492022124a297c52f0f3f4f84456479380ce1a54b2a94de8cd308f49d0417180ce18ec0b886328a5f019c45f852f207d15566b88b0a8a5f019c45d823d1d8648e4214c40511290fe66b090b287ef180432190e30dfa1bfc985808512b50f960f28f9e87b3200c455424f9d96160474791cd2c2501b626b852a80cf0aac033806d15f6093c1ec83e529c90f66033806d1b31093e03394ee82232d9c6b28b5480db019c0368111049e10a4b23411180ce01b412796471016160460a91952ae22f2c0b6817507f204444fc424f80ce2d8a068c7d310a5019e03380d1049e269445983d908c63144334903e87b3093c0688067134a0f6460a8b952a4205ac75343d9847a03441278067134a22a41ec88bd07ee16045ca8fc5281a1eaa1fbc0d1049e019c4d288a907b222f48f54067849e03440368067171611b484a88ad214a20042e585cd0b8e234434886990c7618cc0b681070d4a1a0c2d283f710da01b45c58ac887ef42543ee964927fe09044614067849e019c1fb8429901651f46ec43f7847a019a09dc7750e7d019e12780671016160460a91952ae22f2c0b6817507f20254088ce751735019e127809901a2019c088845d116654043ee8801105e1e7a088c0d100ce18cc31d8f11049e0264036886f171210a400c8111105e04ec099852f0ae61a442d083f70b9d14be8ef83751d5257ca1fbc7dd10021e7a033c3f71bae093c068806d0a0214742e685c90a4617144598dd90d221a6422e80671f8a05b41fc84290d4a16a4429835910de089c10a824116b258cc39a43f781a23c44127809900da4294294880f1886578422e863b0c663764214801925de083c088873f10de04ec099884906ea0fdc006442980da02545da8fc505ae257c751921887b3269429788b2849f03440368837049e50cc1ec811b085211d408788ad0a8a314c31d863510de204c5f9854307320e7c1e084b104e2071c10781671f761c8a214c3d9049e01b406888370852204c60c80d1049e01b441b943307b210a44098bf30a66155423388b30fba1e4c3808eaf265e490c31d858301ca00fc0fd886d20262b0c7fd8cf300762ae45658ac71106316453f8ab71e9a0eb47a483890e5a219a757c0d100da20dc127943307b210a42aa84670f2622cc3ee881317e614cc380850110da33ce5658ac715861d54398873710c21bf437f80390c2a185c014903d1e12033c53f4813a86604144d9863b2c863f342964555849e10a41ec806d01a220dca19854524ae071431d852d10da26cc7c6442987b2093c03680d1106e10a423387930aaa204c60cc65d0caa2a32409c0d1049e3c44036883728660f6421484670f2615545f9954711661f745b88f3d1026140499792430c765924ad8857b03821a54352819f033a4f3c7574813a7521cc439b881310c21bdc37e86ff00722d4c4ee8a65151e3d34a39861697e71a0c87f4555a86604144d9863b2c8614b47e2940d055910a61ec824f00da034441b94330a8a071431d85012aea15543ee87f516e210a22aac0d100da20dc127854503861a5434c857b0d4a05f4a19925707b2071431d852d136618d431e95750a661404b22881b0aaa2bcc60c874f10251556068806d106e093c2a281c50c6a18f4a19925707b218ec29689b3252e4edc0e186950d3215ec352819d02fa10bcaba8bf31ff63c8c0fd8d7114222c1c44180a90aaa1bdc43387c30f8233ca791d257212656c260cd3b7068a2bc45068a4d15d22bcc5f681231bf243442e0831328250f66127806d01a220dca198e41100a3b2c2178467038a06fc0e196451f4e18ec31a86990d2a1a0c280857b0d4a05f40ce83d921264be40fd8f2310da35dcab79051183227145068a4d15d22bcc27490d10ca63f72828c76727ad3c8e12f915e983335dc02a8145074235c45698aa1160e30a427490511ef12fce9898b0487b348a41ec824122bd26ce082911890272bcc6268af4849f03440368837136622cc4568bf3102622f4127903e97e708f412780d100da20dc4d99247259a47aa3cfcb611d861e7c7914bd195f2359457949b3838a070cb2a863a906f004caef424f81a201b441b95df02e6581400e900881a303444d9824f2aa62bec5e88e8f0f6a02a25e8c0d11366093caa98e41085e201457d806d1d963b1c5729309161d19a62c0880b2a421a640b58ed6849f03444d9824f101646542c08dbf0f66481c00c9520849f26cc068806d049e19a47658bf308c6) (ReplayFast.packedGroup 6 0x2c2452788830eaa4c643ee8f4d1a0e0e044318e1a8703180444188670dee0e02186c4df0aaa569c186455980ce05c405484df06fa1a1409085590eaa0b84431886506ce1c6c1d083b110064c6423a87dd19be0e5a401cf65148659f238dcb8d0816220c1bb922f19b23acc8ec87b72b4653743aa94930c8632145f088f311ee23bc49b894111f610d494342e1971a019c26f86cd112e1a1438d83b305c24afc55f8a3b15110b8620588830c02219c8ec86f705c21f4e532879390da291238dcb8d0816220c03386cd112e1a1491791d929ba1edcad182e199b2220c3008643190a0b847a645598aaa48bc3db8f5d169d0efe03393190fba11d40d186010d9a225c3428be10e6647b4120806b1a4d0a8688f82a11049048626f855506ee1b344e28a0d149a2bb49ba8af52422190c3aa812103464c643ee86770ab244741df885f10c63acc5f08c6b173a357c4bf946e8ab30ecc40943bf8eaa190c68386772422068c5268a0d138a44741df885b17c24c3c3de888b26ed0efe32192110346293450689c5112e3acc43388ef0dfe26144698559077e1b24692455981d2204a26fc80d09bd04863218755149a28344e28897085e22cc3ee880d2422068c2ac885b17c21ccc18881208ab31d5433b8eb323b223bc5ce894b130a25fc22a808706660fdca3745559c8211cc765437d9eda2e2a054c067117e22ec0b882a701524efc03388bb117e0a9c8c08067117622fc153837d15d2220c6b28381a4122aea1bec68500ce22ec45f82a702a60c3407283a70cc2019c45d88bf054e1a140a9830d01ca0e9c4e28a4d15ea1d541c0885f06c6404c75991d906fa0e2c80d824d259e3094297c86d27ad0df6431842f06fa472a1c0c3a700ce38842c180e5070e0e242178241049a22cc54f880d0f5248448da810b285e56c2186c0670c6a18ec33386dd244e14b20a9c6cd112e054c56b8ad315a22b7c50489c1149257043218883081648bc66c8f4d23b21edc56e82e110da404a170c985127a246443386fd0dfe234c1868fd71f82055c2ac415385c22c045748a511422272458486010c86220c1b0886719b23d3475986fd0dfe234c079920302a60efc3c942e185c2217c1b089c5141a2934576823d15e90b861d382e11106102c2188cd91bda33e48ec83eb07da081405d81a485c30e9c3668897138a28345268aed26ea2bd411e86430eaa216c5f082e1070a0e1c9af825301ea14348f6902485c32bd43aa937515da190c52689c5141a08f442d8be10d9a225c217843b087247b4693838323950a862ca93cc815305c403388bb117e0a9c7208805085e02a457c8ae326122c32054c17100ce22ec45f82a71c8210bc40283810a5e019c45d88bf054e390415080a90f6e134458340a981522ba2150c067119e22ec150886306c2404c575886d1f8e235457942a19c8210bc40282a100ce233c1d38e41085e22fc4e28a0d149a546c575876d070e406c07286350cd61b74541869505c2039c86a8ab9271a21b43da8af311aa194c875438182e2019c45d88bf054e39042178805070214be5698ad1054248bc80987b712bd0e060338171117e22ec1538e41085e495c4028725112e1a141c08b0115d214bc1d08b75252e52e41d5871b0aaa1edc904471b9c821d2c3b696692bd22bfc7f981bf0cea3a822aac6430c020d8444189c914a23d3466c8eb3111e24644cb840f173a251438d8827067a0c1c18285548e370d8466687f1061e0c4c2aac3f31fae0e32297cb010c8618041b088831392284452887171e9a30a4455824101e64a0c8788b06870339042178805074e0e0442f886506c20d941b19013138a28345268aed0c863cc48ec8eb3115623bc47980ef11a6242c06a861909c621b457943819c8210bc402838105422bb21c0c3a700ce390492b842f100a1b34300864311560e145d880f504820a84834827b14f64a0c7e390190e821404295874b0c4e1e1c91587d3153d0a9e7b682a7272250cc00b8f650026295c52790f312c62574019801f00861d541d3863b257e1804321823d10b6217c5f083810f6e1ef48d9888b292614bc217843b11662e0c3ee896718d62fca297d35f091a207c68343818eaa1804321823d10b62f8442f83a700ce1b348898381085e10ec45988fb0fba25f44128c6b223e17821c0d019070a406c1c3825101ea03cc7c8423d9e620e020b8cb6302e208f42978555134a22a22aac23d00ce05c42978c43023616b47698b2d15ee2d6438d827515c215541b0860114da28b44f28b6110ce3d3466c8eb30dfa1bfc46980f32406054c3c9c72d268e0e3238dc23d207d155640095cb115d14be11e852f00ce4eac57b86e50aa919a603382751bbe293a270d2bf0dca2c0211ec1710a5e019cac391ad047a22b44548837178e4fdc2e5863b0cd6566a11ec171047a56e4585423d82e214bcac393ab18862d6459691ad15c20e9c4d58b61047a1efc2708f30847b2cb411e866887031d541d38eb3070119a65ac8b610eaa0e9c5368a2d13ca3b0c6eb8b5109c254fc1c041718a5e019c45d88bf0e3619a403388bb16c21e4c0ba8173106e2e6c4018b5902e2147458e8db3047a2d42401c80300cd2e6e29490a508da05c238dc067117e22ec38d86699da637cc3344b8995420ed4542495f90da2b72409d21115722a0c51d8ad08eb348ac6fe88248e37)) (q (ReplayFast.packedGroup 6 0x56c208ac0fd026e0f5c02780d901ba04b42ad80c50a86158c28b85191eca04541a595aa8ab70074113886d192200544d2851d1ba5150e06284ef253e01dc1a88b8a81fb04dc1eb804f0f0e33e407e8f650a3e2d842b280d90b8e311c620811481fb1e1c1eb804f266e04dc07e81c503ca0244740851b01ba15942b1859f06bf4a7c9508076826f0f5c027835f0f0e4cdc09b8099195a33cc94f4137809e0f5c1af878719f2156c09981370cde19d433c8f650a3e150c94f8d2517e60dd2692d29f0f0e33e47b2851f10da330c08a801b09fa12fc2b085ed1191150e1af8787009e150c4fc4cf984c60d2c15c4cf381fa024428d933a995b04cc1af878707ae013c99b813706ea2dd47b280fd038a024425a851b17e70a4c3a249f98a3e154e2f385608a8704cc1af886d0ab61e1c1eb804f266e04dc33a867909de150c2d3803f09c203fc2a9837516ea3d94aec873f05261ff4a6045538f0e101420b89f90572098c24084bd11924b4c2a949f986ae50aa2adc35f0f0e04cc1eb855b06ea367c202841706ae21b4a15455b86be1e1c1eb804f266e08d44fc8405082e2fcc1a582930ab52fce3c382b904c62fcc23392cd285532ae59e8b49234a2cba64bcb37168646945944bf3a566292a4fcc35f0f0e0f5c0279337026e2dd42ad8293097e12d445384671495156e92e8f6501fa44e4048435f826e19bc09983d713f22fcc1ba855b08ba0ff425a8da9269a0704149835e8ab727e41eb863d0cf219d4099866f026e013c4368bf319260dd410b80670906156c25a834b1d7632ac5e88c97171a3d94656933d275236340148a6515ba2cdc5a18b2916a61a9ca7a4cab96ce2d746128b54992f46549e443f78d4e0fda2adc06710da325c34f8c9306ea08c49e788a708ca119c23184a31eca4d345c581a10ab6153403b85cf0aea47aa64bcc9306ea08c403384bf09720d2c22e846708c63d949a6869f034201dc2f391eb101615d47c785ce992722f46004bf393f20f5c4368137080a105c5f9942b06ae22f46558d7f18d2119c5234bf38f2a50aa5ccc57909b127e61eb81332336039431e86750cde27e410b8235173527e609b83d7009e0d5c3ca8d7f1b3e083c5c5929f044e08d410b866f0cea18f40728b99007e13bc5cd804f0f2a17cc4fc8560973308d410b866f0cea19e431e80e507ae013c07f8b9b0f2a17cc4fc8b989737270c06f86010c563e0c9b695af16bd2e6611382350ac2136c2d38b9906ae214c15c832704ed2e664e193cd273d2e2e5ba82b9096a0e5413b4b758136025c1a582b9148e12d25b0c3d7009e3a042b2856303d6167c51dd29f265201da4fcc3d7009e27e4080851d0a32041401f8c931ec927e61eb804f13f20ae46cf820f0e363aac07f82611eca145c4d2471b84ee026c04b871a93f31404072886b06ae21b44ebd39f2406270e4e18b32934b00fc08a88df844e097415b48ab89b6109c2d3921329291c6e298801b022919a61eb804f0f0e4cdc334851f0a36275c2708c9725bd19a64368b5707ae013c3c393370e8a1cfc132866913ae1384aee87fd100e2da49b48d648cd30f5c027801b26764a7c1ba8231052601dc0f581451d0212d433781c5022918460e284808aab30945b444e181fa0794723449f8c22219a1fbc6431bf64cd436984db23890efe2e386f2874b02dc0c48b988703353c387437d82024be43a4430d8c6a041441b42e180ce2bba153ca1d14ba58f4577422d8c1236f20d4c2410e8505c632a8b4682a706a40d383868243190c58040a9a6062d5a033c2ab02e202a4090822d15f6019c40588a9117e0df45874121815204840b88dc105c22cc446f88a9115a2c3c40687f529d211c423a8afb15ca054c56641218152019c0908afb117e22ec566886d161e102c4418e2d16cd093e1d28a9682a7068c5b387dd10da2d545b88e2b16ba2d9c53a8a3513da2d545b887b72199048605481711eda591a054c171015239740b880a90242054c8bc80671caa1b942ac415382e202a4090815322f24efa0abc7cb1d7221420a9cf6d171645e4153412182e202a434280671b82093c1708121061a054c45488ad1caa138437287dd085e495c30086432422004c00a8a5721e6220c4b1895d00661d541b088670dfa1bfc66c8f4d1d6624f487088d30106055c15f928e861b39ac33442e180ce22b43cf8837038a070c1864121849e120c0338dc10d0a054c7358ddf024222b400a8a57257e0b84300886306ce3f441d0871a861b18d431d86990cce29ba127c81b00ce3db45c582a72ba25972054c17100ce22ec45f80a9045a093c57c837d1619093e0b880a90b0208b403383810b5a22fc45d86cd112e1a141868b0115d229444e48643049e2c247a6898507ee2bfc2f593f50a02480c4fc9024849f026c1168099232a11dc1278e8f0f6a21b443d4381a00a019a186c17101520c341bec37d245d0c360b880a9045a0c3455c437d8f6a3a52186c86d00ce435c40588bb093d08b62c0880b00ce2f2ca6a86992af208b2054c067117e22ec0b880a906fa155426f830d07022cbc57c8a7114622d6c58690650c86102c45987dd0ab226944558863159621b45b8873305020efa4d2c3b315963f7c54a48ab9106438c37b8b53102721b45654559802e4dfa1c0c17101520c3403384df06fa155445f855916022ba45288a111392) (ReplayFast.packedGroup 6 0x3c442b0853103e617348e68852896741ac5e687dd136d0a9e1eb8115019a21b408d867506be03f472381c90cde18f415380671386037c06581751d8a22349d495930daa1edc9b642a787ae0454066886d023619e45b8867501fa18f43378797004a391c0e481e506be150c72782a70daa05ec776845d082e312491c88ad096609822a1c74b0f2a109c72782a70daa05ec776845d082e0fec1ba88b32472004c4058ea886bf03f41eb8115019a391c0e4886d004a046c33c866f0cea18f41af874b0f2a109c8db8e4f054f1b5436c8eed0b66314c7858543164a2b6459c8b3d0d662eac60582a68a871a9c44092b4895b266c00f932312f10d7e07e83d7022a033472381e50f2e28ec027886d023619e41af8217044e12b415c835706962dc42a189a11336025486e8bcc8a8713bc2a18016895b03f41eb8115019a391c0f287971476013c02084ef095a291c2a1c5170aa512b608d86790cea03f41eb8115019a0d7c1498499095a1e5c51d8c07096e098446483270be6214c3da87c926d22232256c0fd18a6098419383251165126608a80cd06be0a4c10b80fd07ae391c3cb8a3b10da046c33c866f0cea120c20b8499095a301c13083271cb222bc9cf89c301be50849d4875118fe15545ab435f81fa0f5c72383750952367a08ac11b0cde19e431e83d7022a1404436854306ae35fc1208d0916622cac6fc8b28822b21b408d85e7027e03643cb859f022a026c33786750cf218f407e83d7009e0d7c2a482b904c2367c1078c5306e2096c4648cfe8bcf1e5c2cf81150136046c33786750cf218f407e83d7009e21b451d835f0a9201d42f382b904c2367c2b092a5041e22aa3cbc0fd07ae03740f58e468b3f21b407e804f07ae07940a28097023619bc33c863d06be15246cf826106e211846d8454986ae150e5c580671a12270a130c3d7009e523415c4115823619bc33a86790c7a03f41eb804f022a0364009886d14760d2c53b826106bf109c5c5426180260ae46bd831f04c217cc42985a70ac109865c5931d00ce4e7c4e193d1239a1eba08ac04f07ae045408d867904c20d7c033842704b6150c5218c6f2341150e07e804f07ae05141a58b7506e2367a1afc11b0cde18f45c5425b87ae013cb1a825b00ed098602783d7022a046c337863d027e21b451d8b8b0cea19e40278067084e096c98e948b09de1a442d0856084b70f5c02783570be635fc2b084ef0081046e07e83d7009e052c6538b9b2ca6033406c81e50236045412d82610a92150c155842706bd1526130811b01fa594c0f2804f07ae1e1c4368cf9002e374a2a1c54306bf47f42b1959f0b3e58d403b426181fa013c1eb814b01b2594c0f2811b022a096c0668b9b194e010c28d84d706be09842a1c7970a85098607e9653009e0f5c0a580d90236079408a80430a36005c53b826086bf0aac21386911e5e47f212dc6390a323b4208dc0fd191a096c0278b9b02360aac213835f06a201dc2f38573280a159a1afc25b01fa013c1eb814b0556109c06c8b9b0572367c10780410462145c99d807684b72e6c02787870a3e15942f38077026f08c41a88d9e82370aac07e804f07ae052c0668ca70a850456113825b002903f61af87d50236041408080fd022a1e5c2138137173605e408383d7009e15244d2834b064a0ac48a3822700ee00fc27785792a1126967b284810a3a105c20082cb05a601dc01f84ef1d39152623285488fab0d7c09b811502361e3c08281010f2a0f5c02787d5134a04dc5cd811b020e03f408a8797084e1e3c027801d0a32275c2af84ef253e01dc1189147280609da5cdc3d701ba07ac74049d7a73613642cb85c30b110d7e08d8105020204dc1eb804f13ae269428c855f267204dc1eb835f1d0207ac51d435f87ae0374096835e934b269401f49d782360414080813707ae013c4eb812d03d638447b28a3b09de00fc113825a96c3451c03b49d78236041409b83d7009e3a0406e835f09de03144d2c22704b615267088f64823703f408a8797084e1e543c7813707ae046c0818549019a03740968b611736275c26d8f51273e270c32189a4973717ac2f88f6508be0d7a4ebc04f026e04545b087970f2a1e3c07e80e50abe14044eb4b618a92033407e81150f2e109c2a1454981fa04543cb84270f2a1e3c09b80e507ae013c2a48e80823703f408a8797084e1e543c7813701ca0f5c027811b1b0a15260e481f116da393c5b08c97195615249918b248a93480c2808dfb1c661b62213c067005d046e08a87970f1e1e5407e813701ca0f5c0278099012e079474080cd01ba109c28085490a62135c5cd811b13af3d444eb411b8236135434f411b96da046c5c54b9b8dda2e6a213c1c506be03343cb8427018a13bc2af85f10b42165c5cdd45d0a872db45c54427838a0d7c3cb878f0f2a00742a18b6d084e157c78985a128ba2e2e38d861696c32cfc8d28b30884f007426d8427196a51745b689a58c321c6e30186011649150e2f8855f196a1bb208ac0fd026e013c08a8099020a21b42a1801d1c1d150e09b83d7022a079474080fd0206013c130c3732a89045607e813701ca0f5c02781151d022d8443681f110d609847b2851d0a2e17344d2801901fe551413b821705720d5c25984a1115e2db45cd4261826e2d8407e83d7009e0d2c6cf82b9044e098438d81010a32))) (q (q (ReplayFast.packedGroup 6 0x6cc37e8737208a363c07780f31a92234c8339034835b0e841d58c0313fd007e13c8017002a004c3908015003e08b475a401f845a293c15594e9074e08d400f92df00ce297c301827907aa005c00a801312ba00cc1f1880310be0d941b186170c2a3f6434486871336060426284e91ac22374469891d121a239c0ae80d5009a072c0d681289007005c00f92df00ce297c1ea801500263f644cd87918c0622048814721900627fa11ac01f25be019c52f8603045a293c1ea8017002a004c4b1895d110245a430a91d91ae2223444882eb0b2a23bc48c89771a7a1314359401f845a293c00b801500263d945218235003d1af630486bb0d0e360c313401f802a005c0098e85003e08b45278017002a004c35e8d7113151af600b801500263f849d586bd2156469c2ad91a929aa25e235ec22d0e4221fc5278017002a004c7b28a4318e2228c5f389fe846b10bc21e94bc845b08d4855822d25be1c8400b801500263f84436899b046a42ac15594e9045a4b7c35e8a5d21e51c86358855a85bb0fcc5e182dd057d1af611a90ab045a4b7c00b80150026304c22b842f1316221c5ba401f939e007a327cf7319de1b52116ca43002a005c009804318de193c4d38f651486301411a822d134603f47f0422da1e6019c52f90ab055653a400a80170026010c116882f257d193e0338a5f046a42ac323855b906e4afa11ac017046a4afc00a80132b610ad62fb87950ac908d639092df056a3f8400a8013002e007c0338a5f0c123d945218c0521e60aaca7483d512c600f44ae8033079a220411a82b70e961e4452b8bdb0c9e1e3c4d38ccb0a16362c35e855b0dfa4af2327c0150026005c00f88811aca266a11ac015002e004c0218a43042e08d44cd8c2518dd0ad639092df00ce297c3048f651486301487988bf002e0054009803d06ae0ad43ca8781134e295c2858fe1079a0ac45f2864f13452f961e681f12af60dc40a242b586ae1c8496f806714be18247b28a43180a43cc45f82ab29d2005400b8013008600f415c82b5079a0f5c4d180ef192e269c6c58be514ad325e2fb856110b21c7cae34721802e0054009803d148632ac6568357192e1c844d382ab1956295c1ea842718ba297a655c015002e004c0218a430e8a1e043bd8caa8e43005400b8013008600f4521872119d632b2390c357118e17dc3ca82b50ac221643908cb2995b295c00b80150026007c43f93ab0fbe005c00a801318e6228435d842f12f2304c8798b91195933961ab87951c3d32ce2d384fc995b57544c54cab90fe005c00a8013194f266c6b2801e992f0ae41e68fe098df59e452b4c4f87120e2c1b283632b1130b635d8c728f23005c96246458ce61e421eacbbd0c7a005400b8013007a30b495f864513460f54435937a87ab2ef461692bf0c8a268c1ea8fe08f231e448604c2d802e18f400980151da12ef600a8013002e18f476893bd29d12eae2fb855e9737452c4ff4b75802e00540098c232b624afa53bcf2d10fe381c6b34a5d90fe004c00a801712c62574019865511463994226887f1c0e37144488f7326b5281e3338c2c8ab703cc5de87370e6a1f8c7ac41018cde013c1e981050202156c02145e79be2179c96849fb820a040465f803e93af034c30b49b7a44235924d2d2350e8926867bf8fa7020a4b4a455cb7d0a4e09943bd95d91fde44f4af1847b2146569a41cd22724091f560338ad916062cf459d87f5128d1ee652e806714f11e5e440860322ba223430a82eb031216544718063121a25ac4ca879701aa001c05b92408f2f180c30a859509d21f123a8c881000e02d4a8c908b0d6716e42b64669910219a233cc6b10d4e19a6573806715b1179e2fc807506b1167e7aa87f323fe1eaa2aad25f1ec9154e3008b268a933e24033871a8a8f1ed472b4543a3e22b4a298cf871d9e506a270cc2927c60e2a256cebf16491266afb8cb283bf040c0ef80dd02890f9612685090fc21cda1afd0b91dbe0ff217dc87f1b8a22442c7818324cd0bbe57c8af3189e2bd2153cce52836228214ac0ef0c96469212dca271ab255e211fc7b91a8107ce2828509170905eeaed8586826f0ae415b8351047d046e6238b7d08c22f1a08ac51b09e21582070c04f07ae33e407e83571f16367c52181e5022a01c417e82ef05f608cc14a84bf285207140a280e12466046c39e85472c59046e2b088391da9045602780fd06ae0f5c7c58d9f04be04540f28cc319f201dc11f811b248a146c2788561026e0f9425f81c50336051209bc8392661046e1eb80d709c1045603980750be608fc27a87d72bda158207ec3d7009e03f43cb81150f0e33e499b813700ee046c1ab8f8b1b3e05ec52181e5028a036412d851b248905ee2f989f90ffa169c429411b809e04543c383d719f2046c06c84e10026147c436873f101e201c9f8866882371e5c09b8077022a0f5c0278787266e33e408d866f0cea0a9c43689f902f6146c0f942a78f0e13d4277809503e505ee3cb813700ee04541eb804f0f0e4cdc67c811b0cde19d443689f902f607ce4fd8091140e12b492d80670fba372496f417b8236013c08a87870cea21b498e964a826f04543c38136822b046c33c866f0f2e19d431e80fd07ae013c08a8025019a21b451d8e47039207941af8543054e0d5c6bf8499019607cc0bd8c492b4209820f9c5f30036) (ReplayFast.packedGroup 6 0xa743d585990af2576c2b380130a5606f431a410b869a0d4c3f98bdb00ee042c738801282171fcc3c0874106a61fcc5ed9357168201dc1968a5715ce2c441d3878104be0a7477587ab15fa166c2cc8579008205bc39f810b0c7a1bb2085c04101322f9408580cb180b03348b44be58a022ccc29586090ace19d485d862c97b70d4c3c087f300e62f6c5f287aa97b70d340098e8f00e61e042cf429b94ae2b9c3c087f316d62f6c196835706a60d3458883a7108a01dc14d801308fe17bc42787b51dd62bf460186f103da4b04a9c83fc85371fcc3c0829b0e81300e9f28be7a4422232422c7c90bea213a14dca5717b60d5c1a9878105360a4c5b5832d15ce2c441d38eeb15fa2f9c3e48e75108a2b3c0f195690de12f9e3f987ab109e165c5f24bdb8f021fcc5b588511cb2215c2f78ca100262f6c3e587f30f662f9652e8f5497b71e043f988570bde21443da8e750bee1f1c5ab8ca100262c8c3e58e5914ae2b9c3a081e30482097c5398bdb02ca2c441d388d510b6218c4478385080a430a5edc09705aa2e6e93e845b09752dd622d8bb894bb46d48ff4a5784ca293e3c0909094871ffc3fe8012945f1bc437785f70cfd280e1e18399254a10bca7b88a093ff09346fc49cf917a37024d3c51f1da9268e43f8b83225a2e724cdc0671649264e3c0826e931722fc87b49798e8e004a4b1c2ed06b525765ad8ae320862ac248ec01d00ea169c90948dd8ca235d2449caed06c22b5a41bc3bd1e4d20be3fd8fa6900730e43108f208e5331ec79042b58cea013c15a41018a320402390cb1100ce2c0a2dcc47308ea5994009455b9fde22ac1328b7d178e07141cd455980ce15643d687ab240e01d48ff455980ce1f343e791ff240e1eca1f3c89f062a228a1eac3d718350cd632486d4835b397400940f788ea004a021c09b08fd00ce45288a3110a1f7c59e401f8d56413a009c03325be005400b80130086007cb3d8a56807b3acc5ce40339fc221b4019801f14ae005400b801310fe4eac3f98ca68067007c51b8a56803f005c00a80131eca290c1f389ff17ce06b496f887f003d00beb268614803f06b496f88a101ee20dc95f801f0e52438a00fc725035a0aac0098015002e53a496f8bf5114622846138b7501ee20dc95f91a912f200bc3f5896300661b145c190ab0ab200f44ae801f134e17dc8fe867521c6480c4d186ff0dfa03a446b401f835a4b7c15594e9003e42b410c8a4f0eba0f5445087eb184e005c00a80130066258c4518bf516ea20dc95f86c511ea249447d895d10060ec488e906f03b623bc19a849281ef156c00a801700260aaca74801f215a1d741ea81ad25be2284390872f07ce2dd485587eb17ea156461388a30e4a010c4b1803d006646a4362920312f223d405e802f122e03dc40185b9134d200e023950e8e430aaca748863003e42b43ae81ad25be1cd400b8013002a2dd48558bf50ab21c94021803d106e4afc8d4850b12f2269c01785b98bee1584222c4db27990f9e15594e9003e42b410c8a4f07621d741ea81ad25be005400b801312c62574019824d087a49cc1c5910510be218c432836518e2110c4508735036a1fac5c1882f11ad08660d692df003e42b415594e9002e0054009821913163f84a2a8b9a8433111400a801700260f5415594e9003e42b43ae81ad25be21fc4ae80330432228c2dc83ab049a4f9c1c583e510c6358441792bc8433005400b80131eca290c1f381ad25be21fc15594e907aa200c44f87eb002a005c009896312ba0864693837f2881086615594e9035a4b7c43f83d5003e42b43ae880318b6227c3f58017002a004c4b18033089e2e0c12683ab18e611144b88915090625743908735230e224c4328f930c0a0e2428880f9008e547c14782190681224e1ea82ab29d2007c856875d035a4b7c43f8015002e004c126873512ba00cc4338d61105f130c30a472192ba00cc43088630dfe1c82401c445002a005c00983d5055653a400f90ad0eba06b496f895d0066227482285b9075609341f28bbf10c61c8637e8389209a236a2dcc017002a004c7b28a4307cd11162228fe087cf0f9c4ff4445835a4b7c43f8483002a005c0098963006611140d692df003e42b415594e90eba005c00a801312c600cc217951721e60934226844f088623fa222ce851146309c3f588ff0d8a156a221cc5b0fd216f439b43e788ae0e7a1f2c86510c21d745df889d27cd06b60338a5f0c06005c00a8013055653a40d6899b0dee019c52f888110ce007c8568ca30eba0f544b1895d006645a4a9f861509c60f9410d870b074a224a1f2c06714be22041ea8017002a004c0d6899b055653a46b28559003e42b43ae86f72a7e45a4651896312ba00cc38793ab0f6a1fd43d587ad0ad21614a8c807503020b544798d611b9506b61ea82ab29d2007c8568015002e004c0338a5f0c06258c4ae80331eca290c440916922ba223430a818905d616545ce83e51316280c22181ad21e6093461483e7268e54642dc868887cb005400b801300ce297c1ea82ab29d2007c856875d22ba45a40c48881111a0bac4ae89630c0618542ca88f7132623bc4bb891911e625a438083e31b9634f426284ed0f8a0f942b64443802e004c00a8f651406314c7f04235875609346148443088a0d845ed9515145d08b612683ab0eba1ccc4318389070a)) (q (ReplayFast.packedGroup 6 0x3a9e96c84610e8a0e547c04d83884612d209bcd83026d3a8e55d843d159d19e656d867915ad3a86af080909d3b149c39f4e9988e2004a63cc72515762b3c7d98c789d2b56fc54c4e4f8f7e43b2726c80b101a004a725c25f17bd0c86190900f00da582a6fbcdf7002538ce3018b389c5b180c5534e1b9bae386c4334bb1888e2ec2715c099012e2062065c0cb0121042623384ba807f042401f4e1b95ee222459d4e0f864e0c644284dfd83e2231c25f4df3815a041c7558f809be316a417e8e750fae1f626f6c34f08ca12f26f4c0e523492fce2d4806517e5377e25a94b71bb34a9c1cb4435880a4572219c34f2681102637f8867040e1cd2203c433086a101c20449a5934a1cfa6e5c15507d936f672e8e6b1bbe004a6d9cabf1df61ac46d4c067159d367e1ac885281b7036c0484d99897212fc18d835a9b2f09943c096109b1b0f1c97e4d83803a3c7a6bac7f70ff2004a3a6c74d0fc24214412403da036476401e40438132010a6acc7ad0b961ec26a7c8071d3135163d687b30b3a16126a0c6270c5a1a9c75f4d2587823122686c46922b533ce0c38cee99d7026404d847c9967436c9678710995b2c7c58c8535163532ae58f8de316a5329e2178e14992f10041fd81c308fd31ee7df817e98332e1c8354c1388e211bc0094c03957a283c55f4bf387fa533c0c9807697cf1adcb1e4bc7a44e2ed65da809086bf392c1af465b8c06196c8b4861520c6034c0678ef294bb0b4c200449da8fa1f1cae295ef0f561eb400993572aba2ed40ce849c94572b6c61c8af0936f231c7ed47858dfa3cca10cc46708ca086239cc2691db61d0232bc5270c65168e32e8a94859f4f74167863d0c6514ae60c8656869b0bf411d42cfa7ba1484157d2f7152e196c590429fa9062da214ec52b166d078e97c85290026105c22d816f07f904f62ce91ff03c502560208417080a1ed409e8094828342d44ee413d8f6a019c762888e812b105c2028ebb111d010652e8fbb01fa025406680d9008204f4048886b04be089c10a82f30f4e0b3c3ed940d0d22168c0a08529250a0a7431e8ec7053e180c59b89b716790a7608286348283050431e95072701050638d829e827b02541b980410a4a135c293809514ba3eec07e83cd027a1f7440288090e721cf400982b7056607940a0835110d61f6ca0685a30d220a743768eec853b488438d889f180504f61e680410a4a024c26b8527003a02540668a5d1f7603f414e874114561ecc51185a918de04f41a582af00260b540f2869107fa1c6c1a6429d80821494131801303ca024c26b8527003a02540668a5d1f7603f41e68a2b0f66288c2d48c6f14e61a4425a83fd0e360a741a6d34d029a18f414fc61922d21e12020c09501b203f452e8fbb2b2e0a7c403874904be3894020429f812a036407e8a5d1f76565c3da834d0e7e1d24131825f00820a7c0098a2708ce2f9a3c2cde9166d0d3604a80fd14ba3eecacb87a30f4a03641b984d90122097c10a42a5854a2fca088c45b07f502561e68375012a07940888c970547201c4048012822302540f281f1079a297451d859d1f76492ca0693cf01fa1ed4088809b100e149429487b301224f1443582d50e3637646e28c0282234f3c1e6801318f60d2c3c284b71c82232204ac3cd14ba28ec2ce83751f76492ca0680fd2b2e1ed45e3834b054a0a4c15187410e8a57640a2814f0fba20143d2850100260394a2e8631038a07041ff8095222e0d3204ac71b2442300c0889203171a02525e3c3cd279e12d45e38c1318f6201c3d9920708ba2ed45f34c978e7e0a643a44c7b98de582c0094c13838656425e3c3cd096a10bc9e780fd012221ac26c852525f231bc3d987dd178e116c9c4871b100a3b146094c6fa40e0c8460dc45b0025304e4508c0396d62f9659180a91b2d0d36910834d1dda227a52ec07300e2108c06e93450fb504f625a813d05610a7e131829f1b62004a527c1bf27aa57a2439ca99075a2b9a426cae3075a2a52421c63b0c6a1484341459f9de2227a295c76116790fbe3c083570565024e96d92c681230244049434d9dda2da45918b4d1a8a2cca04aca5913a20d32049c0950126004a1a6caed165e3c6c59241e38f461cfa085c10b0f6a0fbc0858e750f6a390c5a0816d0d321ed43f98e4316821e9c9a98ace821714ac52b8ae70f021fcc5b591ef109e2144588832d074e0d340f1810a869b2c445738eeb15f9042e3f987810a5621441a9807714ae2b9c5b591ef16220e9c1a6832d109e042c5a687ab0b8647dc00981650b3e0ff420f8ace8b3f10bc0e281bf0926075c5678a9907a60374723452b821623342cf87c70f6a2dac2958b5710422c8a374c0a926cd14ae3c087f30e7e140484882410216295c5738b6b134e14aa2cfc78106ae0a6c0858a5715ce1fcc5b58853149e090439f85010b8a17e4295c0e11f4e2a647568b33075a03bc726429b8fe61f2442981e38b2e1eaa085c7810fe62dac14d810b03c61f242fa885283c72dac14d810b0f0232840f187b50f96300c3c0810b1942078c3da87cb1cea1fcc39f852b00262e545f3452b94ba34345f341e38fe6214c37085ef0026503c2cf410b94ae2b9c4638781109a210c1a9834d02161ba4295807703c607b40098a9919163a3c5998b410c121944077887297b70d8c86d452b869a1e043f990910e7e) (q (ReplayFast.packedGroup 6 0x1fac7724f8d95fa27145268a0d10da3b147c68af29f0f2bf44e28a4d141a0e841d88ab9153e21b47628af31f0e2bd47c6cfb71f133a2c8ec8e0311f93e1e96382650f0236b247ec8c5235e23f27b6c2ab035a2ba457d8af915fa27145268a0d1d8a3cc475991d91e163d7447e8e038882380a7aec7e71dcb10fc45041ad95a222b40d68af687b32b441ec88ad115211d440092109bd33b145e8488b91162fb61558afa972f4c8c57c4a038d6e464c36a49478d6e487a445caf115a2293450686551406251c7ae8af5157221b4579874f0dee54fc7b687b70f862fb41d98ee511163d8470380d3030e27bc8b486d90faa16cc57e85e3235e1adc5cb4bed95e22b4450189471eba2ae44368af315ea19547b687c30f6e1d3c37b953f138a29346f486170c2a034c2748b9d12fe2fb424192671dc93d7655c82650caa21b41dd92c715e636b43a587810f0e3f1c57584e907a1046e3bd811b19a9251e55c886d15e62a0c32a89c5149a283457b8f6d1f8e1edc3e087c314ae3d9457a8aef00ce2bf47628f73235e251c5748c891b46228a4a3cab910da2bcc32a848301fa251c5758afd23321d9c27486531b8a0bac7b08f5983121872501caf115a22a7c7ac83b507622a0c5018ae89eb32a7c5788ad115723d645418a031eba3db66e287cd00ce2bf27aeca8310da2bcc5788655138a29343db8f6515de019c7628f5c9ecb1e5c8b44f5d90da2bcc3e08fc70f6a2bc457490d115ee195443889c5149a283403391a315fa23347b98d5719122bb445080ad106e041c79a87dd064a495c31d866f0a5a1cec2f34a03957221b45798655138a2934241894715fa3b148cc8dc50f6a1f049338e0722361aac5768a0315dd3d665788655157221b4579876915a227145268a0d1bd2185c77e8615019e034c27484e300420e043db87c3173a25fc5f6848322663b9693687d523312fb608b8af115d22fb40eb916c9bd3045c5788655157221b45798af7138a2934506885d10c2180c86f8bd1112254fc57787b50f86468c0338afd1ee637a45748bed03ae32246d18c7d114137a624192db180e44cc07280d31eb1280e0338afd07863aac0838a0307361f747c091e515ee084c3d649478786019c2318aef1e4e0e646f48aec9187251c7558ee511853d660c381249e7b07a4378416382c6032a799c87f1fcd0a8643f82a09e5f225ca544f2390c64fe23a6c6f70e993c7e44b94fc874b00941d2483980ce20e2365c0670d95385e03393de9763196470b46af86c22ec2338c8870ce118fe31f86ae863b0c74b1d4f1382de57f20bcc7f31dad05a640287aa812305a4048416382c602420b7c16f01210436086809081af035c04840d981b202420bac175012102c605880908037006c0bc4019803205e2089c01902253c4623a8a469de7147433786389d7b08a415882b30f1e014a735c5eb0a3a157270bc60320c5363e1e68d829113180c2c88614846b222411a4d2f81ea349a434c89f28da4eea412cea3156d204e3018b02835b39ac23a81ac8f9b3aec44646c990da1b223d1d1491de51b26033860a802b019c3e38015001a2b2c7628ac7159e2b0c55c8a05137a2914150cc730d6a41c45f3426985562b32112cebd0d02024200ac01510d2019c11287c7001a3b147dd817d0f6a09a401c87a3054227445998a5916622cac57687550fbe227c9158eb319b23c5445042a18f6a1f1c7dd817d00ce003411282690f461b34342870124ca18047628643190a0a8457e87b916be3acc66c8f4d0eaa2e744c2897f102648ac36481b50c5a44bc3e64813a04a283c28787cd8e5e34ba150cc850c86180401c8c1f05422bd453490711d6633646748f151c050a863218601183e321401c87550fbe2fd463990750542209441381b7062223ec47f897d11de24dc2f083371b1e142c20482548f4737145b442698f8e09a440940158f9e4f947dd8691002a1a542c1816b82d60242134c269044a3d72134c86900ce00347628fbb02fa1ed413489c5149a2bec57e87550fbe227c4478eb3104e1cdc74282e32386385a134c06729e2019c0068ec50fbe228403387b50d0a003476286cd1f7605f4134870124c909a6224844b0fbe1d5444f88252456029c7598cd90e6e385c01d8c8520f5005643482250f9e4f9400680671f761f343e387b50d222e548da87a70d2a00540c68faf119609a434a801d00ce21b438a8a6b0cd6566431986ed0ba2152c9d183d7159a2b2c56790130f462a7c57a87df25211e8e55b8a9b28322b1a38ac6350c76199c296426984ce1c7410a42259e2208942c087a31e26005413487150e813c4e11287cf236908963e782249e231f3c9f28f11244e0242788c7cf27ca54447dd489996d6226457d400d9f7605b43e78f11001a2972788cfbb02da2ffc3e78bc71e22024403295e69e232f1c2c08699032605d403b8d0101213c2e3008643183d3c26278961a9df707c433a86ec9de7004c4038a4a991b199c6464eeb90ca3b7e32a8616833316a425c84b703320be403b4eaf8c3e1b343538eaf26d93b4699993309d9f19248128dfb066a1b4c81481d90b6224844b685129d97033487c4ec78c920f9cb374ea1875608b4927920101ea218443193f9199a399c47f40ff820603fc7504ebf830e0cd275ac881242e3abe0338b3c9d5b117425c4ea9967a29c44f487971715) (ReplayFast.packedGroup 6 0x54fc44682eb0f6e3f1c17083f915a20f6457e86dd15d23d840c4912522d22bb432e92a315051b766408c8923b2228c36088fc87f30aac0d68725084e2bbc7e88ab910da2bcc44687b705c23f1c3ca8a9f15ee1ed43a586f72a7e45743018afb138a29341268bbf1bf21f7428087ab0ad254640c18e830dba499a170c2ab15f62714526888b01921e447b242678d82110445141ad84ce2bb40d68af505562bec4e28a4d141a3f441fc8afd157221b45798fb71f122ae41338aed035a2bd443683f915fa0b8494485f715d2371448088c70f6a38847e1884e88571fac94c934887f3242413382e11fa20fe21ecc8bb07b10fe60338aef15da0aac57d89c5149a190c6b28af91eca22ec08b83d927c60fe2170cfd104ce2bb41558afb15e219241708afd00ce2bbc3538f9e85c32bc44458c751821099e0d68af50a660b8457e826708562bcc1558afb15e2222c4e28a4d141a3f4429a88c5235e39940468b8311ca260c2f18f8d173a22440c380c90db1099e0d68af505c22bf41558afb138a29345068fd10cce099c3cb8a4b15d210ac57986f70e9e18cc31a850101ca37e4a2f824d04a20d9474591d9118a32ca525c42b14950f560f888c707a9292e1708267120306b457a82ab15f62bcc3a786f715fa4a2446385f71b8a1ed442788590fba0d5c8b0426784ce2b42177c6671d0618d408792dc84cf199c0d682e105de2be433381ad15ea0aac57d8e110c6618d428c810f021a484413389010e9e2422480caf728a235d410b94170f6a1c745e68af285df2bf440d86330a0210ac17742e192020b8431986351f1e22fc0338aef20224574436947685c324040338aef11160b843cbc2ab15f60e9c5258ae885c30aac57d80c915e2222c3c886031fa20ddc4e28a4d141a185c3cb8f9f1d66390c936881b05c21ab4175818917a218d45ce886d01ca2e0c809909a9203019c577863d0cce19bc4458a830f23180c4e28a4d141a185c0698ab910da18545798fd11dfa138c44687911ac21f0c47941ad835a2e3c5ed81ad119e222c290874504820aac57d866f15060eb4480885f1b8e0e225edc1ad119e222c57885210e8a090462087dd05562bec4e28a4d141a3d5c4d0882f1916290c7698a8315fa068c1d688a1113e113417086ab11fe210c57780e52c320e242608d6094970ddc1558afb075a543455c80fd150506b62158a4b035a37a2465c5e1105506b65ed8a4b15fa06b44658aed118e0aac6528be897b7292c5ed81ac98231ac41558afb1fa23b1a5edcafd15da2bc41558afb0c9233347df4a4b835a232c5768bdb15e2292c57b4bdb917e262c62148cb92124dd44654a4b85562bec033880515de1cfc280933491970aac57d8aed15d20e9c1bb89c5149a28347e891d90dba019c57e853117d2355c7d78e05054e383475b811711c623bc49287bb12b51b761558afb1fa22bb432191d9138a29345068aef22d23594881933d21a23d940678bda835b2bb44458fd10dba06b44658afd1176240657c8d651211232e0d68ae915a20aac57d8fd1112e232c7c38eb71e16292c74289010fba0e4454f4a4b938a29345068c891d162422480cad111163f441558afb23b23adc30086cd0e4a27145268a0d1d0a48b43ee8ab911de1d0439f886d04d6146c57980b121e2240236ec88b0dba30442fb88c7149607a43794fd98366228a608cad11116304445f8fd8949717dc46384991486292a608cab910da37a236ec88b15da19d49ba86dd08562bb456882ab15f62a0c2418fd1138a293457991251aca034c57c8c1115fa37144488eb724cd405e1328cd5078236b236ec88b0cea2a0c31e81ad0dba10ac1558afb15d23f4439289c5149a2834579901115fa232c8a08eb71e163a2c40d8c8915ee49d48d487f306062bbca078a4aa0233f4445d8ddaa00b10bc4554ff38876072c2494113838a044a7f3c0cf0c313f76575864715d91cb6431872d07113f6e0f883c30979310e62186e524213f669408c43291222b27e8cec500ce3aea7e6c85d1df93336817885d1cc91d6666687589f7f2bf44e28a4d141a4922170c6b50d520b8457e47bb8b820c2c47d47638ec61eec10f8f709f3f27143018617110222440c48615111a165452682eb11de25dc48c8687098a3db630188810d121a1c3a8815d010a15b20fac357117a118c6298f6d18d206f40fa4f6d88c60f0425b46b9973a23cc7b68b8287f32bbc1d686430c0227145268a0d1a4e18b44eb93cd0d72130c8ae87cd05d6165447788f307f23d825f4cafb15060eb430f93e3149a2834a7b8d270d8a1b0c7cf8b83089a2fa42704f9f95f62a0c4e28a4d1f3e24227d7c43d082248744474f9f8c02190c4eb8eb7173a3e363e18dc49edb358484d4e21912e3b141558afb1e163db40d68483149a28347108c6c9edb0aac57d81b30d8a349a710c42f05562bec44b8ec507ce1aec5778303035a2b442158af310de46bc60383b915ea2bdc71083970b02160c135803f24213ade9e685951b8906b62158eb71f1a2bd456882ab15f62ba40d68afd1eda3e1c30f888b0d9a27145268a0d15e64dd43218af714ae2a7c4808863220524063b48e0323b23a2c785864321c654fc4778b9d11e632244b688fb1246228418583131eee124c147821b03b6011c480811d000e420a75bc1ad1d6d3e361558afb15d206b47c68ab89dcb))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc22280ff155e017432f83ca888b1e041328742879718ec07281071e722a4a1e4c1371a220174761863b01ca041c0868a931d3a0e443a4874b0efa2abc07f824107260e545b180470cca0a3c094832d039212f425a88bd080a4da4448425987ce17a209bcec30ff62d945218137165a043c9b487dd0c761cf41e44137a0663b0c3fd8b650c3e290c0d193690fba0174299872516c62d443e18767145a29b46e488a11c62227c5a3842f16761b0c8328af7089223fc49b825928021e041328d8d258e0f04029813684b3112421781a306ee3b0c40d8aaf01fe40fc2418ac906823f7c549804704b101767618b1d00ba04663fe89a680bb2c747b08b2d00ba3b0c3bf81190a361cfc3ee87fb16ca11149f4864507960142222cec30a361dfc39f87fb16ca1f747b08b2d16c613545498dc9168e3b0c28d877f1ec22cb42fb8675088a157226acec30a361dfc39f87fb16ca3d8459687ff0fba18a402e81171c62014459d8dc91d0a2d1c21789a91baa13541c7d069207d04667618b1d0efe04641c78a432bfe004a1c7cac91d861dfc687867307720e3c789903e871f10bc2358475071e3b4c5b2920b0e8519ce3148f61165a0e64217847503862d948d490091675046658e81190ce60ef456446738a0219cc33a862907320e6c7c4826b148e3c440f3846b26d2052406c947a879723041e58fbc8ce73d843398b2c8233140458e8f61165a0464339cb4720662d8c99a8b3b00ce2d949fd907c82333b0c2fb805d00a22a4c2808f61165a03fc3bf87b50ce62d8c837884f10a6231c45d832d16162d9432886010c5a41f44eb80ed0d863adc2f4843f0926046430b506f8c523b0c3ee87fb0e7a2d949b483c987920e7a314cf61165a0174761877f20de140428f851b21022a4c028883521062d8c31486738ce617dc46092e3218d18a60728b2d168e192c8048b3b0d4e1824314508381ca19448cb5081820632fc80e506f9ec20174761877f20de040c028873f0fba1fec54980e5165a3b0c8408645135211145b1508196ca2d1c9fd864b1ae541be7618a431da93d86761877f0a42343c7cc810f1ec141a66038ac88e8f128c429405d9d861ed402e8746a0cf0e44761474784ca497c3bf8e15181a07140098a43063656b43a3854b10a541960b990b927ca1a52828c7c1145a29b44f2935515ed413659d90438c0640d630a84e916a1407eb199670a0333b0c1ab87b510a64e2c3ca8b47163a1aac32f8e0707ce1b548c985e89f3b22f47ce481990a23a4440c50118e9643949344faf879e4a7c06e90fb09713a5e4638a43237a3a5a7d1c46725993d865218e9d02193a5e5218013069e214273fc5270a52043c65f810c87df089c1f748b9878e22e24fdc5270a5227ea710ca4310a533361ab885296ef19349fd8b4710fe511c7038f2d1ee621fc326889f07ce228c761881b0bd206cc7058b510f8627947d145e996a21f0cada420f918e17bc2e790890ae6083a24bc8c728d24224107c07727ca26da07fcec30f6a0e846668e21155e2b241558b6307562b841078eab1486125c41b8c07290e0e5c59680e5002609ac80e85250e7e269c58e864d0bd222f45b291bf167605dc07f45e9955e0aac5b183ab15c2333456484971d8638841d08c07072e3d8420284171da6224224bc20f199a2abc1558b6307562b847108ac91be61ed47618e211592083c6668aaf05562d8c1d58ae11d56290c96d85e9092e310c2318b6526d210bc1d08b2d2352308c59d8e7f03e22d1a24bd29f092e2dda73fccff1cfe0d542f793e51d2d17a67108aaf05562d8c1d58ae108c62d94564820f25b610bc7618ccd1d56290c1d087b5118e129425185e91cfe1dfcb334e7f965a18045b680550cf6053c066901f05fe18622f4cccd15922abc1558b6307562b847108df3041d126e05681071f01083e5648aaf05562d8c1d58ae11c4233341d08ec30f6a3ebc41b80ad1f0e10bc2318d1326d22d9410782131cfe126c25183750602037472480770f3a17a490588529cff02b441b8d13041e3e1c083901106aa125c1ba80dd1c9201dc3ce85e91cfe213a808ce911de61e727d7caaf05562d8c1d58ae11c423b0c7d78fbf917a32a27b0c4b9096e04b41aa8f609f5f2cb47d782ab16c64da45b28c85171a180478589bf1122446c7c74faf8556190c5b14f8f96a23e363e18a6d11fa2d624dfc6c5137d3e2622f846100253e1e96d88369ec337441ba4e21955e2c2c1d88cb2999b2a4c55783b519670aac5b14c75918e4a7c25c84b703de316e1aa807698871dfc620c5ed109d01a645e87fb00d130463558c3897d747cc1dc845718922e4c5f4cbe9038200625f4d4630382006a5edc5290c6504260f4810892e71b4c36a859312e52f4662d87e922ad292e6d6839692131e1c21341ad835a2ae2480d19303b9222e2808db6835b0aac57d81ad15d619644368af30ece194c2748fd10f2e27145268a0d0c2a0f4430e889110ca180c30286070f86033430984051ec22bbc47982170042019c46d8375153e2bf40fe83a107764414568479785562bec0d68aeb0cb22ae44368af31fa21e46274949c8dbb1fa45f543f98fe642440ab8a7285c31e041ab91ef10a6231c8fb41ad835a0b8457a877f0ef20f667e88bd085c30aac0d68725084e2bbc7e8874b15f627145268a0d157221b457986f722ba) (ReplayFast.packedGroup 6 0x4c6458b2d026e2c742f68747188501a656480670f6a3b0c0058e971486017420b8b9307f605b40348b2d0102026c09b8b1d24be17b466691fa826f2ddc5b2408180260d3c161950310a6168403b406994863a740ba8c8b197d002e02e8ae10e4a3b0c40d87b50e961e043bf8aaf01fe0204005820f00ce05dc5b2936901e20f2c5368b510b16290c00995e10b5a04dc034838f27f641445968ac90a52105c2678b928b1729b402e8ae10e963b0c3bf8781155e03fc107806726d22d94078800b0e4a206c0d1838f088e53ec57b44cfa3f64bbc0ba43cb80ba2b84107806716ca4da43a58ec30f022abc07f877f0102228c227889f01e21c9440d8a2d14da0f2c00985ad198d0f2e107806716ca01745708c3915ee002c1e2c17317262b22107c00b1d860f141e58081041e004c0d18b3b1d9a3b0c3bf8b1d09560f9c44f84970bd230cc2df8db716a1125e02b889103061a2c34484cf0b7615b45168f9a87970204107801303462cec766800b0e963b0c3c08aaf01fe1dfc58e805d15c212ac9668b650d561afc5a388c703d203c42f48ac9112210140c38189097612e442583cf0de62a4c31e8cae81e3442422683611d0a03c457b420f9676002c761820f168e0f2c35583c48797083c5a38ec30efe2c7432f85ad1d9a002c02e8ae11c0e09641e2d2cd16c909662558e6504b1083e76187fd0b5a2cec766800b0efe2c7402e8ae10956231c4578b65041e0f9c451844f0bd222440c1868b0d1215a43048e611659083e76185ef01322cec02e86bb165a22dc730858b0b361bac31e904280d317bc10785c9092d002e3a58ec30f022abc07f877f0102002c0348b6526d2116c5218013085e228c09b8e8500ba2b84392881b14da03c41c7413780ba2b8476187b51c0a1b047328b2d16762d1c294820e81e32d4458e9109049254cc1858865051e085c3858ac9008e105c54983cf06ea4e7483b400b885e3b0c3c08aaf01fe020402e8ae10e4a206c7698af706c228b4536800b18520924078927516c903c65a887c3085e12ac03384671676004c2d695b5081e372a005cb510f86279457b8ed3085e2b8425581a30902019c59d8159010a0d841f683f318520e1c207820501e206d43458689099e002a040cec30f0203fc02e8ae10e4a12ac40d8303010210bc22c84651da62d946138af706c244fc09b436f9da6309c45184ab1d86206c35b81378bd2015c1c7408186063b0c3bf8b1d0f021d2c438805d09561ed41e28b65026e2cb41e585e716760dbc5a386b7010217a466d8ac9035a105c5c983fb29860b34293817486df025c04d940b0bea0dbc45b96190b0e18d436d86908bcf0f2c1e28b6526d20c0c761878110e2017425587b50d7e1aac36085e9168e0dbc448840f0f2d0f2e76187810e960f145b2936906061dfc58e887100ba2b8425587b5114630e422781ad06de2d1c32f8e07010217a21b7c34f118e502c2fa91ab24fa07c40f794d107ba0dbca2b43c5a59a3b0a1c7ca2d24e9020632f807d01021ad449f962f14ed04de761878101fe21fc1a783030efe2c74557805d15c212ac3da8b771c0a502c2fa81370bd21b0c76188c710fe0d3c61c889f1fea2a4c57b81f1235504de7618b77118e19340be80771592108463a84bb079e072454980ef1fa9017676187b500ba04dc1c78b2d078a2d949b483cb20662d8c3268b770bce068c36288a3137e06cc304862f16761404107900f0025179e1c783c516ca2cb42f3936909563c2c2f4805d071e0f14596864d26d225d22f3c7b51d86017409b838f07960e4407f8aaf165a0f145b29369060640cc5b185e716ee0f9c35d8b3b0c522a4c75580131d2e083c2f785c902ee125a314c64d0c02275a2f3cb2d0ee619341f386bb16762ddc366830300f6120c2558ec3103627945a887c3173a248c4bf81dd2372179c54980471a7d179e76187b51d56004c445820e87970e3c59683c516ca4da402e84ab16160f2c55780ff20662d8c3b98b770d9a380c2f3807b065e10fc24991d91d0a48b4189828f13ca011c47845e79e16380c22284ab8f822d42222d1d90bd10f2e09b9066878b0f1423183c988da40fa1e2c13711650e3e09b83cb071e22cc5b2438f87920f2c1c7810f073e0994557873b0732025c2948501026e01742998ec3078a043c1cf824107320e8476187b516c611145498837159111163b98665008e0a3c8e4853c871f0e3c43f83cb079214a4280805d1d863df4009839f072e0c0c0728e7f020e0e843a5877d0f022a4c5b18aaf0cca011c95c853d02523f4c2c98c3308890e3e43f83cb079214a4280805d1d860e3c7be8013073e0e5c18180e51cfe041c1d0874b0efa1e045498b63155e199402392b90a7a309c45181290b26467c222c1850bd10f161e284ab10ee179a1c7c3c90a4e0f2c087839f04ca2abc23d80b110fe14a402e88a3071e57c40b78b3b01961aac0668445168d0e3e1e5810f071d0f2e1e4852925b20f2c009846b207d135615588cc888b043c31a863d0346187c1bb86cd20c212ac5498b63257203ec48a9169184e228c4c486c687970f2496c8469207d0f2631d8ec3026e1114557805d07962d1c07f8d3916c634448ce8a930cca1dcc1e48b0b008e0394087810d02521d24807824100260a3c730848b0afa457459d43cb9d8604dc1e58d3916c50f2e1e48b0b1d86)) (q (ReplayFast.packedGroup 6 0x3c403388b11676020402e8013086a0422040c1af02ee58cc0408a93163a3b0c07888c7065a0d5c55780ff008e0a3c1268ca915c105de078806716763b340408a931d86231c24181af0016375c4f284ab0f6a17dc808811d155e03fc0bb832d06aa19748ae8603041e219c6548ae1049a0d8414780a124cd05de45888c700ba004c69a8108823b231c1ab825881e33b0c4638483035e002c6eb87b516ca4da408e8aaf24d23e945e88177163a17dc07890890fba227c4508733177e125c125833f00ae253c63640f19d8604740bb8b1d0bee002c93493691bae2d940d78bd101022a4c46388710f6a1974107833f092e227c07883c4892f21c43da81b70d8222841e2cb3b0fba109c427433f8016375c0d78fa513ca3e3a107c17d00ee034c4eb860122d22cb459d866718c105de005926901fe4da46eb8b65035e2f447d28aaf01022a4c76188c70d9a21c424189e509561ed42998665008e1e740bb832d06aa0d3c658828f03fa0934125820f109e1f7444f88a118d61cc40db85e900ae07cc83d8c6d06d2127a107c2e90ba217d42f78f6300ee004c385817d034656ca0bbc00b1bae06bc76188c70f6a216442888190bea1f741948bbf15c22b241dc8c74823b3b0c46387b506ae04740f481ef02ee09641078b1c84b317dc43c420f885e3b0c1ab936916ca02043da853300a622843ee938b0bea17bc03b8a47228e2b220bbcec302ee17d44e68ac8835f002c5ac41779d860d5c0408a93118e21c400587b510b2109c3ca8b1d0cca413208ecec326d2231c448840518022b22078c6030956227c45183e721161a1c0d785bb092e17a2040c1f11d86231c438800b0f6a3294034806716ca109c040807506aa206442891ab0fba0ca457b8fdb28c90206034806726d22d9458e86590016279476193e50de21bbc2fa866b00ee2cb45c68b5102fa180478589bf1f1901a658e8659209901762f78f9c801732cc761806900162d943fd8ec3229a2d1a005c00b161621fc8ec805c80ff0cfc249405d80160174a51887f0956309c03f807900f617a203fc00b00ba528c5858ae1074e020490e807e8103002c02e94a31d0a1f747618081163a3e9c9be40818a664e7203fc4ab1d86206c43f800b161601a44f28b9d12fe46e449188ef130a246402e8ae118e2528c6138e85168e0e9c040808300fe4424189830b10ca0d841b2836316a235ac24988d302ba03940ed811d01de2cb43638a070d1a2c74262808f8ece14fa040c05d15c2002c585887f18e2528c6138069168e0e9c39289e509563b0c40d85e91c06464c0da913f165a124c6b5836506c602044678b1c810300e44778b9d126a234c4bf825723721dcc13f853d098614fa034c00b1616017457084ab010201a40788b6526d2528c0478e6523b23a146138b2d0bd20c0c18980131ad614a46e340f181020f8c0058b0b0caa12ac0338ecd167622447fd82eb082603c459686a70c12469436a868918ca31ea078c00b1616019c766805d15c2195459d889108260204761806914860e9c25587b501e21aa435688b30bd210bc0bb81d709261b64196832f0ba2214c3c08aae82ef12ac0338b3b01e21ab40058b0b1d9a017457086551122104c35485e91d8602040348a43080a48e451b8529116610bc7fd881b0e7e1e0455782491ad631947b240f18102019c766800b1616195459d805d15c2224420984051d8601a452183a709561b4c36a85d1039e121c07880130b5a14a42e785e90e7e15a43c08687155e21948a740f189560c0c97d85e902a216bc3454081801640fa034c05d15c2002c32a8069165a05dc549810501323b0c0788b6501022cec31d85272be105de02e8ae1001619540d18b0b074e12ac7618f6b03ae2bdc0788b6526d2528c61a91d909263a1418585e881e31fec5db40699616023c5b280671d9a2cec3538609207e22443448471080a3d9a005c00b168e19540058b471d8603c43fd8b650fba01a402e8ae101022cec5c88e8515ee10bc1e2400b9d8603c43fd8b6526d201a4005805d15c207a476188c70fba068c25587b51722227c7428af7089a05dc37886f310b218f41aa889127ca2cec8b486bf031217a20bbc1e9118e20ec2fa8b9a81e301a40d1800b00ba2b843928ec310361ed40bb8b47118e47bc4278851155e03fc2fb8b510bea0d5458e876700ee28b45368fa316ca4da40789275085e111c57b927d177105de0348ec302ee3e8c5b24177841e2cec43f86cd00d209644488177080a0f2e22d8e7c84b301a404c800b00ba2b8476187b501fe0eb41ab8a9310a603848fb85f90b421a42107c20f00ba2b84040c6ab10fe381c7b9825880d3002c02e84ab1d861ed45218e9700d23b3459d845316ca020457b83cb002616b42678b2d16ee2b2458e84170bda310c92f88532032128c8fd44cf8796004c761800b19150f2e7618a430f6a002c74b8b47041e114c5b2806916760d3c42985d10661083e76186490cbe2cb47d38b1c8103017457087b51d86002c74b8b4700d2304459d40698f6a3b0c0058e9700ba019c0348af701022cb40338b6526d2083c761838f94861cfc294836f9942004a0bbc05d15c22bdc1b08447168e1c940bb420f80ba2b8457b8361088e2d1c39280ff02ef44241b7413790a617b4009408196ca2d1c63f8ae080d3019c3da8ec300163a5c521806908b2) (ReplayFast.packedGroup 6 0xe2c1208d4e893f194407786090c5a46fc2808acf093e10bc7208ac8893f03bc1c5824114f62b2211fc2ab156e2aec1d18a9b1582127c55b8a7f01de2b343288067159e125c3ee8abb104a29144de8a051ad249cc1c5885f10c621941b282410626307c702862d170623ec28088d70e86130c281874b157a598c3bc8acb158a0cec3869121047d127e55b8abb07462b040338825157e19b424f863501ca29ac1c394f92025127e54d82ab159a2aec5608067159e19b455f8ab70746125c3ee88250e4a29fc5228a050c7a2b2424f8abd008e1dcc8b284a3159612ac0eb90530252340c19780eb198d12ae56087dd00ce2b3c55b8a45140a2b0c71387ad29c6404c82a8e672276170483d44a395762b040338acf148a26f4502833b25161f943f38f2b22423fcc83d88fb080a23bc85f9054893f3e9c3338acb25162b0a24bc897088b20947424435912e2b1c63c8ab687931f8c2b743c586524fba19fc1e9002508660838d431efe01520d7ce99115903c6659802d817a2c2c0d7800b1bae27942558ec3103608645b280671d9a2cec19f80f1155e03fc9348fa507920f14301865d22ba35c430a861710ce0bac4778919132e34f426283a50402411401685bb0fdd0f1619f83c904322d940338b3b13ca3b0c40d83c51ec90f26255807900f601f42f443c584322d947618655168e22ec3cf89ab078a004a078c435168e195410c8b6500ce2cec21a8b47067e27942558ec310361114078849f0d5a1aa42f4807b1ec903c605e821916ca0f2405e821916ca019c59d8435168e3b34564844515260f4c24b80f1163a013ca148ec30f2a002c6eb89e5095636bc237808100262cb42f6851d0ac9127e05e821916ca019c59d8ecd112240fc20283fd02a2422a24bc435168e111424b8a92888b08645b28067167602f45858d550d5a111224bc21916ca019c59d8435168e3b0c0788b1d0f2a013c33783f71659111610c8b6500ce2cec19f80bd161603c44f284ab1d86206c1d981d71aaa1aa42f4807b0db2362490744359d8603c458e879504322d9405e87b50bee22ec6f2884f1002004cac3903e878b08645b28ec3117603c458e85f70c7a197437981e715250cfe10c8b6500ce3b341e24219817a2c2c43881af0016375c43f82190e96109c5e88b3b04ce476419f421981e22c747618435168e17dc43f80bd161606bc0058dd70f6a086407f9269088a2f4419f844123263a1424987dd238d111643f83c5817a47645854219886a2d1c05e8b0b078a0ecc10c8a92886b06bc05e8b0b10fe3b94255808d088a10ae2208e62878b06bcb418279035e21fc0058dd717a20f140d780bd161621fc77289e509563b0c40d827b23b248745ce85e9128a01fe8c9807e878b02f4585887f0016375c0d78bd11dca12ac220844484b3146428e804f0c7a04040a5814d01b2079c1138c91177908660788b1d017a2c2c76183a1074e2b8456481d3809e237c2fb86751d1a159c26980d9203a052a078d03316c61964078903482e30d8470d40f181e205c20d3c73506261cc2078c00b1bae06bc8198b630a66407c05e8b0b03a63e9442e89e509561b740d38ee511220bac20985e900f2110445180f11b462a4c8308b46841f1104ade41d390ba14cc005903316c6407c05e8b0b035e375c4f28b2d0c9a182459d806719e23e945b28b510dba380c3e191d911f905c65b2806702e1069e05e8b0b20662d8c299800b203e2b841d3886510ba06bc6eb84ab29461b7489f910923b24874ada41718c062cea078c1af0a66002c8198b63203e375c05e8b0b07661b747d2866513ca12ac761881b14da2d445ce88fd0856251422081cb1146400c24940bd996601a60d78ec300d21f7405e88bd115e26ac10c40bd817a01a42e081af01e201745a38b1d0cbe12ac5b2936916a246bc35b87910bd101a605e800b1bae06bc078963300ba2d1c58e8fa5090612ac39987310a1201a45b2936916a246bc35b88a10f8617a45368cdb18ae31b44968b73244501a60338068817b069c0d780f12c662c740058dd716ca1b740d780f12c6601745a38b1d0cbe4da47038b6516a2002c6eb8fa513ca3e3405e8a93035e03c402e8b47163a228c732842f03662b8470583c31e4e2cb205ec00b1bae06bc078963300ba2d1c58e865f1f4a27945a88171017a2d949b481d31c0e251c7c641d3835e03c4b19805d168e2c7432f8b51017a2d948d7936902e229b40058dd71f4a21c424189e51d861ed435586b716763e3421381d319b6224436c81890ba2083c3ee885306ae2abc07f8cae841f3e9439888a10a6e30bc63640bd80ba03c458e81af2c662d1c32f8b5102e21f0c2558ec300ce22f459d81a70d5a56e457b8cdb017a56d440088af085e118c57083ad04a630a20d3c00b00ba2d1c0338ecd01e22c7432f8891080a3b0c45e88710f6a1b5436981c90ba22b2405e8c9310021e744274171968e06bc0058dd70a12174c39885c10da503c60d79683035e002c6eb8fa516a201745a380f116ca06bc9b4808d0a6627942558ec310361f0c536817102ee464c47e8187112105c602e817082ef46bc04681770d6e23ec4be945282ef381c90786d681031a9c04040f19d8622f44d580bd9d8622f40d782191159020644882eb0c9218243158ebf066a3fec4338689034e02f447783e92621017676188c70f6a))) (q (q (ReplayFast.packedGroup 6 0x24fc573842f06c230a488082451e911b8e0f486e31aea4e2a499c3cf1bf920e69388b6b0caa196432e8b4d164654ec54c46cb919a196e6218b56899b133427cc7b505e62232266c4cd2a96478432d845b0b024b7a266c4cd24e20bcc3f68891080a0f2c6ba87ab0b024fcc00944cd8d9631ac9f28bb485e73b149b4922118c2315c1798c6f23c220e436593e485e73b149b48c6118ae488463c885b05e649c45b586c916ae39d45b48761099a38e422b845915ce4b7c2c08b952bd62f2c5af89330fba2f02266c2d30f6a01945d38b951af613349c942f3a4e248843648ec51c6e48849b486c91d8a318462b8e7518f2216c17994d50b0649c45b580752af2533c27c87dd08b22b9c96f8691100e24cc5af8bc19aa62ad2179c17508020bcc5e04c57a4421a7462b46cb88321b2a635c583244e4dcc9f24c61910648849b48ec510ba216c2419271169a1fb46308c6b24e21fb49108c6f10721a945d78d7518f3116cadd4c6f8af649f403b865b07963a7c3654c6ba4e22d3442e93691d8a4884039841b02da2974038848310b6220c3f68c61159e4d4493f91a318dd31869388b6b0caa27c453c87b50d9239d45ab817d0b761c3c30a889509d64f2a62bc16d0d29313e448888d08261f0447b4839a3c220e2621cd6516d130d692c8b5e985f17bc9a54bf9828a052433a8054977b17bc748885700ca20b25dcc03f00252dde45f8e5516ed2e1645f8dc096ef22fc72e86e500252dce3728d7511512d8e3c091ee9617299408d8a688a771dcc29d44c7898e3dd2549ca7913e21fb440d8f6494ef01d403886a28a2713b47928512946f2e742c785951a7a186a50bc0ad1a263c9a503cd7516c927961ba896790da08ea49fd27116d62ad41d083b1097e2c42499c06712661fb40338b5f04f224fc5998b69119a24cc5b5842727ca259c32e865915322c8c8308acf009e18f411883d304b2551400e8dd292cf019c4668b570f6e0b6437b893316d61d3c4f886850f7235949a1885d1d8a4da41e882cb2a7e185c44a84db04b610140c48966927f019c5b488cd16ae1bdc4998b6b0e9e27c434287b9127e4f9416c87b70c864f343878d6509b613ac76293690596225412d84052236259e20092cf03f605d249fc93300ce1fb2499c86b1b511cf634e93e52b860b2c34785810e7a100a478c65d1531237e0e88012919b019ca7848c195ce0eac55a48ad8f02109a445c5d70d521b4a43cc245071121de0738388909719bc2af85670a42109a3ffc21714f228e40668375079a0f3c55a92d715311fb60e6848316d62da45a68a7913e21ffc3b087b7111a195444a90df0702220c7e682e7260e185a074c2e7259e23bc010896d01d255b4316465b88b250f42bd87ec8b1713142b6456fabae07940b9845b038d07363ff8b690cb620644258b1116d62d3453c89f10e021d849178e4315fa2d0443b84db1aca0e0444a90d110b621749b48217159e1014209953f09c6185c2c588f3019a3f14ab5890b06ea15bcaaf91d524560b4c0e680d50162385cabe95e0839b0e844f88a7911e623ac51c80cf00422ad402683bb039a3bfc573487796d61d848b9870c90972dac41dc655169920665b487b70fff53c45ab465b959e4ab45b58b4d0cbe2da43b685df0a662c4438087b71a0a196c9958333067202a43db876d0a721c346c387130b7e1bec3f882211266267a3cfc6ad294116de28885b70b7a1a1a3cbc6fb22dd1e4647188f3123e236c2628d3c8efb521ca3883988ee3061c0c4812a8e8f1fe43d682c526ad1d0e7188b2c89eb17c427a856682c721f40b1473d9a1a11ac009449f893e1eb239dc9770e4315b4a8c46b983d22e6a345c7ad0f62172c2c2467387f611ac23480128cb72da46708b4c81db03b40748b848c8b259c27645b98b724b1a317cc49106a4b9a314c771066e1efc68245e9820e3c9c8f28ef3102d174e3f987ac892f138c388403181fa0d5c1e688712cc60ab401885d3092e214c3ee8d750e62509428086990aba15ec33e807710fa179e06d80ca892f17442f985ed0db201dc00981c902d6360c06d84968ba71fe43d6403186ae0b5490392ab006212d22ddc70110e23b743a7810b16bd162e0338afd159e2d942c58b690b5f501c5e3458b80ce2d9457e87610f6e0e0410b91310d222f1c2c08fad1c7115be1d0865514f227c4479890b159e28e46aa86d30daa2a6406a85d7039e0ef405986b915cd15ae3c38cc08a7f118c1e181f11fb612e417b8dd88a6f1a9c3588720899f2214946449fabea42a44294497838a032a21ac66f0c650e8e3378b8e847f2a6c1558acd047e2b1c3ae8ab7049a29fc55d83a3148a26f45028a171572127c5608067159e209424b887f086a110c7728ac923b248b41c587dd01d6268c24e8ac4893f2aec566824d148a26f424f8abf0ca203bc304862d1f6a313a24fcacd093e03ac07380e50eba0934267838510c62fe439a44cf957629144de8a05085e3a8c21c88b30fba1cdc71e850103e62b2431c8abd0cce151224fc75d049a0e2c1c4842f1d46218c71f8bbe847f0aac5668a7f156e2aec1d18a9b148a26f4502823f1102127c55f84ab159e20949398d71192a099c61391d9245a2b0c26780e5070e0e2c4328365049223d45c1891f173a235c0ae856b0d19133e52289bd140a281c32d8abc89572b243368e408947) (ReplayFast.packedGroup 6 0x2954029894b0e961d6c6618a68929701ac52084e714e21f746728a5500fa01ec03c805b00ae0164847886d09d256ca273c7dd09ce29e4435894a89cf22fc2734a7588aa0e843128a4492971f740358a410142029c3ef8a6904ca1d2462385010f0e14f452a486b80d629043b087551615189631285bb10711a860358a410e961dec5ee462580d6290403e807b00f2016c02b80590c4a21b4ad9886b0f2a1a82435c05900b601e403d807d00ae01ac520886d2b66074c350c4f914e118960358a410e96074c5388761107116ee52a87670b75115622a8a5107660e9c51e8a4920c214fe3218a5888ab115432c8a5488ab01ac520845514920eb452280fd147911563218a5900d6290432e8a3d009e350a035c2ab14ea189452c86430c4a296422a80a3014e01ac53086b10dad01ae22a807900f6016403e805700b61a8467482ab14ea1d7429f8625055629d403583b5147a0ec4528807900f6016403e805700b61a84674875d118e32945ee4625855629d403583b5147a0ec452883ab149229141d0845500f201ec02c807d00ae016c3508ce9106e3e1c8a8842f149a220c45087df2a8229c4123c66b185d01ae03c807b00b201f402b805b0d4233a41558a750eba029405080a3051e09041268a4900d628f43128a51092610bc123839e8c4b01e403d805900fa015c02d86a119d2029405082ab14ea1d74147824d149218941dc8a448c4b01ac51e807900f6016403e805700b61a8467480a501420aac53a875d051e0934524824101460e6c123c0e51f4101ae03c807b00b201f402b805b0d4233a405280a1055629d43ae828f049a2924120806b18862962035c455055629d44a5807900f6016403e805700b61a84674875d10fe01ac45180a3014a124c528861f0d621894530406b80f201ec02c807d00ae016c3508ce9014a02841558a750eba1154147806b0e5e09345248241113a310c83e8a5880d701e403d805900fa015c02d86a119d2029405082ab14ea1d7422a828f049a29241208e8500d6091c51e4625918e32943218bdc848f10bc52283bd072d01ae03c807b00b201f402b805b0d4233a41558a750eba11540358d0710fe227c05280a1051e091c7bd89f5014626b4328886b025202cc31288d30e6224ac37b822280d7115403c807b00b201f402b805b0d4233a41558a750eba3a1421780a501420a3c1268a49048229646218a3d0cba01aa621c0ad148901ae03c807b00b201f402b805b0d4233a405280a1055629d43ae828f049a292412080a300d604a24a5c45500f201ec02c807d00ae016c3508ce9055629d43ae853f94e21f7c83a445588aa29c453c82ab14ea14fc1d583b114923efc528453f948a11545388a7900f201ec02c807d00ae016c3508ce9055629d43ae80a50142028c1478241049a29244fb8a51092610bc1cb839f077a039451e92530252198c5304455855629d453c845514a2550440d82ab14ea09e445f894b07560ed4524853f1479252e1558a7500f201ec02c807d00ae016c3508ce90eba02940508275188511561558a7500f201ec02c807d00ae016c3508ce90eba029405080a3014e0ec47bd8dab051e537424987b7048e0934205822308aa252c4954c43851e09345244bcb8fbe20a2350c07d00f601e402d805700b21a84ada486b8142028c1da812a8fff537452846a1948a21ac53a95410d42190c32c8a59119e2952350c05900b601e403d807d00ae291443695b30d421ffc5e5827910d629d4aa080a50142029c27c8a710fe642447aa88c7108a09042808157253e01dc147853d1ba207bc1d08d4d14aa269c7c484b897972f2c49fc93f14e92f2e522876910711ffe52287ff107321b453247ff927e29d405280a70ed21ffc0528a51127e29d41d880a10ed21a8441c493f90d62912456c7c70ba520e6147824121211a8602c805b00f201ec03e80570f2656cc3a580a5014e1a843bf87ffa0fe29c2350c05900b601e403d807d00ae1e4cad982ab14ea1d2c52a86590b7713a484744f9814a029c83f44cd8e924b541cd433da3860cf2258c88f179a437c207840d0f2e4b3a018c031159d0bce2dd876116d100c617984f90062489c26686a10ffe08c4a24857b096201da3ffc03109f21a845ca82f3079a489c3ff92df287a15ec94f837528b2036c03b46a185e60f3427c803124e2089c41c88ad06ae0acc10987b10af64a7c9e795830d4120e611392710fda24fc5ca8838927f24fc2108ff0927f3fc41a893969073505c76d92de85e7109c5b48acf05e621b46b28b56884f2b3c21384f90fe61eb4747803110720b14a0780129073109c27c80310d421fcc9ab87ab0af6489c49f949b096305ac34a4427907213e4018922724e22b3c21386a10d2215ec2c08077253e24fc96f949b1aea0d3c0b589e510a212c40d0493f80ee4a7c0b381e103411a8601886910af61a8434a4839959e13e403a807106aa4a7c9cb84f90062489c8d1874700261ffea128694806323345ab927116d60bcc36585bb09f2133457e89f1147229e441c888d11222b3c3e087c3080a103c5ce88ef12de24fc5a68fc5055a32d43ff87030152138c2748cf703f61e5c2a486011eae2d7c5e0803115692f068228247189616fc2884bb5a2da1b523ffc6150c3a18143ff8612927f23345ab89f114724f9446383550dc653ac67f84bb156a)) (q (ReplayFast.packedGroup 6 0x1262053c64315ad029602b8d2701e63c2c45183e706fe41b2051cceb08fa0ca419040a1a2ba2bba048c6430cb22c4a03ec85b0e6501ee6d98ac280f30b4c165816f02ca15e403b406b812e02643398c9680d3359456e405b90ba22048578b251516192c6a040598f6e2d0a011c057004641040264057927e550402c805b00f201ec03e80570f2656cc034876114e21d3c534876714aa01ac520809114a20d5c463810919ca047453c87dd14861ed40f4808e8123016402d807900f601f402b87932b6601a43b0862514e101a602c805b00f201ec03e80572b6a0284538845500b2016c03c807b00fa015c3c995b300d2090407d8a49012233a49a487dd014629440528a4d135e30a453c842f259502960518a5100b2016c03c807b00fa015c3c995b300d209040488ce926921f7407d8577014229c40358a41014a508c76c841b148a10040c793ce814b016402d807900f601f402b87932b6601a4120809119d24d243ee80fb1dce387413b40a388aa01a4120809101f615dc5248def29ba09ec2288a4c8123028453887f3012229443dc827b1b9a29e2048c069048203ec5248455012229344d78c2914f210bc966409180d629043c0835705363d543f9806904be098caf78077014629842598a591d3a4b0c048845b03c221f40e340a3918e07bc42b8b9b0149028602c805b00f201ec03e80570f26139a047ce5719a23a12034c0a300d229540358a41014201f403d807900b6015c05380590cb2023c532877b25e2140429e876d0a8d02962f78012814701a452a865900f201ec02c807d00ae016c67487d314c203ec52480a314e202942dd8a79035e2934350842f08620a6452846a181f629243e98a61014629c42dd8a79035e29341b086a114b201a452a875b014e028422a853d0a02371c1c345bb814629c43e98a6100d6290403e807b00f2016c02b80590f7229444638299085e29b443f88a10fba47bc3e385bb2b6514fe45188a510be39b214cc0690fa629840358a4107aa0d5c02982b9079a2912052c07900f6016403e805700b633a40518a7100d229540358a410f1a0a62051c06914aa1d6c22a87d314c2029405190750a7e1f7453c8a6d16ee22cc6d38a508d4301a452a864d0c3e01ac52080a100fa01ec03c805b00ae029c02c86a12b661d9c5ee853d0a021d143c08a7113c620e2350c06914aa193430f80a100fa01ec03c805b00ae029c02c86a10ffe14f43ad876d14d2151e2a38a708fff01ac52085010a164bc453447d380d2295432f8ffa8b7701a42dd44b38c9212ca034c7ff14e201a43ee87d310731d8483a406980d62904034930514d11ffe02c807d00b601ec02b807900d629040348a690f0e151e84895b482131e542fb8de519ca04741ab8801002607a408480650de101a603485472a811ee607d8a49087a09ea2a3ca510c4a151a0d7c8bb229a379c40081ae8c4b03ec5248455014a028c249842f087a494c53c4547814a029c2a38a7080d302940538069149a1894538875510521f743ef8a7908ba22ca312ca4500d629041ab879500fa01ec03c805b00ae016443683cd2b660acc3a78217179a1ed408e954080d301ac52080a3014e1894538879500d2231ca92406980d629041ab80fb149201f403d807900b6015c02c8a45079a2fdc15995b3042e1d3c5e687b500d247bc3ee87f5172229e2312c0a5014e151e3aa8a4510561edc41c427b88aa09ea29fc0a5014e1d6c5e544f9812201da149c3d7210d03ee522806b148201f403d807900b6015c02c853f01f60a4c52880fd14aa21b414cc08f2b650a4e0358a41077614fc07d862514c2115405280a3014e1b5c249842f106e2964803829881f720e429f85bb0a6603ea095c3bb04ca4b1c3c38dac81f70a4c5308a3d0a7e11540358a41014201f403d807900b6028c02b8059025604a406780e5187a33a43a780fb14b212ce78786a705331ac43dc40fb80f201ec02c807d00ae016c0358a4101ca30f4674837713ea26b430f80fb17fa244c48b8241125a3e544a88c4b0a22002426182210e210a4e29f807d00f601e402d805700b20a6443695b3011e29543338293021e3844435408f8142029c274808e853320e45098a3d0a7e115405080a32a4e0a4e51e853f00d629041dd8455014201f403d807900b6028c02b8059187a33a43a786f70256033427c8375042e2ff49a1824105260a6453885f7096513e622a853f0e9e01ac52083bb080a13e453885470ffd284e51e853f08aa01ac52080a10146284ca938c3c9427295429f807d00f601e402d805700b233a43ad8bdc90d711540358a4100264aec2178f891edd14fe29f865d147914fe29f90611425115622a8a610caa11547fd8a6088ab0e840358a4108aa29241d683a7148a28f452881f110d60d5c46383d5126610bc94f85f514ea29e43788c438b5236047424a758bea231c6f6846700261bc42d48f9c90d701ac52080fd14aa29c43b6807d00f601e402d805700b221b4273c4f92b65115622a83a114ea28f41d98a4514a2139c2a38a7110d641d4538454789ce01ac52088c7195229e45858546985f1ff40494b0b90fe231c1ab88a1085e31a463a84b703d210146ba8e57017a252e3c68c548a8f231c0358a41195229e443f835709ce22842178c75096e17d4202854710a9139e0358a410fba139c538835719ca) (ReplayFast.packedGroup 6 0xcb418b8e188aef10bc44e8f4f096912ce61c88a3085e115425a8aed153e2be41968d270ede0e0c147445588b20fec18b84b4864300c45b2417780ae321475b857880d3015c190806715ce01a422a83cf02ee00e4448888d01fa2a744e084832a762b8c25987bd15ae029c2bb8579a236499a2bbc057006a1154448840f111a0bac20289c115ae570405391251e163adc4df80cd1e2a2e741ba88a11706085c7bb432180d219d422a83cf112210140f880fd0aee29dc2bc934b064115e62fb86e11b3115de034867503e2115437a83208adf3fb45ce445590fe19a20bbc0fd153a1da44af406981fa2a74241817715c615dc0348ad882ef015c56d86551382045c40d8f6515b2019c5738dc510fe22447b9886d15ba1f040bb8ad70cf23b1a01dc6031dbd00e6241803b0756115456d80390cde2b5c33c856f15b2019c573855b90fe3b1a01cc03b0756115407e83cf0072156c2b78ad900d20eac56d806715ce15e46e2417780ae00d4175887f103627042998add15c23d5c56f950502ee464c67945798f6a019c573865510da2b842bc837327a605243d680e51aea3e0c0828ad68af3468c1ba8d4d019a1d1c30b90f313665702034c06715ce01a4571456f80760eac2b7857715c515be40d805700760eac22a8adb0caa270408b8f648ab707940e4803b0756115456d8655022e1b5433c855b15c615dc2b78ad88aef4c8c4af456f80760eac570806700d200c22adc03500ae195436a86d90b6617444e0853310e2206c7b28ad900ce598c573887f0d6e37144488d7905d6178c4be897f11f62e74181818921e6187428e8a62807303f420b80392a19115601d83ab08aa231c57182ad15ce01a643f8068896719d425944e78be21a6c37644b3971e21b4a10445580760eac1568ae710fe3294190cae300d321b403442ad8cea07c407e83cf00ce22fc1908f51055a1bba190c8bf19490a9625f82f91b3109ee53b8d98807703f401d863d0c862a9432a8aa903e20a941908ab50dea09ec5588535119e2ab21bfc1f10ddd0c8645f86ee854b00ec31e80fd0caa2aa40f88643154a0f3c14682a5156a019c5eb88bf055b29dc2f8929f1b310a9607e803b0c7a190c552865515520a345588b8f155a14d413dc86d155500ee01d886d054a03f45558a9d022e09ec0338ab510fe35944468ab1005a3d5ca03923f1ff22a7a152c0fd1556045c5568f430dee09ec0338ab510fe2f4401a80571556019c55a8535156221fc4dc8891111a0bac3da802d2936501c0d18a9f081e23f213dc05713720a9201dc05701fa21b4555803b153a26e41e7827b06ea279410b93d3069a0bd41568067156a21fc1908aad1e861bdc29a870f230e1c44558802d09c624cc5e887ad15521f747328c18864303f454e803b10da0f3c13d8375055a019c55a834d27a62abc3d68e8f0fba20245c8801302225432156c05701fa2aac4dc8117054b2a9c4408d651ec909ee43680fd019a037406c827b22d22a9a13dc0fd1556019c55a827b2a762ac4b2c8535155a146c86f861909b6289c557428d8bee4d2a13dc067156a21fc5558d651562371401687b51ffa1d1c91380131f8a15bc156403b81fa105c54f8039910634d201bc8b1002500d61558a3506fe28a425989fd006a28441d984551442139c502886d144a00ec4678a14806b0c841558a35096627f432e828d140209ec51c837f145200e401a8037171a00ec50a8521260228241d691230716049c0948a0d140a10bc06681c9082e0f341ba82a50969151e1e0855a89670dfc51484e707462854190803b855628d432c8035007612ca146c2ab146a0a343b4832089cf0aac5c68a3488d33aac178ca43256d0a361558a35171a0aac51a837f14520a341d583b5076228244fe8a051be62842146ca0509ce282401a8039051a085c13d8a3905560dfc514803708d2283444382f114220ee46f982cf13fa049c29dc0cd22a90bc613d8a3908d22834443803500720dfc51482ab146a00ec6988437146222843ee8fa705e22852234c4e7141200d401c828d042e0a3c13d8a3905560dfc514803708d220dc16789fd025221fc29d8a110916224229dc4170a7511a61bf8a29007200d422b846908d628440098d310a5228c4521918e8a770ee48a8927923e6115c1ba839904d6478c08644e7807209e413d8a39006e0ddc89183890716281442f842f087a139c50a837f14522834508852110da289420b83fb298647ec3a2877f1aca28c2273c2ab146a00d401d82f18cb2139c29d427b855628d40338a1d0c0628142bb827b14320dfc51482f1119e2882178ca0505e20aac51a86550af228042a38a090756019c50e8603007200d401b8769051a18541c4870b1a51151e13d8a1906fe28a42a38a150b7628940338a1d0b161dfc9918a308b170dfc2c58a288b7714848008779101e1d148c895dc8a8f28140338a1d0c060aac2a38a348af3281413d8a1906fe28a42bc87870b174cb4516457980ce287430182ab146a15de50a85478cb21854273c4e905e112ce3b38fa888ab00d401b86631e6d11461e38c8e86ff0aac51a8039007637e4190ca0505e321b45124299974e0b4c178427b855628d401b803b240509de2628ef8831f015c35f86c11b8a4574175860311022e0c4a6818f00be06240c1861b0b161a320c7c0571236180c51b40fb8efe)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1398633086a147401b427380ba03f44388273086b10d42908dba84e7079402e861f00d200e407e83cf022e1dfc3c5835504e612dc1958013086a116428082dc8657147421a427386aa00e402e81e500d203f408b84a5086a20cc3c5877f0c3e140428e82dd0026212416182730655132602e866f079e21c422a85190a3a1544263814d029e041406e801300ee0d1c11584b5097e500c232883d1191115621a805c817b02f494f805d0cde08d431943cb80ee03744f2423580ce017430f8069007203f408b85010a4221b416e83cb04690b7676282dc817b02f4438806700ba19bc30f8069007203f41e7811700ea11544648d99082e3b1431985010a421322263c0d91322052222ac07500ba19bc43896630be6115420b83cb046a15742d294ae88ab01744d080671d8a17cc438966300ce0174337861f00d200e407e83cf022e11540a484c70aba1404264c86d05b9131e0398f970b32169434b44558be621c4b3180670cde187c08b886d05ba14042b2812f0c6d0b7602b803524d23b241568361172230e42238237227e17040028f02855b2bd457989ff153d08de02b803506c22e4461c84471e42442489f85c11e06022405d894105b902f6438805d0cde02f422a8237025a18d211bc1e500ba1474009834f0a32148428088712cc60ab40f580670cde01a407e83cf098e4a7c03b8375249608ac11b81ad132249a40a5854b10a61f745c88ec8898f017443882ad03d619bc2f98635026a212c2cc85a527711156b3182ad0cde11542f98565026a18da22ac1eb0cde0f3c94f86a500ee11541ba822b0c6e04d47cb89911dc2158a22ac66f025a18da156c1e5086a08d620b85190a3a004c22c92fb07f60b340ba40bd83ca017403383cf10e2232421a851d046a02f4009423580ba079403380690392148428e8013060621b402b803510e21fb4762945b01be4e1432a86b706c2111c6e28d7918b2336c6968d66817b105ca68405d807201a402e806701fa0f3c08b853310e20ab45b680bd014a49ac22a842f08ca119c00984c715de2bc457686a70469131e01a80570b5a206c4388b6d0e3614cc1b08c29070e090492f924d212e40bc07984c711f625f4264805f030e2ed2264c057006a23ec4839680898f09241298aac88ab019c9358405117a12e425b81e5069e004c40088ae814b22f403383cf082e302c22e80a51cf212dc0f283550036006406c89e4817b21c45b680671d5202f422a44b3862e258a22ac05710e22db4033871b090611544e88b250c2e4574440888d03123acc93344558906185c066842711222234759829c884f3f4420b845d06ea0fec43693d2817b015c1f1926b06c221c45b6871b0f9a3aec66c840f0f7a109c4e880bc884f321402b87bd017b018c4b58454814b105c75640a18c862cba02ec0a100ba01a401c80fd079e045c21380a526d221b405e888c814b0294202841729ee2242052c53310e22db4259886d10fe029443283610c2e06b406683cb06ea4f4c1fd842f08b2228400987dd1b7e4a6a259c87116da3f14436887f014a21941b08617035a03341ba89e527a6501cab5955e814b00d402b913f2212029459389d91e163adc448888d12ea4d62052c057006a442489f8f7311f623fc5c18965122a02944e88aa51b8a11543038f9301f221e222ac6152206131c2ca84ec814b015c01a9109227e3dcc47d896521c6271c3008c851a321ac4264911f014a13b2213c0fd10e21fb42138b6481430174034811710e202845b6845515262d0222ac81b022e120c4388b6d1dda4884451844f00ae108459a89d91ec9108601a83e71c0e193a11acf9f15dd028602e8069046a10841e788710e362db405082f50e5508d602e806901fa045c2418533046a028420b835b08b20c5c1fd40a19dda0f3c050423580ae00d44388b6d0e363bb422a89f1156a2d345a08b3315fa333c81782351d9d115601a805710e22db47788c391146227c1f38a2b15f22bbc576844f0fca239484e897b0d790286438922111921fb461c88a3085e12dc202841701410a7602b8643190a15e20bbc64302ed017633a805d03e21b3403480fd0a6654ec1e7886d058e0a745978321a2862ca2163d2210cb50a7601a8057244238143218c851e160b1c5538b3d166e0a7475b897524761edc47d897d11de17847f542c78c8646fc0728c050291017633a81f109ce54ec3668069007203f4299805d1d8a0c843658e05112644fa02ec1f10cea115429980fd007201a436684e72a764a7c25980130bd61bb49f283cf10da15bc06682c70d1e162c28f85cf100e4da402e458ba24a270a163c2c7214e03622b7c37502924f4c9a6840080bb4f94009888d0f6a01742c08e9f18d605d434c44b3a53e068c1e58321806a015c762832115fa2bb44e28a9f15f248ec78586431d6e1dbc4728b83130617844ba856e8643015c01a8685079e0d841908f212212111c32589ae88ab19d40f8806900720f3c04b8d85008a0f3c0f8867509ce4a7c22a953b0d9a03f42998ec50642015c01a83cf253e115418186850966162c1b08f21135e111c89f864b81ca309c8a2814911ea022440180dd123e2504433807704120b6415f862587d60fcc0c18fd68b17015c01a830315da2a7c57c8e051e163adc3b788e5130617842bb88a10fba2bdc2c584b5271a178e3da888c8b17) (ReplayFast.packedGroup 6 0xd9430b812901a90cbe6e287c114a901861558b3f076248848ec86cd16822c944ea80610d8e20344c68989065e3b9421f892912e22ce491688a10926018c3ee81db1f4e371458a85930ee63572030d22123b22d044ea83e7086a2b0452c806111c6295252cd221168227544b98a5590da2cda528c86d1581074e3ca81d2949b1dfc3fd80fb25a1290658181f1079e0aac59f8a4100722c5402a84e90cb22924335814f019a1872524c2ab167e291658a865909d24cf2520c2ab167e2c0c5208b1500aa13a432c8d43267929066528b02884f0aac59f8b350caa359442e92211776109a51ec8a924411ae69c585ef0bea1ae40094a398fca132243cc879058d28d6226904a89af135c51a4a3785ba193a51ac523291d28c60678020945b115449b82549453079c8858146944f0ea45d04a258d263bb24b5c06312d5288608691e4942328442b64801813620046cf4a1d87a64ca250cc8070f65285688580ca94273abc5974a11929a1322239d21d01d10e4e1c980ca81ef11cc07b4a0d9916290c8398012941341545674a0596862a3c7608d2a9403073c43549ff9e562aaa4fec7df2386209a4faca910ca22caa4f3d1df25f5278e078888c93a72dac5ab934916bd271e3b48aae8d2f05d434b49ad826a219a4d5cb4b16624d943538067167d268e77a8acc934307540e79479058d25ce7458967a3b20b1a325c863075608b43258e6708a92596164807692c714dc22a495f957e182456044b1849a03bc1d484b10712113c226836306ca17cc31642fb8d121a1c61c82fa92bb139c163495189d22f3c38682e911ad24fe21a82c692272ab429a8aaa896303bc1d4838a80af015c25848ff80ae313a074c057205500d601a805701d123f602b8f008f2300d402b879081db00d402b80ec91f700d402b914491ef00d402b8972879300d402b83c8854300d402b82a08f77015c01a87ba91eb00d402b8c6c91e7015c01a88fc91df015c7b24407806a101a01ec0570079239601a805717cd07ce01a805703e5238e01a8057134508b601a805704590e9601a80570749236e02b803513cd236601a805721b50bee02b82fa91af015c96748d3806a015c98548b1806a015c7c8423d80ae00d411e48a580ae373a43cc03519f521c602b88d890d700d402b8d5e909700d467b484980ae00d49aa483d806a015c671483980ae44ca1a0c035068120ce01a90f4901b015c01a907a900700d402b8c888fff015c01a8da28fa7015c01a950e8f9b015c01a92748f73015c01a928e8f47015c01a93468f3700d48784793806a015c7ad474780ae00d478d472780ae499a37ac05724c51b2e01a8057204d1a8602b80351c75183e01a860e8cd300d46b0465b806a433a010c03500ae0082008c057006a0042327c03513a5192e01a8f228bfb015c7a645f380ae35222f8c0351e91167601a8f948b17015c01a8f148af300d402b8d668aef00d4677456f806a3cca2aec03500ae3c0a2a8c03511ad14de01a88da89cf00d446944c9806a015c5c14455806a015c47f443580ae00d447d43cb806a015c47243af806a015c47a4089806a015c044437f80ae238a1adc05711ed018e02b8062868f015c47942dd80ae2e72163c05711dd0ab602b8b86853f2ab4555853515610a365828537160109ee02b803510fe3edc35d8e3107ce099c472897b204a1bdc35d887f0e4e1434a9f856d0d0d08d6b0f8f3b155508be32c8b188017002c44641138736044c1cb418f80ae00d4326850b1d4104d6a218afa825b50d45af40bd8f0e1e8a02ecdc5053e1edc9da403980ba0e8c02e80bd03e219bc01c84e7253e08d47414039879e017405e806903e219bc07e88710072105c09a88bf244204b453b886d0f360b1ca0693c923aa0d6c25a842f08b6228400987dd282239aa096c0bd00ba07c4337812d0be21bb2096c0bd00ba0f3c0348039082e04d445f922107c607c407e886d058e3bec2e8812d045e063c5fa93fc831f00d44f48ab1167a2d6c5a99505031d08be9348577113a08ae4ae8b52825b105c1e78f1f1146558c21783cb2c9e0fea034c66f051900e602e80bd0cde187c034803901fa045c096929f10da04d445f82c7270a0b747298f20826b07c433780fd079e09ec1bf412d817a01740f8866f0be21bb401c806900ba02f40f885f117ae21c4337861f01fa045c2d2886d0f36559416e40bd825a105c05e840524d504b605e805d0cde01a401c80fd079e04b409a837508aa148428c851d01b221b4115812f825e18d2115d2690a0201cc117822b04e70794082814c845701cc00c801325f63b6c0d693a906c208ac70d92850f661674a0b422f8c6a140430f8117020a2fa400988b125f60b7209ac12d00ea03f409a89668457218467a8e2c826b0844117812d00e602f402e866f0c3e01a401c80fd022e18cc4d98e11171e140400c801308020b742808465026a22cc4308e2d1c661f746a9417188b20ffa09ac46511660ab44068170806f22f44d58036825b115402e8273026a19bc034803901fa0f3c28085210a3214741a381eb00ee18d4096899104560dd21a3c8710c3e0f3c08b886d05ba18d4082801308b212e425a834f119108ee1d7823a826b19bc07e83cf0c6626cc09c86350a3a004c43688b108ca13f42fe8567026a12d41a39129116509ce02e866f01fa21c426481eb03ca)) (q (ReplayFast.packedGroup 6 0x1014110870309d22c5407e8a8b075a2b6452b81f516722d048d78bd1140629944798339830e1b62110c6150c3a0334a258612843b0d5c6fe4087835e2d02015c2ab167e0e9c4ea87610f6e021c015825106c649645e68e3d043a0e1421d83c91792104c24282dd0b2220aa015c2ab167e1d843db8087179a1d346a883a7230616d46d5882b06722f242428ac1044200ac1c3892b151603ac21a45b5a3060aac59f87610f6e021c5e6874d24b235441d389d50b222f24868841311ae0b745d0843b0991021e6b2885b05562cfc3b087b71672021c41385b523060ccc33b88db074e1c3c6b28ecd2442201447145b585562cfc1d38cd306c61fc4882842f1682054e7208b3a810f0aac59f8761074e1edc0a985b51056021c3f884851791021e1558b3f0ec21edc0a985b510560ce43f28b41010e1f7446d83a72306359442d870f11c70884495893504ae37341c248db85562cfc3b087b71c2636ac2da815385562cfc3b089d5074e1edc67984130822054c43f8f5d11b6218c67a870e91b721fc1d3913f11c51fc666983630709054e3b083a70f6e359442f91130fe2236c4cf8153087624ec24983850676334c12b4cf585562cfc17387b70ec22754431820106ca23643864cf38f6e223c72b885f2226313c46d402b80561e6a678d2a30071338e59a8ce313aa223486f84eb1106185c677c1891071338e1558655167d33861558b3f0ed21d3c5538a57167133464ea82e9058e1c2c667c5f10c29333625484af06e9331e59e8a3d0c0218544ea888f05d21c2c0744cc384ea4882660c6ff0a6d32be59c886d0e9e2cda649c2ab167e0e9c5fed06115b126ee5608bfd137629525fec89717fa217444687c119252ff644b8efd192526ee3e08dc51681121e4678b1484070aac59f86590cba2c5401c8a8a816702cc77e87c121bd02ce1558b3f08260e9c2418b3d05ce1c044ea82c70166217443285f103fa0e14882842f1682494c2a289e28167275420982e705ba25fc1558b3f074e2cf44cb80b311ae0d8c10181fd11aa219c1c28a3d090e2ed459a49978e161852059c21b05ce275420982dd12fe0aac59f83a7167a185430b888d09d2138c46c83a5147a02cc59a8387090e2ed23cdc11705ce085c1558b3f13aa1edc3b0882121be2c5477e879b15b200e44dd8b0308260b1c16e899711d2012c6578e131b5634c46e285b51fee2ff2657cefd05ce0dfc48688d7000a5a023cdc7b721be101410b83bd0e5500ae1558b3f0c7a190c32e8b25151600ac79a8ad8805735941558b3f0ec219745458659162a0ddc01c8b0313aa104c3218b250caa2cd431e82e70f6e216ca9f82dd12fe1e6c709802b1b551e6e17389d511ae07ecabb85191d051c165608b0305ce0aac59f8821162a1edc86f837713aa00e4545865d13ae3bf4163883911060d8443387051fce1e6a410c7b70556208459f49bb86ee0aac59f83a1075a0e9c5608a8b160600e458a89bb125e2fba38cc7b7245e2bbc38c8e131aca1f7484a92208e330aac59f87b70ec22c943218aa7112a101456083bb1a121c641c04ca59e1610d2649c86d191132465bb8b3a991f2d7c0338b3899132cdc0338b56990b03d41c38c7b836e349a63cc87f183e3adc49f45598ef2201405e93210e7e11c412f855898df290c8c24c6d872a36b2634c7790a42043c08684f12c1e1362630c7b10f5a50542e58d7a98af08a43bd909e98971fcc4294b8994063dcc47a44219406108253ec089264d28b637b8c4b034e28b22b7c87f1c0e1b4c44688910ade164c393472194fa2e220aecaa700ce2ad2001c25308720e12000c91b129a0b74000800313aa05743904c4f8876054c2474c4d94a22cda51ed2211d9a22ec3fa8a3c96c317bc2fa88c7139a4a7c60081bf03de291c5b0454d9cea35d442790890a9a01dc2ba85ce97cf199c5f34c1990fe200c16382dd11421eec491895a980b09346b54bfd849a1fc2045c7bf0116223a5fbc3b51ed12fa60f883bd082e115c25c88c71bbd2f9e290877f1a1e195c086863697bb2a2c57783ad0d5e111c1b0913b11f50cd6353833497af02244a44bcb87ae3a4a5ddc3b90bea17bc7c48c74974f0d5cabd4245935e091411b4b9d84ce320421a406dabb601b25c6c3391c9d2e1e059838697071eb4854885495f7079c081814c848f091c0094ae18052009430d496b92d613b20c0d677161902d605a818102b92abe36a81d711dd2a4e202913694f30bac0744a77881e162a0fcc19503f129c60b783fc94db09747824a69819e139a532cc33086a4c52531c5e100c6260a28fc067100a1d0439f851f0a363514530c31f22e929662808c4c9427284c5a4499b9b6e207446a498d961a0e9c5714989962e58fc5a2493d8a463892494cfb31c6106360a3818d01950cbe1ad894885732ca459789c32646266a144c91508a90a1e28f85ed0ac906ee0dd81c10299083615b82f5057101860308085a4422d040428e0305562cfc1d88441245a27548ec8b251582228c0da9193091e102c197837f121a0b1c49e84931142020c6e2892915b20a2443088650be24184545919f050e09fc106428993aa0dfc4868063132a0b744b7835b0fba206c30b828922061f12144cb2505562cfc43180b711f2035400482070402467ca8f8289162a144439a8fa7167124a61d8849324e60e2c1c385f104fe) (ReplayFast.packedGroup 6 0x2754663821b132e00d437c8bb283bb02940fa8a8b154e13a41e88614830b0aac59f874d0e562cf41558b3f06ae128c6178cae81d71cac59e88c7147a07743ee88a1172210bc577841705ca06143958b3d147a03ac44642e586ae0f3425b418585561d3459f40eb83ba1f745c88aef082e1cac59e8a3d114210bc4638177154e0b9407581e915160f3c25c4177879a109a075c2ab167e00b43958b3d147a07743ee88a1089a227c5c880eb118e120c3668185162a17dc17281e90de6199c448817716490b966ba8b3a830b0aac59f8665008e4174241880d030a0b941a041dd86ee1cac59e88c7147a00b41558b3f0d9a1e6c0ee821f12662a2c29d84b10ba217dc58a80530cca2d8455380470a7a140444687b50d724fac0e486e70252039431c84ac89631cac59e8a3d0bc64e2a10fc405253e223c2fa87b52715077625888db043e292452a418585562cfc3268483008e2fdc077824902524ae40c281dd194a248246dc72b167a0d5c2588055069e0d5401688c7147a1b342f785f500264a7c03b81e91f5e2dd429d421f8e562cf430f84b1162a0d5c553832d05562cfc016879b01d628f424186cd13aa527c54586651962011c5fb82410492093447d8b39070604a495c9185030a2cdc0ee821f12462234407c7c105b912c63958b3d069e0d5446385f70962199c37981ef03d201dc0098b3b0aea14742e744b185562cfc016872b167a28f41bb8039151617dc1ab8aa7118e27545928651101e213c3bf878b16722cdc68584b0901f1cac59e8a3d0bc51fc673a8b3a8f371cac59e82ab167e128c1ab874d954e1da452a44a38e961cac59e88c705562cfc42b8e591c3e4a7c58a89330ee6014c5b08aa681d71cac59e8a3d089e228c0da8e850fba068c0168f2107162bbc1208b3b01d6004c22c82d123e903ae3958b3d147a113c4518e05164a17bca4f8a8b013606d40168f2115de105c1c58e850fba231c0758b39049a2a9c1ab94eb0d7207bc73a40eb9c0a03ac2518b248e573244372d2210b6b22343db8a548b3f4b648c74591917e262c37288a9101e004a18cc61f0d9a21fc1dc88cf1672167c5f5831915de2cf45fa84490b21167e3338e111f110c665dd83b9072e301c5f58c75021e01d45398b3b00e635d43e4933f271615d418c80128b230f8c43f82ab167e2fd43ef8755085e112c2cf8397101a0904221453b95de0aac59f8bdd06c24422244c9d50ade2cd21e8c0a505562cfc24483d108c62d021e8c42f008e217401683d1233e228a244c77310ba0ee41cb8c07048203946cd92b9042e14ea1e8c04705562cfc3b986070c0a219442e8483005a27542178457184e3a14577843b1fee34b422a83410a6e32c40fe8bf683eb0aac59f8aa707a22c543b981f510c21c6c056810704823aac31d8f810a021cd459c43d187a207d624281f487a31c6c1c0ce491f0d07d61558b3f014a0ee45538617019a0dd44368eab042e2cdc9e9876907022cec3da87b70f5a35d459e40a585562cfc32a83d11669015e3318771112100b60168ac107420aac59f80a515b20e9c1d683ab16062a2c5538039040607c458a81f5167a0f541ab94eb10da4a7c59b85f514ea1d9c02b8b4083eb0aac59f80a515b20eb45458ac1074e2c0c01c8b1514a2208459b40a5805a2b040fa83d1014a295221dd071086a17f21e8c2ab167e190c32c865d164a2c546788a8a814b07d40528fd1005a2b041558b3f07a20ed45538d65167a231c1ab8bbb19522d0402b874b0e9e215c6178b3880af2a9c1ab802d118e02947e88aef15820e844ea842719ca215c42a8b150f021ed432980571671109e3ee8b0a87a307d40528fd115de00b456082ab167e275454583d1154e09d43b48b41084e2cf43db90710bfa437c447879b1ee22c549518b251e1626fc21a44278906231c52043d1951607d40168ac105562cfc83080fd148907d60168ac107420aac59f8b0307620ecc5538a8b19262c9443683d1166d02965608a55158200b405283a105562cfc0fa8a8b07660eb45818ad9082e115c6618d65167a231c64e41f5958200b405282ab167e07d456c83a708762c0c58a81f1082e53ac4108b3c83eb2b0401680a507420aac59f9061164a07d458183d18e322cf40e991351629088616e89b083eb0aac59f8ac1005a029407e81f1082e003c58a94eb167213a4a188b3c814b0aac59f8aa7076a0ec41d58a8b16062fa456c402d95820e841558b3f166a07d455383b507620eac5458b0315b2294459b8427167a00b4052915116823bb42ad8b24805b294459b8ac103ea0aac59f8aa7076a0ec41d58ad907422cd432a87691606121411084e9162a0f4438184e30f8200b43e18427167a2a2c4ea8aef1fa2336c163884b03f61e5c38d8f57142d1216202841724d507d65608a5515820e841558b3f03ea1d2c3b3874f162a2ce421d8ad9258e31b461e443b85562cfc1d383ad160603f454541f585562cfc59a865515820e844ea81f5074e0ecc6b890d115b22a2c57783d10f6e1f0459e843b11224884236936088770e8420284130912088403184e913062ed21e8c655112a0e0486f8405042e1caa0facb3505562cfc32a8b0303ea22541c083d105ce338a0facac107421edc59e835703ea3aec910841708ba22f425b41f58f6e2cf43e087c3166a0aac59f865516762b041d089d51122))) (q (q (ReplayFast.packedGroup 6 0x1eac8fb8852810f04e44c840858fc220f203fc44d2461017e175895912fa263c20a805f0312061c07587c480f301e459e807f1672021456c848310da2cdc3db8c250e0a225203cc07f010e2ce40428ad91676005c59a803716824884732808d014a02ec57780790fba1fdc6ba817717260704436863b14b22cda03cc0371682021456c8017166a4884732807f1672023405d8aef00f22cec2418aef13aa21b459b88c51b8a22443da87270f5605f42ba857f068101e620b8b3b02ee38e48958b9305a201e452f81651dad02ee03f8b3905562cfc4ea8cdb017503ae30e84e9176902965a080850406120c00b826c80ff2cec0528b3d139e02141018483002e2d041368b3b010a2b645a08725244201fc57780a5167a36d47ab87f303a21eb43d582d305c209bc0f18748814b1b94016808515b22cec052824101d63902052c08504060aac59f8017166a02945c580cd0e362c9459d8805090a29ec3a08501240635040728039079e39046e0867b255e129415440a5967600b40428ad91c82119c07584650482353c009408582a600d491080850b6a2cf2042c153006a2d041bb8b3b0906005c1558a5703ea14ac2448eed1eae021434180a50c65054e1558b3f0906005c0a98b6f035e2d04136ceed091106be0a98b2516720ddc24187d518a62fac0728aef1fa2336c66c8017166a0aac59f89d51bf63acc901912f1aca130c4b5415385562cec00b81531682314c01b810f1c9a31420a9cb39002e2cd443f808d05562cfc4ea8beb15de336c89380bb81062952019c7df006635cc44f842f01ca216c66f839c806f22f48838036814b0ee4294852704d609b4961803f2a45021e1558caf167d021659d8ad913ee2d04aa6842f077249e45778f8925da021c59c808514a9021e29484cc810b0aac59f8017166a275486286b70d6a336c041c20b11e501fe1b08447005a005c59a89d518721adc35a910911ca1f3201ac4b115de00d42318152806b35c45814017958200d456c8017014a2c0c0158a54806b021401a808305562cfc00b80a516062a9c59d8d7115de01fc01a89d51672021c5a090950fba39348e880bb0482101463b8732817711b485887a51c7234da043c87f171a1f7c75991d91142227c7ae8a37216d02160428b3905562cfc0528b03002e21b459b802b14a614d456c8aef16820eec84a9557015d021601a8083919e2c5452a8821002d01fe01a801705562cfc3aa876d090e2ce201ac017014a2c0c5288b370e3200ac56c4023836631ea00bcc4d167a28f401680a5055601fc56c8b3f16061b344ea808323b2005c30f86011dfa02145a08e8b12e63c2c7018803006a128c45188a116720c4c59d87bb1832338452b8aa717ee008a042c0a5167a01fc56c8701160622ec0d78dbd15de0186078922e806b380c479402385562cfc5538769162a020c0528b3d005a005c3008efd0c3e28f458191d90d9a275439284ad168202147458f0b09460f9ca9980351831005e1558b3f167a01fc56c80830d9a275459289bb010e2a2c00b8b3917ce2c5427487670046218430c8b3b019e295c2ce89f3154d008e1558b3f00fe2b6459e8b25002e2ce45f38b150106029458189bb147a476491188d51676334452b821b154d005e5928083014a2c0c4dd807f15b22cf451e82ab167e4764560874f0dee01842808023162a2cec91188d501761ed4668906b03f6086c3ee8aa70c76043c08687ab0afe005c9c692ba80471bdc1558b3f0e9e2c940438a8b0106029458189bb167a28f401691d913aa14cc34588971d1625cc5e88ee50045018637b82ab167e1d3c59280871516020c0528b0313762cf451e802d23b227546fc81a701761a2c44b8e8b12e62f44011c803086a01844518023233d02ee1558b3f244623540fe8cd0810f01fc5fe408395820aac59e807f15b22cfc31e86430cba19645928a8b162a02b40838be7048218e48e08b3880ff02945818b3d1582021c21e82ab167e0e9c36689d5147a47647428c71184e2244208807f0c3e381475b84a318320c4c8be407f814a2c0c1558b3f074e2cf456085e3010e10f451e91d9112210446138c71112e1b344ea806113760b1c16e8985128a1b1c041807e810f0aac59f80a516060e9c2f189d5147a476404389bb15de102c21883610cc234b41f68c4f058e02eca3c468b814a1a2c58145e3814a2c0c2f1868b810e35c457745e3947a0aac59f8659162a190c59280a51606197454583a70d9a10f47428c710fba3e9c59c8ee511f6464c0da8493180a35ac1968aa704820f4c6bf453b8a1613e621a91b10fa512c67839094895b17dc45d8a4c89470aac59f8b2513aa1c6c32191d918f1109e1e5905887a30f0c3be434184fa1a2a18cc3571295087e790913b01ce0ab2052c0a5158107762fb878b109d06163d5807985a20b2c03c80130aea477427c417788b2306a075c42f08ba30a457740a596761cac59e88c7014a2dcc5a040a58e562cf451e80eb15b22eec052835702ee4e2c10f94eb03de1fc2052ca55030a2ce40758ad9014a07d45458aa70e562cf451e8ca32a0a0d0418c81dd16290d061558b3f13aa2c9438d914112ea31e20c2c0eb15b202940fa8a8b154e0aac59f802d030a1cac59e8a3d09062754392886d166e077458a8319164a1c6c8a08f0b12ea3adc01a953318f21f3410588f4806b) (ReplayFast.packedGroup 6 0x34036878120f229ec1378d35188901b6036873e873f00dc6b881ac81ef147407b839e894b0aac06d886e89471ed40dcc00d111904f609e8c8b002500de15581b9006e2c3a0dcc4a50372121c58384a3001a22340338001001a0f8c4e487c10f86195444884c3907212c60c49168837306e425144a5894645ec0dc8b04894700dc243800d22f6019c5828b0715d2204c3cb86550c2a49ac30b8efd2206138c20683a489171be437d88d289131e54027867523f9093e155929715ca093c587434183420d02243c7f52435121630a802911dd11be5db88b505a2004c2bf85c908cb264431d42fd801a224214cc00d13c50a461558b6c801b0034766806726d1003600688810001096e71c8a70830b06143d6403181ae032a006c0671d8a0a640b9800d02ea0b4c01887b321a622d45d4858102ee205c23f403180ce3b1414c800d02ea0b4c12d868f00621ec212dc0671d8a0a640b98d751d6a1a14006817510fe2334232825b10b62e540098edb042e4d0a12dc87f005900c615586c900ce3b1414c81731aea1f74006817500ca503443f8e3905fa00c41488f05048209ac4e9400d8556019c762829902e605b4342885b0b060034232887f005a0bcc34884670fba35d475a87ed18d61edc12d870d191e136c40495e088cf55e4ac7425b8f6a160c42d825b00ee1cc42d38e2288cb21fc64444398a4e135a14ccbff0531107e0e2869929da032a14cc0671d8a0a6420082cb14ba1a549f28b9f07fa4bec42e887f005a195430b80cd0196071460a8012853311940338ec510fe107c14c8438883f019c0184299a3be107c2bd8299175e1a5a232c0671d8a1a642bd87a90802477c21cc2ab10fe2334437443187662a6212dc85b0e1a136c12d400d82e605b42c1800d2b8650f403b8d01002510b632e86150c2e034c46c44158d6a23921ffc06700010e4e0ea8a00842308449d6438b96020a54542413d85a2074409e960a870f298498f83fe85b7171c37642c19652443458c42a98b52166c3d742919c9a454a03cc19f085900d67388076805b49c45b54023a3aa1ec43d68c970b9619ca00bcc85099100060118ebb24423b34155801700f200043fa8e4d11a2561a000c0231d76488476682ab002e01e400084710a89000601192210556005c03c8001256100ae16e920c8003206c0158b391582008c9108ebb005a217c1558b3f002e2cd403c8b030caa0aa400985ad006a2c9443694c9166e000400182908553008c75d92211d9a0b4423790d280b70b041a34001886a25f426480791606005c59a82ab167e1954011888310ba47a48688efd176a07540004035805a0aac59f8ac1004648847668ebb10be42548ca8ad9085e0e1c072886d0c762cdc28e91e9162900ae1558b3f0046488401a8ad900f22c0c00b8b350caa217430b80cd1d9a201475d8ac110da2cdc8eb91e900562c5459e882f134e1dfc76a85d514be147c280851b04be016c0b78a148523425456c41f58da6189c2d888f68047008c5604143820e3cd431d852725ea3c9c1cf847b02860e4c0b78f7c804701e45818017166a07d454581d705562cfc1d9866300462754148843f1b260a0614086d48523008c0fa8a8b1146228403c8b03002e2cd40eb82ab167e0ecc331802313aa2244208849306160a063ff826d9af23712101c203120e09b406a818922c509b605b8b868407244421a903706260e2a0fec6550c2e3bac303855c83eb21b459b81f51121073e21b865b0916246c16e82db1fc500166138361046e00142ae40239582008c52a41538ede0a42059c6450991008e1558b3f002e2cd403c8b0300462a2c0eb83b30caa1c045a089d523b2364c6b88d65112222344f18aef167a1f043fa8063212a260c56c8bb5016613a43b389ef0c261852011c02303ea223a011c2ab167e008c3b3874f0e0e2c5459c83a3279a2c92011c7c105562cfc00b8b350caa352c5a081f5002e2cd403c8b03005a008c38d82030c0a18043038865022e2b044ea8153091e48740e789a1068e0fb448a8aef01f20e1c56c846d106d054e08b82ab167e01e458189d5085e20dc56c8c4f0f860d1c48a853701f20e2412881fd1672488c0a9420380f247645814023805a0aac59f8017166a01e4581865503ea2b045a089d510ce008c56c918706c6080c21c87c303f6075481c86150db2138c2a8864e84071954247921d03aa07ee46c86148047005c59a82ab167e195477e80791606275401a83bd1672008c59280ad106e090421780f72692123c246921d0b5a073c0ea830b127d008e01a8b39002e2cd41558b3f0caa3bf403c8b0313aa2f8401181fb085e0e5c1208e3f269107ee246921d223a0b1c21a828106164d22011c1cf0046123a0fac11705562cfc00b8b350caa01e458189d50822104c44687c1068e242c0fa86150f1218720facac1022e0aac59f8d65002e2cd403c8b03111a07d455383d30822275420987c100c6260c1a3890b058e2cf432a84db09d2138c58a8bb5009e1e540e4820303f6001406a8b8b0cde131c28c8562840722343e085f122060e9430b41f580f22c0c20889d508261f040318983068e23ac1558b3f005a005c59a86550ed2078c10d8cd083c73de45da804b09160a420e0c72d0c5906be4e5862482a70e8c58a40eb84ca353c7c48cd480f301e456040bb8e661cdc37e8510814b)) (q (ReplayFast.packedGroup 6 0x303410695ad0aa9019e315806712be0aac55f807d00f62dbc1d08bc486db18ac55f807d06d918ae77b82ab15760ecc53f866d24a90db6561865f05560e8430f807b0d062b1c30f8ef705560e84345836d0c551a2e77b82ab074221744af8067159e329c45146838c3e382c072839d244a10bc42e895f184636a203ecac30c3e01ec77b82ab04820994563807d157a1d6c28594b480fb3bdc1558265158e090455d83b314fe187c03d801515962dec3418acf1f6601f463946838c3e019c0008ef715760ecc53f804f15862dbc1d091a501ca449476583348ad70aac1d98a7f02060e8497f839d055611ac50445178d320002144c75b0a16408482f87e90fd60a2200fc46b0731005655d8ac9006e2b3c00a86750cde0d7c5614015959200dc5678abb0556005455c856b086e00048d4801f157e41845614015959200dc5678abb05560054561904906bf355c55f4015959200dc56782ab1dee1e54b2f804f0742418457d85f71d1a005455f8fe12c5a145c1af842f235219fea6a80008ad72b2403382ab1dee1e54b2f804f0742282479a807b15f617dc7468fe10ace145c86b947d09f90836132856b041a463470a4475802a0aac55d9095187d0d7e15583a11dce40741af814a802b00545648abb076629fc15583a11c9a11d46fa40158fba0aac55d83b314fe2b248308abf001a2b3c4508d951c6210bc55c80012b763f846ba8581285a005439e91e1178d08163aa8732834b08140d24031932200c21cbc39707720f0405c42ab8556595a33ec2ab134519ee15589308cc70aac4e94661855626aa32dc2ab135919161558908839b0aac0e6463985561fb209ac2ab026918b615588428c330aac44c425985560962309c2ab145d042e155810a8bc70aac40842cf85560b3a157c2ab055d14ae155852a894f0aac2534545855615122eac2ab0ec9172e15595508b930aac62845c785565242248c2ab092116d615593dc8b630aac33d43df85560f7a1f0c2ab07c116be1558ab28b2f0aac5a5457f85562c3a2bac2ab0cf90f6e15583da87bb0aac1ee456385562b92288c2ab16cd13ae15588c889af0aac468449d85562c8224bc2ab1661121e155867e88df0aac341446785562a5a212c2ab16b9107e155879887eb0aac5aa427b85561e820bcc2ab0f3904f61558b7082732bd46fc8af280f30aac24194e7055604e409e80370a5600b4241800d00f20aac5a580010d5632544518ae5085e20dc566407985562b34a0380790b5e35d47e28178827b0aac09c8b4b006e00b4241800d027a1aac000827b0fba35d4ae994e684f70aac0068b4b027209ec09e439f821e320a03cc41f073e2f1c1fa80792bf10e7e45a8ed905a657bc0b6840100ca4a6a03ccbc707ea3f1403c839e883f16bca038fc507ea1a642bd927f23be0e7a1fac16d08ce05d21cfcc1525f62ffc20f801284f70aac5a58037005a1aac00089ed001a35c44488acd17da10442d79407093a3f145aa88c50ffe0c0cab0801302f356ec0b9957d083d04f61558037005a120c6b88bed18e2228c572842f1ee609ec09e858d112210145669261106e21b400081f7242904f6155903913da0b1c208889082730aac5a58037005a27b40068b6d166226ac81c8d7117da04e40008891082204f4039858d0af60b1c0bc8b5d1f6e09ee21583e7086904f61558acd184249fa09cc601006e00b440d842b0d960aac01b802d1ae22fb4451842f1c621f74ab1860104f62d543e38891030a30aa01bc48722f600dc09e8139073e225c2a48067001a000440d83f500524f344e843f585562db41fa8b43164e2d143a786f711224f34433840b0826104427184eb058e2f8448c89770ada03021fac3f51e1a1aa468e88910c2a104c20884eb11de00ac6d243f59aaa23ba1cfc2ab16da019c000881b169626ac15589ed155d0306343868d036203020fbc7c11c8505a63048fc10d1104e63fa84a3073e135c09c8783127904e63fa917b006e120c251839f027205a48d380670d3e22cc5db88b50f5a1eac0c283f50aea11bc03b81f701b6068209cc39f0a2204e40b48279027a00dc243800d10360aac2419657156e2b1c03380011c8622440338001112e2b142098411137a10943e0874f11fe0d1c4ce856306c619a446b84968ac71d3c43380030c1e15761288e3d1bf216fc3f7451f855614ac8248d7682730aac09c8acc8a231fd484a4139855600dcaa782ab02d2128c01b848322f61fd403388b5176e469c459909518261444590851d0bda04e4195863b0d3e173c0fb80c528c615d403b91df03411446155806722f6121c5aa8b4b1bc600020b4d16b02d2128c9c64169855604f424387f5116605a42888013038a147c8fc879c8a3f1fd40b484a3006e120c033851f23fe01d42cb8d9e8a3f1fd425187aa8a230aac09e84a3006e120c24387f50a3a17242e2879d0f5e214c176880082d31fd44598169073e304c251803709061fd43d595ef0b8620021a0c02b0db105a63fa88a9027a128c8bd8037090e00344238169116a305c0d6416985561e74459848300ce47e43198ddd0cde07dc009869f0b9e15fc0869463018a11dc2bf8575001a22442028340827b128c3fa8067073e22d40e88169176e4b0c09e9095132629ea0b4c169073e1fd44d384d7982622ca137c0d91c8d05a625187f5073e22d40c281d102d2) (q (ReplayFast.packedGroup 6 0x1aca0a9c08507fe4f648ae404582a62b245658ac70fc61f843ee8045158609a40428abb116610bc0d5909509be2ae4a3b84751c5e21ea0d5c7dd116610bc0068085157626f4155803d111a132440f81aa82a72b243ee83ff01ef00343018cec808b09a40428abb15960db456389bd07fe1b340228abd0b76177c32f90b710520ccc0a9850901ee1ab422a88eb0db20e4c0eb903d2afd054e2ef944d216e197c29e8539207a456436c40f78bbe1b5c7968392808b021413486cd002a2aec565836d158e26f41ff8307008a0fdc2038a9b067603dc55f8b6f00f618241478153266a092c3978d1f05d207d207bc30706da09a40428abb15960fdc2038051153601143668015158e34c4120824d156e041c07b8636880f01141ff84b1010a09a436680151576013c3c78a7f0d22075c09480e50c6a1b341348abf00f64cd47f486d687ef0c1c0228269010a2aec36680150c7a153c2ac804f14fe075c09480e50c7615d2183c3ff04d2021455d8acb09621b3400a89bd060e18f42ac878f07ee19bc53f81d700761e7c44586d901a617442ee856110d614642498495085e101c2028ac911662ae412d8e4c87ef09a41fb8abe8ab309a40428abb0a661c0456383ff0ab22afc99a850d157e1824366807b04d218f42ba803b200e185481c8889022e157e7e4890e8ab3021455d8acb15360cec366863d07fe26f444b866f0c9608fc53f83e10bae0ddc9458a1f0f3e10bc2038405157229f40578e45239d0c1e1ff84b10d9a0c1c2ac864b0ba2157c28e8ac9010a003444894770a8b304c2a2464b953609a40428abb159642dc2ddc7dd09ae22a22acc3ff04d212c43668abf16de01ec99a85010abe17443694307810a09a455d83ff0f1e159c2e8865507ee2afc36c83071f6112c613484db0c06195430a43078f1e1b3484c8a5b0ace1464a978723045255da042c30501090926561865504d102163258ac304d21954565864b15860ffc72187bd001a224417585bb0c3e021455b8483137a222c2ac86ad049229fc18382dd11fa25bc26486d9103a177c4118abd07462b1c12980ba860f092453f8acb001a192c5618891159216ec66d818715721b6422e85df11662af44d98e4c8493003413483ff1122021455b83ad0962192c56183ff0ab21ab4565888b1c861ef4006889105d62b241838ac5010a2adc24189bd0e4e0b743d184c9185209041298249158e2a6c40293208ab30ffc3258acb158609a44458e430f7a003444882eb0f6a2b241838ac5010a2adc24189bd1ab6381c36a8abd0e4e0b7416387a3102210d447e83ad1852094c1248ac715361564720481187fe068c0ac8e4d201916ee0428ab70c962b0c2418269137a0ffc55f8b6f00f60a548d28305159600347218e0711220bac6b140858c9602145658305806e2b22042c305010a2b14183d32307fd0c161348ac3090626f41ff8abf16de01ec304800d0d0e4cd47038e431122222c265858f0e4e15b44bb85fc810b206c1828abd0b760db456383ff001a224418384b110362b24042810f061339342e443078c7a3cd43484085937a2b0c1ff8e430f7a003444882eb058e25b416e861f060a118c4458085187602ea182c2691586118c24189bd07fe197c2ef800d0db2390c6ad88911592222c0e482eb0f7a1ab46d9818709be39044599195058e1c9c0098ac70fba10d40879167060e0c240e38305040a054443183f28c972ddc56440f581ea192a400ca4718dd1fd63bf8a4a8fe309ac52547ed8d32004a192c0ad064a20da3cec1ed0d3a1bb2245c6c51fb2382a1a1c86109150cf619e83428f331d4c3ce46b1910223fa060c8650181156e358855a8e37115c3cc4185916a0612351d61d0e35077e1de81de8d2b01c4ae146858d0a1a8a00cc6850031006e342801a8b131a142c445858d0a1612000c69500011f56a12800082eb05d4000416b82d600022bec57d00011a3e347800082cf059c000416d82da00020b9c17300011a7634e80008d371a6c00045818b0200022b9c5730001160e2c180008af715ec00047a5801a35923d0c81b0279122e431848a8d7b221435e4791804a1e422d0c5a11885020644080808f3b00245e0425987a60962060c85f01811e6e50283f4845708ac28847998786377a3c1c8c5109104e609c8bec8ecb103453b474d910a2e72234c77f08d11cf61e18df68e5b19744eb419f833e2e92395c5551d91147e28f829084ef1dcc5fb41118b2a09da035c11100d503b65e980ec84cf221413341d3877a074a38dcfef1da103863c380e08e3300a446c4027804e235a22fc45f19790f467c483d0850f1dfc14345b98f0e16e2382c787202d042645e810883330ee4a91406580ca0662373c7791e111b962cc891c8d930f3451d41158ef2045234fc7952cbd1a663338e108d2f2634288469393ea1092053c0a70ac50bce179802c8b47168c288410b806e042a090c1210afd03260648bec8d2321d4134468baa1a2fb2341d51b17d919169ce8cb28c5750245f6456ba52632ca2aacedd00590e7676083f48723282c5f1436d96f609a21aec4f121310836521839080fb013c3c3820c80cf1a4400040338d26000200acef705560e8455d83b314fe18ac5b78abf00f601f42b5836d157a013c0338acf0aaa2b1c00a8acb16f63ecc6398d730066221c072864515720d741ce45558f0e) (ReplayFast.packedGroup 6 0xecc53f407d878e01f2424cacf12522afa423c3690aa1210e5a6843715e108061008026839f4edc246848f039e4bcc54c41cf914622846139193061620340eb81d5039e2a0a1c5cad307162c1241ecd7d143120ce3a78b568b13175c2c480991b85205e35386ab1665205658c8b290c8e2d3a408c57d00cd1ec660491a9164d1e7e61a8b568563089c1584681950e0ecc57f431b96220ec455a411384ba044a158c25d0d020e6c15881c5063611f23abc8970a6219e43ab83a715ae2b6c6b68ad08eaf40c457446798cc20a341d386788e6f09ac08947338d5a1322250c1ef09425562347c69b0b764a7c1aa87cb0dc612fa159c2b105661e54029467d8af61ec2191d5e5102a0c8c895415b882e056a327c2e10f55192635d8c38855b0ab422a9123122a03e229bc5830f550fde7aa829b1e32312a1e4c2cb1ab205da0f9c2cb26e605dc34794da82b7096c0e8880702ee0fda0acce3d02b21bf429b41599c7a1ccc398825303e505563ab815902aa056c16e8347079238f429b86fd0a0a1cc2070c0e104d1182e33581d106190c063a0825f060117ee335830c89e728d444f864f114108a6114825f05651056114837984be3c12180c66b0ed655da155c1f104c205dc155841925410aae0f885bb00ce15ec93e87e300ed09862c086950bf5096e0e888b50f5616042c1857b02ee004c93e8a70840b1f9c51c40e181c22af412d8ac3040a01ec1308d5b159508161808ab905560de40bb80e1157a096c561865f02a62b3c00682050c16204408b84830e122b241c7c8070da90de612d867d02a6081440b840510220aac1d08379096e36c42758781071d0de60708abd04b62b0c32f867d02a6205c20282ab07420d5c56584eb0bbe39a425c425b902e101433e881105560e8410e881105560c0455c8153001a081440b84050c16120c5658379157e19ac56481d117b605dc009865704b50de65678eb3053a3712070c67d001a0814305881105560e840708acb06f22b0c1ae8eb086f3204410283a3157e19246d982ab02a62b3c4de84830add0d760f8867506b90c061308acb102e2adc207840d0cfa054c5678447001a08144de8811114635945628eb31d0a48ec16e87dd082a207c561879f157d098610282ab102219f440b840506ae182c3c0826106de19b46d842618ffa3a6c42940e181c20264130420582a620cca168ab7001a0aac180820500ee05f40a98acf10662b2c7d9836d158e205c4de84831d663d2c3938fb9107108165648ab702a62b3c4198acb1f660db45638817080a26f40068e3d1e9601fc4508ab9085e0de42278e39040a1cdc22184550dfa140429b80b109e62e62180c67d156e054c56788331f66205c202860b05560d44119830115920b2c68b4833958e19f455b8153159e205c20283a110220aac1ab8dfd1586206c08b848310660924006808d1cca01fc3e2c3cb132a10d46e282eb00be1f1466d85771af120ce33e8ab702a62b3c40b84050742204415583571bfa2b0c40d89bd0906195400688c51b8a46bc0468e650f8610d4163840f00bd20be3d595ef104715ec03b482182e635d40c2481f9e163814264481782a633145674713913e346c36946fb8e1a1c4c37d82e7004d204e01b8cb2902337ac13447e382da29740d080d70b0600ca3d7c6c508750d760278e812ca6315c062851b06b91e3e4fd863287ef0fdc009409f809e1e3c04f460b82a6182a2f5c5eb0cea396c74047a380da288c2dd80668f3f1dec3358e9d2642097cabb45fb8b76170e2c0806685b71bb42fd85c305b61eba3b5c66b0cad1cbe35b86b511362274414944d23862f5c19e47098d56108236bc57b00cd1b562c087aa84c31e541ab809b0bda3884130468d8a6e2602344d4872b4e0e6233bc175000119be0098a43201d0bd604d80990ffa1dd493d813b1fde214c292835905ea32e4391464ba2de212a31bc07500e21a122eec76b2029175e29384d88b931dd450645bb8d361a7403b459b8aca17348fe456183d2290a18cc8c7063115660b980008a9f17bc37842ed85da0d2464b453da7d6004a284c5f71b2113b63c688c706ae07a462a8b9a89cf4a7c2fa949e89bf2694aee84c1821e06620bdc5170002166c0bd4403802632fcafa840289633c4cac585272c8112ae1289122810f3cd431a89b3010d100e0ba8402892b1aac2b740198036006406c421188024bec10844758c7a3cd41484407812e084403543f782e60ff21c9c46f0c650c1e3848e3d10650a3e28690248497092c183828e8667033c38c430789be3b0a147c24b0356054c761828f04ea003418390951bb50c1e761828f1b7a202c72688a723a2043c1cc83bb04e2007438a428f9b7a135c2e48c53021e3932125c03701e107d645d88ae8357054c0d5886d01e106ae0a981ab100a00dc2e441ab900a00dc2c8800d212a21b46ed4181881606020a9c4ab0089054604286cd060a135c0228dc1159101160228ac5159200dc3d28aca808b0c145648153157200340228269010a2aec565836d0e022b1c4de83ff02a22adc33b8e3d0c0645748ec8eb3080a0b1c1a3897712d206ac33688b31c9a29c426084e70ea245a430d865909d906ae3368e3882a3054c55c800d008a021455d8acb06da26f484a8e4d0cee11b41ff860322ba47647598405058e311471c897702a205bc344868d0982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e460068790846f003411b4625801a18924bac00d12e9002e006800a9643003488448fb801a23ea58ac00d17a10236006808c937f00344df442b801a10aa587c00d1c052c2e0068f5c960700347854869801a21a23c2c00d0f0900f6006803c881300342044443801a110a1f3c00d07cd0a9e00682a6847b003411e4aef801a4f22425c00d10952b960068dda95b30034a5f4acd801a3cba562c00d271d2b0600693a08f9b00343e64793801a1e4a559c00d1a792abe0069114954f00348714a97801a4762545c00d1e6129f60068c1e94ef00348e14a75801a461a532c00d227d298e006919294bf003460e4a5b801a440a52cc00d1f6d29560068c2694a700347b94a33801a28ca528c00d1c1929360068e64949700347024867801a219a407c00d18651a1e006868687db00341f643f3801a0fca1f8c00d07e10fae00683ea8e271f0c40746638d561c4a129ce6704a6198a524c00d2259291641083fd02ee29062c08516947b11b49d78bac911f0034447432f801a1d3c28a88c50dee28ec51e919308824764197848e947b00343a791d905d128ee00687c3264a223a4a7c00d129e2846006820b0e9e1bdc5e888c511e6162c8e949818c9a31724b3c8c71aea213c42885ef14211d36006874d12cd17ce4c091a880df00344328369137e17cc1e584c91cbe25ec037855088e302f42388e4082c300340b04a39801a3aca51bc6bb11b91e3e3c7863491bf0e3c46f4a2d945a213a18bc7b501e21fcc3d687ab02ae1dfc8fb93b31705055e3d6815710a20c5c1ac4a358b061eca517c10b16c928b68fb87aa87ef1ed41fb80f08e27003472187b50e25288e00686090d7638c460f89bf07ce109a50fc7810f6a03c43f98d20943329c40094a178bde265e0f78996830f061c3934a158fe6127e2fb877f093d28461a78012941b1f540e34a0b8bee1dfc427420f801a083a289c00d0c06144a502c7b71691095637f90b704a90ba600682e8920300344804a01801a180478588d11e2e273a465c00d2476395c43a8f0b139e10d4171897d119527de2cb866121b2125a4facf57196527ce2959049052127b66728d751965122e006848a93c717cc51649df993623ba410c16d1cea20824eac6670bee54dc3768001118e54e2388c7dd27150ba637b8bd111e5023e463811d06ae33943da8e750fba35d40f0808e84031c4492c82e90401274e45d87fb006e1dfc33a85f710ae213c17c8cbb0dd50c063f98781060127466428342939f00344df8c78939726f447749bb80ce160c33b45d78b06175a4cbc41b132d211646387f30efe17dc422815700ee16ec4db420d918e0d5c1e089a1041926ce0b98559217216ea4d8c809284d1b8e37184ba935b05dc00981e9097126ae29580391aed266e4cd8b5688eb11d4295496392c62b724d3c5970cc234ea4d2c6af17d9268e6f18b22934307a423084bc93372d0c56e8c1115e5265e0bb84ba902b20545a1402f805e2ca24cac3cf03d603740a7488795c6399457c9483088e31fc00246959f121a220f9c1f30b021a521a6c34d107b3e243be434da7a6356441e834c855b0d8444386f70ce2219c8c386050559258e9b18c38823f2b6c578836113b22b6c08f8af112c644fc2238b910c3e00124b1ca2b164e1aec4b149938caa1b2a4c7c5df0e5d2636301913693172d3c3ef9528930b2a6c7d98d53158d26067da88f492e72b6c54688dd164d06be4438f4b135e3c841b08447035d25b67258f99017a29ac43e896b8b06145a4b1c11f12c522262e1888892d32bcc46a8aea92c72d0c5a48adb0b3a2bc221cc583087213624afcae3142650da4acc659163d252e32e8a7e928b544c54d493b8c862afa49ac0a10b4619641d18b1e922f2afc6168ac686bb0f5c1ae4311862209da466ca6b0e2922a645485e290bf117c00941b3965e1aec46691a920fa349c18a85bf0366109a399c5c31f1118863008abe8b3b41c489f844718722e4479088fb040a03cc310859c8d53321c83c80668b3316642c245138f0a3304433402f911618543539335221a40a401785128abf1aa439942c18c061854583803b05822ca429986a7052a217c814802f0abd22164eb83328d971aac301888514061b2c01786150d0e0f9c64084c5142103e648b80f8925324a41d3891092632214a5f95a90c061a8450186ca90d72214a5f95a90d4221aa495c8ad1942277a494c65515b51e663cc821b2445247643291770cd102d630180b49233181c30282c7004225b42f88bcf0f3102d630b80b5211524560568107048251fc31d49118caa2c12487c4e509ba192c1634909836a13e247fc6430cb22ccc5f38b2291cb190c471cb290e9e2caa46dc3a110b63bdc6068103041923663ee81dd1639235e3c08b8291a70e9c57348d1a23e298a466ce31165d2326830885a9153199c5c7813c914f2be44f48ae32c120d8489f88a6891f124c5bf848e914f1bd443348a38b86004a450c5951a31227e2bd85aa9137138c4b1489997b6182a2e5c5cb100e14a48c748958dee408c285899a91233434009488d82d60002444c5590025220e1d983a7151e418456e48818d9a3f4447d487f9fa2380a43dc87515da224c443913e90eb1b14697459d8b3a219a437cfdd15e921ae5af94a7193d217e0ea833490bb2d0c3b38b169087210c5824665957a199453f485b9576) (ReplayFast.packedGroup 6 0x344a4042df8f1617dc3e38d7503ba214c34c831d002508ce5678ac7157a260455f417b95ea2bb44c08aea822b01b47528701103626f45678ab9157a2ec46e2915d081a103c07440d19d4a1e2c15f8ac8817f199c2fb88c70dd501b61348ea505be1dd405283f902f60bb4036817301a2156428b869d20f202fc17e87d70e46101424640d182e60264752841b0bee156434d869d0b761f5c28b80d100a2285408a858681a31dd41a9823318963754391406d85da1dd452180d100da1a742dd87d705ea0bdc009406d81a201b2131c2632b490346521841b0eea17dc1b785bb01a20d241a995c9023220021b7c5f706de014408a840286df0dbc92f881104be19da176c41b02f61dd423d817305da156428b869d20f202fc3eb87230aae12367aa840685db079c0b980990eea17dc33a86e70f3a1bb43eb869b0b7642e423582ed1896161c28b447b8eea290c23d82f5002601b434e85bb0fae0bde1a488510dc2214a036ca430eea05ec03642f5883605ec3ba85ef00da1a742dd87d701a20bd4176c2f705d901b6036806688f717dc33a86e708070464201441b8836116c4d9441b918e1dd4521841b03de11ea20dc8c70eea290c20d847b8fae213c42885f518b5106e463869d0836153c29e417b8eea322c23d8cb7080605cc2ac817b0d3a1fcc3e3882e88071dd4400840288f71dd464588cf1942004c0b985590a2e1a742dd80bf0fae56721fccacf05be0294752870110362ae423d83f9157651dc21b8abf137a3adc4478473952e11ca1fccea507f22b2223dcab91d4a1dd4366861f09ba29fc29c85c908f6068c55d947728d610dc246830b11f514e655c9013156e111c590913b11f51376335878e88f71dd4645820d0b923e2465b81e9021e11ec50643f9918e1dd41fc88ac85bf09a456782df014a3a944de8ac709ba2afc310864312ea26fc1f88abb246e31e416c84110b76223c90e8ac91122209226ec2df014a3a9426e8ac887e30fc45644509841e2032244c5f7091113763e382611042000428b869d0b76160c41782cb1aea4d3c38a43f18f8e09840bb86071aea156434d81f30b750b7e56782df04d10f06463878d06ae268415f42df814a0f0428480910d9a206c4de8ac715722afc3108abd12ea19c475b850b14b226fc6c5875b075e13241e589cf0812247c4c1840d1fae1794447853905be137442383f08a130f04052856928ee26f45638abb15722afc31084370c862a5c4478671243a273a1f9c8c70f1617dc3e382bf0a1207a41aa83f28ad3231c752878b0bee26f45638ab9157e18843218975137e19c463c82d90b762b2479e82be87e716ec37843c1a08e2b2405288c71d4a1f1c1f98ac715720f0454d9455156e19b422285bb23320d5420286e2888b170c0338a6f0b0618ec08792c902190f0655c87c7118e1e341ab91ef057e1f740f4866d172212f41e08ab687e7231ca9b850906aa16ea1afc75d0eb62a8a161d27d00ee0b0c33942bf8f8e259a052c269014a2b0a0cfc55b1601055e3f9815682bf1f7422240a5959e057c05284d5208e067c1af8aba833f37143da88d715910296561815f0e4a206c05282bf0a822b3a052cea502be02942b485990eea067c5b2848307e5067e6458cb702ee100c04b819e8b331dd43f988ad0f8e096c3d58a1b2bb61c8c5c085988ad3029487e45418d5630dc1f38a0314a6109a052c15f145e3a9415f83570eea198c0528ac8833f322c0bb801302e6145c000819f29fd02961ab87750fe61f1c62580a504b624ac391854119b90afe1488d77074614aa052c7750fe602920afcea502be02e415f802d120e32cc5f687c70b2e250430186ab186e1f742b449419042291493e87898af6145a15fcacf15861e245678ac302be19542418c5905fa101487e856f0d560afa0afc15f04d1241e2bf80791965057e5678ac302be1e2632a8ea50e02206c6e28c5914060bf452982eb158e2aec54b9237086a03a448385951af2185430e81d70f110af624182bc87e7156c596415f82be0fcc5614607904252943d687ab105e14dc1688581083628621f9cea50f1a19541ab866305fa101415fca451591057e0af8ac2857b156c55f42498ab62bb20afcac906ae3a943c6870110361f1c4de8ac7157209246e286631406336c8cc808d0ce210142068089075e03a44a0891f0b2a35e415f86150392219430394cb02be10bc7c483f3057a3562040c0811c8518963558c0907ce2cc215fcab7158e2ae48098447135e3c84696862504a20afa052c7c7014900d6af780349123156441085c311211ae604d87f70d71285e3f988c706ae1e045b18857142e39d2516c6c12061151672e854491af3d5c3f981d10f5628b48fb88d68ad31eac2b486869673115c8bf92e707f638d425984ba966f098c404845905a2443a443cd2508be569a170ce7505c10e1e97383870e92353c97592c302ee29c2006c00d110d245e00689168b3b00342ce40b5801a02d2487c00d121d229e00688a689e70034279481f801a207a325c00d0c95073e00681ce8e1300343844b35801a318a0c0c00d03011c5e006871682d300340b44005801a0012501c00d14051086006842080af003402b4b31801a2e22045c00d01150916006824493fb00344fe4b25801a364a17dc00d05f5196e006865a8f2f00343cb45b7801a16da19ec00d0679)) (q (ReplayFast.packedGroup 6 0x1a4453f8acb1b9230dc743844f089a1ad421a845511ce25c44c7872f009a02ec3688383025101ee042807a812f2cd48d2817f066901ee03880150c7213ac4de942d1f662b0c5638acb1b4252cc1508db3157201ec1768b3880f7115c44381910afa148c04b839280e301c4241807b010a005405c8639158600544de8fb306da2b1c55b8acb1536372461b8e87049a1adc35a844d08aa13244b8902d1ebe027c05d82dd0bbe051e19c82fc813f1ad435b87df0cbe1b3c0b0872f08aa23d41268971017501ee0428ac3002a18e404f917f00f62b1ca598aca813f005431c8071159650e43ef8e871b9210bc7948abe80e302142418071028e0f8c00a86391d4a09e44de8fb306da2b0c5638acb1b9230dc32a8e87157e3d7c397898f0ba22af404f8dc505fa136c7ac872682cb0b7443884f31051051e00a863902770054a424071810a01c206bcb9715e501c600a863915862b1c565807100f652ca038c015159626f48bf82a1157101ae3128af0802b09a4035801501c2236c06b4015802a035c03580e1041a2a6c038951304d101c603580e101ae00540388ea4802b01ac09d801504d104ee1348ac302a201ac06b80e125ca25141d080b915720f4493c92a50ffa09ac80e852502763a9206bc30504d2066c03580e10742035c4a2818d10b5035e56780d7157e2b1c0cd86cd00d603841bb881b022e077455d8ef707623a940a38abd0a161d6c326848b02ca1b0c91b84f883bb045c56780d7157e2b1c4de819b0d9a01ac07083771036077454d875d1d4a188432188ef14b225d41f889bf157219c4264891b03da54ec55e850b20c644bc3e982dd114a3f5c141840d06d252c41f641ed958e066c06b8c0307e62b220b2c64d02c90776463835700d603841ea8ba703e23e245de878d1d49066e13480d7159e2b0c03582bd002906565b78aed289e2bac0b2c48b0511035e13480d700d603841d0816520c225140c6cea507822b220b7d0a11421059646480e081af09a403580151d4a035c4a2878d06ae05945678ac30d22198a0b2c06b0742038475280d7128a00541ab81650f1a05bc029846f2b5a18cc31a810f276105be03580e1002a25141d0835702ca038c31d810f021a025c2be885e82cb097475e40e38a3214747c4819081af3a94035801501c20e848bf8acf158643f432a878d06ae198c22883570f1a041c31d8f271f12173429185c510a61f5c0b580308167336c89382e8814b1fec45d84d1115d01ae182806a812f146473b406d90de2bc2035c06b01661c94036881b014a045c04b8268814b2b3c2da8a23157d025e49d89ca80e3083446381f1078610cc038809907a101c63ba8a4300261d0409d85ef04d61494427901d0fae035c5fc406b9d4a0294059818d03da0774035836f00e101ae75280a5016601b40c681ed03ba1dd4467805300e208e41ed8c57012e05bc3e387d70fa239bc03587dd1062038c15d871f0b1101ae0b28e9d10fa032c0cd806a82df014c11c83db18ae025c11987dd0fe6038c2938ddd0961038e43e816f0196038c0ca8acf1d12071a11cc46b115508ce3ba8c8b1d3a36740b7887d0196038c0cd80730b0a13dc39187ab080d01c675280a5016606340f681dd0eea233c5678233196e0f8411c80710f6a339a11cd1850fba0a9c087839a80e308cc1f0823f021e09ac1cc93db01c601cc03884f704721c8a119cacf04661f7415390051d0908ce3a08c47048214c48098385156d07b675287751916004c2e495dd194208fc3ba866b13f618d20c6c269014a01b40598ea5031a0bd4380881b137a2af430186590c2e0bf40c4906314f206e20eec0970eea322c2fd418d918e1dd46458a4300261724aee95e9197e400474e874109320d3c6508e0f0bea01543eb819713b60f7433589fb031902ce059826881a335d43d540b380da034411980d103ba01b475287010a662b3c5638abb157e1aec75b91a9279a41f421f84410165051e3c585f70cea122415a804f078e173427a962d00ee07b42f540d1959e07740368319014a3a943c585f7057e0774068806d10362aec0a3834906df08fc1f0801e828f180c4de8701028e29fc32e872d0c2a0bf46e28595082203a200fc10f003d051e33381e7020a013c3768637028d0d260828c30828f13d49ae8146857f2b3c0ee806d057e0c664de8ac715762af491b915d176210443a642f78cb223ba16fc74d099216542c7891b1566186a15fc0a51d4a0b7c56441dd959e034403680a51d4a2b1c15f8abf1302077455e42bf937a120c1f180a51d4a0afc55e82f708b60c641a442f79d4a029415f8abd137a120c1f182f7069329fc301915d1b8a2ec418ec72d0e4d0c660f488c70cd60414a4f86ef038e17d40c9868485ef231c0f8824727d60bb620282fc857f0bd417641dd857e029422d8ea509da07a43c588c722ba371420287b5097607741aa8e2b1c7229c411c84f10e450afe176878b057e14cc4638dc50f6a23643a142ed85da0bdc034805085ef02fc333878b0bee231c2b284f50a3a1a14009834f132d0bb605f8667118e0c641ab8ce50d0a07bc1df899681a309a48238acf01a201b40528ea50e02206c4de8ac71572045455f82ed05eb07a446385f717a9045675b91a914b21d948cc40d184d2034408a42ed957a06e417e840d081e2ec407440b394b2143405940d1814a) (ReplayFast.packedGroup 6 0x2afc35d8c370fba03dc564412980ae07c404f80071d4a034c00a89bd15962b3c55f8a9b0ede297c09d8abd0c9a03bc55b923b149610d431089750bfa273c55c82d90f7e40b42dd888f0fba2b24202812881df00545658a5f137a015c00380ef1572051e03d843a827700545658a9b0ede2afc4de800700ae1b3429986210c863adc4ba8a0119b21efc55c88cb01de2ada094c25b0fc63eea077c3c303e231241e8871b24f249f4135869b1022407204fc0d3013e2b3c00a8acb157e29fc52f8651137a001c752827900ae1b34392848302362adc91d8a4b01de022422a893902522af428186690712095c1048aa682530054565923b14be292c21a892111ce03bc299804d025225d4480409f800e3a94069801500ae0d7408d8acb159e2afc55b8abd0c9a141c91d8a4b079625ec04f8a390d79027e00a8acb000e034c752805706ba046c55b8acf157a2afc91d864d0a0e292c1d7891f08aa24dc13c81af1572027c564412792ea273a069c057000e034c0708127128a051c7524127824e001a069c151041a034c5678a7f137a120c0f940d3841a05440ee800700ae233c15789bd159e2adc55e8a7f24761db451c80d31536011c0b2813b036e0b74116c77105f906de3df8337111e0b9c658416594c63452069c015000e015c752820d119e0abc366861f03ba2b3c53f853902a228e455e876d156e48ec4de848304f208b461b8e8502ca06dc217817d01a6203456482fd0c3a16b420a8b371f76101426d8013087229c2116c00700ae1f74564961d04b622243e785ba82cb48ec0e0816482770814264813b186d08360a88007090608341d189bd159e2af451c87470c0637148ae865926e21c9a114c6b31ed9083602b866b022e07740038ea50c3e18cc31a85270a5204144c8830d041a2b3c54d8ab7048a2ae4a56871d11be2b2210cc65915a908361eb877b069608a20eec0071d4a015c24183770a8e05440a38a7f137a2b3c54d81dd03e71d1c51c860322ba0c746e241dd8ede26f453f8ea50e02187c36688cf0cca2af402381dd233e04ec363880d130e1f9ca998243125a40b411141dd87ce30dc86287e51fa610ec47a41478a8e086207ace671ca102167e990c480af021402b8abf1586005431c84830ab502e62ad8ad680af03d405c805701c23d044a2405781ea02e400a8639000e26f45618acb15722a6c3b7814714fe077455e85df008e18a478b80571e8a1adc0bf41dd9d4a1de480085210fba1d14742832705fa10bc202818d23f5051e00a8acb158626f4003917f07462adc55e923b149a197c2ef8629028e05fa0c6c5210ef2343c634863a81eb001c07a80e1024f03ac56440f584f2001c00a863909063a942a389bd15862b2c55b818d0d222934557923b086a250c2fe8ab901ea2af42ef876d0662049c3ee8ac91b6a096a07acac3002a293453f8691159626f407a886506c60d946e289d70f7e22c20c6c015159609e430f8725022e0e8c55e865f0bbe1db45268aaf247610d422a88e712e2012479f417f955e13241b582dc81eb2f7c120838901ca18b2073c4cf147224fa05dc24d045a219c3f080f5071101c60738792800f2b1c038800702a21d540228015285a2b3c564817f031a2afc7d980e12966245c36286c301763a120c6c0e108ae45fc0c6894503ba064444386030c2a136c49e417f808a05445678ab902fe2afc4de8a590f5e52ca0bfc151008a2b3c4de874702fd07b67c48f2883bb41844a5417f8c3e01c4022801502a22b3c5648fb30eaa001c07086cd20c22514a598e850ce210bc2258191101a160c2d6922b0f6a523a0acc66701c618ca093d44d067a20a2079ceef1111001e0a880710d9a120c00a8127137a01141b68ac7159e3ecc7438c37036e03cc4248a39099e05fc55b807f1c7a132422a860f129a070400382dd177e1bf417e856d03064f1a003c07f086a25f44a184c9129a115471e860f1472058419e882905fa17840c18159278e001c2b641c18f7e209c171888e82ff133c51c8e8707c6120c1bb917f11ea29fca4c89fd0cba180c8b487bf0e5a1854067879081e72b1c0a88071008a2b3c743801506da3ecc61b81b7159226f40938ea502fe187c3618d0701762adc03f8e3d045a132422a8a9b0aa219a404f860d01e6219c2da81c0817710bc1f1848306ee02ec47a89fd0f6a07720bfce87186e06dc2178ac91d4a1b340f68a9b031a2adc03f824d02fd06360c685bb0d362fcc0f941ed9d0e2b2461b8abf147206dc4de8ea50d9a120c13c809f14fe07b455b807f101a203c58a944d10c21cb40b241ed84c2221a0eec261291e004c2bd81732a15066e44482cb0b750636000816d11121b5c2e182c28277203c82d412782a200544de8045158e2b3c55c8fb31d0e30dc2258127157e1b0c21d412782a22b1c0388045159e2b2400a836d1f6630dc4de8ab90e8e3a1c224844b085e04ec366861f101a41842d6880f24562c542218a7f10521ed437e86ff291e160c0c887151536039413f865d0bfa29a4093417f888620320b0c7550fbe48ec0b24151802a2b2a05dc3e30606387447a8fc2813f0f5c155407b8d8a112c81840719586027c038807b1bd600544de8151158e2adc53f8acb159e2a6ca598985049a1adc35a886110c621dc3c9409f810a09e4038807b1bd6005424186391f660db45618ac7156e))) (q (q (ReplayFast.packedGroup 6 0x1b3430f86f70e9e23145fd91af162a04944a7818b01e2072ca0f8869030214220e5c74f118a062c3da86f71476187c0e581dd1ae20bf45508aff081e24648f341dd8cce35bc31986351aea147428c94170219072e00390610a6a1bdc13c83bb065e2a1432e81cb15fe13a4911861d042e24bc17e41cb8cce1e542fb8d6f25561fb2092c0470dee1d3c58a91af14762fec46280d30d9a0ddc30f8ae9008a1d344018a9720c2431447d834706b6246454181cb036a25c4433865d024a1e6405b88f8808f001c06986cd0c3e08140238b4f16ae2bcc4ee867104122d4ca0e87471d0e30dc217844b03ba5532104cb4f0ce24184547865d03722d3c0ac915d1902180c045840f081a18542ca95b283bb20341208442808f034c0238af503ba2d7a102c13d24d259cc22f81f385ea1fb20eec20b03ba1e945ad41dd93c2418454881cf02b206e20e7c65d0c0645a43cb80cf0859011e06986f70e9e2fec51d804715fa06bc3db8b6902b241843018a990f2e219c1b4842c836f001c5dd88c70772268404741af8dee1d3ca9f818a811f1ed40788d7510a9011e3a78bfb0dee034c3668535118a023c0d6894f20c2062c0ac96590b463a540b88cad008e13a47a391890ebe086c0c6c84b12f905c6177800682b3001c07883b9118e05c43479536811f001c3a788c517f61bdc1dc80d320c2023c4a7815900a6062c3da80f102e2107c6569223042e0aec15b835114e631820c5c74f0dee28ec4479259081e138c16390df0c9505c600388c707721ed407881538d1e1112047c0070dee0ee49c288c717760d5c57b89a1011e35d49708aea81a7054c9348bfb01a655d49eb9531000e1bdc0dc87c10f86187c8d78b15019202cc4a78b051086245420581ce819306e45788ae901921ffc47b40d3800e054c9348bfb0906034c5a78b5716862bcc6e286550ade0a8414c87b50d562d4c0b28d750fee1302069c15324d22fec30f80d316be2bf441d8ab519461bdca9f8cdb06fe2464486879710ce185c30a8369110a0352069c48302a649a45fd81510416034c9d48b451036371432a8cdb14a6292436587b501e2162c7e1816481a7082c46286f701a602cc4a787dd168e3d4c0b287b51cea496486f817d09c6192c1634165800e0ee429b8a210f561eb42c082131f120e5a0a9c279026e55d49eb874f03724f5c3db957517f654c43e1832f15d202cc582413788be054c09e967306ae038c0a19673027a1d2c6e282990f6a18ec087813682a7117c5fd815316be18e457e8b5710360d5c66d81b905321ed4389899902ca001c48a86330c7611bc0878795026f35d409b41658dee14040718731034e2c8c41f87ee82a72fec241815102a6037c9d48dc519b6449c0468671054213243898b5282a7001c241815117f60eec40d8153169e2d0c3388dc50caa336c893808d05fa0a643da86cb0992101420682dd0b2a09b430e81c9019a319c1ba8f890b0251220a9c0071036120c0a88bfb0776082c0a98b451b8a19545248cdb0f6a03c43658a530b163a143ee8537044a1b547c44153800e082c1ab845f01a6253c05987dd168e24540a986330c7611bc08780130bda057e2c085ce82a7001c37b83bb0a02038c39a8053162e0904ab34151a70a2bd45788af30192206c8d78dc5011a0bf402f8a030869050e4198b5e8277022c4a78c8115ba4ed41b08447135e00143c2821e8253082c0598aa928aa2b6a08dc94f168a1aac09640e1964233a2069d3491d0a0904217839680fb2d5c5a1839d092901ae57e862b00d501169c28af5138a2bf4579881b065d00f658489c9160e2ba45888b050e9e005610580b2800f09a40228015000e2b2c01e80e11dee216c03e88b9157a2afc3b6813b1d4900f60a98acf002a2b2c0038abb137a00f455f86210c862a2c54b8b0b139d00f60228015000e054c7528acb007a1db455e876f15362b3c980815f200100f601e8abf002a2b2c0a98acf000e2aec58589bd0c422a5c3218a8b139d00f60038abb002a2b2c01e8a9b0676054c5678b0b137a187c0698825152e406c52a90c50926298c09440d3802a001c01e8a9b0236011455d8acb0676034c55e866d028629fc1f08fcb04ed046e0a98acf002a2b2c0038abb141251aca3b889d1e5500f600a8acb02a62b3c0038abb16163a944de811b157e2c3c52f84c90276209401e413b802a001c5658153159e297c55d89bd008a3fbc3ee8e85038228e4401411b808a005400381531d4a1dec5658acf15762c2c4de861f023620947428a972036295486287dd2c3a1a8c6ce92c3034604a60bf80e71019046e0a98acf008a001c7f7811b0fba51aa08dcfef16fa380445540d3808a06347524045808a034a077c32b0619034e1348acf01a62b3c1bb8015000e26f41b68ac715762b2c7d98b8d1d0e10fc51c8a9710060d1c4078b15088624dc12a40d3800e005456388251f55027e34d86d6810b10647394057870e0b440b8400784d2001c042859100ad0216567808501c2034c00a8483137a2b2c55f809f128a28e40778dc522ba1d1c14e409f800e046c752408b889628b2042cacf0252027c0038ea501a6005402b86cd137a2b2c55f8a7f153619443b78085157a1de44ba8a01205a062c04540858ca206dc023822d14be011c51c808505ba08142648e8514ee0c42042c6c5010904a60698129159e) (ReplayFast.packedGroup 6 0x98205cc0b915cd0986125826116ae2b9c2a48ffe84c31abc05cc0b915b5097600380451eae096e436829884af045414c8255800e1dfc1dc87f11eaa0464178851b007e0662129c0070efe0ee43f885212602001c64584de84972ccc5938b2915ae224c1059127118a336c2238b2105ba2954264424595322a345408c7f151106a657e8a83289e2b445768c371a4638243ee85010352188a022c00710da0112121c9590459072e64d80a111dd01160e5804515c9083e5a98b1f12b23782022c20f008a2ddc14c423f800e0eec089420f800e21b4107423994262cbc57188dd1529083e10781cb008a0ffc06bc0d7027a2fec29593a90372336c93682eb0c0645a430a8595058e0d1c4bb87510a260d9c1d283e9098a5462107c00710da083a11bc6d90d5a23f2116c9e911dd083e1078117039601141ff926901ae2b9410f82331aee06e49d4822d049608e2116c233102a08dc502421f800e00e475581b9061203c2107c0070396083c003886d0396087cb1b8117008a0ffc11680d71aee06e411982398472016602c8b4884732fec02283ff24da336c206860311de418c6f18615121e351c2ef82dd15ba218c07a855e846708cc58c42378c8e0ae2119d323163d08b62318eab261a004c0dc919501e1087e00381cb01fa083e4368ae4839704540e5420d97b223ba104caf30bb62b720e5c045038300dc14c41af991a291a0d2c65d1521063630f86cd054e294452a87dd0fd614dc3d687ab101a15ec2c081a300264a1416285bb111a01da022c00710da01120c5c00703e20f3c335814c83030264533803282a32b6c4e0849480e7001c46383b900e607bc34e8c750a9e3e22096c35f16361dcc556406993821d1c57140059036022c30f811700d2001456a89c105ed0016223800517210456436800680e31f7c0e0404580e254c403893d700e255d403880450dee1d3c5fd8a3b235e04b44a780b3022a04ee03d8cdb05d104b65768ae926ea2a5c587864318f104565808b27081610dc107888080df219c3cb874f0dee25841b489bf1dfa19c444d806e80e3001c0228071025a2d3c5ab8af31652277456e896306c2111c9f38e8715562d4c1ab88c70d5e2a3c01c957b253e045409cc69b0bea1242096c071008a04b45af8b3315fa2b9c37b8361154d04b60388045025a04e457a8adf0c922caa09cc12d00e2011437b874f17f628ec8d7894f027104b60388483008a04b44f08af515be2cac43a8361088e156c2ce8b210f9904b60388483008a1bdc3a78bfb147646bc58a812d0d9a04e4093807b19b623ca09ccaed15a203849ba887512ea31e2096c74f235e1bdc51d8bfb008a05440598046824f054c56b411ba6de04b2038c007090601140388b4f16ae2bcc59489dd0ab6045432186011686296466d867100f6273c21d82d9081a2d4c2dd888f16a22eec3da811b136e01da08dc8c70b7615ec3d585ab1aea1b9427d81e92a5a184a038c0070772120c02281ad00e227845af8b2b1d6e156c3218601168a29f41058cdb00f6162c4e7843b23520c0c5ad8b59118e2eec34786eb0de212444db81e90a9a004a038c1ad008a1bdc3a78bfb147601c459985490f2e219c66d864306d207ea038c74f0dee28ec5fd81ad008a14d48d78071138602849bc8cdb139d01c6003874f0dee28ec8d780b3008e23144a7818b01e20ee40db88c7069e1a3c66d86f70e9e28ec17481a31145011e59382910aa6049a022c07127ae011c0388531008a2d7c57e8b1115ce1bdc3a7840b06c2457454b8a7514760fac1f681a5185101160238071008a55cc0238071008a187c3a78bfb041604ec05981531ae22b4a022c53115ea27145748ad10e9e0114651824d180a2a5c09c82e9036a14fa038c0470c3e01c4366811b169e2d5c57989dd15ba04ec0a9c44706c2054c61c411b80e21b34023818d16be27c457e8ae70dee1d3c0d7836101e21edc3e08b6914ea219c301811b02e20abc59180a91532014c911808f03022ad20c6c0710d9a011c30f818d13c22bd410481cb0416073c3a388ee8413001ca69865d00722a420e5caf515be111c1b0812d02a72c8452a8152831b01c402386f70e9e14d44628b1503960634453844728410636366874f17f623144a7818b01e21ed48d785350c3e046c0b882af00a60824047817912ce068c0c6844711f506363a786f715aa13a49118a9d04361d7c0c689ea811f001c46380f1079a0d5c5b0868f1e7a023a104ca81046e09444d741cb8dee1d3c51d8bfb00e2120c023938515a229d407081dd039606e20eec4c322b9072e00380f10f6a1d3c37b86cd02362bac274922302e22a0c0298181153e479c1ab8b610e220c1a0c0c21b0ebe1a344f54171800e231c0f883cf0cd61a3c377411b800e03c446386670bee0bd4a9b86f3011e12bc34740e1800e1a0c32e8039150501c60038483008e26ac0708b4f16ae2d0c57989dd15ba19c452682a1011a0d844d78f2105fa1f1437a807081c3011c0708b5f0c7227c457e8ae70dee1d3c40d8cdb14920d8451d8063058e094c433899f0aba17c2070c04702362bd45a28adf0416336c5268a4914a60d84070411b808e187c37b874f072246bc51d8b1502a2046c0598adb14560d840a9ca651019049600381710772054a069d06103ba275434e8e74808f011c9eb80472a62011caba804701a6)) (q (ReplayFast.packedGroup 6 0x1c341b089d0824f049c03d82bd05930b145714261802e326c0488afd15f22bac7e38ad115da2bcc4b48a9f10f628e44ba87630685092e00383ff013a120c00680450472047c36680170122092c34d869d03721b247e380cd05ce4494093424b87fe0274241800d008a08e408f86cd002e326c0d68245024e1aa403d8ae3160610ea08fc0171936024431c83d90172092c1308c7f023d0036251800c82a7031c364400d808a187c1ff809d047206b400686cd02fa054c12241a18f4a2d5a006c007002e06e431c89ab0342016408b800d224e2abc62c843a834318e4237872902fb06e4b0a8ae282cf0e3c0b385fb0cd607c400086d710120c1416d4167800e0ffc27585ff113e4a7c09f8bcb03d603741a581a102ce004a09fc007253e01dc3648351272e036204ec09d002e04fc16c87b5111e206c02282e30d9a0b240488c9b1cea05f42a1869d07fe06b435494c482fb05f40d68007080a08d4205840d15fe2c1c55084e90ca62fbc7b88063019a085c4c1837513d60ef454242d98592011409f80170fe61eac3d6907905de001c02287f30a6e0b2400b87ab20f215ec3d6838f013a344433781ad060a00fc06580cd01b24f5c6b8834513de2bfa164c09d10360b241ff80450e4a06b48cc8d710a860b1458842c9808a027409f8017046a0b8c83081ad059e0b243da8e75245e05f457f8b07150a2a8432982d911a90b26022809d027e005c1719061059e06b43f983ff071e1eac3d685370af60c1400085bb27ae46640dc8d7105921f042078aff154202c47bc91e70c0a0082182c537060a01dca1382c90faa004a182c53702ce505c0b542e387fe09a626a8317037107e60038837015a09ac52380d927b504fe04e80450fe60ffc00b8a570f0211e409f87a304d1071e3f987810f4504fe3c087f30e7e3a746508d9d258621f43ea8635038e032c000813f0dbe07e204ec4a3013a005c02282e30fe61eac3d6823920f20bbe530874885cf02a4a3342e3802e011425182e18fe6193a04ec017008a0a54251809c85b32fbc7b886f914610276022812b046a1fcc40d83ff0e4a1eac3d685370af64f4c53087490a0206b415b82cf013a0b145918ab50152405454c42c586c2111c5908a650f990ade003929f079e0dd406c80dd12c9027656a8a9d15ba02745404295894608e600383b903ea0e3c41e412b8fe61e046508d9d1eaa3a74961887d0faa032c28b84a505c1005e003886d002d02961d1896c802f029400b8ae481f704ac0034017822a001c02280a5002e03ec01c83ff056e08e45c28298847306e414a8238856f148415b8299100a29ec161c1b914c2317a15bc787265a0a6214ac0590f6e2a3c594829515b903ee0d581b8802f128c00b409b800e0ee42e1883c802f001c4368017053101a63cb83690e31005e003809b014a120c022872501f6005c16793b705121b3403481b310da011416780a5276e0adc3a3824480d3001c05280450a4221b41228045057e321c03442bf9f8e3712144c639092a2bc43a38b48848b2d5c3d28b68817b01a43a38c651e41005e003886d0136011416780a5276e03ec29980bd0cf6091436688cf056e0a245998b5716d2152454c8ae70f6e3bf466c87590e5a23441b082dd01ea005a144c12700f60a2415eca5f08750a2654a86af15c5091602282cf014a4edc31c83d9051214846438adb15c6280c529843a817b0294022809b01f6120c4b680bd04890ade052853315fa2be47e38ad115da2bcc9ba8eb712ea1d8446540bd800e1b34022896d059e02f40d682b70d3a1a6c36480cd0c2e34240938548856f001c0008067018e059c2bd86c8848b011416793b707b2098412242898c72257c0dc8fc70f6e258a07dc007008a026c24182cf276e07d443680a5008a1c9412d88cf01f606ce0d98b6884b718e40dc849500b107d600383b9071e3e240cc954d290e1a2441a826b002625ac01f409b800e011401c83cf1d5620f404d81a9822a0a6204dc09b008a045c0528f85054649ec64d838f039603ee0dc8fc70f6e1d1c5ab40a5800e01143bf81a90bee096c14480370ff622ec25680a501f6233c50588570b72274c0fa82f908ee06fc65d86128513128c14442ab90da0a32144c0450352096c1448a15207d0a2612d82ab0f6a0a24a6342a7800e17dc33a886d07a6013cb1a85670b4e1f62144c00705561ed412d82890a6206a440d80450e4a3d5c0858e750186223c153854309c20c4c43d87cc8557001c12d886d05560a32150c0070bee1dfc33a83d3009e0ad499b82870a360a8406c8a28855706a42fb80450efe312c1a987f30f5a29cc84842a194864aa40094289800e21b412d804503520a24146c0f1298d0a2614187f303721ed424f4283800e09941dd87f484b7001c43680450352096c14c427f8efe290c74b8e1f21920d3c1aa80770026169c4fc4277918e07a4309425d800e33942b094ea84b7231c3f984a3141506a600381a904af00dc12d41a9800e01143bf81a904ba095c436826983721ed4134853109aa011481f87f304ee2144085832d14a23ba4146427784d21354022827f04ee2c4213fc04514a20a3413bc317245d09a657e944f14a109760d484d5008a06e43da903f0efe1fcc52b907310a23ae41ac4257835201147ab903e8353001c022877f0906095c01c89ab276e09740d4824510da) (q (ReplayFast.packedGroup 6 0x94443c4075800e2dbc01c9673022e01d45a28b4315b628ac5938b171312145452585c10a75020e002808315060eb45684075800e046c0468b6f0906001408b80392ce62fec0348cdb0ce2449c21a857712a609b41db857906c2111c6964069800a513c576819515d643141bd8e0a802b0074241801500d2045403a40818e1212541da89b880eb2dbc9348bfb00ea205c72184950da62d7c5998b570b261bdc040407596862bc4850826080d3001c00a801d10da01a45af89f1169a2ccc5ab86f703ee0202034c007003a0ddc00a886d06ae09e45b7848300d22d145a18af113b22c9c37b874f0c121aec43390c514b21e5c1b4844b0892278a034c663092a1d2c5fd4015803a01d400a811515fa2d7c55a8cdb16ae1bdc651854926ce01a44334015800e21b403a801d090600149348bfb01a2092c1248289076a2ab400a8aaa8277082c17440d1800a0e8414c813b0af61f2475580d0827704ec2c18581000e3e2439e81992016407209dc1a100cd01d6003801d10da01d45a28b43169a2bc44ec8b270e9e082c09d4075800e21b41bb801d000a01d45af8b5715fa2ccc37b874f19b628ec0af8a990a924d9c3cb83332249057e00389f104f2120c08b80fd076e2c8c4aa8cfd05b901d6003886d003a00141d08133053201d40ec815e80eb15ec03a87c90226484a0ecc5830b02001c22f8113177206620afc15f03431a940c9851682bf001c3998033106a301a099c00704f20ddc5b78483000a045c07e83b72ce6254c4aa8957124e2fec124912719b607647f2826d086a0b74338820b169d007624180050342057c0998ee3022e230411287090039089655483ab15b5007608a80070266057c0028ee3007204b40d68bfb003a2d145a1812916990076003813302be00147718039025a06845fd8117035a120c66d805b08420a640b187dd0039058e9da81631d0900760b58225003a14b431d81051b6a505a112c22502c904ce003815f034206b440d800510da020c08b8039026659cc154cbfb11dd020e439808315b60eb4546408399b6449c14483ad15be27040418adc8513449c66d8a91136a2a3c041c08d010504ce003886d04f2057c0d6861f022e00e4b398bfb02662d145a182ff169a2c5c56d8a2b0dee2c544628cdb055a08044a88447036a09441c64133800e21b414c8007035a06840af811710da00e4b398cdb0266016e5fd8b5f16ae2b9c05486f7147629d430e953f00b504ce003886d02be00e4b3981a117f6045c0d6848308421ad414481330fba4ed43c18e848267001c00e816b02ca14b42bd86330c764a7c09993ce8513089428b80671f8a064c73a9212844b160c537846482cb145c0b2806682d7160428b85c302cb064c76b41638d6a1e0a0afc007034206b4241881b000a057c0b2886d24d22fec112926917f601f41258163092a0ed455a4165800e057c0d68005074221b4003816b05321fdc2c081650b86145c0c98e7484972aa41da8a8c82d73e240d9954d063e402c1938a21146a0a620afc007034206b4241881b10da057cb398bfb02d6092c03e90a104c212544d14261968a28445a6424b97f6089608b88ee82d7001c436800502be117c0d983570742032c23786330c6a148c112810d072a089c15940cb800e117c0d980ad020e114431d85230b9a0364065816b0d9201d4539829904670aa436b415f800e117c0d9886d06ae1e540af80e2839f082c0e7415f853223840af41b3800e569c0cc415f8bda1fdc429410f95222a643508a8e81c7001c071886d08be18ec08780130bda0a643fb815e834311d44d5800682c726d4548894f1531050600383bb04ca30f445c92eb00a60ac408641278c02273a08fcbd9051103d617e8cef0c390016003886d0009038613c80458bc603c45a88b1d0ca6047a00bc00707720e6c603863b08c23df2006caff0ece2c1a005c007118e0f3c49981f1069e0d542a784b9002607140a2849101ba5472002c00500160112002c00515ca001401b800d002e02f4a1f800d000a005c05e881b27ae35c410589c915fe073c17b40bd8d062bac6f08af2805f2fc40a04005817a005c0028045001a1c94048860307b203845c282330372479c02c802f16a5038664d809103661d1c04e40bd802e001402280e104f603d405e880505861d0205ec045000a005c070827b01ea02f46f440f5800e0ee43f88ea7180e1a2408688071d3903860228017000a178c00680eb07b202f44028b85046635dc0dc817d05fa01641b08cdb01ee2ec41758cab11161ab46f185df01ea56ca05ec00d01c202f40d040e1808a1c945b482c915f10016002804508a6206c00680170e4a0244301809d14462c4c68e8b28813b02a468c8b32800b128c002406b800e39d43f987811942322c6ce8e9d0026036c0b14005801a120c40d804508a6005c035809d0c0603845f2860310361c9400282c5059e2b5468e8adc81c303845758d1d15e5027600b8d770372266c3e087c30c062b8447781cf03b901ae003804508a61fcc40d8483001a0ddc1dc806b118e2eec844940b0f561eb416a839f1afa505a035c0171aee06e4035919905d6180c57088ef022e073c03e400d813a2b94251800c823f13a437d400d801a120c1ff809d002e178c02287250472024464d811f0d9a092c130812716d22d5c0548b3315ce336451c87b719b6) (ReplayFast.packedGroup 6 0x4543744061800e21b400a803d25ca2dbc241800500c2092c040806f852a0a62030c015007a2dbc40d80050742045c2348c9b11de018486292e508d201542d8883d0ffa01bc6be8165053101be00389951d5620f4037814b203a3e5c2be851680df001c06c93a50a4a15f42b886a5144901860038005074220f4217954d180e09ac80e85250b5a15f426c959709fe08e42c68af70eca331201ec015000a0e8401e806108de01bc96c863280df001c344954d180e38a4135810c80c3094c00a403d9be6001a00ac007000a005401e8531016601844368005019204041d38ad115be270456b8add2b821bdc037410195d22c245838ad30dee0d8438b40c9814e0e9c0904061800e21b400280c902de4a5440d8101074e2b4456f89c111de48bc03087b503190406003800501922de4127816f0cd609e44e48b09160e1d3c08782b50f2a040431a416f849e2de406985d9074e0862069c007056a1e5412c40c98c3e0454002892901920e9c8c040c9800a4a5457489c916122c1c5828ad3218a280c35a82ac8167234c588403d802a001401e80b30e420c6c83092770192001c436800502de3264069416f955a0ec458440d3800a296406983b1161e48dc54f8aab099248bc4ba871281a729645748b07041619c403d88c512ea24fa064c64324ed02ce0038015000a034c0d380b3019206843a7886d02dd0686003886d193616d400281a107662ba45838b01041601ec0d641a1993616d45418a89150a2a3c10581a0835b25d417441a7800e034c13c803d002a206c08b81d3022a59cc0d6808f034d06b60488c9b15ea2d7c5a78b1b16562c24a30840b1b2a082c3298601160625d443f8ce90f2e07ec187836907d5069e04886cd035a2ccc5ab8b230a92142c89786f719962f840d38908835b024464d810f246e06b45948b19160607da0d6d23701221bdc4628b15035a10dc205904f03b207dc4408a9709d206c410083ec83ef1b3443f853a83b33a2c64d8091162606864ba887f05d1043e0ec8afe81a7001c4368005002a00f483080b30342001400a803d20c20324059881b01a607dc5fd810f11dd07de00281c30766552454141c38cba2a12069c00520c202cc30f82790d9a070c5fd80d30d0207641d98883246e2a0c37b84e90ca6413c21b840b152e1b74100880d03620fb20eccae9160e1bdc5e786530416336c36e82e912a2162c00481ff218a06c43dc41c3a0c20abc069c0d30ad506863a7816f951e0ecc583410f87662ba40b78b06819310c458840b395220ecc58440759542355c55440658ab62c1201ec007002a00f45b78074807b001c032801510da00140599673209200f41d9810f151902ce5fd9575037254c49eb94d90f861f04640851501660322032c007002a147c032807580ea21b4b47957480eb001c00a95752a6214bc0dc8c9b0dee1f0c3e08515162a03240598b270aa601ba032c015000a019408a803d076635c45414065800e00548248325106e041c23e863b038629bc28b401d9aea39d442a4015800a01d400a815f003a019440d811524d216d45fd88ef076a2ab4555816f153d005600e8065022e00540c0c81b011d0056a9d8014803b001c03a8065002a231c00283a1003a3b8c460803903e201540bdc00b1bfa12f494f842f0b4217d4378400b800e0d542dd800b2196124200ec00500ea0e8400a808302be019408a8159003905e655583b5151d0566003808300e6231c1a783550b7601dc30982770952004c2b980330302031c4f24083800e2eec46381f10de21a6c2dd929f06aa24ca03ac00700ca0054002886d00ea020c0ac887303424f0c0bc8db5023905e63a7817b17f605ba0acc007010601d4032881b022e00e4047c09113bd020e003807510da0d5c00a88c7000a0e840ac8873011e05e42fb87950105068654883ad15bd0656003929f139a53ac9ea8329067d05e6003801510da0564047800500ea0d5c46383a12ce6014c5b0888f080a53ac17281e927aa120452383290566128410b8dd70e1e2d42047c7b5023a014c0474159800e01d40328015000a0e8401c821d02724a7a03ac00710da00541ab81b700ea0564054879e82b3005403a8357000a0e8446389a1140e3392041c88f080a020a032c007002a231c00283a100ca056477188c1007219ac0f88055029b05340828247069e12fc25e929f085e16848464159800e019400a88c7000a0e845dd906102be056408a80bf02f237143da80ff036e213c1a787f7036502fe003906100a2199c17a92dd175602fc31b85a5253e1a1411d955a82bf2ad41da8a9882b304540ac8dc48107215c48284b680cb001c00a881b000a0e84436808302be04b4439860300ca4bdc05e8615005223bc1d690a115be284456e4065918e339408e87dd1d0a10bc032953682bf001c041886d002a00141d0812d02be014c0478dc510e5057e003812d118e30c417a9537023a48f492585ba825b001c273821c8107001c4368357002a231c00283a1036e2684102845f0fda020c5af8b570152476a068c007118e1a3c2e14083802a01d6003886d06ae00760db8dc4802b206c00e801501060454003800511823b8c01c812d02361a2c03a8bfb075604a456e4083800e005400e881b04f221b404180392ce601d45918bfb16be2bf45738b3316ae142c66d83610dee1cd44338a3b19fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2da44ba87b720c60432022c0911936178c0228cd920e21d1c51c8cdb06b60b744ab83b7088e30e440f88fb16262ca40d884e90f6e1bec5e140458bc62c7c5a984e90ca6082c66d8220804f001c4368015048a001c00a80fd0bc6009c01e8279013a0f64058802f0e8e01a45608cdb008902c600380fd002a02741ec8117004e00f44f488ef19b601a40708ac0813b001c00a8027126a03f4049c65901131e9458c4069800e03f404f81028093001c013886d00920b3c3828069013a001c02480050742009c00a803d059e1c14436806902264b1c23092e920ae02c464d83d901ca024c044874701720a62044cc9b0bc62c7c5a99379165e082c329879719b6140c4ae4069800e4b1c21792e901d601a403dcfc316c901260038027012616b4963842f04ca21b41bb803d04f2120c002811701fa41841db895312aa255c4768049002a178c0488c9b07b201ec5998b5716462da44ba865319b20b7203dc5e301223a143ee87490a020224838843500f62c4c7d48b288113178c58f8fa916a5009e08a8007011200f43668279002a00149c2942100d603f404c8659004e032e09e8bfb19b6043c06595cc821f04f45ad8b4f147213a43db810d8df6223a065c0cb172230e42238cdb0ce2507447d86f7118a06d42558950813332b45914089800e21b401e8279002a00149c280891d2a197404c89c3004f180409e897502022d7c5ab8b69184a1bdc77e8a3b0f2e009a080c13d17f62c0c03d843b16b604ec5a9409988be06cc04c87ed2b9e04f45fd8cad019602e457740cb8c061d1c8f38b528173001c2e185810d3a1a6c0a985168113001c1bb82790906045c07e9061076e270c4ab8c99011202ce5af8b57164622545b44089960601ec044843b0ce22d6a01ec00710da120c065803d002a18e41ec80b9016630e201ec0cb002a001401e8095a7861e94426405d8e120eb40a8403d800e0054080803d019626ac31c8483023e0a6408180950af61eac3ee805c8207001c94f84ff0082175c0b3813f033a064c9e780308203001c065803d002a120c4d5811f014a0a62065c007007a005431c886d258e4ba421790c51d0a1f7403480b394261e949b14069a5b24c5a01ec007002a001401e806910da01aea1083ad1d2901a6003886d002a18e424180df026e00fe2ad89c2807b001c00a86390906045c07e803d007e02e4562811b088e01a201fc00710da001c30f803d002a03f4b1b81170c724e1406f9421088e431435a86b717f64ea474282ad283900f6003886d007a005431c813301bd00f6003801501fa120c6bb811f10da032a00ac00710da001401f803d002a01ac0598b79049e020494a8181038e0a32059c007000a2de4127830105550206003878101860a8473a82a680d7001401e803f016614c400a84d50eae001c040800516f2093c436800507423f0c00387811d3a367406c806b2732396473d837480d71e040808857109e0d4c03587d8820358ac2fc4081800a093c1d1867914a100fe003803f007a00140408ee3007204040f888c700aa230408b83a1030205ea080c081007a0014345803f0906036e11288c101720eac8c54081800e00fc01e8015000a0e843c083570102231c05180db00a62d8442b8859148606542d481e9090e423206dc115143e10a412e40a3800e231c1ab878101fa087494f85f528761242040c015022a001401e8081014621cc14c8dc50f6a0b82051c015022a020400283a1007a00fc2d88299000e0d5c3c082e11cea03740f58d8f029245243084081800e005408a803f007a00141d080390aea0a643f987810102028c28d8f548147001c1ab878105364a7c0328ed52122152c14b885306ea036c73a4081800e0d5c3c0829b253e04547c582632c6a0a1c539801300ee078460080810a361eb427e88410acd02062b288410ba501be2f38006807f001c01e8005074200fc77188c10072015403788c703e219ac0a6406f800e21b40038005007a00fc1128ee30072015400a83a1022e230434584830e4a206c4d5842101021adc35a8c590532058c3f9816b02ca109c2c1857b0606004c0f28105028a03741b98e75056e1eb201fc007002a00141d08781022a0d5c01f806f118e233c0298b610576215c42c87f3148643246f88f3c80df001401f8015074201943c0806f00a6098c2378c8b002618b432b887c80df001401e803f002a21cc00385210c5a046403781c5037a46ec633406f948625e201fc015000a0e84096803e80cb001c12f83ee807f001c08a835701fa1e041fb81b8807b001c4368007000a00f41d08015007e365c0328721022e0c6c037805503020a343f9816b0efa028c0f3810303be0e6c5fc8e7504d614dc06c406f800e0e843bf867502320bc43f8877d03ce040c217814901b2146c7e1873e80cb00fc002803d074200546cb9277063601d41d88064807f00f400a8005074200fc39080619e4e33ac0838c0f03f100fe0038283258e30f40a08ceb078900f6003886d002a00141d0803d002e4b9401f815f08d223fc04e403f802a00141d0803d002e4b94030873700a205e401f8c9b00de06040e780bc807f001c12a827f013211840cc8c75007e13bc28d89a880c3005400283a1007a005c08b84690302020a00bc0070d2a1ff42948d11002e167c086857118e900f600a8005007a4b94030815f08d2) (ReplayFast.packedGroup 6 0x277a022c045000a0a64050c007234e20842dd8033806622242bd89e680b7020406988e4808b006408b8045012635dc04d80a916ae2c445a68b230ece2d9451f810b0826016a04dc299012b00140448071800e20840384089800a2084176840125f60ff4217847f1d0a145c0e287dd0111024e02082988117001c1138a6c808300144108d0d008101a60038005104201c4002882100d2100497d83fd08fe145c0e287a90113160c3d3806f105d011614c8007000a2084022807185a629748ef87c90cf9011600380051042006402283d305da4bec1fe847f037e145c0e2858304dd01b61978b44808b1a7c0224041800a20840208069800e00148ef800510421e22022c2ed05320014410804187fa11ac01cca4100250066003886d000a01140208039000e0f3c20b83ff1816117489593d309660dd425a80dd03ca006201cc007008a01040028483022e01b45f4803900d2090c049809480d3001c020800500da2fa4022867b09060f8c038802f00d22d5c5a98a3905fa06e414c87b50e4e056c0c480ab131501a60038045008219ec002806d17d200e4038802f00d20222017c02f13d101a62418068804313a412686f71f9e37e453a8505004102263d28b1e80e3001c0028041008a2fa401c827b00aa07c41e7863d012219640a78273013222dc5ed808b098d01b600380450082001424181170c7213ac038803913560a64044809d00da026a04ec00507c627745a18b531b8a177c17e8a39030e1b6204dc0070906001404d84a302b5026e33d8bfb00d102260448b1e80e3001c1e7841708ae12dc259952a8083001c00280fd008a105c241811700820ffc22e806d117e0a4a036c00507c635dc0dc82430f4a1ef43df89dd03b90106003804501fa120c08b806d0082090c04a865900e22c7204ac603000a0f8c3d2861516ae277458c84e503ba1efc6e24071800e001407e80450c7a024432c8099166e2f6c2fd40418532001c07e8045000a01b404a86cd0bc609e424181170082107c04c8bfb0136270c30080b314fa25d44df9063021e142c89780e51a4a508403f84f900e2058204dc007079e105c335867f04620d4450e812f05750256003800503e203f402283cf0c7a024432c80990c6601045ed85270bf605dc19184c7059a4442036c007008a03f400284831aee0a64036804117b2096a036c007000a120c07e80450bc635dc31c82790132037c01f8bfb1b8a15bc501917f05fa508402f87b7131e3a1c5a7405f94a600141f18b5b00be01fc21a4041800e105c020815a80d30bf40dc82eb000a0f8c3e084e901e901260038603000a105c89b810a808b012408b806900aa01140038005082e35dc04881f1118e062c9f58105048d01a6003800500920f3c20b803908ae47cc2348299010a38e473a89e51a6e04c2024c007000a0f3c20b811701fa0874024405d800e0d5c20b8c0b08ba22f4a2240499aee011640d8299041a00f60038005082e2912002c00710da001200acc9911dd0016002801515c9009e0b780c8802b001400a803705190016003886d000a009c01e8179002a0704022403d800e21b40138015000a017413a8049007a1e94b10405d802a045c2418049043e01a2024c015004e001401b80ff0371009e003886d000a012401393c3002a1e940e0884c8093001c436800701fa012408b8483002a01742c88069802a0ffc6bb83d9048606e43d287bd0f7e01644ee8b190bbe356c66d823680bb001c07e8049004e005402e8b7715dd017600a83ff041e02f46bb81b90f4a1ef43df8059169e2b744ee8b19041205542fe86fd11161cea024c00704ae0052013c00710da009c00a8cd71f7e0ffc13a80d6804f001c00a800518a6335c1bb827909060ffc08b80fd020e0edc4aa88c304ea2dbc64d806d045a06e466c82fd0f7a103c16e4015800e21b4013801515c9009e003886d004d00f657183ab1561009e0138015000a00f40bc80458f4a2a541da8ab0807b001c01e86cd002a009c2418005022e017434588c1007201240228091075627045718ad515ae141c0a34049800e0054013805d007209ec02a80050742012401e81f10cd61dac0c5814f098e0414034808b800e004caf495f70e720dc425a406984f614a439f82a30531017600a8245009200141d0883d0b5a00f48308117002a022c64d805d057e01a4477405d80ba0122045c03d20c200540508643064101a6045843a8093001c01e86cd004e005400293850092270c8308cf11182508465683ab0195012633d8c990c02190c0248b5f156a2d5c5b48cdb112a309437b8ca30f6e0a145f088d11055012666d8100807b00540138483000a18e40248ee30a5600f408f805d853236d411c4049800a0124241801507b2009c5b780db007e047c14c82392ad6026a01fc639007e037a024c007022e00541ec84eb0c72009c24180050742012413d8d7700d2089402e8299084231640b187dd012a4ea43a08a6104661eb494f87db05f20a945278196812b18e433d8129283901a600a8049004e09ec31c867b000a0e84793842f1d0a1f7403492d90e7d01a600380150c7200141d08f27085e3a149d48915283901260038381007100f6adf83b5053d009e00a80050092009c08a8094804f001c01e86cd04f2120c08b80fd022a009c0488015000a178c1ec804516662d5c2a48b230152)) (q (ReplayFast.packedGroup 6 0x4f400c802f283e036c133841301cd013e0568021010e3b0c3da80250cd60014027810e810f0084301811704861edc3de87bf13ba08bc01d82fc809f023c0278087116a202c7268c1303765292087c0212b6e02b401080d52842001476187b5027a009400c8117283e10f454b82fd05d600bc1338e850fba22d4087824301cf48ec073410f8cd6021a06ad061004902b6002801900420094018c1b900470ffc3da8ec30cfe0b2c06b8022804b04540dc802100b20084018802516de02b400c8117045a1e941608adc804b06e401280190042135c0028ec300b215140e683a300621aac05680190042045c12187a515b100c608a81b9004200641ff81cd000a00943da8ec300b202640e881a302e6035444481051efe57ec28b84390af603fc3528a5d006103565b780ad003201146ab8a53021e2b5a056c115015a180c0108019000a135c8d681cd03720bf45498058815b04540028025012e006401084d7235a07346e280998f6a237c761409788d6044a01dc1170c2e0624031834712f6242c3a880d4804b045404b802516de008464d81b90076016204bc3ff022a008400c81cd004a037c4e18d57283d00ee010800507c60ae47218b35012e0bf435386090306247c17586870b1e0dfa012c1150032008426b8005013200942a28298804b008400c8117039a037ca0f86ab0caa00ec8629039045a280c0dc8025087e1efc07340998042187c00c800507fe073406f941f0caa2bbc17e8a03080a06e452987b5021e50840568147013209c41098022821f045c1d3843d1d0a080c0fe4099811e09e4010813d00320ffc0e6941f05fa104c8248f27013210bc0878e85029a5072003c995000d053648a80068297056c00341498d1e001a0a3c325000d05066668006827f2d84003413baa9a001a09bcbbb000d04ce5f4800682632874003412fa256001a094c933000d04864f28006823f4e5c00340d981b2001a08dc837000d044e7ef8006822358d400340c38186001a086c903000d041e61e800682074a7c0034101a58e001a056c0ad000d03fe8ef800681fb47cc00340f99802001a07ac3b9000d03c6211800681bb037400340eb9726001a070c375000d035e20e800681a7105c00340c98462001a059c227000d02a61e6800681270eec0034091877a001a047c3d3000d01d61e7800680db0dcc0034021800e21b40e0802080872a5c1338dc522ba0bac3018ae1000a0f8c21f94a719020b7a013c5bb0065008608a80270032206c08b800500ea01b411a8091008627c45ab8ab516222c8c5738b65152e196447786530066008434e8b5f1cea1fcc41740438032009c0368235012201d440d8117000a02cc17e81b9053210143da82eb01261fcc0c283fd0086182c0474093822e02a45fd8092815308bc10640938032045c10685d929a6099c054409180da01d4013881b012602445ab8b230c06479a048c055022e03241068007077a18f40488afb0935032683080d680db01d401380191036045c00283e30a66034c03680c913e22d5c58888ef0c06190c86881b9152e02f43e0871316be1cac1bf896f0dee247c2db886709960302064c0190a66206c06480db800e00645bc811724d2035c0dc861f17f6036c5838aab169e2b7494e826700fe320421e91051ad60ebc1b280f881b700645bc82fd05d6045c3e080db04ce104c38982e911d2529c55687cd00963fdc74240db85d600141f18b0915a620e4301807f19020bec0c481830d82186c9e38111099101b60698075004e206c08b800500da036c06b8b3313e2190c47740d78032045c64d80d711dd036e00383bd015a3c9c083801f035d035e9348121292e326c0dc82fd08260bac133923705d21d3475b8b2881a702cc03a40cb938e2d42059c0b3000900ce0198006819306e405ec7b5142a03c2059c2fd05321014040c82125f6066c2004033904200ca036c06d000d01d640d8117010201d46bb820c814f2b6c21e87b080eb009c04082350032206c03a8019022e029c5ab4081804e006440d811701022d5c2aa80a7956a2c4418d8b4d149227c441d81b921a20bf454b8713058e23a44bf81e30e16086c667408180321354013881b0102029c059877f03721ed40ab80f08167006408b926903720bf41758bfb10d602c447789930d8224445a280a988260ba2053c00710360014053806d8efe01b2053c117041a001c1de80050bd22dba040c01900eb024c04d406d85e211ac7ef405b80ea2a92022c19f1609009e022881b022e01b402d802713e20bdc59140279036045c01396730c061214048830101e23712013c81b022e083404082791036006404880270bb2029c1808644814f08bca698bfb065d020640d811720c2023a02dc06d008a206c08b804f0f2a19d42fb856709b6016c04089f111de4f340698b3280b71e542fb8675009e159c26d805b207502063ca85f70cea013c2b382b509a632d4040881b022e0aa4003879507a6013cb1a80c300ee17dc33a85670b4e02040e9801901a6032409080a70b361bb421e885303920cb4249406d80da01146bb881b022e0832036c0451036045c054806d13e220ec477406d903601b2058cb430d562b62055c74f01562d14355893080db006413c8117041a24445b789290caa27645a183a300d902ae48889290caa276403640a9808a206c08b851f2092) (ReplayFast.packedGroup 6 0x48c55384e3016e0042015c03f0056008400a82fd03720bac5fd81c30826012c026803911e1013600a81a480970054937402b800a2084015867f0087035ca5d402b807e000c00a8bfb0c3e206c2958041156a2d5c5af8a99169a2c4486886f71aaa075c0918a9712321b648f385b300550106020809a807f00144a0803f004a07cc00a82af004100fe00a852b004100e613382e8805300544b98b270d762d32001c29900060ffc01b800980120086301800507c600bc17e861508261044014916903721654031837f12f6247c55984c50451002600a85a30cba1e9454740038532005400185b5001200644e1401ba83e2c4200cc9750c022fec00283e303720bf4adb88a10e4e0bac5878a7d1006049c06687e71d09002600d8015000616d45fd8005103600240508071008202245a686e90a922d5c5af8a9916662c4457381d7217a275c29990d11dfa0d02004c0150b6a2fec00283e30032180c8b4915d004223bc54b84110c2a06e406785950f2203a4031837f0012102452d897b123e3db42de804a8007006c00a800507c6000c74a865d17f600e401f860322d200bc8ae81b920761cb406784112b6e1654031837f00861e444bd891f14aa00242b68ab2807f00e400d800317f606e4a1080151d2a197400295b70046507c566843d01be2a5c35b86b51d0a075c066881d0db100e600d801500062fec74a865d000a024c00f8eef002616b401c8603005e45740dc903b0e5a0bacadb859504ce0b1c0668b0b086900e60498eef003e004c0458039111205b40ba893d0372169401186a48007187c00d8279002a206c001803f049e2fec301915d03720bac02688ef005e45a481d8a97019e1654074842d068e479c52d870309c6081c4b883630b6e1cd456f404d802a070c32e8a99151e0cbc548403f8006206c0028093003e3bbc00985ad007e2fec00283e303720bf41758603005e40ec54b859500c60dfc074897b123e296c271804b8ada030201fc00501263bbc00f80150a561fb415740039036001400d8279002a208405080710a562fec01c824f01122d5c5af8a9916222d3457390d10dee54fc54b82fd03ae0d1c1ad8405123a25241fe8003085e123a01cc093003e343401c401b853200140128015003616d4241802f007a00fc44485bb017205dc042402f805e06e200dc01b053100ee07c8357135a07bc73a86b88037006c0dc402588b20b44097401b890600543da801b005e19740128e94805f180c00283e305fa185417580290b2a0772012c52b023a0aba00dc0050f6a00bc00d848304f200541f189412b6e3a54a10806b0cba2fec33f8059004a251c55787a505fa1ef491d8455013a1c9c475804d0ee100be06980c906a24fb2012c65d00b2251c02f82fc803702a4069801f021a221c22b80fd03224b9c777893d003616944444019802a2c445428b01146e0062010c0150d262cac5118b5e8033005400283e316222a145838b011612320428a86510be500560dc8115004a0014010804f002a00bc3db804b2b4618243df87bd00323b0cadb89dd160e20144598087085e190c238803b13fd012e08a8025013e1aec025808f005e1edc8778adc813f00bc3db804f2b45025e59486bb15b1023e00a80210356206408a8005002a025c01787b7004a013c0108ec316520a8c35d80f6809700bc3de804f003200141f18b01053a0bf2017c0d5004b06e4056804f004a0064047804b19362de400283ff002a1b3408b87b50f7a1efc0178b1102ba2d9454b833b013e237c1bf80ff034605cc49283fd03b6369a017c019009e012c05687bf193602bc3218975005e049a057c7b5015a0064012804f00960054366800516022cb456b843d1616237c0d188fa815b02b4380804f00420064047804b19362de41ff8b69161a2b8c9288b2f03723adc239404b822a001400a80970042012a047c1b9022a0ffc0278019004256dc04787b70f7e27745838b290c862a5c5858126811f00140108015022a02640d183ff2b6e0094047804f0d9a006408b8b0d13d22b8c9288697165e4de449a8b53152e1f0c3898c791246076c63e8e84811f0054002811500420404235804b813206e200ac04b002a06e2025c021022a04f2017cb0b24762b4a00ac1150f6a00840028ec3011e00540178091015e11b40898e4d116a34da017c015112e036c047804f0032008408b8b79005e039c3db87bf272a2c1c5948add169e2aac304818f1a66093405d804b05160d8c474892d0445039e0178b53161a2ac45ad8ae3165e08ac3e187c10d6228cc37b824d133a1cd42df850d0fde19a4185831522420d1a00ac01501b7013c00c802107fe270cadb864319321804a0f8b03152e2c3c06687bf161631e2066cb5316b61f0c479408f809e006404780cd07fe326c06a87b7160e2ca456e823d169d03560278021022e072a066c08f0042009402786cd0032045c4e194212b6e3264a0f843d074e2a5c8628eb710ea3a1490e82c706fe1eec492895a811f00840028ec3009e023c00a846d147a465404b8012802b00840278117138656dc35d8643002a1edca598b4e811f023c0278025004200141ff89c30c8603cc34d85bb1a1203fc0668130809f04540dc804f015a00944678086809f06e401080d5015a00943358005010e14cc027817d05fa101417580db2b6e48e407740db8042))) (q (q (ReplayFast.packedGroup 6 0x2eaa004c003001232ca00ec0030032003c212802d17da00742d7801f092e1aec507849d2a76000c01684970d7610941fa87530c06119c2da828f0046189c2879505237e411407640238006109424b802d0d760fd414786030dee1fa43f5886706ce03b48df401f800600740078603003210941fa86f70cb6000c1fa860301ea02fc8308020803b000c0078019118e109401680a906ae007424b86bb141e007c24e89a113d9007600e801e8043000c24e82af1a39007e001860307ea1bdc32d401d80060d5c05488c707ea06dc4d0845f0fda332424e40198006003c01685970032034c4c640198006003c2cb802d0d56120c2128bed0c3230e400c849d003e045c00e8497052229647c18169224e0f9c452401f800600142cb852b0929007672481ec8033000c6f183f4801f000c00780150006003c21283f50dee00b45f680190ac604d400e85af003e2a9c24b401f800610946598003088e05c45138466803b000c65980030032003c21283f50dee007424b86010cb5007646380a9029204b403380d10002160c46640198006003c65980f5010604dc03988c7029239d40928277003a0d5c0ac4015803632ca007c00f128206a2007c003084a00b45f6800f0ac6000c2cb8447224e023474287eb086a000c1fa88c5000600141fa8cdb04160b1a007c0050006165c241802d001e0036148800c801f000c0078cb301ea00540d98f890ff204ec805831f146a2882007c003084a003c24e8cb30032269c24b401988be06cc00ac7f702d5003e00180050b2e120c01689f301c60036330856e800b2f8c001c115000a000c33d81c1000a000c0658005000615542ea82350cf6007c00a8f57059e0034010805b008a1da49b1879a801b00140018015003e0b3c33d82351eae15542ea802b004200a40114005822a003c00680030bc60a6400f84710009003e08a800d0006594400680030bc6007c00a80fb059e003c00c80271b8a40ec3838097115202c2013c015003e0b3c07d800500620034052803313761a6c2dd81b901fe00bc16580c90f6a500c64b401985e62d5a007c015003e0b3c00283e30906008c8b48bd922ba06e481d8189004d003608a81c1053200f40078015003e0b3c40d80030216295c00c8f57001a00ec6ff802105fe40ea00cc81b003e1c9400a82cf144600645448dff004200e201ec299001e007c0858a570135003e007803d0532007c0018005142e012442e403d86ae000c3a580a9002a014c15d8111003e33e4032800501a600f43bb82d7080e05d40978a432c0257a2007c005003e003c0698015059e097401f82991036007c0858f570053007c3928541005100fe002801f023232840bb801302e603aa011c023003d00ee0018015151e1d9c5434039802a0e2c0538b4c803f0454001813d038200e400187a1027a00ec00f80212d0600e401d8003003e04f43d08b59004300549db8003000a006c477903b22ba371401085950e0e29e200fc01500724edc01d80030f420a6417e81b9003e0bac4718eb71a3225d438380e88073000c025874f0099007e01d8039000649a413c87a12ce604f426a81b90f6a007c03480ab0161007e001874b000a024c00f8eef1aea31040094039800659cc934813d000a00e4084805c807300e414c403b8286000a01cc015000a000c934813d001214ac24189410c062b8481d81b90e0e01f2001c115000500ce00a93b71e3a01145858a8b008e10ac14081d502fd00be07f83fd07f605b413e40278b2a1c9a010c6030e59006e01380d701010026463802501a602a401d4003802a000c167800900420ffa004c299002a000c16780210372006c0178015001200cc1ef8003000a1ed404c81d102e60bf42028c9714ba0b2c4dd81210a2e0674411403383720014001809902e611ac17683fc805f008c001402b800a034c00a80f50c5d006e14c801500060b3c01081b9000a000c018802f0012006c01587b5013207440b982fd080a325c1fe82cb1376145c0e285bb0af6160c03786a4806302cc1bc402b802a00140498107020208fc41a846b20ae03140158ac1080a0844070402b84ca0014049810108d603ec26682a320f236e40dc40238056001200dc29900360054017800900060b3c0108003002a25b40dc8003002a0014011809908de05cc17e8635080a07141fe402f8532001400a8003059e120c017802b8946052a00dc003000a024c132810702023bbc00f842f002614a46a7807b262d00260048298803300545888a8515a628dc58040098006005416780210032000c00287f32bde002401382688033005400182cf00120084001810b14ae0252004c0090531005e0698185116a015a008c0f5002d002600a8003059e008401e40038022000c00483fe80230704001c299002a004474a80030cba0082001c011002a3a5400189c30ca20062001c01500223a5400280030cba2fec01587210062006a015c01100062fec00282fd03721ed4019802b0cfd00ce00a81b92b6e0bac00280d309063a5432e84eb01be2ce44a3856f2842017c3d2923b122605fc5a783e50e59006e00d80151d2a037c0e681d7164a0a0491b8b0b16b500ae1e480848023005401585b50042001441080110066010c2dd4011807a000c00a872117f600ac2da8041156a2d5c5af8a99169a2c445999367224a2a5c37b863f2992) (ReplayFast.packedGroup 5 0x1e00180091966095424e83f5000200446f185968003000c00380010afe32cc001801b0039001e00189070003000c1ff802d0032001c00084970016119c0068053002616bc00a80030ac60ea44d24013918e00243c080a906ae04fc08888570b7609dc521400d8006001c00488451965002e0008007001201d4051953b00aa002c09481390205000600180070012233c1fa8019094e32cc001801f0b5e002400682cf119e12743f981650b02160c2bd8103004200042dd83550f9626c408f938b00261b6c43e86348043000c2338a6b0c7614042ee401f8012233c0068053118e1e040548357027e044442c88570b76290c0f4882c801b231c03a81f10cd6527c37785f50b76040c1aa8dfc800f000c00684a7000e007ca668496803f000c006800708de119c1ff80190ac600b400f85af075232cc4a0872917d9001e0018597001a129c0038dfb092d001e0018075001a002400f805519661fcc010874925d6008c012800703d618c40a2402580121fcc73a8ed70f5a15ec9e982b6804700243f980dd00da036476b82150af60ada010c0090fe601d400c8a610f661eb42bd8e750f96040c06e8dd101c1007e001800d001204ac659400d800600642b1800d08ce27dc00189f50011003600180050012165c1ff8483005a0e8c006401980060ffc0168009003232cc6da81f48033000c07a800925ca32cc11c8e75069a037407880e08013000c4098008801f062c072912280130454001802d084a0fd437b80090afe003c00f80190b5e1d4c651953f190200140018497100646a200cc003001e125c016801f1c62000c004800f092e00b400f86bb00320f8c2bf84250fba1fa43f580210b6a2c3c1d7891f01690086001800f092e00b400f86bb084a283c24e80090afe06a403c80190912030c73a8034801f000c004857f084a0fd4016801f001e16bc00286f70ea654fca828ca30e99003e001801f001e008c00c8009084a000c2bf83f5005a0084013856321de1b0435f8024804f199c0498d6f1dde1fb2010c0030c0600841fa401f801e007c00c40238006003c00c80090afe109401690610ac6007c01186c10d7e000c1fa802580fe13246e28005152e1c4a011c00320c243bc2b1401f8006005200ecd7117d9006600180092a85003e00189070013000c0168425001e006400e8009003e000c24b86bb141e127446380230ac654ec87484668047034c07a8457026654ac97384b709724f4c0638140803f000c0078019003a002400f8cb30006180c1fa802101a600944638075293e17bc4d6401f800654ec0288cb30cce0bd42fb88c7004a54dc00986f30c6e14740f780770b4a)) (q (ReplayFast.packedGroup 3 0xc0168dc500060024167863d001a1ed4659889900060014aa1400d80060014483400b894e40ea002c1b90006002465987f30f6a120c00288c71416129c24e80010016000c0048cb30fe61ed42418005118e282c25380010022000c65980090906001450f87f30f6a005c5f688c71416015401b802d000e158c0c5800f020a09046a7941706f900160018005000e32cc01b802d0ac6000430185970d560bea005c4970c8240ea003c1b90006001c2bf8009196606ac52b8079017a12742538013001a002a009c00100120046167903a801b000c048811b0b960182003c003001232cc12a84a7093a001c005cba3092d) (q (ReplayFast.packedGroup 1 0x204c00180050afe001c2b18001005a002487384968013000c004800d000232cc7ab800a801b000c4098003000a001c000802d0b8e00348d48496801b) (ReplayFast.packedGroup 0 0x45400080030f4a0fd2000c00100061442000c1150006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464240 : (runProg 6 (evenMask 217) (s2464240,get4 s2464240 0) p2464240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h46 h53 h58 h59 h62 h64 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464240 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3945,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1479 u89 89) u125 125),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u7 Z294 7),(R u62 (R u57 Z3111 57) 62),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z958,Z4017,Z958,Z958⟩,Z1586,Z2274⟩,⟨⟨Z504,Z3386,Z504,Z504⟩,⟨Z1105,Z4092,Z1105,Z1105⟩,Z1746,Z2541⟩,⟨⟨(R u6 Z638 6),Z3691,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1336,Z1892,Z2680⟩⟩,⟨⟨⟨Z35,Z2869,Z35,Z35⟩,⟨(R Z866 u26 26),Z3963,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1518,Z2183⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z986,Z4035,Z986,Z986⟩,Z1621,(R (R Z2378 u106 106) u126 126)⟩,⟨⟨Z540,Z3469,Z540,Z540⟩,⟨(R u71 Z1150 71),Z4110,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,(R u122 Z2587 122)⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,Z1375,(R u70 Z1946 70),Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3981,Z898,Z898⟩,Z1544,(R u42 Z2225 42)⟩,⟨⟨(R u1 Z385 1),Z3307,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4054 u26 26),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1640,Z2398⟩,⟨⟨Z568,Z3524,Z568,Z568⟩,⟨Z1187,Z4139,Z1187,Z1187⟩,Z1826,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3909,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1406,(R u7 Z1978 7),(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2926 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z929,Z3999,Z929,Z929⟩,Z1566,Z2241⟩,⟨⟨(R Z472 u106 106),Z3325,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u6 Z1069 6),(R Z4072 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1698 42),Z2475⟩,⟨⟨(R Z605 u5 5),Z3611,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u57 Z1229 57),(R Z4158 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1848,Z2658⟩,⟨⟨Z768,Z3927,Z768,Z768⟩,Z1427,Z2033,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2845,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z3949,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3124 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z970,Z4022,Z970,Z970⟩,Z1599,(R (R Z2299 u46 46) u173 173)⟩,⟨⟨Z512,Z3413,Z512,Z512⟩,⟨(R u7 Z1118 7),Z4096,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2554⟩,⟨⟨(R u6 Z650 6),Z3753,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1346 u59 59) u155 155),(R Z1902 u69 69),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2884 u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3967,Z875,Z875⟩,(R Z1531 u126 126),(R Z2192 u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3258 u111 111) u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z993,Z4040,Z993,Z993⟩,Z1627,Z2384⟩,⟨⟨(R Z552 u140 140),Z3475,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1156 71),Z4125,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2606⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1383,(R u70 Z1951 70),Z2742⟩⟩,⟨⟨⟨Z162,Z2903,Z162,Z162⟩,⟨Z903,Z3985,Z903,Z903⟩,Z1549,Z2229⟩,⟨⟨(R u65 Z405 65),(R Z3311 u126 126),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1037,(R (R Z4058 u26 26) u53 53),Z1037,Z1037⟩,(R u1 Z1650 1),Z2406⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,⟨Z1193,Z4143,Z1193,Z1193⟩,Z1831,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z739,Z3913,Z739,Z739⟩,Z1410,(R u71 Z1997 71),Z2782⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2974 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z4003,Z937,Z937⟩,Z1571,Z2255⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨(R u6 Z1076 6),Z4077,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u42 Z1707 42),Z2480⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,⟨(R u57 Z1235 57),Z4164,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1852,Z2662⟩,⟨⟨Z775,Z3931,Z775,Z775⟩,Z1434,Z2040,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3953,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u62 Z1496 62),(R u57 Z2083 57)⟩,⟨⟨(R u71 Z308 71),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u148 148),Z4026,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1611 u64 64) u160 160),(R (R (R Z2323 u105 105) u111 111) u125 125)⟩,⟨⟨Z521,Z3422,Z521,Z521⟩,⟨(R u7 Z1127 7),Z4101,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3811,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1354,(R u6 Z1918 6),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2889,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3971,Z882,Z882⟩,Z1535,Z2205⟩,⟨⟨Z368,(R (R Z3262 u111 111) u123 123),Z368,Z368⟩,⟨Z998,Z4044,Z998,Z998⟩,Z1632,Z2388⟩,⟨⟨Z556,Z3495,Z556,Z556⟩,⟨Z1170,Z4129,Z1170,Z1170⟩,Z1798,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1393,(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z188,Z2907,Z188,Z188⟩,⟨Z913,Z3989,Z913,Z913⟩,Z1555,Z2233⟩,⟨⟨(R u42 Z428 42),(R Z3316 u126 126),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1045,Z4063,Z1045,Z1045⟩,(R Z1661 u161 161),Z2444⟩,⟨⟨Z580,Z3560,Z580,Z580⟩,⟨Z1200,(R Z4148 u53 53),Z1200,Z1200⟩,Z1835,Z2650⟩,⟨⟨Z751,Z3919,Z751,Z751⟩,Z1414,Z2011,Z2791⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z947,Z4007,Z947,Z947⟩,Z1576,Z2259⟩,⟨⟨Z486,Z3373,Z486,Z486⟩,⟨(R u70 Z1091 70),Z4082,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,(R Z2485 u111 111)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,Z1312,Z1879,Z2666⟩,⟨⟨Z784,Z3937,Z784,Z784⟩,(R Z1453 u157 157),Z2048,(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z846,Z3959,Z846,Z846⟩,Z1509,(R (R (R u42 Z2141 42) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),Z3226,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z4031,Z981,Z981⟩,Z1616,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨Z528,Z3441,Z528,Z528⟩,⟨(R u71 Z1142 71),Z4106,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z674 70),Z3820,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1938 70),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2893,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3977,Z892,Z892⟩,Z1539,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u1 Z377 1),Z3297,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1002,(R Z4049 u26 26),Z1002,Z1002⟩,Z1636,Z2393⟩,⟨⟨Z562,Z3505,Z562,Z562⟩,⟨Z1178,Z4134,Z1178,Z1178⟩,(R Z1820 u164 164),Z2626⟩,⟨⟨(R Z709 u143 143),Z3905,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1402,(R u7 Z1973 7),Z2765⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2911,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3995,Z924,Z924⟩,Z1562,(R u42 Z2237 42)⟩,⟨⟨Z450,Z3320,Z450,Z450⟩,⟨Z1057,Z4068,Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨Z596,Z3598,Z596,Z596⟩,⟨Z1210,(R Z4153 u53 53),Z1210,Z1210⟩,Z1841,Z2654⟩,⟨⟨Z760,Z3923,Z760,Z760⟩,Z1423,Z2022,(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3092 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,Z4013,Z951,Z951⟩,Z1582,Z2269⟩,⟨⟨Z496,Z3380,Z496,Z496⟩,⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3663,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1327,Z1884,Z2676⟩,⟨⟨Z791,Z3941,Z791,Z791⟩,Z1468,Z2059,Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u7 Z295 7),(R u62 (R u57 Z3112 57) 62),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z959,Z4018,Z959,Z959⟩,Z1587,(R Z2275 u106 106)⟩,⟨⟨Z506,Z3388,Z506,Z506⟩,⟨Z1110,Z4093,Z1110,Z1110⟩,Z1748,Z2547⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1339,Z1895,Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2871,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z870 u26 26),Z3964,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1519,Z2185⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z989,Z4036,Z989,Z989⟩,Z1622,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨(R Z548 u140 140),Z3470,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u71 Z1152 71),Z4112,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,(R Z2590 u113 113)⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,Z1380,(R u70 Z1947 70),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z3982,Z899,Z899⟩,Z1545,(R u42 Z2226 42)⟩,⟨⟨(R Z391 u137 137),Z3308,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1032,(R Z4055 u26 26),Z1032,Z1032⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨Z569,Z3545,Z569,Z569⟩,⟨Z1189,Z4140,Z1189,Z1189⟩,Z1827,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3910,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1407,(R u71 Z1988 71),(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2927 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,Z4000,Z931,Z931⟩,Z1567,Z2242⟩,⟨⟨(R Z473 u106 106),Z3327,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u6 Z1071 6),Z4073,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1701 42),Z2476⟩,⟨⟨Z607,Z3613,Z607,Z607⟩,⟨(R u57 Z1231 57),(R Z4159 u53 53),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1849,Z2659⟩,⟨⟨Z769,Z3928,Z769,Z769⟩,Z1428,Z2034,Z2813⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2846,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z3950,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u62 Z1485 62),(R u57 Z2078 57)⟩,⟨⟨(R u71 Z301 71),(R u62 Z3167 62),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z973 u148 148),Z4023,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1601,(R (R Z2300 u46 46) u173 173)⟩,⟨⟨Z513,Z3415,Z513,Z513⟩,⟨(R u7 Z1120 7),(R Z4097 u53 53),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2560⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3756,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,(R (R Z1347 u59 59) u155 155),(R Z1903 u69 69),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2885 u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3968,Z876,Z876⟩,(R Z1532 u126 126),(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z994,Z4041,Z994,Z994⟩,Z1628,Z2385⟩,⟨⟨(R Z553 u140 140),Z3488,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1158,Z4126,Z1158,Z1158⟩,Z1794,Z2607⟩,⟨⟨(R u7 Z695 7),Z3898,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1384,Z1952,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z2904,Z163,Z163⟩,⟨Z905,Z3986,Z905,Z905⟩,Z1550,Z2230⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3312 u126 126),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1039,(R Z4059 u26 26),Z1039,Z1039⟩,(R u1 Z1653 1),Z2408⟩,⟨⟨Z577,Z3553,Z577,Z577⟩,⟨Z1194,Z4144,Z1194,Z1194⟩,Z1832,Z2647⟩,⟨⟨Z745,Z3914,Z745,Z745⟩,Z1411,(R u71 Z2000 71),Z2783⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z939,Z4004,Z939,Z939⟩,Z1572,Z2256⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u42 Z1710 42),(R Z2482 u111 111)⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,⟨(R Z1237 u26 26),Z4166,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1857,Z2663⟩,⟨⟨Z777,Z3932,Z777,Z777⟩,(R Z1450 u157 157),Z2042,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3954,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u62 Z1497 62),(R u42 Z2126 42)⟩,⟨⟨(R u71 Z309 71),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,(R Z4027 u53 53),Z978,Z978⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2324 u105 105) u111 111)⟩,⟨⟨Z522,Z3424,Z522,Z522⟩,⟨(R u7 Z1129 7),Z4103,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1769,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3816,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1356,(R u6 Z1921 6),Z2691⟩⟩,⟨⟨⟨Z88,Z2890,Z88,Z88⟩,⟨Z884,Z3972,Z884,Z884⟩,Z1536,(R (R (R Z2217 u105 105) u111 111) u123 123)⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z4045,Z999,Z999⟩,Z1633,Z2389⟩,⟨⟨Z557,Z3496,Z557,Z557⟩,⟨Z1172,Z4131,Z1172,Z1172⟩,Z1799,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1394,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z189,Z2908,Z189,Z189⟩,⟨Z916,Z3990,Z916,Z916⟩,Z1558,(R u42 Z2234 42)⟩,⟨⟨(R u42 Z434 42),Z3317,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1048,Z4064,Z1048,Z1048⟩,(R u65 Z1670 65),(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨Z586,Z3581,Z586,Z586⟩,⟨Z1202,Z4149,Z1202,Z1202⟩,Z1836,Z2651⟩,⟨⟨Z752,Z3920,Z752,Z752⟩,Z1415,Z2016,Z2792⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3089 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z948,Z4008,Z948,Z948⟩,Z1578,Z2266⟩,⟨⟨Z490,Z3375,Z490,Z490⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,(R Z2486 u111 111)⟩,⟨⟨Z622,Z3647,Z622,Z622⟩,(R u122 Z1315 122),Z1880,Z2667⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,(R Z1454 u157 157),Z2049,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3960,Z849,Z849⟩,Z1510,(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),Z3227,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z982,(R Z4032 u26 26),Z982,Z982⟩,Z1617,Z2357⟩,⟨⟨Z529,Z3443,Z529,Z529⟩,⟨(R u71 Z1144 71),Z4107,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1775,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1940 70),Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3978,Z894,Z894⟩,Z1540,(R (R (R Z2222 u105 105) u111 111) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3298,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,(R Z4050 u26 26),Z1003,Z1003⟩,Z1637,Z2394⟩,⟨⟨Z563,Z3506,Z563,Z563⟩,⟨Z1181,(R Z4135 u53 53),Z1181,Z1181⟩,(R Z1823 u164 164),Z2630⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R u7 Z1974 7),Z2766⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2923 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3996,Z925,Z925⟩,Z1563,(R u42 Z2238 42)⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u6 Z1060 6),Z4069,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2472⟩,⟨⟨Z599,Z3602,Z599,Z599⟩,⟨Z1212,Z4154,Z1212,Z1212⟩,Z1842,Z2655⟩,⟨⟨Z761,Z3924,Z761,Z761⟩,Z1424,Z2023,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z3094 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z952,Z4014,Z952,Z952⟩,Z1583,(R Z2270 u106 106)⟩,⟨⟨Z500,Z3382,Z500,Z500⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1743 u106 106),(R u57 Z2497 57)⟩,⟨⟨(R Z630 u69 69),Z3670,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1328,Z1886,Z2677⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),Z2060,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),(R Z3947 u26 26),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u7 Z296 7),(R u57 Z3117 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z962,Z4019,Z962,Z962⟩,Z1589,Z2276⟩,⟨⟨Z507,Z3390,Z507,Z507⟩,⟨(R u7 Z1113 7),Z4094,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,Z2551⟩,⟨⟨(R u6 Z644 6),Z3750,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1344 u59 59) u155 155),(R Z1900 u69 69),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2880 u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3965,Z872,Z872⟩,(R Z1529 u126 126),Z2188⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z990,Z4038,Z990,Z990⟩,Z1623,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨(R Z550 u140 140),Z3472,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2594⟩,⟨⟨(R u7 Z688 7),Z3868,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1381,(R u70 Z1949 70),Z2730⟩⟩,⟨⟨⟨Z141,Z2901,Z141,Z141⟩,⟨Z900,(R Z3983 u26 26),Z900,Z900⟩,Z1546,(R u42 Z2227 42)⟩,⟨⟨(R u65 Z396 65),Z3309,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,(R Z4056 u26 26),Z1034,Z1034⟩,(R u1 Z1647 1),Z2401⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,(R u71 Z1991 71),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2928 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z933,Z4001,Z933,Z933⟩,Z1569,Z2243⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,⟨(R u6 Z1073 6),Z4074,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1704 42),Z2477⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,⟨(R u57 Z1232 57),(R Z4161 u53 53),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1850,Z2660⟩,⟨⟨Z771,(R Z3929 u53 53),Z771,Z771⟩,Z1429,Z2035,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z814 u145 145),Z3951,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u62 Z1490 62),(R u57 Z2080 57)⟩,⟨⟨(R u71 Z302 71),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u148 148),Z4024,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2301 u46 46) u173 173)⟩,⟨⟨Z516,Z3417,Z516,Z516⟩,⟨(R u7 Z1124 7),Z4098,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3757,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1348 u59 59) u155 155),Z1905,Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2887,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,(R Z3969 u53 53),Z878,Z878⟩,(R Z1533 u126 126),(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3260 u111 111) u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z995,Z4042,Z995,Z995⟩,Z1629,Z2386⟩,⟨⟨Z554,Z3489,Z554,Z554⟩,⟨Z1163,(R Z4127 u53 53),Z1163,Z1163⟩,Z1795,Z2610⟩,⟨⟨(R u7 Z697 7),Z3899,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1385,Z1958,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,Z2905,Z164,Z164⟩,⟨Z907,Z3987,Z907,Z907⟩,Z1552,Z2231⟩,⟨⟨Z421,(R Z3313 u126 126),Z421,Z421⟩,⟨Z1041,(R Z4060 u26 26),Z1041,Z1041⟩,(R u1 Z1655 1),Z2435⟩,⟨⟨Z578,Z3557,Z578,Z578⟩,⟨Z1196,Z4146,Z1196,Z1196⟩,Z1833,Z2648⟩,⟨⟨Z746,Z3915,Z746,Z746⟩,Z1412,(R u71 Z2003 71),Z2785⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z942,(R Z4005 u53 53),Z942,Z942⟩,Z1573,Z2257⟩,⟨⟨Z481,Z3357,Z481,Z481⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,(R Z2483 u111 111)⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,(R u122 Z1308 122),(R (R Z1875 u5 5) u53 53),Z2664⟩,⟨⟨Z778,Z3933,Z778,Z778⟩,(R Z1451 u157 157),Z2043,(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2856,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3955,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1502 u26 26),(R (R (R (R u42 Z2138 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z4028,Z979,Z979⟩,(R (R Z1613 u64 64) u160 160),(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z526,Z3425,Z526,Z526⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1772,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,(R u6 Z1924 6),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2891,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3973,Z886,Z886⟩,Z1537,(R (R (R Z2219 u105 105) u111 111) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3295,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z4047,Z1000,Z1000⟩,Z1634,Z2390⟩,⟨⟨Z558,Z3498,Z558,Z558⟩,⟨Z1174,Z4132,Z1174,Z1174⟩,Z1800,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1395,(R u7 Z1968 7),Z2753⟩⟩,⟨⟨⟨Z190,Z2909,Z190,Z190⟩,⟨Z919,Z3991,Z919,Z919⟩,Z1560,(R u42 Z2235 42)⟩,⟨⟨(R Z442 u26 26),Z3318,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R Z1051 u69 69),Z4065,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,⟨Z1204,Z4150,Z1204,Z1204⟩,Z1837,Z2652⟩,⟨⟨Z755,Z3921,Z755,Z755⟩,Z1417,Z2017,(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3090 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z949,Z4009,Z949,Z949⟩,Z1579,Z2267⟩,⟨⟨Z493,Z3376,Z493,Z493⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2487⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,(R Z1316 u89 89),Z1881,Z2674⟩,⟨⟨Z787,Z3939,Z787,Z787⟩,Z1456,Z2051,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z852,Z3961,Z852,Z852⟩,Z1512,(R (R (R (R u42 Z2143 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3231,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z983,Z4033,Z983,Z983⟩,Z1618,Z2359⟩,⟨⟨Z532,Z3445,Z532,Z532⟩,⟨(R u71 Z1146 71),(R Z4108 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1777,(R u122 Z2585 122)⟩,⟨⟨(R u70 Z677 70),Z3824,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1373 u123 123),(R u70 Z1941 70),Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3979,Z895,Z895⟩,Z1541,Z2223⟩,⟨⟨(R u1 Z382 1),Z3299,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,(R Z4051 u26 26),Z1004,Z1004⟩,Z1638,Z2395⟩,⟨⟨Z564,Z3517,Z564,Z564⟩,⟨Z1184,Z4136,Z1184,Z1184⟩,(R Z1824 u164 164),Z2639⟩,⟨⟨(R u71 Z717 71),(R Z3907 u26 26),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1404,(R u7 Z1976 7),(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2924 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z926,Z3997,Z926,Z926⟩,Z1564,(R u42 Z2239 42)⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨(R u6 Z1065 6),Z4070,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1695 42),Z2473⟩,⟨⟨(R Z601 u5 5),Z3606,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1213,Z4155,Z1213,Z1213⟩,Z1846,Z2656⟩,⟨⟨Z763,Z3925,Z763,Z763⟩,Z1425,Z2025,Z2806⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3103 u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z954,Z4015,Z954,Z954⟩,Z1584,(R Z2272 u106 106)⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u106 106),(R u57 Z2502 57)⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,Z1333,Z1889,Z2678⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),Z2061,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2844,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),(R Z3948 u26 26),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u7 Z297 7),(R u57 Z3118 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z963,Z4020,Z963,Z963⟩,Z1590,(R (R Z2297 u46 46) u173 173)⟩,⟨⟨Z510,Z3412,Z510,Z510⟩,⟨(R u7 Z1116 7),Z4095,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1751,Z2553⟩,⟨⟨(R u6 Z647 6),Z3752,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1345 u59 59) u155 155),(R Z1901 u69 69),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2881 u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3966,Z873,Z873⟩,(R Z1530 u126 126),(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3246,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z992,Z4039,Z992,Z992⟩,Z1626,Z2383⟩,⟨⟨(R Z551 u140 140),Z3473,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1155 71),Z4124,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,Z2600⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1382,(R u70 Z1950 70),Z2736⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z902,(R Z3984 u26 26),Z902,Z902⟩,Z1547,Z2228⟩,⟨⟨(R u65 Z399 65),Z3310,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,(R Z4057 u26 26),Z1035,Z1035⟩,(R u1 Z1649 1),Z2404⟩,⟨⟨Z575,Z3547,Z575,Z575⟩,⟨Z1191,(R Z4142 u53 53),Z1191,Z1191⟩,Z1830,(R Z2645 u123 123)⟩,⟨⟨(R Z735 u111 111),Z3912,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1409,(R u71 Z1994 71),Z2780⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z4002,Z935,Z935⟩,Z1570,Z2254⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨(R u6 Z1074 6),Z4076,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,Z2479⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,⟨(R u57 Z1234 57),Z4162,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1851,Z2661⟩,⟨⟨Z772,(R Z3930 u53 53),Z772,Z772⟩,Z1431,Z2038,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u62 Z1491 62),(R u57 Z2081 57)⟩,⟨⟨(R u71 Z303 71),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u148 148),Z4025,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2311⟩,⟨⟨Z519,Z3420,Z519,Z519⟩,⟨(R u7 Z1126 7),Z4099,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3810,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1353,(R u6 Z1915 6),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2888,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,(R Z3970 u53 53),Z880,Z880⟩,Z1534,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3261 u111 111) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z996,(R Z4043 u53 53),Z996,Z996⟩,Z1630,Z2387⟩,⟨⟨Z555,Z3491,Z555,Z555⟩,⟨Z1168,Z4128,Z1168,Z1168⟩,Z1797,Z2613⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,(R u7 Z1962 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z187,Z2906,Z187,Z187⟩,⟨Z911,Z3988,Z911,Z911⟩,Z1553,Z2232⟩,⟨⟨(R u42 Z425 42),(R Z3314 u126 126),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1043,(R Z4062 u26 26),Z1043,Z1043⟩,(R u1 Z1658 1),Z2440⟩,⟨⟨Z579,Z3559,Z579,Z579⟩,⟨Z1198,Z4147,Z1198,Z1198⟩,Z1834,Z2649⟩,⟨⟨Z749,Z3916,Z749,Z749⟩,Z1413,(R Z2005 u111 111),Z2786⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R u122 (R Z2998 u106 106) 122) u126 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z945,(R Z4006 u53 53),Z945,Z945⟩,Z1575,Z2258⟩,⟨⟨Z484,Z3372,Z484,Z484⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,(R Z2484 u111 111)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,(R u122 Z1310 122),(R (R Z1876 u5 5) u53 53),Z2665⟩,⟨⟨Z781,Z3934,Z781,Z781⟩,(R Z1452 u157 157),Z2045,(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2857,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3956,Z845,Z845⟩,Z1508,(R (R (R (R u42 Z2140 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z980,Z4029,Z980,Z980⟩,Z1615,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z527,Z3427,Z527,Z527⟩,⟨(R u71 Z1139 71),Z4105,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1773,Z2579⟩,⟨⟨(R u70 Z673 70),Z3818,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1935 70),Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2892,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3974,Z889,Z889⟩,Z1538,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3296,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,(R Z4048 u26 26),Z1001,Z1001⟩,Z1635,Z2392⟩,⟨⟨Z560,Z3501,Z560,Z560⟩,⟨Z1176,Z4133,Z1176,Z1176⟩,Z1806,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1396 u26 26),(R u7 Z1971 7),(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2910,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3992,Z921,Z921⟩,Z1561,(R u42 Z2236 42)⟩,⟨⟨Z448,Z3319,Z448,Z448⟩,⟨(R Z1053 u69 69),Z4067,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z592,Z3586,Z592,Z592⟩,⟨Z1207,Z4152,Z1207,Z1207⟩,Z1839,Z2653⟩,⟨⟨Z758,Z3922,Z758,Z758⟩,Z1418,Z2019,(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3091 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z950,Z4010,Z950,Z950⟩,Z1581,Z2268⟩,⟨⟨Z495,Z3378,Z495,Z495⟩,⟨(R u70 Z1097 70),(R Z4085 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1741 u106 106),(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,Z1883,Z2675⟩,⟨⟨Z790,Z3940,Z790,Z790⟩,Z1457,Z2054,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3962,Z858,Z858⟩,Z1513,Z2170⟩,⟨⟨Z315,(R (R (R Z3232 u59 59) u64 64) u191 191),Z315,Z315⟩,⟨Z984,Z4034,Z984,Z984⟩,Z1620,(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z538,Z3446,Z538,Z538⟩,⟨(R u71 Z1148 71),Z4109,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,Z2586⟩,⟨⟨(R u70 Z679 70),Z3825,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1944 70),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3980,Z896,Z896⟩,Z1543,(R u42 Z2224 42)⟩,⟨⟨(R u1 Z383 1),Z3300,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4053 u26 26),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1639,Z2396⟩,⟨⟨Z566,Z3522,Z566,Z566⟩,⟨Z1186,Z4137,Z1186,Z1186⟩,(R Z1825 u164 164),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),(R Z3908 u26 26),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u7 Z1977 7),(R u62 Z2768 62)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2925 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z928,Z3998,Z928,Z928⟩,Z1565,Z2240⟩,⟨⟨(R Z469 u106 106),Z3324,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2474⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1214,Z4157,Z1214,Z1214⟩,Z1847,Z2657⟩,⟨⟨Z766,Z3926,Z766,Z766⟩,Z1426,Z2028,Z2811⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u62 (R u57 Z3106 57) 62),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z957,(R Z4016 u26 26),Z957,Z957⟩,Z1585,(R Z2273 u106 106)⟩,⟨⟨Z503,Z3385,Z503,Z503⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1745 u106 106),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1334,Z1890,Z2679⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2062,Z2839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464240 ok2464240)
